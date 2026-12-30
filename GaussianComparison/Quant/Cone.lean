import Mathlib

/-! A homogeneous quadratic constraint and its exact multiplier. -/
namespace GaussianComparison.Quant.Cone
open scoped RealInnerProductSpace
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def form (A : E →L[ℝ] E) (x : E) := ⟪A x,x⟫

private theorem scale (A : E →L[ℝ] E) (x : E) (r : ℝ) :
    form A (r • x) = r^2 * form A x := by
  simp only [form,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem rotate (A : E →L[ℝ] E) (x y : E) (a b : ℝ) :
    form A (a • x + b • y) + form A (b • x - a • y) =
      (a^2+b^2)*(form A x+form A y) := by
  simp only [form,map_smul,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem balance (C F : E →L[ℝ] E) (hf : ∀ x, form C x ≤ 0 → form F x ≤ 0)
    (x y : E) (hx : 0 < form C x) (hy : form C y < 0) (hz : form C x + form C y = 0) :
    form F x + form F y ≤ 0 := by
  let f := fun a : ℝ => form C (a • x + (1-a) • y)
  have hc : Continuous f := by unfold f form; fun_prop
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f 1) from ⟨by simpa [f] using hy.le, by simpa [f] using hx.le⟩)
  have h := rotate C x y a (1-a)
  unfold f at ha
  rw [hz,mul_zero,ha,zero_add] at h
  have g := add_nonpos (hf _ ha.le) (hf _ h.le)
  rw [rotate] at g
  exact nonpos_of_mul_nonpos_right g (by nlinarith [sq_nonneg (a-1/2)])

private theorem compare (C F : E →L[ℝ] E) (hf : ∀ x, form C x ≤ 0 → form F x ≤ 0)
    (x y : E) (hx : 0 < form C x) (hy : form C y < 0) :
    form F x / form C x ≤ form F y / form C y := by
  have h := balance C F hf (Real.sqrt (-form C y) • x) (Real.sqrt (form C x) • y)
  simp only [scale, Real.sq_sqrt hx.le,Real.sq_sqrt (neg_nonneg.mpr hy.le)] at h
  have h' := h (mul_pos (neg_pos.mpr hy) hx) (mul_neg_of_pos_of_neg hx hy) (by ring)
  rw [div_le_iff₀ hx, div_mul_eq_mul_div, le_div_iff_of_neg hy]
  linarith

/-- Homogeneous S-lemma with a strictly feasible direction. -/
theorem multiplier (C F : E →L[ℝ] E) (hf : ∀ x, form C x ≤ 0 → form F x ≤ 0)
    (strict : ∃ y, form C y < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x, form F x ≤ t * form C x := by
  let S := insert (0 : ℝ) {r | ∃ x, 0 < form C x ∧ r = form F x / form C x}
  have ub (y : E) (hy : form C y < 0) : form F y / form C y ∈ upperBounds S := by
    rintro r (rfl|⟨x,hx,rfl⟩)
    · exact div_nonneg_of_nonpos (hf y hy.le) hy.le
    · exact compare C F hf x y hx hy
  obtain ⟨y,hy⟩ := strict
  have hb : BddAbove S := ⟨_, ub y hy⟩
  refine ⟨sSup S, le_csSup hb (mem_insert _ _), fun x => ?_⟩
  rcases lt_trichotomy (form C x) 0 with hn|hz|hp
  · exact (le_div_iff_of_neg hn).mp (csSup_le ⟨0,mem_insert _ _⟩ (ub x hn))
  · rw [hz,mul_zero]; exact hf x hz.le
  · exact (div_le_iff₀ hp).mp (le_csSup hb (.inr ⟨x,hp,rfl⟩))


variable [FiniteDimensional ℝ E]
open Metric

def feasible (C : E →L[ℝ] E) := sphere (0:E) 1 ∩ {x | form C x ≤ 0}
def cap (C K : E →L[ℝ] E) := sSup (form K '' feasible C)
def top (K : E →L[ℝ] E) := sSup (form K '' sphere (0:E) 1)

omit [FiniteDimensional ℝ E] in
private theorem unit {C : E →L[ℝ] E} {x : E} (hx : x ≠ 0) (hc : form C x ≤ 0) :
    ‖x‖⁻¹ • x ∈ feasible C := by
  have hn := norm_pos_iff.mpr hx
  refine ⟨by simp [norm_smul, hn.ne'], ?_⟩
  exact (scale C x _).trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc)

theorem attained (C K : E →L[ℝ] E) (strict : ∃ y, form C y < 0) :
    IsGreatest (form K '' feasible C) (cap C K) := by
  obtain ⟨y,hy⟩ := strict
  have hn : y ≠ 0 := by intro h; simp [form,h] at hy
  have hc : IsCompact (feasible C) := (isCompact_sphere _ _).inter_right
    (isClosed_le (by unfold form; fun_prop) continuous_const)
  have h := hc.image (show Continuous (form K) by unfold form; fun_prop)
  exact ⟨h.sSup_mem ⟨_,_,unit hn hy.le,rfl⟩, fun _ h' => le_csSup h.bddAbove h'⟩

private theorem homogeneous (C K : E →L[ℝ] E) (strict : ∃ y, form C y < 0)
    (x : E) (hc : form C x ≤ 0) : form K x ≤ cap C K * ‖x‖^2 := by
  by_cases h : x = 0
  · simp [h,form]
  have hh := (attained C K strict).2 (mem_image_of_mem (form K) (unit h hc))
  rw [scale, inv_pow, ← div_eq_inv_mul] at hh
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h))).mp hh

theorem dual (C K : E →L[ℝ] E) (strict : ∃ y, form C y < 0) :
    IsLeast ((fun t : ℝ => top (K-t • C)) '' Ici 0) (cap C K) := by
  obtain ⟨x,⟨hx,hc⟩,hval⟩ := (attained C K strict).1
  have hn : ‖x‖ = 1 := by simpa using hx
  have lo (t : ℝ) (ht : 0 ≤ t) : cap C K ≤ top (K-t • C) := by
    have h := ((isCompact_sphere (0:E) 1).image
      (show Continuous (form (K-t • C)) by unfold form; fun_prop)).bddAbove
    refine le_trans ?_ (le_csSup h (mem_image_of_mem _ hx))
    change form C x ≤ 0 at hc
    rw [← hval]
    simp only [form, sub_apply,smul_apply,
      inner_sub_left, real_inner_smul_left]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hc))
  let F := K - cap C K • ContinuousLinearMap.id ℝ E
  have hf (z : E) : form F z = form K z - cap C K * ‖z‖^2 := by
    simp [F,form,inner_sub_left,real_inner_smul_left]
  obtain ⟨t,ht,h⟩ := multiplier C F (fun z hz => by
    rw [hf]; exact sub_nonpos.mpr (homogeneous C K strict z hz)) strict
  refine ⟨⟨t,ht,le_antisymm ?_ (lo t ht)⟩, ?_⟩
  · refine csSup_le ⟨_,x,hx,rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    have hz' : ‖z‖ = 1 := by simpa using hz
    have he := h z
    rw [hf,hz',one_pow,mul_one] at he
    simp only [form,sub_apply,smul_apply,inner_sub_left,
      real_inner_smul_left] at he ⊢
    linarith
  · rintro _ ⟨u,hu,rfl⟩
    exact lo u hu


theorem criterion (C K : E →L[ℝ] E) (hk : IsSelfAdjoint K)
    (strict : ∃ y, form C y < 0) :
    cap C K = top K ↔ ∃ x : E, x ≠ 0 ∧ form C x ≤ 0 ∧ K x = top K • x := by
  have hb := ((isCompact_sphere (0:E) 1).image
    (show Continuous (form K) by unfold form; fun_prop)).bddAbove
  obtain ⟨z,⟨hz,hc⟩,he⟩ := (attained C K strict).1
  have hn : ‖z‖ = 1 := by simpa using hz
  constructor
  · intro h
    have h0 := norm_pos_iff.mp (show 0 < ‖z‖ by rw [hn]; norm_num)
    have hmax : IsMaxOn K.reApplyInnerSelf (sphere (0:E) ‖z‖) z := by
      rw [hn]
      intro x hx
      change form K x ≤ form K z
      rw [he,h]
      exact le_csSup hb (mem_image_of_mem _ hx)
    refine ⟨z,h0,hc,?_⟩
    have hx := hk.eq_smul_self_of_isLocalExtrOn (Or.inr hmax.isLocalMaxOn)
    have hq : K.rayleighQuotient z = top K := by
      change form K z / ‖z‖^2 = _
      rw [hn,he,h,one_pow,div_one]
    rw [hq] at hx
    exact hx
  · rintro ⟨x,hx,hc',h⟩
    apply le_antisymm
    · rw [← he]; exact le_csSup hb (mem_image_of_mem _ hz)
    have hi := homogeneous C K strict x hc'
    rw [form,h,real_inner_smul_left,real_inner_self_eq_norm_sq] at hi
    exact le_of_mul_le_mul_right hi (sq_pos_of_pos (norm_pos_iff.mpr hx))

open Filter Topology

omit [FiniteDimensional ℝ E] in
theorem closure_bound (C : E →L[ℝ] E) (strict : ∃ y, form C y < 0)
    (F : E → ℝ) (hf : Continuous F) (hu : ∀ x, form C x < 0 → F x ≤ 0) :
    ∀ x, form C x ≤ 0 → F x ≤ 0 := by
  intro x hx
  obtain ⟨y,hy⟩ := strict
  by_contra! h
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < F (x+t • y) :=
    ((show Continuous fun t : ℝ => F (x+t • y) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)).eventually (lt_mem_nhds (by simpa using h))
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < F (x-t • y) :=
    ((show Continuous fun t : ℝ => F (x-t • y) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)).eventually (lt_mem_nhds (by simpa using h))
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hm⟩ := (ht0.and (h₁.and h₂)).exists
  have h₃ := le_of_not_gt (mt (hu _) (not_le.mpr hp))
  have h₄ := le_of_not_gt (mt (hu _) (not_le.mpr hm))
  have he : form C (x+t • y) + form C (x-t • y) = 2*(form C x + t^2 * form C y) := by
    simp only [form,map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    ring
  linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0 < t from ht)) hy]


def centre (u r : E) := r - ⟪u,r⟫ • u
def normal (u : E) (p ε : ℝ) (r : E) :=
  (Real.sqrt (‖centre u r‖^2/p+ε))⁻¹ • centre u r

omit [FiniteDimensional ℝ E] in
private theorem normal_mem {u : E} (hu : ‖u‖ = 1) {p ε : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (r : E) :
    ⟪u,normal u p ε r⟫ = 0 ∧ ‖normal u p ε r‖^2 < p := by
  have h : ⟪u,centre u r⟫ = 0 := by
    rw [centre,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]; ring
  rw [normal,real_inner_smul_right,h,mul_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inv_pow,Real.sq_sqrt (by positivity), ← div_eq_inv_mul]
  refine ⟨rfl,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  exact lt_add_of_pos_right _ (mul_pos hp hε)

omit [FiniteDimensional ℝ E] in
private theorem normal_onto {u z : E} {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hz : ⟪u,z⟫ = 0) (hn : ‖z‖^2 < p) : ∃ r, normal u p ε r = z := by
  let a := Real.sqrt (ε/(1-‖z‖^2/p))
  have hd : 0 < 1-‖z‖^2/p := sub_pos.mpr ((div_lt_one hp).mpr hn)
  have ha : 0 < a := by unfold a; positivity
  have he : a^2 = ε/(1-‖z‖^2/p) := Real.sq_sqrt (by positivity)
  refine ⟨a • z,?_⟩
  have hc : centre u (a • z) = a • z := by simp [centre,real_inner_smul_right,hz]
  rw [normal,hc,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h : a^2*‖z‖^2/p+ε = a^2 := by
    have := (eq_div_iff hd.ne').mp he
    rw [mul_sub,mul_one,← mul_div_assoc] at this
    linarith
  rw [h,Real.sqrt_sq ha.le,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

/-- B is the invertible map in the paper. The quadratic form is specified
by congruence, without choosing coordinates. -/
def row (B : E ≃L[ℝ] E) (u : E) (p ε : ℝ) (r : E) :=
  B (normal u p ε r + Real.sqrt p • u)

omit [FiniteDimensional ℝ E] in
theorem affine (B : E ≃L[ℝ] E) (D : E →L[ℝ] E) (u b : E) (hu : ‖u‖ = 1)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hb : ∀ w, B w = D (centre u w) + (⟪u,w⟫ / Real.sqrt p) • b) (r : E) :
    row B u p ε r = b + D (normal u p ε r) := by
  have ht : ⟪u,normal u p ε r + Real.sqrt p • u⟫ = Real.sqrt p := by
    rw [inner_add_right,(normal_mem hu hp hε r).1,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu]; ring
  rw [row,hb,centre,ht,add_sub_cancel_right,div_self (by positivity),one_smul,add_comm]

omit [FiniteDimensional ℝ E] in
theorem directions (B : E ≃L[ℝ] E) (C : E →L[ℝ] E) (u : E) (hu : ‖u‖ = 1)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hc : ∀ w, form C (B w) = ‖w‖^2-2*⟪u,w⟫^2) (x : E) :
    form C x < 0 ↔ ∃ r : E, ∃ a : ℝ, a ≠ 0 ∧ row B u p ε r = a • x := by
  constructor
  · intro h
    let w := B.symm x
    let a := Real.sqrt p / ⟪u,w⟫
    have hw : B w = x := B.apply_symm_apply _
    rw [← hw,hc] at h
    have hd : ⟪u,w⟫ ≠ 0 := by intro hz; rw [hz] at h; nlinarith [sq_nonneg ‖w‖]
    have ha : a ≠ 0 := div_ne_zero (by positivity) hd
    have h0 : ⟪u,a • centre u w⟫ = 0 := by
      rw [centre,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hu]; ring
    have hn : ‖a • centre u w‖^2 < p := by
      have he : ‖centre u w‖^2 = ‖w‖^2-⟪u,w⟫^2 := by
        rw [centre,norm_sub_sq_real,real_inner_smul_right,real_inner_comm u w,norm_smul,hu,
          Real.norm_eq_abs,mul_one,sq_abs]; ring
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,he,show a = _ from rfl,div_pow,
        Real.sq_sqrt hp.le,div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_ne_zero hd)]
      exact mul_lt_mul_of_pos_left (by linarith) hp
    obtain ⟨r,hr⟩ := normal_onto hp hε h0 hn
    refine ⟨r,a,ha,?_⟩
    rw [row,hr,centre,smul_sub,smul_smul,show a*⟪u,w⟫ = Real.sqrt p from div_mul_cancel₀ _ hd,
      sub_add_cancel,map_smul,hw]
  · rintro ⟨r,a,ha,he⟩
    obtain ⟨hz,hn⟩ := normal_mem hu hp hε r
    have h : form C (row B u p ε r) < 0 := by
      rw [row,hc,norm_add_sq_real,inner_add_right,real_inner_smul_right,real_inner_comm u,
        hz,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,norm_smul,Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hp),hu]
      nlinarith [Real.sq_sqrt hp.le]
    rw [he,scale] at h
    exact neg_of_mul_neg_right h (sq_nonneg _)


/-- Normalised trace written as a sum over the rows of the window. -/
def window {m : ℕ} (K : E →L[ℝ] E) (p : ℝ) (y : Fin m → E) :=
  p * (∑ i, form K (y i)) / (∑ i, ‖y i‖^2)

theorem window_cap (B : E ≃L[ℝ] E) (C K : E →L[ℝ] E) (u : E) (hu : ‖u‖ = 1)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hc : ∀ w, form C (B w) = ‖w‖^2-2*⟪u,w⟫^2)
    (m : ℕ) (hm : 0 < m) :
    IsLUB (range (fun r : Fin m → E => window K p (fun i => row B u p ε (r i))))
      (p * cap C K) := by
  let f := row B u p ε
  have h (r : E) : form C (f r) < 0 :=
    (directions B C u hu hp hε hc _).mpr ⟨r,1,one_ne_zero,(one_smul ℝ _).symm⟩
  have strict : ∃ y, form C y < 0 := ⟨_,h 0⟩
  have hn (r : E) : 0 < ‖f r‖^2 := by
    have hz : f r ≠ 0 := by
      intro hz
      have := h r
      rw [hz] at this
      simp [form] at this
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  constructor
  · rintro _ ⟨r,rfl⟩
    have hd := Finset.sum_pos (s := Finset.univ) (fun i _ => hn (r i))
      (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨⟨0,hm⟩, Finset.mem_univ _⟩)
    change window K p (fun i => f (r i)) ≤ _
    rw [window,div_le_iff₀ hd,mul_assoc,Finset.mul_sum _ _ (cap C K)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i _ => homogeneous C K strict _ (h (r i)).le)) hp.le
  · intro b hb
    have single (r : E) : p * form K (f r) ≤ b * ‖f r‖^2 := by
      have h₁ : window K p (fun _ : Fin m => f r) ≤ b := hb ⟨fun _ => r,rfl⟩
      simp only [window,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ (mul_pos hm' (hn r))] at h₁
      apply le_of_mul_le_mul_left _ hm'
      linarith
    have hall (x : E) (hx : form C x < 0) : p*form K x - b*‖x‖^2 ≤ 0 := by
      obtain ⟨r,a,ha,hr⟩ := (directions B C u hu hp hε hc x).mp hx
      have hs := single r
      unfold f at hs
      rw [hr,scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hs
      apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero ha)
      linarith
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := (attained C K strict).1
    have he' := closure_bound C strict (fun x => p*form K x-b*‖x‖^2)
      (by unfold form; fun_prop) hall z hz'
    rw [show ‖z‖ = 1 by simpa using hz, he, one_pow,mul_one] at he'
    exact sub_nonpos.mp he'

open Matrix
/-- The trace of the scaled sample Gram times the contrast, in coordinates. -/
theorem window_trace {m n : ℕ} (p : ℝ) (Y : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    let y := fun i => (EuclideanSpace.equiv (Fin n) ℝ).symm (Y i)
    let T := (Matrix.toEuclideanLin K).toContinuousLinearMap
    (((p / (∑ i, ‖y i‖^2)) • (Yᵀ * Y)) * K).trace = window T p y := by
  intro y T
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.mul_assoc,trace_mul_comm,window]
  have h : (Y * K * Yᵀ).trace = ∑ i, form T (y i) := by
    rw [trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_assoc,Matrix.mul_apply]
    change _ = ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (K *ᵥ Y i),y i⟫
    simp [EuclideanSpace.inner_eq_star_dotProduct, y, dotProduct, Matrix.mul_apply, mulVec]
  rw [h]
  ring
end
end GaussianComparison.Quant.Cone
