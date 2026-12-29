/-
Paper V, `app:cavity`: the overlaps of the cavity system follow the tree (continued).

Everything here is proved.
-/
import GaussianComparison.Cascade.CavD

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

section Sk

variable [hB : Fact B.OK]

/-! ### The skew part of the overlap -/

/-- The entries of the outer variable. -/
def svB (B : CavB k m) (r p : ℕ) {I : Type} (α : Fin p × Fin k) (x : Branch (I → ℝ) r × (Fin p → Fin m)) : ℝ := B.V (x.2 α.1) α.2

/-- The coefficients of the retained field. -/
def TtB (B : CavB k m) (r p : ℕ) (j : ℕ) (α β : Fin p × Fin k) : ℝ := if α = β then -B.lam * √B.α * √(B.c * inc r j) else 0

lemma GmS_Gam {I : Type} (x y : Branch (I → ℝ) r × (Fin p → Fin m)) : GmS (svB B r p) x y = Gam B x.2 y.2 := rfl

lemma bEv_sh {I : Type} [Fintype I] [DecidableEq I] (ω : Branch (I → ℝ) r) (φ : ℕ → I → ℝ) (j : Fin (r + 1)) (i₀ : I) (t : ℝ) :
    bEv (Cascade.sh j (Pi.single i₀ (1 : ℝ)) t ω) (fun l => toF (φ l)) = bEv ω (fun l => toF (φ l)) + t * φ j i₀ := by
  rw [bEv_toF, bEv_toF]
  have h : ∀ l : Fin (r + 1), ∑ i, Cascade.sh j (Pi.single i₀ (1 : ℝ)) t ω l i * φ l i = ∑ i, ω l i * φ l i + if l = j then t * φ j i₀ else 0 := fun l => by
    unfold Cascade.sh
    by_cases hl : l = j
    · subst hl
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, if_true]
      congr 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [Pi.single_apply, hi]
      · simp
    · simp only [Function.update_of_ne hl, if_neg hl, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The bound for the skew part. -/
def thB (B : CavB k m) (r p : ℕ) : ℝ := 5 * √k * ((B.lam ^ 2 * B.α * B.c * p) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ))

lemma skew_B (hr : 1 ≤ r) (hp : 0 < p) :
    ∫ q, frob (skewPart (Gam B q.1.2 q.2.2)) (skewPart (Gam B q.1.2 q.2.2)) ∂P2 B r T z s p ≤ thB B r p := by
  classical
  have := muP_prob (B := B) hB.out.hV p
  have hα := hB.out.hα; have hlam := hB.out.hlam; have hc := hB.out.hc.1
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hμ : 0 < B.lam ^ 2 * B.α * B.c := by positivity
  have hsk : ∀ c c' : Fin p → Fin m, |frob (skewPart (Gam B c c')) (skewPart (Gam B c c'))| ≤ k ^ 2 := fun c c' => by
    have e : ∀ a b, |skewPart (Gam B c c') a b * skewPart (Gam B c c') a b| ≤ 1 := fun a b => by
      have h1 := Gam_abs (B := B) hp c c' a b; have h2 := Gam_abs (B := B) hp c c' b a
      have h3 : |skewPart (Gam B c c') a b| ≤ 1 := by
        simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [abs_mul]; exact mul_le_one₀ h3 (abs_nonneg _) h3
    unfold frob
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, (1 : ℝ) := Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => e a b)
      _ = _ := by simp; ring
  obtain ⟨i1, h1⟩ := PP_tree (B := B) (T := T) (z := z) (s := s) hr (F := fun _ c c' => frob (skewPart (Gam B c c')) (skewPart (Gam B c c'))) (A := k ^ 2) fun _ c c' => hsk c c'
  rw [h1]
  have key : ∀ x, pairB (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) (fun l a b => frob (skewPart (Gam B a.2 b.2)) (skewPart (Gam B a.2 b.2))) ≤ thB B r p := fun x => by
    obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
    have hsB : ∀ x : Branch (CI k p T → ℝ) r × (Fin p → Fin m), ∑ α, svB B r p α x ^ 2 ≤ p * 1 := fun x => by
      rw [Fintype.sum_prod_type]
      calc _ ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            have := hB.out.hU (x.2 j)
            refine le_trans (le_of_eq ?_) this
            exact Finset.sum_congr rfl fun a _ => by unfold svB; ring
        _ = _ := by simp
    have hsm : ∀ α, Measurable (svB B r p (I := CI k p T) α) := fun α => (measurable_of_countable fun c : Fin p → Fin m => B.V (c α.1) α.2).comp measurable_snd
    have g1 := skew_le_thermal hK expMom_Pg (muP_ne (B := B)) (B := p * 1) (by positivity) hsm hsB
    have g2 := skew_thermal_bound hK expMom_Pg (muP_ne (B := B)) one_pos hp hsm hsB
      (v := fun _ α => Pi.single (Sum.inl α) (1 : ℝ)) (gl := fun _ α z => z (Sum.inl α)) (Tt := TtB B r p)
      (fun j _ α => ibpDir_gauss _) (fun j γ => continuous_apply _) (fun j γ z => norm_le_pi_norm z _)
      (fun j γ α z t => by simp [Pi.single_apply])
      (fun j _ α => by
        intro ω c
        have e : (fun t => B.H r T z s x (sh j (Pi.single (Sum.inl α) (1 : ℝ)) t (ω, c).1) (ω, c).2) = fun t => B.H r T z s x ω c + t * Hp (TtB B r p) (svB B r p) j α (ω, c) := by
          funext t
          have e1 : Hp (TtB B r p) (svB B r p) j α (ω, c) = B.wf r T z c j (.inl α) := by
            simp only [Hp, TtB, svB, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, CavB.wf]
          rw [e1]
          unfold CavB.H
          rw [add_assoc _ _ (t * _)]
          congr 1
          exact bEv_sh ω (B.wf r T z c) j (.inl α) t
        rw [e]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Hp (TtB B r p) (svB B r p) j α (ω, c))).const_add (B.H r T z s x ω c))
      (fun j _ α γ ω c => hasDerivAt_const (0 : ℝ) (B.V (c γ.1) γ.2)) hμ
      (fun j hj hjr w => by
        have e : ∀ κ, ∑ γ, w γ * TtB B r p j γ κ = w κ * (-B.lam * √B.α * √(B.c * inc r j)) := fun κ => by
          simp only [TtB, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp only [e, mul_pow, neg_sq, Real.sq_sqrt hα.le, Real.sq_sqrt (mul_nonneg hc.le (inc_nonneg r j))]
        rw [← Finset.sum_mul]
        have : inc r j = dl r := by unfold inc; rw [if_neg (by omega)]
        rw [this]; exact le_of_eq (by ring))
      (fun j α β => by unfold TtB; simp only [eq_comm])
    refine (g1.trans g2).trans (le_of_eq ?_)
    unfold thB; ring_nf
  have := integral_mono i1 (integrable_const (thB B r p)) key
  simpa using this

/-! ### The kernels and the overlaps -/

/-- The square of a coordinate, normalised. -/
def fsq (B : CavB k m) (d : Dir k) (ν : Fin m → ℝ) : ℝ := √(1 - (∑ x, ν x * (B.V x ⬝ᵥ dirV d) ^ 2) / B.CK)

/-- The quadratic form of the overlap. -/
def qGam (B : CavB k m) (d : Dir k) (c c' : Fin p → Fin m) : ℝ := (p : ℝ)⁻¹ * ∑ j, (B.V (c j) ⬝ᵥ dirV d) * (B.V (c' j) ⬝ᵥ dirV d)

/-- Averages over the coordinates and the type. -/
lemma avg_typ (hp : 0 < p) (c : Fin p → Fin m) (g : Fin m → ℝ) : (p : ℝ)⁻¹ * ∑ j, g (c j) = ∑ x, typ c x * g x := by
  have h1 : ∑ j, g (c j) = ∑ x, ∑ j, if c j = x then g x else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by simp
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, typ]; ring

lemma feat_none (hp : 0 < p) (d : Dir k) (c : Fin p → Fin m) : B.feat d c none = fsq B d (typ c) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hC := hB.out.CK0
  unfold CavB.feat fsq
  rw [← avg_typ hp c fun x => (B.V x ⬝ᵥ dirV d) ^ 2]
  congr 2; field_simp

/-- The kernel is an affine function of the quadratic form, up to the type. -/
lemma Kr_qGam (hp : 0 < p) (d : Dir k) (c c' : Fin p → Fin m) : qGam B d c c' = B.CK * (B.Kr d c c' - fsq B d (typ c) * fsq B d (typ c')) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hC := hB.out.CK0
  have h := Real.mul_self_sqrt (mul_pos hp' hC).le
  unfold CavB.Kr
  rw [Fintype.sum_option, feat_none hp, feat_none hp, add_sub_cancel_left]
  simp only [CavB.feat]
  unfold qGam
  have e : ∀ j, (B.V (c j) ⬝ᵥ dirV d) / √(p * B.CK) * ((B.V (c' j) ⬝ᵥ dirV d) / √(p * B.CK)) = ((B.V (c j) ⬝ᵥ dirV d) * (B.V (c' j) ⬝ᵥ dirV d)) * (p * B.CK)⁻¹ := fun j => by
    rw [div_mul_div_comm, h, div_eq_mul_inv]
  simp only [e, ← Finset.sum_mul]
  field_simp

lemma fsq_facts (d : Dir k) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) : 0 ≤ fsq B d ν ∧ fsq B d ν ≤ 1 ∧ 1 / 2 ≤ fsq B d ν ^ 2 ∧ fsq B d ν ^ 2 = 1 - (∑ x, ν x * (B.V x ⬝ᵥ dirV d) ^ 2) / B.CK := by
  have hC := hB.out.CK0
  have h0 : 0 ≤ (∑ x, ν x * (B.V x ⬝ᵥ dirV d) ^ 2) / B.CK := div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hν.1 x) (sq_nonneg _)) hC.le
  have h1 : (∑ x, ν x * (B.V x ⬝ᵥ dirV d) ^ 2) / B.CK ≤ 1 / 2 := by
    rw [div_le_iff₀ hC]
    calc _ ≤ ∑ x, ν x * (B.CK / 2) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by have := hB.out.CK2 x d; linarith) (hν.1 x)
      _ = _ := by rw [← Finset.sum_mul, hν.2]; ring
  have h2 : fsq B d ν ^ 2 = 1 - (∑ x, ν x * (B.V x ⬝ᵥ dirV d) ^ 2) / B.CK := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt_nonneg _, ?_, by rw [h2]; linarith, h2⟩
  unfold fsq; exact Real.sqrt_le_one.2 (by linarith)

lemma fsq_near (d : Dir k) {ν ν' : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) (hν' : ν' ∈ stdSimplex ℝ (Fin m)) : |fsq B d ν - fsq B d ν'| ≤ ∑ x, |ν x - ν' x| := by
  have hC := hB.out.CK0
  obtain ⟨a1, a2, a3, a4⟩ := fsq_facts (B := B) d hν
  obtain ⟨b1, b2, b3, b4⟩ := fsq_facts (B := B) d hν'
  set u := fsq B d ν; set w := fsq B d ν'
  have h1 : |u ^ 2 - w ^ 2| ≤ 1 / 2 * ∑ x, |ν x - ν' x| := by
    have e : u ^ 2 - w ^ 2 = ∑ x, (ν' x - ν x) * ((B.V x ⬝ᵥ dirV d) ^ 2 / B.CK) := by
      rw [a4, b4]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_div, mul_div_assoc]; ring
    rw [e, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_sub_comm, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hC]; have := hB.out.CK2 x d; linarith
  have h2 : 1 / 2 ≤ u + w := by nlinarith
  have h3 : |u - w| * (u + w) ≤ 1 / 2 * ∑ x, |ν x - ν' x| := by
    have e : |u - w| * (u + w) = |u ^ 2 - w ^ 2| := by
      rw [show u ^ 2 - w ^ 2 = (u - w) * (u + w) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u + w)]
    rw [e]; exact h1
  nlinarith [abs_nonneg (u - w)]

lemma typ_simplex (hp : 0 < p) (c : Fin p → Fin m) : typ c ∈ stdSimplex ℝ (Fin m) := by
  refine ⟨fun x => (typ_mem c x).1, ?_⟩
  exact sum_typ hp c

/-- The entries of the overlap from the quadratic forms and the skew part. -/
lemma qGam_diag (c c' : Fin p → Fin m) (a : Fin k) : qGam B (a, a) c c' = Gam B c c' a a := by
  simp [qGam, Gam, dirV, dotProduct_add]

lemma qGam_off (c c' : Fin p → Fin m) {a b : Fin k} (h : a ≠ b) :
    Gam B c c' a b = (qGam B (a, b) c c' - qGam B (a, a) c c' - qGam B (b, b) c c') / 2 + skewPart (Gam B c c') a b := by
  rw [qGam_diag, qGam_diag]
  simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  have e : qGam B (a, b) c c' = Gam B c c' a a + Gam B c c' b b + Gam B c c' a b + Gam B c c' b a := by
    simp only [qGam, Gam, Matrix.of_apply, dirV, h, if_false, dotProduct_add, dotProduct_single, mul_one]
    rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]; ring

/-! ### The overlaps are functions of the depth -/

/-- The mean type. -/
def nuB (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (x : Fin m) : ℝ := ∫ ω, ∫ c, typ c.2 x ∂Gs B r T z s p ω ∂PO B T p

lemma typ_abs (c : Fin p → Fin m) (x : Fin m) : |typ c x| ≤ 1 := abs_le.2 ⟨by linarith [(typ_mem c x).1], (typ_mem c x).2⟩

lemma nuB_P2 (hr : 1 ≤ r) (x : Fin m) : nuB B r T z s p x = ∫ q, typ q.1.2 x ∂P2 B r T z s p := (PP_one hr (F := fun c : Cf r p m => typ c.2 x) fun c => typ_abs c.2 x).symm

lemma nuB_simplex (hr : 1 ≤ r) (hp : 0 < p) : nuB B r T z s p ∈ stdSimplex ℝ (Fin m) := by
  refine ⟨fun x => integral_nonneg fun ω => integral_nonneg fun c => (typ_mem c.2 x).1, ?_⟩
  simp only [nuB_P2 hr]
  rw [← integral_finsetSum _ fun x _ => bdd_int fun q : Cf r p m × Cf r p m => typ_abs q.1.2 x]
  simp [sum_typ hp]

/-- The deviation of the type, for either replica. -/
lemma eT_P2 (hr : 1 ≤ r) {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) : (∫ q, ∑ x, |typ q.1.2 x - νb x| ∂P2 B r T z s p = ∫ ω, eTI B r T z s p νb ω ∂PO B T p) ∧
    ∫ q, ∑ x, |typ q.2.2 x - νb x| ∂P2 B r T z s p = ∫ ω, eTI B r T z s p νb ω ∂PO B T p :=
  ⟨PP_one hr (F := fun c : Cf r p m => ∑ x, |typ c.2 x - νb x|) fun c => eTI_bd hν c.2, PP_two hr (F := fun c : Cf r p m => ∑ x, |typ c.2 x - νb x|) fun c => eTI_bd hν c.2⟩

lemma simplex_01 {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) (a : Fin m) : 0 ≤ ν a ∧ ν a ≤ 1 :=
  ⟨hν.1 a, by rw [← hν.2]; exact Finset.single_le_sum (f := ν) (fun x _ => hν.1 x) (mem_univ a)⟩

/-- **The quadratic forms of the overlap** are functions of the depth, up to a small error. -/
lemma q_small (hr : 1 ≤ r) (hp : 0 < p) (d : Dir k) {e1 e2 : ℝ} (h1 : dl r * ∑ l ∈ range (r + 1), condVarK (PO B T p) (Gs B r T z s p) (fun _ => B.Kr d) l ≤ e1)
    (h2 : ∫ ω, eTI B r T z s p (nuB B r T z s p) ω ∂PO B T p ≤ e2) :
    ∃ g : ℕ → ℝ, ∫ q, |qGam B d q.1.2 q.2.2 - g (meet q.1.1 q.2.1)| ∂P2 B r T z s p ≤ B.CK * (√e1 + 2 * e2) := by
  have hC := hB.out.CK0
  have hν := nuB_simplex (B := B) (T := T) (z := z) (s := s) hr hp
  set ν := nuB B r T z s p
  set κ := κl B r T z s p (B.Kr d)
  set f := fsq B d ν
  obtain ⟨f0, f1, -, -⟩ := fsq_facts (B := B) d hν
  refine ⟨fun l => B.CK * (κ l - f * f), ?_⟩
  have bK := fun c c' : Fin p → Fin m => Kr_abs hB.out d hp c c'
  set Dk := ∑ l ∈ range (r + 1), |κ l|
  have bk : ∀ q : Cf r p m × Cf r p m, |κ (meet q.1.1 q.2.1)| ≤ Dk := fun q =>
    Finset.single_le_sum (f := fun l => |κ l|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le q.1.1 q.2.1)))
  have b1 : ∀ q : Cf r p m × Cf r p m, |B.Kr d q.1.2 q.2.2 - κ (meet q.1.1 q.2.1)| ≤ 1 + Dk := fun q => (abs_sub _ _).trans (add_le_add (bK _ _) (bk q))
  have h3 : ∫ q, |B.Kr d q.1.2 q.2.2 - κ (meet q.1.1 q.2.1)| ∂P2 B r T z s p ≤ √e1 := by
    refine (PP_l1 b1).trans (Real.sqrt_le_sqrt ?_)
    rw [PP_condVar hr bK]; exact h1
  obtain ⟨t1, t2⟩ := eT_P2 (B := B) (T := T) (z := z) (s := s) (p := p) hr (simplex_01 hν)
  have i1 : Integrable (fun q : Cf r p m × Cf r p m => |B.Kr d q.1.2 q.2.2 - κ (meet q.1.1 q.2.1)|) (P2 B r T z s p) := bdd_int fun q => by rw [abs_abs]; exact b1 q
  have i2 : Integrable (fun q : Cf r p m × Cf r p m => ∑ x, |typ q.1.2 x - ν x|) (P2 B r T z s p) := bdd_int fun q => eTI_bd (simplex_01 hν) q.1.2
  have i3 : Integrable (fun q : Cf r p m × Cf r p m => ∑ x, |typ q.2.2 x - ν x|) (P2 B r T z s p) := bdd_int fun q => eTI_bd (simplex_01 hν) q.2.2
  have i4 := ((i1.add (i2.add i3)).const_mul B.CK)
  have h4 : ∫ q : Cf r p m × Cf r p m, B.CK * (|B.Kr d q.1.2 q.2.2 - κ (meet q.1.1 q.2.1)| + (∑ x, |typ q.1.2 x - ν x| + ∑ x, |typ q.2.2 x - ν x|)) ∂P2 B r T z s p ≤ B.CK * (√e1 + 2 * e2) := by
    rw [integral_const_mul]
    have e0 := integral_add i1 (i2.add i3)
    have e00 := integral_add i2 i3
    simp only [Pi.add_apply] at e0
    rw [e0, e00, t1, t2]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  refine (integral_mono_of_nonneg (Eventually.of_forall fun q => abs_nonneg _) i4 (Eventually.of_forall fun q => ?_)).trans h4
  simp only [Pi.add_apply]
  rw [Kr_qGam hp, ← mul_sub, abs_mul, abs_of_pos hC]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hc := typ_simplex hp q.1.2; have hc' := typ_simplex hp q.2.2
  obtain ⟨g0, g1, -, -⟩ := fsq_facts (B := B) d hc
  have n1 := fsq_near (B := B) d hc hν; have n2 := fsq_near (B := B) d hc' hν
  have e : B.Kr d q.1.2 q.2.2 - fsq B d (typ q.1.2) * fsq B d (typ q.2.2) - (κ (meet q.1.1 q.2.1) - f * f) =
      (B.Kr d q.1.2 q.2.2 - κ (meet q.1.1 q.2.1)) - (fsq B d (typ q.1.2) * (fsq B d (typ q.2.2) - f) + f * (fsq B d (typ q.1.2) - f)) := by ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg g0, abs_of_nonneg f0, add_comm]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) f1).trans n1) ((mul_le_of_le_one_left (abs_nonneg _) g1).trans n2)

/-- The level averages of the overlap. -/
def rhB (B : CavB k m) [hB : Fact B.OK] (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (l : ℕ) : KM k :=
  Matrix.of fun a b => κl B r T z s p (fun c c' => Gam B c c' a b) l

/-- **The overlaps are functions of the depth**, up to a small error. -/
theorem Gam_small (hr : 1 ≤ r) (hp : 0 < p) {e1 e2 : ℝ} (h1 : ∀ d : Dir k, dl r * ∑ l ∈ range (r + 1), condVarK (PO B T p) (Gs B r T z s p) (fun _ => B.Kr d) l ≤ e1)
    (h2 : ∫ ω, eTI B r T z s p (nuB B r T z s p) ω ∂PO B T p ≤ e2) (a b : Fin k) :
    ∫ q, |Gam B q.1.2 q.2.2 a b - rhB B r T z s p (meet q.1.1 q.2.1) a b| ∂P2 B r T z s p ≤ 2 * (2 * (B.CK * (√e1 + 2 * e2)) + √(thB B r p)) := by
  have hC := hB.out.CK0
  have bG : ∀ c c' : Fin p → Fin m, |Gam B c c' a b| ≤ 1 := fun c c' => Gam_abs hp c c' a b
  set e := B.CK * (√e1 + 2 * e2)
  have iq : ∀ (d : Dir k) (g : ℕ → ℝ), Integrable (fun q : Cf r p m × Cf r p m => |qGam B d q.1.2 q.2.2 - g (meet q.1.1 q.2.1)|) (P2 B r T z s p) := fun d g => by
    have : Finite (Fin p → Fin m) := inferInstance
    have := Fintype.ofFinite (Fin p → Fin m)
    refine bdd_int (A := (∑ c : Fin p → Fin m, ∑ c' : Fin p → Fin m, |qGam B d c c'|) + ∑ l ∈ range (r + 1), |g l|) fun q => ?_
    rw [abs_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ (Finset.single_le_sum (f := fun l => |g l|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le q.1.1 q.2.1)))))
    exact (Finset.single_le_sum (f := fun c' => |qGam B d q.1.2 c'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q.2.2)).trans
      (Finset.single_le_sum (f := fun c => ∑ c', |qGam B d c c'|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ q.1.2))
  have he : 0 ≤ e := by
    obtain ⟨g, hg⟩ := q_small hr hp (a, a) (h1 (a, a)) h2
    exact (integral_nonneg fun q => abs_nonneg _).trans hg
  by_cases hab : a = b
  · subst hab
    obtain ⟨g, hg⟩ := q_small hr hp (a, a) (h1 (a, a)) h2
    simp only [qGam_diag] at hg
    refine (PP_best hr bG g).trans (mul_le_mul_of_nonneg_left (hg.trans ?_) zero_le_two)
    have := Real.sqrt_nonneg (thB B r p); linarith
  · obtain ⟨g1, h3⟩ := q_small hr hp (a, b) (h1 (a, b)) h2
    obtain ⟨g2, h4⟩ := q_small hr hp (a, a) (h1 (a, a)) h2
    obtain ⟨g3, h5⟩ := q_small hr hp (b, b) (h1 (b, b)) h2
    refine (PP_best hr bG fun l => (g1 l - g2 l - g3 l) / 2).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    -- the skew part
    have bS : ∀ q : Cf r p m × Cf r p m, |skewPart (Gam B q.1.2 q.2.2) a b| ≤ 1 := fun q => by
      have h1 := Gam_abs (B := B) hp q.1.2 q.2.2 a b; have h2 := Gam_abs (B := B) hp q.1.2 q.2.2 b a
      simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hS : ∫ q, |skewPart (Gam B q.1.2 q.2.2) a b| ∂P2 B r T z s p ≤ √(thB B r p) := by
      refine (PP_l1 (F := fun q => skewPart (Gam B q.1.2 q.2.2) a b) bS).trans (Real.sqrt_le_sqrt (le_trans ?_ (skew_B (B := B) (T := T) (z := z) (s := s) hr hp)))
      refine integral_mono (bdd_int (A := 1) fun q => ?_) (bdd_int (A := ∑ a : Fin k, ∑ b : Fin k, (1 : ℝ)) fun q => ?_) fun q => ?_
      · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bS q)
      · unfold frob
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        have h1 := Gam_abs (B := B) hp q.1.2 q.2.2 i j; have h2 := Gam_abs (B := B) hp q.1.2 q.2.2 j i
        have h3 : |skewPart (Gam B q.1.2 q.2.2) i j| ≤ 1 := by
          simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        rw [abs_mul]; exact mul_le_one₀ h3 (abs_nonneg _) h3
      · unfold frob
        rw [pow_two]
        exact (Finset.single_le_sum (f := fun j => skewPart (Gam B q.1.2 q.2.2) a j * skewPart (Gam B q.1.2 q.2.2) a j) (fun _ _ => mul_self_nonneg _) (mem_univ b)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, skewPart (Gam B q.1.2 q.2.2) i j * skewPart (Gam B q.1.2 q.2.2) i j) (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ a))
    have iS : Integrable (fun q : Cf r p m × Cf r p m => |skewPart (Gam B q.1.2 q.2.2) a b|) (P2 B r T z s p) := bdd_int fun q => by rw [abs_abs]; exact bS q
    have i5 := ((iq (a, b) g1).add ((iq (a, a) g2).add (iq (b, b) g3))).add iS
    have h6 : ∫ q : Cf r p m × Cf r p m, (|qGam B (a, b) q.1.2 q.2.2 - g1 (meet q.1.1 q.2.1)| + (|qGam B (a, a) q.1.2 q.2.2 - g2 (meet q.1.1 q.2.1)| + |qGam B (b, b) q.1.2 q.2.2 - g3 (meet q.1.1 q.2.1)|)) ∂P2 B r T z s p ≤ 3 * e := by
      have e0 := integral_add (iq (a, b) g1) ((iq (a, a) g2).add (iq (b, b) g3))
      have e00 := integral_add (iq (a, a) g2) (iq (b, b) g3)
      simp only [Pi.add_apply] at e0
      rw [e0, e00]; linarith
    have i6 : Integrable (fun q : Cf r p m × Cf r p m => (|qGam B (a, b) q.1.2 q.2.2 - g1 (meet q.1.1 q.2.1)| + (|qGam B (a, a) q.1.2 q.2.2 - g2 (meet q.1.1 q.2.1)| + |qGam B (b, b) q.1.2 q.2.2 - g3 (meet q.1.1 q.2.1)|)) / 2) (P2 B r T z s p) :=
      ((iq (a, b) g1).add ((iq (a, a) g2).add (iq (b, b) g3))).div_const 2
    refine (integral_mono_of_nonneg (Eventually.of_forall fun q => abs_nonneg _) (i6.add iS) (Eventually.of_forall fun q => ?_)).trans ?_
    · simp only [Pi.add_apply]
      rw [qGam_off _ _ hab]
      have e : (qGam B (a, b) q.1.2 q.2.2 - qGam B (a, a) q.1.2 q.2.2 - qGam B (b, b) q.1.2 q.2.2) / 2 + skewPart (Gam B q.1.2 q.2.2) a b -
          (g1 (meet q.1.1 q.2.1) - g2 (meet q.1.1 q.2.1) - g3 (meet q.1.1 q.2.1)) / 2 =
          ((qGam B (a, b) q.1.2 q.2.2 - g1 (meet q.1.1 q.2.1)) - ((qGam B (a, a) q.1.2 q.2.2 - g2 (meet q.1.1 q.2.1)) + (qGam B (b, b) q.1.2 q.2.2 - g3 (meet q.1.1 q.2.1)))) / 2 +
            skewPart (Gam B q.1.2 q.2.2) a b := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))) zero_le_two
    · have e0 := integral_add i6 iS
      simp only [Pi.add_apply] at e0 ⊢
      rw [e0, integral_div]
      linarith

end Sk

end GaussianComparison.Cascade.Cav
