/-
Paper V, `app:cavity`, `lem:cavconc`: the perturbation fields concentrate.

`Dz i` is the derivative of the exponent in the parameter `z_i`, divided by its size `cf i`: the frequency `ν̂_x(R)`, or the field
`Y_e`. By the exponential sandwich, `E⟨|Dz_i − E⟨Dz_i⟩|⟩` is bounded by a second difference of the free energy in `z_i` and by its
fluctuations (`field_dev`).

Everything here is proved.
-/
import GaussianComparison.Cascade.CavConc

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Deviations from the mean -/

section Gen

variable {Ω C : Type} [MeasurableSpace Ω] [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Ω → Measure C} [∀ ω, IsZeroOrProbabilityMeasure (G ω)]

/-- `E⟨|Y − E⟨Y⟩|⟩ ≤ 2 E A` if `⟨|Y − c'|⟩ ≤ A`. -/
lemma gen_dev (mG : Measurable G) (hp : ∀ᵐ ω ∂P, IsProbabilityMeasure (G ω)) {Y : Ω → C → ℝ} (mY : ∀ c, Measurable fun ω => Y ω c)
    {A : Ω → ℝ} (iA : Integrable A P) (c' : ℝ) (h : ∀ᵐ ω ∂P, Integrable (Y ω) (G ω) ∧ ∫ c, |Y ω c - c'| ∂G ω ≤ A ω) :
    Integrable (fun ω => ∫ c, |Y ω c - ∫ ω, ∫ c, Y ω c ∂G ω ∂P| ∂G ω) P ∧
    ∫ ω, ∫ c, |Y ω c - ∫ ω, ∫ c, Y ω c ∂G ω ∂P| ∂G ω ∂P ≤ 2 * ∫ ω, A ω ∂P := by
  set μ0 := ∫ ω, ∫ c, Y ω c ∂G ω ∂P
  have mg : ∀ x : ℝ, Measurable fun ω => ∫ c, |Y ω c - x| ∂G ω := fun x => meas_avg mG fun c => ((mY c).sub_const x).abs
  have mf : Measurable fun ω => ∫ c, Y ω c ∂G ω := meas_avg mG mY
  have ig : Integrable (fun ω => ∫ c, |Y ω c - c'| ∂G ω) P := iA.mono' (mg c').aestronglyMeasurable (h.mono fun ω hω => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]; exact hω.2)
  have hfg : ∀ᵐ ω ∂P, |∫ c, Y ω c ∂G ω - c'| ≤ ∫ c, |Y ω c - c'| ∂G ω := by
    filter_upwards [h, hp] with ω hω _
    have e : ∫ c, Y ω c ∂G ω - c' = ∫ c, (Y ω c - c') ∂G ω := by
      rw [integral_sub hω.1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]; exact abs_integral_le_integral_abs
  have ifc : Integrable (fun ω => ∫ c, Y ω c ∂G ω - c') P :=
    ig.mono' (mf.sub_const _).aestronglyMeasurable (hfg.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω)
  have hμ : |μ0 - c'| ≤ ∫ ω, ∫ c, |Y ω c - c'| ∂G ω ∂P := by
    have iff' : Integrable (fun ω => ∫ c, Y ω c ∂G ω) P :=
      (ifc.add (integrable_const c')).congr (Eventually.of_forall fun x => sub_add_cancel _ _)
    have e : μ0 - c' = ∫ ω, (∫ c, Y ω c ∂G ω - c') ∂P := by
      rw [integral_sub iff' (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]; exact abs_integral_le_integral_abs.trans (integral_mono_ae ifc.abs ig hfg)
  have hgA : ∫ ω, ∫ c, |Y ω c - c'| ∂G ω ∂P ≤ ∫ ω, A ω ∂P := integral_mono_ae ig iA (h.mono fun ω hω => hω.2)
  have hle : ∀ᵐ ω ∂P, ∫ c, |Y ω c - μ0| ∂G ω ≤ ∫ c, |Y ω c - c'| ∂G ω + |μ0 - c'| := by
    filter_upwards [h, hp] with ω hω _
    have i1 : Integrable (fun c => |Y ω c - c'|) (G ω) := (hω.1.sub (integrable_const _)).abs
    have e : ∫ c, (|Y ω c - c'| + |μ0 - c'|) ∂G ω = ∫ c, |Y ω c - c'| ∂G ω + |μ0 - c'| := by
      rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [← e]
    refine integral_mono (hω.1.sub (integrable_const _)).abs (i1.add (integrable_const _)) fun c => ?_
    have := abs_sub_le (Y ω c) c' μ0
    rwa [abs_sub_comm c' μ0] at this
  have i2 : Integrable (fun ω => ∫ c, |Y ω c - c'| ∂G ω + |μ0 - c'|) P := ig.add (integrable_const _)
  have i3 : Integrable (fun ω => ∫ c, |Y ω c - μ0| ∂G ω) P := i2.mono' (mg μ0).aestronglyMeasurable (hle.mono fun ω hω => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]; exact hω)
  refine ⟨i3, (integral_mono_ae i3 i2 hle).trans ?_⟩
  rw [integral_add ig (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

end Gen

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### The fields -/

/-- The indices of the parameters. -/
abbrev ZI (k m t : ℕ) := Fin m ⊕ (Dir k × Fin t)

/-- The disorder. -/
abbrev OX (k p : ℕ) {t : ℕ} (T : Fin t → DIdx) := (ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T)

/-- The configurations. -/
abbrev Cf (r p m : ℕ) := Leaf r × (Fin p → Fin m)

/-- The coefficients of `Y_e`. -/
def wY (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (e : Dir k × Fin t) {p : ℕ} (c : Fin p → Fin m) (l : ℕ) : CI k p T → ℝ
  | .inl _ => 0
  | .inr τ => if τ.1 = e then √(Jinc r (T τ.1.2).b0 l) * ∏ j, B.feat τ.1.1 c (τ.2 j) else 0

/-- The derivative of the exponent in `z_i`, up to its size. -/
def Dz (B : CavB k m) (T : Fin t → DIdx) (i : ZI k m t) (x : OX k p T) (c : Cf r p m) : ℝ :=
  match i with
  | .inl a => typ c.2 a
  | .inr e => YL (wY B r T e) x.2 c

/-- The size of the derivative. -/
def cf (k m t p : ℕ) : ZI k m t → ℝ
  | .inl _ => (p : ℝ) ^ (3 / 4 : ℝ)
  | .inr _ => CavB.tp p

/-- The Gibbs measure of the cavity system. -/
def Gs (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (x : OX k p T) : Measure (Cf r p m) :=
  GS (r := r) (muP p B.μ) (hBx B r z s x.1) (B.wf r T z) x.2

/-- The law of the disorder. -/
abbrev PO (B : CavB k m) (T : Fin t → DIdx) (p : ℕ) : Measure (OX k p T) := (B.Q p).prod (treeLaw (Pg (CI k p T)))

lemma wf_upd (e : Dir k × Fin t) (v : ℝ) (c : Fin p → Fin m) (l : ℕ) (i : CI k p T) :
    B.wf r T (Function.update z (.inr e) v) c l i = B.wf r T z c l i + CavB.tp p * (v - z (.inr e)) * wY B r T e c l i := by
  cases i with
  | inl q => simp [CavB.wf, wY]
  | inr τ =>
    simp only [CavB.wf, wY]
    by_cases h : τ.1 = e
    · subst h; simp; ring
    · rw [Function.update_of_ne (by simpa using h), if_neg h]; ring

lemma Dd_upd_r (e : Dir k × Fin t) (v : ℝ) (c : Fin p → Fin m) : B.Dd r (Function.update z (.inr e) v) c = B.Dd r z c := by
  simp [CavB.Dd]

lemma wf_upd_l (a : Fin m) (v : ℝ) : B.wf r T (Function.update z (.inl a) v) (p := p) = B.wf r T z := by
  funext c l i
  cases i <;> simp [CavB.wf]

lemma Dd_upd_l (a : Fin m) (v : ℝ) (c : Fin p → Fin m) :
    B.Dd r (Function.update z (.inl a) v) c = B.Dd r z c + (p : ℝ) ^ (3 / 4 : ℝ) * (v - z (.inl a)) * typ c a := by
  have : ∑ x, Function.update z (.inl a) v (.inl x) * typ c x = ∑ x, z (.inl x) * typ c x + (v - z (.inl a)) * typ c a := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · simp; ring
    · intro x _ hx; simp [Function.update_of_ne, hx]
    · simp
  simp only [CavB.Dd, this]; ring

/-- The exponent is affine in `z_i`. -/
lemma Hl_upd (i : ZI k m t) (v : ℝ) (x : OX k p T) (c : Cf r p m) :
    Hl (hBx B r (Function.update z i v) s x.1) (B.wf r T (Function.update z i v)) (br x.2.2 c.1) c.2 =
      Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2 + cf k m t p i * (v - z i) * Dz B T i x c := by
  cases i with
  | inl a => simp only [Hl, hBx, wf_upd_l, Dd_upd_l, cf, Dz]; ring
  | inr e =>
    have h1 : (bEv (br x.2.2 c.1) fun l => toF (B.wf r T (Function.update z (.inr e) v) c.2 l)) =
        (bEv (br x.2.2 c.1) fun l => toF (B.wf r T z c.2 l)) +
          CavB.tp p * (v - z (.inr e)) * bEv (br x.2.2 c.1) fun l => toF (wY B r T e c.2 l) := by
      simp only [bEv_toF, wf_upd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [Hl, hBx, Dd_upd_r, cf, Dz, YL, h1]; ring

lemma wf_wY_dot (e : Dir k × Fin t) (c c' : Fin p → Fin m) (l : ℕ) : ∑ i, B.wf r T z c l i * wY B r T e c' l i =
    CavB.tp p * z (.inr e) * (Jinc r (T e.2).b0 l * B.Kr e.1 c c' ^ (T e.2).a0) := by
  rw [Fintype.sum_sum_type]
  simp only [wY, mul_zero, Finset.sum_const_zero, zero_add, CavB.wf]
  rw [Fintype.sum_sigma, Finset.sum_eq_single e (fun e' _ he => by simp [he]) (by simp)]
  simp only [if_true]
  have h1 := Real.mul_self_sqrt (Jinc_nonneg r (T e.2).b0 l)
  calc _ = ∑ i : Fin (T e.2).a0 → Option (Fin p), CavB.tp p * z (.inr e) * (√(Jinc r (T e.2).b0 l) * √(Jinc r (T e.2).b0 l)) *
        ((∏ j, B.feat e.1 c (i j)) * ∏ j, B.feat e.1 c' (i j)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← Finset.mul_sum, tens_dot, h1, CavB.Kr]; ring

lemma wY_dot (e : Dir k × Fin t) (c c' : Fin p → Fin m) (l : ℕ) : ∑ i, wY B r T e c l i * wY B r T e c' l i =
    Jinc r (T e.2).b0 l * B.Kr e.1 c c' ^ (T e.2).a0 := by
  rw [Fintype.sum_sum_type]
  simp only [wY, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_sigma, Finset.sum_eq_single e (fun e' _ he => by simp [he]) (by simp)]
  simp only [if_true]
  have h1 := Real.mul_self_sqrt (Jinc_nonneg r (T e.2).b0 l)
  calc _ = ∑ i : Fin (T e.2).a0 → Option (Fin p), (√(Jinc r (T e.2).b0 l) * √(Jinc r (T e.2).b0 l)) *
        ((∏ j, B.feat e.1 c (i j)) * ∏ j, B.feat e.1 c' (i j)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← Finset.mul_sum, tens_dot, h1, CavB.Kr]

lemma Jhat_mem01 (γ γ' : Leaf r) : 0 ≤ Jhat γ γ' ∧ Jhat γ γ' ≤ 1 := by
  have h := meet_le γ γ'
  have hd := dl_pos r
  unfold Jhat
  refine ⟨by positivity, ?_⟩
  have h1 : ((r : ℝ) + 1) * dl r = 1 := by unfold dl; field_simp
  rw [← h1]
  exact mul_le_mul_of_nonneg_right (by have : (meet γ γ' : ℝ) ≤ r := by exact_mod_cast h
                                       linarith) hd.le

lemma cvl_Jinc {φ φ' : (Fin p → Fin m) → ℕ → CI k p T → ℝ} {A : (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {b0 : ℕ}
    (h : ∀ c c' l, ∑ i, φ c l i * φ' c' l i = Jinc r b0 l * A c c') (c c' : Cf r p m) :
    cvl r φ φ' c c' = Jhat c.1 c'.1 ^ b0 * A c.2 c'.2 := by
  unfold cvl
  rw [← Jhat_pow_eq, Finset.sum_mul, ← Finset.sum_range fun l => (if l ≤ meet c.1 c'.1 then Jinc r b0 l else 0) * A c.2 c'.2]
  exact Finset.sum_congr rfl fun l _ => by rw [h]; split_ifs <;> ring

/-! ### Concentration of the fields -/

section Main

variable [hB : Fact B.OK] (hr : 1 ≤ r)

instance (x : OX k p T) : IsZeroOrProbabilityMeasure (Gs B r T z s p x) := by unfold Gs; infer_instance

lemma typ_mem (c : Fin p → Fin m) (a : Fin m) : 0 ≤ typ c a ∧ typ c a ≤ 1 := by
  have h0 : ∀ a, 0 ≤ typ c a := fun a => by unfold typ; positivity
  refine ⟨h0 a, ?_⟩
  unfold typ
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg p)
  exact_mod_cast (Finset.card_le_univ _).trans (by simp)

lemma meas_Dz (i : ZI k m t) (c : Cf r p m) : Measurable fun x : OX k p T => Dz B T i x c := by
  cases i with
  | inl a => exact measurable_const
  | inr e => exact (meas_YL _ c).comp measurable_snd

lemma meas_Hx (hB : B.OK) (c : Cf r p m) : Measurable fun x : OX k p T => Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2 :=
  (((measurable_en hB s c.2).add_const _).comp measurable_fst).add ((meas_YL (B.wf r T z) c).comp measurable_snd)

lemma meas_Gs : Measurable (Gs B r T z s p) := by
  have m1 : Measurable fun x : OX k p T => treeMeas r x.2.1 (muP p B.μ) := (measurable_treeMeas _).comp measurable_snd.fst
  exact GI.measurable_tilted m1 fun c => meas_Hx hB.out c

include hr

/-- The good event. -/
lemma Gs_good : ∀ᵐ x ∂PO B T p,
    Integrable (fun c : Cf r p m => exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2)) (treeMeas r x.2.1 (muP p B.μ)) ∧
      0 < ∫ c : Cf r p m, exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2) ∂treeMeas r x.2.1 (muP p B.μ) := by
  have mt : Measurable fun x : OX k p T => treeMeas r x.2.1 (muP p B.μ) := (measurable_treeMeas _).comp measurable_snd.fst
  have mH := fun c : Cf r p m => meas_Hx (r := r) (T := T) (z := z) (s := s) hB.out c
  have ms : MeasurableSet {x : OX k p T | Integrable (fun c : Cf r p m => exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2))
      (treeMeas r x.2.1 (muP p B.μ)) ∧ 0 < ∫ c : Cf r p m, exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2) ∂treeMeas r x.2.1 (muP p B.μ)} := by
    have m2 : MeasurableSet {x : OX k p T | 0 < ∫ c : Cf r p m, exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2)
        ∂treeMeas r x.2.1 (muP p B.μ)} := measurableSet_lt measurable_const (GI.measurable_integral_exp mt mH)
    refine MeasurableSet.inter (s₁ := {x : OX k p T | Integrable (fun c : Cf r p m => exp (Hl (hBx B r z s x.1) (B.wf r T z)
      (br x.2.2 c.1) c.2)) (treeMeas r x.2.1 (muP p B.μ))}) ?_ m2
    have m1 := GI.measurable_lintegral_ctb mt fun c => ((mH c).exp).ennreal_ofReal
    have e : {x : OX k p T | Integrable (fun c : Cf r p m => exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2))
        (treeMeas r x.2.1 (muP p B.μ))} = {x | ∫⁻ c : Cf r p m, ENNReal.ofReal (exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2))
          ∂treeMeas r x.2.1 (muP p B.μ) < ⊤} := by
      ext x
      have e1 : ∀ c : Cf r p m, ‖exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2)‖ₑ =
          ENNReal.ofReal (exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2)) := fun c =>
        Real.enorm_of_nonneg (exp_pos _).le
      exact ⟨fun hx => by have := hx.2; simpa only [HasFiniteIntegral, e1, Set.mem_ofPred_eq] using this,
        fun hx => ⟨(measurable_of_countable _).aestronglyMeasurable, by simpa only [HasFiniteIntegral, e1, Set.mem_ofPred_eq] using hx⟩⟩
    rw [e]; exact m1 measurableSet_Iio
  refine (Measure.ae_prod_iff_ae_ae ms).2 (Eventually.of_forall fun x => ?_)
  exact (Hl_good (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (B.wf r T z)).2.mono fun y hy => ⟨hy.1, hy.2.1⟩

lemma Gs_prob : ∀ᵐ x ∂PO B T p, IsProbabilityMeasure (Gs B r T z s p x) :=
  (Gs_good hr).mono fun x hx => gibbsT_prob_of_good (H := Hl (hBx B r z s x.1) (B.wf r T z)) hx.1 hx.2

/-- **The fields concentrate**, up to a second difference of the free energy. -/
theorem field_dev {C : ℝ} (hp : 0 < p) (hs : SOK s p)
    (hC : ∀ {z : ZPar k m t}, Z3 z → Integrable (Fx B r T z s p) (B.Q p) ∧
      Integrable (fun q : OX k p T => |logZT (muP p B.μ) (B.H r T z s q.1) q.2 - Fe B r T z s p|) (PO B T p) ∧
      ∫ q : OX k p T, |logZT (muP p B.μ) (B.H r T z s q.1) q.2 - Fe B r T z s p| ∂PO B T p ≤ C * √p)
    (i : ZI k m t) {y : ℝ} (hy : 0 < y) (h0 : Z3 z) (h1 : Z3 (Function.update z i (z i + y))) (h2 : Z3 (Function.update z i (z i - y))) :
    ∫ x, ∫ c, |Dz B T i x c - ∫ x, ∫ c, Dz B T i x c ∂Gs B r T z s p x ∂PO B T p| ∂Gs B r T z s p x ∂PO B T p ≤
      2 * ((cf k m t p i * y)⁻¹ * (log 2 + (Fe B r T (Function.update z i (z i + y)) s p + Fe B r T (Function.update z i (z i - y)) s p -
        2 * Fe B r T z s p) / 2 + 4 * (C * √p))) := by
  have hcf : 0 < cf k m t p i := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    cases i <;> simp only [cf, CavB.tp] <;> positivity
  set u := cf k m t p i * y with hu
  have hu0 : 0 < u := mul_pos hcf hy
  set zp := Function.update z i (z i + y)
  set zm := Function.update z i (z i - y)
  set F0 := Fe B r T z s p
  set F1 := Fe B r T zp s p
  set F2 := Fe B r T zm s p
  obtain ⟨-, i0, j0⟩ := hC h0
  obtain ⟨-, i1, j1⟩ := hC h1
  obtain ⟨-, i2, j2⟩ := hC h2
  set f0 := fun q : OX k p T => |logZT (muP p B.μ) (B.H r T z s q.1) q.2 - F0|
  set f1 := fun q : OX k p T => |logZT (muP p B.μ) (B.H r T zp s q.1) q.2 - F1|
  set f2 := fun q : OX k p T => |logZT (muP p B.μ) (B.H r T zm s q.1) q.2 - F2|
  set c' := (F1 - F2) / (2 * u) with hc'
  have euc : u * c' = (F1 - F2) / 2 := by rw [hc']; field_simp
  have i3 : Integrable (fun q => log 2 + (F1 + F2 - 2 * F0) / 2 + f1 q) (PO B T p) := (integrable_const _).add i1
  have i4 : Integrable (fun q => log 2 + (F1 + F2 - 2 * F0) / 2 + f1 q + f2 q) (PO B T p) := i3.add i2
  have i5 : Integrable (fun q => log 2 + (F1 + F2 - 2 * F0) / 2 + f1 q + f2 q + 2 * f0 q) (PO B T p) := i4.add (i0.const_mul 2)
  have key := gen_dev (P := PO B T p) (G := Gs B r T z s p) meas_Gs (Gs_prob hr) (Y := Dz B T i) (meas_Dz i)
    (A := fun q => u⁻¹ * (log 2 + (F1 + F2 - 2 * F0) / 2 + f1 q + f2 q + 2 * f0 q)) (i5.const_mul _) c' (by
      filter_upwards [Gs_good (z := z) (s := s) (T := T) (p := p) (B := B) hr, Gs_good (z := zp) (s := s) (T := T) (p := p) (B := B) hr,
        Gs_good (z := zm) (s := s) (T := T) (p := p) (B := B) hr] with x g0 g1 g2
      have hν : treeMeas r x.2.1 (muP p B.μ) ≠ 0 := fun h0 => by
        have := g0.2; rw [h0, integral_zero_measure] at this; exact lt_irrefl _ this
      have ep : ∀ c : Cf r p m, Hl (hBx B r zp s x.1) (B.wf r T zp) (br x.2.2 c.1) c.2 =
          Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2 + u * Dz B T i x c := fun c => by
        rw [Hl_upd, add_sub_cancel_left]
      have em : ∀ c : Cf r p m, Hl (hBx B r zm s x.1) (B.wf r T zm) (br x.2.2 c.1) c.2 =
          Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2 - u * Dz B T i x c := fun c => by
        rw [Hl_upd]; simp only [hu]; ring
      have a1 : f1 x = |log (∫ c : Cf r p m, exp (Hl (hBx B r zp s x.1) (B.wf r T zp) (br x.2.2 c.1) c.2) ∂treeMeas r x.2.1 (muP p B.μ)) - F1| := rfl
      have a2 : f2 x = |log (∫ c : Cf r p m, exp (Hl (hBx B r zm s x.1) (B.wf r T zm) (br x.2.2 c.1) c.2) ∂treeMeas r x.2.1 (muP p B.μ)) - F2| := rfl
      have a0 : f0 x = |log (∫ c : Cf r p m, exp (Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2) ∂treeMeas r x.2.1 (muP p B.μ)) - F0| := rfl
      simp only [ep] at g1 a1
      simp only [em] at g2 a2
      obtain ⟨s1, s2⟩ := exp_sandwich hν (measurable_of_countable (Dz B T i x)) hu0 c' g0.1 g1.1 g2.1
      refine ⟨s1, ?_⟩
      rw [← div_eq_inv_mul, le_div_iff₀ hu0, mul_comm]
      refine s2.trans ?_
      have b0 := abs_le.1 a0.ge
      have b1 := abs_le.1 a1.ge
      have b2 := abs_le.1 a2.ge
      have p1 : 0 ≤ f1 x := abs_nonneg _
      have p2 : 0 ≤ f2 x := abs_nonneg _
      have p0 : 0 ≤ f0 x := abs_nonneg _
      rw [euc]
      have : ∀ a b c : ℝ, a ≤ c → b ≤ c → log 2 + max a b ≤ log 2 + c := fun a b c h h' => add_le_add le_rfl (max_le h h')
      refine (this _ _ ((F1 + F2 - 2 * F0) / 2 + f1 x + f2 x + 2 * f0 x) ?_ ?_).trans (le_of_eq (by ring))
      · linarith [b0.1, b0.2, b1.1, b1.2]
      · linarith [b0.1, b0.2, b2.1, b2.2])
  refine key.2.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  rw [integral_const_mul, integral_add i4 (i0.const_mul 2), integral_add i3 i2, integral_add (integrable_const _) i1,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hu0.le)

/-- The free energy is Lipschitz in the parameters. -/
theorem Fe_lip {C : ℝ} (hp : 0 < p) (hs : SOK s p) (hC : ∀ {z : ZPar k m t}, Z3 z → Integrable (Fx B r T z s p) (B.Q p))
    (i : ZI k m t) (h0 : Z3 z) (v : ℝ) (h1 : Z3 (Function.update z i v)) :
    |Fe B r T (Function.update z i v) s p - Fe B r T z s p| ≤ 6 * (p : ℝ) ^ (3 / 4 : ℝ) * |v - z i| := by
  unfold Fe
  rw [← integral_sub (hC h1) (hC h0)]
  refine abs_int_le fun x => ?_
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by positivity
  cases i with
  | inl a =>
    have h := casc_move (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (hBx B r (Function.update z (.inl a) v) s x) (B.wf r T z)
      (B.wf r T (Function.update z (.inl a) v)) (δ := (p : ℝ) ^ (3 / 4 : ℝ) * |v - z (.inl a)|) (v := 0) (by positivity) (fun c => by
        simp only [hBx, Dd_upd_l]
        have h2 := typ_mem c a
        rw [show B.en s x c + (B.Dd r z c + (p : ℝ) ^ (3 / 4 : ℝ) * (v - z (.inl a)) * typ c a) - (B.en s x c + B.Dd r z c) =
          (p : ℝ) ^ (3 / 4 : ℝ) * (v - z (.inl a)) * typ c a by ring, abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h2.1]
        exact mul_le_of_le_one_right (by positivity) h2.2) le_rfl
      (fun c c' => by rw [wf_upd_l]; simp [cvl]) fun c c' => by rw [wf_upd_l]; simp [cvl]
    refine h.trans ?_
    have : 0 ≤ (p : ℝ) ^ (3 / 4 : ℝ) * |v - z (.inl a)| := by positivity
    nlinarith
  | inr e =>
    have cv : ∀ z' : ZPar k m t, Z3 z' → ∀ c c' : Cf r p m, |cvl r (B.wf r T z') (B.wf r T (Function.update z (.inr e) v) - B.wf r T z) c c'| ≤
        3 * (p : ℝ) ^ (3 / 4 : ℝ) * |v - z (.inr e)| := fun z' hz' c c' => by
      rw [cvl_Jinc (b0 := (T e.2).b0) (A := fun c c' => CavB.tp p * (v - z (.inr e)) * (CavB.tp p * z' (.inr e) * B.Kr e.1 c c' ^ (T e.2).a0))
        fun c c' l => by
          have := wf_wY_dot (B := B) (r := r) (T := T) (z := z') e c c' l
          simp only [Pi.sub_apply, wf_upd, add_sub_cancel_left]
          calc _ = CavB.tp p * (v - z (.inr e)) * ∑ i, B.wf r T z' c l i * wY B r T e c' l i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = _ := by rw [this]; ring]
      have j := Jhat_mem01 c.1 c'.1
      have j1 := pow_le_one₀ (n := (T e.2).b0) j.1 j.2
      have j0 := pow_nonneg j.1 (T e.2).b0
      have k1 : |B.Kr e.1 c.2 c'.2 ^ (T e.2).a0| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Kr_abs hB.out e.1 hp _ _)
      have e1 : Jhat c.1 c'.1 ^ (T e.2).b0 * (CavB.tp p * (v - z (.inr e)) * (CavB.tp p * z' (.inr e) * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0)) =
          Jhat c.1 c'.1 ^ (T e.2).b0 * (CavB.tp p ^ 2 * ((v - z (.inr e)) * (z' (.inr e) * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0))) := by ring
      rw [e1, tp_sq, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg j0, abs_of_nonneg hp0]
      have h5 : |z' (.inr e)| * |B.Kr e.1 c.2 c'.2 ^ (T e.2).a0| ≤ 3 := (mul_le_mul (hz' _) k1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      calc _ ≤ 1 * ((p : ℝ) ^ (3 / 4 : ℝ) * (|v - z (.inr e)| * 3)) :=
            mul_le_mul j1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)) hp0) (by positivity) zero_le_one
        _ = _ := by ring
    have h := casc_move (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (hBx B r (Function.update z (.inr e) v) s x) (B.wf r T z)
      (B.wf r T (Function.update z (.inr e) v)) (δ := 0) (v := 3 * (p : ℝ) ^ (3 / 4 : ℝ) * |v - z (.inr e)|) le_rfl
      (fun c => by simp [hBx, Dd_upd_r]) (by positivity) (cv z h0) (cv _ h1)
    exact h.trans (le_of_eq (by ring))

end Main

end GaussianComparison.Cascade.Cav
