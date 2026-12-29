/-
Paper V, tools for `app:cavity`: systems on `ℕ^r × S`, `S` finite, whose exponent is linear in finitely many Gaussian marks,
`H(ω,s) = h(s) + Σ_l ω_l·φ_l(s)`.

* `treeG`: the marks of the tree are one family of independent Gaussians, so that Gaussian integration by parts applies.
* `field_ibp`: `E⟨|f|⟩ < ∞` and `E⟨f⟩ = E⟨C(1,1) − C(1,2)⟩` for a field `f` that is linear in the marks.
* `casc_two`, `casc_move`: comparison of two systems from their end points.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavSys
import GaussianComparison.Cascade.ContactC

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {r : ℕ} {I S : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The exponent `h(s) + Σ_l ω_l·φ_l(s)`. -/
def Hl (h : S → ℝ) (φ : S → ℕ → I → ℝ) (ω : Branch (I → ℝ) r) (s : S) : ℝ := h s + bEv ω fun l => toF (φ s l)

/-- The covariance of two linear fields at two configurations. -/
def cvl (r : ℕ) (φ φ' : S → ℕ → I → ℝ) (c c' : Leaf r × S) : ℝ :=
  ∑ l ∈ range (r + 1), if l ≤ meet c.1 c'.1 then ∑ i, φ c.2 l i * φ' c'.2 l i else 0

/-- The marks on the tree, from one family of independent Gaussians. -/
def mk1 (ξ : List ℕ × I → ℝ) : List ℕ → I → ℝ := fun u i => ξ (u, i)

/-- The disorder of the tree. -/
abbrev TX (I : Type) := (List ℕ → ℝ) × (List ℕ → I → ℝ)

/-- A field that is linear in the marks. -/
def YL (φ : S → ℕ → I → ℝ) (x : TX I) (c : Leaf r × S) : ℝ := bEv (br x.2 c.1) fun l => toF (φ c.2 l)

/-- The Gibbs measure. -/
def GS (π₀ : Measure S) (h : S → ℝ) (φ : S → ℕ → I → ℝ) (x : TX I) : Measure (Leaf r × S) := gibbsT π₀ (Hl (r := r) h φ) x

lemma expMom_Pg : ExpMom (Pg I) := expMom_gauss

lemma treeG : MeasurePreserving (fun q : (List ℕ → ℝ) × (List ℕ × I → ℝ) => (q.1, mk1 q.2)) (expLaw.prod (gInf (List ℕ × I)))
    (treeLaw (Pg I)) := by
  have := expLaw_prob
  have h : MeasurePreserving (mk1 (I := I)) (gInf (List ℕ × I)) (markLaw (Pg I)) := by
    have h1 := gInf_curry (A := List ℕ) (B := I)
    have e : (Measure.infinitePi fun _ : List ℕ => gInf I) = markLaw (Pg I) := by
      unfold markLaw; congr 1; funext u; exact gInf_fin
    rwa [e] at h1
  exact (MeasurePreserving.id expLaw).prod h

/-! ### The abstract statement -/

section Abs

variable {E J C : Type} [MeasurableSpace E] [Countable J] [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]

lemma avg_le {G : Measure C} [IsZeroOrProbabilityMeasure G] {f : C → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hf : ∀ c, |f c| ≤ A) :
    |∫ c, f c ∂G| ≤ A := by
  have h := norm_integral_le_of_norm_le (μ := G) (f := f) (integrable_const A) (Eventually.of_forall hf)
  rw [integral_const, smul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left hA0 measureReal_le_one)

lemma tilt_add (ρ : Measure C) (A B w : C → ℝ) (h : ∀ c, B c = A c + w c) :
    ∫ c, exp (w c) ∂ρ.tilted A = (∫ c, exp (B c) ∂ρ) / ∫ c, exp (A c) ∂ρ := by
  rw [integral_exp_tilted A w]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun c => by simp only [Pi.add_apply, h])

instance Pg_prob {I : Type} [Fintype I] : ∀ l, IsProbabilityMeasure (Pg I l) := expMom_Pg.prob

instance treeLaw_Pg_prob {I : Type} [Fintype I] : IsProbabilityMeasure (treeLaw (Pg I)) := treeLaw_prob

lemma meas_avg {X : Type} [MeasurableSpace X] {G : X → Measure C} (hG : Measurable G)
    [∀ x, IsZeroOrProbabilityMeasure (G x)] {F : X → C → ℝ} (hF : ∀ c, Measurable fun x => F x c) :
    Measurable fun x => ∫ c, F x c ∂G x := by
  have h := GI.measurable_repl hG (fun x => inferInstance) (s := 1) (φ := fun x c => F x (c 0)) fun c => hF (c 0)
  have e : (fun x => ∫ c, F x (c 0) ∂Measure.pi fun _ : Fin 1 => G x) = fun x => ∫ c, F x c ∂G x := funext fun x =>
    (measurePreserving_funUnique (G x) (Fin 1)).integral_comp' (f := MeasurableEquiv.funUnique (Fin 1) C) (F x)
  rwa [e] at h

lemma meas_int_set {X : Type} [MeasurableSpace X] {G : X → Measure C} (hG : Measurable G)
    [∀ x, IsZeroOrProbabilityMeasure (G x)] {F : X → C → ℝ} (hF : ∀ c, Measurable fun x => F x c) :
    MeasurableSet {x | Integrable (F x) (G x)} := by
  have mE : Measurable fun x => ∫⁻ c, ‖F x c‖ₑ ∂G x := by
    let κ : ProbabilityTheory.Kernel X C := ⟨G, hG⟩
    have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun x => prob_le_one⟩⟩
    have mu : Measurable (Function.uncurry fun x c => ‖F x c‖ₑ) := measurable_from_prod_countable_left fun c => (hF c).eNorm
    exact mu.lintegral_kernel_prod_right' (κ := κ)
  have e : {x | Integrable (F x) (G x)} = {x | ∫⁻ c, ‖F x c‖ₑ ∂G x < ⊤} := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨(measurable_of_countable _).aestronglyMeasurable, hx⟩⟩
  rw [e]; exact mE measurableSet_Iio

variable {ρ : Measure E} [IsProbabilityMeasure ρ] {m : E → Measure C} [∀ e, IsProbabilityMeasure (m e)] {h' : C → ℝ}
  {a a' : C → J →₀ ℝ} {G : E × (J → ℝ) → Measure C} [∀ x, IsZeroOrProbabilityMeasure (G x)]

theorem abs_ibp (mG : Measurable G) (hG : ∀ᵐ e ∂ρ, ∀ ξ, G (e, ξ) = (m e).tilted (HL h' a ξ)) {A A' : ℝ}
    (hA : ∀ c c', |lc (a c) (a c')| ≤ A) (hA' : ∀ c c', |lc (a' c) (a' c')| ≤ A') :
    Integrable (fun x => ∫ c, |lc x.2 (a' c)| ∂G x) (ρ.prod (gInf J)) ∧
    Integrable (fun x => ∫ c, lc x.2 (a' c) ∂G x) (ρ.prod (gInf J)) ∧
    (∀ᵐ x ∂ρ.prod (gInf J), Integrable (fun c => lc x.2 (a' c)) (G x)) ∧
    ∫ x, ∫ c, lc x.2 (a' c) ∂G x ∂ρ.prod (gInf J) =
      ∫ x, ∫ c, (lc (a c) (a' c) - ∫ c', lc (a c') (a' c) ∂G x) ∂G x ∂ρ.prod (gInf J) := by
  rcases isEmpty_or_nonempty C with hC | hC
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Measure.eq_zero_of_isEmpty]
  obtain ⟨c₀⟩ := hC
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA c₀ c₀)
  have hA0' : 0 ≤ A' := (abs_nonneg _).trans (hA' c₀ c₀)
  set B := √A' * Mc (2 * √(A + 1))
  have hcr : ∀ e, CrossC (gInf J) (m e) h' a a' B := fun e =>
    cross_ibp a a' (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_nonneg _)
      (fun c => by rw [Real.sq_sqrt (by linarith)]; exact (le_abs_self _).trans ((hA c c).trans (by linarith)))
      (fun c => by rw [Real.sq_sqrt hA0']; exact (le_abs_self _).trans (hA' c c))
  have mY : ∀ c, Measurable fun x : E × (J → ℝ) => lc x.2 (a' c) := fun c => (measurable_lc _).comp measurable_snd
  have m1 : Measurable fun x => ∫ c, |lc x.2 (a' c)| ∂G x := meas_avg mG fun c => (mY c).abs
  have m2 : Measurable fun x => ∫ c, lc x.2 (a' c) ∂G x := meas_avg mG mY
  have i1 : Integrable (fun x => ∫ c, |lc x.2 (a' c)| ∂G x) (ρ.prod (gInf J)) := by
    refine (integrable_prod_iff m1.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hG] with e he
      refine (hcr e).1.norm.integral_prod_left.congr (Eventually.of_forall fun ξ => ?_)
      simp only [he, tilt_int]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Ps_nonneg _ _ _ _ _)]
    · refine (integrable_const B).mono' (m1.aestronglyMeasurable.norm.integral_prod_right') ?_
      filter_upwards [hG] with e he
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine le_trans (le_of_eq ?_) (hcr e).2.1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [he]
      exact Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)
  have i2 : Integrable (fun x => ∫ c, lc x.2 (a' c) ∂G x) (ρ.prod (gInf J)) :=
    i1.mono' m2.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs)
  refine ⟨i1, i2, ?_, ?_⟩
  · refine (Measure.ae_prod_iff_ae_ae (meas_int_set mG mY)).2 ?_
    filter_upwards [hG] with e he
    filter_upwards [(hcr e).1.prod_right_ae] with ξ hξ
    rw [he ξ]
    by_cases hz : Integrable (fun c => exp (HL h' a ξ c)) (m e)
    · rw [integrable_tilted_iff hz]
      have hZ := integral_exp_pos hz
      refine (hξ.mul_const (ZL (m e) h' a ξ)).congr (Eventually.of_forall fun c => ?_)
      simp only [Ps, smul_eq_mul]
      have : ZL (m e) h' a ξ ≠ 0 := hZ.ne'
      field_simp
    · rw [tilted_of_not_integrable hz]; exact integrable_zero_measure
  · set A₂ := √(A * A')
    have hA₂0 : 0 ≤ A₂ := Real.sqrt_nonneg _
    have hA₂ : ∀ c c', |lc (a c) (a' c')| ≤ A₂ := fun c c' => Real.abs_le_sqrt ((lc_sq_le _ _).trans
      (mul_le_mul ((le_abs_self _).trans (hA c c)) ((le_abs_self _).trans (hA' c' c')) (lc_self_nonneg _) hA0))
    set R := fun x => ∫ c, (lc (a c) (a' c) - ∫ c', lc (a c') (a' c) ∂G x) ∂G x
    have mR1 : ∀ c, Measurable fun x => ∫ c', lc (a c') (a' c) ∂G x := fun c =>
      meas_avg mG (F := fun _ c' => lc (a c') (a' c)) fun c' => measurable_const
    have mR : Measurable R := meas_avg mG (F := fun x c => lc (a c) (a' c) - ∫ c', lc (a c') (a' c) ∂G x) fun c =>
      (mR1 c).const_sub (lc (a c) (a' c))
    have bR : ∀ x, |R x| ≤ 2 * A₂ := fun x => by
      have b1 : ∀ c, |∫ c', lc (a c') (a' c) ∂G x| ≤ A₂ := fun c => by
        refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const A₂) (Eventually.of_forall fun c' => hA₂ c' c)).trans ?_)
        rw [integral_const, smul_eq_mul]
        exact mul_le_of_le_one_left hA₂0 measureReal_le_one
      refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const (2 * A₂)) (Eventually.of_forall fun c => (abs_sub _ _).trans
            (by have := hA₂ c c; have := b1 c; linarith))).trans ?_)
      rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by linarith) measureReal_le_one
    have iR : Integrable R (ρ.prod (gInf J)) := (integrable_const (2 * A₂)).mono' mR.aestronglyMeasurable (Eventually.of_forall bR)
    rw [integral_prod _ i2, integral_prod _ iR]
    refine integral_congr_ae ?_
    filter_upwards [hG] with e he
    simp only [R, he]
    exact (hcr e).2.2

end Abs

section Sys

variable {π₀ : Measure S} [IsProbabilityMeasure π₀] (hr : 1 ≤ r)

/-- The exponent in the form used for the integration by parts. -/
lemma Hl_eq (h : S → ℝ) (φ : S → ℕ → I → ℝ) (ξ : List ℕ × I → ℝ) (c : Leaf r × S) :
    Hl h φ (br (mk1 ξ) c.1) c.2 = HL (fun c : Leaf r × S => h c.2) (fun c => lift c.1 fun l => toF (φ c.2 l)) ξ c := by
  unfold Hl HL; rw [lc_lift]; rfl

lemma cvl_eq (φ φ' : S → ℕ → I → ℝ) (c c' : Leaf r × S) :
    lc (lift c.1 fun l => toF (φ c.2 l)) (lift c'.1 fun l => toF (φ' c'.2 l)) = cvl r φ φ' c c' := dot_lift_toF _ _ _ _

lemma cvl_bdd (φ φ' : S → ℕ → I → ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ c c' : Leaf r × S, |cvl r φ φ' c c'| ≤ A := by
  have := Fintype.ofFinite S
  refine ⟨∑ s, ∑ s', ∑ l ∈ range (r + 1), |∑ i, φ s l i * φ' s' l i| + 1, by positivity, fun c c' => ?_⟩
  have h1 : |cvl r φ φ' c c'| ≤ ∑ l ∈ range (r + 1), |∑ i, φ c.2 l i * φ' c'.2 l i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    split_ifs
    · exact le_rfl
    · simp
  have h2 := Finset.single_le_sum (f := fun s' => ∑ l ∈ range (r + 1), |∑ i, φ c.2 l i * φ' s' l i|) (fun _ _ => by positivity) (mem_univ c'.2)
  have h3 := Finset.single_le_sum (f := fun s => ∑ s', ∑ l ∈ range (r + 1), |∑ i, φ s l i * φ' s' l i|) (fun _ _ => by positivity) (mem_univ c.2)
  exact h1.trans (h2.trans (h3.trans (by linarith)))

lemma Hl_HOK (h : S → ℝ) (φ : S → ℕ → I → ℝ) : ∃ K C : ℝ, HOK (r := r) (Hl h φ) K C := HOK_lin h φ

lemma Hl_finite (h : S → ℝ) (φ : S → ℕ → I → ℝ) : RecFin (r := r) (Pg I) π₀ (Hl h φ) := by
  obtain ⟨K, C, hK⟩ := Hl_HOK (r := r) h φ
  exact recFin_of_lip hK.hK expMom_Pg (NeZero.ne π₀) (fun ω => hK.int ω) (Eventually.of_forall hK.lip)

include hr

lemma Hl_good (h : S → ℝ) (φ : S → ℕ → I → ℝ) : Integrable (logZT π₀ (Hl (r := r) h φ)) (treeLaw (Pg I)) ∧
    ∀ᵐ x ∂treeLaw (Pg I), Integrable (fun c : Leaf r × S => exp (Hl h φ (br x.2 c.1) c.2)) (treeMeas r x.1 π₀) ∧
      0 < ∫ c : Leaf r × S, exp (Hl h φ (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀ ∧ IsFiniteMeasure (treeMeas r x.1 π₀) := by
  obtain ⟨K, C, hK⟩ := Hl_HOK (r := r) h φ
  exact treeMeas_good_ae hr _ π₀ (NeZero.ne π₀) hK.meas (Hl_finite h φ)

lemma Hl_casc (h : S → ℝ) (φ : S → ℕ → I → ℝ) :
    ∫ x, logZT π₀ (Hl (r := r) h φ) x ∂treeLaw (Pg I) = casc (r := r) (Pg I) (lfE π₀ (Hl h φ)) := by
  obtain ⟨K, C, hK⟩ := Hl_HOK (r := r) h φ
  exact ruelle_log hr _ expMom_Pg.prob π₀ (NeZero.ne π₀) _ hK.meas (Hl_finite h φ)

/-- `treeMeas` is a probability measure for almost all weights. -/
lemma expLaw_ae : ∀ᵐ e ∂expLaw, mB r π₀ e = treeMeas r e π₀ ∧ IsProbabilityMeasure (treeMeas r e π₀) := by
  filter_upwards [rpcW_sum ruelleFact hr] with e he
  have h : treeMeas r e π₀ Set.univ = 1 := by rw [treeMeas_univ]; exact he.2
  exact ⟨by unfold mB; rw [ite_eq_left h], ⟨h⟩⟩

omit hr in
instance (h : S → ℝ) (φ : S → ℕ → I → ℝ) (x : TX I) : IsZeroOrProbabilityMeasure (GS (r := r) π₀ h φ x) := by
  unfold GS gibbsT; infer_instance

omit hr in
lemma meas_GS (h : S → ℝ) (φ : S → ℕ → I → ℝ) : Measurable (GS (r := r) π₀ h φ) := by
  obtain ⟨K, C, hK⟩ := Hl_HOK (r := r) h φ
  have h1 : ∀ s, Measurable fun ω : Branch (I → ℝ) r => Hl h φ ω s := fun s =>
    hK.meas.comp (f := fun ω : Branch (I → ℝ) r => (ω, s)) (measurable_id.prodMk measurable_const)
  exact measurable_gibbsT π₀ h1

omit hr in
lemma meas_YL (φ : S → ℕ → I → ℝ) (c : Leaf r × S) : Measurable fun x => YL φ x c :=
  (measurable_bEv _).comp ((measurable_br c.1).comp measurable_snd)

omit hr in
lemma YL_mk (φ : S → ℕ → I → ℝ) (x : (List ℕ → ℝ) × (List ℕ × I → ℝ)) (c : Leaf r × S) :
    YL φ (x.1, mk1 x.2) c = lc x.2 (lift c.1 fun l => toF (φ c.2 l)) := (lc_lift _ _ _).symm

lemma GS_mk (h : S → ℝ) (φ : S → ℕ → I → ℝ) : ∀ᵐ e ∂expLaw, ∀ ξ : List ℕ × I → ℝ, GS (r := r) π₀ h φ (e, mk1 ξ) =
    (mB r π₀ e).tilted (HL (fun c : Leaf r × S => h c.2) (fun c => lift c.1 fun l => toF (φ c.2 l)) ξ) := by
  filter_upwards [expLaw_ae (r := r) (π₀ := π₀) hr] with e he ξ
  rw [he.1]; unfold GS gibbsT; congr 1; funext c; exact Hl_eq h φ ξ c

/-- `E⟨C(1,1) − C(1,2)⟩`, before the average over the tree. -/
def IB (π₀ : Measure S) (h : S → ℝ) (φ φ' : S → ℕ → I → ℝ) (x : TX I) : ℝ :=
  ∫ c, (cvl r φ φ' c c - ∫ c', cvl r φ φ' c' c ∂GS (r := r) π₀ h φ x) ∂GS (r := r) π₀ h φ x

omit hr in
lemma meas_IB (h : S → ℝ) (φ φ' : S → ℕ → I → ℝ) : Measurable (IB (r := r) π₀ h φ φ') := by
  have mG := meas_GS (r := r) (π₀ := π₀) h φ
  have mR1 : ∀ c, Measurable fun x => ∫ c', cvl r φ φ' c' c ∂GS (r := r) π₀ h φ x := fun c =>
    meas_avg mG (F := fun _ c' => cvl r φ φ' c' c) fun c' => measurable_const
  exact meas_avg mG (F := fun x c => cvl r φ φ' c c - ∫ c', cvl r φ φ' c' c ∂GS (r := r) π₀ h φ x) fun c =>
    (mR1 c).const_sub (cvl r φ φ' c c)

/-- **Fields that are linear in the marks**: integrability and integration by parts. -/
theorem field_ibp (h : S → ℝ) (φ φ' : S → ℕ → I → ℝ) :
    Integrable (fun x => ∫ c, |YL φ' x c| ∂GS (r := r) π₀ h φ x) (treeLaw (Pg I)) ∧
    Integrable (fun x => ∫ c, YL φ' x c ∂GS (r := r) π₀ h φ x) (treeLaw (Pg I)) ∧
    (∀ᵐ x ∂treeLaw (Pg I), Integrable (YL φ' x) (GS (r := r) π₀ h φ x)) ∧
    ∫ x, ∫ c, YL φ' x c ∂GS (r := r) π₀ h φ x ∂treeLaw (Pg I) = ∫ x, IB (r := r) π₀ h φ φ' x ∂treeLaw (Pg I) := by
  have := expLaw_prob
  have hT := treeG (I := I)
  obtain ⟨A, -, hA⟩ := cvl_bdd (r := r) φ φ
  obtain ⟨A', -, hA'⟩ := cvl_bdd (r := r) φ' φ'
  have mG := meas_GS (r := r) (π₀ := π₀) h φ
  have mY := meas_YL (r := r) φ'
  have mG' : Measurable fun x : (List ℕ → ℝ) × (List ℕ × I → ℝ) => GS (r := r) π₀ h φ (x.1, mk1 x.2) := mG.comp hT.measurable
  obtain ⟨k1, k2, k3, k4⟩ := abs_ibp (ρ := expLaw) (m := fun e => mB r π₀ e) (h' := fun c : Leaf r × S => h c.2)
    (a := fun c => lift c.1 fun l => toF (φ c.2 l)) (a' := fun c => lift c.1 fun l => toF (φ' c.2 l)) mG' (GS_mk hr h φ)
    (fun c c' => by rw [cvl_eq]; exact hA c c') (fun c c' => by rw [cvl_eq]; exact hA' c c')
  simp only [cvl_eq] at k4
  simp only [← YL_mk] at k1 k2 k3 k4
  have m1 := meas_avg mG fun c => (mY c).abs
  have m2 := meas_avg mG mY
  have mR := meas_IB (r := r) (π₀ := π₀) h φ φ'
  refine ⟨(hT.integrable_comp m1.aestronglyMeasurable).1 k1, (hT.integrable_comp m2.aestronglyMeasurable).1 k2, ?_, ?_⟩
  · rw [← hT.map_eq]
    exact (ae_map_iff hT.measurable.aemeasurable (meas_int_set mG mY)).2 k3
  · rw [← mp_int hT m2.aestronglyMeasurable, ← mp_int hT mR.aestronglyMeasurable]
    exact k4

/-! ### Comparison of two systems -/

lemma GS_prob (h : S → ℝ) (φ : S → ℕ → I → ℝ) : ∀ᵐ x ∂treeLaw (Pg I), IsProbabilityMeasure (GS (r := r) π₀ h φ x) := by
  filter_upwards [(Hl_good (π₀ := π₀) hr h φ).2] with x hx
  exact gibbsT_prob_of_good (H := Hl h φ) hx.1 hx.2.1

/-- The mean of a bounded function of the configuration plus a linear field. -/
def mD (π₀ : Measure S) (h : S → ℝ) (φ : S → ℕ → I → ℝ) (d : S → ℝ) (φ' : S → ℕ → I → ℝ) (x : TX I) : ℝ :=
  ∫ c, (d c.2 + YL φ' x c) ∂GS (r := r) π₀ h φ x

omit hr in
lemma meas_mD (h : S → ℝ) (φ : S → ℕ → I → ℝ) (d : S → ℝ) (φ' : S → ℕ → I → ℝ) : Measurable (mD (r := r) π₀ h φ d φ') :=
  meas_avg (meas_GS (π₀ := π₀) h φ) (F := fun x c => d c.2 + YL φ' x c) fun c => (meas_YL φ' c).const_add (d c.2)

omit hr in
lemma fin_bdd (d : S → ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, |d s| ≤ A := by
  have := Fintype.ofFinite S
  exact ⟨∑ s, |d s|, by positivity, fun s => Finset.single_le_sum (f := fun s => |d s|) (fun _ _ => abs_nonneg _) (mem_univ s)⟩

lemma mD_int (h : S → ℝ) (φ : S → ℕ → I → ℝ) (d : S → ℝ) (φ' : S → ℕ → I → ℝ) :
    (∀ᵐ x ∂treeLaw (Pg I), Integrable (fun c : Leaf r × S => d c.2 + YL φ' x c) (GS (r := r) π₀ h φ x)) ∧
    Integrable (mD (r := r) π₀ h φ d φ') (treeLaw (Pg I)) ∧
    ∫ x, mD (r := r) π₀ h φ d φ' x ∂treeLaw (Pg I) = ∫ x, ∫ c, d c.2 ∂GS (r := r) π₀ h φ x ∂treeLaw (Pg I) +
      ∫ x, IB (r := r) π₀ h φ φ' x ∂treeLaw (Pg I) := by
  have := treeLaw_prob (P := Pg I)
  obtain ⟨-, i2, i3, i4⟩ := field_ibp (r := r) (π₀ := π₀) hr h φ φ'
  obtain ⟨A, hA0, hA⟩ := fin_bdd d
  have id : ∀ x, Integrable (fun c : Leaf r × S => d c.2) (GS (r := r) π₀ h φ x) := fun x =>
    (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun c => hA c.2)
  have m1 : Measurable fun x => ∫ c, d c.2 ∂GS (r := r) π₀ h φ x :=
    meas_avg (meas_GS (π₀ := π₀) h φ) (F := fun _ c => d c.2) fun c => measurable_const
  have i1 : Integrable (fun x => ∫ c, d c.2 ∂GS (r := r) π₀ h φ x) (treeLaw (Pg I)) := by
    refine (integrable_const A).mono' m1.aestronglyMeasurable (Eventually.of_forall fun x => avg_le hA0 fun c => hA c.2)
  have e : ∀ᵐ x ∂treeLaw (Pg I), mD (r := r) π₀ h φ d φ' x = ∫ c, d c.2 ∂GS (r := r) π₀ h φ x + ∫ c, YL φ' x c ∂GS (r := r) π₀ h φ x :=
    i3.mono fun x hx => integral_add (id x) hx
  refine ⟨i3.mono fun x hx => (id x).add hx, (i1.add i2).congr (e.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae e, integral_add i1 i2, i4]

/-- **Comparison from the two end points.** -/
theorem casc_two (h h₁ : S → ℝ) (φ φ₁ : S → ℕ → I → ℝ) :
    ∫ x, mD (r := r) π₀ h φ (h₁ - h) (φ₁ - φ) x ∂treeLaw (Pg I) ≤
      casc (r := r) (Pg I) (lfE π₀ (Hl h₁ φ₁)) - casc (r := r) (Pg I) (lfE π₀ (Hl h φ)) ∧
    casc (r := r) (Pg I) (lfE π₀ (Hl h₁ φ₁)) - casc (r := r) (Pg I) (lfE π₀ (Hl h φ)) ≤
      ∫ x, mD (r := r) π₀ h₁ φ₁ (h₁ - h) (φ₁ - φ) x ∂treeLaw (Pg I) := by
  have eD : ∀ (x : TX I) (c : Leaf r × S), Hl h₁ φ₁ (br x.2 c.1) c.2 - Hl h φ (br x.2 c.1) c.2 =
      (h₁ - h) c.2 + YL (φ₁ - φ) x c := fun x c => by
    simp only [Hl, YL, bEv_toF, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  obtain ⟨g1, g2⟩ := Hl_good (r := r) (π₀ := π₀) hr h φ
  obtain ⟨g1', g2'⟩ := Hl_good (r := r) (π₀ := π₀) hr h₁ φ₁
  obtain ⟨a1, a2, -⟩ := mD_int (r := r) (π₀ := π₀) hr h φ (h₁ - h) (φ₁ - φ)
  obtain ⟨b1, b2, -⟩ := mD_int (r := r) (π₀ := π₀) hr h₁ φ₁ (h₁ - h) (φ₁ - φ)
  have hOK : TwoOK (treeLaw (Pg I)) (fun x => treeMeas r x.1 π₀) (fun x c => Hl h φ (br x.2 c.1) c.2)
      (fun x c => Hl h₁ φ₁ (br x.2 c.1) c.2) :=
    { fin := g2.mono fun x hx => ⟨hx.2.2, fun h0 => by
        have := hx.2.1; rw [h0, integral_zero_measure] at this; exact lt_irrefl _ this⟩
      int0 := g2.mono fun x hx => hx.1
      int1 := g2'.mono fun x hx => hx.1
      log0 := g1
      log1 := g1'
      dD0 := by simp only [eD]; exact a1
      dD1 := by simp only [eD]; exact b1
      iD0 := by simp only [eD]; exact a2
      iD1 := by simp only [eD]; exact b2 }
  have key := two_sided hOK
  simp only [eD] at key
  rw [← Hl_casc hr h φ, ← Hl_casc hr h₁ φ₁]
  exact key

omit hr in
lemma IB_abs (h : S → ℝ) (φ φ' : S → ℕ → I → ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ c c' : Leaf r × S, |cvl r φ φ' c c'| ≤ v) (x : TX I) :
    |IB (r := r) π₀ h φ φ' x| ≤ 2 * v := by
  have b1 : ∀ c, |∫ c', cvl r φ φ' c' c ∂GS (r := r) π₀ h φ x| ≤ v := fun c => avg_le hv0 fun c' => hv c' c
  refine avg_le (by linarith) fun c => (abs_sub _ _).trans ?_
  have := hv c c; have := b1 c; linarith

lemma mD_abs (h : S → ℝ) (φ : S → ℕ → I → ℝ) {d : S → ℝ} {φ' : S → ℕ → I → ℝ} {δ v : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ s, |d s| ≤ δ)
    (hv0 : 0 ≤ v) (hv : ∀ c c' : Leaf r × S, |cvl r φ φ' c c'| ≤ v) :
    |∫ x, mD (r := r) π₀ h φ d φ' x ∂treeLaw (Pg I)| ≤ δ + 2 * v := by
  have := treeLaw_prob (P := Pg I)
  rw [(mD_int hr h φ d φ').2.2]
  refine (abs_add_le _ _).trans (add_le_add (abs_int_le fun x => ?_) (abs_int_le fun x => IB_abs h φ φ' hv0 hv x))
  exact avg_le hδ0 fun c => hδ c.2

/-- **Two systems with close exponents.** -/
theorem casc_move (h h₁ : S → ℝ) (φ φ₁ : S → ℕ → I → ℝ) {δ v : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ s, |h₁ s - h s| ≤ δ) (hv0 : 0 ≤ v)
    (hv : ∀ c c' : Leaf r × S, |cvl r φ (φ₁ - φ) c c'| ≤ v) (hv₁ : ∀ c c' : Leaf r × S, |cvl r φ₁ (φ₁ - φ) c c'| ≤ v) :
    |casc (r := r) (Pg I) (lfE π₀ (Hl h₁ φ₁)) - casc (r := r) (Pg I) (lfE π₀ (Hl h φ))| ≤ δ + 2 * v := by
  obtain ⟨k1, k2⟩ := casc_two (r := r) (π₀ := π₀) hr h h₁ φ φ₁
  have a := abs_le.1 (mD_abs (r := r) (π₀ := π₀) hr h φ (d := h₁ - h) hδ0 hδ hv0 hv)
  have b := abs_le.1 (mD_abs (r := r) (π₀ := π₀) hr h₁ φ₁ (d := h₁ - h) hδ0 hδ hv0 hv₁)
  exact abs_le.2 ⟨by linarith [a.1], by linarith [b.2]⟩

/-! ### Adding a function of the configuration -/

/-- The change of the free energy when `w(s)` is added to the exponent. -/
theorem casc_add_fn (h w : S → ℝ) (φ : S → ℕ → I → ℝ) :
    casc (r := r) (Pg I) (lfE π₀ (Hl (fun s => h s + w s) φ)) - casc (r := r) (Pg I) (lfE π₀ (Hl h φ)) =
      ∫ x, log (∫ c, exp (w c.2) ∂GS (r := r) π₀ h φ x) ∂treeLaw (Pg I) := by
  obtain ⟨g1, g2⟩ := Hl_good (r := r) (π₀ := π₀) hr h φ
  obtain ⟨g1', g2'⟩ := Hl_good (r := r) (π₀ := π₀) hr (fun s => h s + w s) φ
  rw [← Hl_casc hr h φ, ← Hl_casc hr _ φ, ← integral_sub g1' g1]
  refine integral_congr_ae ?_
  filter_upwards [g2, g2'] with x hx hx'
  have e : ∫ c, exp (w c.2) ∂GS (r := r) π₀ h φ x = (∫ c, exp (Hl (fun s => h s + w s) φ (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀) /
      ∫ c, exp (Hl h φ (br x.2 c.1) c.2) ∂treeMeas r x.1 π₀ := by
    refine tilt_add (treeMeas r x.1 π₀) (fun c : Leaf r × S => Hl h φ (br x.2 c.1) c.2)
      (fun c => Hl (fun s => h s + w s) φ (br x.2 c.1) c.2) (fun c => w c.2) fun c => ?_
    simp only [Hl]; ring
  rw [e, Real.log_div hx'.2.1.ne' hx.2.1.ne']; rfl

omit hr in
/-- The average of a function of `s` is a finite sum. -/
lemma avg_snd [Fintype S] (h : S → ℝ) (φ : S → ℕ → I → ℝ) (x : TX I) (f : S → ℝ) :
    ∫ c, f c.2 ∂GS (r := r) π₀ h φ x = ∑ s, (GS (r := r) π₀ h φ x).real (Prod.snd ⁻¹' {s}) * f s := by
  have h1 : ∫ c, f c.2 ∂GS (r := r) π₀ h φ x = ∫ s, f s ∂(GS (r := r) π₀ h φ x).map Prod.snd :=
    (integral_map measurable_snd.aemeasurable (measurable_of_countable _).aestronglyMeasurable).symm
  rw [h1, integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul, map_measureReal_apply measurable_snd (measurableSet_singleton s)]

/-- **Adding a fresh random function**: the mean change is bounded by `max_s E e^{|w_y(s)|}`. -/
theorem casc_fresh {Y : Type} [MeasurableSpace Y] {Q' : Measure Y} [IsProbabilityMeasure Q'] (h : S → ℝ) (φ : S → ℕ → I → ℝ)
    {w : Y → S → ℝ} (hw : ∀ s, Measurable fun y => w y s) {C : ℝ} (hi : ∀ s, Integrable (fun y => exp |w y s|) Q')
    (hC : ∀ s, ∫ y, exp |w y s| ∂Q' ≤ C) :
    Integrable (fun y => casc (r := r) (Pg I) (lfE π₀ (Hl (fun s => h s + w y s) φ))) Q' ∧
    |∫ y, casc (r := r) (Pg I) (lfE π₀ (Hl (fun s => h s + w y s) φ)) ∂Q' - casc (r := r) (Pg I) (lfE π₀ (Hl h φ))| ≤ C := by
  have := Fintype.ofFinite S
  set c0 := casc (r := r) (Pg I) (lfE π₀ (Hl h φ))
  set F : Y → ℝ := fun y => ∫ x, log (∫ c, exp (w y c.2) ∂GS (r := r) π₀ h φ x) ∂treeLaw (Pg I)
  have eF : ∀ y, casc (r := r) (Pg I) (lfE π₀ (Hl (fun s => h s + w y s) φ)) = c0 + F y := fun y => by
    have := casc_add_fn (r := r) (π₀ := π₀) hr h (w y) φ
    simp only [F, c0]; linarith
  -- the weights of `s`
  set q : S → ℝ := fun s => ∫ x, (GS (r := r) π₀ h φ x).real (Prod.snd ⁻¹' {s}) ∂treeLaw (Pg I)
  have mG := meas_GS (r := r) (π₀ := π₀) h φ
  have mq : ∀ s : S, Measurable fun x => (GS (r := r) π₀ h φ x).real (Prod.snd ⁻¹' {s}) := fun s =>
    ((Measure.measurable_coe (measurable_snd (measurableSet_singleton s))).comp mG).ennreal_toReal
  have iq : ∀ s : S, Integrable (fun x => (GS (r := r) π₀ h φ x).real (Prod.snd ⁻¹' {s})) (treeLaw (Pg I)) := fun s =>
    (integrable_const (1 : ℝ)).mono' (mq s).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have q0 : ∀ s, 0 ≤ q s := fun s => integral_nonneg fun x => measureReal_nonneg
  have q1 : ∑ s, q s ≤ 1 := by
    rw [← integral_finsetSum _ fun s _ => iq s]
    have : ∀ x, ∑ s, (GS (r := r) π₀ h φ x).real (Prod.snd ⁻¹' {s}) ≤ 1 := fun x => by
      have h1 := avg_snd (r := r) (π₀ := π₀) h φ x fun _ => 1
      simp only [mul_one] at h1
      rw [← h1]
      have := avg_le (G := GS (r := r) π₀ h φ x) (f := fun _ => (1 : ℝ)) zero_le_one fun _ => by simp
      exact (le_abs_self _).trans this
    calc _ ≤ ∫ _, (1 : ℝ) ∂treeLaw (Pg I) := integral_mono (integrable_finsetSum _ fun s _ => iq s) (integrable_const _) this
      _ = 1 := by simp
  have bF : ∀ y, |F y| ≤ ∑ s, q s * exp |w y s| := fun y => by
    have b1 : ∀ᵐ x ∂treeLaw (Pg I), |log (∫ c, exp (w y c.2) ∂GS (r := r) π₀ h φ x)| ≤
        ∑ s, (GS (r := r) π₀ h φ x).real (Prod.snd ⁻¹' {s}) * exp |w y s| := by
      filter_upwards [GS_prob (r := r) (π₀ := π₀) hr h φ] with x hx
      rw [← avg_snd h φ x fun s => exp |w y s|]
      obtain ⟨A, hA0, hA⟩ := fin_bdd (w y)
      have hb : ∀ f : S → ℝ, Integrable (fun c : Leaf r × S => f c.2) (GS (r := r) π₀ h φ x) := fun f => by
        obtain ⟨A, hA0, hA⟩ := fin_bdd f
        exact (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun c => hA c.2)
      have i1 := hb fun s => exp (w y s)
      have i2 := hb fun s => exp |w y s|
      have hpos := integral_exp_pos i1
      have l1 : ∫ c, exp (w y c.2) ∂GS (r := r) π₀ h φ x ≤ ∫ c, exp |w y c.2| ∂GS (r := r) π₀ h φ x :=
        integral_mono i1 i2 fun c => exp_le_exp.2 (le_abs_self _)
      refine abs_le.2 ⟨?_, ((Real.log_le_sub_one_of_pos hpos).trans (by linarith))⟩
      have j1 : ∫ c, w y c.2 ∂GS (r := r) π₀ h φ x ≤ log (∫ c, exp (w y c.2) ∂GS (r := r) π₀ h φ x) := by
        have := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _)
          (hb (w y)) i1
        exact (Real.le_log_iff_exp_le hpos).2 this
      have j2 : -∫ c, exp |w y c.2| ∂GS (r := r) π₀ h φ x ≤ ∫ c, w y c.2 ∂GS (r := r) π₀ h φ x := by
        rw [← integral_neg]
        refine integral_mono i2.neg (hb (w y)) fun c => ?_
        have := Real.add_one_le_exp |w y c.2|
        have := neg_abs_le (w y c.2)
        simp only; linarith
      linarith
    have i3 : Integrable (fun x => ∑ s, (GS (r := r) π₀ h φ x).real (Prod.snd ⁻¹' {s}) * exp |w y s|) (treeLaw (Pg I)) :=
      integrable_finsetSum _ fun s _ => (iq s).mul_const _
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) i3 b1).trans (le_of_eq ?_))
    rw [integral_finsetSum _ fun s _ => (iq s).mul_const _]
    exact Finset.sum_congr rfl fun s _ => integral_mul_const _ _
  have iB : Integrable (fun y => ∑ s, q s * exp |w y s|) Q' := integrable_finsetSum _ fun s _ => (hi s).const_mul _
  have mF : StronglyMeasurable F := by
    have m1 : Measurable fun p : Y × TX I => log (∫ c, exp (w p.1 c.2) ∂GS (r := r) π₀ h φ p.2) :=
      (meas_avg (G := fun p : Y × TX I => GS (r := r) π₀ h φ p.2) (mG.comp measurable_snd)
        (F := fun p c => exp (w p.1 c.2)) fun c => ((hw c.2).comp measurable_fst).exp).log
    exact m1.stronglyMeasurable.integral_prod_right'
  have iF : Integrable F Q' := iB.mono' mF.aestronglyMeasurable (Eventually.of_forall bF)
  simp only [eF]
  refine ⟨(integrable_const c0).add iF, ?_⟩
  rw [integral_add (integrable_const c0) iF]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_left]
  refine (abs_integral_le_integral_abs).trans ((integral_mono iF.abs iB bF).trans ?_)
  rw [integral_finsetSum _ fun s _ => (hi s).const_mul _]
  have hC0 : 0 ≤ C := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
    · exact absurd (Measure.eq_zero_of_isEmpty π₀) (NeZero.ne π₀)
    · exact (integral_nonneg fun _ => (exp_pos _).le).trans (hC s)
  calc _ ≤ ∑ s, q s * C := Finset.sum_le_sum fun s _ => by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC s) (q0 s)
    _ = (∑ s, q s) * C := by rw [Finset.sum_mul]
    _ ≤ C := mul_le_of_le_one_left hC0 q1

/-! ### Measurability in parameters and fluctuations -/

omit hr in
lemma meas_logZT {X : Type} [MeasurableSpace X] {h : X → S → ℝ} (hh : ∀ s, Measurable fun x => h x s) (φ : S → ℕ → I → ℝ) :
    Measurable fun q : X × TX I => logZT π₀ (Hl (r := r) (h q.1) φ) q.2 := by
  have m1 : Measurable fun q : X × TX I => treeMeas r q.2.1 π₀ := (measurable_treeMeas π₀).comp measurable_snd.fst
  have m2 : ∀ c : Leaf r × S, Measurable fun q : X × TX I => Hl (h q.1) φ (br q.2.2 c.1) c.2 := fun c =>
    ((hh c.2).comp measurable_fst).add ((meas_YL φ c).comp measurable_snd)
  exact (GI.measurable_integral_exp m1 m2).log

lemma meas_casc {X : Type} [MeasurableSpace X] {h : X → S → ℝ} (hh : ∀ s, Measurable fun x => h x s) (φ : S → ℕ → I → ℝ) :
    Measurable fun x => casc (r := r) (Pg I) (lfE π₀ (Hl (h x) φ)) := by
  simp only [← Hl_casc hr]
  exact (meas_logZT (r := r) (π₀ := π₀) hh φ).stronglyMeasurable.integral_prod_right'.measurable

end Sys

/-- **Fluctuations over the tree.** -/
theorem Hl_dev : ∃ c : ℕ → ℝ, (∀ r, 0 ≤ c r) ∧ ∀ {r : ℕ} {I S : Type} [Fintype I] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π₀ : Measure S} [IsProbabilityMeasure π₀] (hr : 1 ≤ r) (h : S → ℝ) (φ : S → ℕ → I → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hφ : ∀ s, ∑ i, φ s 0 i ^ 2 ≤ K ^ 2),
    Integrable (fun x => |logZT π₀ (Hl (r := r) h φ) x - casc (r := r) (Pg I) (lfE π₀ (Hl h φ))|) (treeLaw (Pg I)) ∧
    ∫ x, |logZT π₀ (Hl (r := r) h φ) x - casc (r := r) (Pg I) (lfE π₀ (Hl h φ))| ∂treeLaw (Pg I) ≤ c r + 4 * K := by
  obtain ⟨c, hc0, hc⟩ := logZT_dev
  refine ⟨c, hc0, fun {r I S _ _ _ _ π₀ _} hr h φ K hK hφ => ?_⟩
  obtain ⟨K0, C0, hOK⟩ := Hl_HOK (r := r) h φ
  refine (hc hr expMom_Pg (NeZero.ne π₀) hOK (E := I) (φ := id) measurable_id Measure.map_id hK fun ω s z z' => ?_).2
  have e : Hl h φ (Function.update ω 0 (id z)) s - Hl h φ (Function.update ω 0 (id z')) s = ∑ i, φ s 0 i * (z i - z' i) := by
    simp only [Hl, bEv_toF, id]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
    · simp only [Function.update_self, Fin.val_zero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro l _ hl; simp [Function.update_of_ne hl]
    · simp
  rw [e]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (φ s 0) fun i => z i - z' i
  refine (Real.abs_le_sqrt (h1.trans (mul_le_mul_of_nonneg_right (hφ s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

/-- Chaining two deviations. -/
lemma dev_chain {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : X × Y → ℝ} (hf : Measurable f) {g : X → ℝ} (hg : Measurable g) {a : X → ℝ} (ha : Integrable a P)
    {A b c : ℝ} (hA : ∫ x, a x ∂P ≤ A) (h1 : ∀ x, Integrable (fun y => |f (x, y) - g x|) Q ∧ ∫ y, |f (x, y) - g x| ∂Q ≤ a x)
    (h2 : Integrable (fun x => |g x - c|) P ∧ ∫ x, |g x - c| ∂P ≤ b) :
    Integrable (fun q => |f q - c|) (P.prod Q) ∧ ∫ q, |f q - c| ∂P.prod Q ≤ A + b := by
  have m1 : Measurable fun q : X × Y => |f q - g q.1| := (hf.sub (hg.comp measurable_fst)).abs
  have i1 : Integrable (fun q : X × Y => |f q - g q.1|) (P.prod Q) := by
    refine (integrable_prod_iff m1.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x => (h1 x).1, ?_⟩
    refine ha.mono' m1.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs, abs_abs] using (h1 x).2
  have i2 : Integrable (fun q : X × Y => |g q.1 - c|) (P.prod Q) := h2.1.comp_fst Q
  have hle : ∀ q : X × Y, |f q - c| ≤ |f q - g q.1| + |g q.1 - c| := fun q => abs_sub_le _ _ _
  have i3 : Integrable (fun q => |f q - c|) (P.prod Q) :=
    (i1.add i2).mono' (hf.sub_const c).abs.aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_abs]; exact hle q)
  refine ⟨i3, (integral_mono i3 (i1.add i2) hle).trans ?_⟩
  rw [integral_add' i1 i2, integral_prod _ i1]
  refine add_le_add ((integral_mono i1.integral_prod_left ha fun x => (h1 x).2).trans hA) ?_
  rw [integral_fun_fst fun x => |g x - c|]; simpa using h2.2

end GaussianComparison.Cascade.Cav
