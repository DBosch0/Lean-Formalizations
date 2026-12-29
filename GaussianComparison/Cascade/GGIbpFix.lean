/-
Paper V, `lem:ggibp`, at fixed outer disorder: the replica identities of Gaussian integration by parts for the random
Gibbs measure `G_ξ = m.tilted (H + bY(ξ,·))`, with `ξ ~ Γ`.
-/
import GaussianComparison.Cascade.GGIbp

open MeasureTheory ProbabilityTheory Finset Real

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.GGIbp

variable {C : Type*} [MeasurableSpace C] {m : Measure C} [IsProbabilityMeasure m] {H : C → ℝ} {a : C → ℕ → ℝ}
  {κ : C → C → ℝ} {Y : (ℕ → ℝ) → C → ℝ}

/-- The Gibbs measure at `ξ`. -/
def Gb (m : Measure C) (H : C → ℝ) (Y : (ℕ → ℝ) → C → ℝ) (b : ℝ) (ξ : ℕ → ℝ) : Measure C :=
  m.tilted (hf H Y b ξ)

lemma FOK.measurable_hf_c (hF : FOK m H a κ Y) (b : ℝ) (ξ : ℕ → ℝ) : Measurable (hf H Y b ξ) :=
  (hF.measurable_hf b).comp (measurable_const.prodMk measurable_id)

lemma FOK.measurable_Psi2 (hF : FOK m H a κ Y) (b : ℝ) (s : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (Fin s → C) => Psi m H Y b q.2 q.1 := by
  unfold Psi
  have hZ : Measurable fun q : (ℕ → ℝ) × (Fin s → C) => Zf m H Y b q.1 :=
    (hF.measurable_Zf (m := m) b).comp measurable_fst
  have : ∀ i, Measurable fun q : (ℕ → ℝ) × (Fin s → C) => exp (hf H Y b q.1 (q.2 i)) := fun i =>
    ((hF.measurable_hf b).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).exp
  exact (Finset.measurable_prod _ fun i _ => this i).div (hZ.pow_const s)

/-- Replica averages under `G_ξ` are averages under `m^{⊗s}` with the weight `Ψ`. -/
lemma FOK.integral_Gb (hF : FOK m H a κ Y) (b : ℝ) {s : ℕ} (hs : s ≠ 0) (ξ : ℕ → ℝ) (F : (Fin s → C) → ℝ) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin s => Gb m H Y b ξ) =
      ∫ x, F x * Psi m H Y b x ξ ∂(Measure.pi fun _ : Fin s => m) := by
  unfold Gb; rw [integral_pi_tilted m (hF.measurable_hf_c b ξ) hs F]; rfl

/-- The total weight: `∫ Ψ_x(ξ) dm^{⊗s}(x) ≤ 1`. -/
lemma integral_Psi_le (b : ℝ) (s : ℕ) (ξ : ℕ → ℝ) :
    ∫ x, Psi m H Y b x ξ ∂(Measure.pi fun _ : Fin s => m) ≤ 1 := by
  unfold Psi
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_fintype_prod_eq_pow (fun c => exp (hf H Y b ξ c)), Fintype.card_fin]
  change Zf m H Y b ξ ^ s * (Zf m H Y b ξ ^ s)⁻¹ ≤ 1
  rcases eq_or_ne (Zf m H Y b ξ ^ s) 0 with h | h
  · rw [h]; simp
  · rw [mul_inv_cancel₀ h]

lemma FOK.integrable_Psi_x (hF : FOK m H a κ Y) (b : ℝ) (s : ℕ) (ξ : ℕ → ℝ) :
    Integrable (fun x => Psi m H Y b x ξ) (Measure.pi fun _ : Fin s => m) := by
  by_cases hi : Integrable (fun c => exp (hf H Y b ξ c)) m
  · unfold Psi
    exact (Integrable.fintype_prod (f := fun _ c => exp (hf H Y b ξ c)) fun _ => hi).div_const _
  · have : ∀ x : Fin s → C, Psi m H Y b x ξ = 0 ∨ s = 0 := fun x => by
      rcases Nat.eq_zero_or_pos s with h | h
      · exact Or.inr h
      · left; unfold Psi Zf; rw [integral_undef hi, zero_pow h.ne', div_zero]
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp only [Psi, Finset.univ_eq_empty, Finset.prod_empty, pow_zero, div_one]
      exact integrable_const _
    · simp_rw [show ∀ x : Fin s → C, Psi m H Y b x ξ = 0 from fun x => (this x).resolve_right h.ne']
      exact integrable_zero _ _ _


/-- `Ψ` is integrable on `Γ ⊗ m^{⊗s}`. -/
lemma FOK.integrable_Psi2 (hF : FOK m H a κ Y) (b : ℝ) (s : ℕ) :
    Integrable (fun q : (ℕ → ℝ) × (Fin s → C) => Psi m H Y b q.2 q.1) (Γ.prod (Measure.pi fun _ => m)) := by
  have hm := hF.measurable_Psi2 b s
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun ξ =>
    hF.integrable_Psi_x b s ξ, ?_⟩
  refine Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ => m)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp_rw [Real.norm_of_nonneg (Psi_nonneg (m := m) b _ _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun x => Psi_nonneg (m := m) b x ξ)]
  exact integral_Psi_le b s ξ

/-- A bounded measurable function times `Ψ` is integrable on `Γ ⊗ m^{⊗s}`. -/
lemma FOK.integrable_bdd_Psi (hF : FOK m H a κ Y) (b : ℝ) (s : ℕ) {g : (ℕ → ℝ) × (Fin s → C) → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ q, |g q| ≤ B) :
    Integrable (fun q => g q * Psi m H Y b q.2 q.1) (Γ.prod (Measure.pi fun _ => m)) :=
  (hF.integrable_Psi2 b s).bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q)

/-- For `m^{⊗s}`-almost every `x`, `Ψ_x` is integrable under `Γ`. -/
lemma FOK.ae_integrable_Psi (hF : FOK m H a κ Y) (b : ℝ) (s : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin s => m), Integrable (Psi m H Y b x) Γ :=
  (hF.integrable_Psi2 b s).prod_left_ae

lemma FOK.measurable_Y2 (hF : FOK m H a κ Y) {s : ℕ} (i₀ : Fin s) :
    Measurable fun q : (ℕ → ℝ) × (Fin s → C) => Y q.1 (q.2 i₀) :=
  hF.Ym.comp (measurable_fst.prodMk ((measurable_pi_apply i₀).comp measurable_snd))

/-- `|Y(x_{i₀})| Ψ` is integrable on `Γ ⊗ m^{⊗s}`, with integral at most `M_{2s|b|}`. -/
lemma FOK.integrable_absY_Psi (hF : FOK m H a κ Y) (b : ℝ) {s : ℕ} (i₀ : Fin s) :
    Integrable (fun q : (ℕ → ℝ) × (Fin s → C) => |Y q.1 (q.2 i₀)| * Psi m H Y b q.2 q.1)
        (Γ.prod (Measure.pi fun _ => m)) ∧
      ∫ q, |Y q.1 (q.2 i₀)| * Psi m H Y b q.2 q.1 ∂(Γ.prod (Measure.pi fun _ => m)) ≤ Mc (2 * s * |b|) := by
  have hm : Measurable fun q : (ℕ → ℝ) × (Fin s → C) => |Y q.1 (q.2 i₀)| * Psi m H Y b q.2 q.1 :=
    (hF.measurable_Y2 i₀).abs.mul (hF.measurable_Psi2 b s)
  have hP := hF.integrable_Psi2 b s
  have hMc : 0 ≤ Mc (2 * s * |b|) := by
    unfold Mc
    exact div_nonneg (integral_nonneg fun t => mul_nonneg (abs_nonneg _) (exp_pos _).le) (Dc_pos _).le
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin s => m),
      Integrable (fun ξ => |Y ξ (x i₀)| * Psi m H Y b x ξ) Γ ∧
      ∫ ξ, |Y ξ (x i₀)| * Psi m H Y b x ξ ∂Γ ≤ Mc (2 * s * |b|) * ∫ ξ, Psi m H Y b x ξ ∂Γ := by
    filter_upwards [hF.ae_integrable_Psi b s] with x hx
    obtain ⟨h1, h2, -⟩ := hF.stein_x b x i₀ hx
    refine ⟨?_, h2⟩
    refine h1.abs.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [abs_mul, abs_of_nonneg (Psi_nonneg (m := m) b x ξ)]
  have hint : Integrable (fun q : (ℕ → ℝ) × (Fin s → C) => |Y q.1 (q.2 i₀)| * Psi m H Y b q.2 q.1)
      (Γ.prod (Measure.pi fun _ => m)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨hae.mono fun x hx => hx.1, ?_⟩
    refine (hP.integral_prod_right.const_mul (Mc (2 * s * |b|))).mono'
      (hm.norm.stronglyMeasurable.integral_prod_left' (μ := Γ)).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun ξ => norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Psi_nonneg (m := m) b x _))]
    exact hx.2
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  calc ∫ x, ∫ ξ, |Y ξ (x i₀)| * Psi m H Y b x ξ ∂Γ ∂(Measure.pi fun _ => m)
      ≤ ∫ x, Mc (2 * s * |b|) * ∫ ξ, Psi m H Y b x ξ ∂Γ ∂(Measure.pi fun _ => m) :=
        integral_mono_ae hint.integral_prod_right (hP.integral_prod_right.const_mul _) (hae.mono fun x hx => hx.2)
    _ = Mc (2 * s * |b|) * ∫ ξ, ∫ x, Psi m H Y b x ξ ∂(Measure.pi fun _ => m) ∂Γ := by
        rw [integral_const_mul, ← integral_prod_symm _ hP, integral_prod _ hP]
    _ ≤ Mc (2 * s * |b|) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hMc
        calc ∫ ξ, ∫ x, Psi m H Y b x ξ ∂(Measure.pi fun _ => m) ∂Γ ≤ ∫ ξ, (1 : ℝ) ∂Γ :=
              integral_mono hP.integral_prod_left (integrable_const _) fun ξ => integral_Psi_le b s ξ
          _ = 1 := by simp
    _ = _ := mul_one _


/-- `K/Z` is the Gibbs average of `κ(c₀,·)`. -/
lemma Kf_div_Zf (b : ℝ) (c₀ : C) (ξ : ℕ → ℝ) :
    Kf m H κ Y b c₀ ξ / Zf m H Y b ξ = ∫ c, κ c₀ c ∂(Gb m H Y b ξ) := by
  unfold Gb; rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]; unfold Kf Zf; simp_rw [mul_comm]

lemma mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy0 : 0 ≤ |y|) (hy : |y| ≤ 1) : |x| * |y| ≤ 1 :=
  (mul_le_mul hx hy hy0 zero_le_one).trans_eq (one_mul 1)

/-- Splitting off the last replica. -/
lemma integral_pi_last (μ : Measure C) [IsFiniteMeasure μ] {s : ℕ} {F : (Fin s → C) → C → ℝ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ} (hB : ∀ y c, |F y c| ≤ B) :
    ∫ x : Fin (s + 1) → C, F (fun i => x i.castSucc) (x (Fin.last s)) ∂(Measure.pi fun _ => μ) =
      ∫ y, ∫ c, F y c ∂μ ∂(Measure.pi fun _ => μ) := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) => μ) (Fin.last s)
  have hg : Measurable fun q : C × (Fin s → C) => F q.2 q.1 :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  have hint : Integrable (fun q : C × (Fin s → C) => F q.2 q.1) (μ.prod (Measure.pi fun _ => μ)) :=
    Integrable.of_bound hg.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB _ _)
  rw [← integral_prod_symm _ hint, ← e.integral_comp' (g := fun q : C × (Fin s → C) => F q.2 q.1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]; rfl


lemma FOK.measurable_Kf2 (hF : FOK m H a κ Y) (b : ℝ) :
    Measurable fun q : C × (ℕ → ℝ) => Kf m H κ Y b q.1 q.2 := by
  have hk : Measurable fun z : (C × (ℕ → ℝ)) × C => κ z.1.1 z.2 * exp (hf H Y b z.1.2 z.2) :=
    (hF.κm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hF.measurable_hf b).comp (measurable_fst.snd.prodMk measurable_snd)).exp
  exact (hk.stronglyMeasurable.integral_prod_right' (ν := m)).measurable

/-- **Integration by parts in the replicas, at fixed outer disorder.** For `|φ| ≤ 1`,
`E⟨φ Y(x_{i₀})⟩ = b E⟨φ Σ_i κ(x_{i₀},x_i)⟩ − bs E⟨φ κ(x_{i₀}, x_{s+1})⟩`. -/
theorem FOK.ibp_fix (hF : FOK m H a κ Y) (b : ℝ) {s : ℕ} (i₀ : Fin s) {φ : (Fin s → C) → ℝ}
    (hφm : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) :
    ∫ ξ, ∫ x, φ x * Y ξ (x i₀) ∂(Measure.pi fun _ => Gb m H Y b ξ) ∂Γ =
      b * ∫ ξ, ∫ x, φ x * ∑ i, κ (x i₀) (x i) ∂(Measure.pi fun _ => Gb m H Y b ξ) ∂Γ -
        b * s * ∫ ξ, ∫ x : Fin (s + 1) → C, φ (fun i => x i.castSucc) * κ (x i₀.castSucc) (x (Fin.last s))
          ∂(Measure.pi fun _ => Gb m H Y b ξ) ∂Γ := by
  have hs : s ≠ 0 := fun h => by subst h; exact i₀.elim0
  set μs := Measure.pi fun _ : Fin s => m
  have hP := hF.measurable_Psi2 (m := m) b s
  have hφ2 : Measurable fun q : (ℕ → ℝ) × (Fin s → C) => φ q.2 := hφm.comp measurable_snd
  have hL2 : Measurable fun q : (ℕ → ℝ) × (Fin s → C) => ∑ i, κ (q.2 i₀) (q.2 i) :=
    Finset.measurable_sum _ fun i _ =>
      hF.κm.comp (f := fun q : (ℕ → ℝ) × (Fin s → C) => (q.2 i₀, q.2 i)) (by fun_prop)
  have hKZ2 : Measurable fun q : (ℕ → ℝ) × (Fin s → C) => Kf m H κ Y b (q.2 i₀) q.1 / Zf m H Y b q.1 :=
    ((hF.measurable_Kf2 b).comp (f := fun q : (ℕ → ℝ) × (Fin s → C) => (q.2 i₀, q.1)) (by fun_prop)).div
      ((hF.measurable_Zf (m := m) b).comp (f := fun q : (ℕ → ℝ) × (Fin s → C) => q.1) measurable_fst)
  have hLb : ∀ x : Fin s → C, |∑ i, κ (x i₀) (x i)| ≤ s := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin s))) => hF.κ_abs (x i₀) (x i)
    simpa using this
  -- the three integrands on `Γ ⊗ m^{⊗s}`
  have hY := (hF.integrable_absY_Psi b i₀).1
  have hfY : Integrable (fun q : (ℕ → ℝ) × (Fin s → C) => φ q.2 * Y q.1 (q.2 i₀) * Psi m H Y b q.2 q.1)
      (Γ.prod μs) := by
    refine hY.mono' ((hφ2.mul (hF.measurable_Y2 i₀)).mul hP).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Psi_nonneg (m := m) b _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hφ1 _)) (Psi_nonneg b _ _)
  have hfL := hF.integrable_bdd_Psi b s
    (g := fun q : (ℕ → ℝ) × (Fin s → C) => φ q.2 * ∑ i, κ (q.2 i₀) (q.2 i)) (hφ2.mul hL2) (B := s) fun q => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hLb _) (abs_nonneg _)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg s) (hφ1 _))
  have hfK := hF.integrable_bdd_Psi b s
    (g := fun q : (ℕ → ℝ) × (Fin s → C) => φ q.2 * (Kf m H κ Y b (q.2 i₀) q.1 / Zf m H Y b q.1))
    (hφ2.mul hKZ2) (B := 1) fun q => by
    rw [abs_mul]; exact mul_le_one' (hφ1 _) (abs_nonneg _) (hF.Kf_div_abs b _ _)
  -- Step 1: the left side as an integral on the product
  have h1 : ∫ ξ, ∫ x, φ x * Y ξ (x i₀) ∂(Measure.pi fun _ => Gb m H Y b ξ) ∂Γ =
      ∫ q, φ q.2 * Y q.1 (q.2 i₀) * Psi m H Y b q.2 q.1 ∂(Γ.prod μs) := by
    rw [integral_prod _ hfY]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => hF.integral_Gb b hs ξ _)
  -- Step 2: integrate by parts in `ξ` for almost every `x`
  have h2 : ∫ q, φ q.2 * Y q.1 (q.2 i₀) * Psi m H Y b q.2 q.1 ∂(Γ.prod μs) =
      ∫ q, (b * (φ q.2 * (∑ i, κ (q.2 i₀) (q.2 i)) * Psi m H Y b q.2 q.1) -
        b * s * (φ q.2 * (Kf m H κ Y b (q.2 i₀) q.1 / Zf m H Y b q.1) * Psi m H Y b q.2 q.1)) ∂(Γ.prod μs) := by
    have hfLK : Integrable (fun q : (ℕ → ℝ) × (Fin s → C) =>
        b * (φ q.2 * (∑ i, κ (q.2 i₀) (q.2 i)) * Psi m H Y b q.2 q.1) -
        b * s * (φ q.2 * (Kf m H κ Y b (q.2 i₀) q.1 / Zf m H Y b q.1) * Psi m H Y b q.2 q.1)) (Γ.prod μs) :=
      (hfL.const_mul b).sub (hfK.const_mul (b * s))
    rw [integral_prod_symm _ hfY, integral_prod_symm _ hfLK]
    refine integral_congr_ae ?_
    filter_upwards [hF.ae_integrable_Psi b s] with x hx
    have e := (hF.stein_x b x i₀ hx).2.2
    calc ∫ ξ, φ x * Y ξ (x i₀) * Psi m H Y b x ξ ∂Γ = φ x * ∫ ξ, Y ξ (x i₀) * Psi m H Y b x ξ ∂Γ := by
          rw [← integral_const_mul]; simp_rw [mul_assoc]
      _ = φ x * ∫ ξ, b * (∑ i, κ (x i₀) (x i) - s * Kf m H κ Y b (x i₀) ξ / Zf m H Y b ξ) *
            Psi m H Y b x ξ ∂Γ := by rw [e]
      _ = _ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          simp only; ring
  -- Step 3: back to Gibbs averages
  have h3 : ∫ q, φ q.2 * (∑ i, κ (q.2 i₀) (q.2 i)) * Psi m H Y b q.2 q.1 ∂(Γ.prod μs) =
      ∫ ξ, ∫ x, φ x * ∑ i, κ (x i₀) (x i) ∂(Measure.pi fun _ => Gb m H Y b ξ) ∂Γ := by
    rw [integral_prod _ hfL]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (hF.integral_Gb b hs ξ _).symm)
  have h4 : ∫ q, φ q.2 * (Kf m H κ Y b (q.2 i₀) q.1 / Zf m H Y b q.1) * Psi m H Y b q.2 q.1 ∂(Γ.prod μs) =
      ∫ ξ, ∫ x : Fin (s + 1) → C, φ (fun i => x i.castSucc) * κ (x i₀.castSucc) (x (Fin.last s))
          ∂(Measure.pi fun _ => Gb m H Y b ξ) ∂Γ := by
    rw [integral_prod _ hfK]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have : IsFiniteMeasure (Gb m H Y b ξ) := by unfold Gb; infer_instance
    simp only
    rw [← hF.integral_Gb b hs ξ (fun x => φ x * (Kf m H κ Y b (x i₀) ξ / Zf m H Y b ξ))]
    have hFm : Measurable (Function.uncurry fun (y : Fin s → C) (c : C) => φ y * κ (y i₀) c) :=
      (hφm.comp measurable_fst).mul (hF.κm.comp (f := fun q : (Fin s → C) × C => (q.1 i₀, q.2)) (by fun_prop))
    rw [integral_pi_last (Gb m H Y b ξ) (F := fun y c => φ y * κ (y i₀) c) hFm (B := 1)
      fun y c => by rw [abs_mul]; exact mul_le_one' (hφ1 _) (abs_nonneg _) (hF.κ_abs _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [integral_const_mul, Kf_div_Zf]
  rw [h1, h2, integral_sub (hfL.const_mul b) (hfK.const_mul (b * s)), integral_const_mul, integral_const_mul,
    h3, h4]


/-- Each value of the field is standard Gaussian. -/
lemma FOK.law_Y (hF : FOK m H a κ Y) (c : C) : Γ.map (fun ξ => Y ξ c) = gaussianReal 0 1 := by
  obtain ⟨N, hN⟩ := hF.supp c
  have hu := hF.sq_sum hN
  have e : (fun ξ => Y ξ c) = lin (a c) N := funext fun ξ => hF.Y_lin hN ξ
  rw [e]
  exact law_lin (a c) N hu ((isGP_joint (a c) N).hasGaussianLaw_eval (Sum.inl ()))

lemma FOK.integral_exp_Y (hF : FOK m H a κ Y) (b : ℝ) (c : C) :
    Integrable (fun ξ => exp (b * Y ξ c)) Γ ∧ ∫ ξ, exp (b * Y ξ c) ∂Γ = exp (b ^ 2 / 2) := by
  have hm : Measurable fun ξ => Y ξ c := hF.Ym.comp (measurable_id.prodMk measurable_const)
  have hl := hF.law_Y c
  have hi : Integrable (fun t : ℝ => exp (b * t)) (Γ.map fun ξ => Y ξ c) := by
    rw [hl]; simpa [mul_comm] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).1 hi, ?_⟩
  have := integral_map (μ := Γ) hm.aemeasurable (f := fun t : ℝ => exp (b * t))
    (by fun_prop : Continuous fun t : ℝ => exp (b * t)).aestronglyMeasurable
  rw [← this, hl]
  have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) b
  simp only [mgf, id] at h2
  rw [h2]; simp

/-- For almost every `ξ` the Gibbs weight is integrable, so `G_ξ` is a probability measure. -/
lemma FOK.ae_integrable_exp (hF : FOK m H a κ Y) (b : ℝ) :
    ∀ᵐ ξ ∂Γ, Integrable (fun c => exp (hf H Y b ξ c)) m := by
  have hm : Measurable fun q : (ℕ → ℝ) × C => exp (hf H Y b q.1 q.2) := (hF.measurable_hf b).exp
  have he : ∀ q : (ℕ → ℝ) × C, exp (hf H Y b q.1 q.2) = exp (H q.2) * exp (b * Y q.1 q.2) := fun q => by
    rw [hf, exp_add]
  have hint : Integrable (fun q : (ℕ → ℝ) × C => exp (hf H Y b q.1 q.2)) (Γ.prod m) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun c => ?_, ?_⟩
    · exact ((hF.integral_exp_Y b c).1.const_mul (exp (H c))).congr
        (Filter.Eventually.of_forall fun ξ => (he (ξ, c)).symm)
    · refine (hF.hHi.mul_const (exp (b ^ 2 / 2))).congr (Filter.Eventually.of_forall fun c => ?_)
      simp_rw [Real.norm_of_nonneg (exp_pos _).le]
      rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ => he (ξ, c))]
      change _ = ∫ ξ, exp (H c) * exp (b * Y ξ c) ∂Γ
      rw [integral_const_mul, (hF.integral_exp_Y b c).2]
  exact hint.prod_right_ae

lemma FOK.ae_prob (hF : FOK m H a κ Y) (b : ℝ) : ∀ᵐ ξ ∂Γ, IsProbabilityMeasure (Gb m H Y b ξ) := by
  filter_upwards [hF.ae_integrable_exp b] with ξ hξ
  exact isProbabilityMeasure_tilted hξ


/-- For almost every `ξ`, `Y(ξ,·)` is integrable under `G_ξ`. -/
lemma FOK.ae_integrable_Y (hF : FOK m H a κ Y) (b : ℝ) :
    ∀ᵐ ξ ∂Γ, Integrable (Y ξ) (Gb m H Y b ξ) := by
  set K := ∫ t, |t| * exp (|b| * |t|) ∂(gaussianReal 0 1)
  have hm : Measurable fun q : (ℕ → ℝ) × C => exp (hf H Y b q.1 q.2) * Y q.1 q.2 :=
    (hF.measurable_hf b).exp.mul hF.Ym
  have hY1 : ∀ c, Integrable (fun ξ => |Y ξ c| * exp (|b| * |Y ξ c|)) Γ ∧
      ∫ ξ, |Y ξ c| * exp (|b| * |Y ξ c|) ∂Γ = K := fun c => by
    have hmc : Measurable fun ξ => Y ξ c := hF.Ym.comp (measurable_id.prodMk measurable_const)
    have hl := hF.law_Y c
    have hi : Integrable (fun t : ℝ => |t| * exp (|b| * |t|)) (Γ.map fun ξ => Y ξ c) := by
      rw [hl]; exact integrable_abs_mul_exp_abs _
    refine ⟨(integrable_map_measure hi.aestronglyMeasurable hmc.aemeasurable).1 hi, ?_⟩
    rw [← integral_map (μ := Γ) hmc.aemeasurable hi.aestronglyMeasurable, hl]
  have hb : ∀ q : (ℕ → ℝ) × C, ‖exp (hf H Y b q.1 q.2) * Y q.1 q.2‖ ≤
      exp (H q.2) * (|Y q.1 q.2| * exp (|b| * |Y q.1 q.2|)) := fun q => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), hf, exp_add]
    have : exp (b * Y q.1 q.2) ≤ exp (|b| * |Y q.1 q.2|) := by
      rw [exp_le_exp, ← abs_mul]; exact le_abs_self _
    rw [mul_assoc, mul_comm (exp (b * Y q.1 q.2))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (abs_nonneg _)) (exp_pos _).le
  have hint : Integrable (fun q : (ℕ → ℝ) × C => exp (hf H Y b q.1 q.2) * Y q.1 q.2) (Γ.prod m) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun c => ?_, ?_⟩
    · exact ((hY1 c).1.const_mul (exp (H c))).mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => hb (ξ, c))
    · refine (hF.hHi.mul_const K).mono'
        (hm.norm.stronglyMeasurable.integral_prod_left' (μ := Γ)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun c => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← (hY1 c).2, ← integral_const_mul]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((hY1 c).1.const_mul _) (Filter.Eventually.of_forall fun ξ => hb (ξ, c))
  filter_upwards [hint.prod_right_ae, hF.ae_integrable_exp b] with ξ hξ he
  unfold Gb
  rw [integrable_tilted_iff he]
  simpa using hξ

end GaussianComparison.Cascade.GGIbp
