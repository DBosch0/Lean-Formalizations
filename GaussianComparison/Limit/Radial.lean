/-
`lem:radial` (quenched radial large deviations).

**Status: complete.** `lem_radial` is proved (no `sorry`).

The paper's proof tilts the spectral measure of `XᵀX` given `X`, using the edge and bulk limits of the
Marchenko–Pastur law. Here the lemma is proved without random-matrix limits. A random code of rate slightly
above `I(r)` has, with high probability, a codeword with `|XR_i|²/n ≈ r`. This follows from a second moment over
`X` and Gaussian concentration of the `1`-Lipschitz function `min_i | |X R_i| − √(rn) |`. A union bound then shows
that the conditional probability of the window is at least `1/(2M)`. The window condition `(1 − r)² < 1/α` enters
through the pair average of `prop:fixedcode`. The case `r = 1` is Chebyshev's inequality.
-/
import GaussianComparison.Limit.PureCode

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Gaussian moment generating functions -/

lemma integral_exp_neg_mul_sq_N01' {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    ∫ x : ℝ, exp (-a * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) = (1 + 2 * a) ^ (-(1 / 2 : ℝ)) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hexp : ∀ x : ℝ, (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) * exp (-a * x ^ 2) =
      (√(2 * π))⁻¹ * exp (-(a + 1 / 2) * x ^ 2) := fun x => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_gaussian (a + 1 / 2)]
  have h1 : 0 < 1 + 2 * a := by linarith
  have h2 : (√(2 * π))⁻¹ * √(π / (a + 1 / 2)) = (√(1 + 2 * a))⁻¹ := by
    rw [Real.sqrt_div pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
    have h3 : √(a + 1 / 2) = √(1 + 2 * a) / √2 := by
      rw [← Real.sqrt_div (by linarith)]
      congr 1; ring
    rw [h3]
    have hsp : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hs1 : √(1 + 2 * a) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    field_simp [hsp, hs2, hs1]
  rw [h2, Real.rpow_neg h1.le, Real.sqrt_eq_rpow]

lemma integral_comp_mp' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at h
  exact h.symm

set_option maxHeartbeats 1600000 in
/-- The joint moment generating function of `(|XR₁|², |XR₂|²)` along the diagonal, for `u > −1/2`. -/
lemma pair_mgf {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {R₁ R₂ : Mat p 1} (hR₁ : R₁ ∈ shell p one1) (hR₂ : R₂ ∈ shell p one1) {u : ℝ} (hu : -(1 / 2 : ℝ) < u) :
    ∫ ω, exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂))) ∂(gam n p 1) =
      ((1 + u) ^ 2 - u ^ 2 * (frob R₁ R₂ / p) ^ 2) ^ (-(n : ℝ) / 2) := by
  set q := frob R₁ R₂ / p
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hf1 : frob R₁ R₁ = p := by rw [frob_eq_trace_of_shell hR₁]; simp [one1, Matrix.trace]
  have hf2 : frob R₂ R₂ = p := by rw [frob_eq_trace_of_shell hR₂]; simp [one1, Matrix.trace]
  have hq_abs : |q| ≤ 1 := by
    simp only [q, abs_div, abs_of_pos hp0, div_le_one hp0]
    have h := abs_frob_le R₁ R₂
    rw [hf1, hf2, Real.mul_self_sqrt hp0.le] at h
    exact h
  have hq_sq : q ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2).trans (by norm_num)
  by_cases hq1 : |q| = 1
  · have hq2 : q ^ 2 = 1 := by rw [← sq_abs, hq1]; norm_num
    have hR2_eq : R₂ = q • R₁ := by
      have hdiff : frob (R₂ - q • R₁) (R₂ - q • R₁) = 0 := by
        have hexp : frob (R₂ - q • R₁) (R₂ - q • R₁) =
            frob R₂ R₂ - 2 * q * frob R₁ R₂ + q ^ 2 * frob R₁ R₁ := by
          simp only [frob, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          calc ∑ i, ∑ j, (R₂ i j - q * R₁ i j) * (R₂ i j - q * R₁ i j)
              = ∑ i, ∑ j, (R₂ i j * R₂ i j - 2 * q * (R₁ i j * R₂ i j) + q ^ 2 * (R₁ i j * R₁ i j)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h12 : frob R₁ R₂ = q * p := (div_eq_iff hp0.ne').1 rfl
        rw [hexp, hf1, hf2, h12]
        nlinarith [hq2]
      ext i j
      have hnn : ∀ i' : Fin p, 0 ≤ ∑ j' : Fin 1, (R₂ i' j' - q * R₁ i' j') * (R₂ i' j' - q * R₁ i' j') :=
        fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hnn i').1 hdiff i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => mul_self_nonneg _).1 hi j (Finset.mem_univ j)
      have h0 := mul_self_eq_zero.1 hj
      simp only [Matrix.smul_apply, smul_eq_mul]; linarith
    have hsq_eq : ∀ ω : Noise n p 1 → ℝ,
        sqn (Xc ω * R₁) + sqn (Xc ω * R₂) = 2 * sqn (Xc ω * R₁) := fun ω => by
      rw [hR2_eq, Matrix.mul_smul]
      have h2 : sqn (q • (Xc ω * R₁)) = q ^ 2 * sqn (Xc ω * R₁) := by
        simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h2, hq2, one_mul]; ring
    simp_rw [hsq_eq]
    -- Use `lem_process` (`k = 1`) to replace `Xc ω * R₁` by `hc ω`
    have hlaw := (lem_process (n := n) (p := p) (k := 1) hp one1 one1 (by simp [one1])
      ({0} : Set (Mat n 1)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
      (fun _ h => absurd h (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
      ⟨(integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V1, Vt, mmSet]),
       (integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V0, Vt, mmSet])⟩
      (fun _ h => absurd h (Set.notMem_empty _))).2.2.2.1 R₁ hR₁
    have hcont_g : Continuous (fun y : Mat n 1 => exp (-(u / 2) * (2 * sqn y))) := by
      refine Real.continuous_exp.comp ?_
      simp only [sqn, frob]; fun_prop
    have hXc_m : Measurable (fun ω : Noise n p 1 → ℝ => Xc ω * R₁) := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
      simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
    have hhc_m : Measurable (fun ω : Noise n p 1 → ℝ => hc ω * one1ᵀ) := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
      simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
    have heq_hc : ∫ ω, exp (-(u / 2) * (2 * sqn (Xc ω * R₁))) ∂(gam n p 1) =
        ∫ ω, exp (-u * sqn (hc ω)) ∂(gam n p 1) := by
      have h1 : ∫ ω, exp (-(u / 2) * (2 * sqn (Xc ω * R₁))) ∂(gam n p 1) =
          ∫ y, exp (-(u / 2) * (2 * sqn y)) ∂((gam n p 1).map (fun ω => Xc ω * R₁)) := by
        rw [integral_map hXc_m.aemeasurable hcont_g.aestronglyMeasurable]
      have h2 : ∫ y, exp (-(u / 2) * (2 * sqn y)) ∂((gam n p 1).map (fun ω => hc ω * one1ᵀ)) =
          ∫ ω, exp (-(u / 2) * (2 * sqn (hc ω * one1ᵀ))) ∂(gam n p 1) :=
        integral_map hhc_m.aemeasurable hcont_g.aestronglyMeasurable
      rw [h1, hlaw, h2]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [one1, Matrix.transpose_one, Matrix.mul_one]
      congr 1; ring
    rw [heq_hc]
    let f : Noise n p 1 → ℝ → ℝ := fun e x =>
      match e with | Sum.inr (Sum.inr _) => exp (-u * x ^ 2) | _ => 1
    have hprod : ∀ ω : Noise n p 1 → ℝ, exp (-u * sqn (hc ω)) = ∏ e : Noise n p 1, f e (ω e) := fun ω => by
      have hsq : sqn (hc ω) = ∑ r : Fin n, ω (Sum.inr (Sum.inr (r, 0))) ^ 2 := by
        simp [sqn, frob, hc, Xof, Matrix.of_apply, pow_two]
      rw [hsq, Finset.mul_sum, Real.exp_sum]
      have hsplit : ∏ e : Noise n p 1, f e (ω e) =
          (∏ _e : Fin n × Fin p, (1 : ℝ)) * ((∏ _e : Fin p × Fin 1, (1 : ℝ)) *
            ∏ e : Fin n × Fin 1, exp (-u * ω (Sum.inr (Sum.inr e)) ^ 2)) := by
        simp [Fintype.prod_sum_type, f]
      rw [hsplit]; simp [Fintype.prod_prod_type]
    simp_rw [hprod]
    have hpi := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
    change ∫ ω, (∏ e : Noise n p 1, f e (ω e)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = _
    rw [hpi]
    have hsplit : ∏ e : Noise n p 1, ∫ x, f e x ∂(ProbabilityTheory.gaussianReal 0 1) =
        ∏ _e : Fin n × Fin 1, (1 + 2 * u) ^ (-(1 / 2 : ℝ)) := by
      simp only [Fintype.prod_sum_type, f, integral_const, probReal_univ, one_smul, Finset.prod_const_one, one_mul]
      exact Finset.prod_congr rfl fun _ _ => integral_exp_neg_mul_sq_N01' (by linarith)
    rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have halg : (1 + u) ^ 2 - u ^ 2 * q ^ 2 = 1 + 2 * u := by rw [hq2]; ring
    rw [halg]; congr 1; ring
  · -- Case `|q| < 1`: use `lem_process` with `k = 2`!
    have hq_lt : |q| < 1 := lt_of_le_of_ne hq_abs hq1
    have h1pq : 0 < 1 + q := by linarith [(abs_lt.1 hq_lt).1]
    have h1mq : 0 < 1 - q := by linarith [(abs_lt.1 hq_lt).2]
    let R : Mat p 2 := Matrix.of fun c a =>
      if a = 0 then (√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0)
      else (√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0)
    have hR_shell : R ∈ shell p (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      show Rᵀ * R = (p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have h12 : frob R₁ R₂ = q * p := (div_eq_iff hp0.ne').1 rfl
      have hsum1 : ∑ c : Fin p, R₁ c 0 * R₁ c 0 = p := by simpa [frob] using hf1
      have hsum2 : ∑ c : Fin p, R₂ c 0 * R₂ c 0 = p := by simpa [frob] using hf2
      have hsum12 : ∑ c : Fin p, R₁ c 0 * R₂ c 0 = q * p := by simpa [frob] using h12
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          mul_one, mul_zero]
      · have hsp : ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 + R₂ c 0) = 2 * (1 + q) * p := by
          calc ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 + R₂ c 0)
              = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 + 2 * (R₁ c 0 * R₂ c 0) + R₂ c 0 * R₂ c 0) :=
                Finset.sum_congr rfl fun c _ => by ring
            _ = p + 2 * (q * p) + p := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hsum2, hsum12]
            _ = 2 * (1 + q) * p := by ring
        calc ∑ c : Fin p, (√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0) * ((√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0))
            = ((√(2 * (1 + q)))⁻¹) ^ 2 * ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 + R₂ c 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = (2 * (1 + q))⁻¹ * (2 * (1 + q) * p) := by
              rw [inv_pow, Real.sq_sqrt (by positivity), hsp]
          _ = p := by field_simp [(by positivity : 2 * (1 + q) ≠ 0)]
      · have h0 : ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 - R₂ c 0) = 0 := by
          calc ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 - R₂ c 0)
              = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 - R₂ c 0 * R₂ c 0) :=
                Finset.sum_congr rfl fun c _ => by ring
            _ = p - p := by rw [Finset.sum_sub_distrib, hsum1, hsum2]
            _ = 0 := sub_self _
        calc ∑ c : Fin p, (√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0) * ((√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0))
            = (√(2 * (1 + q)))⁻¹ * (√(2 * (1 - q)))⁻¹ * ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 - R₂ c 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = 0 := by rw [h0, mul_zero]
      · have h0 : ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 + R₂ c 0) = 0 := by
          calc ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 + R₂ c 0)
              = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 - R₂ c 0 * R₂ c 0) :=
                Finset.sum_congr rfl fun c _ => by ring
            _ = p - p := by rw [Finset.sum_sub_distrib, hsum1, hsum2]
            _ = 0 := sub_self _
        calc ∑ c : Fin p, (√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0) * ((√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0))
            = (√(2 * (1 - q)))⁻¹ * (√(2 * (1 + q)))⁻¹ * ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 + R₂ c 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = 0 := by rw [h0, mul_zero]
      · have hsm : ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 - R₂ c 0) = 2 * (1 - q) * p := by
          calc ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 - R₂ c 0)
              = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 - 2 * (R₁ c 0 * R₂ c 0) + R₂ c 0 * R₂ c 0) :=
                Finset.sum_congr rfl fun c _ => by ring
            _ = p - 2 * (q * p) + p := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2, hsum12]
            _ = 2 * (1 - q) * p := by ring
        calc ∑ c : Fin p, (√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0) * ((√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0))
            = ((√(2 * (1 - q)))⁻¹) ^ 2 * ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 - R₂ c 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = (2 * (1 - q))⁻¹ * (2 * (1 - q) * p) := by
              rw [inv_pow, Real.sq_sqrt (by positivity), hsm]
          _ = p := by field_simp [(by positivity : 2 * (1 - q) ≠ 0)]
    -- Parallelogram identity: `sqn (X R₁) + sqn (X R₂) = ∑ r, ((1+q) (X R)_{r,0}² + (1-q) (X R)_{r,1}²)`
    let Q2 : Mat n 2 → ℝ := fun Y => ∑ r : Fin n, ((1 + q) * Y r 0 ^ 2 + (1 - q) * Y r 1 ^ 2)
    have hpara : ∀ X : Matrix (Fin n) (Fin p) ℝ,
        sqn (X * R₁) + sqn (X * R₂) = Q2 (X * R) := fun X => by
      simp only [sqn, frob, Q2, Fin.sum_univ_one]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h0 : (X * R) r 0 = (√(2 * (1 + q)))⁻¹ * ((X * R₁) r 0 + (X * R₂) r 0) := by
        simp only [Matrix.mul_apply, R, Matrix.of_apply, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      have h1 : (X * R) r 1 = (√(2 * (1 - q)))⁻¹ * ((X * R₁) r 0 - (X * R₂) r 0) := by
        simp only [Matrix.mul_apply, R, Matrix.of_apply, one_ne_zero, ↓reduceIte, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [h0, h1, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : 1 + q ≠ 0), (by positivity : 1 - q ≠ 0)]
      ring
    -- Relate `gam n p 1` and `gam n p 2` via their common `Sum.inl` marginal `gaussV (Fin n × Fin p) 1`
    have hmp_inl : ∀ k : ℕ, MeasurePreserving (fun ω : Noise n p k → ℝ => fun e : Fin n × Fin p => ω (Sum.inl e))
        (gam n p k) (gaussV (E := Fin n × Fin p) 1) := fun k => by
      refine ⟨Measurable.of_eval fun e => measurable_pi_apply (Sum.inl e), ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      have hm : Measurable (fun ω : Noise n p k → ℝ => fun e : Fin n × Fin p => ω (Sum.inl e)) :=
        Measurable.of_eval fun e => measurable_pi_apply (Sum.inl e)
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
      have hpre : (fun ω : Noise n p k → ℝ => fun e : Fin n × Fin p => ω (Sum.inl e)) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun e : Noise n p k => match e with | Sum.inl ij => s ij | _ => Set.univ) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_univ_pi]
        exact ⟨fun h e => by rcases e with ij | _ | _ <;> [exact h ij; trivial; trivial], fun h ij => h (Sum.inl ij)⟩
      rw [hpre]
      change (Measure.pi fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) _ = _
      rw [Measure.pi_pi]; simp [Fintype.prod_sum_type]
    let G : (Fin n × Fin p → ℝ) → ℝ := fun Xv => exp (-(u / 2) * Q2 (((√(p : ℝ))⁻¹ • Xof Xv) * R))
    have hG_int : AEStronglyMeasurable G (gaussV (E := Fin n × Fin p) 1) := by
      refine (Real.continuous_exp.comp ?_).aestronglyMeasurable
      simp only [Q2, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
    have h12_eq : ∫ ω, exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂))) ∂(gam n p 1) =
        ∫ ω, exp (-(u / 2) * Q2 (Xc ω * R)) ∂(gam n p 2) := by
      simp_rw [hpara]
      exact (integral_comp_mp' (hmp_inl 1) hG_int).trans (integral_comp_mp' (hmp_inl 2) hG_int).symm
    rw [h12_eq]
    -- Apply `lem_process` with `k = 2` to replace `Xc ω * R` by `hc ω`
    have hlaw2 := (lem_process (n := n) (p := p) (k := 2) hp (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (by simp)
      ({0} : Set (Mat n 2)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
      (fun _ h => absurd h (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
      ⟨(integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V1, Vt, mmSet]),
       (integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V0, Vt, mmSet])⟩
      (fun _ h => absurd h (Set.notMem_empty _))).2.2.2.1 R hR_shell
    have hcont_Q : Continuous (fun Y : Mat n 2 => exp (-(u / 2) * Q2 Y)) := by
      refine Real.continuous_exp.comp ?_
      simp only [Q2]; fun_prop
    have hXc2_m : Measurable (fun ω : Noise n p 2 → ℝ => Xc ω * R) := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
      simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
    have hhc2_m : Measurable (fun ω : Noise n p 2 → ℝ => hc ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
      simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
    have heq_hc2 : ∫ ω, exp (-(u / 2) * Q2 (Xc ω * R)) ∂(gam n p 2) =
        ∫ ω, exp (-(u / 2) * Q2 (hc ω)) ∂(gam n p 2) := by
      have ha : ∫ ω, exp (-(u / 2) * Q2 (Xc ω * R)) ∂(gam n p 2) =
          ∫ Y, exp (-(u / 2) * Q2 Y) ∂((gam n p 2).map (fun ω => Xc ω * R)) :=
        (integral_map hXc2_m.aemeasurable hcont_Q.aestronglyMeasurable).symm
      have hb : ∫ Y, exp (-(u / 2) * Q2 Y) ∂((gam n p 2).map (fun ω => hc ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) =
          ∫ ω, exp (-(u / 2) * Q2 (hc ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) ∂(gam n p 2) :=
        integral_map hhc2_m.aemeasurable hcont_Q.aestronglyMeasurable
      rw [ha, hlaw2, hb]
      simp only [Matrix.transpose_one, Matrix.mul_one]
    rw [heq_hc2]
    -- Factor over `Noise n p 2`
    let f : Noise n p 2 → ℝ → ℝ := fun e x =>
      match e with
      | Sum.inr (Sum.inr (_, a)) =>
          if a = 0 then exp (-(u * (1 + q) / 2) * x ^ 2) else exp (-(u * (1 - q) / 2) * x ^ 2)
      | _ => 1
    have hprod : ∀ ω : Noise n p 2 → ℝ, exp (-(u / 2) * Q2 (hc ω)) = ∏ e : Noise n p 2, f e (ω e) := fun ω => by
      simp only [Q2, Finset.mul_sum, Real.exp_sum, mul_add, Real.exp_add]
      have hsplit : ∏ e : Noise n p 2, f e (ω e) =
          (∏ _e : Fin n × Fin p, (1 : ℝ)) * ((∏ _e : Fin p × Fin 2, (1 : ℝ)) *
            ∏ r : Fin n, ∏ a : Fin 2, f (Sum.inr (Sum.inr (r, a))) (ω (Sum.inr (Sum.inr (r, a))))) := by
        simp [Fintype.prod_sum_type, Fintype.prod_prod_type, f]
      rw [hsplit]
      simp only [Finset.prod_const_one, one_mul, Fin.prod_univ_two, f, ↓reduceIte, one_ne_zero]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [hc, Xof, Matrix.of_apply]
      congr 1 <;> congr 1 <;> ring
    simp_rw [hprod]
    have hpi := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Noise n p 2 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
    change ∫ ω, (∏ e : Noise n p 2, f e (ω e)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = _
    rw [hpi]
    have hsplit : ∏ e : Noise n p 2, ∫ x, f e x ∂(ProbabilityTheory.gaussianReal 0 1) =
        ∏ _r : Fin n, ((1 + u * (1 + q)) ^ (-(1 / 2 : ℝ)) * (1 + u * (1 - q)) ^ (-(1 / 2 : ℝ))) := by
      simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, f, integral_const, probReal_univ,
        one_smul, Finset.prod_const_one, one_mul, Fin.prod_univ_two, ↓reduceIte, one_ne_zero]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [integral_exp_neg_mul_sq_N01' (by nlinarith), integral_exp_neg_mul_sq_N01' (by nlinarith)]
      congr 1 <;> congr 1 <;> ring
    rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbase : (1 + u * (1 + q)) ^ (-(1 / 2 : ℝ)) * (1 + u * (1 - q)) ^ (-(1 / 2 : ℝ)) =
        ((1 + u) ^ 2 - u ^ 2 * q ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.mul_rpow (by nlinarith) (by nlinarith)]
      congr 1; ring
    rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith [hq_sq, mul_pos h1pq h1mq])]
    congr 1; ring

/-- Two-point bound for any event on which `|XR₁|² + |XR₂|²` lies on the correct side of `2sn`
(below for `s ≤ 1`, above for `s ≥ 1`). For `s ∈ (0, 2)`. -/
lemma pair_event_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {R₁ R₂ : Mat p 1} (hR₁ : R₁ ∈ shell p one1) (hR₂ : R₂ ∈ shell p one1) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    {E : Set (Noise n p 1 → ℝ)} (hE : MeasurableSet E)
    (hside : ∀ ω ∈ E, (1 - s) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂)) ≤ (1 - s) * (2 * s * n)) :
    (gam n p 1).real E ≤
      exp (-(n : ℝ) * (s - 1 - log s)) * (1 - (1 - s) ^ 2 * (frob R₁ R₂ / p) ^ 2) ^ (-(n : ℝ) / 2) := by
  set q := frob R₁ R₂ / p
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hf1 : frob R₁ R₁ = p := by rw [frob_eq_trace_of_shell hR₁]; simp [one1, Matrix.trace]
  have hf2 : frob R₂ R₂ = p := by rw [frob_eq_trace_of_shell hR₂]; simp [one1, Matrix.trace]
  have hq_abs : |q| ≤ 1 := by
    simp only [q, abs_div, abs_of_pos hp0, div_le_one hp0]
    have h := abs_frob_le R₁ R₂
    rw [hf1, hf2, Real.mul_self_sqrt hp0.le] at h
    exact h
  have hq_sq : q ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2).trans (by norm_num)
  set u : ℝ := (1 - s) / s
  have hu : -(1 / 2 : ℝ) < u := by
    simp only [u]; rw [lt_div_iff₀ hs0]; linarith
  set F : (Noise n p 1 → ℝ) → ℝ := fun ω => exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂)))
  have hmgf := pair_mgf hn hp hR₁ hR₂ hu
  have h1mq2 : 0 < 1 - (1 - s) ^ 2 * q ^ 2 := by
    have h1 : (1 - s) ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (1 - s), hq_sq]
  have hbase_eq : (1 + u) ^ 2 - u ^ 2 * q ^ 2 = s⁻¹ ^ 2 * (1 - (1 - s) ^ 2 * q ^ 2) := by
    simp only [u]; field_simp; ring
  have hpos : 0 < ((1 + u) ^ 2 - u ^ 2 * q ^ 2) ^ (-(n : ℝ) / 2) := by
    rw [hbase_eq]; exact Real.rpow_pos_of_pos (by positivity) _
  have hint : Integrable F (gam n p 1) := by
    by_contra h
    have := integral_undef h
    simp only [F] at this
    rw [hmgf] at this; linarith
  have hsub : E ⊆ {ω | exp (-u * s * n) ≤ F ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, F]
    refine Real.exp_le_exp.2 ?_
    have h := hside ω hω
    have : u * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂)) ≤ u * (2 * s * n) := by
      simp only [u]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs0]; exact h
    linarith
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gam n p 1) (f := F)
    (ae_of_all _ fun ω => (exp_pos _).le) hint (exp (-u * s * n))
  have h2 : (gam n p 1).real E ≤ (gam n p 1).real {ω | exp (-u * s * n) ≤ F ω} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have h3 := (mul_le_mul_of_nonneg_left h2 (exp_pos (-u * s * n)).le).trans h1
  have h4 : exp (u * s * n) * exp (-u * s * n) = 1 := by rw [← Real.exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (u * s * n)).le
  rw [← mul_assoc, h4, one_mul] at h5
  simp only [F] at h5
  rw [hmgf] at h5
  refine h5.trans (le_of_eq ?_)
  rw [hbase_eq, Real.mul_rpow (by positivity) h1mq2.le, ← mul_assoc]
  congr 1
  rw [inv_pow, Real.inv_rpow (sq_nonneg s), ← Real.rpow_neg (sq_nonneg s),
    ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, Real.rpow_def_of_pos hs0, ← Real.exp_add]
  congr 1
  simp only [u]; field_simp; ring

/-! ### A lower bound for `χ²` windows -/

set_option maxHeartbeats 800000 in
/-- `P(|h|²/n ∈ [t − δ, t + δ]) ≥ ½ exp(−(n/2)((t − 1 − log t) + δ|1 − t|/t))` for `n > 2(1 + C₄)t²/δ²`. -/
lemma chi2_window_lb {t δ : ℝ} (ht_pos : 0 < t) (hδ_pos : 0 < δ) (hδt : δ < t) {n p : ℕ} (hn_pos : 0 < n)
    (hn1 : 2 * (1 + C4) / (δ / t) ^ 2 < n) :
    (1 / 2) * exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * |1 - t| / t)) ≤
      (gam n p 1).real {ω | (t - δ) * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ (t + δ) * n} := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  -- Change of measure on `Fin n → ℝ`
  let μ1 : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1
  let μt : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) (Real.toNNReal t)
  have ht_nn : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht_pos.le
  have ht_ne : Real.toNNReal t ≠ 0 := by intro h; have := congrArg NNReal.toReal h; rw [ht_nn] at this; linarith
  let E : Set (Fin n → ℝ) := {x | (t - δ) * n ≤ ∑ r : Fin n, x r ^ 2 ∧ ∑ r : Fin n, x r ^ 2 ≤ (t + δ) * n}
  have hE_meas : MeasurableSet E := by
    have hc : Continuous (fun x : Fin n → ℝ => ∑ r : Fin n, x r ^ 2) := by fun_prop
    exact (measurableSet_le measurable_const hc.measurable).inter (measurableSet_le hc.measurable measurable_const)
  -- Measure-preserving map from `gam n p 1` to `μ1` via `r ↦ hc ω r 0`
  have hmp_hc : MeasurePreserving (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) (gam n p 1) μ1 := by
    have hmap : (gam n p 1).map (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) = μ1 := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      have hmeas_f : Measurable (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) :=
        Measurable.of_eval fun r => measurable_pi_apply (Sum.inr (Sum.inr (r, 0)))
      rw [Measure.map_apply hmeas_f (MeasurableSet.univ_pi hs)]
      have hpre : (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun e : Noise n p 1 =>
            match e with
            | Sum.inr (Sum.inr (r, _)) => s r
            | _ => Set.univ) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ_pi, hc, Xof, Matrix.of_apply]
        constructor
        · intro h e
          rcases e with _ | _ | ⟨r, c⟩
          · trivial
          · trivial
          · fin_cases c; exact h r
        · intro h r
          exact h (Sum.inr (Sum.inr (r, 0)))
      rw [hpre]
      change (Measure.pi fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) _ = _
      rw [Measure.pi_pi]
      simp [Fintype.prod_sum_type, Fintype.prod_prod_type]
    exact ⟨Measurable.of_eval fun r => measurable_pi_apply (Sum.inr (Sum.inr (r, 0))), hmap⟩
  -- Compare `μ1 E` and `μt E` via density ratio w.r.t. `volume`
  have hpi_dens := gaussianPi_eq_withDensity n
  have hdens_ratio : ∀ x ∈ E,
      ENNReal.ofReal (exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * |1 - t| / t))) *
        (∏ r : Fin n, ProbabilityTheory.gaussianPDF 0 (Real.toNNReal t) (x r)) ≤
      ∏ r : Fin n, ProbabilityTheory.gaussianPDF 0 1 (x r) := by
    intro x hx
    have hpt : ∀ r : Fin n,
        ProbabilityTheory.gaussianPDF 0 1 (x r) =
          ENNReal.ofReal (√t * exp (((1 - t) / (2 * t)) * x r ^ 2)) *
            ProbabilityTheory.gaussianPDF 0 (Real.toNNReal t) (x r) := fun r => by
      simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one,
        mul_one, sub_zero, ht_nn]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsq : √t * (√(2 * π * t))⁻¹ = (√(2 * π))⁻¹ := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), mul_inv]
        field_simp [(Real.sqrt_pos.2 ht_pos).ne', (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)).ne']
      calc (√(2 * π))⁻¹ * exp (-(x r) ^ 2 / 2)
          = (√t * (√(2 * π * t))⁻¹) * (exp (((1 - t) / (2 * t)) * x r ^ 2) * exp (-(x r) ^ 2 / (2 * t))) := by
            rw [hsq, ← Real.exp_add]; congr 2; field_simp [ht_pos.ne']; ring
        _ = √t * exp (((1 - t) / (2 * t)) * x r ^ 2) * ((√(2 * π * t))⁻¹ * exp (-(x r) ^ 2 / (2 * t))) := by ring
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_eq : ∏ r : Fin n, (√t * exp (((1 - t) / (2 * t)) * x r ^ 2)) =
        exp ((n : ℝ) / 2 * log t + ((1 - t) / (2 * t)) * ∑ r : Fin n, x r ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul ht_pos.le, Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
      congr 1; ring
    rw [hprod_eq]
    refine Real.exp_le_exp.2 ?_
    have h3 : -((n : ℝ) / 2) * ((t - 1 - log t) + δ * |1 - t| / t) =
        (n : ℝ) / 2 * log t + ((1 - t) / (2 * t)) * (t * n) - |1 - t| / (2 * t) * (δ * n) := by
      field_simp; ring
    have hS1 : (t - δ) * n ≤ ∑ r : Fin n, x r ^ 2 := hx.1
    have hS2 : ∑ r : Fin n, x r ^ 2 ≤ (t + δ) * n := hx.2
    have hkey : ((1 - t) / (2 * t)) * (t * n) - |1 - t| / (2 * t) * (δ * n) ≤
        ((1 - t) / (2 * t)) * ∑ r : Fin n, x r ^ 2 := by
      have h2t : 0 < 2 * t := by positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_div_iff_of_pos_right h2t]
      rcases le_total 0 (1 - t) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    linarith
  have hμ1_ge : ENNReal.ofReal (exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * |1 - t| / t))) * μt E ≤ μ1 E := by
    rw [show μ1 = _ from hpi_dens 1 one_ne_zero, show μt = _ from hpi_dens (Real.toNNReal t) ht_ne,
      withDensity_apply _ hE_meas, withDensity_apply _ hE_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' hE_meas (ae_of_all _ fun x hx => hdens_ratio x hx)
  -- Compute `μt E` by scaling `y ↦ √t • y`
  have hμt_map : μ1.map (fun y : Fin n → ℝ => fun r => √t * y r) = μt := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hm : Measurable (fun y : Fin n → ℝ => fun r => √t * y r) :=
      Measurable.of_eval fun r => measurable_const.mul (measurable_pi_apply r)
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun y : Fin n → ℝ => fun r => √t * y r) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun r => (fun a : ℝ => √t * a) ⁻¹' s r) := by ext y; simp
    rw [hpre]
    change (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) 1) _ = _
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1d : (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map (fun a : ℝ => √t * a) =
        ProbabilityTheory.gaussianReal (0 : ℝ) (Real.toNNReal t) := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul]
      simp only [mul_zero]
      congr 1
      ext
      simp [ht_nn, Real.sq_sqrt ht_pos.le]
    rw [← h1d, Measure.map_apply (measurable_const_mul √t) (hs r)]
  -- Chebyshev bound: `μt E ≥ 1 / 2`
  have hμt_ge_half : (1 / 2 : ℝ) ≤ μt.real E := by
    have hpre_E : (fun y : Fin n → ℝ => fun r => √t * y r) ⁻¹' E =
        {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, mul_pow, Real.sq_sqrt ht_pos.le,
        ← Finset.mul_sum, abs_le]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · have : (t - δ) / t ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 := by
            rw [div_le_iff₀ ht_pos]
            have hmul : (n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) * t = (t * ∑ r : Fin n, y r ^ 2) / n := by ring
            rw [hmul, le_div_iff₀ hn0]; linarith
          have hsub : (t - δ) / t = 1 - δ / t := by field_simp [ht_pos.ne']
          linarith
        · have : (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 ≤ (t + δ) / t := by
            rw [le_div_iff₀ ht_pos, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hn0]; linarith
          have hadd : (t + δ) / t = 1 + δ / t := by field_simp [ht_pos.ne']
          linarith
      · rintro ⟨h1, h2⟩
        have h1' : (t - δ) / t ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 := by
          have : (t - δ) / t = 1 - δ / t := by field_simp [ht_pos.ne']
          linarith
        have h2' : (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 ≤ (t + δ) / t := by
          have : (t + δ) / t = 1 + δ / t := by field_simp [ht_pos.ne']
          linarith
        constructor
        · rw [div_le_iff₀ ht_pos, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn0] at h1'; linarith
        · rw [le_div_iff₀ ht_pos, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hn0] at h2'; linarith
    have hμt_eq : μt.real E = μ1.real {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t} := by
      have hm : Measurable (fun y : Fin n → ℝ => fun r => √t * y r) :=
        Measurable.of_eval fun r => measurable_const.mul (measurable_pi_apply r)
      rw [← hμt_map, Measure.real, Measure.real, Measure.map_apply hm hE_meas, hpre_E]
    rw [hμt_eq]
    -- Use `pi_chi2_var`
    obtain ⟨hint, hE_var⟩ := pi_chi2_var hn_pos
    have hcompl_le : μ1.real {y : Fin n → ℝ | δ / t < |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|} ≤ 1 / 2 := by
      have hsub : {y : Fin n → ℝ | δ / t < |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|} ⊆
          {y | (δ / t) ^ 2 ≤ ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        have h := pow_le_pow_left₀ (by positivity) hy.le 2
        rwa [sq_abs] at h
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ1)
        (f := fun y => ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2)
        (ae_of_all _ fun y => sq_nonneg _) hint ((δ / t) ^ 2)
      have h1 : μ1.real {y | (δ / t) ^ 2 ≤ ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2} ≤
          ((1 + C4) / n) / (δ / t) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos (div_pos hδ_pos ht_pos)), mul_comm]
        have hE' : ∫ y, ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2 ∂μ1 ≤ (1 + C4) / n := by
          rw [hE_var]
          have hC : (∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) = C4 := rfl
          have hC0 : 0 ≤ C4 := integral_nonneg fun x => sq_nonneg _
          exact div_le_div_of_nonneg_right (by rw [hC]; linarith) hn0.le
        exact hmk.trans hE'
      have h2 : ((1 + C4) / n) / (δ / t) ^ 2 ≤ 1 / 2 := by
        rw [div_div, div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ (sq_pos_of_pos (div_pos hδ_pos ht_pos))).1 hn1
        linarith
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (h1.trans h2)
    have hms_le : MeasurableSet {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t} := by
      have hc : Continuous (fun y : Fin n → ℝ => |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|) := by fun_prop
      exact measurableSet_le hc.measurable measurable_const
    have hcompl_eq : {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t}ᶜ =
        {y | δ / t < |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|} := by ext y; simp [not_le]
    have hprob := probReal_compl_eq_one_sub (μ := μ1) hms_le
    rw [hcompl_eq] at hprob
    linarith
  have hsub_s : (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) ⁻¹' E ⊆
      {ω | (t - δ) * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ (t + δ) * n} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E] at hω ⊢
    have hsq : sqn (hc ω) = ∑ r : Fin n, hc ω r 0 ^ 2 := by
      simp [sqn, frob, pow_two]
    rw [hsq]
    exact hω
  have hgam_ge : μ1.real E ≤ (gam n p 1).real {ω | (t - δ) * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ (t + δ) * n} := by
    rw [← hmp_hc.map_eq, Measure.real, Measure.map_apply hmp_hc.measurable hE_meas]
    exact measureReal_mono hsub_s (measure_ne_top _ _)
  have hreal_ge : exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * |1 - t| / t)) * μt.real E ≤ μ1.real E := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ1 E) hμ1_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h1
    exact h1
  calc (1 / 2) * exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * |1 - t| / t))
      ≤ exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * |1 - t| / t)) * μt.real E := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hμt_ge_half (exp_pos _).le
    _ ≤ μ1.real E := hreal_ge
    _ ≤ _ := hgam_ge

/-! ### Second moment and concentration for a Lipschitz function -/

set_option maxHeartbeats 800000 in
/-- Paley–Zygmund + Gaussian concentration: for a `K`-Lipschitz `F` and witness events `A i ⊆ {F ≤ x}`, with
`N₁ = Σ_i P(A_i) > 0` and `S₁ = Σ_{i,j} P(A_i ∩ A_j)`, `E F ≤ x + √(2K² log(S₁/N₁²))`. -/
lemma expect_le_of_count_lip {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 < K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i : ι, (x i - y i) ^ 2)) {M : ℕ}
    (A : Fin M → Set (ι → ℝ)) (hAm : ∀ i, MeasurableSet (A i)) (x : ℝ)
    (hwit : ∀ i ω, ω ∈ A i → F ω ≤ x)
    (hNpos : 0 < ∑ i : Fin M, (gaussV (E := ι) 1).real (A i)) :
    ∫ ω, F ω ∂gaussV (E := ι) 1 ≤
      x + √(2 * K ^ 2 * log ((∑ i : Fin M, ∑ i' : Fin M, (gaussV (E := ι) 1).real (A i ∩ A i')) /
          (∑ i : Fin M, (gaussV (E := ι) 1).real (A i)) ^ 2)) := by
  set γ := gaussV (E := ι) 1
  set V := F
  set EV := ∫ ω, V ω ∂γ
  set N1 := ∑ i : Fin M, γ.real (A i)
  set S1 := ∑ i : Fin M, ∑ i' : Fin M, γ.real (A i ∩ A i')
  have hconc := GaussianComparison.Gauss.gaussian_conc_tail_gaussV hK.le hF
  have hVc : Continuous V := hconc.1
  set B := {ω | V ω ≤ x}
  have hBm : MeasurableSet B := measurableSet_le hVc.measurable measurable_const
  -- Paley–Zygmund via Cauchy–Schwarz on N_cnt = Σ_i 1_{A_i}
  set Ncnt : (ι → ℝ) → ℝ := fun ω => ∑ i : Fin M, Set.indicator (A i) (fun _ => (1 : ℝ)) ω
  have hind_int : ∀ (S : Set (ι → ℝ)), MeasurableSet S →
      Integrable (Set.indicator S (fun _ => (1 : ℝ))) γ := fun S hSm =>
    (integrable_const (1 : ℝ)).indicator hSm
  have hNcnt_int : Integrable Ncnt γ := integrable_finsetSum _ fun i _ => hind_int (A i) (hAm i)
  have hNcnt_sq_eq : ∀ ω, Ncnt ω ^ 2 =
      ∑ i : Fin M, ∑ i' : Fin M, Set.indicator (A i ∩ A i') (fun _ => (1 : ℝ)) ω := fun ω => by
    show (∑ i : Fin M, Set.indicator (A i) (fun _ => (1 : ℝ)) ω) ^ 2 = _
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h1 : ω ∈ A i <;> by_cases h2 : ω ∈ A i' <;> simp [h1, h2]
  have hNcnt_sq_int : Integrable (fun ω => Ncnt ω ^ 2) γ := by
    simp_rw [hNcnt_sq_eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      hind_int (A i ∩ A i') ((hAm i).inter (hAm i'))
  have hEN : ∫ ω, Ncnt ω ∂γ = N1 := by
    simp only [Ncnt, N1]
    rw [integral_finsetSum _ fun i _ => hind_int (A i) (hAm i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (hAm i), smul_eq_mul, mul_one]
  have hES : ∫ ω, Ncnt ω ^ 2 ∂γ = S1 := by
    simp_rw [hNcnt_sq_eq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      hind_int (A i ∩ A i') ((hAm i).inter (hAm i'))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => hind_int (A i ∩ A i') ((hAm i).inter (hAm i'))]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) ((hAm i).inter (hAm i')), smul_eq_mul, mul_one]
  have hmul_eq : ∀ ω, Ncnt ω * Set.indicator B (fun _ => (1 : ℝ)) ω = Ncnt ω := fun ω => by
    by_cases hB : ω ∈ B
    · simp [hB]
    · simp only [Set.indicator_of_notMem hB, mul_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hni : ω ∉ A i := fun hi => hB (hwit i ω hi)
      simp [hni]
  have hBsq_eq : (fun ω => (Set.indicator B (fun _ => (1 : ℝ)) ω) ^ 2) =
      Set.indicator B (fun _ => (1 : ℝ)) := by
    ext ω; by_cases hB : ω ∈ B <;> simp [hB]
  have hcs : N1 ^ 2 ≤ S1 * γ.real B := by
    have h := sq_integral_mul_le' (μ := γ) (a := Ncnt) (b := Set.indicator B (fun _ => (1 : ℝ)))
      hNcnt_sq_int (by rw [hBsq_eq]; exact hind_int B hBm)
      (by simp_rw [hmul_eq]; exact hNcnt_int)
    simp_rw [hmul_eq, hBsq_eq] at h
    rw [hEN, hES, MeasureTheory.integral_indicator_const (1 : ℝ) hBm, smul_eq_mul, mul_one] at h
    exact h
  have hS1_pos : 0 < S1 := by
    by_contra hle
    push Not at hle
    have hS0 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have : S1 = 0 := le_antisymm hle hS0
    rw [this, zero_mul] at hcs
    nlinarith [sq_pos_of_pos hNpos]
  have hPB_ge : N1 ^ 2 / S1 ≤ γ.real B := (div_le_iff₀ hS1_pos).2 (by linarith)
  -- Compare with Gaussian concentration lower tail
  set u := EV - x
  rcases le_or_gt u 0 with hu | hu
  · linarith [sqrt_nonneg (2 * K ^ 2 * log (S1 / N1 ^ 2))]
  · · have htail := (hconc.2.2 u hu.le).2
      have hsq : 2 * K ^ 2 = 2 * K ^ 2 := rfl
      have hB_eq : B = {ω | V ω - EV ≤ -u} := by
        ext ω; simp only [B, u, Set.mem_ofPred_eq]; constructor <;> intro h' <;> linarith
      rw [← hB_eq] at htail
      have hle_exp : N1 ^ 2 / S1 ≤ exp (-u ^ 2 / (2 * K ^ 2)) := hPB_ge.trans htail
      have hlog := log_le_log (div_pos (sq_pos_of_pos hNpos) hS1_pos) hle_exp
      rw [log_exp] at hlog
      have hlog_inv : log (N1 ^ 2 / S1) = -log (S1 / N1 ^ 2) := by
        rw [← inv_div, log_inv]
      rw [hlog_inv, neg_div] at hlog
      have h2cn : 0 < 2 * K ^ 2 := by positivity
      have hu2 : u ^ 2 ≤ 2 * K ^ 2 * log (S1 / N1 ^ 2) := by
        have h1 : u ^ 2 / (2 * K ^ 2) ≤ log (S1 / N1 ^ 2) := by linarith
        have h2 := (div_le_iff₀ h2cn).1 h1
        linarith
      have hu_le : u ≤ √(2 * K ^ 2 * log (S1 / N1 ^ 2)) := by
        rw [← sqrt_sq hu.le]
        exact sqrt_le_sqrt hu2
      linarith

/-! ### One code -/

section OneCode

variable {n p M : ℕ}

/-- `ω ↦ |XR|` is `1`-Lipschitz for `R` on the shell. -/
lemma lip_norm_XcR (hn : 0 < n) (hp : 0 < p) {R : Mat p 1} (hR : R ∈ shell p one1 (m := p))
    (ω₁ ω₂ : Noise n p 1 → ℝ) :
    |√(sqn (Xc ω₁ * R)) - √(sqn (Xc ω₂ * R))| ≤ √(∑ e : Noise n p 1, (ω₁ e - ω₂ e) ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := (V1_lipschitz (M := 1) hn hp one_pos (QL := one1) (QR := one1) (shell_one1_nonempty hn)
    (fun L hL => hL) (Rf := fun _ => R) (fun _ => hR) (f := fun _ _ => 0) ⟨0, fun _ _ _ => by simp⟩).2 ω₁ ω₂
  have hV : ∀ ω, V1 (shell n one1 (m := n)) (range fun _ : Fin 1 => R) (fun _ _ => 0) ω =
      √(n : ℝ) * √(sqn (Xc ω * R)) := fun ω => by
    rw [V1_eq_sInf_range]
    have : (fun i : Fin 1 => PhiR (shell n one1 (m := n)) (fun _ _ => 0) R (Xc ω * R)) =
        fun _ => √((n : ℝ) * sqn (Xc ω * R)) := by
      ext i; exact PhiR_shell_one1 hn _ _
    rw [this, Set.range_const, csInf_singleton, Real.sqrt_mul hn0.le]
  rw [hV, hV, ← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.2 hn0)] at h
  simp only [one1, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, one_mul] at h
  have hs := Real.sqrt_pos.2 hn0
  nlinarith [abs_nonneg (√(sqn (Xc ω₁ * R)) - √(sqn (Xc ω₂ * R))), Real.sqrt_nonneg (∑ e : Noise n p 1, (ω₁ e - ω₂ e) ^ 2)]

/-- `F(ω) = min_i | |XR_i| − √(rn) |`. -/
def Fwin (n : ℕ) (r : ℝ) (c : Fin M → Mat p 1) (ω : Noise n p 1 → ℝ) : ℝ :=
  ⨅ i, |√(sqn (Xc ω * c i)) - √(r * n)|

lemma Fwin_le {r : ℝ} {c : Fin M → Mat p 1} (ω : Noise n p 1 → ℝ) (i : Fin M) :
    Fwin n r c ω ≤ |√(sqn (Xc ω * c i)) - √(r * n)| :=
  ciInf_le (Set.finite_range _).bddBelow i

lemma Fwin_lip (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) {r : ℝ} {c : Fin M → Mat p 1}
    (hc : ∀ i, c i ∈ shell p one1 (m := p)) (ω₁ ω₂ : Noise n p 1 → ℝ) :
    |Fwin n r c ω₁ - Fwin n r c ω₂| ≤ 1 * √(∑ e : Noise n p 1, (ω₁ e - ω₂ e) ^ 2) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [one_mul]
  set D := √(∑ e : Noise n p 1, (ω₁ e - ω₂ e) ^ 2)
  have hgi : ∀ i (a b : Noise n p 1 → ℝ), |√(sqn (Xc a * c i)) - √(sqn (Xc b * c i))| ≤
      √(∑ e : Noise n p 1, (a e - b e) ^ 2) := fun i a b => lip_norm_XcR hn hp (hc i) a b
  have hD : ∀ e, (ω₂ e - ω₁ e) ^ 2 = (ω₁ e - ω₂ e) ^ 2 := fun e => by ring
  have hone : ∀ (a b : Noise n p 1 → ℝ), √(∑ e : Noise n p 1, (a e - b e) ^ 2) ≤ D →
      Fwin n r c a ≤ Fwin n r c b + √(∑ e : Noise n p 1, (a e - b e) ^ 2) := fun a b _ => by
    have h1 : ∀ i, Fwin n r c a ≤ |√(sqn (Xc b * c i)) - √(r * n)| + √(∑ e : Noise n p 1, (a e - b e) ^ 2) :=
      fun i => by
        have := hgi i a b
        have h2 := Fwin_le (r := r) (c := c) a i
        have h3 : |√(sqn (Xc a * c i)) - √(r * n)| ≤
            |√(sqn (Xc b * c i)) - √(r * n)| + |√(sqn (Xc a * c i)) - √(sqn (Xc b * c i))| := by
          have := abs_sub_le (√(sqn (Xc a * c i))) (√(sqn (Xc b * c i))) (√(r * n))
          linarith
        linarith
    have h4 := le_ciInf h1
    rw [iInf_add_const hM] at h4
    exact h4
  have e1 := hone ω₁ ω₂ le_rfl
  have hDsym : √(∑ e : Noise n p 1, (ω₂ e - ω₁ e) ^ 2) = D := by simp only [D, hD]
  have e2 := hone ω₂ ω₁ hDsym.le
  rw [hDsym] at e2
  rw [abs_le]; constructor <;> linarith

lemma ciInf_eq_inf' {X : Type*} (hM : 0 < M) (f : Fin M → X → ℝ) (x : X) :
    (⨅ i, f i x) = Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i => f i x) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine le_antisymm ?_ ?_
  · refine (Finset.le_inf'_iff _ _).2 fun i _ => ciInf_le (Set.finite_range _).bddBelow i
  · exact le_ciInf fun i => Finset.inf'_le _ (Finset.mem_univ i)

/-- Joint continuity of `(ω, c) ↦ F_c(ω)`. -/
lemma continuous_Fwin_joint (hM : 0 < M) (r : ℝ) :
    Continuous (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => Fwin n r x.2 x.1) := by
  unfold Fwin
  simp_rw [ciInf_eq_inf' hM (fun i (x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1)) =>
    |√(sqn (Xc x.1 * x.2 i)) - √(r * n)|)]
  refine Continuous.finset_inf'_apply _ fun i _ => ?_
  refine ((Real.continuous_sqrt.comp (continuous_sqn.comp ?_)).sub continuous_const).abs
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
  fun_prop

lemma sqrt_sub_le_of_window {y r δ n : ℝ} (hr : 0 < r) (hn : 0 < n) (hy0 : 0 ≤ y)
    (h1 : (r - δ) * n ≤ y) (h2 : y ≤ (r + δ) * n) : |√y - √(r * n)| ≤ δ / √r * √n := by
  have hrn : 0 < √(r * n) := Real.sqrt_pos.2 (by positivity)
  have hsum : 0 < √y + √(r * n) := by positivity
  have hprod : |√y - √(r * n)| * (√y + √(r * n)) = |y - r * n| := by
    have h0 : (√y - √(r * n)) * (√y + √(r * n)) = y - r * n := by
      nlinarith [Real.sq_sqrt hy0, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r * n)]
    rw [← h0, abs_mul, abs_of_pos hsum]
  have hyr : |y - r * n| ≤ δ * n := by rw [abs_le]; constructor <;> nlinarith
  have hkey : |√y - √(r * n)| * √(r * n) ≤ δ * n := by
    have : |√y - √(r * n)| * √(r * n) ≤ |√y - √(r * n)| * (√y + √(r * n)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg y]) (abs_nonneg _)
    linarith
  have hrn' : √(r * n) = √r * √n := Real.sqrt_mul hr.le n
  have hnn : δ * n = δ * √n * √n := by rw [mul_assoc, Real.mul_self_sqrt hn.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hr)]
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have : |√y - √(r * n)| * √r * √n ≤ δ * √n * √n := by
    rw [mul_assoc, ← hrn', ← hnn]; exact hkey
  exact le_of_mul_le_mul_right this hsn

set_option maxHeartbeats 1600000 in
/-- **One good code.** If the pair average of `(1 − (1−s)²q²)^{−n/2}` is at most `T_b`, and the window has
probability at least `P₀ ≥ 1/M`, then `F_c` exceeds `δ√(n/r) + √(2 log(1 + e^{−nJ(s)} T_b/P₀²)) + u` with
probability at most `e^{−u²/2}`. -/
lemma code_tail (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) {c : Fin M → Mat p 1}
    (hcsh : ∀ i, c i ∈ shell p one1 (m := p)) {r δ s P0 Tb : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hs0 : 0 < s) (hs2 : s < 2)
    (hside : ∀ y₁ y₂ : ℝ, (r - δ) * n ≤ y₁ → y₁ ≤ (r + δ) * n → (r - δ) * n ≤ y₂ → y₂ ≤ (r + δ) * n →
      (1 - s) * (y₁ + y₂) ≤ (1 - s) * (2 * s * n))
    (hP0 : 0 < P0) (hPA : P0 ≤ (gam n p 1).real {ω | (r - δ) * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ (r + δ) * n})
    (hN1 : 1 ≤ M * P0) (hTb : 0 ≤ Tb)
    (hT : ∑ i, ∑ i' ∈ univ.erase i, (1 - (1 - s) ^ 2 * (frob (c i) (c i') / p) ^ 2) ^ (-(n : ℝ) / 2) ≤
      Tb * (M : ℝ) ^ 2) :
    ∀ u ≥ 0, (gam n p 1).real {ω | δ / √r * √n +
        √(2 * log (1 + exp (-(n : ℝ) * (s - 1 - log s)) * Tb / P0 ^ 2)) + u ≤ Fwin n r c ω} ≤
      exp (-u ^ 2 / 2) := by
  intro u hu
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set γ := gam n p 1
  set A : Fin M → Set (Noise n p 1 → ℝ) := fun i =>
    {ω | (r - δ) * n ≤ sqn (Xc ω * c i) ∧ sqn (Xc ω * c i) ≤ (r + δ) * n}
  have hcont : ∀ i, Continuous (fun ω : Noise n p 1 → ℝ => sqn (Xc ω * c i)) := fun i =>
    continuous_sqn.comp (continuous_Xc_mul _)
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_le measurable_const (hcont i).measurable).inter
      (measurableSet_le (hcont i).measurable measurable_const)
  set PA := γ.real {ω | (r - δ) * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ (r + δ) * n}
  have hWm : MeasurableSet {y : Mat n 1 | (r - δ) * n ≤ sqn y ∧ sqn y ≤ (r + δ) * n} :=
    (measurableSet_le measurable_const continuous_sqn.measurable).inter
      (measurableSet_le continuous_sqn.measurable measurable_const)
  have hPAi : ∀ i, γ.real (A i) = PA := fun i => by
    have hl := map_Xc_code (n := n) hp (hcsh i)
    have hm1 : Measurable (fun ω : Noise n p 1 → ℝ => Xc ω * c i) := (continuous_Xc_mul _).measurable
    have hm2 : Measurable (fun ω : Noise n p 1 → ℝ => hc ω * one1ᵀ) := by
      refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
    have e1 : γ.real (A i) = (γ.map (fun ω => Xc ω * c i)).real
        {y : Mat n 1 | (r - δ) * n ≤ sqn y ∧ sqn y ≤ (r + δ) * n} := by
      rw [Measure.real, Measure.real, Measure.map_apply hm1 hWm]; rfl
    have e2 : (γ.map (fun ω => hc ω * one1ᵀ)).real
        {y : Mat n 1 | (r - δ) * n ≤ sqn y ∧ sqn y ≤ (r + δ) * n} = PA := by
      rw [Measure.real, Measure.map_apply hm2 hWm]
      simp only [one1, Matrix.transpose_one, Matrix.mul_one]; rfl
    rw [e1, hl, e2]
  set N1 := ∑ i : Fin M, γ.real (A i)
  set S1 := ∑ i : Fin M, ∑ i' : Fin M, γ.real (A i ∩ A i')
  have hN1eq : N1 = M * PA := by simp only [N1, hPAi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hN1ge : M * P0 ≤ N1 := by rw [hN1eq]; exact mul_le_mul_of_nonneg_left hPA hM0.le
  have hN1pos : 0 < N1 := by linarith
  -- the pair bound
  set e := exp (-(n : ℝ) * (s - 1 - log s))
  have hpair : ∀ i i', i' ≠ i → γ.real (A i ∩ A i') ≤
      e * (1 - (1 - s) ^ 2 * (frob (c i) (c i') / p) ^ 2) ^ (-(n : ℝ) / 2) := fun i i' _ =>
    pair_event_bound hn hp (hcsh i) (hcsh i') hs0 hs2 ((hAm i).inter (hAm i')) fun ω hω =>
      hside _ _ hω.1.1 hω.1.2 hω.2.1 hω.2.2
  have hS1 : S1 ≤ N1 + e * (Tb * (M : ℝ) ^ 2) := by
    have hrow : ∀ i, ∑ i' : Fin M, γ.real (A i ∩ A i') ≤ γ.real (A i) +
        ∑ i' ∈ univ.erase i, e * (1 - (1 - s) ^ 2 * (frob (c i) (c i') / p) ^ 2) ^ (-(n : ℝ) / 2) := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Set.inter_self]
      gcongr with i' hi'
      exact hpair i i' (Finset.ne_of_mem_erase hi')
    calc S1 ≤ ∑ i : Fin M, (γ.real (A i) +
          ∑ i' ∈ univ.erase i, e * (1 - (1 - s) ^ 2 * (frob (c i) (c i') / p) ^ 2) ^ (-(n : ℝ) / 2)) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = N1 + e * ∑ i, ∑ i' ∈ univ.erase i, (1 - (1 - s) ^ 2 * (frob (c i) (c i') / p) ^ 2) ^ (-(n : ℝ) / 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rfl
      _ ≤ N1 + e * (Tb * (M : ℝ) ^ 2) := by gcongr
  have hS1pos : 0 < S1 := by
    have : N1 ≤ S1 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Set.inter_self]
      have : 0 ≤ ∑ i' ∈ univ.erase i, γ.real (A i ∩ A i') :=
        Finset.sum_nonneg fun _ _ => measureReal_nonneg
      linarith
    linarith
  have hratio : S1 / N1 ^ 2 ≤ 1 + e * Tb / P0 ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : N1 ≤ N1 ^ 2 := by nlinarith
    have h2 : e * (Tb * (M : ℝ) ^ 2) ≤ e * Tb / P0 ^ 2 * N1 ^ 2 := by
      have hMP : (M : ℝ) ^ 2 * P0 ^ 2 ≤ N1 ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hN1ge 2
      have he : 0 ≤ e * Tb := mul_nonneg (exp_pos _).le hTb
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc e * (Tb * (M : ℝ) ^ 2) * P0 ^ 2 = e * Tb * ((M : ℝ) ^ 2 * P0 ^ 2) := by ring
        _ ≤ e * Tb * N1 ^ 2 := mul_le_mul_of_nonneg_left hMP he
    nlinarith
  have hwit : ∀ i ω, ω ∈ A i → Fwin n r c ω ≤ δ / √r * √n := fun i ω hω =>
    (Fwin_le ω i).trans (sqrt_sub_le_of_window hr hn0 (frob_self_nonneg _) hω.1 hω.2)
  have hEF := expect_le_of_count_lip (ι := Noise n p 1) one_pos (Fwin_lip hn hp hM hcsh) A hAm _ hwit hN1pos
  have hlog : log (S1 / N1 ^ 2) ≤ log (1 + e * Tb / P0 ^ 2) :=
    log_le_log (div_pos hS1pos (by positivity)) hratio
  have hEF' : ∫ ω, Fwin n r c ω ∂γ ≤ δ / √r * √n + √(2 * log (1 + e * Tb / P0 ^ 2)) := by
    refine hEF.trans ?_
    have : 2 * (1 : ℝ) ^ 2 * log (S1 / N1 ^ 2) ≤ 2 * log (1 + e * Tb / P0 ^ 2) := by
      rw [one_pow, mul_one]; linarith
    have := Real.sqrt_le_sqrt this
    linarith
  have hconc := (GaussianComparison.Gauss.gaussian_conc_tail_gaussV zero_le_one (Fwin_lip (r := r) hn hp hM hcsh)).2.2 u hu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hconc.1.trans (le_of_eq ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    change u ≤ Fwin n r c ω - ∫ ω, Fwin n r c ω ∂γ
    linarith
  · congr 1; ring

end OneCode

/-! ### Random codes: the pair average -/

/-- Markov bound for the pair average of a random code: with `L = −log(1−β)`, if `αβ ≤ 1` and
`n ≤ (α + ε/L)p`, the code is off the shell or has `Σ_{i≠i'} (1 − βq²)^{−n/2} ≥ e^{εp} M²` with probability
at most `π e^{L/β} p e^{−εp/2}`. -/
lemma code_pair_bad {α β ε : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hαβ : α * β ≤ 1) (hε : 0 < ε) {n p M : ℕ}
    (hp2 : 2 ≤ p) (hM : 0 < M) (hn : (n : ℝ) ≤ (α + ε / (-log (1 - β))) * p) :
    codeMeas p M {c | ¬ (∀ i, sqn (c i) = p) ∨ exp (ε * p) * (M : ℝ) ^ 2 ≤
      ∑ i, ∑ i' ∈ univ.erase i, (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n : ℝ) / 2)) (frob (c i) (c i') / p)} ≤
      ENNReal.ofReal (π * exp ((-log (1 - β)) / β) * p * exp (-(ε / 2) * p)) := by
  set L : ℝ := -log (1 - β)
  have hL : 0 < L := neg_pos.2 (log_neg (by linarith [hβ.2]) (by linarith [hβ.1]))
  set η : ℝ := ε / L
  have hη : 0 < η := div_pos hε hL
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  refine (code_pairsum_markov hp2 hM (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n : ℝ) / 2))
    (by fun_prop) ?_ (b := exp (L * (η * p / 2 + 1 / β))) (exp_pos _).le ?_ (exp_pos (ε * p))).trans ?_
  · intro q hq
    exact Real.rpow_nonneg (by nlinarith [hβ.2, hβ.1]) _
  · intro θ hθ
    have hT := Tp_integrand_le (m := p - 1) hβ (t := (n : ℝ) / 2) (by positivity) hθ
    rw [show p - 1 - 1 = p - 2 by omega] at hT
    have hneg : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
    simp only [hneg]
    refine hT.trans ?_
    rw [Real.rpow_def_of_pos (by linarith [hβ.2])]
    refine exp_le_exp.2 ?_
    have hcast : ((p - 2 : ℕ) : ℝ) = p - 2 := by push_cast [Nat.cast_sub hp2]; ring
    rw [hcast]
    have hkey : -(η * p / 2 + 1 / β) ≤ min ((p - 2) / (2 * β) - (n : ℝ) / 2) 0 := by
      refine le_min ?_ (by have : 0 < 1 / β := by have := hβ.1; positivity
                           nlinarith [hη, hp0])
      have h1 : α * p / 2 ≤ p / (2 * β) := by
        rw [le_div_iff₀ (by linarith [hβ.1])]; nlinarith [hp0]
      have h2 : (p - 2) / (2 * β) = p / (2 * β) - 1 / β := by
        field_simp [hβ.1.ne']
      rw [h2]; nlinarith
    have : log (1 - β) = -L := by simp [L]
    rw [this]; nlinarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have e : exp (L * (η * p / 2 + 1 / β)) / exp (ε * p) = exp (L / β) * exp (-(ε / 2) * p) := by
      rw [← exp_sub, ← exp_add]; congr 1; simp only [η]; field_simp; ring
    have hsq : √(p : ℝ) ≤ p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      calc √(p : ℝ) ≤ √(p : ℝ) * √(p : ℝ) := le_mul_of_one_le_right (Real.sqrt_nonneg _)
              (by rw [Real.one_le_sqrt]; exact this)
        _ = p := Real.mul_self_sqrt hp0.le
    calc π * exp (L * (η * p / 2 + 1 / β)) * √(p : ℝ) / exp (ε * p)
        = π * √(p : ℝ) * (exp (L * (η * p / 2 + 1 / β)) / exp (ε * p)) := by ring
      _ = π * exp (L / β) * √(p : ℝ) * exp (-(ε / 2) * p) := by rw [e]; ring
      _ ≤ π * exp (L / β) * p * exp (-(ε / 2) * p) := by gcongr

/-! ### Slices of product measures -/

lemma integral_slice_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S) :
    ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ = (μ.prod ν).real S := by
  rw [Measure.real, Measure.prod_apply hS, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left hS).aemeasurable
  · exact ae_of_all _ fun x => measure_lt_top _ _

/-- Markov's inequality for the slice masses of a product of probability measures. -/
lemma prod_slice_markov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S) {t : ℝ}
    (ht : 0 < t) : μ.real {x | t ≤ ν.real (Prod.mk x ⁻¹' S)} ≤ (μ.prod ν).real S / t := by
  have hm : Measurable fun x => ν.real (Prod.mk x ⁻¹' S) :=
    (measurable_measure_prodMk_left hS).ennreal_toReal
  have hint : Integrable (fun x => ν.real (Prod.mk x ⁻¹' S)) μ :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => measureReal_nonneg) hint t
  rw [integral_slice_eq μ ν hS] at h
  rw [le_div_iff₀ ht, mul_comm]; exact h

/-- The coordinates of `h` are standard Gaussian. -/
lemma mp_hc_coords {n p : ℕ} :
    MeasurePreserving (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) (gam n p 1)
      (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) 1) := by
  have hmap : (gam n p 1).map (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) =
      Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) 1 := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hmeas_f : Measurable (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) :=
      Measurable.of_eval fun r => measurable_pi_apply (Sum.inr (Sum.inr (r, 0)))
    rw [Measure.map_apply hmeas_f (MeasurableSet.univ_pi hs)]
    have hpre : (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun e : Noise n p 1 =>
          match e with
          | Sum.inr (Sum.inr (r, _)) => s r
          | _ => Set.univ) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ_pi, hc, Xof, Matrix.of_apply]
      constructor
      · intro h e
        rcases e with _ | _ | ⟨r, c⟩
        · trivial
        · trivial
        · fin_cases c; exact h r
      · intro h r
        exact h (Sum.inr (Sum.inr (r, 0)))
    rw [hpre]
    change (Measure.pi fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) _ = _
    rw [Measure.pi_pi]
    simp [Fintype.prod_sum_type, Fintype.prod_prod_type]
  exact ⟨Measurable.of_eval fun r => measurable_pi_apply (Sum.inr (Sum.inr (r, 0))), hmap⟩

set_option maxHeartbeats 800000 in
/-- Chebyshev: `P(| |h|²/n − 1| > ε) ≤ C₄/(nε²)`. -/
lemma cheb_hc {n p : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (gam n p 1).real {ω | ε < |sqn (hc ω) / n - 1|} ≤ C4 / n / ε ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hint, hvar⟩ := pi_chi2_var hn
  have hmp := mp_hc_coords (n := n) (p := p)
  set g : (Fin n → ℝ) → ℝ := fun y => ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2
  have hsq : ∀ ω : Noise n p 1 → ℝ, sqn (hc ω) / n - 1 = (n : ℝ)⁻¹ * (∑ r : Fin n, hc ω r 0 ^ 2) - 1 :=
    fun ω => by
      rw [div_eq_inv_mul]; congr 2; simp only [sqn, frob, Fin.sum_univ_one, pow_two]
  have hint' : Integrable (fun ω => g (fun r => hc ω r 0)) (gam n p 1) :=
    hmp.integrable_comp_of_integrable hint
  have hE : ∫ ω, g (fun r => hc ω r 0) ∂(gam n p 1) = C4 / n := by
    rw [integral_comp_mp hmp hint, hvar]; rfl
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := gam n p 1) (f := fun ω => g (fun r => hc ω r 0))
    (ae_of_all _ fun ω => sq_nonneg _) hint' (ε ^ 2)
  rw [hE] at hmk
  have hsub : {ω : Noise n p 1 → ℝ | ε < |sqn (hc ω) / n - 1|} ⊆ {ω | ε ^ 2 ≤ g (fun r => hc ω r 0)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, g] at hω ⊢
    rw [hsq] at hω
    have := pow_le_pow_left₀ hε.le hω.le 2
    rwa [sq_abs] at this
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)).trans hmk

lemma probTo1_of_compl {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (μ j)] {E B : ∀ j, Set (Ω j)} (hsub : ∀ᶠ j in atTop, (E j)ᶜ ⊆ B j)
    (hB : Tendsto (fun j => (μ j).real (B j)) atTop (𝓝 0)) : ProbTo1 μ E := by
  unfold ProbTo1
  have hlow : Tendsto (fun j => 1 - (μ j).real (B j)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun j => measureReal_le_one)
  filter_upwards [hsub] with j hj
  have h1 : (1 : ℝ) ≤ (μ j).real (E j) + (μ j).real (E j)ᶜ := by
    have := measureReal_union_le (μ := μ j) (E j) (E j)ᶜ
    rw [Set.union_compl_self, probReal_univ] at this; exact this
  have h2 := measureReal_mono (μ := μ j) hj (measure_ne_top _ _)
  linarith

lemma continuous_Xc_mul_joint {n p : ℕ} :
    Continuous (fun x : (Noise n p 1 → ℝ) × Mat p 1 => Xc x.1 * x.2) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
  fun_prop

/-- **`lem:radial`** at `r = 1`. -/
theorem lem_radial_one {α ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hε : 0 < ε) :
    ProbTo1 (fun j => gam (n j) (p j) 1) fun j =>
      {ω | exp (-(p j) * (Irate α 1 + ε)) ≤
        (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - 1| ≤ ε}} := by
  have hα0 : 0 < α := by linarith
  have hn_top := tendsto_n_atTop hα0 hs
  have hp_top : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  set S : ∀ j, Set ((Noise (n j) (p j) 1 → ℝ) × Mat (p j) 1) := fun j =>
    {x | ε < |sqn (Xc x.1 * x.2) / n j - 1|}
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    measurableSet_lt measurable_const
      ((((continuous_sqn.comp continuous_Xc_mul_joint).div_const _).sub continuous_const).abs).measurable
  have := fun j => isProbabilityMeasure_shellUnif (p j)
  refine probTo1_of_compl (B := fun j => {ω | 1 / 2 ≤ (shellUnif (p j)).real (Prod.mk ω ⁻¹' S j)}) ?_ ?_
  · have hev : ∀ᶠ j in atTop, exp (-(p j) * ε) ≤ 1 / 2 := by
      have h := (hp_top.const_mul_atTop hε).eventually_ge_atTop (log 2)
      filter_upwards [h] with j hj
      rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [Real.exp_neg, Real.exp_log two_pos]; ring]
      exact exp_le_exp.2 (by linarith)
    filter_upwards [hev] with j hj ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hIr : Irate α 1 = 0 := by simp [Irate]
    rw [hIr, zero_add] at hω
    have hsl : MeasurableSet (Prod.mk ω ⁻¹' S j) := measurable_prodMk_left (hSm j)
    have hc : {R | |sqn (Xc ω * R) / n j - 1| ≤ ε} = (Prod.mk ω ⁻¹' S j)ᶜ := by
      ext R; simp [S, not_lt]
    rw [hc, probReal_compl_eq_one_sub hsl] at hω
    linarith
  · have hb : ∀ j, (gam (n j) (p j) 1).real {ω | 1 / 2 ≤ (shellUnif (p j)).real (Prod.mk ω ⁻¹' S j)} ≤
        2 * (C4 / n j / ε ^ 2) := fun j => by
      refine (prod_slice_markov _ _ (hSm j) (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_
      have hprod : ((gam (n j) (p j) 1).prod (shellUnif (p j))).real (S j) ≤ C4 / n j / ε ^ 2 := by
        rw [Measure.real, Measure.prod_apply_symm (hSm j)]
        have hb' : ∀ᵐ R ∂shellUnif (p j), (gam (n j) (p j) 1) ((fun ω => (ω, R)) ⁻¹' S j) ≤
            ENNReal.ofReal (C4 / n j / ε ^ 2) := by
          filter_upwards [ae_sqn_shellUnif (hs.pos j).2] with R hR
          have hRs : R ∈ shell (p j) one1 (m := p j) := (mem_shell_one1_iff R).2 hR
          have hl := map_Xc_code (n := n j) (hs.pos j).2 hRs
          have hWm : MeasurableSet {y : Mat (n j) 1 | ε < |sqn y / n j - 1|} :=
            measurableSet_lt measurable_const
              (((continuous_sqn.div_const _).sub continuous_const).abs).measurable
          have hm1 : Measurable (fun ω : Noise (n j) (p j) 1 → ℝ => Xc ω * R) :=
            (continuous_Xc_mul _).measurable
          have hm2 : Measurable (fun ω : Noise (n j) (p j) 1 → ℝ => hc ω * one1ᵀ) := by
            refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
            simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
          have e1 : (gam (n j) (p j) 1) ((fun ω => (ω, R)) ⁻¹' S j) =
              (gam (n j) (p j) 1) {ω | ε < |sqn (hc ω) / n j - 1|} := by
            have a1 : (gam (n j) (p j) 1) ((fun ω => (ω, R)) ⁻¹' S j) =
                ((gam (n j) (p j) 1).map (fun ω => Xc ω * R)) {y | ε < |sqn y / n j - 1|} := by
              rw [Measure.map_apply hm1 hWm]; rfl
            rw [a1, hl, Measure.map_apply hm2 hWm]
            simp only [one1, Matrix.transpose_one, Matrix.mul_one]; rfl
          rw [e1, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (cheb_hc (hs.pos j).1 hε)
        have hl := lintegral_mono_ae hb'
        rw [lintegral_const, measure_univ, mul_one] at hl
        have h0 : 0 ≤ C4 / n j / ε ^ 2 := by
          have : 0 ≤ C4 := integral_nonneg fun x => sq_nonneg _
          positivity
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
        rwa [ENNReal.toReal_ofReal h0] at this
      linarith
    refine squeeze_zero (fun j => measureReal_nonneg) hb ?_
    have h := ((tendsto_const_nhds (x := C4)).div_atTop hn_top).div_const (ε ^ 2)
    simpa using h.const_mul 2

/-! ### Union bound and the target window -/

lemma code_slice_le {n p M : ℕ} (hM : 0 < M) (r t : ℝ) (ω : Noise n p 1 → ℝ) :
    (codeMeas p M).real {c | Fwin n r c ω ≤ t} ≤
      M * (shellUnif p).real {R | |√(sqn (Xc ω * R)) - √(r * n)| ≤ t} := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have := isProbabilityMeasure_shellUnif p
  set G := {R : Mat p 1 | |√(sqn (Xc ω * R)) - √(r * n)| ≤ t}
  have hGm : MeasurableSet G :=
    measurableSet_le (((Real.continuous_sqrt.comp (continuous_sqn.comp
      (continuous_const.matrix_mul continuous_id))).sub continuous_const).abs).measurable measurable_const
  have hsub : {c : Fin M → Mat p 1 | Fwin n r c ω ≤ t} ⊆ ⋃ i, (fun c : Fin M → Mat p 1 => c i) ⁻¹' G := by
    intro c hc
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => |√(sqn (Xc ω * c i)) - √(r * n)|)
    simp only [Set.mem_ofPred_eq, Fwin] at hc
    rw [← hi] at hc
    exact Set.mem_iUnion.2 ⟨i, hc⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have he : ∀ i, (codeMeas p M).real ((fun c : Fin M → Mat p 1 => c i) ⁻¹' G) = (shellUnif p).real G := fun i => by
    rw [Measure.real, Measure.real, ← (measurePreserving_eval (fun _ : Fin M => shellUnif p) i).measure_preimage
      hGm.nullMeasurableSet]
    rfl
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

lemma window_sub_target {y r n η ε : ℝ} (hr : 0 < r) (hn : 0 < n) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (hηε : 3 * η * (2 * √r + 3 * η) ≤ ε) (h : |√y - √(r * n)| ≤ 3 * η * √n) : |y / n - r| ≤ ε := by
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have hrn : √(r * n) = √r * √n := Real.sqrt_mul hr.le n
  have h0 : (√y - √(r * n)) * (√y + √(r * n)) = y - r * n := by
    nlinarith [Real.sq_sqrt hy, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r * n)]
  have hsum : √y + √(r * n) ≤ (2 * √r + 3 * η) * √n := by
    have := (abs_le.1 h).2; rw [hrn] at this ⊢; nlinarith
  have hsum0 : 0 ≤ √y + √(r * n) := by positivity
  have hyr : |y - r * n| ≤ ε * n := by
    rw [← h0, abs_mul, abs_of_nonneg hsum0]
    calc |√y - √(r * n)| * (√y + √(r * n)) ≤ (3 * η * √n) * ((2 * √r + 3 * η) * √n) :=
          mul_le_mul h hsum hsum0 (by positivity)
      _ = 3 * η * (2 * √r + 3 * η) * (√n * √n) := by ring
      _ ≤ ε * n := by rw [Real.mul_self_sqrt hn.le]; exact mul_le_mul_of_nonneg_right hηε hn.le
  rw [show y / n - r = (y - r * n) / n by field_simp, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact hyr

lemma integral_slice_eq' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S) :
    ∫ y, μ.real ((fun x => (x, y)) ⁻¹' S) ∂ν = (μ.prod ν).real S := by
  rw [Measure.real, Measure.prod_apply_symm hS, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_right hS).aemeasurable
  · exact ae_of_all _ fun x => measure_lt_top _ _

/-- The mass of a product set is at most the mass of the bad set plus the slice bound on good points. -/
lemma prod_real_le_of_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S)
    {B : Set Y} (hB : MeasurableSet B) {b : ℝ} (hb0 : 0 ≤ b) (hgood : ∀ y ∉ B, μ.real ((fun x => (x, y)) ⁻¹' S) ≤ b) :
    (μ.prod ν).real S ≤ ν.real B + b := by
  rw [← integral_slice_eq' μ ν hS]
  have hm : Measurable fun y => μ.real ((fun x => (x, y)) ⁻¹' S) :=
    (measurable_measure_prodMk_right hS).ennreal_toReal
  have hint : Integrable (fun y => μ.real ((fun x => (x, y)) ⁻¹' S)) ν :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hb : Integrable (fun y => B.indicator (fun _ => (1 : ℝ)) y + b) ν :=
    ((integrable_const _).indicator hB).add (integrable_const b)
  refine (integral_mono hint hb fun y => ?_).trans (le_of_eq ?_)
  · by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      have h1 : μ.real ((fun x => (x, y)) ⁻¹' S) ≤ 1 := measureReal_le_one
      linarith
    · simp only [Set.indicator_of_notMem hy, zero_add]; exact hgood y hy
  · rw [integral_add ((integrable_const _).indicator hB) (integrable_const b), integral_indicator_const _ hB]
    simp

lemma measurable_Fwin_joint {n p M : ℕ} (r : ℝ) :
    Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => Fwin n r x.2 x.1) := by
  refine Measurable.iInf fun i => ?_
  have hX : Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => Xc x.1 * x.2 i) := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
    refine Finset.measurable_sum _ fun q _ => ?_
    have h1 : Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => x.1 (Sum.inl (r, q))) :=
      (measurable_pi_apply _).comp measurable_fst
    have h2 : Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => x.2 i q a) :=
      (measurable_pi_apply a).comp ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_snd))
    exact (measurable_const.mul h1).mul h2
  exact ((Real.continuous_sqrt.measurable.comp (continuous_sqn.measurable.comp hX)).sub measurable_const).abs

set_option maxHeartbeats 1600000 in
/-- The bound for one good code, with explicit parameters. -/
lemma good_code_tail {n p M : ℕ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) {c : Fin M → Mat p 1}
    (hcsh : ∀ i, sqn (c i) = p) {r δ s η κ : ℝ} (hr0 : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r)
    (hs0 : 0 < s) (hs2 : s < 2)
    (hside : ∀ m : ℝ, 0 ≤ m → ∀ y₁ y₂ : ℝ, (r - δ) * m ≤ y₁ → y₁ ≤ (r + δ) * m → (r - δ) * m ≤ y₂ →
        y₂ ≤ (r + δ) * m → (1 - s) * (y₁ + y₂) ≤ (1 - s) * (2 * s * m))
    (hη0 : 0 < η) (hκ0 : 0 ≤ κ) (hκη : κ ≤ η ^ 2 / 24) (hδη : δ ≤ η * √r)
    (hJs : |(s - 1 - log s) - (r - 1 - log r)| ≤ κ) (hδ' : δ * |1 - r| / r ≤ κ) (hpn : (p : ℝ) ≤ n)
    (hn4 : 2 * (1 + C4) / (δ / r) ^ 2 < n)
    (hN1 : 1 ≤ M * ((1 / 2) * exp (-((n : ℝ) / 2) * ((r - 1 - log r) + δ * |1 - r| / r))))
    (hn6 : 8 * log 5 ≤ η ^ 2 * n)
    (hT : ∑ i, ∑ i' ∈ univ.erase i, (1 - (1 - s) ^ 2 * (frob (c i) (c i') / p) ^ 2) ^ (-(n : ℝ) / 2) <
      exp (κ * p) * (M : ℝ) ^ 2) :
    (gam n p 1).real {ω | 3 * η * √(n : ℝ) < Fwin n r c ω} ≤ exp (-(η ^ 2 * n) / 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Jr := r - 1 - log r
  set Js := s - 1 - log s
  set δ' := δ * |1 - r| / r
  set P0 := (1 / 2) * exp (-((n : ℝ) / 2) * (Jr + δ'))
  have hP0 : 0 < P0 := by positivity
  have hPA := chi2_window_lb (p := p) hr0 hδ0 hδr hn hn4
  have hcs : ∀ i, c i ∈ shell p one1 (m := p) := fun i => (mem_shell_one1_iff _).2 (hcsh i)
  have hside' : ∀ y₁ y₂ : ℝ, (r - δ) * n ≤ y₁ → y₁ ≤ (r + δ) * n → (r - δ) * n ≤ y₂ → y₂ ≤ (r + δ) * n →
      (1 - s) * (y₁ + y₂) ≤ (1 - s) * (2 * s * n) := hside n hn0.le
  have htail := code_tail hn hp hM hcs hr0 hδ0 hs0 hs2 hside' hP0 hPA hN1 (exp_pos (κ * p)).le hT.le
    (η * √(n : ℝ)) (by positivity)
  -- the threshold is at most `3η√n`
  set e := exp (-(n : ℝ) * Js)
  have hratio : e * exp (κ * p) / P0 ^ 2 ≤ 4 * exp (3 * κ * n) := by
    have hP0sq : P0 ^ 2 = exp (-(n : ℝ) * (Jr + δ')) / 4 := by
      simp only [P0]; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hexp : -(n : ℝ) * Js + κ * p ≤ 3 * κ * n + -(n : ℝ) * (Jr + δ') := by
      have h1 : Jr - Js ≤ κ := by have := (abs_le.1 hJs).1; linarith
      have h2 : δ' ≤ κ := hδ'
      have h3 : κ * p ≤ κ * n := mul_le_mul_of_nonneg_left hpn hκ0
      nlinarith
    have h := Real.exp_le_exp.2 hexp
    rw [Real.exp_add, Real.exp_add] at h
    rw [hP0sq, div_div_eq_mul_div, div_le_iff₀ (exp_pos _)]
    simp only [e]
    nlinarith [exp_pos (3 * κ * n), exp_pos (-(n : ℝ) * (Jr + δ'))]
  have hlog : log (1 + e * exp (κ * p) / P0 ^ 2) ≤ log 5 + 3 * κ * n := by
    have h1 : 1 ≤ exp (3 * κ * n) := Real.one_le_exp (by positivity)
    have h2 : 1 + e * exp (κ * p) / P0 ^ 2 ≤ 5 * exp (3 * κ * n) := by linarith
    calc log (1 + e * exp (κ * p) / P0 ^ 2) ≤ log (5 * exp (3 * κ * n)) :=
          log_le_log (by positivity) h2
      _ = log 5 + 3 * κ * n := by rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp]
  have hsqrt : √(2 * log (1 + e * exp (κ * p) / P0 ^ 2)) ≤ η * √(n : ℝ) := by
    have hl0 : 0 ≤ log 5 := Real.log_nonneg (by norm_num)
    have h1 : √(2 * log (1 + e * exp (κ * p) / P0 ^ 2)) ≤ √(2 * log 5 + 6 * κ * n) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : √(2 * log 5 + 6 * κ * n) ≤ √(2 * log 5) + √(6 * κ * n) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * log 5),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * κ * n),
        mul_nonneg (Real.sqrt_nonneg (2 * log 5)) (Real.sqrt_nonneg (6 * κ * n))]
    have h3 : √(2 * log 5) ≤ η / 2 * √(n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [mul_pow, Real.sq_sqrt hn0.le]; nlinarith
    have h4 : √(6 * κ * n) ≤ η / 2 * √(n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [mul_pow, Real.sq_sqrt hn0.le]; nlinarith
    linarith
  have hthr : δ / √r * √(n : ℝ) + √(2 * log (1 + e * exp (κ * p) / P0 ^ 2)) + η * √(n : ℝ) ≤
      3 * η * √(n : ℝ) := by
    have h1 : δ / √r ≤ η := by rw [div_le_iff₀ (Real.sqrt_pos.2 hr0)]; exact hδη
    have h2 : δ / √r * √(n : ℝ) ≤ η * √(n : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    linarith
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (htail.trans (le_of_eq ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · congr 1; rw [mul_pow, Real.sq_sqrt hn0.le]

/-! ### `lem:radial` for `r ≠ 1` -/

set_option maxHeartbeats 3200000 in
theorem lem_radial_ne {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ window α)
    (hr1 : r ≠ 1) (hε : 0 < ε) :
    ProbTo1 (fun j => gam (n j) (p j) 1) fun j =>
      {ω | exp (-(p j) * (Irate α r + ε)) ≤
        (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε}} := by
  have hα0 : 0 < α := by linarith
  have hn_top := tendsto_n_atTop hα0 hs
  have hp_top : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  -- the window
  set aw := α ^ (-(1 / 2 : ℝ)) with haw
  have haw0 : 0 < aw := Real.rpow_pos_of_pos hα0 _
  have haw2 : aw ^ 2 = α⁻¹ := by
    rw [haw, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le]; norm_num [Real.rpow_neg_one]
  have haw1 : aw < 1 := by
    have : aw ^ 2 < 1 := by rw [haw2]; exact inv_lt_one_of_one_lt₀ hα
    nlinarith
  have hr_lo : 1 - aw < r := hr.1
  have hr_hi : r < 1 + aw := hr.2
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < |1 - r| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hr1))
  have hdaw : |1 - r| < aw := abs_lt.2 ⟨by linarith, by linarith⟩
  set J : ℝ → ℝ := fun x => x - 1 - log x with hJdef
  have hIr : Irate α r = α / 2 * J r := rfl
  have hJr0 : 0 ≤ J r := by simp only [J]; linarith [Real.log_le_sub_one_of_pos hr0]
  -- accuracy parameters
  set η := min 1 (ε / (3 * (2 * √r + 3))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 3 * η * (2 * √r + 3 * η) ≤ ε := by
    have h1 : η ≤ ε / (3 * (2 * √r + 3)) := min_le_right _ _
    have h2 : 3 * η * (2 * √r + 3 * η) ≤ 3 * η * (2 * √r + 3) := by
      have : 0 ≤ 3 * η := by positivity
      nlinarith
    have h3 : 3 * η * (2 * √r + 3) ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    linarith
  set κ := min (η ^ 2 / 24) (ε / (4 * (α + 1))) with hκdef
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ η ^ 2 / 24 := min_le_left _ _
  have hκ2 : κ ≤ ε / (4 * (α + 1)) := min_le_right _ _
  -- the half-width `δ`
  have hJc : ContinuousAt J r :=
    (continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hr0.ne')
  obtain ⟨d, hd, hdJ⟩ := Metric.continuousAt_iff.1 hJc κ hκ0
  set δ := min (min (|1 - r| / 2) (η * √r)) (min (r / 2) (min (d / 2) (κ * r / (|1 - r| + 1))))
    with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ1 : δ ≤ |1 - r| / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ η * √r := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ d / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ5 : δ ≤ κ * r / (|1 - r| + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ' : δ * |1 - r| / r ≤ κ := by
    rw [div_le_iff₀ hr0]
    have h := hδ5
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg (1 - r)]
  -- the tail endpoint `s`
  obtain ⟨s, hs0, hs2, hsr, h1s, h1s0, hside⟩ : ∃ s : ℝ, 0 < s ∧ s < 2 ∧ |s - r| = δ ∧ |1 - s| ≤ |1 - r| ∧ 0 < |1 - s| ∧
      ∀ m : ℝ, 0 ≤ m → ∀ y₁ y₂ : ℝ, (r - δ) * m ≤ y₁ → y₁ ≤ (r + δ) * m → (r - δ) * m ≤ y₂ →
        y₂ ≤ (r + δ) * m → (1 - s) * (y₁ + y₂) ≤ (1 - s) * (2 * s * m) := by
    rcases lt_or_gt_of_ne hr1 with h | h
    · have hab : |1 - r| = 1 - r := abs_of_pos (by linarith)
      rw [hab] at hδ1
      refine ⟨r + δ, by linarith, by linarith, by simp [abs_of_pos hδ0], ?_, ?_, ?_⟩
      · rw [hab, abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · intro m hm y₁ y₂ _ h1 _ h2
        have : 0 ≤ 1 - (r + δ) := by linarith
        nlinarith
    · have hab : |1 - r| = r - 1 := by rw [abs_of_neg (by linarith)]; ring
      rw [hab] at hδ1
      refine ⟨r - δ, by linarith, by linarith, by simp [abs_of_pos hδ0], ?_, ?_, ?_⟩
      · rw [hab, abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · intro m hm y₁ y₂ h1 _ h2 _
        have : 1 - (r - δ) ≤ 0 := by linarith
        nlinarith
  have hJs : |J s - J r| ≤ κ := by
    have h := hdJ (x := s) (by rw [Real.dist_eq, hsr]; linarith)
    rw [Real.dist_eq] at h; exact h.le
  set β := (1 - s) ^ 2 with hβdef
  have hβ : β ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by rw [hβdef, ← sq_abs]; positivity, ?_⟩
    have : |1 - s| < 1 := h1s.trans_lt (hdaw.trans haw1)
    rw [hβdef, ← sq_abs]; nlinarith [abs_nonneg (1 - s)]
  have hαβ : α * β ≤ 1 := by
    have h1 : β ≤ aw ^ 2 := by
      rw [hβdef, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1s.trans hdaw.le) 2
    rw [haw2] at h1
    calc α * β ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left h1 hα0.le
      _ = 1 := mul_inv_cancel₀ hα0.ne'
  set L : ℝ := -log (1 - β)
  have hL : 0 < L := neg_pos.2 (log_neg (by linarith [hβ.2]) (by linarith [hβ.1]))
  -- the code
  set γ' := Irate α r + ε / 2 with hγ'def
  have hγ'0 : 0 ≤ γ' := by rw [hγ'def, hIr]; positivity
  set M : ℕ → ℕ := fun j => Mcode γ' (p j)
  have hM : ∀ j, 0 < M j := fun j => Mcode_pos γ' (p j)
  have hMge : ∀ j, exp (γ' * p j) ≤ (M j : ℝ) := fun j => Nat.le_ceil _
  have hMle : ∀ j, (M j : ℝ) ≤ 2 * exp (γ' * p j) := fun j => by
    have h1 := Nat.ceil_lt_add_one (exp_pos (γ' * p j)).le
    have h2 : 1 ≤ exp (γ' * p j) := Real.one_le_exp (by positivity)
    simp only [M, Mcode]; linarith
  set thr : ℕ → ℝ := fun j => 3 * η * √(n j : ℝ)
  set S : ∀ j, Set ((Noise (n j) (p j) 1 → ℝ) × (Fin (M j) → Mat (p j) 1)) := fun j =>
    {x | thr j < Fwin (n j) r x.2 x.1}
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    measurableSet_lt measurable_const (measurable_Fwin_joint r)
  have := fun j => isProbabilityMeasure_shellUnif (p j)
  have hcodeP : ∀ j, IsProbabilityMeasure (codeMeas (p j) (M j)) := fun j => by
    unfold codeMeas; infer_instance
  refine probTo1_of_compl (B := fun j => {ω | 1 / 2 ≤ (codeMeas (p j) (M j)).real (Prod.mk ω ⁻¹' S j)}) ?_ ?_
  · have hev : ∀ᶠ j in atTop, log 4 ≤ (p j : ℝ) * (ε / 2) :=
      (hp_top.atTop_mul_const (by positivity)).eventually_ge_atTop _
    filter_upwards [hev] with j hj ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    set G := {R : Mat (p j) 1 | |√(sqn (Xc ω * R)) - √(r * n j)| ≤ thr j}
    have hGsub : G ⊆ {R | |sqn (Xc ω * R) / n j - r| ≤ ε} := fun R hR =>
      window_sub_target hr0 hn0 (frob_self_nonneg _) hη0.le hηε hR
    have hq := measureReal_mono (μ := shellUnif (p j)) hGsub (measure_ne_top _ _)
    have hcs := code_slice_le (n := n j) (hM j) r (thr j) ω
    have hM0 : (0 : ℝ) < M j := Nat.cast_pos.2 (hM j)
    have hexp : 2 * exp (γ' * p j) * exp (-(p j) * (Irate α r + ε)) ≤ 1 / 2 := by
      rw [mul_assoc, ← Real.exp_add]
      have he : γ' * p j + -(p j) * (Irate α r + ε) = -((p j : ℝ) * (ε / 2)) := by
        rw [hγ'def]; ring
      rw [he, Real.exp_neg]
      have h4 : (4 : ℝ) ≤ exp ((p j : ℝ) * (ε / 2)) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]; exact exp_le_exp.2 hj
      rw [mul_inv_le_iff₀ (exp_pos _)]; linarith
    have hMq : (M j : ℝ) * (shellUnif (p j)).real G < 1 / 2 := by
      calc (M j : ℝ) * (shellUnif (p j)).real G
          ≤ (M j : ℝ) * (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε} :=
            mul_le_mul_of_nonneg_left hq hM0.le
        _ < (M j : ℝ) * exp (-(p j) * (Irate α r + ε)) := mul_lt_mul_of_pos_left hω hM0
        _ ≤ 2 * exp (γ' * p j) * exp (-(p j) * (Irate α r + ε)) :=
            mul_le_mul_of_nonneg_right (hMle j) (exp_pos _).le
        _ ≤ 1 / 2 := hexp
    have hFm : MeasurableSet {c : Fin (M j) → Mat (p j) 1 | Fwin (n j) r c ω ≤ thr j} := by
      have h1 := measurable_Fwin_joint (n := n j) (p := p j) (M := M j) r
      have h2 : Measurable (Prod.mk (β := Fin (M j) → Mat (p j) 1) ω) := measurable_prodMk_left
      have h3 := h1.comp h2
      exact measurableSet_le h3 measurable_const
    have hsl : Prod.mk ω ⁻¹' S j = {c : Fin (M j) → Mat (p j) 1 | Fwin (n j) r c ω ≤ thr j}ᶜ := by
      ext c; simp [S, not_le]
    rw [hsl, probReal_compl_eq_one_sub hFm]
    linarith
  · -- eventual conditions
    have hpn_ev : ∀ᶠ j in atTop, (p j : ℝ) ≤ n j := by
      have := hs.ratio.eventually (lt_mem_nhds hα)
      filter_upwards [this] with j hj
      have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
      rw [lt_div_iff₀ hp0, one_mul] at hj; exact hj.le
    have hn2_ev : ∀ᶠ j in atTop, (n j : ℝ) ≤ (α + κ / L) * p j := by
      have := hs.ratio.eventually (gt_mem_nhds (show α < α + κ / L by have := div_pos hκ0 hL; linarith))
      filter_upwards [this] with j hj
      have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
      rw [div_lt_iff₀ hp0] at hj; exact hj.le
    have hp2_ev : ∀ᶠ j in atTop, 2 ≤ p j := hs.tend.eventually_ge_atTop 2
    have hn4_ev : ∀ᶠ j in atTop, 2 * (1 + C4) / (δ / r) ^ 2 < n j := hn_top.eventually_gt_atTop _
    have hn6_ev : ∀ᶠ j in atTop, 8 * log 5 ≤ η ^ 2 * n j :=
      (hn_top.const_mul_atTop (by positivity)).eventually_ge_atTop _
    have hl2_ev : ∀ᶠ j in atTop, log 2 ≤ (p j : ℝ) * (ε / 4) :=
      (hp_top.atTop_mul_const (by positivity)).eventually_ge_atTop _
    have h5a_ev : ∀ᶠ j in atTop, (n j : ℝ) / 2 * (J r + κ) ≤ p j * (α / 2 * J r + ε / 4) := by
      have hlim : Tendsto (fun j => (n j : ℝ) / p j * ((J r + κ) / 2)) atTop (𝓝 (α * ((J r + κ) / 2))) :=
        hs.ratio.mul_const _
      have hlt : α * ((J r + κ) / 2) < α / 2 * J r + ε / 4 := by
        have h1 : α * κ ≤ α * (ε / (4 * (α + 1))) := mul_le_mul_of_nonneg_left hκ2 hα0.le
        have h2 : α * (ε / (4 * (α + 1))) < ε / 4 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        nlinarith
      filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with j hj
      have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
      have : (n j : ℝ) / 2 * (J r + κ) = p j * ((n j : ℝ) / p j * ((J r + κ) / 2)) := by
        field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left hj.le hp0.le
    -- the bound
    set Bad : ∀ j, Set (Fin (M j) → Mat (p j) 1) := fun j =>
      {c | ¬ (∀ i, sqn (c i) = p j) ∨ exp (κ * p j) * (M j : ℝ) ^ 2 ≤
        ∑ i, ∑ i' ∈ univ.erase i, (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2)) (frob (c i) (c i') / p j)}
    have hBadm : ∀ j, MeasurableSet (Bad j) := fun j => by
      have hA : MeasurableSet {c : Fin (M j) → Mat (p j) 1 | ∀ i, sqn (c i) = p j} := by
        have : {c : Fin (M j) → Mat (p j) 1 | ∀ i, sqn (c i) = p j} = ⋂ i, {c | sqn (c i) = p j} := by
          ext; simp
        rw [this]
        refine MeasurableSet.iInter fun i => ?_
        have h1 : Measurable (fun c : Fin (M j) → Mat (p j) 1 => sqn (c i)) :=
          continuous_sqn.measurable.comp (measurable_pi_apply i)
        exact measurableSet_eq_fun h1 (measurable_const (a := (p j : ℝ)))
      have hB2 : Measurable (fun c : Fin (M j) → Mat (p j) 1 => ∑ i, ∑ i' ∈ univ.erase i,
          (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2)) (frob (c i) (c i') / p j)) := by
        refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ => ?_
        have hG : Measurable (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2)) := by fun_prop
        exact hG.comp ((measurable_frob_pair i i').div_const _)
      have hU := hA.compl.union (measurableSet_le (measurable_const (a := exp (κ * p j) * (M j : ℝ) ^ 2)) hB2)
      convert hU using 1
      ext c; simp only [Bad, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    have hbound : ∀ᶠ j in atTop, (gam (n j) (p j) 1).real
        {ω | 1 / 2 ≤ (codeMeas (p j) (M j)).real (Prod.mk ω ⁻¹' S j)} ≤
        2 * (π * exp (L / β) * p j * exp (-(κ / 2) * p j) + exp (-(η ^ 2 * n j) / 2)) := by
      filter_upwards [hpn_ev, hn2_ev, hp2_ev, hn4_ev, hn6_ev, hl2_ev, h5a_ev] with j hpn hn2 hp2 hn4 hn6 hl2 h5a
      have hn := (hs.pos j).1
      have hp := (hs.pos j).2
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
      have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
      have hmk := prod_slice_markov (gam (n j) (p j) 1) (codeMeas (p j) (M j)) (hSm j)
        (by norm_num : (0 : ℝ) < 1 / 2)
      have hN1 : 1 ≤ (M j : ℝ) * ((1 / 2) * exp (-((n j : ℝ) / 2) * ((r - 1 - log r) + δ * |1 - r| / r))) := by
        have h1 : exp (γ' * p j) * ((1 / 2) * exp (-((n j : ℝ) / 2) * ((r - 1 - log r) + δ * |1 - r| / r))) ≤
            (M j : ℝ) * ((1 / 2) * exp (-((n j : ℝ) / 2) * ((r - 1 - log r) + δ * |1 - r| / r))) :=
          mul_le_mul_of_nonneg_right (hMge j) (by positivity)
        refine le_trans ?_ h1
        rw [← mul_assoc, mul_comm (exp _) (1 / 2), mul_assoc, ← Real.exp_add]
        have hex : log 2 ≤ γ' * p j + -((n j : ℝ) / 2) * ((r - 1 - log r) + δ * |1 - r| / r) := by
          have hJ : J r = r - 1 - log r := rfl
          rw [hγ'def, hIr]
          have h2 : (n j : ℝ) / 2 * (δ * |1 - r| / r) ≤ (n j : ℝ) / 2 * κ :=
            mul_le_mul_of_nonneg_left hδ' (by positivity)
          rw [hJ] at h5a
          nlinarith
        have := Real.exp_le_exp.2 hex
        rw [Real.exp_log two_pos] at this
        linarith
      have hprod : ((gam (n j) (p j) 1).prod (codeMeas (p j) (M j))).real (S j) ≤
          (codeMeas (p j) (M j)).real (Bad j) + exp (-(η ^ 2 * n j) / 2) := by
        refine prod_real_le_of_slices _ _ (hSm j) (hBadm j) (exp_pos _).le fun c hc => ?_
        simp only [Bad, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
        obtain ⟨hsh, hlt⟩ := hc
        have hpre : (fun ω => (ω, c)) ⁻¹' S j = {ω | 3 * η * √(n j : ℝ) < Fwin (n j) r c ω} := rfl
        rw [hpre]
        exact good_code_tail hn hp (hM j) hsh hr0 hδ0 (by linarith) hs0 hs2 hside hη0 hκ0.le hκ1 hδ2
          hJs hδ' hpn hn4 hN1 hn6 hlt
      have hbad : (codeMeas (p j) (M j)).real (Bad j) ≤ π * exp (L / β) * p j * exp (-(κ / 2) * p j) := by
        have h := code_pair_bad hβ hαβ hκ0 hp2 (hM j) hn2
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        rw [ENNReal.toReal_ofReal (by positivity)] at h2
        exact h2
      calc _ ≤ ((gam (n j) (p j) 1).prod (codeMeas (p j) (M j))).real (S j) / (1 / 2) := hmk
        _ ≤ ((codeMeas (p j) (M j)).real (Bad j) + exp (-(η ^ 2 * n j) / 2)) / (1 / 2) :=
            div_le_div_of_nonneg_right hprod (by norm_num)
        _ ≤ 2 * (π * exp (L / β) * p j * exp (-(κ / 2) * p j) + exp (-(η ^ 2 * n j) / 2)) := by
            rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]; gcongr
    refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) hbound ?_
    have h1 : Tendsto (fun j => π * exp (L / β) * p j * exp (-(κ / 2) * p j)) atTop (𝓝 0) := by
      have hx : Tendsto (fun j => (κ / 2) * (p j : ℝ)) atTop atTop := hp_top.const_mul_atTop (by positivity)
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
      have h' := h.const_mul (π * exp (L / β) * (2 / κ))
      rw [mul_zero] at h'
      refine h'.congr fun j => ?_
      simp only [Function.comp_def, pow_one]
      field_simp
    have h2 : Tendsto (fun j => exp (-(η ^ 2 * n j) / 2)) atTop (𝓝 0) := by
      have hx : Tendsto (fun j => η ^ 2 * (n j : ℝ) / 2) atTop atTop :=
        (hn_top.const_mul_atTop (by positivity)).atTop_div_const two_pos
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hx
      refine this.congr fun j => ?_
      simp only [Function.comp_def]; ring_nf
    simpa using (h1.add h2).const_mul 2

/-! ### `lem:radial` -/

/-- **`lem:radial`** (quenched radial large deviations). For `R₁` uniform on the sphere of radius `√p`,
independent of `X`, `r ∈ W` and `ε > 0`:
`P( P(| |XR₁|²/n − r| ≤ ε | X) ≥ e^{−p(I(r)+ε)} ) → 1`. -/
theorem lem_radial {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ window α) (hε : 0 < ε) :
    ProbTo1 (fun j => gam (n j) (p j) 1) fun j =>
      {ω | exp (-(p j) * (Irate α r + ε)) ≤
        (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε}} := by
  rcases eq_or_ne r 1 with h | h
  · subst h; exact lem_radial_one hα hs hε
  · exact lem_radial_ne hα hs hr h hε


end GaussianComparison.Limit
