/-
Paper IV, `sec:ub`: explicit upper bounds (`prop:explicit`), the linear-estimator bound (`lem:rotinv`,
`prop:linub`) and the unconditional phase statements (`cor:uncond`).

**Status: proved, no `sorry`.** This file has the definitions and `prop_explicit`. `lem_rotinv` is in `RotInv.lean`, `prop_linub` in
`LinUB.lean`, and `cor_uncond`, `cor_uncond_abc` in `Uncond.lean`.

Formulation.
* *Almost surely* (`prop:explicit`): the data sets for different `j` live on one probability space `(Ω, ℙ)` through
  random variables `X j : Ω → Data` of law `dataLaw`, with any coupling.
* *Marchenko–Pastur law with ratio `γ` and unit mean* (`mpRatio`): the density
  `√((b − x)(x − a))/(2πγx)` on `[a, b]`, `a, b = (1 ∓ √γ)²`, plus an atom `(1 − 1/γ)₊` at `0`.
* *Spectral convergence* in `lem:rotinv` is stated through moments, `N⁻¹ tr Pᵏ → ∫ xᵏ dρ` in probability for every
  `k`; for `‖P‖ ≤ C` and compactly supported `ρ` this is equivalent to weak convergence in probability.
* *Conditional uniformity* in `lem:rotinv`: for every measurable choice `R(v) ∈ O(N)` fixing `v`, the joint law of
  `(v, a, ‖ξ‖, R(v)ξ)` equals that of `(v, a, ‖ξ‖, ξ)`.
* The phase statements (a)–(c) of `cor:uncond` are the general statement with
  `C = {|θ'| ≤ δ}`, `{|θ'| ≥ δ}`, `{|m| ≤ δ}`; they are stated separately.
-/
import GaussianComparison.Attention.Potential

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

/-- The fields of `prop:explicit`: `h_l = σ(az_{1l} + bz_{2l}) + π_l b`. -/
def hExpl (P : Params) (a b : ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun l => P.σ * (a * z (0, l) + b * z (1, l)) + piS l * b

/-- `U(a,b) = E g(h,h*) + (λ/(2α))(a² + b²)`. -/
def Uexpl (P : Params) (α a b : ℝ) : ℝ :=
  ∫ z, gLoss P (hExpl P a b z) (hstar P z) ∂zLaw + P.lam / (2 * α) * (a ^ 2 + b ^ 2)

private lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ rexp (u ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ rexp (t ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · simpa [Real.cosh_neg, neg_sq] using h (-u) (neg_nonneg.2 hu)
  intro t ht
  have hg : ∀ s : ℝ, 0 ≤ s → Real.sinh s ≤ s * Real.cosh s := by
    intro s hs
    let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
    have hgd : ∀ x, HasDerivAt g (x * Real.sinh x) x := fun x => by
      have h1 : HasDerivAt (fun x => x * Real.cosh x) (1 * Real.cosh x + x * Real.sinh x) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
      have h2 := h1.sub (Real.hasDerivAt_sinh x)
      convert h2 using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hgd x).continuousAt.continuousWithinAt)
        (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hgd x).deriv]
          have hx0 : 0 ≤ x := interior_subset hx
          exact mul_nonneg hx0 (Real.sinh_nonneg_iff.2 hx0))
    have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.2 (le_refl 0)) hs hs
    simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let f : ℝ → ℝ := fun x => Real.cosh x * rexp (-(x ^ 2 / 2))
  have hfd : ∀ x, HasDerivAt f ((Real.sinh x - x * Real.cosh x) * rexp (-(x ^ 2 / 2))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1; ring
    have h2 := (Real.hasDerivAt_cosh x).mul (h1.exp)
    convert h2 using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hfd x).continuousAt.continuousWithinAt)
      (fun x _ => (hfd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hfd x).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hg x hx0)) (Real.exp_pos _).le)
  have hf : f t ≤ f 0 := hanti (Set.mem_Ici.2 (le_refl 0)) ht ht
  simp only [f, Real.cosh_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hf
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hf
  exact hf

private lemma hoeffding_pi {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (n : ℕ) {φ : α → ℝ} (hφm : Measurable φ) {B : ℝ} (hB : 0 < B)
    (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ B) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => μ₀).real
      {x : Fin n → α | ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, φ (x i)) - ∫ y, φ y ∂μ₀|} ≤
      2 * rexp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_le_one).trans (by norm_num)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  set m : ℝ := ∫ y, φ y ∂μ₀
  have hφ_int : Integrable φ μ₀ :=
    Integrable.of_bound hφm.aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφb y).1]; exact (hφb y).2)
  have hm0 : 0 ≤ m := integral_nonneg fun y => (hφb y).1
  have hmB : m ≤ B := by
    calc m = ∫ y, φ y ∂μ₀ := rfl
      _ ≤ ∫ _, B ∂μ₀ := integral_mono hφ_int (integrable_const B) fun y => (hφb y).2
      _ = B := by simp
  set Y : α → ℝ := fun y => φ y - m
  have hY_bd : ∀ y, |Y y| ≤ B := fun y =>
    abs_le.2 ⟨by linarith [(hφb y).1, hmB], by linarith [(hφb y).2, hm0]⟩
  have hY_int : Integrable Y μ₀ := hφ_int.sub (integrable_const m)
  have hY_mean : ∫ y, Y y ∂μ₀ = 0 := by
    simp only [Y, integral_sub hφ_int (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self, m]
  have hmgf1 : ∀ t : ℝ, ∫ y, rexp (t * Y y) ∂μ₀ ≤ rexp ((t * B) ^ 2 / 2) := by
    intro t
    have hconv : ∀ y, rexp (t * Y y) ≤
        ((B + Y y) / (2 * B)) * rexp (t * B) + ((B - Y y) / (2 * B)) * rexp (-(t * B)) := by
      intro y
      have h1 : 0 ≤ (B + Y y) / (2 * B) := div_nonneg (by linarith [(abs_le.1 (hY_bd y)).1]) (by positivity)
      have h2 : 0 ≤ (B - Y y) / (2 * B) := div_nonneg (by linarith [(abs_le.1 (hY_bd y)).2]) (by positivity)
      have hsum : (B + Y y) / (2 * B) + (B - Y y) / (2 * B) = 1 := by field_simp [hB.ne']; ring
      have hlin : (B + Y y) / (2 * B) * (t * B) + (B - Y y) / (2 * B) * (-(t * B)) = t * Y y := by
        field_simp [hB.ne']; ring
      have hc := convexOn_exp.2 (Set.mem_univ (t * B)) (Set.mem_univ (-(t * B))) h1 h2 hsum
      simpa only [smul_eq_mul, hlin] using hc
    have hintL : Integrable (fun y => rexp (t * Y y)) μ₀ :=
      Integrable.of_bound ((continuous_exp.comp (continuous_const_mul t)).measurable.comp
        (hφm.sub measurable_const)).aestronglyMeasurable (rexp (|t| * B)) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hY_bd y)))
    have h1_int : Integrable (fun y => (B + Y y) / (2 * B) * rexp (t * B)) μ₀ :=
      (((integrable_const B).add hY_int).div_const (2 * B)).mul_const _
    have h2_int : Integrable (fun y => (B - Y y) / (2 * B) * rexp (-(t * B))) μ₀ :=
      (((integrable_const B).sub hY_int).div_const (2 * B)).mul_const _
    have hintR : Integrable (fun y => ((B + Y y) / (2 * B)) * rexp (t * B) +
        ((B - Y y) / (2 * B)) * rexp (-(t * B))) μ₀ := h1_int.add h2_int
    calc ∫ y, rexp (t * Y y) ∂μ₀
        ≤ ∫ y, (((B + Y y) / (2 * B)) * rexp (t * B) +
            ((B - Y y) / (2 * B)) * rexp (-(t * B))) ∂μ₀ :=
          integral_mono hintL hintR hconv
      _ = Real.cosh (t * B) := by
          rw [integral_add h1_int h2_int,
            integral_mul_const, integral_mul_const, integral_div, integral_div,
            integral_add (integrable_const B) hY_int, integral_sub (integrable_const B) hY_int,
            hY_mean, integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero, sub_zero, Real.cosh_eq]
          field_simp [hB.ne']
      _ ≤ rexp ((t * B) ^ 2 / 2) := cosh_le_exp_half_sq (t * B)
  have htail : ∀ s : ℝ, s = 1 ∨ s = -1 →
      (Measure.pi fun _ : Fin n => μ₀).real {x : Fin n → α | n * ε < s * ∑ i : Fin n, Y (x i)} ≤
        rexp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
    intro s hs
    set t : ℝ := s * (ε / B ^ 2)
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsub : {x : Fin n → α | n * ε < s * ∑ i : Fin n, Y (x i)} ⊆
        {x : Fin n → α | rexp (ε / B ^ 2 * (n * ε)) ≤ rexp (t * ∑ i : Fin n, Y (x i))} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      apply Real.exp_le_exp.2
      have : t * ∑ i : Fin n, Y (x i) = ε / B ^ 2 * (s * ∑ i : Fin n, Y (x i)) := by simp only [t]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (le_of_lt hx) (by positivity)
    have hint : Integrable (fun x : Fin n → α => rexp (t * ∑ i : Fin n, Y (x i)))
        (Measure.pi fun _ : Fin n => μ₀) := by
      refine Integrable.of_bound ?_ (rexp (|t| * (n * B))) (ae_of_all _ fun x => ?_)
      · exact ((continuous_exp.comp (continuous_const_mul t)).measurable.comp
          (Finset.measurable_sum _ fun i _ => (hφm.sub measurable_const).comp (measurable_pi_apply i))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.2
        calc t * ∑ i : Fin n, Y (x i) ≤ |t * ∑ i : Fin n, Y (x i)| := le_abs_self _
          _ = |t| * |∑ i : Fin n, Y (x i)| := abs_mul _ _
          _ ≤ |t| * ∑ i : Fin n, |Y (x i)| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ ≤ |t| * ∑ _i : Fin n, B := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hY_bd (x i)) (abs_nonneg _)
          _ = |t| * (n * B) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (μ := Measure.pi fun _ : Fin n => μ₀) (ae_of_all _ fun _ => (Real.exp_pos _).le) hint
      (rexp (ε / B ^ 2 * (n * ε)))
    have hprod : ∫ x : Fin n → α, rexp (t * ∑ i : Fin n, Y (x i)) ∂(Measure.pi fun _ : Fin n => μ₀) =
        (∫ y, rexp (t * Y y) ∂μ₀) ^ n := by
      have heq : (fun x : Fin n → α => rexp (t * ∑ i : Fin n, Y (x i))) =
          fun x => ∏ i : Fin n, rexp (t * Y (x i)) := by
        ext x; rw [Finset.mul_sum, Real.exp_sum]
      rw [heq, MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ₀)
        (f := fun _ y => rexp (t * Y y)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmgf_n : (∫ y, rexp (t * Y y) ∂μ₀) ^ n ≤ rexp ((n : ℝ) * ((t * B) ^ 2 / 2)) := by
      calc (∫ y, rexp (t * Y y) ∂μ₀) ^ n
          ≤ (rexp ((t * B) ^ 2 / 2)) ^ n :=
            pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (hmgf1 t) n
        _ = rexp ((n : ℝ) * ((t * B) ^ 2 / 2)) := by rw [← Real.exp_natCast_mul]
    calc (Measure.pi fun _ : Fin n => μ₀).real {x : Fin n → α | n * ε < s * ∑ i : Fin n, Y (x i)}
        ≤ (Measure.pi fun _ : Fin n => μ₀).real
            {x : Fin n → α | rexp (ε / B ^ 2 * (n * ε)) ≤ rexp (t * ∑ i : Fin n, Y (x i))} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (∫ x : Fin n → α, rexp (t * ∑ i : Fin n, Y (x i)) ∂(Measure.pi fun _ : Fin n => μ₀)) /
            rexp (ε / B ^ 2 * (n * ε)) := by
          rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmarkov
      _ ≤ rexp ((n : ℝ) * ((t * B) ^ 2 / 2)) / rexp (ε / B ^ 2 * (n * ε)) := by
          rw [hprod]; exact div_le_div_of_nonneg_right hmgf_n (Real.exp_pos _).le
      _ = rexp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
          rw [← Real.exp_sub]; congr 1
          have htB : (t * B) ^ 2 = ε ^ 2 / B ^ 2 := by
            simp only [t]
            have : s * (ε / B ^ 2) * B = s * (ε / B) := by field_simp [hB.ne']
            rw [this, mul_pow, hs2, one_mul, div_pow]
          rw [htB]; ring
  have hsub_union : {x : Fin n → α | ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, φ (x i)) - m|} ⊆
      {x : Fin n → α | n * ε < 1 * ∑ i : Fin n, Y (x i)} ∪
      {x : Fin n → α | n * ε < (-1) * ∑ i : Fin n, Y (x i)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    have hsumY : ∑ i : Fin n, Y (x i) = (∑ i : Fin n, φ (x i)) - n * m := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hrew : (n : ℝ)⁻¹ * (∑ i : Fin n, φ (x i)) - m = (n : ℝ)⁻¹ * ∑ i : Fin n, Y (x i) := by
      rw [hsumY]; field_simp [hn'.ne']
    rw [hrew, abs_mul, abs_of_pos (inv_pos.2 hn'), ← div_eq_inv_mul, lt_div_iff₀' hn', lt_abs] at hx
    rcases hx with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hunion : (Measure.pi fun _ : Fin n => μ₀).real
      {x : Fin n → α | ε < |(n : ℝ)⁻¹ * (∑ i : Fin n, φ (x i)) - m|} ≤
      (Measure.pi fun _ : Fin n => μ₀).real {x : Fin n → α | n * ε < 1 * ∑ i : Fin n, Y (x i)} +
      (Measure.pi fun _ : Fin n => μ₀).real {x : Fin n → α | n * ε < (-1) * ∑ i : Fin n, Y (x i)} :=
    (ENNReal.toReal_mono (measure_ne_top (Measure.pi fun _ : Fin n => μ₀) _)
      (measure_mono hsub_union)).trans (measureReal_union_le _ _)
  linarith [htail 1 (Or.inl rfl), htail (-1) (Or.inr rfl)]

private lemma measurePreserving_projZ {σ : ℝ} (hσ : 0 < σ) {d : ℕ} {e₁ e₂ : Fin d → ℝ}
    (h1 : e₁ ⬝ᵥ e₁ = 1) (h2 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) :
    MeasurePreserving
      (fun x : Matrix (Fin 2) (Fin d) ℝ => fun p : Fin 2 × Fin 2 =>
        (if p.1 = 0 then x p.2 ⬝ᵥ e₁ else x p.2 ⬝ᵥ e₂) / σ)
      (Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
      zLaw := by
  set f : Matrix (Fin 2) (Fin d) ℝ → (Fin 2 × Fin 2 → ℝ) :=
    fun x p => (if p.1 = 0 then x p.2 ⬝ᵥ e₁ else x p.2 ⬝ᵥ e₂) / σ
  have hf_meas : Measurable f := by
    rw [measurable_pi_iff]
    intro p
    by_cases hp : p.1 = 0 <;> simp only [f, hp, ite_true, ite_false, dotProduct] <;> fun_prop
  refine ⟨hf_meas, ?_⟩
  set μ₀ : Measure (Matrix (Fin 2) (Fin d) ℝ) :=
    Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hprob : IsProbabilityMeasure μ₀ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 =>
      Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
    infer_instance
  have : IsProbabilityMeasure (Measure.map f μ₀) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]
    exact hprob.measure_univ
  change Measure.map f μ₀ = zLaw
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have hint_map : ∫ z, Complex.exp ((L z : ℝ) * Complex.I) ∂Measure.map f μ₀ =
      ∫ x, Complex.exp ((L (f x) : ℝ) * Complex.I) ∂μ₀ :=
    integral_map hf_meas.aemeasurable (by fun_prop)
  rw [hint_map]
  set c : Fin 2 × Fin 2 → ℝ := fun p => L (Pi.single p 1)
  have hL : ∀ z : Fin 2 × Fin 2 → ℝ, L z = ∑ p, c p * z p := fun z => by
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show Pi.single p (z p) = z p • (Pi.single p 1 : Fin 2 × Fin 2 → ℝ) by
      ext q; by_cases h : q = p <;> simp [h], map_smul, smul_eq_mul, mul_comm]
  have hR : ∫ z, Complex.exp ((L z : ℝ) * Complex.I) ∂zLaw =
      Complex.exp (-((∑ p, c p ^ 2 : ℝ) : ℂ) / 2) := by
    simp_rw [hL, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin 2 × Fin 2 => gaussianReal 0 1)
      (f := fun p x => Complex.exp ((c p * x : ℝ) * Complex.I))]
    simp_rw [Complex.ofReal_mul, ← charFun_apply_real, charFun_gaussianReal]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hL_f : ∀ x : Matrix (Fin 2) (Fin d) ℝ,
      L (f x) = ∑ l : Fin 2, ∑ k : Fin d, ((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ) * x l k := by
    intro x
    rw [hL, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : f x (0, l) = (x l ⬝ᵥ e₁) / σ := by simp [f]
    have h1 : f x (1, l) = (x l ⬝ᵥ e₂) / σ := by simp [f]
    rw [h0, h1]
    simp only [dotProduct, mul_div_assoc', Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hL_int : ∫ x, Complex.exp ((L (f x) : ℝ) * Complex.I) ∂μ₀ =
      Complex.exp (-((∑ p, c p ^ 2 : ℝ) : ℂ) / 2) := by
    simp_rw [hL_f, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    change ∫ x : Fin 2 → Fin d → ℝ,
        ∏ l : Fin 2, ∏ k : Fin d, Complex.exp (((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ * x l k : ℝ) * Complex.I)
      ∂(Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2))) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin 2 => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
      (f := fun l row => ∏ k : Fin d, Complex.exp (((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ * row k : ℝ) * Complex.I))]
    have hrow : ∀ l : Fin 2,
        ∫ row : Fin d → ℝ, ∏ k : Fin d,
            Complex.exp (((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ * row k : ℝ) * Complex.I)
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2))) =
        Complex.exp (-(((c (0, l) ^ 2 + c (1, l) ^ 2) : ℝ) : ℂ) / 2) := by
      intro l
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
        (f := fun k r => Complex.exp (((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ * r : ℝ) * Complex.I))]
      simp_rw [Complex.ofReal_mul, ← charFun_apply_real, charFun_gaussianReal]
      rw [← Complex.exp_sum]
      congr 1
      have hsum_real : ∑ k : Fin d, σ ^ 2 * ((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ) ^ 2 =
          c (0, l) ^ 2 + c (1, l) ^ 2 := by
        have hterm : ∀ k : Fin d, σ ^ 2 * ((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ) ^ 2 =
            c (0, l) ^ 2 * (e₁ k * e₁ k) + 2 * c (0, l) * c (1, l) * (e₁ k * e₂ k) +
              c (1, l) ^ 2 * (e₂ k * e₂ k) := fun k => by
          field_simp [hσ.ne']; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        change c (0, l) ^ 2 * (e₁ ⬝ᵥ e₁) + 2 * c (0, l) * c (1, l) * (e₁ ⬝ᵥ e₂) +
          c (1, l) ^ 2 * (e₂ ⬝ᵥ e₂) = _
        rw [h1, h2, h12]; ring
      have hsum_c : ∑ k : Fin d,
          ((((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ : ℝ) : ℂ) * (0 : ℝ) * Complex.I -
            ((Real.toNNReal (σ ^ 2) : ℝ) : ℂ) * (((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ : ℝ) : ℂ) ^ 2 / 2) =
          -(((∑ k : Fin d, σ ^ 2 * ((c (0, l) * e₁ k + c (1, l) * e₂ k) / σ) ^ 2 : ℝ) : ℂ)) / 2 := by
        rw [Real.coe_toNNReal _ (sq_nonneg _)]
        push_cast
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      simpa only [hsum_real] using hsum_c
    simp_rw [hrow, ← Complex.exp_sum]
    congr 1
    rw [Fintype.sum_prod_type_right]
    simp_rw [Fin.sum_univ_two]
    push_cast; ring
  rw [hL_int, hR]

private lemma tendsto_Eseq (P : Params) (a b : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun j => ∫ z, gLoss P (fun l => P.σ * (a * r j * z (0, l) + b * z (1, l)) + piS l * b)
      (fun l => P.σ * r j * z (0, l)) ∂zLaw) atTop
      (𝓝 (∫ z, gLoss P (hExpl P a b z) (hstar P z) ∂zLaw)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 2 * P.σ ^ 2) ?_ (integrable_const _) ?_ ?_
  · intro j
    have hc1 : Continuous (fun z : Fin 2 × Fin 2 → ℝ =>
        fun l : Fin 2 => P.σ * (a * r j * z (0, l) + b * z (1, l)) + piS l * b) :=
      continuous_pi fun l =>
        (continuous_const.mul ((continuous_const.mul (continuous_apply (0, l))).add
          (continuous_const.mul (continuous_apply (1, l))))).add continuous_const
    have hc2 : Continuous (fun z : Fin 2 × Fin 2 → ℝ => fun l : Fin 2 => P.σ * r j * z (0, l)) :=
      continuous_pi fun l => continuous_const.mul (continuous_apply (0, l))
    exact ((continuous_gLoss P).comp (hc1.prodMk hc2)).aestronglyMeasurable
  · intro j
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gLoss_nonneg P _ _)]
    exact gLoss_le P _ _
  · refine ae_of_all _ fun z => ?_
    have h1 : ∀ l : Fin 2, Tendsto (fun j => P.σ * (a * r j * z (0, l) + b * z (1, l)) + piS l * b)
        atTop (𝓝 (hExpl P a b z l)) := fun l => by
      have ha : Tendsto (fun j => a * r j * z (0, l)) atTop (𝓝 (a * 1 * z (0, l))) :=
        (hr.const_mul a).mul_const (z (0, l))
      have hb : Tendsto (fun j => P.σ * (a * r j * z (0, l) + b * z (1, l)) + piS l * b)
          atTop (𝓝 (P.σ * (a * 1 * z (0, l) + b * z (1, l)) + piS l * b)) :=
        ((ha.add tendsto_const_nhds).const_mul P.σ).add tendsto_const_nhds
      simpa only [hExpl, mul_one] using hb
    have h2 : ∀ l : Fin 2, Tendsto (fun j => P.σ * r j * z (0, l)) atTop (𝓝 (hstar P z l)) := fun l => by
      have hc : Tendsto (fun j => P.σ * r j * z (0, l)) atTop (𝓝 (P.σ * 1 * z (0, l))) :=
        (hr.const_mul P.σ).mul_const (z (0, l))
      simpa only [hstar, mul_one] using hc
    have hlogit : Continuous logit := by
      unfold logit
      exact continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
        fun x => ne_of_gt (add_pos one_pos (Real.exp_pos (-x)))
    have ht_s1 : ∀ {f : ℕ → Fin 2 → ℝ} {v : Fin 2 → ℝ}, (∀ l, Tendsto (fun j => f j l) atTop (𝓝 (v l))) →
        Tendsto (fun j => s1 (f j)) atTop (𝓝 (s1 v)) := fun hf =>
      hlogit.continuousAt.tendsto.comp ((hf 0).mul ((hf 0).sub (hf 1)))
    have ht_s2 : ∀ {f : ℕ → Fin 2 → ℝ} {v : Fin 2 → ℝ}, (∀ l, Tendsto (fun j => f j l) atTop (𝓝 (v l))) →
        Tendsto (fun j => s2 (f j)) atTop (𝓝 (s2 v)) := fun hf =>
      hlogit.continuousAt.tendsto.comp ((hf 1).mul ((hf 1).sub (hf 0)))
    have ht_T0 : Tendsto (fun j => Tm P (fun l => P.σ * r j * z (0, l)) 0 0) atTop
        (𝓝 (Tm P (hstar P z) 0 0)) := by
      simp only [Tm, Sm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one]
      exact ((ht_s1 h2).const_mul (1 - P.ω)).add tendsto_const_nhds
    have ht_T1 : Tendsto (fun j => Tm P (fun l => P.σ * r j * z (0, l)) 1 1) atTop
        (𝓝 (Tm P (hstar P z) 1 1)) := by
      simp only [Tm, Sm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        cons_val', cons_val_one, cons_val_fin_one]
      exact ((ht_s2 h2).const_mul (1 - P.ω)).add tendsto_const_nhds
    unfold gLoss
    exact ((((ht_T0.sub (ht_s1 h1)).pow 2).add ((ht_T1.sub (ht_s2 h1)).pow 2)).const_mul (P.σ ^ 2))

private lemma measurable_logit : Measurable logit :=
  (continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    fun x => ne_of_gt (add_pos one_pos (Real.exp_pos (-x)))).measurable

private lemma measurable_gLoss_comp (P : Params) {α : Type*} [MeasurableSpace α]
    {f1 f2 : α → Fin 2 → ℝ} (h1 : ∀ l, Measurable fun y => f1 y l)
    (h2 : ∀ l, Measurable fun y => f2 y l) :
    Measurable (fun y => gLoss P (f1 y) (f2 y)) := by
  have hs1 : ∀ {f : α → Fin 2 → ℝ}, (∀ l, Measurable fun y => f y l) →
      Measurable (fun y => s1 (f y)) := fun hf =>
    measurable_logit.comp ((hf 0).mul ((hf 0).sub (hf 1)))
  have hs2 : ∀ {f : α → Fin 2 → ℝ}, (∀ l, Measurable fun y => f y l) →
      Measurable (fun y => s2 (f y)) := fun hf =>
    measurable_logit.comp ((hf 1).mul ((hf 1).sub (hf 0)))
  unfold gLoss Tm Sm
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  exact (((((hs1 h2).const_mul (1 - P.ω)).add measurable_const).sub (hs1 h1)).pow_const 2 |>.add
    (((((hs2 h2).const_mul (1 - P.ω)).add measurable_const).sub (hs2 h1)).pow_const 2)).const_mul (P.σ ^ 2)

private lemma measurable_fields_coord {d : ℕ} (u Q : Fin d → ℝ) (l : Fin 2) :
    Measurable (fun y : Matrix (Fin 2) (Fin d) ℝ => fields u Q y l) := by
  unfold fields mOv dotProduct
  exact ((Finset.measurable_sum Finset.univ fun k _ =>
    (by fun_prop : Measurable fun y : Matrix (Fin 2) (Fin d) ℝ => y l k).mul measurable_const).div_const _).add measurable_const

private lemma measurable_tfields_coord {d : ℕ} (Qs : Fin d → ℝ) (l : Fin 2) :
    Measurable (fun y : Matrix (Fin 2) (Fin d) ℝ => tfields Qs y l) := by
  unfold tfields dotProduct
  exact (Finset.measurable_sum Finset.univ fun k _ =>
    (by fun_prop : Measurable fun y : Matrix (Fin 2) (Fin d) ℝ => y l k).mul measurable_const).div_const _

private lemma measurable_sample_gLoss (P : Params) {d : ℕ} (u Qs Q : Fin d → ℝ) :
    Measurable (fun y : Matrix (Fin 2) (Fin d) ℝ => gLoss P (fields u Q y) (tfields Qs y)) :=
  measurable_gLoss_comp P (measurable_fields_coord u Q) (measurable_tfields_coord Qs)

private lemma measurable_risk_sub_riskF (P : Params) {n d : ℕ} (u Qs Q : Fin d → ℝ) :
    Measurable (fun x : Data n d => |risk P u Qs x Q - riskF P u Qs x Q|) := by
  have hSm_comp : ∀ (f : Data n d → Fin 2 → ℝ), (∀ l, Measurable fun x => f x l) →
      ∀ i r, Measurable (fun x => Sm (f x) i r) := fun f hf i r => by
    have hs1 : Measurable (fun x => s1 (f x)) := measurable_logit.comp ((hf 0).mul ((hf 0).sub (hf 1)))
    have hs2 : Measurable (fun x => s2 (f x)) := measurable_logit.comp ((hf 1).mul ((hf 1).sub (hf 0)))
    fin_cases i <;> fin_cases r <;> simp only [Sm, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    · exact hs1
    · exact measurable_const.sub hs1
    · exact measurable_const.sub hs2
    · exact hs2
  have hTm_comp : ∀ (f : Data n d → Fin 2 → ℝ), (∀ l, Measurable fun x => f x l) →
      ∀ i r, Measurable (fun x => Tm P (f x) i r) := fun f hf i r => by
    simp only [Tm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hSm_comp f hf i r).const_mul (1 - P.ω)).add measurable_const
  have hr_m : Measurable (fun x : Data n d => risk P u Qs x Q) := by
    unfold risk fro2
    refine Measurable.const_mul ((Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun μ _ =>
      Measurable.const_mul (Finset.measurable_sum (Finset.univ : Finset (Fin 2)) fun i _ =>
        Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun k _ =>
          Measurable.pow_const (c := 2) ?_) _).add measurable_const) _
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have htf : ∀ l, Measurable (fun x : Data n d => tfields Qs (x μ) l) :=
      fun l => (measurable_tfields_coord Qs l).comp (measurable_pi_apply μ)
    have hf : ∀ l, Measurable (fun x : Data n d => fields u Q (x μ) l) :=
      fun l => (measurable_fields_coord u Q l).comp (measurable_pi_apply μ)
    exact (Finset.measurable_sum Finset.univ fun r _ =>
      (hTm_comp _ htf i r).mul (by fun_prop : Measurable fun x : Data n d => x μ r k)).sub
      (Finset.measurable_sum Finset.univ fun r _ =>
        (hSm_comp _ hf i r).mul (by fun_prop : Measurable fun x : Data n d => x μ r k))
  have hrF_m : Measurable (fun x : Data n d => riskF P u Qs x Q) := by
    unfold riskF
    exact Measurable.const_mul ((Finset.measurable_sum Finset.univ fun μ _ =>
      (measurable_sample_gLoss P u Qs Q).comp (measurable_pi_apply μ)).add measurable_const) _
  exact (hr_m.sub hrF_m).abs

private lemma ae_eventually_notMem_of_eventually_le {Ω : Type*} [MeasurableSpace Ω] (PP : Measure Ω)
    [IsProbabilityMeasure PP] {E : ℕ → Set Ω} {g : ℕ → ℝ} (hg : Summable g)
    (hle : ∀ᶠ j in atTop, (PP (E j)).toReal ≤ g j) :
    ∀ᵐ ω ∂PP, ∀ᶠ j in atTop, ω ∉ E j := by
  refine MeasureTheory.ae_eventually_notMem ?_
  have hsumm_r : Summable (fun j => (PP (E j)).toReal) := by
    rw [Filter.eventually_atTop] at hle
    obtain ⟨N, hN⟩ := hle
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun i => hN (i + N) (Nat.le_add_left N i)) ((summable_nat_add_iff N).2 hg)
  have htsum : ∑' j, PP (E j) = ENNReal.ofReal (∑' j, (PP (E j)).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsumm_r]
    exact tsum_congr fun j => (ENNReal.ofReal_toReal (measure_ne_top PP _)).symm
  rw [htsum]; exact ENNReal.ofReal_ne_top

private lemma two_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    2 * rexp (-(x * c)) ≤ 4 / c ^ 2 * (x ^ 2)⁻¹ := by
  set u : ℝ := x * c
  have hu : 0 < u := mul_pos hx hc
  have hexp_ge : u ^ 2 / 2 ≤ rexp u := by
    have h := Real.sum_le_exp_of_nonneg hu.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, div_one, pow_one, zero_add] at h
    nlinarith
  have hexp_le : rexp (-u) ≤ 2 / u ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu 2)]
    linarith
  calc 2 * rexp (-u) ≤ 2 * (2 / u ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 4 / c ^ 2 * (x ^ 2)⁻¹ := by
        simp only [u]; rw [mul_pow]; field_simp [hc.ne', hx.ne']; ring

/-- **`prop:explicit`** (explicit upper bound). For every `(a,b)`, `limsup_d min_Q 𝓛_n(Q) ≤ U(a,b)` almost surely
(assuming `∑_j n_j^{-2} < ∞`, as holds for `d_j = j` and `n/d → α > 0`). -/
theorem prop_explicit (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (hsumm : Summable (fun j => ((n j : ℝ) ^ 2)⁻¹))
    {Ω : Type*} [MeasurableSpace Ω] (PP : Measure Ω) [IsProbabilityMeasure PP] (X : ∀ j, Ω → Data (n j) (d j))
    (hX : ∀ j, Measurable (X j) ∧ PP.map (X j) = dataLaw P.σ (n j) (d j)) (a b : ℝ) :
    ∀ᵐ ω ∂PP, ∀ ε > 0, ∀ᶠ j in atTop, minRisk P (u j) (Qs j) (X j ω) Set.univ ≤ Uexpl P α a b + ε := by
  -- Reduce `∀ ε > 0` to `ε = (k + 1)⁻¹` for `k : ℕ`
  suffices hnat : ∀ k : ℕ, ∀ᵐ ω ∂PP, ∀ᶠ j in atTop,
      minRisk P (u j) (Qs j) (X j ω) Set.univ ≤ Uexpl P α a b + ((k : ℝ) + 1)⁻¹ by
    filter_upwards [ae_all_iff.2 hnat] with ω hω ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω k] with j hj
    exact hj.trans (by linarith [one_div ((k : ℝ) + 1)])
  intro k
  set ε : ℝ := ((k : ℝ) + 1)⁻¹
  have hε : 0 < ε := by positivity
  -- Choose test weight `Q j = a • Qs j + (b * √(d j)) • u j`
  let Qtest : ∀ j, Fin (d j) → ℝ := fun j => a • Qs j + (b * √(d j)) • u j
  -- Asymptotics of `r j = √(|Q*|^2 / d j) → 1`
  let r : ℕ → ℝ := fun j => √(Qs j ⬝ᵥ Qs j / d j)
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hS.teacher
    rw [Real.sqrt_one] at h
    exact h
  have hQs_pos : ∀ᶠ j in atTop, 0 < Qs j ⬝ᵥ Qs j := by
    filter_upwards [hS.teacher.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with j hj
    have hd' : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.sizes.pos j).2
    exact (div_pos_iff_of_pos_right hd').1 hj
  -- Expected field loss converges by dominated convergence
  let Eseq : ℕ → ℝ := fun j =>
    ∫ z, gLoss P (fun l => P.σ * (a * r j * z (0, l) + b * z (1, l)) + piS l * b)
      (fun l => P.σ * r j * z (0, l)) ∂zLaw
  have hE_tend : Tendsto Eseq atTop (𝓝 (∫ z, gLoss P (hExpl P a b z) (hstar P z) ∂zLaw)) :=
    tendsto_Eseq P a b hr_tend
  -- Penalty term converges
  let pen : ℕ → ℝ := fun j => (n j : ℝ)⁻¹ * (P.lam / 2 * (Qtest j ⬝ᵥ Qtest j))
  have hpen_tend : Tendsto pen atTop (𝓝 (P.lam / (2 * α) * (a ^ 2 + b ^ 2))) := by
    have hdot : ∀ j, Qtest j ⬝ᵥ Qtest j = a ^ 2 * (Qs j ⬝ᵥ Qs j) + b ^ 2 * d j := by
      intro j
      have h1 : Qtest j ⬝ᵥ Qtest j =
          a * (a * (Qs j ⬝ᵥ Qs j)) + a * ((b * √(d j)) * (Qs j ⬝ᵥ u j)) +
          ((b * √(d j)) * (a * (u j ⬝ᵥ Qs j)) + (b * √(d j)) * ((b * √(d j)) * (u j ⬝ᵥ u j))) := by
        simp only [Qtest, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [h1, dotProduct_comm (Qs j) (u j), hS.orth j, hS.unit j]
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
      have hsq : √(d j : ℝ) * √(d j : ℝ) = d j := Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc a * (a * (Qs j ⬝ᵥ Qs j)) + b * √(d j) * (b * √(d j))
          = a ^ 2 * (Qs j ⬝ᵥ Qs j) + b ^ 2 * (√(d j) * √(d j)) := by ring
        _ = a ^ 2 * (Qs j ⬝ᵥ Qs j) + b ^ 2 * d j := by rw [hsq]
    have hinv_ratio : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
      have := hS.sizes.ratio.inv₀ hS.hα.ne'
      refine this.congr fun j => ?_
      simp [inv_div]
    have hprod : Tendsto (fun j => (P.lam / 2) * ((d j : ℝ) / n j) *
        (a ^ 2 * (Qs j ⬝ᵥ Qs j / d j) + b ^ 2)) atTop
        (𝓝 ((P.lam / 2) * α⁻¹ * (a ^ 2 * 1 + b ^ 2))) :=
      ((hinv_ratio.const_mul (P.lam / 2)).mul ((hS.teacher.const_mul (a ^ 2)).add tendsto_const_nhds))
    have hlim_eq : (P.lam / 2) * α⁻¹ * (a ^ 2 * 1 + b ^ 2) = P.lam / (2 * α) * (a ^ 2 + b ^ 2) := by
      field_simp [hS.hα.ne']
    rw [hlim_eq] at hprod
    refine hprod.congr' (Eventually.of_forall fun j => ?_)
    have hd' : (d j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hS.sizes.pos j).2).ne'
    have hn' : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hS.sizes.pos j).1).ne'
    simp only [pen, hdot j]
    field_simp [hd', hn']
  -- Combine `lem_gram` and Hoeffding via Borel–Cantelli
  obtain ⟨C, hC_pos, hgram⟩ := lem_gram (u := u) (Qs := Qs) P hS.sizes
  have hlog_tend : Tendsto (fun j => C * √(Real.log (n j) / d j)) atTop (𝓝 0) := by
    have hratio_bd : ∀ᶠ j in atTop, (n j : ℝ) / d j ≤ |α| + 1 :=
      (hS.sizes.ratio.eventually (Iio_mem_nhds (lt_add_of_le_of_pos (le_abs_self α) one_pos))).mono
        fun _ h => h.le
    have hlog0 : Tendsto (fun j => Real.log (n j) / d j) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun j => Real.log ((|α| + 1) * d j) / d j)
        (Eventually.of_forall fun j => div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (hS.sizes.pos j).1))
          (Nat.cast_nonneg _)) ?_ ?_
      · filter_upwards [hratio_bd] with j hj
        have hd' : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.sizes.pos j).2
        have hn' : (0 : ℝ) < n j := Nat.cast_pos.2 (hS.sizes.pos j).1
        exact div_le_div_of_nonneg_right (Real.log_le_log hn' ((div_le_iff₀ hd').1 hj)) hd'.le
      · have h1 : Tendsto (fun x : ℝ => Real.log ((|α| + 1) * x) / x) atTop (𝓝 0) := by
          have hconst : Tendsto (fun x : ℝ => Real.log (|α| + 1) / x) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          refine ((by simpa using hconst.add hlogx :
              Tendsto (fun x : ℝ => Real.log (|α| + 1) / x + Real.log x / x) atTop (𝓝 0))).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.log_mul (by positivity) hx.ne', add_div]
        exact h1.comp (tendsto_natCast_atTop_atTop.comp hS.sizes.tend)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hlog0).const_mul C
  -- Define bad events on `Ω`
  let Bgram : ℕ → Set Ω := fun j =>
    {ω | C * √(Real.log (n j) / d j) < |risk P (u j) (Qs j) (X j ω) (Qtest j) -
      riskF P (u j) (Qs j) (X j ω) (Qtest j)|}
  let Bhoeff : ℕ → Set Ω := fun j =>
    {ω | ε / 3 < |(n j : ℝ)⁻¹ * (∑ μ : Fin (n j),
        gLoss P (fields (u j) (Qtest j) (X j ω μ)) (tfields (Qs j) (X j ω μ))) - Eseq j|}
  have hBgram_ae : ∀ᵐ ω ∂PP, ∀ᶠ j in atTop, ω ∉ Bgram j := by
    refine ae_eventually_notMem_of_eventually_le PP hsumm ?_
    filter_upwards [hgram] with j hj
    set Sgood : Set (Data (n j) (d j)) := {x | ∀ Q,
      |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ C * √(Real.log (n j) / d j)}
    set Sbad : Set (Data (n j) (d j)) := {x |
      C * √(Real.log (n j) / d j) < |risk P (u j) (Qs j) x (Qtest j) - riskF P (u j) (Qs j) x (Qtest j)|}
    have hSbad_meas : MeasurableSet Sbad :=
      measurableSet_lt measurable_const (measurable_risk_sub_riskF P (u j) (Qs j) (Qtest j))
    have hpre : Bgram j = X j ⁻¹' Sbad := rfl
    rw [hpre, ← Measure.map_apply (hX j).1 hSbad_meas, (hX j).2]
    have hsub : Sgood ⊆ Sbadᶜ := fun x hx hbad => not_le_of_gt hbad (hx (Qtest j))
    have h1 : (dataLaw P.σ (n j) (d j)).real Sgood ≤ (dataLaw P.σ (n j) (d j)).real Sbadᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    rw [probReal_compl_eq_one_sub hSbad_meas] at h1
    change (dataLaw P.σ (n j) (d j)).real Sbad ≤ ((n j : ℝ) ^ 2)⁻¹
    linarith
  have hBhoeff_ae : ∀ᵐ ω ∂PP, ∀ᶠ j in atTop, ω ∉ Bhoeff j := by
    set B : ℝ := 2 * P.σ ^ 2
    have hB_pos : 0 < B := by have := sq_pos_of_pos P.hσ; positivity
    set c : ℝ := (ε / 3) ^ 2 / (2 * B ^ 2)
    have hc_pos : 0 < c := by positivity
    refine ae_eventually_notMem_of_eventually_le PP (hsumm.mul_left (4 / c ^ 2)) ?_
    filter_upwards [hQs_pos] with j hQs_j
    set μ₀ : Measure (Matrix (Fin 2) (Fin (d j)) ℝ) :=
      Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin (d j) => gaussianReal 0 (Real.toNNReal (P.σ ^ 2))
    have : IsProbabilityMeasure μ₀ := by
      change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 =>
        Measure.pi fun _ : Fin (d j) => gaussianReal 0 (Real.toNNReal (P.σ ^ 2)))
      infer_instance
    set φ : Matrix (Fin 2) (Fin (d j)) ℝ → ℝ :=
      fun y => gLoss P (fields (u j) (Qtest j) y) (tfields (Qs j) y)
    have hφ_meas : Measurable φ := measurable_sample_gLoss P (u j) (Qs j) (Qtest j)
    have hφ_bd : ∀ y, 0 ≤ φ y ∧ φ y ≤ B := fun y => ⟨gLoss_nonneg P _ _, gLoss_le P _ _⟩
    set e₁ : Fin (d j) → ℝ := (√(Qs j ⬝ᵥ Qs j))⁻¹ • Qs j
    set e₂ : Fin (d j) → ℝ := u j
    have he1 : e₁ ⬝ᵥ e₁ = 1 := by
      simp only [e₁, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsq : (√(Qs j ⬝ᵥ Qs j)) ^ 2 = Qs j ⬝ᵥ Qs j := Real.sq_sqrt hQs_j.le
      have hne : √(Qs j ⬝ᵥ Qs j) ≠ 0 := (Real.sqrt_pos.2 hQs_j).ne'
      field_simp [hne]; linarith
    have he2 : e₂ ⬝ᵥ e₂ = 1 := hS.unit j
    have he12 : e₁ ⬝ᵥ e₂ = 0 := by
      simp only [e₁, e₂, smul_dotProduct, smul_eq_mul, dotProduct_comm (Qs j) (u j),
        hS.orth j, mul_zero]
    have hmp : MeasurePreserving
        (fun y : Matrix (Fin 2) (Fin (d j)) ℝ => fun p : Fin 2 × Fin 2 =>
          (if p.1 = 0 then y p.2 ⬝ᵥ e₁ else y p.2 ⬝ᵥ e₂) / P.σ) μ₀ zLaw :=
      measurePreserving_projZ P.hσ he1 he2 he12
    have hmean : ∫ y, φ y ∂μ₀ = Eseq j := by
      set proj : Matrix (Fin 2) (Fin (d j)) ℝ → (Fin 2 × Fin 2 → ℝ) :=
        fun y p => (if p.1 = 0 then y p.2 ⬝ᵥ e₁ else y p.2 ⬝ᵥ e₂) / P.σ
      have hφ_eq : ∀ y, φ y = gLoss P
          (fun l => P.σ * (a * r j * proj y (0, l) + b * proj y (1, l)) + piS l * b)
          (fun l => P.σ * r j * proj y (0, l)) := by
        intro y
        simp only [φ]
        have hd' : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.sizes.pos j).2
        have hQs_sqrt : √(Qs j ⬝ᵥ Qs j) ≠ 0 := (Real.sqrt_pos.2 hQs_j).ne'
        have hr_eq : r j = √(Qs j ⬝ᵥ Qs j) / √(d j) := Real.sqrt_div hQs_j.le (d j)
        have htf : tfields (Qs j) y = fun l => P.σ * r j * proj y (0, l) := by
          ext l
          simp only [tfields, proj, ite_true, e₁, dotProduct_smul, smul_eq_mul, hr_eq]
          field_simp [P.hσ.ne', hQs_sqrt]
        have hmOv : mOv (u j) (Qtest j) = b := by
          simp only [mOv, Qtest, dotProduct_add, dotProduct_smul, smul_eq_mul,
            hS.orth j, hS.unit j, mul_zero, zero_add, mul_one]
          field_simp [(Real.sqrt_pos.2 hd').ne']
        have hf : fields (u j) (Qtest j) y =
            fun l => P.σ * (a * r j * proj y (0, l) + b * proj y (1, l)) + piS l * b := by
          ext l
          have hp0 : proj y (0, l) = (y l ⬝ᵥ e₁) / P.σ := by simp [proj]
          have hp1 : proj y (1, l) = (y l ⬝ᵥ e₂) / P.σ := by simp [proj]
          rw [hp0, hp1]
          simp only [fields, hmOv, Qtest, e₁, e₂, dotProduct_add, dotProduct_smul, smul_eq_mul, hr_eq]
          field_simp [P.hσ.ne', hQs_sqrt, (Real.sqrt_pos.2 hd').ne']
        rw [hf, htf]
      set g_z : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => gLoss P
        (fun l => P.σ * (a * r j * z (0, l) + b * z (1, l)) + piS l * b)
        (fun l => P.σ * r j * z (0, l))
      have hg_z_meas : AEStronglyMeasurable g_z (Measure.map proj μ₀) :=
        (measurable_gLoss_comp P
          (fun l => by fun_prop) (fun l => by fun_prop)).aestronglyMeasurable
      calc ∫ y, φ y ∂μ₀ = ∫ y, g_z (proj y) ∂μ₀ := integral_congr_ae (ae_of_all _ hφ_eq)
        _ = ∫ z, g_z z ∂Measure.map proj μ₀ := (MeasureTheory.integral_map hmp.measurable.aemeasurable hg_z_meas).symm
        _ = Eseq j := by rw [hmp.map_eq]
    set Sho : Set (Data (n j) (d j)) :=
      {x | ε / 3 < |(n j : ℝ)⁻¹ * (∑ μ : Fin (n j), φ (x μ)) - ∫ y, φ y ∂μ₀|}
    have hSho_meas : MeasurableSet Sho := by
      refine measurableSet_lt measurable_const ?_
      exact (((measurable_const.mul (Finset.measurable_sum Finset.univ fun μ _ =>
        hφ_meas.comp (measurable_pi_apply μ))).sub measurable_const).abs)
    have hpre : Bhoeff j = X j ⁻¹' Sho := by
      ext ω; simp only [Bhoeff, Sho, Set.mem_preimage, Set.mem_ofPred_eq, hmean, φ]
    rw [hpre, ← Measure.map_apply (hX j).1 hSho_meas, (hX j).2]
    have hho := hoeffding_pi μ₀ (n j) hφ_meas hB_pos hφ_bd (by positivity : 0 < ε / 3)
    have hdata_eq : dataLaw P.σ (n j) (d j) = Measure.pi fun _ : Fin (n j) => μ₀ := rfl
    rw [hdata_eq]
    refine hho.trans ?_
    have hn' : (0 : ℝ) < n j := Nat.cast_pos.2 (hS.sizes.pos j).1
    have hrew : -(n j : ℝ) * (ε / 3) ^ 2 / (2 * B ^ 2) = -((n j : ℝ) * c) := by simp only [c]; ring
    rw [hrew]
    exact two_exp_neg_le hc_pos hn'
  -- Deterministic eventual bounds
  have hdet1 : ∀ᶠ j in atTop, Eseq j + pen j ≤ Uexpl P α a b + ε / 3 := by
    have htend : Tendsto (fun j => Eseq j + pen j) atTop (𝓝 (Uexpl P α a b)) := hE_tend.add hpen_tend
    exact (htend.eventually (Iic_mem_nhds (by linarith : Uexpl P α a b < Uexpl P α a b + ε / 3)))
  have hdet2 : ∀ᶠ j in atTop, C * √(Real.log (n j) / d j) ≤ ε / 3 :=
    hlog_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  filter_upwards [hBgram_ae, hBhoeff_ae] with ω hω1 hω2
  filter_upwards [hω1, hω2, hdet1, hdet2] with j hj1 hj2 hd1 hd2
  simp only [Bgram, Bhoeff, Set.mem_ofPred_eq, not_lt] at hj1 hj2
  have hbdd : BddBelow (risk P (u j) (Qs j) (X j ω) '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, -, rfl⟩
    unfold risk fro2
    have hn0 : (0 : ℝ) ≤ (n j : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hd0 : (0 : ℝ) ≤ (2 * d j : ℝ)⁻¹ := inv_nonneg.2 (by positivity)
    refine mul_nonneg hn0 (add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg hd0
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by linarith [P.hlam]) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))
  have hmin_le : minRisk P (u j) (Qs j) (X j ω) Set.univ ≤ risk P (u j) (Qs j) (X j ω) (Qtest j) :=
    csInf_le hbdd ⟨Qtest j, Set.mem_univ _, rfl⟩
  have hrF_eq : riskF P (u j) (Qs j) (X j ω) (Qtest j) =
      (n j : ℝ)⁻¹ * (∑ μ : Fin (n j), gLoss P (fields (u j) (Qtest j) (X j ω μ))
        (tfields (Qs j) (X j ω μ))) + pen j := by
    unfold riskF; simp only [pen, mul_add]
  have h1 : risk P (u j) (Qs j) (X j ω) (Qtest j) ≤
      riskF P (u j) (Qs j) (X j ω) (Qtest j) + ε / 3 := by
    linarith [(abs_le.1 hj1).2]
  have h2 : riskF P (u j) (Qs j) (X j ω) (Qtest j) ≤ Eseq j + pen j + ε / 3 := by
    rw [hrF_eq]; linarith [(abs_le.1 hj2).2]
  linarith

/-- The Marchenko–Pastur law with ratio `γ` and unit mean. -/
def mpRatio (γ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (if (1 - √γ) ^ 2 < x ∧ x < (1 + √γ) ^ 2 then
    √(((1 + √γ) ^ 2 - x) * (x - (1 - √γ) ^ 2)) / (2 * π * γ * x) else 0)) +
  ENNReal.ofReal (max (1 - 1 / γ) 0) • Measure.dirac 0

/-- `m₁ = γ ∫ ν/(ν + c) dμ_γ`. -/
def mp1 (γ c : ℝ) : ℝ := γ * ∫ ν, ν / (ν + c) ∂mpRatio γ

/-- `m₂ = γ ∫ ν²/(ν + c)² dμ_γ`. -/
def mp2 (γ c : ℝ) : ℝ := γ * ∫ ν, ν ^ 2 / (ν + c) ^ 2 ∂mpRatio γ

/-- `k = γ ∫ ν/(ν + c)² dμ_γ`. -/
def mpk (γ c : ℝ) : ℝ := γ * ∫ ν, ν / (ν + c) ^ 2 ∂mpRatio γ

/-- `κ_s(c) = (m₂ − m₁²)/m₁²`. -/
def kapS (γ c : ℝ) : ℝ := (mp2 γ c - mp1 γ c ^ 2) / mp1 γ c ^ 2

/-- `κ_Q(c) = k/m₁²`. -/
def kapQ (γ c : ℝ) : ℝ := mpk γ c / mp1 γ c ^ 2

/-- The law of `(z, Z)`, `Z ∼ N(0, I₂)` independent of `z`. -/
abbrev zZLaw : Measure ((Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)) := zLaw.prod (gaussV (E := Fin 2) 1)

/-- `b_l(z) = σ(θ'z_{1l} + mz_{2l}) + π_l m`. -/
def bvec (P : Params) (th m : ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ := hExpl P th m z

/-- `D² = ½ E|δ(z)|²`. -/
def D2 (δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ := (1 / 2) * ∫ z, ∑ l, δ z l ^ 2 ∂zLaw

/-- `U_lin(θ',m,c,δ) = E g(b(z) + δ(z) + sZ, h*) + (λ/(2α))(θ'² + m² + Q_w/σ²)`, `s² = κ_s(c)D²`,
`Q_w = κ_Q(c)D²`, `γ = 1/(2α)`. -/
def Ulin (P : Params) (α th m c : ℝ) (δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  let γ := 1 / (2 * α)
  let s := √(kapS γ c * D2 δ)
  let Qw := kapQ γ c * D2 δ
  ∫ zZ, gLoss P (fun l => bvec P th m zZ.1 l + δ zZ.1 l + s * zZ.2 l) (hstar P zZ.1) ∂zZLaw +
    P.lam / (2 * α) * (th ^ 2 + m ^ 2 + Qw / P.σ ^ 2)

/-- The admissible displacements: measurable with `E|δ(z)|² < ∞`. -/
def AdmDelta (δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  Measurable δ ∧ Integrable (fun z => ∑ l, δ z l ^ 2) zLaw

/-- `Ū(α) = inf U_lin` over `(θ', m, c > 0, δ)`. -/
def Ubar (P : Params) (α : ℝ) : ℝ :=
  sInf {v | ∃ th m c : ℝ, ∃ δ, 0 < c ∧ AdmDelta δ ∧ v = Ulin P α th m c δ}

/-- The near-minimisers avoid `C`: every `Q` with `𝓛_n(Q) ≤ min 𝓛_n + η` has overlaps outside `C`. -/
def AvoidC (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (C : Set (ℝ × ℝ)) (η : ℝ) : Set (Data n d) :=
  {x | ∀ Q, risk P u Qs x Q ≤ minRisk P u Qs x Set.univ + η → (thOv Qs Q, mOv u Q) ∉ C}

end GaussianComparison.Attention
