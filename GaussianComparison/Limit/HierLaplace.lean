import GaussianComparison.Limit.HierCoupDet

/-!
# Laplace upper bound for the radial variables of a Gaussian vector

For `y` standard Gaussian in `ℝⁿ`, `E exp(−nΨ(y₀/√n, |y⊥|/√n)) ≤ e^{−n(I−ε)}` for large `n`, where `I` is a lower bound
of `Ψ + R₀` and `R₀(ζ, x) = ζ²/2 + (x² − 1)/2 − log x`. The proof covers a compact set by Chernoff neighbourhoods.
It is applied to the `h` part of the coupled code (`y_cell`).

**Status**: proved, no `sorry`.
-/

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

variable {n : ℕ}

/-- The radial statistics `(y₀/√n, |y⊥|/√n)`. -/
def stR (hn : 0 < n) (y : Fin n → ℝ) : ℝ × ℝ := (y ⟨0, hn⟩ / √n, √(pn2 hn y) / √n)

lemma measurable_stR (hn : 0 < n) : Measurable (stR hn) := by unfold stR pn2; fun_prop

/-- The rate of `stR`. -/
def Rrad (ζ x : ℝ) : ℝ := ζ ^ 2 / 2 + (x ^ 2 - 1) / 2 - log x

lemma mgf_rad (hn : 0 < n) (s : ℝ) {t : ℝ} (ht : 0 < 1 + 2 * t) :
    Integrable (fun y : Fin n → ℝ => exp (√n * s * y ⟨0, hn⟩ - t * pn2 hn y)) (gaussPi n) ∧
      ∫ y, exp (√n * s * y ⟨0, hn⟩ - t * pn2 hn y) ∂gaussPi n =
        exp (n * s ^ 2 / 2 - ((n : ℝ) - 1) / 2 * log (1 + 2 * t)) := by
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  set g : Fin n → ℝ → ℝ := fun k y => if k = i0 then exp ((√n * s) * y) else exp (-t * y ^ 2 + 0 * y) with hg
  have hprod : ∀ y : Fin n → ℝ, exp (√n * s * y i0 - t * pn2 hn y) = ∏ k, g k (y k) := by
    intro y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have e1 : g i0 (y i0) = exp ((√n * s) * y i0) := by simp only [hg, if_true]
    have e2 : ∏ k ∈ Finset.univ.erase i0, g k (y k) = exp (-t * pn2 hn y) := by
      rw [pn2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← hi0, add_sub_cancel_left, Finset.mul_sum,
        Real.exp_sum]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [hg, if_neg (Finset.ne_of_mem_erase hk)]; congr 1; ring
    rw [e1, e2, ← exp_add]; congr 1; ring
  have hgi : ∀ k, Integrable (g k) (gaussianReal 0 1) := fun k => by
    simp only [hg]; split_ifs
    · exact integrable_exp_mul_gaussianReal _
    · exact (integral_exp_quad_lin ht).1
  have hfe : (fun y : Fin n → ℝ => exp (√n * s * y i0 - t * pn2 hn y)) = fun y => ∏ k, g k (y k) := funext hprod
  rw [hfe]
  refine ⟨Integrable.fintype_prod hgi, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := g), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have e1 : ∫ y, g i0 y ∂gaussianReal 0 1 = exp (n * s ^ 2 / 2) := by
    simp only [hg, if_true]
    rw [integral_exp_gauss, mul_pow, hsn2]
  have e2 : ∀ k ∈ Finset.univ.erase i0, ∫ y, g k y ∂gaussianReal 0 1 = exp (-(1 / 2) * log (1 + 2 * t)) := fun k hk => by
    simp only [hg, if_neg (Finset.ne_of_mem_erase hk)]
    rw [(integral_exp_quad_lin ht).2]; congr 1; ring
  rw [e1, Finset.prod_congr rfl e2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← exp_add, Nat.cast_sub hn]
  congr 1; push_cast; ring

/-- The Chernoff neighbourhood of `(ζ, x)`. -/
def Uch (ζ x δ : ℝ) : Set (ℝ × ℝ) := {q | -δ < ζ * (q.1 - ζ) - ((x ^ 2)⁻¹ - 1) / 2 * (q.2 ^ 2 - x ^ 2)}

lemma isOpen_Uch (ζ x δ : ℝ) : IsOpen (Uch ζ x δ) := isOpen_lt continuous_const (by fun_prop)

lemma prob_Uch (hn : 0 < n) {ζ x δ : ℝ} (hx : 0 < x) :
    (gaussPi n).real {y | stR hn y ∈ Uch ζ x δ} ≤ x⁻¹ * exp (-(n * (Rrad ζ x - δ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  set t := ((x ^ 2)⁻¹ - 1) / 2 with ht
  have h1t : 1 + 2 * t = (x ^ 2)⁻¹ := by rw [ht]; ring
  have ht0 : 0 < 1 + 2 * t := by rw [h1t]; positivity
  obtain ⟨hi, hv⟩ := mgf_rad hn ζ ht0
  set A := exp (n * (-ζ ^ 2 + t * x ^ 2 + δ)) with hA
  have hm : MeasurableSet {y | stR hn y ∈ Uch ζ x δ} := measurable_stR hn (isOpen_Uch _ _ _).measurableSet
  have h1 : ∫ y, {y | stR hn y ∈ Uch ζ x δ}.indicator (fun _ => (1 : ℝ)) y ∂gaussPi n ≤
      ∫ y, A * exp (√n * ζ * y ⟨0, hn⟩ - t * pn2 hn y) ∂gaussPi n := by
    refine integral_mono ((integrable_const _).indicator hm) (hi.const_mul A) fun y => ?_
    by_cases hy : y ∈ {y | stR hn y ∈ Uch ζ x δ}
    · rw [Set.indicator_of_mem hy]
      show 1 ≤ A * exp _
      rw [hA, ← exp_add]
      refine Real.one_le_exp ?_
      have h2 : -δ < ζ * (y ⟨0, hn⟩ / √n - ζ) - t * ((√(pn2 hn y) / √n) ^ 2 - x ^ 2) := hy
      have e1 : √(n : ℝ) * ζ * y ⟨0, hn⟩ = n * (ζ * (y ⟨0, hn⟩ / √n)) := by
        have : y ⟨0, hn⟩ = √n * (y ⟨0, hn⟩ / √n) := by field_simp
        calc √(n : ℝ) * ζ * y ⟨0, hn⟩ = √n * ζ * (√n * (y ⟨0, hn⟩ / √n)) := by rw [← this]
          _ = √(n : ℝ) ^ 2 * (ζ * (y ⟨0, hn⟩ / √n)) := by ring
          _ = _ := by rw [hsn2]
      have e2 : pn2 hn y = n * (√(pn2 hn y) / √n) ^ 2 := by
        rw [div_pow, sq_sqrt (pn2_nonneg hn y), hsn2]; field_simp
      rw [e1]
      have h3 := mul_le_mul_of_nonneg_left h2.le hn0.le
      have e3 : t * pn2 hn y = n * (t * (√(pn2 hn y) / √n) ^ 2) := by
        calc t * pn2 hn y = t * (n * (√(pn2 hn y) / √n) ^ 2) := by rw [← e2]
          _ = _ := by ring
      rw [e3]; linarith
    · rw [Set.indicator_of_notMem hy]; positivity
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, integral_const_mul, hv, h1t, Real.log_inv, Real.log_pow, hA,
    ← exp_add] at h1
  refine h1.trans (le_of_eq ?_)
  have e4 : x⁻¹ = exp (-log x) := by rw [exp_neg, exp_log hx]
  rw [e4, ← exp_add]
  congr 1
  have e5 : t * x ^ 2 = (1 - x ^ 2) / 2 := by rw [ht]; field_simp
  rw [e5, Rrad]; push_cast; ring

/-- Neighbourhoods with small probability at `x = 0`. -/
lemma prob_zero (T : ℝ) : ∃ ρ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n),
    (gaussPi n).real {y | stR hn y ∈ {q : ℝ × ℝ | |q.2| < ρ}} ≤ C * exp (-(n * T)) := by
  set ρ := exp (-(|T| + 2)) with hρ
  have hρ0 : 0 < ρ := exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by have := abs_nonneg T; linarith)
  refine ⟨ρ, hρ0, ρ⁻¹, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := prob_Uch hn (ζ := 0) (x := ρ) (δ := 1) hρ0
  refine (measureReal_mono fun y hy => ?_).trans (h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)))
  · show -1 < 0 * _ - ((ρ ^ 2)⁻¹ - 1) / 2 * ((stR hn y).2 ^ 2 - ρ ^ 2)
    have h2 : (stR hn y).2 ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hy) 2
    have h3 : 0 ≤ (ρ ^ 2)⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hρ0.le hρ1))
    nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]
  · have h2 : T ≤ Rrad 0 ρ - 1 := by
      rw [Rrad, hρ, Real.log_exp]
      nlinarith [le_abs_self T, sq_nonneg (exp (-(|T| + 2)))]
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith

/-- **Laplace upper bound.** -/
lemma radial_laplace {Ψ : ℝ × ℝ → ℝ} (hΨ : Continuous Ψ) {g C I : ℝ} (hg : 0 < g)
    (hgr : ∀ ζ x : ℝ, 0 ≤ x → g * (|ζ| + x) - C ≤ Ψ (ζ, x)) (hI : ∀ ζ x : ℝ, 0 < x → I ≤ Ψ (ζ, x) + Rrad ζ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, Integrable (fun y => exp (-(n * Ψ (stR hn y)))) (gaussPi n) ∧
      ∫ y, exp (-(n * Ψ (stR hn y))) ∂gaussPi n ≤ exp (-(n * (I - ε))) := by
  have hst2 : ∀ (n : ℕ) (hn : 0 < n) y, 0 ≤ (stR hn y).2 := fun n hn y => div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hlow : ∀ (n : ℕ) (hn : 0 < n) y, -C ≤ Ψ (stR hn y) := fun n hn y => by
    have h1 := hgr (stR hn y).1 (stR hn y).2 (hst2 n hn y)
    have : 0 ≤ g * (|(stR hn y).1| + (stR hn y).2) := mul_nonneg hg.le (add_nonneg (abs_nonneg _) (hst2 n hn y))
    change _ ≤ Ψ (stR hn y) at h1
    linarith
  have hmeas : ∀ (n : ℕ) (hn : 0 < n), Measurable fun y => exp (-(n * Ψ (stR hn y))) := fun n hn =>
    (((hΨ.measurable.comp (measurable_stR hn)).const_mul _).neg).exp
  have hint : ∀ (n : ℕ) (hn : 0 < n), Integrable (fun y => exp (-(n * Ψ (stR hn y)))) (gaussPi n) := fun n hn =>
    Integrable.of_bound (hmeas n hn).aestronglyMeasurable (exp (n * C)) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hlow n hn y) (Nat.cast_nonneg n)
      linarith)
  set Pr : Set (ℝ × ℝ) → Prop := fun S => ∃ S', S ⊆ S' ∧ MeasurableSet S' ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (hn : 0 < n),
    ∫ y, (stR hn ⁻¹' S').indicator (fun y => exp (-(n * Ψ (stR hn y)))) y ∂gaussPi n ≤ D * exp (-(n * (I - ε / 2))) with hPr
  -- a local bound
  have hloc : ∀ (U : Set (ℝ × ℝ)), MeasurableSet U → ∀ (m T D : ℝ), (∀ q ∈ U, m ≤ Ψ q) → 0 ≤ D →
      (∀ (n : ℕ) (hn : 0 < n), (gaussPi n).real {y | stR hn y ∈ U} ≤ D * exp (-(n * T))) → I - ε / 2 ≤ m + T → Pr U := by
    intro U hU m T D hm hD hP hT
    refine ⟨U, subset_rfl, hU, D, hD, fun n hn => ?_⟩
    have hUm : MeasurableSet (stR hn ⁻¹' U) := measurable_stR hn hU
    have h1 : ∫ y, (stR hn ⁻¹' U).indicator (fun y => exp (-(n * Ψ (stR hn y)))) y ∂gaussPi n ≤
        ∫ y, (stR hn ⁻¹' U).indicator (fun _ => exp (-(n * m))) y ∂gaussPi n := by
      refine integral_mono ((hint n hn).indicator hUm) ((integrable_const _).indicator hUm) fun y => ?_
      by_cases hy : y ∈ stR hn ⁻¹' U
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hm _ hy) (Nat.cast_nonneg n)))
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    rw [integral_indicator_const _ hUm, smul_eq_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (hP n hn) (exp_pos _).le).trans ?_)
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hD
    have := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n)
    linarith
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ I ≤ g * L - C := by
    refine ⟨(|I| + |C|) / g + 1, by positivity, ?_⟩
    have : g * ((|I| + |C|) / g + 1) = |I| + |C| + g := by field_simp
    rw [this]; linarith [le_abs_self I, le_abs_self C]
  have hK : Pr (Set.Icc (-L) L ×ˢ Set.Icc 0 L) := by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on (p := Pr) ?_ ?_ ?_ ?_
    · exact ⟨∅, subset_rfl, MeasurableSet.empty, 0, le_rfl, fun n hn => by simp⟩
    · rintro S S2 h ⟨S', h1, h2⟩; exact ⟨S', h.trans h1, h2⟩
    · rintro S S2 ⟨S', a1, a2, D, a3, a4⟩ ⟨S2', b1, b2, D2, b3, b4⟩
      refine ⟨S' ∪ S2', Set.union_subset_union a1 b1, a2.union b2, D + D2, by positivity, fun n hn => ?_⟩
      have m1 : MeasurableSet (stR hn ⁻¹' S') := measurable_stR hn a2
      have m2 : MeasurableSet (stR hn ⁻¹' S2') := measurable_stR hn b2
      have h1 : ∫ y, (stR hn ⁻¹' (S' ∪ S2')).indicator (fun y => exp (-(n * Ψ (stR hn y)))) y ∂gaussPi n ≤
          ∫ y, ((stR hn ⁻¹' S').indicator (fun y => exp (-(n * Ψ (stR hn y)))) y +
            (stR hn ⁻¹' S2').indicator (fun y => exp (-(n * Ψ (stR hn y)))) y) ∂gaussPi n := by
        refine integral_mono ((hint n hn).indicator (m1.union m2)) (((hint n hn).indicator m1).add ((hint n hn).indicator m2))
          fun y => ?_
        have he := (exp_pos (-(n * Ψ (stR hn y)))).le
        simp only [Set.preimage_union, Set.indicator, Set.mem_union]
        by_cases k1 : y ∈ stR hn ⁻¹' S' <;> by_cases k2 : y ∈ stR hn ⁻¹' S2' <;> simp [k1, k2, he]
      rw [integral_add ((hint n hn).indicator m1) ((hint n hn).indicator m2)] at h1
      have := a4 n hn; have := b4 n hn
      linarith
    · rintro ⟨ζ, x⟩ ⟨_, hx⟩
      have hN : ∀ᶠ q in 𝓝 (ζ, x), Ψ (ζ, x) - ε / 4 < Ψ q := (hΨ.tendsto (ζ, x)).eventually_const_lt (by linarith)
      rcases (show 0 ≤ x from hx.1).eq_or_lt with h0 | h0
      · obtain ⟨ρ, hρ, D, hD, hP⟩ := prob_zero (I - Ψ (ζ, x))
        have hN2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (ζ, x), |q.2| < ρ := by
          have : Continuous fun q : ℝ × ℝ => |q.2| := by fun_prop
          exact (this.tendsto (ζ, x)).eventually_lt_const (by simp [← h0, hρ])
        obtain ⟨U, hU, hUo, hUm⟩ := eventually_nhds_iff.1 (hN.and hN2)
        refine ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hUm), hloc U hUo.measurableSet (Ψ (ζ, x) - ε / 4) (I - Ψ (ζ, x)) D
          (fun q hq => (hU q hq).1.le) hD (fun n hn => (measureReal_mono (μ := gaussPi n) (s₁ := {y | stR hn y ∈ U}) (fun y hy => (hU _ hy).2) (measure_ne_top _ _)).trans (hP n hn)) (by linarith)⟩
      · have hN2 : ∀ᶠ q in 𝓝 (ζ, x), q ∈ Uch ζ x (ε / 4) := (isOpen_Uch _ _ _).mem_nhds (by
          show -(ε / 4) < ζ * (ζ - ζ) - _ * (x ^ 2 - x ^ 2); rw [sub_self, sub_self]; linarith)
        obtain ⟨U, hU, hUo, hUm⟩ := eventually_nhds_iff.1 (hN.and hN2)
        refine ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hUm), hloc U hUo.measurableSet (Ψ (ζ, x) - ε / 4)
          (Rrad ζ x - ε / 4) x⁻¹ (fun q hq => (hU q hq).1.le) (by positivity)
          (fun n hn => (measureReal_mono (μ := gaussPi n) (s₁ := {y | stR hn y ∈ U}) (fun y hy => (hU _ hy).2) (measure_ne_top _ _)).trans (prob_Uch hn h0)) (by linarith [hI ζ x h0])⟩
  obtain ⟨S', hS, hSm, D, hD, hB⟩ := hK
  have hlim : ∀ᶠ n : ℕ in atTop, D + 1 ≤ exp (n * (ε / 2)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (ε / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    exact (Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop _
  filter_upwards [hlim] with n hn2 hn
  refine ⟨hint n hn, ?_⟩
  have hSm' : MeasurableSet (stR hn ⁻¹' S') := measurable_stR hn hSm
  have h1 : ∫ y, exp (-(n * Ψ (stR hn y))) ∂gaussPi n ≤
      ∫ y, ((stR hn ⁻¹' S').indicator (fun y => exp (-(n * Ψ (stR hn y)))) y + exp (-(n * I))) ∂gaussPi n := by
    refine integral_mono (hint n hn) (((hint n hn).indicator hSm').add (integrable_const _)) fun y => ?_
    by_cases hy : y ∈ stR hn ⁻¹' S'
    · simp only [Set.indicator_of_mem hy]; linarith [exp_pos (-(n * I))]
    · simp only [Set.indicator_of_notMem hy, zero_add]
      refine exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
      have h2 : stR hn y ∉ Set.Icc (-L) L ×ˢ Set.Icc 0 L := fun h => hy (hS h)
      have h3 : L ≤ |(stR hn y).1| + (stR hn y).2 := by
        by_contra hcon
        push Not at hcon
        have k1 := abs_nonneg (stR hn y).1
        have k2 := hst2 n hn y
        exact h2 ⟨⟨by linarith [neg_abs_le (stR hn y).1], by linarith [le_abs_self (stR hn y).1]⟩, ⟨k2, by linarith⟩⟩
      have h4 := hgr (stR hn y).1 (stR hn y).2 (hst2 n hn y)
      change _ ≤ Ψ (stR hn y) at h4
      have := mul_le_mul_of_nonneg_left h3 hg.le
      linarith
  rw [integral_add ((hint n hn).indicator hSm') (integrable_const _), integral_const, probReal_univ, one_smul] at h1
  have h2 := hB n hn
  have h3 : exp (-(n * I)) ≤ exp (-(n * (I - ε / 2))) := exp_le_exp.2 (by
    have : 0 ≤ (n : ℝ) * (ε / 2) := by positivity
    linarith)
  calc _ ≤ (D + 1) * exp (-(n * (I - ε / 2))) := by linarith
    _ ≤ exp (n * (ε / 2)) * exp (-(n * (I - ε / 2))) := mul_le_mul_of_nonneg_right hn2 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- The `h` integral of one cell of leaf and root cosines. -/
lemma y_cell {κ β B0 d e : ℝ} (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) (hd : d ≤ 2) (he : e ≤ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      Integrable (fun y => exp (-(n * (κ * phB β d e |√B0 + √(1 - B0) * (stR hn y).1| (√(1 - B0) * (stR hn y).2))))) (gaussPi n) ∧
      ∫ y, exp (-(n * (κ * phB β d e |√B0 + √(1 - B0) * (stR hn y).1| (√(1 - B0) * (stR hn y).2)))) ∂gaussPi n ≤
        exp (-(n * (Iy κ β B0 d e - ε))) := by
  have hσ0 : 0 < √(1 - B0) := sqrt_pos.2 (by linarith)
  have hσ2 : √(1 - B0) ^ 2 = 1 - B0 := sq_sqrt (by linarith)
  set σ := √(1 - B0) with hσ
  refine radial_laplace (Ψ := fun q => κ * phB β d e |√B0 + σ * q.1| (σ * q.2)) (g := κ * σ / 4)
    (C := κ * (√B0 / 4 + 10 * β)) (by unfold phB; fun_prop) (by positivity) (fun ζ x hx => ?_) (fun ζ x hx => ?_) hε
  · have h1 := phB_growth hβ hd he (abs_nonneg (√B0 + σ * ζ)) (mul_nonneg hσ0.le hx)
    have h2 : σ * |ζ| - √B0 ≤ |√B0 + σ * ζ| := by
      have h3 := abs_add_le (√B0 + σ * ζ) (-√B0)
      rw [show √B0 + σ * ζ + -√B0 = σ * ζ by ring, abs_mul, abs_of_pos hσ0, abs_neg, abs_of_nonneg (sqrt_nonneg _)] at h3
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hκ.le
    have h4 := mul_le_mul_of_nonneg_left h2 hκ.le
    simp only
    nlinarith
  · have h1 := Iy_le_abs (c := √B0 + σ * ζ) (β := β) (d := d) (e := e) hκ hB (mul_pos hσ0 hx)
    have h2 : Rin B0 (√B0 + σ * ζ) ((σ * x) ^ 2) = Rrad ζ x := by
      rw [Rin, Rrad, add_sub_cancel_left, mul_pow, mul_pow, hσ2]
      have h3 : (1 - B0) ≠ 0 := by linarith
      rw [mul_div_assoc, mul_div_cancel_left₀ _ h3, Real.log_pow]
      field_simp; push_cast; ring
    rw [h2] at h1; exact h1

end HierCode

end GaussianComparison.Limit
