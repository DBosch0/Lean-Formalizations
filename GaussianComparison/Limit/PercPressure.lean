import GaussianComparison.Limit.PercValue

/-! Only convergence in probability is required of the bounded pressure. -/
open Real Finset MeasureTheory Filter Topology
noncomputable section
namespace GaussianComparison.Limit.Perc

private lemma bounded_L1 {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Y : ∀ j, Ω j → ℝ} {v C : ℝ} (h : ConvProb μ Y v)
    (hb : ∀ᶠ j in atTop, ∀ x, |Y j x - v| ≤ C) : ConvL1 μ Y v := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (h (ε/2) (half_pos hε)).mul_const C
  rw [zero_mul] at ht
  filter_upwards [hb,ht.eventually (gt_mem_nhds (half_pos hε))] with j hj hh
  let A := {x | ε/2 < |Y j x - v|}
  let B := toMeasurable (μ j) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have he : (μ j).real B = (μ j).real A := by simp [Measure.real,B]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h1 : Integrable (fun _ => ε/2) (μ j) := integrable_const _
  have h2 := (integrable_const (μ := μ j) C).indicator hB
  refine lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (h1.add h2) (ae_of_all _ fun x => ?_)) ?_
  · change |Y j x - v| ≤ ε/2 + B.indicator (fun _ => C) x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; linarith [hj x]
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact le_of_not_gt fun hx' => hx (subset_toMeasurable (μ j) A hx')
  · rw [integral_add' h1 h2,integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hB,smul_eq_mul,he]
    exact (add_lt_add_right hh _).trans_eq (add_halves ε)

/-- Starting from the bounded log-potential theorem at fixed cap and
temperature, take dimension, inverse temperature, then cap to infinity. -/
theorem bounded_to_value {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p)
    (v : ℕ → ℕ → ℝ)
    (hv : ∀ M b, ConvProb (fun j => rows (n j) (p j)) (fun _ => free M b) (v M b)) :
    ∃ (a : ℕ → ℝ) (e : ℝ), (∀ M, Tendsto (v M) atTop (𝓝 (a M))) ∧
      Tendsto a atTop (𝓝 e) ∧
      ConvL1 (fun j => rows (n j) (p j)) (fun _ => full) e ∧
      ConvProb (fun j => rows (n j) (p j)) (fun _ => value) (√e) := by
  apply truncation_limit hα hs v
  intro M b
  refine bounded_L1 (C := (α⁻¹+1)*log 2/(b+1) + M + |v M b|) (hv M b) ?_
  filter_upwards [(hs.ratio.inv₀ hα.ne').eventually
    (gt_mem_nhds (show α⁻¹ < α⁻¹+1 by linarith))] with j hj x
  rw [inv_div] at hj
  have hn := (hs.pos j).1
  have hu := (soft_error hn M b x).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj.le (log_nonneg (by norm_num))) (by positivity))
  let σ : Sign (p j) := fun _ => false
  have hl : 0 ≤ energy M x := div_nonneg (bounds M 0 x σ).1 (by positivity)
  have hh : energy M x ≤ M := by
    rw [energy,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    refine (inf'_le _ (mem_univ σ)).trans ?_
    calc
      _ ≤ ∑ _ : Fin (n j), (M:ℝ) := by
        unfold cost
        exact sum_le_sum fun i _ => by simp
      _ = _ := by simp [mul_comm]
  rw [abs_le] at hu ⊢
  constructor <;> linarith [le_abs_self (v M b),neg_le_abs (v M b)]

