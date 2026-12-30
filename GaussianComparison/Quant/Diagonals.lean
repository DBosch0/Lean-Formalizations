import GaussianComparison.Quant.Chi

/-! Uniform control of the reverse Gaussian pivots on the ODE time grid. -/
namespace GaussianComparison.Quant.Diagonals
open MeasureTheory ProbabilityTheory GaussianComparison.Gauss Real Filter Topology Set

theorem finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p d : ℕ} (hp : 0 < p) (Y : Fin p → Ω → ℝ)
    (hy : ∀ i, IdentDistrib (Y i) Chi.stat μ (gaussPi (d+i.val+1)))
    {u β ε : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hd : |(d:ℝ)/p-β| < min (β/2) (min 1 (ε/2))) (he : (β+2)*u ≤ ε/2) :
    μ.real {ω | ∃ i, ε < |Y i ω/p-(β+((i.val:ℝ)+1)/p)|} ≤
      p * exp (-(β/2*u^2/8)*p) * 2 := by
  have hp' : (0:ℝ) < p := by positivity
  obtain ⟨h1,h2,h3⟩ := (show _ ∧ _ ∧ _ by simpa only [lt_min_iff] using hd)
  rw [ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hb (i : Fin p) :
      μ.real {ω | ε < |Y i ω/p-(β+((i.val:ℝ)+1)/p)|} ≤
        2*exp (-(β/2*u^2/8)*p) := by
    let m := d+i.val+1
    have hm : (m:ℝ)/p = d/(p:ℝ) + ((i.val:ℝ)+1)/p := by
      unfold m
      push_cast
      ring
    have hi : ((i.val:ℝ)+1)/p ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast i.isLt)
    have hlo : β/2*p ≤ m := (le_div_iff₀ hp').mp (by
      rw [hm]
      linarith [(abs_lt.mp h1).1,show 0 ≤ ((i.val:ℝ)+1)/p by positivity])
    have hhi : (m:ℝ)/p ≤ β+2 := by linarith [(abs_lt.mp h2).2]
    have hs : MeasurableSet {x : ℝ | m*u < |x-m|} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine le_trans (b:=μ.real {ω | m*u < |Y i ω-m|}) (measureReal_mono ?_) ?_
    · intro ω hw
      change ε < |Y i ω/p-(β+((i.val:ℝ)+1)/p)| at hw
      change (m:ℝ)*u < |Y i ω-m|
      by_contra! hc
      have hx : |Y i ω/p-m/p| ≤ ε/2 := by
        rw [← sub_div,abs_div,abs_of_pos hp']
        refine (div_le_div_of_nonneg_right hc hp'.le).trans ?_
        rw [mul_div_right_comm]
        exact (mul_le_mul_of_nonneg_right hhi hu.le).trans he
      apply hw.not_ge
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
        (abs_lt.mp h3).1,(abs_lt.mp h3).2]
    · refine le_trans (le_of_eq (congrArg ENNReal.toReal ((hy i).measure_mem_eq hs))) ?_
      refine (Chi.tail (Nat.succ_pos _) hu hu').trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [exp_le_exp]
      change -((m:ℝ)*u^2/8) ≤ _
      linarith [mul_le_mul_of_nonneg_right hlo (sq_nonneg u)]
  refine (Finset.sum_le_sum fun i _ => hb i).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,Fintype.card_fin]
  ring

theorem uniform {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    (μ : ∀ p, Measure (Ω p)) [∀ p, IsProbabilityMeasure (μ p)]
    (Y : ∀ p, Fin p → Ω p → ℝ) (d : ℕ → ℕ)
    (hy : ∀ p i, IdentDistrib (Y p i) Chi.stat (μ p) (gaussPi (d p+i.val+1)))
    {α : ℝ} (ha : 1 < α)
    (hd : Tendsto (fun p => ((d p:ℝ)+p)/p) atTop (𝓝 α)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun p => (μ p).real {ω | ∃ i, ε <
      |Y p i ω/p-((α-1)+((i.val:ℝ)+1)/p)|}) atTop (𝓝 0) := by
  let β := α-1
  have hb : 0 < β := sub_pos.mpr ha
  let u := min (1/2) (ε/2/(β+2))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have he' : (β+2)*u ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht : Tendsto (fun p : ℕ => (p:ℝ)*exp (-(β/2*u^2/8)*p)*2) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (β/2*u^2/8)
      (by positivity)).comp tendsto_natCast_atTop_atTop).mul_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),
    Metric.tendsto_nhds.mp hd (min (β/2) (min 1 (ε/2))) (by positivity)] with p hp hh
  rw [Real.dist_eq,add_div,div_self (by positivity : (p:ℝ) ≠ 0)] at hh
  apply finite hp (Y p) (hy p) hu hu' _ he'
  unfold β
  rw [show (d p:ℝ)/p-(α-1) = d p/(p:ℝ)+1-α by ring]
  exact hh

end GaussianComparison.Quant.Diagonals
