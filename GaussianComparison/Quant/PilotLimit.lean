import GaussianComparison.Quant.Sampling

/-! From uniform pilot accuracy to expected regret, allowing the column count to vary. -/
namespace GaussianComparison.Quant.PilotLimit
open Finset Equiv Sampling Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [Fintype I] [DecidableEq I] in
theorem range (s : Finset I) (hs : s.Nonempty) (π : Perm I)
    {w x : I → ℝ} (hw : ∀ i, 0 < w i) {B : ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) B) :
    loss s w x π ∈ Set.Icc (0:ℝ) B := by
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hd : 0 < segment s w π := div_pos (sum_pos (fun i _ => hw (π i)) hs) hn
  refine ⟨div_nonneg (div_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (hw (π i)).le (hx (π i)).1) hn.le) hd.le,(div_le_iff₀ hd).mpr ?_⟩
  unfold Sampling.segment
  rw [← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hx _).2 (hw _).le) hn.le

omit [DecidableEq I] in
private theorem control (hN : 1 < Fintype.card I) (s : Finset I)
    (hs : s.Nonempty) (w : I → ℝ) {l : ℕ} (hl : 0 < l) (hle : l ≤ s.card) :
    factor s * energy w ≤ energy w / l := by
  have hr : 1 ≤ (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have h : 1 < (Fintype.card I:ℝ) := by exact_mod_cast hN
  have hp : 0 < (s.card:ℝ) := by linarith
  have hv : 0 ≤ energy w := by unfold energy; positivity
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ hv
  refine le_trans (b:=(s.card:ℝ)⁻¹) ?_ (by gcongr)
  rw [factor,div_le_iff₀ (mul_pos hp (by linarith)),inv_mul_cancel_left₀ hp.ne']
  linarith

theorem expected (hN : 1 < Fintype.card I) (s u : Finset I) (hs : s.Nonempty)
    (hu : u.Nonempty) {w : I → ℝ} {x : J → I → ℝ} (hw : ∀ i, 0 < w i)
    (hm : ∑ i, w i = Fintype.card I) {B : ℝ} (hB : 0 < B)
    (hx : ∀ j i, x j i ∈ Set.Icc (0:ℝ) B)
    (score : Perm I → J → ℝ) (pick best : Perm I → J) (e : Perm I → ℝ)
    (he : ∀ π j, |score π j - loss s w (x j) π| ≤ e π)
    (hp : ∀ π j, score π (pick π) ≤ score π j)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (𝔼 π, (loss u w (x (pick π)) π - loss u w (x (best π)) π)) ≤
    2*(𝔼 π, e π) + 4*B*t/(1-t) +
      B*((Fintype.card J + 1 : ℝ)*(2*(energy w / (↑(min s.card u.card):ℝ)))/t^2) := by
  classical
  let bad := {π | ∃ j, 2*e π + 4*B*t/(1-t) <
    loss u w (x (pick π)) π - loss u w (x j) π}
  have h (π : Perm I) : loss u w (x (pick π)) π - loss u w (x (best π)) π ≤
      2*e π + 4*B*t/(1-t) + B*bad.indicator (fun _ => (1:ℝ)) π := by
    by_cases hb : π ∈ bad
    · rw [Set.indicator_of_mem hb,mul_one]
      have he' := (abs_nonneg _).trans (he π (pick π))
      have hq : 0 ≤ 4*B*t/(1-t) := div_nonneg (by positivity) (by linarith)
      linarith [(range u hu π hw (hx (pick π))).2,(range u hu π hw (hx (best π))).1]
    · rw [Set.indicator_of_notMem hb,mul_zero,add_zero]
      exact le_of_not_gt fun h' => hb ⟨best π,h'⟩
  refine (expect_le_expect (fun π _ => h π)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,expect_const univ_nonempty]
  have hl : 0 < min s.card u.card := lt_min (card_pos.mpr hs) (card_pos.mpr hu)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((pilot hN s u hs hu hw hm hB hx score pick e he hp ht ht1).trans ?_) hB.le)
  rw [two_mul (energy w / _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (control hN s hs w hl (min_le_left _ _))
      (control hN u hu w hl (min_le_right _ _))) (by positivity)) (sq_nonneg _)

/-- The rotation is averaged after the permutation. Only a deterministic sequence
of pilot subsets is needed for the error hypothesis. -/
theorem limit {P Ω : ℕ → Type*} [∀ n, Fintype (P n)] [∀ n, Nonempty (P n)]
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] {B : ℝ} (q : ℕ)
    (ratio : ℕ → ℝ) (hr : Tendsto ratio atTop (𝓝 0))
    (e : ∀ n, P n → Ω n → ℝ) (reg : ∀ n, Ω n → ℝ)
    (hi : ∀ n i, Integrable (e n i) (μ n)) (hj : ∀ n, Integrable (reg n) (μ n))
    (h0 : ∀ n x, 0 ≤ reg n x)
    (he : ∀ f : ∀ n, P n, Tendsto (fun n => ∫ x, e n (f n) x ∂μ n) atTop (𝓝 0))
    (bound : ∀ n x t, 0 < t → t < 1 →
      reg n x ≤ 2*(𝔼 i, e n i x) + 4*B*t/(1-t) +
        B*((q + 1 : ℝ)*(2*ratio n)/t^2)) :
    Tendsto (fun n => ∫ x, reg n x ∂μ n) atTop (𝓝 0) := by
  classical
  choose f hf hf' using fun n => Finset.exists_max_image (univ : Finset (P n))
    (fun i => ∫ x, e n i x ∂μ n) univ_nonempty
  have hmean (n : ℕ) : (∫ x, (𝔼 i, e n i x) ∂μ n) ≤ ∫ x, e n (f n) x ∂μ n := by
    have h := expect_le_expect (s:=univ) (fun i hi => hf' n i hi)
    rw [expect_const univ_nonempty] at h
    simp only [Finset.expect,NNRat.smul_def] at h ⊢
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi n i]
    exact h
  have eint (n : ℕ) : Integrable (fun x => 𝔼 i, e n i x) (μ n) := by
    simp only [Finset.expect,NNRat.smul_def]
    exact (integrable_finsetSum _ (fun i _ => hi n i)).const_mul _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ContinuousAt (fun t : ℝ => 4*B*t/(1-t)) 0 := by fun_prop (disch := norm_num)
  have ht := hc.continuousWithinAt (s:=Set.Ioi 0)
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), 4*B*t/(1-t) < ε :=
    ht.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨t,ht0,ht1,htε⟩ := ((eventually_mem_nhdsWithin).and
    (((gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and hv)).exists
  have ht' : 0 < t := ht0
  have hb : Tendsto (fun n => 2*(∫ x, e n (f n) x ∂μ n) + 4*B*t/(1-t) +
      B*((q+1:ℝ)*(2*ratio n)/t^2)) atTop (𝓝 (4*B*t/(1-t))) := by
    simpa using (((he f).const_mul 2).add_const (4*B*t/(1-t))).add
      ((((hr.const_mul 2).const_mul (q+1:ℝ)).div_const (t^2)).const_mul B)
  filter_upwards [hb.eventually (gt_mem_nhds htε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (h0 n))]
  have h := integral_mono (hj n) ((((eint n).const_mul 2).add (integrable_const _)).add
    (integrable_const _)) (fun x => bound n x t ht' ht1)
  simp only [Pi.add_apply] at h
  rw [integral_add (f:=fun x => 2*(𝔼 i, e n i x) + 4*B*t/(1-t)) (((eint n).const_mul 2).add (integrable_const _)) (integrable_const _),
    integral_add ((eint n).const_mul 2) (integrable_const _),
    integral_const_mul, integral_const,integral_const,probReal_univ,one_smul,one_smul] at h
  exact h.trans_lt (lt_of_le_of_lt (by gcongr 2 * ?_ + _ + _; exact hmean n) hn)

/-- The chosen resolution diverges if every fixed resolution eventually fits. -/
theorem resolution (budget cost depth : ℕ → ℕ) (hb : Tendsto budget atTop atTop)
    (hm : ∀ n k, cost k ≤ budget n → k ≤ depth n) :
    Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  exact (hb.eventually (eventually_ge_atTop (cost k))).mono fun n h => hm n k h

/-- Any two profiles assigned to the same bins agree asymptotically at every
positive shift. This bound is uniform over the columns retained in a pilot. -/
theorem bins {C : ℕ → Type*} (depth : ℕ → ℕ) (hd : Tendsto depth atTop atTop)
    (grid : ℕ → ℝ) (dense : ∀ z : ℝ, 0 < z → ∀ ε > 0, ∃ i, |z - grid i| < ε)
    (L : ∀ n, C n → ℝ → ℝ) (same : ∀ n, C n → C n → Prop)
    (hl : ∀ n i z j, 0 < z → |L n i z - L n i (grid j)| ≤ |z-grid j|)
    (hbin : ∀ n i j, same n i j → ∀ k < depth n,
      |L n i (grid k) - L n j (grid k)| ≤ 1 / (depth n:ℝ))
    {z : ℝ} (hz : 0 < z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j, same n i j → |L n i z - L n j z| ≤ ε := by
  obtain ⟨k,hk⟩ := dense z hz (ε/3) (by positivity)
  have h := (tendsto_one_div_atTop_nhds_zero_nat.comp hd).eventually
    (gt_mem_nhds (by positivity : 0 < ε/3))
  filter_upwards [h,hd.eventually (eventually_gt_atTop k)] with n hn hkn
  change 1 / (depth n:ℝ) < ε/3 at hn
  intro i j hij
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hl n i z k hz),abs_le.mp (hl n j z k hz),
    abs_le.mp (hbin n i j hij k hkn)]

theorem profile {C : ℕ → Type*} [∀ n, Fintype (C n)]
    (x a : ∀ n, C n → ℝ) (b : ∀ n, C n → C n → ℝ)
    (ha : ∀ n i, 0 ≤ a n i) (ha' : ∀ n, ∑ i, a n i = 1)
    (hb : ∀ n i j, 0 ≤ b n i j) (hb' : ∀ n i, ∑ j, b n i j = 1)
    (close : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i j, b n i j ≠ 0 → |x n i - x n j| ≤ ε) :
    Tendsto (fun n => ∑ i, a n i * |x n i - ∑ j, b n i j*x n j|^2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [close (Real.sqrt (ε/2)) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (ha n i) (sq_nonneg _))]
  refine lt_of_le_of_lt (b:=∑ i, a n i * (ε/2)) (sum_le_sum fun i _ => ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (ha n i)
    rw [← Real.le_sqrt (abs_nonneg _) (by positivity)]
    have h : x n i - ∑ j, b n i j*x n j = ∑ j, b n i j*(x n i-x n j) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hb',one_mul]
    rw [h]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    conv_rhs => rw [← one_mul (Real.sqrt _),← hb' n i,sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_of_nonneg (hb n i j)]
    by_cases hz : b n i j = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (hn i j hz) (hb n i j)
  · rw [← sum_mul,ha',one_mul]; linarith

end
end GaussianComparison.Quant.PilotLimit
