import GaussianComparison.Limit.PercSaddle

/-! Existence up to the zero-margin critical density.
Along the spin equation, multiply the row equation by (1-q)².
The resulting function changes sign between zero and infinity. -/
open Real MeasureTheory Filter Topology
noncomputable section
namespace GaussianComparison.Limit.Perc

private def balance (α t : ℝ) :=
  (t * response t)^2/2 + α * rowSlope (1/response t)

private lemma balance_zero {α : ℝ} (ha : 0 < α) (hc : α < 4/π) :
    ∃ t : ℝ, 0 < t ∧ balance α t = 0 := by
  have h0 : balance α 0 < 0 := by
    simp only [balance,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add]
    exact mul_neg_of_pos_of_neg ha ((row_slope_upper _).trans_lt (by norm_num))
  have hl := ((spin_slope_limit.pow 2).div_const 2).add
    ((slope_limit.comp reciprocal_limit).const_mul α)
  rw [sq_sqrt (by positivity)] at hl
  have hp : 0 < 2 / π / 2 + α * -(1/4) := by
    rw [lt_div_iff₀ pi_pos] at hc
    field_simp
    linarith
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and (hl.eventually (lt_mem_nhds hp))).exists
  have hcont : ContinuousOn (balance α) (Set.Icc 0 b) := by
    have hr := response_cont.continuousOn (s := Set.Icc 0 b)
    exact (((continuousOn_id.mul hr).pow 2).div_const 2).add
      (continuousOn_const.mul (slope_cont.comp_continuousOn
        (continuousOn_const.div hr fun t ht => (response_pos ht.1).ne')))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb.le hcont (show (0:ℝ) ∈ Set.Icc
    (balance α 0) (balance α b) from ⟨h0.le,le_of_lt hb'⟩)
  exact ⟨t,lt_of_le_of_ne ht.1 (by rintro rfl; exact h0.ne he),he⟩

theorem existsUnique_saddle {α : ℝ} (ha : 0 < α) (hc : α < 4/π) :
    ∃! x : ℝ × ℝ, Saddle α x.1 x.2 := by
  obtain ⟨t,ht,he⟩ := balance_zero ha hc
  let q := 1-response t
  have hr := response_pos ht.le
  have hq : 1-q = response t := by unfold q; ring
  have h1 : response 0 = 1 := by simp [response]
  have h2 : response t < response 0 := response_anti (Set.mem_Ici.mpr le_rfl) ht.le ht
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  suffices h : Saddle α q t from ⟨(q,t),h,fun y hy =>
    Prod.ext (hy.unique h).1 (hy.unique h).2⟩
  refine ⟨ha,⟨hq0,hq1⟩,ht,by unfold q; rw [response_eq]; ring,?_⟩
  have hu : 1 < odds q := (one_lt_div (sub_pos.mpr hq1)).mpr (by linarith)
  have hd : HasDerivAt odds (1/(1-q)^2) q := by
    unfold odds
    simp only [one_div]
    convert ((hasDerivAt_id' q).const_sub 1).inv (sub_pos.mpr hq1).ne' using 1
    ring
  have hh := (HasDerivAt.comp (h := odds) q (row_deriv hu) hd).const_mul α
  convert hh using 1
  · rfl
  unfold odds
  rw [hq]
  unfold balance at he
  field_simp
  linarith
