/- Passage from weak convergence of the rescaled first spacing to the
logarithmic gap. No information about higher ranks enters this implication. -/
import GaussianComparison.Limit.EdgeRanks
open MeasureTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank

theorem FirstSpacing.gap {α : ℝ} {n p : ℕ → ℕ} (h : FirstSpacing α n p)
    (hs : Sizes α n p) : EdgeGap α n p := by
  intro C hC
  have hp : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hl : Tendsto (fun x : ℝ => log x ^ (4:ℕ) / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) one_pos).tendsto_div_nhds_zero
  have ht := (hl.comp hp).const_mul (C^4)
  rw [mul_zero] at ht
  unfold FirstSpacing at h
  refine probTo0_of_subset ?_ h
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  intro X hx
  have hjp := (hs.pos j).2
  have hpos : 0 < (p j : ℝ) := by exact_mod_cast hjp
  obtain ⟨i,_,hi⟩ := exists_min_image univ (dW α X) ⟨⟨0,hjp⟩,mem_univ _⟩
  have hi' := fun k => hi k (mem_univ _)
  have he := not_forall.mp (fun h => hx ⟨i,h⟩)
  obtain ⟨k,hk⟩ := he
  rw [not_imp,not_le] at hk
  refine ⟨i,hi',k,hk.1,?_⟩
  have hle : dW α X k - dW α X i ≤ C * log (p j) / p j := by linarith [hk.2]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (hi' k)) hle 4) (by positivity)) ?_
  rw [show (p j : ℝ)^3*(C*log (p j)/p j)^4 = C^4*(log (p j)^4/p j) by field_simp]
  exact hj

/-- Weak spacing limit, expressed via the CDF so no measurable eigenbasis
is required. Only positivity of the limit is used. -/
def PositiveSpacingLimit (α : ℝ) (n p : ℕ → ℕ) : Prop :=
  ∃ (ν : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ),
    Tendsto ν atTop (𝓝 μ) ∧ (μ : Measure ℝ) (Iic 0) = 0 ∧
    ∀ᶠ j in atTop, ∀ t : ℝ, (ν j : Measure ℝ) (Iic t) =
      Xlaw (n j) (p j) {X | ∃ i, (∀ k, dW α X i ≤ dW α X k) ∧
        ∃ k, k ≠ i ∧ (p j : ℝ)^(2/3:ℝ) * (dW α X k-dW α X i) ≤ t}

theorem PositiveSpacingLimit.first {α : ℝ} {n p : ℕ → ℕ} (h : PositiveSpacingLimit α n p)
    (hs : Sizes α n p) : FirstSpacing α n p := by
  obtain ⟨ν,μ,hν,hμ,hcdf⟩ := h
  let S := fun k : ℕ => Iic (1/((k:ℝ)+1))
  have hm : Antitone S := fun k l hkl => Iic_subset_Iic.mpr
    (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hi : ⋂ k, S k = Set.Iic 0 := by
    ext x
    simp only [S,mem_iInter,Set.mem_Iic]
    exact ⟨fun h => le_of_tendsto_of_tendsto tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall h),
      fun hx k => hx.trans (by positivity)⟩
  have hsμ := tendsto_measure_iInter_atTop (μ:=(μ:Measure ℝ))
    (s:=S) (fun _ => measurableSet_Iic.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  rw [hi,hμ] at hsμ
  have hp : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hr := (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hp
  unfold FirstSpacing ProbTo0
  simp only [measureReal_def]
  rw [← ENNReal.toReal_zero,ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top]
  refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
  obtain ⟨l,hl⟩ := (hsμ.eventually (gt_mem_nhds he)).exists
  let t := 1/((l:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν
    (isClosed_Iic (a:=t))
  have hw := eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hl)
  filter_upwards [hw,hcdf,hr.eventually_ge_atTop (1/t^4)] with j hj hc hr'
  refine le_trans ?_ hj.le
  rw [hc]
  apply measure_mono
  rintro X ⟨i,hmin,k,hk,hsmall⟩
  refine ⟨i,hmin,k,hk,?_⟩
  have hpos : 0 < (p j : ℝ) := by exact_mod_cast (hs.pos j).2
  have hh : 1 ≤ (p j:ℝ)^(1/3:ℝ)*t^4 := (div_le_iff₀ (by positivity)).mp hr'
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) ht.le
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hpos (1/3:ℝ))
  rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos]
  norm_num
  exact hsmall.le.trans hh

theorem PositiveSpacingLimit.gap {α : ℝ} {n p : ℕ → ℕ} (h : PositiveSpacingLimit α n p)
    (hs : Sizes α n p) : EdgeGap α n p := (h.first hs).gap hs
end GaussianComparison.Limit
