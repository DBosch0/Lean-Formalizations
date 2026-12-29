/- Pathwise edge limits, including the bulk dimension correction. -/
import GaussianComparison.Limit.ReplicaSets
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank

private theorem close_lim {u : ℕ → ℝ} {a : ℝ} {K : ℕ → ℕ} (ht : Tendsto K atTop atTop)
    (hu : ∀ᶠ j in atTop, |u j - a| ≤ 1/((K j:ℝ)+1)) : Tendsto u atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hu,(tendsto_one_div_add_atTop_nhds_zero_nat.comp ht).eventually
    (gt_mem_nhds he)] with j hj hj'
  rw [Real.dist_eq]
  exact hj.trans_lt hj'

theorem typical_path {α : ℝ} {n K dimB : ℕ → ℕ} (growth : Tendsto dimB atTop atTop) {r : ℕ → ℝ}
    (ha : 0 < α) (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 α))
    (hK : Tendsto K atTop atTop) (X : ∀ j, Mat (n j) (dimB j+1))
    (he : ∀ᶠ j in atTop, edgeData α (K j) (X j)) :
    ∃ (o : ∀ j : ℕ, Fin (dimB j+1)) (g : ℕ → ℝ),
      let l := fun j => dW (r j) (X j) (o j)
      let D := fun j i => dW (r j) (X j) ((o j).succAbove i)
      (∀ j i, l j ≤ dW (r j) (X j) i) ∧ Tendsto l atTop (𝓝 (wm α)) ∧
      (∀ C : ℝ, ∀ᶠ j : ℕ in atTop, C * log (dimB j) ≤ g j * dimB j) ∧
      (∀ᶠ j in atTop, 0 < g j ∧ ∀ i, g j ≤ D j i - l j) ∧
      Tendsto (fun j => (∑ i, 1/(D j i-l j))/dimB j) atTop (𝓝 (mpG α (wm α))) := by
  classical
  let t := fun j => α / r j
  have ht0 (j) : 0 < t j := div_pos ha (hr j)
  have ht1 : Tendsto t atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := α)).div ht ha.ne'; rw [div_self ha.ne'] at h; exact h
  let a := fun j => ((K j:ℝ)+1)*log (↑(dimB j+1 : ℕ):ℝ)/(↑(dimB j+1 : ℕ):ℝ)
  let F := fun j => dW α (X j)
  let S := fun j (o : Fin (dimB j+1)) => (↑(dimB j+1 : ℕ):ℝ)⁻¹ *
    ∑ i, 1/(F j (o.succAbove i)-F j o)
  have hex (j) : ∃ o, (∀ i, F j o ≤ F j i) ∧ (edgeData α (K j) (X j) →
      |F j o-wm α| ≤ 1/((K j:ℝ)+1) ∧ (∀ i, i ≠ o → F j o + a j ≤ F j i) ∧
      |S j o-mpG α (wm α)| ≤ 1/((K j:ℝ)+1)) := by
    by_cases h : edgeData α (K j) (X j)
    · obtain ⟨o,_,hm,h⟩ := h
      exact ⟨o,hm,fun _ => h⟩
    obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (F j) univ_nonempty
    exact ⟨o,fun i => ho i (mem_univ i),fun hh => (h hh).elim⟩
  choose o hmin hspec using hex
  refine ⟨o,fun j => t j * a j,?_⟩
  intro l D
  have hh := he.mono (fun j hj => hspec j hj)
  have hu : Tendsto (fun j => F j (o j)) atTop (𝓝 (wm α)) :=
    close_lim hK (hh.mono fun _ h => h.1)
  have hv : Tendsto (fun j => S j (o j)) atTop (𝓝 (mpG α (wm α))) :=
    close_lim hK (hh.mono fun _ h => h.2.2)
  have hl (j) : l j = t j * F j (o j) := scale_eig ha _ _ _
  have hD (j i) : D j i = t j * F j ((o j).succAbove i) := scale_eig ha _ _ _
  refine ⟨fun j i => ?_,?_,fun C => ?_,?_,?_⟩
  · rw [hl,scale_eig ha]; exact mul_le_mul_of_nonneg_left (hmin j i) (ht0 j).le
  · simpa only [hl,one_mul] using (ht1.mul hu).congr (fun j => (hl j).symm)
  · filter_upwards [ht1.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      (tendsto_natCast_atTop_atTop.comp hK).eventually (eventually_ge_atTop (4*C)),
      growth.eventually (eventually_ge_atTop 1)] with j hj hc hj1
    have hj' : (1:ℝ) ≤ dimB j := by exact_mod_cast hj1
    have hlog := log_nonneg hj'
    have hle : C ≤ t j * ((K j:ℝ)+1) * ((dimB j:ℝ)/(dimB j+1)) := by
      change 4*C ≤ (K j:ℝ) at hc
      have hhalf : (1:ℝ)/2 ≤ (dimB j:ℝ)/(dimB j+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hl' : 0 ≤ t j * ((K j:ℝ)+1) := mul_nonneg (ht0 j).le (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hhalf hl',mul_le_mul_of_nonneg_right hj.le
        (show 0 ≤ (K j:ℝ)+1 by positivity)]
    refine (mul_le_mul_of_nonneg_right hle hlog).trans ?_
    have hlog' := log_le_log (by linarith : 0 < (dimB j:ℝ)) (by linarith : (dimB j:ℝ) ≤ dimB j+1)
    refine (mul_le_mul_of_nonneg_left hlog' (by have := ht0 j; positivity)).trans_eq ?_
    simp only [a,Nat.cast_add,Nat.cast_one]
    ring
  · filter_upwards [hh,growth.eventually (eventually_gt_atTop 0)] with j hj hj'
    have hlog : 0 < log (↑(dimB j+1 : ℕ):ℝ) := log_pos (by exact_mod_cast Nat.succ_lt_succ hj')
    refine ⟨mul_pos (ht0 j) (by unfold a; positivity),fun i => ?_⟩
    rw [hl,hD,← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr
      (hj.2.1 _ (Fin.succAbove_ne _ _))) (ht0 j).le
  · have hinv : Tendsto (fun j : ℕ => 1/(dimB j:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp growth)
    have h := ((hinv.const_add 1).mul hv).div ht1 one_ne_zero
    rw [add_zero,one_mul,div_one] at h
    apply h.congr'
    filter_upwards [growth.eventually (eventually_gt_atTop 0)] with j hj
    simp only [Pi.div_apply,hD,hl,S,← mul_sub,one_div,mul_inv_rev,← Finset.sum_mul,Nat.cast_add,Nat.cast_one]
    have := ht0 j
    field_simp
end GaussianComparison.Limit.Replica
