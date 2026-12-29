/- Hard outer selection. After Gaussian sign reversal a minimiser is a maximiser.
We select the least maximising index, even on codes with duplicate words. -/
import GaussianComparison.Limit.ReplicaOuterRotate
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {m p : ℕ}

def wins (v : Fin m → ℝ) (i : Fin m) :=
  v i = (⨆ j, v j) ∧ ∀ j, j < i → v j ≠ ⨆ l, v l

theorem winning_unique [Nonempty (Fin m)] (v : Fin m → ℝ) : ∃! i, wins v i := by
  let S := Finset.univ.filter fun i => v i = ⨆ j, v j
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := v)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.min' hn
  have hi : v i = ⨆ j, v j := (mem_filter.mp (S.min'_mem hn)).2
  have hlo (j) (hj : v j = ⨆ l, v l) : i ≤ j :=
    S.min'_le j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  refine ⟨i,⟨hi,fun j hj he => hj.not_ge (hlo j he)⟩,fun j hj => ?_⟩
  exact le_antisymm (le_of_not_gt fun h => hj.2 i h hi) (hlo j hj.1)

def winner [Nonempty (Fin m)] (v : Fin m → ℝ) := (winning_unique v).exists.choose

theorem winner_iff [Nonempty (Fin m)] (v : Fin m → ℝ) (i : Fin m) :
    winner v = i ↔ wins v i := by
  have h : wins v (winner v) := (winning_unique v).exists.choose_spec
  exact ⟨fun e => e ▸ h,fun hi => (winning_unique v).unique h hi⟩

theorem winner_max [Nonempty (Fin m)] (v : Fin m → ℝ) (j : Fin m) :
    v j ≤ v (winner v) := by
  rw [((winner_iff v _).mp rfl).1]
  exact le_ciSup (Set.finite_range v).bddAbove j

theorem winner_meas [Nonempty (Fin m)] : Measurable (winner (m := m)) := by
  apply measurable_to_countable'
  intro i
  have hm : Measurable (fun v : Fin m → ℝ => ⨆ j, v j) :=
    Measurable.iSup fun j => measurable_pi_apply j
  have he (j) := measurableSet_eq_fun (measurable_pi_apply j) hm
  simp only [Set.preimage,Set.mem_singleton_iff,winner_iff,wins,Set.ofPred_and,Set.ofPred_forall]
  refine (he i).inter (MeasurableSet.iInter fun j => ?_)
  exact MeasurableSet.iInter fun _ => (he j).compl

def scores (a : Fin m → ℝ) (u : Fin m → Fin p → ℝ) (z : Fin p → ℝ) (i : Fin m) :=
  field a u i z

def hardWeight (a : Fin m → ℝ) (u : Fin m → Fin p → ℝ) (k : ℝ) (z : Fin p → ℝ) :=
  exp (k * ⨆ i, scores a u z i)

def hardZ (a : Fin m → ℝ) (u : Fin m → Fin p → ℝ) (k : ℝ) :=
  ∫ z, hardWeight a u k z ∂gaussPi p

def hardTilt (a : Fin m → ℝ) (u : Fin m → Fin p → ℝ) (k : ℝ) :=
  (ENNReal.ofReal (hardZ a u k))⁻¹ • (gaussPi p).withDensity
    (fun z => ENNReal.ofReal (hardWeight a u k z))

variable [Nonempty (Fin m)] (a : Fin m → ℝ) (u : Fin m → Fin p → ℝ) (k : ℝ)

def takes (i : Fin m) (z : Fin p → ℝ) := if winner (scores a u z) = i then (1:ℝ) else 0

def hardIndex (i : Fin m) :=
  (∫ z, hardWeight a u k z * takes a u i z ∂gaussPi p) / hardZ a u k

omit [Nonempty (Fin m)] in
theorem hard_meas : Measurable (hardWeight a u k) := by
  unfold hardWeight
  exact ((Measurable.iSup fun i => by unfold scores field dotProduct; fun_prop).const_mul k).exp

theorem takes_meas (i) : Measurable (takes a u i) := by
  have h : Measurable (scores a u) := by unfold scores field dotProduct; fun_prop
  exact Measurable.ite (measurableSet_eq_fun (winner_meas.comp h) measurable_const)
    measurable_const measurable_const

theorem hard_int : Integrable (hardWeight a u k) (gaussPi p) := by
  refine (integrable_finsetSum Finset.univ fun i =>
    fun _ => (integrable_exp_linform (u i) k).const_mul (exp (k*a i))).mono'
    (hard_meas ..).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_eq_abs,abs_of_pos (show 0 < hardWeight a u k z from exp_pos _)]
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := scores a u z)
  unfold hardWeight
  rw [← hi,scores,field,mul_add,exp_add]
  exact single_le_sum (f := fun j => exp (k*a j) * exp (k*(u j ⬝ᵥ z)))
    (fun _ _ => by positivity) (mem_univ i)

theorem hard_pos : 0 < hardZ a u k := by
  unfold hardZ
  exact (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) (hard_int a u k)).mpr
    (by simp [Function.support,exp_ne_zero])

theorem hard_prob : IsProbabilityMeasure (hardTilt a u k) := by
  constructor
  unfold hardTilt
  rw [smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hard_int a u k) (ae_of_all _ fun _ => (exp_pos _).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hard_pos a u k)).ne' ENNReal.ofReal_ne_top

theorem hard_selected (i) : (∫ z, takes a u i z ∂hardTilt a u k) = hardIndex a u k i := by
  rw [hardTilt,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (hard_pos a u k).le,
    integral_withDensity_eq_integral_toReal_smul (hard_meas a u k).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),smul_eq_mul,hardIndex,div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (show 0 ≤ hardWeight a u k z from (exp_pos _).le),smul_eq_mul]
theorem hard_probs :
    (∀ i, 0 ≤ hardIndex a u k i) ∧ (∑ i, hardIndex a u k i) = 1 ∧
    ∀ i, hardIndex a u k i ≤ exp (k*a i+k^2*(u i ⬝ᵥ u i)/2) / hardZ a u k := by
  have ht := hard_prob a u k
  have hbox (i z) : takes a u i z ∈ Icc (0:ℝ) 1 := by unfold takes; split <;> simp
  have hi (i) : Integrable (takes a u i) (hardTilt a u k) :=
    (integrable_const (1:ℝ)).mono' (takes_meas ..).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [norm_eq_abs,abs_of_nonneg (hbox ..).1]; exact (hbox ..).2)
  refine ⟨fun i => ?_,?_,fun i => ?_⟩
  · rw [← hard_selected]; exact integral_nonneg fun z => (hbox i z).1
  · simp_rw [← hard_selected,← integral_finsetSum _ (fun i _ => hi i)]
    simp [takes]
  · have hb (z) : hardWeight a u k z * takes a u i z ≤ exp (k*a i) * exp (k * (u i ⬝ᵥ z)) := by
      unfold takes
      split
      · rename_i h
        rw [mul_one,hardWeight,← ((winner_iff _ _).mp h).1,scores,field,mul_add,exp_add]
      rw [mul_zero]; positivity
    unfold hardIndex
    apply div_le_div_of_nonneg_right _ (hard_pos a u k).le
    refine (integral_mono_of_nonneg (ae_of_all _ fun z =>
      mul_nonneg (show 0 ≤ hardWeight a u k z from (exp_pos _).le) (hbox i z).1)
      ((integrable_exp_linform (u i) k).const_mul (exp (k*a i))) (ae_of_all _ hb)).trans_eq ?_
    rw [integral_const_mul,mgf_linform,exp_add]

omit [Nonempty (Fin m)] in
theorem hardZ_eq (hp : 0 < p) (a τ : ℝ) (C : Code p m) :
    hardZ (rootField hp a C) (bulkField τ C) k = Ztl hp k a τ C := by
  simp only [hardZ,hardWeight,scores,outer_field,Ztl]
end GaussianComparison.Limit.Replica
