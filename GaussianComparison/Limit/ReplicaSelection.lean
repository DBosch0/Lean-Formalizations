/- Paper III. Selection estimates at the original and auxiliary endpoints. -/
import GaussianComparison.Limit.JointReplica

open Real Filter Topology Finset
noncomputable section
namespace GaussianComparison.Limit.Replica

variable {I : Type} [Fintype I]

/-- Energy localisation from the soft minimum at a smaller inverse temperature.
Energies are extensive. The increment d in this statement is also extensive. -/
theorem energy_tail (E : I → ℝ) (i : I) {β κ : ℝ} (hk : κ < β) (d : ℝ) :
    (∑ j ∈ univ.filter (fun j => E i + d ≤ E j), exp (-β * E j)) / (∑ j, exp (-β * E j)) ≤
      exp (-(β-κ)*d + κ*E i) * ∑ j, exp (-κ * E j) := by
  have h : exp (-β * E i) ≤ ∑ j, exp (-β * E j) :=
    single_le_sum (fun j _ => (exp_pos _).le) (mem_univ i)
  apply (div_le_div_of_nonneg_left (by positivity) (exp_pos _) h).trans
  rw [div_le_iff₀ (exp_pos _),mul_sum,sum_mul]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => by positivity))
  intro j hj
  rw [← Real.exp_add,← Real.exp_add,exp_le_exp]
  nlinarith [(mem_filter.mp hj).2]

theorem leaf_majorant {β κ H Z : ℝ} (hk : κ < β) (hb : 0 < β) (hz : exp (β*H) ≤ Z) :
    exp (β*H) * Z ^ (κ/β - 1) ≤ exp (κ*H) := by
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (exp_pos _) hz
    (sub_nonpos.mpr ((div_le_iff₀ hb).mpr (by linarith)))) (exp_pos _).le).trans
  rw [← Real.exp_mul,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by field_simp; ring))

/-- Control both the repeated index and atypical transverse pairs for two
independent leaves. u is the normalised annealed majorant. -/
theorem auxiliary_bound [DecidableEq I] {w u v : I → ℝ} {a : I → I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hu : ∀ i, w i ≤ u i)
    {t r ε : ℝ} (ht : 0 ≤ t)
    (hnear : ∀ i, |v i - r| ≤ ε → u i ≤ t) (ha : ∀ i j, 0 ≤ a i j) :
    (∑ i, w i * w i) + (∑ i, ∑ j, w i * w j * a i j) ≤
      t + (∑ i ∈ univ.filter (fun i => ε < |v i-r|), u i) + ∑ i, ∑ j, u i * u j * a i j := by
  apply add_le_add
  · rw [← sum_filter_add_sum_filter_not univ (fun i => ε < |v i-r|),add_comm]
    apply add_le_add
    · calc
        _ ≤ ∑ i ∈ univ.filter (fun i => ¬ε < |v i-r|), w i * t :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            ((hu i).trans (hnear i (le_of_not_gt (mem_filter.mp hi).2))) (hw i)
        _ ≤ ∑ i, w i * t := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun i _ _ => mul_nonneg (hw i) ht)
        _ = t := by rw [← sum_mul,hs,one_mul]
    · refine sum_le_sum fun i _ => (mul_le_of_le_one_left (hw i) ?_).trans (hu i)
      exact (single_le_sum (fun j _ => hw j) (mem_univ i)).trans hs.le
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul (hu i) (hu j) (hw j) ((hw i).trans (hu i))) (ha i j)

/-- Projecting on a common root. The last term is the transverse inner product
including the two transverse lengths. -/
theorem root_overlap {v w m x ε : ℝ} (hw : |w| ≤ 1) (hm : |m| ≤ 1)
    (hv : |v-m| ≤ ε) (hw' : |w-m| ≤ ε) (hx : |x| ≤ ε) :
    |v*w+x-m^2| ≤ 3*ε := by
  rw [show v*w+x-m^2 = (v-m)*w + m*(w-m) + x by ring]
  refine (abs_add_le ..).trans ?_
  have h1 := (mul_le_of_le_one_right (abs_nonneg _) hw).trans hv
  have h2 := (mul_le_of_le_one_left (abs_nonneg _) hm).trans hw'
  rw [← abs_mul] at h1 h2
  linarith [abs_add_le ((v-m)*w) (m*(w-m))]

end GaussianComparison.Limit.Replica
