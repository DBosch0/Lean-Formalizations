/- Paper III, Proposition 10.16. Both Gaussian roots and the original random code are integrated.
The outer Gaussian signs are reversed as in the paper. -/
import GaussianComparison.Limit.ReplicaHardBlock
import GaussianComparison.Limit.ReplicaHardRoot
import GaussianComparison.Limit.ReplicaAuxiliary
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
attribute [local instance] words_nonempty code_prob

/-- Probability of the union of a repeated index, a left error ≥ ε, and a right error > ε.
By hard_conditioned the conditional mark law is hardMark squared and the conditioning
probability is constant as a function of both roots and the code. -/
def hardJointError (α γ k β A B τ ε : ℝ) (n p : ℕ) :=
  ∫ x, ∫ g, ∫ C, hardBlockError α k β A B τ ε x g C ∂codeMeas p (Mcode γ p)
    ∂gaussPi p ∂gaussPi n

theorem hard_joint_formula {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {α k β : ℝ}
    (hk : 0 < k) (hb : k < β) (γ A B τ ε : ℝ) :
    hardJointError α γ k β A B τ ε n p =
      1-(1-leftMean k A B ε n)*(1-hardMean γ A B τ (k*√α) (ε/3) p) := by
  let M := Mcode γ p
  let L := fun x : Fin n → ℝ => innerFail hn k A B ε (radiusRatio x)
  let R := fun g : Fin p → ℝ => hardCode γ A B τ (k*√α) (ε/3) p (radiusRatio g)
  have hmL : Measurable L := (innerFail_meas ..).comp (measurable_nrm.div_const _)
  have hmR : Measurable R := (hardCode_meas _ _ _ _ _ _ hp).comp (measurable_nrm.div_const _)
  have hL (x) : L x ∈ Icc (0:ℝ) 1 := innerFail_box _ hk _ _ _ _
  have hR (g) : R g ∈ Icc (0:ℝ) 1 := hardCode_box _ _ _ _ _ _ hp _
  have hc (x : Fin n → ℝ) (g : Fin p → ℝ) :
      (∫ C, hardBlockError α k β A B τ ε x g C ∂codeMeas p M) = 1-(1-L x)*(1-R g) := by
    let F := fun C : Code p M => hardError B τ (k*√α) (ε/3) (bias A g C) C
    have hu (C) : F C ∈ Icc (0:ℝ) 1 := hardError_box ..
    have hmF : Measurable F := hardError_meas (a := fun C : Code p M => bias A g C)
      (by unfold bias ip; fun_prop) measurable_id _ _ _ _
    have he : (∫ C, F C ∂codeMeas p M) = R g := by
      unfold R hardCode
      rw [dite_eq_left hp]
      exact hard_align hp _ _ _ _ _ _
    simp_rw [hard_block_formula hn hk hb,raw_align hn hk]
    rw [← he]
    exact int_error hmF hu _
  have hl : leftMean k A B ε n = ∫ x, L x ∂gaussPi n := by
    simp only [leftMean,dite_eq_left hn,L]
  unfold hardJointError
  unfold M at hc
  simp_rw [hc,int_error hmR hR]
  rw [hl,mul_comm (1-∫ x, L x ∂gaussPi n)]
  simp_rw [show ∀ x, (1-L x)*(1-∫ g, R g ∂gaussPi p) =
    (1-∫ g, R g ∂gaussPi p)*(1-L x) from fun x => mul_comm _ _]
  exact int_error hmL hL _

/-- Distinct-block joint convergence at the optimal parameters, without conditioning
on a fixed root or a good code. The same event controls repeated indices. -/
theorem hard_auxiliary_pair {α γ τ2 β ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hτ : tau2min α γ ≤ τ2) (hb : kstar α γ < β) (he : 0 < ε) (hs : Sizes α n p) :
    Tendsto (fun j => hardJointError α γ (kstar α γ) β (A0star α γ) (B0star α γ)
      (√τ2) ε (n j) (p j)) atTop (𝓝 0) := by
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hs.tend
    filter_upwards [hs.ratio.eventually (lt_mem_nhds hα)] with j hj
    have h := (lt_div_iff₀ (by exact_mod_cast (hs.pos j).2 : (0:ℝ) < p j)).mp hj
    rw [one_mul] at h
    exact_mod_cast h.le
  have hu := below_us hα hγ hbelow
  have hl := (left_root_limit hα hγ hu hτ hb he).comp hn
  have hr := (hard_root_limit hα hγ hτ (show 0 < ε/3 by positivity)).comp hs.tend
  have h := ((hl.const_sub 1).mul (hr.const_sub 1)).const_sub 1
  rw [sub_zero,mul_one,sub_self] at h
  exact h.congr fun j => (hard_joint_formula (hs.pos j).1 (hs.pos j).2
    (hier_opt hα hγ).2.2.2.1 hb γ _ _ _ _).symm
end GaussianComparison.Limit.Replica
