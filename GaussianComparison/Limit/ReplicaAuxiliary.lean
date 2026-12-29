/- Paper III, Proposition 10.16. Both Gaussian roots and the original random code are integrated.
The outer Gaussian signs are reversed as in the paper. -/
import GaussianComparison.Limit.ReplicaBlock
import GaussianComparison.Limit.ReplicaEdge
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
attribute [local instance] code_prob

theorem int_error {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) (c : ℝ) :
    (∫ x, 1-c*(1-f x) ∂μ) = 1-c*(1-∫ x, f x ∂μ) := by
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [norm_eq_abs,abs_of_nonneg (hf x).1]; exact (hf x).2)
  have hsub : Integrable (fun x => 1-f x) μ := (integrable_const _).sub hi
  rw [integral_sub (integrable_const _) (hsub.const_mul c),
    integral_const_mul,integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]

/-- Probability of the union of a repeated index, a left error ≥ ε, and a right error > ε.
By raw_conditioned the conditional mark law is markLaw squared and the conditioning
probability is constant as a function of both roots and the code. -/
def jointError (α γ k β A B τ ε : ℝ) (n p : ℕ) :=
  ∫ x, ∫ g, ∫ C, blockError α k β A B τ ε x g C ∂codeMeas p (Mcode γ p)
    ∂gaussPi p ∂gaussPi n

theorem joint_formula {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {α k β : ℝ}
    (ha : 0 < α) (hk : 0 < k) (hb : k < β) (γ A B τ ε : ℝ) :
    jointError α γ k β A B τ ε n p =
      1-(1-leftMean k A B ε n)*(1-rightMean γ A B τ (k*√α) (β*√α) (ε/3) p) := by
  have hk' := mul_pos hk (sqrt_pos.mpr ha)
  have hb' := mul_lt_mul_of_pos_right hb (sqrt_pos.mpr ha)
  let M := Mcode γ p
  have : Nonempty (Fin M) := ⟨⟨0,Mcode_pos ..⟩⟩
  let L := fun x : Fin n → ℝ => innerFail hn k A B ε (radiusRatio x)
  let R := fun g : Fin p → ℝ => codeError γ A B τ (k*√α) (β*√α) (ε/3) p (radiusRatio g)
  have hmL : Measurable L := (innerFail_meas ..).comp (measurable_nrm.div_const _)
  have hmR : Measurable R := (code_meas _ _ _ _ _ _ _ hp).comp (measurable_nrm.div_const _)
  have hL (x) : L x ∈ Icc (0:ℝ) 1 := innerFail_box _ hk _ _ _ _
  have hR (g) : R g ∈ Icc (0:ℝ) 1 := code_box _ _ _ _ _ hk' hb' hp _
  have hc (x : Fin n → ℝ) (g : Fin p → ℝ) :
      (∫ C, blockError α k β A B τ ε x g C ∂codeMeas p M) = 1-(1-L x)*(1-R g) := by
    let F := outerFail (m := M) A B τ (k*√α) (β*√α) (ε/3) g
    have hu (C) : F C ∈ Icc (0:ℝ) 1 := by
      let w := indexProb (bias A g C) (bulkField τ C) (β*√α) (k*√α)
      obtain ⟨hw,hs,_⟩ := probabilities (bias A g C) (bulkField τ C) hb' (hk'.trans hb')
      have hsum : ∑ i,w i = 1 := hs
      change repeatsOrFar (√B) (ε/3) C w ∈ Icc (0:ℝ) 1
      constructor
      · exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
          split; exact mul_nonneg (hw i) (hw j); exact le_rfl
      · refine le_trans (b := ∑ i, ∑ j, w i * w j)
          (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ?_
        · split; exact le_rfl; exact mul_nonneg (hw i) (hw j)
        simp_rw [← mul_sum,hsum,mul_one]
        exact hsum.le
    have he : (∫ C, F C ∂codeMeas p M) = R g := by
      unfold R codeError
      rw [dite_eq_left hp]
      exact outer_align hp _ _ _ _ _ _ _
    simp_rw [block_formula ha hk hb,raw_align hn hk]
    rw [← he]
    exact int_error (outer_meas ..) hu _
  have hl : leftMean k A B ε n = ∫ x, L x ∂gaussPi n := by
    simp only [leftMean,dite_eq_left hn,L]
  unfold jointError
  unfold M at hc
  simp_rw [hc,int_error hmR hR]
  rw [hl,mul_comm (1-∫ x, L x ∂gaussPi n)]
  simp_rw [show ∀ x, (1-L x)*(1-∫ g, R g ∂gaussPi p) =
    (1-∫ g, R g ∂gaussPi p)*(1-L x) from fun x => mul_comm _ _]
  exact int_error hmL hL _

/-- Distinct-block joint convergence at the optimal parameters, without conditioning
on a fixed root or a good code. The same event controls repeated indices. -/
theorem auxiliary_pair {α γ τ2 β ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hτ : tau2min α γ ≤ τ2) (hb : kstar α γ < β) (he : 0 < ε) (hs : Sizes α n p) :
    Tendsto (fun j => jointError α γ (kstar α γ) β (A0star α γ) (B0star α γ)
      (√τ2) ε (n j) (p j)) atTop (𝓝 0) := by
  have ha : 0 < α := by linarith
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hs.tend
    filter_upwards [hs.ratio.eventually (lt_mem_nhds hα)] with j hj
    have h := (lt_div_iff₀ (by exact_mod_cast (hs.pos j).2 : (0:ℝ) < p j)).mp hj
    rw [one_mul] at h
    exact_mod_cast h.le
  have hu := below_us hα hγ hbelow
  have hl := (left_root_limit hα hγ hu hτ hb he).comp hn
  have hr := (right_root_limit hα hγ hu hτ hb (show 0 < ε/3 by positivity)).comp hs.tend
  have h := ((hl.const_sub 1).mul (hr.const_sub 1)).const_sub 1
  rw [sub_zero,mul_one,sub_self] at h
  exact h.congr fun j => (joint_formula (hs.pos j).1 (hs.pos j).2 ha
    (hier_opt hα hγ).2.2.2.1 hb γ _ _ _ _).symm
end GaussianComparison.Limit.Replica
