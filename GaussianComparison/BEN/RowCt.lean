import GaussianComparison.BEN.RowSource
import GaussianComparison.Convex.GenLossCt

/-! Source-free limits for strongly convex regularisers and labelled losses. -/
open MeasureTheory RealInnerProductSpace Filter Topology ProbabilityTheory Set
open GaussianComparison.Bridge GaussianComparison.Gauss GaussianComparison.BENP
open scoped ENNReal NNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace GaussianComparison.BENRow

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y]

open GaussianComparison.Legendre
section Dynamics
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "Ew" => EuclideanSpace ℝ κ
section Grad
variable {X : ι → κ → ℝ} {s A μ L : ℝ} {lp : ι → ℝ → ℝ} {r' : ℝ → ℝ} (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s) (hA : 0 ≤ A)

lemma dualV_contDiffRows (hl : ∀ i, ContDiff ℝ 1 (lp i)) : ContDiff ℝ 1 (dualVRows X lp ξ) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hp : ∀ j : κ, ContDiff ℝ 1 fun w : Ew => w j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact (hl i).comp ((ContDiff.sum fun j _ => contDiff_const.mul (hp j)).sub contDiff_const)

lemma gradF_contDiffRows (hl : ∀ i, ContDiff ℝ 1 (lp i)) (hr : ContDiff ℝ 1 r') : ContDiff ℝ 1 (gradFRows X lp r' ξ) := by
  refine contDiff_euclidean.2 fun j => ?_
  have hp : ∀ j : κ, ContDiff ℝ 1 fun w : Ew => w j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hv : ∀ i : ι, ContDiff ℝ 1 fun w : Ew => dualVRows X lp ξ w i := fun i =>
    contDiff_euclidean.1 (dualV_contDiffRows ξ hl) i
  exact (ContDiff.sum fun i _ => contDiff_const.mul (hv i)).add (hr.comp (hp j))

end Grad

structure IsGFRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (γ : ℝ → Ew) : Prop where
  zero : γ 0 = 0
  flow : ∀ t, HasDerivAt γ (-gradFRows X lp r' ξ (γ t)) t

/-- The path `(w, v, v, −w)` of a curve. -/
noncomputable def gfPathRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -gradFRows X lp r' ξ (γ t) j, fun i t => dualVRows X lp ξ (γ t) i, fun i t => dualVRows X lp ξ (γ t) i,
    fun j t => -γ t j⟩

/-- The derivatives of the path. -/
noncomputable def gfDRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -(fderiv ℝ (gradFRows X lp r' ξ) (γ t) (-gradFRows X lp r' ξ (γ t))) j,
    fun i t => (fderiv ℝ (dualVRows X lp ξ) (γ t) (-gradFRows X lp r' ξ (γ t))) i,
    fun i t => (fderiv ℝ (dualVRows X lp ξ) (γ t) (-gradFRows X lp r' ξ (γ t))) i,
    fun j t => gradFRows X lp r' ξ (γ t) j⟩

variable [Nonempty ι]
section GF

variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L : ℝ} {ψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ} (H : ∀ i, PsiHyp (ψ i) A κ' B₃ B₄)
  (hlp : ∀ i u, iteratedDeriv 1 (ψ i) (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')

include H hlp hs hX hL hr in
lemma neg_lipRows : LipschitzWith (A * s ^ 2 + L).toNNReal fun w => -gradFRows X lp r' ξ w := by
  have hA := (H (Classical.arbitrary ι)).hA.le
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
    show -gradFRows X lp r' ξ w - -gradFRows X lp r' ξ w' = -(gradFRows X lp r' ξ w - gradFRows X lp r' ξ w') by abel, norm_neg]
  exact gradF_lipRows ξ hs hX hA hL (fun i => (H i).lp_lip (hlp i)) hr w w'

include H hlp hs hX hL hr hr1 in
/-- **The gradient flow exists, globally.** -/
theorem gf_existsRows : ∃ γ, IsGFRows X lp r' ξ γ := by
  obtain ⟨γ, h0, h⟩ := flow_exists (neg_lipRows H hlp ξ hs hX hL hr)
    (gradF_contDiffRows ξ (fun i => (H i).lp_contDiff (hlp i)) hr1).neg 0
  exact ⟨γ, h0, h⟩

include H hlp hs hX hL hr in
/-- **It is unique.** -/
theorem gf_uniqueRows {γ γ' : ℝ → Ew} (h : IsGFRows X lp r' ξ γ) (h' : IsGFRows X lp r' ξ γ') (T : ℝ) :
    EqOn γ γ' (Icc 0 T) :=
  flow_unique (neg_lipRows H hlp ξ hs hX hL hr)
    (fun t _ => (h.flow t).continuousAt.continuousWithinAt) (fun t _ => (h.flow t).hasDerivWithinAt)
    (fun t _ => (h'.flow t).continuousAt.continuousWithinAt) (fun t _ => (h'.flow t).hasDerivWithinAt)
    (h.zero.trans h'.zero.symm)

variable {γ : ℝ → EuclideanSpace ℝ κ} (hγ : IsGFRows X lp r' ξ γ)
include hγ

omit [Nonempty ι] in
lemma IsGFRows.cont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ.flow t).continuousAt

include H hlp hr1 in
/-- **The path of the flow is smooth.** -/
theorem gf_smoothRows : Smooth (gfPathRows X lp r' ξ γ) (gfDRows X lp r' ξ γ) := by
  have cF := gradF_contDiffRows (X := X) ξ (fun i => (H i).lp_contDiff (hlp i)) hr1
  have cV := dualV_contDiffRows (X := X) ξ (fun i => (H i).lp_contDiff (hlp i))
  have hc := IsGFRows.cont ξ hγ
  have dF : ∀ t, HasDerivAt (fun t => gradFRows X lp r' ξ (γ t))
      (fderiv ℝ (gradFRows X lp r' ξ) (γ t) (-gradFRows X lp r' ξ (γ t))) t := fun t =>
    ((cF.differentiable (by norm_num)) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ.flow t)
  have dV : ∀ t, HasDerivAt (fun t => dualVRows X lp ξ (γ t))
      (fderiv ℝ (dualVRows X lp ξ) (γ t) (-gradFRows X lp r' ξ (γ t))) t := fun t =>
    ((cV.differentiable (by norm_num)) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ.flow t)
  have k1 : Continuous fun t => fderiv ℝ (gradFRows X lp r' ξ) (γ t) (-gradFRows X lp r' ξ (γ t)) :=
    ((cF.continuous_fderiv (by norm_num)).comp hc).clm_apply (cF.continuous.comp hc).neg
  have k2 : Continuous fun t => fderiv ℝ (dualVRows X lp ξ) (γ t) (-gradFRows X lp r' ξ (γ t)) :=
    ((cV.continuous_fderiv (by norm_num)).comp hc).clm_apply (cF.continuous.comp hc).neg
  have co : ∀ {τ : Type _} [Fintype τ] (j : τ), Continuous fun x : EuclideanSpace ℝ τ => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have coi : ∀ (j : ι), Continuous fun x : EuclideanSpace ℝ ι => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact ⟨fun j t => (hasDerivAt_coord (dF t) j).neg, fun i t => hasDerivAt_coord (dV t) i,
    fun i t => hasDerivAt_coord (dV t) i,
    fun j t => (hasDerivAt_coord (hγ.flow t) j).neg.congr_deriv (by simp [gfDRows]),
    fun j => ((co j).comp k1).neg, fun i => (coi i).comp k2, fun i => (coi i).comp k2,
    fun j => (co j).comp (cF.continuous.comp hc)⟩

include H hlp hr1 in
/-- `∫₀ᵗ w' = w`. -/
lemma gf_wRows (j : κ) (t : ℝ) : (gfPathRows X lp r' ξ γ).w j t = γ t j := by
  have hc := cont_of_deriv ((gf_smoothRows H hlp ξ hr1 hγ).a j)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => (hasDerivAt_coord (hγ.flow s) j).congr_deriv (show _ = (gfPathRows X lp r' ξ γ).a j s from rfl))
    (hc.intervalIntegrable _ _)
  show ∫ s in (0:ℝ)..t, (gfPathRows X lp r' ξ γ).a j s = _
  rw [h, hγ.zero]; simp

include H hlp hr1 in
/-- **The path of the gradient flow solves the system of the principle.** -/
theorem gf_flowRows {T : ℝ} (hT : 0 < T) :
    Flow X (fun i v => iteratedDeriv 1 (ψ i) v + ξ i) r' T (gfPathRows X lp r' ξ γ) where
  adm := (gf_smoothRows H hlp ξ hr1 hγ).adm hT
  dual t _ i := by
    simp_rw [gf_wRows H hlp ξ hr1 hγ]
    show iteratedDeriv 1 (ψ i) (lp i (∑ j, X i j * γ t j - ξ i)) + ξ i = _
    rw [hlp]; ring
  grad t _ j := by
    rw [gf_wRows H hlp ξ hr1 hγ]
    show -(∑ i, X i j * dualVRows X lp ξ (γ t) i + r' (γ t j)) = -(∑ i, X i j * dualVRows X lp ξ (γ t) i) - r' (γ t j)
    ring
  v12 := rfl
  ρw j t := by rw [gf_wRows H hlp ξ hr1 hγ]; rfl

include H hlp hs hX hμ hL hr hr1 in
/-- **The regularity bound**: `D`-norm `≤ T(T²(As²+L)² + 2(As)² + 1)‖∇Φ(0)‖²`. -/
theorem gf_dsqRows {T : ℝ} (hT : 0 < T) : dsq T (gfDRows X lp r' ξ γ) ≤
    T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1) * ‖gradFRows X lp r' ξ 0‖ ^ 2 := by
  have hA := (H (Classical.arbitrary ι)).hA.le
  have hsm := gf_smoothRows H hlp ξ hr1 hγ
  set B := ‖gradFRows X lp r' ξ 0‖
  have hsp : ∀ t ∈ Icc 0 T, ‖gradFRows X lp r' ξ (γ t)‖ ≤ B := fun t ht => by
    have := gf_speed (gradF_monoRows (X := X) ξ hμ (fun i => (H i).lp_mono (hlp i)) hr) (IsGFRows.cont ξ hγ).continuousOn
      (fun t _ => (hγ.flow t).hasDerivWithinAt) ht.1
    rwa [hγ.zero] at this
  -- `∫ ‖x(t)‖² ≤ T (c B)²`
  have key : ∀ {τ : Type _} [Fintype τ] (x : ℝ → EuclideanSpace ℝ τ) (f : τ → ℝ → ℝ) (c : ℝ), 0 ≤ c →
      (∀ j, Continuous (f j)) → (∀ t, ∑ j, f j t ^ 2 = ‖x t‖ ^ 2) →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ c * ‖gradFRows X lp r' ξ (γ t)‖) →
      ∑ j, ∫ t in (0:ℝ)..T, f j t * f j t ≤ T * (c * B) ^ 2 := by
    intro τ _ x f c hc hf he hb
    have hi : ∀ j, IntervalIntegrable (fun t => f j t * f j t) volume 0 T := fun j =>
      ((hf j).mul (hf j)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
    have : ∫ t in (0:ℝ)..T, ∑ j, f j t * f j t ≤ ∫ t in (0:ℝ)..T, (c * B) ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_finsetSum _ fun j _ => (hf j).mul (hf j)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      have e : ∑ j, f j t * f j t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hb t ht).trans (mul_le_mul_of_nonneg_left (hsp t ht) hc)) 2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have key' : ∀ (x : ℝ → EuclideanSpace ℝ ι) (f : ι → ℝ → ℝ) (c : ℝ), 0 ≤ c →
      (∀ j, Continuous (f j)) → (∀ t, ∑ j, f j t ^ 2 = ‖x t‖ ^ 2) →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ c * ‖gradFRows X lp r' ξ (γ t)‖) →
      ∑ j, ∫ t in (0:ℝ)..T, f j t * f j t ≤ T * (c * B) ^ 2 := by
    intro x f c hc hf he hb
    have hi : ∀ j, IntervalIntegrable (fun t => f j t * f j t) volume 0 T := fun j =>
      ((hf j).mul (hf j)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
    have : ∫ t in (0:ℝ)..T, ∑ j, f j t * f j t ≤ ∫ t in (0:ℝ)..T, (c * B) ^ 2 := by
      refine intervalIntegral.integral_mono_on hT.le
        ((continuous_finsetSum _ fun j _ => (hf j).mul (hf j)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      have e : ∑ j, f j t * f j t = ‖x t‖ ^ 2 := by rw [← he t]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hb t ht).trans (mul_le_mul_of_nonneg_left (hsp t ht) hc)) 2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have fF : ∀ w, ‖fderiv ℝ (gradFRows X lp r' ξ) w‖ ≤ A * s ^ 2 + L := fun w => by
    have hl : LipschitzWith (A * s ^ 2 + L).toNNReal (gradFRows X lp r' ξ) := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact gradF_lipRows ξ hs hX hA hL (fun i => (H i).lp_lip (hlp i)) hr w w'
    have := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := w)
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have fV : ∀ w, ‖fderiv ℝ (dualVRows X lp ξ) w‖ ≤ A * s := fun w => by
    have hl : LipschitzWith (A * s).toNNReal (dualVRows X lp ξ) := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      exact dualV_lipRows ξ hs hX hA (fun i => (H i).lp_lip (hlp i)) w w'
    have := norm_fderiv_le_of_lipschitz ℝ hl (x₀ := w)
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have e1 := key (fun t => fderiv ℝ (gradFRows X lp r' ξ) (γ t) (-gradFRows X lp r' ξ (γ t)))
    (gfDRows X lp r' ξ γ).a (A * s ^ 2 + L) (by positivity) hsm.ca (fun t => by rw [nsq]; simp [gfDRows])
    (fun t _ => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (fF _) (norm_nonneg _))
  have e2 := key' (fun t => fderiv ℝ (dualVRows X lp ξ) (γ t) (-gradFRows X lp r' ξ (γ t)))
    (gfDRows X lp r' ξ γ).v2 (A * s) (by positivity) hsm.cv2 (fun t => by rw [nsq]; simp [gfDRows])
    (fun t _ => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (fV _) (norm_nonneg _))
  have e4 := key (fun t => gradFRows X lp r' ξ (γ t)) (gfDRows X lp r' ξ γ).ρ 1 zero_le_one hsm.cρ
    (fun t => by rw [nsq]; simp [gfDRows]) (fun t _ => by rw [one_mul])
  have e3 : ∑ i, ∫ t in (0:ℝ)..T, (gfDRows X lp r' ξ γ).v1 i t * (gfDRows X lp r' ξ γ).v1 i t ≤ T * (A * s * B) ^ 2 := e2
  rw [dsq]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 (sq_nonneg T)) e2) e3) e4).trans
    (le_of_eq (by ring))

end GF

section Bounds
variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L : ℝ} {ψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ} (H : ∀ i, PsiHyp (ψ i) A κ' B₃ B₄)
  (hlp : ∀ i u, iteratedDeriv 1 (ψ i) (lp i u) = u) (ξ : ι → ℝ)

include H hlp in
/-- **The gradient flow exists for every `X`.** -/
theorem gf_exists_allRows (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r') : ∃ γ, IsGFRows X lp r' ξ γ :=
  gf_existsRows H hlp ξ (Real.sqrt_nonneg _) (opB_fro X) hL hr hr1

variable {α m : ℝ} (hs : 0 ≤ s) (hX : OpB X s) (hα : 0 ≤ α) (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ)
  (hξ : ∑ i, lp i (-ξ i) ^ 2 ≤ m * Fintype.card ι)

include H hlp hnp hξ in
private lemma dual0_leRows : ‖dualVRows X lp ξ 0‖ ^ 2 ≤ α * m * Fintype.card κ := by
  rw [nsq]
  simp only [dualVRows, PiLp.toLp_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub]
  exact hξ.trans (by rw [hnp]; exact le_of_eq (by ring))

include H hlp hnp hξ hs hX in
/-- **`‖∇Φ(0)‖² ≤ B₀ p`.** -/
theorem gradF0_leRows : ‖gradFRows X lp r' ξ 0‖ ^ 2 ≤ (2*s^2*(α*m)+2*r' 0 ^2) * Fintype.card κ := by
  set D := gradFRows X lp r' ξ 0
  set v := dualVRows X lp ξ 0
  have hv := dual0_leRows (X := X) H hlp ξ hnp hξ
  set R : EuclideanSpace ℝ κ := WithLp.toLp 2 fun _ => r' 0
  have e : ‖D‖ ^ 2 = BENP.bil X (fun i => v i) (fun j => D j) + ⟪R, D⟫ := by
    rw [nsq, inner_sum, BENP.bil, BENP.swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : D j = ∑ i, X i j * v i + r' 0 := by simp [D, gradFRows, v]
    show D j ^ 2 = D j * ∑ i, X i j * v i + r' 0 * D j
    rw [sq]; nth_rewrite 1 [this]; ring
  have h1 : BENP.bil X (fun i => v i) (fun j => D j) ≤ s * ‖v‖ * ‖D‖ := (le_abs_self _).trans (bil_le hs hX v D)
  have h2 : ⟪R, D⟫ ≤ ‖R‖ * ‖D‖ := real_inner_le_norm _ _
  have hD : ‖D‖ ≤ s * ‖v‖ + ‖R‖ := by
    rcases (norm_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : ‖D‖ * ‖D‖ ≤ (s * ‖v‖ + ‖R‖) * ‖D‖ := by nlinarith
      exact le_of_mul_le_mul_right this h0
  have hR : ‖R‖ ^ 2 = r' 0 ^ 2 * Fintype.card κ := by
    rw [nsq]; simp [R, mul_comm]
  have h3 := pow_le_pow_left₀ (norm_nonneg D) hD 2
  have h4 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * s ^ 2)
  nlinarith [sq_nonneg (s * ‖v‖ - ‖R‖)]

variable (hμ : 0 ≤ μ) (hr : ML r' μ L) {γ : ℝ → EuclideanSpace ℝ κ} (hγ : IsGFRows X lp r' ξ γ)

include H hlp hμ hr hγ in
/-- `|w(t)| ≤ T‖∇Φ(0)‖`. -/
lemma gf_norm_leRows {T t : ℝ} (ht : t ∈ Icc 0 T) : ‖γ t‖ ≤ T * ‖gradFRows X lp r' ξ 0‖ := by
  have hsp : ∀ u ∈ Ico (0:ℝ) t, ‖-gradFRows X lp r' ξ (γ u)‖ ≤ ‖gradFRows X lp r' ξ 0‖ := fun u hu => by
    have := gf_speed (gradF_monoRows (X := X) ξ hμ (fun i => (H i).lp_mono (hlp i)) hr) (IsGFRows.cont ξ hγ).continuousOn
      (fun t _ => (hγ.flow t).hasDerivWithinAt) hu.1
    rwa [hγ.zero, ← norm_neg (gradFRows X lp r' ξ (γ u))] at this
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (hγ.flow u).hasDerivWithinAt) hsp t (right_mem_Icc.2 ht.1)
  rw [hγ.zero, sub_zero, sub_zero, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))

include H hlp hμ hr hγ hs hX hnp hξ in
/-- **`|w(t)|² ≤ T²B₀ p`.** -/
theorem gf_sq_leRows {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, γ t j ^ 2 ≤ T ^ 2 * (2*s^2*(α*m)+2*r' 0 ^2) * Fintype.card κ := by
  rw [← nsq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (gf_norm_leRows H hlp ξ hμ hr hγ ht) 2
  rw [mul_pow] at h
  have := mul_le_mul_of_nonneg_left (gradF0_leRows (r' := r') H hlp ξ hs hX hnp hξ) (sq_nonneg T)
  linarith

include H hlp hμ hr hγ hs hX hnp hξ in
/-- **`|v(t)|² ≤ B₁ p`.** -/
theorem gf_v_sq_leRows {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i, dualVRows X lp ξ (γ t) i ^ 2 ≤ (2 * (α*m) + 2 * (A*s)^2 * (T^2 * (2*s^2*(α*m)+2*r' 0 ^2))) * Fintype.card κ := by
  have hw := gf_sq_leRows H hlp ξ hs hX hnp hξ hμ hr hγ ht
  rw [← nsq] at hw ⊢
  have h0 := dual0_leRows (X := X) H hlp ξ hnp hξ
  have h1 := dualV_lipRows ξ hs hX (H (Classical.arbitrary ι)).hA.le (fun i => (H i).lp_lip (hlp i)) (γ t) 0
  rw [sub_zero] at h1
  set v := dualVRows X lp ξ (γ t)
  set v0 := dualVRows X lp ξ 0
  have h2 : ‖v‖ ≤ A * s * ‖γ t‖ + ‖v0‖ := (norm_le_norm_sub_add v v0).trans (by linarith)
  have h3 := pow_le_pow_left₀ (norm_nonneg v) h2 2
  have h4 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * (A * s) ^ 2)
  nlinarith [sq_nonneg (A * s * ‖γ t‖ - ‖v0‖)]


end Bounds
end Dynamics

namespace GalFamGen
variable {ψ : Y → ℝ → ℝ} {r' : ℝ → ℝ} {T α : ℝ} {PL : Measure Y} [IsProbabilityMeasure PL] {N M : ℕ → ℕ}
  (D : GalFamGen ψ r' T α PL N M)

theorem convL (hM : Tendsto M atTop atTop) (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL) (K : ℕ) :
    RowConv (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (D.yL K) (D.νL K) := by
  intro f C hf hC hb t ht
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hS := (D.S K).seqHyp (D.H K) (D.h4L K) (D.h4R K) (D.Q K) (D.same K) (0:Y) () (D.card_tendsto hM)
  have h := (seq_joint_weak hS).2 hm4 (fun q => f q.2) C
    (hf.comp continuous_snd) hC (fun q => (hb q.2).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖q.1‖]) hC)) t ht
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr fun n => ?_
  set S' := (D.S K).transfer (D.Q K n) (D.same K n)
  set H' := (D.H K).transfer (D.same K n)
  let Z : ((Fin (N n) → Y) × (Fin (M n) → Unit)) ×
      (Fin (NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1)) + 1) → ℝ) → ℝ :=
    fun ω => avg fun i => f (rowL (Sum.inl i) (sad S' H' ω))
  have hZ : Continuous Z := by
    have h1 : ∀ j, Continuous fun ω => f (rowL (Sum.inl j) (sad S' H' ω)) := fun j =>
      hf.comp ((rowL (Sum.inl j)).continuous.comp (GalFam.continuous_sad S' H'))
    exact continuous_avg h1
  have htr := transfer PL hZ (fun ω => by simp only [Z, sad_inv]) (∫ y, f y ∂(D.νL K)) t
  have hl : Pc (Fin (N n)) (Fin (M n)) PL {ω | t ≤ |avg (fun j => f (D.yL K n ω j)) - ∫ y, f y ∂(D.νL K)|} =
    Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n
      {ω | t ≤ |Z ω - ∫ y, f y ∂(D.νL K)|} := htr
  show (_ : ENNReal).toReal = (_ : Measure _).real _
  rw [measureReal_def, hl]
  refine congrArg (fun B => ENNReal.toReal ((Pn (ι := fun n => Fin (N n)) (κ := fun n => Fin (M n))
      (N := fun n => NC (Fin (N n)) (Fin (M n)) (Fin (K + 1) ⊕ Fin (K + 1))) PL (Measure.dirac ()) n) B)) ?_
  ext ω
  have e1 := integral_empJ (F := (D.S K).seqFam (D.H K) (D.Q K) (D.same K) (0:Y) ()) n ω
    (f := fun q => f q.2) (hf.measurable.comp measurable_snd)
  have e2 : ∫ q, f q.2 ∂(jointLaw ((D.FL K).withT (D.S K).tL) (D.S K).QR PL) =
      ∫ y, f y ∂(D.νL K) := by
    rw [νL, ← jointLaw_snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  simp only [Set.mem_setOf_eq]
  rw [e1]
  refine iff_of_eq (congrArg₂ (fun u v : ℝ => t ≤ |u - v|) rfl e2)


end GalFamGen
/-- **The conclusions of `thm:ben-ct`**, for trajectories `w_j, v_i ∈ L²(0, T)` and endpoints `w_j(T)`. -/
structure CtConclRows {ψ : Y → ℝ → ℝ} {r' : ℝ → ℝ} {T α : ℝ} {PL : Measure Y} [IsProbabilityMeasure PL] {N M : ℕ → ℕ} (hT : 0 < T)
    (D : GalFamGen ψ r' T α PL N M) (w : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → Fin (M n) → L2T T)
    (v : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → Fin (N n) → L2T T)
    (wT : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → Fin (M n) → ℝ) : Prop where
  /-- `p⁻¹ w(t)·w(t')` in `L²((0,T)²)`. -/
  corrW : ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω => avg fun j => tens (μT T) (w n ω j) (w n ω j))
    (fun K => bilLim (tens (μT T)) (rdW hT) (D.S K).QR) ℓ
  /-- `n⁻¹ v(t)·v(t')` in `L²((0,T)²)`. -/
  corrV : ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω => avg fun i => tens (μT T) (v n ω i) (v n ω i))
    (fun K => bilLim (tens (μT T)) (rdV hT) (D.S K).QL) ℓ
  /-- `p⁻¹ |w(T)|²`. -/
  terminal : ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL) (fun n ω => avg fun j => wT n ω j * wT n ω j)
    (fun K => bilLim (ContinuousLinearMap.mul ℝ ℝ) (rdT T) (D.S K).QR) ℓ
  /-- The empirical law of the trajectories `w_j`. -/
  lawW : ∀ (Θ : L2T T → ℝ) (C : ℝ), 0 ≤ C → PLip Θ C → ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL)
    (fun n ω => avg fun j => Θ (w n ω j)) (fun K => ∫ y, Θ (rdW hT y) ∂(D.νR K)) ℓ
  /-- The empirical law of the trajectories `v_i`. -/
  lawV : ∀ (Θ : L2T T → ℝ) (C : ℝ), 0 ≤ C → PLip Θ C → ∃ ℓ, CtLim (fun n => Pc (Fin (N n)) (Fin (M n)) PL)
    (fun n ω => avg fun i => Θ (v n ω i)) (fun K => ∫ y, Θ (rdV hT y) ∂(D.νL K)) ℓ

theorem GalFamGen.ct {ψ ℓ : Y → ℝ → ℝ} {r' : ℝ → ℝ} {T α A κ' B₃ B₄ μ L : ℝ} {PL : Measure Y} [IsProbabilityMeasure PL]
    {N M : ℕ → ℕ} (D : GalFamGen ψ r' T α PL N M) (hM : Tendsto M atTop atTop) (hT : 0 < T)
    (H : ∀ y, PsiHyp (ψ y) A κ' B₃ B₄)
    (hlp : ∀ y u, iteratedDeriv 1 (ψ y) (iteratedDeriv 1 (ℓ y) u) = u)
    (hcont : Continuous fun y => iteratedDeriv 1 (ℓ y) 0)
    (hgp4 : Integrable (fun y => (iteratedDeriv 1 (ℓ y) 0) ^ 4) PL) (hμ : 0 < μ) (hL : 0 < L)
    (hψ : ∀ y, ML (iteratedDeriv 1 (ψ y)) μ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
    (hm4 : Integrable (fun ξ : Y => ‖ξ‖ ^ 4) PL)
    (γ : ∀ n, ΩcY (Fin (N n)) (Fin (M n)) Y → ℝ → EuclideanSpace ℝ (Fin (M n)))
    (hγ : ∀ n ω, IsGFRows (Xm ω) (fun i => iteratedDeriv 1 (ℓ (ω.1 i))) r' (fun _ => 0) (γ n ω)) :
    CtConclRows hT D (fun n ω => trW hT (IsGFRows.cont (fun _ => 0) (hγ n ω)))
      (fun n ω => trW hT ((dualV_contDiffRows (X := Xm ω) (fun _ => 0) (fun i => (H (ω.1 i)).lp_contDiff (hlp (ω.1 i)))).continuous.comp
        (IsGFRows.cont (fun _ => 0) (hγ n ω)))) (fun n ω j => γ n ω T j) := by
  haveI : ∀ n, Nonempty (Fin (N n)) := fun n => ⟨⟨0, D.N_pos n⟩⟩
  haveI : ∀ n, Nonempty (Fin (M n)) := fun n => ⟨⟨0, D.M_pos n⟩⟩
  have hα := D.α_pos
  set s : ℝ := √α + 2
  have hs : 0 ≤ s := by positivity
  set m : ℝ := (∫ ξ, (iteratedDeriv 1 (ℓ ξ) 0) ^ 2 ∂PL) + 1
  have hm : 0 ≤ m := add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one
  have hA := (H 0).hA
  have hV0 : 0 ≤ α * m := by positivity
  set B₀ : ℝ := (2*s^2*(α*m)+2*r' 0 ^2)
  have hB₀ : 0 ≤ B₀ := by simp only [B₀]; positivity
  set B₁ : ℝ := 2 * (α*m) + 2 * (A*s)^2 * (T^2 * B₀)
  set cd : ℝ := T * (T ^ 2 * (A * s ^ 2 + L) ^ 2 + 2 * (A * s) ^ 2 + 1)
  have hcd : 0 ≤ cd := by positivity
  set dK : ℕ → ℝ := fun K => T ^ 2 * (cd * B₀) / ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1))
  have hden : ∀ K : ℕ, ((K:ℝ) + 1) ≤ (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K => by
    push_cast
    nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hden0 : ∀ K : ℕ, (0:ℝ) < (2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1) := fun K =>
    lt_of_lt_of_le (by positivity) (hden K)
  have hdK : Tendsto dK atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => ((K:ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_atTop_mono hden h1).const_div_atTop _
  set c1 : ℝ := 2 * ((L + s) ^ 2 / μ ^ 2) + 2
  set c2 : ℝ := (L + s) ^ 2 / (2 * μ)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  set G : ∀ n, Set (ΩcY (Fin (N n)) (Fin (M n)) Y) := fun n => goodGen α PL ℓ (N n) (M n)
  have hG : Tendsto (fun n => (Pc (Fin (N n)) (Fin (M n)) PL).real (G n)ᶜ) atTop (𝓝 0) := goodGen_tendsto hα D.N_pos D.hNM hM hcont hm4 hgp4
  have hnp : ∀ n, (Fintype.card (Fin (N n)) : ℝ) = α * Fintype.card (Fin (M n)) := fun n => by
    rw [Fintype.card_fin, Fintype.card_fin]; exact D.hNM n
  have hξ : ∀ n, ∀ ω ∈ G n, ∑ i, (iteratedDeriv 1 (ℓ (ω.1 i)) 0) ^ 2 ≤ m * Fintype.card (Fin (N n)) := fun n ω hω => by
    rw [Fintype.card_fin]; exact hω.2.2
  -- the constant `p = α⁻¹ n`
  have hpn : ∀ (n : ℕ) (B : ℝ), B * Fintype.card (Fin (M n)) = B / α * Fintype.card (Fin (N n)) := fun n B => by
    rw [hnp]; field_simp
  -- the Galerkin rate on the good event
  have rate : ∀ K n, ∀ ω ∈ G n,
      (∑ j, ∫ t in (0:ℝ)..T, (wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j) ^ 2 ≤
        c1 * dK K * Fintype.card (Fin (M n))) ∧
      (∑ i, ∫ t in (0:ℝ)..T, (ser T (Rc (D.yL K n ω i)) t - dualVRows (Xm ω) (fun i => iteratedDeriv 1 (ℓ (ω.1 i))) (fun _ => 0) (γ n ω t) i) ^ 2 ≤
        c1 * dK K * Fintype.card (Fin (M n))) ∧
      ∑ j, (wpath T (Ac T (D.yR K n ω j)) T - γ n ω T j) ^ 2 ≤ c2 * dK K * Fintype.card (Fin (M n)) := by
    intro K n ω hω
    have hX : OpB (Xm ω) s := hω.1
    have hsm := gf_smoothRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hr1 (hγ n ω)
    have hfl := gf_flowRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hr1 (hγ n ω) hT
    simp only [add_zero] at hfl
    obtain ⟨g1, g2⟩ := galerkin_rate_path_gen (Kg := K + 1) hμ hL hs hT (by omega) hX (fun i => hψ (ω.1 i)) hr (D.hgR K)
      (D.crit K n ω) hfl hsm
    set z := gfPathRows (Xm ω) (fun i => iteratedDeriv 1 (ℓ (ω.1 i))) r' (fun _ => 0) (γ n ω)
    set d := gfDRows (Xm ω) (fun i => iteratedDeriv 1 (ℓ (ω.1 i))) r' (fun _ => 0) (γ n ω)
    have hD : Dapp (K + 1) T d ≤ dK K * Fintype.card (Fin (M n)) := by
      have e1 := gf_dsqRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hs hX hμ.le hL.le hr hr1 (hγ n ω) hT
      have e2 := mul_le_mul_of_nonneg_left
        (gradF0_leRows (r' := r') (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hs hX (hnp n) (by simpa using hξ n ω hω)) hcd
      have e3 : dsq T d ≤ cd * B₀ * Fintype.card (Fin (M n)) := by
        refine e1.trans (e2.trans (le_of_eq ?_)); ring
      calc Dapp (K + 1) T d = T ^ 2 * dsq T d /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) := rfl
        _ ≤ T ^ 2 * (cd * B₀ * Fintype.card (Fin (M n))) /
            ((2 * ((K + 1 : ℕ) : ℝ) - 1) * (2 * ((K + 1 : ℕ) : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (sq_nonneg T)) (hden0 K).le
        _ = _ := by simp only [dK]; ring
    have b1 : c1 * Dapp (K + 1) T d ≤ c1 * dK K * Fintype.card (Fin (M n)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc1
    have b2 : c2 * Dapp (K + 1) T d ≤ c2 * dK K * Fintype.card (Fin (M n)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hc2
    set zK := cpath T (D.yL K n ω) (D.yR K n ω)
    have hw : ∀ j t, (zK.sub z).w j t = wpath T (Ac T (D.yR K n ω j)) t - γ n ω t j := fun j t => by
      rw [← gf_wRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hr1 (hγ n ω) j t]
      exact int_sub (continuous_ser _ _) (cont_of_deriv (hsm.a j)) 0 t
    have cγ : ∀ j, Continuous fun t => γ n ω t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (IsGFRows.cont (fun _ => 0) (hγ n ω))
    obtain ⟨p1, p2⟩ := int_sq_parts hT (z := zK.sub z)
      (fun j => by rw [show (zK.sub z).w j = _ from funext (hw j)]; exact (continuous_wpath hT _).sub (cγ j))
      (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v2 i)))
      (fun i => (continuous_ser _ _).sub (cont_of_deriv (hsm.v1 i)))
      (fun j => (continuous_ser _ _).sub (cont_of_deriv (hsm.ρ j)))
    refine ⟨?_, ?_, ?_⟩
    · simp only [hw] at p1
      exact p1.trans (g1.trans b1)
    · exact p2.trans (g1.trans b1)
    · have hz : ∀ j, z.w j T = γ n ω T j := fun j => gf_wRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hr1 (hγ n ω) j T
      simp only [hz] at g2
      exact g2.trans b2
  -- the three families of rows
  have cγ : ∀ n ω j, Continuous fun t => γ n ω t j := fun n ω j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (IsGFRows.cont (fun _ => 0) (hγ n ω))
  have cv : ∀ n (ω : ΩcY (Fin (N n)) (Fin (M n)) Y) i, Continuous fun t => dualVRows (Xm ω) (fun i => iteratedDeriv 1 (ℓ (ω.1 i))) (fun _ => 0) (γ n ω t) i :=
    fun n ω i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((dualV_contDiffRows (X := Xm ω) (fun _ => 0) (fun i => (H (ω.1 i)).lp_contDiff (hlp (ω.1 i)))).continuous.comp (IsGFRows.cont (fun _ => 0) (hγ n ω)))
  have RW := readout_limit (fun n => Pc (Fin (N n)) (Fin (M n)) PL) D.yR D.νR (D.convR hM)
    (fun K => rdW (Kg := K + 1) hT) (fun n ω => trW hT (IsGFRows.cont (fun _ => 0) (hγ n ω))) (fun K => c1 * dK K)
    (by simpa using hdK.const_mul c1) (m := T * (T ^ 2 * B₀)) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (rate K n ω hω).1
      exact norm_sub_toLp hT (memW hT _) (memLp_cont hT (cγ n ω j).continuousOn)))
    (fun n ω hω => avg_le _ (by
      have := sum_int_le hT (fun j t => γ n ω t j) (cγ n ω) fun t ht =>
        gf_sq_leRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hs hω.1 (hnp n) (by simpa using hξ n ω hω) hμ.le hr (hγ n ω) ht
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (this.trans (le_of_eq (by ring)))
      exact norm_toLp hT (memLp_cont hT (cγ n ω j).continuousOn)))
  have RV := readout_limit (fun n => Pc (Fin (N n)) (Fin (M n)) PL) D.yL D.νL (D.convL hM hm4)
    (fun K => rdV (Kg := K + 1) hT) (fun n ω => trW hT ((dualV_contDiffRows (X := Xm ω) (fun _ => 0) (fun i => (H (ω.1 i)).lp_contDiff (hlp (ω.1 i)))).continuous.comp (IsGFRows.cont (fun _ => 0) (hγ n ω)))) (fun K => c1 / α * dK K)
    (by simpa using hdK.const_mul (c1 / α)) (m := T * (B₁ / α)) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) ((rate K n ω hω).2.1.trans
        (le_of_eq ((hpn n _).trans (by ring))))
      exact norm_sub_toLp hT (memV hT _) (memLp_cont hT (cv n ω i).continuousOn)))
    (fun n ω hω => avg_le _ (by
      have := sum_int_le hT (fun i t => dualVRows (Xm ω) (fun i => iteratedDeriv 1 (ℓ (ω.1 i))) (fun _ => 0) (γ n ω t) i) (cv n ω) fun t ht =>
        (gf_v_sq_leRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hs hω.1 (hnp n) (by simpa using hξ n ω hω) hμ.le hr (hγ n ω) ht).trans (le_of_eq (hpn n _))
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (le_of_eq (by ring)))
      exact norm_toLp hT (memLp_cont hT (cv n ω i).continuousOn)))
  have RT := readout_limit (V := ℝ) (fun n => Pc (Fin (N n)) (Fin (M n)) PL) D.yR D.νR (D.convR hM)
    (fun K => rdT (Kg := K + 1) T) (fun n ω j => γ n ω T j) (fun K => c2 * dK K)
    (by simpa using hdK.const_mul c2) (m := T ^ 2 * B₀) G hG
    (fun K n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (rate K n ω hω).2.2
      rw [Real.norm_eq_abs, sq_abs]; rfl))
    (fun n ω hω => avg_le _ (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        (gf_sq_leRows (fun i => H (ω.1 i)) (fun i => hlp (ω.1 i)) (fun _ => 0) hs hω.1 (hnp n) (by simpa using hξ n ω hω) hμ.le hr (hγ n ω) (right_mem_Icc.2 hT.le))
      rw [Real.norm_eq_abs, sq_abs]))
  refine ⟨?_, ?_, ?_, RW.1, RV.1⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RW.2 (tens (μT T))
    simp only [D.momR] at h1
    exact ⟨ℓ, h1, h2⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RV.2 (tens (μT T))
    simp only [D.momL] at h1
    exact ⟨ℓ, h1, h2⟩
  · obtain ⟨ℓ, h1, -, h2⟩ := RT.2 (ContinuousLinearMap.mul ℝ ℝ)
    simp only [D.momR] at h1
    exact ⟨ℓ, h1, h2⟩

end GaussianComparison.BENRow

