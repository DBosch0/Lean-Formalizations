import GaussianComparison.W2.MollifyP
import GaussianComparison.Annealed.VarC1

/-! Row variances with a pointwise gradient bound. No continuity of the gradient is needed. -/
open Finset MeasureTheory ProbabilityTheory Filter Topology
open GaussianComparison.Bridge
open GaussianComparison.Est (Consts)
namespace GaussianComparison.Annealed
noncomputable section
set_option maxHeartbeats 900000
variable {K : Type*} [Fintype K] [DecidableEq K]
local notation "EK" => EuclideanSpace ℝ K

private lemma variance_closed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g y : Ω → ℝ} {x : ℕ → Ω → ℝ} {B : ℝ} (hg : MemLp g 2 μ)
    (hx : ∀ j, MemLp (x j) 2 μ ∧ variance (x j) μ ≤ B)
    (hd : ∀ j w, |x j w| ≤ g w) (ht : ∀ w, Tendsto (fun j => x j w) atTop (𝓝 (y w))) :
    MemLp y 2 μ ∧ variance y μ ≤ B := by
  have hy : MemLp y 2 μ := by
    refine hg.of_le (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hx j).1.aestronglyMeasurable) (ae_of_all _ ht)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (le_of_tendsto (ht w).abs (Eventually.of_forall fun j => hd j w)).trans (le_abs_self _)
  have he := tendsto_integral_of_dominated_convergence g (F := x)
    (fun j => (hx j).1.aestronglyMeasurable) (hg.integrable (by norm_num))
    (fun j => ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hd j w) (ae_of_all _ ht)
  have hs := tendsto_integral_of_dominated_convergence (fun w => g w ^ 2)
    (F := fun j w => x j w ^ 2) (fun j => (hx j).1.integrable_sq.aestronglyMeasurable)
    hg.integrable_sq (fun j => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (x j w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd j w) 2)
    (ae_of_all _ fun w => (ht w).pow 2)
  refine ⟨hy, ?_⟩
  rw [variance_eq_sub hy]
  exact le_of_tendsto (hs.sub (he.pow 2)) (Eventually.of_forall fun j => by
    have := (hx j).2
    rw [variance_eq_sub (hx j).1] at this
    exact this)

private lemma variance_rows {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ι → EK) (b : ℝ → ℝ)
    (hv : ∀ ψ : EK → ℝ, ContDiff ℝ 1 ψ → ∀ C, LinGrad ψ C →
      MemLp (fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (X w i)) 2 μ ∧
        variance (fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (X w i)) μ ≤ b C)
    {φ : EK → ℝ} (hφ : Differentiable ℝ φ) {L : ℝ} (hg : LinGrad φ L) :
    MemLp (fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, φ (X w i)) 2 μ ∧
      variance (fun w => (Fintype.card ι : ℝ)⁻¹ * ∑ i, φ (X w i)) μ ≤ b (4 * L) := by
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (hg 0)
  have hp : IsPLip φ L 1 := by
    intro x y
    let S := Metric.closedBall (0 : EK) (‖x‖ + ‖y‖)
    have hx : x ∈ S := by simp [S]
    have hy : y ∈ S := by simp [S]
    rw [← Real.norm_eq_abs]
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := S) (𝕜 := ℝ) (f := φ) (fun z _ => hφ z) (fun z hz => ?_)
      (convex_closedBall _ _) hy hx
    unfold S at hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (hg z).trans (mul_le_mul_of_nonneg_left (by linarith) hL)
  let d := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hd (j) : 0 < d j := by unfold d; positivity
  have hd1 (j) : d j ≤ 1 := by unfold d; exact div_le_self zero_le_one (by simp)
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hgrad (j) : LinGrad (molF φ (d j)) (4*L) := by
    intro y
    have hC : 0 ≤ L * (1 + 2 * ‖y‖ + 3) := by positivity
    refine (norm_fderiv_le_of_lip' ℝ hC ?_).trans (by nlinarith [mul_nonneg hL (norm_nonneg y)])
    filter_upwards [Metric.ball_mem_nhds y one_pos] with x hx
    rw [Real.norm_eq_abs]
    refine (molF_plip (hd j) hL zero_le_one hp x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := norm_le_norm_add_norm_sub' x y
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact mul_le_mul_of_nonneg_left (by linarith [hd1 j]) hL
  let ψ := fun z : EK => 1 + ‖z‖ ^ 2
  have hs : LinGrad ψ 2 := by
    intro y
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds y one_pos] with x hx
    have := norm_le_norm_add_norm_sub' x y
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hxy := abs_norm_sub_norm_le x y
    simp only [ψ, add_sub_add_left_eq_sub, Real.norm_eq_abs, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    gcongr
    linarith
  have hm := (hv ψ (contDiff_const.add (contDiff_id.norm_sq ℝ)) 2 hs).1
  let C := |φ 0| + 6*L
  have hub (j : ℕ) (z : EK) : |molF φ (d j) z| ≤ C * ψ z := by
    have h1 := molF_approxP (hd j) hL zero_le_one hp z
    have h2 := hp z 0
    rw [norm_zero, add_zero, sub_zero] at h2
    have h3 := abs_sub_abs_le_abs_sub (molF φ (d j) z) (φ z)
    have h4 := abs_sub_abs_le_abs_sub (φ z) (φ 0)
    have h5 : L * d j * (1 + 2 * ‖z‖ + d j) ≤ L * 1 * (1 + 2 * ‖z‖ + 1) := by
      have := hd j; gcongr <;> exact hd1 j
    unfold C ψ
    nlinarith [mul_nonneg hL (sq_nonneg (‖z‖ - 1)), mul_nonneg (abs_nonneg (φ 0)) (sq_nonneg ‖z‖),
      mul_nonneg hL (sq_nonneg ‖z‖)]
  refine variance_closed (hm.const_mul C)
    (fun j => hv _ (contDiff_molFC (hd j) hφ.continuous) _ (hgrad j)) ?_ ?_
  · intro j w
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹), mul_left_comm C, mul_sum]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hub j _)) (by positivity)
  · intro w
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (show Tendsto (fun j => L*d j*(1+2*‖X w i‖+d j)) atTop (𝓝 0) from by
        simpa using (ht.const_mul L).mul (ht.const_add (1+2*‖X w i‖)))
    rw [Real.norm_eq_abs]
    exact molF_approxP (hd j) hL zero_le_one hp _
set_option maxSynthPendingDepth 3
open Matrix RealInnerProductSpace GaussianComparison.Gauss WithLp
-- Instances
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
theorem var_rowAvgL_diff
    {φ : EK → ℝ} (hφ : Differentiable ℝ φ)
    {N : ℕ} {Λ : Type*} [Fintype Λ]
    {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
    [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
    [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
    [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
    {Q : Consts ι κ} {FL : RowSide EL K} {FR : RowSide ER K}
    (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]
    (h : RowMom FL FR PL PR aL aR) {Cφ : ℝ} (hg : LinGrad φ Cφ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MemLp (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
        nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) ((F.m p.1).X (Frozen.Core.thS s p.2)))) 2 (PA ι κ PL PR N) ∧
      variance (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
          nR⁻¹ * ∑ i, φ (rowL (Sum.inl i) ((F.m p.1).X (Frozen.Core.thS s p.2)))) (PA ι κ PL PR N) ≤
        (2 * (KCg F (Real.sqrt 2 * (4 * Cφ)) * MV PL PR F aL aR 2) +
          2 * (KCw PL PR Q (Real.sqrt 2 * (4 * Cφ)) Cξ * MV PL PR F aL aR 1)) / nR :=
  variance_rows (K := K) (μ := PA ι κ PL PR N)
    (fun p i => rowL (Sum.inl i) ((F.m p.1).X (Frozen.Core.thS s p.2)))
    (fun Cφ => (2 * (KCg F (Real.sqrt 2 * Cφ) * MV PL PR F aL aR 2) +
          2 * (KCw PL PR Q (Real.sqrt 2 * Cφ) Cξ * MV PL PR F aL aR 1)) / nR)
    (fun _ hψ _ hC => var_rowAvgL_ann hψ F hL hR PL PR h hC hs) hφ hg

theorem var_rowAvgR_diff
    {φ : EK → ℝ} (hφ : Differentiable ℝ φ)
    {N : ℕ} {Λ : Type*} [Fintype Λ]
    {EL ER : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [MeasurableSpace EL]
    [BorelSpace EL] [SecondCountableTopology EL] [CompleteSpace EL]
    [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [MeasurableSpace ER]
    [BorelSpace ER] [SecondCountableTopology ER] [CompleteSpace ER]
    {Q : Consts ι κ} {FL : RowSide EL K} {FR : RowSide ER K}
    (F : IIDFam Q FL FR Λ N) {Cξ : ℝ} (hL : RowC1 FL Cξ) (hR : RowC1 FR Cξ)
    {aL : EL → ℝ} {aR : ER → ℝ} (PL : Measure EL) (PR : Measure ER) [IsGaussian PL] [IsGaussian PR]
    (h : RowMom FL FR PL PR aL aR) {Cφ : ℝ} (hg : LinGrad φ Cφ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MemLp (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
        pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) ((F.m p.1).X (Frozen.Core.thS s p.2)))) 2 (PA ι κ PL PR N) ∧
      variance (fun p : ((ι → EL) × (κ → ER)) × (Fin (N + 1) → ℝ) =>
          pR⁻¹ * ∑ j, φ (rowL (Sum.inr j) ((F.m p.1).X (Frozen.Core.thS s p.2)))) (PA ι κ PL PR N) ≤
        (2 * (KCg F (Real.sqrt (2 * Q.α * max 1 Q.α) * (4 * Cφ)) * MV PL PR F aL aR 2) +
          2 * (KCw PL PR Q (Real.sqrt (2 * Q.α * max 1 Q.α) * (4 * Cφ)) Cξ * MV PL PR F aL aR 1)) / nR :=
  variance_rows (K := K) (μ := PA ι κ PL PR N)
    (fun p i => rowL (Sum.inr i) ((F.m p.1).X (Frozen.Core.thS s p.2)))
    (fun Cφ => (2 * (KCg F (Real.sqrt (2 * Q.α * max 1 Q.α) * Cφ) * MV PL PR F aL aR 2) +
          2 * (KCw PL PR Q (Real.sqrt (2 * Q.α * max 1 Q.α) * Cφ) Cξ * MV PL PR F aL aR 1)) / nR)
    (fun _ hψ _ hC => var_rowAvgR_ann hψ F hL hR PL PR h hC hs) hφ hg

end
end GaussianComparison.Annealed
