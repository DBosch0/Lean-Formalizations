import GaussianComparison.MSR.JointLawS
import GaussianComparison.MSR.ChaosJoint
import GaussianComparison.W2.JointQuadratic

/-! Quadratic joint tests on finitely many tagged MSR rows, with their inputs. -/
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

namespace GaussianComparison.MSR

open GaussianComparison.Bridge
open GaussianComparison.Est (Consts)
open W2 (piLaw pi2Law Exch2 ConvP)


private lemma tagged_moment {K : Type*} [Fintype K] [DecidableEq K]
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {σ : ℕ → Type*}
    [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)] [∀ n, DecidableEq (σ n)]
    {Pr : ∀ n, Measure (Ω n)} {y : ∀ n, Ω n → σ n → Ξ × EuclideanSpace ℝ K}
    {J : Measure (Ξ × EuclideanSpace ℝ K)} {P : Measure Ξ} {H : ℝ}
    (R : RowConv Pr y J P H) {j : Ξ → E} (hj : Continuous j)
    (h4 : Integrable (fun x => ‖j x‖ ^ 4) P)
    (hex : ∀ n, W2.Exch (Pr n) fun ω i => toLp 2 (RowConv.rd j (y n ω i)))
    (hi : ∀ n i, Integrable (fun ω => ‖toLp 2 (RowConv.rd j (y n ω i))‖ ^ 2) (Pr n)) (e : ∀ n, σ n) :
    Tendsto (fun n => ∫ ω, ‖toLp 2 (RowConv.rd j (y n ω (e n)))‖ ^ 2 ∂Pr n)
      atTop (𝓝 (∫ x, ‖x‖ ^ 2 ∂(J.map (RowConv.rd j)).map (toLp 2))) := by
  have := R.pr
  let g := fun x : E × EuclideanSpace ℝ K => ‖toLp 2 x‖ ^ 2
  have gc : Continuous g := by unfold g; simp_rw [WithLp.prod_norm_sq_eq_of_L2]; fun_prop
  have hl := R.quad_L1 hj h4 gc zero_le_one (by
    intro x
    unfold g
    rw [abs_of_nonneg (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 1 * (1 + ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)
    linarith)
  rw [integral_map (WithLp.measurable_toLp 2 _).aemeasurable (cont_nsq _).aestronglyMeasurable]
  simp_rw [integral_empM] at hl
  let B := ∫ x, g x ∂J.map (RowConv.rd j)
  let A := fun n ω => (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, g (RowConv.rd j (y n ω i))
  have ha : Tendsto (fun n => ∫ ω, A n ω ∂Pr n) atTop (𝓝 B) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
    have ia : Integrable (A n) (Pr n) := (integrable_finsetSum _ fun i _ => hi n i).const_mul _
    simpa [integral_sub ia (integrable_const B)] using
      (abs_integral_le_integral_abs (μ := Pr n) (f := fun ω => A n ω - B))
  refine ha.congr fun n => ?_
  exact (exch_avg (fun i => (WithLp.measurable_toLp 2 _).comp
    ((RowConv.cont_rd hj).measurable.comp (R.meas n i))) (hex n)
    (h := fun a => ‖a‖ ^ 2) (by fun_prop) (hi n) (e n)).symm

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]
namespace PopProb

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
variable {S : Cols K} (P : PopProb S τ ΞL ΞR)
variable {P}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]

/-- Joint propagation of chaos at the quadratic endpoint. A constant readout drops
the label and requires no moments of the omitted label. -/
theorem chaosJ_quadratic (Z : P.Sizes ι κ) {j : ΞL → E₁} (hj : Continuous j) {j' : ΞR → E₂} (hj' : Continuous j')
    (h4 : Integrable (fun x => ‖j x‖ ^ 4) P.PL) (h4' : Integrable (fun x => ‖j' x‖ ^ 4) P.PR)
    (h2 : Integrable (fun x => ‖j x‖ ^ 2) P.PL) (h2' : Integrable (fun x => ‖j' x‖ ^ 2) P.PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (E₁ × EuclideanSpace ℝ K)) × (PiLp 2 fun _ : Fin m' => WithLp 2 (E₂ × EuclideanSpace ℝ K))) → ℝ)
    (hΦ : Measurable Φ) {C : ℝ} (hC : 0 ≤ C) (hsq : ∀ x, |Φ x| ≤ C * (1 + ‖x‖ ^ 2))
    (hc : ∀ᵐ x ∂(pi2Law (P.limEL j) (P.limER j') m m'), ContinuousAt Φ x) :
    Tendsto (fun n => ∫ q, Φ (toLp 2 (toLp 2 fun i => P.pairEL j q (e n i), toLp 2 fun k => P.pairER j' q (e' n k))) ∂(P.PJ (ι n) (κ n)))
      atTop (𝓝 (∫ x, Φ x ∂(pi2Law (P.limEL j) (P.limER j') m m'))) := by
  have hP : ∀ n, IsProbabilityMeasure (P.PJ (ι n) (κ n)) := fun n => P.PJ_prob
  have := P.pL
  have := P.pR
  have := limEL_prob (P := P) hj
  have := limER_prob (P := P) hj'

  have hy := fun n => measurable_pi_iff.2 fun i => measurable_pairEL (P := P) (κ := κ n) hj (e n i)
  have hz := fun n => measurable_pi_iff.2 fun i => measurable_pairER (P := P) (ι := ι n) hj' (e' n i)
  have hL : ∀ n, W2.Exch (P.PJ (ι n) (κ n)) (P.pairEL j) := fun n σ =>
    map_comp_eq_of_mp (P.mp_permΩ σ 1) (measurable_pi_iff.2 fun i => measurable_pairEL hj i) σ
      fun q => funext fun i => by
        simp only [pairEL, pairJL, pairL, P.rows_perm σ 1 q, Function.comp]; rfl
  have hR : ∀ n, W2.Exch (P.PJ (ι n) (κ n)) (P.pairER j') := fun n σ =>
    map_comp_eq_of_mp (P.mp_permΩ 1 σ) (measurable_pi_iff.2 fun i => measurable_pairER hj' i) σ
      fun q => funext fun i => by
        simp only [pairER, pairJR, pairR, P.rows_perm 1 σ q, Function.comp]; rfl
  have hmy := fun n => tup_sq (P := P.PJ (ι n) (κ n)) (y := fun q i => P.pairEL j q (e n i))
    fun i => (pairEL_sq Z hj h2 n _).1
  have hmz := fun n => tup_sq (P := P.PJ (ι n) (κ n)) (y := fun q i => P.pairER j' q (e' n i))
    fun i => (pairER_sq Z hj' h2' n _).1
  have hi := integrable_sq_limEL Z hj h2
  have hjj := integrable_sq_limER Z hj' h2'
  have hsqc : Continuous fun x : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (E₁ × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (E₂ × EuclideanSpace ℝ K))) => ‖x‖ ^ 2 := by fun_prop
  have h := W2.chaos_quadratic (chaosJ_weak Z hj hj' e he e' he')
    (fun (_ : Unit) x => ‖x‖ ^ 2) (fun _ => hsqc) (fun _ _ => sq_nonneg _)
    (fun _ => integrable_sq_pi2Law _ _ hi hjj m m')
    (fun n _ => (integrable_tup2PM (hy n) (hz n) hsqc).2 (by
      simp_rw [norm_sq_tup2]; exact (hmy n).1.add (hmz n).1))
    (by
      intro _
      change Tendsto _ _ (𝓝 (∫ x, ‖x‖ ^ 2 ∂pi2Law _ _ m m'))
      rw [pi2_sq _ _ hi hjj]
      have hl := fun i => tagged_moment (rowConvL Z ⟨zero_le_one,le_rfl⟩) hj h4 hL
        (fun n k => (pairEL_sq Z hj h2 n k).1) (fun n => e n i)
      have hr := fun i => tagged_moment (rowConvR Z ⟨zero_le_one,le_rfl⟩) hj' h4' hR
        (fun n k => (pairER_sq Z hj' h2' n k).1) (fun n => e' n i)
      refine ((tendsto_finsetSum univ fun j _ => hl j).add
        (tendsto_finsetSum univ fun j _ => hr j)).congr fun n => ?_
      erw [integral_tup2PM (P := P.PJ (ι n) (κ n)) (hy n) (hz n) hsqc]
      simp_rw [norm_sq_tup2]
      rw [integral_add (hmy n).1 (hmz n).1,(hmy n).2,(hmz n).2]
      rfl)
    hΦ hc hC (by simpa using hsq)
  refine h.congr fun n => ?_
  exact integral_map (W2.measurable_tup2 (hy n) (hz n)).aemeasurable hΦ.aestronglyMeasurable

end PopProb
end GaussianComparison.MSR
