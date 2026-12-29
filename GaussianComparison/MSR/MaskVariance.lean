import GaussianComparison.MSR.MaskPoincare
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory
open GaussianComparison.Bridge GaussianComparison.Annealed
open GaussianComparison.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 360000

namespace GaussianComparison.MSR


variable {M : ℕ} {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {S : Cols K} (P : PopProb S τ (Inp M) (Inp M)) (V : KP S)

variable (sL : ι → Pat M) (sR : κ → Pat M)
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS

local notation "W" => (ι → ℝ) × (κ → ℝ)


variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma attachOne {σ : Type*} [Fintype σ] (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : σ → Pat M) :
      MeasurePreserving (fun x : σ → ℝ => fun i => (x i,s i)) (Measure.pi fun _ => ρ)
        (Measure.pi fun i => ρ.prod (Measure.dirac (s i))) :=
    measurePreserving_pi (fun _ => ρ) (fun i => ρ.prod (Measure.dirac (s i)))
      (f := fun i x => (x,s i)) fun i => ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac _).symm⟩

lemma attachPreserving : MeasurePreserving (attachPat sL sR) (PW ι κ μ ν)
    ((Measure.pi fun i => μ.prod (Measure.dirac (sL i))).prod
      (Measure.pi fun j => ν.prod (Measure.dirac (sR j)))) := by
  exact (attachOne μ sL).prod (attachOne ν sR)

local notation "WW" => (ι → Inp M) × (κ → Inp M)
theorem PopProb.maskedVar [Nonempty ι] [Nonempty κ]
    {CpL CpR : ℝ} (hPL : HasPoincare μ CpL) (hPR : HasPoincare ν CpR)
    {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM (fun i => μ.prod (Measure.dirac (sL i))))
    (hR : P.PR = mixM (fun j => ν.prod (Measure.dirac (sR j))))
    {CL CR : ℝ} (hCL : ∀ p, RowFamC1 (P.FL.slice p) CL) (hCR : ∀ p, RowFamC1 (P.FR.slice p) CR)
    (o : WW → Frozen.Obs Sp) (hoc : Continuous fun p : WW × Sp => (o p.1).Φ p.2)
    (hoC : ContDiff ℝ 1 fun p : W × Sp => (o (attachPat sL sR p.1)).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o (attachPat sL sR w')).Φ y) w) ≤
      Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi fun i => μ.prod (Measure.dirac (sL i))).prod (Measure.pi fun j => ν.prod (Measure.dirac (sR j)))))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR) :
    variance (fun w : WW => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) ((Measure.pi fun i => μ.prod (Measure.dirac (sL i))).prod (Measure.pi fun j => ν.prod (Measure.dirac (sR j)))) ≤
      max CpL CpR * (2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 +
        2 * Cξ ^ 2) * P.MwAnn V Q q / nR := by
  let l := fun i => μ.prod (Measure.dirac (sL i))
  let r := fun j => ν.prod (Measure.dirac (sR j))
  have := P.pL
  have := P.pR
  have mp := attachPreserving (μ := μ) (ν := ν) sL sR
  have hFc : Continuous fun x : WW × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) :=
    hoc.comp (continuous_fst.prodMk (P.continuous_Xs V 0))
  have hF2 := P.integrable_F2_fam_ni V l r H hL hR o hoc hC q h1 h00 mNL mNR ⟨le_rfl, zero_le_one⟩
  obtain ⟨iM, bM⟩ := P.integrable_Mw_ni V l r H hL hR q
    (PopProb.m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL)
    (PopProb.m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR)
  have hKf : 0 ≤ 2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2 := by
    positivity
  have hc := P.maskedChain V sL sR H hCL hCR (fun w => o (attachPat sL sR w)) hoC hC q
    (lam := fun _ => 0) (Cξ := Cξ) (fun _ => le_rfl)
    (fun w z => by simpa using h1 (attachPat sL sR w) z) (fun w y => by simpa using hξ w y)
  simp only [add_zero, one_pow, mul_one] at hc
  refine (mp.variance_fun_comp ((hFc.stronglyMeasurable.integral_prod_right' (ν := gaussPi (NC ι κ K + 1))).measurable.aemeasurable
    (μ := ((Measure.pi fun i => μ.prod (Measure.dirac (sL i))).prod (Measure.pi fun j => ν.prod (Measure.dirac (sR j))))))).symm.le.trans ?_
  refine P.maskedPoincare V sL sR hPL hPR H q (Λ := fun _ => 1)
    (hFc.comp (show Continuous (fun x : W × (Fin (NC ι κ K + 1) → ℝ) => (attachPat sL sR x.1,x.2)) from ((continuous_attachPat sL sR).comp continuous_fst).prodMk continuous_snd))
    (fun w => P.integrable_obs_w V (attachPat sL sR w) (o (attachPat sL sR w)) 0)
    ((mp.prod (MeasurePreserving.id _)).integrable_comp_of_integrable hF2)
    (fun g => (hc g).1) hKf measurable_const (fun _ => zero_le_one) ?_ ?_ ?_
  · simp only [mul_one]
    exact fun g => (hc g).2
  · simp only [one_mul]
    exact mp.integrable_comp_of_integrable iM
  · simp only [one_mul]
    rw [← mp.map_eq] at bM
    rw [integral_map mp.measurable.aemeasurable (P.continuous_Mw V q).aestronglyMeasurable] at bM
    exact bM

end GaussianComparison.MSR
