import GaussianComparison.MSR.MaskNorm
import GaussianComparison.MSR.MaskWeightVariance
import GaussianComparison.MSR.MaskVariance
import GaussianComparison.MSR.MaskSlices
import GaussianComparison.MSR.MaskBounds
open Matrix Finset MeasureTheory ProbabilityTheory
open GaussianComparison.Bridge GaussianComparison.Annealed GaussianComparison.Gauss
open GaussianComparison.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 950000

namespace GaussianComparison.MSR

namespace MaskPop


variable {M : ℕ} {D : MaskPop} {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  (Z : SGDPop.Grow D.α ι κ)

private noncomputable def leftMoment (D : MaskPop) (M m : ℕ) :=
  ∫ y, (3 * (M : ℝ) * D.cm * |D.G.lp y 0| + M) ^ m ∂D.μy
private noncomputable def rightMoment (D : MaskPop) (M m : ℕ) :=
  ∫ w, (1 * |w| + ((M : ℝ) + 3 * M * (D.cm * |D.G.rp 0|))) ^ m ∂D.μw

private lemma uniformVarBound {a b c d k C z x p m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hk : |max a b| ≤ k) (hm : m ≤ C) :
    p * (2 * (max (a*c) (b*d)) ^ 2 * z ^ 2 + 2 * x ^ 2) * m ≤
    p * (2 * (k * max c d) ^ 2 * z ^ 2 + 2 * x ^ 2) * |C| := by
  have h := (le_abs_self _).trans hk
  have h0 : 0 ≤ max (a*c) (b*d) := (mul_nonneg ha hc).trans (le_max_left _ _)
  have h1 : max (a*c) (b*d) ≤ k * max c d := max_le
    (mul_le_mul ((le_max_left _ _).trans h) (le_max_left _ _) hc (ha.trans ((le_max_left _ _).trans h)))
    (mul_le_mul ((le_max_right _ _).trans h) (le_max_right _ _) hd (ha.trans ((le_max_left _ _).trans h)))
  refine (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (by positivity)).trans ?_
  gcongr

include Z
/-- Uniform conditional variance, including growth in the normalised input norm.
Use the identity readout for a retained input and zero for an omitted input. -/
theorem weightedUniform (hM : 0 < M) {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) {CpL CpR Cy : ℝ}
    (hPL : HasPoincare D.μy CpL) (hPR : HasPoincare D.μw CpR) (hCy : 0 ≤ Cy)
    (hcd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hdy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy) (q : ℕ)
    {u v : ℝ → ℝ} (mu : Measurable u) (mv : Measurable v)
    (iu : MemLp (fun x => u x ^ (2*q)) 4 D.μy) (iv : MemLp (fun x => v x ^ (2*q)) 4 D.μw)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (16 * (q + 1))) D.μy)
    (mR : Integrable (fun w => |w| ^ (16 * (q + 1))) D.μw) :
    ∃ C : ℝ, ∀ n (sL : ι n → Pat M) (sR : κ n → Pat M),
    let Q := Qs M Z n
    ∀ (o : ((ι n) → Inp M) × ((κ n) → Inp M) → Frozen.Obs (EuclideanSpace ℝ (((ι n) ⊕ (κ n)) × SK M)))
    (hoc : Continuous fun p : (((ι n) → Inp M) × ((κ n) → Inp M)) × EuclideanSpace ℝ (((ι n) ⊕ (κ n)) × SK M) => (o p.1).Φ p.2)
    (hoC : ContDiff ℝ 1 fun p : ((ι n → ℝ) × (κ n → ℝ)) × EuclideanSpace ℝ (((ι n) ⊕ (κ n)) × SK M) =>
      (o (attachPat sL sR p.1)).Φ p.2)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lamH (fun x => u x.1) (fun x => v x.1) w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card (ι n) : ℝ) * (1 + ‖z‖ / Q.s + lamH (fun x => u x.1) (fun x => v x.1) w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o (attachPat sL sR w')).Φ y) w) ≤
      Cξ ^ 2 / (Fintype.card (ι n) : ℝ) * (1 + ‖y‖ / Q.s + lamH u v w) ^ (2 * q))
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi fun i => D.μy.prod (Measure.dirac (sL i))).prod
      (Measure.pi fun j => D.μw.prod (Measure.dirac (sR j)))))
    , ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
    let E := D.sgd (emp sL) (emp sR)
    let P := E.pop
    let V := P.fp
    let μ := ((Measure.pi fun i => D.μy.prod (Measure.dirac (sL i))).prod
      (Measure.pi fun j => D.μw.prod (Measure.dirac (sR j)))).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS 0 x.2)) ∂μ
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2) μ ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0) ^ 2 ∂μ ≤ C / (Fintype.card (ι n) : ℝ) ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2))) μ ≤ C / (Fintype.card (ι n) : ℝ) ∧
    ∀ t : ℝ, 0 < t →
      μ {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (Frozen.Core.thS s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by

  have := D.py
  have := D.pw
  let f := fun x => u x ^ (2*q)
  let g := fun x => v x ^ (2*q)
  let B := weightB D.μy D.μw D.α q f g
  let A := weightA D.μy D.μw D.α f g
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  obtain ⟨U,hU⟩ := uniformDCO Z hM q 1
  obtain ⟨R,hR⟩ := uniformDCO Z hM q (Cζ*B)
  obtain ⟨C,hb⟩ := uniformObs Z hM q (Cζ*B) Cξ (8 * leftMoment D M 8) (8 * rightMoment D M 8)
    (leftMoment D M (2*(2*q+4))) (rightMoment D M (2*(2*q+4)))
  obtain ⟨_,k,_,_,_,hK⟩ := uniformStart Z hM
  let CL := (Fintype.card (Fin M × Fin 3) : ℝ) * D.cm * Cy
  let Y := B ^ 2 * (C + A * Real.sqrt U)
  refine ⟨2*(C + A * Real.sqrt R) + 2*(max CpL CpR * (2 * (k * max CL 1) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) * |Y|), ?_⟩
  intro n sL sR Q o hoc hoC h1 h2 hξ h00 s hs E P V μ
  have H : P.QHyps Q := D.cs_hyps _ _ Z.hα (Z.hnp n) (PopProb.one_le_card _)
  let νL : (ι n) → Measure (Inp M) := fun i => D.μy.prod (Measure.dirac (sL i))
  let νR : (κ n) → Measure (Inp M) := fun j => D.μw.prod (Measure.dirac (sR j))
  have hmixL : P.PL = mixM νL := prod_mixM D.μy _
  have hmixR : P.PR = mixM νR := prod_mixM D.μw _
  have := E.pL
  have := E.pR
  have := P.pL
  have := P.pR
  have hcm : 0 ≤ D.cm := E.cm_nonneg
  let aL : ℝ := 3 * (M : ℝ) * D.cm
  let bL : ℝ := (M : ℝ)
  let aR : ℝ := 1
  let bR : ℝ := (M : ℝ) + 3 * (M : ℝ) * (D.cm * |D.G.rp 0|)
  have haL : 0 ≤ aL := by positivity
  have hbL : 0 ≤ bL := by positivity
  have haR : 0 ≤ aR := zero_le_one
  have hbR : 0 ≤ bR := by positivity
  have hleL : ∀ x, ‖(P.FL.R x).gr 0‖ ≤ aL * |E.G.lp x.1 0| + bL := E.norm_grL
  have hleR : ∀ x, ‖(P.FR.R x).gr 0‖ ≤ aR * |x.1| + bR := E.norm_grR
  have hlpc : Continuous fun y : ℝ => D.G.lp y 0 := D.hl0.comp (continuous_id.prodMk continuous_const)
  -- moments on `μ_y`, `μ_w`
  have iyL : ∀ m, m ≤ 16 * (q + 1) → Integrable (fun y => (aL * |D.G.lp y 0| + bL) ^ m) D.μy := fun m hm =>
    integrable_affine_pow hlpc.aestronglyMeasurable haL hbL hm mL
  have iwR : ∀ m, m ≤ 16 * (q + 1) → Integrable (fun w : ℝ => (aR * |w| + bR) ^ m) D.μw := fun m hm =>
    integrable_affine_pow continuous_id.aestronglyMeasurable haR hbR hm mR
  -- moments of the conditional row laws: they depend on the row only through the label/weight
  have rowL : ∀ m, m ≤ 16 * (q + 1) → ∀ i, Integrable (fun x : Inp M => (aL * |E.G.lp x.1 0| + bL) ^ m) (νL i) ∧
      ∫ x : Inp M, (aL * |E.G.lp x.1 0| + bL) ^ m ∂(νL i) = ∫ y, (aL * |D.G.lp y 0| + bL) ^ m ∂D.μy :=
    fun m hm i => int_comp_eval_fst D.μy (Measure.dirac (sL i)) (iyL m hm)
  have rowR : ∀ m, m ≤ 16 * (q + 1) → ∀ j, Integrable (fun x : Inp M => (aR * |x.1| + bR) ^ m) (νR j) ∧
      ∫ x : Inp M, (aR * |x.1| + bR) ^ m ∂(νR j) = ∫ w, (aR * |w| + bR) ^ m ∂D.μw :=
    fun m hm j => int_comp_eval_fst D.μw (Measure.dirac (sR j)) (iwR m hm)
  have gLk : ∀ k, 2 * k ≤ 16 * (q + 1) → ∀ i, Integrable (fun x => g0sq P.FL x ^ k) (νL i) ∧
      ∫ x, g0sq P.FL x ^ k ∂(νL i) ≤ ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * k) ∂D.μy := fun k hk i => by
    obtain ⟨a, b⟩ := row_g0sq_le P.FL (νL i) haL hbL hleL k (rowL _ hk i).1
    exact ⟨a, b.trans (le_of_eq (rowL _ hk i).2)⟩
  have gRk : ∀ k, 2 * k ≤ 16 * (q + 1) → ∀ j, Integrable (fun x => g0sq P.FR x ^ k) (νR j) ∧
      ∫ x, g0sq P.FR x ^ k ∂(νR j) ≤ ∫ w, (aR * |w| + bR) ^ (2 * k) ∂D.μw := fun k hk j => by
    obtain ⟨a, b⟩ := row_g0sq_le P.FR (νR j) haR hbR hleR k (rowR _ hk j).1
    exact ⟨a, b.trans (le_of_eq (rowR _ hk j).2)⟩
  -- mixture moments
  have mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL :=
    int_g0sqN P.FL P.PL (h := fun x : Inp M => E.G.lp x.1 0) (N := 8 * (q + 1))
      (by rw [show 2 * (8 * (q + 1)) = 16 * (q + 1) by ring]; exact mL.comp_fst (emp sL))
      haL hbL hleL
  have mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR :=
    int_g0sqN P.FR P.PR (h := fun x : Inp M => x.1) (N := 8 * (q + 1))
      (by rw [show 2 * (8 * (q + 1)) = 16 * (q + 1) by ring]; exact mR.comp_fst (emp sR))
      haR hbR hleR
  -- fourth central moments, row by row
  let mL0 := ∫ y, g0sq P.FL y ∂P.PL
  let mR0 := ∫ y, g0sq P.FR y ∂P.PR
  have h4 : 2 * 4 ≤ 16 * (q + 1) := by omega
  have h4L : ∀ i, ∫ x, (g0sq P.FL x - mL0) ^ 4 ∂(νL i) ≤
      8 * ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * 4) ∂D.μy + 8 * mL0 ^ 4 := fun i => by
    obtain ⟨gi, gb⟩ := gLk 4 h4 i
    have hi2 : Integrable (fun x => 8 * g0sq P.FL x ^ 4 + 8 * mL0 ^ 4) (νL i) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  have h4R : ∀ j, ∫ x, (g0sq P.FR x - mR0) ^ 4 ∂(νR j) ≤
      8 * ∫ w, (aR * |w| + bR) ^ (2 * 4) ∂D.μw + 8 * mR0 ^ 4 := fun j => by
    obtain ⟨gi, gb⟩ := gRk 4 h4 j
    have hi2 : Integrable (fun x => 8 * g0sq P.FR x ^ 4 + 8 * mR0 ^ 4) (νR j) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  have hCL : ∀ p, RowFamC1 (P.FL.slice p) CL := fun p => E.maskC1_L p hCy hcd hdy
  have hCR : ∀ p, RowFamC1 (P.FR.slice p) 1 := fun p => E.maskC1_R p
  have hw := (normWeight Q q mu mv iu iv).pull (forgetPatterns sL sR)
  have hvar0 := P.weightedVar V sL sR hPL hPR H hmixL hmixR hCL hCR o hoc hoC hC q hw h1 hξ h00 mNL mNR
  have := P.weightTail V νL νR H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec o hoc hC q hw
    h1 h2 h00 mNL mNR h4L h4R hs hvar0

  obtain ⟨hu,hv⟩ := (hb n (⟨emp sL, inferInstance⟩, ⟨emp sR, inferInstance⟩)).2.2
  have hp : 0 ≤ max CpL CpR := hPL.hC.trans (le_max_left _ _)
  have hk : |P.Kb V| ≤ k := (hK (emp sL) (emp sR)).2.1
  have hu0 : P.DCO2 V Q zeroObs 1 q ≤ U := hU n (⟨emp sL, inferInstance⟩, ⟨emp sR, inferInstance⟩)
  have hr0 : P.DCO2 V Q zeroObs (Cζ*B) q ≤ R := hR n (⟨emp sL, inferInstance⟩, ⟨emp sR, inferInstance⟩)
  have hm : B ^ 2 * (P.MwAnn V Q q + A * Real.sqrt (P.DCO2 V Q zeroObs 1 q)) ≤ Y :=
    mul_le_mul_of_nonneg_left (add_le_add hv (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu0) ha)) (sq_nonneg _)
  have hb0 := uniformVarBound (z := Cζ) (x := Cξ) (P.FL.κr_nonneg (-V.χR))
    (P.FR.κr_nonneg (-(P.α • V.χL))) (hCL (sL (Classical.arbitrary (ι n)))).hC zero_le_one hp
    hk hm
  have hbound := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr0) ha)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hb0 (by norm_num : (0:ℝ) ≤ 2))

  exact ⟨this.1, this.2.1.trans (div_le_div_of_nonneg_right hbound (by positivity)),
    this.2.2.1.trans (div_le_div_of_nonneg_right hbound (by positivity)), fun t ht =>
      (this.2.2.2 t ht).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hbound (sq_nonneg _)))⟩
end MaskPop
end GaussianComparison.MSR
