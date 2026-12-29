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

include Z
/-- A single comparison constant for all fixed masks and all admissible tests. -/
theorem meanUniform (hM : 0 < M)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ 32) D.μy) (mR : Integrable (fun w => |w| ^ 32) D.μw) :
    ∃ C : ℝ, ∀ n (sL : ι n → Pat M) (sR : κ n → Pat M),
    let Q := Qs M Z n
    let P := (D.sgd (emp sL) (emp sR)).pop
    let V := P.fp
    let μ := PJN (fun i => D.μy.prod (Measure.dirac (sL i))) (fun j => D.μw.prod (Measure.dirac (sR j)))
      (NC (ι n) (κ n) (SK M))
    ∀ (o : (((ι n) → Inp M) × ((κ n) → Inp M)) → Frozen.Obs (EuclideanSpace ℝ (((ι n) ⊕ (κ n)) × SK M))),
      Annealed.MeasObs o → ∀ (s₁ : ℝ), s₁ ∈ Set.Icc (0:ℝ) 1 → ∀ (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
      Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS s₁ q.2))) μ →
      Integrable (fun q => (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS 0 q.2))) μ →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        Integrable (fun q => ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 4) μ) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        Integrable (fun q => ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 2) μ) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        ∫ q, ‖(o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 4 ∂μ ≤ M₁ ^ 4) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1,
        ∫ q, ‖fderiv ℝ (o q.1).gΦ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS t q.2))‖ ^ 2 ∂μ ≤ M₂ ^ 2) →
      |∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS s₁ q.2)) ∂μ -
        ∫ q, (o q.1).Φ ((P.inst V q.1.1 q.1.2).core.X (Frozen.Core.thS 0 q.2)) ∂μ| ≤ C * (M₁ + Q.s * M₂) := by

  obtain ⟨C,hC⟩ := uniformObs Z hM 1 0 0 (8 * leftMoment D M 8) (8 * rightMoment D M 8) 0 0
  refine ⟨C, ?_⟩
  intro n sL sR Q P V μ
  have H : P.QHyps Q := D.cs_hyps _ _ Z.hα (Z.hnp n) (PopProb.one_le_card _)
  have hmixL : P.PL = mixM (fun i => D.μy.prod (Measure.dirac (sL i))) := prod_mixM D.μy _
  have hmixR : P.PR = mixM (fun j => D.μw.prod (Measure.dirac (sR j))) := prod_mixM D.μw _
  let E := D.sgd (emp sL) (emp sR)
  let νL : (ι n) → Measure (Inp M) := fun i => D.μy.prod (Measure.dirac (sL i))
  let νR : (κ n) → Measure (Inp M) := fun j => D.μw.prod (Measure.dirac (sR j))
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
  have iyL : Integrable (fun y => (aL * |D.G.lp y 0| + bL) ^ 8) D.μy :=
    integrable_affine_pow hlpc.aestronglyMeasurable haL hbL (by norm_num) mL
  have iwR : Integrable (fun w : ℝ => (aR * |w| + bR) ^ 8) D.μw :=
    integrable_affine_pow continuous_id.aestronglyMeasurable haR hbR (by norm_num) mR
  have rowL : ∀ i, Integrable (fun x : Inp M => (aL * |E.G.lp x.1 0| + bL) ^ 8) (νL i) ∧
      ∫ x : Inp M, (aL * |E.G.lp x.1 0| + bL) ^ 8 ∂(νL i) = ∫ y, (aL * |D.G.lp y 0| + bL) ^ 8 ∂D.μy :=
    fun i => int_comp_eval_fst D.μy (Measure.dirac (sL i)) iyL
  have rowR : ∀ j, Integrable (fun x : Inp M => (aR * |x.1| + bR) ^ 8) (νR j) ∧
      ∫ x : Inp M, (aR * |x.1| + bR) ^ 8 ∂(νR j) = ∫ w, (aR * |w| + bR) ^ 8 ∂D.μw :=
    fun j => int_comp_eval_fst D.μw (Measure.dirac (sR j)) iwR

  have m16L := int_g0sqN P.FL P.PL (h := fun x : Inp M => E.G.lp x.1 0) (N := 16)
      (mL.comp_fst (emp sL)) haL hbL hleL
  have m16R := int_g0sqN P.FR P.PR (h := fun x : Inp M => x.1) (N := 16) (mR.comp_fst (emp sR)) haR hbR hleR
  let mL0 := ∫ y, g0sq P.FL y ∂P.PL
  let mR0 := ∫ y, g0sq P.FR y ∂P.PR

  have h4L : ∀ i, ∫ x, (g0sq P.FL x - mL0) ^ 4 ∂(νL i) ≤
      8 * ∫ y, (aL * |D.G.lp y 0| + bL) ^ (2 * 4) ∂D.μy + 8 * mL0 ^ 4 := fun i => by
    obtain ⟨gi, gb⟩ := row_g0sq_le P.FL (νL i) haL hbL hleL 4 (rowL i).1
    rw [(rowL i).2] at gb
    have hi2 : Integrable (fun x => 8 * g0sq P.FL x ^ 4 + 8 * mL0 ^ 4) (νL i) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  have h4R : ∀ j, ∫ x, (g0sq P.FR x - mR0) ^ 4 ∂(νR j) ≤
      8 * ∫ w, (aR * |w| + bR) ^ (2 * 4) ∂D.μw + 8 * mR0 ^ 4 := fun j => by
    obtain ⟨gi, gb⟩ := row_g0sq_le P.FR (νR j) haR hbR hleR 4 (rowR j).1
    rw [(rowR j).2] at gb
    have hi2 : Integrable (fun x => 8 * g0sq P.FR x ^ 4 + 8 * mR0 ^ 4) (νR j) := (gi.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (even_two_mul 2).pow_nonneg _) hi2
      (ae_of_all _ fun x => sub_pow_four_le _ _)).trans ?_
    rw [integral_add (gi.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith

  intro o ho s₁ hs₁ M₁ M₂ hM1 hM2 iΦs iΦ0 ig ih h1 h2
  exact (P.obs_gen_ann_ni V _ _ H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec m16L m16R h4L h4R ho hs₁ hM1 hM2
      iΦs iΦ0 ig ih h1 h2).trans (mul_le_mul_of_nonneg_right (hC n (⟨emp sL, inferInstance⟩, ⟨emp sR, inferInstance⟩)).1
        (add_nonneg hM1 (mul_nonneg Q.s_pos.le hM2)))

/-- Conditional second moment, variance and tail bounds under row replacement. -/
theorem replacementUniform (hM : 0 < M) {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (hCξ : 0 ≤ Cξ) (q : ℕ)
    (mL : Integrable (fun y => |D.G.lp y 0| ^ (16 * (q + 1))) D.μy)
    (mR : Integrable (fun w => |w| ^ (16 * (q + 1))) D.μw) :
    ∃ C : ℝ, ∀ n (sL : ι n → Pat M) (sR : κ n → Pat M),
    let Q := Qs M Z n
    ∀ (o : ((ι n) → Inp M) × ((κ n) → Inp M) → Frozen.Obs (EuclideanSpace ℝ (((ι n) ⊕ (κ n)) × SK M)))
    (hoc : Continuous fun p : (((ι n) → Inp M) × ((κ n) → Inp M)) × EuclideanSpace ℝ (((ι n) ⊕ (κ n)) × SK M) => (o p.1).Φ p.2)
    (hgc : Continuous fun p : (((ι n) → Inp M) × ((κ n) → Inp M)) × EuclideanSpace ℝ (((ι n) ⊕ (κ n)) × SK M) => (o p.1).gΦ p.2)

    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / (Fintype.card (ι n) : ℝ) * (1 + ‖z‖ / Q.s) ^ q)
    (hdL : ∀ i w a y, |(o w).Φ y - (o (Function.update w.1 i a, w.2)).Φ y| ≤
      Cξ / (Fintype.card (ι n) : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
    (hdR : ∀ j w a y, |(o w).Φ y - (o (w.1, Function.update w.2 j a)).Φ y| ≤
      Cξ / (Fintype.card (ι n) : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
    (hgL : ∀ i w a y, ‖(o w).gΦ y - (o (Function.update w.1 i a, w.2)).gΦ y‖ ≤
      Cξ / (Fintype.card (ι n) : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
    (hgR : ∀ j w a y, ‖(o w).gΦ y - (o (w.1, Function.update w.2 j a)).gΦ y‖ ≤
      Cξ / (Fintype.card (ι n) : ℝ) * (1 + ‖y‖ / Q.s) ^ q)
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

  obtain ⟨C,hb⟩ := uniformObs Z hM q Cζ Cξ (8 * leftMoment D M 8) (8 * rightMoment D M 8)
    (leftMoment D M (2*(2*q+4))) (rightMoment D M (2*(2*q+4)))
  refine ⟨C, ?_⟩
  intro n sL sR Q o hoc hgc h1 h2 hdL hdR hgL hgR h00 s hs E P V μ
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
  -- block moments
  have hk : 2 * (2 * q + 4) ≤ 16 * (q + 1) := by omega
  have hvar0 := P.var0_le_block_fam_ni V νL νR H o hoc hgc hC hCξ q h1 h2 hdL hdR hgL hgR h00 mNL mNR hmixL hmixR
    (fun i => (gLk _ hk i).1) (fun j => (gRk _ hk j).1) (fun i => (gLk _ hk i).2) (fun j => (gRk _ hk j).2)
  have := P.obs_L2_var_tail_ann_fam_ni V νL νR H hmixL hmixR ⟨_, memS_U ⟨0, hM⟩⟩ P.fp_spec o hoc hC q
    h1 h2 h00 mNL mNR h4L h4R hs hvar0

  have hbound := (hb n (⟨emp sL, inferInstance⟩, ⟨emp sR, inferInstance⟩)).2.1

  exact ⟨this.1, this.2.1.trans (div_le_div_of_nonneg_right hbound (by positivity)),
    this.2.2.1.trans (div_le_div_of_nonneg_right hbound (by positivity)), fun t ht =>
      (this.2.2.2 t ht).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hbound (sq_nonneg _)))⟩
end MaskPop
end GaussianComparison.MSR
