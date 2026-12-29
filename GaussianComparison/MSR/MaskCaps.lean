import GaussianComparison.MSR.MasksAnnXi
import GaussianComparison.MSR.MasksObs
import GaussianComparison.MSR.MaskUnif
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace GaussianComparison.MSR

open GaussianComparison.Bridge
open GaussianComparison.Est (Consts fro froSq)

variable {M : ℕ}

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K] {Y : Lay K} {F : RowFam (Inp M) Y τ}

private lemma mixtureVar (π : Measure (Pat M)) [IsProbabilityMeasure π]
    (hh : MemLp h 2 μ) {f : Inp M → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C * (1 + h x.1)) :
    variance f (μ.prod π) ≤ C ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ := by
  have hi : Integrable (fun y => C ^ 2 * (1 + h y) ^ 2) μ :=
    (((memLp_const (1:ℝ)).add hh).integrable_sq).const_mul _
  refine (variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_
  have he : ∫ x : Inp M, C ^ 2 * (1 + h x.1) ^ 2 ∂(μ.prod π) = C ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ := by
    rw [integral_fun_fst (f := fun y => C ^ 2 * (1 + h y) ^ 2)]; simp [integral_const_mul]
  rw [← he]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hi.comp_fst π) (ae_of_all _ fun x => ?_)
  simpa only [Pi.pow_apply, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

private lemma mixtureStart (π : Measure (Pat M)) [IsProbabilityMeasure π]
    (hh : MemLp h 2 μ) (h0 : ∀ y, 0 ≤ h y) (hg : ∀ x, g0sq F x ≤ h x.1) {Sg T : Matrix K K ℝ}
    (hT : SOk Y T) {k t : ℝ} (hk : F.κr T ≤ k)
    (ht : ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) ≤ t) :

    vS2 F (μ.prod π) Sg T ≤ (8 * (Fintype.card K : ℝ) ^ 4 + 2) *
      (Cg k t ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ) := by
  have hκ := F.κr_nonneg T
  have hk0 : 0 ≤ k := hκ.trans hk
  have hm0 : 0 ≤ ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) :=
    integral_nonneg fun z => by positivity
  have ht0 : 0 ≤ t := hm0.trans ht
  have hκ2 : F.κr T ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hκ hk 2
  have b1 : ∀ (a b : K) (x : Inp M), |F.yQ Sg T a b x| ≤ Cg k t * (1 + h x.1) := fun a b x => by
    have hz : ∀ z : EuclideanSpace ℝ K, |F.sol x T z a * F.sol x T z b| ≤
        0 + 2 * F.κr T ^ 2 * ‖z‖ ^ 2 + 2 * F.κr T ^ 2 * g0sq F x := fun z => F.abs_mul_le hT x z a b
    have h1 := rE_bd Sg (Φ := fun ξ z => F.sol ξ T z a * F.sol ξ T z b) (a := 0)
      (b := 2 * F.κr T ^ 2) (c := 2 * F.κr T ^ 2) (ξ := x) (g0sq F x) hz
    have hx := h0 x.1
    have hgx := hg x
    have hgn := g0sq_nonneg F x
    have m1 : 2 * F.κr T ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) Sg) ≤ 2 * k ^ 2 * t := by
      gcongr
    have m2 : 2 * F.κr T ^ 2 * g0sq F x ≤ 2 * k ^ 2 * h x.1 := by gcongr
    have n1 : 0 ≤ 2 * k ^ 2 * t * h x.1 := by positivity
    have n2 : 0 ≤ k * h x.1 := by positivity
    have n3 : 0 ≤ k ^ 2 := by positivity
    have h2 : |F.yQ Sg T a b x| ≤ _ := h1
    unfold Cg
    nlinarith
  have b2 : ∀ (a b : K) (x : Inp M), |F.yχ Sg T a b x| ≤ Cg k t * (1 + h x.1) := fun a b x => by
    have hz : ∀ z : EuclideanSpace ℝ K, |F.rE x T z a b| ≤ F.κr T + 0 * ‖z‖ ^ 2 + 0 * 0 := fun z => by
      have := F.abs_rE_le hT x z a b
      linarith
    have h1 := rE_bd Sg (Φ := fun ξ z => F.rE ξ T z a b) (a := F.κr T) (b := 0) (c := 0) (ξ := x) 0 hz
    have hx := h0 x.1
    have n1 : 0 ≤ 2 * k ^ 2 * (t + 1) * (1 + h x.1) := by positivity
    have n2 : 0 ≤ k * h x.1 := by positivity
    have h2 : |F.yχ Sg T a b x| ≤ _ := h1
    unfold Cg
    nlinarith
  have b3 : ∀ x : Inp M, |g0sq F x| ≤ Cg k t * (1 + h x.1) := fun x => by
    rw [abs_of_nonneg (g0sq_nonneg F x)]
    have hx := h0 x.1
    have hgx := hg x
    have n1 : 0 ≤ 2 * k ^ 2 * (t + 1) * (1 + h x.1) := by positivity
    have n2 : 0 ≤ k * (1 + h x.1) := by positivity
    unfold Cg
    nlinarith

  let c := Cg k t ^ 2 * ∫ y, (1 + h y) ^ 2 ∂μ
  have hv : ∀ ab : K × K, variance (F.yQ Sg T ab.1 ab.2) (μ.prod π) +
      variance (F.yχ Sg T ab.1 ab.2) (μ.prod π) ≤ c + c := fun ab =>
    add_le_add (mixtureVar π hh (test_yQ F Sg hT _ _).cont (b1 _ _))
      (mixtureVar π hh (test_yχ F Sg hT _ _).cont (b2 _ _))
  unfold vS2
  refine (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun ab _ => hv ab) (by positivity))
    (mul_le_mul_of_nonneg_left (mixtureVar π hh (continuous_g0sq F) b3) (by positivity))).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  unfold c
  ring
end

namespace MaskPop
variable {D : MaskPop}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

open PopProb
noncomputable def startL (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] :=
  let P := (D.sgd πL πR).pop
  vS2 P.FL P.PL P.fp.QR (-P.fp.χR)

noncomputable def startR (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] :=
  let P := (D.sgd πL πR).pop
  vS2 P.FR P.PR (P.α • P.fp.QL) (-(P.α • P.fp.χL))

theorem uniformStart (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) :
    ∃ R k B L U : ℝ, ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      let P := (D.sgd πL πR).pop
      let V := P.fp
      (∀ i, |tgtV V i| ≤ R) ∧ |P.Kb V| ≤ k ∧ |P.A0 V| ≤ B ∧ |P.G0 V| ≤ B ∧ |P.c0 1| ≤ B ∧
      |D.startL πL πR| ≤ L ∧ |D.startR πL πR| ≤ U := by
  obtain ⟨R, hR0, hR⟩ := sz_bdd (M := M) Z hM
  have hα := Z.hα
  have hcH := cH_nonneg (D := D) (M := M)
  set S := (Fintype.card (SK M) : ℝ) ^ 2 * R with hS
  have hS0 : 0 ≤ S := by positivity
  set k := (2 + D.cH M + (1 + D.α) * S) ^ (5 * M) with hk
  set t := (1 + D.α) * S with ht
  set IL := ∫ y, D.hL M y ∂D.μy with hIL
  set IR := ∫ w, D.hR M w ∂D.μw with hIR
  set c := Real.sqrt (IL + 1 + D.α⁻¹ * (IR + 1)) with hc
  set R' := 2 + D.cH M + (1 + D.α) * S + c with hR'

  let m := 8 * (Fintype.card (SK M) : ℝ) ^ 4 + 2
  refine ⟨R, k, R', m * (Cg k t ^ 2 * ∫ y, (1 + D.hL M y) ^ 2 ∂D.μy),
    m * (Cg k t ^ 2 * ∫ y, (1 + D.hR M y) ^ 2 ∂D.μw), ?_⟩
  · intro πL πR _ _
    set V := (D.sgd πL πR).pop.fp with hV
    have q0 : e1 V.QL ≤ S := e1_le fun a b => hR πL πR (0, a, b)
    have q1 : e1 V.QR ≤ S := e1_le fun a b => hR πL πR (1, a, b)
    have q2 : e1 V.χL ≤ S := e1_le fun a b => hR πL πR (2, a, b)
    have q3 : e1 V.χR ≤ S := e1_le fun a b => hR πL πR (3, a, b)
    have n2 := (norm_mclm_le_e1 V.χL).trans q2
    have n3 := (norm_mclm_le_e1 V.χR).trans q3
    have hαS : 0 ≤ D.α * S := by positivity
    have nα : ‖(mclm (-(D.α • V.χL)) : EuclideanSpace ℝ (SK M) →L[ℝ] EuclideanSpace ℝ (SK M))‖ ≤ D.α * S := by
      refine (norm_mclm_le_e1 _).trans ?_
      have e : e1 (-(D.α • V.χL)) = D.α * e1 V.χL := by
        unfold e1
        simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, abs_neg, abs_mul, abs_of_pos hα, mul_sum]
      rw [e]
      exact mul_le_mul_of_nonneg_left q2 hα.le
    have nm : ‖(mclm (-V.χR) : EuclideanSpace ℝ (SK M) →L[ℝ] EuclideanSpace ℝ (SK M))‖ ≤ S := by
      refine (norm_mclm_le_e1 _).trans ?_
      have e : e1 (-V.χR) = e1 V.χR := by
        unfold e1
        simp only [Matrix.neg_apply, abs_neg]
      rw [e]
      exact q3
    have kL : (D.sgd πL πR).famL.κr (-V.χR) ≤ k := by
      unfold RowFam.κr
      rw [cH_L]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_mul, one_mul]
      linarith
    have kR : (D.sgd πL πR).famR.κr (-(D.α • V.χL)) ≤ k := by
      unfold RowFam.κr
      rw [cH_R]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_mul, one_mul]
      linarith
    have tL : ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (SK M)) V.QR) ≤ t :=
      (int_norm_sq V.psdR).trans (by rw [ht, add_mul, one_mul]; linarith)
    have tR : ∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (SK M)) (D.α • V.QL)) ≤ t := by
      refine (int_norm_sq (V.psdL.smul hα.le)).trans ?_
      have e : e1 (D.α • V.QL) = D.α * e1 V.QL := by
        unfold e1
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hα, mul_sum]
      rw [e, ht]
      have := mul_le_mul_of_nonneg_left q0 hα.le
      linarith
    have hA : 0 ≤ (D.sgd πL πR).pop.A0 V ∧ (D.sgd πL πR).pop.A0 V ≤ R' := by
      have e : (D.sgd πL πR).pop.A0 V = _ := A0_eq πL πR
      rw [e]
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      refine ⟨by positivity, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left n2 hα.le
      rw [hR']
      linarith
    have hG : 0 ≤ (D.sgd πL πR).pop.G0 V ∧ (D.sgd πL πR).pop.G0 V ≤ R' := by
      have e : (D.sgd πL πR).pop.G0 V = fro V.QR + D.α * fro V.QL := rfl
      rw [e]
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      refine ⟨add_nonneg (Est.fro_nonneg _) (mul_nonneg hα.le (Est.fro_nonneg _)), ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ((fro_le_e1 V.QL).trans q0) hα.le
      have h2 := (fro_le_e1 V.QR).trans q1
      rw [hR']
      linarith
    have hc' : 0 ≤ (D.sgd πL πR).pop.c0 1 ∧ (D.sgd πL πR).pop.c0 1 ≤ R' := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      have h1 := int_g_le (D.sgd πL πR).famL πL hL_mem (g_le_L πL πR)
      have h2 := int_g_le (D.sgd πL πR).famR πR hR_mem (g_le_R πL πR)
      have h3 : (D.sgd πL πR).pop.c0 1 ≤ c := by
        refine Real.sqrt_le_sqrt ?_
        have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hα.le)
        have h5 : D.α⁻¹ * ((∫ x, g0sq (D.sgd πL πR).famR x ∂(D.μw.prod πR)) + 1) ≤ D.α⁻¹ * (IR + 1) := by
          rw [mul_add, mul_add]; linarith
        exact add_le_add (add_le_add h1 le_rfl) h5
      have : 0 ≤ (1 + D.α) * S := by positivity
      rw [hR']
      linarith

    have hv : ∀ {Ξ : Type} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
        [SecondCountableTopology Ξ] {Y : Lay (SK M)} (F : RowFam Ξ Y (Fin M × Fin 3))
        (P : Measure Ξ) (A T : Matrix (SK M) (SK M) ℝ), 0 ≤ vS2 F P A T := by
      intros
      unfold vS2
      exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
        add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))) (mul_nonneg (by norm_num) (variance_nonneg _ _))
    refine ⟨hR πL πR, ?_, (abs_of_nonneg hA.1).le.trans hA.2, (abs_of_nonneg hG.1).le.trans hG.2,
      (abs_of_nonneg hc'.1).le.trans hc'.2, ?_, ?_⟩
    · rw [abs_of_nonneg (Kb_nonneg _ _)]
      exact max_le kL kR
    · unfold startL
      dsimp only
      rw [abs_of_nonneg (hv _ _ _ _)]
      exact mixtureStart πL hL_mem (fun y => sq_nonneg _) (g_le_L πL πR) V.sokL kL tL
    · unfold startR
      dsimp only
      rw [abs_of_nonneg (hv _ _ _ _)]
      exact mixtureStart πR hR_mem (fun y => sq_nonneg _) (g_le_R πL πR) (V.sokR D.α) kR tR

end MaskPop
end GaussianComparison.MSR
