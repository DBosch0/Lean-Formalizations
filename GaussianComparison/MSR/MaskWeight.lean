import GaussianComparison.MSR.MaskVariance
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
set_option maxHeartbeats 1600000

namespace GaussianComparison.MSR

variable {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]

local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "kR" => (Fintype.card K : ℝ)
local notation "θs" => Frozen.Core.thS
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)


/-- Outside the bounded range, the excess is controlled by a random
factor whose second moment is of order n⁻². -/
structure InputWeight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lam T : Ω → ℝ) (q : ℕ) (n B A : ℝ) : Prop where
  ml : Measurable lam
  pos : ∀ w, 0 ≤ lam w
  b : 0 ≤ B
  a : 0 ≤ A
  t : ∀ w, 0 ≤ T w
  mt : MemLp T 2 μ
  small : ∫ w, T w ^ 2 ∂μ ≤ (A / n) ^ 2
  split : ∀ w, (1 + lam w) ^ q ≤ B ∨ (1 + lam w) ^ (2*q) ≤ B ^ 2 * T w

section TransferNI

variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]

local notation "W" => (ι → ΞL) × (κ → ΞR)

namespace PopProb

variable {S : Cols K} (P : PopProb S τ ΞL ΞR) (V : KP S) (νL : ι → Measure ΞL) (νR : κ → Measure ΞR)
  [∀ i, IsProbabilityMeasure (νL i)] [∀ j, IsProbabilityMeasure (νR j)]


lemma weightMass [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (q : ℕ)
    {lam T : W → ℝ} {B A : ℝ} (hw : InputWeight ((Measure.pi νL).prod (Measure.pi νR)) lam T q nR B A)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    : Integrable (fun w => (1 + lam w) ^ (2*q) * P.Mw V q w) ((Measure.pi νL).prod (Measure.pi νR)) ∧
    ∫ w, (1 + lam w) ^ (2*q) * P.Mw V q w ∂((Measure.pi νL).prod (Measure.pi νR)) ≤
      B ^ 2 * (P.MwAnn V Q q + A * Real.sqrt (P.DCO2 V Q zeroObs 1 q)) := by
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have ha := hw.a
  obtain ⟨im,bm⟩ := P.integrable_Mw_ni V νL νR H hL hR q
    (m4_of_m8 q (continuous_g0sq P.FL) (fun _ => sq_nonneg _) mNL)
    (m4_of_m8 q (continuous_g0sq P.FR) (fun _ => sq_nonneg _) mNR)
  obtain ⟨_,i,b⟩ := P.BO2_ni V νL νR H hL hR zeroObs 1 q mNL mNR
  have h0 := P.BO2_nonneg V H (ι := ι) (κ := κ) zeroObs 1 q
  have hD : 0 ≤ P.DCO2 V Q zeroObs 1 q := (integral_nonneg fun _ => sq_nonneg _).trans b
  obtain ⟨it,bt⟩ := cs_int hw.mt.aestronglyMeasurable i.aestronglyMeasurable hw.t h0
    hw.mt.integrable_sq i.integrable_sq (by positivity : 0 ≤ A/nR) (Real.sqrt_nonneg _)
    hw.small (by rw [Real.sq_sqrt hD]; exact b)
  have dom : ∀ w : W, (1 + lam w) ^ (2*q) * P.Mw V q w ≤
      B ^ 2 * (P.Mw V q w + T w * P.BO2 V zeroObs 1 q w) := fun w => by
    have hm := P.Mw_nonneg V H q w
    have ht := hw.t w
    have ho := h0 w
    rcases hw.split w with h|h
    · rw [mul_comm 2 q, pow_mul]
      have := hw.pos w
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h _) (le_add_of_nonneg_right (by positivity)) hm (sq_nonneg _)
    · refine (mul_le_mul_of_nonneg_right h hm).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hm (mul_le_mul_of_nonneg_left ?_ ht)) (sq_nonneg _)
      simp [BO2,zeroObs]; linarith
  have idom := (im.add it).const_mul (B ^ 2)
  have hi : Integrable (fun w => (1 + lam w) ^ (2*q) * P.Mw V q w) ((Measure.pi νL).prod (Measure.pi νR)) := idom.mono' (((measurable_const.add hw.ml).pow_const (2*q)).mul
    (P.continuous_Mw V q).measurable).aestronglyMeasurable (ae_of_all _ fun w => by
      have := hw.pos w
      have := P.Mw_nonneg V H q w
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact dom w)
  refine ⟨hi,(integral_mono hi idom dom).trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add im it]
  exact mul_le_mul_of_nonneg_left (add_le_add bm (bt.trans (mul_le_mul_of_nonneg_right
    (div_le_self ha (one_le_card ι)) (Real.sqrt_nonneg _)))) (sq_nonneg _)

lemma weightF2 [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q) (hL : P.PL = mixM νL) (hR : P.PR = mixM νR) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {lam T : W → ℝ} {B A : ℝ} (hw : InputWeight ((Measure.pi νL).prod (Measure.pi νR)) lam T q nR B A)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi νL).prod (Measure.pi νR)))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := by
  have := P.pL
  have := P.pR
  have hs0 := Q.s_pos
  set γ := gaussPi (NC ι κ K + 1)
  have hFc2 : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2)) ^ 2 :=
    (hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))).pow 2
  have hLM := (P.weightMass V νL νR H hL hR q hw mNL mNR).1
  refine (integrable_prod_iff hFc2.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
  · exact (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt t) (Real.sqrt (1 - t)) (o w).p0).pow 2).integrable
      ((hFc2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · have hdom : Integrable (fun w => 2 * (o w).Φ 0 ^ 2 +
        2 * Cζ ^ 2 * ((1 + lam w) ^ (2 * q) * P.Mw V q w)) ((Measure.pi νL).prod (Measure.pi νR)) :=
      (h00.const_mul 2).add (hLM.const_mul (2 * Cζ ^ 2))
    refine hdom.mono' (hFc2.norm.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    have heq : (∫ g, ‖(o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2‖ ∂γ) =
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs t g)) ^ 2 ∂γ :=
      integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    rw [heq]
    have hCw : 0 ≤ Cζ * (1 + lam w) ^ q := by have := hw.pos w; positivity
    have h1w : ∀ z, ‖(o w).gΦ z‖ ≤ Cζ * (1 + lam w) ^ q / Q.s * (1 + ‖z‖ / Q.s) ^ q := fun z => by
      refine (h1 w z).trans ?_
      have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) (hw.pos w) q
      calc Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / Q.s * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have := P.int_sq_obs_w V H w (o w) hCw q h1w ht
    simp only [sq_abs] at this
    have e : (Cζ * (1 + lam w) ^ q) ^ 2 = Cζ ^ 2 * (1 + lam w) ^ (2 * q) := by rw [mul_pow, ← pow_mul]; ring_nf
    rw [e] at this
    linarith

theorem weightTransfer [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {lam T : W → ℝ} {B A : ℝ} (hw : InputWeight ((Measure.pi νL).prod (Measure.pi νR)) lam T q nR B A)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let γ := gaussPi (NC ι κ K + 1)
    let μ0 : W → ℝ := fun w => ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂γ
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - μ0 x.1) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤
      (P.CObsL2N V Q (Cζ*B) q M4L M4R + A * Real.sqrt (P.DCO2 V Q zeroObs (Cζ*B) q)) / nR := by
  intro γ μ0
  have := P.pL
  have := P.pR
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hpn : pR = nR / Q.α := by rw [← np_ratio Q]; field_simp
  set μL := Measure.pi νL
  set μR := Measure.pi νR
  set μW := μL.prod μR
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  -- Moments of `g0sq`
  have g0L : ∀ ξ, 0 ≤ g0sq P.FL ξ := fun ξ => sq_nonneg _
  have g0R : ∀ ς, 0 ≤ g0sq P.FR ς := fun ς => sq_nonneg _
  have mL2 : MemLp (g0sq P.FL) 2 P.PL :=
    memLp_two_of_pow (continuous_g0sq P.FL).aestronglyMeasurable g0L (by omega) mNL
  have mR2 : MemLp (g0sq P.FR) 2 P.PR :=
    memLp_two_of_pow (continuous_g0sq P.FR).aestronglyMeasurable g0R (by omega) mNR
  have mL4 : MemLp (g0sq P.FL) 4 P.PL :=
    memLp_four_of (continuous_g0sq P.FL).aestronglyMeasurable
      (integrable_pow_of_le (continuous_g0sq P.FL).aestronglyMeasurable g0L (by omega) mNL)
  have mR4 : MemLp (g0sq P.FR) 4 P.PR :=
    memLp_four_of (continuous_g0sq P.FR).aestronglyMeasurable
      (integrable_pow_of_le (continuous_g0sq P.FR).aestronglyMeasurable g0R (by omega) mNR)
  have hl0 := hw.pos
  have hb := hw.b
  have ha := hw.a
  have hsQ := Q.s_pos
  let Λ := fun w => (1 + lam w) ^ (2*q)
  set Cw : W → ℝ := fun w => Cζ * (1 + lam w) ^ q
  have hCw0 : ∀ w : W, 0 ≤ Cw w := fun w => by have := hl0 w; positivity
  have eCw : ∀ w : W, Cw w ^ 2 = Cζ ^ 2 * Λ w := fun w => by simp only [Cw, Λ]; rw [mul_pow, ← pow_mul]; ring_nf
  have h1w : ∀ w z, ‖(o w).gΦ z‖ ≤ Cw w / Q.s * (1 + ‖z‖ / Q.s) ^ q := fun w z => by
    refine (h1 w z).trans ?_
    have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) (hl0 w) q
    have hc : 0 ≤ Cζ / Q.s := by positivity
    calc Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / Q.s * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
          mul_le_mul_of_nonneg_left this hc
      _ = Cw w / Q.s * (1 + ‖z‖ / Q.s) ^ q := by simp only [Cw]; ring
  have h2w : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cw w / nR * (1 + ‖z‖ / Q.s) ^ q := fun w z => by
    refine (h2 w z).trans ?_
    have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) (hl0 w) q
    have hc : 0 ≤ Cζ / nR := by positivity
    calc Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / nR * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
          mul_le_mul_of_nonneg_left this hc
      _ = Cw w / nR * (1 + ‖z‖ / Q.s) ^ q := by simp only [Cw]; ring
  obtain ⟨hBi, hB2, hBB⟩ := P.BO2_ni V νL νR H hL hR zeroObs (Cζ*B) q mNL mNR
  have hB0 : ∀ w, 0 ≤ P.BO2 V zeroObs (Cζ*B) q w := P.BO2_nonneg V H zeroObs (Cζ*B) q
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  let J := fun w : W => T w * P.BO2 V zeroObs (Cζ*B) q w
  have hJ : ∀ w, 0 ≤ J w := fun w => mul_nonneg (hw.t w) (hB0 w)
  have hD : 0 ≤ P.DCO2 V Q zeroObs (Cζ*B) q := (integral_nonneg fun _ => sq_nonneg _).trans hBB
  obtain ⟨iJ,bJ⟩ := cs_int hw.mt.aestronglyMeasurable hB2.aestronglyMeasurable hw.t hB0
    hw.mt.integrable_sq hB2.integrable_sq (by positivity : 0 ≤ A/nR) (Real.sqrt_nonneg _)
    hw.small (by rw [Real.sq_sqrt hD]; exact hBB)
  have hcB : 0 ≤ Cζ*B := by positivity
  have bound1 : ∀ w, Cw w ≤ Cζ*B → ∀ z, ‖(o w).gΦ z‖ ≤ Cζ*B/Q.s * (1 + ‖z‖/Q.s)^q :=
    fun w h z => (h1w w z).trans (by gcongr)
  have bound2 : ∀ w, Cw w ≤ Cζ*B → ∀ z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ*B/nR * (1 + ‖z‖/Q.s)^q :=
    fun w h z => (h2w w z).trans (by gcongr)
  set L : W → ℝ := fun w => ∫ g, (F s (w, g) - μ0 w) ^ 2 ∂γ
  have hrare : ∀ w, ¬ Cw w ≤ Cζ*B → L w ≤ J w := fun w h => by
    have hbad := (hw.split w).resolve_left (fun hf => h (mul_le_mul_of_nonneg_left hf hC))
    have h := P.obs_L2_crude V H w hs (obsSh (o w)) (hCw0 w) q (h1w w)
    dsimp only at h
    rw [P.L2_obsSh V w (o w) s, P.BO2_obsSh V (o w) (Cw w) q w] at h
    refine h.trans ?_
    simp only [J, BO2, zeroObs, abs_zero, zero_pow (by decide : 2 ≠ 0), zero_add, eCw, Λ]
    have hm := P.Mw_nonneg V H q w
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad (sq_nonneg Cζ)) hm)
      (by norm_num : (0:ℝ) ≤ 8)).trans (le_of_eq (by ring))
  have hcrude : ∀ w, L w ≤ P.BO2 V zeroObs (Cζ*B) q w + J w := fun w => by
    by_cases he : Cw w ≤ Cζ*B
    · have h := P.obs_L2_crude V H w hs (obsSh (o w)) hcB q (bound1 w he)
      dsimp only at h
      rw [P.L2_obsSh V w (o w) s, P.BO2_obsSh V (o w) (Cζ*B) q w] at h
      exact le_add_of_le_of_nonneg h (hJ w)
    · exact le_add_of_nonneg_of_le (hB0 w) (hrare w he)
  have hdiff_meas : AEStronglyMeasurable
      (fun x : W × (Fin (NC ι κ K + 1) → ℝ) => (F s x - μ0 x.1) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    ((hFc s).aestronglyMeasurable.sub hμ0_meas.comp_fst).pow 2
  have hint : Integrable (fun x => (F s x - μ0 x.1) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := by
    refine (integrable_prod_iff hdiff_meas).2 ⟨ae_of_all _ fun w => ?_, ?_⟩
    · have hi1 := P.integrable_obs_w V w (o w) s
      have hf2 : Integrable (fun g => F s (w, g) ^ 2) γ :=
        (((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt s) (Real.sqrt (1 - s)) (o w).p0).pow 2).integrable
          ((((hFc s).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      have : (fun g => (F s (w, g) - μ0 w) ^ 2) = fun g => F s (w, g) ^ 2 - 2 * μ0 w * F s (w, g) + μ0 w ^ 2 := by
        ext g; ring
      show Integrable (fun g => (F s (w, g) - μ0 w) ^ 2) γ
      rw [this]
      exact (hf2.sub (hi1.const_mul _)).add (integrable_const _)
    · refine (hBi.add iJ).mono' hdiff_meas.norm.integral_prod_right' (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
      have heq : (∫ g, ‖(F s (w, g) - μ0 w) ^ 2‖ ∂γ) = L w :=
        integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      rw [heq]; exact hcrude w
  have e0 : ∫ x, (F s x - μ0 x.1) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) = ∫ w, L w ∂μW := integral_prod _ hint
  have hLi : Integrable L μW := hint.integral_prod_left
  -- `E δ² = O(1/n)`
  obtain ⟨dL, dL'⟩ := int_devSum_sq_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL2)
  obtain ⟨dR, dR'⟩ := int_devSum_sq_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR2)
  have dL1 := integrable_devSum_ni P.FL νL V.QR (-V.χR) V.sokL (hL ▸ mL2)
  rw [← hL] at dL dL' dL1
  have dR1 := integrable_devSum_ni P.FR νR (P.α • V.QL) (-(P.α • V.χL)) (V.sokR P.α) (hR ▸ mR2)
  rw [← hR] at dR dR' dR1
  obtain ⟨k1, k1'⟩ := int_comp_eval_fst μL μR dL
  obtain ⟨k2, k2'⟩ := int_comp_eval_snd μL μR dR
  obtain ⟨k1L, _⟩ := int_comp_eval_fst μL μR dL1
  obtain ⟨k2R, _⟩ := int_comp_eval_snd μL μR dR1
  have hδ_am : AEStronglyMeasurable (fun w : W => P.δw V w ^ 2) μW :=
    (k1L.add k2R).aestronglyMeasurable.pow 2
  have h12 : Integrable (fun w : W => 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2) μW :=
    (k1.const_mul 2).add (k2.const_mul 2)
  have hδ2b : ∀ w : W, P.δw V w ^ 2 ≤ 2 * devSum P.FL P.PL V.QR (-V.χR) w.1 ^ 2 +
      2 * devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2 ^ 2 := fun w => by
    unfold δw
    nlinarith [sq_nonneg (devSum P.FL P.PL V.QR (-V.χR) w.1 -
      devSum P.FR P.PR (P.α • V.QL) (-(P.α • V.χL)) w.2)]
  have hδ2i : Integrable (fun w : W => P.δw V w ^ 2) μW :=
    h12.mono' hδ_am (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hδ2b w)
  set vL := vS2 P.FL P.PL V.QR (-V.χR)
  set vR := vS2 P.FR P.PR (P.α • V.QL) (-(P.α • V.χL))
  have hδ2 : ∫ w, P.δw V w ^ 2 ∂μW ≤ 2 * (vL + Q.α * vR) / nR := by
    refine (integral_mono hδ2i h12 hδ2b).trans ?_
    rw [integral_add (k1.const_mul 2) (k2.const_mul 2), integral_const_mul, integral_const_mul, k1', k2']
    have hvR : vR / pR = Q.α * vR / nR := by rw [hpn]; field_simp
    rw [hvR] at dR'
    have : 2 * (vL / nR) + 2 * (Q.α * vR / nR) = 2 * (vL + Q.α * vR) / nR := by ring
    linarith
  -- Bad event
  set E : Set W :=
    {w | 1 ≤ |dev P.PL (g0sq P.FL) w.1|} ∪ {w | 1 ≤ |dev P.PR (g0sq P.FR) w.2|}
  have hEm : MeasurableSet E := by
    have c1 : Continuous fun w : W => |dev P.PL (g0sq P.FL) w.1| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FL).comp
        ((continuous_apply i).comp continuous_fst))).sub continuous_const).abs
    have c2 : Continuous fun w : W => |dev P.PR (g0sq P.FR) w.2| := by
      unfold dev
      exact ((continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_g0sq P.FR).comp
        ((continuous_apply i).comp continuous_snd))).sub continuous_const).abs
    exact (measurableSet_le measurable_const c1.measurable).union (measurableSet_le measurable_const c2.measurable)
  set m4L := M4L
  set m4R := M4R
  have hm4L : 0 ≤ m4L :=
    (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4L (Classical.arbitrary ι))
  have hm4R : 0 ≤ m4R :=
    (integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _).trans (h4R (Classical.arbitrary κ))
  have f4L : ∫ ξ, dev P.PL (g0sq P.FL) ξ ^ 4 ∂μL ≤ 48 * M4L / nR ^ 2 := by
    have h := dev_four_le_ni νL (continuous_g0sq P.FL).measurable (fun i => memLp_of_mixM νL (hL ▸ mL4) i)
      (hL ▸ mL4.integrable (by norm_num)) (M4 := M4L) (by rw [← hL]; exact h4L)
    rw [← hL] at h; exact h
  have f4R : ∫ ς, dev P.PR (g0sq P.FR) ς ^ 4 ∂μR ≤ 48 * M4R / pR ^ 2 := by
    have h := dev_four_le_ni νR (continuous_g0sq P.FR).measurable (fun i => memLp_of_mixM νR (hR ▸ mR4) i)
      (hR ▸ mR4.integrable (by norm_num)) (M4 := M4R) (by rw [← hR]; exact h4R)
    rw [← hR] at h; exact h
  have iL4 : Integrable (fun ξ => dev P.PL (g0sq P.FL) ξ ^ 4) μL :=
    Frozen.integrable_pow4 (memLp_dev4_ni νL P.PL (fun i => memLp_of_mixM νL (hL ▸ mL4) i))
  have iR4 : Integrable (fun ς => dev P.PR (g0sq P.FR) ς ^ 4) μR :=
    Frozen.integrable_pow4 (memLp_dev4_ni νR P.PR (fun i => memLp_of_mixM νR (hR ▸ mR4) i))
  obtain ⟨n1, n1'⟩ := int_comp_eval_fst μL μR iL4
  obtain ⟨n2, n2'⟩ := int_comp_eval_snd μL μR iR4
  have hE : μW.real E ≤ 48 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by
    rw [← integral_indicator_one hEm]
    have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4 := fun w => by
      have a : 0 ≤ dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_nonneg _
      have b : 0 ≤ dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_nonneg _
      have aa : |dev P.PL (g0sq P.FL) w.1| ^ 4 = dev P.PL (g0sq P.FL) w.1 ^ 4 := (even_two_mul 2).pow_abs _
      have bb : |dev P.PR (g0sq P.FR) w.2| ^ 4 = dev P.PR (g0sq P.FR) w.2 ^ 4 := (even_two_mul 2).pow_abs _
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]
        rcases hw with h | h
        · have h' : (1 : ℝ) ≤ |dev P.PL (g0sq P.FL) w.1| ^ 4 := one_le_pow₀ h; linarith
        · have h' : (1 : ℝ) ≤ |dev P.PR (g0sq P.FR) w.2| ^ 4 := one_le_pow₀ h; linarith
      · rw [Set.indicator_of_notMem hw]; linarith
    have n12 : Integrable (fun w : W =>
        dev P.PL (g0sq P.FL) w.1 ^ 4 + dev P.PR (g0sq P.FR) w.2 ^ 4) μW := n1.add n2
    refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) n12 hpt).trans ?_
    rw [integral_add n1 n2, n1', n2']
    have : 48 * m4R / pR ^ 2 = 48 * Q.α ^ 2 * m4R / nR ^ 2 := by rw [hpn]; field_simp
    rw [this] at f4R
    have : 48 * m4L / nR ^ 2 + 48 * Q.α ^ 2 * m4R / nR ^ 2 = 48 * (m4L + Q.α ^ 2 * m4R) / nR ^ 2 := by ring
    linarith
  -- Pointwise assembly
  set R := (Cζ*B) * Real.sqrt (Real.sqrt (P.MoR V 1 (q + 1)))
  set K1 := P.Ko V Q 1
  set a1 := (P.L0E V Q + P.L1E V Q * (Real.exp K1 + 1)) * (2 * R)
  set a2 := P.L1E V Q * (Real.exp K1 + 1) * (2 * R)
  have hKV0 : 0 ≤ P.KVar V Q 1 := by
    have ⟨ξ₀⟩ : Nonempty ΞL := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pL.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have ⟨ς₀⟩ : Nonempty ΞR := by
      by_contra h; rw [not_nonempty_iff] at h
      have := P.pR.measure_univ; simp [Set.univ_eq_empty_iff.2 h] at this
    have : 0 ≤ P.G0 V := by
      rw [← P.G0C_inst (V := V) (ξ := fun _ => ξ₀) (ς := fun _ => ς₀) H.hα]
      exact Mask.G0C_nonneg _
    unfold KVar; positivity
  set G : W → ℝ := fun w =>
    (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * P.δw V w ^ 2
  have hG0 : ∀ w, 0 ≤ G w := fun w => by simp only [G]; positivity
  have hpt : ∀ w, L w ≤ G w + E.indicator (P.BO2 V zeroObs (Cζ*B) q) w + J w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have := hG0 w
      have := hcrude w
      linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hw
      by_cases he : Cw w ≤ Cζ*B
      · exact le_add_of_le_of_nonneg (P.obs_L2_E1 V H hA hV ⟨hw.1.le, hw.2.le⟩ hs (o w) hcB q
          (bound1 w he) (bound2 w he)) (hJ w)
      · exact le_add_of_nonneg_of_le (hG0 w) (hrare w he)
  have hGi : Integrable G μW := (integrable_const _).add (hδ2i.const_mul _)
  have hind : Integrable (E.indicator (P.BO2 V zeroObs (Cζ*B) q)) μW := hBi.indicator hEm
  have hrhs : Integrable (fun w => G w + E.indicator (P.BO2 V zeroObs (Cζ*B) q) w + J w) μW := (hGi.add hind).add iJ
  have hCS := integral_indicator_le_sqrt μW hEm hB0 hB2
  refine ⟨hint, ?_⟩
  rw [e0]
  refine (integral_mono hLi hrhs hpt).trans ?_
  rw [integral_add (show Integrable (fun w => G w + E.indicator (P.BO2 V zeroObs (Cζ*B) q) w) μW from hGi.add hind) iJ, integral_add hGi hind]
  have eG : ∫ w, G w ∂μW = (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * ∫ w, P.δw V w ^ 2 ∂μW := by
    simp only [G]
    rw [integral_add (integrable_const _) (hδ2i.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
  rw [eG]
  have hE' : Real.sqrt (μW.real E) ≤ Real.sqrt (48 * (m4L + Q.α ^ 2 * m4R)) / nR := by
    have hv : 0 ≤ 48 * (m4L + Q.α ^ 2 * m4R) := by positivity
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_div hv]
    exact Real.sqrt_le_sqrt hE
  have hD' : Real.sqrt (∫ w, P.BO2 V zeroObs (Cζ*B) q w ^ 2 ∂μW) ≤ Real.sqrt (P.DCO2 V Q zeroObs (Cζ*B) q) :=
    Real.sqrt_le_sqrt hBB
  have t1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 2 * a2 ^ 2)
  have t2 := mul_le_mul hE' hD' (Real.sqrt_nonneg _) (by positivity)
  have eC : (P.KVar V Q 1 * R ^ 2 + 2 * a1 ^ 2) / nR + 2 * a2 ^ 2 * (2 * (vL + Q.α * vR) / nR) +
      Real.sqrt (48 * (m4L + Q.α ^ 2 * m4R)) / nR * Real.sqrt (P.DCO2 V Q zeroObs (Cζ*B) q) + A / nR * Real.sqrt (P.DCO2 V Q zeroObs (Cζ*B) q) =
      (P.CObsL2N V Q (Cζ*B) q M4L M4R + A * Real.sqrt (P.DCO2 V Q zeroObs (Cζ*B) q)) / nR := by
    simp only [CObsL2N, R, K1, a1, a2, vL, vR, m4L, m4R]
    ring
  linarith

/-- **Annealed `L²`, variance and Chebyshev tail for observables depending on the row inputs**, given
`Var_w(E_g ζ_w(x_0)) ≤ V₀/n` and `E_w ζ_w(0)² < ∞`, for every `s ∈ [0, 1]`. -/
theorem weightTail [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    (hL : P.PL = mixM νL) (hR : P.PR = mixM νR)
    (hA : S.A.Nonempty) (hV : P.Φ V = V) (o : W → Frozen.Obs Sp)
    (hoc : Continuous fun p : W × Sp => (o p.1).Φ p.2) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    {lam T : W → ℝ} {B A : ℝ} (hw : InputWeight ((Measure.pi νL).prod (Measure.pi νR)) lam T q nR B A)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h2 : ∀ w z, ‖fderiv ℝ (o w).gΦ z‖ ≤ Cζ / nR * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (h00 : Integrable (fun w => (o w).Φ 0 ^ 2) ((Measure.pi νL).prod (Measure.pi νR)))
    (mNL : Integrable (fun ξ => g0sq P.FL ξ ^ (8 * (q + 1))) P.PL)
    (mNR : Integrable (fun ς => g0sq P.FR ς ^ (8 * (q + 1))) P.PR)
    {M4L M4R : ℝ}
    (h4L : ∀ i, ∫ x, (g0sq P.FL x - ∫ y, g0sq P.FL y ∂P.PL) ^ 4 ∂(νL i) ≤ M4L)
    (h4R : ∀ j, ∫ x, (g0sq P.FR x - ∫ y, g0sq P.FR y ∂P.PR) ^ 4 ∂(νR j) ≤ M4R)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {V₀ : ℝ}
    (hvar0 : variance (fun w : W =>
        ∫ g, (o w).Φ ((P.inst V w.1 w.2).core.X (θs 0 g)) ∂(gaussPi (NC ι κ K + 1))) ((Measure.pi νL).prod (Measure.pi νR)) ≤ V₀ / nR) :
    let c0 := ∫ x, (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs 0 x.2)) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))
    let C := 2 * (P.CObsL2N V Q (Cζ*B) q M4L M4R + A * Real.sqrt (P.DCO2 V Q zeroObs (Cζ*B) q)) + 2 * V₀
    Integrable (fun x => ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ∧
    ∫ x, ((o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR ∧
    variance (fun x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2))) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR ∧
    ∀ t : ℝ, 0 < t →
      (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) {x | t / Q.s ≤ |(o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs s x.2)) - c0|} ≤
        ENNReal.ofReal (C / t ^ 2) := by
  intro c0 C
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  set γ := gaussPi (NC ι κ K + 1)
  set μW := ((Measure.pi νL).prod (Measure.pi νR))
  set F : ℝ → W × (Fin (NC ι κ K + 1) → ℝ) → ℝ :=
    fun t x => (o x.1).Φ ((P.inst V x.1.1 x.1.2).core.X (θs t x.2))
  set μ0 : W → ℝ := fun w => ∫ g, F 0 (w, g) ∂γ
  have hFc : ∀ t, Continuous (F t) := fun t => hoc.comp (continuous_fst.prodMk (P.continuous_Xs V t))
  obtain ⟨htr_int, htr_le⟩ := P.weightTransfer V νL νR H hL hR hA hV o hoc hC q hw h1 h2 mNL mNR h4L h4R hs
  have hF02 : Integrable (fun x => F 0 x ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    P.weightF2 V νL νR H hL hR o hoc hC q hw h1 h00 mNL mNR ⟨le_rfl, zero_le_one⟩
  have hF0_int : Integrable (F 0) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    ((memLp_two_iff_integrable_sq (hFc 0).aestronglyMeasurable).2 hF02).integrable one_le_two
  have hc0_eq : c0 = ∫ w, μ0 w ∂μW := integral_prod _ hF0_int
  have hμ0_meas : AEStronglyMeasurable μ0 μW := (hFc 0).aestronglyMeasurable.integral_prod_right'
  have hμ0_2 : Integrable (fun w => μ0 w ^ 2) μW := by
    refine hF02.integral_prod_left.mono' (hμ0_meas.pow 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm : MemLp (fun g => F 0 (w, g)) 2 γ :=
      (memLp_two_iff_integrable_sq ((hFc 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
        ((((P.inst V w.1 w.2).core.pg_comp_X (Real.sqrt 0) (Real.sqrt (1 - 0)) (o w).p0).pow 2).integrable
          ((((hFc 0).comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable))
    have hv := variance_nonneg (fun g => F 0 (w, g)) γ
    rw [variance_eq_sub hm] at hv
    have heq : ∫ g, ((fun g => F 0 (w, g)) ^ 2) g ∂γ = ∫ g, F 0 (w, g) ^ 2 ∂γ := rfl
    rw [heq] at hv
    linarith
  have hμ0_sq : Integrable (fun w => (μ0 w - c0) ^ 2) μW := by
    have hμ0_1 : Integrable μ0 μW := ((memLp_two_iff_integrable_sq hμ0_meas).2 hμ0_2).integrable one_le_two
    have : (fun w => (μ0 w - c0) ^ 2) = fun w => μ0 w ^ 2 - 2 * c0 * μ0 w + c0 ^ 2 := by ext w; ring
    rw [this]
    exact (hμ0_2.sub (hμ0_1.const_mul _)).add (integrable_const _)
  have hμ0_var_eq : ∫ w, (μ0 w - c0) ^ 2 ∂μW = variance μ0 μW := by
    rw [variance_eq_integral hμ0_meas.aemeasurable, ← hc0_eq]
  have hμ0_prod : Integrable (fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
      (μ0 x.1 - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := hμ0_sq.comp_fst γ
  have hμ0_prod_int : ∫ x, (μ0 x.1 - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) = variance μ0 μW := by
    rw [integral_prod _ hμ0_prod]
    simp only [integral_const, probReal_univ, one_smul]
    exact hμ0_var_eq
  have hrhs_sq : Integrable (fun x => 2 * (F s x - μ0 x.1) ^ 2 + 2 * (μ0 x.1 - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    (htr_int.const_mul 2).add (hμ0_prod.const_mul 2)
  have hsq_int : Integrable (fun x => (F s x - c0) ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
    hrhs_sq.mono'
      (((hFc s).sub continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))])
  have hsq_le : ∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR := by
    refine (integral_mono hsq_int hrhs_sq fun x => by
      nlinarith [sq_nonneg ((F s x - μ0 x.1) - (μ0 x.1 - c0))]).trans ?_
    rw [integral_add (htr_int.const_mul 2) (hμ0_prod.const_mul 2), integral_const_mul,
      integral_const_mul, hμ0_prod_int]
    have : 2 * ((P.CObsL2N V Q (Cζ*B) q M4L M4R + A * Real.sqrt (P.DCO2 V Q zeroObs (Cζ*B) q)) / nR) + 2 * (V₀ / nR) = C / nR := by simp only [C]; ring
    have hv : variance μ0 μW ≤ V₀ / nR := hvar0
    linarith
  have hvar_le : variance (F s) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) ≤ C / nR := by
    have hFs2 : Integrable (fun x => F s x ^ 2) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
      P.weightF2 V νL νR H hL hR o hoc hC q hw h1 h00 mNL mNR hs
    have hm : MemLp (F s) 2 (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
      (memLp_two_iff_integrable_sq (hFc s).aestronglyMeasurable).2 hFs2
    have hFi := hm.integrable one_le_two
    rw [variance_eq_sub hm]
    have hexp : ∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) =
        (∫ x, F s x ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) - (∫ x, F s x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) ^ 2) +
        (∫ x, F s x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) - c0) ^ 2 := by
      have : (fun x => (F s x - c0) ^ 2) = fun x => (F s x ^ 2 - (2 * c0) * F s x) + c0 ^ 2 := by ext x; ring
      have hsub : Integrable (fun x => F s x ^ 2 - (2 * c0) * F s x) (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) :=
        hFs2.sub (hFi.const_mul (2 * c0))
      rw [this, integral_add hsub (integrable_const (c0 ^ 2)),
        integral_sub hFs2 (hFi.const_mul (2 * c0)), integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]; ring
    have heq2 : ∫ x, (F s ^ 2) x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) = ∫ x, F s x ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) := rfl
    rw [heq2]
    nlinarith [sq_nonneg (∫ x, F s x ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) - c0)]
  refine ⟨hsq_int, hsq_le, hvar_le, fun t ht => ?_⟩
  have hsub : {x | t / Q.s ≤ |F s x - c0|} ⊆ {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (F s x - c0)]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hmk := mul_meas_ge_le_lintegral₀ (μ := ((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))
    (f := fun x => ENNReal.ofReal ((F s x - c0) ^ 2))
    (((((hFc s).sub continuous_const).pow 2).measurable.ennreal_ofReal).aemeasurable)
    (ENNReal.ofReal ((t / Q.s) ^ 2))
  have hlint : ∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) =
      ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) :=
    (ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hpos : (0 : ENNReal) < ENNReal.ofReal ((t / Q.s) ^ 2) :=
    ENNReal.ofReal_pos.2 (sq_pos_of_pos (div_pos ht hs0))
  have hne : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ 0 := hpos.ne'
  have htop : ENNReal.ofReal ((t / Q.s) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) {x | t / Q.s ≤ |F s x - c0|}
      ≤ (((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1))) {x | ENNReal.ofReal ((t / Q.s) ^ 2) ≤ ENNReal.ofReal ((F s x - c0) ^ 2)} :=
        measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal ((F s x - c0) ^ 2) ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) / ENNReal.ofReal ((t / Q.s) ^ 2) := by
        rwa [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), mul_comm]
    _ = ENNReal.ofReal (∫ x, (F s x - c0) ^ 2 ∂(((Measure.pi νL).prod (Measure.pi νR)).prod (gaussPi (NC ι κ K + 1)))) / ENNReal.ofReal ((t / Q.s) ^ 2) := by rw [hlint]
    _ ≤ ENNReal.ofReal (C / nR) / ENNReal.ofReal ((t / Q.s) ^ 2) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsq_le) _
    _ = ENNReal.ofReal ((C / nR) / (t / Q.s) ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos (div_pos ht hs0))]
    _ = ENNReal.ofReal (C / t ^ 2) := by
        congr 1; rw [div_pow, Q.s_sq]; field_simp

end PopProb

end TransferNI

end GaussianComparison.MSR
