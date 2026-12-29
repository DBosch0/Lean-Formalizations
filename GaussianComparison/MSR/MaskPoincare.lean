import GaussianComparison.MSR.MaskDerivative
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

def attachPat (w : W) := ((fun i => (w.1 i,sL i)), (fun j => (w.2 j,sR j)))

lemma continuous_attachPat : Continuous (attachPat sL sR) :=
  (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk continuous_const).prodMk
    (continuous_pi fun j => ((continuous_apply j).comp continuous_snd).prodMk continuous_const)

lemma PopProb.maskedChain [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : ∀ p, RowFamC1 (P.FL.slice p) CL) (hCR : ∀ p, RowFamC1 (P.FR.slice p) CR)
    (o : W → Frozen.Obs Sp) (hoC : ContDiff ℝ 1 fun p : W × Sp => (o p.1).Φ p.2)
    {Cζ Cξ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ) {lam : W → ℝ} (hl0 : ∀ w, 0 ≤ lam w)
    (h1 : ∀ w z, ‖(o w).gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q)
    (hξ : ∀ w y, rowNormSq (fderiv ℝ (fun w' => (o w').Φ y) w) ≤
      Cξ ^ 2 / nR * (1 + ‖y‖ / Q.s + lam w) ^ (2 * q))
    (g : Fin (NC ι κ K + 1) → ℝ) :
    ContDiff ℝ 1 (fun w : W => (o w).Φ ((P.instAt V sL sR w.1 w.2).core.X (θs 0 g))) ∧
    ∀ w : W, rowNormSq (fderiv ℝ (fun w' : W => (o w').Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w) ≤
      (2 * (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) / nR *
        (1 + lam w) ^ (2 * q) * Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by
  set X : W → Sp := fun w => (P.instAt V sL sR w.1 w.2).core.X (θs 0 g)
  have hXcd : ContDiff ℝ 1 X := by
    have hl := hl0 0
    have hs := Q.s_pos
    refine (P.maskedDerivative V sL sR H hCL hCR (o 0) (Cζ := Cζ * (1 + lam 0) ^ q)
      (by positivity) q (fun z => ?_) g).1
    refine (h1 0 z).trans ((mul_le_mul_of_nonneg_left
      (one_add_pow_le (‖z‖ / Q.s) (lam 0) (by positivity) hl q) (by positivity : 0 ≤ Cζ / Q.s)).trans (le_of_eq ?_))
    ring
  set Ψ : W × Sp → ℝ := fun p => (o p.1).Φ p.2
  have hcomp : ContDiff ℝ 1 (fun w : W => Ψ (w, X w)) := hoC.comp (contDiff_id.prodMk hXcd)
  refine ⟨hcomp, fun w => ?_⟩
  have hsplit := fderiv_pair_split (hoC.differentiable one_ne_zero) (hXcd.differentiable one_ne_zero) w
  have e : (fun w' : W => (o w').Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) = fun w' => Ψ (w', X w') := rfl
  rw [e, hsplit]
  refine (rowNormSq_add_le _ _).trans ?_
  set KC : ℝ := max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)
  set Wt := Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g)
  set Λ := (1 + lam w) ^ (2 * q)
  have hB := (P.instAt V sL sR w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW1 : 1 ≤ Wt := Mask.one_le_Wt hB (θs 0 g)
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hl := hl0 w
  have hΛ0 : 0 ≤ Λ := by positivity
  -- `x`-part, with `C_ζ(1 + λ)^q`
  have hCw : 0 ≤ Cζ * (1 + lam w) ^ q := by positivity
  have h1w : ∀ z, ‖(o w).gΦ z‖ ≤ Cζ * (1 + lam w) ^ q / Q.s * (1 + ‖z‖ / Q.s) ^ q := fun z => by
    refine (h1 w z).trans ?_
    have := one_add_pow_le (‖z‖ / Q.s) (lam w) (by positivity) hl q
    calc Cζ / Q.s * (1 + ‖z‖ / Q.s + lam w) ^ q ≤ Cζ / Q.s * ((1 + lam w) ^ q * (1 + ‖z‖ / Q.s) ^ q) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hb2 : rowNormSq (fderiv ℝ (fun w' => Ψ (w, X w')) w) ≤
      KC ^ 2 * (Cζ * (1 + lam w) ^ q) ^ 2 / nR * Wt ^ (4 * (q + 1)) :=
    (P.maskedDerivative V sL sR H hCL hCR (o w) hCw q h1w g).2.2 w
  have eC : (Cζ * (1 + lam w) ^ q) ^ 2 = Cζ ^ 2 * Λ := by simp only [Λ]; rw [mul_pow, ← pow_mul]; ring_nf
  rw [eC] at hb2
  -- `ξ`-part
  have hb1 : rowNormSq (fderiv ℝ (fun w' => Ψ (w', X w)) w) ≤ Cξ ^ 2 / nR * Λ * Wt ^ (4 * (q + 1)) := by
    refine (hξ w (X w)).trans ?_
    have hk : 1 ≤ (P.instAt V sL sR w.1 w.2).core.κb (θs 0 g) ^ 5 := one_le_pow₀ (hB.hκ _)
    have hZ0 : 0 ≤ 1 + ‖X w‖ / Q.s := by positivity
    have hZ : 1 + ‖X w‖ / Q.s ≤ Wt := le_mul_of_one_le_left hZ0 hk
    have hsp := one_add_pow_le (‖X w‖ / Q.s) (lam w) (by positivity) hl (2 * q)
    have hZW : (1 + ‖X w‖ / Q.s) ^ (2 * q) ≤ Wt ^ (4 * (q + 1)) :=
      (pow_le_pow_left₀ hZ0 hZ _).trans (pow_le_pow_right₀ hW1 (by omega))
    have hc : 0 ≤ Cξ ^ 2 / nR := div_nonneg (sq_nonneg _) hn.le
    calc Cξ ^ 2 / nR * (1 + ‖X w‖ / Q.s + lam w) ^ (2 * q)
        ≤ Cξ ^ 2 / nR * (Λ * (1 + ‖X w‖ / Q.s) ^ (2 * q)) := mul_le_mul_of_nonneg_left hsp hc
      _ ≤ Cξ ^ 2 / nR * (Λ * Wt ^ (4 * (q + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZW hΛ0) hc
      _ = _ := by ring
  have e2 : (2 * KC ^ 2 * Cζ ^ 2 + 2 * Cξ ^ 2) / nR * Λ * Wt ^ (4 * (q + 1)) =
      2 * (Cξ ^ 2 / nR * Λ * Wt ^ (4 * (q + 1))) + 2 * (KC ^ 2 * (Cζ ^ 2 * Λ) / nR * Wt ^ (4 * (q + 1))) := by
    ring
  rw [e2]
  linarith

theorem PopProb.maskedPoincare
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [Nonempty ι] [Nonempty κ]
    {CpL CpR : ℝ} (hPL : HasPoincare μ CpL) (hPR : HasPoincare ν CpR)
    {Q : Consts ι κ} (H : P.QHyps Q) (q : ℕ) {F : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ}
    (hFc : Continuous F) (hFi : ∀ w, Integrable (fun g => F (w, g)) (gaussPi (NC ι κ K + 1)))
    (hF2 : Integrable (fun x => F x ^ 2) ((PW ι κ μ ν).prod (gaussPi (NC ι κ K + 1))))
    (hcd : ∀ g, ContDiff ℝ 1 fun w => F (w, g)) {Kf : ℝ} (hKf : 0 ≤ Kf)
    {Λ : W → ℝ} (hΛm : Measurable Λ) (hΛ0 : ∀ w, 0 ≤ Λ w)
    (hbd : ∀ g w, rowNormSq (fderiv ℝ (fun w' => F (w', g)) w) ≤
      Kf / nR * Λ w * Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)))
    (hLM : Integrable (fun w => Λ w * P.Mw V q (attachPat sL sR w)) (PW ι κ μ ν)) {LM : ℝ}
    (hLMb : ∫ w, Λ w * P.Mw V q (attachPat sL sR w) ∂(PW ι κ μ ν) ≤ LM) :
    variance (fun w : W => ∫ g, F (w, g) ∂(gaussPi (NC ι κ K + 1))) (PW ι κ μ ν) ≤
      max CpL CpR * Kf * LM / nR := by
  have := P.pL
  have := P.pR
  set γ := gaussPi (NC ι κ K + 1)
  set μW := PW ι κ μ ν
  set μ0 : W → ℝ := fun w => ∫ g, F (w, g) ∂γ
  set N := 4 * (q + 1)
  have hFLp : MemLp F 2 (μW.prod γ) := (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 hF2
  have hF0_int : Integrable F (μW.prod γ) := hFLp.integrable one_le_two
  have hμ0_int : Integrable μ0 μW := hF0_int.integral_prod_left
  -- For `γ`-a.e. `g`, `w ↦ F (w, g)` is in `L²(μW)` and integrable.
  have hae_Lp : ∀ᵐ g ∂γ, MemLp (fun w => F (w, g)) 2 μW :=
    ES.ae_memLp_slice hFLp
  have hm_mean : Measurable (fun g => ∫ w', F (w', g) ∂μW) :=
    hFc.stronglyMeasurable.integral_prod_left'.measurable
  -- Step 1: `evariance μ0 μW ≤ ∫⁻ g, evariance (fun w => F (w, g)) μW ∂γ` by Jensen + Tonelli.
  have hevar1 : evariance μ0 μW ≤ ∫⁻ g, evariance (fun w => F (w, g)) μW ∂γ := by
    have heq_mean : ∫ w', μ0 w' ∂μW = ∫ g, (∫ w', F (w', g) ∂μW) ∂γ := by
      rw [← integral_prod _ hF0_int, integral_prod_symm _ hF0_int]
    have hpt : ∀ w : W, ‖μ0 w - ∫ w', μ0 w' ∂μW‖ₑ ^ 2 ≤
        ∫⁻ g, ‖F (w, g) - ∫ w', F (w', g) ∂μW‖ₑ ^ 2 ∂γ := fun w => by
      have hi1 : Integrable (fun g => ∫ w', F (w', g) ∂μW) γ := hF0_int.integral_prod_right
      have e : μ0 w - ∫ w', μ0 w' ∂μW = ∫ g, (F (w, g) - ∫ w', F (w', g) ∂μW) ∂γ := by
        rw [heq_mean, ← integral_sub (hFi w) hi1]
      rw [e]
      exact sq_int_le γ ((hFi w).sub hi1).aestronglyMeasurable
    have hm_sub : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        ‖F x - ∫ w', F (w', x.2) ∂μW‖ₑ ^ 2 :=
      ((hFc.measurable.sub (hm_mean.comp measurable_snd)).eNorm).pow_const 2
    rw [evariance]
    calc ∫⁻ w, ‖μ0 w - ∫ w', μ0 w' ∂μW‖ₑ ^ 2 ∂μW
        ≤ ∫⁻ w, (∫⁻ g, ‖F (w, g) - ∫ w', F (w', g) ∂μW‖ₑ ^ 2 ∂γ) ∂μW := lintegral_mono hpt
      _ = ∫⁻ g, (∫⁻ w, ‖F (w, g) - ∫ w', F (w', g) ∂μW‖ₑ ^ 2 ∂μW) ∂γ :=
          lintegral_lintegral_swap hm_sub.aemeasurable
  -- Step 2: apply `row_poincare_gen` for `γ`-a.e. `g`.
  set Kfac : ℝ := Kf / nR
  have hKfac0 : 0 ≤ Kfac := div_nonneg hKf (nR_pos Q).le
  set Kpoin : ℝ := max CpL CpR
  have hKpoin0 : 0 ≤ Kpoin := hPL.hC.trans (le_max_left _ _)
  set Wf : W × (Fin (NC ι κ K + 1) → ℝ) → ℝ := fun x => Mask.Wt (P.instAt V sL sR x.1.1 x.1.2).core (θs 0 x.2) ^ N
  have hWf0 : ∀ x, 0 ≤ Wf x := fun x =>
    pow_nonneg (by have := Mask.one_le_Wt ((P.instAt V sL sR x.1.1 x.1.2).bhyps H.h3 H.h4 H.hQ) (θs 0 x.2); linarith) _
  have hWt_meas : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) => ENNReal.ofReal (Wf x) := by
    have hX_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        (P.instAt V sL sR x.1.1 x.1.2).core.X (θs 0 x.2) := by
      have h := (P.continuous_Xs (ι := ι) (κ := κ) V 0).comp (show Continuous (fun x : W × (Fin (NC ι κ K + 1) → ℝ) => (attachPat sL sR x.1,x.2)) from ((continuous_attachPat sL sR).comp continuous_fst).prodMk continuous_snd)
      exact h
    have hκ_c : Continuous fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        (P.instAt V sL sR x.1.1 x.1.2).core.κb (θs 0 x.2) := by
      have e : ∀ x : W × (Fin (NC ι κ K + 1) → ℝ),
          (P.instAt V sL sR x.1.1 x.1.2).core.κb (θs 0 x.2) =
            (1 + (1 + (P.instAt V sL sR (fun _ : ι => (0 : ℝ)) (fun _ : κ => (0 : ℝ))).cH +
              ‖(P.instAt V sL sR (fun _ : ι => (0 : ℝ)) (fun _ : κ => (0 : ℝ))).data.S0‖)) ^ ((Cols.glay ι κ S).m - 1) :=
        fun x => by
          show CData.κb _ _ _ (θs 0 x.2) = _
          simp only [CData.κb, CData.βb, Frozen.Core.thS, Frozen.Core.th, Real.sqrt_zero, abs_zero, zero_mul,
            add_zero, sub_zero, Real.sqrt_one, one_pow, one_mul]
          rfl
      simp_rw [e]; exact continuous_const
    have hWt_c : Continuous Wf := by
      simp only [Wf]; unfold Mask.Wt
      exact ((hκ_c.pow 5).mul (continuous_const.add (hX_c.norm.div_const _))).pow _
    exact ENNReal.continuous_ofReal.comp hWt_c |>.measurable
  have hevar2 : ∫⁻ g, evariance (fun w => F (w, g)) μW ∂γ ≤
      ENNReal.ofReal Kpoin * ENNReal.ofReal Kfac *
        ∫⁻ w, ENNReal.ofReal (Λ w) * (∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ) ∂μW := by
    have hpt_g : ∀ᵐ g ∂γ, evariance (fun w => F (w, g)) μW ≤
        ENNReal.ofReal Kpoin * ∫⁻ w, ENNReal.ofReal (Kfac * Λ w * Wf (w, g)) ∂μW := by
      filter_upwards [hae_Lp] with g hg
      exact row_poincare_gen μ ν hPL hPR (hcd g) hg (hbd g)
    refine (lintegral_mono_ae hpt_g).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpull : ∀ g, ∫⁻ w, ENNReal.ofReal (Kfac * Λ w * Wf (w, g)) ∂μW =
        ENNReal.ofReal Kfac * ∫⁻ w, ENNReal.ofReal (Λ w) * ENNReal.ofReal (Wf (w, g)) ∂μW := fun g => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hKfac0 (hΛ0 w)), ENNReal.ofReal_mul hKfac0, mul_assoc]
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    have hj : Measurable fun x : W × (Fin (NC ι κ K + 1) → ℝ) =>
        ENNReal.ofReal (Λ x.1) * ENNReal.ofReal (Wf x) :=
      ((hΛm.comp measurable_fst).ennreal_ofReal).mul hWt_meas
    rw [← lintegral_lintegral_swap hj.aemeasurable]
    refine le_of_eq (congrArg _ (congrArg _ (lintegral_congr fun w => ?_)))
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step 3: bound the inner `g`-integral by `M_w`.
  have hMw_bound : ∫⁻ w, ENNReal.ofReal (Λ w) * (∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ) ∂μW ≤
      ENNReal.ofReal LM := by
    have hinner : ∀ w : W, ENNReal.ofReal (Λ w) * ∫⁻ g, ENNReal.ofReal (Wf (w, g)) ∂γ ≤
        ENNReal.ofReal (Λ w * P.Mw V q (attachPat sL sR w)) := fun w => by
      have hi := (Mask.pg_Wt_s (P.instAt V sL sR w.1 w.2).core 0 N).integrable
        (Mask.continuous_Wt_s (P.instAt V sL sR w.1 w.2).core 0 N).aestronglyMeasurable
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g => hWf0 (w, g)),
        ENNReal.ofReal_mul (hΛ0 w)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (P.moments_w V H.hα (attachPat sL sR w) q ⟨le_rfl, zero_le_one⟩)) _
    refine (lintegral_mono hinner).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hLM
      (ae_of_all _ fun w => mul_nonneg (hΛ0 w) (P.Mw_nonneg V H q (attachPat sL sR w)))]
    exact ENNReal.ofReal_le_ofReal hLMb
  -- Step 4: conclude.
  have hLM0 : 0 ≤ LM := (integral_nonneg fun w => mul_nonneg (hΛ0 w) (P.Mw_nonneg V H q (attachPat sL sR w))).trans hLMb
  have hevar_all : evariance μ0 μW ≤ ENNReal.ofReal (Kpoin * Kf * LM / nR) := by
    refine (hevar1.trans hevar2).trans ?_
    refine (mul_le_mul_right hMw_bound _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hKpoin0, ← ENNReal.ofReal_mul (mul_nonneg hKpoin0 hKfac0)]
    congr 1; simp only [Kfac]; ring
  rw [variance]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hevar_all).trans
    (le_of_eq (ENNReal.toReal_ofReal (div_nonneg (by positivity) (nR_pos Q).le)))

end GaussianComparison.MSR
