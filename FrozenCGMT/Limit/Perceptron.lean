/-
Paper III, `rem:perceptron` and what follows it: the Ising perceptron at margin `0` (`prop:frozenkm`,
`lem:frozenred`, `cor:frozencap`, `prop:percval`).

**Status: proved, no `sorry`.** `prop_frozenkm`, `lem_frozenred`, `cor_frozencap` and `prop_percval` are proved.
`sinf` is valued in `EReal` because `inf_{q ∈ [0,1)} s_α(q) = -∞` for `α > 4/π`.

Formulation.
* `z, z₀, z₁` are independent standard Gaussians; expectations over them are integrals against
  `gaussianReal 0 1` (nested for `E_{z₀} log E_{z₁}`).
* The model: `I_R = {±1}^p` (`cubeCode`), `I_L = {L ∈ 𝕊_L : L ≥ 0}` (`percL`), `f = 0`, `Q_L = 1`; one level below the
  root (`r = 1`, `B = (B₀, 1)`, `κ₁ = κ`). `𝒫^sh_1` is `Psh` of `Hier.lean`.
* `liminf_n`/`limsup_n` are `Filter.liminf`/`Filter.limsup` of real sequences (the sequences are bounded, which is part
  of what is to be proved).
* The identification of the threshold with `α_KM ≈ 0.8330786` (the minimum of `s_α` is at the RS saddle) is
  numerical and is not stated.
-/
import FrozenCGMT.Limit.Cube

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-- The standard Gaussian law. -/
abbrev N01 : Measure ℝ := gaussianReal 0 1

/-- `e₁(B₀) = −E log Φ(−√(B₀/(1−B₀)) z)`. -/
def e1 (B0 : ℝ) : ℝ := -∫ z, log (PhiN (-√(B0 / (1 - B0)) * z)) ∂N01

/-- The frozen functional `G(B₀,a,t) = e₁(B₀) − α⁻¹ E_{z₀} log E_{z₁} e^{√α|√a z₀ + √t z₁|} + (a(1−B₀) + t)/2`
(`eq:frozenG`). -/
def Gfz (α B0 a t : ℝ) : ℝ :=
  e1 B0 - α⁻¹ * ∫ z0, log (∫ z1, exp (√α * |√a * z0 + √t * z1|) ∂N01) ∂N01 + (a * (1 - B0) + t) / 2

/-- `G_∞(B₀,a) = e₁(B₀) − α⁻¹[E log(2 cosh(√(αa) z)) − αa(1−B₀)/2]`. -/
def Ginf (α B0 a : ℝ) : ℝ := e1 B0 - α⁻¹ * ((∫ z, log (2 * cosh (√(α * a) * z)) ∂N01) - α * a * (1 - B0) / 2)

/-- The replica-symmetric entropy
`s_α(q) = sup_{q̂≥0} [E log(2 cosh(√q̂ z)) − q̂(1−q)/2] + α E log Φ(√(q/(1−q)) z)`. -/
def salpha (α q : ℝ) : ℝ :=
  sSup ((fun qh => (∫ z, log (2 * cosh (√qh * z)) ∂N01) - qh * (1 - q) / 2) '' Set.Ici 0) +
    α * ∫ z, log (PhiN (√(q / (1 - q)) * z)) ∂N01

/-- `inf_{q∈[0,1)} s_α(q)` in `EReal` (can be `-∞` for large `α`, e.g. `α > 4/π`). -/
def sinf (α : ℝ) : EReal := ⨅ q ∈ Set.Ico (0 : ℝ) 1, (salpha α q : EReal)

private lemma N01_map_neg : N01.map (fun z : ℝ => -z) = N01 := by
  have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) (-1)
  simpa [N01, neg_one_mul] using h

private lemma integral_N01_neg (f : ℝ → ℝ) : ∫ z, f (-z) ∂N01 = ∫ z, f z ∂N01 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) N01 N01 :=
    ⟨(MeasurableEquiv.neg ℝ).measurable, N01_map_neg⟩
  exact hmp.integral_comp' f

private lemma e1_eq_pos (B0 : ℝ) : e1 B0 = -∫ z, log (PhiN (√(B0 / (1 - B0)) * z)) ∂N01 := by
  rw [e1]
  congr 1
  have h := integral_N01_neg (fun z => log (PhiN (√(B0 / (1 - B0)) * z)))
  simpa [mul_neg, neg_mul] using h

private lemma continuous_PhiN : Continuous PhiN :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_PhiN x).continuousAt

private lemma PhiN_neg (x : ℝ) : PhiN (-x) = 1 - PhiN x := by
  have h1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := 1) one_ne_zero
  have hint : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) volume :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hsym : ∀ t : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 (-t) = ProbabilityTheory.gaussianPDFReal 0 1 t := by
    intro t; simp [ProbabilityTheory.gaussianPDFReal]
  have hneg : PhiN (-x) = ∫ t in Set.Ici x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
    rw [PhiN_eq_integral, ← MeasureTheory.integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Ici]
    have htrans := MeasureTheory.integral_neg_eq_self
      ((Set.Iic (-x)).indicator (ProbabilityTheory.gaussianPDFReal 0 1)) volume
    rw [← htrans]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : x ≤ t
    · have ht1 : -t ∈ Set.Iic (-x) := Set.mem_Iic.2 (neg_le_neg ht)
      have ht2 : t ∈ Set.Ici x := Set.mem_Ici.2 ht
      rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, hsym]
    · have ht1 : -t ∉ Set.Iic (-x) := fun h => ht (le_of_neg_le_neg (Set.mem_Iic.1 h))
      have ht2 : t ∉ Set.Ici x := fun h => ht (Set.mem_Ici.1 h)
      rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
  have hIci : ∫ t in Set.Ici x, ProbabilityTheory.gaussianPDFReal 0 1 t =
      ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal 0 1 t :=
    setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici.symm
  have hsplit := integral_add_compl (s := Set.Iic x) measurableSet_Iic hint
  rw [Set.compl_Iic, ← PhiN_eq_integral, ← hIci, ← hneg, h1] at hsplit
  linarith

private lemma PhiN_zero : PhiN 0 = 1 / 2 := by
  have h := PhiN_neg 0
  rw [neg_zero] at h
  linarith

private lemma tendsto_PhiN_atBot : Tendsto PhiN atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 - PhiN (-x)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_PhiN_atTop.comp tendsto_neg_atBot_atTop)
  rw [sub_self] at h1
  refine h1.congr fun x => ?_
  have := PhiN_neg x; linarith

private lemma integral_PhiN_mul (c : ℝ) : ∫ z, PhiN (c * z) ∂N01 = 1 / 2 := by
  have hint : Integrable (fun z => PhiN (c * z)) N01 := by
    refine Integrable.of_bound (continuous_PhiN.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (PhiN_pos _)]
    exact PhiN_le_one _
  have h1 : ∫ z, PhiN (c * z) ∂N01 = ∫ z, (1 - PhiN (c * z)) ∂N01 := by
    rw [← integral_N01_neg (fun z => PhiN (c * z))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mul_neg, PhiN_neg]
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at h1
  linarith

private lemma integrable_N01_id : Integrable (fun z : ℝ => z) N01 := by
  have h2 := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable one_le_two
  exact h2

private lemma integrable_N01_abs : Integrable (fun z : ℝ => |z|) N01 :=
  integrable_N01_id.abs

private lemma integrable_N01_sq : Integrable (fun z : ℝ => z ^ 2) N01 := by
  have h2 := ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2
  simpa [Real.norm_eq_abs, sq_abs] using h2.integrable_sq

private lemma integrable_log_PhiN_mul (c : ℝ) : Integrable (fun z => log (PhiN (c * z))) N01 := by
  have hcont : Continuous (fun z => log (PhiN (c * z))) :=
    (continuous_PhiN.comp (continuous_const.mul continuous_id)).log fun z => (PhiN_pos _).ne'
  have hbd : ∀ x : ℝ, |log (PhiN x)| ≤ log 2 + |log (√(2 * π))| + (|x| + 1) ^ 2 / 2 := by
    intro x
    have hle0 : log (PhiN x) ≤ 0 := log_nonpos (PhiN_pos x).le (PhiN_le_one x)
    rw [abs_of_nonpos hle0]
    by_cases hx : 0 ≤ x
    · have hmono : PhiN 0 ≤ PhiN x := by
        rw [PhiN, PhiN]
        exact measureReal_mono (Set.Iic_subset_Iic.2 hx) (measure_ne_top _ _)
      have hlg : -log 2 ≤ log (PhiN x) := by
        calc -log 2 = log (1 / 2) := by rw [one_div, log_inv]
          _ = log (PhiN 0) := by rw [PhiN_zero]
          _ ≤ log (PhiN x) := log_le_log (PhiN_pos 0) hmono
      have : 0 ≤ |log (√(2 * π))| + (|x| + 1) ^ 2 / 2 := by positivity
      linarith
    · push Not at hx
      have hlow : (√(2 * π))⁻¹ * exp (-(x - 1) ^ 2 / 2) ≤ PhiN x := by
        rw [PhiN_eq_integral]
        have hpdf_nn : ∀ t, 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 t :=
          fun t => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t
        have hsub : ∫ t in Set.Ioo (x - 1) x, ProbabilityTheory.gaussianPDFReal 0 1 t ≤
            ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t :=
          setIntegral_mono_set (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
            (Eventually.of_forall hpdf_nn) (Eventually.of_forall fun _ ht => ht.2.le)
        refine le_trans ?_ hsub
        have hconst : (√(2 * π))⁻¹ * exp (-(x - 1) ^ 2 / 2) =
            ∫ _ in Set.Ioo (x - 1) x, ((√(2 * π))⁻¹ * exp (-(x - 1) ^ 2 / 2)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
          ring
        rw [hconst]
        refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioo fun t ht => ?_
        simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        have hsq : t ^ 2 ≤ (x - 1) ^ 2 := by nlinarith [ht.1, ht.2]
        linarith
      have hlg : log ((√(2 * π))⁻¹ * exp (-(x - 1) ^ 2 / 2)) ≤ log (PhiN x) :=
        log_le_log (by positivity) hlow
      rw [log_mul (by positivity) (exp_pos _).ne', log_inv, log_exp] at hlg
      have hsq_eq : (x - 1) ^ 2 = (|x| + 1) ^ 2 := by rw [abs_of_neg hx]; ring
      rw [hsq_eq] at hlg
      have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
      have habs : log (√(2 * π)) ≤ |log (√(2 * π))| := le_abs_self _
      linarith
  have hdom : Integrable (fun z : ℝ => log 2 + |log (√(2 * π))| + (|c * z| + 1) ^ 2 / 2) N01 := by
    have heq : (fun z : ℝ => log 2 + |log (√(2 * π))| + (|c * z| + 1) ^ 2 / 2) =
        fun z => (log 2 + |log (√(2 * π))| + 1 / 2) + (c ^ 2 / 2) * z ^ 2 + |c| * |z| := by
      ext z; rw [abs_mul]; ring_nf; rw [sq_abs, sq_abs]
    rw [heq]
    exact ((integrable_const _).add (integrable_N01_sq.const_mul _)).add (integrable_N01_abs.const_mul _)
  exact hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hbd (c * z))

private lemma integral_log_PhiN_mul_le (c : ℝ) : ∫ z, log (PhiN (c * z)) ∂N01 ≤ -log 2 := by
  have hint_phi : Integrable (fun z => PhiN (c * z)) N01 := by
    refine Integrable.of_bound (continuous_PhiN.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (PhiN_pos _)]
    exact PhiN_le_one _
  have hpt : ∀ z : ℝ, log (PhiN (c * z)) ≤ 2 * PhiN (c * z) - 1 - log 2 := fun z => by
    have hpos : 0 < PhiN (c * z) := PhiN_pos _
    have h1 := Real.log_le_sub_one_of_pos (mul_pos two_pos hpos)
    rw [Real.log_mul two_ne_zero hpos.ne'] at h1
    linarith
  have hsub1 : Integrable (fun z => 2 * PhiN (c * z) - 1) N01 :=
    (hint_phi.const_mul 2).sub (integrable_const 1)
  have hint_rhs : Integrable (fun z => 2 * PhiN (c * z) - 1 - log 2) N01 :=
    hsub1.sub (integrable_const (log 2))
  have hmono := integral_mono (integrable_log_PhiN_mul c) hint_rhs hpt
  rw [integral_sub hsub1 (integrable_const (log 2)),
    integral_sub (hint_phi.const_mul 2) (integrable_const 1),
    integral_const_mul, integral_PhiN_mul c, integral_const, integral_const, probReal_univ, one_smul, one_smul] at hmono
  linarith

private lemma integral_N01_eq_pdf (f : ℝ → ℝ) :
    ∫ z, f z ∂N01 = ∫ z, ProbabilityTheory.gaussianPDFReal 0 1 z * f z := by
  rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ProbabilityTheory.gaussianPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)]

private lemma pdf_mul_exp_eq (a b e1 e2 d : ℝ) (h : -a ^ 2 / 2 + b = e1 + e2 + -d ^ 2 / 2) :
    ProbabilityTheory.gaussianPDFReal 0 1 a * exp b =
      (exp e1 * exp e2) * ProbabilityTheory.gaussianPDFReal 0 1 d := by
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc (√(2 * π))⁻¹ * exp (-a ^ 2 / 2) * exp b
      = (√(2 * π))⁻¹ * exp (-a ^ 2 / 2 + b) := by rw [mul_assoc, ← exp_add]
    _ = (√(2 * π))⁻¹ * exp (e1 + e2 + -d ^ 2 / 2) := by rw [h]
    _ = (exp e1 * exp e2) * ((√(2 * π))⁻¹ * exp (-d ^ 2 / 2)) := by
        rw [exp_add, exp_add]; ring

private lemma integral_exp_abs_gauss {c h s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∫ z, exp (c * |h + s * z|) ∂N01 =
      exp (c ^ 2 * s ^ 2 / 2) *
        (exp (c * h) * PhiN (h / s + c * s) + exp (-c * h) * PhiN (-h / s + c * s)) := by
  rw [integral_N01_eq_pdf]
  have hint_pos : Integrable (fun z : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * (h + s * z))) volume := by
    have heq : (fun z : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * (h + s * z))) =
        fun z => (exp (c ^ 2 * s ^ 2 / 2) * exp (c * h)) * ProbabilityTheory.gaussianPDFReal 0 1 (z - c * s) :=
      funext fun z => pdf_mul_exp_eq z _ _ _ _ (by ring)
    rw [heq]
    exact ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).comp_sub_right (c * s)).const_mul _
  have hint_neg : Integrable (fun z : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 z * exp (-c * (h + s * z))) volume := by
    have heq : (fun z : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 z * exp (-c * (h + s * z))) =
        fun z => (exp (c ^ 2 * s ^ 2 / 2) * exp (-c * h)) * ProbabilityTheory.gaussianPDFReal 0 1 (z + c * s) :=
      funext fun z => pdf_mul_exp_eq z _ _ _ _ (by ring)
    rw [heq]
    exact ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).comp_add_right (c * s)).const_mul _
  have hint_abs : Integrable (fun z : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * |h + s * z|)) volume := by
    have hcont : Continuous (fun z : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * |h + s * z|)) := by
      unfold ProbabilityTheory.gaussianPDFReal; fun_prop
    refine (hint_pos.add hint_neg).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z) (exp_pos _).le)]
    dsimp only [Pi.add_apply]
    rcases le_total 0 (h + s * z) with hge | hle
    · rw [abs_of_nonneg hge]
      have : 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 z * exp (-c * (h + s * z)) :=
        mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z) (exp_pos _).le
      linarith
    · rw [abs_of_nonpos hle, show c * -(h + s * z) = -c * (h + s * z) by ring]
      have : 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * (h + s * z)) :=
        mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z) (exp_pos _).le
      linarith
  rw [← integral_add_compl measurableSet_Ici hint_abs, Set.compl_Ici]
  have h1 : ∫ z in Set.Ici (-h / s), ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * |h + s * z|) =
      exp (c ^ 2 * s ^ 2 / 2) * exp (c * h) * PhiN (h / s + c * s) := by
    have hcongr : ∫ z in Set.Ici (-h / s), ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * |h + s * z|) =
        ∫ z in Set.Ici (-h / s),
          (exp (c ^ 2 * s ^ 2 / 2) * exp (c * h)) * ProbabilityTheory.gaussianPDFReal 0 1 (c * s - z) := by
      refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
      have hge : 0 ≤ h + s * z := by
        have := (div_le_iff₀ hs).1 (Set.mem_Ici.1 hz)
        linarith
      rw [abs_of_nonneg hge]
      exact pdf_mul_exp_eq z _ _ _ _ (by ring)
    rw [hcongr, MeasureTheory.integral_const_mul, PhiN_eq_integral]
    refine congrArg (fun u => (exp (c ^ 2 * s ^ 2 / 2) * exp (c * h)) * u) ?_
    rw [← MeasureTheory.integral_indicator measurableSet_Ici, ← MeasureTheory.integral_indicator measurableSet_Iic]
    have htrans := MeasureTheory.integral_sub_left_eq_self
      ((Set.Iic (h / s + c * s)).indicator (ProbabilityTheory.gaussianPDFReal 0 1)) volume (c * s)
    rw [← htrans]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : -h / s ≤ z
    · have hz1 : z ∈ Set.Ici (-h / s) := Set.mem_Ici.2 hz
      have hz2 : c * s - z ∈ Set.Iic (h / s + c * s) := Set.mem_Iic.2 (by rw [neg_div] at hz; linarith)
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2]
    · have hz1 : z ∉ Set.Ici (-h / s) := fun hmem => hz (Set.mem_Ici.1 hmem)
      have hz2 : c * s - z ∉ Set.Iic (h / s + c * s) := fun hmem => hz (by rw [neg_div]; linarith [Set.mem_Iic.1 hmem])
      rw [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2]
  have h2 : ∫ z in Set.Iio (-h / s), ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * |h + s * z|) =
      exp (c ^ 2 * s ^ 2 / 2) * exp (-c * h) * PhiN (-h / s + c * s) := by
    have hcongr : ∫ z in Set.Iio (-h / s), ProbabilityTheory.gaussianPDFReal 0 1 z * exp (c * |h + s * z|) =
        ∫ z in Set.Iio (-h / s),
          (exp (c ^ 2 * s ^ 2 / 2) * exp (-c * h)) * ProbabilityTheory.gaussianPDFReal 0 1 (z + c * s) := by
      refine setIntegral_congr_fun measurableSet_Iio fun z hz => ?_
      have hlt : h + s * z < 0 := by
        have := (lt_div_iff₀ hs).1 (Set.mem_Iio.1 hz)
        linarith
      rw [abs_of_neg hlt]
      exact pdf_mul_exp_eq z _ _ _ _ (by ring)
    rw [hcongr, MeasureTheory.integral_const_mul, PhiN_eq_integral]
    refine congrArg (fun u => (exp (c ^ 2 * s ^ 2 / 2) * exp (-c * h)) * u) ?_
    rw [← setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Iio, ← MeasureTheory.integral_indicator measurableSet_Iio]
    have htrans := MeasureTheory.integral_add_right_eq_self (μ := volume)
      ((Set.Iio (-h / s + c * s)).indicator (ProbabilityTheory.gaussianPDFReal 0 1)) (c * s)
    rw [← htrans]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z < -h / s
    · have hz1 : z ∈ Set.Iio (-h / s) := Set.mem_Iio.2 hz
      have hz2 : z + c * s ∈ Set.Iio (-h / s + c * s) := Set.mem_Iio.2 (by linarith)
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2]
    · have hz1 : z ∉ Set.Iio (-h / s) := fun hmem => hz (Set.mem_Iio.1 hmem)
      have hz2 : z + c * s ∉ Set.Iio (-h / s + c * s) := fun hmem => hz (by linarith [Set.mem_Iio.1 hmem])
      rw [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2]
  rw [h1, h2]; ring

private def Ffz (α h t : ℝ) : ℝ :=
  exp (√α * h) * PhiN (h / √t + √(α * t)) + exp (-√α * h) * PhiN (-h / √t + √(α * t))

private lemma Ffz_pos (α h t : ℝ) : 0 < Ffz α h t :=
  add_pos (mul_pos (exp_pos _) (PhiN_pos _)) (mul_pos (exp_pos _) (PhiN_pos _))

private lemma Ffz_le_two_cosh (α h t : ℝ) : Ffz α h t ≤ 2 * cosh (√α * h) := by
  have h2c : 2 * cosh (√α * h) = exp (√α * h) + exp (-(√α * h)) := by rw [Real.cosh_eq]; ring
  rw [Ffz, h2c]
  have h1 : exp (√α * h) * PhiN (h / √t + √(α * t)) ≤ exp (√α * h) :=
    mul_le_of_le_one_right (exp_pos _).le (PhiN_le_one _)
  have h2 : exp (-√α * h) * PhiN (-h / √t + √(α * t)) ≤ exp (-(√α * h)) := by
    rw [show -√α * h = -(√α * h) by ring]
    exact mul_le_of_le_one_right (exp_pos _).le (PhiN_le_one _)
  linarith

private lemma hasDerivAt_Ffz {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (h : ℝ) :
    HasDerivAt (Ffz α h) ((√(2 * π))⁻¹ * exp (-h ^ 2 / (2 * t) - α * t / 2) * (√α / √t)) t := by
  have hst : 0 < √t := sqrt_pos.2 ht
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsqt : √t ^ 2 = t := sq_sqrt ht.le
  have hsqα : √α ^ 2 = α := sq_sqrt hα.le
  have hsqrt_at : √(α * t) = √α * √t := sqrt_mul hα.le t
  have hd_arg : ∀ c : ℝ, HasDerivAt (fun x : ℝ => c / √x + √(α * x))
      (-c / (2 * t * √t) + √α / (2 * √t)) t := fun c => by
    have hd1 : HasDerivAt (fun x : ℝ => c / √x) (-c / (2 * t * √t)) t := by
      have := (hasDerivAt_const t c).fun_div (hasDerivAt_sqrt ht.ne') hst.ne'
      rw [show (0 * √t - c * (1 / (2 * √t))) / √t ^ 2 = -c / (2 * t * √t) by
        rw [hsqt]; field_simp [ht.ne', hst.ne']; ring] at this
      exact this
    have hd2 : HasDerivAt (fun x : ℝ => √(α * x)) (√α / (2 * √t)) t := by
      have hd_mul : HasDerivAt (fun x : ℝ => α * x) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      have := hd_mul.sqrt (by positivity)
      rw [show α / (2 * √(α * t)) = √α / (2 * √t) by
        rw [hsqrt_at]; field_simp [hsα.ne', hst.ne']; rw [hsqα]] at this
      exact this
    exact hd1.fun_add hd2
  have hd_p : HasDerivAt (fun x => exp (√α * h) * PhiN (h / √x + √(α * x)))
      (exp (√α * h) * (ProbabilityTheory.gaussianPDFReal 0 1 (h / √t + √(α * t)) *
        (-h / (2 * t * √t) + √α / (2 * √t)))) t := by
    have hcomp : HasDerivAt (fun x => PhiN (h / √x + √(α * x)))
        (ProbabilityTheory.gaussianPDFReal 0 1 (h / √t + √(α * t)) *
          (-h / (2 * t * √t) + √α / (2 * √t))) t := by
      simpa [Function.comp_def] using (hasDerivAt_PhiN _).comp t (hd_arg h)
    exact hcomp.const_mul (exp (√α * h))
  have hd_m : HasDerivAt (fun x => exp (-√α * h) * PhiN (-h / √x + √(α * x)))
      (exp (-√α * h) * (ProbabilityTheory.gaussianPDFReal 0 1 (-h / √t + √(α * t)) *
        (-(-h) / (2 * t * √t) + √α / (2 * √t)))) t := by
    have hcomp : HasDerivAt (fun x => PhiN (-h / √x + √(α * x)))
        (ProbabilityTheory.gaussianPDFReal 0 1 (-h / √t + √(α * t)) *
          (-(-h) / (2 * t * √t) + √α / (2 * √t))) t := by
      simpa [Function.comp_def] using (hasDerivAt_PhiN _).comp t (hd_arg (-h))
    exact hcomp.const_mul (exp (-√α * h))
  have hsqt4 : √t ^ 4 = t ^ 2 := by rw [show √t ^ 4 = (√t ^ 2) ^ 2 by ring, hsqt]
  have hpdf_p : exp (√α * h) * ProbabilityTheory.gaussianPDFReal 0 1 (h / √t + √(α * t)) =
      (√(2 * π))⁻¹ * exp (-h ^ 2 / (2 * t) - α * t / 2) := by
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
    congr 2
    rw [hsqrt_at]
    field_simp [ht.ne', hst.ne']
    ring_nf; rw [hsqt4, hsqt, hsqα]; ring
  have hpdf_m : exp (-√α * h) * ProbabilityTheory.gaussianPDFReal 0 1 (-h / √t + √(α * t)) =
      (√(2 * π))⁻¹ * exp (-h ^ 2 / (2 * t) - α * t / 2) := by
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
    congr 2
    rw [hsqrt_at]
    field_simp [ht.ne', hst.ne']
    ring_nf; rw [hsqt4, hsqt, hsqα]; ring
  have hsum := hd_p.fun_add hd_m
  have hval : (√(2 * π))⁻¹ * exp (-h ^ 2 / (2 * t) - α * t / 2) * (√α / √t) =
      exp (√α * h) * (ProbabilityTheory.gaussianPDFReal 0 1 (h / √t + √(α * t)) *
        (-h / (2 * t * √t) + √α / (2 * √t))) +
      exp (-√α * h) * (ProbabilityTheory.gaussianPDFReal 0 1 (-h / √t + √(α * t)) *
        (-(-h) / (2 * t * √t) + √α / (2 * √t))) := by
    rw [← mul_assoc, hpdf_p, ← mul_assoc, hpdf_m]; ring
  rw [hval]; exact hsum

private lemma strictMonoOn_Ffz {α : ℝ} (hα : 0 < α) (h : ℝ) : StrictMonoOn (Ffz α h) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun t ht => (hasDerivAt_Ffz hα (Set.mem_Ioi.1 ht) h).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have ht0 : 0 < t := ht
    rw [(hasDerivAt_Ffz hα ht0 h).deriv]
    positivity

private lemma tendsto_Ffz_nhdsWithin_zero {α : ℝ} (hα : 0 < α) (h : ℝ) :
    Tendsto (Ffz α h) (𝓝[>] 0) (𝓝 (exp (√α * |h|))) := by
  have hsq : Tendsto (fun t : ℝ => √(α * t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => √(α * t)) (𝓝 0) (𝓝 (√(α * 0))) :=
      (continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
    rw [mul_zero, sqrt_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ => (√t)⁻¹) (𝓝[>] 0) atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto Real.sqrt (𝓝 0) (𝓝 (√0)) := continuous_sqrt.continuousAt
      rw [sqrt_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sqrt_pos.2 ht
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have h1 : Tendsto (fun t : ℝ => h / √t + √(α * t)) (𝓝[>] 0) atBot := by
      have ha : Tendsto (fun t : ℝ => h * (√t)⁻¹) (𝓝[>] 0) atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg hneg hinv
      simpa [div_eq_mul_inv] using ha.atBot_add hsq
    have h2 : Tendsto (fun t : ℝ => -h / √t + √(α * t)) (𝓝[>] 0) atTop := by
      have ha : Tendsto (fun t : ℝ => (-h) * (√t)⁻¹) (𝓝[>] 0) atTop :=
        Filter.Tendsto.const_mul_atTop (by linarith) hinv
      simpa [div_eq_mul_inv] using ha.atTop_add hsq
    have htot := ((tendsto_PhiN_atBot.comp h1).const_mul (exp (√α * h))).add
      ((tendsto_PhiN_atTop.comp h2).const_mul (exp (-√α * h)))
    have hval : exp (√α * h) * 0 + exp (-√α * h) * 1 = exp (√α * |h|) := by
      rw [mul_zero, zero_add, mul_one, abs_of_neg hneg]; congr 1; ring
    rw [hval] at htot
    exact htot
  · have htot : Tendsto (fun t : ℝ => exp (√α * 0) * PhiN (0 / √t + √(α * t)) +
        exp (-√α * 0) * PhiN (-0 / √t + √(α * t))) (𝓝[>] 0)
        (𝓝 (1 * PhiN 0 + 1 * PhiN 0)) := by
      have h0 : Tendsto (fun t : ℝ => PhiN (√(α * t))) (𝓝[>] 0) (𝓝 (PhiN 0)) :=
        continuous_PhiN.continuousAt.tendsto.comp hsq
      simpa using (h0.const_mul 1).add (h0.const_mul 1)
    have hval : 1 * PhiN 0 + 1 * PhiN 0 = exp (√α * |(0 : ℝ)|) := by
      rw [PhiN_zero]; norm_num
    rw [hval] at htot
    exact htot
  · have h1 : Tendsto (fun t : ℝ => h / √t + √(α * t)) (𝓝[>] 0) atTop := by
      have ha : Tendsto (fun t : ℝ => h * (√t)⁻¹) (𝓝[>] 0) atTop :=
        Filter.Tendsto.const_mul_atTop hpos hinv
      simpa [div_eq_mul_inv] using ha.atTop_add hsq
    have h2 : Tendsto (fun t : ℝ => -h / √t + √(α * t)) (𝓝[>] 0) atBot := by
      have ha : Tendsto (fun t : ℝ => (-h) * (√t)⁻¹) (𝓝[>] 0) atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hinv
      simpa [div_eq_mul_inv] using ha.atBot_add hsq
    have htot := ((tendsto_PhiN_atTop.comp h1).const_mul (exp (√α * h))).add
      ((tendsto_PhiN_atBot.comp h2).const_mul (exp (-√α * h)))
    have hval : exp (√α * h) * 1 + exp (-√α * h) * 0 = exp (√α * |h|) := by
      rw [mul_one, mul_zero, add_zero, abs_of_pos hpos]
    rw [hval] at htot
    exact htot

private lemma exp_abs_lt_Ffz {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (h : ℝ) :
    exp (√α * |h|) < Ffz α h t := by
  have ht2 : (0 : ℝ) < t / 2 := by linarith
  have hlt : Ffz α h (t / 2) < Ffz α h t :=
    strictMonoOn_Ffz hα h (Set.mem_Ioi.2 ht2) (Set.mem_Ioi.2 ht) (by linarith)
  have hle : exp (√α * |h|) ≤ Ffz α h (t / 2) := by
    refine le_of_tendsto (tendsto_Ffz_nhdsWithin_zero hα h) ?_
    filter_upwards [Ioo_mem_nhdsGT ht2] with s hs
    exact (strictMonoOn_Ffz hα h (Set.mem_Ioi.2 hs.1) (Set.mem_Ioi.2 ht2) hs.2).le
  exact lt_of_le_of_lt hle hlt

private lemma tendsto_Ffz_atTop {α : ℝ} (hα : 0 < α) (h : ℝ) :
    Tendsto (Ffz α h) atTop (𝓝 (2 * cosh (√α * h))) := by
  have harg : ∀ c : ℝ, Tendsto (fun t : ℝ => c / √t + √(α * t)) atTop atTop := fun c => by
    have h1 : Tendsto (fun t : ℝ => c / √t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop)
    have h2 : Tendsto (fun t : ℝ => √(α * t)) atTop atTop :=
      tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop hα tendsto_id)
    exact Filter.Tendsto.add_atTop h1 h2
  have htot := ((tendsto_PhiN_atTop.comp (harg h)).const_mul (exp (√α * h))).add
    ((tendsto_PhiN_atTop.comp (harg (-h))).const_mul (exp (-√α * h)))
  have hval : exp (√α * h) * 1 + exp (-√α * h) * 1 = 2 * cosh (√α * h) := by
    rw [mul_one, mul_one, Real.cosh_eq]; ring_nf
  rw [hval] at htot
  exact htot

private lemma Gfz_eq_Ffz {α B0 a t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Gfz α B0 a t = e1 B0 - α⁻¹ * (∫ z0, log (Ffz α (√a * z0) t) ∂N01) + a * (1 - B0) / 2 := by
  have hst : 0 < √t := sqrt_pos.2 ht
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsqt : √t ^ 2 = t := sq_sqrt ht.le
  have hsqα : √α ^ 2 = α := sq_sqrt hα.le
  have hinner : ∀ z0 : ℝ, log (∫ z1, exp (√α * |√a * z0 + √t * z1|) ∂N01) =
      α * t / 2 + log (Ffz α (√a * z0) t) := fun z0 => by
    rw [integral_exp_abs_gauss hsα hst, hsqα, hsqt, ← sqrt_mul hα.le t]
    change log (exp (α * t / 2) * Ffz α (√a * z0) t) = α * t / 2 + log (Ffz α (√a * z0) t)
    rw [log_mul (exp_pos _).ne' (Ffz_pos α (√a * z0) t).ne', log_exp]
  have hint_logF : Integrable (fun z0 => log (Ffz α (√a * z0) t)) N01 := by
    have hcont : Continuous (fun z0 => log (Ffz α (√a * z0) t)) := by
      refine Continuous.log ?_ fun z0 => (Ffz_pos _ _ _).ne'
      unfold Ffz
      exact ((continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
        (continuous_PhiN.comp (((continuous_const.mul continuous_id).div_const _).add continuous_const))).add
        ((continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
        (continuous_PhiN.comp ((((continuous_const.mul continuous_id).neg).div_const _).add continuous_const)))
    have hdom : Integrable (fun z0 : ℝ => log 2 + √α * √a * |z0|) N01 :=
      (integrable_const (log 2)).add (integrable_N01_abs.const_mul (√α * √a))
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z0 => ?_)
    have hlo : 0 ≤ log (Ffz α (√a * z0) t) := by
      have h1 : 1 ≤ exp (√α * |√a * z0|) := one_le_exp (by positivity)
      exact log_nonneg (le_trans h1 (exp_abs_lt_Ffz hα ht _).le)
    have hhi : log (Ffz α (√a * z0) t) ≤ log 2 + √α * √a * |z0| := by
      calc log (Ffz α (√a * z0) t) ≤ log (2 * cosh (√α * (√a * z0))) :=
            log_le_log (Ffz_pos _ _ _) (Ffz_le_two_cosh _ _ _)
        _ ≤ log (2 * exp (√α * |√a * z0|)) := by
            gcongr
            rw [Real.cosh_eq]
            have h1 : exp (√α * (√a * z0)) ≤ exp (√α * |√a * z0|) :=
              exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) hsα.le)
            have h2 : exp (-(√α * (√a * z0))) ≤ exp (√α * |√a * z0|) :=
              exp_le_exp.2 (by rw [show -(√α * (√a * z0)) = √α * -(√a * z0) by ring]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hsα.le)
            linarith
        _ = log 2 + √α * √a * |z0| := by
            rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, abs_mul, abs_of_nonneg (sqrt_nonneg a)]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi
  rw [Gfz]
  simp_rw [hinner]
  rw [integral_add (integrable_const _) hint_logF, integral_const, probReal_univ, one_smul]
  field_simp [hα.ne']
  ring

private lemma Gfz_zero {α B0 a : ℝ} (hα : 0 < α) :
    Gfz α B0 a 0 = e1 B0 - α⁻¹ * (∫ z0, √α * |√a * z0| ∂N01) + a * (1 - B0) / 2 := by
  rw [Gfz, sqrt_zero]
  simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul, log_exp]

private lemma integrable_log_two_cosh (c : ℝ) : Integrable (fun z : ℝ => log (2 * cosh (c * z))) N01 := by
  have hcont : Continuous (fun z : ℝ => log (2 * cosh (c * z))) := by
    refine Continuous.log (by fun_prop) fun z => (mul_pos two_pos (Real.cosh_pos _)).ne'
  have hdom : Integrable (fun z : ℝ => log 2 + |c| * |z|) N01 :=
    (integrable_const (log 2)).add (integrable_N01_abs.const_mul |c|)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hlo : 0 ≤ log (2 * cosh (c * z)) :=
    log_nonneg (by linarith [Real.one_le_cosh (c * z)])
  have hhi : log (2 * cosh (c * z)) ≤ log 2 + |c| * |z| := by
    calc log (2 * cosh (c * z)) ≤ log (2 * exp (|c| * |z|)) := by
          gcongr
          rw [Real.cosh_eq, ← abs_mul]
          have h1 : exp (c * z) ≤ exp |c * z| := exp_le_exp.2 (le_abs_self _)
          have h2 : exp (-(c * z)) ≤ exp |c * z| := exp_le_exp.2 (neg_le_abs _)
          linarith
      _ = log 2 + |c| * |z| := by rw [log_mul two_ne_zero (exp_pos _).ne', log_exp]
  rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi

private lemma integral_lt_of_continuous_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hif : Integrable f N01) (hig : Integrable g N01) (hlt : ∀ z, f z < g z) :
    ∫ z, f z ∂N01 < ∫ z, g z ∂N01 := by
  have hsub : 0 < ∫ z, (g z - f z) ∂N01 := by
    rw [integral_N01_eq_pdf]
    have hpos : ∀ z, 0 < ProbabilityTheory.gaussianPDFReal 0 1 z * (g z - f z) := fun z =>
      mul_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero) (sub_pos.2 (hlt z))
    have hint : Integrable (fun z => ProbabilityTheory.gaussianPDFReal 0 1 z * (g z - f z)) volume := by
      have h1 := hig.sub hif
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)] at h1
      exact h1.congr (Eventually.of_forall fun z => by
        simp only [ProbabilityTheory.gaussianPDF, Pi.sub_apply]
        rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z), mul_comm])
    rw [← setIntegral_univ, setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z => (hpos z).le) hint.integrableOn]
    have hsup : Function.support (fun z => ProbabilityTheory.gaussianPDFReal 0 1 z * (g z - f z)) = Set.univ :=
      Function.support_eq_univ fun z => (hpos z).ne'
    rw [hsup, Set.univ_inter]
    exact Real.volume_univ ▸ ENNReal.zero_lt_top
  rw [integral_sub hig hif] at hsub
  linarith

/-- **`prop:frozenkm`** (frozen functional and replica-symmetric entropy), `α > 0`.
(a) `t ↦ G(B₀,a,t)` is strictly decreasing on `[0,∞)` and tends to `G_∞(B₀,a)`;
(b) `inf_{a≥0,t>0} G(B₀,a,t) = −s_α(B₀)/α`, hence `sup_{B₀} inf_{a,t} G = −α⁻¹ inf_q s_α(q)` (in `EReal`);
(c) `α ↦ inf_q s_α(q)` decreases at rate at least `log 2` (in `EReal`). -/
theorem prop_frozenkm {α : ℝ} (hα : 0 < α) :
    (∀ B0 ∈ Set.Ico (0 : ℝ) 1, ∀ a ≥ 0,
      StrictAntiOn (Gfz α B0 a) (Set.Ici 0) ∧ Tendsto (Gfz α B0 a) atTop (𝓝 (Ginf α B0 a))) ∧
    (∀ B0 ∈ Set.Ico (0 : ℝ) 1,
      sInf {v | ∃ a t : ℝ, 0 ≤ a ∧ 0 < t ∧ v = Gfz α B0 a t} = -salpha α B0 / α) ∧
    (⨆ B0 ∈ Set.Ico (0 : ℝ) 1,
      ((sInf {v : ℝ | ∃ a t : ℝ, 0 ≤ a ∧ 0 < t ∧ v = Gfz α B0 a t} : ℝ) : EReal)) =
      -sinf α / (α : EReal) ∧
    ∀ α' > α, sinf α' ≤ sinf α - (((α' - α) * log 2 : ℝ) : EReal) := by
  have hsα : 0 < √α := sqrt_pos.2 hα
  -- Part (a)
  have hpart_a : ∀ B0 ∈ Set.Ico (0 : ℝ) 1, ∀ a ≥ 0,
      StrictAntiOn (Gfz α B0 a) (Set.Ici 0) ∧ Tendsto (Gfz α B0 a) atTop (𝓝 (Ginf α B0 a)) := by
    intro B0 _ a ha
    have hcont_logF : ∀ t > 0, Continuous (fun z0 => log (Ffz α (√a * z0) t)) := fun t _ => by
      refine Continuous.log ?_ fun z0 => (Ffz_pos _ _ _).ne'
      unfold Ffz
      exact ((continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
        (continuous_PhiN.comp (((continuous_const.mul continuous_id).div_const _).add continuous_const))).add
        ((continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
        (continuous_PhiN.comp ((((continuous_const.mul continuous_id).neg).div_const _).add continuous_const)))
    have hint_logF : ∀ t > 0, Integrable (fun z0 => log (Ffz α (√a * z0) t)) N01 := fun t ht => by
      have hdom : Integrable (fun z0 : ℝ => log 2 + √α * √a * |z0|) N01 :=
        (integrable_const (log 2)).add (integrable_N01_abs.const_mul (√α * √a))
      refine hdom.mono' (hcont_logF t ht).aestronglyMeasurable (Eventually.of_forall fun z0 => ?_)
      have hlo : 0 ≤ log (Ffz α (√a * z0) t) :=
        log_nonneg (le_trans (one_le_exp (by positivity)) (exp_abs_lt_Ffz hα ht _).le)
      have hhi : log (Ffz α (√a * z0) t) ≤ log 2 + √α * √a * |z0| := by
        calc log (Ffz α (√a * z0) t) ≤ log (2 * cosh (√α * (√a * z0))) :=
              log_le_log (Ffz_pos _ _ _) (Ffz_le_two_cosh _ _ _)
          _ ≤ log (2 * exp (√α * |√a * z0|)) := by
              gcongr
              rw [Real.cosh_eq]
              have h1 : exp (√α * (√a * z0)) ≤ exp (√α * |√a * z0|) :=
                exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) hsα.le)
              have h2 : exp (-(√α * (√a * z0))) ≤ exp (√α * |√a * z0|) :=
                exp_le_exp.2 (by rw [show -(√α * (√a * z0)) = √α * -(√a * z0) by ring]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hsα.le)
              linarith
          _ = log 2 + √α * √a * |z0| := by
              rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, abs_mul, abs_of_nonneg (sqrt_nonneg a)]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi
    constructor
    · intro t1 ht1 t2 ht2 h12
      have ht2_pos : 0 < t2 := lt_of_le_of_lt (Set.mem_Ici.1 ht1) h12
      rw [Gfz_eq_Ffz hα ht2_pos]
      rcases eq_or_lt_of_le (Set.mem_Ici.1 ht1) with rfl | ht1_pos
      · rw [Gfz_zero hα]
        have hint0 : Integrable (fun z0 => √α * |√a * z0|) N01 := by
          have : (fun z0 : ℝ => √α * |√a * z0|) = fun z0 => (√α * √a) * |z0| := by
            ext z0; rw [abs_mul, abs_of_nonneg (sqrt_nonneg a)]; ring
          rw [this]; exact integrable_N01_abs.const_mul _
        have hlt := integral_lt_of_continuous_lt (by fun_prop) (hcont_logF t2 ht2_pos) hint0 (hint_logF t2 ht2_pos)
          fun z0 => by
            calc √α * |√a * z0| = log (exp (√α * |√a * z0|)) := (log_exp _).symm
              _ < log (Ffz α (√a * z0) t2) := log_lt_log (exp_pos _) (exp_abs_lt_Ffz hα ht2_pos _)
        have : α⁻¹ * ∫ z0, √α * |√a * z0| ∂N01 < α⁻¹ * ∫ z0, log (Ffz α (√a * z0) t2) ∂N01 :=
          mul_lt_mul_of_pos_left hlt (inv_pos.2 hα)
        linarith
      · rw [Gfz_eq_Ffz hα ht1_pos]
        have hlt := integral_lt_of_continuous_lt (hcont_logF t1 ht1_pos) (hcont_logF t2 ht2_pos)
          (hint_logF t1 ht1_pos) (hint_logF t2 ht2_pos) fun z0 =>
          log_lt_log (Ffz_pos _ _ _) (strictMonoOn_Ffz hα _ ht1_pos ht2_pos h12)
        have : α⁻¹ * ∫ z0, log (Ffz α (√a * z0) t1) ∂N01 < α⁻¹ * ∫ z0, log (Ffz α (√a * z0) t2) ∂N01 :=
          mul_lt_mul_of_pos_left hlt (inv_pos.2 hα)
        linarith
    · have hlim_int : Tendsto (fun t => ∫ z0, log (Ffz α (√a * z0) t) ∂N01) atTop
          (𝓝 (∫ z0, log (2 * cosh (√(α * a) * z0)) ∂N01)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun z0 => log 2 + √α * √a * |z0|)
          ?_ ?_ ((integrable_const (log 2)).add (integrable_N01_abs.const_mul (√α * √a))) ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
          exact (hcont_logF t ht).aestronglyMeasurable
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
          refine Eventually.of_forall fun z0 => ?_
          have hlo : 0 ≤ log (Ffz α (√a * z0) t) :=
            log_nonneg (le_trans (one_le_exp (by positivity)) (exp_abs_lt_Ffz hα ht _).le)
          have hhi : log (Ffz α (√a * z0) t) ≤ log 2 + √α * √a * |z0| := by
            calc log (Ffz α (√a * z0) t) ≤ log (2 * cosh (√α * (√a * z0))) :=
                  log_le_log (Ffz_pos _ _ _) (Ffz_le_two_cosh _ _ _)
              _ ≤ log (2 * exp (√α * |√a * z0|)) := by
                  gcongr
                  rw [Real.cosh_eq]
                  have h1 : exp (√α * (√a * z0)) ≤ exp (√α * |√a * z0|) :=
                    exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) hsα.le)
                  have h2 : exp (-(√α * (√a * z0))) ≤ exp (√α * |√a * z0|) :=
                    exp_le_exp.2 (by rw [show -(√α * (√a * z0)) = √α * -(√a * z0) by ring]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hsα.le)
                  linarith
              _ = log 2 + √α * √a * |z0| := by
                  rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, abs_mul, abs_of_nonneg (sqrt_nonneg a)]; ring
          rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi
        · refine Eventually.of_forall fun z0 => ?_
          have h1 := ((tendsto_Ffz_atTop hα (√a * z0)).log (mul_pos two_pos (Real.cosh_pos _)).ne')
          rwa [← mul_assoc, ← sqrt_mul hα.le a] at h1
      have hGinf : Ginf α B0 a = e1 B0 - α⁻¹ * (∫ z0, log (2 * cosh (√(α * a) * z0)) ∂N01) + a * (1 - B0) / 2 := by
        rw [Ginf]; field_simp [hα.ne']; ring
      rw [hGinf]
      refine ((tendsto_const_nhds.sub (hlim_int.const_mul α⁻¹)).add tendsto_const_nhds).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact (Gfz_eq_Ffz hα ht).symm
  -- Part (b1)
  have hpart_b1 : ∀ B0 ∈ Set.Ico (0 : ℝ) 1,
      sInf {v | ∃ a t : ℝ, 0 ≤ a ∧ 0 < t ∧ v = Gfz α B0 a t} = -salpha α B0 / α := by
    intro B0 hB0
    set h_rs : ℝ → ℝ := fun qh => (∫ z, log (2 * cosh (√qh * z)) ∂N01) - qh * (1 - B0) / 2
    have h1B0 : 0 < 1 - B0 := by linarith [hB0.2]
    have hbdd_rs : BddAbove (h_rs '' Set.Ici 0) := by
      set C := ∫ z, |z| ∂N01
      refine ⟨log 2 + C ^ 2 / (2 * (1 - B0)), ?_⟩
      rintro _ ⟨qh, hqh, rfl⟩
      have hle_int : ∫ z, log (2 * cosh (√qh * z)) ∂N01 ≤ log 2 + √qh * C := by
        have hpt : ∀ z : ℝ, log (2 * cosh (√qh * z)) ≤ log 2 + √qh * |z| := fun z => by
          calc log (2 * cosh (√qh * z)) ≤ log (2 * exp (√qh * |z|)) := by
                gcongr
                rw [Real.cosh_eq]
                have h1 : exp (√qh * z) ≤ exp (√qh * |z|) :=
                  exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _))
                have h2 : exp (-(√qh * z)) ≤ exp (√qh * |z|) :=
                  exp_le_exp.2 (by rw [show -(√qh * z) = √qh * (-z) by ring]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sqrt_nonneg _))
                linarith
            _ = log 2 + √qh * |z| := by rw [log_mul two_ne_zero (exp_pos _).ne', log_exp]
        have hint_rhs : Integrable (fun z : ℝ => log 2 + √qh * |z|) N01 :=
          (integrable_const (log 2)).add (integrable_N01_abs.const_mul (√qh))
        have hm := integral_mono (integrable_log_two_cosh (√qh)) hint_rhs hpt
        rw [integral_add (integrable_const (log 2)) (integrable_N01_abs.const_mul (√qh)),
          integral_const, probReal_univ, one_smul, integral_const_mul] at hm
        exact hm
      have hquad : √qh * C - qh * (1 - B0) / 2 ≤ C ^ 2 / (2 * (1 - B0)) := by
        have hsq : √qh ^ 2 = qh := sq_sqrt hqh
        have hnn : 0 ≤ (√qh * (1 - B0) - C) ^ 2 / (2 * (1 - B0)) := by positivity
        have heq : C ^ 2 / (2 * (1 - B0)) - (√qh * C - qh * (1 - B0) / 2) =
            (√qh * (1 - B0) - C) ^ 2 / (2 * (1 - B0)) := by
          field_simp [h1B0.ne']; linear_combination -(1 - B0) ^ 2 * hsq
        linarith
      dsimp only [h_rs]
      linarith
    have hne_rs : (h_rs '' Set.Ici 0).Nonempty := ⟨h_rs 0, 0, Set.mem_Ici.2 le_rfl, rfl⟩
    have hsal : -salpha α B0 / α = e1 B0 - α⁻¹ * sSup (h_rs '' Set.Ici 0) := by
      have hsdef : salpha α B0 = sSup (h_rs '' Set.Ici 0) - α * e1 B0 := by
        rw [salpha, e1_eq_pos]; dsimp only [h_rs]; ring
      rw [hsdef]; field_simp [hα.ne']; ring
    rw [hsal]
    have hne_S : {v | ∃ a t : ℝ, 0 ≤ a ∧ 0 < t ∧ v = Gfz α B0 a t}.Nonempty :=
      ⟨Gfz α B0 0 1, 0, 1, le_rfl, one_pos, rfl⟩
    refine IsGLB.csInf_eq ⟨?_, ?_⟩ hne_S
    · rintro _ ⟨a, t, ha, ht, rfl⟩
      have h1 : Ginf α B0 a ≤ Gfz α B0 a t :=
        le_of_tendsto (hpart_a B0 hB0 a ha).2 (by
          filter_upwards [Filter.eventually_gt_atTop t] with s hs
          exact ((hpart_a B0 hB0 a ha).1 ht.le (lt_trans ht hs).le hs).le)
      have h2 : Ginf α B0 a = e1 B0 - α⁻¹ * h_rs (α * a) := rfl
      have h3 : h_rs (α * a) ≤ sSup (h_rs '' Set.Ici 0) :=
        le_csSup hbdd_rs ⟨α * a, mul_nonneg hα.le ha, rfl⟩
      have h4 : α⁻¹ * h_rs (α * a) ≤ α⁻¹ * sSup (h_rs '' Set.Ici 0) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hα.le)
      linarith
    · intro c hc
      by_contra hlt
      push Not at hlt
      have hlt_sup : α * (e1 B0 - c) < sSup (h_rs '' Set.Ici 0) := by
        have : α * (e1 B0 - α⁻¹ * sSup (h_rs '' Set.Ici 0)) < α * c :=
          mul_lt_mul_of_pos_left hlt hα
        have hsimp : α * (e1 B0 - α⁻¹ * sSup (h_rs '' Set.Ici 0)) = α * e1 B0 - sSup (h_rs '' Set.Ici 0) := by
          field_simp [hα.ne']
        linarith
      obtain ⟨_, ⟨qh, hqh, rfl⟩, hqh_lt⟩ := (lt_csSup_iff hbdd_rs hne_rs).1 hlt_sup
      have ha : 0 ≤ qh / α := div_nonneg hqh hα.le
      have hGinf_lt : Ginf α B0 (qh / α) < c := by
        have h2 : Ginf α B0 (qh / α) = e1 B0 - α⁻¹ * h_rs qh := by
          rw [Ginf]; dsimp only [h_rs]; field_simp [hα.ne']
        have h3 : α * (e1 B0 - c) < h_rs qh := hqh_lt
        have h4 : e1 B0 - c < α⁻¹ * h_rs qh := by
          calc e1 B0 - c = α⁻¹ * (α * (e1 B0 - c)) := by field_simp [hα.ne']
            _ < α⁻¹ * h_rs qh := mul_lt_mul_of_pos_left h3 (inv_pos.2 hα)
        linarith
      have hev := ((hpart_a B0 hB0 (qh / α) ha).2.eventually (Iio_mem_nhds hGinf_lt)).and
        (Filter.eventually_gt_atTop (0 : ℝ))
      obtain ⟨t, ht_lt, ht_pos⟩ := hev.exists
      have hmem : Gfz α B0 (qh / α) t ∈ {v | ∃ a t : ℝ, 0 ≤ a ∧ 0 < t ∧ v = Gfz α B0 a t} :=
        ⟨qh / α, t, ha, ht_pos, rfl⟩
      linarith [hc hmem]
  -- Part (b2)
  have hpart_b2 : (⨆ B0 ∈ Set.Ico (0 : ℝ) 1,
      ((sInf {v : ℝ | ∃ a t : ℝ, 0 ≤ a ∧ 0 < t ∧ v = Gfz α B0 a t} : ℝ) : EReal)) =
      -sinf α / (α : EReal) := by
    have hcongr : (⨆ B0 ∈ Set.Ico (0 : ℝ) 1,
        ((sInf {v : ℝ | ∃ a t : ℝ, 0 ≤ a ∧ 0 < t ∧ v = Gfz α B0 a t} : ℝ) : EReal)) =
        ⨆ B0 ∈ Set.Ico (0 : ℝ) 1, ((-salpha α B0 / α : ℝ) : EReal) := by
      refine iSup_congr fun B0 => iSup_congr fun hB0 => ?_
      rw [hpart_b1 B0 hB0]
    rw [hcongr, sinf]
    have hdiv : ∀ B0 : ℝ, ((-salpha α B0 / α : ℝ) : EReal) = -(salpha α B0 : EReal) / (α : EReal) := fun B0 => by
      rw [EReal.coe_div, EReal.coe_neg]
    simp_rw [hdiv]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun B0 hB0 => ?_
      have hle : (⨅ q ∈ Set.Ico (0 : ℝ) 1, (salpha α q : EReal)) ≤ (salpha α B0 : EReal) :=
        iInf₂_le B0 hB0
      have hneg : -(salpha α B0 : EReal) ≤ -(⨅ q ∈ Set.Ico (0 : ℝ) 1, (salpha α q : EReal)) :=
        EReal.neg_le_neg_iff.2 hle
      exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hα.le) hneg
    · rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 hα) (EReal.coe_ne_top α)]
      rw [EReal.neg_le]
      refine le_iInf₂ fun q hq => ?_
      rw [EReal.neg_le]
      have h1 : -(salpha α q : EReal) / (α : EReal) ≤
          ⨆ B0 ∈ Set.Ico (0 : ℝ) 1, -(salpha α B0 : EReal) / (α : EReal) :=
        le_iSup₂ (f := fun B0 _ => -(salpha α B0 : EReal) / (α : EReal)) q hq
      exact (EReal.div_le_iff_le_mul (EReal.coe_pos.2 hα) (EReal.coe_ne_top α)).1 h1
  -- Part (c)
  have hpart_c : ∀ α' > α, sinf α' ≤ sinf α - (((α' - α) * log 2 : ℝ) : EReal) := by
    intro α' hα'
    have hereal_sub : ∀ (a b : EReal) (c : ℝ), a + (c : EReal) ≤ b → a ≤ b - (c : EReal) := by
      intro a b c hab
      cases a <;> cases b <;> try simp at hab ⊢
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hab
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    rw [sinf, sinf]
    refine hereal_sub _ _ _ (le_iInf₂ fun q hq => ?_)
    have h1 : (⨅ q' ∈ Set.Ico (0 : ℝ) 1, (salpha α' q' : EReal)) ≤ (salpha α' q : EReal) := iInf₂_le q hq
    calc (⨅ q' ∈ Set.Ico (0 : ℝ) 1, (salpha α' q' : EReal)) + (((α' - α) * log 2 : ℝ) : EReal)
        ≤ (salpha α' q : EReal) + (((α' - α) * log 2 : ℝ) : EReal) := by gcongr
      _ ≤ (salpha α q : EReal) := by
          rw [← EReal.coe_add, EReal.coe_le_coe_iff, salpha, salpha]
          have hlog := integral_log_PhiN_mul_le (√(q / (1 - q)))
          have hdiff : 0 < α' - α := by linarith
          nlinarith
  exact ⟨hpart_a, hpart_b1, hpart_b2, hpart_c⟩

/-- The inner set of the perceptron: `{L ∈ 𝕊_L : L ≥ 0}`. -/
def percL (n : ℕ) : Set (Mat n 1) := shell n one1 ∩ {L | ∀ i, 0 ≤ L i 0}

/-- `𝒫^sh_1` of the margin-`0` perceptron, at `A = (A₀, A₁)`, `B = (B₀, 1)`, `κ₁ = κ`. -/
def PshPerc (n p : ℕ) (A0 A1 B0 κ : ℝ) : ℝ :=
  Psh (n := n) (p := p) 1 (percL n) (cubeCode p) (fun _ _ => 0) (two A0 A1) (two B0 1) (two 0 κ)


/-- `Λ_{B₀}(θ) = E_{z₀} log E_{z₁} exp(θ(√B₀ z₀ + √(1−B₀) z₁)₊²)`, `θ < 1/(2(1−B₀))`. -/
def LamB (B0 θ : ℝ) : ℝ :=
  ∫ z0, log (∫ z1, exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) ∂N01

/-- `I_{B₀}(u) = sup_{θ < 1/(2(1−B₀))} [θu − Λ_{B₀}(θ)]`. -/
def IB (B0 u : ℝ) : ℝ := sSup ((fun θ => θ * u - LamB B0 θ) '' Set.Iio (1 / (2 * (1 - B0))))

/-- `𝒮(α) = sup_{B₀∈[0,1), κ>0} inf_{x≥0} [x + (I_{B₀}(x²) − e₁(B₀) − s_α(B₀)/α)/κ]`. -/
def Sperc (α : ℝ) : ℝ :=
  sSup {u | ∃ B0 κ : ℝ, B0 ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < κ ∧
    u = sInf ((fun x => x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ) '' Set.Ici 0)}

/-! ### Helpers for `lem:frozenred`, `cor:frozencap`, and `prop:percval` -/

/-- The inner perceptron supremum `Ψ(y) = sup_{L ∈ percL n} L·y`. -/
private def PsiPerc (n : ℕ) (y : Mat n 1) : ℝ := sSup ((fun L => frob y L) '' percL n)

/-- The finite-`n` inner free energy `K_n(B₀, κ) = -(1/n) E_{h0} log E_{h1} exp(-κ Ψ(h))`. -/
private def Kn (n : ℕ) (B0 κ : ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * ∫ h0 : Fin n → ℝ, log (∫ h1 : Fin n → ℝ,
    exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1) ∂gaussV 1

/-- The positive-part inner free energy `K^0_n(B₀, κ) = -(1/n) E_{h0} log E_{h1} exp(-κ √n |h_+|)`. -/
private def Kn0 (n : ℕ) (B0 κ : ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * ∫ h0 : Fin n → ℝ, log (∫ h1 : Fin n → ℝ,
    exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) ∂gaussV 1

private lemma integrable_pi_prod {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) N01) :
    Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, f i (x i)) (gaussV 1) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const 1
  | succ m ih =>
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
        (gaussV (E := Fin (m + 1)) 1) (N01.prod (gaussV (E := Fin m) 1)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => N01) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) (N01.prod (gaussV (E := Fin m) 1)) :=
      (hf 0).mul_prod (ih fun j => hf j.succ)
    have hcomp := hmp.integrable_comp_of_integrable hprod
    refine hcomp.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.prod_univ_succ, Fin.removeNth, Fin.succAbove_zero]

private lemma frob_col_eq {m : ℕ} (u v : Mat m 1) : frob u v = ∑ i : Fin m, u i 0 * v i 0 := by
  simp only [frob, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

private lemma integral_eval_pi {ι : Type*} [Fintype ι] (i : ι) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g N01) :
    ∫ x : ι → ℝ, g (x i) ∂gaussV 1 = ∫ z, g z ∂N01 := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι => N01) i
  have h1 := MeasureTheory.integral_map (μ := Measure.pi (fun _ : ι => N01)) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable (by rwa [hmp.map_eq])
  rw [hmp.map_eq] at h1
  exact h1.symm

private lemma shell_one1_iff {m : ℕ} (L : Mat m 1) :
    L ∈ shell m one1 ↔ ∑ i : Fin m, (L i 0) ^ 2 = m := by
  change Lᵀ * L = (m : ℝ) • one1 ↔ _
  rw [one1]
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simpa [Matrix.mul_apply, pow_two] using h0
  · intro h
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.mul_apply, pow_two] using h

private lemma percL_nonempty {n : ℕ} (hn : 0 < n) : (percL n).Nonempty := by
  refine ⟨Matrix.of fun i _ => if i = ⟨0, hn⟩ then √(n : ℝ) else 0, ?_, ?_⟩
  · rw [shell_one1_iff]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [sq_sqrt (Nat.cast_nonneg n)]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i; simp only [Matrix.of_apply]; split_ifs <;> positivity

private lemma frob_percL_le {n : ℕ} (y : Mat n 1) {L : Mat n 1} (hL : L ∈ percL n) :
    frob y L ≤ √(n : ℝ) * √(∑ i : Fin n, (max (y i 0) 0) ^ 2) := by
  rw [frob_col_eq]
  have h1 : ∑ i : Fin n, y i 0 * L i 0 ≤ ∑ i : Fin n, max (y i 0) 0 * L i 0 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hL.2 i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => max (y i 0) 0) (fun i => L i 0)
  have hLsq : ∑ i : Fin n, (L i 0) ^ 2 = n := (shell_one1_iff L).1 hL.1
  rw [hLsq] at hcs
  have h2 : ∑ i : Fin n, max (y i 0) 0 * L i 0 ≤ √(n : ℝ) * √(∑ i : Fin n, (max (y i 0) 0) ^ 2) := by
    have hnn : 0 ≤ ∑ i : Fin n, max (y i 0) 0 * L i 0 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hL.2 i)
    rw [← sqrt_sq hnn, ← sqrt_mul (Nat.cast_nonneg n)]
    exact sqrt_le_sqrt (by linarith)
  exact h1.trans h2

private lemma bddAbove_frob_percL {n : ℕ} (y : Mat n 1) : BddAbove ((fun L => frob y L) '' percL n) :=
  ⟨√(n : ℝ) * √(∑ i : Fin n, (max (y i 0) 0) ^ 2), by rintro _ ⟨L, hL, rfl⟩; exact frob_percL_le y hL⟩

private lemma PsiPerc_le {n : ℕ} (hn : 0 < n) (y : Mat n 1) :
    PsiPerc n y ≤ √(n : ℝ) * √(∑ i : Fin n, (max (y i 0) 0) ^ 2) :=
  csSup_le ((percL_nonempty hn).image _) (by rintro _ ⟨L, hL, rfl⟩; exact frob_percL_le y hL)

private lemma PsiPerc_ge {n : ℕ} (hn : 0 < n) (y : Mat n 1) :
    √(n : ℝ) * √(∑ i : Fin n, (max (y i 0) 0) ^ 2) - (√(n : ℝ))⁻¹ * ∑ i : Fin n, |y i 0| ≤ PsiPerc n y := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  by_cases hpos : ∃ i : Fin n, 0 < y i 0
  · obtain ⟨i₀, hi₀⟩ := hpos
    set S := √(∑ i : Fin n, (max (y i 0) 0) ^ 2)
    have hS2 : 0 < ∑ i : Fin n, (max (y i 0) 0) ^ 2 := by
      refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, ?_⟩
      rw [max_eq_left hi₀.le]; exact sq_pos_of_pos hi₀
    have hS : 0 < S := sqrt_pos.2 hS2
    set L : Mat n 1 := Matrix.of fun i _ => (√(n : ℝ) / S) * max (y i 0) 0
    have hL : L ∈ percL n := by
      refine ⟨(shell_one1_iff L).2 ?_, fun i => mul_nonneg (div_nonneg (sqrt_nonneg _) hS.le) (le_max_right _ _)⟩
      simp only [L, Matrix.of_apply, mul_pow, ← Finset.mul_sum]
      have : ∑ i : Fin n, max (y i 0) 0 ^ 2 = S ^ 2 := (sq_sqrt hS2.le).symm
      rw [this, div_pow, sq_sqrt hn0.le]
      field_simp [hS.ne']
    have hfrob : frob y L = √(n : ℝ) * S := by
      rw [frob_col_eq]
      have hterm : ∀ i : Fin n, y i 0 * L i 0 = (√(n : ℝ) / S) * (max (y i 0) 0) ^ 2 := fun i => by
        simp only [L, Matrix.of_apply]
        rcases le_total 0 (y i 0) with h | h
        · rw [max_eq_left h]; ring
        · rw [max_eq_right h]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have : ∑ i : Fin n, max (y i 0) 0 ^ 2 = S ^ 2 := (sq_sqrt hS2.le).symm
      rw [this]; field_simp [hS.ne']
    have hle : √(n : ℝ) * S ≤ PsiPerc n y := hfrob ▸ le_csSup (bddAbove_frob_percL y) ⟨L, hL, rfl⟩
    have hnn : 0 ≤ (√(n : ℝ))⁻¹ * ∑ i : Fin n, |y i 0| :=
      mul_nonneg (inv_nonneg.2 (sqrt_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  · push Not at hpos
    have hzero : √(∑ i : Fin n, (max (y i 0) 0) ^ 2) = 0 := by
      have : ∑ i : Fin n, (max (y i 0) 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [max_eq_right (hpos i), zero_pow two_ne_zero]
      rw [this, sqrt_zero]
    rw [hzero, mul_zero, zero_sub]
    have hpt : ∀ j : Fin n, -√(n : ℝ) * |y j 0| ≤ PsiPerc n y := fun j => by
      set Lj : Mat n 1 := Matrix.of fun i _ => if i = j then √(n : ℝ) else 0
      have hLj : Lj ∈ percL n := by
        refine ⟨(shell_one1_iff Lj).2 ?_, fun i => by simp only [Lj, Matrix.of_apply]; split_ifs <;> positivity⟩
        simp only [Lj, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp [sq_sqrt hn0.le]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfrob : frob y Lj = -√(n : ℝ) * |y j 0| := by
        rw [frob_col_eq]
        simp only [Lj, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, abs_of_nonpos (hpos j)]; ring
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hfrob ▸ le_csSup (bddAbove_frob_percL y) ⟨Lj, hLj, rfl⟩
    have hsum : ∑ j : Fin n, (-√(n : ℝ) * |y j 0|) ≤ ∑ _j : Fin n, PsiPerc n y :=
      Finset.sum_le_sum fun j _ => hpt j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hn0.le
    rw [mul_div_cancel_left₀ _ hn0.ne'] at hdiv
    have heq : (-√(n : ℝ) * ∑ j : Fin n, |y j 0|) / (n : ℝ) = -((√(n : ℝ))⁻¹ * ∑ j : Fin n, |y j 0|) := by
      have hsn : √(n : ℝ) ≠ 0 := (sqrt_pos.2 hn0).ne'
      have h1 : √(n : ℝ) / (n : ℝ) = (√(n : ℝ))⁻¹ := by
        calc √(n : ℝ) / (n : ℝ) = √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by rw [mul_self_sqrt hn0.le]
          _ = (√(n : ℝ))⁻¹ := by field_simp [hsn]
      calc (-√(n : ℝ) * ∑ j : Fin n, |y j 0|) / (n : ℝ)
          = -(√(n : ℝ) / (n : ℝ) * ∑ j : Fin n, |y j 0|) := by ring
        _ = -((√(n : ℝ))⁻¹ * ∑ j : Fin n, |y j 0|) := by rw [h1]
    linarith

private lemma PsiPerc_lipschitz {n : ℕ} (hn : 0 < n) (y₁ y₂ : Mat n 1) :
    |PsiPerc n y₁ - PsiPerc n y₂| ≤ √(n : ℝ) * √(∑ i : Fin n, (y₁ i 0 - y₂ i 0) ^ 2) := by
  have hpt : ∀ L ∈ percL n, |frob y₁ L - frob y₂ L| ≤ √(n : ℝ) * √(∑ i : Fin n, (y₁ i 0 - y₂ i 0) ^ 2) := by
    intro L hL
    rw [frob_col_eq, frob_col_eq, ← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n, y₁ i 0 * L i 0 - y₂ i 0 * L i 0 = (y₁ i 0 - y₂ i 0) * L i 0 := fun i => by ring
    simp_rw [hsub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => y₁ i 0 - y₂ i 0) (fun i => L i 0)
    rw [(shell_one1_iff L).1 hL.1] at hcs
    rw [← sqrt_sq (abs_nonneg _), sq_abs, ← sqrt_mul (Nat.cast_nonneg n)]
    exact sqrt_le_sqrt (by linarith)
  refine abs_le.2 ⟨?_, ?_⟩
  · have hle : PsiPerc n y₂ ≤ PsiPerc n y₁ + √(n : ℝ) * √(∑ i : Fin n, (y₁ i 0 - y₂ i 0) ^ 2) := by
      refine csSup_le ((percL_nonempty hn).image _) ?_
      rintro _ ⟨L, hL, rfl⟩
      have h1 : frob y₁ L ≤ PsiPerc n y₁ := le_csSup (bddAbove_frob_percL y₁) ⟨L, hL, rfl⟩
      have h2 := (abs_le.1 (hpt L hL)).1
      linarith
    linarith
  · have hle : PsiPerc n y₁ ≤ PsiPerc n y₂ + √(n : ℝ) * √(∑ i : Fin n, (y₁ i 0 - y₂ i 0) ^ 2) := by
      refine csSup_le ((percL_nonempty hn).image _) ?_
      rintro _ ⟨L, hL, rfl⟩
      have h1 : frob y₂ L ≤ PsiPerc n y₂ := le_csSup (bddAbove_frob_percL y₂) ⟨L, hL, rfl⟩
      have h2 := (abs_le.1 (hpt L hL)).2
      linarith
    linarith

private lemma continuous_PsiPerc_vec {n : ℕ} (hn : 0 < n) :
    Continuous (fun v : Fin n → ℝ => PsiPerc n (Matrix.of fun i _ => v i)) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨ε / (n + 1), by positivity, fun w hw => ?_⟩
  rw [Real.dist_eq]
  have hle := PsiPerc_lipschitz hn (Matrix.of fun i _ => w i) (Matrix.of fun i _ => v i)
  simp only [Matrix.of_apply] at hle
  have hsum : ∑ i : Fin n, (w i - v i) ^ 2 ≤ (n : ℝ) * (dist w v) ^ 2 := by
    calc ∑ i : Fin n, (w i - v i) ^ 2 ≤ ∑ _i : Fin n, (dist w v) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : |w i - v i| ≤ dist w v := by
            have := dist_le_pi_dist w v i; rwa [Real.dist_eq] at this
          have h2 : |w i - v i| ^ 2 ≤ (dist w v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at h2
      _ = (n : ℝ) * (dist w v) ^ 2 := by simp
  have hsq : √(∑ i : Fin n, (w i - v i) ^ 2) ≤ √(n : ℝ) * dist w v := by
    calc √(∑ i : Fin n, (w i - v i) ^ 2) ≤ √((n : ℝ) * (dist w v) ^ 2) := sqrt_le_sqrt hsum
      _ = √(n : ℝ) * dist w v := by rw [sqrt_mul hn0.le, sqrt_sq dist_nonneg]
  have h1 : |PsiPerc n (Matrix.of fun i _ => w i) - PsiPerc n (Matrix.of fun i _ => v i)| ≤ (n : ℝ) * dist w v := by
    calc _ ≤ √(n : ℝ) * (√(n : ℝ) * dist w v) := hle.trans (mul_le_mul_of_nonneg_left hsq (sqrt_nonneg _))
      _ = (n : ℝ) * dist w v := by rw [← mul_assoc, mul_self_sqrt hn0.le]
  have h2 : (n : ℝ) * dist w v < (n : ℝ) * (ε / (n + 1)) := mul_lt_mul_of_pos_left hw hn0
  have h3 : (n : ℝ) * (ε / (n + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

private lemma inf_cubeCode_eq {p : ℕ} (g : Mat p 1) :
    sInf (Set.range fun i => frob g (cubeCode p i)) = -∑ r : Fin p, |g r 0| := by
  have hne : (Set.range fun i => frob g (cubeCode p i)).Nonempty :=
    ⟨frob g (cubeCode p (Fintype.equivFin (Fin p → Bool) (fun _ => false))), ⟨_, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · set b : Fin p → Bool := fun r => decide (g r 0 < 0)
    set i := Fintype.equivFin (Fin p → Bool) b
    have hi : frob g (cubeCode p i) = -∑ r : Fin p, |g r 0| := by
      rw [frob_col_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [cubeCode, i, Equiv.symm_apply_apply, Matrix.of_apply, b]
      by_cases hr : g r 0 < 0
      · simp [hr, abs_of_neg hr]
      · push Not at hr
        simp [not_lt.2 hr, abs_of_nonneg hr]
    exact hi ▸ csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  · refine le_csInf hne ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [frob_col_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [cubeCode, Matrix.of_apply]
    split_ifs
    · linarith [neg_abs_le (g r 0)]
    · linarith [le_abs_self (g r 0)]

private lemma integral_exp_abs_le {s : ℝ} (hs : 0 ≤ s) :
    ∫ z, exp (s * |z|) ∂N01 ≤ exp (s + s ^ 2 / 2) := by
  rcases hs.eq_or_lt with rfl | hsp
  · simp
  · have heq := integral_exp_abs_gauss (c := s) (h := 0) (s := 1) hsp one_pos
    simp only [mul_zero, zero_add, one_pow, mul_one, one_mul, exp_zero, zero_div, neg_zero] at heq
    rw [heq]
    have hphi : 2 * PhiN s ≤ exp s := by
      have h1 : PhiN s - PhiN 0 ≤ s / 2 := by
        rw [PhiN_eq_integral, PhiN_eq_integral]
        have hsplit : ∫ t in Set.Iic s, ProbabilityTheory.gaussianPDFReal 0 1 t =
            (∫ t in Set.Iic 0, ProbabilityTheory.gaussianPDFReal 0 1 t) +
            ∫ t in Set.Ioc 0 s, ProbabilityTheory.gaussianPDFReal 0 1 t := by
          have hunion : Set.Iic s = Set.Iic 0 ∪ Set.Ioc 0 s := by
            ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
            constructor
            · intro ht; rcases le_or_gt t 0 with h | h; exact Or.inl h; exact Or.inr ⟨h, ht⟩
            · rintro (h | ⟨_, h⟩); exact h.trans hsp.le; exact h
          rw [hunion, MeasureTheory.setIntegral_union
            (Set.disjoint_left.2 fun _ (h1 : _ ∈ Set.Iic 0) (h2 : _ ∈ Set.Ioc 0 s) => not_lt.2 h1 h2.1)
            measurableSet_Ioc (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
            (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
        rw [hsplit, add_sub_cancel_left]
        have hpdf_le : ∀ t, ProbabilityTheory.gaussianPDFReal 0 1 t ≤ 1 / 2 := fun t => by
          simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
          have hexp : exp (-t ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
          have hpi : (√(2 * π))⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (sqrt_pos.2 (by positivity)) (by norm_num : (0 : ℝ) < 1 / 2)]
            have : (4 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
            calc (1 / 2 : ℝ)⁻¹ = √4 := by norm_num
              _ ≤ √(2 * π) := sqrt_le_sqrt this
          calc (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) ≤ (√(2 * π))⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ ≤ 1 / 2 := by linarith
        calc ∫ t in Set.Ioc 0 s, ProbabilityTheory.gaussianPDFReal 0 1 t
            ≤ ∫ _t in Set.Ioc 0 s, (1 / 2 : ℝ) :=
              setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
                (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
                measurableSet_Ioc fun t _ => hpdf_le t
          _ = s / 2 := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal hsp.le, smul_eq_mul]; ring
      rw [PhiN_zero] at h1
      linarith [add_one_le_exp s]
    calc exp (s ^ 2 / 2) * (PhiN s + PhiN s)
        = exp (s ^ 2 / 2) * (2 * PhiN s) := by ring
      _ ≤ exp (s ^ 2 / 2) * exp s := mul_le_mul_of_nonneg_left hphi (exp_pos _).le
      _ = exp (s + s ^ 2 / 2) := by rw [← exp_add]; congr 1; ring

private lemma perc_integrable_exp_abs_N01 (c : ℝ) : Integrable (fun z : ℝ => exp (c * |z|)) N01 := by
  rcases le_or_gt c 0 with hc | hc
  · refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hc (abs_nonneg z))
  · have h1 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) c
    have h2 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (-c)
    refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    dsimp only [Pi.add_apply]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]; linarith [exp_pos (-c * z)]
    · rw [abs_of_nonpos hz, show c * -z = -c * z by ring]; linarith [exp_pos (c * z)]

/-- Shared integrability, positivity, and upper bound for `h1 ↦ exp(-κ Ψ(√B₀ h₀ + √(1-B₀) h₁))`. -/
private lemma exp_PsiPerc_props {n : ℕ} (hn : 0 < n) {B0 κ : ℝ} (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (h0 : Fin n → ℝ) :
    let f : (Fin n → ℝ) → ℝ := fun h1 =>
      exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i))
    Integrable f (gaussV 1) ∧ 0 < ∫ h1, f h1 ∂gaussV 1 ∧
      ∫ h1, f h1 ∂gaussV 1 ≤ exp ((κ / √(n : ℝ)) * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + κ ^ 2 / 2) := by
  intro f
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_PsiPerc_vec hn).comp
      (continuous_pi fun i => by fun_prop)))
  have hpt : ∀ h1 : Fin n → ℝ, f h1 ≤ ∏ i : Fin n, exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |h1 i|)) := fun h1 => by
    rw [← exp_sum]; refine exp_le_exp.2 ?_
    have hge := PsiPerc_ge hn (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)
    have hnn : 0 ≤ √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) := by positivity
    have htri : ∑ i : Fin n, |√B0 * h0 i + √(1 - B0) * h1 i| ≤ ∑ i : Fin n, (√B0 * |h0 i| + |h1 i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1' := abs_add_le (√B0 * h0 i) (√(1 - B0) * h1 i)
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg B0), abs_mul, abs_of_nonneg (sqrt_nonneg (1 - B0))] at h1'
      have hle1 : √(1 - B0) ≤ 1 := (sqrt_le_sqrt (by linarith [hB0.1])).trans_eq sqrt_one
      nlinarith [abs_nonneg (h1 i)]
    simp only [Matrix.of_apply] at hge
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
    have : κ * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, |√B0 * h0 i + √(1 - B0) * h1 i|) ≤
        κ * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, (√B0 * |h0 i| + |h1 i|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (inv_nonneg.2 (sqrt_nonneg _))) hκ.le
    nlinarith
  have hdom : Integrable (fun h1 : Fin n → ℝ =>
      ∏ i : Fin n, exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |h1 i|))) (gaussV 1) := by
    refine integrable_pi_prod (f := fun i x => exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |x|))) fun i => ?_
    have heq : (fun x : ℝ => exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |x|))) =
        fun x => exp ((κ / √(n : ℝ)) * (√B0 * |h0 i|)) * exp ((κ / √(n : ℝ)) * |x|) := by
      ext x; rw [mul_add, exp_add]
    rw [heq]; exact (perc_integrable_exp_abs_N01 _).const_mul _
  have hint : Integrable f (gaussV 1) :=
    hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun h1 => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hpt h1)
  have hpos : 0 < ∫ h1, f h1 ∂gaussV 1 :=
    (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hint).2 (by
      rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)
  have hup : ∫ h1, f h1 ∂gaussV 1 ≤ exp ((κ / √(n : ℝ)) * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + κ ^ 2 / 2) := by
    calc ∫ h1, f h1 ∂gaussV 1
        ≤ ∫ h1 : Fin n → ℝ, ∏ i : Fin n, exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |h1 i|)) ∂gaussV 1 :=
          integral_mono hint hdom hpt
      _ = ∏ i : Fin n, ∫ x, exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |x|)) ∂N01 :=
          MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun i x => exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |x|)))
      _ ≤ ∏ i : Fin n, exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + 1) + (κ / √(n : ℝ)) ^ 2 / 2) := by
          gcongr with i _
          have heq : (fun x : ℝ => exp ((κ / √(n : ℝ)) * (√B0 * |h0 i| + |x|))) =
              fun x => exp ((κ / √(n : ℝ)) * (√B0 * |h0 i|)) * exp ((κ / √(n : ℝ)) * |x|) := by
            ext x; rw [mul_add, exp_add]
          rw [heq, integral_const_mul]
          calc _ ≤ exp ((κ / √(n : ℝ)) * (√B0 * |h0 i|)) * exp (κ / √(n : ℝ) + (κ / √(n : ℝ)) ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left (integral_exp_abs_le (by positivity)) (exp_pos _).le
            _ = _ := by rw [← exp_add]; congr 1; ring
      _ = exp ((κ / √(n : ℝ)) * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + κ ^ 2 / 2) := by
          rw [← exp_sum]; congr 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, div_pow, sq_sqrt hn0.le]; field_simp [hn0.ne']
  exact ⟨hint, hpos, hup⟩

/-- Shared integrability of `h0 ↦ log E_{h1} exp(-κ Ψ(h))` over `gaussV 1`. -/
private lemma integrable_log_PsiPerc {n : ℕ} (hn : 0 < n) {B0 κ : ℝ} (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) :
    Integrable (fun h0 : Fin n → ℝ => log (∫ h1 : Fin n → ℝ,
      exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1)) (gaussV 1) := by
  set F : (Fin n → ℝ) → ℝ := fun h0 => ∫ h1 : Fin n → ℝ,
    exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1
  set S : Set (Fin n → ℝ) := {h1 | ∀ i, |h1 i| ≤ 1}
  have hSm : MeasurableSet S := by
    have : S = ⋂ i : Fin n, {h1 : Fin n → ℝ | |h1 i| ≤ 1} := by ext h1; simp [S]
    rw [this]; exact MeasurableSet.iInter fun i => measurableSet_le ((continuous_apply i).abs.measurable) measurable_const
  have hS_pos : 0 < (gaussV 1).real S := by
    have hpi : S = Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
      ext h1; simp only [S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
    rw [hpi, Measure.real, gaussV, Measure.pi_pi]
    have h1pos : 0 < N01 (Set.Icc (-1 : ℝ) 1) := by
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
      rw [lintegral_pos_iff_support (ProbabilityTheory.measurable_gaussianPDF 0 1)]
      have hsup : Function.support (ProbabilityTheory.gaussianPDF 0 1) = Set.univ :=
        Function.support_eq_univ fun t => (ENNReal.ofReal_pos.2 (ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero)).ne'
      rw [hsup, Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by norm_num)
    exact ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun _ _ => h1pos.ne')
      (ENNReal.prod_lt_top (s := Finset.univ) fun _ _ => measure_lt_top _ _).ne
  have hF_lo : ∀ h0 : Fin n → ℝ,
      exp (-κ * √(n : ℝ) * (√B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ))) * (gaussV 1).real S ≤ F h0 := fun h0 => by
    have hint1 := (exp_PsiPerc_props hn hB0 hκ h0).1
    have hconst : exp (-κ * √(n : ℝ) * (√B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ))) * (gaussV 1).real S =
        ∫ _h1 in S, exp (-κ * √(n : ℝ) * (√B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ))) ∂gaussV 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine (setIntegral_mono_on (integrable_const _).integrableOn hint1.integrableOn hSm fun h1 hh1 => ?_).trans
      (setIntegral_le_integral hint1 (Eventually.of_forall fun _ => (exp_pos _).le))
    refine exp_le_exp.2 ?_
    have hle := PsiPerc_le hn (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)
    simp only [Matrix.of_apply] at hle
    have hnorm : √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) ≤
        √B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ) := by
      have hsq1 : ∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2 ≤
          (∑ i : Fin n, max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2 := by
        calc _ ≤ ∑ i : Fin n, max (√B0 * h0 i + √(1 - B0) * h1 i) 0 *
                (∑ j : Fin n, max (√B0 * h0 j + √(1 - B0) * h1 j) 0) :=
              Finset.sum_le_sum fun i _ => by
                rw [pow_two]; exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun j => max (√B0 * h0 j + √(1 - B0) * h1 j) 0)
                    (fun j _ => le_max_right _ _) (Finset.mem_univ i)) (le_max_right _ _)
          _ = (∑ i : Fin n, max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2 := by rw [← Finset.sum_mul, pow_two]
      have h2 : ∑ i : Fin n, max (√B0 * h0 i + √(1 - B0) * h1 i) 0 ≤
          √B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ) := by
        calc _ ≤ ∑ i : Fin n, (√B0 * |h0 i| + √(1 - B0)) := by
              refine Finset.sum_le_sum fun i _ => max_le ?_ (by positivity)
              have htri := (le_abs_self _).trans (abs_add_le (√B0 * h0 i) (√(1 - B0) * h1 i))
              rw [abs_mul, abs_of_nonneg (sqrt_nonneg B0), abs_mul, abs_of_nonneg (sqrt_nonneg (1 - B0))] at htri
              have hhi : |h1 i| ≤ 1 := hh1 i
              nlinarith [sqrt_nonneg (1 - B0)]
          _ = √B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ)]
      exact (sqrt_le_sqrt hsq1).trans ((sqrt_sq (Finset.sum_nonneg fun _ _ => le_max_right _ _)).le.trans h2)
    have hmul : κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i) ≤
        κ * √(n : ℝ) * (√B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ)) := by
      have h1' : PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i) ≤
          √(n : ℝ) * (√B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ)) :=
        hle.trans (mul_le_mul_of_nonneg_left hnorm (sqrt_nonneg _))
      nlinarith
    linarith
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun h0 => continuousAt_of_dominated
      (bound := fun h1 : Fin n → ℝ => ∏ i : Fin n, exp ((κ / √(n : ℝ)) * (√B0 * (|h0 i| + 1) + |h1 i|)))
      (Eventually.of_forall fun x => (Real.continuous_exp.comp (continuous_const.mul ((continuous_PsiPerc_vec hn).comp
        (continuous_pi fun i => by fun_prop)))).aestronglyMeasurable)
      ?_ ?_ (Eventually.of_forall fun h1 =>
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_PsiPerc_vec hn).comp
          (continuous_pi fun i => by fun_prop)))).continuousAt)
    · filter_upwards [Metric.ball_mem_nhds h0 one_pos] with x hx
      refine Eventually.of_forall fun h1 => ?_
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_sum]; refine exp_le_exp.2 ?_
      have hge := PsiPerc_ge hn (Matrix.of fun i _ => √B0 * x i + √(1 - B0) * h1 i)
      have hnn : 0 ≤ √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * x i + √(1 - B0) * h1 i) 0) ^ 2) := by positivity
      have htri : ∑ i : Fin n, |√B0 * x i + √(1 - B0) * h1 i| ≤
          ∑ i : Fin n, (√B0 * (|h0 i| + 1) + |h1 i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1' := abs_add_le (√B0 * x i) (√(1 - B0) * h1 i)
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg B0), abs_mul, abs_of_nonneg (sqrt_nonneg (1 - B0))] at h1'
        have hxi : |x i| ≤ |h0 i| + 1 := by
          have := (dist_le_pi_dist x h0 i).trans_lt (Metric.mem_ball.1 hx)
          rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub (x i) (h0 i)]
        have hle1 : √(1 - B0) ≤ 1 := (sqrt_le_sqrt (by linarith [hB0.1])).trans_eq sqrt_one
        nlinarith [abs_nonneg (h1 i), sqrt_nonneg B0]
      simp only [Matrix.of_apply] at hge
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
      have : κ * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, |√B0 * x i + √(1 - B0) * h1 i|) ≤
          κ * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, (√B0 * (|h0 i| + 1) + |h1 i|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (inv_nonneg.2 (sqrt_nonneg _))) hκ.le
      nlinarith
    · refine integrable_pi_prod (f := fun i x => exp ((κ / √(n : ℝ)) * (√B0 * (|h0 i| + 1) + |x|))) fun i => ?_
      have heq : (fun x : ℝ => exp ((κ / √(n : ℝ)) * (√B0 * (|h0 i| + 1) + |x|))) =
          fun x => exp ((κ / √(n : ℝ)) * (√B0 * (|h0 i| + 1))) * exp ((κ / √(n : ℝ)) * |x|) := by
        ext x; rw [mul_add, exp_add]
      rw [heq]; exact (perc_integrable_exp_abs_N01 _).const_mul _
  have hsum_abs : Integrable (fun h0 : Fin n → ℝ => ∑ i : Fin n, |h0 i|) (gaussV 1) :=
    integrable_finsetSum _ fun i _ =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable integrable_N01_abs
  have hsum_1 : Integrable (fun h0 : Fin n → ℝ => ∑ i : Fin n, (√B0 * |h0 i| + 1)) (gaussV 1) :=
    integrable_finsetSum _ fun i _ =>
      (((MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable
        integrable_N01_abs).const_mul _).add (integrable_const 1)
  have hdom := ((hsum_1.const_mul (κ / √(n : ℝ))).add (integrable_const (κ ^ 2 / 2))).add
    ((((hsum_abs.const_mul (√B0)).add (integrable_const (√(1 - B0) * (n : ℝ)))).const_mul (κ * √(n : ℝ))).add
      (integrable_const |log ((gaussV 1).real S)|))
  refine hdom.mono' (hF_cont.log fun h0 => (exp_PsiPerc_props hn hB0 hκ h0).2.1.ne').aestronglyMeasurable
    (Eventually.of_forall fun h0 => ?_)
  have hprops := exp_PsiPerc_props hn hB0 hκ h0
  have hup_log : log (F h0) ≤ (κ / √(n : ℝ)) * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + κ ^ 2 / 2 :=
    (log_le_log hprops.2.1 hprops.2.2).trans_eq (log_exp _)
  have hlo_log : -κ * √(n : ℝ) * (√B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ)) + log ((gaussV 1).real S) ≤ log (F h0) := by
    have := log_le_log (mul_pos (exp_pos _) hS_pos) (hF_lo h0)
    rwa [log_mul (exp_pos _).ne' hS_pos.ne', log_exp] at this
  have hnn1 : 0 ≤ (κ / √(n : ℝ)) * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + κ ^ 2 / 2 := by
    have : 0 ≤ ∑ i : Fin n, (√B0 * |h0 i| + 1) := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hnn2 : 0 ≤ κ * √(n : ℝ) * (√B0 * ∑ i : Fin n, |h0 i| + √(1 - B0) * (n : ℝ)) := by
    have : 0 ≤ ∑ i : Fin n, |h0 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply]
  constructor <;> linarith [neg_abs_le (log ((gaussV 1).real S)), le_abs_self (log ((gaussV 1).real S))]

/-- Shared properties of `h0 ↦ log E_{h1} exp(-κ √n |h_+|)` over `gaussV 1`. -/
private lemma log_Kn0_props {n : ℕ} (hn : 0 < n) {B0 κ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) :
    let g : (Fin n → ℝ) → ℝ := fun h0 => log (∫ h1 : Fin n → ℝ,
      exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1)
    Integrable g (gaussV 1) ∧
      (∀ h0, ∑ i : Fin n, log (PhiN (-√(B0 / (1 - B0)) * h0 i)) ≤ g h0) ∧
      (∀ h0, g h0 ≤ 0) := by
  intro g
  have hv : 0 < 1 - B0 := by linarith [hB0.2]
  have hle1 : ∀ h0 h1 : Fin n → ℝ,
      exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ≤ 1 := fun h0 h1 =>
    exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (sqrt_nonneg _)) (sqrt_nonneg _))
  have hint_in : ∀ h0 : Fin n → ℝ, Integrable (fun h1 : Fin n → ℝ =>
      exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))) (gaussV 1) := fun h0 =>
    Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
      (continuous_finsetSum _ fun i _ => by fun_prop)))).aestronglyMeasurable 1 (Eventually.of_forall fun h1 => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle1 h0 h1)
  have hpos_in : ∀ h0 : Fin n → ℝ, 0 < ∫ h1 : Fin n → ℝ,
      exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 := fun h0 =>
    (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) (hint_in h0)).2 (by
      rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)
  have hhi : ∀ h0, g h0 ≤ 0 := fun h0 =>
    log_nonpos (hpos_in h0).le ((integral_mono (hint_in h0) (integrable_const 1) (hle1 h0)).trans_eq (by simp))
  have hlo : ∀ h0, ∑ i : Fin n, log (PhiN (-√(B0 / (1 - B0)) * h0 i)) ≤ g h0 := fun h0 => by
    have hprod : ∏ i : Fin n, PhiN (-√(B0 / (1 - B0)) * h0 i) ≤ ∫ h1 : Fin n → ℝ,
        exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 := by
      have h1 : ∏ i : Fin n, PhiN (-√(B0 / (1 - B0)) * h0 i) =
          ∫ h1 : Fin n → ℝ, ∏ i : Fin n,
            (Set.Iic (-√(B0 / (1 - B0)) * h0 i)).indicator (fun _ => (1 : ℝ)) (h1 i) ∂gaussV 1 := by
        rw [gaussV, MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun i x => (Set.Iic (-√(B0 / (1 - B0)) * h0 i)).indicator (fun _ => (1 : ℝ)) x)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]; rfl
      rw [h1]
      refine integral_mono (integrable_pi_prod fun i => (integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        (hint_in h0) fun h1 => ?_
      by_cases hall : ∀ i : Fin n, h1 i ≤ -√(B0 / (1 - B0)) * h0 i
      · rw [Finset.prod_eq_one fun i _ => Set.indicator_of_mem (Set.mem_Iic.2 (hall i)) _]
        have hzero : ∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hle0 : √B0 * h0 i + √(1 - B0) * h1 i ≤ 0 := by
              have hi := mul_le_mul_of_nonneg_left (hall i) (sqrt_nonneg (1 - B0))
              have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * h0 i) = -√B0 * h0 i := by
                rw [sqrt_div hB0.1]; field_simp [(sqrt_pos.2 hv).ne']
              linarith
            rw [max_eq_right hle0, zero_pow two_ne_zero]
        rw [hzero, sqrt_zero, mul_zero, exp_zero]
      · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem (Set.notMem_Iic.2 hi₀) _)]
        exact (exp_pos _).le
    rw [← log_prod fun i _ => (PhiN_pos _).ne']
    exact log_le_log (Finset.prod_pos fun i _ => PhiN_pos _) hprod
  have hcont : Continuous (fun h0 : Fin n → ℝ => ∫ h1 : Fin n → ℝ,
      exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) := by
    refine continuous_iff_continuousAt.2 fun h0 => continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
      (Eventually.of_forall fun x => (Real.continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
        (continuous_finsetSum _ fun i _ => by fun_prop)))).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun h1 => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle1 x h1)
      (integrable_const 1)
      (Eventually.of_forall fun h1 => (Real.continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
        (continuous_finsetSum _ fun i _ => by fun_prop)))).continuousAt)
  have hdom : Integrable (fun h0 : Fin n → ℝ => ∑ i : Fin n, |log (PhiN (-√(B0 / (1 - B0)) * h0 i))|) (gaussV 1) :=
    integrable_finsetSum _ fun i _ =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable
        (integrable_log_PhiN_mul (-√(B0 / (1 - B0)))).abs
  have hint : Integrable g (gaussV 1) := by
    refine hdom.mono' (hcont.log fun h0 => (hpos_in h0).ne').aestronglyMeasurable (Eventually.of_forall fun h0 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (hhi h0)]
    have : -∑ i : Fin n, log (PhiN (-√(B0 / (1 - B0)) * h0 i)) =
        ∑ i : Fin n, |log (PhiN (-√(B0 / (1 - B0)) * h0 i))| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (abs_of_nonpos (log_nonpos (PhiN_pos _).le (PhiN_le_one _))).symm
    linarith [hlo h0]
  exact ⟨hint, hlo, hhi⟩

/-- Clean product splitting over `dGauss n p`. -/
private lemma integral_dGauss_split {n p : ℕ} (g : Fin p → ℝ → ℝ) (F : (Fin n → ℝ) → ℝ) :
    (∫ ζ : DNoise n p → ℝ, (∏ r : Fin p, g r (ζ (Sum.inl (r, 0)))) *
        F (fun i => ζ (Sum.inr (Sum.inl (i, 0)))) ∂dGauss n p) =
      (∏ r : Fin p, ∫ z, g r z ∂N01) * ∫ h1 : Fin n → ℝ, F h1 ∂gaussV 1 := by
  have hmp1 := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (Fin p × Fin 1) ⊕ ((Fin n × Fin 1) ⊕ Unit) => N01)
  rw [dGauss, gaussV, ← hmp1.integral_comp']
  have hsplit : ∀ xy : ((Fin p × Fin 1) → ℝ) × (((Fin n × Fin 1) ⊕ Unit) → ℝ),
      (∏ r : Fin p, g r ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin p × Fin 1) ⊕ ((Fin n × Fin 1) ⊕ Unit) => ℝ)).symm xy (Sum.inl (r, 0)))) *
        F (fun i => (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin p × Fin 1) ⊕ ((Fin n × Fin 1) ⊕ Unit) => ℝ)).symm xy (Sum.inr (Sum.inl (i, 0)))) =
      (∏ r : Fin p, g r (xy.1 (r, 0))) * F (fun i => xy.2 (Sum.inl (i, 0))) := fun _ => rfl
  simp_rw [hsplit]
  rw [MeasureTheory.integral_prod_mul
    (fun x : (Fin p × Fin 1) → ℝ => ∏ r : Fin p, g r (x (r, 0)))
    (fun y : ((Fin n × Fin 1) ⊕ Unit) → ℝ => F (fun i => y (Sum.inl (i, 0))))]
  congr 1
  · have hprod : ∀ x : (Fin p × Fin 1) → ℝ, (∏ r : Fin p, g r (x (r, 0))) = ∏ e : Fin p × Fin 1, g e.1 (x e) := fun x => by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => (Fin.prod_univ_one (fun j : Fin 1 => g r (x (r, j)))).symm
    simp_rw [hprod]
    rw [MeasureTheory.integral_fintype_prod_eq_prod, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => Fin.prod_univ_one _
  · have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin n × Fin 1) ⊕ Unit => N01)
    rw [← hmp2.integral_comp']
    have hfst : ∀ uv : ((Fin n × Fin 1) → ℝ) × (Unit → ℝ),
        F (fun i => (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin 1) ⊕ Unit => ℝ)).symm uv (Sum.inl (i, 0))) =
        F (fun i => uv.1 (i, 0)) := fun _ => rfl
    simp_rw [hfst]
    have hmul1 : (fun uv : ((Fin n × Fin 1) → ℝ) × (Unit → ℝ) => F (fun i => uv.1 (i, 0))) =
        fun uv => (fun u : (Fin n × Fin 1) → ℝ => F (fun i => u (i, 0))) uv.1 * (1 : ℝ) :=
      funext fun _ => (mul_one _).symm
    rw [hmul1, MeasureTheory.integral_prod_mul
      (fun u : (Fin n × Fin 1) → ℝ => F (fun i => u (i, 0))) (fun _ : Unit → ℝ => (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one]
    let he3 : (Fin n × Fin 1) ≃ Fin n :=
      { toFun := Prod.fst, invFun := fun i => (i, 0),
        left_inv := fun ⟨i, j⟩ => by fin_cases j; rfl, right_inv := fun _ => rfl }
    have hmp3 := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => N01) he3
    rw [gaussV, ← hmp3.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rfl

private lemma PshPerc_split {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {B0 a t κ : ℝ}
    (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (ht : 0 ≤ t) (hκ : 0 < κ) :
    κ / n * PshPerc n p (a / κ ^ 2) ((a + t) / κ ^ 2) B0 κ =
      -((n : ℝ) / p)⁻¹ * ∫ z0, log (∫ z1, exp (√((n : ℝ) / p) * |√a * z0 + √t * z1|) ∂N01) ∂N01 +
        (a * (1 - B0) + t) / 2 + Kn n B0 κ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set αn : ℝ := (n : ℝ) / p
  have hαn : 0 < αn := div_pos hn0 hp0
  set A0 := a / κ ^ 2
  set A1 := (a + t) / κ ^ 2
  have hA0_eq : κ * √A0 = √a := by
    rw [show A0 = a / κ ^ 2 from rfl, sqrt_div ha, sqrt_sq hκ.le]; field_simp [hκ.ne']
  have hA10_eq : κ * √(A1 - A0) = √t := by
    have : A1 - A0 = t / κ ^ 2 := by simp only [A1, A0]; ring
    rw [this, sqrt_div ht, sqrt_sq hκ.le]; field_simp [hκ.ne']
  unfold PshPerc Psh
  have hquad : κ / n * ((n : ℝ) / 2 * ∑ l ∈ Icc 1 1, two 0 κ l * (two A0 A1 l * two B0 1 l -
      two A0 A1 (l - 1) * two B0 1 (l - 1))) = (a * (1 - B0) + t) / 2 := by
    simp only [Finset.Icc_self, Finset.sum_singleton, two, one_ne_zero, ↓reduceIte, Nat.sub_self,
      mul_one, A0, A1]
    field_simp [hn0.ne', hκ.ne']; ring
  rw [mul_add, hquad]
  have hleaf : ∀ ξ : HPath n p 1,
      leafV0 (percL n) (cubeCode p) (fun _ _ => 0) (two A0 A1) (two B0 1) ξ =
        -√αn * (∑ r : Fin p, |(gPath (two A0 A1) ξ) r 0|) + PsiPerc n (hPath (two B0 1) ξ) := fun ξ => by
    unfold leafV0 mmSet supSet
    simp only [add_zero]
    have hsup : ∀ i : Fin (Fintype.card (Fin p → Bool)),
        sSup ((fun L => √((n : ℝ) / p) * frob (gPath (two A0 A1) ξ) (cubeCode p i) +
            frob (hPath (two B0 1) ξ) L) '' percL n) =
          √αn * frob (gPath (two A0 A1) ξ) (cubeCode p i) + PsiPerc n (hPath (two B0 1) ξ) := fun i => by
      have himg : (fun L => √((n : ℝ) / p) * frob (gPath (two A0 A1) ξ) (cubeCode p i) +
            frob (hPath (two B0 1) ξ) L) '' percL n =
          (fun x => √αn * frob (gPath (two A0 A1) ξ) (cubeCode p i) + x) ''
            ((fun L => frob (hPath (two B0 1) ξ) L) '' percL n) := by
        rw [← Set.image_comp]; rfl
      rw [himg, PsiPerc]
      exact ((OrderIso.addLeft _).map_csSup' ((percL_nonempty hn).image _) (bddAbove_frob_percL _)).symm
    simp_rw [hsup]
    have hrange_ne : (Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i)).Nonempty :=
      ⟨_, ⟨Fintype.equivFin (Fin p → Bool) (fun _ => false), rfl⟩⟩
    have himg2 : (fun i => √αn * frob (gPath (two A0 A1) ξ) (cubeCode p i) +
          PsiPerc n (hPath (two B0 1) ξ)) '' Set.univ =
        (fun x => x + PsiPerc n (hPath (two B0 1) ξ)) ''
          ((fun x => √αn * x) '' (Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i))) :=
      Set.ext fun y => ⟨fun ⟨i, _, hi⟩ => ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩,
        fun ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hy⟩ => ⟨i, Set.mem_univ _, hy⟩⟩
    rw [himg2]
    have h1 := ((OrderIso.addRight (PsiPerc n (hPath (two B0 1) ξ))).map_csInf'
      (s := (fun x => √αn * x) '' (Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i)))
      (hrange_ne.image _) ((Set.finite_range _).image _).bddBelow).symm
    change sInf ((fun x => x + PsiPerc n (hPath (two B0 1) ξ)) ''
        ((fun x => √αn * x) '' (Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i)))) =
      sInf ((fun x => √αn * x) '' (Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i))) +
        PsiPerc n (hPath (two B0 1) ξ) at h1
    rw [h1]
    have h2 := ((OrderIso.mulLeft₀ (√αn) (sqrt_pos.2 hαn)).map_csInf'
      (s := Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i))
      hrange_ne (Set.finite_range _).bddBelow).symm
    change sInf ((fun x => √αn * x) '' (Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i))) =
      √αn * sInf (Set.range fun i => frob (gPath (two A0 A1) ξ) (cubeCode p i)) at h2
    rw [h2, inf_cubeCode_eq]; ring
  have hTrec : ∀ ξ : HPath n p 1,
      Trec (two 0 κ) (leafV0 (percL n) (cubeCode p) (fun _ _ => 0) (two A0 A1) (two B0 1)) 1 ξ =
        -κ⁻¹ * ((∑ r : Fin p, log (∫ z1, exp (√αn * |√a * ξ 0 (Sum.inl (r, 0)) + √t * z1|) ∂N01)) +
          log (∫ h1 : Fin n → ℝ, exp (-κ * PsiPerc n (Matrix.of fun i _ =>
            √B0 * ξ 0 (Sum.inr (Sum.inl (i, 0))) + √(1 - B0) * h1 i)) ∂gaussV 1)) := fun ξ => by
    simp only [Trec, Nat.sub_zero, two, one_ne_zero, ↓reduceIte]
    congr 1
    have hexp_eq : ∀ ζ : DNoise n p → ℝ,
        exp (-κ * leafV0 (percL n) (cubeCode p) (fun _ _ => 0) (two A0 A1) (two B0 1)
          (Function.update ξ 1 ζ)) =
        (∏ r : Fin p, exp (√αn * |√a * ξ 0 (Sum.inl (r, 0)) + √t * ζ (Sum.inl (r, 0))|)) *
        exp (-κ * PsiPerc n (Matrix.of fun i _ =>
          √B0 * ξ 0 (Sum.inr (Sum.inl (i, 0))) + √(1 - B0) * ζ (Sum.inr (Sum.inl (i, 0))))) := fun ζ => by
      rw [hleaf, mul_add, exp_add, ← exp_sum]
      refine congrArg₂ (· * ·) (congrArg exp ?_) (congrArg (fun M => exp (-κ * PsiPerc n M)) ?_)
      · rw [show -κ * (-√αn * ∑ r : Fin p, |(gPath (two A0 A1) (Function.update ξ 1 ζ)) r 0|) =
            ∑ r : Fin p, √αn * (κ * |(gPath (two A0 A1) (Function.update ξ 1 ζ)) r 0|) by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← abs_of_pos hκ, ← abs_mul]
        congr 2
        have hg_eval : (gPath (two A0 A1) (Function.update ξ 1 ζ)) r 0 =
            √A0 * ξ 0 (Sum.inl (r, 0)) + √(A1 - A0) * ζ (Sum.inl (r, 0)) := by
          unfold gPath
          rw [Matrix.sum_apply, Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, prevV, ↓reduceIte, one_ne_zero, Nat.sub_self,
            sub_zero, two, Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
        rw [hg_eval, mul_add, ← mul_assoc, hA0_eq, ← mul_assoc, hA10_eq]
      · ext i j; fin_cases j
        change (hPath (two B0 1) (Function.update ξ 1 ζ)) i 0 =
          √B0 * ξ 0 (Sum.inr (Sum.inl (i, 0))) + √(1 - B0) * ζ (Sum.inr (Sum.inl (i, 0)))
        unfold hPath
        rw [Matrix.sum_apply, Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, prevV, ↓reduceIte, one_ne_zero, Nat.sub_self,
          sub_zero, two, Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
    have hupd_eq : (⟨1 - 0, Nat.lt_succ_of_le (Nat.sub_le 1 0)⟩ : Fin 2) = 1 := rfl
    simp_rw [hupd_eq, hexp_eq]
    rw [integral_dGauss_split (fun r z1 => exp (√αn * |√a * ξ 0 (Sum.inl (r, 0)) + √t * z1|))
      (fun h1 => exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * ξ 0 (Sum.inr (Sum.inl (i, 0))) + √(1 - B0) * h1 i)))]
    have hpos1 : ∀ r : Fin p, 0 < ∫ z1, exp (√αn * |√a * ξ 0 (Sum.inl (r, 0)) + √t * z1|) ∂N01 := fun r => by
      have hint : Integrable (fun z1 => exp (√αn * |√a * ξ 0 (Sum.inl (r, 0)) + √t * z1|)) N01 :=
        ((perc_integrable_exp_abs_N01 (√αn * √t)).const_mul (exp (√αn * |√a * ξ 0 (Sum.inl (r, 0))|))).mono'
          (by fun_prop) (Eventually.of_forall fun z1 => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]; refine exp_le_exp.2 ?_
            have htri := abs_add_le (√a * ξ 0 (Sum.inl (r, 0))) (√t * z1)
            rw [abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri; nlinarith [sqrt_nonneg αn])
      have : (1 : ℝ) ≤ ∫ z1, exp (√αn * |√a * ξ 0 (Sum.inl (r, 0)) + √t * z1|) ∂N01 := by
        calc (1 : ℝ) = ∫ _z1, (1 : ℝ) ∂N01 := by simp
          _ ≤ _ := integral_mono (integrable_const 1) hint fun _ => one_le_exp (by positivity)
      linarith
    have hpos2 := (exp_PsiPerc_props hn hB0 hκ (fun i => ξ 0 (Sum.inr (Sum.inl (i, 0))))).2.1
    rw [log_mul (Finset.prod_ne_zero_iff.2 fun r _ => (hpos1 r).ne') hpos2.ne',
      log_prod fun r _ => (hpos1 r).ne']
  have hPshT0 : PshT0 1 (percL n) (cubeCode p) (fun _ _ => 0) (two A0 A1) (two B0 1) (two 0 κ) =
      -κ⁻¹ * ((p : ℝ) * ∫ z0, log (∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01) ∂N01 +
        ∫ h0 : Fin n → ℝ, log (∫ h1 : Fin n → ℝ, exp (-κ * PsiPerc n (Matrix.of fun i _ =>
          √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1) ∂gaussV 1) := by
    unfold PshT0
    simp_rw [hTrec]
    have hmp0 : MeasurePreserving (fun ξ : HPath n p 1 => ξ 0) (pathGauss n p 1) (dGauss n p) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 2 => dGauss n p) 0
    have hproj0 : ∀ (G : (DNoise n p → ℝ) → ℝ), AEStronglyMeasurable G (dGauss n p) →
        ∫ ξ : HPath n p 1, G (ξ 0) ∂pathGauss n p 1 = ∫ x : DNoise n p → ℝ, G x ∂dGauss n p := fun G hG => by
      rw [← hmp0.map_eq] at hG ⊢
      exact (MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable hG).symm
    have hint_g1 : Integrable (fun z0 : ℝ => log (∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01)) N01 := by
      have hcont : Continuous (fun z0 : ℝ => log (∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01)) := by
        refine Continuous.log (continuous_iff_continuousAt.2 fun z0 => ?_) fun z0 => by
          have hint1 : Integrable (fun z1 => exp (√αn * |√a * z0 + √t * z1|)) N01 :=
            ((perc_integrable_exp_abs_N01 (√αn * √t)).const_mul (exp (√αn * |√a * z0|))).mono'
              (by fun_prop) (Eventually.of_forall fun z1 => by
                rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]; refine exp_le_exp.2 ?_
                have htri := abs_add_le (√a * z0) (√t * z1)
                rw [abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri; nlinarith [sqrt_nonneg αn])
          have : (1 : ℝ) ≤ ∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01 := by
            calc (1 : ℝ) = ∫ _z1, (1 : ℝ) ∂N01 := by simp
              _ ≤ _ := integral_mono (integrable_const 1) hint1 fun _ => one_le_exp (by positivity)
          linarith
        refine continuousAt_of_dominated (bound := fun z1 => exp (√αn * (√a * (|z0| + 1) + √t * |z1|)))
          (Eventually.of_forall fun x => (by fun_prop : Continuous fun z1 => exp (√αn * |√a * x + √t * z1|)).aestronglyMeasurable)
          ?_ ?_ (Eventually.of_forall fun z1 => by fun_prop)
        · filter_upwards [Metric.ball_mem_nhds z0 one_pos] with x hx
          refine Eventually.of_forall fun z1 => ?_
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; refine exp_le_exp.2 ?_
          have hball : |x| ≤ |z0| + 1 := by
            have := Metric.mem_ball.1 hx; rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub x z0]
          have htri := abs_add_le (√a * x) (√t * z1)
          rw [abs_mul (√a), abs_of_nonneg (sqrt_nonneg a), abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri
          nlinarith [sqrt_nonneg αn, sqrt_nonneg a, mul_le_mul_of_nonneg_left hball (sqrt_nonneg a)]
        · have heq : (fun z1 : ℝ => exp (√αn * (√a * (|z0| + 1) + √t * |z1|))) =
              fun z1 => exp (√αn * (√a * (|z0| + 1))) * exp ((√αn * √t) * |z1|) := by
            ext z1; rw [mul_add, exp_add]; ring_nf
          rw [heq]; exact (perc_integrable_exp_abs_N01 _).const_mul _
      refine ((integrable_N01_abs.const_mul (√αn * √a)).add
        (integrable_const (√αn * √t + (√αn * √t) ^ 2 / 2))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun z0 => ?_)
      have hint1 : Integrable (fun z1 => exp (√αn * |√a * z0 + √t * z1|)) N01 :=
        ((perc_integrable_exp_abs_N01 (√αn * √t)).const_mul (exp (√αn * |√a * z0|))).mono'
          (by fun_prop) (Eventually.of_forall fun z1 => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]; refine exp_le_exp.2 ?_
            have htri := abs_add_le (√a * z0) (√t * z1)
            rw [abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri; nlinarith [sqrt_nonneg αn])
      have hge1 : (1 : ℝ) ≤ ∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01 := by
        calc (1 : ℝ) = ∫ _z1, (1 : ℝ) ∂N01 := by simp
          _ ≤ _ := integral_mono (integrable_const 1) hint1 fun _ => one_le_exp (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hge1)]
      have hup : ∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01 ≤
          exp (√αn * √a * |z0| + (√αn * √t + (√αn * √t) ^ 2 / 2)) := by
        calc _ ≤ ∫ z1, exp (√αn * √a * |z0|) * exp ((√αn * √t) * |z1|) ∂N01 := by
              refine integral_mono hint1 ((perc_integrable_exp_abs_N01 _).const_mul _) fun z1 => ?_
              rw [← exp_add]; refine exp_le_exp.2 ?_
              have htri := abs_add_le (√a * z0) (√t * z1)
              rw [abs_mul, abs_of_nonneg (sqrt_nonneg a), abs_mul, abs_of_nonneg (sqrt_nonneg t)] at htri
              nlinarith [sqrt_nonneg αn]
          _ = exp (√αn * √a * |z0|) * ∫ z1, exp ((√αn * √t) * |z1|) ∂N01 := integral_const_mul _ _
          _ ≤ exp (√αn * √a * |z0|) * exp (√αn * √t + (√αn * √t) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (integral_exp_abs_le (by positivity)) (exp_pos _).le
          _ = _ := (exp_add _ _).symm
      exact (log_le_log (by linarith) hup).trans_eq (log_exp _)
    have hint_g : Integrable (fun x : DNoise n p → ℝ =>
        ∑ r : Fin p, log (∫ z1, exp (√αn * |√a * x (Sum.inl (r, 0)) + √t * z1|) ∂N01)) (dGauss n p) :=
      integrable_finsetSum _ fun r _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : DNoise n p => N01) (Sum.inl (r, 0))).integrable_comp_of_integrable hint_g1
    have hmp_h : MeasurePreserving (fun x : DNoise n p → ℝ => fun i : Fin n => x (Sum.inr (Sum.inl (i, 0))))
        (dGauss n p) (gaussV 1) := by
      have h1 := MeasureTheory.measurePreserving_sumPiEquivProdPi
        (fun _ : (Fin p × Fin 1) ⊕ ((Fin n × Fin 1) ⊕ Unit) => N01)
      have h2 := MeasureTheory.measurePreserving_snd (μ := Measure.pi fun _ : Fin p × Fin 1 => N01)
        (ν := Measure.pi fun _ : (Fin n × Fin 1) ⊕ Unit => N01)
      have h3 := MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : (Fin n × Fin 1) ⊕ Unit => N01)
      have h4 := MeasureTheory.measurePreserving_fst (μ := Measure.pi fun _ : Fin n × Fin 1 => N01)
        (ν := Measure.pi fun _ : Unit => N01)
      let he3 : (Fin n × Fin 1) ≃ Fin n :=
        { toFun := Prod.fst, invFun := fun i => (i, 0),
          left_inv := fun ⟨i, j⟩ => by fin_cases j; rfl, right_inv := fun _ => rfl }
      have h5 := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => N01) he3
      exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
    have hint_h : Integrable (fun x : DNoise n p → ℝ => log (∫ h1 : Fin n → ℝ,
        exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * x (Sum.inr (Sum.inl (i, 0))) + √(1 - B0) * h1 i)) ∂gaussV 1))
        (dGauss n p) := hmp_h.integrable_comp_of_integrable (integrable_log_PsiPerc hn hB0 hκ)
    rw [hproj0 (fun x : DNoise n p → ℝ =>
      -κ⁻¹ * ((∑ r : Fin p, log (∫ z1, exp (√αn * |√a * x (Sum.inl (r, 0)) + √t * z1|) ∂N01)) +
        log (∫ h1 : Fin n → ℝ, exp (-κ * PsiPerc n (Matrix.of fun i _ =>
          √B0 * x (Sum.inr (Sum.inl (i, 0))) + √(1 - B0) * h1 i)) ∂gaussV 1)))
      ((hint_g.add hint_h).const_mul _).aestronglyMeasurable]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [integral_add hint_g hint_h]
    congr 1
    · have hint_r : ∀ r ∈ (Finset.univ : Finset (Fin p)),
          Integrable (fun x : DNoise n p → ℝ => log (∫ z1, exp (√αn * |√a * x (Sum.inl (r, 0)) + √t * z1|) ∂N01))
            (dGauss n p) := fun r _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : DNoise n p => N01) (Sum.inl (r, 0))).integrable_comp_of_integrable hint_g1
      rw [integral_finsetSum Finset.univ hint_r]
      have hterm : ∀ r : Fin p,
          ∫ x : DNoise n p → ℝ, log (∫ z1, exp (√αn * |√a * x (Sum.inl (r, 0)) + √t * z1|) ∂N01) ∂dGauss n p =
          ∫ z0, log (∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01) ∂N01 := fun r =>
        integral_eval_pi (ι := DNoise n p) (Sum.inl (r, 0))
          (fun z0 => log (∫ z1, exp (√αn * |√a * z0 + √t * z1|) ∂N01)) hint_g1.aestronglyMeasurable
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · have h1 := MeasureTheory.integral_map (μ := dGauss n p) hmp_h.measurable.aemeasurable
        (by rw [hmp_h.map_eq]; exact (integrable_log_PsiPerc hn hB0 hκ).aestronglyMeasurable)
      rw [hmp_h.map_eq] at h1
      exact h1.symm
  rw [hPshT0, Kn]
  simp only [αn]
  field_simp [hn0.ne', hp0.ne', hκ.ne']; ring

private lemma Kn_le_Kn0 {n : ℕ} (hn : 0 < n) {B0 κ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) :
    Kn n B0 κ ≤ Kn0 n B0 κ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold Kn Kn0
  have h1 : ∫ h0 : Fin n → ℝ, log (∫ h1 : Fin n → ℝ,
        exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) ∂gaussV 1 ≤
      ∫ h0 : Fin n → ℝ, log (∫ h1 : Fin n → ℝ,
        exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1) ∂gaussV 1 := by
    refine integral_mono (log_Kn0_props hn hB0 hκ).1 (integrable_log_PsiPerc hn ⟨hB0.1, hB0.2.le⟩ hκ) fun h0 => ?_
    have hle1 : ∀ h1 : Fin n → ℝ,
        exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ≤ 1 := fun h1 =>
      exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (sqrt_nonneg _)) (sqrt_nonneg _))
    have hint0 : Integrable (fun h1 : Fin n → ℝ =>
        exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))) (gaussV 1) :=
      Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
        (continuous_finsetSum _ fun i _ => by fun_prop)))).aestronglyMeasurable 1 (Eventually.of_forall fun h1 => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle1 h1)
    have hpos0 : 0 < ∫ h1 : Fin n → ℝ,
        exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 :=
      (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hint0).2 (by
        rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)
    refine log_le_log hpos0 (integral_mono hint0 (exp_PsiPerc_props hn ⟨hB0.1, hB0.2.le⟩ hκ h0).1 fun h1 => exp_le_exp.2 ?_)
    have hle := PsiPerc_le hn (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)
    simp only [Matrix.of_apply] at hle; nlinarith
  have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
  nlinarith

private lemma Kn0_le_e1 {n : ℕ} (hn : 0 < n) {B0 κ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) :
    Kn0 n B0 κ ≤ e1 B0 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold Kn0 e1
  have hprops := log_Kn0_props hn hB0 hκ
  have hint_lhs : Integrable (fun h0 : Fin n → ℝ => ∑ i : Fin n, log (PhiN (-√(B0 / (1 - B0)) * h0 i))) (gaussV 1) :=
    integrable_finsetSum _ fun i _ =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable
        (integrable_log_PhiN_mul (-√(B0 / (1 - B0))))
  have hmono := integral_mono hint_lhs hprops.1 hprops.2.1
  have hlhs_eq : ∫ h0 : Fin n → ℝ, ∑ i : Fin n, log (PhiN (-√(B0 / (1 - B0)) * h0 i)) ∂gaussV 1 =
      (n : ℝ) * ∫ z, log (PhiN (-√(B0 / (1 - B0)) * z)) ∂N01 := by
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun h0 : Fin n → ℝ => log (PhiN (-√(B0 / (1 - B0)) * h0 i))) (gaussV 1) := fun i _ =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable (integrable_log_PhiN_mul _)
    rw [integral_finsetSum Finset.univ hint_i]
    have hterm : ∀ i : Fin n, ∫ h0 : Fin n → ℝ, log (PhiN (-√(B0 / (1 - B0)) * h0 i)) ∂gaussV 1 =
        ∫ z, log (PhiN (-√(B0 / (1 - B0)) * z)) ∂N01 := fun i =>
      integral_eval_pi (ι := Fin n) i (fun z => log (PhiN (-√(B0 / (1 - B0)) * z)))
        (integrable_log_PhiN_mul _).aestronglyMeasurable
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs_eq] at hmono
  have hmul := mul_le_mul_of_nonpos_left hmono (neg_nonpos.2 (inv_nonneg.2 hn0.le))
  have heq : -(n : ℝ)⁻¹ * ((n : ℝ) * ∫ z, log (PhiN (-√(B0 / (1 - B0)) * z)) ∂N01) =
      -∫ z, log (PhiN (-√(B0 / (1 - B0)) * z)) ∂N01 := by field_simp [hn0.ne']
  linarith

private lemma Kn_ge_neg_O {n : ℕ} (hn : 0 < n) {B0 κ : ℝ} (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) :
    -(κ / √(n : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) - κ ^ 2 / (2 * n) ≤ Kn n B0 κ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold Kn
  have hsum_1 : Integrable (fun h0 : Fin n → ℝ => ∑ i : Fin n, (√B0 * |h0 i| + 1)) (gaussV 1) :=
    integrable_finsetSum _ fun i _ =>
      (((MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable
        integrable_N01_abs).const_mul _).add (integrable_const 1)
  have hint_rhs := (hsum_1.const_mul (κ / √(n : ℝ))).add (integrable_const (κ ^ 2 / 2))
  have hmono := integral_mono (integrable_log_PsiPerc hn hB0 hκ) hint_rhs fun h0 => by
    have hp := exp_PsiPerc_props hn hB0 hκ h0
    exact (log_le_log hp.2.1 hp.2.2).trans_eq (log_exp _)
  have hrhs_eq : ∫ h0 : Fin n → ℝ, ((κ / √(n : ℝ)) * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + κ ^ 2 / 2) ∂gaussV 1 =
      (n : ℝ) * ((κ / √(n : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1)) + κ ^ 2 / 2 := by
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun h0 : Fin n → ℝ => √B0 * |h0 i| + 1) (gaussV 1) := fun i _ =>
      (((MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable
        integrable_N01_abs).const_mul _).add (integrable_const 1)
    rw [integral_add (hsum_1.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, integral_finsetSum Finset.univ hint_i]
    have hterm : ∀ i : Fin n, ∫ h0 : Fin n → ℝ, (√B0 * |h0 i| + 1) ∂gaussV 1 = √B0 * (∫ z, |z| ∂N01) + 1 := fun i => by
      have hi_abs : Integrable (fun h0 : Fin n → ℝ => |h0 i|) (gaussV 1) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable integrable_N01_abs
      rw [integral_add (hi_abs.const_mul _) (integrable_const 1),
        integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_eval_pi (ι := Fin n) i (fun z => |z|) integrable_N01_abs.aestronglyMeasurable]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  dsimp only [Pi.add_apply] at hmono
  rw [hrhs_eq] at hmono
  have hmul := mul_le_mul_of_nonpos_left hmono (neg_nonpos.2 (inv_nonneg.2 hn0.le))
  have heq : -(n : ℝ)⁻¹ * ((n : ℝ) * ((κ / √(n : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1)) + κ ^ 2 / 2) =
      -(κ / √(n : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) - κ ^ 2 / (2 * n) := by
    field_simp [hn0.ne']; ring
  linarith

private lemma Kn_ge_Kn0 {n : ℕ} (hn : 0 < n) {B0 κ η : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1)
    (hκ : 0 < κ) (hη : 0 < η) :
    (1 / (1 + η)) * Kn0 n B0 ((1 + η) * κ) -
      (κ / √(n : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) - (1 + η) * κ ^ 2 / (2 * η * n) ≤ Kn n B0 κ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp1 : 1 < 1 + η := by linarith
  have hpq : (1 + η)⁻¹ + ((1 + η) / η)⁻¹ = 1 := by field_simp [hη.ne', (show 1 + η ≠ 0 by linarith)]
  have hconj : (1 + η).HolderConjugate ((1 + η) / η) := Real.holderConjugate_iff.2 ⟨hp1, hpq⟩
  set s := (1 + η) * κ / (η * √(n : ℝ))
  have hs0 : 0 < s := by positivity
  have hpt_h0 : ∀ h0 : Fin n → ℝ,
      log (∫ h1 : Fin n → ℝ, exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1) ≤
      (1 / (1 + η)) * log (∫ h1 : Fin n → ℝ,
        exp (-((1 + η) * κ) * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) +
      (η / (1 + η)) * (s * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + (n : ℝ) * s ^ 2 / 2) := by
    intro h0
    set f : (Fin n → ℝ) → ℝ := fun h1 =>
      exp (-κ * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))
    set g : (Fin n → ℝ) → ℝ := fun h1 =>
      exp ((κ / √(n : ℝ)) * ∑ i : Fin n, (√B0 * |h0 i| + |h1 i|))
    have hfg_le : ∀ h1 : Fin n → ℝ,
        exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ≤ f h1 * g h1 := fun h1 => by
      simp only [f, g, ← exp_add]; refine exp_le_exp.2 ?_
      have hge := PsiPerc_ge hn (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)
      simp only [Matrix.of_apply] at hge
      have htri : ∑ i : Fin n, |√B0 * h0 i + √(1 - B0) * h1 i| ≤ ∑ i : Fin n, (√B0 * |h0 i| + |h1 i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1' := abs_add_le (√B0 * h0 i) (√(1 - B0) * h1 i)
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg B0), abs_mul, abs_of_nonneg (sqrt_nonneg (1 - B0))] at h1'
        have hle1 : √(1 - B0) ≤ 1 := (sqrt_le_sqrt (by linarith [hB0.1])).trans_eq sqrt_one
        nlinarith [abs_nonneg (h1 i)]
      have : κ * ((√(n : ℝ))⁻¹ * ∑ i : Fin n, |√B0 * h0 i + √(1 - B0) * h1 i|) ≤
          (κ / √(n : ℝ)) * ∑ i : Fin n, (√B0 * |h0 i| + |h1 i|) := by
        rw [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (inv_nonneg.2 (sqrt_nonneg _))) hκ.le
      nlinarith
    have hfp : ∀ h1, (f h1) ^ (1 + η) =
        exp (-((1 + η) * κ) * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) := fun h1 => by
      simp only [f, ← Real.exp_mul]; congr 1; ring
    have hgq : ∀ h1, (g h1) ^ ((1 + η) / η) = ∏ i : Fin n, exp (s * (√B0 * |h0 i| + |h1 i|)) := fun h1 => by
      simp only [g, ← Real.exp_mul, ← exp_sum]; congr 1
      rw [← Finset.mul_sum]; simp only [s]; field_simp [hη.ne', (sqrt_pos.2 hn0).ne']
    have hf_cont : Continuous f :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_const.add (continuous_const.mul (continuous_apply i))).max continuous_const).pow 2)))
    have hg_cont : Continuous g :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.add (continuous_apply i).abs))
    have hfp_int : Integrable (fun h1 => (f h1) ^ (1 + η)) (gaussV 1) := by
      simp_rw [hfp]
      exact Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
        (continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_const.add (continuous_const.mul (continuous_apply i))).max continuous_const).pow 2)))).aestronglyMeasurable
        1 (Eventually.of_forall fun h1 => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sqrt_nonneg _)) (sqrt_nonneg _)))
    have hgq_int : Integrable (fun h1 => (g h1) ^ ((1 + η) / η)) (gaussV 1) := by
      simp_rw [hgq]
      refine integrable_pi_prod (f := fun i x => exp (s * (√B0 * |h0 i| + |x|))) fun i => ?_
      have heq : (fun x : ℝ => exp (s * (√B0 * |h0 i| + |x|))) =
          fun x => exp (s * (√B0 * |h0 i|)) * exp (s * |x|) := by ext x; rw [mul_add, exp_add]
      rw [heq]; exact (perc_integrable_exp_abs_N01 _).const_mul _
    have hint_fg : Integrable (fun h1 => f h1 * g h1) (gaussV 1) := by
      refine ((integrable_const (1 : ℝ)).add hgq_int).mono' (hf_cont.mul hg_cont).aestronglyMeasurable
        (Eventually.of_forall fun h1 => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
      dsimp only [Pi.add_apply]
      have hf1 : f h1 ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (sqrt_nonneg _)) (sqrt_nonneg _))
      have hfg1 : f h1 * g h1 ≤ g h1 := mul_le_of_le_one_left (exp_pos _).le hf1
      rcases le_total (g h1) 1 with hg1 | hg1
      · linarith [rpow_pos_of_pos (exp_pos ((κ / √(n : ℝ)) * ∑ i : Fin n, (√B0 * |h0 i| + |h1 i|))) ((1 + η) / η)]
      · have hq1 : 1 ≤ (1 + η) / η := (one_le_div hη).2 (by linarith)
        have : g h1 ≤ (g h1) ^ ((1 + η) / η) := by
          calc g h1 = (g h1) ^ (1 : ℝ) := (rpow_one _).symm
            _ ≤ (g h1) ^ ((1 + η) / η) := Real.rpow_le_rpow_of_exponent_le hg1 hq1
        linarith
    have hprops := exp_PsiPerc_props hn ⟨hB0.1, hB0.2.le⟩ hκ h0
    have hIf_pos : 0 < ∫ h1, (f h1) ^ (1 + η) ∂gaussV 1 :=
      (integral_pos_iff_support_of_nonneg (fun h1 => by rw [hfp]; exact (exp_pos _).le) hfp_int).2 (by
        rw [Function.support_eq_univ fun h1 => by rw [hfp]; exact (exp_pos _).ne', measure_univ]; exact one_pos)
    have hIg_pos : 0 < ∫ h1, (g h1) ^ ((1 + η) / η) ∂gaussV 1 :=
      (integral_pos_iff_support_of_nonneg (fun h1 => by rw [hgq]; exact Finset.prod_nonneg fun _ _ => (exp_pos _).le)
        hgq_int).2 (by
        rw [Function.support_eq_univ fun h1 => by rw [hgq]; exact Finset.prod_ne_zero_iff.2 fun _ _ => (exp_pos _).ne',
          measure_univ]; exact one_pos)
    have hholder : ∫ h1, f h1 * g h1 ∂gaussV 1 ≤
        (∫ h1, (f h1) ^ (1 + η) ∂gaussV 1) ^ (1 / (1 + η)) *
          (∫ h1, (g h1) ^ ((1 + η) / η) ∂gaussV 1) ^ (1 / ((1 + η) / η)) := by
      set A := (∫ h1, (f h1) ^ (1 + η) ∂gaussV 1) ^ (1 / (1 + η))
      set B := (∫ h1, (g h1) ^ ((1 + η) / η) ∂gaussV 1) ^ (1 / ((1 + η) / η))
      have hA : 0 < A := rpow_pos_of_pos hIf_pos _
      have hB : 0 < B := rpow_pos_of_pos hIg_pos _
      have hAp : A ^ (1 + η) = ∫ h1, (f h1) ^ (1 + η) ∂gaussV 1 := by
        simp only [A, ← rpow_mul hIf_pos.le, one_div_mul_cancel (by linarith : (1 + η) ≠ 0), rpow_one]
      have hBq : B ^ ((1 + η) / η) = ∫ h1, (g h1) ^ ((1 + η) / η) ∂gaussV 1 := by
        simp only [B, ← rpow_mul hIg_pos.le, one_div_mul_cancel (by positivity : (1 + η) / η ≠ 0), rpow_one]
      have hyoung : ∀ h1, (f h1 * g h1) / (A * B) ≤
          ((1 + η) * A ^ (1 + η))⁻¹ * (f h1) ^ (1 + η) +
          (((1 + η) / η) * B ^ ((1 + η) / η))⁻¹ * (g h1) ^ ((1 + η) / η) := fun h1 => by
        have h1' := Real.young_inequality_of_nonneg (a := f h1 / A) (b := g h1 / B)
          (div_nonneg (exp_pos _).le hA.le) (div_nonneg (exp_pos _).le hB.le) hconj
        rw [div_mul_div_comm, div_rpow (exp_pos _).le hA.le, div_rpow (exp_pos _).le hB.le] at h1'
        have heq1 : (f h1) ^ (1 + η) / A ^ (1 + η) / (1 + η) = ((1 + η) * A ^ (1 + η))⁻¹ * (f h1) ^ (1 + η) := by
          rw [div_div, mul_comm (A ^ (1 + η)), div_eq_inv_mul]
        have heq2 : (g h1) ^ ((1 + η) / η) / B ^ ((1 + η) / η) / ((1 + η) / η) =
            (((1 + η) / η) * B ^ ((1 + η) / η))⁻¹ * (g h1) ^ ((1 + η) / η) := by
          rw [div_div, mul_comm (B ^ ((1 + η) / η)), div_eq_inv_mul]
        linarith
      have hmono := integral_mono (hint_fg.div_const (A * B))
        ((hfp_int.const_mul _).add (hgq_int.const_mul _)) hyoung
      dsimp only [Pi.add_apply] at hmono
      rw [integral_div, integral_add (hfp_int.const_mul _) (hgq_int.const_mul _),
        integral_const_mul, integral_const_mul, ← hAp, ← hBq] at hmono
      have h1' : ((1 + η) * A ^ (1 + η))⁻¹ * A ^ (1 + η) = (1 + η)⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos hA _).ne', mul_one]
      have h2' : (((1 + η) / η) * B ^ ((1 + η) / η))⁻¹ * B ^ ((1 + η) / η) = ((1 + η) / η)⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos hB _).ne', mul_one]
      rw [h1', h2', hpq] at hmono
      exact (div_le_one (mul_pos hA hB)).1 hmono
    have hIg_le : ∫ h1, (g h1) ^ ((1 + η) / η) ∂gaussV 1 ≤
        exp (s * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + (n : ℝ) * s ^ 2 / 2) := by
      simp_rw [hgq]
      rw [gaussV, MeasureTheory.integral_fintype_prod_eq_prod (f := fun i x => exp (s * (√B0 * |h0 i| + |x|)))]
      calc ∏ i : Fin n, ∫ x, exp (s * (√B0 * |h0 i| + |x|)) ∂N01
          ≤ ∏ i : Fin n, exp (s * (√B0 * |h0 i| + 1) + s ^ 2 / 2) := by
            gcongr with i _
            have heq : (fun x : ℝ => exp (s * (√B0 * |h0 i| + |x|))) =
                fun x => exp (s * (√B0 * |h0 i|)) * exp (s * |x|) := by ext x; rw [mul_add, exp_add]
            rw [heq, integral_const_mul]
            calc _ ≤ exp (s * (√B0 * |h0 i|)) * exp (s + s ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_left (integral_exp_abs_le hs0.le) (exp_pos _).le
              _ = _ := by rw [← exp_add]; congr 1; ring
        _ = exp (s * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + (n : ℝ) * s ^ 2 / 2) := by
            rw [← exp_sum]; congr 1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    have hle_tot := (integral_mono hprops.1 hint_fg hfg_le).trans hholder
    have hlog := log_le_log hprops.2.1 hle_tot
    rw [log_mul (rpow_pos_of_pos hIf_pos _).ne' (rpow_pos_of_pos hIg_pos _).ne',
      log_rpow hIf_pos, log_rpow hIg_pos] at hlog
    have hlog_g : log (∫ h1, (g h1) ^ ((1 + η) / η) ∂gaussV 1) ≤
        s * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + (n : ℝ) * s ^ 2 / 2 :=
      (log_le_log hIg_pos hIg_le).trans_eq (log_exp _)
    simp_rw [hfp] at hlog
    rw [one_div_div] at hlog
    have hmul_g := mul_le_mul_of_nonneg_left hlog_g (by positivity : 0 ≤ η / (1 + η))
    linarith
  have hsum_1 : Integrable (fun h0 : Fin n → ℝ => ∑ i : Fin n, (√B0 * |h0 i| + 1)) (gaussV 1) :=
    integrable_finsetSum _ fun i _ =>
      (((MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable
        integrable_N01_abs).const_mul _).add (integrable_const 1)
  have hint_Kn0 := (log_Kn0_props hn hB0 (by positivity : 0 < (1 + η) * κ)).1
  have hint_t1 : Integrable (fun h0 : Fin n → ℝ => (1 / (1 + η)) * log (∫ h1 : Fin n → ℝ,
      exp (-((1 + η) * κ) * √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1))
      (gaussV 1) := hint_Kn0.const_mul (1 / (1 + η))
  have hint_t2 : Integrable (fun h0 : Fin n → ℝ =>
      (η / (1 + η)) * (s * (∑ i : Fin n, (√B0 * |h0 i| + 1)) + (n : ℝ) * s ^ 2 / 2)) (gaussV 1) :=
    ((hsum_1.const_mul s).add (integrable_const ((n : ℝ) * s ^ 2 / 2))).const_mul (η / (1 + η))
  have hmono := integral_mono (integrable_log_PsiPerc hn ⟨hB0.1, hB0.2.le⟩ hκ) (hint_t1.add hint_t2) hpt_h0
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hint_t1 hint_t2, integral_const_mul, integral_const_mul,
    integral_add (hsum_1.const_mul s) (integrable_const ((n : ℝ) * s ^ 2 / 2)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hmono
  have hsum_eq : ∫ h0 : Fin n → ℝ, ∑ i : Fin n, (√B0 * |h0 i| + 1) ∂gaussV 1 =
      (n : ℝ) * (√B0 * (∫ z, |z| ∂N01) + 1) := by
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun h0 : Fin n → ℝ => √B0 * |h0 i| + 1) (gaussV 1) := fun i _ =>
      (((MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable
        integrable_N01_abs).const_mul _).add (integrable_const 1)
    rw [integral_finsetSum Finset.univ hint_i]
    have hterm : ∀ i : Fin n, ∫ h0 : Fin n → ℝ, (√B0 * |h0 i| + 1) ∂gaussV 1 = √B0 * (∫ z, |z| ∂N01) + 1 := fun i => by
      have hi_abs : Integrable (fun h0 : Fin n → ℝ => |h0 i|) (gaussV 1) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable integrable_N01_abs
      rw [integral_add (hi_abs.const_mul _) (integrable_const 1),
        integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_eval_pi (ι := Fin n) i (fun z => |z|) integrable_N01_abs.aestronglyMeasurable]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_eq] at hmono
  have hmul := mul_le_mul_of_nonpos_left hmono (neg_nonpos.2 (inv_nonneg.2 hn0.le))
  unfold Kn Kn0
  have hterm2 : -(n : ℝ)⁻¹ * ((η / (1 + η)) * (s * ((n : ℝ) * (√B0 * (∫ z, |z| ∂N01) + 1)) + (n : ℝ) * s ^ 2 / 2)) =
      -(κ / √(n : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) - (1 + η) * κ ^ 2 / (2 * η * n) := by
    simp only [s]
    have h1η : (1 + η) ≠ 0 := by linarith
    have hsn : √(n : ℝ) ≠ 0 := (sqrt_pos.2 hn0).ne'
    have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt hn0.le
    field_simp [hn0.ne', hη.ne', h1η, hsn]
    ring_nf; rw [hsq]; ring
  linarith

/-- `L^1` law of large numbers for i.i.d. `N(0,1)` averages of an `L^2` function. -/
private lemma L1_avg_tendsto_zero {φ : ℝ → ℝ} (hφ : MemLp φ 2 N01) :
    Tendsto (fun n : ℕ => ∫ h0 : Fin n → ℝ, |(n : ℝ)⁻¹ * (∑ i : Fin n, φ (h0 i)) - ∫ z, φ z ∂N01| ∂gaussV 1)
      atTop (𝓝 0) := by
  set μ := ∫ z, φ z ∂N01
  set ψ : ℝ → ℝ := fun z => φ z - μ
  have hψ_lp : MemLp ψ 2 N01 := hφ.sub (memLp_const μ)
  have hψ_mean : ∫ z, ψ z ∂N01 = 0 := by
    rw [integral_sub (hφ.integrable one_le_two) (integrable_const μ), integral_const, probReal_univ, one_smul, sub_self]
  set V := ∫ z, ψ z ^ 2 ∂N01
  have hbound : ∀ n : ℕ, 0 < n →
      ∫ h0 : Fin n → ℝ, |(n : ℝ)⁻¹ * (∑ i : Fin n, φ (h0 i)) - μ| ∂gaussV 1 ≤ √(V / n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have heq : ∀ h0 : Fin n → ℝ, (n : ℝ)⁻¹ * (∑ i : Fin n, φ (h0 i)) - μ = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i) := fun h0 => by
      simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn0.ne']
    simp_rw [heq]
    have hS_lp : MemLp (fun h0 : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)) 2 (gaussV 1) :=
      (memLp_finsetSum Finset.univ fun i _ =>
        hψ_lp.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i)).const_mul _
    have hcs : (∫ h0 : Fin n → ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)| ∂gaussV 1) ^ 2 ≤
        ∫ h0 : Fin n → ℝ, ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)) ^ 2 ∂gaussV 1 := by
      set m1 := ∫ h0 : Fin n → ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)| ∂gaussV 1
      have hsq_int : Integrable (fun h0 : Fin n → ℝ => ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)) ^ 2) (gaussV 1) := by
        simpa [Real.norm_eq_abs, sq_abs] using hS_lp.integrable_sq
      have habs_int : Integrable (fun h0 : Fin n → ℝ => |(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)|) (gaussV 1) :=
        (hS_lp.integrable one_le_two).abs
      have hnn : 0 ≤ ∫ h0 : Fin n → ℝ, (|(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)| - m1) ^ 2 ∂gaussV 1 :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun h0 : Fin n → ℝ => (|(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)| - m1) ^ 2) =
          fun h0 => ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)) ^ 2 - 2 * m1 * |(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)| + m1 ^ 2 := by
        ext h0; ring_nf; rw [sq_abs]; ring
      have h12_int : Integrable (fun h0 : Fin n → ℝ =>
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)) ^ 2 - 2 * m1 * |(n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)|) (gaussV 1) :=
        hsq_int.sub (habs_int.const_mul (2 * m1))
      rw [hexp, integral_add h12_int (integrable_const (m1 ^ 2)),
        integral_sub hsq_int (habs_int.const_mul (2 * m1)), integral_const_mul, integral_const,
        probReal_univ, one_smul] at hnn
      linarith
    have hvar : ∫ h0 : Fin n → ℝ, ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)) ^ 2 ∂gaussV 1 = V / n := by
      have hexp : ∀ h0 : Fin n → ℝ, ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (h0 i)) ^ 2 =
          ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ψ (h0 i) * ψ (h0 j) := fun h0 => by
        rw [mul_pow, inv_pow]
        congr 1; rw [pow_two, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hexp]
      rw [integral_const_mul]
      have hint_ij : ∀ i j : Fin n, Integrable (fun h0 : Fin n → ℝ => ψ (h0 i) * ψ (h0 j)) (gaussV 1) := fun i j =>
        (hψ_lp.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i)).integrable_mul
          (hψ_lp.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) j))
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
      have hterm : ∀ i : Fin n, ∫ h0 : Fin n → ℝ, ∑ j : Fin n, ψ (h0 i) * ψ (h0 j) ∂gaussV 1 = V := fun i => by
        rw [integral_finsetSum _ fun j _ => hint_ij i j]
        rw [Finset.sum_eq_single i]
        · have heq' : (fun h0 : Fin n → ℝ => ψ (h0 i) * ψ (h0 i)) = fun h0 => ψ (h0 i) ^ 2 := by ext h0; rw [pow_two]
          rw [heq']
          exact integral_eval_pi (ι := Fin n) i (fun z => ψ z ^ 2) (hψ_lp.aestronglyMeasurable.pow 2)
        · intro j _ hji
          have hprod : (fun h0 : Fin n → ℝ => ψ (h0 i) * ψ (h0 j)) =
              fun h0 => ∏ k : Fin n, if k = i then ψ (h0 k) else if k = j then ψ (h0 k) else 1 := by
            ext h0
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]
            have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
            simp only [hji, ↓reduceIte]
            have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, if k = i then ψ (h0 k) else if k = j then ψ (h0 k) else 1) = 1 :=
              Finset.prod_eq_one fun k hk => by
                have h2 : k ≠ j := (Finset.mem_erase.1 hk).1
                have h1 : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
                simp [h1, h2]
            rw [hrest, mul_one]
          rw [hprod, gaussV, MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun k x => if k = i then ψ x else if k = j then ψ x else 1)]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [↓reduceIte, hψ_mean]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn0.ne']
    rw [hvar] at hcs
    rw [← sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]
    exact sqrt_le_sqrt hcs
  have hzero : Tendsto (fun n : ℕ => √(V / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => V / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using h2
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (Filter.eventually_atTop.2 ⟨1, fun n hn => hbound n hn⟩) hzero

private lemma tendsto_Gfz_ratio {α B0 a t : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p)
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Tendsto (fun j => Gfz ((n j : ℝ) / p j) B0 a t) atTop (𝓝 (Gfz α B0 a t)) := by
  unfold Gfz
  have hrat : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α) := hs.ratio
  have hcont_outer : ContinuousAt (fun x : ℝ => ∫ z0, log (∫ z1, exp (√x * |√a * z0 + √t * z1|) ∂N01) ∂N01) α := by
    have hcont_in : ∀ z0 : ℝ, ContinuousAt (fun x : ℝ => ∫ z1, exp (√x * |√a * z0 + √t * z1|) ∂N01) α := fun z0 => by
      refine continuousAt_of_dominated
        (bound := fun z1 => exp (√(2 * α) * (√a * |z0| + √t * |z1|)))
        (Eventually.of_forall fun x => (by fun_prop : Continuous fun z1 => exp (√x * |√a * z0 + √t * z1|)).aestronglyMeasurable)
        ?_ ?_ (Eventually.of_forall fun z1 => by fun_prop)
      · filter_upwards [Iio_mem_nhds (show α < 2 * α by linarith)] with x hx
        refine Eventually.of_forall fun z1 => ?_
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; refine exp_le_exp.2 ?_
        have htri := abs_add_le (√a * z0) (√t * z1)
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg a), abs_mul, abs_of_nonneg (sqrt_nonneg t)] at htri
        have hsq : √x ≤ √(2 * α) := sqrt_le_sqrt (le_of_lt hx)
        nlinarith [sqrt_nonneg x, abs_nonneg (√a * z0 + √t * z1)]
      · have heq : (fun z1 : ℝ => exp (√(2 * α) * (√a * |z0| + √t * |z1|))) =
            fun z1 => exp (√(2 * α) * (√a * |z0|)) * exp ((√(2 * α) * √t) * |z1|) := by
          ext z1; rw [mul_add, exp_add]; ring_nf
        rw [heq]; exact (perc_integrable_exp_abs_N01 _).const_mul _
    refine continuousAt_of_dominated
      (bound := fun z0 => √(2 * α) * √a * |z0| + (√(2 * α) * √t + (√(2 * α) * √t) ^ 2 / 2))
      ?_ ?_ ((integrable_N01_abs.const_mul _).add (integrable_const _)) ?_
    · filter_upwards [Ioi_mem_nhds (show 0 < α from hα)] with x hx
      have hcont : Continuous (fun z0 : ℝ => log (∫ z1, exp (√x * |√a * z0 + √t * z1|) ∂N01)) := by
        refine Continuous.log (continuous_iff_continuousAt.2 fun z0 => ?_) fun z0 => by
          have hint1 : Integrable (fun z1 => exp (√x * |√a * z0 + √t * z1|)) N01 :=
            ((perc_integrable_exp_abs_N01 (√x * √t)).const_mul (exp (√x * |√a * z0|))).mono'
              (by fun_prop) (Eventually.of_forall fun z1 => by
                rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]; refine exp_le_exp.2 ?_
                have htri := abs_add_le (√a * z0) (√t * z1)
                rw [abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri; nlinarith [sqrt_nonneg x])
          have : (1 : ℝ) ≤ ∫ z1, exp (√x * |√a * z0 + √t * z1|) ∂N01 := by
            calc (1 : ℝ) = ∫ _z1, (1 : ℝ) ∂N01 := by simp
              _ ≤ _ := integral_mono (integrable_const 1) hint1 fun _ => one_le_exp (by positivity)
          linarith
        refine continuousAt_of_dominated (bound := fun z1 => exp (√x * (√a * (|z0| + 1) + √t * |z1|)))
          (Eventually.of_forall fun y => (by fun_prop : Continuous fun z1 => exp (√x * |√a * y + √t * z1|)).aestronglyMeasurable)
          ?_ ?_ (Eventually.of_forall fun z1 => by fun_prop)
        · filter_upwards [Metric.ball_mem_nhds z0 one_pos] with y hy
          refine Eventually.of_forall fun z1 => ?_
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; refine exp_le_exp.2 ?_
          have hball : |y| ≤ |z0| + 1 := by
            have := Metric.mem_ball.1 hy; rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub y z0]
          have htri := abs_add_le (√a * y) (√t * z1)
          rw [abs_mul (√a), abs_of_nonneg (sqrt_nonneg a), abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri
          nlinarith [sqrt_nonneg x, sqrt_nonneg a, mul_le_mul_of_nonneg_left hball (sqrt_nonneg a)]
        · have heq : (fun z1 : ℝ => exp (√x * (√a * (|z0| + 1) + √t * |z1|))) =
              fun z1 => exp (√x * (√a * (|z0| + 1))) * exp ((√x * √t) * |z1|) := by
            ext z1; rw [mul_add, exp_add]; ring_nf
          rw [heq]; exact (perc_integrable_exp_abs_N01 _).const_mul _
      exact hcont.aestronglyMeasurable
    · filter_upwards [Iio_mem_nhds (show α < 2 * α by linarith)] with x hx
      refine Eventually.of_forall fun z0 => ?_
      have hint1 : Integrable (fun z1 => exp (√x * |√a * z0 + √t * z1|)) N01 :=
        ((perc_integrable_exp_abs_N01 (√x * √t)).const_mul (exp (√x * |√a * z0|))).mono'
          (by fun_prop) (Eventually.of_forall fun z1 => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]; refine exp_le_exp.2 ?_
            have htri := abs_add_le (√a * z0) (√t * z1)
            rw [abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri; nlinarith [sqrt_nonneg x])
      have hge1 : (1 : ℝ) ≤ ∫ z1, exp (√x * |√a * z0 + √t * z1|) ∂N01 := by
        calc (1 : ℝ) = ∫ _z1, (1 : ℝ) ∂N01 := by simp
          _ ≤ _ := integral_mono (integrable_const 1) hint1 fun _ => one_le_exp (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hge1)]
      have hsq : √x ≤ √(2 * α) := sqrt_le_sqrt (le_of_lt hx)
      have hup : ∫ z1, exp (√x * |√a * z0 + √t * z1|) ∂N01 ≤
          exp (√(2 * α) * √a * |z0| + (√(2 * α) * √t + (√(2 * α) * √t) ^ 2 / 2)) := by
        calc _ ≤ ∫ z1, exp (√(2 * α) * √a * |z0|) * exp ((√(2 * α) * √t) * |z1|) ∂N01 := by
              refine integral_mono hint1 ((perc_integrable_exp_abs_N01 _).const_mul _) fun z1 => ?_
              rw [← exp_add]; refine exp_le_exp.2 ?_
              have htri := abs_add_le (√a * z0) (√t * z1)
              rw [abs_mul, abs_of_nonneg (sqrt_nonneg a), abs_mul, abs_of_nonneg (sqrt_nonneg t)] at htri
              nlinarith [sqrt_nonneg x, abs_nonneg (√a * z0 + √t * z1)]
          _ = exp (√(2 * α) * √a * |z0|) * ∫ z1, exp ((√(2 * α) * √t) * |z1|) ∂N01 := integral_const_mul _ _
          _ ≤ exp (√(2 * α) * √a * |z0|) * exp (√(2 * α) * √t + (√(2 * α) * √t) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (integral_exp_abs_le (by positivity)) (exp_pos _).le
          _ = _ := (exp_add _ _).symm
      exact (log_le_log (by linarith) hup).trans_eq (log_exp _)
    · refine Eventually.of_forall fun z0 => (hcont_in z0).log ?_
      have hint1 : Integrable (fun z1 => exp (√α * |√a * z0 + √t * z1|)) N01 :=
        ((perc_integrable_exp_abs_N01 (√α * √t)).const_mul (exp (√α * |√a * z0|))).mono'
          (by fun_prop) (Eventually.of_forall fun z1 => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]; refine exp_le_exp.2 ?_
            have htri := abs_add_le (√a * z0) (√t * z1)
            rw [abs_mul (√t), abs_of_nonneg (sqrt_nonneg t)] at htri; nlinarith [sqrt_nonneg α])
      have : (1 : ℝ) ≤ ∫ z1, exp (√α * |√a * z0 + √t * z1|) ∂N01 := by
        calc (1 : ℝ) = ∫ _z1, (1 : ℝ) ∂N01 := by simp
          _ ≤ _ := integral_mono (integrable_const 1) hint1 fun _ => one_le_exp (by positivity)
      linarith
  exact (tendsto_const_nhds.sub ((hrat.inv₀ hα.ne').mul (hcont_outer.tendsto.comp hrat))).add tendsto_const_nhds

private lemma memLp_log_PhiN_mul (c : ℝ) : MemLp (fun z => log (PhiN (c * z))) 2 N01 := by
  have hcont : Continuous (fun z => log (PhiN (c * z))) :=
    (continuous_PhiN.comp (continuous_const.mul continuous_id)).log fun z => (PhiN_pos _).ne'
  have hbd : ∀ x : ℝ, |log (PhiN x)| ≤ log 2 + |log (√(2 * π))| + (|x| + 1) ^ 2 / 2 := by
    intro x
    have hle0 : log (PhiN x) ≤ 0 := log_nonpos (PhiN_pos x).le (PhiN_le_one x)
    rw [abs_of_nonpos hle0]
    by_cases hx : 0 ≤ x
    · have hmono : PhiN 0 ≤ PhiN x := measureReal_mono (Set.Iic_subset_Iic.2 hx) (measure_ne_top _ _)
      have hlg : -log 2 ≤ log (PhiN x) := by
        calc -log 2 = log (1 / 2) := by rw [one_div, log_inv]
          _ = log (PhiN 0) := by rw [PhiN_zero]
          _ ≤ log (PhiN x) := log_le_log (PhiN_pos 0) hmono
      have : 0 ≤ |log (√(2 * π))| + (|x| + 1) ^ 2 / 2 := by positivity
      linarith
    · push Not at hx
      have hlow : (√(2 * π))⁻¹ * exp (-(x - 1) ^ 2 / 2) ≤ PhiN x := by
        rw [PhiN_eq_integral]
        have hsub : ∫ t in Set.Ioo (x - 1) x, ProbabilityTheory.gaussianPDFReal 0 1 t ≤
            ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t :=
          setIntegral_mono_set (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
            (Eventually.of_forall fun t => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)
            (Eventually.of_forall fun _ ht => ht.2.le)
        refine le_trans ?_ hsub
        have hconst : (√(2 * π))⁻¹ * exp (-(x - 1) ^ 2 / 2) =
            ∫ _ in Set.Ioo (x - 1) x, ((√(2 * π))⁻¹ * exp (-(x - 1) ^ 2 / 2)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
        rw [hconst]
        refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioo fun t ht => ?_
        simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [ht.1, ht.2])) (by positivity)
      have hlg := log_le_log (by positivity) hlow
      rw [log_mul (by positivity) (exp_pos _).ne', log_inv, log_exp] at hlg
      have hsq_eq : (x - 1) ^ 2 = (|x| + 1) ^ 2 := by rw [abs_of_neg hx]; ring
      rw [hsq_eq] at hlg
      linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num), le_abs_self (log (√(2 * π)))]
  have hz4 : MemLp (fun z : ℝ => z ^ 2) 2 N01 := by
    have h4 := ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4
    refine (memLp_two_iff_integrable_sq (continuous_pow 2).aestronglyMeasurable).2 ?_
    have h4i : Integrable (fun z : ℝ => ‖z‖ ^ (4 : ℝ)) N01 := by
      have := h4.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa using this
    refine h4i.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]
  have hdom : MemLp (fun z : ℝ => (log 2 + |log (√(2 * π))| + 1 / 2) + (c ^ 2 / 2) * z ^ 2 + |c| * |z|) 2 N01 :=
    ((memLp_const _).add (hz4.const_mul _)).add ((ProbabilityTheory.memLp_id_gaussianReal 2).abs.const_mul _)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have heq : (log 2 + |log (√(2 * π))| + 1 / 2) + (c ^ 2 / 2) * z ^ 2 + |c| * |z| =
      log 2 + |log (√(2 * π))| + (|c * z| + 1) ^ 2 / 2 := by
    rw [abs_mul]; ring_nf; rw [sq_abs, sq_abs]; ring
  rw [heq]; exact hbd (c * z)

private lemma liminf_Kn0_ge_min {B0 κ' ε θ : ℝ} {n : ℕ → ℕ} (hn_pos : ∀ j, 0 < n j)
    (hn_top : Tendsto n atTop atTop) (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ' : 0 < κ')
    (hε : 0 < ε) (hθ : 0 < θ) :
    min (-θ * ε ^ 2 - LamB B0 (-θ)) (κ' * ε) ≤ liminf (fun j => Kn0 (n j) B0 κ') atTop := by
  have hv : 0 < 1 - B0 := by linarith [hB0.2]
  set lθ : ℝ → ℝ := fun x => log (∫ z1, exp (-θ * (max (√B0 * x + √(1 - B0) * z1) 0) ^ 2) ∂N01)
  have hlθ_hi : ∀ x : ℝ, lθ x ≤ 0 := fun x => by
    have hint : Integrable (fun z1 => exp (-θ * (max (√B0 * x + √(1 - B0) * z1) 0) ^ 2)) N01 :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z1 => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * x + √(1 - B0) * z1) 0)]))
    refine log_nonpos (integral_nonneg fun _ => (exp_pos _).le) ?_
    exact (integral_mono hint (integrable_const 1) fun z1 =>
      exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * x + √(1 - B0) * z1) 0)])).trans_eq (by simp)
  have hlθ_lo : ∀ x : ℝ, log (PhiN (-√(B0 / (1 - B0)) * x)) ≤ lθ x := fun x => by
    have hint : Integrable (fun z1 => exp (-θ * (max (√B0 * x + √(1 - B0) * z1) 0) ^ 2)) N01 :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z1 => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * x + √(1 - B0) * z1) 0)]))
    have hge : PhiN (-√(B0 / (1 - B0)) * x) ≤ ∫ z1, exp (-θ * (max (√B0 * x + √(1 - B0) * z1) 0) ^ 2) ∂N01 := by
      have h1 : PhiN (-√(B0 / (1 - B0)) * x) =
          ∫ z1, (Set.Iic (-√(B0 / (1 - B0)) * x)).indicator (fun _ => (1 : ℝ)) z1 ∂N01 := by
        rw [MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]; rfl
      rw [h1]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) hint fun z1 => ?_
      by_cases hz : z1 ≤ -√(B0 / (1 - B0)) * x
      · rw [Set.indicator_of_mem hz]
        have hle0 : √B0 * x + √(1 - B0) * z1 ≤ 0 := by
          have hi := mul_le_mul_of_nonneg_left hz (sqrt_nonneg (1 - B0))
          have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * x) = -√B0 * x := by
            rw [sqrt_div hB0.1]; field_simp [(sqrt_pos.2 hv).ne']
          linarith
        rw [max_eq_right hle0, zero_pow two_ne_zero, mul_zero, exp_zero]
      · rw [Set.indicator_of_notMem hz]; exact (exp_pos _).le
    exact log_le_log (PhiN_pos _) hge
  have hlθ_lp : MemLp lθ 2 N01 := by
    have hcont : Continuous (fun x => ∫ z1, exp (-θ * (max (√B0 * x + √(1 - B0) * z1) 0) ^ 2) ∂N01) := by
      refine continuous_iff_continuousAt.2 fun x => continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
        (Eventually.of_forall fun y => (by fun_prop : Continuous fun z1 => exp (-θ * (max (√B0 * y + √(1 - B0) * z1) 0) ^ 2)).aestronglyMeasurable)
        (Eventually.of_forall fun y => Eventually.of_forall fun z1 => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * y + √(1 - B0) * z1) 0)]))
        (integrable_const 1) (Eventually.of_forall fun z1 => by fun_prop)
    have hpos : ∀ x, (∫ z1, exp (-θ * (max (√B0 * x + √(1 - B0) * z1) 0) ^ 2) ∂N01) ≠ 0 := fun x =>
      ((integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
        (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z1 => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * x + √(1 - B0) * z1) 0)])))).2 (by
        rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)).ne'
    refine (memLp_log_PhiN_mul (-√(B0 / (1 - B0)))).abs.mono' (hcont.log hpos).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [Pi.abs_apply]
    rw [Real.norm_eq_abs, abs_of_nonpos (hlθ_hi x), abs_of_nonpos (log_nonpos (PhiN_pos _).le (PhiN_le_one _))]
    linarith [hlθ_lo x]
  have hKn0_ge : ∀ j, min (-θ * ε ^ 2 - LamB B0 (-θ)) (κ' * ε) - log 2 / (n j : ℝ) -
      ∫ h0 : Fin (n j) → ℝ, |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), lθ (h0 i)) - LamB B0 (-θ)| ∂gaussV 1 ≤
      Kn0 (n j) B0 κ' := by
    intro j
    set m := n j
    have hm : 0 < m := hn_pos j
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hpt2 : ∀ h0 : Fin m → ℝ,
        (m : ℝ)⁻¹ * log (∫ h1 : Fin m → ℝ,
          exp (-κ' * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) ≤
        log 2 / m + max (θ * ε ^ 2 + LamB B0 (-θ)) (-κ' * ε) +
          |(m : ℝ)⁻¹ * (∑ i : Fin m, lθ (h0 i)) - LamB B0 (-θ)| := by
      intro h0
      have hle1 : ∀ h1 : Fin m → ℝ,
          exp (-κ' * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ≤ 1 := fun h1 =>
        exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ'.le) (sqrt_nonneg _)) (sqrt_nonneg _))
      have hint0 : Integrable (fun h1 : Fin m → ℝ =>
          exp (-κ' * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))) (gaussV 1) :=
        Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
          (continuous_finsetSum _ fun i _ => by fun_prop)))).aestronglyMeasurable 1 (Eventually.of_forall fun h1 => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle1 h1)
      have hpos0 : 0 < ∫ h1 : Fin m → ℝ,
          exp (-κ' * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 :=
        (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hint0).2 (by
          rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)
      have hchern : ∀ h1 : Fin m → ℝ,
          exp (-κ' * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ≤
          exp (θ * (m : ℝ) * ε ^ 2) * (∏ i : Fin m, exp (-θ * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) +
          exp (-κ' * (m : ℝ) * ε) := fun h1 => by
        by_cases hle : ∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2 ≤ (m : ℝ) * ε ^ 2
        · have h2' : (1 : ℝ) ≤ exp (θ * (m : ℝ) * ε ^ 2) *
              ∏ i : Fin m, exp (-θ * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) := by
            rw [← exp_sum, ← exp_add, ← Finset.mul_sum]; exact one_le_exp (by nlinarith)
          linarith [hle1 h1, exp_pos (-κ' * (m : ℝ) * ε)]
        · push Not at hle
          have hsq : √(m : ℝ) * ε ≤ √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) := by
            rw [← sqrt_sq hε.le, ← sqrt_mul hm0.le]; exact sqrt_le_sqrt hle.le
          have h1' : exp (-κ' * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ≤
              exp (-κ' * (m : ℝ) * ε) := by
            refine exp_le_exp.2 ?_
            have : √(m : ℝ) * (√(m : ℝ) * ε) = (m : ℝ) * ε := by rw [← mul_assoc, mul_self_sqrt hm0.le]
            nlinarith [mul_le_mul_of_nonneg_left hsq (sqrt_nonneg (m : ℝ))]
          have hnn : 0 ≤ exp (θ * (m : ℝ) * ε ^ 2) *
              ∏ i : Fin m, exp (-θ * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) :=
            mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
          linarith
      have hprod_int : Integrable (fun h1 : Fin m → ℝ =>
          ∏ i : Fin m, exp (-θ * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) (gaussV 1) :=
        integrable_pi_prod (f := fun i z1 => exp (-θ * (max (√B0 * h0 i + √(1 - B0) * z1) 0) ^ 2)) fun i =>
          Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z1 => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * h0 i + √(1 - B0) * z1) 0)]))
      have hprod_mul_int : Integrable (fun h1 : Fin m → ℝ =>
          exp (θ * (m : ℝ) * ε ^ 2) * ∏ i : Fin m, exp (-θ * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) (gaussV 1) :=
        hprod_int.const_mul _
      have hint_sum := integral_mono hint0 (hprod_mul_int.add (integrable_const _)) hchern
      dsimp only [Pi.add_apply] at hint_sum
      rw [integral_add hprod_mul_int (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul, gaussV, MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun i z1 => exp (-θ * (max (√B0 * h0 i + √(1 - B0) * z1) 0) ^ 2))] at hint_sum
      have hprod_eq : ∏ i : Fin m, ∫ z1, exp (-θ * (max (√B0 * h0 i + √(1 - B0) * z1) 0) ^ 2) ∂N01 =
          exp (∑ i : Fin m, lθ (h0 i)) := by
        rw [exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpos_i : 0 < ∫ z1, exp (-θ * (max (√B0 * h0 i + √(1 - B0) * z1) 0) ^ 2) ∂N01 :=
          (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
            (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z1 => by
              rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
              exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * h0 i + √(1 - B0) * z1) 0)])))).2 (by
            rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)
        exact (exp_log hpos_i).symm
      rw [hprod_eq, ← exp_add] at hint_sum
      have h2max : exp (θ * (m : ℝ) * ε ^ 2 + ∑ i : Fin m, lθ (h0 i)) + exp (-κ' * (m : ℝ) * ε) ≤
          2 * exp ((m : ℝ) * max (θ * ε ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, lθ (h0 i)) (-κ' * ε)) := by
        have h1 : θ * (m : ℝ) * ε ^ 2 + ∑ i : Fin m, lθ (h0 i) ≤
            (m : ℝ) * max (θ * ε ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, lθ (h0 i)) (-κ' * ε) := by
          have : θ * (m : ℝ) * ε ^ 2 + ∑ i : Fin m, lθ (h0 i) =
              (m : ℝ) * (θ * ε ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, lθ (h0 i)) := by field_simp [hm0.ne']
          rw [this]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hm0.le
        have h2 : -κ' * (m : ℝ) * ε ≤
            (m : ℝ) * max (θ * ε ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, lθ (h0 i)) (-κ' * ε) := by
          have : -κ' * (m : ℝ) * ε = (m : ℝ) * (-κ' * ε) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hm0.le
        linarith [exp_le_exp.2 h1, exp_le_exp.2 h2]
      have hlg := log_le_log hpos0 (hint_sum.trans h2max)
      rw [log_mul two_ne_zero (exp_pos _).ne', log_exp] at hlg
      have hmul := mul_le_mul_of_nonneg_left hlg (inv_nonneg.2 hm0.le)
      have heq : (m : ℝ)⁻¹ * (log 2 + (m : ℝ) * max (θ * ε ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, lθ (h0 i)) (-κ' * ε)) =
          log 2 / m + max (θ * ε ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, lθ (h0 i)) (-κ' * ε) := by
        field_simp [hm0.ne']
      have hmax : max (θ * ε ^ 2 + (m : ℝ)⁻¹ * ∑ i : Fin m, lθ (h0 i)) (-κ' * ε) ≤
          max (θ * ε ^ 2 + LamB B0 (-θ)) (-κ' * ε) + |(m : ℝ)⁻¹ * (∑ i : Fin m, lθ (h0 i)) - LamB B0 (-θ)| := by
        refine max_le ?_ ?_
        · linarith [le_max_left (θ * ε ^ 2 + LamB B0 (-θ)) (-κ' * ε),
            le_abs_self ((m : ℝ)⁻¹ * (∑ i : Fin m, lθ (h0 i)) - LamB B0 (-θ))]
        · linarith [le_max_right (θ * ε ^ 2 + LamB B0 (-θ)) (-κ' * ε),
            abs_nonneg ((m : ℝ)⁻¹ * (∑ i : Fin m, lθ (h0 i)) - LamB B0 (-θ))]
      linarith
    have hint_lhs := (log_Kn0_props hm hB0 hκ').1.const_mul (m : ℝ)⁻¹
    have hint_abs : Integrable (fun h0 : Fin m → ℝ =>
        |(m : ℝ)⁻¹ * (∑ i : Fin m, lθ (h0 i)) - LamB B0 (-θ)|) (gaussV 1) :=
      (((integrable_finsetSum _ fun i _ =>
        (MeasureTheory.measurePreserving_eval (fun _ : Fin m => N01) i).integrable_comp_of_integrable
          (hlθ_lp.integrable one_le_two)).const_mul _).sub
        (integrable_const _)).abs
    have hmono := integral_mono hint_lhs ((integrable_const _).add hint_abs) hpt2
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (integrable_const _) hint_abs, integral_const, probReal_univ, one_smul] at hmono
    unfold Kn0
    have hmin_eq : -max (θ * ε ^ 2 + LamB B0 (-θ)) (-κ' * ε) = min (-θ * ε ^ 2 - LamB B0 (-θ)) (κ' * ε) := by
      rw [max_def, min_def]; split_ifs <;> linarith
    linarith
  have hlim_rhs : Tendsto (fun j => min (-θ * ε ^ 2 - LamB B0 (-θ)) (κ' * ε) - log 2 / (n j : ℝ) -
      ∫ h0 : Fin (n j) → ℝ, |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), lθ (h0 i)) - LamB B0 (-θ)| ∂gaussV 1)
      atTop (𝓝 (min (-θ * ε ^ 2 - LamB B0 (-θ)) (κ' * ε))) := by
    have h1 : Tendsto (fun j => log 2 / (n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
    have h2 : Tendsto (fun j => ∫ h0 : Fin (n j) → ℝ,
        |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), lθ (h0 i)) - LamB B0 (-θ)| ∂gaussV 1) atTop (𝓝 0) :=
      (L1_avg_tendsto_zero hlθ_lp).comp hn_top
    simpa using (tendsto_const_nhds.sub h1).sub h2
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun j => Kn0 (n j) B0 κ') :=
    isCoboundedUnder_ge_of_le atTop fun j => Kn0_le_e1 (hn_pos j) hB0 hκ'
  rw [← hlim_rhs.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hKn0_ge) hlim_rhs.isBoundedUnder_ge hcobdd

private lemma tendsto_neg_LamB_atTop {B0 : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun θ : ℝ => -LamB B0 (-θ)) atTop (𝓝 (e1 B0)) := by
  have hv : 0 < 1 - B0 := by linarith [hB0.2]
  rw [e1]
  refine Tendsto.neg ?_
  unfold LamB
  have hpt : ∀ z0 : ℝ, Tendsto (fun θ : ℝ =>
      log (∫ z1, exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01))
      atTop (𝓝 (log (PhiN (-√(B0 / (1 - B0)) * z0)))) := fun z0 => by
    refine (Real.continuousAt_log (PhiN_pos _).ne').tendsto.comp ?_
    have hPhi_eq : PhiN (-√(B0 / (1 - B0)) * z0) =
        ∫ z1, (Set.Iic (-√(B0 / (1 - B0)) * z0)).indicator (fun _ => (1 : ℝ)) z1 ∂N01 := by
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]; rfl
    rw [hPhi_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun θ => (by fun_prop : Continuous fun z1 => exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)).aestronglyMeasurable)
      (Filter.eventually_atTop.2 ⟨0, fun θ hθ => Eventually.of_forall fun z1 => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * z0 + √(1 - B0) * z1) 0)])⟩)
      (integrable_const 1) (Eventually.of_forall fun z1 => ?_)
    by_cases hz : z1 ≤ -√(B0 / (1 - B0)) * z0
    · rw [Set.indicator_of_mem hz]
      have hle0 : √B0 * z0 + √(1 - B0) * z1 ≤ 0 := by
        have hi := mul_le_mul_of_nonneg_left hz (sqrt_nonneg (1 - B0))
        have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * z0) = -√B0 * z0 := by
          rw [sqrt_div hB0.1]; field_simp [(sqrt_pos.2 hv).ne']
        linarith
      simp only [max_eq_right hle0, zero_pow two_ne_zero, mul_zero, exp_zero]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem hz]
      push Not at hz
      have hpos : 0 < √B0 * z0 + √(1 - B0) * z1 := by
        have hi := mul_lt_mul_of_pos_left hz (sqrt_pos.2 hv)
        have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * z0) = -√B0 * z0 := by
          rw [sqrt_div hB0.1]; field_simp [(sqrt_pos.2 hv).ne']
        linarith
      have hsq_pos : 0 < (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 := by
        rw [max_eq_left hpos.le]; exact sq_pos_of_pos hpos
      have hneg : Tendsto (fun θ : ℝ => -θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) atTop atBot := by
        have h1 : Tendsto (fun θ : ℝ => θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) atTop atTop :=
          Filter.Tendsto.atTop_mul_const hsq_pos tendsto_id
        exact (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun θ => by simp only [Function.comp_def]; ring
      exact Real.tendsto_exp_atBot.comp hneg
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z0 => |log (PhiN (-√(B0 / (1 - B0)) * z0))|)
    ?_ ?_ (integrable_log_PhiN_mul _).abs (Eventually.of_forall hpt)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with θ hθ
    have hcont : Continuous (fun z0 => ∫ z1, exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) := by
      refine continuous_iff_continuousAt.2 fun x => continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
        (Eventually.of_forall fun y => (by fun_prop : Continuous fun z1 => exp (-θ * (max (√B0 * y + √(1 - B0) * z1) 0) ^ 2)).aestronglyMeasurable)
        (Eventually.of_forall fun y => Eventually.of_forall fun z1 => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * y + √(1 - B0) * z1) 0)]))
        (integrable_const 1) (Eventually.of_forall fun z1 => by fun_prop)
    have hpos : ∀ z0, (∫ z1, exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) ≠ 0 := fun z0 =>
      ((integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
        (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z1 => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * z0 + √(1 - B0) * z1) 0)])))).2 (by
        rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)).ne'
    exact (hcont.log hpos).aestronglyMeasurable
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with θ hθ
    refine Eventually.of_forall fun z0 => ?_
    have hint : Integrable (fun z1 => exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01 :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z1 => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * z0 + √(1 - B0) * z1) 0)]))
    have hhi : log (∫ z1, exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) ≤ 0 :=
      log_nonpos (integral_nonneg fun _ => (exp_pos _).le) ((integral_mono hint (integrable_const 1) fun z1 =>
        exp_le_one_iff.2 (by nlinarith [sq_nonneg (max (√B0 * z0 + √(1 - B0) * z1) 0)])).trans_eq (by simp))
    have hlo : log (PhiN (-√(B0 / (1 - B0)) * z0)) ≤
        log (∫ z1, exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) := by
      have hge : PhiN (-√(B0 / (1 - B0)) * z0) ≤
          ∫ z1, exp (-θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01 := by
        have h1 : PhiN (-√(B0 / (1 - B0)) * z0) =
            ∫ z1, (Set.Iic (-√(B0 / (1 - B0)) * z0)).indicator (fun _ => (1 : ℝ)) z1 ∂N01 := by
          rw [MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]; rfl
        rw [h1]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) hint fun z1 => ?_
        by_cases hz : z1 ≤ -√(B0 / (1 - B0)) * z0
        · rw [Set.indicator_of_mem hz]
          have hle0 : √B0 * z0 + √(1 - B0) * z1 ≤ 0 := by
            have hi := mul_le_mul_of_nonneg_left hz (sqrt_nonneg (1 - B0))
            have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * z0) = -√B0 * z0 := by
              rw [sqrt_div hB0.1]; field_simp [(sqrt_pos.2 hv).ne']
            linarith
          rw [max_eq_right hle0, zero_pow two_ne_zero, mul_zero, exp_zero]
        · rw [Set.indicator_of_notMem hz]; exact (exp_pos _).le
      exact log_le_log (PhiN_pos _) hge
    rw [Real.norm_eq_abs, abs_of_nonpos hhi, abs_of_nonpos (log_nonpos (PhiN_pos _).le (PhiN_le_one _))]
    linarith

private lemma tendsto_n_atTop_perc {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) :
    Tendsto n atTop atTop := by
  have hpR : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hmul : Tendsto (fun j => ((n j : ℝ) / p j) * p j) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop hα hs.ratio hpR
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := hmul.congr' (Eventually.of_forall fun j =>
    div_mul_cancel₀ _ (Nat.cast_pos.2 (hs.pos j).2).ne')
  exact tendsto_natCast_atTop_iff.1 hnR

/-- **`lem:frozenred`** (the frozen limit of the perceptron functional). Fix `B₀ ∈ [0,1)`, `a, t ≥ 0`, and put
`A₀ = a/κ²`, `A₁ = (a + t)/κ²`. Then `(κ/n_j)𝒫^sh_1 ≤ G_{n_j/p_j}(B₀,a,t)` for every `j` and `κ` (and
`limsup_j (κ/n_j)𝒫^sh_1 ≤ G(B₀,a,t)`), `liminf_j (κ/n_j)𝒫^sh_1 ≥ G − e₁(B₀)` for every `κ`, and both `liminf_j`
and `limsup_j` tend to `G` as `κ → ∞`. -/
theorem lem_frozenred {α B0 a t : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p)
    (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    let P := fun κ j => κ / n j * PshPerc (n j) (p j) (a / κ ^ 2) ((a + t) / κ ^ 2) B0 κ
    (∀ κ > 0, ∀ j, P κ j ≤ Gfz ((n j : ℝ) / p j) B0 a t) ∧
    (∀ κ > 0, limsup (P κ) atTop ≤ Gfz α B0 a t) ∧
    (∀ κ > 0, Gfz α B0 a t - e1 B0 ≤ liminf (P κ) atTop) ∧
    Tendsto (fun κ => liminf (P κ) atTop) atTop (𝓝 (Gfz α B0 a t)) ∧
    Tendsto (fun κ => limsup (P κ) atTop) atTop (𝓝 (Gfz α B0 a t)) := by
  intro P
  have hn_top : Tendsto n atTop atTop := tendsto_n_atTop_perc hα hs
  have hnR_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn_top
  have hG_lim : Tendsto (fun j => Gfz ((n j : ℝ) / p j) B0 a t) atTop (𝓝 (Gfz α B0 a t)) :=
    tendsto_Gfz_ratio hα hs ha ht
  have hP_eq : ∀ κ > 0, ∀ j, P κ j = Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 + Kn (n j) B0 κ := fun κ hκ j => by
    have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ ha ht hκ
    simp only [P, Gfz] at hsp ⊢; linarith
  have hpart1 : ∀ κ > 0, ∀ j, P κ j ≤ Gfz ((n j : ℝ) / p j) B0 a t := fun κ hκ j => by
    rw [hP_eq κ hκ j]
    have hle := (Kn_le_Kn0 (hs.pos j).1 hB0 hκ).trans (Kn0_le_e1 (hs.pos j).1 hB0 hκ)
    linarith
  have hP_bdd_le : ∀ κ > 0, IsBoundedUnder (· ≤ ·) atTop (P κ) := fun κ hκ => by
    obtain ⟨M, hM⟩ := hG_lim.isBoundedUnder_le
    refine ⟨M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj => (hpart1 κ hκ j).trans hj)⟩
  have hP_bdd_ge : ∀ κ > 0, IsBoundedUnder (· ≥ ·) atTop (P κ) := fun κ hκ => by
    have hlo_lim : Tendsto (fun j => Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 -
        (κ / √(n j : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) - κ ^ 2 / (2 * (n j : ℝ)))
        atTop (𝓝 (Gfz α B0 a t - e1 B0)) := by
      have h1 : Tendsto (fun j => κ / √(n j : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnR_top |>.congr fun j =>
          (sqrt_eq_rpow _).symm)
      have h2 : Tendsto (fun j => κ ^ 2 / (2 * (n j : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop two_pos hnR_top)
      simpa using ((hG_lim.sub tendsto_const_nhds).sub (h1.mul tendsto_const_nhds)).sub h2
    obtain ⟨M, hM⟩ := hlo_lim.isBoundedUnder_ge
    refine ⟨M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj => ?_)⟩
    have hge := Kn_ge_neg_O (hs.pos j).1 ⟨hB0.1, hB0.2.le⟩ hκ
    rw [hP_eq κ hκ j]; linarith
  have hpart2 : ∀ κ > 0, limsup (P κ) atTop ≤ Gfz α B0 a t := fun κ hκ => by
    rw [← hG_lim.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall (hpart1 κ hκ)) (hP_bdd_ge κ hκ).isCoboundedUnder_le hG_lim.isBoundedUnder_le
  have hpart3 : ∀ κ > 0, Gfz α B0 a t - e1 B0 ≤ liminf (P κ) atTop := fun κ hκ => by
    have hlo_lim : Tendsto (fun j => Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 -
        (κ / √(n j : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) - κ ^ 2 / (2 * (n j : ℝ)))
        atTop (𝓝 (Gfz α B0 a t - e1 B0)) := by
      have h1 : Tendsto (fun j => κ / √(n j : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnR_top |>.congr fun j =>
          (sqrt_eq_rpow _).symm)
      have h2 : Tendsto (fun j => κ ^ 2 / (2 * (n j : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop two_pos hnR_top)
      simpa using ((hG_lim.sub tendsto_const_nhds).sub (h1.mul tendsto_const_nhds)).sub h2
    rw [← hlo_lim.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun j => ?_) hlo_lim.isBoundedUnder_ge (hP_bdd_le κ hκ).isCoboundedUnder_ge
    have hge := Kn_ge_neg_O (hs.pos j).1 ⟨hB0.1, hB0.2.le⟩ hκ
    rw [hP_eq κ hκ j]; linarith
  have hliminf_le_limsup : ∀ κ > 0, liminf (P κ) atTop ≤ limsup (P κ) atTop := fun κ hκ =>
    liminf_le_limsup (hP_bdd_le κ hκ) (hP_bdd_ge κ hκ)
  have hliminf_tend : Tendsto (fun κ => liminf (P κ) atTop) atTop (𝓝 (Gfz α B0 a t)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hθ_ev := (tendsto_neg_LamB_atTop hB0).eventually (Ioi_mem_nhds (show e1 B0 - δ / 4 < e1 B0 by linarith))
    obtain ⟨θ, hθ_gt, hθ_pos⟩ := (hθ_ev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
    set ε := √(δ / (4 * θ))
    have hε : 0 < ε := sqrt_pos.2 (by positivity)
    have hθε : θ * ε ^ 2 = δ / 4 := by rw [sq_sqrt (by positivity)]; field_simp [hθ_pos.ne']
    have hη_lim : Tendsto (fun η : ℝ => (1 / (1 + η)) * (e1 B0 - δ / 2)) (𝓝[>] 0) (𝓝 (e1 B0 - δ / 2)) := by
      have h1 : Tendsto (fun η : ℝ => (1 : ℝ) / (1 + η)) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ) / (1 + 0))) :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa using (h1.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
    obtain ⟨η, hη_gt, hη_pos⟩ := ((hη_lim.eventually (Ioi_mem_nhds (show e1 B0 - 3 * δ / 4 < e1 B0 - δ / 2 by linarith))).and
      self_mem_nhdsWithin).exists
    refine ⟨max 1 ((|e1 B0| + δ) / ε), fun κ hκ => ?_⟩
    have hκ0 : 0 < κ := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hκ)
    have hκ_eps : e1 B0 - δ / 2 ≤ (1 + η) * κ * ε := by
      have h1 : (|e1 B0| + δ) / ε ≤ κ := le_trans (le_max_right _ _) hκ
      have h2 : |e1 B0| + δ ≤ κ * ε := (div_le_iff₀ hε).1 h1
      have h3 : κ * ε ≤ (1 + η) * κ * ε := by nlinarith [mul_pos hκ0 hε]
      linarith [le_abs_self (e1 B0)]
    have hKn0_min := liminf_Kn0_ge_min (fun j => (hs.pos j).1) hn_top hB0 (by positivity : 0 < (1 + η) * κ) hε hθ_pos
    have hKn0_ge : e1 B0 - δ / 2 ≤ liminf (fun j => Kn0 (n j) B0 ((1 + η) * κ)) atTop :=
      (le_min (by linarith) hκ_eps).trans hKn0_min
    have herr0 : Tendsto (fun j => (κ / √(n j : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) +
        (1 + η) * κ ^ 2 / (2 * η * (n j : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j => κ / √(n j : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnR_top |>.congr fun j =>
          (sqrt_eq_rpow _).symm)
      have h2 : Tendsto (fun j => (1 + η) * κ ^ 2 / (2 * η * (n j : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity) hnR_top)
      simpa using (h1.mul tendsto_const_nhds).add h2
    have hlim_P_ge : Gfz α B0 a t - e1 B0 + (1 / (1 + η)) * (e1 B0 - δ / 2) ≤ liminf (P κ) atTop := by
      refine le_of_forall_pos_le_add fun δ' hδ' => ?_
      have hev1 : ∀ᶠ j in atTop, e1 B0 - δ / 2 - δ' / 3 < Kn0 (n j) B0 ((1 + η) * κ) := by
        have hKn0_bdd : IsBoundedUnder (· ≥ ·) atTop (fun j => Kn0 (n j) B0 ((1 + η) * κ)) := by
          refine ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
          unfold Kn0
          have hhi := (log_Kn0_props (hs.pos j).1 hB0 (by positivity : 0 < (1 + η) * κ)).2.2
          have hint_le : ∫ h0 : Fin (n j) → ℝ, log (∫ h1 : Fin (n j) → ℝ,
              exp (-((1 + η) * κ) * √(n j : ℝ) * √(∑ i : Fin (n j), (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))
                ∂gaussV 1) ∂gaussV 1 ≤ 0 := integral_nonpos hhi
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 (Nat.cast_nonneg _))) hint_le
        exact eventually_lt_of_lt_liminf (by linarith) hKn0_bdd
      have hev2 : ∀ᶠ j in atTop, Gfz α B0 a t - δ' / 3 < Gfz ((n j : ℝ) / p j) B0 a t :=
        hG_lim.eventually (Ioi_mem_nhds (by linarith))
      have hev3 : ∀ᶠ j in atTop, (κ / √(n j : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) +
          (1 + η) * κ ^ 2 / (2 * η * (n j : ℝ)) < δ' / 3 :=
        herr0.eventually (Iio_mem_nhds (by positivity))
      have hevP : ∀ᶠ j in atTop, Gfz α B0 a t - e1 B0 + (1 / (1 + η)) * (e1 B0 - δ / 2) - δ' ≤ P κ j := by
        filter_upwards [hev1, hev2, hev3] with j hj1 hj2 hj3
        have hge := Kn_ge_Kn0 (hs.pos j).1 hB0 hκ0 hη_pos
        rw [hP_eq κ hκ0 j]
        have h1η_le1 : 1 / (1 + η) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hmul1 : (1 / (1 + η)) * (e1 B0 - δ / 2 - δ' / 3) ≤ (1 / (1 + η)) * Kn0 (n j) B0 ((1 + η) * κ) :=
          mul_le_mul_of_nonneg_left hj1.le (by positivity)
        have : (1 / (1 + η)) * (δ' / 3) ≤ δ' / 3 := by nlinarith
        linarith
      have := le_liminf_of_le (hP_bdd_le κ hκ0).isCoboundedUnder_ge hevP
      linarith
    have hup := (hliminf_le_limsup κ hκ0).trans (hpart2 κ hκ0)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hlimsup_tend : Tendsto (fun κ => limsup (P κ) atTop) atTop (𝓝 (Gfz α B0 a t)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hliminf_tend tendsto_const_nhds
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun κ hκ => hliminf_le_limsup κ hκ)
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun κ hκ => hpart2 κ hκ)
  exact ⟨hpart1, hpart2, hpart3, hliminf_tend, hlimsup_tend⟩

/-- `𝒮^±(α) = sup_{κ>0, B₀∈[0,1]} inf_{0≤A₀≤A₁} limsup_n / liminf_n (1/n)𝒫^sh_1` (`up = true`: `limsup`). -/
def Spm (up : Bool) (n p : ℕ → ℕ) : ℝ :=
  sSup {u | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Icc (0 : ℝ) 1 ∧
    u = sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
      v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop}}

private lemma liminf_const_mul_pos {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hb_le : IsBoundedUnder (· ≤ ·) atTop f) (hb_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    liminf (fun j => c * f j) atTop = c * liminf f atTop := by
  have hb_le' : IsBoundedUnder (· ≤ ·) atTop (fun j => c * f j) := by
    obtain ⟨M, hM⟩ := hb_le
    exact ⟨c * M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj =>
      mul_le_mul_of_nonneg_left hj hc.le)⟩
  have hb_ge' : IsBoundedUnder (· ≥ ·) atTop (fun j => c * f j) := by
    obtain ⟨M, hM⟩ := hb_ge
    exact ⟨c * M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj =>
      mul_le_mul_of_nonneg_left hj hc.le)⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : liminf (fun j => c * f j) atTop / c - ε ≤ liminf f atTop := by
      refine le_liminf_of_le hb_le.isCoboundedUnder_ge ?_
      have hev := eventually_lt_of_lt_liminf (show liminf (fun j => c * f j) atTop - c * ε <
          liminf (fun j => c * f j) atTop by linarith [mul_pos hc hε]) hb_ge'
      filter_upwards [hev] with j hj
      have h2 := div_le_div_of_nonneg_right hj.le hc.le
      rw [sub_div, mul_div_cancel_left₀ _ hc.ne', mul_div_cancel_left₀ _ hc.ne'] at h2
      exact h2
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : c * liminf f atTop - ε ≤ liminf (fun j => c * f j) atTop := by
      refine le_liminf_of_le hb_le'.isCoboundedUnder_ge ?_
      have hev := eventually_lt_of_lt_liminf (show liminf f atTop - ε / c < liminf f atTop by
        linarith [div_pos hε hc]) hb_ge
      filter_upwards [hev] with j hj
      have h2 := mul_le_mul_of_nonneg_left hj.le hc.le
      rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h2
      exact h2
    linarith

private lemma limsup_const_mul_pos {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hb_le : IsBoundedUnder (· ≤ ·) atTop f) (hb_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    limsup (fun j => c * f j) atTop = c * limsup f atTop := by
  have hb_le' : IsBoundedUnder (· ≤ ·) atTop (fun j => c * f j) := by
    obtain ⟨M, hM⟩ := hb_le
    exact ⟨c * M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj =>
      mul_le_mul_of_nonneg_left hj hc.le)⟩
  have hb_ge' : IsBoundedUnder (· ≥ ·) atTop (fun j => c * f j) := by
    obtain ⟨M, hM⟩ := hb_ge
    exact ⟨c * M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj =>
      mul_le_mul_of_nonneg_left hj hc.le)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine limsup_le_of_le hb_ge'.isCoboundedUnder_le ?_
    have hev := eventually_lt_of_limsup_lt (show limsup f atTop < limsup f atTop + ε / c by
      linarith [div_pos hε hc]) hb_le
    filter_upwards [hev] with j hj
    have h2 := mul_le_mul_of_nonneg_left hj.le hc.le
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at h2
    exact h2
  · rw [← le_div_iff₀' hc]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine limsup_le_of_le hb_ge.isCoboundedUnder_le ?_
    have hev := eventually_lt_of_limsup_lt (show limsup (fun j => c * f j) atTop <
        limsup (fun j => c * f j) atTop + c * ε by linarith [mul_pos hc hε]) hb_le'
    filter_upwards [hev] with j hj
    have h2 := div_le_div_of_nonneg_right hj.le hc.le
    rw [add_div, mul_div_cancel_left₀ _ hc.ne', mul_div_cancel_left₀ _ hc.ne'] at h2
    exact h2

private lemma liminf_add_tendsto {g f : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (hb_le : IsBoundedUnder (· ≤ ·) atTop f) (hb_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    liminf (fun j => g j + f j) atTop = L + liminf f atTop := by
  have hsum_le : IsBoundedUnder (· ≤ ·) atTop (fun j => g j + f j) := by
    obtain ⟨M1, hM1⟩ := hg.isBoundedUnder_le
    obtain ⟨M2, hM2⟩ := hb_le
    exact ⟨M1 + M2, Filter.eventually_map.2 (((Filter.eventually_map.1 hM1).and
      (Filter.eventually_map.1 hM2)).mono fun j ⟨h1, h2⟩ => add_le_add h1 h2)⟩
  have hsum_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => g j + f j) := by
    obtain ⟨M1, hM1⟩ := hg.isBoundedUnder_ge
    obtain ⟨M2, hM2⟩ := hb_ge
    exact ⟨M1 + M2, Filter.eventually_map.2 (((Filter.eventually_map.1 hM1).and
      (Filter.eventually_map.1 hM2)).mono fun j ⟨h1, h2⟩ => add_le_add h1 h2)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : liminf (fun j => g j + f j) atTop - L - ε ≤ liminf f atTop := by
      refine le_liminf_of_le hb_le.isCoboundedUnder_ge ?_
      have hev1 := eventually_lt_of_lt_liminf (show liminf (fun j => g j + f j) atTop - ε / 2 <
          liminf (fun j => g j + f j) atTop by linarith) hsum_ge
      have hev2 := hg.eventually (Iio_mem_nhds (show L < L + ε / 2 by linarith))
      filter_upwards [hev1, hev2] with j hj1 hj2
      linarith
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : L + liminf f atTop - ε ≤ liminf (fun j => g j + f j) atTop := by
      refine le_liminf_of_le hsum_le.isCoboundedUnder_ge ?_
      have hev1 := eventually_lt_of_lt_liminf (show liminf f atTop - ε / 2 < liminf f atTop by linarith) hb_ge
      have hev2 := hg.eventually (Ioi_mem_nhds (show L - ε / 2 < L by linarith))
      filter_upwards [hev1, hev2] with j hj1 hj2
      linarith
    linarith

private lemma limsup_add_tendsto {g f : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (hb_le : IsBoundedUnder (· ≤ ·) atTop f) (hb_ge : IsBoundedUnder (· ≥ ·) atTop f) :
    limsup (fun j => g j + f j) atTop = L + limsup f atTop := by
  have hsum_le : IsBoundedUnder (· ≤ ·) atTop (fun j => g j + f j) := by
    obtain ⟨M1, hM1⟩ := hg.isBoundedUnder_le
    obtain ⟨M2, hM2⟩ := hb_le
    exact ⟨M1 + M2, Filter.eventually_map.2 (((Filter.eventually_map.1 hM1).and
      (Filter.eventually_map.1 hM2)).mono fun j ⟨h1, h2⟩ => add_le_add h1 h2)⟩
  have hsum_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => g j + f j) := by
    obtain ⟨M1, hM1⟩ := hg.isBoundedUnder_ge
    obtain ⟨M2, hM2⟩ := hb_ge
    exact ⟨M1 + M2, Filter.eventually_map.2 (((Filter.eventually_map.1 hM1).and
      (Filter.eventually_map.1 hM2)).mono fun j ⟨h1, h2⟩ => add_le_add h1 h2)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine limsup_le_of_le hsum_ge.isCoboundedUnder_le ?_
    have hev1 := eventually_lt_of_limsup_lt (show limsup f atTop < limsup f atTop + ε / 2 by linarith) hb_le
    have hev2 := hg.eventually (Iio_mem_nhds (show L < L + ε / 2 by linarith))
    filter_upwards [hev1, hev2] with j hj1 hj2
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : limsup f atTop ≤ limsup (fun j => g j + f j) atTop - L + ε := by
      refine limsup_le_of_le hb_ge.isCoboundedUnder_le ?_
      have hev1 := eventually_lt_of_limsup_lt (show limsup (fun j => g j + f j) atTop <
          limsup (fun j => g j + f j) atTop + ε / 2 by linarith) hsum_le
      have hev2 := hg.eventually (Ioi_mem_nhds (show L - ε / 2 < L by linarith))
      filter_upwards [hev1, hev2] with j hj1 hj2
      linarith
    linarith

private lemma Kn_le_const_mul {n : ℕ} (hn : 0 < n) {B0 κ : ℝ} (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) :
    Kn n B0 κ ≤ (5 / 2) * κ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpsi_bd : ∀ h0 h1 : Fin n → ℝ,
      PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i) ≤
      ((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * ∑ i : Fin n, (h1 i) ^ 2) / 2 := fun h0 h1 => by
    have hpsi1 := PsiPerc_le hn (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)
    simp only [Matrix.of_apply] at hpsi1
    set S := ∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ham : √(n : ℝ) * √S ≤ ((n : ℝ) + S) / 2 := by
      have hsq : 0 ≤ (√(n : ℝ) - √S) ^ 2 := sq_nonneg _
      have h2 : (√(n : ℝ) - √S) ^ 2 = (n : ℝ) - 2 * (√(n : ℝ) * √S) + S := by
        rw [sub_sq, sq_sqrt hn0.le, sq_sqrt hS_nn]; ring
      linarith
    have hS_le : S ≤ 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * ∑ i : Fin n, (h1 i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hmax : (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2 ≤ (√B0 * h0 i + √(1 - B0) * h1 i) ^ 2 := by
        rcases le_total (√B0 * h0 i + √(1 - B0) * h1 i) 0 with h | h
        · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [max_eq_left h]
      have hcs : (√B0 * h0 i + √(1 - B0) * h1 i) ^ 2 ≤ 2 * (√B0 * h0 i) ^ 2 + 2 * (√(1 - B0) * h1 i) ^ 2 := by
        nlinarith [sq_nonneg (√B0 * h0 i - √(1 - B0) * h1 i)]
      have hB_le : (√B0 * h0 i) ^ 2 ≤ (h0 i) ^ 2 := by
        rw [mul_pow, sq_sqrt hB0.1]; nlinarith [hB0.2, sq_nonneg (h0 i)]
      have h1B_le : (√(1 - B0) * h1 i) ^ 2 ≤ (h1 i) ^ 2 := by
        rw [mul_pow, sq_sqrt (by linarith [hB0.2] : 0 ≤ 1 - B0)]; nlinarith [hB0.1, sq_nonneg (h1 i)]
      linarith
    linarith
  have hsq_i : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => (x i) ^ 2) (gaussV 1) := fun i =>
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n => N01) i).integrable_comp_of_integrable integrable_N01_sq
  have hint_sq : Integrable (fun x : Fin n → ℝ => ∑ i : Fin n, (x i) ^ 2) (gaussV 1) :=
    integrable_finsetSum _ fun i _ => hsq_i i
  have hval_sq : ∫ x : Fin n → ℝ, ∑ i : Fin n, (x i) ^ 2 ∂gaussV 1 = n := by
    rw [integral_finsetSum _ fun i _ => hsq_i i]
    have hterm : ∀ i : Fin n, ∫ x : Fin n → ℝ, (x i) ^ 2 ∂gaussV 1 = 1 := fun i => by
      rw [integral_eval_pi i (fun z => z ^ 2) (continuous_pow 2).aestronglyMeasurable]
      have hv := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
      rw [ProbabilityTheory.variance_eq_integral (measurable_id.aemeasurable)] at hv
      have hid : ∫ z : ℝ, id z ∂N01 = 0 := ProbabilityTheory.integral_id_gaussianReal
      rw [hid] at hv
      simpa using hv
    simp [hterm]
  have hpsi_abs_bd : ∀ h0 h1 : Fin n → ℝ,
      |PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)| ≤
      ((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * ∑ i : Fin n, (h1 i) ^ 2) / 2 := fun h0 h1 => by
    rw [abs_le]
    refine ⟨?_, hpsi_bd h0 h1⟩
    have hge := PsiPerc_ge hn (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)
    simp only [Matrix.of_apply] at hge
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => |√B0 * h0 i + √(1 - B0) * h1 i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at hcs
    have hsum_nn : 0 ≤ ∑ i : Fin n, |√B0 * h0 i + √(1 - B0) * h1 i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsum_le : (√(n : ℝ))⁻¹ * ∑ i : Fin n, |√B0 * h0 i + √(1 - B0) * h1 i| ≤
        √(∑ i : Fin n, (√B0 * h0 i + √(1 - B0) * h1 i) ^ 2) := by
      rw [inv_mul_le_iff₀ (sqrt_pos.2 hn0), ← sqrt_mul hn0.le, ← sqrt_sq hsum_nn]
      exact sqrt_le_sqrt hcs
    set T := ∑ i : Fin n, (√B0 * h0 i + √(1 - B0) * h1 i) ^ 2
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsqrt_le : √T ≤ ((n : ℝ) + T) / 2 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
      have hsq : 0 ≤ (1 - √T) ^ 2 := sq_nonneg _
      have h2 : (1 - √T) ^ 2 = 1 - 2 * √T + T := by rw [sub_sq, sq_sqrt hT_nn]; ring
      linarith
    have hT_le : T ≤ 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * ∑ i : Fin n, (h1 i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcs2 : (√B0 * h0 i + √(1 - B0) * h1 i) ^ 2 ≤ 2 * (√B0 * h0 i) ^ 2 + 2 * (√(1 - B0) * h1 i) ^ 2 := by
        nlinarith [sq_nonneg (√B0 * h0 i - √(1 - B0) * h1 i)]
      have hB_le : (√B0 * h0 i) ^ 2 ≤ (h0 i) ^ 2 := by
        rw [mul_pow, sq_sqrt hB0.1]; nlinarith [hB0.2, sq_nonneg (h0 i)]
      have h1B_le : (√(1 - B0) * h1 i) ^ 2 ≤ (h1 i) ^ 2 := by
        rw [mul_pow, sq_sqrt (by linarith [hB0.2] : 0 ≤ 1 - B0)]; nlinarith [hB0.1, sq_nonneg (h1 i)]
      linarith
    have hpos_nn : 0 ≤ √(n : ℝ) * √(∑ i : Fin n, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) := by positivity
    linarith
  have hjensen : ∀ h0 : Fin n → ℝ,
      -κ * (((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * (n : ℝ)) / 2) ≤
      log (∫ h1 : Fin n → ℝ, exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1) := by
    intro h0
    set f : (Fin n → ℝ) → ℝ := fun h1 => κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)
    have hf_cont : Continuous f :=
      continuous_const.mul (continuous_PsiPerc_vec hn |>.comp (continuous_pi fun i =>
        continuous_const.add (continuous_const.mul (continuous_apply i))))
    have hdom_h1 : Integrable (fun h1 : Fin n → ℝ =>
        κ * (((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * ∑ i : Fin n, (h1 i) ^ 2) / 2)) (gaussV 1) :=
      (((integrable_const ((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2)).add (hint_sq.const_mul 2)).div_const 2).const_mul κ
    have hf_int : Integrable f (gaussV 1) := by
      refine hdom_h1.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun h1 => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
      exact mul_le_mul_of_nonneg_left (hpsi_abs_bd h0 h1) hκ.le
    set μ := ∫ h1 : Fin n → ℝ, f h1 ∂gaussV 1
    have hμ_le : μ ≤ κ * (((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * (n : ℝ)) / 2) := by
      calc μ ≤ ∫ h1 : Fin n → ℝ, κ * (((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * ∑ i : Fin n, (h1 i) ^ 2) / 2) ∂gaussV 1 :=
            integral_mono hf_int hdom_h1 fun h1 => mul_le_mul_of_nonneg_left (hpsi_bd h0 h1) hκ.le
        _ = κ * (((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * (n : ℝ)) / 2) := by
            rw [integral_const_mul, integral_div,
              integral_add (integrable_const ((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2)) (hint_sq.const_mul 2),
              integral_const, probReal_univ, one_smul, integral_const_mul, hval_sq]
    have hexp_props := exp_PsiPerc_props hn hB0 hκ h0
    have hpt : ∀ h1 : Fin n → ℝ, 1 + (μ - f h1) ≤ exp μ * exp (-f h1) := fun h1 => by
      have ha1 := Real.add_one_le_exp (μ - f h1)
      rw [sub_eq_add_neg, exp_add] at ha1; linarith
    have hsub_int : Integrable (fun h1 : Fin n → ℝ => μ - f h1) (gaussV 1) := (integrable_const μ).sub hf_int
    have hint_lhs : Integrable (fun h1 : Fin n → ℝ => 1 + (μ - f h1)) (gaussV 1) :=
      (integrable_const 1).add hsub_int
    have hint_rhs : Integrable (fun h1 : Fin n → ℝ => exp μ * exp (-f h1)) (gaussV 1) :=
      (hexp_props.1.const_mul (exp μ)).congr (Eventually.of_forall fun h1 => by simp only [f, neg_mul])
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add (integrable_const 1) hsub_int,
      integral_sub (integrable_const μ) hf_int, integral_const, integral_const, probReal_univ, one_smul, one_smul,
      sub_self, add_zero, integral_const_mul] at hmono
    have hge : exp (-μ) ≤ ∫ h1 : Fin n → ℝ, exp (-f h1) ∂gaussV 1 := by
      rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos μ)]
      linarith
    have hlog := log_le_log (exp_pos (-μ)) hge
    rw [log_exp] at hlog
    have hneg_eq : (fun h1 : Fin n → ℝ => exp (-f h1)) =
        fun h1 => exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) := by
      ext h1; simp only [f, neg_mul]
    rw [hneg_eq] at hlog
    linarith
  have hdom_h0 : Integrable (fun h0 : Fin n → ℝ =>
      -κ * (((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * (n : ℝ)) / 2)) (gaussV 1) :=
    ((((integrable_const (n : ℝ)).add (hint_sq.const_mul 2)).add (integrable_const (2 * (n : ℝ)))).div_const 2).const_mul (-κ)
  have hmono_h0 := integral_mono hdom_h0 (integrable_log_PsiPerc hn hB0 hκ) hjensen
  have hdom_val : ∫ h0 : Fin n → ℝ, -κ * (((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * (n : ℝ)) / 2) ∂gaussV 1 =
      -κ * (((n : ℝ) + 2 * (n : ℝ) + 2 * (n : ℝ)) / 2) := by
    rw [integral_const_mul, integral_div]
    have h1 : ∫ h0 : Fin n → ℝ, ((n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2 + 2 * (n : ℝ)) ∂gaussV 1 =
        (n : ℝ) + 2 * (n : ℝ) + 2 * (n : ℝ) := by
      have hadd1 : Integrable (fun h0 : Fin n → ℝ => (n : ℝ) + 2 * ∑ i : Fin n, (h0 i) ^ 2) (gaussV 1) :=
        (integrable_const (n : ℝ)).add (hint_sq.const_mul 2)
      rw [integral_add hadd1 (integrable_const (2 * (n : ℝ))),
        integral_add (integrable_const (n : ℝ)) (hint_sq.const_mul 2),
        integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_const_mul, hval_sq]
    rw [h1]
  rw [hdom_val] at hmono_h0
  unfold Kn
  have h1 : -(1 / (n : ℝ)) * ∫ h0 : Fin n → ℝ,
      log (∫ h1 : Fin n → ℝ, exp (-κ * PsiPerc n (Matrix.of fun i _ => √B0 * h0 i + √(1 - B0) * h1 i)) ∂gaussV 1) ∂gaussV 1 ≤
      -(1 / (n : ℝ)) * (-κ * (((n : ℝ) + 2 * (n : ℝ) + 2 * (n : ℝ)) / 2)) :=
    mul_le_mul_of_nonpos_left hmono_h0 (neg_nonpos.2 (by positivity))
  have h2 : -(1 / (n : ℝ)) * (-κ * (((n : ℝ) + 2 * (n : ℝ) + 2 * (n : ℝ)) / 2)) = (5 / 2) * κ := by
    field_simp [hn0.ne']; ring
  rw [one_div] at h1 h2
  linarith

private lemma Gfz_ge_neg_salpha {α B0 a t : ℝ} (hα : 0 < α) (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1)
    (ha : 0 ≤ a) (ht : 0 ≤ t) : -salpha α B0 / α ≤ Gfz α B0 a t := by
  have hfk := prop_frozenkm hα
  have hstep : Gfz α B0 a (t + 1) ≤ Gfz α B0 a t :=
    ((hfk.1 B0 hB0 a ha).1 (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (by linarith : 0 ≤ t + 1)) (by linarith : t < t + 1)).le
  have hbdd : BddBelow {v : ℝ | ∃ a' t' : ℝ, 0 ≤ a' ∧ 0 < t' ∧ v = Gfz α B0 a' t'} := by
    set C := ∫ z, |z| ∂N01
    have h1B0 : 0 < 1 - B0 := by linarith [hB0.2]
    refine ⟨e1 B0 - α⁻¹ * (log 2 + C ^ 2 / (2 * (1 - B0))), ?_⟩
    rintro _ ⟨a', t', ha', ht', rfl⟩
    have hge_inf : Ginf α B0 a' ≤ Gfz α B0 a' t' :=
      le_of_tendsto (hfk.1 B0 hB0 a' ha').2 (by
        filter_upwards [Filter.eventually_gt_atTop t'] with s hs
        exact ((hfk.1 B0 hB0 a' ha').1 ht'.le (lt_trans ht' hs).le hs).le)
    have hle_int : ∫ z, log (2 * cosh (√(α * a') * z)) ∂N01 ≤ log 2 + √(α * a') * C := by
      have hpt : ∀ z : ℝ, log (2 * cosh (√(α * a') * z)) ≤ log 2 + √(α * a') * |z| := fun z => by
        calc log (2 * cosh (√(α * a') * z)) ≤ log (2 * exp (√(α * a') * |z|)) := by
              gcongr
              rw [Real.cosh_eq]
              have h1 : exp (√(α * a') * z) ≤ exp (√(α * a') * |z|) :=
                exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) (sqrt_nonneg _))
              have h2 : exp (-(√(α * a') * z)) ≤ exp (√(α * a') * |z|) :=
                exp_le_exp.2 (by rw [show -(√(α * a') * z) = √(α * a') * (-z) by ring]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sqrt_nonneg _))
              linarith
          _ = log 2 + √(α * a') * |z| := by rw [log_mul two_ne_zero (exp_pos _).ne', log_exp]
      have hm := integral_mono (integrable_log_two_cosh (√(α * a')))
        ((integrable_const (log 2)).add (integrable_N01_abs.const_mul (√(α * a')))) hpt
      dsimp only [Pi.add_apply] at hm
      rw [integral_add (integrable_const (log 2)) (integrable_N01_abs.const_mul (√(α * a'))),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hm
      exact hm
    have hquad : √(α * a') * C - (α * a') * (1 - B0) / 2 ≤ C ^ 2 / (2 * (1 - B0)) := by
      have hsq : √(α * a') ^ 2 = α * a' := sq_sqrt (mul_nonneg hα.le ha')
      have hnn : 0 ≤ (√(α * a') * (1 - B0) - C) ^ 2 / (2 * (1 - B0)) := by positivity
      have heq : C ^ 2 / (2 * (1 - B0)) - (√(α * a') * C - (α * a') * (1 - B0) / 2) =
          (√(α * a') * (1 - B0) - C) ^ 2 / (2 * (1 - B0)) := by
        field_simp [h1B0.ne']; linear_combination -(1 - B0) ^ 2 * hsq
      linarith
    have hGinf : Ginf α B0 a' = e1 B0 - α⁻¹ * ((∫ z, log (2 * cosh (√(α * a') * z)) ∂N01) - (α * a') * (1 - B0) / 2) := rfl
    have hinv_nn : 0 ≤ α⁻¹ := inv_nonneg.2 hα.le
    have hsub : (∫ z, log (2 * cosh (√(α * a') * z)) ∂N01) - (α * a') * (1 - B0) / 2 ≤ log 2 + C ^ 2 / (2 * (1 - B0)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hinv_nn
    linarith
  have hmem : Gfz α B0 a (t + 1) ∈ {v : ℝ | ∃ a' t' : ℝ, 0 ≤ a' ∧ 0 < t' ∧ v = Gfz α B0 a' t'} :=
    ⟨a, t + 1, ha, by linarith, rfl⟩
  have hle := csInf_le hbdd hmem
  rw [hfk.2.1 B0 hB0] at hle
  linarith

private lemma sInf_PshPerc_B1_eq_zero {α κ : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p)
    (hκ : 0 < κ) (up : Bool) :
    sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
      v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 1 κ / n j) atTop} = 0 := by
  refine Real.sInf_of_not_bddBelow ?_
  intro ⟨M, hM⟩
  have hC_pos : 0 < ∫ z, |z| ∂N01 := by
    have hsupp : 0 < N01 (Function.support (fun z : ℝ => |z|)) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun z : ℝ => |z|) := fun z hz => by
        simp only [Function.mem_support, ne_eq, abs_eq_zero]
        exact (Set.mem_Ioi.1 hz).ne'
      have hpos : 0 < N01 (Set.Ioi 0) := by
        have h2 : N01 (Set.Ioi 0) = 1 - N01 (Set.Iic 0) := by
          rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
        have h3 : N01 (Set.Iic 0) = ENNReal.ofReal (1 / 2) := by
          rw [← PhiN_zero, PhiN, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [h2, h3]
        norm_num
      exact lt_of_lt_of_le hpos (measure_mono hsub)
    exact (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z => abs_nonneg z) integrable_N01_abs).2 hsupp
  set C := ∫ z, |z| ∂N01
  set a := (κ * √α * (max (-M) 0 + 4) / C) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hsqa : √a = κ * √α * (max (-M) 0 + 4) / C := sqrt_sq (by positivity)
  have hle_j : ∀ j, PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j ≤
      -κ⁻¹ * (√a / √((n j : ℝ) / p j)) * C + 5 / 2 := fun j => by
    have hr : 0 < (n j : ℝ) / p j := div_pos (Nat.cast_pos.2 (hs.pos j).1) (Nat.cast_pos.2 (hs.pos j).2)
    have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) ha le_rfl hκ
    rw [add_zero] at hsp
    have hG0 := Gfz_zero (B0 := 1) (a := a) hr
    rw [Gfz] at hG0
    have hint_eq : ∫ z0, √((n j : ℝ) / p j) * |√a * z0| ∂N01 = √((n j : ℝ) / p j) * √a * C := by
      have heq : (fun z0 => √((n j : ℝ) / p j) * |√a * z0|) = fun z0 => (√((n j : ℝ) / p j) * √a) * |z0| := by
        ext z0; rw [abs_mul, abs_of_nonneg (sqrt_nonneg a)]; ring
      rw [heq, integral_const_mul]
    have hGval : Gfz ((n j : ℝ) / p j) 1 a 0 = e1 1 - (√a / √((n j : ℝ) / p j)) * C := by
      have hsq : (n j : ℝ) / p j = √((n j : ℝ) / p j) ^ 2 := (sq_sqrt hr.le).symm
      rw [Gfz_zero hr, hint_eq]
      nth_rw 1 [hsq]
      field_simp [(sqrt_pos.2 hr).ne']
      ring
    have hKn_le := Kn_le_const_mul (hs.pos j).1 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) hκ
    have hP_eq : PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j =
        κ⁻¹ * (Gfz ((n j : ℝ) / p j) 1 a 0 - e1 1 + Kn (n j) 1 κ) := by
      have h1 : κ / (n j : ℝ) * PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ =
          Gfz ((n j : ℝ) / p j) 1 a 0 - e1 1 + Kn (n j) 1 κ := by
        simp only [Gfz] at hsp ⊢; linarith
      have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
      calc PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j
          = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ) := by field_simp [hκ.ne', hn0]
        _ = κ⁻¹ * (Gfz ((n j : ℝ) / p j) 1 a 0 - e1 1 + Kn (n j) 1 κ) := by rw [h1]
    rw [hP_eq, hGval]
    have h1 : e1 1 - √a / √((n j : ℝ) / p j) * C - e1 1 + Kn (n j) 1 κ ≤
        -(√a / √((n j : ℝ) / p j)) * C + (5 / 2) * κ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hκ.le)
    have h3 : κ⁻¹ * (-(√a / √((n j : ℝ) / p j)) * C + 5 / 2 * κ) =
        -κ⁻¹ * (√a / √((n j : ℝ) / p j)) * C + 5 / 2 := by field_simp [hκ.ne']
    linarith
  have hge_j : IsBoundedUnder (· ≥ ·) atTop (fun j => PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j) := by
    have hlo_lim : Tendsto (fun j => κ⁻¹ * (-(√a / √((n j : ℝ) / p j)) * C -
        (κ / √(n j : ℝ)) * (√1 * C + 1) - κ ^ 2 / (2 * (n j : ℝ)))) atTop
        (𝓝 (κ⁻¹ * (-(√a / √α) * C))) := by
      have hn_top := tendsto_n_atTop_perc hα hs
      have hnR_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn_top
      have hsr : Tendsto (fun j => √((n j : ℝ) / p j)) atTop (𝓝 (√α)) :=
        (continuous_sqrt.continuousAt.tendsto).comp hs.ratio
      have h1 : Tendsto (fun j => κ / √(n j : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnR_top |>.congr fun j =>
          (sqrt_eq_rpow _).symm)
      have h2 : Tendsto (fun j => κ ^ 2 / (2 * (n j : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop two_pos hnR_top)
      have h0 : Tendsto (fun j => -(√a / √((n j : ℝ) / p j)) * C) atTop (𝓝 (-(√a / √α) * C)) :=
        ((tendsto_const_nhds.div hsr (sqrt_pos.2 hα).ne').neg).mul tendsto_const_nhds
      simpa using ((h0.sub (h1.mul tendsto_const_nhds)).sub h2).const_mul κ⁻¹
    obtain ⟨L, hL⟩ := hlo_lim.isBoundedUnder_ge
    refine ⟨L, Filter.eventually_map.2 ((Filter.eventually_map.1 hL).mono fun j hj => le_trans hj ?_)⟩
    have hr : 0 < (n j : ℝ) / p j := div_pos (Nat.cast_pos.2 (hs.pos j).1) (Nat.cast_pos.2 (hs.pos j).2)
    have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) ha le_rfl hκ
    rw [add_zero] at hsp
    have hint_eq : ∫ z0, √((n j : ℝ) / p j) * |√a * z0| ∂N01 = √((n j : ℝ) / p j) * √a * C := by
      have heq : (fun z0 => √((n j : ℝ) / p j) * |√a * z0|) = fun z0 => (√((n j : ℝ) / p j) * √a) * |z0| := by
        ext z0; rw [abs_mul, abs_of_nonneg (sqrt_nonneg a)]; ring
      rw [heq, integral_const_mul]
    have hGval : Gfz ((n j : ℝ) / p j) 1 a 0 = e1 1 - (√a / √((n j : ℝ) / p j)) * C := by
      have hsq : (n j : ℝ) / p j = √((n j : ℝ) / p j) ^ 2 := (sq_sqrt hr.le).symm
      rw [Gfz_zero hr, hint_eq]
      nth_rw 1 [hsq]
      field_simp [(sqrt_pos.2 hr).ne']
      ring
    have hKn_ge := Kn_ge_neg_O (hs.pos j).1 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) hκ
    have hP_eq : PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j =
        κ⁻¹ * (Gfz ((n j : ℝ) / p j) 1 a 0 - e1 1 + Kn (n j) 1 κ) := by
      have h1 : κ / (n j : ℝ) * PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ =
          Gfz ((n j : ℝ) / p j) 1 a 0 - e1 1 + Kn (n j) 1 κ := by
        simp only [Gfz] at hsp ⊢; linarith
      have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
      calc PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j
          = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ) := by field_simp [hκ.ne', hn0]
        _ = κ⁻¹ * (Gfz ((n j : ℝ) / p j) 1 a 0 - e1 1 + Kn (n j) 1 κ) := by rw [h1]
    rw [hP_eq, hGval]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)
  have hrhs_lim : Tendsto (fun j => -κ⁻¹ * (√a / √((n j : ℝ) / p j)) * C + 5 / 2) atTop
      (𝓝 (-κ⁻¹ * (√a / √α) * C + 5 / 2)) := by
    have hsr : Tendsto (fun j => √((n j : ℝ) / p j)) atTop (𝓝 (√α)) :=
      (continuous_sqrt.continuousAt.tendsto).comp hs.ratio
    exact (((tendsto_const_nhds.div hsr (sqrt_pos.2 hα).ne').const_mul (-κ⁻¹)).mul tendsto_const_nhds).add tendsto_const_nhds
  have hlimsup_le : limsup (fun j => PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j) atTop ≤
      -κ⁻¹ * (√a / √α) * C + 5 / 2 := by
    rw [← hrhs_lim.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall hle_j) hge_j.isCoboundedUnder_le hrhs_lim.isBoundedUnder_le
  have hle_M : M ≤ (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j) atTop :=
    hM ⟨a / κ ^ 2, a / κ ^ 2, div_nonneg ha (sq_nonneg κ), le_rfl, rfl⟩
  have hup_le : (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j) atTop ≤
      -κ⁻¹ * (√a / √α) * C + 5 / 2 := by
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j => PshPerc (n j) (p j) (a / κ ^ 2) (a / κ ^ 2) 1 κ / n j) := by
        obtain ⟨U, hU⟩ := hrhs_lim.isBoundedUnder_le
        exact ⟨U, Filter.eventually_map.2 ((Filter.eventually_map.1 hU).mono fun j hj => (hle_j j).trans hj)⟩
      exact (liminf_le_limsup hbdd_le hge_j).trans hlimsup_le
    · simp only [↓reduceIte]; exact hlimsup_le
  have hval : -κ⁻¹ * (√a / √α) * C + 5 / 2 = -(max (-M) 0 + 4) + 5 / 2 := by
    rw [hsqa]; field_simp [hκ.ne', (sqrt_pos.2 hα).ne', hC_pos.ne']
  linarith [le_max_left (-M) 0]

/-- **`cor:frozencap`** (the one-level formula finds the replica-symmetric capacity). If `inf_q s_α(q) ≥ 0` then
`𝒮⁻(α) = 𝒮⁺(α) = 0`; if `inf_q s_α(q) < 0` then `𝒮⁺(α) ≥ 𝒮⁻(α) > 0`. -/
theorem cor_frozencap {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) :
    (0 ≤ sinf α → Spm false n p = 0 ∧ Spm true n p = 0) ∧
    (sinf α < 0 → 0 < Spm false n p ∧ Spm false n p ≤ Spm true n p) := by
  -- Helper: for any κ > 0, B0 ∈ [0, 1), A0 ≥ 0, A0 ≤ A1, rewrite PshPerc / n in terms of P κ j
  have hinner_props : ∀ (κ B0 : ℝ) (hκ : 0 < κ) (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1),
      let S := fun up : Bool => {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
        v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop}
      BddBelow (S false) ∧ BddBelow (S true) ∧ (S false).Nonempty ∧ (S true).Nonempty ∧
      sInf (S false) ≤ sInf (S true) ∧
      sInf (S true) ≤ κ⁻¹ * (-salpha α B0 / α) ∧
      sInf (S true) ≤ 5 / 2 := by
    intro κ B0 hκ hB0 S
    have hbounds : ∀ A0 A1 : ℝ, 0 ≤ A0 → A0 ≤ A1 →
        let f := fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j
        κ⁻¹ * (Gfz α B0 (κ ^ 2 * A0) (κ ^ 2 * (A1 - A0)) - e1 B0) ≤ liminf f atTop ∧
        liminf f atTop ≤ limsup f atTop ∧
        limsup f atTop ≤ κ⁻¹ * Gfz α B0 (κ ^ 2 * A0) (κ ^ 2 * (A1 - A0)) := by
      intro A0 A1 hA0 hA01 f
      set a := κ ^ 2 * A0
      set t := κ ^ 2 * (A1 - A0)
      have ha : 0 ≤ a := mul_nonneg (sq_nonneg κ) hA0
      have ht : 0 ≤ t := mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01)
      have hA0_eq : a / κ ^ 2 = A0 := mul_div_cancel_left₀ _ (sq_pos_of_pos hκ).ne'
      have hA1_eq : (a + t) / κ ^ 2 = A1 := by
        have : a + t = κ ^ 2 * A1 := by ring
        rw [this, mul_div_cancel_left₀ _ (sq_pos_of_pos hκ).ne']
      have hfr := lem_frozenred hα hs hB0 ha ht
      set P := fun j => κ / n j * PshPerc (n j) (p j) (a / κ ^ 2) ((a + t) / κ ^ 2) B0 κ
      have hf_eq : f = fun j => κ⁻¹ * P j := by
        ext j
        have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
        simp only [f, P, hA0_eq, hA1_eq]
        field_simp [hκ.ne', hn0]
      have hP_bdd_le : IsBoundedUnder (· ≤ ·) atTop P := by
        obtain ⟨M, hM⟩ := (tendsto_Gfz_ratio hα hs ha ht).isBoundedUnder_le
        exact ⟨M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj => (hfr.1 κ hκ j).trans hj)⟩
      have hP_bdd_ge : IsBoundedUnder (· ≥ ·) atTop P := by
        have hlo : Tendsto (fun j => Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 -
            (κ / √(n j : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) - κ ^ 2 / (2 * (n j : ℝ)))
            atTop (𝓝 (Gfz α B0 a t - e1 B0)) := by
          have hnR_top : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_n_atTop_perc hα hs)
          have h1 : Tendsto (fun j => κ / √(n j : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnR_top |>.congr fun j =>
              (sqrt_eq_rpow _).symm)
          have h2 : Tendsto (fun j => κ ^ 2 / (2 * (n j : ℝ))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop two_pos hnR_top)
          simpa using (((tendsto_Gfz_ratio hα hs ha ht).sub tendsto_const_nhds).sub (h1.mul tendsto_const_nhds)).sub h2
        obtain ⟨M, hM⟩ := hlo.isBoundedUnder_ge
        refine ⟨M, Filter.eventually_map.2 ((Filter.eventually_map.1 hM).mono fun j hj => le_trans hj ?_)⟩
        have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ ha ht hκ
        have hge := Kn_ge_neg_O (hs.pos j).1 ⟨hB0.1, hB0.2.le⟩ hκ
        simp only [P, Gfz] at hsp ⊢; linarith
      rw [hf_eq, liminf_const_mul_pos (inv_pos.2 hκ) hP_bdd_le hP_bdd_ge,
        limsup_const_mul_pos (inv_pos.2 hκ) hP_bdd_le hP_bdd_ge]
      refine ⟨mul_le_mul_of_nonneg_left (hfr.2.2.1 κ hκ) (inv_nonneg.2 hκ.le),
        mul_le_mul_of_nonneg_left (liminf_le_limsup hP_bdd_le hP_bdd_ge) (inv_nonneg.2 hκ.le),
        mul_le_mul_of_nonneg_left (hfr.2.1 κ hκ) (inv_nonneg.2 hκ.le)⟩
    have hbdd_f : BddBelow (S false) := by
      refine ⟨κ⁻¹ * (-salpha α B0 / α - e1 B0), ?_⟩
      rintro _ ⟨A0, A1, hA0, hA01, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := (hbounds A0 A1 hA0 hA01).1
      have h2 := Gfz_ge_neg_salpha hα hB0 (mul_nonneg (sq_nonneg κ) hA0) (mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01))
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)) h1
    have hbdd_t : BddBelow (S true) := by
      refine ⟨κ⁻¹ * (-salpha α B0 / α - e1 B0), ?_⟩
      rintro _ ⟨A0, A1, hA0, hA01, rfl⟩
      simp only [↓reduceIte]
      have h1 := (hbounds A0 A1 hA0 hA01).1.trans (hbounds A0 A1 hA0 hA01).2.1
      have h2 := Gfz_ge_neg_salpha hα hB0 (mul_nonneg (sq_nonneg κ) hA0) (mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01))
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)) h1
    have hne_f : (S false).Nonempty := ⟨_, 0, 0, le_rfl, le_rfl, rfl⟩
    have hne_t : (S true).Nonempty := ⟨_, 0, 0, le_rfl, le_rfl, rfl⟩
    have hle_ft : sInf (S false) ≤ sInf (S true) := by
      refine le_csInf hne_t ?_
      rintro _ ⟨A0, A1, hA0, hA01, rfl⟩
      simp only [↓reduceIte]
      exact le_trans (csInf_le hbdd_f ⟨A0, A1, hA0, hA01, rfl⟩) (hbounds A0 A1 hA0 hA01).2.1
    have hle_sal : sInf (S true) ≤ κ⁻¹ * (-salpha α B0 / α) := by
      rw [← (prop_frozenkm hα).2.1 B0 hB0]
      rw [← div_le_iff₀' (inv_pos.2 hκ), div_eq_mul_inv, inv_inv, mul_comm]
      refine le_csInf ⟨Gfz α B0 0 1, 0, 1, le_rfl, one_pos, rfl⟩ ?_
      rintro _ ⟨a, t, ha, ht, rfl⟩
      have hA0 : 0 ≤ a / κ ^ 2 := div_nonneg ha (sq_nonneg κ)
      have hA01 : a / κ ^ 2 ≤ (a + t) / κ ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg κ)
      have hmem : limsup (fun j => PshPerc (n j) (p j) (a / κ ^ 2) ((a + t) / κ ^ 2) B0 κ / n j) atTop ∈ S true :=
        ⟨a / κ ^ 2, (a + t) / κ ^ 2, hA0, hA01, rfl⟩
      have h1 := csInf_le hbdd_t hmem
      have h2 := (hbounds (a / κ ^ 2) ((a + t) / κ ^ 2) hA0 hA01).2.2
      have heq1 : κ ^ 2 * (a / κ ^ 2) = a := mul_div_cancel₀ _ (sq_pos_of_pos hκ).ne'
      have heq2 : κ ^ 2 * ((a + t) / κ ^ 2 - a / κ ^ 2) = t := by
        rw [← sub_div, add_sub_cancel_left, mul_div_cancel₀ _ (sq_pos_of_pos hκ).ne']
      rw [heq1, heq2] at h2
      have h3 := h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 hκ.le
      rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at h4
      linarith
    have hle_52 : sInf (S true) ≤ 5 / 2 := by
      have hmem : limsup (fun j => PshPerc (n j) (p j) 0 0 B0 κ / n j) atTop ∈ S true := ⟨0, 0, le_rfl, le_rfl, rfl⟩
      refine (csInf_le hbdd_t hmem).trans ?_
      have hpt : ∀ j, PshPerc (n j) (p j) 0 0 B0 κ / n j ≤ 5 / 2 := fun j => by
        have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ le_rfl le_rfl hκ
        have hG0 : Gfz ((n j : ℝ) / p j) B0 0 0 = e1 B0 := by
          rw [Gfz_zero (div_pos (Nat.cast_pos.2 (hs.pos j).1) (Nat.cast_pos.2 (hs.pos j).2))]
          simp
        rw [zero_div, add_zero, zero_div] at hsp
        have h1 : κ / (n j : ℝ) * PshPerc (n j) (p j) 0 0 B0 κ = Kn (n j) B0 κ := by
          simp only [Gfz] at hsp hG0; linarith
        have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
        have h2 : PshPerc (n j) (p j) 0 0 B0 κ / n j = κ⁻¹ * Kn (n j) B0 κ := by
          calc PshPerc (n j) (p j) 0 0 B0 κ / n j
              = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) 0 0 B0 κ) := by field_simp [hκ.ne', hn0]
            _ = κ⁻¹ * Kn (n j) B0 κ := by rw [h1]
        rw [h2]
        have hKn := Kn_le_const_mul (hs.pos j).1 ⟨hB0.1, hB0.2.le⟩ hκ
        have h3 := mul_le_mul_of_nonneg_left hKn (inv_nonneg.2 hκ.le)
        have h4 : κ⁻¹ * (5 / 2 * κ) = 5 / 2 := by field_simp [hκ.ne']
        linarith
      have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => PshPerc (n j) (p j) 0 0 B0 κ / n j) := by
        have hge_0 := (hbounds 0 0 le_rfl le_rfl).1
        -- bounded below since Kn ≥ -O(1/√n)
        refine ⟨-κ⁻¹ * (κ * (√B0 * (∫ z, |z| ∂N01) + 1) + κ ^ 2 / 2), Filter.eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
        have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ le_rfl le_rfl hκ
        have hG0 : Gfz ((n j : ℝ) / p j) B0 0 0 = e1 B0 := by
          rw [Gfz_zero (div_pos (Nat.cast_pos.2 (hs.pos j).1) (Nat.cast_pos.2 (hs.pos j).2))]; simp
        rw [zero_div, add_zero, zero_div] at hsp
        have h1 : κ / (n j : ℝ) * PshPerc (n j) (p j) 0 0 B0 κ = Kn (n j) B0 κ := by
          simp only [Gfz] at hsp hG0; linarith
        have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
        have h2 : PshPerc (n j) (p j) 0 0 B0 κ / n j = κ⁻¹ * Kn (n j) B0 κ := by
          calc PshPerc (n j) (p j) 0 0 B0 κ / n j
              = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) 0 0 B0 κ) := by field_simp [hκ.ne', hn0]
            _ = κ⁻¹ * Kn (n j) B0 κ := by rw [h1]
        rw [h2]
        have hKn_ge := Kn_ge_neg_O (hs.pos j).1 ⟨hB0.1, hB0.2.le⟩ hκ
        have hn1 : (1 : ℝ) ≤ n j := Nat.one_le_cast.2 (hs.pos j).1
        have hsn1 : (1 : ℝ) ≤ √(n j : ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt hn1
        have hdiv1 : κ / √(n j : ℝ) ≤ κ := div_le_self hκ.le hsn1
        have hdiv2 : κ ^ 2 / (2 * (n j : ℝ)) ≤ κ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg κ) two_pos (by linarith)
        have hC_nn : 0 ≤ √B0 * (∫ z, |z| ∂N01) + 1 := by
          have : 0 ≤ ∫ z, |z| ∂N01 := integral_nonneg fun _ => abs_nonneg _
          positivity
        have hKn_lo : -(κ * (√B0 * (∫ z, |z| ∂N01) + 1) + κ ^ 2 / 2) ≤ Kn (n j) B0 κ := by
          have := mul_le_mul_of_nonneg_right hdiv1 hC_nn; linarith
        have := mul_le_mul_of_nonneg_left hKn_lo (inv_nonneg.2 hκ.le)
        linarith
      exact limsup_le_of_le hbdd_ge.isCoboundedUnder_le (Eventually.of_forall hpt)
    exact ⟨hbdd_f, hbdd_t, hne_f, hne_t, hle_ft, hle_sal, hle_52⟩
  -- Outer set is always BddAbove by 5/2 and contains 0 (at κ = 1, B0 = 1)
  have houter_bdd : ∀ up : Bool, BddAbove {u | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Icc (0 : ℝ) 1 ∧
      u = sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
        v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop}} := by
    intro up
    refine ⟨5 / 2, ?_⟩
    rintro _ ⟨κ, B0, hκ, hB0, rfl⟩
    rcases eq_or_lt_of_le hB0.2 with rfl | hB0_lt
    · rw [sInf_PshPerc_B1_eq_zero hα hs hκ up]; norm_num
    · have hp := hinner_props κ B0 hκ ⟨hB0.1, hB0_lt⟩
      cases up
      · exact hp.2.2.2.2.1.trans hp.2.2.2.2.2.2
      · exact hp.2.2.2.2.2.2
  have hzero_mem : ∀ up : Bool, (0 : ℝ) ∈ {u | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Icc (0 : ℝ) 1 ∧
      u = sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
        v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop}} := fun up =>
    ⟨1, 1, one_pos, ⟨zero_le_one, le_rfl⟩, (sInf_PshPerc_B1_eq_zero hα hs one_pos up).symm⟩
  constructor
  · -- Part 1: 0 ≤ sinf α → Spm false = 0 ∧ Spm true = 0
    intro hsinf
    have hsal_nn : ∀ B0 ∈ Set.Ico (0 : ℝ) 1, 0 ≤ salpha α B0 := fun B0 hB0 => by
      have h1 : (0 : EReal) ≤ (salpha α B0 : EReal) := hsinf.trans (by rw [sinf]; exact iInf₂_le B0 hB0)
      exact EReal.coe_nonneg.1 h1
    have hSpm_zero : ∀ up : Bool, Spm up n p = 0 := fun up => by
      refine le_antisymm ?_ (le_csSup (houter_bdd up) (hzero_mem up))
      refine csSup_le ⟨0, hzero_mem up⟩ ?_
      rintro _ ⟨κ, B0, hκ, hB0, rfl⟩
      rcases eq_or_lt_of_le hB0.2 with rfl | hB0_lt
      · rw [sInf_PshPerc_B1_eq_zero hα hs hκ up]
      · have hp := hinner_props κ B0 hκ ⟨hB0.1, hB0_lt⟩
        have hneg : κ⁻¹ * (-salpha α B0 / α) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hκ.le) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hsal_nn B0 ⟨hB0.1, hB0_lt⟩)) hα.le)
        cases up
        · exact (hp.2.2.2.2.1.trans hp.2.2.2.2.2.1).trans hneg
        · exact hp.2.2.2.2.2.1.trans hneg
    exact ⟨hSpm_zero false, hSpm_zero true⟩
  · -- Part 2: sinf α < 0 → 0 < Spm false ∧ Spm false ≤ Spm true
    intro hsinf
    have hle_ft : Spm false n p ≤ Spm true n p := by
      refine csSup_le ⟨0, hzero_mem false⟩ ?_
      rintro _ ⟨κ, B0, hκ, hB0, rfl⟩
      have hle_u : sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
            v = liminf (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} ≤
          sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
            v = limsup (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} := by
        rcases eq_or_lt_of_le hB0.2 with rfl | hB0_lt
        · have h1 := sInf_PshPerc_B1_eq_zero hα hs hκ false
          have h2 := sInf_PshPerc_B1_eq_zero hα hs hκ true
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          simp only [↓reduceIte] at h2
          rw [h1, h2]
        · exact (hinner_props κ B0 hκ ⟨hB0.1, hB0_lt⟩).2.2.2.2.1
      exact hle_u.trans (le_csSup (houter_bdd true) ⟨κ, B0, hκ, hB0, rfl⟩)
    -- Find B0 ∈ [0, 1) with salpha α B0 < 0
    have hex_B0 : ∃ B0 ∈ Set.Ico (0 : ℝ) 1, salpha α B0 < 0 := by
      by_contra h
      push Not at h
      have hge : (0 : EReal) ≤ sinf α := by
        rw [sinf]
        exact le_iInf₂ fun B0 hB0 => EReal.coe_nonneg.2 (h B0 hB0)
      exact not_le_of_gt hsinf hge
    obtain ⟨B0, hB0, hsal_neg⟩ := hex_B0
    set gstar := -salpha α B0 / α
    have hgstar_pos : 0 < gstar := div_pos (neg_pos.2 hsal_neg) hα
    -- From lem_frozenred at a = 0, t = 0: liminf_j Kn (n j) B0 κ → e1 B0 as κ → ∞
    have hfr0 := lem_frozenred hα hs hB0 le_rfl le_rfl
    have hKn_eq_P0 : ∀ κ > 0, (fun j => κ / n j * PshPerc (n j) (p j) (0 / κ ^ 2) ((0 + 0) / κ ^ 2) B0 κ) =
        fun j => Kn (n j) B0 κ := fun κ hκ => by
      ext j
      have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ le_rfl le_rfl hκ
      have hG0 : Gfz ((n j : ℝ) / p j) B0 0 0 = e1 B0 := by
        rw [Gfz_zero (div_pos (Nat.cast_pos.2 (hs.pos j).1) (Nat.cast_pos.2 (hs.pos j).2))]; simp
      simp only [Gfz] at hsp hG0; linarith
    have hG0_α : Gfz α B0 0 0 = e1 B0 := by rw [Gfz_zero hα]; simp
    have hev_κ := (hfr0.2.2.2.1.eventually (Ioi_mem_nhds (show e1 B0 - gstar / 2 < Gfz α B0 0 0 by rw [hG0_α]; linarith))).and
      (Filter.eventually_gt_atTop (0 : ℝ))
    obtain ⟨κ, hκ_gt, hκ_pos⟩ := hev_κ.exists
    dsimp only at hκ_gt
    rw [hKn_eq_P0 κ hκ_pos] at hκ_gt
    -- For this κ and B0, every element of the inner set (false) is ≥ κ⁻¹ * (gstar / 2)
    have hinner_ge : κ⁻¹ * (gstar / 2) ≤ sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
        v = liminf (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} := by
      refine le_csInf (hinner_props κ B0 hκ_pos hB0).2.2.1 ?_
      rintro _ ⟨A0, A1, hA0, hA01, rfl⟩
      set a := κ ^ 2 * A0
      set t := κ ^ 2 * (A1 - A0)
      have ha : 0 ≤ a := mul_nonneg (sq_nonneg κ) hA0
      have ht : 0 ≤ t := mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01)
      have hA0_eq : a / κ ^ 2 = A0 := mul_div_cancel_left₀ _ (sq_pos_of_pos hκ_pos).ne'
      have hA1_eq : (a + t) / κ ^ 2 = A1 := by
        have : a + t = κ ^ 2 * A1 := by ring
        rw [this, mul_div_cancel_left₀ _ (sq_pos_of_pos hκ_pos).ne']
      have hsplit_j : (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) =
          fun j => κ⁻¹ * ((Gfz ((n j : ℝ) / p j) B0 a t - e1 B0) + Kn (n j) B0 κ) := by
        ext j
        have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ ha ht hκ_pos
        rw [hA0_eq, hA1_eq] at hsp
        have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
        calc PshPerc (n j) (p j) A0 A1 B0 κ / n j
            = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) A0 A1 B0 κ) := by field_simp [hκ_pos.ne', hn0]
          _ = κ⁻¹ * ((Gfz ((n j : ℝ) / p j) B0 a t - e1 B0) + Kn (n j) B0 κ) := by
              congr 1; simp only [Gfz] at hsp ⊢; linarith
      have hKn_le : IsBoundedUnder (· ≤ ·) atTop (fun j => Kn (n j) B0 κ) :=
        ⟨e1 B0, Filter.eventually_map.2 (Eventually.of_forall fun j =>
          (Kn_le_Kn0 (hs.pos j).1 hB0 hκ_pos).trans (Kn0_le_e1 (hs.pos j).1 hB0 hκ_pos))⟩
      have hKn_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => Kn (n j) B0 κ) := by
        refine ⟨-(κ * (√B0 * (∫ z, |z| ∂N01) + 1) + κ ^ 2 / 2), Filter.eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
        have h1 := Kn_ge_neg_O (hs.pos j).1 ⟨hB0.1, hB0.2.le⟩ hκ_pos
        have hn1 : (1 : ℝ) ≤ n j := Nat.one_le_cast.2 (hs.pos j).1
        have hsn1 : (1 : ℝ) ≤ √(n j : ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt hn1
        have hdiv1 : κ / √(n j : ℝ) ≤ κ := div_le_self hκ_pos.le hsn1
        have hdiv2 : κ ^ 2 / (2 * (n j : ℝ)) ≤ κ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg κ) two_pos (by linarith)
        have hC_nn : 0 ≤ √B0 * (∫ z, |z| ∂N01) + 1 := by
          have : 0 ≤ ∫ z, |z| ∂N01 := integral_nonneg fun _ => abs_nonneg _
          positivity
        have := mul_le_mul_of_nonneg_right hdiv1 hC_nn; linarith
      have hGt : Tendsto (fun j => Gfz ((n j : ℝ) / p j) B0 a t - e1 B0) atTop (𝓝 (Gfz α B0 a t - e1 B0)) :=
        (tendsto_Gfz_ratio hα hs ha ht).sub tendsto_const_nhds
      have hsum_le : IsBoundedUnder (· ≤ ·) atTop (fun j => (Gfz ((n j : ℝ) / p j) B0 a t - e1 B0) + Kn (n j) B0 κ) := by
        obtain ⟨M1, hM1⟩ := hGt.isBoundedUnder_le
        obtain ⟨M2, hM2⟩ := hKn_le
        exact ⟨M1 + M2, Filter.eventually_map.2 (((Filter.eventually_map.1 hM1).and
          (Filter.eventually_map.1 hM2)).mono fun j ⟨h1, h2⟩ => add_le_add h1 h2)⟩
      have hsum_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => (Gfz ((n j : ℝ) / p j) B0 a t - e1 B0) + Kn (n j) B0 κ) := by
        obtain ⟨M1, hM1⟩ := hGt.isBoundedUnder_ge
        obtain ⟨M2, hM2⟩ := hKn_ge
        exact ⟨M1 + M2, Filter.eventually_map.2 (((Filter.eventually_map.1 hM1).and
          (Filter.eventually_map.1 hM2)).mono fun j ⟨h1, h2⟩ => add_le_add h1 h2)⟩
      rw [hsplit_j, liminf_const_mul_pos (inv_pos.2 hκ_pos) hsum_le hsum_ge,
        liminf_add_tendsto hGt hKn_le hKn_ge]
      have hGge : gstar ≤ Gfz α B0 a t := Gfz_ge_neg_salpha hα hB0 ha ht
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ_pos.le)
    have hmem_u : sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
          v = liminf (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} ∈
        {u | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Icc (0 : ℝ) 1 ∧
          u = sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
            v = (if false then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop}} :=
      ⟨κ, B0, hκ_pos, ⟨hB0.1, hB0.2.le⟩, rfl⟩
    have hpos : 0 < Spm false n p :=
      lt_of_lt_of_le (mul_pos (inv_pos.2 hκ_pos) (half_pos hgstar_pos))
        (hinner_ge.trans (le_csSup (houter_bdd false) hmem_u))
    exact ⟨hpos, hle_ft⟩

/-! ### Helpers for `prop:percval` -/

private noncomputable def kPerc (B0 κ : ℝ) : ℝ :=
  sInf ((fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0)

private noncomputable def percZ (B0 θ z0 : ℝ) : ℝ :=
  ∫ z1, exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01

private noncomputable def percLam (B0 θ z0 : ℝ) : ℝ :=
  log (percZ B0 θ z0)

private noncomputable def percM (B0 θ z0 : ℝ) : ℝ :=
  (∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
    exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) / percZ B0 θ z0

private noncomputable def percM2 (B0 θ z0 : ℝ) : ℝ :=
  (∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 4 *
    exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) / percZ B0 θ z0

private noncomputable def percMean (B0 θ : ℝ) : ℝ :=
  ∫ z0, percM B0 θ z0 ∂N01

/-- For `B₀ ∈ [0, 1)` and `θ < 1 / (2(1 − B₀))`, the tilted 1D Gaussian normalizer `percZ` is integrable,
positive, and satisfies explicit lower/upper bounds, and `percLam B0 θ` is in `L²(N01)`. -/
private lemma percZ_props {B0 θ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1)
    (hθ : θ < 1 / (2 * (1 - B0))) :
    let c := 1 - 2 * max θ 0 * (1 - B0)
    0 < c ∧
    (∀ z0, Integrable (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01) ∧
    (∀ z0, PhiN (-√(B0 / (1 - B0)) * z0) ≤ percZ B0 θ z0) ∧
    (∀ z0, percZ B0 θ z0 ≤ (√c)⁻¹ * exp ((max θ 0 * B0 / c) * z0 ^ 2)) ∧
    MemLp (percLam B0 θ) 2 N01 := by
  intro c
  have h1B0 : 0 < 1 - B0 := by linarith [hB0.2]
  have hc : 0 < c := by
    simp only [c]
    rcases le_total θ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h1 : θ * (2 * (1 - B0)) < 1 := (lt_div_iff₀ (by positivity)).1 hθ
      linarith
  have hpos_int : ∀ z0, Integrable (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01 ∧
      percZ B0 θ z0 ≤ (√c)⁻¹ * exp ((max θ 0 * B0 / c) * z0 ^ 2) := fun z0 => by
    have hcont : Continuous (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) :=
      continuous_exp.comp (continuous_const.mul
        (((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).pow 2))
    set θp := max θ 0
    have hθp_nn : 0 ≤ θp := le_max_right _ _
    have hθ_le : θ ≤ θp := le_max_left _ _
    set μ := 2 * θp * √B0 * √(1 - B0) * z0 / c
    set v : NNReal := Real.toNNReal c⁻¹
    have hv_coe : (v : ℝ) = c⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hc.le)
    have hv_ne : v ≠ 0 := by intro h; rw [h, NNReal.coe_zero] at hv_coe; exact (inv_pos.2 hc).ne' hv_coe.symm
    have hpt_pdf : ∀ z1 : ℝ,
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1 ≤
        (√c)⁻¹ * exp ((θp * B0 / c) * z0 ^ 2) * ProbabilityTheory.gaussianPDFReal μ v z1 := fun z1 => by
      simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hv_coe]
      have hsqrt_eq : (√(2 * π * c⁻¹))⁻¹ = √c * (√(2 * π))⁻¹ := by
        rw [sqrt_mul (by positivity), sqrt_inv, mul_inv, inv_inv, mul_comm]
      rw [hsqrt_eq]
      have hsq_le : θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 ≤ θp * (√B0 * z0 + √(1 - B0) * z1) ^ 2 := by
        have h1 : θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 ≤ θp * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 :=
          mul_le_mul_of_nonneg_right hθ_le (sq_nonneg _)
        have h2 : (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 ≤ (√B0 * z0 + √(1 - B0) * z1) ^ 2 := by
          rcases le_total (√B0 * z0 + √(1 - B0) * z1) 0 with h | h
          · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
          · rw [max_eq_left h]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hθp_nn)
      have hcomp_sq : θp * (√B0 * z0 + √(1 - B0) * z1) ^ 2 + -(z1 ^ 2 / 2) =
          (θp * B0 / c) * z0 ^ 2 + -((z1 - μ) ^ 2 / (2 * c⁻¹)) := by
        have hsB : √B0 ^ 2 = B0 := sq_sqrt hB0.1
        have hs1B : √(1 - B0) ^ 2 = 1 - B0 := sq_sqrt h1B0.le
        have hL : θp * (√B0 * z0 + √(1 - B0) * z1) ^ 2 =
            θp * B0 * z0 ^ 2 + 2 * θp * √B0 * √(1 - B0) * z0 * z1 + θp * (1 - B0) * z1 ^ 2 := by
          rw [add_sq, mul_pow, mul_pow, hsB, hs1B]; ring
        have hR : (z1 - 2 * θp * √B0 * √(1 - B0) * z0 / c) ^ 2 =
            z1 ^ 2 - 4 * θp * √B0 * √(1 - B0) * z0 * z1 / c + 4 * θp ^ 2 * B0 * (1 - B0) * z0 ^ 2 / c ^ 2 := by
          rw [sub_sq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsB, hs1B]; ring
        simp only [μ]
        rw [hL, hR]
        field_simp [hc.ne']
        simp only [c]
        ring
      have hcoeff : (√c)⁻¹ * exp ((θp * B0 / c) * z0 ^ 2) * (√c * (√(2 * π))⁻¹ * exp (-(z1 - μ) ^ 2 / (2 * c⁻¹))) =
          (√(2 * π))⁻¹ * exp ((θp * B0 / c) * z0 ^ 2 + -((z1 - μ) ^ 2 / (2 * c⁻¹))) := by
        rw [neg_div, exp_add]; field_simp [(sqrt_pos.2 hc).ne']
      rw [hcoeff]
      have hlhs : exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ((√(2 * π))⁻¹ * exp (-z1 ^ 2 / 2)) =
          (√(2 * π))⁻¹ * exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 + -(z1 ^ 2 / 2)) := by
        rw [neg_div, exp_add]; ring
      rw [hlhs]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      linarith
    have hint_pdf : Integrable (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) *
        ProbabilityTheory.gaussianPDFReal 0 1 z1) volume := by
      have hdom := (ProbabilityTheory.integrable_gaussianPDFReal μ v).const_mul ((√c)⁻¹ * exp ((θp * B0 / c) * z0 ^ 2))
      refine hdom.mono' (hcont.aestronglyMeasurable.mul
        (ProbabilityTheory.measurable_gaussianPDFReal 0 1).aestronglyMeasurable)
        (Eventually.of_forall fun z1 => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1))]
      exact hpt_pdf z1
    have hint_N01 : Integrable (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01 := by
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
      rw [integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun z1 => ProbabilityTheory.gaussianPDF_lt_top)]
      refine hint_pdf.congr (Eventually.of_forall fun z1 => ?_)
      dsimp only
      rw [ProbabilityTheory.gaussianPDF_def, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)]
    have hle_Z : percZ B0 θ z0 ≤ (√c)⁻¹ * exp ((θp * B0 / c) * z0 ^ 2) := by
      rw [percZ, N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun z1 => ProbabilityTheory.gaussianPDF_lt_top)]
      have heq_int : ∫ z1, (ProbabilityTheory.gaussianPDF 0 1 z1).toReal •
          exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) =
          ∫ z1, exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1 := by
        refine integral_congr_ae (Eventually.of_forall fun z1 => ?_)
        dsimp only
        rw [smul_eq_mul, mul_comm, ProbabilityTheory.gaussianPDF_def,
          ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)]
      rw [heq_int]
      have hmono := integral_mono hint_pdf
        ((ProbabilityTheory.integrable_gaussianPDFReal μ v).const_mul ((√c)⁻¹ * exp ((θp * B0 / c) * z0 ^ 2))) hpt_pdf
      rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv_ne, mul_one] at hmono
      exact hmono
    exact ⟨hint_N01, hle_Z⟩
  have hlo : ∀ z0, PhiN (-√(B0 / (1 - B0)) * z0) ≤ percZ B0 θ z0 := fun z0 => by
    rw [percZ, PhiN]
    have hmeas : MeasurableSet (Set.Iic (-√(B0 / (1 - B0)) * z0)) := measurableSet_Iic
    have h1 : N01.real (Set.Iic (-√(B0 / (1 - B0)) * z0)) =
        ∫ z1, (Set.Iic (-√(B0 / (1 - B0)) * z0)).indicator (fun _ => (1 : ℝ)) z1 ∂N01 := by
      rw [MeasureTheory.integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
    rw [h1]
    refine integral_mono ((integrable_const 1).indicator hmeas) (hpos_int z0).1 fun z1 => ?_
    by_cases hz : z1 ≤ -√(B0 / (1 - B0)) * z0
    · rw [Set.indicator_of_mem hz]
      have hle0 : √B0 * z0 + √(1 - B0) * z1 ≤ 0 := by
        have hi := mul_le_mul_of_nonneg_left hz (sqrt_nonneg (1 - B0))
        have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * z0) = -√B0 * z0 := by
          rw [sqrt_div hB0.1]; field_simp [(sqrt_pos.2 h1B0).ne']
        linarith
      rw [max_eq_right hle0, zero_pow two_ne_zero, mul_zero, exp_zero]
    · rw [Set.indicator_of_notMem hz]; exact (exp_pos _).le
  have hmemLp : MemLp (percLam B0 θ) 2 N01 := by
    have hlp_phi := memLp_log_PhiN_mul (-√(B0 / (1 - B0)))
    have hlp_sq : MemLp (fun z0 : ℝ => z0 ^ 2) 2 N01 := by
      rw [MeasureTheory.memLp_two_iff_integrable_sq (continuous_pow 2).aestronglyMeasurable]
      have h4 := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h4.congr (Eventually.of_forall fun z0 => ?_)
      simp only [id_eq, Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, show |z0| ^ 4 = (|z0| ^ 2) ^ 2 by ring, sq_abs]
    have hdom : MemLp (fun z0 : ℝ => |log (PhiN (-√(B0 / (1 - B0)) * z0))| +
        (|log (√c)⁻¹| + (max θ 0 * B0 / c) * z0 ^ 2)) 2 N01 :=
      hlp_phi.abs.add ((memLp_const _).add (hlp_sq.const_mul _))
    have haesm : AEStronglyMeasurable (percLam B0 θ) N01 := by
      have hm : Measurable (percZ B0 θ) := by
        unfold percZ
        exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
          (continuous_exp.comp (continuous_const.mul
            (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2))).stronglyMeasurable)
      exact (Real.measurable_log.comp hm).aestronglyMeasurable
    refine hdom.mono' haesm (Eventually.of_forall fun z0 => ?_)
    have hZpos : 0 < percZ B0 θ z0 := lt_of_lt_of_le (PhiN_pos _) (hlo z0)
    have hlo_log : log (PhiN (-√(B0 / (1 - B0)) * z0)) ≤ percLam B0 θ z0 :=
      log_le_log (PhiN_pos _) (hlo z0)
    have hhi_log : percLam B0 θ z0 ≤ log (√c)⁻¹ + (max θ 0 * B0 / c) * z0 ^ 2 := by
      have h1 := log_le_log hZpos (hpos_int z0).2
      rw [log_mul (inv_pos.2 (sqrt_pos.2 hc)).ne' (exp_pos _).ne', log_exp] at h1
      exact h1
    rw [Real.norm_eq_abs, abs_le]
    have hnn1 : 0 ≤ (max θ 0 * B0 / c) * z0 ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (le_max_right _ _) hB0.1) hc.le) (sq_nonneg _)
    have hnn2 : 0 ≤ |log (√c)⁻¹| := abs_nonneg _
    have hnn3 : 0 ≤ |log (PhiN (-√(B0 / (1 - B0)) * z0))| := abs_nonneg _
    constructor
    · linarith [neg_abs_le (log (PhiN (-√(B0 / (1 - B0)) * z0)))]
    · linarith [le_abs_self (log (√c)⁻¹)]
  exact ⟨hc, fun z0 => (hpos_int z0).1, hlo, fun z0 => (hpos_int z0).2, hmemLp⟩

/-- Basic properties of `IB` and `kPerc` for `B₀ ∈ [0, 1)`. -/
private lemma IB_props {B0 : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) :
    (∀ u ≥ 0, BddAbove ((fun θ => θ * u - LamB B0 θ) '' Set.Iio (1 / (2 * (1 - B0))))) ∧
    (∀ u ≥ 0, 0 ≤ IB B0 u) ∧
    IB B0 0 = e1 B0 ∧
    (∀ κ > 0, 0 ≤ kPerc B0 κ ∧ kPerc B0 κ ≤ e1 B0) := by
  have h1B0 : 0 < 1 - B0 := by linarith [hB0.2]
  have hLam_ge_neg_e1 : ∀ θ < 1 / (2 * (1 - B0)), -e1 B0 ≤ LamB B0 θ := fun θ hθ => by
    have hp := percZ_props hB0 hθ
    have hpt : ∀ z0, log (PhiN (-√(B0 / (1 - B0)) * z0)) ≤ percLam B0 θ z0 := fun z0 =>
      log_le_log (PhiN_pos _) (hp.2.2.1 z0)
    have hmono := integral_mono (integrable_log_PhiN_mul _) (hp.2.2.2.2.integrable one_le_two) hpt
    have heq : ∫ z0, log (PhiN (-√(B0 / (1 - B0)) * z0)) ∂N01 = -e1 B0 := by
      rw [e1]; ring
    rw [heq] at hmono
    exact hmono
  have hLam_nn : ∀ θ, 0 ≤ θ → θ < 1 / (2 * (1 - B0)) → 0 ≤ LamB B0 θ := fun θ hθ0 hθ => by
    refine integral_nonneg fun z0 => ?_
    have hZ_ge1 : 1 ≤ percZ B0 θ z0 := by
      have hp := percZ_props hB0 hθ
      have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂N01 := by rw [integral_const, probReal_univ, one_smul]
      rw [h1, percZ]
      exact integral_mono (integrable_const 1) (hp.2.1 z0) fun z1 =>
        one_le_exp (mul_nonneg hθ0 (sq_nonneg _))
    exact log_nonneg hZ_ge1
  have hbdd : ∀ u ≥ 0, BddAbove ((fun θ => θ * u - LamB B0 θ) '' Set.Iio (1 / (2 * (1 - B0)))) := fun u hu => by
    refine ⟨max (e1 B0) (u / (2 * (1 - B0))), ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ' : θ < 1 / (2 * (1 - B0)) := Set.mem_Iio.1 hθ
    rcases le_total θ 0 with h | h
    · have h1 : θ * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hu
      have h2 := hLam_ge_neg_e1 θ hθ'
      exact le_trans (by linarith) (le_max_left _ _)
    · have h1 := hLam_nn θ h hθ'
      have h2 : θ * u ≤ (1 / (2 * (1 - B0))) * u := mul_le_mul_of_nonneg_right hθ'.le hu
      rw [one_div_mul_eq_div] at h2
      exact le_trans (by linarith) (le_max_right _ _)
  have hLam0 : LamB B0 0 = 0 := by
    unfold LamB; simp
  have hIB_nn : ∀ u ≥ 0, 0 ≤ IB B0 u := fun u hu => by
    have hmem : (0 : ℝ) ∈ (fun θ => θ * u - LamB B0 θ) '' Set.Iio (1 / (2 * (1 - B0))) :=
      ⟨0, Set.mem_Iio.2 (by positivity), by simp [hLam0]⟩
    exact le_csSup (hbdd u hu) hmem
  have hIB0 : IB B0 0 = e1 B0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, Set.mem_Iio.2 (by positivity), by simp [hLam0]⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      simp only [mul_zero, zero_sub]
      linarith [hLam_ge_neg_e1 θ (Set.mem_Iio.1 hθ)]
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev := ((tendsto_neg_LamB_atTop hB0).eventually (Ioi_mem_nhds (show e1 B0 - ε < e1 B0 by linarith))).and
        (Filter.eventually_gt_atTop (0 : ℝ))
      obtain ⟨t, ht_gt, ht_pos⟩ := hev.exists
      have hmem : (-t) * 0 - LamB B0 (-t) ∈ (fun θ => θ * 0 - LamB B0 θ) '' Set.Iio (1 / (2 * (1 - B0))) :=
        ⟨-t, Set.mem_Iio.2 (by linarith [show (0 : ℝ) < 1 / (2 * (1 - B0)) by positivity]), rfl⟩
      have hle : (-t) * 0 - LamB B0 (-t) ≤ IB B0 0 := le_csSup (hbdd 0 le_rfl) hmem
      simp only [mul_zero, zero_sub] at hle
      linarith
  have hk_props : ∀ κ > 0, 0 ≤ kPerc B0 κ ∧ kPerc B0 κ ≤ e1 B0 := fun κ hκ => by
    have hne : ((fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0).Nonempty := ⟨_, 0, Set.mem_Ici.2 le_rfl, rfl⟩
    have hbdd_k : BddBelow ((fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact add_nonneg (mul_nonneg hκ.le (Set.mem_Ici.1 hx)) (hIB_nn (x ^ 2) (sq_nonneg x))⟩
    refine ⟨le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact add_nonneg (mul_nonneg hκ.le (Set.mem_Ici.1 hx)) (hIB_nn (x ^ 2) (sq_nonneg x))), ?_⟩
    have hmem : κ * 0 + IB B0 (0 ^ 2) ∈ (fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0 :=
      ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩
    have hle := csInf_le hbdd_k hmem
    simp only [mul_zero, zero_pow two_ne_zero, zero_add, hIB0] at hle
    exact hle
  exact ⟨hbdd, hIB_nn, hIB0, hk_props⟩

/-- Finite-`m` lower bound on `Kn0` from a finite open cover of `[0, M]`. -/
private lemma Kn0_ge_of_cover {B0 κ M ε' : ℝ} {K : ℕ} (uf θf δf : Fin K → ℝ)
    (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) (hε' : 0 < ε')
    (hκM : e1 B0 + 1 ≤ κ * √M)
    (huf_nn : ∀ r : Fin K, 0 ≤ uf r)
    (hθf_lt : ∀ r : Fin K, θf r < 1 / (2 * (1 - B0)))
    (hθf_IB : ∀ r : Fin K, IB B0 (uf r) - ε' ≤ θf r * uf r - LamB B0 (θf r))
    (hθf_δ : ∀ r : Fin K, |θf r| * δf r ≤ ε')
    (hδf_sqrt : ∀ r : Fin K, ∀ v ∈ Set.Ioo (uf r - δf r) (uf r + δf r), 0 ≤ v → κ * √(uf r) - ε' ≤ κ * √v)
    (hcov_K : ∀ v ∈ Set.Icc (0 : ℝ) M, ∃ r : Fin K, v ∈ Set.Ioo (uf r - δf r) (uf r + δf r))
    {m : ℕ} (hm : 0 < m) :
    kPerc B0 κ - 3 * ε' - log ((K : ℝ) + 1) / (m : ℝ) -
      ∑ r : Fin K, ∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) -
        LamB B0 (θf r)| ∂gaussV 1 ≤ Kn0 m B0 κ := by
  have hIB := IB_props hB0
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hinner_le : ∀ h0 : Fin m → ℝ,
      ∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 ≤
      ((K : ℝ) + 1) * exp (-(m : ℝ) * (kPerc B0 κ - 3 * ε' -
        ∑ r : Fin K, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)|)) := by
    intro h0
    set U : (Fin m → ℝ) → ℝ := fun h1 => (m : ℝ)⁻¹ * ∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2
    have hU_nn : ∀ h1, 0 ≤ U h1 := fun h1 => mul_nonneg (inv_nonneg.2 hm0.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hU_eq : ∀ h1, κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) =
        (m : ℝ) * (κ * √(U h1)) := fun h1 => by
      simp only [U]
      rw [sqrt_mul (inv_nonneg.2 hm0.le), sqrt_inv]
      field_simp [(sqrt_pos.2 hm0).ne']
      rw [sq_sqrt hm0.le, mul_comm]
    have hpt : ∀ h1 : Fin m → ℝ,
        exp (-κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ≤
        exp (-(m : ℝ) * (κ * √M)) +
        ∑ r : Fin K, exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
          ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) := fun h1 => by
      have hlhs_eq : -κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) =
          -(m : ℝ) * (κ * √(U h1)) := by
        have := hU_eq h1; linarith
      rw [hlhs_eq]
      by_cases hM_case : M ≤ U h1
      · have hle_M : exp (-(m : ℝ) * (κ * √(U h1))) ≤ exp (-(m : ℝ) * (κ * √M)) := by
          refine exp_le_exp.2 ?_
          have hsq := sqrt_le_sqrt hM_case
          nlinarith [mul_pos hm0 hκ]
        have hsum_nn : 0 ≤ ∑ r : Fin K, exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
            ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) :=
          Finset.sum_nonneg fun r _ => mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
        linarith [le_add_of_le_of_nonneg hle_M hsum_nn]
      · push Not at hM_case
        obtain ⟨r, hr_in⟩ := hcov_K (U h1) ⟨hU_nn h1, hM_case.le⟩
        have hterm : exp (-(m : ℝ) * (κ * √(U h1))) ≤
            exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
              ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) := by
          rw [← exp_sum, ← exp_add]
          refine exp_le_exp.2 ?_
          have hsqrt_ge : κ * √(uf r) - ε' ≤ κ * √(U h1) := hδf_sqrt r (U h1) hr_in (hU_nn h1)
          have hsum_eq : ∑ i : Fin m, θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2 =
              (m : ℝ) * (θf r * U h1) := by
            rw [← Finset.mul_sum]; simp only [U]; field_simp [hm0.ne']
          rw [hsum_eq]
          have hdiff : |U h1 - uf r| ≤ δf r := by
            rw [abs_le]; constructor <;> linarith [hr_in.1, hr_in.2]
          have hθdiff : -(ε') ≤ θf r * (U h1 - uf r) := by
            have h1' : |θf r * (U h1 - uf r)| ≤ ε' := by
              rw [abs_mul]
              exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans (hθf_δ r)
            linarith [(abs_le.1 h1').1]
          have hcomb : κ * √(uf r) + θf r * uf r - 2 * ε' - θf r * U h1 ≤ κ * √(U h1) := by linarith
          nlinarith [hm0]
        have hsum_ge : exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
            ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) ≤
            ∑ r' : Fin K, exp (-(m : ℝ) * (κ * √(uf r') + θf r' * uf r' - 2 * ε')) *
              ∏ i : Fin m, exp (θf r' * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) :=
          Finset.single_le_sum
            (f := fun r' => exp (-(m : ℝ) * (κ * √(uf r') + θf r' * uf r' - 2 * ε')) *
              ∏ i : Fin m, exp (θf r' * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))
            (fun r' _ => mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun _ _ => (exp_pos _).le))
            (Finset.mem_univ r)
        exact le_add_of_nonneg_of_le (exp_pos _).le (hterm.trans hsum_ge)
    have hint_term : ∀ r : Fin K, Integrable (fun h1 : Fin m → ℝ =>
        exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
          ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) (gaussV 1) := fun r =>
      (integrable_pi_prod fun i => (percZ_props hB0 (hθf_lt r)).2.1 (h0 i)).const_mul _
    have hint_sum : Integrable (fun h1 : Fin m → ℝ =>
        ∑ r : Fin K, exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
          ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) (gaussV 1) :=
      integrable_finsetSum Finset.univ fun r _ => hint_term r
    have hint_lhs : Integrable (fun h1 : Fin m → ℝ =>
        exp (-κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))) (gaussV 1) :=
      (integrable_const 1).mono' (continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
        (continuous_finsetSum _ fun i _ => ((continuous_const.add (continuous_const.mul (continuous_apply i))).max continuous_const).pow 2)))).aestronglyMeasurable
        (Eventually.of_forall fun h1 => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (sqrt_nonneg _)) (sqrt_nonneg _)))
    have hmono := integral_mono hint_lhs ((integrable_const _).add hint_sum) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun r _ => hint_term r] at hmono
    set E_err := ∑ r : Fin K, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)|
    have hE_err_nn : 0 ≤ E_err := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have htail_le : exp (-(m : ℝ) * (κ * √M)) ≤ exp (-(m : ℝ) * (kPerc B0 κ - 3 * ε' - E_err)) := by
      refine exp_le_exp.2 ?_
      have hk_le : kPerc B0 κ ≤ e1 B0 := (hIB.2.2.2 κ hκ).2
      nlinarith
    have hterm_le : ∀ r : Fin K,
        ∫ h1 : Fin m → ℝ, exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
          ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) ∂gaussV 1 ≤
        exp (-(m : ℝ) * (kPerc B0 κ - 3 * ε' - E_err)) := fun r => by
      rw [integral_const_mul, gaussV, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun i x => exp (θf r * (max (√B0 * h0 i + √(1 - B0) * x) 0) ^ 2))]
      have hprod_eq : ∏ i : Fin m, percZ B0 (θf r) (h0 i) =
          exp (∑ i : Fin m, percLam B0 (θf r) (h0 i)) := by
        rw [exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpos := lt_of_lt_of_le (PhiN_pos _) ((percZ_props hB0 (hθf_lt r)).2.2.1 (h0 i))
        exact (exp_log hpos).symm
      change exp _ * (∏ i : Fin m, percZ B0 (θf r) (h0 i)) ≤ _
      rw [hprod_eq, ← exp_add]
      refine exp_le_exp.2 ?_
      have hk_le_u : kPerc B0 κ ≤ κ * √(uf r) + IB B0 (uf r) := by
        have hbdd_k : BddBelow ((fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0) :=
          ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact add_nonneg (mul_nonneg hκ.le (Set.mem_Ici.1 hx)) (hIB.2.1 (x ^ 2) (sq_nonneg x))⟩
        have hmem : κ * √(uf r) + IB B0 (√(uf r) ^ 2) ∈ (fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0 :=
          ⟨√(uf r), Set.mem_Ici.2 (sqrt_nonneg _), rfl⟩
        have hle := csInf_le hbdd_k hmem
        rwa [sq_sqrt (huf_nn r)] at hle
      have hIB_u := hθf_IB r
      have herr_u : |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)| ≤ E_err :=
        Finset.single_le_sum
          (f := fun r' => |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r') (h0 i)) - LamB B0 (θf r')|)
          (fun r' _ => abs_nonneg _) (Finset.mem_univ r)
      have hsum_le : (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) ≤ LamB B0 (θf r) + E_err := by
        linarith [(abs_le.1 herr_u).2]
      have hsum_le' : ∑ i : Fin m, percLam B0 (θf r) (h0 i) ≤ (m : ℝ) * (LamB B0 (θf r) + E_err) := by
        have := mul_le_mul_of_nonneg_left hsum_le hm0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at this
      nlinarith
    have hsum_le : ∑ r : Fin K, ∫ h1 : Fin m → ℝ, exp (-(m : ℝ) * (κ * √(uf r) + θf r * uf r - 2 * ε')) *
          ∏ i : Fin m, exp (θf r * (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) ∂gaussV 1 ≤
        (K : ℝ) * exp (-(m : ℝ) * (kPerc B0 κ - 3 * ε' - E_err)) := by
      calc _ ≤ ∑ _r : Fin K, exp (-(m : ℝ) * (kPerc B0 κ - 3 * ε' - E_err)) :=
            Finset.sum_le_sum fun r _ => hterm_le r
        _ = (K : ℝ) * exp (-(m : ℝ) * (kPerc B0 κ - 3 * ε' - E_err)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hlog_le : ∀ h0 : Fin m → ℝ,
      log (∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) ≤
      log ((K : ℝ) + 1) - (m : ℝ) * (kPerc B0 κ - 3 * ε' -
        ∑ r : Fin K, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)|) := fun h0 => by
    have hpos : 0 < ∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 := by
      have hint_lhs : Integrable (fun h1 : Fin m → ℝ =>
          exp (-κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))) (gaussV 1) :=
        (integrable_const 1).mono' (continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
          (continuous_finsetSum _ fun i _ => ((continuous_const.add (continuous_const.mul (continuous_apply i))).max continuous_const).pow 2)))).aestronglyMeasurable
          (Eventually.of_forall fun h1 => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (sqrt_nonneg _)) (sqrt_nonneg _)))
      exact (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le) hint_lhs).2 (by
        rw [Function.support_eq_univ fun _ => (exp_pos _).ne', measure_univ]; exact one_pos)
    have h1 := log_le_log hpos (hinner_le h0)
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h1
    linarith
  have hint_err : ∀ r : Fin K, Integrable (fun h0 : Fin m → ℝ =>
      |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)|) (gaussV 1) := fun r => by
    have hi : ∀ i : Fin m, Integrable (fun h0 : Fin m → ℝ => percLam B0 (θf r) (h0 i)) (gaussV 1) := fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin m => N01) i).integrable_comp_of_integrable
        ((percZ_props hB0 (hθf_lt r)).2.2.2.2.integrable one_le_two)
    exact (((integrable_finsetSum _ fun i _ => hi i).const_mul (m : ℝ)⁻¹).sub (integrable_const _)).abs
  have hint_rhs : Integrable (fun h0 : Fin m → ℝ =>
      log ((K : ℝ) + 1) - (m : ℝ) * (kPerc B0 κ - 3 * ε' -
        ∑ r : Fin K, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)|)) (gaussV 1) :=
    (integrable_const _).sub (((integrable_const _).sub (integrable_finsetSum Finset.univ fun r _ => hint_err r)).const_mul (m : ℝ))
  have hmono_h0 := integral_mono (log_Kn0_props hm hB0 hκ).1 hint_rhs hlog_le
  have hrhs_val : ∫ h0 : Fin m → ℝ, (log ((K : ℝ) + 1) - (m : ℝ) * (kPerc B0 κ - 3 * ε' -
        ∑ r : Fin K, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)|)) ∂gaussV 1 =
      log ((K : ℝ) + 1) - (m : ℝ) * (kPerc B0 κ - 3 * ε' -
        ∑ r : Fin K, ∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) -
          LamB B0 (θf r)| ∂gaussV 1) := by
    have hsub1 : Integrable (fun h0 : Fin m → ℝ => (kPerc B0 κ - 3 * ε') -
        ∑ r : Fin K, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)|) (gaussV 1) :=
      (integrable_const _).sub (integrable_finsetSum Finset.univ fun r _ => hint_err r)
    rw [integral_sub (integrable_const _) (hsub1.const_mul (m : ℝ)), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub (integrable_const _) (integrable_finsetSum Finset.univ fun r _ => hint_err r),
      integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun r _ => hint_err r]
  rw [hrhs_val] at hmono_h0
  unfold Kn0
  have hmul := mul_le_mul_of_nonpos_left hmono_h0 (neg_nonpos.2 (inv_nonneg.2 hm0.le))
  have halg : -(m : ℝ)⁻¹ * (log ((K : ℝ) + 1) - (m : ℝ) * (kPerc B0 κ - 3 * ε' -
        ∑ r : Fin K, ∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) -
          LamB B0 (θf r)| ∂gaussV 1)) =
      kPerc B0 κ - 3 * ε' - log ((K : ℝ) + 1) / (m : ℝ) -
        ∑ r : Fin K, ∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 (θf r) (h0 i)) -
          LamB B0 (θf r)| ∂gaussV 1 := by
    field_simp [hm0.ne']; ring
  linarith

/-- Lower bound: `kPerc B0 κ ≤ liminf_j Kn0 (n j) B0 κ` via compactness of `[0, M]` and Chernoff. -/
private lemma liminf_Kn0_ge_kPerc {n : ℕ → ℕ} (hn_pos : ∀ j, 0 < n j) (hn_top : Tendsto n atTop atTop)
    {B0 κ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) :
    kPerc B0 κ ≤ liminf (fun j => Kn0 (n j) B0 κ) atTop := by
  have hIB := IB_props hB0
  have he1_nn : 0 ≤ e1 B0 := (hIB.2.2.2 κ hκ).1.trans (hIB.2.2.2 κ hκ).2
  have hKn0_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j => Kn0 (n j) B0 κ) :=
    ⟨e1 B0, Filter.eventually_map.2 (Eventually.of_forall fun j => Kn0_le_e1 (hn_pos j) hB0 hκ)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := ε / 4
  have hε' : 0 < ε' := by positivity
  set M := ((e1 B0 + 1) / κ + 1) ^ 2
  have h1B0 : 0 < 1 - B0 := by linarith [hB0.2]
  have hκM : e1 B0 + 1 ≤ κ * √M := by
    rw [sqrt_sq (by positivity)]
    have : κ * ((e1 B0 + 1) / κ + 1) = e1 B0 + 1 + κ := by field_simp [hκ.ne']
    linarith
  have hcover_pt : ∀ u ∈ Set.Icc (0 : ℝ) M, ∃ θ δ : ℝ,
      θ < 1 / (2 * (1 - B0)) ∧ 0 < δ ∧
      IB B0 u - ε' ≤ θ * u - LamB B0 θ ∧
      |θ| * δ ≤ ε' ∧
      ∀ v ∈ Set.Ioo (u - δ) (u + δ), 0 ≤ v → κ * √u - ε' ≤ κ * √v := fun u hu => by
    have hlt : IB B0 u - ε' < IB B0 u := by linarith
    have hne : ((fun θ => θ * u - LamB B0 θ) '' Set.Iio (1 / (2 * (1 - B0)))).Nonempty :=
      ⟨_, 0, Set.mem_Iio.2 (by positivity), rfl⟩
    obtain ⟨_, ⟨θ, hθ_mem, rfl⟩, hθ_gt⟩ := exists_lt_of_lt_csSup hne hlt
    have hcont : ContinuousAt (fun v : ℝ => κ * √v) u :=
      continuousAt_const.mul (continuous_sqrt.continuousAt)
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.1 hcont ε' hε'
    set δ := min δ1 (ε' / (|θ| + 1))
    have hδ_pos : 0 < δ := lt_min hδ1_pos (by positivity)
    refine ⟨θ, δ, Set.mem_Iio.1 hθ_mem, hδ_pos, hθ_gt.le, ?_, ?_⟩
    · have h1 : δ ≤ ε' / (|θ| + 1) := min_le_right _ _
      have h2 : |θ| * δ ≤ |θ| * (ε' / (|θ| + 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h3 : |θ| * (ε' / (|θ| + 1)) ≤ ε' := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg θ]
      exact h2.trans h3
    · intro v hv _
      have hdist : dist v u < δ1 := by
        rw [Real.dist_eq, abs_lt]
        have hle : δ ≤ δ1 := min_le_left _ _
        constructor <;> linarith [hv.1, hv.2]
      have h2 := hδ1 hdist
      rw [Real.dist_eq, abs_lt] at h2
      linarith
  choose θf0 δf0 hθf0_lt hδf0_pos hθf0_IB hθf0_δ hδf0_sqrt using fun u (hu : u ∈ Set.Icc (0 : ℝ) M) => hcover_pt u hu
  have hcomp : IsCompact (Set.Icc (0 : ℝ) M) := isCompact_Icc
  have hopen : ∀ u : Set.Icc (0 : ℝ) M, IsOpen (Set.Ioo (u.1 - δf0 u.1 u.2) (u.1 + δf0 u.1 u.2)) :=
    fun _ => isOpen_Ioo
  have hsub_cov : Set.Icc (0 : ℝ) M ⊆ ⋃ u : Set.Icc (0 : ℝ) M, Set.Ioo (u.1 - δf0 u.1 u.2) (u.1 + δf0 u.1 u.2) :=
    fun u hu => Set.mem_iUnion.2 ⟨⟨u, hu⟩, by constructor <;> linarith [hδf0_pos u hu]⟩
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun u : Set.Icc (0 : ℝ) M => Set.Ioo (u.1 - δf0 u.1 u.2) (u.1 + δf0 u.1 u.2))
    hopen hsub_cov
  let K : ℕ := F.card
  let eF : Fin K ≃ {u // u ∈ F} := F.equivFin.symm
  let uf : Fin K → ℝ := fun r => (eF r).1.1
  let θf : Fin K → ℝ := fun r => θf0 (eF r).1.1 (eF r).1.2
  let δf : Fin K → ℝ := fun r => δf0 (eF r).1.1 (eF r).1.2
  have huf_nn : ∀ r : Fin K, 0 ≤ uf r := fun r => (eF r).1.2.1
  have hθf_lt : ∀ r : Fin K, θf r < 1 / (2 * (1 - B0)) := fun r => hθf0_lt _ _
  have hθf_IB : ∀ r : Fin K, IB B0 (uf r) - ε' ≤ θf r * uf r - LamB B0 (θf r) := fun r => hθf0_IB _ _
  have hθf_δ : ∀ r : Fin K, |θf r| * δf r ≤ ε' := fun r => hθf0_δ _ _
  have hδf_sqrt : ∀ r : Fin K, ∀ v ∈ Set.Ioo (uf r - δf r) (uf r + δf r), 0 ≤ v → κ * √(uf r) - ε' ≤ κ * √v :=
    fun r => hδf0_sqrt _ _
  have hcov_K : ∀ v ∈ Set.Icc (0 : ℝ) M, ∃ r : Fin K, v ∈ Set.Ioo (uf r - δf r) (uf r + δf r) := fun v hv => by
    have h1 := hF hv
    simp only [Set.mem_iUnion] at h1
    obtain ⟨u, huF, hu_in⟩ := h1
    refine ⟨eF.symm ⟨u, huF⟩, ?_⟩
    simpa [uf, δf] using hu_in
  have herr_tend : Tendsto (fun j => log ((K : ℝ) + 1) / (n j : ℝ) +
      ∑ r : Fin K, ∫ h0 : Fin (n j) → ℝ, |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), percLam B0 (θf r) (h0 i)) -
        LamB B0 (θf r)| ∂gaussV 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => log ((K : ℝ) + 1) / (n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
    have h2 : Tendsto (fun j => ∑ r : Fin K, ∫ h0 : Fin (n j) → ℝ,
        |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)| ∂gaussV 1)
        atTop (𝓝 0) := by
      have hterm : ∀ r : Fin K, Tendsto (fun j => ∫ h0 : Fin (n j) → ℝ,
          |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), percLam B0 (θf r) (h0 i)) - LamB B0 (θf r)| ∂gaussV 1)
          atTop (𝓝 0) := fun r =>
        (L1_avg_tendsto_zero (percZ_props hB0 (hθf_lt r)).2.2.2.2).comp hn_top
      simpa using tendsto_finsetSum Finset.univ fun r _ => hterm r
    simpa using h1.add h2
  have hev : ∀ᶠ j in atTop, kPerc B0 κ - ε ≤ Kn0 (n j) B0 κ := by
    filter_upwards [herr_tend.eventually (Iio_mem_nhds hε')] with j hj
    have hge := Kn0_ge_of_cover uf θf δf hB0 hκ hε' hκM huf_nn hθf_lt hθf_IB hθf_δ hδf_sqrt hcov_K (hn_pos j)
    have h4 : 4 * ε' = ε := by simp only [ε']; ring
    linarith
  have hlim := le_liminf_of_le hKn0_bdd_le.isCoboundedUnder_ge hev
  linarith

/-- Conditional even moment bound for a 1D Gaussian `N(m, σ²)` conditioned on `{w > 0}`:
both for `m ≥ 0` (where `P(W > 0) ≥ 1/2`) and for `m < 0` (by Chebyshev's association inequality). -/
private lemma gaussian_moment_cond_le {m σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : k = 2 ∨ k = 4) :
    let v : NNReal := Real.toNNReal (σ ^ 2)
    Integrable (fun w : ℝ => w ^ k * ProbabilityTheory.gaussianPDFReal m v w) volume ∧
    0 < ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m v w ∧
    ∫ w in Set.Ioi (0 : ℝ), w ^ k * ProbabilityTheory.gaussianPDFReal m v w ≤
      (4 * (2 : ℝ) ^ k * (1 + ∫ z : ℝ, z ^ k ∂N01)) * (m ^ k + σ ^ k) *
        ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m v w := by
  intro v
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv_ne : v ≠ 0 := by intro h; rw [h, NNReal.coe_zero] at hv_coe; exact (sq_pos_of_pos hσ).ne' hv_coe.symm
  have hzk_nn : ∀ x : ℝ, 0 ≤ x ^ k := fun x => by rcases hk with rfl | rfl <;> positivity
  have hpow_add : ∀ a b : ℝ, (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := fun a b => by
    rcases hk with rfl | rfl
    · nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    · have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      have h2 : (a + b) ^ 4 ≤ 4 * (a ^ 2 + b ^ 2) ^ 2 := by
        calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
          _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := sq_le_sq' (by nlinarith [sq_nonneg (a + b)]) h1
          _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
      have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      nlinarith [sq_nonneg (a ^ 2), sq_nonneg (b ^ 2)]
  have hint_zk_N01 : Integrable (fun z : ℝ => z ^ k) N01 := by
    rcases hk with rfl | rfl
    · exact integrable_N01_sq
    · have h4 := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h4.congr (Eventually.of_forall fun z => ?_)
      simp only [id_eq, Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]; ring
  -- Integral of g(w) * gaussianPDFReal m v w equals ∫ z, g(m + σ * z) ∂N01
  have hpdf_eq : ∀ z : ℝ, σ * ProbabilityTheory.gaussianPDFReal m v (m + σ * z) =
      ProbabilityTheory.gaussianPDFReal 0 1 z := fun z => by
    simp only [ProbabilityTheory.gaussianPDFReal, hv_coe, NNReal.coe_one, mul_one, sub_zero, add_sub_cancel_left]
    rw [show 2 * π * σ ^ 2 = (2 * π) * σ ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq hσ.le, mul_inv]
    have hexp : -((σ * z) ^ 2 / (2 * σ ^ 2)) = -(z ^ 2 / 2) := by field_simp [hσ.ne']
    rw [neg_div, neg_div, hexp]
    field_simp [hσ.ne']
  have hint_wk : ∀ m' : ℝ, Integrable (fun w : ℝ => w ^ k * ProbabilityTheory.gaussianPDFReal m' v w) volume ∧
      ∫ w : ℝ, w ^ k * ProbabilityTheory.gaussianPDFReal m' v w = ∫ z : ℝ, (m' + σ * z) ^ k ∂N01 := fun m' => by
    have hpdf_eq' : ∀ z : ℝ, σ * ProbabilityTheory.gaussianPDFReal m' v (m' + σ * z) =
        ProbabilityTheory.gaussianPDFReal 0 1 z := fun z => by
      simp only [ProbabilityTheory.gaussianPDFReal, hv_coe, NNReal.coe_one, mul_one, sub_zero, add_sub_cancel_left]
      rw [show 2 * π * σ ^ 2 = (2 * π) * σ ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq hσ.le, mul_inv]
      have hexp : -((σ * z) ^ 2 / (2 * σ ^ 2)) = -(z ^ 2 / 2) := by field_simp [hσ.ne']
      rw [neg_div, neg_div, hexp]
      field_simp [hσ.ne']
    have hint_N01_m' : Integrable (fun z : ℝ => (m' + σ * z) ^ k) N01 := by
      have hdom : Integrable (fun z : ℝ => (2 : ℝ) ^ k * (m' ^ k + σ ^ k * z ^ k)) N01 :=
        ((integrable_const _).add (hint_zk_N01.const_mul _)).const_mul _
      refine hdom.mono' ((continuous_const.add (continuous_const.mul continuous_id)).pow k).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hzk_nn _)]
      have := hpow_add m' (σ * z)
      rwa [mul_pow] at this
    have hint_z : Integrable (fun z : ℝ => (m' + σ * z) ^ k * ProbabilityTheory.gaussianPDFReal 0 1 z) volume := by
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)] at hint_N01_m'
      refine hint_N01_m'.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ProbabilityTheory.gaussianPDF_def, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)]
    have hcomp_eq : (fun z : ℝ => (m' + σ * z) ^ k * ProbabilityTheory.gaussianPDFReal 0 1 z) =
        fun z => σ * ((m' + σ * z) ^ k * ProbabilityTheory.gaussianPDFReal m' v (m' + σ * z)) := by
      ext z; rw [← hpdf_eq' z]; ring
    rw [hcomp_eq] at hint_z
    have hint_z' : Integrable (fun z : ℝ => (m' + σ * z) ^ k * ProbabilityTheory.gaussianPDFReal m' v (m' + σ * z)) volume :=
      (hint_z.const_mul σ⁻¹).congr (Eventually.of_forall fun z => by field_simp [hσ.ne'])
    have hint_w : Integrable (fun w : ℝ => w ^ k * ProbabilityTheory.gaussianPDFReal m' v w) volume := by
      have h1 := (integrable_comp_mul_left_iff (g := fun t => (m' + t) ^ k * ProbabilityTheory.gaussianPDFReal m' v (m' + t))
        hσ.ne').1 hint_z'
      exact ((MeasureTheory.measurePreserving_add_left volume m').integrable_comp_emb
        (MeasurableEquiv.addLeft m').measurableEmbedding).1 h1
    have hval : ∫ w : ℝ, w ^ k * ProbabilityTheory.gaussianPDFReal m' v w = ∫ z : ℝ, (m' + σ * z) ^ k ∂N01 := by
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
      have heq1 : ∫ z : ℝ, (ProbabilityTheory.gaussianPDF 0 1 z).toReal • (m' + σ * z) ^ k =
          ∫ z : ℝ, σ * ((m' + σ * z) ^ k * ProbabilityTheory.gaussianPDFReal m' v (m' + σ * z)) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [smul_eq_mul, ProbabilityTheory.gaussianPDF_def,
          ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z), ← hpdf_eq' z]; ring
      rw [heq1, integral_const_mul, Measure.integral_comp_mul_left
        (fun t => (m' + t) ^ k * ProbabilityTheory.gaussianPDFReal m' v (m' + t)) σ,
        abs_of_pos (inv_pos.2 hσ), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul,
        integral_add_left_eq_self (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m' v w) m']
    exact ⟨hint_w, hval⟩
  -- Half-line integral of gaussianPDFReal m v on (m, ∞) is 1/2
  have hhalf : ∀ m' : ℝ, ∫ w in Set.Ioi m', ProbabilityTheory.gaussianPDFReal m' v w = 1 / 2 := fun m' => by
    have hsym : ∫ w in Set.Iio m', ProbabilityTheory.gaussianPDFReal m' v w =
        ∫ w in Set.Ioi m', ProbabilityTheory.gaussianPDFReal m' v w := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hsub := integral_sub_left_eq_self (fun t => (Set.Ioi m').indicator (ProbabilityTheory.gaussianPDFReal m' v) t) volume (2 * m')
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t < m'
      · have h1 : t ∈ Set.Iio m' := ht
        have h2 : 2 * m' - t ∈ Set.Ioi m' := by simp only [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        simp only [ProbabilityTheory.gaussianPDFReal]
        congr 2; ring
      · have h1 : t ∉ Set.Iio m' := ht
        have h2 : 2 * m' - t ∉ Set.Ioi m' := by simp only [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have htot := ProbabilityTheory.integral_gaussianPDFReal_eq_one m' hv_ne
    have hadd := integral_add_compl (s := Set.Iic m') measurableSet_Iic (ProbabilityTheory.integrable_gaussianPDFReal m' v)
    rw [Set.compl_Iic, setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic.symm, hsym, htot] at hadd
    linarith
  have hpos_Ioi : 0 < ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m v w := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun w => ProbabilityTheory.gaussianPDFReal_nonneg m v w)
      (ProbabilityTheory.integrable_gaussianPDFReal m v).integrableOn]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (ProbabilityTheory.gaussianPDFReal m v) := fun w _ => by
      simp only [Function.mem_support, ProbabilityTheory.gaussianPDFReal, hv_coe]
      positivity
    rw [Set.inter_eq_right.2 hsub, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  refine ⟨(hint_wk m).1, hpos_Ioi, ?_⟩
  by_cases hm : 0 ≤ m
  · -- Case m ≥ 0: ∫_{Ioi 0} pdf ≥ 1/2
    have hge_half : 1 / 2 ≤ ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m v w := by
      rw [← hhalf m]
      exact setIntegral_mono_set (ProbabilityTheory.integrable_gaussianPDFReal m v).integrableOn
        (Eventually.of_forall fun w => ProbabilityTheory.gaussianPDFReal_nonneg m v w)
        (Eventually.of_forall fun w hw => lt_of_le_of_lt hm hw)
    have hnum_le : ∫ w in Set.Ioi (0 : ℝ), w ^ k * ProbabilityTheory.gaussianPDFReal m v w ≤
        (2 : ℝ) ^ k * (1 + ∫ z : ℝ, z ^ k ∂N01) * (m ^ k + σ ^ k) := by
      have h1 : ∫ w in Set.Ioi (0 : ℝ), w ^ k * ProbabilityTheory.gaussianPDFReal m v w ≤
          ∫ w : ℝ, w ^ k * ProbabilityTheory.gaussianPDFReal m v w :=
        setIntegral_le_integral (hint_wk m).1 (Eventually.of_forall fun w =>
          mul_nonneg (hzk_nn w) (ProbabilityTheory.gaussianPDFReal_nonneg m v w))
      rw [(hint_wk m).2] at h1
      have h2 : ∫ z : ℝ, (m + σ * z) ^ k ∂N01 ≤ ∫ z : ℝ, (2 : ℝ) ^ k * (m ^ k + σ ^ k * z ^ k) ∂N01 := by
        have hint_lhs : Integrable (fun z : ℝ => (m + σ * z) ^ k) N01 := by
          have hdom : Integrable (fun z : ℝ => (2 : ℝ) ^ k * (m ^ k + σ ^ k * z ^ k)) N01 :=
            ((integrable_const _).add (hint_zk_N01.const_mul _)).const_mul _
          refine hdom.mono' ((continuous_const.add (continuous_const.mul continuous_id)).pow k).aestronglyMeasurable
            (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hzk_nn _)]
          have := hpow_add m (σ * z); rwa [mul_pow] at this
        refine integral_mono hint_lhs (((integrable_const _).add (hint_zk_N01.const_mul _)).const_mul _) fun z => ?_
        have := hpow_add m (σ * z); rwa [mul_pow] at this
      rw [integral_const_mul, integral_add (integrable_const _) (hint_zk_N01.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul] at h2
      have hzk_int_nn : 0 ≤ ∫ z : ℝ, z ^ k ∂N01 := integral_nonneg hzk_nn
      have hmk_nn : 0 ≤ m ^ k := hzk_nn m
      have hsk_nn : 0 ≤ σ ^ k := by positivity
      have h3 : m ^ k + σ ^ k * (∫ z : ℝ, z ^ k ∂N01) ≤ (1 + ∫ z : ℝ, z ^ k ∂N01) * (m ^ k + σ ^ k) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg zero_le_two k)
      rw [← mul_assoc] at h4
      exact h1.trans (h2.trans h4)
    have hconst_nn : 0 ≤ (2 : ℝ) ^ k * (1 + ∫ z : ℝ, z ^ k ∂N01) * (m ^ k + σ ^ k) := by
      have : 0 ≤ ∫ z : ℝ, z ^ k ∂N01 := integral_nonneg hzk_nn
      have : 0 ≤ m ^ k := hzk_nn m
      positivity
    nlinarith
  · -- Case m < 0: Chebyshev's association inequality on (0, ∞)
    push Not at hm
    set p : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 v
    set g : ℝ → ℝ := fun w => exp (m * w / σ ^ 2)
    have hpdf_fac : ∀ w : ℝ, ProbabilityTheory.gaussianPDFReal m v w =
        exp (-m ^ 2 / (2 * σ ^ 2)) * (g w * p w) := fun w => by
      simp only [ProbabilityTheory.gaussianPDFReal, p, g, hv_coe, sub_zero]
      have hring : exp (-m ^ 2 / (2 * σ ^ 2)) * (exp (m * w / σ ^ 2) * ((√(2 * π * σ ^ 2))⁻¹ * exp (-w ^ 2 / (2 * σ ^ 2)))) =
          (√(2 * π * σ ^ 2))⁻¹ * (exp (-m ^ 2 / (2 * σ ^ 2)) * exp (m * w / σ ^ 2) * exp (-w ^ 2 / (2 * σ ^ 2))) := by ring
      rw [hring, ← exp_add, ← exp_add]
      congr 2; field_simp [hσ.ne']; ring
    have hg_le1 : ∀ w ∈ Set.Ioi (0 : ℝ), g w ≤ 1 := fun w hw =>
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hm.le (Set.mem_Ioi.1 hw).le) (sq_nonneg σ))
    have hp_int : IntegrableOn p (Set.Ioi 0) volume := (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
    have hfp_int : IntegrableOn (fun w => w ^ k * p w) (Set.Ioi 0) volume := (hint_wk 0).1.integrableOn
    have hgp_int : IntegrableOn (fun w => g w * p w) (Set.Ioi 0) volume := by
      refine hp_int.mono' ((continuous_exp.comp ((continuous_const.mul continuous_id).div_const _)).aestronglyMeasurable.mul
        (ProbabilityTheory.measurable_gaussianPDFReal 0 v).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (ProbabilityTheory.gaussianPDFReal_nonneg 0 v w))]
      exact mul_le_of_le_one_left (ProbabilityTheory.gaussianPDFReal_nonneg 0 v w) (hg_le1 w hw)
    have hfgp_int : IntegrableOn (fun w => w ^ k * g w * p w) (Set.Ioi 0) volume := by
      refine hfp_int.mono' ((((continuous_pow k).mul (continuous_exp.comp ((continuous_const.mul continuous_id).div_const _))).aestronglyMeasurable).mul
        (ProbabilityTheory.measurable_gaussianPDFReal 0 v).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hzk_nn w) (exp_pos _).le) (ProbabilityTheory.gaussianPDFReal_nonneg 0 v w)),
        mul_assoc, mul_comm (g w)]
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (hzk_nn w) (ProbabilityTheory.gaussianPDFReal_nonneg 0 v w)) (hg_le1 w hw)
    -- Integrate (x^k - y^k) * (g x - g y) * p x * p y ≤ 0 over (0, ∞) × (0, ∞)
    set μI := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    have hprod_le : ∫ xy : ℝ × ℝ, ((xy.1 ^ k * g xy.1 * p xy.1) * p xy.2 + p xy.1 * (xy.2 ^ k * g xy.2 * p xy.2)) ∂(μI.prod μI) ≤
        ∫ xy : ℝ × ℝ, ((xy.1 ^ k * p xy.1) * (g xy.2 * p xy.2) + (g xy.1 * p xy.1) * (xy.2 ^ k * p xy.2)) ∂(μI.prod μI) := by
      refine integral_mono_ae ((hfgp_int.mul_prod hp_int).add (hp_int.mul_prod hfgp_int))
        ((hfp_int.mul_prod hgp_int).add (hgp_int.mul_prod hfp_int)) ?_
      have hmem : ∀ᵐ xy : ℝ × ℝ ∂(μI.prod μI), xy.1 ∈ Set.Ioi (0 : ℝ) ∧ xy.2 ∈ Set.Ioi (0 : ℝ) := by
        have h1 := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        have h2 := Measure.ae_prod_iff_ae_ae (μ := μI) (ν := μI) (p := fun xy : ℝ × ℝ => xy.1 ∈ Set.Ioi (0 : ℝ) ∧ xy.2 ∈ Set.Ioi (0 : ℝ))
          (((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_fst).inter
            ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_snd))
        rw [h2]
        filter_upwards [h1] with x hx
        filter_upwards [h1] with y hy
        exact ⟨hx, hy⟩
      filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
      have hpx : 0 ≤ p x := ProbabilityTheory.gaussianPDFReal_nonneg 0 v x
      have hpy : 0 ≤ p y := ProbabilityTheory.gaussianPDFReal_nonneg 0 v y
      have hcheb : (x ^ k - y ^ k) * (g x - g y) ≤ 0 := by
        rcases le_total x y with hxy | hyx
        · have h1 : x ^ k ≤ y ^ k := pow_le_pow_left₀ (Set.mem_Ioi.1 hx).le hxy k
          have h2 : g y ≤ g x := exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hxy hm.le) (sq_nonneg σ))
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (sub_nonneg.2 h2)
        · have h1 : y ^ k ≤ x ^ k := pow_le_pow_left₀ (Set.mem_Ioi.1 hy).le hyx k
          have h2 : g x ≤ g y := exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hyx hm.le) (sq_nonneg σ))
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (sub_nonpos.2 h2)
      have hmul := mul_nonpos_of_nonpos_of_nonneg hcheb (mul_nonneg hpx hpy)
      dsimp only [Pi.add_apply]; linarith
    rw [integral_add (hfgp_int.mul_prod hp_int) (hp_int.mul_prod hfgp_int),
      integral_add (hfp_int.mul_prod hgp_int) (hgp_int.mul_prod hfp_int),
      MeasureTheory.integral_prod_mul (fun x => x ^ k * g x * p x) p,
      MeasureTheory.integral_prod_mul p (fun y => y ^ k * g y * p y),
      MeasureTheory.integral_prod_mul (fun x => x ^ k * p x) (fun y => g y * p y),
      MeasureTheory.integral_prod_mul (fun x => g x * p x) (fun y => y ^ k * p y)] at hprod_le
    have hhalf0 : ∫ x, p x ∂μI = 1 / 2 := hhalf 0
    rw [hhalf0] at hprod_le
    have hfp_le : ∫ x, x ^ k * p x ∂μI ≤ σ ^ k * ∫ z : ℝ, z ^ k ∂N01 := by
      have h1 : ∫ x, x ^ k * p x ∂μI ≤ ∫ x : ℝ, x ^ k * p x :=
        setIntegral_le_integral (hint_wk 0).1 (Eventually.of_forall fun w =>
          mul_nonneg (hzk_nn w) (ProbabilityTheory.gaussianPDFReal_nonneg 0 v w))
      rw [(hint_wk 0).2] at h1
      have h2 : (fun z : ℝ => (0 + σ * z) ^ k) = fun z => σ ^ k * z ^ k := by ext z; rw [zero_add, mul_pow]
      rw [h2, integral_const_mul] at h1
      exact h1
    have hgp_nn : 0 ≤ ∫ x, g x * p x ∂μI := integral_nonneg fun x => mul_nonneg (exp_pos _).le (ProbabilityTheory.gaussianPDFReal_nonneg 0 v x)
    have hratio : ∫ x, x ^ k * g x * p x ∂μI ≤ 2 * (σ ^ k * ∫ z : ℝ, z ^ k ∂N01) * ∫ x, g x * p x ∂μI := by
      have h1 : ∫ x, x ^ k * g x * p x ∂μI ≤ 2 * (∫ x, x ^ k * p x ∂μI) * ∫ x, g x * p x ∂μI := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfp_le zero_le_two) hgp_nn)
    have hnum_eq : ∫ w in Set.Ioi (0 : ℝ), w ^ k * ProbabilityTheory.gaussianPDFReal m v w =
        exp (-m ^ 2 / (2 * σ ^ 2)) * ∫ x, x ^ k * g x * p x ∂μI := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only; rw [hpdf_fac w]; ring
    have hden_eq : ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m v w =
        exp (-m ^ 2 / (2 * σ ^ 2)) * ∫ x, g x * p x ∂μI := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only; rw [hpdf_fac w]
    rw [hnum_eq, hden_eq]
    have hzk_int_nn : 0 ≤ ∫ z : ℝ, z ^ k ∂N01 := integral_nonneg hzk_nn
    have hmk_nn : 0 ≤ m ^ k := hzk_nn m
    have hsk_nn : 0 ≤ σ ^ k := by positivity
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hc_le : 2 * (σ ^ k * ∫ z : ℝ, z ^ k ∂N01) ≤
        (4 * (2 : ℝ) ^ k * (1 + ∫ z : ℝ, z ^ k ∂N01)) * (m ^ k + σ ^ k) := by
      have h1 : 2 * (σ ^ k * ∫ z : ℝ, z ^ k ∂N01) ≤ 4 * (1 + ∫ z : ℝ, z ^ k ∂N01) * (m ^ k + σ ^ k) := by nlinarith
      have h2 : 0 ≤ (1 + ∫ z : ℝ, z ^ k ∂N01) * (m ^ k + σ ^ k) := by nlinarith
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left (hratio.trans (mul_le_mul_of_nonneg_right hc_le hgp_nn)) (exp_pos (-m ^ 2 / (2 * σ ^ 2))).le
    linarith

/-- Change-of-variable identity and polynomial growth bounds for `percM` and `percM2`,
plus `L²(N01)` membership and the lower bound for `z0 ≥ 0, θ > 0`. -/
private lemma percM_props {B0 θ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1)
    (hθ : θ < 1 / (2 * (1 - B0))) :
    let c := 1 - 2 * θ * (1 - B0)
    0 < c ∧
    (∀ z0, Integrable (fun z1 => (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
      exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01) ∧
    (∀ z0, Integrable (fun z1 => (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 4 *
      exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01) ∧
    (∀ z0, 0 ≤ percM B0 θ z0 ∧ percM B0 θ z0 ≤
      (16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01)) * ((B0 / c ^ 2) * z0 ^ 2 + (1 - B0) / c)) ∧
    (∀ z0, 0 ≤ percM2 B0 θ z0 ∧ percM2 B0 θ z0 ≤
      (64 * (1 + ∫ z : ℝ, z ^ 4 ∂N01)) * ((B0 ^ 2 / c ^ 4) * z0 ^ 4 + ((1 - B0) / c) ^ 2)) ∧
    MemLp (percM B0 θ) 2 N01 ∧
    MemLp (percM2 B0 θ) 2 N01 ∧
    (0 < θ → ∀ z0 ≥ 0, (1 - B0) / (4 * c) ≤ percM B0 θ z0) := by
  intro c
  have h1B0 : 0 < 1 - B0 := by linarith [hB0.2]
  have hs1B0 : 0 < √(1 - B0) := sqrt_pos.2 h1B0
  have hc : 0 < c := by
    have h1 : θ * (2 * (1 - B0)) < 1 := (lt_div_iff₀ (by positivity)).1 hθ
    simp only [c]; linarith
  have hσ : 0 < √((1 - B0) / c) := sqrt_pos.2 (div_pos h1B0 hc)
  set σ := √((1 - B0) / c)
  set v : NNReal := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = (1 - B0) / c := by
    rw [Real.coe_toNNReal _ (sq_nonneg σ), sq_sqrt (div_nonneg h1B0.le hc.le)]
  have hv_ne : v ≠ 0 := by intro h; rw [h, NNReal.coe_zero] at hv_coe; exact (div_pos h1B0 hc).ne' hv_coe.symm
  -- Exact Gaussian change of variable on {w = √B0 * z0 + √(1 - B0) * z1 > 0}
  have hcov_id : ∀ z0 z1 : ℝ,
      let w := √B0 * z0 + √(1 - B0) * z1
      let m0 := √B0 / c * z0
      exp (θ * w ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1 =
      (√(1 - B0) / √c) * exp ((θ * B0 / c) * z0 ^ 2) * ProbabilityTheory.gaussianPDFReal m0 v w := by
    intro z0 z1 w m0
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hv_coe]
    have hpre : (√(1 - B0) / √c) * (√(2 * π * ((1 - B0) / c)))⁻¹ = (√(2 * π))⁻¹ := by
      rw [sqrt_mul (by positivity), sqrt_div h1B0.le, mul_inv, inv_div]
      field_simp [hs1B0.ne', (sqrt_pos.2 hc).ne', (sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)).ne']
    have hexp : θ * w ^ 2 + -(z1 ^ 2 / 2) =
        (θ * B0 / c) * z0 ^ 2 + -((w - m0) ^ 2 / (2 * ((1 - B0) / c))) := by
      have hz1 : z1 = (w - √B0 * z0) / √(1 - B0) := by
        simp only [w]; field_simp [hs1B0.ne']; ring
      rw [hz1, div_pow, sq_sqrt h1B0.le]
      have hsB : √B0 ^ 2 = B0 := sq_sqrt hB0.1
      have h1 : (w - √B0 * z0) ^ 2 = w ^ 2 - 2 * √B0 * z0 * w + B0 * z0 ^ 2 := by
        rw [sub_sq, mul_pow, hsB]; ring
      have h2 : (w - √B0 / c * z0) ^ 2 = w ^ 2 - 2 * √B0 / c * z0 * w + B0 / c ^ 2 * z0 ^ 2 := by
        rw [sub_sq, mul_pow, div_pow, hsB]; ring
      simp only [m0]
      rw [h1, h2]
      field_simp [h1B0.ne', hc.ne']
      simp only [c]; ring
    have hlhs : exp (θ * w ^ 2) * ((√(2 * π))⁻¹ * exp (-z1 ^ 2 / 2)) =
        (√(2 * π))⁻¹ * exp (θ * w ^ 2 + -(z1 ^ 2 / 2)) := by rw [neg_div, exp_add]; ring
    have hrhs : (√(1 - B0) / √c) * exp (θ * B0 / c * z0 ^ 2) *
        ((√(2 * π * ((1 - B0) / c)))⁻¹ * exp (-(w - m0) ^ 2 / (2 * ((1 - B0) / c)))) =
        ((√(1 - B0) / √c) * (√(2 * π * ((1 - B0) / c)))⁻¹) *
          exp ((θ * B0 / c) * z0 ^ 2 + -((w - m0) ^ 2 / (2 * ((1 - B0) / c)))) := by
      rw [neg_div, exp_add]; ring
    rw [hlhs, hrhs, hpre, hexp]
  -- Integral identity for (max (√B0 z0 + √(1-B0) z1) 0)^k * exp(θ (max ...)^2)
  have hmom_id : ∀ (k : ℕ) (hk : k = 2 ∨ k = 4) (z0 : ℝ),
      let m0 := √B0 / c * z0
      Integrable (fun z1 => (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ k *
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01 ∧
      ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ k *
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01 =
      (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
        ∫ w in Set.Ioi (0 : ℝ), w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w := by
    intro k hk z0 m0
    have hgm := gaussian_moment_cond_le (m := m0) hσ hk
    have hzk0 : (0 : ℝ) ^ k = 0 := by rcases hk with rfl | rfl <;> norm_num
    have hpt_eq : ∀ z1 : ℝ,
        (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ k *
          exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1 =
        (√(1 - B0) / √c) * exp ((θ * B0 / c) * z0 ^ 2) *
          (Set.Ioi (0 : ℝ)).indicator (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w)
            (√B0 * z0 + √(1 - B0) * z1) := fun z1 => by
      by_cases hw : 0 < √B0 * z0 + √(1 - B0) * z1
      · rw [Set.indicator_of_mem hw, max_eq_left hw.le, mul_assoc, hcov_id z0 z1]; ring
      · push Not at hw
        rw [Set.indicator_of_notMem (not_lt.2 hw), max_eq_right hw, hzk0, zero_mul, zero_mul, mul_zero]
    have hint_ind : Integrable (fun w : ℝ => (Set.Ioi (0 : ℝ)).indicator
        (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w) w) volume :=
      hgm.1.indicator measurableSet_Ioi
    have hint_z1 : Integrable (fun z1 : ℝ => (Set.Ioi (0 : ℝ)).indicator
        (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w) (√B0 * z0 + √(1 - B0) * z1)) volume := by
      have h1 := ((MeasureTheory.measurePreserving_add_left volume (√B0 * z0)).integrable_comp_emb
        (MeasurableEquiv.addLeft (√B0 * z0)).measurableEmbedding).2 hint_ind
      exact (integrable_comp_mul_left_iff (g := fun t => (Set.Ioi (0 : ℝ)).indicator
        (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w) (√B0 * z0 + t)) hs1B0.ne').2 h1
    have hint_pdf : Integrable (fun z1 : ℝ => (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ k *
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1) volume :=
      (hint_z1.const_mul _).congr (Eventually.of_forall fun z1 => (hpt_eq z1).symm)
    have hint_N01 : Integrable (fun z1 => (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ k *
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) N01 := by
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
      refine hint_pdf.congr (Eventually.of_forall fun z1 => ?_)
      dsimp only
      rw [ProbabilityTheory.gaussianPDF_def, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)]
    have hval : ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ k *
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01 =
        (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
          ∫ w in Set.Ioi (0 : ℝ), w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w := by
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
      have heq1 : ∫ z1, (ProbabilityTheory.gaussianPDF 0 1 z1).toReal •
          ((max (√B0 * z0 + √(1 - B0) * z1) 0) ^ k * exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) =
          ∫ z1, ((√(1 - B0) / √c) * exp ((θ * B0 / c) * z0 ^ 2)) *
            (Set.Ioi (0 : ℝ)).indicator (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w)
              (√B0 * z0 + √(1 - B0) * z1) := by
        refine integral_congr_ae (Eventually.of_forall fun z1 => ?_)
        dsimp only
        rw [smul_eq_mul, mul_comm, ProbabilityTheory.gaussianPDF_def,
          ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1), hpt_eq z1]
      rw [heq1, integral_const_mul, Measure.integral_comp_mul_left
        (fun t => (Set.Ioi (0 : ℝ)).indicator (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w) (√B0 * z0 + t))
        (√(1 - B0)),
        abs_of_pos (inv_pos.2 hs1B0), smul_eq_mul,
        integral_add_left_eq_self (fun w => (Set.Ioi (0 : ℝ)).indicator
          (fun w => w ^ k * ProbabilityTheory.gaussianPDFReal m0 v w) w) (√B0 * z0),
        integral_indicator measurableSet_Ioi]
      field_simp [hs1B0.ne', (sqrt_pos.2 hc).ne']
    exact ⟨hint_N01, hval⟩
  -- Lower bound on percZ from {w > 0}
  have hZ_ge_pos : ∀ z0 : ℝ,
      let m0 := √B0 / c * z0
      (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
        (∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w) ≤ percZ B0 θ z0 := by
    intro z0 m0
    have hpt_ge : ∀ z1 : ℝ,
        (√(1 - B0) / √c) * exp ((θ * B0 / c) * z0 ^ 2) *
          (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v) (√B0 * z0 + √(1 - B0) * z1) ≤
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1 := fun z1 => by
      by_cases hw : 0 < √B0 * z0 + √(1 - B0) * z1
      · rw [Set.indicator_of_mem hw, max_eq_left hw.le, hcov_id z0 z1]
      · push Not at hw
        rw [Set.indicator_of_notMem (not_lt.2 hw), mul_zero]
        exact mul_nonneg (exp_pos _).le (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)
    have hint_ind : Integrable (fun w : ℝ => (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v) w) volume :=
      (ProbabilityTheory.integrable_gaussianPDFReal m0 v).indicator measurableSet_Ioi
    have hint_z1 : Integrable (fun z1 : ℝ => (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v)
        (√B0 * z0 + √(1 - B0) * z1)) volume := by
      have h1 := ((MeasureTheory.measurePreserving_add_left volume (√B0 * z0)).integrable_comp_emb
        (MeasurableEquiv.addLeft (√B0 * z0)).measurableEmbedding).2 hint_ind
      exact (integrable_comp_mul_left_iff (g := fun t => (Set.Ioi (0 : ℝ)).indicator
        (ProbabilityTheory.gaussianPDFReal m0 v) (√B0 * z0 + t)) hs1B0.ne').2 h1
    have hint_rhs : Integrable (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) *
        ProbabilityTheory.gaussianPDFReal 0 1 z1) volume := by
      have h1 := (percZ_props hB0 hθ).2.1 z0
      rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)] at h1
      refine h1.congr (Eventually.of_forall fun z1 => ?_)
      dsimp only
      rw [ProbabilityTheory.gaussianPDF_def, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)]
    have hmono := integral_mono (hint_z1.const_mul _) hint_rhs hpt_ge
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun t => (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v) (√B0 * z0 + t)) (√(1 - B0)),
      abs_of_pos (inv_pos.2 hs1B0), smul_eq_mul,
      integral_add_left_eq_self (fun w => (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v) w) (√B0 * z0),
      integral_indicator measurableSet_Ioi] at hmono
    have hrhs_eq : ∫ z1, exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1 =
        percZ B0 θ z0 := by
      rw [percZ, N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z1 => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm, ProbabilityTheory.gaussianPDF_def,
        ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)]
    rw [hrhs_eq] at hmono
    have hcoeff : (√(1 - B0) / √c) * exp (θ * B0 / c * z0 ^ 2) * ((√(1 - B0))⁻¹ *
        ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w) =
        (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) * ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w := by
      field_simp [hs1B0.ne', (sqrt_pos.2 hc).ne']
    linarith
  -- Pointwise bounds on percM and percM2
  have hM_bd : ∀ z0, 0 ≤ percM B0 θ z0 ∧ percM B0 θ z0 ≤
      (16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01)) * ((B0 / c ^ 2) * z0 ^ 2 + (1 - B0) / c) := fun z0 => by
    have hZpos : 0 < percZ B0 θ z0 := lt_of_lt_of_le (PhiN_pos _) ((percZ_props hB0 hθ).2.2.1 z0)
    refine ⟨div_nonneg (integral_nonneg fun z1 => mul_nonneg (sq_nonneg _) (exp_pos _).le) hZpos.le, ?_⟩
    rw [percM, (hmom_id 2 (Or.inl rfl) z0).2, div_le_iff₀ hZpos]
    have hgm := gaussian_moment_cond_le (m := √B0 / c * z0) hσ (Or.inl rfl)
    have h42 : (4 * (2 : ℝ) ^ 2 * (1 + ∫ z : ℝ, z ^ 2 ∂N01)) = 16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01) := by norm_num
    have hms : (√B0 / c * z0) ^ 2 + σ ^ 2 = (B0 / c ^ 2) * z0 ^ 2 + (1 - B0) / c := by
      rw [mul_pow, div_pow, sq_sqrt hB0.1, sq_sqrt (div_nonneg h1B0.le hc.le)]
    rw [h42, hms] at hgm
    have h1 := mul_le_mul_of_nonneg_left hgm.2.2 (mul_nonneg (inv_nonneg.2 (sqrt_nonneg c)) (exp_pos ((θ * B0 / c) * z0 ^ 2)).le)
    have h2 : (√c)⁻¹ * exp (θ * B0 / c * z0 ^ 2) *
        (16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01) * (B0 / c ^ 2 * z0 ^ 2 + (1 - B0) / c) *
          ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal (√B0 / c * z0) v w) =
        16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01) * (B0 / c ^ 2 * z0 ^ 2 + (1 - B0) / c) *
          ((√c)⁻¹ * exp (θ * B0 / c * z0 ^ 2) *
            ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal (√B0 / c * z0) v w) := by ring
    rw [h2] at h1
    have hC_nn : 0 ≤ 16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01) * (B0 / c ^ 2 * z0 ^ 2 + (1 - B0) / c) := by
      have : 0 ≤ ∫ z : ℝ, z ^ 2 ∂N01 := integral_nonneg fun _ => sq_nonneg _
      have : 0 ≤ B0 := hB0.1
      positivity
    exact h1.trans (mul_le_mul_of_nonneg_left (hZ_ge_pos z0) hC_nn)
  have hM2_bd : ∀ z0, 0 ≤ percM2 B0 θ z0 ∧ percM2 B0 θ z0 ≤
      (64 * (1 + ∫ z : ℝ, z ^ 4 ∂N01)) * ((B0 ^ 2 / c ^ 4) * z0 ^ 4 + ((1 - B0) / c) ^ 2) := fun z0 => by
    have hZpos : 0 < percZ B0 θ z0 := lt_of_lt_of_le (PhiN_pos _) ((percZ_props hB0 hθ).2.2.1 z0)
    refine ⟨div_nonneg (integral_nonneg fun z1 => mul_nonneg (by positivity) (exp_pos _).le) hZpos.le, ?_⟩
    rw [percM2, (hmom_id 4 (Or.inr rfl) z0).2, div_le_iff₀ hZpos]
    have hgm := gaussian_moment_cond_le (m := √B0 / c * z0) hσ (Or.inr rfl)
    have h44 : (4 * (2 : ℝ) ^ 4 * (1 + ∫ z : ℝ, z ^ 4 ∂N01)) = 64 * (1 + ∫ z : ℝ, z ^ 4 ∂N01) := by norm_num
    have hms : (√B0 / c * z0) ^ 4 + σ ^ 4 = (B0 ^ 2 / c ^ 4) * z0 ^ 4 + ((1 - B0) / c) ^ 2 := by
      have hB4 : (√B0) ^ 4 = B0 ^ 2 := by
        calc (√B0) ^ 4 = ((√B0) ^ 2) ^ 2 := by ring
          _ = B0 ^ 2 := by rw [sq_sqrt hB0.1]
      have hσ4 : σ ^ 4 = ((1 - B0) / c) ^ 2 := by
        calc σ ^ 4 = (σ ^ 2) ^ 2 := by ring
          _ = ((1 - B0) / c) ^ 2 := by rw [sq_sqrt (div_nonneg h1B0.le hc.le)]
      rw [mul_pow, div_pow, hB4, hσ4]
    rw [h44, hms] at hgm
    have h1 := mul_le_mul_of_nonneg_left hgm.2.2 (mul_nonneg (inv_nonneg.2 (sqrt_nonneg c)) (exp_pos ((θ * B0 / c) * z0 ^ 2)).le)
    have h2 : (√c)⁻¹ * exp (θ * B0 / c * z0 ^ 2) *
        (64 * (1 + ∫ z : ℝ, z ^ 4 ∂N01) * (B0 ^ 2 / c ^ 4 * z0 ^ 4 + ((1 - B0) / c) ^ 2) *
          ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal (√B0 / c * z0) v w) =
        64 * (1 + ∫ z : ℝ, z ^ 4 ∂N01) * (B0 ^ 2 / c ^ 4 * z0 ^ 4 + ((1 - B0) / c) ^ 2) *
          ((√c)⁻¹ * exp (θ * B0 / c * z0 ^ 2) *
            ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal (√B0 / c * z0) v w) := by ring
    rw [h2] at h1
    have hC_nn : 0 ≤ 64 * (1 + ∫ z : ℝ, z ^ 4 ∂N01) * (B0 ^ 2 / c ^ 4 * z0 ^ 4 + ((1 - B0) / c) ^ 2) := by
      have : 0 ≤ ∫ z : ℝ, z ^ 4 ∂N01 := integral_nonneg fun _ => by positivity
      positivity
    exact h1.trans (mul_le_mul_of_nonneg_left (hZ_ge_pos z0) hC_nn)
  -- Clean direct MemLp for p = 2 and p = 4
  have hlp_sq : MemLp (fun z0 : ℝ => z0 ^ 2) 2 N01 := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq (continuous_pow 2).aestronglyMeasurable]
    have h4 := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_rpow
      (by norm_num) (by norm_num)
    refine h4.congr (Eventually.of_forall fun z0 => ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, show |z0| ^ 4 = (|z0| ^ 2) ^ 2 by ring, sq_abs]
  have hlp_four : MemLp (fun z0 : ℝ => z0 ^ 4) 2 N01 := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq (continuous_pow 4).aestronglyMeasurable]
    have h8 := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 8).integrable_norm_rpow
      (by norm_num) (by norm_num)
    refine h8.congr (Eventually.of_forall fun z0 => ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast, show |z0| ^ 8 = ((|z0| ^ 2) ^ 2) ^ 2 by ring, sq_abs]
    ring
  have hmeas_Z : Measurable (percZ B0 θ) := by
    unfold percZ
    exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
      (continuous_exp.comp (continuous_const.mul
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2))).stronglyMeasurable)
  have hlp_M : MemLp (percM B0 θ) 2 N01 := by
    have hmeas_num : Measurable (fun z0 => ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) :=
      StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
        (((((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const).pow 2).mul
          (continuous_exp.comp (continuous_const.mul
            (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2)))).stronglyMeasurable)
    have hdom : MemLp (fun z0 : ℝ => (16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01)) * ((B0 / c ^ 2) * z0 ^ 2 + (1 - B0) / c)) 2 N01 :=
      ((hlp_sq.const_mul _).add (memLp_const _)).const_mul _
    refine hdom.mono' (hmeas_num.div hmeas_Z).aestronglyMeasurable (Eventually.of_forall fun z0 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM_bd z0).1]
    exact (hM_bd z0).2
  have hlp_M2 : MemLp (percM2 B0 θ) 2 N01 := by
    have hmeas_num : Measurable (fun z0 => ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 4 *
        exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) :=
      StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
        (((((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const).pow 4).mul
          (continuous_exp.comp (continuous_const.mul
            (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2)))).stronglyMeasurable)
    have hdom : MemLp (fun z0 : ℝ => (64 * (1 + ∫ z : ℝ, z ^ 4 ∂N01)) * ((B0 ^ 2 / c ^ 4) * z0 ^ 4 + ((1 - B0) / c) ^ 2)) 2 N01 :=
      ((hlp_four.const_mul _).add (memLp_const _)).const_mul _
    refine hdom.mono' (hmeas_num.div hmeas_Z).aestronglyMeasurable (Eventually.of_forall fun z0 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM2_bd z0).1]
    exact (hM2_bd z0).2
  -- Lower bound for θ > 0, z0 ≥ 0
  have hM_lo : 0 < θ → ∀ z0 ≥ 0, (1 - B0) / (4 * c) ≤ percM B0 θ z0 := by
    intro hθ_pos z0 hz0
    set m0 := √B0 / c * z0
    have hm0_nn : 0 ≤ m0 := by positivity
    have hZpos : 0 < percZ B0 θ z0 := lt_of_lt_of_le (PhiN_pos _) ((percZ_props hB0 hθ).2.2.1 z0)
    -- Show percZ ≤ 2 * (√c)⁻¹ * exp((θ B0 / c) z0^2) * ∫_{Ioi 0} pdf(m0, v)
    have hZ_le_two : percZ B0 θ z0 ≤ 2 * ((√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
        ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w) := by
      -- percZ = PhiN(-√(B0/(1-B0)) z0) + ∫_{h > 0} exp(θ h^2) dN01
      have hsplit : percZ B0 θ z0 = PhiN (-√(B0 / (1 - B0)) * z0) +
          (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
            ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w := by
        rw [percZ, N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
            (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
        have hint_all : Integrable (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) *
            ProbabilityTheory.gaussianPDFReal 0 1 z1) volume := by
          have h1 := (percZ_props hB0 hθ).2.1 z0
          rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
            integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
              (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)] at h1
          refine h1.congr (Eventually.of_forall fun z1 => ?_)
          dsimp only
          rw [ProbabilityTheory.gaussianPDF_def, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)]
        have heq_all : ∫ z1, (ProbabilityTheory.gaussianPDF 0 1 z1).toReal •
            exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) =
            ∫ z1, exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1 := by
          refine integral_congr_ae (Eventually.of_forall fun z1 => ?_)
          dsimp only; rw [smul_eq_mul, mul_comm, ProbabilityTheory.gaussianPDF_def,
            ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z1)]
        rw [heq_all, ← integral_add_compl (s := Set.Iic (-√(B0 / (1 - B0)) * z0)) measurableSet_Iic hint_all]
        congr 1
        · rw [PhiN_eq_integral]
          refine setIntegral_congr_fun measurableSet_Iic fun z1 hz1 => ?_
          have hle0 : √B0 * z0 + √(1 - B0) * z1 ≤ 0 := by
            have hi := mul_le_mul_of_nonneg_left (Set.mem_Iic.1 hz1) (sqrt_nonneg (1 - B0))
            have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * z0) = -√B0 * z0 := by
              rw [sqrt_div hB0.1]; field_simp [hs1B0.ne']
            linarith
          rw [max_eq_right hle0, zero_pow two_ne_zero, mul_zero, exp_zero, one_mul]
        · rw [Set.compl_Iic, ← integral_indicator measurableSet_Ioi]
          have hpt : ∀ z1 : ℝ, (Set.Ioi (-√(B0 / (1 - B0)) * z0)).indicator
              (fun z1 => exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 z1) z1 =
              ((√(1 - B0) / √c) * exp ((θ * B0 / c) * z0 ^ 2)) *
                (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v) (√B0 * z0 + √(1 - B0) * z1) := fun z1 => by
            have hiff : -√(B0 / (1 - B0)) * z0 < z1 ↔ 0 < √B0 * z0 + √(1 - B0) * z1 := by
              have heq : √(1 - B0) * (-√(B0 / (1 - B0)) * z0) = -√B0 * z0 := by
                rw [sqrt_div hB0.1]; field_simp [hs1B0.ne']
              constructor
              · intro h; have := mul_lt_mul_of_pos_left h hs1B0; linarith
              · intro h; nlinarith [hs1B0]
            by_cases hz : -√(B0 / (1 - B0)) * z0 < z1
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.1 hz), max_eq_left (hiff.1 hz).le, hcov_id z0 z1]
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hiff.2 hz), mul_zero]
          simp_rw [hpt]
          rw [integral_const_mul, Measure.integral_comp_mul_left
            (fun t => (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v) (√B0 * z0 + t)) (√(1 - B0)),
            abs_of_pos (inv_pos.2 hs1B0), smul_eq_mul,
            integral_add_left_eq_self (fun w => (Set.Ioi (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal m0 v) w) (√B0 * z0),
            integral_indicator measurableSet_Ioi]
          field_simp [hs1B0.ne', (sqrt_pos.2 hc).ne']
      have hPhi_le : PhiN (-√(B0 / (1 - B0)) * z0) ≤ 1 / 2 := by
        rw [← PhiN_zero, PhiN, PhiN]
        exact measureReal_mono (Set.Iic_subset_Iic.2 (by nlinarith [sqrt_nonneg (B0 / (1 - B0))])) (measure_ne_top _ _)
      have hpos_ge : 1 / 2 ≤ (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
          ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w := by
        have h1 : (1 : ℝ) / 2 ≤ ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w := by
          have hsym : ∫ w in Set.Ioi m0, ProbabilityTheory.gaussianPDFReal m0 v w = 1 / 2 := by
            have hsym' : ∫ w in Set.Iio m0, ProbabilityTheory.gaussianPDFReal m0 v w =
                ∫ w in Set.Ioi m0, ProbabilityTheory.gaussianPDFReal m0 v w := by
              rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
              have hsub := integral_sub_left_eq_self (fun t => (Set.Ioi m0).indicator (ProbabilityTheory.gaussianPDFReal m0 v) t) volume (2 * m0)
              rw [← hsub]
              refine integral_congr_ae (Eventually.of_forall fun t => ?_)
              dsimp only
              by_cases ht : t < m0
              · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show 2 * m0 - t ∈ Set.Ioi m0 by simp; linarith)]
                simp only [ProbabilityTheory.gaussianPDFReal]; congr 2; ring
              · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show 2 * m0 - t ∉ Set.Ioi m0 by simp; linarith)]
            have htot := ProbabilityTheory.integral_gaussianPDFReal_eq_one m0 hv_ne
            have hadd := integral_add_compl (s := Set.Iic m0) measurableSet_Iic (ProbabilityTheory.integrable_gaussianPDFReal m0 v)
            rw [Set.compl_Iic, setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic.symm, hsym', htot] at hadd
            linarith
          rw [← hsym]
          exact setIntegral_mono_set (ProbabilityTheory.integrable_gaussianPDFReal m0 v).integrableOn
            (Eventually.of_forall fun w => ProbabilityTheory.gaussianPDFReal_nonneg m0 v w)
            (Eventually.of_forall fun w hw => lt_of_le_of_lt hm0_nn hw)
        have hc_le1 : c ≤ 1 := by simp only [c]; nlinarith
        have hsc_ge1 : 1 ≤ (√c)⁻¹ := one_le_inv₀ (sqrt_pos.2 hc) |>.2 (by rw [← sqrt_one]; exact sqrt_le_sqrt hc_le1)
        have hexp_ge1 : 1 ≤ exp ((θ * B0 / c) * z0 ^ 2) :=
          one_le_exp (mul_nonneg (div_nonneg (mul_nonneg hθ_pos.le hB0.1) hc.le) (sq_nonneg _))
        have hfac_ge1 : 1 ≤ (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) := one_le_mul_of_one_le_of_one_le hsc_ge1 hexp_ge1
        nlinarith
      linarith
    -- Lower bound on numerator: ∫_{Ioi 0} w^2 pdf(m0, v) ≥ σ^2 / 2
    have hnum_ge : σ ^ 2 / 2 ≤ ∫ w in Set.Ioi (0 : ℝ), w ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w := by
      have hgm := gaussian_moment_cond_le (m := m0) hσ (Or.inl rfl)
      have hsub : ∫ w in Set.Ioi m0, (w - m0) ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w ≤
          ∫ w in Set.Ioi (0 : ℝ), w ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w := by
        have h1 : ∫ w in Set.Ioi m0, (w - m0) ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w ≤
            ∫ w in Set.Ioi m0, w ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w := by
          have hint_l : IntegrableOn (fun w => (w - m0) ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w) (Set.Ioi m0) volume := by
            have h0 := (gaussian_moment_cond_le (m := 0) hσ (Or.inl rfl)).1
            have hcomp := ((MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-m0)).integrable_comp_emb
              (MeasurableEquiv.addRight (-m0)).measurableEmbedding).2 h0
            refine hcomp.integrableOn.congr_fun (fun w _ => ?_) measurableSet_Ioi
            simp only [Function.comp_apply, ProbabilityTheory.gaussianPDFReal, sub_zero, ← sub_eq_add_neg]; rfl
          refine setIntegral_mono_on hint_l hgm.1.integrableOn measurableSet_Ioi fun w hw => ?_
          refine mul_le_mul_of_nonneg_right ?_ (ProbabilityTheory.gaussianPDFReal_nonneg m0 v w)
          have hw' : m0 < w := Set.mem_Ioi.1 hw
          nlinarith
        have h2 : ∫ w in Set.Ioi m0, w ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w ≤
            ∫ w in Set.Ioi (0 : ℝ), w ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w :=
          setIntegral_mono_set hgm.1.integrableOn
            (Eventually.of_forall fun w => mul_nonneg (sq_nonneg w) (ProbabilityTheory.gaussianPDFReal_nonneg m0 v w))
            (Eventually.of_forall fun w hw => lt_of_le_of_lt hm0_nn hw)
        exact h1.trans h2
      have hhalf_sq : ∫ w in Set.Ioi m0, (w - m0) ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w = σ ^ 2 / 2 := by
        rw [← integral_indicator measurableSet_Ioi]
        have hsh := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun w => (Set.Ioi m0).indicator (fun w => (w - m0) ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w) w) m0
        rw [← hsh]
        have heq_f : ∀ t : ℝ, (Set.Ioi m0).indicator (fun w => (w - m0) ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w) (t + m0) =
            (Set.Ioi (0 : ℝ)).indicator (fun t => t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v t) t := fun t => by
          by_cases ht : 0 < t
          · rw [Set.indicator_of_mem (show t + m0 ∈ Set.Ioi m0 by simp; linarith), Set.indicator_of_mem ht]
            simp only [ProbabilityTheory.gaussianPDFReal, add_sub_cancel_right, sub_zero]
          · rw [Set.indicator_of_notMem (show t + m0 ∉ Set.Ioi m0 by simp; linarith), Set.indicator_of_notMem ht]
        simp_rw [heq_f, integral_indicator measurableSet_Ioi]
        have hsym : ∫ t in Set.Iio (0 : ℝ), t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v t =
            ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v t := by
          rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
          have hneg := MeasureTheory.integral_neg_eq_self
            ((Set.Ioi (0 : ℝ)).indicator (fun t => t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v t)) volume
          rw [← hneg]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          by_cases ht : t < 0
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show -t ∈ Set.Ioi 0 by simp; linarith)]
            simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, neg_sq]
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show -t ∉ Set.Ioi 0 by simp; linarith)]
        have h0 := (gaussian_moment_cond_le (m := 0) hσ (Or.inl rfl)).1
        have hadd := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic h0
        rw [Set.compl_Iic, setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic.symm, hsym] at hadd
        have htot : ∫ t : ℝ, t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v t = σ ^ 2 := by
          have hpdf_eq : ∀ z : ℝ, σ * ProbabilityTheory.gaussianPDFReal 0 v (σ * z) = ProbabilityTheory.gaussianPDFReal 0 1 z := fun z => by
            simp only [ProbabilityTheory.gaussianPDFReal, hv_coe, NNReal.coe_one, mul_one, sub_zero]
            have hsq : σ ^ 2 = (1 - B0) / c := sq_sqrt (div_nonneg h1B0.le hc.le)
            rw [← hsq, show 2 * π * σ ^ 2 = (2 * π) * σ ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq hσ.le, mul_inv]
            have hexp : -((σ * z) ^ 2 / (2 * σ ^ 2)) = -(z ^ 2 / 2) := by field_simp [hσ.ne']
            rw [neg_div, neg_div, hexp]; field_simp [hσ.ne']
          have hval1 : ∫ z : ℝ, z ^ 2 ∂N01 = 1 := by
            have hv := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
            rw [ProbabilityTheory.variance_eq_integral (measurable_id.aemeasurable)] at hv
            have hid : ∫ z : ℝ, id z ∂N01 = 0 := ProbabilityTheory.integral_id_gaussianReal
            rw [hid] at hv; simpa using hv
          have hchg : ∫ z : ℝ, (σ * z) ^ 2 ∂N01 = ∫ t : ℝ, t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v t := by
            rw [N01, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
              integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
                (Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
            have heq1 : ∫ z : ℝ, (ProbabilityTheory.gaussianPDF 0 1 z).toReal • (σ * z) ^ 2 =
                ∫ z : ℝ, σ * ((σ * z) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v (σ * z)) := by
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              dsimp only; rw [smul_eq_mul, ProbabilityTheory.gaussianPDF_def,
                ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z), ← hpdf_eq z]; ring
            rw [heq1, integral_const_mul, Measure.integral_comp_mul_left
              (fun t => t ^ 2 * ProbabilityTheory.gaussianPDFReal 0 v t) σ,
              abs_of_pos (inv_pos.2 hσ), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
          rw [← hchg]
          simp_rw [mul_pow]
          rw [integral_const_mul, hval1, mul_one]
        linarith
      linarith
    -- Combine: percM ≥ (σ^2 / 2) / (2 * 1) = (1 - B0) / (4 * c)
    rw [percM, (hmom_id 2 (Or.inl rfl) z0).2, le_div_iff₀ hZpos]
    have hIoi_le1 : ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w ≤ 1 := by
      rw [← ProbabilityTheory.integral_gaussianPDFReal_eq_one m0 hv_ne]
      exact setIntegral_le_integral (ProbabilityTheory.integrable_gaussianPDFReal m0 v)
        (Eventually.of_forall fun w => ProbabilityTheory.gaussianPDFReal_nonneg m0 v w)
    have hsqσ : σ ^ 2 = (1 - B0) / c := sq_sqrt (div_nonneg h1B0.le hc.le)
    have hfac_nn : 0 ≤ (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) := by positivity
    calc (1 - B0) / (4 * c) * percZ B0 θ z0
        ≤ (1 - B0) / (4 * c) * (2 * ((√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
            ∫ w in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal m0 v w)) :=
          mul_le_mul_of_nonneg_left hZ_le_two (by positivity)
      _ ≤ (1 - B0) / (4 * c) * (2 * ((√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) * 1)) := by
          gcongr
      _ = (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) * (σ ^ 2 / 2) := by rw [hsqσ]; field_simp [hc.ne']; ring
      _ ≤ (√c)⁻¹ * exp ((θ * B0 / c) * z0 ^ 2) *
            ∫ w in Set.Ioi (0 : ℝ), w ^ 2 * ProbabilityTheory.gaussianPDFReal m0 v w :=
          mul_le_mul_of_nonneg_left hnum_ge hfac_nn
  exact ⟨hc, fun z0 => (hmom_id 2 (Or.inl rfl) z0).1, fun z0 => (hmom_id 4 (Or.inr rfl) z0).1,
    hM_bd, hM2_bd, hlp_M, hlp_M2, hM_lo⟩

/-- Surjectivity of `θ ↦ percMean B0 θ` onto `(0, ∞)` for `B₀ ∈ [0, 1)`. -/
private lemma percMean_surj {B0 u : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hu : 0 < u) :
    ∃ θ : ℝ, θ < 1 / (2 * (1 - B0)) ∧ percMean B0 θ = u := by
  have h1B0 : 0 < 1 - B0 := by linarith [hB0.2]
  -- Continuity of percMean B0 on (-∞, 1/(2(1-B0)))
  have hcont_mean : ContinuousOn (percMean B0) (Set.Iio (1 / (2 * (1 - B0)))) := by
    intro θ0 hθ0
    have hθ0' : θ0 < 1 / (2 * (1 - B0)) := Set.mem_Iio.1 hθ0
    set θ_hi := (θ0 + 1 / (2 * (1 - B0))) / 2
    have hθ0_lt : θ0 < θ_hi := by simp only [θ_hi]; linarith
    have hθ_hi_lt : θ_hi < 1 / (2 * (1 - B0)) := by simp only [θ_hi]; linarith
    set c_hi := 1 - 2 * θ_hi * (1 - B0)
    have hc_hi : 0 < c_hi := (percM_props hB0 hθ_hi_lt).1
    have hcont_pt : ∀ z0 : ℝ, ContinuousAt (fun θ => percM B0 θ z0) θ0 := fun z0 => by
      have hcont_Z : ContinuousAt (fun θ => percZ B0 θ z0) θ0 := by
        refine MeasureTheory.continuousAt_of_dominated (bound := fun z1 =>
            exp (θ_hi * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) ?_ ?_ ((percZ_props hB0 hθ_hi_lt).2.1 z0) ?_
        · filter_upwards [Iio_mem_nhds hθ0_lt] with θ _
          exact (continuous_exp.comp (continuous_const.mul
            (((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).pow 2))).aestronglyMeasurable
        · filter_upwards [Iio_mem_nhds hθ0_lt] with θ hθ
          refine Eventually.of_forall fun z1 => ?_
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (Set.mem_Iio.1 hθ).le (sq_nonneg _))
        · refine Eventually.of_forall fun z1 => ?_
          exact (continuous_exp.comp (continuous_id.mul continuous_const)).continuousAt
      have hcont_num : ContinuousAt (fun θ => ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
          exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) θ0 := by
        refine MeasureTheory.continuousAt_of_dominated (bound := fun z1 =>
            (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
              exp (θ_hi * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2)) ?_ ?_ ((percM_props hB0 hθ_hi_lt).2.1 z0) ?_
        · filter_upwards [Iio_mem_nhds hθ0_lt] with θ _
          exact ((((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).pow 2).mul
            (continuous_exp.comp (continuous_const.mul
              (((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).pow 2)))).aestronglyMeasurable
        · filter_upwards [Iio_mem_nhds hθ0_lt] with θ hθ
          refine Eventually.of_forall fun z1 => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
          exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right (Set.mem_Iio.1 hθ).le (sq_nonneg _))) (sq_nonneg _)
        · refine Eventually.of_forall fun z1 => ?_
          exact (continuous_const.mul (continuous_exp.comp (continuous_id.mul continuous_const))).continuousAt
      have hZpos : percZ B0 θ0 z0 ≠ 0 := (lt_of_lt_of_le (PhiN_pos _) ((percZ_props hB0 hθ0').2.2.1 z0)).ne'
      exact hcont_num.div hcont_Z hZpos
    have hdom_int : Integrable (fun z0 : ℝ =>
        (16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01)) * ((B0 / c_hi ^ 2) * z0 ^ 2 + (1 - B0) / c_hi)) N01 :=
      ((integrable_N01_sq.const_mul _).add (integrable_const _)).const_mul _
    have hcont_at : ContinuousAt (percMean B0) θ0 := by
      refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hdom_int (Eventually.of_forall hcont_pt)
      · filter_upwards [Iio_mem_nhds hθ0_lt] with θ hθ
        exact ((percM_props hB0 (lt_trans (Set.mem_Iio.1 hθ) hθ_hi_lt)).2.2.2.2.2.1.integrable one_le_two).aestronglyMeasurable
      · filter_upwards [Iio_mem_nhds hθ0_lt] with θ hθ
        have hθ_lt : θ < 1 / (2 * (1 - B0)) := lt_trans (Set.mem_Iio.1 hθ) hθ_hi_lt
        have hc_ge : c_hi ≤ 1 - 2 * θ * (1 - B0) := by
          have : θ < θ_hi := Set.mem_Iio.1 hθ
          simp only [c_hi]; nlinarith
        refine Eventually.of_forall fun z0 => ?_
        have hbd := (percM_props hB0 hθ_lt).2.2.2.1 z0
        rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
        refine hbd.2.trans ?_
        have hC_nn : 0 ≤ 16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01) := by
          have : 0 ≤ ∫ z : ℝ, z ^ 2 ∂N01 := integral_nonneg fun _ => sq_nonneg _
          positivity
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_nn
        · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB0.1 (sq_pos_of_pos hc_hi) ?_) (sq_nonneg _)
          exact pow_le_pow_left₀ hc_hi.le hc_ge 2
        · exact div_le_div_of_nonneg_left h1B0.le hc_hi hc_ge
    exact hcont_at.continuousWithinAt
  -- Limit percMean B0 θ → 0 as θ → -∞
  have htend_bot : Tendsto (percMean B0) atBot (𝓝 0) := by
    have hdom_int : Integrable (fun z0 : ℝ =>
        (16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01)) * (B0 * z0 ^ 2 + (1 - B0))) N01 :=
      ((integrable_N01_sq.const_mul _).add (integrable_const _)).const_mul _
    have hpt_lim : ∀ z0 : ℝ, Tendsto (fun θ => percM B0 θ z0) atBot (𝓝 0) := fun z0 => by
      have hnum_lim : Tendsto (fun θ => ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
          exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) atBot (𝓝 0) := by
        have hbound_int : Integrable (fun z1 => (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) N01 := by
          have h1 := (percM_props hB0 (by positivity : (0 : ℝ) < 1 / (2 * (1 - B0)))).2.1 z0
          simpa using h1
        have hlim0 : Tendsto (fun θ => ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
            exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) atBot (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂N01)) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (bound := fun z1 => (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ?_ ?_ hbound_int ?_
          · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with θ _
            exact ((((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).pow 2).mul
              (continuous_exp.comp (continuous_const.mul
                (((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const).pow 2)))).aestronglyMeasurable
          · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with θ hθ
            refine Eventually.of_forall fun z1 => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
            exact mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hθ (sq_nonneg _)))
          · refine Eventually.of_forall fun z1 => ?_
            set y := (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2
            rcases eq_or_lt_of_le (sq_nonneg (max (√B0 * z0 + √(1 - B0) * z1) 0)) with hy | hy
            · have hy0 : y = 0 := hy.symm
              simp [hy0]
            · have h1 : Tendsto (fun θ : ℝ => θ * y) atBot atBot :=
                Filter.Tendsto.atBot_mul_const hy tendsto_id
              simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
        simpa using hlim0
      have hphi_pos : 0 < PhiN (-√(B0 / (1 - B0)) * z0) := PhiN_pos _
      refine squeeze_zero_norm' ?_ (by simpa [neg_mul] using hnum_lim.div_const (PhiN (-√(B0 / (1 - B0)) * z0)))
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with θ hθ
      have hθ_lt : θ < 1 / (2 * (1 - B0)) := lt_of_le_of_lt hθ (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg ((percM_props hB0 hθ_lt).2.2.2.1 z0).1]
      have hZ := (percZ_props hB0 hθ_lt).2.2.1 z0
      rw [neg_mul] at hZ
      exact div_le_div_of_nonneg_left (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le)
        (PhiN_pos _) hZ
    have hlim0 : Tendsto (percMean B0) atBot (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂N01)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun z0 => (16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01)) * (B0 * z0 ^ 2 + (1 - B0))) ?_ ?_ hdom_int
        (Eventually.of_forall hpt_lim)
      · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with θ hθ
        exact ((percM_props hB0 (lt_of_le_of_lt hθ (by positivity))).2.2.2.2.2.1.integrable one_le_two).aestronglyMeasurable
      · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with θ hθ
        have hθ_lt : θ < 1 / (2 * (1 - B0)) := lt_of_le_of_lt hθ (by positivity)
        have hc_ge1 : 1 ≤ 1 - 2 * θ * (1 - B0) := by nlinarith
        refine Eventually.of_forall fun z0 => ?_
        have hbd := (percM_props hB0 hθ_lt).2.2.2.1 z0
        rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
        refine hbd.2.trans ?_
        have hC_nn : 0 ≤ 16 * (1 + ∫ z : ℝ, z ^ 2 ∂N01) := by
          have : 0 ≤ ∫ z : ℝ, z ^ 2 ∂N01 := integral_nonneg fun _ => sq_nonneg _
          positivity
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_nn
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact div_le_self hB0.1 (one_le_pow₀ hc_ge1)
        · exact div_le_self h1B0.le hc_ge1
    simpa using hlim0
  -- Find θ_lo < 0 with percMean B0 θ_lo ≤ u
  obtain ⟨θ_lo, hθ_lo_lt, hθ_lo_neg⟩ :=
    ((htend_bot.eventually (Iio_mem_nhds hu)).and (Filter.eventually_lt_atBot (0 : ℝ))).exists
  -- Pick θ_hi ∈ (0, 1/(2(1-B0))) with u ≤ percMean B0 θ_hi
  set c_t := min (1 / 2) ((1 - B0) / (16 * u))
  have hc_t_pos : 0 < c_t := lt_min (by norm_num) (by positivity)
  have hc_t_lt1 : c_t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set θ_hi := (1 - c_t) / (2 * (1 - B0))
  have hθ_hi_pos : 0 < θ_hi := div_pos (by linarith) (by positivity)
  have hθ_hi_lt : θ_hi < 1 / (2 * (1 - B0)) := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hc_hi_eq : 1 - 2 * θ_hi * (1 - B0) = c_t := by simp only [θ_hi]; field_simp [h1B0.ne']; ring
  have hθ_hi_ge : u ≤ percMean B0 θ_hi := by
    have hpm := percM_props hB0 hθ_hi_lt
    have h1 : ∫ z0 in Set.Ioi (0 : ℝ), percM B0 θ_hi z0 ∂N01 ≤ percMean B0 θ_hi :=
      setIntegral_le_integral (hpm.2.2.2.2.2.1.integrable one_le_two) (Eventually.of_forall fun z0 => (hpm.2.2.2.1 z0).1)
    have h2 : ∫ _z0 in Set.Ioi (0 : ℝ), ((1 - B0) / (4 * c_t)) ∂N01 ≤ ∫ z0 in Set.Ioi (0 : ℝ), percM B0 θ_hi z0 ∂N01 := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        (hpm.2.2.2.2.2.1.integrable one_le_two).integrableOn measurableSet_Ioi fun z0 hz0 => ?_
      rw [← hc_hi_eq]
      exact hpm.2.2.2.2.2.2.2 hθ_hi_pos z0 (Set.mem_Ioi.1 hz0).le
    have hmeas_Ioi : N01.real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
      have h1' : N01.real (Set.Ioi (0 : ℝ)) = 1 - PhiN 0 := by
        rw [PhiN, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
      rw [h1', PhiN_zero]; norm_num
    rw [setIntegral_const, smul_eq_mul, hmeas_Ioi] at h2
    have h3 : u ≤ 1 / 2 * ((1 - B0) / (4 * c_t)) := by
      have hc_le : c_t ≤ (1 - B0) / (16 * u) := min_le_right _ _
      have hmul : 16 * u * c_t ≤ 1 - B0 := by
        have := mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 16 * u)
        rwa [mul_div_cancel₀ _ (by positivity : (16 * u : ℝ) ≠ 0)] at this
      rw [le_iff_lt_or_eq]; left
      rw [show 1 / 2 * ((1 - B0) / (4 * c_t)) = (1 - B0) / (8 * c_t) by ring, lt_div_iff₀ (by positivity)]
      nlinarith
    exact h3.trans (h2.trans h1)
  have hsub : Set.Icc θ_lo θ_hi ⊆ Set.Iio (1 / (2 * (1 - B0))) := fun θ hθ =>
    lt_of_le_of_lt hθ.2 hθ_hi_lt
  have hmem : u ∈ Set.Icc (percMean B0 θ_lo) (percMean B0 θ_hi) := ⟨hθ_lo_lt.le, hθ_hi_ge⟩
  obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc (by linarith : θ_lo ≤ θ_hi) (hcont_mean.mono hsub) hmem
  exact ⟨θ, hsub hθ_Icc, hθ_eq⟩

/-- `A ≤ t A² + (4t)⁻¹` for `t > 0`. -/
private lemma young_aux {t A : ℝ} (ht : 0 < t) : A ≤ t * A ^ 2 + (4 * t)⁻¹ := by
  have h4 : 0 < 4 * t := by positivity
  have h : t * A ^ 2 + (4 * t)⁻¹ - A = (2 * t * A - 1) ^ 2 / (4 * t) := by field_simp; ring
  have : 0 ≤ (2 * t * A - 1) ^ 2 / (4 * t) := div_nonneg (sq_nonneg _) h4.le
  linarith

/-- Product-measure variance bound for independent tilted 1D densities `wi i` on `N01`. -/
private lemma tilted_var_le {m : ℕ} (hm : 0 < m) (Y wi : Fin m → ℝ → ℝ) (mi vi : Fin m → ℝ)
    (hwi_int : ∀ i, Integrable (wi i) N01)
    (hwi_one : ∀ i, ∫ x, wi i x ∂N01 = 1)
    (hYwi_int : ∀ i, Integrable (fun x => (Y i x - mi i) * wi i x) N01)
    (hYwi_mean : ∀ i, ∫ x, (Y i x - mi i) * wi i x ∂N01 = 0)
    (hY2wi_int : ∀ i, Integrable (fun x => (Y i x - mi i) ^ 2 * wi i x) N01)
    (hY2wi_le : ∀ i, ∫ x, (Y i x - mi i) ^ 2 * wi i x ∂N01 ≤ vi i) :
    let w : (Fin m → ℝ) → ℝ := fun h1 => ∏ i : Fin m, wi i (h1 i)
    let U : (Fin m → ℝ) → ℝ := fun h1 => (m : ℝ)⁻¹ * ∑ i : Fin m, Y i (h1 i)
    let mbar : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, mi i
    Integrable (fun h1 => (U h1 - mbar) ^ 2 * w h1) (gaussV 1) ∧
    ∫ h1 : Fin m → ℝ, (U h1 - mbar) ^ 2 * w h1 ∂gaussV 1 ≤ ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, vi i := by
  intro w U mbar
  have hexp : ∀ h1 : Fin m → ℝ, (U h1 - mbar) ^ 2 * w h1 =
      ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ((Y i (h1 i) - mi i) * (Y j (h1 j) - mi j) * w h1) := fun h1 => by
    have hdiff : U h1 - mbar = (m : ℝ)⁻¹ * ∑ i : Fin m, (Y i (h1 i) - mi i) := by
      simp only [U, mbar]; rw [← mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, mul_pow, inv_pow, _root_.sq (∑ i : Fin m, (Y i (h1 i) - mi i)), Finset.sum_mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  have hprod_eq_diag : ∀ (i : Fin m) (h1 : Fin m → ℝ),
      (Y i (h1 i) - mi i) * (Y i (h1 i) - mi i) * w h1 =
      ∏ k : Fin m, if k = i then (Y i (h1 k) - mi i) ^ 2 * wi i (h1 k) else wi k (h1 k) := fun i h1 => by
    simp only [w]
    have hrest : ∏ k ∈ Finset.univ.erase i, (if k = i then (Y i (h1 k) - mi i) ^ 2 * wi i (h1 k) else wi k (h1 k)) =
        ∏ k ∈ Finset.univ.erase i, wi k (h1 k) :=
      Finset.prod_congr rfl fun k hk => by simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [ite_eq_left rfl, hrest]; ring
  have hprod_eq_off : ∀ {i j : Fin m}, j ≠ i → ∀ (h1 : Fin m → ℝ),
      (Y i (h1 i) - mi i) * (Y j (h1 j) - mi j) * w h1 =
      ∏ k : Fin m, if k = i then (Y i (h1 k) - mi i) * wi i (h1 k)
        else if k = j then (Y j (h1 k) - mi j) * wi j (h1 k) else wi k (h1 k) := fun {i j} hji h1 => by
    simp only [w]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then (Y i (h1 k) - mi i) * wi i (h1 k)
          else if k = j then (Y j (h1 k) - mi j) * wi j (h1 k) else wi k (h1 k)) =
        ∏ k ∈ (Finset.univ.erase i).erase j, wi k (h1 k) :=
      Finset.prod_congr rfl fun k hk => by
        have h2 : k ≠ j := (Finset.mem_erase.1 hk).1
        have h1' : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [h1', h2]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
    conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem]
    rw [ite_eq_left rfl, ite_eq_right hji, ite_eq_left rfl, hrest]; ring
  have hint_ij : ∀ i j : Fin m, Integrable (fun h1 : Fin m → ℝ =>
      (Y i (h1 i) - mi i) * (Y j (h1 j) - mi j) * w h1) (gaussV 1) := fun i j => by
    by_cases hij : j = i
    · subst hij
      refine (integrable_pi_prod (f := fun k x => if k = j then (Y j x - mi j) ^ 2 * wi j x else wi k x)
        fun k => ?_).congr (Eventually.of_forall fun h1 => (hprod_eq_diag j h1).symm)
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; exact hY2wi_int k
      · simp only [hkj, ↓reduceIte]; exact hwi_int k
    · refine (integrable_pi_prod (f := fun k x => if k = i then (Y i x - mi i) * wi i x
          else if k = j then (Y j x - mi j) * wi j x else wi k x)
        fun k => ?_).congr (Eventually.of_forall fun h1 => (hprod_eq_off hij h1).symm)
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]; exact hYwi_int k
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte]; exact hYwi_int k
        · simp only [hki, hkj, ↓reduceIte]; exact hwi_int k
  have hint_all : Integrable (fun h1 : Fin m → ℝ => (U h1 - mbar) ^ 2 * w h1) (gaussV 1) :=
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j).const_mul _).congr
      (Eventually.of_forall fun h1 => (hexp h1).symm)
  refine ⟨hint_all, ?_⟩
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
  have hterm : ∀ i : Fin m, ∫ h1 : Fin m → ℝ, ∑ j : Fin m,
      (Y i (h1 i) - mi i) * (Y j (h1 j) - mi j) * w h1 ∂gaussV 1 ≤ vi i := fun i => by
    rw [integral_finsetSum _ fun j _ => hint_ij i j, Finset.sum_eq_single i]
    · simp_rw [hprod_eq_diag i]
      rw [gaussV, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun k x => if k = i then (Y i x - mi i) ^ 2 * wi i x else wi k x),
        Finset.prod_eq_single i]
      · simp only [↓reduceIte]; exact hY2wi_le i
      · intro k _ hki; simp only [hki, ↓reduceIte]; exact hwi_one k
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hji
      simp_rw [hprod_eq_off hji]
      rw [gaussV, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun k x => if k = i then (Y i x - mi i) * wi i x
          else if k = j then (Y j x - mi j) * wi j x else wi k x)]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte, hYwi_mean i]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)

set_option maxHeartbeats 1600000 in
/-- Tilted-measure upper bound on `Kn0`: `limsup_j Kn0 (n j) B0 κ ≤ kPerc B0 κ`. -/
private lemma limsup_Kn0_le_kPerc {n : ℕ → ℕ} (hn_pos : ∀ j, 0 < n j) (hn_top : Tendsto n atTop atTop)
    {B0 κ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) :
    limsup (fun j => Kn0 (n j) B0 κ) atTop ≤ kPerc B0 κ := by
  have hIB := IB_props hB0
  have hKn0_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => Kn0 (n j) B0 κ) := by
    refine ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
    unfold Kn0
    have hhi := (log_Kn0_props (hn_pos j) hB0 hκ).2.2
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 (Nat.cast_nonneg _))) (integral_nonpos hhi)
  refine le_csInf ⟨_, 0, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ x := Set.mem_Ici.1 hx
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [mul_zero, zero_pow two_ne_zero, zero_add, hIB.2.2.1]
    exact limsup_le_of_le hKn0_bdd_ge.isCoboundedUnder_le (Eventually.of_forall fun j => Kn0_le_e1 (hn_pos j) hB0 hκ)
  · set u := x ^ 2
    have hu : 0 < u := sq_pos_of_pos hx_pos
    obtain ⟨θ, hθ_lt, hθ_mean⟩ := percMean_surj hB0 hu
    have hIB_ge : θ * u - LamB B0 θ ≤ IB B0 u :=
      le_csSup (hIB.1 u hu.le) ⟨θ, Set.mem_Iio.2 hθ_lt, rfl⟩
    have hpm := percM_props hB0 hθ_lt
    have hpz := percZ_props hB0 hθ_lt
    set V0 := ∫ z0, percM2 B0 θ z0 ∂N01
    have hV0_nn : 0 ≤ V0 := integral_nonneg fun z0 => (hpm.2.2.2.2.1 z0).1
    -- For every δ > 0, show limsup Kn0 ≤ κ * √(u + δ) + (θ * u - LamB B0 θ) + |θ| * δ
    have hdelta : ∀ δ > 0, limsup (fun j => Kn0 (n j) B0 κ) atTop ≤
        κ * √(u + δ) + (θ * u - LamB B0 θ) + |θ| * δ := by
      intro δ hδ
      set Cc := max (-(κ * √(u + δ) + θ * u + |θ| * δ)) 0
      have hCc_nn : 0 ≤ Cc := le_max_right _ _
      set ψ : ℝ → ℝ := fun z => Cc + |log (PhiN (-√(B0 / (1 - B0)) * z))| + |percLam B0 θ z|
      have hψ_lp : MemLp ψ 2 N01 :=
        ((memLp_const Cc).add (memLp_log_PhiN_mul (-√(B0 / (1 - B0)))).abs).add hpz.2.2.2.2.abs
      have hψ_sq_int : Integrable (fun z => (ψ z) ^ 2) N01 :=
        (MeasureTheory.memLp_two_iff_integrable_sq hψ_lp.aestronglyMeasurable).1 hψ_lp
      set Cψ := ∫ z, (ψ z) ^ 2 ∂N01
      have hCψ_nn : 0 ≤ Cψ := integral_nonneg fun _ => sq_nonneg _
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set t := ε / (2 * (Cψ + 1))
      have ht_pos : 0 < t := by positivity
      have hbound_m : ∀ m : ℕ, 0 < m → 4 * (V0 + 1) / ((m : ℝ) * (δ / 2) ^ 2) ≤ 1 / 2 →
          Kn0 m B0 κ ≤ κ * √(u + δ) + (θ * u - LamB B0 θ) + |θ| * δ + log 2 / (m : ℝ) + t * Cψ +
            (4 * t)⁻¹ * ((2 / δ) * (∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u| ∂gaussV 1) +
              (∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) - V0| ∂gaussV 1)) := by
        intro m hm hcheb_m
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
        set Em : Set (Fin m → ℝ) :=
          {h0 | |(m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u| ≤ δ / 2 ∧
                (m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) ≤ V0 + 1}
        have hgood : ∀ h0 ∈ Em,
            -(m : ℝ)⁻¹ * log (∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) *
              √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) ≤
            κ * √(u + δ) + θ * u + |θ| * δ - (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 θ (h0 i)) + log 2 / (m : ℝ) := by
          intro h0 h0_Em
          set Y : Fin m → ℝ → ℝ := fun i x => (max (√B0 * h0 i + √(1 - B0) * x) 0) ^ 2
          set wi : Fin m → ℝ → ℝ := fun i x => exp (θ * Y i x) / percZ B0 θ (h0 i)
          set w : (Fin m → ℝ) → ℝ := fun h1 => ∏ i : Fin m, wi i (h1 i)
          set U : (Fin m → ℝ) → ℝ := fun h1 => (m : ℝ)⁻¹ * ∑ i : Fin m, Y i (h1 i)
          set mbar := (m : ℝ)⁻¹ * ∑ i : Fin m, percM B0 θ (h0 i)
          have hZi_pos : ∀ i : Fin m, 0 < percZ B0 θ (h0 i) := fun i =>
            lt_of_lt_of_le (PhiN_pos _) (hpz.2.2.1 (h0 i))
          have hwi_int : ∀ i : Fin m, Integrable (wi i) N01 := fun i =>
            (hpz.2.1 (h0 i)).div_const _
          have hwi_one : ∀ i : Fin m, ∫ x, wi i x ∂N01 = 1 := fun i => by
            simp only [wi]; rw [integral_div]; exact div_self (hZi_pos i).ne'
          have hYwi_int : ∀ i : Fin m, Integrable (fun x => (Y i x - percM B0 θ (h0 i)) * wi i x) N01 := fun i => by
            have h1 : Integrable (fun x => Y i x * wi i x) N01 :=
              ((hpm.2.1 (h0 i)).div_const (percZ B0 θ (h0 i))).congr (Eventually.of_forall fun x => by simp only [Y, wi]; ring)
            exact (h1.sub ((hwi_int i).const_mul _)).congr
              (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
          have hwi_mean : ∀ i : Fin m, ∫ x, (Y i x - percM B0 θ (h0 i)) * wi i x ∂N01 = 0 := fun i => by
            have h1 : Integrable (fun x => Y i x * wi i x) N01 :=
              ((hpm.2.1 (h0 i)).div_const (percZ B0 θ (h0 i))).congr (Eventually.of_forall fun x => by simp only [Y, wi]; ring)
            have h2 : Integrable (fun x => percM B0 θ (h0 i) * wi i x) N01 := (hwi_int i).const_mul _
            have hsub : (fun x => (Y i x - percM B0 θ (h0 i)) * wi i x) =
                fun x => Y i x * wi i x - percM B0 θ (h0 i) * wi i x := by ext x; ring
            rw [hsub, integral_sub h1 h2, integral_const_mul, hwi_one i, mul_one]
            have hnum : ∫ x, Y i x * wi i x ∂N01 = percM B0 θ (h0 i) := by
              have heq : (fun x => Y i x * wi i x) = fun x => (Y i x * exp (θ * Y i x)) / percZ B0 θ (h0 i) := by
                ext x; simp only [wi]; ring
              rw [heq, integral_div]; rfl
            rw [hnum, sub_self]
          have hwi_var_int : ∀ i : Fin m, Integrable (fun x => (Y i x - percM B0 θ (h0 i)) ^ 2 * wi i x) N01 := fun i => by
            have h1 : Integrable (fun x => (Y i x) ^ 2 * wi i x) N01 :=
              ((hpm.2.2.1 (h0 i)).div_const (percZ B0 θ (h0 i))).congr (Eventually.of_forall fun x => by simp only [Y, wi]; ring)
            have h2 : Integrable (fun x => Y i x * wi i x) N01 :=
              ((hpm.2.1 (h0 i)).div_const (percZ B0 θ (h0 i))).congr (Eventually.of_forall fun x => by simp only [Y, wi]; ring)
            have heq : (fun x => (Y i x - percM B0 θ (h0 i)) ^ 2 * wi i x) =
                fun x => (Y i x) ^ 2 * wi i x - 2 * percM B0 θ (h0 i) * (Y i x * wi i x) +
                  (percM B0 θ (h0 i)) ^ 2 * wi i x := by ext x; ring
            rw [heq]
            exact (h1.sub (h2.const_mul _)).add ((hwi_int i).const_mul _)
          have hwi_var_le : ∀ i : Fin m, ∫ x, (Y i x - percM B0 θ (h0 i)) ^ 2 * wi i x ∂N01 ≤ percM2 B0 θ (h0 i) := fun i => by
            have h1 : Integrable (fun x => (Y i x) ^ 2 * wi i x) N01 :=
              ((hpm.2.2.1 (h0 i)).div_const (percZ B0 θ (h0 i))).congr (Eventually.of_forall fun x => by simp only [Y, wi]; ring)
            have h2 : Integrable (fun x => Y i x * wi i x) N01 :=
              ((hpm.2.1 (h0 i)).div_const (percZ B0 θ (h0 i))).congr (Eventually.of_forall fun x => by simp only [Y, wi]; ring)
            have heq : (fun x => (Y i x - percM B0 θ (h0 i)) ^ 2 * wi i x) =
                fun x => (Y i x) ^ 2 * wi i x - 2 * percM B0 θ (h0 i) * (Y i x * wi i x) +
                  (percM B0 θ (h0 i)) ^ 2 * wi i x := by ext x; ring
            have h12 : Integrable (fun x => (Y i x) ^ 2 * wi i x - 2 * percM B0 θ (h0 i) * (Y i x * wi i x)) N01 :=
              h1.sub (h2.const_mul _)
            have h3 : Integrable (fun x => (percM B0 θ (h0 i)) ^ 2 * wi i x) N01 := (hwi_int i).const_mul _
            rw [heq, integral_add h12 h3, integral_sub h1 (h2.const_mul _), integral_const_mul, integral_const_mul,
              hwi_one i, mul_one]
            have hnum1 : ∫ x, Y i x * wi i x ∂N01 = percM B0 θ (h0 i) := by
              have heq' : (fun x => Y i x * wi i x) = fun x => (Y i x * exp (θ * Y i x)) / percZ B0 θ (h0 i) := by
                ext x; simp only [wi]; ring
              rw [heq', integral_div]; rfl
            have hnum2 : ∫ x, (Y i x) ^ 2 * wi i x ∂N01 = percM2 B0 θ (h0 i) := by
              have heq' : (fun x => (Y i x) ^ 2 * wi i x) =
                  fun x => ((max (√B0 * h0 i + √(1 - B0) * x) 0) ^ 4 * exp (θ * Y i x)) / percZ B0 θ (h0 i) := by
                ext x; simp only [Y, wi]; ring
              rw [heq', integral_div]; rfl
            rw [hnum1, hnum2]
            nlinarith [sq_nonneg (percM B0 θ (h0 i))]
          have htv := tilted_var_le hm Y wi (fun i => percM B0 θ (h0 i)) (fun i => percM2 B0 θ (h0 i))
            hwi_int hwi_one hYwi_int hwi_mean hwi_var_int hwi_var_le
          have hvar_int : Integrable (fun h1 : Fin m → ℝ => (U h1 - mbar) ^ 2 * w h1) (gaussV 1) := htv.1
          have hvar_U : ∫ h1 : Fin m → ℝ, (U h1 - mbar) ^ 2 * w h1 ∂gaussV 1 ≤ (V0 + 1) / (m : ℝ) := by
            have h2 : ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, percM2 B0 θ (h0 i) =
                (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, percM2 B0 θ (h0 i)) := by ring
            have hm2_le : ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, percM2 B0 θ (h0 i) ≤ (V0 + 1) / (m : ℝ) := by
              rw [h2, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left h0_Em.2 (inv_nonneg.2 hm0.le)
            exact htv.2.trans hm2_le
          -- Good h1 event G = {|U h1 - u| ≤ δ} has w-mass ≥ 1/2
          set G : Set (Fin m → ℝ) := {h1 | |U h1 - u| ≤ δ}
          have hG_meas : MeasurableSet G := by
            have hU_cont : Continuous U := by simp only [U, Y]; fun_prop
            exact measurableSet_le ((hU_cont.sub continuous_const).abs.measurable) measurable_const
          have hw_int : Integrable w (gaussV 1) := integrable_pi_prod hwi_int
          have hw_tot : ∫ h1 : Fin m → ℝ, w h1 ∂gaussV 1 = 1 := by
            rw [gaussV, MeasureTheory.integral_fintype_prod_eq_prod (f := wi)]
            simp [hwi_one]
          have hw_G_ge : 1 / 2 ≤ ∫ h1 in G, w h1 ∂gaussV 1 := by
            have hGc_le : ∫ h1 in Gᶜ, w h1 ∂gaussV 1 ≤ 1 / 2 := by
              have hmarkov : ∫ h1 in Gᶜ, w h1 ∂gaussV 1 ≤
                  (4 / δ ^ 2) * ∫ h1 : Fin m → ℝ, (U h1 - mbar) ^ 2 * w h1 ∂gaussV 1 := by
                rw [← MeasureTheory.integral_indicator hG_meas.compl, ← integral_const_mul]
                refine integral_mono (hw_int.indicator hG_meas.compl) (hvar_int.const_mul _) fun h1 => ?_
                have hw_nn : 0 ≤ w h1 := Finset.prod_nonneg fun i _ => div_nonneg (exp_pos _).le (hZi_pos i).le
                by_cases h1G : h1 ∈ Gᶜ
                · rw [Set.indicator_of_mem h1G]
                  have hgt : δ < |U h1 - u| := by simpa [G] using h1G
                  have hdiff_ge : δ / 2 ≤ |U h1 - mbar| := by
                    have htri : |U h1 - u| ≤ |U h1 - mbar| + |mbar - u| := by
                      have : U h1 - u = (U h1 - mbar) + (mbar - u) := by ring
                      rw [this]; exact abs_add_le _ _
                    linarith [h0_Em.1]
                  have hsq_ge : (δ / 2) ^ 2 ≤ (U h1 - mbar) ^ 2 := by
                    rw [← sq_abs (U h1 - mbar)]
                    exact pow_le_pow_left₀ (by positivity) hdiff_ge 2
                  have h1_le : 1 ≤ (4 / δ ^ 2) * (U h1 - mbar) ^ 2 := by
                    have h4 : (4 / δ ^ 2) * (δ / 2) ^ 2 = 1 := by field_simp [hδ.ne']; ring
                    calc (1 : ℝ) = (4 / δ ^ 2) * (δ / 2) ^ 2 := h4.symm
                      _ ≤ (4 / δ ^ 2) * (U h1 - mbar) ^ 2 := mul_le_mul_of_nonneg_left hsq_ge (by positivity)
                  calc w h1 = 1 * w h1 := (one_mul _).symm
                    _ ≤ ((4 / δ ^ 2) * (U h1 - mbar) ^ 2) * w h1 := mul_le_mul_of_nonneg_right h1_le hw_nn
                    _ = (4 / δ ^ 2) * ((U h1 - mbar) ^ 2 * w h1) := by ring
                · rw [Set.indicator_of_notMem h1G]
                  exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hw_nn)
              have h2 : (4 / δ ^ 2) * ((V0 + 1) / (m : ℝ)) = 4 * (V0 + 1) / ((m : ℝ) * (δ / 2) ^ 2) / 4 := by
                field_simp [hδ.ne', hm0.ne']; ring
              have h3 := hmarkov.trans (mul_le_mul_of_nonneg_left hvar_U (by positivity))
              have h4 : (4 / δ ^ 2) * ((V0 + 1) / (m : ℝ)) ≤ 4 * (V0 + 1) / ((m : ℝ) * (δ / 2) ^ 2) := by
                rw [h2]; linarith [show 0 ≤ 4 * (V0 + 1) / ((m : ℝ) * (δ / 2) ^ 2) by positivity]
              linarith
            have hadd := integral_add_compl hG_meas hw_int
            rw [hw_tot] at hadd
            linarith
          -- Change of measure on G
          have hZ_ge : exp (-(m : ℝ) * (κ * √(u + δ) + θ * u + |θ| * δ) + ∑ i : Fin m, percLam B0 θ (h0 i)) * (1 / 2) ≤
              ∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) *
                √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 := by
            have hint_lhs : Integrable (fun h1 : Fin m → ℝ =>
                exp (-κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2))) (gaussV 1) :=
              (integrable_const 1).mono' (continuous_exp.comp (continuous_const.mul (continuous_sqrt.comp
                (continuous_finsetSum _ fun i _ => ((continuous_const.add (continuous_const.mul (continuous_apply i))).max continuous_const).pow 2)))).aestronglyMeasurable
                (Eventually.of_forall fun h1 => by
                  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
                  exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (sqrt_nonneg _)) (sqrt_nonneg _)))
            have h1 : ∫ h1 in G, exp (-κ * √(m : ℝ) *
                √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 ≤
                ∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) *
                  √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 :=
              setIntegral_le_integral hint_lhs (Eventually.of_forall fun _ => (exp_pos _).le)
            have h2 : exp (-(m : ℝ) * (κ * √(u + δ) + θ * u + |θ| * δ) + ∑ i : Fin m, percLam B0 θ (h0 i)) *
                (∫ h1 in G, w h1 ∂gaussV 1) ≤
                ∫ h1 in G, exp (-κ * √(m : ℝ) *
                  √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1 := by
              rw [← integral_const_mul]
              refine setIntegral_mono_on (hw_int.const_mul _).integrableOn hint_lhs.integrableOn hG_meas fun h1 h1G => ?_
              have hw_eq : w h1 = exp ((m : ℝ) * (θ * U h1) - ∑ i : Fin m, percLam B0 θ (h0 i)) := by
                simp only [w, wi, Finset.prod_div_distrib, ← exp_sum, percLam]
                have hprod_Z : ∏ i : Fin m, percZ B0 θ (h0 i) = exp (∑ i : Fin m, log (percZ B0 θ (h0 i))) := by
                  rw [exp_sum]; exact Finset.prod_congr rfl fun i _ => (exp_log (hZi_pos i)).symm
                rw [hprod_Z, ← exp_sub]
                congr 1
                have hsum : ∑ i : Fin m, θ * Y i (h1 i) = (m : ℝ) * (θ * U h1) := by
                  rw [← Finset.mul_sum]; simp only [U]; field_simp [hm0.ne']
                rw [hsum]
              rw [hw_eq, ← exp_add]
              refine exp_le_exp.2 ?_
              have hU_eq : κ * √(m : ℝ) * √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2) =
                  (m : ℝ) * (κ * √(U h1)) := by
                simp only [U, Y]
                rw [sqrt_mul (inv_nonneg.2 hm0.le), sqrt_inv]
                field_simp [(sqrt_pos.2 hm0).ne']
                rw [sq_sqrt hm0.le, mul_comm]
              have hU_le : U h1 ≤ u + δ := by linarith [(abs_le.1 (show |U h1 - u| ≤ δ from h1G)).2]
              have hsq_le : √(U h1) ≤ √(u + δ) := sqrt_le_sqrt hU_le
              have hθ_le : θ * U h1 ≤ θ * u + |θ| * δ := by
                have hdiff : |θ * (U h1 - u)| ≤ |θ| * δ := by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1G (abs_nonneg _)
                linarith [(abs_le.1 hdiff).2]
              nlinarith [mul_pos hm0 hκ]
            exact (mul_le_mul_of_nonneg_left hw_G_ge (exp_pos _).le).trans (h2.trans h1)
          have hlog := log_le_log (mul_pos (exp_pos _) (by norm_num)) hZ_ge
          rw [log_mul (exp_pos _).ne' (by norm_num), log_exp, one_div, log_inv] at hlog
          have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (inv_nonneg.2 hm0.le)
          have halg : (m : ℝ)⁻¹ * -(-(m : ℝ) * (κ * √(u + δ) + θ * u + |θ| * δ) +
              ∑ i : Fin m, percLam B0 θ (h0 i) + -log 2) =
              κ * √(u + δ) + θ * u + |θ| * δ - (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 θ (h0 i)) + log 2 / (m : ℝ) := by
            field_simp [hm0.ne']; ring
          linarith
        -- Combine good h0 ∈ Em and bad h0 ∈ Emᶜ using a * 1_{Emᶜ} ≤ t * a^2 + (4*t)⁻¹ * 1_{Emᶜ}
        have hEm_meas : MeasurableSet Em := by
          have hm1 : Measurable (fun h0 : Fin m → ℝ => |(m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u|) := by
            have hM_meas : Measurable (percM B0 θ) := by
              have hmeas_Z : Measurable (percZ B0 θ) := by
                unfold percZ
                exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
                  (continuous_exp.comp (continuous_const.mul
                    (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2))).stronglyMeasurable)
              have hmeas_num : Measurable (fun z0 => ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2 *
                  exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) :=
                StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
                  (((((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const).pow 2).mul
                    (continuous_exp.comp (continuous_const.mul
                      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2)))).stronglyMeasurable)
              exact hmeas_num.div hmeas_Z
            exact (((Finset.measurable_sum Finset.univ fun i _ => hM_meas.comp (measurable_pi_apply i)).const_mul _).sub measurable_const).abs
          have hm2 : Measurable (fun h0 : Fin m → ℝ => (m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i))) := by
            have hM2_meas : Measurable (percM2 B0 θ) := by
              have hmeas_Z : Measurable (percZ B0 θ) := by
                unfold percZ
                exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
                  (continuous_exp.comp (continuous_const.mul
                    (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2))).stronglyMeasurable)
              have hmeas_num : Measurable (fun z0 => ∫ z1, (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 4 *
                  exp (θ * (max (√B0 * z0 + √(1 - B0) * z1) 0) ^ 2) ∂N01) :=
                StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
                  (((((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const).pow 4).mul
                    (continuous_exp.comp (continuous_const.mul
                      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).max continuous_const |>.pow 2)))).stronglyMeasurable)
              exact hmeas_num.div hmeas_Z
            exact (Finset.measurable_sum Finset.univ fun i _ => hM2_meas.comp (measurable_pi_apply i)).const_mul _
          exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)
        have hpt_all : ∀ h0 : Fin m → ℝ,
            -(m : ℝ)⁻¹ * log (∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) *
              √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) ≤
            (κ * √(u + δ) + θ * u + |θ| * δ + log 2 / (m : ℝ)) -
              (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 θ (h0 i)) +
              t * ((m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2) +
              (4 * t)⁻¹ * Emᶜ.indicator (fun _ => (1 : ℝ)) h0 := fun h0 => by
          have ht_nn : 0 ≤ t * ((m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2) :=
            mul_nonneg ht_pos.le (mul_nonneg (inv_nonneg.2 hm0.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          by_cases h0E : h0 ∈ Em
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h0E), mul_zero, add_zero]
            linarith [hgood h0 h0E]
          · rw [Set.indicator_of_mem h0E, mul_one]
            have hbad := (log_Kn0_props hm hB0 hκ).2.1 h0
            have hbad' : -(m : ℝ)⁻¹ * log (∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) *
                √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1) ≤
                (m : ℝ)⁻¹ * ∑ i : Fin m, |log (PhiN (-√(B0 / (1 - B0)) * h0 i))| := by
              have h1 := mul_le_mul_of_nonpos_left hbad (neg_nonpos.2 (inv_nonneg.2 hm0.le))
              have h2 : -(m : ℝ)⁻¹ * ∑ i : Fin m, log (PhiN (-√(B0 / (1 - B0)) * h0 i)) ≤
                  (m : ℝ)⁻¹ * ∑ i : Fin m, |log (PhiN (-√(B0 / (1 - B0)) * h0 i))| := by
                rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.2 hm0.le)
                exact neg_le_abs _
              exact h1.trans h2
            set A := (m : ℝ)⁻¹ * ∑ i : Fin m, ψ (h0 i)
            have hA_le_sq : A ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2 := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ)) (fun i => ψ (h0 i))
              simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
              simp only [A]
              rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ (sq_pos_of_pos hm0) hm0]
              nlinarith
            have hyoung : A ≤ t * A ^ 2 + (4 * t)⁻¹ := young_aux ht_pos
            have hA_ge : (m : ℝ)⁻¹ * ∑ i : Fin m, |log (PhiN (-√(B0 / (1 - B0)) * h0 i))| +
                (m : ℝ)⁻¹ * ∑ i : Fin m, percLam B0 θ (h0 i) -
                (κ * √(u + δ) + θ * u + |θ| * δ + log 2 / (m : ℝ)) ≤ A := by
              have hsumA : A = Cc + (m : ℝ)⁻¹ * ∑ i : Fin m, |log (PhiN (-√(B0 / (1 - B0)) * h0 i))| +
                  (m : ℝ)⁻¹ * ∑ i : Fin m, |percLam B0 θ (h0 i)| := by
                simp only [A, ψ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_add]
                rw [← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
              have hlam_le : (m : ℝ)⁻¹ * ∑ i : Fin m, percLam B0 θ (h0 i) ≤
                  (m : ℝ)⁻¹ * ∑ i : Fin m, |percLam B0 θ (h0 i)| :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_abs_self _) (inv_nonneg.2 hm0.le)
              have hCc_ge : -(κ * √(u + δ) + θ * u + |θ| * δ) ≤ Cc := le_max_left _ _
              have hlog2_nn : 0 ≤ log 2 / (m : ℝ) := div_nonneg (log_nonneg one_le_two) hm0.le
              linarith
            have : t * A ^ 2 ≤ t * ((m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2) :=
              mul_le_mul_of_nonneg_left hA_le_sq ht_pos.le
            linarith
        -- Integrate hpt_all over h0 ∂gaussV 1
        have hlam_i : ∀ i : Fin m, Integrable (fun h0 : Fin m → ℝ => percLam B0 θ (h0 i)) (gaussV 1) := fun i =>
          (MeasureTheory.measurePreserving_eval (fun _ : Fin m => N01) i).integrable_comp_of_integrable
            (hpz.2.2.2.2.integrable one_le_two)
        have hψ2_i : ∀ i : Fin m, Integrable (fun h0 : Fin m → ℝ => (ψ (h0 i)) ^ 2) (gaussV 1) := fun i => by
          have h := (MeasureTheory.measurePreserving_eval (fun _ : Fin m => N01) i).integrable_comp_of_integrable
            (g := fun z => (ψ z) ^ 2) hψ_sq_int
          exact h
        have hint_lam_avg : Integrable (fun h0 : Fin m → ℝ => (m : ℝ)⁻¹ * ∑ i : Fin m, percLam B0 θ (h0 i)) (gaussV 1) :=
          (integrable_finsetSum _ fun i _ => hlam_i i).const_mul _
        have hint_ψ2_avg : Integrable (fun h0 : Fin m → ℝ => t * ((m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2)) (gaussV 1) :=
          ((integrable_finsetSum _ fun i _ => hψ2_i i).const_mul _).const_mul _
        have hc1 : Integrable (fun _ : Fin m → ℝ => (1 : ℝ)) (gaussV 1) := integrable_const 1
        have hint_ind : Integrable (fun h0 : Fin m → ℝ => (4 * t)⁻¹ * Emᶜ.indicator (fun _ => (1 : ℝ)) h0) (gaussV 1) :=
          (hc1.indicator hEm_meas.compl).const_mul _
        have h1 : Integrable (fun h0 : Fin m → ℝ => (κ * √(u + δ) + θ * u + |θ| * δ + log 2 / (m : ℝ)) -
            (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 θ (h0 i))) (gaussV 1) :=
          (integrable_const _).sub hint_lam_avg
        have h2 : Integrable (fun h0 : Fin m → ℝ => (κ * √(u + δ) + θ * u + |θ| * δ + log 2 / (m : ℝ)) -
            (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 θ (h0 i)) +
            t * ((m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2)) (gaussV 1) := h1.add hint_ψ2_avg
        have h3 : Integrable (fun h0 : Fin m → ℝ => (κ * √(u + δ) + θ * u + |θ| * δ + log 2 / (m : ℝ)) -
              (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 θ (h0 i)) +
              t * ((m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2) +
              (4 * t)⁻¹ * Emᶜ.indicator (fun _ => (1 : ℝ)) h0) (gaussV 1) := h2.add hint_ind
        have hg : Integrable (fun h0 : Fin m → ℝ => -(m : ℝ)⁻¹ * log (∫ h1 : Fin m → ℝ, exp (-κ * √(m : ℝ) *
              √(∑ i : Fin m, (max (√B0 * h0 i + √(1 - B0) * h1 i) 0) ^ 2)) ∂gaussV 1)) (gaussV 1) :=
          (log_Kn0_props hm hB0 hκ).1.const_mul (-(m : ℝ)⁻¹)
        have hmono := integral_mono hg h3 hpt_all
        rw [integral_const_mul] at hmono
        have hrhs_int : ∫ h0 : Fin m → ℝ, ((κ * √(u + δ) + θ * u + |θ| * δ + log 2 / (m : ℝ)) -
              (m : ℝ)⁻¹ * (∑ i : Fin m, percLam B0 θ (h0 i)) +
              t * ((m : ℝ)⁻¹ * ∑ i : Fin m, (ψ (h0 i)) ^ 2) +
              (4 * t)⁻¹ * Emᶜ.indicator (fun _ => (1 : ℝ)) h0) ∂gaussV 1 =
            κ * √(u + δ) + (θ * u - LamB B0 θ) + |θ| * δ + log 2 / (m : ℝ) + t * Cψ +
              (4 * t)⁻¹ * (gaussV (E := Fin m) 1).real Emᶜ := by
          rw [integral_add h2 hint_ind, integral_add h1 hint_ψ2_avg, integral_sub (integrable_const _) hint_lam_avg,
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul, MeasureTheory.integral_indicator_const _ hEm_meas.compl, smul_eq_mul, mul_one,
            integral_finsetSum _ fun i _ => hlam_i i, integral_finsetSum _ fun i _ => hψ2_i i]
          have hlam_each : ∀ i : Fin m, ∫ h0 : Fin m → ℝ, percLam B0 θ (h0 i) ∂gaussV 1 = LamB B0 θ := fun i =>
            integral_eval_pi i (percLam B0 θ) hpz.2.2.2.2.aestronglyMeasurable
          have hψ2_each : ∀ i : Fin m, ∫ h0 : Fin m → ℝ, (ψ (h0 i)) ^ 2 ∂gaussV 1 = Cψ := fun i =>
            integral_eval_pi i (fun z => (ψ z) ^ 2) hψ_sq_int.aestronglyMeasurable
          simp_rw [hlam_each, hψ2_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmm : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm0.ne'
          linear_combination (t * Cψ - LamB B0 θ) * hmm
        rw [hrhs_int] at hmono
        -- Bound (gaussV 1).real Emᶜ by Markov on percM and percM2
        have hEmc_le : (gaussV (E := Fin m) 1).real Emᶜ ≤
            (2 / δ) * (∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u| ∂gaussV 1) +
            (∫ h0 : Fin m → ℝ, |(m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) - V0| ∂gaussV 1) := by
          have hM_i : ∀ i : Fin m, Integrable (fun h0 : Fin m → ℝ => percM B0 θ (h0 i)) (gaussV 1) := fun i =>
            (MeasureTheory.measurePreserving_eval (fun _ : Fin m => N01) i).integrable_comp_of_integrable
              (hpm.2.2.2.2.2.1.integrable one_le_two)
          have hM2_i : ∀ i : Fin m, Integrable (fun h0 : Fin m → ℝ => percM2 B0 θ (h0 i)) (gaussV 1) := fun i =>
            (MeasureTheory.measurePreserving_eval (fun _ : Fin m => N01) i).integrable_comp_of_integrable
              (hpm.2.2.2.2.2.2.1.integrable one_le_two)
          have hI1 : Integrable (fun h0 : Fin m → ℝ => |(m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u|) (gaussV 1) :=
            (((integrable_finsetSum _ fun i _ => hM_i i).const_mul _).sub (integrable_const _)).abs
          have hI2 : Integrable (fun h0 : Fin m → ℝ => |(m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) - V0|) (gaussV 1) :=
            (((integrable_finsetSum _ fun i _ => hM2_i i).const_mul _).sub (integrable_const _)).abs
          have h1 : (gaussV (E := Fin m) 1).real Emᶜ = ∫ h0 : Fin m → ℝ, Emᶜ.indicator (fun _ => (1 : ℝ)) h0 ∂gaussV 1 := by
            rw [MeasureTheory.integral_indicator_const _ hEm_meas.compl, smul_eq_mul, mul_one]
          rw [h1, ← integral_const_mul, ← integral_add (hI1.const_mul _) hI2]
          refine integral_mono ((integrable_const 1).indicator hEm_meas.compl) ((hI1.const_mul _).add hI2) fun h0 => ?_
          by_cases h0E : h0 ∈ Em
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h0E)]
            exact add_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _)
          · rw [Set.indicator_of_mem h0E]
            have hor : δ / 2 < |(m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u| ∨
                V0 + 1 < (m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) := by
              by_contra h; push Not at h; exact h0E h
            rcases hor with hlt1 | hlt2
            · have : 1 ≤ (2 / δ) * |(m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u| := by
                have := mul_le_mul_of_nonneg_left hlt1.le (by positivity : 0 ≤ 2 / δ)
                have h2d : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
                linarith
              linarith [abs_nonneg ((m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) - V0)]
            · have : 1 ≤ |(m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) - V0| := by
                linarith [le_abs_self ((m : ℝ)⁻¹ * (∑ i : Fin m, percM2 B0 θ (h0 i)) - V0)]
              linarith [mul_nonneg (by positivity : 0 ≤ 2 / δ) (abs_nonneg ((m : ℝ)⁻¹ * (∑ i : Fin m, percM B0 θ (h0 i)) - u))]
        have hmul_Emc := mul_le_mul_of_nonneg_left hEmc_le (by positivity : 0 ≤ (4 * t)⁻¹)
        unfold Kn0
        linarith
      -- Pass to limsup as j → ∞
      have herr_tend : Tendsto (fun j => log 2 / (n j : ℝ) +
          (4 * t)⁻¹ * ((2 / δ) * (∫ h0 : Fin (n j) → ℝ, |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), percM B0 θ (h0 i)) - u| ∂gaussV 1) +
            (∫ h0 : Fin (n j) → ℝ, |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), percM2 B0 θ (h0 i)) - V0| ∂gaussV 1)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => log 2 / (n j : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
        have h2 : Tendsto (fun j => ∫ h0 : Fin (n j) → ℝ,
            |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), percM B0 θ (h0 i)) - u| ∂gaussV 1) atTop (𝓝 0) := by
          rw [← hθ_mean]
          exact (L1_avg_tendsto_zero hpm.2.2.2.2.2.1).comp hn_top
        have h3 : Tendsto (fun j => ∫ h0 : Fin (n j) → ℝ,
            |(n j : ℝ)⁻¹ * (∑ i : Fin (n j), percM2 B0 θ (h0 i)) - V0| ∂gaussV 1) atTop (𝓝 0) :=
          (L1_avg_tendsto_zero hpm.2.2.2.2.2.2.1).comp hn_top
        simpa using h1.add (((h2.const_mul (2 / δ)).add h3).const_mul (4 * t)⁻¹)
      have hcheb_ev : ∀ᶠ j in atTop, 4 * (V0 + 1) / ((n j : ℝ) * (δ / 2) ^ 2) ≤ 1 / 2 := by
        have h0 : Tendsto (fun j => 4 * (V0 + 1) / ((n j : ℝ) * (δ / 2) ^ 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos (half_pos hδ))
            (tendsto_natCast_atTop_atTop.comp hn_top))
        exact (h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun j hj => hj.le
      have hev : ∀ᶠ j in atTop, Kn0 (n j) B0 κ ≤ κ * √(u + δ) + (θ * u - LamB B0 θ) + |θ| * δ + ε := by
        filter_upwards [hcheb_ev, herr_tend.eventually (Iio_mem_nhds (half_pos hε))] with j hj1 hj2
        have hb := hbound_m (n j) (hn_pos j) hj1
        have htC : t * Cψ ≤ ε / 2 := by
          simp only [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      exact limsup_le_of_le hKn0_bdd_ge.isCoboundedUnder_le hev
    -- Let δ → 0⁺
    have hcont_δ : Tendsto (fun δ : ℝ => κ * √(u + δ) + (θ * u - LamB B0 θ) + |θ| * δ) (𝓝[>] 0)
        (𝓝 (κ * √(u + 0) + (θ * u - LamB B0 θ) + |θ| * 0)) := by
      have h1 : Continuous (fun δ : ℝ => κ * √(u + δ) + (θ * u - LamB B0 θ) + |θ| * δ) :=
        ((continuous_const.mul (continuous_sqrt.comp (continuous_const.add continuous_id))).add continuous_const).add
          (continuous_const.mul continuous_id)
      exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle_u : limsup (fun j => Kn0 (n j) B0 κ) atTop ≤ κ * √u + (θ * u - LamB B0 θ) := by
      have h1 := ge_of_tendsto hcont_δ (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => hdelta δ hδ)
      simpa using h1
    have hsqx : √u = x := sqrt_sq hx0
    rw [hsqx] at hle_u
    linarith

/-- Convergence of `Kn (n j) B0 κ` to `kPerc B0 κ` for `B₀ ∈ [0, 1)`, `κ > 0`. -/
private lemma tendsto_Kn_kPerc {n : ℕ → ℕ} (hn_pos : ∀ j, 0 < n j) (hn_top : Tendsto n atTop atTop)
    {B0 κ : ℝ} (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) :
    Tendsto (fun j => Kn (n j) B0 κ) atTop (𝓝 (kPerc B0 κ)) := by
  have hIB := IB_props hB0
  have hnR_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn_top
  have hKn_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j => Kn (n j) B0 κ) :=
    ⟨e1 B0, Filter.eventually_map.2 (Eventually.of_forall fun j =>
      (Kn_le_Kn0 (hn_pos j) hB0 hκ).trans (Kn0_le_e1 (hn_pos j) hB0 hκ))⟩
  have hKn_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => Kn (n j) B0 κ) := by
    refine ⟨-(κ * (√B0 * (∫ z, |z| ∂N01) + 1) + κ ^ 2 / 2), Filter.eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
    have h1 := Kn_ge_neg_O (hn_pos j) ⟨hB0.1, hB0.2.le⟩ hκ
    have hn1 : (1 : ℝ) ≤ n j := Nat.one_le_cast.2 (hn_pos j)
    have hsn1 : (1 : ℝ) ≤ √(n j : ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt hn1
    have hdiv1 : κ / √(n j : ℝ) ≤ κ := div_le_self hκ.le hsn1
    have hdiv2 : κ ^ 2 / (2 * (n j : ℝ)) ≤ κ ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg κ) two_pos (by linarith)
    have hC_nn : 0 ≤ √B0 * (∫ z, |z| ∂N01) + 1 := by
      have : 0 ≤ ∫ z, |z| ∂N01 := integral_nonneg fun _ => abs_nonneg _
      positivity
    have := mul_le_mul_of_nonneg_right hdiv1 hC_nn; linarith
  have hlimsup : limsup (fun j => Kn (n j) B0 κ) atTop ≤ kPerc B0 κ := by
    have hKn0_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j => Kn0 (n j) B0 κ) :=
      ⟨e1 B0, Filter.eventually_map.2 (Eventually.of_forall fun j => Kn0_le_e1 (hn_pos j) hB0 hκ)⟩
    exact (limsup_le_limsup (Eventually.of_forall fun j => Kn_le_Kn0 (hn_pos j) hB0 hκ)
      hKn_bdd_ge.isCoboundedUnder_le hKn0_bdd_le).trans (limsup_Kn0_le_kPerc hn_pos hn_top hB0 hκ)
  have hliminf : kPerc B0 κ ≤ liminf (fun j => Kn (n j) B0 κ) atTop := by
    have hη_bound : ∀ η > 0, (1 / (1 + η)) * kPerc B0 κ ≤ liminf (fun j => Kn (n j) B0 κ) atTop := fun η hη => by
      have hκ' : 0 < (1 + η) * κ := by positivity
      have hk_mono : kPerc B0 κ ≤ kPerc B0 ((1 + η) * κ) := by
        have hbdd_k : BddBelow ((fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0) :=
          ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact add_nonneg (mul_nonneg hκ.le (Set.mem_Ici.1 hx)) (hIB.2.1 (x ^ 2) (sq_nonneg x))⟩
        refine le_csInf ⟨_, 0, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        have hmem : κ * x + IB B0 (x ^ 2) ∈ (fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0 := ⟨x, hx, rfl⟩
        have hle := csInf_le hbdd_k hmem
        dsimp only
        have hηκx := mul_nonneg (mul_nonneg hη.le hκ.le) (Set.mem_Ici.1 hx)
        exact hle.trans (by nlinarith)
      have hlim_Kn0 := hk_mono.trans (liminf_Kn0_ge_kPerc hn_pos hn_top hB0 hκ')
      have herr0 : Tendsto (fun j => (κ / √(n j : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) +
          (1 + η) * κ ^ 2 / (2 * η * (n j : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => κ / √(n j : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnR_top |>.congr fun j =>
            (sqrt_eq_rpow _).symm)
        have h2 : Tendsto (fun j => (1 + η) * κ ^ 2 / (2 * η * (n j : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity) hnR_top)
        simpa using (h1.mul tendsto_const_nhds).add h2
      have hKn0_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => Kn0 (n j) B0 ((1 + η) * κ)) := by
        refine ⟨0, Filter.eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
        unfold Kn0
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 (Nat.cast_nonneg _)))
          (integral_nonpos (log_Kn0_props (hn_pos j) hB0 hκ').2.2)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev1 : ∀ᶠ j in atTop, kPerc B0 κ - ε / 2 < Kn0 (n j) B0 ((1 + η) * κ) :=
        eventually_lt_of_lt_liminf (by linarith) hKn0_bdd_ge
      have hev2 : ∀ᶠ j in atTop, (κ / √(n j : ℝ)) * (√B0 * (∫ z, |z| ∂N01) + 1) +
          (1 + η) * κ ^ 2 / (2 * η * (n j : ℝ)) < ε / 2 :=
        herr0.eventually (Iio_mem_nhds (half_pos hε))
      have hev : ∀ᶠ j in atTop, (1 / (1 + η)) * kPerc B0 κ - ε ≤ Kn (n j) B0 κ := by
        filter_upwards [hev1, hev2] with j hj1 hj2
        have hge := Kn_ge_Kn0 (hn_pos j) hB0 hκ hη
        have h1η_le1 : 1 / (1 + η) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hmul1 : (1 / (1 + η)) * (kPerc B0 κ - ε / 2) ≤ (1 / (1 + η)) * Kn0 (n j) B0 ((1 + η) * κ) :=
          mul_le_mul_of_nonneg_left hj1.le (by positivity)
        have : (1 / (1 + η)) * (ε / 2) ≤ ε / 2 := by nlinarith
        linarith
      have := le_liminf_of_le hKn_bdd_le.isCoboundedUnder_ge hev
      linarith
    have hlim_η : Tendsto (fun η : ℝ => (1 / (1 + η)) * kPerc B0 κ) (𝓝[>] 0) (𝓝 ((1 / (1 + 0)) * kPerc B0 κ)) :=
      ((continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num : (1 : ℝ) + 0 ≠ 0)).mono_left nhdsWithin_le_nhds).mul
        tendsto_const_nhds
    have hle := le_of_tendsto hlim_η (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => hη_bound η hη)
    simpa using hle
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hKn_bdd_le hKn_bdd_ge

/-- **`prop:percval`** (the one-level value for the perceptron). For every `α > 0`, `𝒮⁻(α) = 𝒮⁺(α) = 𝒮(α)`. -/
theorem prop_percval {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) :
    Spm false n p = Sperc α ∧ Spm true n p = Sperc α := by
  have hn_top : Tendsto n atTop atTop := tendsto_n_atTop_perc hα hs
  -- For every B0 ∈ [0, 1), κ > 0, up : Bool, the inner sInf of Spm equals the inner sInf of Sperc
  have hinner_eq : ∀ (up : Bool) (B0 κ : ℝ) (hB0 : B0 ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ),
      sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
        v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} =
      sInf ((fun x => x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ) '' Set.Ici 0) := by
    intro up B0 κ hB0 hκ
    have hIB := IB_props hB0
    have hKn_lim : Tendsto (fun j => Kn (n j) B0 κ) atTop (𝓝 (kPerc B0 κ)) :=
      tendsto_Kn_kPerc (fun j => (hs.pos j).1) hn_top hB0 hκ
    have hlim_A : ∀ A0 A1 : ℝ, 0 ≤ A0 → A0 ≤ A1 →
        (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop =
        κ⁻¹ * (Gfz α B0 (κ ^ 2 * A0) (κ ^ 2 * (A1 - A0)) - e1 B0 + kPerc B0 κ) := fun A0 A1 hA0 hA01 => by
      set a := κ ^ 2 * A0
      set t := κ ^ 2 * (A1 - A0)
      have ha : 0 ≤ a := mul_nonneg (sq_nonneg κ) hA0
      have ht : 0 ≤ t := mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01)
      have hA0_eq : a / κ ^ 2 = A0 := mul_div_cancel_left₀ _ (sq_pos_of_pos hκ).ne'
      have hA1_eq : (a + t) / κ ^ 2 = A1 := by
        have : a + t = κ ^ 2 * A1 := by ring
        rw [this, mul_div_cancel_left₀ _ (sq_pos_of_pos hκ).ne']
      have hseq : (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) =
          fun j => κ⁻¹ * (Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 + Kn (n j) B0 κ) := by
        ext j
        have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ ha ht hκ
        rw [hA0_eq, hA1_eq] at hsp
        have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
        calc PshPerc (n j) (p j) A0 A1 B0 κ / n j
            = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) A0 A1 B0 κ) := by field_simp [hκ.ne', hn0]
          _ = κ⁻¹ * (Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 + Kn (n j) B0 κ) := by
              congr 1; simp only [Gfz] at hsp ⊢; linarith
      have htend : Tendsto (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop
          (𝓝 (κ⁻¹ * (Gfz α B0 a t - e1 B0 + kPerc B0 κ))) := by
        rw [hseq]
        exact (((tendsto_Gfz_ratio hα hs ha ht).sub tendsto_const_nhds).add hKn_lim).const_mul κ⁻¹
      cases up
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact htend.liminf_eq
      · simp only [↓reduceIte]; exact htend.limsup_eq
    -- Left sInf = κ⁻¹ * (-salpha α B0 / α - e1 B0 + kPerc B0 κ)
    have hlhs : sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
        v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} =
        κ⁻¹ * (-salpha α B0 / α - e1 B0 + kPerc B0 κ) := by
      have hne : {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
          v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop}.Nonempty :=
        ⟨_, 0, 0, le_rfl, le_rfl, rfl⟩
      have hbdd : BddBelow {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
          v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} := by
        refine ⟨κ⁻¹ * (-salpha α B0 / α - e1 B0 + kPerc B0 κ), ?_⟩
        rintro _ ⟨A0, A1, hA0, hA01, rfl⟩
        rw [hlim_A A0 A1 hA0 hA01]
        have hge := Gfz_ge_neg_salpha hα hB0 (mul_nonneg (sq_nonneg κ) hA0) (mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01))
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)
      refine le_antisymm ?_ (le_csInf hne (by
        rintro _ ⟨A0, A1, hA0, hA01, rfl⟩
        rw [hlim_A A0 A1 hA0 hA01]
        have hge := Gfz_ge_neg_salpha hα hB0 (mul_nonneg (sq_nonneg κ) hA0) (mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01))
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)))
      -- Upper bound via prop_frozenkm
      have hfk := (prop_frozenkm hα).2.1 B0 hB0
      have hle_G : ∀ a t : ℝ, 0 ≤ a → 0 < t →
          sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
            v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} ≤
          κ⁻¹ * (Gfz α B0 a t - e1 B0 + kPerc B0 κ) := fun a t ha ht => by
        have hA0 : 0 ≤ a / κ ^ 2 := div_nonneg ha (sq_nonneg κ)
        have hA01 : a / κ ^ 2 ≤ (a + t) / κ ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg κ)
        have h1 := csInf_le hbdd ⟨a / κ ^ 2, (a + t) / κ ^ 2, hA0, hA01, rfl⟩
        rw [hlim_A (a / κ ^ 2) ((a + t) / κ ^ 2) hA0 hA01] at h1
        have heq1 : κ ^ 2 * (a / κ ^ 2) = a := mul_div_cancel₀ _ (sq_pos_of_pos hκ).ne'
        have heq2 : κ ^ 2 * ((a + t) / κ ^ 2 - a / κ ^ 2) = t := by
          rw [← sub_div, add_sub_cancel_left, mul_div_cancel₀ _ (sq_pos_of_pos hκ).ne']
        rwa [heq1, heq2] at h1
      have hle_inf : κ * sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
          v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} + e1 B0 - kPerc B0 κ ≤
          -salpha α B0 / α := by
        rw [← hfk]
        refine le_csInf ⟨Gfz α B0 0 1, 0, 1, le_rfl, one_pos, rfl⟩ ?_
        rintro _ ⟨a, t, ha, ht, rfl⟩
        have h1 := mul_le_mul_of_nonneg_left (hle_G a t ha ht) hκ.le
        rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_left (show κ * sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
          v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} ≤
          -salpha α B0 / α - e1 B0 + kPerc B0 κ by linarith) (inv_nonneg.2 hκ.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hmul
    -- Right sInf = κ⁻¹ * (-salpha α B0 / α - e1 B0 + kPerc B0 κ)
    have hrhs : sInf ((fun x => x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ) '' Set.Ici 0) =
        κ⁻¹ * (-salpha α B0 / α - e1 B0 + kPerc B0 κ) := by
      have hrewrite : ∀ x : ℝ, x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ =
          κ⁻¹ * ((κ * x + IB B0 (x ^ 2)) + (-e1 B0 - salpha α B0 / α)) := fun x => by
        field_simp [hκ.ne']; ring
      have hbdd_k : BddBelow ((fun x => κ * x + IB B0 (x ^ 2)) '' Set.Ici 0) :=
        ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact add_nonneg (mul_nonneg hκ.le (Set.mem_Ici.1 hx)) (hIB.2.1 (x ^ 2) (sq_nonneg x))⟩
      have hbdd_r : BddBelow ((fun x => x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ) '' Set.Ici 0) := by
        refine ⟨κ⁻¹ * (0 + (-e1 B0 - salpha α B0 / α)), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [hrewrite x]
        have hnn : 0 ≤ κ * x + IB B0 (x ^ 2) := add_nonneg (mul_nonneg hκ.le (Set.mem_Ici.1 hx)) (hIB.2.1 (x ^ 2) (sq_nonneg x))
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)
      refine le_antisymm ?_ ?_
      · have h1 : κ * sInf ((fun x => x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ) '' Set.Ici 0) -
            (-e1 B0 - salpha α B0 / α) ≤ kPerc B0 κ := by
          refine le_csInf ⟨_, 0, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          have hle := csInf_le hbdd_r ⟨x, hx, rfl⟩
          dsimp only at hle
          rw [hrewrite x] at hle
          have hmul := mul_le_mul_of_nonneg_left hle hκ.le
          rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at hmul
          linarith
        have h2 := mul_le_mul_of_nonneg_left (show κ * sInf ((fun x => x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ) '' Set.Ici 0) ≤
            -salpha α B0 / α - e1 B0 + kPerc B0 κ by rw [neg_div]; linarith) (inv_nonneg.2 hκ.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h2
      · refine le_csInf ⟨_, 0, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [hrewrite x]
        have hle : kPerc B0 κ ≤ κ * x + IB B0 (x ^ 2) := csInf_le hbdd_k ⟨x, hx, rfl⟩
        rw [neg_div]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hκ.le)
    rw [hlhs, hrhs]
  -- Outer set of Sperc α is BddAbove by 5/2
  have hSperc_bdd : BddAbove {u | ∃ B0 κ : ℝ, B0 ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < κ ∧
      u = sInf ((fun x => x + (IB B0 (x ^ 2) - e1 B0 - salpha α B0 / α) / κ) '' Set.Ici 0)} := by
    refine ⟨5 / 2, ?_⟩
    rintro _ ⟨B0, κ, hB0, hκ, rfl⟩
    rw [← hinner_eq true B0 κ hB0 hκ]
    have hIB := IB_props hB0
    have hbdd_t : BddBelow {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
        v = limsup (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop} := by
      have hKn_lim := tendsto_Kn_kPerc (fun j => (hs.pos j).1) hn_top hB0 hκ
      refine ⟨κ⁻¹ * (-salpha α B0 / α - e1 B0 + kPerc B0 κ), ?_⟩
      rintro _ ⟨A0, A1, hA0, hA01, rfl⟩
      set a := κ ^ 2 * A0; set t := κ ^ 2 * (A1 - A0)
      have ha : 0 ≤ a := mul_nonneg (sq_nonneg κ) hA0
      have ht : 0 ≤ t := mul_nonneg (sq_nonneg κ) (sub_nonneg.2 hA01)
      have hA0_eq : a / κ ^ 2 = A0 := mul_div_cancel_left₀ _ (sq_pos_of_pos hκ).ne'
      have hA1_eq : (a + t) / κ ^ 2 = A1 := by
        have hadd : a + t = κ ^ 2 * A1 := by ring
        rw [hadd, mul_div_cancel_left₀ _ (sq_pos_of_pos hκ).ne']
      have hseq : (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) =
          fun j => κ⁻¹ * (Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 + Kn (n j) B0 κ) := by
        ext j; have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ ha ht hκ
        rw [hA0_eq, hA1_eq] at hsp; have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
        calc PshPerc (n j) (p j) A0 A1 B0 κ / n j = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) A0 A1 B0 κ) := by field_simp [hκ.ne', hn0]
          _ = κ⁻¹ * (Gfz ((n j : ℝ) / p j) B0 a t - e1 B0 + Kn (n j) B0 κ) := by congr 1; simp only [Gfz] at hsp ⊢; linarith
      have htend : Tendsto (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop
          (𝓝 (κ⁻¹ * (Gfz α B0 a t - e1 B0 + kPerc B0 κ))) := by
        rw [hseq]; exact (((tendsto_Gfz_ratio hα hs ha ht).sub tendsto_const_nhds).add hKn_lim).const_mul κ⁻¹
      rw [htend.limsup_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [Gfz_ge_neg_salpha hα hB0 ha ht]) (inv_nonneg.2 hκ.le)
    refine (csInf_le hbdd_t ⟨0, 0, le_rfl, le_rfl, rfl⟩).trans ?_
    have hKn_lim := tendsto_Kn_kPerc (fun j => (hs.pos j).1) hn_top hB0 hκ
    have hseq : (fun j => PshPerc (n j) (p j) 0 0 B0 κ / n j) = fun j => κ⁻¹ * Kn (n j) B0 κ := by
      ext j
      have hsp := PshPerc_split (hs.pos j).1 (hs.pos j).2 ⟨hB0.1, hB0.2.le⟩ le_rfl le_rfl hκ
      have hG0 : Gfz ((n j : ℝ) / p j) B0 0 0 = e1 B0 := by
        rw [Gfz_zero (div_pos (Nat.cast_pos.2 (hs.pos j).1) (Nat.cast_pos.2 (hs.pos j).2))]; simp
      rw [zero_div, add_zero, zero_div] at hsp
      have h1 : κ / (n j : ℝ) * PshPerc (n j) (p j) 0 0 B0 κ = Kn (n j) B0 κ := by simp only [Gfz] at hsp hG0; linarith
      have hn0 : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).1).ne'
      calc PshPerc (n j) (p j) 0 0 B0 κ / n j = κ⁻¹ * (κ / (n j : ℝ) * PshPerc (n j) (p j) 0 0 B0 κ) := by field_simp [hκ.ne', hn0]
        _ = κ⁻¹ * Kn (n j) B0 κ := by rw [h1]
    rw [hseq, (hKn_lim.const_mul κ⁻¹).limsup_eq]
    have hle : κ⁻¹ * kPerc B0 κ ≤ 5 / 2 := le_of_tendsto (hKn_lim.const_mul κ⁻¹) (Eventually.of_forall fun j => by
      have h1 := Kn_le_const_mul (hs.pos j).1 ⟨hB0.1, hB0.2.le⟩ hκ
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hκ.le)
      have h3 : κ⁻¹ * (5 / 2 * κ) = 5 / 2 := by field_simp [hκ.ne']
      linarith)
    exact hle
  -- 0 ≤ Sperc α (take B0 = 0, κ → ∞)
  have hSperc_nn : 0 ≤ Sperc α := by
    have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hIB0 := IB_props h0_mem
    have hκ_ge : ∀ κ > 0, -(e1 0 + salpha α 0 / α) / κ ≤ Sperc α := fun κ hκ => by
      have hinf_ge : -(e1 0 + salpha α 0 / α) / κ ≤
          sInf ((fun x => x + (IB 0 (x ^ 2) - e1 0 - salpha α 0 / α) / κ) '' Set.Ici 0) := by
        refine le_csInf ⟨_, 0, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        have h1 : 0 ≤ x := Set.mem_Ici.1 hx
        have h2 : 0 ≤ IB 0 (x ^ 2) := hIB0.2.1 (x ^ 2) (sq_nonneg x)
        have h3 : -(e1 0 + salpha α 0 / α) / κ ≤ (IB 0 (x ^ 2) - e1 0 - salpha α 0 / α) / κ :=
          div_le_div_of_nonneg_right (by linarith) hκ.le
        linarith
      exact hinf_ge.trans (le_csSup hSperc_bdd ⟨0, κ, h0_mem, hκ, rfl⟩)
    have hlim : Tendsto (fun κ : ℝ => -(e1 0 + salpha α 0 / α) / κ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact le_of_tendsto hlim (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun κ hκ => hκ_ge κ hκ)
  -- Conclude Spm up n p = Sperc α for both up = false and up = true
  have hSpm_eq : ∀ up : Bool, Spm up n p = Sperc α := fun up => by
    have hSpm_bdd : BddAbove {u | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Icc (0 : ℝ) 1 ∧
        u = sInf {v | ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ A0 ≤ A1 ∧
          v = (if up then limsup else liminf) (fun j => PshPerc (n j) (p j) A0 A1 B0 κ / n j) atTop}} := by
      refine ⟨max (Sperc α) 0, ?_⟩
      rintro _ ⟨κ, B0, hκ, hB0, rfl⟩
      rcases eq_or_lt_of_le hB0.2 with rfl | hB0_lt
      · rw [sInf_PshPerc_B1_eq_zero hα hs hκ up]; exact le_max_right _ _
      · rw [hinner_eq up B0 κ ⟨hB0.1, hB0_lt⟩ hκ]
        exact (le_csSup hSperc_bdd ⟨B0, κ, ⟨hB0.1, hB0_lt⟩, hκ, rfl⟩).trans (le_max_left _ _)
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 1, 1, one_pos, ⟨zero_le_one, le_rfl⟩, (sInf_PshPerc_B1_eq_zero hα hs one_pos up).symm⟩ ?_
      rintro _ ⟨κ, B0, hκ, hB0, rfl⟩
      rcases eq_or_lt_of_le hB0.2 with rfl | hB0_lt
      · rw [sInf_PshPerc_B1_eq_zero hα hs hκ up]; exact hSperc_nn
      · rw [hinner_eq up B0 κ ⟨hB0.1, hB0_lt⟩ hκ]
        exact le_csSup hSperc_bdd ⟨B0, κ, ⟨hB0.1, hB0_lt⟩, hκ, rfl⟩
    · refine csSup_le ⟨_, 0, 1, ⟨le_rfl, zero_lt_one⟩, one_pos, rfl⟩ ?_
      rintro _ ⟨B0, κ, hB0, hκ, rfl⟩
      rw [← hinner_eq up B0 κ hB0 hκ]
      exact le_csSup hSpm_bdd ⟨κ, B0, hκ, ⟨hB0.1, hB0.2.le⟩, rfl⟩
  exact ⟨hSpm_eq false, hSpm_eq true⟩

end FrozenCGMT.Limit
