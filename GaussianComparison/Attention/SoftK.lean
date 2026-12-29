/-
Paper IV, `app:ubk`, Step 1: the smoothed maps of `def:softproxk` are admissible.

**Status: proved.** `conv_C1` differentiates `P ↦ ∫ φ(H) K(H − P) dH` for bounded measurable `φ` and a smooth kernel with
Gaussian decay; `softProxK_adm` writes `s_τ` as a quotient of two such integrals.
-/
import GaussianComparison.Attention.AmpK

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

noncomputable section

namespace GaussianComparison.Attention

section Conv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Differentiation of a convolution with a rapidly decaying `C¹` kernel. -/
lemma conv_C1 {φ : E → ℝ} (hφm : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1) {K W W2 : E → ℝ} (hK : ContDiff ℝ 1 K)
    (hW : Integrable W μ) (hW2 : Integrable W2 μ) (h0 : ∀ u, |K u| ≤ W u) (h1 : ∀ u, ‖fderiv ℝ K u‖ ≤ W u)
    (hloc : ∀ u v, ‖v‖ ≤ 1 → W (u + v) ≤ W2 u) :
    ContDiff ℝ 1 (fun P => ∫ H, φ H * K (H - P) ∂μ) ∧ (∀ P, |∫ H, φ H * K (H - P) ∂μ| ≤ ∫ u, W u ∂μ) ∧
      ∀ P, ‖fderiv ℝ (fun P => ∫ H, φ H * K (H - P) ∂μ) P‖ ≤ ∫ u, W u ∂μ := by
  have hKc := hK.continuous
  have hKd := hK.continuous_fderiv one_ne_zero
  have hdiff := hK.differentiable one_ne_zero
  let T' : E → E →L[ℝ] ℝ := fun P => ∫ H, φ H • -(fderiv ℝ K (H - P)) ∂μ
  have m0 : ∀ P, AEStronglyMeasurable (fun H => φ H * K (H - P)) μ := fun P =>
    (hφm.mul (hKc.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
  have m1 : ∀ P, AEStronglyMeasurable (fun H => φ H • -(fderiv ℝ K (H - P))) μ := fun P =>
    hφm.aestronglyMeasurable.smul (hKd.comp (continuous_id.sub continuous_const)).neg.aestronglyMeasurable
  have b0 : ∀ P H, ‖φ H * K (H - P)‖ ≤ W (H - P) := fun P H => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ H)).trans (h0 _)
  have b1 : ∀ P H, ‖φ H • -(fderiv ℝ K (H - P))‖ ≤ W (H - P) := fun P H => by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ H)).trans (h1 _)
  have hWi : ∀ P, Integrable (fun H => W (H - P)) μ := fun P => hW.comp_sub_right P
  have hWe : ∀ P, ∫ H, W (H - P) ∂μ = ∫ u, W u ∂μ := fun P => integral_sub_right_eq_self W P
  have bl : ∀ P0 : E, ∀ P ∈ Metric.ball P0 1, ∀ H, W (H - P) ≤ W2 (H - P0) := fun P0 P hP H => by
    have h : H - P = (H - P0) + (P0 - P) := by abel
    rw [h]; refine hloc _ _ ?_
    rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hP).le
  have hder : ∀ P0, HasFDerivAt (fun P => ∫ H, φ H * K (H - P) ∂μ) (T' P0) P0 := fun P0 => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun P H => φ H * K (H - P)) (F' := fun P H => φ H • -(fderiv ℝ K (H - P)))
      (bound := fun H => W2 (H - P0)) (Metric.ball_mem_nhds P0 one_pos) (Eventually.of_forall m0) ((hWi P0).mono' (m0 P0) (ae_of_all _ (b0 P0))) (m1 P0)
      (ae_of_all _ fun H P hP => (b1 P H).trans (bl P0 P hP H)) (hW2.comp_sub_right P0) (ae_of_all _ fun H P _ => ?_)
    have h2 : HasFDerivAt (fun P => H - P) (-(ContinuousLinearMap.id ℝ E)) P := (hasFDerivAt_id P).const_sub H
    have h3 := ((hdiff (H - P)).hasFDerivAt.comp P h2).const_mul (φ H)
    refine h3.congr_fderiv ?_
    ext v; simp
  have hcont : Continuous T' := continuous_iff_continuousAt.2 fun P0 => by
    refine continuousAt_of_dominated (bound := fun H => W2 (H - P0)) (Eventually.of_forall m1) ?_ (hW2.comp_sub_right P0) (ae_of_all _ fun H => ?_)
    · filter_upwards [Metric.ball_mem_nhds P0 one_pos] with P hP
      exact ae_of_all _ fun H => (b1 P H).trans (bl P0 P hP H)
    · exact ((hKd.comp (continuous_const.sub continuous_id)).neg.const_smul (φ H)).continuousAt
  refine ⟨contDiff_one_iff_hasFDerivAt.2 ⟨T', hcont, hder⟩, fun P => ?_, fun P => ?_⟩
  · rw [← hWe P, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hWi P) (ae_of_all _ (b0 P))
  · rw [(hder P).fderiv, ← hWe P]
    exact norm_integral_le_of_norm_le (hWi P) (ae_of_all _ (b1 P))

end Conv

/-! ### The Gaussian kernel on `Fin L → Fin k → ℝ` -/

section Ker

variable {L k : ℕ}

/-- `|u|_F²`. -/
def S2 (u : Fin L → Fin k → ℝ) : ℝ := ∑ l, ∑ b, u l b ^ 2

lemma S2_nonneg (u : Fin L → Fin k → ℝ) : 0 ≤ S2 u := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma coord_le_S2 (u : Fin L → Fin k → ℝ) (l : Fin L) (b : Fin k) : u l b ^ 2 ≤ S2 u :=
  (Finset.single_le_sum (f := fun b => u l b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun l => ∑ b, u l b ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l))

lemma contDiff_S2 : ContDiff ℝ 1 (S2 : (Fin L → Fin k → ℝ) → ℝ) := by unfold S2; fun_prop

lemma integrable_gaussK {c : ℝ} (hc : 0 < c) : Integrable (fun u : Fin L → Fin k → ℝ => rexp (-c * S2 u)) := by
  have h : (fun u : Fin L → Fin k → ℝ => rexp (-c * S2 u)) = fun u => ∏ l, ∏ b, rexp (-c * u l b ^ 2) := by
    funext u; unfold S2; rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun l _ => by rw [Finset.mul_sum, Real.exp_sum]
  rw [h]
  exact Integrable.fintype_prod (f := fun (_ : Fin L) (v : Fin k → ℝ) => ∏ b, rexp (-c * v b ^ 2)) fun _ =>
    Integrable.fintype_prod (f := fun (_ : Fin k) (x : ℝ) => rexp (-c * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hc

lemma S2_shift (u v : Fin L → Fin k → ℝ) (hv : ‖v‖ ≤ 1) : S2 u ≤ 2 * S2 (u + v) + 2 * (L * k) := by
  have h1 : ∀ l b, u l b ^ 2 ≤ 2 * (u l b + v l b) ^ 2 + 2 := fun l b => by
    have h2 : |v l b| ≤ 1 := by rw [← Real.norm_eq_abs]; exact ((norm_le_pi_norm (v l) b).trans (norm_le_pi_norm v l)).trans hv
    have h3 : v l b ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
    nlinarith [sq_nonneg (u l b + 2 * v l b)]
  calc S2 u ≤ ∑ l : Fin L, ∑ b : Fin k, (2 * (u l b + v l b) ^ 2 + 2) := Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => h1 l b
    _ = 2 * S2 (u + v) + 2 * (L * k) := by
      simp only [S2, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Coordinate functional. -/
def prK (l : Fin L) (b : Fin k) : (Fin L → Fin k → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => Fin k → ℝ) l)

lemma prK_apply (l : Fin L) (b : Fin k) (u : Fin L → Fin k → ℝ) : prK l b u = u l b := rfl

lemma prK_norm (l : Fin L) (b : Fin k) : ‖(prK l b : (Fin L → Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact (norm_le_pi_norm (u l) b).trans (norm_le_pi_norm u l)

/-- The derivative of the Gaussian kernel. -/
lemma gaussK_deriv (c : ℝ) (u : Fin L → Fin k → ℝ) :
    HasFDerivAt (fun u : Fin L → Fin k → ℝ => rexp (-c * S2 u)) (rexp (-c * S2 u) • ∑ l, ∑ b, (-c * (2 * u l b)) • prK l b) u := by
  have h1 : ∀ l b, HasFDerivAt (fun u : Fin L → Fin k → ℝ => u l b ^ 2) ((2 * u l b) • prK l b) u := fun l b => by
    have := ((prK l b).hasFDerivAt (x := u)).pow 2
    refine this.congr_fderiv ?_
    ext v; simp [prK_apply]
  have h2 : HasFDerivAt (S2 : (Fin L → Fin k → ℝ) → ℝ) (∑ l, ∑ b, (2 * u l b) • prK l b) u := by
    unfold S2
    exact HasFDerivAt.fun_sum fun l _ => HasFDerivAt.fun_sum fun b _ => h1 l b
  refine (h2.const_mul (-c)).exp.congr_fderiv ?_
  congr 1
  simp only [Finset.smul_sum, smul_smul]

/-- The dominating weight: `|K|, ‖K'‖ ≤ C e^{−(c/2)|u|²}` for both kernels. -/
def Cw (L k : ℕ) (c : ℝ) : ℝ := (1 + 2 * c * (L * k)) * (1 + 4 / c) ^ 2

lemma poly_gauss {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ 2 * rexp (-c * s) ≤ (1 + 4 / c) ^ 2 * rexp (-(c / 2) * s) := by
  have h1 : 1 + s ≤ (1 + 4 / c) * rexp (c * s / 4) := by
    have h2 := Real.add_one_le_exp (c * s / 4)
    have h3 : (1 + 4 / c) * (c * s / 4 + 1) = 1 + s + (c * s / 4 + 4 / c) := by field_simp; ring
    have h4 : 0 ≤ c * s / 4 + 4 / c := by positivity
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + 4 / c)
    linarith
  have h6 : (1 + s) ^ 2 ≤ ((1 + 4 / c) * rexp (c * s / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring

lemma coord_le (u : Fin L → Fin k → ℝ) (l : Fin L) (b : Fin k) : |u l b| ≤ 1 + S2 u :=
  abs_le_of_sq_le_sq (by nlinarith [coord_le_S2 u l b, S2_nonneg u]) (by linarith [S2_nonneg u])

lemma gaussK_deriv_norm {c : ℝ} (hc : 0 < c) (u : Fin L → Fin k → ℝ) :
    ‖(∑ l, ∑ b, (-c * (2 * u l b)) • prK l b : (Fin L → Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ 2 * c * (L * k) * (1 + S2 u) := by
  have h1 : ∀ l b, ‖((-c * (2 * u l b)) • prK l b : (Fin L → Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ 2 * c * (1 + S2 u) := fun l b => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc, abs_mul, abs_two]
    have h2 := mul_le_mul_of_nonneg_left (coord_le u l b) (by positivity : 0 ≤ 2 * c)
    have h3 : 0 ≤ c * (2 * |u l b|) := by positivity
    calc c * (2 * |u l b|) * ‖(prK l b : (Fin L → Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ c * (2 * |u l b|) * 1 := mul_le_mul_of_nonneg_left (prK_norm l b) h3
      _ ≤ _ := by linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => h1 l b)).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma kerZ {c : ℝ} (hc : 0 < c) : ContDiff ℝ 1 (fun u : Fin L → Fin k → ℝ => rexp (-c * S2 u)) ∧
    (∀ u : Fin L → Fin k → ℝ, |rexp (-c * S2 u)| ≤ Cw L k c * rexp (-(c / 2) * S2 u)) ∧
    ∀ u, ‖fderiv ℝ (fun u : Fin L → Fin k → ℝ => rexp (-c * S2 u)) u‖ ≤ Cw L k c * rexp (-(c / 2) * S2 u) := by
  refine ⟨(contDiff_const.mul contDiff_S2).exp, fun u => ?_, fun u => ?_⟩
  · have hs := S2_nonneg u
    have h1 := poly_gauss hc hs
    have he := Real.exp_pos (-c * S2 u)
    rw [abs_of_pos he]
    have h2 : 0 ≤ 2 * c * (L * k : ℝ) := by positivity
    unfold Cw
    have h3 : 0 ≤ (1 + 4 / c) ^ 2 * rexp (-(c / 2) * S2 u) := by positivity
    nlinarith [mul_nonneg h2 h3, mul_nonneg (show 0 ≤ 2 * S2 u + S2 u ^ 2 by positivity) he.le]
  · have hs := S2_nonneg u
    have h1 := poly_gauss hc hs
    have he := Real.exp_pos (-c * S2 u)
    rw [(gaussK_deriv c u).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos he]
    have h2 : 0 ≤ 2 * c * (L * k : ℝ) := by positivity
    have h3 : 0 ≤ (1 + 4 / c) ^ 2 * rexp (-(c / 2) * S2 u) := by positivity
    have h4 := mul_le_mul_of_nonneg_left (gaussK_deriv_norm hc u) he.le
    have h5 := mul_le_mul_of_nonneg_left h1 h2
    have h6 : rexp (-c * S2 u) * (1 + S2 u) ≤ (1 + S2 u) ^ 2 * rexp (-c * S2 u) := by nlinarith [mul_nonneg hs he.le, mul_nonneg (mul_nonneg hs hs) he.le]
    have h7 := mul_le_mul_of_nonneg_left h6 h2
    unfold Cw; nlinarith

lemma kerN {c : ℝ} (hc : 0 < c) (l : Fin L) (b : Fin k) : ContDiff ℝ 1 (fun u : Fin L → Fin k → ℝ => u l b * rexp (-c * S2 u)) ∧
    (∀ u : Fin L → Fin k → ℝ, |u l b * rexp (-c * S2 u)| ≤ Cw L k c * rexp (-(c / 2) * S2 u)) ∧
    ∀ u, ‖fderiv ℝ (fun u : Fin L → Fin k → ℝ => u l b * rexp (-c * S2 u)) u‖ ≤ Cw L k c * rexp (-(c / 2) * S2 u) := by
  refine ⟨(prK l b).contDiff.mul (contDiff_const.mul contDiff_S2).exp, fun u => ?_, fun u => ?_⟩
  · have hs := S2_nonneg u
    have h1 := poly_gauss hc hs
    have he := Real.exp_pos (-c * S2 u)
    have h2 : 0 ≤ 2 * c * (L * k : ℝ) := by positivity
    have h3 : 0 ≤ (1 + 4 / c) ^ 2 * rexp (-(c / 2) * S2 u) := by positivity
    rw [abs_mul, abs_of_pos he]
    have h4 := mul_le_mul_of_nonneg_right (coord_le u l b) he.le
    unfold Cw
    nlinarith [mul_nonneg h2 h3, mul_nonneg hs he.le, mul_nonneg (mul_nonneg hs hs) he.le]
  · have hs := S2_nonneg u
    have h1 := poly_gauss hc hs
    have he := Real.exp_pos (-c * S2 u)
    have hd := (prK l b).hasFDerivAt (x := u) |>.mul (gaussK_deriv c u)
    have hd' : fderiv ℝ (fun u : Fin L → Fin k → ℝ => u l b * rexp (-c * S2 u)) u = _ := hd.fderiv
    rw [hd', prK_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos he]
    have h2 : 0 ≤ 2 * c * (L * k : ℝ) := by positivity
    have h3 : 0 ≤ (1 + 4 / c) ^ 2 * rexp (-(c / 2) * S2 u) := by positivity
    have a1 : |u l b| * (rexp (-c * S2 u) * ‖(∑ l, ∑ b, (-c * (2 * u l b)) • prK l b : (Fin L → Fin k → ℝ) →L[ℝ] ℝ)‖) ≤ (1 + S2 u) * (rexp (-c * S2 u) * (2 * c * (L * k) * (1 + S2 u))) :=
      mul_le_mul (coord_le u l b) (mul_le_mul_of_nonneg_left (gaussK_deriv_norm hc u) he.le) (by positivity) (by positivity)
    have a2 : rexp (-c * S2 u) * ‖(prK l b : (Fin L → Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ rexp (-c * S2 u) * 1 := mul_le_mul_of_nonneg_left (prK_norm l b) he.le
    have h5 := mul_le_mul_of_nonneg_left h1 h2
    have h6 : rexp (-c * S2 u) ≤ (1 + S2 u) ^ 2 * rexp (-c * S2 u) := by nlinarith [mul_nonneg hs he.le, mul_nonneg (mul_nonneg hs hs) he.le]
    have h7 : (1 + S2 u) * (rexp (-c * S2 u) * (2 * c * (L * k) * (1 + S2 u))) = 2 * c * (L * k) * ((1 + S2 u) ^ 2 * rexp (-c * S2 u)) := by ring
    rw [h7] at a1
    unfold Cw; nlinarith

/-- The weight and its local majorant. -/
lemma weight_loc {c : ℝ} (hc : 0 < c) (u v : Fin L → Fin k → ℝ) (hv : ‖v‖ ≤ 1) :
    Cw L k c * rexp (-(c / 2) * S2 (u + v)) ≤ Cw L k c * rexp (c / 2 * (L * k)) * rexp (-(c / 4) * S2 u) := by
  have hC : 0 ≤ Cw L k c := by unfold Cw; positivity
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  nlinarith [mul_le_mul_of_nonneg_left (S2_shift u v hv) hc.le]

/-- The derivative of a quotient of bounded `C¹` functions. -/
lemma quot_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Nf Zf : E → ℝ} (N1 : ContDiff ℝ 1 Nf) (Z1 : ContDiff ℝ 1 Zf) {z I : ℝ} (hz : 0 < z)
    (hZ : ∀ P, z ≤ Zf P) (hZI : ∀ P, Zf P ≤ I) (N2 : ∀ P, |Nf P| ≤ I) (N3 : ∀ P, ‖fderiv ℝ Nf P‖ ≤ I) (Z3 : ∀ P, ‖fderiv ℝ Zf P‖ ≤ I) (P : E) :
    ‖fderiv ℝ (fun P => Nf P / Zf P) P‖ ≤ 2 * I ^ 2 / z ^ 2 := by
  have hZp' : 0 < Zf P := hz.trans_le (hZ P)
  have hI : 0 ≤ I := (abs_nonneg _).trans (N2 P)
  have hzI : z ≤ I := (hZ P).trans (hZI P)
  have d1 := (N1.differentiable one_ne_zero P).hasFDerivAt
  have d2 := (Z1.differentiable one_ne_zero P).hasFDerivAt
  have d3 := (hasDerivAt_inv hZp'.ne').comp_hasFDerivAt P d2
  have d4 := d1.mul d3
  have d5 : HasFDerivAt (fun P => Nf P / Zf P) _ P := d4.congr_of_eventuallyEq (Eventually.of_forall fun x => div_eq_mul_inv _ _)
  rw [d5.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have e1 : |(-(Zf P ^ 2)⁻¹)| ≤ (z ^ 2)⁻¹ := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hz.le (hZ P) 2)
  have e2 : |(Zf P)⁻¹| ≤ I / z ^ 2 := by
    rw [abs_of_pos (by positivity)]
    calc (Zf P)⁻¹ ≤ z⁻¹ := inv_anti₀ hz (hZ P)
      _ = z / z ^ 2 := by field_simp
      _ ≤ I / z ^ 2 := by gcongr
  have f1 : |Nf P| * (|(-(Zf P ^ 2)⁻¹)| * ‖fderiv ℝ Zf P‖) ≤ I * ((z ^ 2)⁻¹ * I) :=
    mul_le_mul (N2 P) (mul_le_mul e1 (Z3 P) (norm_nonneg _) (by positivity)) (by positivity) hI
  have f2 : |(Zf P)⁻¹| * ‖fderiv ℝ Nf P‖ ≤ I / z ^ 2 * I := mul_le_mul e2 (N3 P) (norm_nonneg _) (by positivity)
  refine (add_le_add f1 f2).trans (le_of_eq ?_)
  field_simp; ring

lemma gaussK_shift (c : ℝ) (P : Fin L → Fin k → ℝ) : ∫ H : Fin L → Fin k → ℝ, rexp (-c * S2 (H - P)) = ∫ u : Fin L → Fin k → ℝ, rexp (-c * S2 u) :=
  integral_sub_right_eq_self (μ := (volume : Measure (Fin L → Fin k → ℝ))) (fun u : Fin L → Fin k → ℝ => rexp (-c * S2 u)) P

lemma Z_lower {c : ℝ} (hc : 0 < c) {φ : (Fin L → Fin k → ℝ) → ℝ} (hφm : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1) {q : ℝ} (hφq : ∀ x, q ≤ φ x) (P : Fin L → Fin k → ℝ) :
    q * ∫ u : Fin L → Fin k → ℝ, rexp (-c * S2 u) ≤ ∫ H, φ H * rexp (-c * S2 (H - P)) := by
  rw [← gaussK_shift c P, ← integral_const_mul]
  have i1 : Integrable (fun H : Fin L → Fin k → ℝ => rexp (-c * S2 (H - P))) := (integrable_gaussK hc).comp_sub_right P
  have i2 : Integrable (fun H : Fin L → Fin k → ℝ => φ H * rexp (-c * S2 (H - P))) :=
    i1.bdd_mul (c := 1) hφm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hφ x)
  exact integral_mono (i1.const_mul q) i2 fun H => mul_le_mul_of_nonneg_right (hφq H) (Real.exp_pos _).le

/-- Quotients of two smoothed integrals: `C¹`, bounded, with bounded derivative. -/
lemma quot_C1 {c : ℝ} (hc : 0 < c) {φ : (Fin L → Fin k → ℝ) → ℝ} (hφm : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1) {q : ℝ} (hq : 0 < q) (hφq : ∀ x, q ≤ φ x) (l : Fin L) (b : Fin k) :
    let I := ∫ u : Fin L → Fin k → ℝ, Cw L k c * rexp (-(c / 2) * S2 u)
    let z := q * ∫ u : Fin L → Fin k → ℝ, rexp (-c * S2 u)
    let T : (Fin L → Fin k → ℝ) → ℝ := fun P => (∫ H, φ H * ((H - P) l b * rexp (-c * S2 (H - P)))) / ∫ H, φ H * rexp (-c * S2 (H - P))
    0 < z ∧ (∀ P, z ≤ ∫ H, φ H * rexp (-c * S2 (H - P))) ∧ ContDiff ℝ 1 T ∧ (∀ P, |T P| ≤ I / z) ∧ ∀ P, ‖fderiv ℝ T P‖ ≤ 2 * I ^ 2 / z ^ 2 := by
  intro I z T
  have iW : Integrable (fun u : Fin L → Fin k → ℝ => Cw L k c * rexp (-(c / 2) * S2 u)) := (integrable_gaussK (half_pos hc)).const_mul _
  have iW2 : Integrable (fun u : Fin L → Fin k → ℝ => Cw L k c * rexp (c / 2 * (L * k)) * rexp (-(c / 4) * S2 u)) := (integrable_gaussK (by positivity)).const_mul _
  obtain ⟨z1, z2, z3⟩ := kerZ (L := L) (k := k) hc
  obtain ⟨n1, n2, n3⟩ := kerN hc l b
  obtain ⟨Z1, Z2, Z3⟩ := conv_C1 (μ := volume) (φ := φ) (K := fun u : Fin L → Fin k → ℝ => rexp (-c * S2 u)) (W := fun u => Cw L k c * rexp (-(c / 2) * S2 u)) (W2 := fun u => Cw L k c * rexp (c / 2 * (L * k)) * rexp (-(c / 4) * S2 u)) hφm hφ z1 iW iW2 z2 z3 (weight_loc hc)
  obtain ⟨N1, N2, N3⟩ := conv_C1 (μ := volume) (φ := φ) (K := fun u : Fin L → Fin k → ℝ => u l b * rexp (-c * S2 u)) (W := fun u => Cw L k c * rexp (-(c / 2) * S2 u)) (W2 := fun u => Cw L k c * rexp (c / 2 * (L * k)) * rexp (-(c / 4) * S2 u)) hφm hφ n1 iW iW2 n2 n3 (weight_loc hc)
  have hI0 : 0 < ∫ u : Fin L → Fin k → ℝ, rexp (-c * S2 u) := integral_exp_pos (integrable_gaussK hc)
  have hz : 0 < z := mul_pos hq hI0
  have hZ : ∀ P, z ≤ ∫ H, φ H * rexp (-c * S2 (H - P)) := fun P => Z_lower hc hφm hφ hφq P
  have hI : 0 ≤ I := (abs_nonneg _).trans (Z2 0)
  refine ⟨hz, hZ, N1.div Z1 fun P => (hz.trans_le (hZ P)).ne', fun P => ?_, fun P => ?_⟩
  · simp only [T]; rw [abs_div, abs_of_pos (hz.trans_le (hZ P))]
    exact div_le_div₀ hI (N2 P) hz (hZ P)
  · exact quot_bound N1 Z1 hz hZ (fun P => (le_abs_self _).trans (Z2 P)) N2 N3 Z3 P

end Ker

variable (M : GenModel)

/-- The bounded factor of the Gibbs density. -/
def phK (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β : ℝ) (z : Fin M.L × Fin M.s → ℝ) (H : Fin M.L → Fin M.k → ℝ) : ℝ :=
  rexp (-β * M.g (Cz M z Θ + Matrix.of H) (HsK M z))

lemma measurable_phK (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β : ℝ) :
    Measurable fun q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) => phK M Θ β q.1 q.2 := by
  have h1 : Measurable fun q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) => Cz M q.1 Θ + Matrix.of q.2 := by
    refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ?_
    have a : Measurable fun q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) => Cz M q.1 Θ l b :=
      (measurable_pi_apply b).comp ((measurable_pi_apply l).comp ((Explore.measurable_Cz M Θ).comp measurable_fst))
    have a' : Measurable fun q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) => q.2 l b := by fun_prop
    exact a.add a'
  exact Real.measurable_exp.comp ((M.gmeas.comp (h1.prodMk ((Explore.measurable_HsK M).comp measurable_fst))).const_mul (-β))

lemma gibbsDK_eq (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β τ : ℝ) (P : Fin M.L → Fin M.k → ℝ) (z : Fin M.L × Fin M.s → ℝ) (H : Fin M.L → Fin M.k → ℝ) :
    gibbsDK M Θ β τ (Matrix.of P) z H = phK M Θ β z H * rexp (-(β / (2 * τ)) * S2 (H - P)) := by
  have h : fro2 (Matrix.of H - Matrix.of P) = S2 (H - P) := rfl
  unfold gibbsDK phK
  rw [← Real.exp_add, h]; congr 1; ring

/-- Assembling the coordinates. -/
lemma pi_reg {L k : ℕ} {T : Fin L → Fin k → (Fin L → Fin k → ℝ) → ℝ} {τ B1 B2 : ℝ} (hτ : 0 < τ) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hq : ∀ l b, ContDiff ℝ 1 (T l b) ∧ (∀ P, |T l b P| ≤ B1) ∧ ∀ P, ‖fderiv ℝ (T l b) P‖ ≤ B2) :
    ContDiff ℝ 1 (fun P l b => T l b P / τ) ∧ ∀ P, ‖fderiv ℝ (fun P l b => T l b P / τ) P‖ ≤ B1 / τ + B2 / τ := by
  have hall : ContDiff ℝ 1 fun P : Fin L → Fin k → ℝ => fun l b => T l b P / τ := contDiff_pi.2 fun l => contDiff_pi.2 fun b => (hq l b).1.div_const τ
  refine ⟨hall, fun P => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  have hd := (hall.differentiable one_ne_zero P).hasFDerivAt
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  have h1 : HasFDerivAt (fun P => T l b P / τ) _ P := (prK l b).hasFDerivAt.comp P hd
  have h2 : HasFDerivAt (fun P => T l b P / τ) (τ⁻¹ • fderiv ℝ (T l b) P) P := by
    have := ((hq l b).1.differentiable one_ne_zero P).hasFDerivAt.const_mul τ⁻¹
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => div_eq_inv_mul _ _)
  have h3 := congrArg (fun A : (Fin L → Fin k → ℝ) →L[ℝ] ℝ => A v) (h1.unique h2)
  have h4 : fderiv ℝ (fun P : Fin L → Fin k → ℝ => fun l b => T l b P / τ) P v l b = τ⁻¹ * fderiv ℝ (T l b) P v := h3
  rw [h4, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ]
  have h7 : ‖fderiv ℝ (T l b) P v‖ ≤ B2 * ‖v‖ := ((fderiv ℝ (T l b) P).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hq l b).2.2 P) (norm_nonneg _))
  have h8 : 0 ≤ B1 / τ := by positivity
  calc τ⁻¹ * ‖fderiv ℝ (T l b) P v‖ ≤ τ⁻¹ * (B2 * ‖v‖) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = B2 / τ * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma phK_abs (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) {β : ℝ} (hβ : 0 < β) (z : Fin M.L × Fin M.s → ℝ) (H : Fin M.L → Fin M.k → ℝ) : |phK M Θ β z H| ≤ 1 := by
  unfold phK; rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by nlinarith [(M.gbd (Cz M z Θ + Matrix.of H) (HsK M z)).1])

lemma phK_ge (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) {β : ℝ} (hβ : 0 < β) (z : Fin M.L × Fin M.s → ℝ) (H : Fin M.L → Fin M.k → ℝ) : rexp (-β * M.G) ≤ phK M Θ β z H := by
  unfold phK; exact Real.exp_le_exp.2 (by nlinarith [(M.gbd (Cz M z Θ + Matrix.of H) (HsK M z)).2])

attribute [local irreducible] phK S2 gibbsDK

/-- The quotient of the two smoothed integrals. -/
def TK (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β c : ℝ) (z : Fin M.L × Fin M.s → ℝ) (l : Fin M.L) (b : Fin M.k) (P : Fin M.L → Fin M.k → ℝ) : ℝ :=
  (∫ H, phK M Θ β z H * ((H - P) l b * rexp (-c * S2 (H - P)))) / ∫ H, phK M Θ β z H * rexp (-c * S2 (H - P))

/-- Recentring the first moment. -/
lemma recentre {L k : ℕ} {c : ℝ} (hc : 0 < c) {φ : (Fin L → Fin k → ℝ) → ℝ} (hpm : Measurable φ) (hp1 : ∀ x, |φ x| ≤ 1) {q : ℝ} (hq : 0 < q) (hφq : ∀ x, q ≤ φ x)
    (P : Fin L → Fin k → ℝ) (l : Fin L) (b : Fin k) :
    (∫ H, H l b * (φ H * rexp (-c * S2 (H - P)))) / (∫ H, φ H * rexp (-c * S2 (H - P))) - P l b =
      (∫ H, φ H * ((H - P) l b * rexp (-c * S2 (H - P)))) / ∫ H, φ H * rexp (-c * S2 (H - P)) := by
  have hI0 : 0 < ∫ u : Fin L → Fin k → ℝ, rexp (-c * S2 u) := integral_exp_pos (integrable_gaussK hc)
  have hZ := (mul_pos hq hI0).trans_le (Z_lower hc hpm hp1 hφq P)
  have i1 : Integrable (fun H : Fin L → Fin k → ℝ => φ H * rexp (-c * S2 (H - P))) :=
    ((integrable_gaussK (L := L) (k := k) hc).comp_sub_right P).bdd_mul (c := 1) hpm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hp1 x)
  obtain ⟨n1, n2, -⟩ := kerN hc l b
  have j0 : Integrable (fun u : Fin L → Fin k → ℝ => u l b * rexp (-c * S2 u)) :=
    ((integrable_gaussK (half_pos hc)).const_mul (Cw L k c)).mono' n1.continuous.aestronglyMeasurable (ae_of_all _ n2)
  have i2 : Integrable (fun H : Fin L → Fin k → ℝ => φ H * ((H - P) l b * rexp (-c * S2 (H - P)))) :=
    (j0.comp_sub_right P).bdd_mul (c := 1) hpm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hp1 x)
  have e1 : ∫ H, H l b * (φ H * rexp (-c * S2 (H - P))) = (∫ H, φ H * ((H - P) l b * rexp (-c * S2 (H - P)))) + P l b * ∫ H, φ H * rexp (-c * S2 (H - P)) := by
    rw [← integral_const_mul, ← integral_add i2 (i1.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun H => ?_)
    simp only [Pi.sub_apply]; ring
  rw [e1, add_div, mul_div_assoc, div_self hZ.ne', mul_one, add_sub_cancel_right]

/-- `s_τ` in one coordinate. -/
lemma softProxK_eq (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ) (P : Fin M.L → Fin M.k → ℝ) (z : Fin M.L × Fin M.s → ℝ) (l : Fin M.L) (b : Fin M.k) :
    softProxK M Θ β τ (Matrix.of P) z l b = TK M Θ β (β / (2 * τ)) z l b P / τ := by
  have hc : 0 < β / (2 * τ) := by positivity
  have h := recentre hc (φ := phK M Θ β z) ((measurable_phK M Θ β).comp measurable_prodMk_left) (phK_abs M Θ hβ z) (Real.exp_pos (-β * M.G)) (phK_ge M Θ hβ z) P l b
  have hg : gibbsDK M Θ β τ (Matrix.of P) z = fun H => phK M Θ β z H * rexp (-(β / (2 * τ)) * S2 (H - P)) := funext fun H => gibbsDK_eq M Θ β τ P z H
  have h0 : softProxK M Θ β τ (Matrix.of P) z l b = ((∫ H, H l b * gibbsDK M Θ β τ (Matrix.of P) z H) / (∫ H, gibbsDK M Θ β τ (Matrix.of P) z H) - P l b) / τ := rfl
  rw [h0, hg]
  exact congrArg (· / τ) h

/-- Joint measurability of the smoothed integrals. -/
lemma int_measurable {L k : ℕ} {A : Type*} [MeasurableSpace A] {F : A → (Fin L → Fin k → ℝ) → ℝ} (hF : Measurable fun x : A × (Fin L → Fin k → ℝ) => F x.1 x.2)
    {K : (Fin L → Fin k → ℝ) → ℝ} (hK : Continuous K) :
    Measurable fun q : (Fin L → Fin k → ℝ) × A => ∫ H, F q.2 H * K (H - q.1) := by
  have m1 : Measurable fun x : ((Fin L → Fin k → ℝ) × A) × (Fin L → Fin k → ℝ) => F x.1.2 x.2 * K (x.2 - x.1.1) := by
    refine (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul (hK.measurable.comp ?_)
    fun_prop
  exact (m1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin L → Fin k → ℝ)))).measurable

lemma TK_measurable (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β c : ℝ) (l : Fin M.L) (b : Fin M.k) :
    Measurable fun q : (Fin M.L → Fin M.k → ℝ) × (Fin M.L × Fin M.s → ℝ) => TK M Θ β c q.2 l b q.1 := by
  have k1 : Continuous fun u : Fin M.L → Fin M.k → ℝ => rexp (-c * S2 u) := (contDiff_const.mul contDiff_S2).exp.continuous
  have k2 : Continuous fun u : Fin M.L → Fin M.k → ℝ => u l b * rexp (-c * S2 u) := (prK l b).continuous.mul k1
  exact (int_measurable (F := phK M Θ β) (K := fun u => u l b * rexp (-c * S2 u)) (measurable_phK M Θ β) k2).div (int_measurable (F := phK M Θ β) (K := fun u => rexp (-c * S2 u)) (measurable_phK M Θ β) k1)

lemma TK_reg (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β c : ℝ) (hβ : 0 < β) (hc : 0 < c) : ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧ ∀ z l b,
    ContDiff ℝ 1 (TK M Θ β c z l b) ∧ (∀ P, |TK M Θ β c z l b P| ≤ B1) ∧ ∀ P, ‖fderiv ℝ (TK M Θ β c z l b) P‖ ≤ B2 := by
  refine ⟨(∫ u : Fin M.L → Fin M.k → ℝ, Cw M.L M.k c * rexp (-(c / 2) * S2 u)) / (rexp (-β * M.G) * ∫ u : Fin M.L → Fin M.k → ℝ, rexp (-c * S2 u)),
    2 * (∫ u : Fin M.L → Fin M.k → ℝ, Cw M.L M.k c * rexp (-(c / 2) * S2 u)) ^ 2 / (rexp (-β * M.G) * ∫ u : Fin M.L → Fin M.k → ℝ, rexp (-c * S2 u)) ^ 2, ?_, by positivity, fun z l b => ?_⟩
  · refine div_nonneg (integral_nonneg fun u => ?_) (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun u => (Real.exp_pos _).le))
    unfold Cw; positivity
  · exact (quot_C1 hc ((measurable_phK M Θ β).comp measurable_prodMk_left) (phK_abs M Θ hβ z) (Real.exp_pos (-β * M.G)) (phK_ge M Θ hβ z) l b).2.2

/-- The smoothed maps of `def:softproxk` are admissible for `β, τ > 0` (`app:ubk`, Step 1). -/
theorem softProxK_adm (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ) :
    AdmOutK M (softProxK M Θ β τ) := by
  have hc : 0 < β / (2 * τ) := by positivity
  set c := β / (2 * τ) with hcd
  obtain ⟨B1, B2, hB1, hB2, hq⟩ := TK_reg M Θ β c hβ hc
  have hsT := softProxK_eq M Θ β τ hβ hτ
  refine ⟨?_, B1 / τ + B2 / τ, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ?_
    simp only [hsT]
    exact (TK_measurable M Θ β c l b).div_const τ
  · intro P z l b
    have h2 : softProxK M Θ β τ P z l b = TK M Θ β c z l b P / τ := hsT P z l b
    rw [h2, abs_div, abs_of_pos hτ]
    have h3 : |TK M Θ β c z l b P| / τ ≤ B1 / τ := div_le_div_of_nonneg_right ((hq z l b).2.1 P) hτ.le
    have h4 : 0 ≤ B2 / τ := by positivity
    linarith
  · intro z
    have hfun : (fun P : Fin M.L → Fin M.k → ℝ => fun l b => softProxK M Θ β τ (Matrix.of P) z l b) = fun P l b => TK M Θ β c z l b P / τ := by
      funext P l b; exact hsT P z l b
    rw [hfun]
    exact pi_reg hτ hB1 hB2 (hq z)

end GaussianComparison.Attention
