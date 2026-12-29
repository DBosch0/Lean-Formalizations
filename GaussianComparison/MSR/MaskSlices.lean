import GaussianComparison.MSR.MaskDerivative
import GaussianComparison.MSR.MaskUniformObs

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
set_option maxHeartbeats 150000

namespace GaussianComparison.MSR



open Fs SGDPop
variable {M : ℕ}
lemma SGDPop.maskC1_L (D : SGDPop M) (p : Pat M) {Cy : ℝ} (hCy : 0 ≤ Cy)
    (hcd : ContDiff ℝ 1 fun q : ℝ × ℝ => D.G.lp q.1 q.2)
    (hdy : ∀ y u, |deriv (fun y' => D.G.lp y' u) y| ≤ Cy) :
    RowFamC1 (D.famL.slice p) ((Fintype.card (Fin M × Fin 3) : ℝ) * D.cm * Cy) where
  hC := by have := D.cm_nonneg; positivity
  hcd := by
    have e : ∀ q : ℝ × EuclideanSpace ℝ (SK M),
        ((D.famL.slice p).R q.1).gr ((sgdCols M).YL.Pr q.2) =
          (sgdL M).Js ((sgdCols M).YL.Pr q.2) + pat p +
          ∑ t : Fin M × Fin 3, ((D.cfL p t) * D.G.lp q.1 ((sgdCols M).YL.Pr q.2 (t.1.castSucc, Z))) •
            ev ((t.1.castSucc, Fs.V) : SK M) := fun q => by
      have hz : ∀ t : Fin M × Fin 3, (sgdCols M).YL.Pr q.2 (t.1.castSucc, Fs.V) = 0 := fun t =>
        (D.rowsL_ok (q.1,p)).d_zero q.2 t
      have hc : (D.rowsL (q.1,p)).c = pat p := rfl
      show (D.rowsL (q.1,p)).gr ((sgdCols M).YL.Pr q.2) = _
      rw [RowN.gr_primal fun t => hz t, hc]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0 : (D.rowsL (q.1,p)).φ t ((sgdCols M).YL.Pr q.2 (t.1.castSucc, Z)) =
          (D.cfL p t) * D.G.lp q.1 ((sgdCols M).YL.Pr q.2 (t.1.castSucc, Z)) := by
        show (D.cfL p t) * D.G.lp q.1 _ - 0 * _ = _; ring
      have hp' : (D.rowsL (q.1,p)).p t = (t.1.castSucc, Z) := rfl
      have hd' : (D.rowsL (q.1,p)).d t = (t.1.castSucc, Fs.V) := rfl
      rw [hp', hd', h0]
    simp_rw [e]
    have hP : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (SK M) => (sgdCols M).YL.Pr q.2 :=
      (sgdCols M).YL.Pr.contDiff.comp contDiff_snd
    refine (((sgdL M).Js.contDiff.comp hP).add contDiff_const).add (contDiff_finsetSum fun t _ => ?_)
    have hu : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (SK M) =>
        (D.cfL p t) * D.G.lp q.1 ((sgdCols M).YL.Pr q.2 (t.1.castSucc, Z)) :=
      contDiff_const.mul (hcd.comp (contDiff_fst.prodMk ((co (t.1.castSucc, Z)).contDiff.comp hP)))
    exact hu.smul contDiff_const
  hbd y v := by
    have := D.cm_nonneg
    have e : (fun y' : ℝ => ((D.famL.slice p).R y').gr ((sgdCols M).YL.Pr v)) =
        fun y' => (sgdL M).Js ((sgdCols M).YL.Pr v) + pat p +
          ∑ t : Fin M × Fin 3, ((D.cfL p t) * D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) •
            ev ((t.1.castSucc, Fs.V) : SK M) := funext fun y' => by
      have hz : ∀ t : Fin M × Fin 3, (sgdCols M).YL.Pr v (t.1.castSucc, Fs.V) = 0 := fun t =>
        (D.rowsL_ok (y',p)).d_zero v t
      have hc : (D.rowsL (y',p)).c = pat p := rfl
      show (D.rowsL (y',p)).gr ((sgdCols M).YL.Pr v) = _
      rw [RowN.gr_primal fun t => hz t, hc]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0 : (D.rowsL (y',p)).φ t ((sgdCols M).YL.Pr v (t.1.castSucc, Z)) =
          (D.cfL p t) * D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z)) := by
        show (D.cfL p t) * D.G.lp y' _ - 0 * _ = _; ring
      have hp' : (D.rowsL (y',p)).p t = (t.1.castSucc, Z) := rfl
      have hd' : (D.rowsL (y',p)).d t = (t.1.castSucc, Fs.V) := rfl
      rw [hp', hd', h0]
    rw [e]
    have hd_sum : HasDerivAt
        (fun y' : ℝ => (sgdL M).Js ((sgdCols M).YL.Pr v) + pat p +
          ∑ t : Fin M × Fin 3, ((D.cfL p t) * D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) •
            ev ((t.1.castSucc, Fs.V) : SK M))
        (∑ t : Fin M × Fin 3, ((D.cfL p t) * deriv (fun y' => D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) y) •
          ev ((t.1.castSucc, Fs.V) : SK M)) y := by
      have ht : ∀ t : Fin M × Fin 3, HasDerivAt
          (fun y' : ℝ => ((D.cfL p t) * D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) •
            ev ((t.1.castSucc, Fs.V) : SK M))
          (((D.cfL p t) * deriv (fun y' => D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) y) •
            ev ((t.1.castSucc, Fs.V) : SK M)) y := fun t => by
        have hdiff : DifferentiableAt ℝ (fun y' : ℝ => D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) y :=
          (hcd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero y
        exact (hdiff.hasDerivAt.const_mul (D.cfL p t)).smul_const _
      exact (HasDerivAt.fun_sum fun t _ => ht t).const_add ((sgdL M).Js ((sgdCols M).YL.Pr v) + pat p)
    rw [hd_sum.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, Real.norm_eq_abs]
    have hnorm : ‖∑ t : Fin M × Fin 3, ((D.cfL p t) * deriv (fun y' => D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) y) •
        ev ((t.1.castSucc, Fs.V) : SK M)‖ ≤ (Fintype.card (Fin M × Fin 3) : ℝ) * D.cm * Cy := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ t : Fin M × Fin 3, ‖((D.cfL p t) * deriv (fun y' => D.G.lp y' ((sgdCols M).YL.Pr v (t.1.castSucc, Z))) y) •
          ev ((t.1.castSucc, Fs.V) : SK M)‖ ≤ D.cm * Cy := fun t => by
        rw [norm_smul, norm_ev, mul_one, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (D.abs_cfL p t) (hdy y _) (abs_nonneg _) D.cm_nonneg
      refine (Finset.sum_le_sum fun t _ => hterm t).trans ?_
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
      exact le_rfl
    calc |h| * ‖∑ t : Fin M × Fin 3, _‖ ≤ |h| * ((Fintype.card (Fin M × Fin 3) : ℝ) * D.cm * Cy) :=
          mul_le_mul_of_nonneg_left hnorm (abs_nonneg h)
      _ = (Fintype.card (Fin M × Fin 3) : ℝ) * D.cm * Cy * |h| := by ring

lemma SGDPop.maskC1_R (D : SGDPop M) (p : Pat M) : RowFamC1 (D.famR.slice p) 1 := by
  let G := fun v : EuclideanSpace ℝ (SK M) => (sgdR M).Js ((sgdR M).Pr v) - pat p +
    ∑ t : Fin M × Fin 3, (D.cfR t * D.G.rp ((sgdR M).Pr v (pR' t)) -
      lnR p t * ((sgdR M).Pr v (pR' t))) • ev (dR' t)
  have e : ∀ w v, ((D.famR.slice p).R w).gr ((sgdCols M).YR.Pr v) =
      G v + (-w) • ev (0, Wh) := fun w v => by
    change (D.rowsR (w,p)).gr ((sgdR M).Pr v) = _
    rw [RowN.gr_primal ((D.rowsR_ok (w,p)).d_zero v)]
    unfold G
    change (sgdR M).Js _ + (-w • ev (0, Wh) - pat p) + _ = _
    abel
  refine ⟨zero_le_one, ?_, ?_⟩
  · have hG : ContDiff ℝ 1 G := by
      refine (((sgdR M).Js.contDiff.comp (sgdR M).Pr.contDiff).sub contDiff_const).add
        (contDiff_finsetSum fun t _ => ?_)
      have hp := (co (pR' t)).contDiff (𝕜 := ℝ) (n := 1) |>.comp (sgdR M).Pr.contDiff
      exact ((contDiff_const.mul ((D.G.hrp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp hp)).sub
        (contDiff_const.mul hp)).smul contDiff_const
    simp_rw [e]
    exact (hG.comp contDiff_snd).add (contDiff_fst.neg.smul contDiff_const)
  · intro w v
    simp_rw [e]
    have hd : HasDerivAt (fun x : ℝ => G v + -x • ev ((0,Wh) : SK M)) ((-1 : ℝ) • ev ((0,Wh) : SK M)) w := ((hasDerivAt_id' w).neg.smul_const (ev ((0, Wh) : SK M))).const_add (G v)
    change ‖fderiv ℝ (fun x => G v + -x • ev ((0,Wh) : SK M)) w‖ ≤ 1
    rw [hd.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    simp [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_ev]

end GaussianComparison.MSR
