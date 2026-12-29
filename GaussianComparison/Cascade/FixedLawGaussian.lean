import GaussianComparison.Cascade.SoftmaxCurvature

/-! Gaussian acceleration term for a finite spin and leaf space. The shift
in GI.Ht can be absorbed into the weights at the fixed interpolation point. -/
open MeasureTheory Finset GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : ∃ i, 0 < w i)

omit [DecidableEq I] in
private lemma av_mean (w h u : I → ℝ) :
    GI.Av w 1 (fun x => u (x 0)) h = mean (GI.pr w h) u := by
  unfold GI.Av mean
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) I).symm]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

include hw hw0 in
private lemma av_cov (h a u : I → ℝ) :
    GI.Av w 2 (fun x => u (x 0) * GI.rd (s := 1) a x) h = cov (GI.pr w h) a u := by
  let H := fun t : ℝ => fun i => h i + t * a i
  have hd : ∀ i, HasDerivAt (fun t => H t i) (a i) 0 := by
    intro i
    simpa [H] using ((hasDerivAt_id' (0:ℝ)).mul_const (a i)).const_add (h i)
  have ha := GI.hasDerivAt_Av hw hw0 hd (s := 1) (fun x => u (x 0))
  have hb : HasDerivAt (fun t => mean (GI.pr w (H t)) u) (cov (GI.pr w (H 0)) a u) 0 :=
    HasDerivAt.fun_sum fun i _ => (gibbs_deriv hw hw0 hd i).mul_const _
  simp_rw [av_mean] at ha
  have he := ha.unique hb
  rw [show H 0 = h by funext i; simp [H]] at he
  exact he

include hw hw0 in
theorem gibbs_ibp (A : I → J → ℝ) (j : J) (u : I → ℝ) :
    (∫ x, x j * mean (GI.pr w (GI.Ht A A 0 x)) u ∂gaussV (E := J) 1) =
    ∫ x, cov (GI.pr w (GI.Ht A A 0 x)) (fun i => A i j) u ∂gaussV (E := J) 1 := by
  have h := GI.ibp_Av A A hw hw0 0 j (s := 1) (fun x => u (x 0))
  simp_rw [← av_mean, ← av_cov hw hw0]
  simpa only [Fin.castSucc_zero, GI.cf,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero] using h

omit [DecidableEq I] [DecidableEq J] in
private lemma contract (p : I → ℝ) (A C : I → J → ℝ) :
    ∑ j, cov p (fun i => A i j) (fun i => C i j) =
      ∑ i, p i * ((∑ j, A i j * C i j) - ∑ l, p l * ∑ j, A l j * C i j) := by
  unfold cov B ctr mean
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, sub_mul, sum_mul, sum_sub_distrib, ← mul_sum]
  rw [sum_comm (f := fun j l => p l * (A l j * C i j))]
  simp only [← mul_sum]

include hw hw0 in
/-- Write A, D and C for the factor of the Gaussian covariance and its
first two derivatives. For an affine covariance one can take a factor
with C Aᵀ = −D Dᵀ at the interpolation point. -/
theorem acceleration (A D C : I → J → ℝ)
    (h : ∀ l i, (∑ j, A l j * C i j) = -(∑ j, D l j * D i j)) :
    (∫ x, mean (GI.pr w (GI.Ht A A 0 x)) (fun i => ∑ j, x j * C i j)
      ∂gaussV (E := J) 1) =
    -(∫ x, ∑ j, cov (GI.pr w (GI.Ht A A 0 x)) (fun i => D i j) (fun i => D i j)
      ∂gaussV (E := J) 1) := by
  let p := fun x => GI.pr w (GI.Ht A A 0 x)
  have e (x : J → ℝ) : mean (p x) (fun i => ∑ j, x j * C i j) =
      ∑ j, x j * mean (p x) (fun i => C i j) := by
    simp only [mean, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  change (∫ x, mean (p x) _ ∂gaussV (E := J) 1) = _
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ => by
    simp_rw [p, ← av_mean]
    exact GI.integrable_coord_Av A A hw hw0 0 j _)]
  simp_rw [p, gibbs_ibp hw hw0 A]
  rw [← integral_finsetSum _ (fun j _ => by
    simp_rw [← av_cov hw hw0]
    exact GI.integrable_Av A A hw hw0 0 _), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [contract _ A C, contract _ D D]
  simp only [h, mul_neg, sum_neg_distrib]
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring
end GaussianComparison.Cascade.FixedLaw
