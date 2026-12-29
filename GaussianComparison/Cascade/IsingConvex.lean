import GaussianComparison.Cascade.IsingMinimum

/-! Convexity of the constrained Ising functional and the hypercube functional. -/
open MeasureTheory Real
noncomputable section
namespace GaussianComparison.Cascade.Ising

theorem callOrder : CallOrder := by
  intro P Q h σ z a b hσ hz hp hq he k
  rcases hσ.eq_or_lt with rfl|hs
  · have := isProbabilityMeasure_tilted hp
    have := isProbabilityMeasure_tilted hq
    simp [Profile.avg,tilt] at he ⊢
    rw [he]
  let X := P.density hs hz hp
  let Y := Q.density hs hz hq
  have H : Spread X Y := by
    intro s t e u v
    change Q.m (b+σ*(s+e)) < P.m (a+σ*s) at u
    change P.m (a+σ*t) < Q.m (b+σ*(t+e)) at v
    have W := h (a+σ*s) (a+σ*t) (b-a+σ*e)
      (by rw [show a+σ*s+(b-a+σ*e) = b+σ*(s+e) by ring]; exact u)
      (by rw [show a+σ*t+(b-a+σ*e) = b+σ*(t+e) by ring]; exact v)
    exact lt_of_mul_lt_mul_left (by linarith only [W] : σ*t < σ*s) hs.le
  rw [P.avg_pdf _ _ _ _ P.cont.measurable,Q.avg_pdf _ _ _ _ Q.cont.measurable] at he
  rw [P.avg_pdf _ _ _ _ (by unfold call; have := P.cont; fun_prop),
    Q.avg_pdf _ _ _ _ (by unfold call; have := Q.cont; fun_prop)]
  exact H.prices (mul_nonneg hz hs.le) he k

theorem stepOrder : StepOrder := callOrder.stepOrder
theorem earlier : Earlier := stepOrder.earlier
theorem offDiagonal : OffDiagonal := earlier.offDiagonal

end GaussianComparison.Cascade.Ising
namespace GaussianComparison.Cascade

theorem bmConvFact : BMConvFact := bmConvFact_of_offDiagonal Ising.offDiagonal

end GaussianComparison.Cascade
