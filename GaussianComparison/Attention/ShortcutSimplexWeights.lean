import GaussianComparison.Attention.ShortcutSimplexStep

/-! Paper VII. Weighted coordinate comparison without diagonalising products. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def upperFast (δ : ℝ) (z : Plane) := |z.1|+4*|δ| *|z.2|
def lowerFast (δ : ℝ) (z : Plane) := z.1-4*|δ| *|z.2|
def stepLoss (δ : ℝ) (z : Plane) := 28*‖z‖^2+δ^2

variable {ρ δ : ℝ} {z : Plane} {A C u v : ℝ}

theorem StepCoeffs.fast_abs (h : StepCoeffs ρ δ z A C u v) :
    |(signedPlane ρ δ 1 z).1| ≤ A*|z.1|+0.16*|δ| *|z.2| ∧
    A*z.1-0.16*|δ| *|z.2| ≤ (signedPlane ρ δ 1 z).1 := by
  have hb : |δ*u*z.2| ≤ 0.16*|δ| *|z.2| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [h.right.1] : 0 ≤ u),mul_comm |δ|]
    gcongr
    exact h.right.2
  rw [h.form]
  simp only
  constructor
  · refine (abs_add_le _ _).trans (add_le_add ?_ hb)
    rw [abs_mul,abs_of_nonneg (by linarith [h.upper.1] : 0 ≤ A)]
  · linarith [(abs_le.mp hb).1]

theorem StepCoeffs.slow_abs (h : StepCoeffs ρ δ z A C u v) :
    |(signedPlane ρ δ 1 z).2| ≤ 0.16*|δ| *|z.1|+C*|z.2| := by
  rw [h.form]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [h.left.1] : 0 ≤ v),mul_comm |δ|]
    gcongr
    exact h.left.2
  · rw [abs_mul,abs_of_nonneg (by linarith [h.lower.1] : 0 ≤ C)]

theorem StepCoeffs.gap (h : StepCoeffs ρ δ z A C u v) :
    0.16*|δ| *|z.2|+4*|δ| *(C*|z.2|) ≤ (A-0.01)*(4*|δ| *|z.2|) := by
  have he := mul_le_mul_of_nonneg_right (by linarith [h.upper.1,h.lower.2] : C+0.05 ≤ A)
    (by positivity : 0 ≤ |δ| *|z.2|)
  linarith

theorem SmallOn.upper_step (h : SmallOn ρ δ z) :
    upperFast δ (signedPlane ρ δ 1 z) ≤
      (fastGain ρ+stepLoss δ z)*upperFast δ z := by
  obtain ⟨A,C,u,v,k⟩ := h.coeffs
  unfold upperFast stepLoss
  refine (add_le_add k.fast_abs.1
    (mul_le_mul_of_nonneg_left k.slow_abs (by positivity : 0 ≤ 4*|δ|))).trans ?_
  have he : A+δ^2 ≤ fastGain ρ+(28*‖z‖^2+δ^2) := by linarith [(abs_le.mp k.fast).2]
  have ht := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ |z.1|+4*|δ| *|z.2|)
  have hi : 4*|δ| *(0.16*|δ| *|z.1|) ≤ δ^2*|z.1| := by
    rw [← sq_abs δ]
    nlinarith [show 0 ≤ |δ|^2*|z.1| by positivity]
  linarith [k.gap,show 0 ≤ |δ| *|z.2| by positivity,show 0 ≤ δ^2*|δ| *|z.2| by positivity]

theorem SmallOn.lower_step (h : SmallOn ρ δ z) (hz : 0 ≤ lowerFast δ z) :
    (fastGain ρ-stepLoss δ z)*lowerFast δ z ≤ lowerFast δ (signedPlane ρ δ 1 z) := by
  obtain ⟨A,C,u,v,k⟩ := h.coeffs
  have hm : 0 ≤ z.1 := by
    unfold lowerFast at hz
    exact (by positivity : 0 ≤ 4*|δ| *|z.2|).trans (sub_nonneg.mp hz)
  have he : fastGain ρ-stepLoss δ z ≤ A-δ^2 := by
    unfold stepLoss
    linarith [(abs_le.mp k.fast).1]
  refine (mul_le_mul_of_nonneg_right he hz).trans ?_
  unfold lowerFast
  refine le_trans ?_ (sub_le_sub k.fast_abs.2
    (mul_le_mul_of_nonneg_left k.slow_abs (by positivity : 0 ≤ 4*|δ|)))
  rw [abs_of_nonneg hm]
  have hi : 4*|δ| *(0.16*|δ| *z.1) ≤ δ^2*z.1 := by
    rw [← sq_abs δ]
    nlinarith [show 0 ≤ |δ|^2*z.1 by positivity]
  have hd : δ^2 ≤ 0.01 := by nlinarith [sq_abs δ,h.mix,abs_nonneg δ]
  linarith [k.gap,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 4*|δ| *|z.2|)]


theorem SmallOn.positive_step (h : SmallOn ρ δ z) (hd : 0 ≤ δ)
    (hm : 0 ≤ z.1) (hc : 0 ≤ z.2) :
    let w := signedPlane ρ δ 1 z
    0 ≤ w.1 ∧ 0 ≤ w.2 ∧
      (fastGain ρ-stepLoss δ z)*z.1 ≤ w.1 ∧
      (slowGain ρ-stepLoss δ z)*z.2 ≤ w.2 ∧ 0.14*(z.1+δ*z.2) ≤ w.1 := by
  obtain ⟨A,C,u,v,k⟩ := h.coeffs
  have ha : fastGain ρ-stepLoss δ z ≤ A := by
    unfold stepLoss
    nlinarith [(abs_le.mp k.fast).1]
  have hb : slowGain ρ-stepLoss δ z ≤ C := by
    unfold stepLoss
    nlinarith [(abs_le.mp k.slow).1]
  have hp : 0.14 ≤ A := by linarith [k.upper.1]
  have ha' : 0 < A := by linarith
  have hb' : 0 < C := by linarith [k.lower.1]
  have hu : 0 < u := by linarith [k.right.1]
  have hv : 0 < v := by linarith [k.left.1]
  rw [k.form]
  refine ⟨by dsimp; positivity,by dsimp; positivity,
    (mul_le_mul_of_nonneg_right ha hm).trans (le_add_of_nonneg_right (by positivity)),
    (mul_le_mul_of_nonneg_right hb hc).trans (le_add_of_nonneg_left (by positivity)),?_⟩
  dsimp
  linarith [mul_le_mul_of_nonneg_right hp hm,
    mul_le_mul_of_nonneg_right k.right.1 (mul_nonneg hd hc)]

theorem SmallOn.slow_upper (h : SmallOn ρ δ z) :
    |(signedPlane ρ δ 1 z).2| ≤
      0.16*|δ| *upperFast δ z+(slowGain ρ+stepLoss δ z)*|z.2| := by
  obtain ⟨A,C,u,v,k⟩ := h.coeffs
  have ha : |z.1| ≤ upperFast δ z := le_add_of_nonneg_right (by positivity)
  have hb : C ≤ slowGain ρ+stepLoss δ z := by
    unfold stepLoss
    nlinarith [(abs_le.mp k.slow).2]
  exact k.slow_abs.trans (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))

end
end GaussianComparison.Attention.Shortcut
