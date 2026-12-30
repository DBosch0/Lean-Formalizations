import GaussianComparison.Quant.ScaleUniqueness

/-! One loss of radius for a shift derivative or a divided difference. -/
namespace GaussianComparison.Quant.DiscEstimate
open Metric Set
noncomputable section
variable {r R M : ℝ} {z w : ℂ} {f g : ℂ → ℂ}

def disc (r : ℝ) := closedBall (0:ℂ) r
def dd (f : ℂ → ℂ) (z w : ℂ) :=
  if z = w then deriv f z else (f z-f w)/(z-w)

theorem inclusion (hz : z ∈ disc r) : closedBall z (R-r) ⊆ disc R := by
  intro x hx
  apply mem_closedBall.mpr
  have h1 := mem_closedBall.mp hx
  have h2 : dist z 0 ≤ r := hz
  linarith [dist_triangle x z 0]

theorem derivative (hr : r < R) (hf : ∀ z ∈ disc R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ disc R, ‖f z‖ ≤ M) (hz : z ∈ disc r) :
    ‖deriv f z‖ ≤ M/(R-r) := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hr)
    (DifferentiableOn.diffContOnCl ?_) (fun w hw => hb w (inclusion hz (sphere_subset_closedBall hw)))
  exact fun w hw => (hf w (inclusion hz (closure_ball_subset_closedBall hw))).differentiableWithinAt

theorem divided (hr : r < R) (hf : ∀ z ∈ disc R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ disc R, ‖f z‖ ≤ M) (hz : z ∈ disc r) (hw : w ∈ disc r) :
    ‖dd f z w‖ ≤ M/(R-r) := by
  unfold dd
  split
  · exact derivative hr hf hb hz
  rename_i hn
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hf x (closedBall_subset_closedBall hr.le hx))
    (fun _ hx => derivative hr hf hb hx) (convex_closedBall _ _) hw hz

theorem both (hr : r < R) (hf : ∀ z ∈ disc R, DifferentiableAt ℂ f z)
    (hg : ∀ z ∈ disc R, DifferentiableAt ℂ g z)
    (hb : ∀ z ∈ disc R, ‖f z-g z‖ ≤ M) (hz : z ∈ disc r) (hw : w ∈ disc r) :
    ‖deriv f z - deriv g z‖ ≤ M/(R-r) ∧ ‖dd f z w - dd g z w‖ ≤ M/(R-r) := by
  have hd (x) (hx : x ∈ disc R) := (hf x hx).sub (hg x hx)
  have h1 := derivative hr hd hb hz
  have h2 := divided hr hd hb hz hw
  have hx : z ∈ disc R := closedBall_subset_closedBall hr.le hz
  have he := deriv_sub (hf z hx) (hg z hx)
  rw [he] at h1
  refine ⟨h1,?_⟩
  by_cases h : z = w
  · simpa [dd,h] using h1
  simp only [dd,h,↓reduceIte,Pi.sub_apply] at h2 ⊢
  rw [← sub_div,sub_sub_sub_comm]
  exact h2

end
end GaussianComparison.Quant.DiscEstimate
