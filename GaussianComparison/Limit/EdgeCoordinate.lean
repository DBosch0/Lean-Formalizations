/- Coordinate integration by parts for the moving pole. Rademacher's theorem
suffices, so this step uses no spacing estimates or smooth eigenvectors. -/
import GaussianComparison.Limit.EdgeSource
import GaussianComparison.Limit.QRadial
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ
local notation "Noise" => Fin (n*p+p+n+1) → ℝ

def regular (X : MatX) : Prop :=
  ∀ i j, DifferentiableAt ℝ (fun s : ℝ => low (X+s • Matrix.single i j 1)) 0

theorem regular_ae :
    ∀ᵐ g : Noise ∂gaussPi _, regular (draw g) := by
  have hh := (low_lip (n:=n) (p:=p)).comp draw_lip
  have ha := hh.ae_differentiableAt (μ:=volume)
  have hv : gaussPi (n*p+p+n+1) = (volume : Measure (Noise)).withDensity
      (fun x => ∏ r, gaussianPDF 0 1 (x r)) :=
    gaussPi_var_withDensity (fun _ => 1) (fun _ => one_ne_zero)
  rw [hv]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ha] with g hg
  have hdiff : DifferentiableAt ℝ (fun x : Noise => low (draw x)) g := by
    have he : (fun x : Noise => √(low (draw x))) ^ 2 = (fun x => low (draw x)) :=
      funext fun _ => Real.sq_sqrt (low_nn _)
    rw [← he]; exact hg.pow 2
  intro i j
  let f := fun s : ℝ => g + (s*√p) • Pi.single (iG i j) 1
  have hf : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have hx : f 0 = g := by simp [f]
  have hp : (√(p:ℝ)) ≠ 0 := (sqrt_pos.mpr (by exact_mod_cast NeZero.pos p : (0:ℝ) < p)).ne'
  have he : (fun s : ℝ => low (draw g+s • Matrix.single i j 1)) =
      (fun x => low (draw x)) ∘ f := by
    funext s
    simp [f,draw_shift,hp]
  rw [he]
  exact (hx.symm ▸ hdiff : DifferentiableAt ℝ (fun x : Noise => low (draw x)) (f 0)).comp 0 hf

def partialObs (t : ℝ) (i : Fin n) (j : Fin p) (g : Noise) :=
  deriv (fun s : ℝ => obs t i j (g+s • Pi.single (iG i j) 1)) 0

set_option maxHeartbeats 1500000 in
theorem partialObs_eq {t : ℝ} (ht : 0 < t) (i : Fin n) (j : Fin p) {g : Noise}
    (h : regular (draw g)) :
    HasDerivAt (fun s : ℝ => obs t i j (g+s • Pi.single (iG i j) 1))
      ((√p)⁻¹ * dField t (draw g) (Matrix.single i j 1) i j) 0 := by
  let c := (√(p:ℝ))⁻¹
  have he : (fun s : ℝ => obs t i j (g+s • Pi.single (iG i j) 1)) =
      (fun s : ℝ => field t (draw g+s • Matrix.single i j 1) i j) ∘ (fun s => s*c) := by
    funext s
    simp [obs,c,draw_shift]
  rw [he]
  have hh := coord_derivative ht _ _ (h i j) i j
  have hu : HasDerivAt (fun s : ℝ => field t (draw g+s • Matrix.single i j 1) i j)
      (dField t (draw g) (Matrix.single i j 1) i j) (0*c) := by rw [zero_mul]; exact hh
  simpa only [one_mul,mul_comm (dField _ _ _ _ _)] using hu.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const c)

theorem coord_ibp {t : ℝ} (ht : 0 < t) (i : Fin n) (j : Fin p) :
    Integrable (partialObs t i j) (gaussPi _) ∧
    Integrable (fun g : Noise => g (iG i j)*obs t i j g) (gaussPi _) ∧
    (∫ g, partialObs t i j g ∂gaussPi _) =
      ∫ g : Noise, g (iG i j)*obs t i j g ∂gaussPi _ := by
  have hc : Continuous (obs t i j) := by
    have hh := (continuous_field (n:=n) (p:=p) ht).comp draw_lip.continuous
    exact (continuous_apply j).comp ((continuous_apply i).comp hh)
  exact weak_stein (iG i j) hc (by positivity : 0 ≤ (p:ℝ)*(p*t⁻¹))
    (obs_bound ht i j) ((exp_size 2).const_mul (lip n p t)) (obs_lip ht i j)
    (regular_ae.mono fun _ h => (partialObs_eq ht i j h).differentiableAt)
end GaussianComparison.Limit.Edge
