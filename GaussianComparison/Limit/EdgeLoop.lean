/- Exact loop equation for the Wishart resolvent at its moving lower edge. -/
import GaussianComparison.Limit.EdgeCoordinate
import GaussianComparison.Limit.EdgeDivergence
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ
local notation "Noise" => Fin (n*p+p+n+1) → ℝ

variable {t : ℝ}

/-- The correction for motion of the bottom eigenvalue is the last term. -/
def loop (t : ℝ) (X : MatX) :=
  p*(p+pole t X*tr t X) - ((n:ℝ)-p-1)*tr t X +
    pole t X*(tr t X^2+tr2 t X)-2*low X*(t⁻¹)^2

theorem loop_cont (ht : 0 < t) : Continuous (loop (n:=n) (p:=p) t) := by
  have hc := continuous_R (n:=n) (p:=p) ht
  have hl := continuous_low (n:=n) (p:=p)
  have hh := hc.matrix_trace
  have h2 := (hc.mul hc).matrix_trace
  unfold loop tr tr2 pole
  fun_prop

def residue (t : ℝ) (i : Fin n) (j : Fin p) (g : Noise) :=
  √p * (g (iG i j) * obs t i j g - partialObs t i j g)

theorem residue_mean (ht : 0 < t) (i : Fin n) (j : Fin p) :
    Integrable (residue t i j) (gaussPi _) ∧ (∫ g, residue t i j g ∂gaussPi _) = 0 := by
  obtain ⟨hd,hx,he⟩ := coord_ibp ht i j
  refine ⟨(hx.sub hd).const_mul _,?_⟩
  unfold residue
  rw [integral_const_mul,integral_sub hx hd,he,sub_self,mul_zero]

theorem residue_sum (ht : 0 < t) (g : Noise) (hg : regular (draw g)) :
    ∑ i, ∑ j, residue t i j g = loop t (draw g) := by
  let X := draw g
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he (i j) : residue t i j g = p*(field t X i j*X i j) -
      dField t X (Matrix.single i j 1) i j := by
    have hh : partialObs t i j g = _ := (partialObs_eq ht i j hg).deriv
    have hc : (p:ℝ)*(√p)⁻¹ = √p := by
      rw [← div_eq_mul_inv,div_eq_iff (by positivity),Real.mul_self_sqrt hp.le]
    unfold X
    rw [residue,hh,obs,draw_apply,mul_sub,← mul_assoc,← mul_assoc (√p) (√p)⁻¹,
      mul_inv_cancel₀ (by positivity),one_mul]
    linear_combination -(g (iG i j)*field t (draw g) i j)*hc
  simp_rw [he,sum_sub_distrib,← Finset.mul_sum]
  have hs : ∑ i, ∑ j, field t X i j*X i j = (field t X * Xᵀ).trace := by
    simp [Matrix.trace,Matrix.mul_apply]
  rw [hs,field_trace ht,divergence ht]
  unfold loop X
  ring

theorem loop_equation (ht : 0 < t) :
    Integrable (loop t) (Xlaw n p) ∧ (∫ X, loop t X ∂Xlaw n p) = 0 := by
  have hm := (loop_cont (n:=n) (p:=p) ht).aestronglyMeasurable (μ:=Xlaw n p)
  have hi (i : Fin n) (j : Fin p) := (residue_mean ht i j).1
  have hr (i : Fin n) := integrable_finsetSum univ (fun j _ => hi i j)
  have he : loop t ∘ draw =ᵐ[gaussPi (n*p+p+n+1)]
      (fun g => ∑ i : Fin n, ∑ j : Fin p, residue t i j g) :=
    regular_ae.mono fun g hg => (residue_sum ht g hg).symm
  constructor
  · rw [← draw_meas.integrable_comp hm]
    exact (integrable_finsetSum univ (fun i _ => hr i)).congr he.symm
  have heq : ∫ X, loop t X ∂Xlaw n p = ∫ g : Noise, (loop t ∘ draw) g ∂gaussPi _ := by
    rw [← (draw_meas (n:=n) (p:=p)).map_eq] at hm ⊢
    exact integral_map draw_meas.measurable.aemeasurable hm
  rw [heq,integral_congr_ae he,
    integral_finsetSum _ (fun i _ => hr i)]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact sum_eq_zero fun j _ => (residue_mean ht i j).2
end GaussianComparison.Limit.Edge
