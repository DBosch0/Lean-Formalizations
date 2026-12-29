/- A Gaussian shift argument for a.e. differentiable observables. -/
import GaussianComparison.Limit.CubeSMPhi
import GaussianComparison.Limit.HierRec
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {m : ℕ}

def size (x : Fin m → ℝ) := ∑ k, |x k|

theorem size_nn (x : Fin m → ℝ) : 0 ≤ size x := sum_nonneg fun _ _ => abs_nonneg _

theorem size_dom (x : Fin m → ℝ) (i : Fin m) : |x i| ≤ size x :=
  single_le_sum (f:=fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem exp_size (c : ℝ) : Integrable (fun x => exp (c*size x)) (gaussPi m) :=
  integrable_exp_sum_abs c

theorem tilt_derivative (i : Fin m) {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    {C : ℝ} (_hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C*exp (size x)) :
    Integrable (fun x => x i*f x) (gaussPi m) ∧
    HasDerivAt (fun s : ℝ => ∫ x, exp (s*x i)*f x ∂gaussPi m)
      (∫ x, x i*f x ∂gaussPi m) 0 := by
  let F := fun (s : ℝ) x => exp (s*x i)*f x
  let D := fun (s : ℝ) x => exp (s*x i)*x i*f x
  have hi : Integrable f (gaussPi m) := by
    refine ((exp_size 1).const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa using hb x
  have hd : ∀ᵐ x ∂gaussPi m, ∀ s ∈ Set.Ioo (-1:ℝ) 1, |D s x| ≤ C*exp (3*size x) := by
    refine ae_of_all _ fun x s hs => ?_
    have h1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
    have h2 : s*x i ≤ size x := (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (size_dom x i))
    have h3 : |x i| ≤ exp (size x) :=
      (size_dom x i).trans (by linarith [Real.add_one_le_exp (size x)])
    unfold D; rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    calc
      _ ≤ exp (size x)*exp (size x)*(C*exp (size x)) :=
        mul_le_mul (mul_le_mul (exp_le_exp.mpr h2) h3 (abs_nonneg _) (by positivity))
          (hb x) (abs_nonneg _) (by positivity)
      _ = _ := by rw [show 3*size x = size x+size x+size x by ring,exp_add,exp_add]; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=gaussPi m)
    (F:=F) (F':=D) (bound:=fun x => C*exp (3*size x)) (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)
    (Eventually.of_forall fun s => (show Continuous (F s) by unfold F; fun_prop).aestronglyMeasurable)
    (by simpa [F] using hi)
    (show Continuous (D 0) by unfold D; fun_prop).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hd)
    ((exp_size 3).const_mul C)
    (ae_of_all _ fun x s _ => by
      simpa [F,D] using (((hasDerivAt_id' s).mul_const (x i)).exp.mul_const (f x)))
  simpa [F,D] using h

theorem weak_stein (i : Fin m) {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C*exp (size x))
    {B : (Fin m → ℝ) → ℝ} (hi : Integrable B (gaussPi m))
    (hl : ∀ x, LipschitzOnWith (Real.nnabs (B x))
      (fun s : ℝ => f (x+s • Pi.single i 1)) (Set.Ioo (-1) 1))
    (hd : ∀ᵐ x ∂gaussPi m, DifferentiableAt ℝ (fun s : ℝ => f (x+s • Pi.single i 1)) 0) :
    let D := fun x => deriv (fun s : ℝ => f (x+s • Pi.single i 1)) 0
    Integrable D (gaussPi m) ∧ Integrable (fun x => x i*f x) (gaussPi m) ∧
      (∫ x, D x ∂gaussPi m) = ∫ x, x i*f x ∂gaussPi m := by
  intro D
  let g := fun (s : ℝ) (x : Fin m → ℝ) => f (x+s • Pi.single i 1)
  have hm : Measurable D := by
    have hh := measurable_deriv_with_param (f:=fun x s => g s x)
      (by unfold Function.uncurry g; fun_prop)
    exact hh.comp (measurable_id.prodMk measurable_const)
  have h0 : Integrable f (gaussPi m) := by
    refine ((exp_size 1).const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa using hb x
  obtain ⟨hD,hg⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ:=gaussPi m)
    (F:=g) (F':=D) (bound:=B) (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)
    (Eventually.of_forall fun s => (show Continuous (g s) by unfold g; fun_prop).aestronglyMeasurable)
    (by simpa [g] using h0) hm.aestronglyMeasurable (ae_of_all _ hl) hi
    (hd.mono fun _ h => h.hasDerivAt)
  obtain ⟨hx,he⟩ := tilt_derivative i hf hc hb
  refine ⟨hD,hx,?_⟩
  have eq : (fun s : ℝ => ∫ x, exp (s*x i)*f x ∂gaussPi m) =
      fun s => exp (s^2/2)*(∫ x, g s x ∂gaussPi m) := by
    funext s
    have h := CubeSM.gauss_shift (s • (Pi.single i (1:ℝ) : Fin m → ℝ)) f
    have hw : ∑ j, ((s • (Pi.single i (1:ℝ) : Fin m → ℝ)) j)^2 = s^2 := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hw] at h
    simpa only [smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul] using h
  rw [eq] at he
  simpa using (((((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2).exp.mul hg).unique he)
end GaussianComparison.Limit.Edge
