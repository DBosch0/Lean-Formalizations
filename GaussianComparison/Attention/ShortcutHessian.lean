import Mathlib

/-! Paper VII, empirical two-token loss. Hessians are derivatives of gradients. -/
namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def symOp (x y : E) : E →L[ℝ] E :=
  (innerSL ℝ x).smulRight y + (innerSL ℝ y).smulRight x

theorem sym_apply (x y w : E) : symOp x y w = ⟪x,w⟫_ℝ • y + ⟪y,w⟫_ℝ • x := rfl

def logit (x p w : E) := ⟪x,w⟫_ℝ * ⟪p,w⟫_ℝ
def residual (t l : ℝ) := sigmoid l - 1/2 - t
def score (k t l : ℝ) := k * residual t l * (sigmoid l * (1-sigmoid l))
def rowLoss (x p : E) (k t : ℝ) (w : E) := k/2 * (residual t (logit x p w))^2
def rowGrad (x p : E) (k t : ℝ) (w : E) :=
  score k t (logit x p w) • symOp x p w

theorem logit_deriv (x p w : E) :
    HasFDerivAt (logit x p) (innerSL ℝ (symOp x p w)) w := by
  apply ((innerSL ℝ x).hasFDerivAt.mul (innerSL ℝ p).hasFDerivAt).congr_fderiv
  ext v
  simp only [add_apply, smul_apply,
    innerSL_apply_apply, sym_apply,inner_add_left,real_inner_smul_left,smul_eq_mul]

theorem row_deriv (x p : E) (k t : ℝ) (w : E) :
    HasFDerivAt (rowLoss x p k t) (innerSL ℝ (rowGrad x p k t w)) w := by
  have h : HasDerivAt (fun l => k/2 * residual t l ^ 2) (score k t (logit x p w))
      (logit x p w) := by
    convert (((((hasDerivAt_sigmoid (logit x p w)).sub_const (1/2)).sub_const t).pow 2).const_mul
      (k/2)) using 1
    · rfl
    simp [score,residual]
    ring
  apply (h.comp_hasFDerivAt w (logit_deriv x p w)).congr_fderiv
  ext v
  simp [rowGrad,innerSL_apply_apply]

theorem row_second (x p : E) (k t : ℝ) :
    HasFDerivAt (rowGrad x p k t) ((-k*t/4) • symOp x p) 0 := by
  have dif : Differentiable ℝ (score k t) := by
    unfold score residual
    fun_prop (disch := exact differentiable_sigmoid)
  have h := ((dif (logit x p 0)).hasDerivAt.comp_hasFDerivAt 0 (logit_deriv x p 0)).smul
    (symOp x p).hasFDerivAt
  apply h.congr_fderiv
  ext v
  simp [logit,score,residual,sigmoid_zero]
  module

/-- Unshifted tokens and fixed diagonal target deviations. -/
structure Example (E : Type*) where
  x : E
  y : E
  k : ℝ
  t : ℝ
  s : ℝ

namespace Example
variable (X : Example E)
def p := X.x-X.y
def weighted := X.t • X.x - X.s • X.y
def total := X.t+X.s
def loss (u w : E) :=
  rowLoss (X.x+u) (X.p+2 • u) X.k X.t w +
  rowLoss (X.y-u) (-(X.p+2 • u)) X.k X.s w
def grad (u w : E) :=
  rowGrad (X.x+u) (X.p+2 • u) X.k X.t w +
  rowGrad (X.y-u) (-(X.p+2 • u)) X.k X.s w
def hess (u : E) :=
  (-X.k/4) • symOp (X.p+2 • u) (X.weighted+X.total • u)
def cross (u : E) :=
  (X.k/4) • (X.total • X.p + 2 • X.weighted + (2*X.total) • u)

theorem loss_deriv (u w : E) :
    HasFDerivAt (X.loss u) (innerSL ℝ (X.grad u w)) w := by
  unfold loss grad
  rw [map_add]
  exact (row_deriv _ _ _ _ _).add (row_deriv _ _ _ _ _)

theorem grad_zero (u : E) : X.grad u 0 = 0 := by simp [grad,rowGrad]

theorem grad_deriv (u : E) : HasFDerivAt (X.grad u) (X.hess u) 0 := by
  apply ((row_second (X.x+u) (X.p+2 • u) X.k X.t).add
    (row_second (X.y-u) (-(X.p+2 • u)) X.k X.s)).congr_fderiv
  ext w
  simp only [hess,weighted,total,add_apply,smul_apply,
    sym_apply,inner_neg_left,inner_add_left,inner_sub_left,real_inner_smul_left]
  module

theorem perturbation (u : E) : X.hess u - X.hess 0 = -symOp u (X.cross u) := by
  ext w
  simp only [hess,cross,sub_apply,neg_apply,
    smul_apply,sym_apply,smul_zero,add_zero,
    inner_add_left,real_inner_smul_left,two_smul]
  module
end Example

variable {ι : Type*} [Fintype ι]

def empirical (X : ι → Example E) (ρ : ℝ) (u w : E) : ℝ :=
  ρ/2 * ‖w‖^2 + (Fintype.card ι : ℝ)⁻¹ * ∑ i, (X i).loss u w

def empGrad (X : ι → Example E) (ρ : ℝ) (u w : E) :=
  ρ • w + (Fintype.card ι : ℝ)⁻¹ • ∑ i, (X i).grad u w

def empHess (X : ι → Example E) (ρ : ℝ) (u : E) : E →L[ℝ] E :=
  ρ • ContinuousLinearMap.id ℝ E + (Fintype.card ι : ℝ)⁻¹ • ∑ i, (X i).hess u

def empCross (X : ι → Example E) (u : E) :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, (X i).cross u

theorem ridge_deriv (ρ : ℝ) (w : E) :
    HasFDerivAt (fun v : E => ρ/2 * ‖v‖^2) (innerSL ℝ (ρ • w)) w := by
  have hd := ((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).const_smul (ρ/2)
  simp only [id_eq,real_inner_self_eq_norm_sq] at hd
  apply hd.congr_fderiv
  ext v
  simp [innerSL_apply_apply, fderivInnerCLM_apply, real_inner_comm v w]
  ring

theorem empirical_deriv (X : ι → Example E) (ρ : ℝ) (u w : E) :
    HasFDerivAt (empirical X ρ u) (innerSL ℝ (empGrad X ρ u w)) w := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (X i).loss_deriv u w)
  apply ((ridge_deriv ρ w).add (h.const_smul (Fintype.card ι : ℝ)⁻¹)).congr_fderiv
  simp [empGrad,map_sum]

theorem empirical_gradient [CompleteSpace E] (X : ι → Example E) (ρ : ℝ) (u : E) :
    gradient (empirical X ρ u) = empGrad X ρ u := by
  funext w
  apply HasGradientAt.gradient
  exact hasGradientAt_iff_hasFDerivAt.mpr (empirical_deriv X ρ u w)

theorem empirical_hessian (X : ι → Example E) (ρ : ℝ) (u : E) :
    HasFDerivAt (empGrad X ρ u) (empHess X ρ u) 0 := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (X i).grad_deriv u)
  exact ((hasFDerivAt_id (0:E)).const_smul ρ).add (h.const_smul (Fintype.card ι : ℝ)⁻¹)

theorem hess_zero (X : ι → Example E) (ρ : ℝ) :
    empHess X ρ 0 = ρ • ContinuousLinearMap.id ℝ E -
      (1/4:ℝ) • ((Fintype.card ι : ℝ)⁻¹ •
      ∑ i, (X i).k • symOp (X i).p (X i).weighted) := by
  simp only [empHess, Example.hess,smul_zero,add_zero,Finset.smul_sum,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  module

theorem hess_shift (X : ι → Example E) (ρ : ℝ) (u : E) :
    empHess X ρ u - empHess X ρ 0 = -symOp u (empCross X u) := by
  unfold empHess
  rw [add_sub_add_left_eq_sub,← smul_sub,← Finset.sum_sub_distrib]
  simp_rw [Example.perturbation]
  ext w
  simp [sym_apply,empCross,real_inner_smul_left,sum_inner,Finset.smul_sum,Finset.sum_smul,
    Finset.sum_add_distrib,smul_smul, mul_comm]


def update (X : ι → Example E) (ρ : ℝ) (u w : E) := w - (2:ℝ) • empGrad X ρ u w

def linearStep (X : ι → Example E) (ρ : ℝ) (u : E) :=
  ContinuousLinearMap.id ℝ E - (2:ℝ) • empHess X ρ u

def comm (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  (4:ℝ) • (A.comp B - B.comp A)

@[simp] theorem update_zero (X : ι → Example E) (ρ : ℝ) (u : E) :
    update X ρ u 0 = 0 := by simp [update,empGrad,Example.grad_zero]

theorem update_deriv (X : ι → Example E) (ρ : ℝ) (u : E) :
    HasFDerivAt (update X ρ u) (linearStep X ρ u) 0 :=
  (hasFDerivAt_id (0:E)).sub ((empirical_hessian X ρ u).const_smul (2:ℝ))

theorem composition_deriv (X : ι → Example E) (ρ : ℝ) (u v : E) :
    HasFDerivAt (fun w => update X ρ u (update X ρ v w))
      ((linearStep X ρ u).comp (linearStep X ρ v)) 0 :=
  by
    have h : HasFDerivAt (update X ρ u) (linearStep X ρ u) (update X ρ v 0) := by
      rw [update_zero]; exact update_deriv X ρ u
    exact h.comp 0 (update_deriv X ρ v)

theorem swap_deriv (X : ι → Example E) (ρ : ℝ) (u : E) :
    HasFDerivAt (fun w => update X ρ u (update X ρ 0 w) - update X ρ 0 (update X ρ u w))
      (comm (empHess X ρ u) (empHess X ρ 0)) 0 := by
  apply ((composition_deriv X ρ u 0).sub (composition_deriv X ρ 0 u)).congr_fderiv
  ext w
  simp [comm,linearStep]
  module

private theorem rank_bound {n : ℕ} (A : E →L[ℝ] E) (s : Fin n → E)
    (h : ∀ w, A w ∈ Submodule.span ℝ (Set.range s)) :
    Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ n := by
  classical
  have sub : LinearMap.range A.toLinearMap ≤ Submodule.span ℝ (Set.range s) := by
    rintro _ ⟨w,rfl⟩
    exact h w
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range s)) := Module.Finite.span_of_finite _ (Set.finite_range s)
  apply (Submodule.finrank_mono sub).trans
  apply (finrank_span_le_card (R := ℝ) (Set.range s)).trans
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans (by simp)

theorem rank_two (X : ι → Example E) (ρ : ℝ) (u : E) :
    Module.finrank ℝ (LinearMap.range (empHess X ρ u - empHess X ρ 0).toLinearMap) ≤ 2 := by
  rw [hess_shift]
  let s : Fin 2 → E := ![u,empCross X u]
  apply rank_bound _ s
  intro w
  have mem (i : Fin 2) : s i ∈ Submodule.span ℝ (Set.range s) :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [neg_apply,sym_apply]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem 1))
    (Submodule.smul_mem _ _ (mem 0)))

theorem comm_image {A B : E →L[ℝ] E} {u h : E} (diff : A-B = -symOp u h) (w : E) :
    comm A B w = (4:ℝ) •
      (⟪u,w⟫_ℝ • B h + ⟪h,w⟫_ℝ • B u - (⟪u,B w⟫_ℝ • h + ⟪h,B w⟫_ℝ • u)) := by
  rw [show A = B - symOp u h by rw [sub_eq_neg_add]; exact sub_eq_iff_eq_add.mp diff]
  simp [comm,sym_apply]

theorem rank_four (X : ι → Example E) (ρ : ℝ) (u : E) :
    Module.finrank ℝ (LinearMap.range
      (comm (empHess X ρ u) (empHess X ρ 0)).toLinearMap) ≤ 4 := by
  let h := empCross X u
  let B := empHess X ρ 0
  let s : Fin 4 → E := ![u,h,B u,B h]
  apply rank_bound _ s
  intro w
  let S := Submodule.span ℝ (Set.range s)
  have mem (i : Fin 4) : s i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  rw [comm_image (hess_shift X ρ u)]
  exact S.smul_mem _ (S.sub_mem (S.add_mem (S.smul_mem _ (mem 3)) (S.smul_mem _ (mem 2)))
    (S.add_mem (S.smul_mem _ (mem 1)) (S.smul_mem _ (mem 0))))


/-- Input pair and two prescribed diagonal target probabilities. -/
def tokenPair (x y : E) (d T S : ℝ) : Example E :=
  ⟨x,y,‖x-y‖^2/d,T-1/2,S-1/2⟩

def output (x y : E) (p : ℝ) := p • x + (1-p) • y

theorem output_error (x y : E) (s t : ℝ) :
    ‖output x y s - output x y t‖^2 = (s-t)^2*‖x-y‖^2 := by
  rw [show output x y s - output x y t = (s-t) • (x-y) by unfold output; module,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem output_loss (x y u w : E) (d T S : ℝ) :
    let a := ⟪x+u,w⟫_ℝ
    let b := ⟪y-u,w⟫_ℝ
    (‖output x y (sigmoid (a*(a-b))) - output x y T‖^2 +
      ‖output y x (sigmoid (b*(b-a))) - output y x S‖^2)/(2*d) =
      (tokenPair x y d T S).loss u w := by
  have eq : x-y+2 • u = x+u-(y-u) := by module
  dsimp only
  rw [output_error,output_error,norm_sub_rev y x]
  simp only [Example.loss,tokenPair,Example.p,rowLoss,residual,logit,eq,
    neg_sub, inner_sub_left]
  ring


theorem diagonal_softmax (a b : ℝ) :
    exp (a*a)/(exp (a*a)+exp (a*b)) = sigmoid (a*(a-b)) := by
  rw [sigmoid_def,show -(a*(a-b)) = a*b-a*a by ring,exp_sub]
  have h := exp_pos (a*a)
  have hp := exp_pos (a*b)
  field_simp

theorem actual_hessian [CompleteSpace E] (X : ι → Example E) (ρ : ℝ) (u : E) :
    fderiv ℝ (gradient (empirical X ρ u)) 0 = empHess X ρ u := by
  rw [empirical_gradient]
  exact (empirical_hessian X ρ u).fderiv

end
end GaussianComparison.Attention.Shortcut
