import GaussianComparison.Attention.ShortcutDeterministicExit
namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section

variable {t l x p y q A B : ℝ}

theorem slope_near_zero (ht : |t| ≤ 1/2) (hl : |l| ≤ 0.04) :
    1/16 ≤ scoreD t l := by
  let z := sigmoid l
  have hz : |z-1/2| ≤ 0.01 := (sigmoid_linear_bound l).trans (by linarith)
  have hs : 0.24 ≤ z*(1-z) := by
    nlinarith [sq_le_sq.mpr (show |z-1/2| ≤ |(0.01:ℝ)| from hz.trans (le_abs_self _))]
  have hu : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
  have hb : |(z-(1/2+t))*(z*(1-z)*(1-2*z))| ≤ 1*(1/4*0.02) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ z*(1-z) by linarith)]
    have hi := abs_le.mp hz
    apply mul_le_mul _ _ (by positivity) zero_le_one
    · rw [abs_le]; constructor <;> linarith [abs_le.mp ht]
    · exact mul_le_mul hu (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _) (by norm_num)
  change 1/16 ≤ 2*((z*(1-z))^2+(z-(1/2+t))*(z*(1-z)*(1-2*z)))
  nlinarith only [(abs_le.mp hb).1,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.24) hs 2]

def fieldCurve (t x p y q : ℝ) :=
  scoreD t (x*p)*(x*q+p*y)^2 + 2*score 2 t (x*p)*y*q

theorem curve_bound (ht : |t| ≤ 1/2) (hx : |x| ≤ A) (hp : |p| ≤ 2*A)
    (hy : |y| ≤ B) (hq : |q| ≤ 2*B) :
    |fieldCurve t x p y q| ≤ (16*A^2+2)*B^2 := by
  have ha := (abs_nonneg _).trans hx
  have hb := (abs_nonneg _).trans hy
  obtain ⟨hs,hd⟩ := score_bounds ht (x*p)
  have hi : |x*q+p*y| ≤ 4*A*B := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul hx hq (abs_nonneg _) ha,
      mul_le_mul hp hy (abs_nonneg _) (by positivity)]
  unfold fieldCurve
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ 1*(4*A*B)^2+2*(1/2)*B*(2*B) := by gcongr
    _ = _ := by ring

theorem curve_large (ht : |t| ≤ 1/2) (hl : |x*p| ≤ 0.04)
    (hy : |y| ≤ 1) (hq : |q| = 2) (hx : A ≤ |x|) (hp : |p| ≤ A) :
    A^2/16-2 ≤ fieldCurve t x p y q := by
  have ha := (abs_nonneg _).trans hp
  have hi : A ≤ |x*q+p*y| := by
    have h := abs_sub_abs_le_abs_add (x*q) (p*y)
    rw [abs_mul,abs_mul,hq] at h
    linarith only [h,hx,mul_le_mul hp hy (abs_nonneg _) ha]
  have hs : |2*score 2 t (x*p)*y*q| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_mul,hq,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have h := (score_bounds ht (x*p)).1
    calc
      _ ≤ (2:ℝ)*(1/2)*1*2 := by gcongr
      _ = _ := by norm_num
  unfold fieldCurve
  have hh := pow_le_pow_left₀ ha hi 2
  rw [sq_abs] at hh
  linarith only [(abs_le.mp hs).1,mul_le_mul (slope_near_zero ht hl) hh (sq_nonneg _)
    (by linarith [slope_near_zero ht hl])]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem row_curve (a b w z : E) (t : ℝ) :
    ⟪rowHessian a b t w z,z⟫_ℝ =
      fieldCurve t ⟪a,w⟫_ℝ ⟪b,w⟫_ℝ ⟪a,z⟫_ℝ ⟪b,z⟫_ℝ := by
  simp only [rowHessian,fieldCurve,logit,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,sym_apply,inner_add_left,real_inner_smul_left]
  ring


def pairCurve (X : Example E) (u w z : E) :=
  X.k/2*(⟪rowHessian (X.x+u) (X.p+2 • u) X.t w z,z⟫_ℝ +
    ⟪rowHessian (X.y-u) (-(X.p+2 • u)) X.s w z,z⟫_ℝ)

theorem pair_curve_bound (X : Example E) (u w z : E)
    (ht : |X.t| ≤ 1/2) (hs : |X.s| ≤ 1/2) (hk : |X.k| ≤ 1) :
    |pairCurve X u w z| ≤ (16*pairFieldsSq X u w+2)*pairFieldsSq X u z := by
  obtain ⟨h₁,h₂⟩ := field_control X u
  have h₃ := curve_bound ht (h₁ w).1 (h₁ w).2 (h₁ z).1 (h₁ z).2
  have h₄ := curve_bound hs (h₂ w).1 (h₂ w).2 (h₂ z).1 (h₂ z).2
  rw [pairCurve,row_curve,row_curve,abs_mul,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply (mul_le_mul (div_le_div_of_nonneg_right hk (by norm_num))
    ((abs_add_le _ _).trans (add_le_add h₃ h₄)) (abs_nonneg _) (by norm_num)).trans
  rw [field_sq,field_sq]
  exact le_of_eq (by ring)

theorem grad_line (X : Example E) (u w z : E) (s : ℝ) :
    HasDerivAt (fun a : ℝ => ⟪X.grad u (w+a • z),z⟫_ℝ)
      (pairCurve X u (w+s • z) z) s := by
  have h : HasDerivAt (fun a : ℝ => w+a • z) z s := by
    simpa using ((hasDerivAt_id' s).smul_const z).const_add w
  have hi (x p : E) (t : ℝ) : HasDerivAt
      (fun a : ℝ => ⟪rowGrad x p X.k t (w+a • z),z⟫_ℝ)
      (X.k/2*⟪rowHessian x p t (w+s • z) z,z⟫_ℝ) s := by
    have he (y : E) : rowGrad x p X.k t y = (X.k/2) • rowGrad x p 2 t y := by
      rw [rowGrad,rowGrad,smul_smul]
      unfold score
      congr 1
      ring
    simp_rw [he,real_inner_smul_left]
    simpa only [Function.comp_apply,inner_zero_right,zero_add] using
      (HasDerivAt.inner ℝ ((rowGrad_deriv x p _ t).comp_hasDerivAt s h)
        (hasDerivAt_const s z)).const_mul (X.k/2)
  simp only [Example.grad,inner_add_left,pairCurve,mul_add]
  exact (hi _ _ _).add (hi _ _ _)

end
end GaussianComparison.Attention.Shortcut
