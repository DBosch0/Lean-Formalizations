import GaussianComparison.Quant.FeatureLinear

namespace GaussianComparison.Quant.FeatureTest
open Variational ShiftSpectrum ShiftFeature FeatureLimit FeatureLinear Complex
open scoped RealInnerProductSpace
noncomputable section
variable {a : ℝ} (F : Space a →ₗ[ℝ] Space a →ₗ[ℝ] ℝ)

def side (x : Space a) : Module.Dual ℂ (Space a) :=
  Module.Dual.extendRCLike (F x) - I • Module.Dual.extendRCLike (F (I • x))

theorem expand (x y : Space a) : side F x y =
    ((F x y:ℂ) - I*(F x (I • y):ℂ)) - I*((F (I • x) y:ℂ) - I*(F (I • x) (I • y):ℂ)) := rfl

theorem swap (x y : Space a) : side F x y = side F.flip y x := by
  rw [expand,expand]
  simp only [LinearMap.flip_apply]
  ring

def lift : FeatureLimit.Form a :=
  LinearMap.mk₂ ℂ (fun x y => side F x y)
    (fun x y z => by rw [swap,swap F x,swap F y,map_add])
    (fun c x y => by rw [swap,swap F x,map_smul])
    (fun x y z => map_add _ y z)
    (fun c x y => map_smul _ c y)

theorem bound {C : ℝ} (h : ∀ x y, |F x y| ≤ C*‖x‖*‖y‖) :
    FeatureLimit.Bounded (lift F) (4*C) := by
  intro x y
  change ‖side F x y‖ ≤ _
  rw [expand]
  have h1 (u v) : ‖(F u v:ℂ) - I*(F u (I • v):ℂ)‖ ≤ 2*(C*‖u‖*‖v‖) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_I,one_mul]
    have h2 := h u (I • v)
    rw [norm_smul,norm_I,one_mul] at h2
    linarith [h u v]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_I,one_mul]
  have h2 := h1 (I • x) y
  rw [norm_smul,norm_I,one_mul] at h2
  linarith [h1 x y]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : MetricData E} {p : ℕ} (D : Spectrum m p)

def error : Space m.a →ₗ[ℝ] E where
  toFun x := applyDiag D (fun i => (x.2.1 (point D i)).re) (Q m 0) - x.1.re • m.w
  map_add' x y := by
    simp only [applyDiag,Prod.fst_add,Prod.snd_add,ContinuousMap.add_apply,add_re,add_mul,
      add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [applyDiag,Prod.smul_fst,Prod.smul_snd,ContinuousMap.smul_apply,real_smul,
      mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,RingHom.id_apply,smul_sub,Finset.smul_sum,
      smul_smul,mul_assoc]

theorem norm_error (x : Space m.a) :
    ‖error D x‖ ≤ ‖x‖*(‖Q m 0‖+‖m.w‖) := by
  rw [mul_add]
  refine (norm_sub_le _ _).trans (add_le_add
    (apply_norm D (fun i => (x.2.1 (point D i)).re) _ (norm_nonneg _) ?_) ?_)
  · exact fun i => (abs_re_le_norm _).trans ((coordinates D x).2 i).1
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_re_le_norm _).trans (coordinates D x).1) (norm_nonneg _)

theorem realError {z : ℝ} (hz : 0 ≤ z) :
    error D (feature m.a z) = TestKernel.err m z ∧ error D (I • feature m.a z) = 0 := by
  simp only [error,LinearMap.coe_mk,AddHom.coe_mk,feature,Prod.smul_fst,Prod.smul_snd,
    ContinuousMap.smul_apply,smul_eq_mul,realValue D hz,ofReal_re,one_re,one_smul,
    target D hz,TestKernel.err,mul_re,I_re,I_im,ofReal_im]
  simp [applyDiag]

def bil (T : E →ₗ[ℝ] E) : Space m.a →ₗ[ℝ] Space m.a →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ⟪error D x,T (error D y)⟫/p)
    (fun x y z => by rw [map_add,inner_add_left,add_div])
    (fun c x y => by rw [map_smul,real_inner_smul_left,mul_div_assoc,smul_eq_mul])
    (fun x y z => by rw [map_add,map_add,inner_add_right,add_div])
    (fun c x y => by rw [map_smul,map_smul,real_inner_smul_right,mul_div_assoc,smul_eq_mul])

include D in
theorem kernel (T : E →ₗ[ℝ] E) {H : ℝ} (hh : 0 ≤ H) (hb : ∀ x, ‖T x‖ ≤ H*‖x‖) :
    ∃ A : FeatureLimit.Form m.a,
      FeatureLimit.Bounded A (4*(H*(‖Q m 0‖+‖m.w‖)^2/p)) ∧
      ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), field A z y = TestKernel.K m T p z y := by
  refine ⟨lift (bil D T),bound _ ?_,fun z hz y hy => ?_⟩
  · intro x y
    rw [bil,LinearMap.mk₂_apply,abs_div,abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    refine (div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_error D x) ((hb _).trans
        (mul_le_mul_of_nonneg_left (norm_error D y) hh)) (norm_nonneg _)
        (by positivity))) (by positivity : (0:ℝ) ≤ p)).trans_eq ?_
    ring
  change side (bil D T) (feature m.a z) (feature m.a y) = _
  rw [expand]
  simp [bil,(realError D hz).1,(realError D hz).2,(realError D hy).1,
    (realError D hy).2,TestKernel.K]
end
end GaussianComparison.Quant.FeatureTest
