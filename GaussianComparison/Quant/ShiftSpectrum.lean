import GaussianComparison.Quant.TraceStep
import GaussianComparison.Quant.TestKernel

namespace GaussianComparison.Quant.ShiftSpectrum
open Variational TraceStep LinearMap Set
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : MetricData E) {p : ℕ}

structure Spectrum (m : MetricData E) (p : ℕ) where
  b : OrthonormalBasis (Fin p) ℝ E
  l : Fin p → ℝ
  low : ∀ i, 0 ≤ l i
  high : ∀ i, l i ≤ 1/m.a
  eigen : ∀ i, M m 0 (b i) = l i • b i

def make (hd : Module.finrank ℝ E = p) : Spectrum m p := by
  have h : (M m 0).IsSymmetric := fun x y => (TraceStep.adjoint m le_rfl x y).symm
  let b := h.eigenvectorBasis hd
  let l := h.eigenvalues hd
  have he (i) : M m 0 (b i) = l i • b i := h.apply_eigenvectorBasis hd i
  have hh (i) : ⟪b i,M m 0 (b i)⟫ = l i := by
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,mul_one]
  refine ⟨b,l,?_,?_,he⟩
  · intro i
    rw [← hh]
    have h1 := spec m le_rfl (innerₗ E (b i))
    have hp := m.pos
    refine le_trans ?_ (h1.2 _ h1.1).le
    exact (show 0 ≤ form m 0 (M m 0 (b i)) (M m 0 (b i)) from
      (by positivity : 0 ≤ m.a*‖M m 0 (b i)‖^2).trans (coercive m le_rfl _))
  intro i
  rw [← hh]
  refine (real_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.1,one_mul]
  simpa [b.orthonormal.1,one_div] using norm_bound m le_rfl (b i)

variable {m} (D : Spectrum m p) {z : ℝ}

theorem shifted (hz : 0 ≤ z) (i : Fin p) :
    M m z (D.b i) = (D.l i/(1+D.l i*z)) • D.b i := by
  have h := resolvent m hz le_rfl (D.b i)
  rw [D.eigen,map_smul,smul_smul] at h
  have hp := D.low i
  apply (smul_right_injective E (by positivity : (1+D.l i*z) ≠ 0))
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ (by positivity)]
  linear_combination (norm := module) h

theorem component (hz : 0 ≤ z) (i : Fin p) :
    ⟪D.b i,Q m z⟫ = (1+D.l i*z)⁻¹*⟪D.b i,Q m 0⟫ := by
  have h := congrArg (fun v => ⟪D.b i,v⟫) (Variational.diff m hz le_rfl)
  rw [inner_sub_right,real_inner_smul_right,TraceStep.adjoint m hz,shifted D hz,
    real_inner_smul_left] at h
  have hp := D.low i
  have he : 1+D.l i*z ≠ 0 := by positivity
  rw [sub_eq_iff_eq_add.mp h]
  field_simp
  ring

theorem trace (hz : 0 ≤ z) (T : E →ₗ[ℝ] E) :
    total m T z = ∑ i, (1+D.l i*z)⁻¹*(D.l i*⟪D.b i,T (D.b i)⟫) := by
  rw [total,trace_sum D.b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply,shifted D hz,map_smul,real_inner_smul_right,div_eq_mul_inv]
  ring

theorem loss (hz : 0 ≤ z) :
    energy m p z = energy m p 0 + z*(∑ i, (1+D.l i*z)⁻¹*⟪D.b i,Q m 0⟫^2)/p := by
  rw [← sub_eq_iff_eq_add',gram m p hz le_rfl,sub_zero,← D.b.sum_inner_mul_inner]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (D.b i) (Q m z),component D hz]
  ring

theorem exists_spectrum (hd : Module.finrank ℝ E = p) : Nonempty (Spectrum m p) :=
  ⟨make m hd⟩

def applyDiag (g : Fin p → ℝ) (x : E) := ∑ i, (g i*⟪D.b i,x⟫) • D.b i

theorem apply_norm (g : Fin p → ℝ) (x : E) {A : ℝ} (ha : 0 ≤ A) (hg : ∀ i, |g i| ≤ A) :
    ‖applyDiag D g x‖ ≤ A * ‖x‖ := by
  have h (i) : ⟪D.b i,applyDiag D g x⟫ = g i * ⟪D.b i,x⟫ := by
    simp [applyDiag,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp D.b.orthonormal]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← D.b.sum_sq_norm_inner_right,mul_pow,← D.b.sum_sq_norm_inner_right x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h,norm_mul,mul_pow,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg i) 2) (sq_nonneg _)

theorem target (hz : 0 ≤ z) :
    applyDiag D (fun i => (1+D.l i*z)⁻¹) (Q m 0) = Q m z := by
  simpa only [applyDiag,OrthonormalBasis.repr_apply_apply,component D hz] using D.b.sum_repr (Q m z)
end
end GaussianComparison.Quant.ShiftSpectrum
