import GaussianComparison.Attention.ShortcutBlockTest
namespace GaussianComparison.Attention.Shortcut
open Real ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem grad_symmetric_pair (Y : Example E) (u w : E) :
    (fderiv ℝ (Y.grad u) w).IsSymmetric := by
  intro x y
  have hh := gate_symmetric (fun _ : Fin 1 => Y) 0 u w x y
  simp only [gate_jacobian,gradient_direction,Finset.univ_unique,Finset.sum_singleton,
    zero_smul,zero_add,Nat.cast_one,inv_one,one_smul,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at hh
  simp only [ContinuousLinearMap.coe_coe]
  linarith

theorem pair_test_fderiv (Y : Example E) (u w z : E) :
    ⟪fderiv ℝ (Y.grad u) w z,z⟫_ℝ = pairCurve Y u w z := by
  have hd := gate_line_derivative ((pair_grad_smooth Y u).differentiable (by simp) w).hasFDerivAt z
  simpa only [zero_smul,add_zero] using hd.unique (grad_line Y u w z 0)

abbrev BlockSpace := EuclideanSpace ℝ (Fin 2)

def blockRow (Y : Example E) : Example BlockSpace :=
  ⟨EuclideanSpace.single 0 1,EuclideanSpace.single 1 1,Y.k,Y.t,Y.s⟩

def blockPoint (Y : Example E) (u w : E) : BlockSpace :=
  WithLp.toLp 2 ![⟪Y.x+u,w⟫_ℝ,⟪Y.y-u,w⟫_ℝ]

def blockHessian (Y : Example E) (u w : E) :=
  fderiv ℝ ((blockRow Y).grad 0) (blockPoint Y u w)

theorem block_identity (Y : Example E) (u w : E) (z : BlockSpace) :
    ⟪blockHessian Y u w z,z⟫_ℝ = blockTest Y u w (z 0) (z 1) := by
  rw [blockHessian,pair_test_fderiv,pair_as_block]
  simp [blockRow,blockTest,blockPoint,EuclideanSpace.inner_single_left]

theorem block_norm (Y : Example E) (u w : E) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ a b, |blockTest Y u w a b| ≤ C*(a^2+b^2)) :
    ‖blockHessian Y u w‖ ≤ C := by
  have hs : (blockHessian Y u w).IsSymmetric := grad_symmetric_pair _ _ _
  rw [norm_eq_iSup_rayleighQuotient _ hs]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [rayleighQuotient,hx,hc]
  rw [rayleighQuotient,abs_div,abs_sq,reApplyInnerSelf,div_le_iff₀ (by positivity)]
  have hi : ‖x‖^2 = x 0^2+x 1^2 := by
    rw [EuclideanSpace.norm_eq,sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two,Real.norm_eq_abs]
  rw [block_identity,hi]
  simpa using h (x 0) (x 1)

theorem blockCap_mono {x y Q : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : blockCap x Q ≤ blockCap y Q := by
  unfold blockCap energyCap
  gcongr

variable [FiniteDimensional ℝ E] {n : ℕ} {X : Fin n → Example E} {u w : E} {r Q R : ℝ}

theorem SparseDesign.block_norm_le (h : SparseDesign X u) (hr : |1-2*r| ≤ 1)
    (hw : ‖w‖ ≤ R) (hq : ‖fderiv ℝ (update X r u) w‖ ≤ Q) (i : Fin n) :
    ‖blockHessian (X i) u w‖ ≤ blockCap R Q := by
  have hp := (norm_nonneg _).trans hq
  exact (block_norm _ _ _ (by unfold blockCap energyCap; positivity)
    (h.block_control hr hq i)).trans (blockCap_mono (norm_nonneg _) hw)

end
end GaussianComparison.Attention.Shortcut
