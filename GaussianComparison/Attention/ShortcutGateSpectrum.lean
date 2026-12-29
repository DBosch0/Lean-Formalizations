import GaussianComparison.Attention.ShortcutTrap

/-! Paper VII. Symmetry of the gate Jacobian and the two excluded eigenvalues. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem smooth_empirical (X : ι → Example E) (ρ : ℝ) (u : E) :
    ContDiff ℝ 2 (empirical X ρ u) := by
  have hn : ContDiff ℝ 2 (fun w : E => ‖w‖^2) := ContDiff.norm_sq ℝ contDiff_id
  unfold empirical Example.loss rowLoss residual logit
  simp only [← innerSL_apply_apply,Real.sigmoid_def]
  fun_prop (disch := intros; positivity)

theorem smooth_empGrad (X : ι → Example E) (ρ : ℝ) (u : E) :
    ContDiff ℝ 1 (empGrad X ρ u) := by
  unfold empGrad Example.grad rowGrad score residual logit
  simp only [← innerSL_apply_apply,Real.sigmoid_def]
  fun_prop (disch := intros; positivity)

theorem gate_jacobian (X : ι → Example E) (ρ : ℝ) (u w v : E) :
    fderiv ℝ (update X ρ u) w v = v - (2:ℝ) • fderiv ℝ (empGrad X ρ u) w v := by
  have hd := ((smooth_empGrad X ρ u).differentiable one_ne_zero w).hasFDerivAt
  have he := ((hasFDerivAt_id w).sub (hd.const_smul (2:ℝ))).fderiv
  unfold update
  change fderiv ℝ (id - (2:ℝ) • empGrad X ρ u) w v = _
  rw [he]
  rfl

theorem gate_symmetric (X : ι → Example E) (ρ : ℝ) (u w v z : E) :
    ⟪fderiv ℝ (update X ρ u) w v,z⟫_ℝ = ⟪v,fderiv ℝ (update X ρ u) w z⟫_ℝ := by
  have hs := (smooth_empirical X ρ u).contDiffAt (x := w)
  have he := (hs.isSymmSndFDerivAt (by simp)).eq v z
  have hh : fderiv ℝ (empirical X ρ u) = (innerSL ℝ) ∘ empGrad X ρ u :=
    funext fun y => (empirical_deriv X ρ u y).fderiv
  have hd := ((smooth_empGrad X ρ u).differentiable one_ne_zero w).hasFDerivAt
  rw [hh, ((innerSL ℝ).hasFDerivAt.comp w hd).fderiv] at he
  change ⟪fderiv ℝ (empGrad X ρ u) w v,z⟫_ℝ = ⟪fderiv ℝ (empGrad X ρ u) w z,v⟫_ℝ at he
  rw [gate_jacobian,gate_jacobian,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,he,real_inner_comm v (fderiv ℝ (empGrad X ρ u) w z)]

variable [FiniteDimensional ℝ E]

theorem symmetric_norm_gap (A : E →L[ℝ] E) (hs : ∀ v z, ⟪A v,z⟫_ℝ = ⟪v,A z⟫_ℝ)
    (hp : ∀ v, A v = v → v = 0) (hm : ∀ v, A v = -v → v = 0) : ‖A‖ ≠ 1 := by
  intro ha
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ A.continuous.norm.continuousOn
  have he : ‖A‖ ≤ ‖A x‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro y hy
    exact hmax (show y ∈ closedBall (0:E) 1 by simp [mem_closedBall,hy])
  rw [mem_closedBall,dist_zero_right] at hx
  have hle (v : E) : ‖A v‖ ≤ ‖v‖ := by simpa [ha] using A.le_opNorm v
  have h₁ : ‖A x‖ = 1 := by linarith [hle x]
  have h₂ : ‖x‖ = 1 := by linarith [hle x]
  have hf : A (A x) = x := by
    have h := norm_sub_sq_real (A (A x)) x
    rw [hs,real_inner_self_eq_norm_sq,h₁,h₂] at h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [hle (A x), norm_nonneg (A (A x))]
  have h₃ := hp (A x+x) (by rw [map_add,hf,add_comm])
  have h₄ := hm (A x-x) (by rw [map_sub,hf,neg_sub])
  rw [sub_eq_zero.mp h₄,← two_smul ℝ] at h₃
  have hx0 := (smul_eq_zero.mp h₃).resolve_left (by norm_num)
  simp [hx0] at h₂

def RegularGate (X : ι → Example E) (ρ : ℝ) (u : E) : Prop :=
  ∀ w, update X ρ u w = w → ∀ v,
    (fderiv ℝ (empGrad X ρ u) w v = 0 ∨ fderiv ℝ (empGrad X ρ u) w v = v) → v = 0

omit [FiniteDimensional ℝ E] in
theorem gate_no_plus {X : ι → Example E} {ρ : ℝ} {u : E} (h : RegularGate X ρ u)
    (w : E) (hw : update X ρ u w = w) (v : E) (hv : fderiv ℝ (update X ρ u) w v = v) :
    v = 0 := by
  rw [gate_jacobian, sub_eq_self] at hv
  exact h w hw v (.inl ((smul_eq_zero.mp hv).resolve_left (by norm_num)))

omit [FiniteDimensional ℝ E] in
theorem gate_no_minus {X : ι → Example E} {ρ : ℝ} {u : E} (h : RegularGate X ρ u)
    (w : E) (hw : update X ρ u w = w) (v : E) (hv : fderiv ℝ (update X ρ u) w v = -v) :
    v = 0 := by
  rw [gate_jacobian] at hv
  apply h w hw v
  right
  have he : (2:ℝ) • fderiv ℝ (empGrad X ρ u) w v = (2:ℝ) • v := by
    rw [two_smul ℝ v]
    calc
      _ = v - (v - (2:ℝ) • fderiv ℝ (empGrad X ρ u) w v) := by abel
      _ = v + v := by rw [hv,sub_neg_eq_add]
  exact smul_right_injective E (by norm_num : (2:ℝ) ≠ 0) he

theorem regular_gate_finite {X : ι → Example E} {ρ : ℝ} {u : E}
    (hx : ∀ i, teacherPair (X i)) (hr : 0 < ρ) (h : RegularGate X ρ u) :
    Set.Finite {w | update X ρ u w = w} :=
  radial_finite (smooth_gate X ρ u) hr (update_radial hx ρ u) (gate_no_plus h)

theorem regular_gate_score {X : ι → Example E} {ρ : ℝ} {u : E}
    (hx : ∀ i, teacherPair (X i)) (hr : 0 < ρ) (h : RegularGate X ρ u)
    {w : ℕ → E} (hw : ∀ n, w (n+1) = update X ρ u (w n)) :
    entersTrap (update X ρ u) w ↔ (⨅ n, captureScore (update X ρ u) (w n)) = 0 := by
  apply empirical_trap_score hx hr hw
  intro z _ hz
  exact symmetric_norm_gap _ (gate_symmetric X ρ u z) (gate_no_plus h z hz) (gate_no_minus h z hz)

end
end GaussianComparison.Attention.Shortcut
