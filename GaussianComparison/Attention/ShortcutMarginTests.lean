import GaussianComparison.Attention.ShortcutOpposite
import GaussianComparison.Attention.ShortcutBlockBounds
import GaussianComparison.Attention.ShortcutPhaseGate

namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem gate_bulk_same (X : Fin n → Example E) (p : ℝ) {u y : E} (h : ⟪u,y⟫_ℝ = 0) :
    ⟪linearStep X p u y,y⟫_ℝ = ⟪linearStep X p 0 y,y⟫_ℝ := by
  have ht := sub_eq_iff_eq_add.mp (hess_shift X p u)
  simp only [linearStep,ht,sub_apply,smul_apply,
    add_apply,neg_apply,sym_apply,
    inner_sub_left,real_inner_smul_left,inner_add_left,inner_neg_left,h]
  ring

theorem margin_cross {M : E →ₗ[ℝ] E} {v : E} (hv : ‖v‖ = 1) {b : ℝ}
    (hb : ‖M v‖^2 - ⟪v,M v⟫_ℝ^2 ≤ b) (y : E) (hy : ⟪v,y⟫_ℝ = 0) :
    ⟪M v,y⟫_ℝ^2 ≤ b*‖y‖^2 := by
  let z := M v - ⟪v,M v⟫_ℝ • v
  have ht : ‖z‖^2 ≤ b := by
    unfold z
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v (M v),norm_smul,hv,
      Real.norm_eq_abs,mul_one,sq_abs]
    linarith
  have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z y) 2
  rw [sq_abs,mul_pow,show ⟪z,y⟫_ℝ = ⟪M v,y⟫_ℝ by
    simp [z,inner_sub_left,real_inner_smul_left,hy]] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

structure AxisTests (M : E →ₗ[ℝ] E) (v : E) : Prop where
  diag : ⟪v,M v⟫_ℝ ≤ 1.0393
  cross : ‖M v‖^2 - ⟪v,M v⟫_ℝ^2 ≤ 0.023^2
  test : ∃ t > 0, RayleighTest M v t

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {v : ∀ d, F d} {p : ℕ → ℝ}

theorem ThreeLimits.axis_tests {t β α i j : ℝ}
    (hl : ThreeLimits v N p (1-0.02/α+t/4) (1-0.02/α+β) (√(i/(4*α))) (j/(4*α)^2))
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 3.9 ≤ α) (ha' : α ≤ 4)
    (hr : ∀ᶠ d in atTop, |1-2*p d| ≤ 2)
    (hm : MomentBox t β) (hi : 0.0076 ≤ i) (hi' : i ≤ 0.008) (hj : 0.0015 ≤ j) :
    ∀ᶠ x in trainingFilter F N, AxisTests (offOperator (v x.1) x.1 (p x.1) x.2) (v x.1) := by
  have hα : 0 < α := by linarith
  have h : 0 < i := by linarith
  obtain ⟨a,hp,ht⟩ := hl.tests hd hv hN (by linarith) ha' hr (by positivity)
    (by rw [sq_sqrt (by positivity)]
        exact lt_trans (by norm_num : (1.05375:ℝ) < 1.05379) (rayleigh_margin hm hα ha' hi hi' hj))
  have he : ∀ᶠ x in trainingFilter F N, DesignBound (offData (v x.1) x.1 x.2) 4.4 ∧
      RayleighTest (offOperator (v x.1) x.1 (p x.1) x.2) (v x.1) a := ht
  have hu := (probable_iff (fun d => sampleLaw (tokenLaw (F d)) (N d))
    (f := fun x => testMoments (offOperator (v x.1) x.1 (p x.1) x.2) (v x.1))
    (x := testTarget (1-0.02/α+t/4) (1-0.02/α+β) (√(i/(4*α))) (j/(4*α)^2))).mpr hl
  have hc : 1-0.02/α+β < 1.0393 := by
    have hb : 0.005 ≤ 0.02/α := (le_div_iff₀ hα).mpr (by linarith)
    linarith [hm.2.2.2]
  have hs : (1-0.02/α+β)^2+√(i/(4*α))^2-(1-0.02/α+β)^2 < 0.023^2 := by
    rw [sq_sqrt (by positivity),add_sub_cancel_left,div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [he,hu.fst_nhds.eventually (ge_mem_nhds hc),
    (hu.snd_nhds.fst_nhds.sub (hu.fst_nhds.pow 2)).eventually (ge_mem_nhds hs)]
    with x hx hd' hs'
  exact ⟨hd',hs',a,hp,hx.2⟩


structure PositionTests (M : E →ₗ[ℝ] E) (u : E) : Prop where
  diag : 1.1519 < ⟪u,M u⟫_ℝ ∧ ⟪u,M u⟫_ℝ ≤ 1.1524
  cross : ‖M u‖^2 - ⟪u,M u⟫_ℝ^2 ≤ 0.00115

theorem AxisTests.margins [FiniteDimensional ℝ E] {X : Fin n → Example E} {r : ℝ} {u v : E}
    (ha : Axes u v) (ht : AxisTests (linearStep X r 0).toLinearMap v)
    (hp : PositionTests (linearStep X r u).toLinearMap u)
    (hl : ∀ y, 0.4*‖y‖^2 ≤ ⟪linearStep X r 0 y,y⟫_ℝ)
    (hb : ∀ y, ⟪v,y⟫_ℝ = 0 → ⟪linearStep X r 0 y,y⟫_ℝ ≤ 1.0525*‖y‖^2) :
    MarginInputs (linearStep X r 0) (linearStep X r u) v u := by
  have hs (a : E) : (linearStep X r a).toLinearMap.IsSymmetric := by
    rw [← (update_deriv X r a).fderiv]
    exact update_symmetric X r a
  refine ⟨⟨hs 0,ha.unitV,?_,margin_cross ha.unitV ht.cross,hb⟩,hl,ht.test,hs u,
    ha.unitU,?_,margin_cross ha.unitU hp.cross,fun _ h => gate_bulk_same X r h⟩
  · rw [real_inner_comm]; exact ht.diag
  · rw [real_inner_comm]; exact hp.diag

theorem teacher_margin_tests {α : ℝ} (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hm : MomentBox (tau teacherLaw) (beta teacherLaw))
    (hi : 0.0076 ≤ energyMean) (hi' : energyMean ≤ 0.008) (hj : 0.0015 ≤ thirdMean) :
    ∀ᶠ x in trainingFilter F N,
      AxisTests (offOperator (v x.1) x.1 (0.01/((N x.1:ℝ)/x.1)) x.2) (v x.1) := by
  apply (teacher_three_limits (by linarith : 2 ≤ α) hu hd hv hr).axis_tests
    hd hv hr ha hu _ hm hi hi' hj
  filter_upwards [hr.eventually (le_mem_nhds (show 1 < α by linarith))] with d h
  have hp : 0 < (N d:ℝ)/d := by linarith
  have hl := div_le_self (by norm_num : 0 ≤ (0.01:ℝ)) h
  rw [abs_le]
  constructor <;> linarith [div_pos (by norm_num : (0:ℝ) < 0.01) hp]

end
end GaussianComparison.Attention.Shortcut
