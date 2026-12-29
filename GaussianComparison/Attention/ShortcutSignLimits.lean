import GaussianComparison.Attention.ShortcutTraceGrowth

namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u w : E}

open Filter Topology

omit [FiniteDimensional ℝ E] in
theorem gate_odd {n : ℕ} (X : Fin n → Example E) (r : ℝ) (u : E) (hu : ‖u‖ = 1) :
    linearStep X r u u-linearStep X r (-u) u =
      (2:ℝ) • (signColumn X+⟪u,signColumn X⟫_ℝ • u) := by
  have h := gate_split X u u r
  have k := gate_split X (-u) u r
  rw [← sub_sub_sub_cancel_right _ _ (linearStep X r 0 u),h,k]
  simp only [sym_apply,inner_neg_left,real_inner_self_eq_norm_sq,hu,
    real_inner_comm (signColumn X) u,one_pow]
  module

omit [FiniteDimensional ℝ E] in
theorem gate_even {n : ℕ} (X : Fin n → Example E) (r : ℝ) (u : E) (hu : ‖u‖ = 1) :
    (⟪u,linearStep X r u u⟫_ℝ+⟪u,linearStep X r (-u) u⟫_ℝ)/2 -
      ⟪u,linearStep X r 0 u⟫_ℝ = signMean X := by
  have h := congrArg (fun a => ⟪u,a⟫_ℝ) (gate_split X u u r)
  have k := congrArg (fun a => ⟪u,a⟫_ℝ) (gate_split X (-u) u r)
  simp only [sym_apply,inner_neg_left,inner_neg_right,real_inner_self_eq_norm_sq,hu,
    inner_sub_right,inner_add_right,real_inner_smul_right] at h k
  linarith only [h,k]

omit [FiniteDimensional ℝ E] in
theorem gate_sign_norm {n : ℕ} (X : Fin n → Example E) (r : ℝ) (u : E) (hu : ‖u‖ = 1) :
    let A := linearStep X r u u
    let B := linearStep X r (-u) u
    4*‖signColumn X‖^2 ≤ ⟪A,A⟫_ℝ+⟪B,B⟫_ℝ-2*⟪A,B⟫_ℝ := by
  intro A B
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,add_sub_right_comm,← norm_sub_sq_real]
  unfold A B
  rw [gate_odd X r u hu,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_pow,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm u (signColumn X)]
  linarith only [sq_nonneg ⟪u,signColumn X⟫_ℝ,sq_nonneg ‖⟪u,signColumn X⟫_ℝ • u‖]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

theorem gaussian_sign_limits (ha : 3.9 ≤ α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    Tendsto (fun x => signMean (sampleDesign (V x.1) x.1 x.2)) (trainingFilter F N)
      (𝓝 (2*tau teacherLaw)) ∧
    ∀ᶠ x in trainingFilter F N, ‖signColumn (sampleDesign (V x.1) x.1 x.2)‖ < 0.034 := by
  obtain ⟨z,hz⟩ := axes_frame hd hv
  have hp : 0 < α := by linarith
  let r := fun d => 0.01/((N d:ℝ)/d)
  let e := fun d => ![U d,V d,z d]
  have H := gaussian_position_columns hd e hz ((tendsto_const_nhds (x := (0.01:ℝ))).div hN hp.ne')
    hp (positive_sample_limit hp hN) hN
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  constructor
  · have h := (((H 1 1).1.add (H (-1) (-1)).1).div_const 2).sub (H 0 0).1
    have he (a : ℝ) : (positionDiag a 1+positionDiag a (-1))/2-positionDiag a 0 =
        2*tau teacherLaw := by unfold positionDiag; rw [rawG_one]; ring
    rw [he] at h
    apply h.congr'
    filter_upwards [hi.eventually hv] with x hx
    simp only [gateColumn,e,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul,neg_smul,zero_smul]
    exact gate_even _ _ _ hx.unitU
  · have h := ((H 1 1).2.add (H (-1) (-1)).2).sub ((H (-1) 1).2.const_mul 2)
    have he : rawG 2/α < 4*0.034^2 := by
      rw [div_lt_iff₀ hp]
      linarith only [ha,raw_second.1,spectral_moments.1]
    have ht := h.eventually (gt_mem_nhds (a := 4*0.034^2) (by
      apply lt_of_eq_of_lt _ he
      unfold positionDiag
      ring))
    filter_upwards [hi.eventually hv,ht] with x hx hh
    simp only [gateColumn,e,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul,neg_smul] at hh
    have hu := gate_sign_norm (sampleDesign (V x.1) x.1 x.2) (r x.1) _ hx.unitU
    have hk := lt_of_le_of_lt hu hh
    nlinarith

end
end GaussianComparison.Attention.Shortcut
