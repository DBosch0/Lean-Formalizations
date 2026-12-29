import GaussianComparison.Attention.ShortcutSignedWindow

namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u w : E}

open Filter Topology

theorem trace_convex {M : E →L[ℝ] E} (h : M.toLinearMap.IsSymmetric)
    (hl : ∀ y, 0.4*‖y‖^2 ≤ ⟪M y,y⟫_ℝ) (i : ℕ) :
    tracePower M (i+1)^2 ≤ tracePower M i*tracePower M (i+2) := by
  let a := h.eigenvalues rfl
  have hp (j) : 0 ≤ a j := by
    have ht := hl (h.eigenvectorBasis rfl j)
    change _ ≤ ⟪M.toLinearMap _,_⟫_ℝ at ht
    rw [h.apply_eigenvectorBasis rfl j,real_inner_smul_left,real_inner_self_eq_norm_sq,
      (h.eigenvectorBasis rfl).orthonormal.1 j] at ht
    change 0.4 * 1^2 ≤ h.eigenvalues rfl j * 1^2 at ht
    unfold a
    linarith
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(a j^i))
    (fun j => √(a j^i)*a j)
  simp only [← mul_assoc,← sq, mul_pow,Real.sq_sqrt (pow_nonneg (hp _) i),← pow_add] at ht
  rw [trace_power_sum h,trace_power_sum h,trace_power_sum h,div_pow,div_mul_div_comm,← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [pow_succ] at ht ⊢
  exact ht

theorem TraceLaw.growth {Z : ℕ → ℝ} {l d a : ℝ} (h : TraceLaw Z l d)
    (ha : a ≤ Z 1) (hc : ∀ i, Z (i+1)^2 ≤ Z i*Z (i+2)) (i : ℕ) : a*Z i ≤ Z (i+1) := by
  induction i with
  | zero => simpa [h.start] using ha
  | succ i ih =>
    apply le_of_mul_le_mul_left _ (h.pos i)
    linarith only [mul_le_mul_of_nonneg_right ih (h.pos (i+1)).le,hc i]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

omit [∀ d, FiniteDimensional ℝ (F d)] [∀ d, BorelSpace (F d)] [∀ d, MeasurableSpace (F d)] in
theorem axes_frame (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (U d) (V d)) :
    ∃ z : ∀ d, F d, ∀ᶠ d in atTop, Orthonormal ℝ ![U d,V d,z d] := by
  have aux (d : ℕ) : ∃ z : F d, (2 < finrank ℝ (F d) ∧ Axes (U d) (V d)) →
      Orthonormal ℝ ![U d,V d,z] := by
    by_cases h : 2 < finrank ℝ (F d) ∧ Axes (U d) (V d)
    · obtain ⟨w,hw,_⟩ := three_frame (w := 0) h.1 h.2 (by simp) (by simp)
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose z hz using aux
  refine ⟨z,?_⟩
  filter_upwards [hd,hv,eventually_gt_atTop 2] with d hdim hax hi
  exact hz d ⟨hdim.symm ▸ hi,hax⟩

theorem gaussian_trace_mean (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    Tendsto (fun x => tracePower (linearStep (sampleDesign (V x.1) x.1 x.2)
      (0.01/((N x.1:ℝ)/x.1)) 0) 1) (trainingFilter F N)
      (𝓝 (1-0.02/α+tau teacherLaw/4)) := by
  obtain ⟨z,hz⟩ := axes_frame hd hv
  have hp : 0 < α := by linarith
  let r := fun d => 0.01/((N d:ℝ)/d)
  have ht := (gaussian_position_columns hd (fun d => ![U d,V d,z d]) hz
    ((tendsto_const_nhds (x := (0.01:ℝ))).div hN hp.ne') hp
    (positive_sample_limit hp hN) hN 0 0).1
  rw [show positionDiag (1-2*(0.01/α)) 0 = 1-0.02/α+tau teacherLaw/4 by
    unfold positionDiag; rw [rawU_one]; ring] at ht
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hw : ∀ᶠ d : ℕ in atTop, 1 ≤ logWindow d := by
    filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with d h
    apply Nat.le_floor
    change 1 ≤ log (d:ℝ) at h
    norm_num
    linarith
  rw [Metric.tendsto_nhds]
  intro ε he
  have hh := half_pos he
  filter_upwards [hi.eventually hw,gaussian_margins ha hu hd hv hN he,
    window_trace r hh hd hv,(Metric.tendsto_nhds.mp ht _ hh)] with x h1 hm h2 h3
  obtain ⟨_,l,_,_,_,hx,_⟩ := hm.2
  have hb : offBound (V x.1) x.1 (r x.1) x.2 :=
    fun a => (hx.leading.bound a).trans (mul_le_mul_of_nonneg_right (by linarith [hx.upper]) (norm_nonneg _))
  have h4 := h2 hb 1 h1
  rw [pow_one] at h4
  simp only [gateColumn,Matrix.cons_val_zero,Matrix.cons_val_one,zero_smul] at h3
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (by rw [Real.dist_eq]; exact h4) h3).trans_le (by linarith))


theorem gaussian_trace_growth (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ x in trainingFilter F N,
      let Z := tracePower (linearStep (sampleDesign (V x.1) x.1 x.2)
        (0.01/((N x.1:ℝ)/x.1)) 0)
      ∀ i, 1.012*Z i ≤ Z (i+1) ∧ 1.012^i ≤ Z i ∧ Z (i+1)^2 ≤ Z i*Z (i+2) := by
  have hp : 0 < α := by linarith
  have ht : 1.012 < 1-0.02/α+tau teacherLaw/4 := by
    have hh : 0.02/α < 0.0052 := (div_lt_iff₀ hp).mpr (by linarith)
    linarith [certified_box.1]
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [hi.eventually hd,hi.eventually (eventually_gt_atTop 0),
    (gaussian_trace_mean ha hu hd hv hN).eventually (lt_mem_nhds ht),
    gaussian_margins ha hu hd hv hN hp] with x hd' hn hz hm
  obtain ⟨h,l,_,_,_,hx,_⟩ := hm.2
  have hl := h.trace_law hx (hd'.symm ▸ hn)
  have hc := trace_convex h.off.symm h.lower
  have hg := hl.growth hz.le hc
  intro Z i
  refine ⟨hg i,?_,hc i⟩
  induction i with
  | zero => rw [pow_zero]; exact hl.start.ge
  | succ i ih => rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hg i)

end
end GaussianComparison.Attention.Shortcut
