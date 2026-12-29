import GaussianComparison.Frozen.RowSide

open MeasureTheory
namespace GaussianComparison.Bridge
variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity after centering needs no regularity of the value at zero. -/
theorem continuous_centered [TopologicalSpace Ξ] (f : Ξ → E → ℝ)
    (g : Ξ → E → E →L[ℝ] ℝ) (hd : ∀ w x, HasFDerivAt (f w) (g w x) x)
    (hc : Continuous (fun p : Ξ × E => g p.1 p.2)) :
    Continuous (fun p : Ξ × E => f p.1 p.2 - f p.1 0) := by
  let G := fun (p : Ξ × E) (t : ℝ) => g p.1 (t • p.2) p.2
  have h : Continuous (Function.uncurry G) :=
    (hc.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.smul (continuous_snd.comp continuous_fst)))).clm_apply
      (continuous_snd.comp continuous_fst)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 1).congr ?_
  intro p
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ => f p.1 (s • p.2)) (G p t) t := by
    have d : HasDerivAt (fun s : ℝ => s • p.2) p.2 t := by
      simpa using (hasDerivAt_id' t).smul_const p.2
    exact (hd _ _).comp_hasDerivAt t d
  have hg : Continuous (G p) := h.comp (continuous_const.prodMk continuous_id)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ht t) (hg.intervalIntegrable 0 1)

/-- The gradient map, and hence its derivative in the row variable, are unchanged. -/
theorem offset_derivatives (f : Ξ → E → ℝ) (c : Ξ → ℝ) (w : Ξ) :
    fderiv ℝ (fun x => f w x + c w) = fderiv ℝ (f w) ∧
    fderiv ℝ (fderiv ℝ (fun x => f w x + c w)) = fderiv ℝ (fderiv ℝ (f w)) := by
  have e : fderiv ℝ (fun x => f w x + c w) = fderiv ℝ (f w) := by
    ext x; simp [fderiv_add_const]
  exact ⟨e,by rw [e]⟩

/-- Both unilateral saddle inequalities are unchanged pathwise. -/
theorem offset_saddle {A B : Type*} (F : A → B → ℝ) (a : A) (b : B) (c : ℝ) :
    ((∀ x, F a b + c ≤ F x b + c) ∧ (∀ y, F a y + c ≤ F a b + c)) ↔
      ((∀ x, F a b ≤ F x b) ∧ (∀ y, F a y ≤ F a b)) := by simp

end GaussianComparison.Bridge
