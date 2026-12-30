import GaussianComparison.Quant.ClipDrift

/-! The scalar clipped-loss ODE on the full unit interval. -/
namespace GaussianComparison.Quant.ClipODE
open MeasureTheory Real Set ClipDrift ClipMoments
open scoped NNReal
noncomputable section
variable {rd : ℝ → ℝ} {B α : ℝ}

theorem global (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (test : Bool) :
    LipschitzWith ⟨20*(B^2+1),by positivity⟩ (mean rd test) := by
  have h (x : ℝ) : mean rd test (max x 0) = mean rd test x := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx]
    have hx' := le_of_not_ge hx
    simp [mean,loss,max_eq_right hx',Real.sqrt_eq_zero_of_nonpos hx']
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [← h x,← h y]
  refine (regular hr hb test (le_max_right _ _) (le_max_right _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (by
    rw [abs_le]
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
      simp only [max_eq_left,max_eq_right,hx,hy] <;>
      constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]) (by positivity)

def cap (B : ℝ) := ∫ x, envelope B 0 1 x ^ 2 ∂law

theorem bounded (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (v : ℝ) :
    0 ≤ mean rd true v ∧ mean rd true v ≤ 1 + cap B := by
  have hi : Integrable (loss rd v 0 1) law :=
    (moments hr hb (le_refl _) (le_refl _) v).1
  simp only [mean,ite_true]
  refine ⟨integral_nonneg (fun x => by unfold loss; positivity),?_⟩
  have he := (square B 0 1).integrable_sq
  have h := integral_mono hi ((integrable_const 1).add he) (fun x => by
    have hx := dominate hb (by norm_num : (0:ℝ)^2 ≤ 0) (by norm_num : |(1:ℝ)| ≤ 1) v x
    change loss rd v 0 1 x ≤ 1 + envelope B 0 1 x ^ 2
    nlinarith [le_abs_self (loss rd v 0 1 x),sq_nonneg (envelope B 0 1 x - 1)])
  simpa [cap,integral_add (integrable_const (1:ℝ)) he] using h

def solution (rd : ℝ → ℝ) (α : ℝ) (r : ℝ → ℝ) :=
  r 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt r
    (mean rd true (r t/(α-1+t))) (Icc 0 1) t

theorem solve (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (ha : 1 < α) :
    ∃ r, solution rd α r ∧ ∀ q, solution rd α q → EqOn r q (Icc 0 1) := by
  let f := fun t x : ℝ => mean rd true (x/(α-1+t))
  let L : ℝ≥0 := ⟨1+cap B, (bounded hr hb 0).1.trans (bounded hr hb 0).2⟩
  let K : ℝ≥0 := ⟨20*(B^2+1)/(α-1),div_nonneg (by positivity) (by linarith)⟩
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : LipschitzWith K (f t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine ((global hr hb true).dist_le_mul _ _).trans ?_
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (by linarith [ht.1] : 0 < α-1+t)]
    change 20*(B^2+1)*(|x-y|/(α-1+t)) ≤ 20*(B^2+1)/(α-1)*|x-y|
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith [ht.1])
  let t₀ : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  have h : IsPicardLindelof f t₀ 0 L 0 L K := by
    refine ⟨fun t ht => (hl t ht).lipschitzOnWith,fun x _ => ?_,fun t _ x _ => ?_,?_⟩
    · exact (global hr hb true).continuous.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.add continuousOn_id) (fun t ht => by
          change α-1+t ≠ 0; linarith [ht.1]))
    · rw [Real.norm_eq_abs,abs_of_nonneg (bounded hr hb _).1]
      exact (bounded hr hb _).2
    · simp [t₀]
  obtain ⟨r,h0,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨r,⟨h0,hd⟩,fun q hq => ?_⟩
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ) (v:=f)
    (fun t ht => (hl t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => trivial)
    (fun t ht => (hq.2 t ht).continuousWithinAt)
    (fun t ht => (hq.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => trivial) (h0.trans hq.1.symm)
end
end GaussianComparison.Quant.ClipODE
