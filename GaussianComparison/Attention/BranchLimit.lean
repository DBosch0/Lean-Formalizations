import GaussianComparison.Attention.LimitThm

/-! Paper IV, the strict branch comparison and the uniform statement for
all empirical minimisers in the last part of the transition theorem. -/
open MeasureTheory Filter Topology
namespace GaussianComparison.Attention
open Explore GaussianComparison.Limit

/-- A minimiser at the origin would give the same value on both branches. -/
theorem strict_branch (P : Params) {α th m : ℝ} (hα : 0 < α)
    (hb : HypBranch P α th m) :
    (ePos P α < eSem P α → th = 0 ∧ m ≠ 0) ∧
    (eSem P α < ePos P α → th ≠ 0 ∧ m = 0) := by
  constructor
  · intro h
    obtain ⟨a,b,q,ha,hq,he⟩ := eC_attained P hα (C := {x : ℝ × ℝ | x.1 = 0})
      (isClosed_eq continuous_fst continuous_const) ⟨(0,0),rfl⟩
    have hv : ePot P α a b q = ePos P α := he
    obtain ⟨ht,hm⟩ := hb.2 a b q hq (hv.trans (hb.1.trans (min_eq_left h.le)).symm)
    have ha' : a = 0 := ha
    refine ⟨abs_eq_zero.mp (ht.symm.trans (by simp [ha'])),?_⟩
    intro hz
    have h0 : b = 0 := abs_eq_zero.mp (hm.trans (by simp [hz]))
    have hl := eC_le P hα (C := {x : ℝ × ℝ | x.2 = 0}) (a,b,Real.sqrt q) h0 (Real.sqrt_nonneg _)
    simp only [Real.sq_sqrt hq] at hl
    exact h.not_ge (hl.trans_eq hv)
  · intro h
    obtain ⟨a,b,q,hm,hq,he⟩ := eC_attained P hα (C := {x : ℝ × ℝ | x.2 = 0})
      (isClosed_eq continuous_snd continuous_const) ⟨(0,0),rfl⟩
    have hv : ePot P α a b q = eSem P α := he
    obtain ⟨ht,hb'⟩ := hb.2 a b q hq (hv.trans (hb.1.trans (min_eq_right h.le)).symm)
    have hm' : b = 0 := hm
    refine ⟨?_,abs_eq_zero.mp (hb'.symm.trans (by simp [hm']))⟩
    intro hz
    have h0 : a = 0 := abs_eq_zero.mp (ht.trans (by simp [hz]))
    have hl := eC_le P hα (C := {x : ℝ × ℝ | x.1 = 0}) (a,b,Real.sqrt q) h0 (Real.sqrt_nonneg _)
    simp only [Real.sq_sqrt hq] at hl
    exact h.not_ge (hl.trans_eq hv)

/-- The event is simultaneous over all minimisers, so no measurable
choice of a minimiser is required. -/
theorem thm_limit_c (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ}
    (hS : AttnSeq α n d u Qs) {th m th₀ m₀ Qw : ℝ}
    (hc : HypConv P α th₀ m₀ Qw) (hb : HypBranch P α th m) :
    (ePos P α < eSem P α → th = 0 ∧ m ≠ 0) ∧
    (eSem P α < ePos P α → th ≠ 0 ∧ m = 0) ∧
    ∀ δ > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      IsMinOn (risk P (u j) (Qs j) x) Set.univ Q →
      |(|thOv (Qs j) Q| - |th|)| ≤ δ ∧ |(|mOv (u j) Q| - |m|)| ≤ δ} := by
  obtain ⟨hp,hs⟩ := strict_branch P hS.hα hb
  refine ⟨hp,hs,?_⟩
  intro δ hδ
  obtain ⟨η,hη,h⟩ := localise_projected P hS hb.2 δ hδ
  have hgood : ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j =>
      {x | |minRisk P (u j) (Qs j) x Set.univ - eStar P α| ≤ η} := by
    have hl := thm_limit_a P hS hc η hη
    have hm (j : ℕ) : MeasurableSet {x : Data (n j) (d j) |
        η < |minRisk P (u j) (Qs j) x Set.univ - eStar P α|} :=
      measurableSet_lt measurable_const ((measurable_minRisk P _ _ _).sub_const _).abs
    have he := (tendsto_const_nhds (x := (1 : ℝ))).sub hl
    rw [sub_zero] at he
    apply he.congr'
    filter_upwards with j
    rw [← probReal_compl_eq_one_sub (hm j)]
    congr 1
    ext x; simp
  have hboth := probTo1_inter h hgood fun j =>
    measurableSet_le ((measurable_minRisk P _ _ _).sub_const _).abs measurable_const
  refine probTo1_mono' ?_ hboth
  intro j x hx Q hQ
  apply hx.1 Q
  have eq : minRisk P (u j) (Qs j) x Set.univ = risk P (u j) (Qs j) x Q :=
    IsLeast.csInf_eq ⟨⟨Q,Set.mem_univ _,rfl⟩,by rintro _ ⟨q,hq,rfl⟩; exact hQ hq⟩
  have hx' := hx.2
  change |minRisk P (u j) (Qs j) x Set.univ - eStar P α| ≤ η at hx'
  rw [eq] at hx'
  linarith [(abs_le.mp hx').2]
end GaussianComparison.Attention
