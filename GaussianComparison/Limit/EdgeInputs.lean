/- Recover both edge inputs from local counting. -/
import GaussianComparison.Limit.EdgeCrowding
open MeasureTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank

private lemma far_kernel {x t u b : ℝ} (hu : 0 < u) (hx : u^5 ≤ x)
    (ht : 0 < t) (hb : 0 < b) (hs : t ≤ b*u^10) :
    1/x ≤ 1/(x+t)+b := by
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hh : t ≤ b*(x*(x+t)) := by
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
    rw [show u^10 = u^5*u^5 by ring]
    exact mul_le_mul hx (by linarith) (by positivity) hx'.le
  field_simp
  nlinarith

theorem SparseAt.upper {p : ℕ} (hp : 0 < p) {d : Fin p → ℝ} {i : Fin p}
    (hi : ∀ k, d i ≤ d k) {K u b z : ℝ} (hK : 0 < K) (h : SparseAt K d i)
    (hu : 0 < u) (hb : 0 < b) (hz : z < d i) (hs : d i-z ≤ b*u^10) :
    gapTrace d i ≤ edgeTrace d z + b + 64*K*u := by
  let S := univ.filter (· ≠ i)
  let P := fun k => d k-d i ≤ u^5
  let F := fun k => 1/(d k-z)+b
  have hf : ∀ k, 0 ≤ F k := fun k => add_nonneg
    (one_div_nonneg.mpr (sub_nonneg.mpr (hz.le.trans (hi k)))) hb.le
  have hfar : ∑ k ∈ S.filter (fun k => ¬ P k), 1/(d k-d i) ≤ ∑ k, F k := by
    refine le_trans (sum_le_sum fun k hk => ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun k _ _ => hf k))
    have hh := far_kernel hu (lt_of_not_ge (mem_filter.mp hk).2).le (sub_pos.mpr hz) hb hs
    rw [show d k-d i+(d i-z) = d k-z by ring] at hh
    exact hh
  have hnear := h.near_sum hK hu
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold gapTrace edgeTrace
  rw [← sum_filter_add_sum_filter_not S P]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hnear hfar) (by positivity)) ?_
  unfold F
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

theorem SparseEdge.stieltjes {α : ℝ} {n p : ℕ → ℕ} (h : SparseEdge α n p)
    (ha : 1 < α) (hs : Sizes α n p) : EdgeStieltjes α n p := by
  obtain ⟨K,hK,hsparse⟩ := h
  intro ε he
  let b := ε/4
  let u := b/(64*K)
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  have hu' : 64*K*u = b := by unfold u; field_simp
  obtain ⟨r,hr,hg⟩ := mpG_left ha hb
  let δ := min r (b*u^10/2)
  have hd : 0 < δ := lt_min hr (by positivity)
  have hm := abs_le.mp (hg (wm α-δ) ⟨by linarith [show δ ≤ r from min_le_left _ _],by linarith⟩)
  have ht := edgeTrace_conv ha hs (sub_lt_self (wm α) hd) hb
  have hw := bottom_window ha hs (show 0 < δ/2 by positivity)
  have hall := probTo0_union (edgeStieltjes_lower ha hs he)
    (probTo0_union hsparse (probTo0_union hw ht))
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) hall
  rintro X ⟨i,hi,hbad⟩
  change ε < |gapTrace (dW α X) i - mpG α (wm α)| at hbad
  by_contra hn
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hn
  have hlo := le_of_not_gt (fun h => hn.1 ⟨i,hi,h⟩)
  have hsp := not_not.mp (fun h => hn.2.1 ⟨i,hi,h⟩)
  have hw' := abs_le.mp (le_of_not_gt fun h => hn.2.2.1 ⟨i,hi,h⟩)
  have hup := SparseAt.upper (hs.pos j).2 hi hK hsp hu hb (z:=wm α-δ)
    (by linarith) (by linarith [show δ ≤ b*u^10/2 from min_le_right _ _])
  have ht' := (abs_le.mp hn.2.2.2).2
  exact hbad.not_ge (abs_le.mpr ⟨by linarith,by linarith [show ε = 4*b by unfold b; ring]⟩)

theorem SparseEdge.inputs {α : ℝ} {n p : ℕ → ℕ} (h : SparseEdge α n p)
    (ha : 1 < α) (hs : Sizes α n p) : EdgeGap α n p ∧ EdgeStieltjes α n p :=
  ⟨h.gap hs,h.stieltjes ha hs⟩
end GaussianComparison.Limit
