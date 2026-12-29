/- A local counting bound at the random bottom implies the logarithmic gap
and uniform smallness of the singular part of the resolvent. -/
import GaussianComparison.Limit.EdgeResolvent
open MeasureTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank
variable {p : ℕ}

def neighbours (d : Fin p → ℝ) (i : Fin p) (t : ℝ) :=
  (univ.filter (· ≠ i)).filter fun k => d k-d i ≤ t

/-- At most K p t^(6/5) other eigenvalues within t of the minimum.
The fifth power avoids fractional powers at zero. -/
def SparseAt (K : ℝ) (d : Fin p → ℝ) (i : Fin p) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ((neighbours d i t).card : ℝ)^5 ≤ (K*p)^5 * t^6

def SparseEdge (α : ℝ) (n p : ℕ → ℕ) : Prop :=
  ∃ K > 0, ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ =>
    {X | ∃ i, (∀ k, dW α X i ≤ dW α X k) ∧ ¬ SparseAt K (dW α X) i}

theorem SparseAt.separate {K t : ℝ} {d : Fin p → ℝ} {i : Fin p}
    (h : SparseAt K d i) (ht : 0 ≤ t) (hs : (K*p)^5*t^6 < 1) :
    ∀ k, k ≠ i → d i + t < d k := by
  intro k hk
  by_contra! hle
  have hm : k ∈ neighbours d i t := by simp [neighbours,hk]; linarith
  have hc : (1:ℝ) ≤ (neighbours d i t).card := by exact_mod_cast card_pos.mpr ⟨k,hm⟩
  exact hs.not_ge ((one_le_pow₀ hc).trans (h t ht))

theorem SparseEdge.gap {α : ℝ} {n p : ℕ → ℕ} (h : SparseEdge α n p)
    (hs : Sizes α n p) : EdgeGap α n p := by
  obtain ⟨K,hK,hsparse⟩ := h
  intro C hC
  have hp : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hl : Tendsto (fun x : ℝ => log x ^ (6:ℕ) / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (↑(6:ℕ)) one_pos).tendsto_div_nhds_zero
  have ht := (hl.comp hp).const_mul (K^5*C^6)
  rw [mul_zero] at ht
  refine probTo0_of_subset ?_ hsparse
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  intro X hx
  have hjp := (hs.pos j).2
  have hpos : 0 < (p j : ℝ) := by exact_mod_cast hjp
  have hlog := log_nonneg (show (1:ℝ) ≤ p j by exact_mod_cast hjp)
  obtain ⟨i,_,hi⟩ := exists_min_image univ (dW α X) ⟨⟨0,hjp⟩,mem_univ _⟩
  refine ⟨i,fun k => hi k (mem_univ _),fun hb => hx ⟨i,fun k hk =>
    (hb.separate (t:=C*log (p j)/p j) (by positivity) ?_ k hk).le⟩⟩
  rw [show (K*p j)^5*(C*log (p j)/p j)^6 = K^5*C^6*(log (p j)^6/p j) by field_simp]
  exact hj

private theorem dyadic {K : ℝ} (hK : 0 < K) {d : Fin p → ℝ} {i : Fin p}
    (h : SparseAt K d i) (m : ℕ) (u : ℝ) (hu : 0 < u)
    (hem : neighbours d i ((u*(1/2)^m)^5) = ∅) :
    ∑ k ∈ neighbours d i (u^5), 1/(d k-d i) ≤ 64*K*p*u := by
  induction m generalizing u with
  | zero =>
    simp only [pow_zero,mul_one] at hem
    rw [hem,sum_empty]; positivity
  | succ m ih =>
    have hsmall := ih (u/2) (by positivity) (by
      rw [show u/2*(1/2)^m = u*(1/2)^(m+1) by ring]; exact hem)
    let S := neighbours d i (u^5)
    let P := fun k => d k-d i ≤ (u/2)^5
    have hsub : S.filter P = neighbours d i ((u/2)^5) := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ u/2) (show u/2 ≤ u by linarith) 5
      ext k
      simp only [S,P,neighbours,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hh⟩,h.2⟩⟩
    have hc : (S.card : ℝ) ≤ K*p*u^6 := by
      apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
      rw [mul_pow,← pow_mul,show 6*5 = 5*6 from rfl,pow_mul]
      exact h _ (by positivity)
    rw [← sum_filter_add_sum_filter_not S P,hsub]
    have hb := sum_le_card_nsmul (S.filter fun k => ¬ P k) (fun k => 1/(d k-d i))
      (1/(u/2)^5) (fun k hk => one_div_le_one_div_of_le (by positivity)
        (lt_of_not_ge (mem_filter.mp hk).2).le)
    rw [nsmul_eq_mul] at hb
    have hc' : ((S.filter fun k => ¬ P k).card : ℝ) ≤ K*p*u^6 :=
      le_trans (by exact_mod_cast card_filter_le S (fun k => ¬ P k)) hc
    have hh := hb.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
    rw [show K*p*u^6*(1/(u/2)^5) = 32*K*p*u by field_simp; ring] at hh
    linarith

theorem SparseAt.near_sum {K : ℝ} (hK : 0 < K) {d : Fin p → ℝ} {i : Fin p}
    (h : SparseAt K d i) {u : ℝ} (hu : 0 < u) :
    ∑ k ∈ neighbours d i (u^5), 1/(d k-d i) ≤ 64*K*p*u := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul u
  have hl := ((ht.pow 5).pow 6).const_mul ((K*p)^5)
  rw [mul_zero,zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 6 ≠ 0),mul_zero] at hl
  obtain ⟨m,hm⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  apply dyadic hK h m u hu
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨hk',hk''⟩ := mem_filter.mp hk
  have hh := h.separate (t:=(u*(1/2)^m)^5) (by positivity) hm k (mem_filter.mp hk').2
  linarith
end GaussianComparison.Limit
