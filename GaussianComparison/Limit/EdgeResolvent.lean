/- Bulk resolvent estimates near the bottom of the Wishart spectrum.
The lower bound needs neither simplicity nor local spectral estimates. -/
import GaussianComparison.Limit.RootCond
open MeasureTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank

theorem mpG_left {α : ℝ} (ha : 1 < α) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ z ∈ Icc (wm α-r) (wm α), |mpG α z - mpG α (wm α)| ≤ ε := by
  have ha0 : 0 < α := by linarith
  have hu := ue_pos ha
  let v := max (ue α/2) (ue α-ε/α)
  have hv : v ∈ Ioo 0 (ue α) :=
    ⟨lt_max_of_lt_left (by linarith),max_lt (by linarith) (sub_lt_self _ (by positivity))⟩
  have hv' : v ∈ Ioc 0 (ue α) := ⟨hv.1,hv.2.le⟩
  have hu' : ue α ∈ Ioc 0 (ue α) := ⟨hu,le_rfl⟩
  obtain ⟨hm,hs,hg⟩ := lem_mpinv ha
  have hz := hm hv' hu' hv.2
  rw [zu_ue' ha] at hz
  refine ⟨_,sub_pos.mpr hz,fun z hz' => ?_⟩
  obtain ⟨u,hu,rfl⟩ := (show z ∈ zu α '' Ioc 0 (ue α) by rw [hs]; exact hz'.2)
  have hvu : v ≤ u := le_of_not_gt fun h => by linarith [hm hu hv' h,hz'.1]
  have hw := (hg _ hu').1
  rw [zu_ue' ha] at hw
  rw [(hg _ hu).1,hw,abs_le]
  have hl := (le_max_right (ue α/2) (ue α-ε/α)).trans hvu
  have hl' := mul_le_mul_of_nonneg_left hl ha0.le
  rw [mul_sub,mul_div_cancel₀ _ ha0.ne'] at hl'
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu.2 ha0.le]

def edgeTrace {p : ℕ} (d : Fin p → ℝ) (z : ℝ) :=
  (p : ℝ)⁻¹ * ∑ k, 1 / (d k-z)

def gapTrace {p : ℕ} (d : Fin p → ℝ) (i : Fin p) :=
  (p : ℝ)⁻¹ * ∑ k ∈ univ.filter (· ≠ i), 1 / (d k-d i)

theorem edgeTrace_conv {α z ε : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p)
    (hz : z < wm α) (he : 0 < ε) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ =>
      {X | ε < |edgeTrace (dW α X) z - mpG α z|} := by
  obtain ⟨a,ha',haw⟩ := exists_between (max_lt (wm_pos ha) hz)
  exact emp_conv ha hs (lt_of_le_of_lt (le_max_left _ _) ha') haw
    (lt_add_one (wp α)) (φ := fun x => 1/(x-z)) (by fun_prop)
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun x hx => (sub_pos.mpr ((lt_of_le_of_lt (le_max_right _ _) ha').trans_le hx.1)).ne') he

theorem bottom_window {α δ : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p)
    (hd : 0 < δ) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ =>
      {X | ∃ i, (∀ k, dW α X i ≤ dW α X k) ∧ δ < |dW α X i - wm α|} := by
  have ha0 : 0 < α := by linarith
  have hn := exists_eig_near ha hs ⟨le_rfl,((wm_lt_one ha).trans (one_lt_wp ha)).le⟩
    (lt_min hd (wm_pos ha)) (min_le_right _ _)
  have h := probTo0_union hn (edge_low ha hs hd)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) h
  rintro X ⟨i,hi,hbad⟩
  by_contra ht
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at ht
  obtain ⟨⟨k,hk⟩,hl⟩ := ht
  rw [cntX_eq,Finset.card_eq_zero,Finset.filter_eq_empty_iff] at hl
  have hh : wm α - δ ≤ dW α X i := by
    rw [dW,le_div_iff₀ ha0]; linarith [not_le.mp (hl (mem_univ i))]
  have hh' := (abs_le.mp (hk.trans (min_le_left _ _))).2
  exact hbad.not_ge (abs_le.mpr ⟨by linarith,by linarith [hi k]⟩)

private lemma lower_kernel {x t δ : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hd : t ≤ 2*δ) :
    2/(x+t+2*δ) - 1/(x+t) ≤ 1/x := by
  have h : 0 < δ := by linarith
  by_cases h0 : x = 0
  · subst x
    simp only [zero_add,div_zero,sub_nonpos]
    rw [div_le_div_iff₀ (by positivity) ht]; linarith
  have hx' := hx.lt_of_ne (Ne.symm h0)
  rw [sub_le_iff_le_add]
  have h1 := one_div_le_one_div_of_le hx' (show x ≤ x+t+2*δ by linarith)
  have h2 := one_div_le_one_div_of_le (show 0 < x+t by positivity)
    (show x+t ≤ x+t+2*δ by linarith)
  simp only [div_eq_mul_inv] at *; linarith

theorem lower_double {p : ℕ} (d : Fin p → ℝ) (i : Fin p) (hi : ∀ k, d i ≤ d k)
    {w δ : ℝ} (ht : w-δ < d i) (hd : d i ≤ w+δ) :
    2 * edgeTrace d (w-3*δ) - edgeTrace d (w-δ) ≤ gapTrace d i := by
  unfold edgeTrace gapTrace
  rw [mul_left_comm,← mul_sub,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_filter]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
  have h := lower_kernel (sub_nonneg.mpr (hi k)) (sub_pos.mpr ht)
    (show d i - (w-δ) ≤ 2*δ by linarith)
  rw [show d k-d i+(d i-(w-δ))+2*δ = d k-(w-3*δ) by ring,
      show d k-d i+(d i-(w-δ)) = d k-(w-δ) by ring] at h
  rw [← mul_div_assoc,mul_one]
  split
  · exact h
  · rename_i he; push Not at he; simpa [he] using h

theorem edgeStieltjes_lower {α : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p)
    {ε : ℝ} (he : 0 < ε) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun _ =>
      {X | ∃ i, (∀ k, dW α X i ≤ dW α X k) ∧ gapTrace (dW α X) i < mpG α (wm α)-ε} := by
  obtain ⟨r,hr,hg⟩ := mpG_left ha (show 0 < ε/6 by positivity)
  let δ := r/3
  have hd : 0 < δ := by unfold δ; positivity
  have h1 := edgeTrace_conv ha hs (sub_lt_self (wm α) hd) (show 0 < ε/6 by positivity)
  have h2 := edgeTrace_conv ha hs (sub_lt_self (wm α) (show 0 < 3*δ by positivity))
    (show 0 < ε/6 by positivity)
  have hall := probTo0_union (bottom_window ha hs (show 0 < δ/2 by positivity)) (probTo0_union h1 h2)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) hall
  rintro X ⟨i,hi,hbad⟩
  by_contra ht
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at ht
  have hw := abs_le.mp (le_of_not_gt fun h => ht.1 ⟨i,hi,h⟩)
  have hl := lower_double (dW α X) i hi (w:=wm α) (δ:=δ) (by linarith) (by linarith)
  have hu := abs_le.mp (hg (wm α-δ) ⟨by unfold δ; linarith, by linarith⟩)
  have hv := abs_le.mp (hg (wm α-3*δ) ⟨by unfold δ; linarith, by linarith⟩)
  linarith [(abs_le.mp ht.2.1).2,(abs_le.mp ht.2.2).1]
end GaussianComparison.Limit
