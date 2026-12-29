/- Two scale estimates suffice. No estimate of the locations of the
first p^(1/10) eigenvalues beyond the first spacing is needed. -/
import GaussianComparison.Limit.EdgeInputs
import GaussianComparison.Limit.ReplicaWeak
open MeasureTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank

private theorem scale_bound {P j D t : ℝ} (hp : 0 < P) (_hj : 0 ≤ j) (hjp : j ≤ P)
    (hd : 1 ≤ D) (_ht : 0 ≤ t) (hfirst : 1 ≤ P^3*t^4)
    (hbulk : P < j^10 → j^2 ≤ D*P^2*t^3) :
    j^5 ≤ (D*P)^5*t^6 := by
  have hd0 : 0 < D := by linarith
  by_cases h : j^10 ≤ P
  · have hh : j^5 ≤ P^5*t^6 := by
      apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
      calc
        (j^5)^2 = j^10 := by ring
        _ ≤ P := h
        _ ≤ P*(P^3*t^4)^3 := le_mul_of_one_le_right hp.le (one_le_pow₀ hfirst)
        _ = _ := by ring
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le (le_mul_of_one_le_left hp.le hd) 5) (by positivity))
  · calc
      j^5 = j*(j^2)^2 := by ring
      _ ≤ P*(D*P^2*t^3)^2 := by gcongr; exact hbulk (lt_of_not_ge h)
      _ = D^2*P^5*t^6 := by ring
      _ ≤ D^5*P^5*t^6 := by gcongr; norm_num
      _ = _ := by ring

/-- All other eigenvalues lie at least p^(-3/4) above the bottom. -/
def FirstSpacing (α : ℝ) (n p : ℕ → ℕ) : Prop :=
  ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
    {X | ∃ i, (∀ k, dW α X i ≤ dW α X k) ∧
      ∃ k, k ≠ i ∧ (p j : ℝ)^3 * (dW α X k-dW α X i)^4 < 1}

/-- Rank r starts at zero. Above p^(1/10), require a lower separation
of order (r/p)^(2/3). The enumeration need only witness these inequalities. -/
def BulkSpacing (α : ℝ) (n p : ℕ → ℕ) : Prop :=
  ∃ D ≥ (1:ℝ), ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
    {X | ∃ i, (∀ k, dW α X i ≤ dW α X k) ∧ ¬ ∃ r : Equiv.Perm (Fin (p j)),
      (r i).val = 0 ∧ ∀ k, (p j : ℝ) < ((r k).val:ℝ)^10 →
        ((r k).val:ℝ)^2 ≤ D*(p j:ℝ)^2*(dW α X k-dW α X i)^3}

theorem sparse_of_scales {α : ℝ} {n p : ℕ → ℕ} (hs : Sizes α n p)
    (hf : FirstSpacing α n p) (hb : BulkSpacing α n p) : SparseEdge α n p := by
  obtain ⟨D,hD,hb⟩ := hb
  refine ⟨D,by linarith,?_⟩
  unfold FirstSpacing at hf
  have hall := probTo0_union hf hb
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) hall
  rintro X ⟨i,hi,hbad⟩
  by_contra ht
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or] at ht
  obtain ⟨r,hr,hr'⟩ := not_not.mp (fun h => ht.2 ⟨i,hi,h⟩)
  apply hbad
  intro t ht0
  let S := neighbours (dW α X) i t
  by_cases hS : S.Nonempty
  · obtain ⟨k,hk,hmax⟩ := exists_max_image S (fun k => (r k).val) hS
    have hc : S.card ≤ (r k).val := by
      have hh : S.card ≤ (Finset.Ioc 0 (r k).val).card := by
        apply card_le_card_of_injOn (fun l => (r l).val) _ (Fin.val_injective.comp r.injective).injOn
        intro l hl
        have hne := (mem_filter.mp (mem_filter.mp hl).1).2
        exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun hz =>
          hne (r.injective (Fin.ext (hz.trans hr.symm)))),hmax l hl⟩
      simpa using hh
    obtain ⟨hk',hk''⟩ := mem_filter.mp hk
    have hlo := sub_nonneg.mpr (hi k)
    have hfirst : 1 ≤ (p j:ℝ)^3*(dW α X k-dW α X i)^4 :=
      le_of_not_gt fun h => ht.1 ⟨i,hi,k,(mem_filter.mp hk').2,h⟩
    have hp : (0:ℝ) < p j := by exact_mod_cast (hs.pos j).2
    have hd : 0 < D := by linarith
    have h := scale_bound hp (Nat.cast_nonneg (α:=ℝ) (r k).val)
      (by exact_mod_cast (r k).isLt.le) hD hlo hfirst (hr' k)
    exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hc) _)
      (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo hk'' _) (by positivity)))
  · change (S.card:ℝ)^5 ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,Nat.cast_zero,zero_pow (by decide : 5 ≠ 0)]
    have hd : 0 < D := by linarith
    positivity

theorem edge_inputs_of_scales {α : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p)
    (hf : FirstSpacing α n p) (hb : BulkSpacing α n p) : EdgeGap α n p ∧ EdgeStieltjes α n p :=
  (sparse_of_scales hs hf hb).inputs ha hs

namespace Replica
theorem original_weak_of_scales {α γ β : ℝ} {n p : ℕ → ℕ}
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p) (hf : FirstSpacing α n p) (hr : BulkSpacing α n p) :
    Tendsto (fun j => conditionalLaw γ β (n j) (p j)) atTop
      (𝓝 (twoAtoms (A0star α γ) (B0star α γ))) := by
  obtain ⟨hg,hi⟩ := edge_inputs_of_scales hα hs hf hr
  exact original_weak hα hγ hb hbelow hs hg hi
end Replica
end GaussianComparison.Limit
