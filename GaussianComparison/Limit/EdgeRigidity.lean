/- One-sided rigidity and a positive weak spacing limit give both
edge inputs, including the singular sum at the random bottom. -/
import GaussianComparison.Limit.EdgeClassical
open MeasureTheory Real Filter Topology Set Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank

/-- At the finite aspect q=n/p, allow a common location error e=o_P(p^(-3/5)).
Only an upper bound at the bottom and lower quantiles elsewhere enter.
The factor α/q converts the paper's fixed normalisation to the finite one. -/
def EdgeRigidity (α : ℝ) (n p : ℕ → ℕ) : Prop :=
  ∀ η > (0:ℝ), ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
    {X | let q := (n j:ℝ) / p j
         ∃ i, (∀ k, dW α X i ≤ dW α X k) ∧ ¬ ∃ (e : ℝ) (r : Equiv.Perm (Fin (p j))),
          0 ≤ e ∧ (p j:ℝ)^2*e^3 ≤ η*(p j:ℝ)^(1/5:ℝ) ∧ (r i).val = 0 ∧
          α/q*dW α X i ≤ wm q+e ∧ ∀ k, ((r k).val:ℝ)/p j ≤ PhiM q (α/q*dW α X k+e)}

theorem EdgeRigidity.bulk {α : ℝ} {n p : ℕ → ℕ} (h : EdgeRigidity α n p)
    (ha : 1 < α) (hs : Sizes α n p) : BulkSpacing α n p := by
  let a := (α+1)/2
  have ha' : 1 < a := by unfold a; linarith
  have haa : a < α := by unfold a; linarith
  obtain ⟨K,hK,hm⟩ := PhiM_edge_uniform ha' (haa.le.trans (le_add_of_nonneg_right zero_le_one))
  have hk : 0 < K := by linarith
  refine ⟨8*K*α^3,one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ha.le),?_⟩
  refine probTo0_of_subset ?_ (h (1/(128*K)) (by positivity))
  filter_upwards [hs.ratio.eventually (Icc_mem_nhds haa (lt_add_one α))] with j hj
  let q := (n j:ℝ)/p j
  have hq : q ∈ Icc a (α+1) := hj
  have hq1 := ha'.trans_le hq.1
  have hq0 : 0 < q := by linarith
  have ha0 : 0 < α := by linarith
  have hp : (0:ℝ) < p j := by exact_mod_cast (hs.pos j).2
  rintro X ⟨i,hi,hbad⟩
  refine ⟨i,hi,?_⟩
  rintro ⟨e,r,he,herr,hr,ht,hcdf⟩
  apply hbad
  refine ⟨r,hr,fun k hlarge => ?_⟩
  let y := α/q*(dW α X k-dW α X i)
  have hy : 0 ≤ y := mul_nonneg (by positivity) (sub_nonneg.mpr (hi k))
  have hu : α/q*dW α X k + e ≤ wm q + (y+2*e) := by
    change α/q*dW α X i ≤ wm q+e at ht
    unfold y; linarith
  have : IsProbabilityMeasure (mpLaw' q) := isProbabilityMeasure_mpLaw' hq1
  have hh : ((r k).val:ℝ)/p j ≤ PhiM q (wm q+(y+2*e)) :=
    (hcdf k).trans (measureReal_mono (Iic_subset_Iic.mpr hu))
  have hj' : (p j:ℝ)^(1/5:ℝ) ≤ ((r k).val:ℝ)^2 := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,← pow_mul]
    norm_num
    exact hlarge.le
  have he' : 128*K*(p j:ℝ)^2*e^3 ≤ ((r k).val:ℝ)^2 := by
    have hh' := mul_le_mul_of_nonneg_left herr (show 0 ≤ 128*K by positivity)
    rw [← mul_assoc (128*K) (1/(128*K)),mul_one_div_cancel (by positivity),one_mul] at hh'
    linarith
  have hy' : y ≤ α*(dW α X k-dW α X i) :=
    mul_le_mul_of_nonneg_right (div_le_self ha0.le hq1.le) (sub_nonneg.mpr (hi k))
  refine (rank_separation hK hp (Nat.cast_nonneg _) hy he (hm q hq) hh he').trans ?_
  have hpow := pow_le_pow_left₀ hy hy' 3
  refine (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 8*K*(p j:ℝ)^2 by positivity)).trans
    ?_
  exact le_of_eq (by ring)

theorem edge_inputs {α : ℝ} {n p : ℕ → ℕ} (ha : 1 < α) (hs : Sizes α n p)
    (hg : PositiveSpacingLimit α n p) (hr : EdgeRigidity α n p) :
    EdgeGap α n p ∧ EdgeStieltjes α n p :=
  edge_inputs_of_scales ha hs (hg.first hs) (hr.bulk ha hs)

namespace Replica
theorem original_weak_of_rigidity {α γ β : ℝ} {n p : ℕ → ℕ}
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p) (hg : PositiveSpacingLimit α n p) (hr : EdgeRigidity α n p) :
    Tendsto (fun j => conditionalLaw γ β (n j) (p j)) atTop
      (𝓝 (twoAtoms (A0star α γ) (B0star α γ))) :=
  original_weak_of_scales hα hγ hb hbelow hs (hg.first hs) (hr.bulk hα hs)
end Replica
end GaussianComparison.Limit
