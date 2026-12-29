import GaussianComparison.Cascade.IsingCurve
/-! A common increase of the heights changes only the initial spread.
The optimizer on each side fixes the mean of the corresponding root curve. -/
open MeasureTheory Real Finset
noncomputable section
namespace GaussianComparison.Cascade.Ising

variable {r i : ℕ} {x : ℕ → ℝ} {ν : Field}
abbrev branches (r : ℕ) := brLaw (gK 1) r

lemma branch_prob (r : ℕ) : IsProbabilityMeasure (branches r) := brLaw_prob marks

private lemma root_avg {q : Grid} (f : Field) {g : Tree r → ℝ} (hg : OB 1 g) :
    tlt (gK 1) (leaf r q f) g = ∫ w, dcond (gK 1) (leaf r q f) 0 g w ∂branches r := by
  obtain ⟨_,hk,hL⟩ := leaf_lip r q f
  rw [tlt_eq hk marks hL hg.1 hg.2 (Nat.zero_le r)]
  simp only [lgW,show Icc 1 (0:ℕ) = ∅ by decide,sum_empty,exp_zero,one_mul]

lemma root_mean (hν : IntType ν) (hx : x ∈ Mono1 r) :
    (∫ w, meanAt r (grid r x) (opt ν r x) 0 w ∂branches r) = ν 1 - ν 0 :=
  (root_avg (opt ν r x) (sign_ob r (mono_grid hx) _)).symm.trans (opt_mean hν hx)

lemma root_level (ν : Field) (hx : x ∈ Mono1 r) (hi : i ≤ r) :
    level ν r x i = ∫ w, sqAt r (grid r x) (opt ν r x) i 0 w ∂branches r := by
  let f := opt ν r x
  let q := grid r x
  refine Eq.trans ?_ (root_avg f (square_ob (mono_grid hx) f hi))
  change lev (r := r) (gK 1) (muM mupm) (Hq Vpm f q) i (fun x y => Vpm x.2 0 * Vpm y.2 0) = _
  rw [lev_eq_tlt]
  refine congrArg (tlt (gK 1) (leaf r q f)) ?_
  funext ω
  rw [condPair_prod_fn _ _ _ _ (fun x => Vpm x.2 0) (fun x => Vpm x.2 0),pow_two]
  rfl

def moments (ν : Field) (r i : ℕ) (x : ℕ → ℝ) (w : Tree r) : Point :=
  (meanAt r (grid r x) (opt ν r x) 0 w,sqAt r (grid r x) (opt ν r x) i 0 w)

lemma same_add (x : ℕ → ℝ) (t : ℝ) (r : ℕ) :
    Same r (grid r x) (grid r fun j => x j+t) := by
  intro j hj _
  simp [sd,dq,qs,grid,show j ≠ 0 by omega]

lemma sd_zero (r : ℕ) (x : ℕ → ℝ) : sd (grid r x) 0 = √2 * √(x 0) := by
  simp [sd,dq,qs,grid]

theorem shift : Shift := by
  intro ν hν r _ x hx t ht i hi
  let y := fun j => x j+t
  have hy : y ∈ Mono1 r := ⟨add_nonneg hx.1 ht.le,fun k hk => add_le_add_left (hx.2 k hk) _⟩
  let q := grid r x
  obtain ⟨C⟩ := curve_exists (mono_grid hx) hi 0 (Nat.zero_le r)
  have he (z : ℕ → ℝ) (hz : z ∈ Mono1 r) (hs : Same r q (grid r z)) (w : Tree r) :
      moments ν r i z w =
        let a := sd (grid r z) 0 * w 0 0 + center (opt ν r z)
        (C.m a,C.v a) := by
    simp only [moments,C.mean _ (mono_grid hz) hs,C.value (Nat.zero_le i) _ (mono_grid hz) hs,state_root]
  have hσ : sd q 0 < sd (grid r y) 0 := by
    unfold q
    rw [sd_zero,sd_zero]
    exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt hx.1 (lt_add_of_pos_right _ ht)) (by positivity)
  have := branch_prob r
  have hu := mono_grid hx
  have hv := mono_grid hy
  rw [root_level ν hx hi,root_level ν hy hi]
  exact C.shape.crossing (P := branches r) (fun w => w 0 0) (u := moments ν r i x) (v := moments ν r i y)
    (show 0 ≤ sd q 0 by unfold sd; positivity) hσ
    (he x hx (fun _ _ _ => rfl)) (he y hy (same_add x t r))
    ((mean_ob hu (opt ν r x) (Nat.zero_le r)).integrable _)
    ((mean_ob hv (opt ν r y) (Nat.zero_le r)).integrable _)
    ((sq_ob hu (opt ν r x) hi (Nat.zero_le r)).integrable _)
    ((sq_ob hv (opt ν r y) hi (Nat.zero_le r)).integrable _)
    ((root_mean hν hx).trans (root_mean hν hy).symm)

end GaussianComparison.Cascade.Ising
namespace GaussianComparison.Cascade

theorem bmConvFact_of_offDiagonal (ho : Ising.OffDiagonal) : BMConvFact :=
  bmConvFact_of_shift_offDiagonal Ising.shift ho

end GaussianComparison.Cascade
