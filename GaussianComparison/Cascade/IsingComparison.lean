import GaussianComparison.Cascade.IsingBase

/-! The two level comparisons for constrained Ising convexity.
Raising the coordinates in descending order preserves the cone even when
several consecutive heights coincide. -/
noncomputable section
namespace GaussianComparison.Cascade.Ising

/-- Raising one height decreases the level average at every other height. -/
def OffDiagonal : Prop :=
  ∀ (ν : Field), IntType ν → ∀ (r : ℕ), 0 < r → ∀ (x y : ℕ → ℝ), x ∈ Mono1 r → y ∈ Mono1 r →
    ∀ j ≤ r, x j ≤ y j → (∀ k ≤ r, k ≠ j → x k = y k) →
      ∀ i ≤ r, i ≠ j → level ν r y i ≤ level ν r x i

/-- Increasing all the heights by the same amount increases each level average. -/
def Shift : Prop :=
  ∀ (ν : Field), IntType ν → ∀ (r : ℕ), 0 < r → ∀ (x : ℕ → ℝ), x ∈ Mono1 r →
    ∀ t : ℝ, 0 < t → ∀ i ≤ r, level ν r x i ≤ level ν r (fun j => x j + t) i

variable {r : ℕ} {x y : ℕ → ℝ} {ν : Field}

lemma OffDiagonal.ordered (H : OffDiagonal) (hr : 0 < r) (hν : IntType ν)
    (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) (hxy : ∀ j ≤ r, x j ≤ y j)
    (i : ℕ) (hi : i ≤ r) (he : x i = y i) : level ν r y i ≤ level ν r x i := by
  let z := fun j k => if k < j then x k else y k
  have hz (j : ℕ) : z j ∈ Mono1 r := by
    refine ⟨?_,fun k hk => ?_⟩
    · unfold z; split
      · exact hx.1
      · exact hy.1
    unfold z
    split_ifs
    · exact hx.2 k hk
    · exact (hx.2 k hk).trans (hxy _ hk)
    · omega
    · exact hy.2 k hk
  have hh (j : ℕ) (hj : j ≤ r) : level ν r (z j) i ≤ level ν r (z (j+1)) i := by
    by_cases h : i = j
    · subst j
      refine le_of_eq (congrFun (level_eq ?_) _)
      intro k _
      unfold z
      by_cases hki : k = i
      · subst k; simp [he]
      split_ifs <;> first | rfl | omega
    refine H ν hν r hr _ _ (hz (j+1)) (hz j) j hj ?_ ?_ i hi h
    · simpa [z] using hxy j hj
    intro k _ hne
    unfold z; split_ifs <;> first | rfl | omega
  have hl (j : ℕ) (hj : j ≤ r+1) : level ν r (z 0) i ≤ level ν r (z j) i := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (hh j (by omega))
  have h0 : z 0 = y := by funext k; simp [z]
  have h1 : level ν r (z (r+1)) = level ν r x := level_eq fun k hk => by
    simp [z,Nat.lt_succ_of_le hk]
  simpa only [h0,h1] using hl (r+1) le_rfl

theorem levelComparison_of_shift_offDiagonal (hs : Shift) (ho : OffDiagonal) :
    LevelComparison := by
  intro r
  rcases Nat.eq_zero_or_pos r with h|hr
  · subst r; exact comparison_zero
  intro ν hν x y hx hy i hi hp hmax
  let t := x i - y i
  have hm : (fun j => y j + t) ∈ Mono1 r :=
    ⟨add_nonneg hy.1 hp.le,fun k hk => add_le_add_left (hy.2 k hk) _⟩
  exact (hs ν hν r hr y hy t hp i hi).trans (ho.ordered hr hν hx hm
    (fun j hj => by dsimp [t]; linarith [hmax j hj]) i hi (by dsimp [t]; ring))

end GaussianComparison.Cascade.Ising

namespace GaussianComparison.Cascade

theorem bmConvFact_of_shift_offDiagonal (hs : Ising.Shift) (ho : Ising.OffDiagonal) :
    BMConvFact := bmConvFact_of_levelComparison (Ising.levelComparison_of_shift_offDiagonal hs ho)

end GaussianComparison.Cascade
