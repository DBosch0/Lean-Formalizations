import GaussianComparison.Attention.ShortcutBasin

/-! Paper VII. Finite comparison by the accumulated additive errors of multipliers. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def lossSum (e : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, e i

variable {e x y : ℕ → ℝ} {n : ℕ} {A C U V b : ℝ}

theorem loss_succ (e : ℕ → ℝ) (n : ℕ) :
    lossSum e (n+1) = lossSum e n + e n := Finset.sum_range_succ _ _

theorem loss_nonneg (he : ∀ i, 0 ≤ e i) (n : ℕ) : 0 ≤ lossSum e n :=
  Finset.sum_nonneg fun i _ => he i

theorem loss_mono (he : ∀ i, 0 ≤ e i) : Monotone (lossSum e) :=
  monotone_nat_of_le_succ fun n => by rw [loss_succ]; exact le_add_of_nonneg_right (he n)

theorem loss_lower (hA : 1 ≤ A) (he : ∀ i, 0 ≤ e i) (hl : lossSum e n ≤ 1/2)
    (hu : 0 ≤ U) (hx : U ≤ x 0)
    (hs : ∀ i < n, 0 ≤ x i → (A-e i)*x i ≤ x (i+1)) :
    (1-lossSum e n)*(A^n*U) ≤ x n := by
  have hp : 0 ≤ A := by linarith
  induction n with
  | zero => simpa [lossSum] using hx
  | succ n ih =>
    have ht := loss_nonneg he n
    rw [loss_succ] at hl ⊢
    have hi := ih (by linarith [he n]) (fun i hi => hs i (hi.trans n.lt_succ_self))
    have hn : 0 ≤ x n := (mul_nonneg (by linarith [he n]) (by positivity)).trans hi
    refine le_trans ?_ (hs n n.lt_succ_self hn)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by linarith))
    rw [pow_succ',mul_assoc A,← mul_assoc _ A,← mul_assoc (A-e n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [he n]

theorem loss_upper (hA : 1 ≤ A) (he : ∀ i, 0 ≤ e i) (hl : lossSum e n ≤ 1/2)
    (hu : 0 ≤ U) (hx : x 0 ≤ U)
    (hs : ∀ i < n, x (i+1) ≤ (A+e i)*x i) :
    x n ≤ (1+2*lossSum e n)*(A^n*U) := by
  have hp : 0 ≤ A := by linarith
  induction n with
  | zero => simpa [lossSum] using hx
  | succ n ih =>
    rw [loss_succ] at hl ⊢
    have hi := ih (by linarith [he n]) (fun i hi => hs i (hi.trans n.lt_succ_self))
    refine (hs n n.lt_succ_self).trans ((mul_le_mul_of_nonneg_left hi
      (add_nonneg hp (he n))).trans ?_)
    rw [pow_succ',mul_assoc A,← mul_assoc _ A,← mul_assoc (A+e n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [he n]

theorem loss_forced (hC : 1 ≤ C) (hgap : C+0.08 ≤ A) (he : ∀ i, 0 ≤ e i)
    (hl : lossSum e n ≤ 1/2) (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : 0 ≤ b)
    (hx : x 0 ≤ V)
    (hs : ∀ i < n, x (i+1) ≤ 0.32*b*(A^i*U)+(C+e i)*x i) :
    x n ≤ (1+2*lossSum e n)*(C^n*V+4*b*(A^n*U)) := by
  have hp : 0 ≤ A := by linarith
  have hc : 0 ≤ C := by linarith
  induction n with
  | zero =>
    simp only [lossSum,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero,pow_zero,one_mul]
    exact hx.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    rw [loss_succ] at hl ⊢
    have ht := loss_nonneg he n
    have hi := ih (by linarith [he n]) (fun i hi => hs i (hi.trans n.lt_succ_self))
    refine (hs n n.lt_succ_self).trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hi (add_nonneg hc (he n)))).trans ?_)
    have h₁ : (C+e n)*(1+2*lossSum e n) ≤ (1+2*(lossSum e n+e n))*C := by
      nlinarith [he n]
    have h₂ : 0.32 + 4*((C+e n)*(1+2*lossSum e n)) ≤ 4*((1+2*(lossSum e n+e n))*A) := by
      nlinarith [he n]
    rw [pow_succ',pow_succ' A]
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C^n*V),
      mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ b*(A^n*U))]

end
end GaussianComparison.Attention.Shortcut
