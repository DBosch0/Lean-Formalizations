import Mathlib

/-! Dependent calibration rows with opposite validation rankings. -/
namespace GaussianComparison.Quant.Dependent
open Finset
open scoped BigOperators
noncomputable section
variable {n p : ℕ}

abbrev Sample (n p : ℕ) := (Fin n ⊕ Fin p) → Bool

def sign (ω : Sample n p) (a : Fin n ⊕ Fin p) : ℝ := if ω a then 1 else -1

def row (ω : Sample n p) (i : Fin n) (j : Fin p) :=
  sign ω (.inl i) * sign ω (.inr j)

private theorem unit (ω : Sample n p) (a : Fin n ⊕ Fin p) : sign ω a ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

private theorem cancel (a : Fin n ⊕ Fin p) (f : Sample n p → ℝ)
    (hf : ∀ ω, f (Function.update ω a (!ω a)) = -f ω) : (𝔼 ω, f ω) = 0 := by
  let flip := fun ω : Sample n p => Function.update ω a (!ω a)
  have inv : Function.Involutive flip := by
    intro ω
    simp [flip]
  have h : (𝔼 ω, -f ω) = 𝔼 ω, f ω :=
    expect_equiv inv.toPerm (by simp) (fun ω _ => (hf ω).symm)
  rw [expect_neg_distrib] at h
  linarith

theorem centred (i : Fin n) (j : Fin p) : (𝔼 ω, row ω i j) = 0 := by
  apply cancel (.inl i)
  intro ω
  cases h : ω (.inl i) <;> simp [row, sign, h] <;> split_ifs <;> ring

theorem moments (i k : Fin n) (j t : Fin p) :
    (𝔼 ω, row ω i j * row ω k t) = if i = k ∧ j = t then 1 else 0 := by
  by_cases hik : i = k
  · subst k
    by_cases hjt : j = t
    · subst t
      simp [← sq, row, mul_pow, unit]
    rw [ite_eq_right (by simp [hjt])]
    apply cancel (.inr j)
    intro ω
    cases h : ω (.inr j) <;> simp [row, sign, Ne.symm hjt, h] <;> split_ifs <;> ring
  rw [ite_eq_right (by simp [hik])]
  apply cancel (.inl i)
  intro ω
  cases h : ω (.inl i) <;> simp [row, sign, Ne.symm hik, h] <;> split_ifs <;> ring

def residual (ω : Sample n p) (i : Fin n) (j : Fin p) (b : Fin p → ℝ) :=
  row ω i j - ∑ t ∈ Ioi j, row ω i t * b t

private theorem fresh (i : Fin n) (j : Fin p) (b : Fin p → ℝ) :
    (𝔼 ω, residual ω i j b ^ 2) = 1 + ∑ t ∈ Ioi j, b t ^ 2 := by
  have cross (k : Fin p) : (𝔼 ω, row ω i k * residual ω i j b) =
      (if k = j then 1 else 0) - (if j < k then b k else 0) := by
    simp only [residual, mul_sub, mul_sum, ← mul_assoc, expect_sub_distrib,
      expect_sum_comm, ← expect_mul, moments]
    simp [ite_mul]
  simp only [sq]
  conv_lhs =>
    arg 2
    ext ω
    lhs
    unfold residual
  simp only [sub_mul, sum_mul, mul_right_comm (row _ _ _) (b _), expect_sub_distrib,
    expect_sum_comm, ← expect_mul, cross]
  rw [ite_true, ite_eq_right (lt_irrefl j), sub_zero, ← sub_neg_eq_add, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have h := mem_Ioi.mp ht
  rw [ite_eq_right h.ne', ite_eq_left h]
  ring

/-- Closed form for the suffix coefficients, used only at indices above j. -/
def fit (ω : Sample n p) (j : Fin p) (m : ℕ) (a : ℝ) (t : Fin p) :=
  m / (a + m * ((Ioi j).card : ℝ)) * (sign ω (.inr j) * sign ω (.inr t))

private theorem res_fit (ω : Sample n p) (i : Fin n) (j : Fin p) (m : ℕ)
    {a : ℝ} (ha : 0 < a) :
    residual ω i j (fit ω j m a) = row ω i j * (a / (a + m * ((Ioi j).card : ℝ))) := by
  have h (t : Fin p) : row ω i t * fit ω j m a t =
      row ω i j * (m / (a + m * ((Ioi j).card : ℝ))) := by
    unfold row fit
    linear_combination sign ω (.inl i) * sign ω (.inr j) *
      (m / (a + m * ((Ioi j).card : ℝ))) * unit ω (.inr t)
  simp only [residual, h, sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- Normal equations for every training subset, including each deletion. -/
theorem normal (ω : Sample n p) (S : Finset (Fin n)) (j t : Fin p) {a : ℝ} (ha : 0 < a) :
    ∑ i ∈ S, row ω i t * residual ω i j (fit ω j S.card a) =
      a * fit ω j S.card a t := by
  have h (i : Fin n) : row ω i t * row ω i j = sign ω (.inr j) * sign ω (.inr t) := by
    unfold row
    linear_combination sign ω (.inr j) * sign ω (.inr t) * unit ω (.inl i)
  simp only [res_fit ω _ _ _ ha, ← mul_assoc, h, sum_const, nsmul_eq_mul, fit]
  ring

private theorem deleted (ω : Sample n p) (i : Fin n) (j : Fin p) {a : ℝ} (ha : 0 < a) :
    residual ω i j (fit ω j (univ.erase i).card a) ^ 2 =
      (a / (a + ((n-1 : ℕ) : ℝ) * ((Ioi j).card : ℝ))) ^ 2 := by
  rw [res_fit ω i j _ ha, mul_pow]
  simp [row, mul_pow, unit]

private theorem test (ω : Sample n p) (i : Fin n) (j : Fin p) {l : ℝ} (hl : 0 < l) :
    (𝔼 ν, residual ν i j (fit ω j n (n*l)) ^ 2) =
      1 + ((Ioi j).card : ℝ) / (l + ((Ioi j).card : ℝ)) ^ 2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  rw [fresh]
  simp only [fit, mul_pow, unit, mul_one, sum_const, nsmul_eq_mul]
  rw [← mul_add]
  field_simp

private theorem compare_suffix (hp : 2 ≤ p) (f g : Fin p → ℝ)
    (h : ∀ j, 0 < (Ioi j).card → f j < g j)
    (h0 : ∀ j, (Ioi j).card = 0 → f j = g j) : ∑ j, f j < ∑ j, g j := by
  apply sum_lt_sum
  · intro j _
    rcases Nat.eq_zero_or_pos (Ioi j).card with he | he
    · exact (h0 j he).le
    · exact (h j he).le
  · exact ⟨⟨0, by omega⟩, mem_univ _, h _ (card_pos.mpr ⟨⟨1, by omega⟩,
      mem_Ioi.mpr (by show (0 : ℕ) < 1; decide)⟩)⟩

/-- For each deleted row the sum of squared residuals increases strictly.
Hence the same comparison holds after averaging over the deletion index. -/
theorem loo_increases (hn : 2 ≤ n) (hp : 2 ≤ p) (ω : Sample n p) (i : Fin n) :
    StrictMonoOn (fun l : ℝ => ∑ j, residual ω i j
      (fit ω j (univ.erase i).card (n*l)) ^ 2) (Set.Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  have h : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hm : 0 < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  simp only [deleted ω i _ (mul_pos h ha), deleted ω i _ (mul_pos h hb)]
  apply compare_suffix hp
  · intro j hj
    have hk : 0 < ((Ioi j).card : ℝ) := by exact_mod_cast hj
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr hab) (mul_pos h (mul_pos hm hk))]
  · intro j hj
    simp [hj, h.ne', ha.ne', hb.ne']

/-- The independent test risk of the full fit decreases strictly. -/
theorem risk_decreases (hp : 2 ≤ p) (ω : Sample n p) (i : Fin n) :
    StrictAntiOn (fun l : ℝ => 𝔼 ν, ∑ j, residual ν i j (fit ω j n (n*l)) ^ 2)
      (Set.Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  simp only [expect_sum_comm, test ω i _ ha, test ω i _ hb]
  apply compare_suffix hp
  · intro j hj
    have hk : 0 < ((Ioi j).card : ℝ) := by exact_mod_cast hj
    exact add_lt_add_right (div_lt_div_of_pos_left hk (by positivity)
      (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide))) _
  · intro j hj
    simp [hj]

theorem diagonal (ω : Sample n p) (i : Fin n) (j : Fin p) : row ω i j ^ 2 = 1 := by
  simp [row, mul_pow, unit]

theorem loo_mean_increases (hn : 2 ≤ n) (hp : 2 ≤ p) (ω : Sample n p) :
    StrictMonoOn (fun l : ℝ => (∑ i, ∑ j, residual ω i j
      (fit ω j (univ.erase i).card (n*l)) ^ 2) / n) (Set.Ioi 0) := by
  intro a ha b hb hab
  have h : 0 < n := by omega
  apply div_lt_div_of_pos_right _ (by exact_mod_cast h)
  apply sum_lt_sum_of_nonempty ⟨⟨0,h⟩, mem_univ _⟩
  exact fun i _ => loo_increases hn hp ω i ha hb hab

end
end GaussianComparison.Quant.Dependent
