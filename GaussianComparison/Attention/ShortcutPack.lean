import GaussianComparison.Attention.ShortcutPassageWord
namespace GaussianComparison.Attention.Shortcut
open Finset

/- Natural-number encoding of nonnegative integer vectors. The carrying
condition is required only at extraction. -/
def packNat (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.mul B (packNat B (fun i => f (i+1)) n)) (f 0)

def packDigit (B n i : ℕ) := (n/B^i)%B
variable {B n : ℕ} {f : ℕ → ℕ}

theorem pack_digit (hB : 0 < B) (hf : ∀ i < n, f i < B) (i : ℕ) (hi : i < n) :
    packDigit B (packNat B f n) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have hh := hf 0 (by omega)
    rw [packNat,Nat.add_eq,Nat.mul_eq,add_comm (B*_)]
    cases i with
    | zero => simp [packDigit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
    | succ i =>
      rw [packDigit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt hh,zero_add]
      exact ih (f := fun j => f (j+1)) (fun j h => hf _ (by omega)) i (by omega)

theorem pack_linear (B n m : ℕ) (c : ℕ → ℕ) (V : ℕ → ℕ → ℕ) :
    digitSum (fun j => Nat.mul (c j) (packNat B (V j) n)) m =
      packNat B (fun i => ∑ j ∈ range m, c j*V j i) n := by
  induction n generalizing V with
  | zero => simp [packNat,digit_sum,Nat.mul_eq]
  | succ n ih =>
    rw [packNat,← ih (fun j i => V j (i+1)),digit_sum,digit_sum]
    simp only [packNat,Nat.mul_eq,Nat.add_eq,mul_add,sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem pack_matrix_entry {n m P Q : ℕ} {c : ℕ → ℕ} {V : ℕ → ℕ → ℕ}
    (hc : ∀ j < m, c j ≤ P) (hv : ∀ j < m, ∀ i < n, V j i ≤ Q) (hb : m*(P*Q) < B)
    (i : ℕ) (hi : i < n) :
    packDigit B (digitSum (fun j => Nat.mul (c j) (packNat B (V j) n)) m) i =
      ∑ j ∈ range m, c j*V j i := by
  rw [pack_linear]
  refine pack_digit (by omega) ?_ i hi
  intro k hk
  have hs : (∑ j ∈ range m, c j*V j k) ≤ ∑ _j ∈ range m, P*Q :=
    sum_le_sum fun j hj => Nat.mul_le_mul (hc j (mem_range.mp hj)) (hv j (mem_range.mp hj) k hk)
  exact lt_of_le_of_lt hs (by simpa using hb)


theorem pack_eq (B n : ℕ) (f : ℕ → ℕ) :
    packNat B f n = digitSum (fun i => Nat.mul (f i) (Nat.pow B i)) n := by
  simp only [digit_sum,Nat.mul_eq,Nat.pow_eq]
  induction n generalizing f with
  | zero => simp [packNat]
  | succ n ih =>
    rw [packNat,Nat.add_eq,Nat.mul_eq,ih,sum_range_succ',Finset.mul_sum,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem pack_table_entry {n m P Q : ℕ} {c rows : ℕ → ℕ} {V : ℕ → ℕ → ℕ}
    (hc : ∀ j < m, c j ≤ P) (hv : ∀ j < m, ∀ i < n, V j i ≤ Q) (hb : m*(P*Q) < B)
    (hr : ∀ j < m, rows j = packNat B (V j) n) (i : ℕ) (hi : i < n) :
    packDigit B (digitSum (fun j => Nat.mul (c j) (rows j)) m) i =
      ∑ j ∈ range m, c j*V j i := by
  rw [← pack_matrix_entry hc hv hb i hi,digit_sum,digit_sum]
  congr 1
  exact sum_congr rfl fun j hj => by rw [hr j (mem_range.mp hj)]

end GaussianComparison.Attention.Shortcut
