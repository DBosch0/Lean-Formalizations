import GaussianComparison.Attention.ShortcutPassageInputs
namespace GaussianComparison.Attention.Shortcut

def passageUnit : ℕ := 2^72
def passageBias : ℕ := 8*passageUnit
def wordExp (b : ℕ) := Nat.mod (Nat.shiftRight b 52) 2048
def wordMag (b : ℕ) :=
  Nat.shiftLeft (Nat.add (2^52) (Nat.mod b (2^52))) (Nat.sub (wordExp b) 1003)
def wordOK (b : ℕ) := Nat.ble 1003 (wordExp b) && Nat.ble (wordExp b) 1024
def wordShift (b : ℕ) :=
  bif Nat.ble (2^63) b then Nat.sub passageBias (wordMag b)
  else Nat.add passageBias (wordMag b)

def digitRun (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => digitRun f n && f n

def digitSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (digitSum f n) (f n)

def tokenInt (s : PassageSeed) (i j : ℕ) := wordShift (passageWord (passageBits s i) j)
def tokenOK (s : PassageSeed) (i : ℕ) :=
  digitRun (fun j => wordOK (passageWord (passageBits s i) j)) 128

noncomputable section
variable {b : ℕ}

theorem digit_run (f : ℕ → Bool) (n : ℕ) :
    digitRun f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [digitRun]
  | succ n ih => rw [digitRun,Bool.and_eq_true,ih,Nat.forall_lt_succ_right]

theorem digit_sum (f : ℕ → ℕ) (n : ℕ) : digitSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih => rw [digitSum,ih,Finset.sum_range_succ]; rfl

theorem word_exp_range (h : wordOK b = true) : 1003 ≤ wordExp b ∧ wordExp b ≤ 1024 := by
  simpa [wordOK] using h

theorem word_mag_bound (h : wordOK b = true) : wordMag b < 4*passageUnit := by
  have he := word_exp_range h
  change ((2^52+b%2^52) <<< (wordExp b-1003)) < _
  rw [Nat.shiftLeft_eq]
  have h₁ : 2^52+b%2^52 < 2^53 := by have := Nat.mod_lt b (by decide : 0 < 2^52); omega
  have h₂ : 2^(wordExp b-1003) ≤ (2:ℕ)^21 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_lt_mul_of_lt_of_le h₁ h₂ (by positivity)).trans_le (by decide)

theorem word_shift_real (h : wordOK b = true) :
    (wordShift b:ℝ) = passageBias + normal64 b * passageUnit := by
  have hm : wordMag b ≤ passageBias := by
    have := word_mag_bound h
    unfold passageBias; omega
  have he := (word_exp_range h).1
  have hv : (wordMag b:ℝ) =
      ((2^52 + b%2^52 : ℕ):ℝ)*(2:ℝ)^(((wordExp b:ℕ):ℤ)-1075)*(passageUnit:ℝ) := by
    change (((2^52+b%2^52) <<< (wordExp b-1003) : ℕ):ℝ) = _
    rw [Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,passageUnit,
      Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,← zpow_natCast (2:ℝ) 72,
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 2
    omega
  have hw : wordExp b = b/2^52%2048 := by simp [wordExp,Nat.shiftRight_eq_div_pow]; rfl
  rw [hw] at hv
  unfold normal64 wordShift
  by_cases hb : 2^63 ≤ b
  · simp only [Nat.ble_eq.mpr hb,Bool.cond_true,ite_eq_right (not_lt.mpr hb),Nat.sub_eq,
      Nat.cast_sub hm,neg_mul,hv,sub_eq_add_neg]
  · have hfalse : Nat.ble (2^63) b = false := Bool.eq_false_iff.mpr (fun ht => hb (Nat.ble_eq.mp ht))
    rw [hfalse,Bool.cond_false,Nat.add_eq,Nat.cast_add,hv,ite_eq_left (lt_of_not_ge hb)]

theorem token_int_eq {s : PassageSeed} {i : Fin 512} {j : Fin 2}
    (h : tokenOK s (2*i.val+j.val) = true) (k : Fin 128) :
    (tokenInt s (2*i.val+j.val) k.val:ℝ) =
      passageBias + passageToken s i j k * passageUnit :=
  word_shift_real ((digit_run _ _).mp h k.val k.isLt)

theorem word_shift_bound (h : wordOK b = true) : wordShift b < 12*passageUnit := by
  have hm := word_mag_bound h
  unfold wordShift passageBias
  cases Nat.ble (2^63) b <;> simp only [Bool.cond_false,Bool.cond_true,Nat.add_eq,Nat.sub_eq] <;> omega
end
end GaussianComparison.Attention.Shortcut
