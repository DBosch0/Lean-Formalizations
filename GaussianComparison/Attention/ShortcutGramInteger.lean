import GaussianComparison.Attention.ShortcutPackedRows
import GaussianComparison.Attention.ShortcutPassageCheck
namespace GaussianComparison.Attention.Shortcut
open Finset

def packedOuter (s : PassageSeed) (j : ℕ) :=
  digitSum (fun i => Nat.mul (tokenInt s i j) (gramRows s i)) 1024

def packedSum (s : PassageSeed) :=
  digitSum (fun i => Nat.mul 1 (gramRows s i)) 1024

def gramAbs (s : PassageSeed) (j k : ℕ) :=
  let p := Nat.add (packDigit gramBase (packedOuter s j) k) (1024*passageBias^2)
  let q := Nat.mul passageBias (Nat.add (packDigit gramBase (packedSum s) j)
    (packDigit gramBase (packedSum s) k))
  Nat.add (Nat.sub p q) (Nat.sub q p)

def gramTest (s : PassageSeed) (j : ℕ) :=
  Nat.ble (digitSum (gramAbs s j) 128) (1280*passageUnit^2)

noncomputable section
variable {s : PassageSeed} {i j k : ℕ}

theorem token_ok (s : PassageSeed) (hi : i < 1024) : tokenOK s i = true := by
  have ht := (passage_bounds s).row ⟨i/2,by omega⟩
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with h|h
  · exact h.symm ▸ (show tokenOK s (2*(i/2)) = true from ht.1)
  · exact h.symm ▸ (show tokenOK s (2*(i/2)+1) = true from ht.2.1)

theorem token_range (s : PassageSeed) (i : ℕ) (hi : i < 1024) (j : ℕ) (hj : j < 128) :
    tokenInt s i j ≤ 12*passageUnit :=
  (word_shift_bound ((digit_run _ _).mp (token_ok s hi) j hj)).le

theorem CacheBatch.read (h : CacheBatch s 0 1024) (i : ℕ) (hi : i < 1024) :
    gramRows s i = packNat gramBase (tokenInt s i) 128 := by simpa using h.eq i hi

theorem CacheBatch.outer (h : CacheBatch s 0 1024) (hj : j < 128) (hk : k < 128) :
    packDigit gramBase (packedOuter s j) k =
      ∑ i ∈ range 1024, tokenInt s i j * tokenInt s i k :=
  pack_table_entry (c := fun i => tokenInt s i j) (fun i hi => token_range s i hi j hj)
    (token_range s) (by decide) h.read k hk

theorem CacheBatch.total (h : CacheBatch s 0 1024) (hk : k < 128) :
    packDigit gramBase (packedSum s) k = ∑ i ∈ range 1024, tokenInt s i k := by
  have ht := pack_table_entry (c := fun _ => 1) (P := 1) (fun _ _ => le_rfl)
    (token_range s) (B := gramBase) (by decide) h.read k hk
  unfold packedSum
  simpa only [one_mul] using ht

def unbias (s : PassageSeed) (i j : ℕ) : ℝ := (tokenInt s i j:ℝ)-passageBias

theorem CacheBatch.entry (h : CacheBatch s 0 1024) (hj : j < 128) (hk : k < 128) :
    (gramAbs s j k:ℝ) = |∑ i ∈ range 1024, unbias s i j*unbias s i k| := by
  have hg (a b : ℕ) : (↑(Nat.add (Nat.sub a b) (Nat.sub b a)):ℝ) = |(a:ℝ)-b| := by
    rw [Nat.add_eq,Nat.sub_eq,Nat.sub_eq]
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,abs_of_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  unfold gramAbs
  dsimp only
  rw [hg,h.outer hj hk,h.total hj,h.total hk]
  simp only [Nat.add_eq,Nat.mul_eq]
  push_cast
  apply congrArg abs
  simp only [unbias,sub_mul,mul_sub,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def passageVector (s : PassageSeed) (i : ℕ) : PassageSpace :=
  WithLp.toLp 2 fun j => unbias s i j.val / passageUnit

theorem passage_vector_eq (s : PassageSeed) (i : Fin 512) (j : Fin 2) :
    passageVector s (2*i.val+j.val) = passageToken s i j := by
  ext k
  change ((tokenInt s (2*i.val+j.val) k.val:ℝ) - passageBias)/passageUnit = _
  rw [token_int_eq (i := i) (j := j) (token_ok _ (by omega)) k,add_sub_cancel_left,
    mul_div_cancel_right₀ _ (by norm_num [passageUnit] : (passageUnit:ℝ) ≠ 0)]

def gramRow (s : PassageSeed) (j : ℕ) := ∑ k : Fin 128,
  |∑ i ∈ range 1024, unbias s i j * passageVector s i k / passageUnit|

theorem CacheBatch.gram (h : CacheBatch s 0 1024) (hj : j < 128) (ht : gramTest s j = true) :
    gramRow s j ≤ 1280 := by
  have hb : digitSum (gramAbs s j) 128 ≤ 1280*passageUnit^2 := Nat.ble_eq.mp ht
  have hp : (0:ℝ) < passageUnit := by norm_num [passageUnit]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  have he : gramRow s j * (passageUnit:ℝ)^2 = (digitSum (gramAbs s j) 128:ℝ) := by
    rw [gramRow,Finset.sum_mul,digit_sum,← Fin.sum_univ_eq_sum_range,Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [h.entry hj k.isLt,← abs_of_pos (pow_pos hp 2),← abs_mul,Finset.sum_mul]
    apply congrArg abs
    apply sum_congr rfl
    intro i _
    change unbias s i j * (unbias s i k.val / (passageUnit:ℝ)) / passageUnit * _ = _
    field_simp
  rw [he]
  exact_mod_cast hb
end
end GaussianComparison.Attention.Shortcut
