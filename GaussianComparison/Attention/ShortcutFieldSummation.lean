import GaussianComparison.Attention.ShortcutDeleteRate

namespace GaussianComparison.Attention.Shortcut
open Real Finset
noncomputable section

variable {n : ℕ}

def SubsetTail (f : Fin n → ℝ) (B : ℝ) :=
  ∀ s : Finset (Fin n), s.Nonempty →
    ∑ i ∈ s, f i ≤ s.card*B*(deleteLog ((s.card:ℝ)/n))^3

def momentFactor (B : ℝ) (p : ℕ) := 2*B^p*√(3*(6*p).factorial)

theorem min_moment {B : ℝ} (hb : 0 ≤ B) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : SubsetTail f B) {s : Finset (Fin n)} (hs : s.Nonempty) (p : ℕ) :
    ∃ i ∈ s, f i ^ p * (2 * √(s.card:ℝ)) ≤ momentFactor B p * √(n:ℝ) := by
  obtain ⟨i,hi,hm⟩ := s.exists_min_image f hs
  have hp : 0 < s.card := card_pos.mpr hs
  have hn : 0 < n := hp.trans_le (card_finset_fin_le s)
  have ht : (s.card:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast card_finset_fin_le s)
  have hd : 0 < (s.card:ℝ)/n := by positivity
  have hi' : f i ≤ B*(deleteLog ((s.card:ℝ)/n))^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℝ) by positivity)
    rw [← mul_assoc]
    apply le_trans _ (h s hs)
    simpa using (sum_le_sum (s := s) fun j hj => hm j hj)
  have he := delete_log_moment hd ht (6*p)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he
  have ha := pow_le_pow_left₀ (hf i) hi' (2*p)
  rw [mul_pow,← pow_mul,← mul_assoc,show 3*2 = 6 by rfl] at ha
  refine ⟨i,hi,?_⟩
  unfold momentFactor
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity),sq_sqrt (by positivity),mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm p 2]
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) s.card),
    mul_le_mul_of_nonneg_left he (pow_nonneg hb (2*p))]


theorem SubsetTail.moment_bound {B : ℝ} (hb : 0 ≤ B) {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : SubsetTail f B) (p : ℕ) (s : Finset (Fin n)) :
    ∑ i ∈ s, f i^p ≤ momentFactor B p * √(n:ℝ) * √(s.card:ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨i,hi,ht⟩ := min_moment hb hf h he p
    let t := s.erase i
    have hh := ih t (erase_ssubset hi)
    have hc : (t.card:ℝ)+1 = s.card := by exact_mod_cast card_erase_add_one hi
    have hu : √(t.card:ℝ) ≤ √(s.card:ℝ) := sqrt_le_sqrt (by linarith)
    have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr he
    have ha : f i^p ≤ momentFactor B p * √(n:ℝ) * (√(s.card:ℝ)-√(t.card:ℝ)) := by
      apply le_of_mul_le_mul_right _ (show 0 < √(s.card:ℝ)+√(t.card:ℝ) by positivity)
      rw [mul_assoc (momentFactor B p * _),mul_comm (_ - _),← sq_sub_sq,sq_sqrt hp.le,
        sq_sqrt (Nat.cast_nonneg _)]
      rw [show (s.card:ℝ)-t.card = 1 by linarith,mul_one]
      exact (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (hf i) p)).trans ht
    rw [← add_sum_erase _ _ hi]
    change _ + ∑ i ∈ t, f i ^ p ≤ _
    linarith

theorem SubsetTail.all_moments {B : ℝ} (hb : 0 ≤ B) {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : SubsetTail f B) (p : ℕ) :
    ∑ i, f i^p ≤ n * momentFactor B p := by
  have ht := h.moment_bound hb hf p univ
  rwa [card_univ,Fintype.card_fin,mul_assoc,mul_self_sqrt (Nat.cast_nonneg _),mul_comm] at ht

theorem tail_to_subset {B : ℝ} {f : Fin n → ℝ}
    (h : ∀ s : Finset (Fin n), s.Nonempty →
      √((∑ i ∈ s, f i)/(n:ℝ)) ≤ B*fieldTail ((s.card:ℝ)/n)) :
    SubsetTail f (B^2) := by
  intro s hs
  have hp := card_pos.mpr hs
  have hn : 0 < n := hp.trans_le (card_finset_fin_le s)
  have hd : 0 < (s.card:ℝ)/n := by positivity
  have ht : (s.card:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast card_finset_fin_le s)
  have hl := delete_log_ge hd ht
  have hi := pow_le_pow_left₀ (sqrt_nonneg _) (h s hs) 2
  by_cases hz : 0 ≤ (∑ i ∈ s, f i)/(n:ℝ)
  swap
  · have he := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp (lt_of_not_ge hz)
    rw [zero_mul] at he
    have ht : 0 < deleteLog ((s.card:ℝ)/n) := by linarith
    exact he.le.trans (by positivity)
  rw [sq_sqrt hz] at hi
  rw [fieldTail,deleteRadius,mul_pow,mul_pow,sq_sqrt (mul_nonneg hd.le (by linarith)),
    div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)] at hi
  linarith

end
end GaussianComparison.Attention.Shortcut
