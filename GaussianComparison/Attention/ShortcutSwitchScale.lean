import GaussianComparison.Attention.ShortcutPathEvent

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {Z : ℕ → ℝ} {l L m d : ℝ} {K t : ℕ}

def restoredScale (Z : ℕ → ℝ) (L m : ℝ) (K t : ℕ) :=
  if K < t then m*Z K*L^(t-K) else 0

def exitScale (Z : ℕ → ℝ) (l L m : ℝ) (K t : ℕ) :=
  l^t+restoredScale Z L m K t

theorem TraceLaw.pow_upper (hz : TraceLaw Z l d) (hl : 0 ≤ l) (k : ℕ) : Z k ≤ l^k := by
  induction k with
  | zero => simp [hz.start]
  | succ k ih => rw [pow_succ']; exact (hz.hi k).trans (mul_le_mul_of_nonneg_left ih hl)

theorem restored_nonneg (hz : TraceLaw Z l d) (hL : 0 < L) (hm : 0 < m) (K t : ℕ) :
    0 ≤ restoredScale Z L m K t := by
  have ht := hz.pos K
  unfold restoredScale
  split <;> positivity

theorem restored_next (ht : K < t) :
    restoredScale Z L m K (t+1) = L*restoredScale Z L m K t := by
  simp only [restoredScale,ht,Nat.lt_succ_of_lt ht,↓reduceIte,
    show t+1-K=t-K+1 by omega,pow_succ]
  ring

theorem exitScale_step (hz : TraceLaw Z l d) (hl : 1 < l) (hL : l < L) (hu : L ≤ 1.165)
    (hm : 0 < m) (K t : ℕ) :
    l*exitScale Z l L m K t ≤ exitScale Z l L m K (t+1) ∧
    exitScale Z l L m K (t+1) ≤ (2+2*m)*exitScale Z l L m K t := by
  have hp := zero_lt_one.trans hl
  have hb := restored_nonneg hz (hp.trans hL) hm K t
  have ht := pow_pos hp t
  unfold exitScale
  rw [pow_succ']
  rcases lt_trichotomy K t with h|rfl|h
  · rw [restored_next h]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hL.le hb]
    · linarith only [mul_le_mul_of_nonneg_right hu hb,
        mul_le_mul_of_nonneg_right (hL.le.trans hu) ht.le,mul_nonneg hm.le hb,
        mul_pos hm ht,hb,ht]
  · simp only [restoredScale,lt_self_iff_false,↓reduceIte,Nat.lt_succ_self,
      Nat.add_sub_cancel_left,pow_one,add_zero]
    have hk := hz.pos K
    constructor
    · exact le_add_of_nonneg_right (by have := hp.trans hL; positivity)
    · linarith only [mul_le_mul_of_nonneg_right (hL.le.trans hu) ht.le,
        mul_le_mul_of_nonneg_left hu (mul_pos hm hk).le,
        mul_le_mul_of_nonneg_left (hz.pow_upper hp.le K) hm.le,ht,mul_pos hm ht]
  · have he : ¬ K < t+1 := by omega
    simp only [restoredScale,he,not_lt_of_ge h.le,↓reduceIte,add_zero]
    exact ⟨le_rfl,mul_le_mul_of_nonneg_right (by linarith) ht.le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def switchGate (u : E) (K t : ℕ) := if t < K then 0 else u

def switchLinear (M N : E →L[ℝ] E) (h : E) (K t : ℕ) :=
  N^[t-K] (M^[min K t] h)

theorem switchLinear_next {n : ℕ} (X : Fin n → Example E) (r : ℝ) (u h : E) (K t : ℕ) :
    let A := linearStep X r
    switchLinear (A 0) (A u) h K (t+1) =
      A (switchGate u K t) (switchLinear (A 0) (A u) h K t) := by
  intro A
  by_cases ht : t < K
  · simp only [switchLinear,switchGate,ht,↓reduceIte,min_eq_right ht.le,
      min_eq_right (show t+1 ≤ K by omega),Nat.sub_eq_zero_of_le ht.le,
      Nat.sub_eq_zero_of_le (show t+1 ≤ K by omega),Function.iterate_zero_apply,
      Function.iterate_succ_apply']
  · simp only [switchLinear,switchGate,ht,↓reduceIte,min_eq_left (le_of_not_gt ht),
      min_eq_left (show K ≤ t+1 by omega),show t+1-K=t-K+1 by omega,Function.iterate_succ_apply']

theorem switchLinear_off (M N : E →L[ℝ] E) (h : E) (ht : t ≤ K) :
    switchLinear M N h K t = M^[t] h := by
  simp [switchLinear,min_eq_right ht,Nat.sub_eq_zero_of_le ht]

theorem switchLinear_on (M N : E →L[ℝ] E) (h : E) (ht : K ≤ t) :
    switchLinear M N h K t = M^[t] h + correction M N h K (t-K) := by
  simp [switchLinear,correction,min_eq_left ht,Nat.add_sub_of_le ht]

end
end GaussianComparison.Attention.Shortcut
