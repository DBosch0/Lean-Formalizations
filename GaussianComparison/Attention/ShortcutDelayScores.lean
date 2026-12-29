import GaussianComparison.Attention.ShortcutDelaySlope
import GaussianComparison.Attention.ShortcutDelayVector
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {B k t s x y : ℝ}

def sumScore (g : Bool) (k t s y x : ℝ) :=
  k*(scoreTerm t (if g then 2*y else y) (if g then 1 else 0) (y^2) y x +
    scoreTerm s (if g then 2*y else -y) (if g then -1 else 0) (y^2) (-y) x)

def sumScoreD (g : Bool) (k t s y x : ℝ) :=
  k*(scoreTermD t (if g then 2*y else y) (if g then 1 else 0) (y^2) y x +
    scoreTermD s (if g then 2*y else -y) (if g then -1 else 0) (y^2) (-y) x)

theorem score_smooth (g : Bool) (hb : 1 ≤ B) (hk : |k| ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (hy : |y| ≤ B) :
    ScoreSmooth (sumScore g k t s y) (sumScoreD g k t s y) B (40*B^3) := by
  have ha : |2*y| ≤ 2*B := by rw [abs_mul]; norm_num; linarith
  have h₁ := term_smooth (c := y^2) ht hb
    (show |if g then 2*y else y| ≤ 2*B by split <;> linarith)
    (show |if g then (1:ℝ) else 0| ≤ 1 by split <;> norm_num) hy
  have h₂ := term_smooth (c := y^2) hs hb
    (show |if g then 2*y else -y| ≤ 2*B by split; exact ha; rw [abs_neg]; linarith)
    (show |if g then (-1:ℝ) else 0| ≤ 1 by split <;> norm_num)
    (show |-y| ≤ B by rwa [abs_neg])
  constructor
  · intro x
    exact ((h₁.deriv x).add (h₂.deriv x)).const_mul k
  · intro x hx
    unfold sumScoreD
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hk).trans
    apply (abs_add_le _ _).trans
    linarith only [h₁.bound x hx,h₂.bound x hx]
  · intro x z hx hz
    unfold sumScoreD
    rw [← mul_sub,abs_mul,add_sub_add_comm]
    apply (mul_le_of_le_one_left (abs_nonneg _) hk).trans
    apply (abs_add_le _ _).trans
    linarith only [h₁.lip x z hx hz,h₂.lip x z hx hz]

theorem score_at_origin (k t s : ℝ) :
    sumScoreD true k t s 0 0 = k*(s-t)/4 := by
  simp [sumScoreD,scoreTermD,logisticFactor,sigmoid_zero]
  ring

theorem score_pure (k t s y x : ℝ) :
    sumScoreD false k t s y x = k*y^2*
      (logisticSlope t (y^2+y*x)+logisticSlope s (y^2-y*x)) := by
  simp [sumScoreD,scoreTermD,sub_eq_add_neg]
  ring

theorem score_label_size (hb : 1 ≤ B) :
    40*B^3/2 ≤ exp (20*B^2) ∧ 4/exp (-(B^2)) ≤ exp (20*B^2) ∧
      (pieceCount B (40*B^3) (exp (-(B^2))):ℝ) ≤ exp (20*B^2) := by
  have hp : 0 < B := by linarith
  have h₁ : B ≤ exp (B^2) := by nlinarith [add_one_le_exp (B^2)]
  have h₂ : 161 ≤ exp (15*B^2) := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp (1:ℝ)]) 8
    rw [← exp_natCast_mul] at he
    exact le_trans (le_trans (by norm_num) he) (exp_le_exp.mpr (by norm_num; nlinarith))
  have hh : 161*B^4*exp (B^2) ≤ exp (20*B^2) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h₂ (pow_le_pow_left₀ hp.le h₁ 4) (by positivity) (by positivity)) (exp_pos _).le)
    rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
    norm_num; linarith
  have he : 1 ≤ exp (B^2) := one_le_exp_iff.mpr (sq_nonneg _)
  have hi := one_le_pow₀ hb (n := 4)
  have hm := mul_le_mul hi he zero_le_one (by positivity)
  have hj := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B^4)
  refine ⟨by linarith [pow_le_pow_right₀ hb (by norm_num : (3:ℕ) ≤ 4)],?_,?_⟩
  · rw [exp_neg,div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hi (exp_pos (B^2)).le]
  · unfold pieceCount
    rw [Nat.cast_add,Nat.cast_one,exp_neg,div_inv_eq_mul]
    linarith only [hh,hm,Nat.floor_le (by positivity : 0 ≤ 4*B*(40*B^3)*exp (B^2))]


open MeasureTheory ProbabilityTheory Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {A N τ : ℝ} {S : Set E}

def localScores (g : Bool) (k t s y : ι → ℝ) :=
  vectorScore (fun i => sumScore g (k i) (t i) (s i) (y i))

theorem logistic_slab (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (g : Bool) (k t s y : ι → ℝ) (a : E → EuclideanSpace ℝ ι)
    (hb : 1 ≤ B) (ht : 0 < τ)
    (hd : ∀ i, |k i| ≤ 1 ∧ t i ∈ Icc (0:ℝ) 1 ∧ s i ∈ Icc (0:ℝ) 1 ∧ |y i| ≤ B)
    (ha : ∀ x z, ‖a x-a z‖ = τ/2*‖x-z‖)
    (hr : ∀ x ∈ S, ∀ i, |a x i| ≤ B ∧
      exp (-(B^2)) ≤ |sumScoreD g (k i) (t i) (s i) (y i) (a x i)|)
    (hn : 1 ≤ N) (hE : (finrank ℝ E:ℝ) ≤ N) (hm : (Fintype.card ι:ℝ) ≤ N)
    (hA : 800*B^2 ≤ A) (hk : 800*B^2*N ≤ A*((finrank ℝ E:ℝ)-1))
    (hv : 4*(finrank ℝ V:ℝ) ≤ (finrank ℝ E:ℝ)-1)
    (hs : ∀ x ∈ S, ∀ z ∈ S, ∃ v : V,
      ‖localScores g k t s y (a x)-localScores g k t s y (a z)-v.val‖ ≤ τ*(exp (-2*A)*√N)) :
    (stdGaussian E).real S ≤ exp (-7*N) := by
  obtain ⟨h₁,h₂,h₃⟩ := score_label_size hb
  have hp : 0 < B := by linarith
  exact vector_slab V _ _ a (by positivity : 0 ≤ 40*B^3) (exp_pos _) ht
    (fun i => score_smooth g hb (hd i).1 (hd i).2.1 (hd i).2.2.1 (hd i).2.2.2)
    ha hr hn hE hm (by nlinarith : 1 ≤ 20*B^2) (by linarith : 40*(20*B^2) ≤ A)
    (by linarith) hv h₁ h₂ h₃ hs

end
end GaussianComparison.Attention.Shortcut
