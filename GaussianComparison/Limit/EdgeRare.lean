/- The bottom lower tail is summably small on the grid p ≥ k^48. -/
import GaussianComparison.Limit.EdgeGordon
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

variable {a B r k P h : ℝ}

def penalty (B : ℝ) := 4*(2048*B^2)^8

theorem exp_penalty (hb : 1 ≤ B) (hk : 1 ≤ k) (hp : k^48 ≤ P) :
    P*(4*exp (-P*((1/k^10)^2/(4*B))^2/16)) ≤ penalty B * (1/k^10) := by
  have hk0 : 0 < k := by linarith
  have hb0 : 0 < B := by linarith
  have hp0 : 0 < P := (by positivity : 0 < k^48).trans_le hp
  let x := P/(2048*B^2*k^40)
  have hx : 0 < x := by unfold x; positivity
  have he : x^8 ≤ exp (8*x) := by
    have hu := pow_le_pow_left₀ hx.le (show x ≤ exp x by linarith [Real.add_one_le_exp x]) 8
    rw [← Real.exp_natCast_mul] at hu
    norm_num at hu
    exact hu
  rw [show -P*((1/k^10)^2/(4*B))^2/16 = -(8*x) by unfold x; field_simp; ring,Real.exp_neg]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) he) (by norm_num)) hp0.le) ?_
  have hh : k^330 ≤ P^7 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp 7)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hk (by decide)
  unfold x penalty
  field_simp
  simpa only [← pow_add] using hh

theorem Window.low_imp (w : Window a B h r) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l < a^2-r^2) :
    √l < a - (r^2/(4*B))*(a+2) := by
  have ha := w.pos
  have hb : 0 < B := by linarith [w.big]
  have hr := w.rp
  let δ := r^2/(4*B)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*(4*B) = r^2 := div_mul_cancel₀ _ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (show a+2 ≤ B by nlinarith [w.upper]) hd.le
  have h2 := mul_le_mul_of_nonneg_left (show a*(a+2) ≤ B by linarith [w.upper]) hd.le
  have hr' : r ≤ a := by nlinarith [w.sep]
  change √l < a - δ*(a+2)
  rw [Real.sqrt_lt' (by nlinarith [w.small])]
  nlinarith [sq_nonneg (δ*(a+2))]

def bad (n p : ℕ) [NeZero p] (r : ℝ) :=
  {X : Matrix (Fin n) (Fin p) ℝ | low X < (aspect n p)^2-r^2}

theorem bad_meas (r : ℝ) : MeasurableSet (bad n p r) :=
  measurableSet_lt continuous_low.measurable measurable_const

theorem bad_bound (w : Window (aspect n p) B (p:ℝ)⁻¹ (1/k^10))
    (hn : p ≤ n) (hk : 1 ≤ k) (hp : k^48 ≤ (p:ℝ)) :
    p*(Xlaw n p).real (bad n p (1/k^10)) ≤ penalty B*(1/k^10) := by
  have hb : 0 < B := by linarith [w.big]
  have hr := w.rp
  have hd : (1/k^10)^2/(4*B) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith [w.big,w.small])
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (exp_penalty w.big hk hp)
  refine (measureReal_mono ?_).trans (low_gordon hn (by positivity) hd)
  exact fun X h => w.low_imp (low_nn X) h
end GaussianComparison.Limit.Edge
