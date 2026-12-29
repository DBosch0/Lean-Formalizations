/- Markov bound on one grid scale. A correction on the exceptional
event makes the scalar test nonnegative everywhere. -/
import GaussianComparison.Limit.EdgeRare
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

variable {B r k : ℝ}

theorem bulk_mono (X : MatX) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    bulk t X ≤ bulk s X := by
  unfold bulk
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    inv_anti₀ (shift_pos hs X i) ?_) (by positivity)
  unfold pole; linarith

theorem Window.mono (w : Window (aspect n p) B (p:ℝ)⁻¹ r) (X : MatX) :
    bulk (r^2) X ≤ bulk ((p:ℝ)⁻¹^2) X :=
  bulk_mono X (sq_pos_of_pos w.hp) (pow_le_pow_left₀ w.hp.le
    (w.hle.trans (by nlinarith [w.small,w.rp])) 2)

def fee (B r : ℝ) (X : MatX) :=
  test r X + 40*B*r + (bad n p r).indicator (fun _ => (16*B+1)*p) X

theorem fee_bad (w : Window (aspect n p) B (p:ℝ)⁻¹ r) (X : MatX) (hx : X ∈ bad n p r) :
    1 ≤ fee B r X := by
  rw [fee,indicator_of_mem hx]
  have hb : 0 < B := by linarith [w.big]
  linarith [test_floor w X,mul_pos hb w.rp,show (1:ℝ) ≤ p by exact_mod_cast NeZero.pos p]

theorem fee_good (w : Window (aspect n p) B (p:ℝ)⁻¹ r) (X : MatX) (hx : X ∉ bad n p r) :
    bulk ((p:ℝ)⁻¹^2) X - bulk (r^2) X ≤ B*fee B r X := by
  rw [fee,indicator_of_notMem hx,add_zero]
  have he := test_good w X (le_of_not_gt hx) (w.mono X)
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ B by linarith [w.big])
  linarith [mul_le_mul_of_nonneg_right w.lower (sub_nonneg.mpr (w.mono X))]

theorem fee_nn (w : Window (aspect n p) B (p:ℝ)⁻¹ r) (X : MatX) : 0 ≤ fee B r X := by
  by_cases hx : X ∈ bad n p r
  · exact zero_le_one.trans (fee_bad w X hx)
  exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (w.mono X)).trans (fee_good w X hx))
    (by linarith [w.big] : 0 < B)

def loss (B : ℝ) := 40*B+(16*B+1)*penalty B

def alert (n p : ℕ) [NeZero p] (B k : ℝ) :=
  {X : Matrix (Fin n) (Fin p) ℝ | 1/k^8 ≤ fee B (1/k^10) X}

theorem alert_bound (w : Window (aspect n p) B (p:ℝ)⁻¹ (1/k^10))
    (hn : p ≤ n) (hk : 1 ≤ k) (hp : k^48 ≤ (p:ℝ)) :
    (Xlaw n p).real (alert n p B k) ≤ loss B / k^2 := by
  have hk0 : 0 < k := by linarith
  let r := 1/k^10
  have hi := (test_mean (n:=n) (p:=p) w.rp).1
  have hc : Integrable (fun _ : MatX => 40*B*r) (Xlaw n p) := integrable_const _
  have hx := (integrable_const (μ:=Xlaw n p) ((16*B+1)*p)).indicator (bad_meas r)
  have hf : Integrable (fee B r) (Xlaw n p) := (hi.add hc).add hx
  have he : ∫ X, fee B r X ∂Xlaw n p ≤ loss B*r := by
    unfold fee
    rw [integral_add (show Integrable (fun X => test r X + 40*B*r) (Xlaw n p) from hi.add hc) hx,integral_add hi hc,(test_mean w.rp).2,
      integral_indicator_const _ (bad_meas r),integral_const,probReal_univ,one_smul,smul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (bad_bound w hn hk hp)
      (show 0 ≤ 16*B+1 by linarith [w.big])
    unfold loss r
    linarith
  have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fee_nn w)) hf (1/k^8)).trans he
  change 1/k^8 * (Xlaw n p).real (alert n p B k) ≤ loss B*r at h
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans (le_of_eq (by unfold r; field_simp))
end GaussianComparison.Limit.Edge
