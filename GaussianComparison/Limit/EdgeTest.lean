/- A scalar test of the two loop identities. Its expectation vanishes and
its negative part is controlled by one lower tail of the smallest eigenvalue. -/
import GaussianComparison.Limit.EdgeBarrier
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

variable {a B h r l x y t : ℝ}

theorem drift_floor (w : Window a B h r) (ht : 0 < t) (ht1 : t ≤ 1) (hl : 0 ≤ l)
    (hx : 0 ≤ x) (hx' : x ≤ t⁻¹) (hy : 0 ≤ y) (hy' : y ≤ t⁻¹^2) :
    -(8*B)/t ≤ drift a h t l x y := by
  have ha := w.pos
  have hb := w.big
  have hh := w.hp
  have hh' : h ≤ 1 := w.hle.trans (pow_le_one₀ w.rp.le w.small)
  have he : t*x ≤ 1 := by rw [← one_div] at hx'; rw [mul_comm]; exact (le_div_iff₀ ht).mp hx'
  have he' : t^2*y ≤ 1 := by
    rw [inv_pow,← one_div] at hy'; rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hy'
  have hf : t^2*x^2 ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) he
  have h1 : t^2*x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ht1 (show 0 ≤ t*x by positivity)]
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ a^2+2*a by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show 2*t*x+t+(a^2+2*a)+h ≤ 2*B by
    linarith [w.upper,sq_nonneg a]) hh.le
  unfold drift
  field_simp
  linarith [w.upper,mul_nonneg (show 0 ≤ t*l by positivity) (show 0 ≤ x+x^2+y by positivity),
    mul_nonneg (show 0 ≤ h*l by positivity) (show 0 ≤ 2*x+1 by positivity),
    mul_le_mul_of_nonneg_right hh' (show 0 ≤ B by linarith),show 0 ≤ t*h*x by positivity]

def test (r : ℝ) (X : MatX) :=
  (p:ℝ)⁻¹ * scaled ((p:ℝ)⁻¹^2) X + scaled (r^2) X / r

theorem test_mean (hr : 0 < r) :
    Integrable (test r) (Xlaw n p) ∧ (∫ X, test r X ∂Xlaw n p) = 0 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨hi,he⟩ := scaled_mean (n:=n) (p:=p) (show 0 < (p:ℝ)⁻¹^2 by positivity)
  obtain ⟨hi',he'⟩ := scaled_mean (n:=n) (p:=p) (sq_pos_of_pos hr)
  refine ⟨(hi.const_mul _).add (hi'.div_const _),?_⟩
  unfold test
  rw [integral_add (hi.const_mul _) (hi'.div_const _),integral_const_mul,
    integral_div,he,he',mul_zero,zero_div,add_zero]

theorem test_floor (w : Window (aspect n p) B (p:ℝ)⁻¹ r) (X : MatX) :
    -(16*B*p) ≤ test r X := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hr := w.rp
  have hb : 0 < B := by linarith [w.big]
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : -(8*B)/t ≤ scaled t X := by
    obtain ⟨hx,hx',hy,hy'⟩ := bulk_bounds ht X
    rw [scaled_eq ht]
    exact drift_floor w ht ht' (low_nn _) hx hx' hy hy'
  have h1 := mul_le_mul_of_nonneg_left (h ((p:ℝ)⁻¹^2) (by positivity)
    (pow_le_one₀ w.hp.le (w.hle.trans (pow_le_one₀ hr.le w.small)))) w.hp.le
  have h2 := div_le_div_of_nonneg_right (h (r^2) (by positivity)
    (pow_le_one₀ hr.le w.small)) hr.le
  have h3 : 1 ≤ (p:ℝ)*r^3 := by
    have hh := w.fine.trans (pow_le_pow_of_le_one hr.le w.small (by decide : 3 ≤ 4))
    rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hp).mp hh
  refine le_trans ?_ (add_le_add h1 h2)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h3 hb.le]

theorem test_good (w : Window (aspect n p) B (p:ℝ)⁻¹ r) (X : MatX)
    (hl : (aspect n p)^2-r^2 ≤ low X)
    (hu : bulk (r^2) X ≤ bulk ((p:ℝ)⁻¹^2) X) :
    (aspect n p)^2*(bulk ((p:ℝ)⁻¹^2) X - bulk (r^2) X) ≤ test r X + 40*B*r := by
  have hr := sq_pos_of_pos w.rp
  have hh := sq_pos_of_pos w.hp
  have hx := bulk_bounds hr X
  rw [test,scaled_eq hr,scaled_eq hh]
  exact w.compare hl hx.1 hx.2.2.1 hu (bulk_bounds hh X).2.2.1
end GaussianComparison.Limit.Edge
