/- Split the loop equation into the pole and the remaining eigenvalues. -/
import GaussianComparison.Limit.EdgeLoop
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

def bulk (t : ℝ) (X : MatX) :=
  (p:ℝ)⁻¹ * ∑ k ∈ univ.filter (· ≠ idx X), weight t X k

def squareBulk (t : ℝ) (X : MatX) :=
  ((p:ℝ)⁻¹)^2 * ∑ k ∈ univ.filter (· ≠ idx X), weight t X k ^ 2

def drift (a h t l x y : ℝ) :=
  1 + (l-t)*(x+x^2+y) - (a^2+2*a)*x + h*x +
    h/t * (2*(l-t)*x + (l-t) - (a^2+2*a) - h)

def aspect (n p : ℕ) := √((n:ℝ)/p)-1
def scaled (t : ℝ) (X : MatX) := ((p:ℝ)⁻¹)^2 * loop t X

variable {t : ℝ}

theorem bulk_bounds (ht : 0 < t) (X : MatX) :
    0 ≤ bulk t X ∧ bulk t X ≤ t⁻¹ ∧ 0 ≤ squareBulk t X ∧ squareBulk t X ≤ t⁻¹^2 := by
  let S := univ.filter (· ≠ idx X)
  have hc : (S.card:ℝ) ≤ p := by exact_mod_cast (card_filter_le _ _).trans_eq (Fintype.card_fin p)
  have hw (i) : 0 < weight t X i := inv_pos.mpr (shift_pos ht X i)
  have hu (i) : weight t X i ≤ t⁻¹ := inv_anti₀ ht (by unfold pole; linarith [low_le X i])
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have h1 := sum_le_card_nsmul S (weight t X) _ (fun i _ => hu i)
  have h2 := sum_le_card_nsmul S (fun i => weight t X i ^ 2) _
    (fun i _ => pow_le_pow_left₀ (hw i).le (hu i) 2)
  rw [nsmul_eq_mul] at h1 h2
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => (hw i).le),?_,
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _),?_⟩
  · rw [bulk,inv_mul_le_iff₀ hp]
    exact h1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · rw [squareBulk,inv_pow,inv_mul_le_iff₀ (by positivity)]
    exact h2.trans (mul_le_mul_of_nonneg_right (hc.trans (by nlinarith)) (by positivity))

theorem pole_split (ht : 0 < t) (X : MatX) :
    tr t X = t⁻¹ + p*bulk t X ∧ tr2 t X = t⁻¹^2 + (p:ℝ)^2*squareBulk t X := by
  have he (f : Fin p → ℝ) : ∑ i, f i = f (idx X) + ∑ i ∈ univ.filter (· ≠ idx X), f i := by
    rw [← sum_filter_add_sum_filter_not univ (· = idx X) f]
    simp [sum_filter]
  have hw : weight t X (idx X) = t⁻¹ := by simp [weight,pole,low]
  have h2 (i) : (R t X * R t X) *ᵥ ev X i = (weight t X i)^2 • ev X i := by
    rw [← mulVec_mulVec,R_ev ht,mulVec_smul,R_ev ht,smul_smul,pow_two]
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  constructor
  · rw [tr,trace_of_ev (R_ev ht X),he,hw,bulk,mul_inv_cancel_left₀ hp.ne']
  · rw [tr2,trace_of_ev h2,he,hw,squareBulk,inv_pow (p:ℝ),mul_inv_cancel_left₀ (by positivity : (p:ℝ)^2 ≠ 0)]

theorem scaled_eq (ht : 0 < t) (X : MatX) :
    scaled t X = drift (aspect n p) (p:ℝ)⁻¹ t (low X) (bulk t X) (squareBulk t X) := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have ha : aspect n p ^ 2 + 2 * aspect n p = (n:ℝ)/p-1 := by
    unfold aspect; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n / (p:ℝ) by positivity)]
  obtain ⟨h1,h2⟩ := pole_split ht X
  rw [scaled,loop,h1,h2,pole,drift,ha]
  field_simp
  ring

theorem scaled_mean (ht : 0 < t) : Integrable (scaled t) (Xlaw n p) ∧
    (∫ X, scaled t X ∂Xlaw n p) = 0 := by
  obtain ⟨hi,he⟩ := loop_equation (n:=n) (p:=p) ht
  refine ⟨hi.const_mul _,?_⟩
  unfold scaled
  rw [integral_const_mul,he,mul_zero]
end GaussianComparison.Limit.Edge
