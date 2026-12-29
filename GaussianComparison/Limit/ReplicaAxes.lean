/- Spectral representation of both physical overlaps in a reflected code. -/
import GaussianComparison.Limit.ReplicaOrbit
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
variable {n p m : ℕ}

def axis (R : Mat p 1) (k : Fin p) := R k 0 / √(p:ℝ)
def Q (d : Fin p → ℝ) (R : Mat p 1) := ∑ k, d k * axis R k ^ 2
def rightSq (R : Mat p 1) (k : Fin p) := axis R k ^ 2
def leftSq (d : Fin p → ℝ) (R : Mat p 1) (k : Fin p) := d k * rightSq R k / Q d R
def refl (σ : Fin p → Bool) (R : Mat p 1) := Matrix.diagonal (spin σ) * R
def orient (R S : Mat p 1) (k : Fin p) := phase (axis R k * axis S k)

theorem right_sum (hp : 0 < p) {R : Mat p 1} (hR : sqn R = p) :
    ∑ k, rightSq R k = 1 := by
  simp only [sqn,frob,Fin.sum_univ_one,← pow_two] at hR
  simp only [rightSq,axis,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← sum_div,hR,div_self (by positivity : (p:ℝ) ≠ 0)]

theorem Q_bounds {d : Fin p → ℝ} {L U : ℝ} (hd : ∀ i, d i ∈ Icc L U)
    (hp : 0 < p) {R : Mat p 1} (hR : sqn R = p) : Q d R ∈ Icc L U := by
  have h (x : ℝ) : ∑ k, x * rightSq R k = x := by rw [← mul_sum,right_sum hp hR,mul_one]
  exact ⟨(h L).symm.le.trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hd i).1 (sq_nonneg _)),(sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg (axis R i))).trans (h U).le⟩

theorem refl_axis (σ : Fin p → Bool) (R : Mat p 1) (k : Fin p) :
    axis (refl σ R) k = spin σ k * axis R k := by
  simp [axis,refl,Matrix.diagonal_mul,mul_div_assoc]

theorem refl_Q (σ : Fin p → Bool) (d : Fin p → ℝ) (R : Mat p 1) :
    Q d (refl σ R) = Q d R := by
  unfold Q
  apply sum_congr rfl
  intro i _
  rw [refl_axis,mul_pow,show spin σ i ^ 2 = 1 by unfold spin; split <;> norm_num,one_mul]

theorem sqn_axes {α : ℝ} (ha : 0 < α) (hp : 0 < p) (hsize : α * (p:ℝ) = n)
    (X : Mat n p) (R : Mat p 1) :
    sqn (X * (Oev X * R)) = (n:ℝ) * Q (dW α X) R := by
  rw [sqn_mul_eq_quadF ha.ne' hp,hsize,← Matrix.mul_smul,quadF_Oev]
  simp [Q,axis,div_eq_inv_mul]

theorem frob_axes {α : ℝ} (ha : 0 < α) (hp : 0 < p) (hsize : α * (p:ℝ) = n)
    (X : Mat n p) (R S : Mat p 1) :
    frob (X * (Oev X * R)) (X * (Oev X * S)) =
      (n:ℝ) * ∑ k, dW α X k * axis R k * axis S k := by
  have he : Q (dW α X) (R+S) = Q (dW α X) R + Q (dW α X) S +
      2 * ∑ k, dW α X k * axis R k * axis S k := by
    unfold Q axis
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    simp only [Matrix.add_apply]; ring
  have h := sqn_axes ha hp hsize X (R+S)
  rw [he,Matrix.mul_add,Matrix.mul_add,sqn,frob_add_left,frob_add_right,frob_add_right,
    frob_comm (X * (Oev X * S)) (X * (Oev X * R))] at h
  have hr := sqn_axes ha hp hsize X R
  have hs := sqn_axes ha hp hsize X S
  unfold sqn at hr hs
  linarith

private theorem phase_mul (x y : ℝ) : phase (x*y) * (√(x^2) * √(y^2)) = x*y := by
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs,← abs_mul]
  unfold phase
  split
  · rw [abs_of_nonneg (by assumption),one_mul]
  · rw [abs_of_neg (by linarith)]; ring

theorem orient_sq (R S : Mat p 1) (k : Fin p) : orient R S k ^ 2 = 1 := by
  unfold orient phase; split <;> norm_num

theorem reflected_right (X : Mat n p) (R S : Mat p 1) (σ : Fin p → Bool) :
    frob (Oev X * refl σ R) (Oev X * S) / p =
    ∑ k, spin σ k * (orient R S k * amp (rightSq R) (rightSq S) k) := by
  rw [frob_mul_left,← Matrix.mul_assoc,Oev_orth,Matrix.one_mul]
  simp only [frob,Fin.sum_univ_one,sum_div]
  apply sum_congr rfl
  intro k _
  unfold amp rightSq orient
  rw [phase_mul,← mul_assoc,← refl_axis,axis,axis,div_mul_div_comm,← pow_two,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem reflected_left {α : ℝ} (ha : 0 < α) (hp : 0 < p) (hsize : α * (p:ℝ) = n)
    (X : Mat n p) (hd : ∀ i, 0 ≤ dW α X i) (R S : Mat p 1) (σ : Fin p → Bool) :
    frob (X * (Oev X * refl σ R)) (X * (Oev X * S)) /
      (√(sqn (X * (Oev X * refl σ R))) * √(sqn (X * (Oev X * S)))) =
    ∑ k, spin σ k * (orient R S k * amp (leftSq (dW α X) R) (leftSq (dW α X) S) k) := by
  have hn : (0:ℝ) < n := hsize ▸ mul_pos ha (Nat.cast_pos.mpr hp)
  rw [frob_axes ha hp hsize,sqn_axes ha hp hsize,sqn_axes ha hp hsize,refl_Q,
    Real.sqrt_mul hn.le,Real.sqrt_mul hn.le,mul_mul_mul_comm (√(n:ℝ)),← pow_two,
    Real.sq_sqrt hn.le,mul_div_mul_left _ _ hn.ne',sum_div]
  apply sum_congr rfl
  intro k _
  have hx := hd k
  unfold amp leftSq rightSq orient
  rw [refl_axis,Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),
    Real.sqrt_mul hx,Real.sqrt_mul hx,div_mul_div_comm,mul_mul_mul_comm (√(dW α X k)),
    ← pow_two,Real.sq_sqrt hx]
  have h := phase_mul (axis R k) (axis S k)
  rw [← mul_div_assoc, mul_left_comm (phase _),h]
  ring
end GaussianComparison.Limit.Replica
