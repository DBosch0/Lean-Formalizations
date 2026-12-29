/- A bounded test of one selected word dominates the joint error. -/
import GaussianComparison.Limit.ReplicaPair
import GaussianComparison.Limit.ReplicaMarginal
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
variable {n p m : ℕ}

def clip (x : ℝ) := min 1 (max 0 x)
def wordError (A B U : ℝ) (z : Record) :=
  clip |z 0 * z 2 / z 1 - A| + clip |z 2 - B| + clip (U * z 3 / z 1) + clip (z 3)

theorem loss_meas (A B U : ℝ) : Measurable (wordError A B U) := by unfold wordError clip; fun_prop

theorem loss_range (A B U : ℝ) (z : Record) : wordError A B U z ∈ Icc (0:ℝ) 4 := by
  have hc (x) : 0 ≤ clip x ∧ clip x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  unfold wordError
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg (hc _).1 (hc _).1) (hc _).1) (hc _).1
  · exact (add_le_add (add_le_add (add_le_add (hc _).2 (hc _).2) (hc _).2) (hc _).2).trans (by norm_num)

private theorem clip_id {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : clip x = x :=
  by rw [clip,max_eq_right h.1,min_eq_right h.2]

private theorem clip_abs {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    clip |x-y| = |x-y| :=
  clip_id ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩⟩

private theorem peak_bound (o : Fin (p+1)) (R : Mat (p+1) 1)
    (hR : sqn R = (↑(p+1:ℕ):ℝ)) (k : Fin (p+1)) (hk : k ≠ o) :
    rightSq R k ≤ other o (axis R) := by
  have hr : rad (axis R) = 1 := right_sum (Nat.succ_pos p) hR
  have h := Finset.le_sup' (fun i => if i = o then (0:ℝ) else coord i (axis R)) (mem_univ k)
  rw [ite_eq_right hk,coord,hr,div_one] at h
  exact h

set_option maxHeartbeats 600000 in
theorem pair_loss (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ)
    {A B L U : ℝ} (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1)
    (hL : 0 < L) (hd : ∀ i, dfull o l d i ∈ Icc L U)
    (R S : Mat (p+1) 1) (hR : sqn R = (↑(p+1:ℕ):ℝ)) (hS : sqn S = (↑(p+1:ℕ):ℝ)) :
    mse o A (leftSq (dfull o l d) R) (leftSq (dfull o l d) S) +
      mse o B (rightSq R) (rightSq S) ≤
    wordError A B U (shellRec o l d R) + wordError A B U (shellRec o l d S) := by
  let D := dfull o l d
  let t := fun Y => other o (axis Y)
  let u := fun Y => clip (U * t Y / Q D Y)
  have hp := Nat.succ_pos p
  have hq (Y : Mat (p+1) 1) (hY : sqn Y = (↑(p+1:ℕ):ℝ)) : 0 < Q D Y :=
    hL.trans_le (Q_bounds hd hp hY).1
  have hl (Y : Mat (p+1) 1) (hY : sqn Y = (↑(p+1:ℕ):ℝ)) (i) : 0 ≤ leftSq D Y i :=
    div_nonneg (mul_nonneg (hL.trans_le (hd i).1).le (sq_nonneg _)) (hq Y hY).le
  have hs (Y : Mat (p+1) 1) (hY : sqn Y = (↑(p+1:ℕ):ℝ)) : ∑ i, leftSq D Y i = 1 := by
    unfold leftSq
    rw [← sum_div]; exact div_self (hq Y hY).ne'
  have hu (Y : Mat (p+1) 1) (hY : sqn Y = (↑(p+1:ℕ):ℝ)) (i) : leftSq D Y i ≤ 1 :=
    (single_le_sum (fun k _ => hl Y hY k) (mem_univ i)).trans (hs Y hY).le
  have hu0 (Y) : 0 ≤ u Y := le_min zero_le_one (le_max_left ..)
  have ht (i) (hi : i ≠ o) : leftSq D R i ≤ u R :=
    le_min (hu R hR i) (le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul (hd i).2 (peak_bound o R hR i hi) (sq_nonneg _) ((hL.trans_le
        (hd i).1).trans_le (hd i).2).le) (hq R hR).le))
  have he (Y : Mat (p+1) 1) (hY : sqn Y = (↑(p+1:ℕ):ℝ)) :
      wordError A B U (shellRec o l d Y) =
      |leftSq D Y o - A| + |rightSq Y o - B| + u Y + t Y := by
    have hc : coord o (axis Y) = rightSq Y o := by
      rw [coord,show rad (axis Y) = 1 from right_sum hp hY,div_one]; rfl
    have h0 : D o = l := by simp [D,dfull,ins]
    have hr : rightSq Y o ≤ 1 := (single_le_sum (f := rightSq Y) (fun k _ => sq_nonneg _)
      (mem_univ o)).trans (right_sum hp hY).le
    change clip |l * coord o (axis Y) / ray o l d (axis Y) - A| +
      clip |coord o (axis Y) - B| + clip (U*t Y / ray o l d (axis Y)) + clip (t Y) = _
    rw [hc,shell_ray o l d hY,show l * rightSq Y o / Q (dfull o l d) Y = leftSq D Y o by
      unfold leftSq; rw [h0], clip_abs ⟨hl Y hY o,hu Y hY o⟩ hA,
      clip_abs (x := rightSq Y o) ⟨sq_nonneg _,hr⟩ hB,clip_id (x := t Y) (other_unit o (axis Y))]
  have ha := pair_mse o hA (hl R hR) (hl S hS) (hs R hR) (hs S hS) (hu0 R) ht
  have hb := pair_mse o hB (a := rightSq R) (b := rightSq S) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (right_sum hp hR) (right_sum hp hS)
    (other_unit o (axis R)).1 (peak_bound o R hR)
  rw [he R hR,he S hS]
  change mse o A (leftSq D R) (leftSq D S) + _ ≤ _
  change _ ≤ _ + t R at hb
  have hz : 0 ≤ t S := (other_unit o (axis S)).1
  linarith [hu0 S]
end GaussianComparison.Limit.Replica
