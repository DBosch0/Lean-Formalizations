import GaussianComparison.Attention.ShortcutEdgeDensity

namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def edgeJ (i r : ℕ) := (i-r)+(r-i)

def edgeProbY (i r : ℕ) :=
  let w := shellProb (edgeJ i r*(2*i-r)/4)
  if r ≤ i then w else gridScale-w

def edgeNode (t : Bool) (i r : ℕ) :=
  let d := 2*i-r
  let p := shellProb (i*d/4)
  let q := edgeProbY i r
  let s := 70*(p+q)-64*gridScale+edgeSlack i d
  let u := 70*(p-q)+edgeSlack i d
  edgeWeight i * (edgeWeight (edgeJ i r) * edgeValue t s u)

theorem edge_node_eq (t : Bool) (i r : ℕ) :
    edgeWeight i * edgeCell t i r = (if edgeJ i r = i then 1 else 2)*edgeNode t i r := by
  have ht (m : ℕ) : (bif Nat.ble r i then m else gridScale - m) =
      (if r ≤ i then m else gridScale - m) := by simp [cond_eq_ite]
  have he : (bif Nat.beq i (edgeJ i r) then 1 else 2 : ℕ) =
      (if edgeJ i r = i then 1 else 2) := by
    simp only [Bool.cond_eq_ite,Nat.beq_eq]
    split_ifs <;> first | rfl | omega
  unfold edgeCell edgeNode edgeProbY
  dsimp only
  unfold edgeJ at *
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,show ∀ a b : ℕ, Nat.div a b = a / b from fun _ _ => rfl] at *
  rw [ht,he]
  ring

variable {i r : ℕ}

theorem edge_y_accuracy (hi : i ≤ 1920) (hr : r ≤ 2*i) :
    let b := ((r:ℝ)-i)/768
    |decodeGrid (edgeProbY i r) - sigmoid (b*(b-i/768))| ≤ 0.000002 := by
  have hj : edgeJ i r ≤ i := by unfold edgeJ; omega
  have ht := edge_probability (m := edgeJ i r*(2*i-r)) (by
    nlinarith [show 2*i-r ≤ 3840 by omega])
  rw [Nat.cast_mul,Nat.cast_sub hr] at ht
  push_cast at ht
  intro b
  unfold edgeProbY
  dsimp only
  split
  next h =>
    rw [show edgeJ i r = i-r by unfold edgeJ; omega,Nat.cast_sub h] at ht
    rw [show edgeJ i r = i-r by unfold edgeJ; omega,show b*(b-i/768) = ((i:ℝ)-r)*(2*i-r)/768^2 by unfold b; ring]
    exact ht
  next h =>
    have hw : shellProb (edgeJ i r*(2*i-r)/4) ≤ gridScale := by
      change gridProb _ ≤ _
      apply grid_prob_range
    rw [show decodeGrid (gridScale - shellProb (edgeJ i r*(2*i-r)/4)) =
        1 - decodeGrid (shellProb (edgeJ i r*(2*i-r)/4)) by
          rw [← grid_one,decodeGrid,decodeGrid,decodeGrid,Nat.cast_sub hw,sub_mul]]
    rw [show edgeJ i r = r-i by unfold edgeJ; omega,Nat.cast_sub (by omega : i ≤ r)] at ht
    rw [show b*(b-i/768) = -(((r:ℝ)-i)*(2*i-r)/768^2) by unfold b; ring,
      sigmoid_neg,sub_sub_sub_cancel_left,abs_sub_comm]
    rw [show edgeJ i r = r-i by unfold edgeJ; omega]
    exact ht


theorem edge_node_bound (t : Bool) (hi : i ≤ 1920) (hr : r ≤ 2*i) {z : Fields}
    (hx : |z.1-i/768| ≤ 1/1536) (hy : |z.2-((r:ℝ)-i)/768| ≤ 1/1536) :
    edgeIntegrand t z ≤ edgeScale t * edgeNode t i r := by
  let a : ℝ := i/768
  let b : ℝ := ((r:ℝ)-i)/768
  have hj : edgeJ i r ≤ i := by unfold edgeJ; omega
  have hd : a-b = ((2*i-r:ℕ):ℝ)/768 := by
    rw [Nat.cast_sub hr]
    push_cast
    unfold a b
    ring
  have he : |b| = (edgeJ i r:ℝ)/768 := by
    unfold b edgeJ
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 768),Nat.cast_add]
    rcases le_total i r with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,abs_of_nonneg
        (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,abs_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
  have ha : |a| = i/768 := abs_of_nonneg (by unfold a; positivity)
  have hb : |b| ≤ |a| := by rw [he,ha]; gcongr
  have h₁ := edge_probability (m := i*(2*i-r)) (by nlinarith [show 2*i-r ≤ 3840 by omega])
  have ht : a*(a-b) = ((i*(2*i-r):ℕ):ℝ)/768^2 := by
    rw [hd,Nat.cast_mul]
    unfold a
    ring
  rw [← ht] at h₁
  have hu : |a-b| ≤ ((2*i-r:ℕ):ℝ)/768 := by rw [hd,abs_of_nonneg (by positivity)]
  have h₂ := edge_y_accuracy hi hr
  obtain ⟨hs,hc⟩ := edge_field_upper hx hy ha.le hb hu h₁ h₂
  have hl := (edge_lambda_range z).2.1.trans (by norm_num : (0.45:ℝ) ≤ 0.49)
  apply edge_density_bound hi (hj.trans hi) _ _ (edge_moment_upper t hs hc hl)
  · have hw := abs_sub_abs_le_abs_sub a z.1
    rw [ha,abs_sub_comm] at hw
    unfold a at hw
    linarith
  · have hw := abs_sub_abs_le_abs_sub b z.2
    rw [he,abs_sub_comm] at hw
    unfold b at hw
    linarith

end
end GaussianComparison.Attention.Shortcut
