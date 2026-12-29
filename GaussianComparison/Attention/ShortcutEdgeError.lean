import GaussianComparison.Attention.ShortcutEdgeNewton

namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def edgeTolerance (i d : ℕ) : ℝ := (3*d+6*i+44)/10^7

theorem edge_slack_eq (i d : ℕ) :
    (edgeSlack i d : ℝ) = edgeTolerance i d*(100*gridScale) := by
  change (((3*d+6*i+44)*10^27:ℕ):ℝ) = _
  unfold edgeTolerance gridScale
  push_cast
  ring

theorem edge_sigmoid (x y : ℝ) : |sigmoid x-sigmoid y| ≤ (1/4)*|x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hasDerivAt_sigmoid a).hasDerivWithinAt)
    (fun a _ => show ‖sigmoid a*(1-sigmoid a)‖ ≤ (1:ℝ)/4 by
      rw [Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (sigmoid_nonneg _) (sub_nonneg.mpr (sigmoid_le_one _)))]
      nlinarith [sq_nonneg (sigmoid a-1/2)])
    (Set.mem_univ y) (Set.mem_univ x)
  simpa using h

theorem edge_probability {m : ℕ} (hm : m ≤ 2*1920^2) :
    |decodeGrid (shellProb (m/4)) - sigmoid ((m:ℝ)/768^2)| ≤ 0.000002 := by
  have ha := grid_prob_error (m := m/4) (by omega)
  have hb := grid_division m (show 0 < 4 by decide)
  have hc := abs_le.mp (edge_sigmoid (((m/4:ℕ):ℝ)/384^2) ((m:ℝ)/768^2))
  norm_num only [Nat.cast_ofNat] at hb
  rw [abs_of_nonpos (by linarith [hb.1] : ((m/4:ℕ):ℝ)/384^2-(m:ℝ)/768^2 ≤ 0)] at hc
  change |decodeGrid (gridProb (m/4)) - _| ≤ _
  rw [abs_le] at ha ⊢
  constructor <;> linarith [hb.2]

theorem cell_logit {x y a b : ℝ} {i d : ℕ}
    (hx : |x-a| ≤ 1/1536) (hy : |y-b| ≤ 1/1536)
    (ha : |a| ≤ i/768) (hb : |a-b| ≤ d/768) :
    |deviationAt (x*(x-y))-deviationAt (a*(a-b))| + 0.7*0.000002 ≤ edgeTolerance i d/2 := by
  have he : x*(x-y)-a*(a-b) = (x-a)*(a-b)+x*((x-a)-(y-b)) := by ring
  have ht : |x| ≤ (i:ℝ)/768+1/1536 := by
    linarith [abs_sub_abs_le_abs_sub x a]
  have hu : |(x-a)-(y-b)| ≤ 2/1536 := by linarith [abs_sub (x-a) (y-b)]
  have hw := edge_sigmoid (x*(x-y)) (a*(a-b))
  rw [he] at hw
  have hv := abs_add_le ((x-a)*(a-b)) (x*((x-a)-(y-b)))
  rw [abs_mul,abs_mul] at hv
  have hs := mul_le_mul hx hb (abs_nonneg _) (by norm_num)
  have hj := mul_le_mul ht hu (abs_nonneg _) (by positivity)
  rw [abs_le] at hw
  rw [← le_sub_iff_add_le,abs_le]
  unfold deviationAt edgeTolerance
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) d]


theorem edge_field_upper {i d P Q : ℕ} {x y a b : ℝ}
    (hx : |x-a| ≤ 1/1536) (hy : |y-b| ≤ 1/1536)
    (ha : |a| ≤ i/768) (hb : |b| ≤ |a|) (hc : |a-b| ≤ d/768)
    (hp : |decodeGrid P - sigmoid (a*(a-b))| ≤ 0.000002)
    (hq : |decodeGrid Q - sigmoid (b*(b-a))| ≤ 0.000002) :
    let t := deviationAt (x*(x-y))
    let u := deviationAt (y*(y-x))
    |t+u| *(100*gridScale) ≤ ((70*(P+Q)-64*gridScale+edgeSlack i d:ℕ):ℝ) ∧
    |t-u| *(100*gridScale) ≤ ((70*(P-Q)+edgeSlack i d:ℕ):ℝ) := by
  have hd := cell_logit hx hy ha hc
  have he := cell_logit hy hx (hb.trans ha) (show |b-a| ≤ d/768 by rw [abs_sub_comm]; exact hc)
  have hs := sigmoid_le (show -(b*(b-a)) ≤ a*(a-b) by nlinarith [sq_nonneg (a-b)])
  rw [sigmoid_neg] at hs
  have ht := sigmoid_le (show b*(b-a) ≤ a*(a-b) by nlinarith [sq_le_sq.mpr hb])
  have hk (m n : ℕ) : (m:ℝ)-n ≤ ((m-n:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show m ≤ m-n+n by omega)
  have hu := hk (70*(P+Q)) (64*gridScale)
  have hv := hk P Q
  push_cast at hu
  have h₁ := abs_le.mp hp
  have h₂ := abs_le.mp hq
  rw [← le_sub_iff_add_le,abs_le] at hd he
  have h₃ : |deviationAt (x*(x-y))+deviationAt (y*(y-x))| ≤
      0.7*(decodeGrid P+decodeGrid Q)-0.64+edgeTolerance i d := by
    rw [abs_le]
    unfold deviationAt at *
    constructor <;> linarith
  have h₄ : |deviationAt (x*(x-y))-deviationAt (y*(y-x))| ≤
      0.7*(decodeGrid P-decodeGrid Q)+edgeTolerance i d := by
    rw [abs_le]
    unfold deviationAt at *
    constructor <;> linarith
  have heq (n : ℕ) : decodeGrid n*gridScale = n := by
    rw [decodeGrid,gridUnit,mul_assoc,inv_mul_cancel₀ grid_pos.ne',mul_one]
  have hg := grid_pos
  constructor
  · rw [Nat.cast_add,edge_slack_eq]
    linarith only [hu,mul_le_mul_of_nonneg_right h₃ hg.le,heq P,heq Q]
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,edge_slack_eq]
    linarith only [hv,mul_le_mul_of_nonneg_right h₄ hg.le,heq P,heq Q]

end
end GaussianComparison.Attention.Shortcut
