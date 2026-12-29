import GaussianComparison.Attention.ShortcutEdgeError
import GaussianComparison.Attention.ShortcutBlockTrace

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory
noncomputable section

def edgeFunction (t : Bool) (z : Fields) :=
  edgeMoment t (teacherField z+teacherField z.swap) (teacherField z-teacherField z.swap)

theorem edge_lambda_range (z : Fields) :
    let s := teacherField z + teacherField z.swap
    let d := teacherField z - teacherField z.swap
    0 ≤ edgeLambda s d ∧ edgeLambda s d ≤ 0.45 ∧ |s| ≤ 0.76 ∧ |d| ≤ 0.7 := by
  intro s d
  have hb := blockSum_pos z
  unfold blockSum at hb
  have hp : 0 ≤ s := by unfold s; linarith
  have ht (w : Fields) : -0.32 ≤ teacherField w ∧ teacherField w ≤ 0.38 := by
    unfold teacherField deviationAt
    constructor <;> linarith [sigmoid_nonneg (teacherLogit w),sigmoid_le_one (teacherLogit w)]
  have hs : |s| ≤ 0.76 := by rw [abs_of_nonneg hp]; unfold s; linarith [ht z,ht z.swap]
  have hd : |d| ≤ 0.7 := by unfold d; rw [abs_le]; constructor <;> linarith [ht z,ht z.swap]
  have he : √(s^2+d^2) ≤ 1.04 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith [sq_le_sq.mpr (hs.trans (le_abs_self _)),sq_le_sq.mpr (hd.trans (le_abs_self _))]⟩
  unfold edgeLambda
  exact ⟨by positivity,by linarith [le_abs_self s],hs,hd⟩

theorem edge_function_range (t : Bool) (z : Fields) :
    0 ≤ edgeFunction t z ∧ edgeFunction t z ≤ 1.04 := by
  obtain ⟨hl,hu,hs,hd⟩ := edge_lambda_range z
  cases t
  · unfold edgeFunction edgeMoment
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨by positivity,by linarith [sq_le_sq.mpr (hs.trans (le_abs_self _)),sq_le_sq.mpr (hd.trans (le_abs_self _))]⟩
  · have hp := sub_pos.mpr (hu.trans_lt (by norm_num : (0.45:ℝ) < 0.505))
    unfold edgeFunction edgeMoment spectralCost
    simp only [↓reduceIte]
    rw [div_le_iff₀ (mul_pos (by norm_num) hp)]
    exact ⟨by positivity,by linarith⟩

theorem edge_weight_upper {i : ℕ} (hi : i ≤ 1920) {x : ℝ}
    (hx : (i:ℝ)/768-1/1536 ≤ |x|) :
    exp (-2*x^2)*gridScale ≤ (edgeWeight i:ℝ) := by
  let k := 2*i-1
  let m := k*k/8
  have hk : (k:ℝ) ≤ 1536*|x| := by
    by_cases ha : 2*i = 0
    · simp [k,ha,abs_nonneg]
    · unfold k
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
  have hm : (m:ℝ)*8 ≤ (k:ℝ)*k := by exact_mod_cast Nat.div_mul_le_self (k*k) 8
  have hu : (m:ℝ) ≤ 2000000 := by
    have hw : (k:ℝ) ≤ 3840 := by exact_mod_cast (show k ≤ 3840 by unfold k; omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hz := pow_le_pow_left₀ (by positivity) hk 2
  rw [mul_pow,sq_abs] at hz
  have ht : exp (-2*x^2) ≤ exp (-(m:ℝ)/384^2) := exp_le_exp.mpr (by linarith)
  have he := (abs_le.mp (grid_exp_error m)).1
  have hp := grid_pos
  have hs : shellExp m = gridExp m := rfl
  change _ ≤ ((shellExp m + 1000000000000:ℕ):ℝ)
  rw [Nat.cast_add,hs,Nat.cast_ofNat]
  have ha := mul_le_mul_of_nonneg_right he hp.le
  unfold decodeGrid gridUnit at ha
  simp only [sub_mul,neg_mul,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one] at ha
  linarith [mul_le_mul_of_nonneg_right ht hp.le]


def edgeIntegrand (t : Bool) (z : Fields) := density2 (1/4) z * edgeFunction t z

def edgeScale (t : Bool) : ℝ := 0.63662/((gridScale:ℝ)^2 * edgeDenom t)

theorem edge_scale_pos (t : Bool) : 0 < edgeScale t := by
  have := edgeDenom_pos t
  have := grid_pos
  unfold edgeScale
  positivity

theorem edge_density_bound {z : Fields} {i j : ℕ} (hi : i ≤ 1920) (hj : j ≤ 1920)
    (hx : (i:ℝ)/768-1/1536 ≤ |z.1|) (hy : (j:ℝ)/768-1/1536 ≤ |z.2|)
    {t : Bool} {a : ℕ} (ha : edgeFunction t z * edgeDenom t ≤ (a:ℝ)) :
    edgeIntegrand t z ≤ edgeScale t * (edgeWeight i * (edgeWeight j * a) : ℕ) := by
  have hp := grid_pos
  have hd := edgeDenom_pos t
  have hπ : 2/π ≤ 0.63662 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d20])
  have h₁ := edge_weight_upper hi hx
  have h₂ := edge_weight_upper hj hy
  have hn := (edge_function_range t z).1
  have he := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hu := mul_le_mul he ha (by positivity) (by positivity)
  have hw := mul_le_mul hπ hu (by positivity) (by positivity)
  have ht : density2 (1/4) z = 2/π*(exp (-2*z.1^2)*exp (-2*z.2^2)) := by
    norm_num [density2,← exp_add]
    congr 1
    · field_simp; norm_num
    · congr 1
      ring
  rw [edgeIntegrand,ht,edgeScale,div_mul_eq_mul_div (0.63662:ℝ),le_div_iff₀ (by positivity)]
  push_cast
  linarith only [hw]

end
end GaussianComparison.Attention.Shortcut
