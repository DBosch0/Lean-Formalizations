import GaussianComparison.Attention.ShortcutEdgeCells

namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def edgeLambda (s d : ℝ) := (s+√(s^2+d^2))/4
def spectralCost (l : ℝ) := 101*l/(800*(0.505-l))
def edgeMoment (t : Bool) (s d : ℝ) : ℝ :=
  if t then spectralCost (edgeLambda s d) else (18*s^2+5*d^2)/32

def edgeDenom (t : Bool) : ℝ :=
  if t then gridScale else 320000*(gridScale:ℝ)^2

theorem edgeDenom_pos (t : Bool) : 0 < edgeDenom t := by
  have := grid_pos
  cases t <;> simp only [edgeDenom,Bool.false_eq_true,↓reduceIte] <;> positivity

theorem edge_newton_pos (a x : ℕ) : 0 < edgeNewton a x := Nat.succ_pos _

theorem edge_newton (a : ℕ) {x : ℕ} (hx : 0 < x) :
    √(a:ℝ) ≤ (edgeNewton a x:ℝ) := by
  have hi := (grid_division (x*x+a) (show 0 < 2*x by omega)).2
  push_cast at hi
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  have he : √(a:ℝ) ≤ ((x:ℝ)*x+a)/(2*x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg ((x:ℝ)-√(a:ℝ)),sq_sqrt (by positivity : 0 ≤ (a:ℝ))]
  change _ ≤ (((x*x+a)/(2*x)+1:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  linarith

theorem edge_top_bound {s d : ℝ} {S D : ℕ}
    (hs : |s| *(100*gridScale) ≤ (S:ℝ)) (hd : |d| *(100*gridScale) ≤ (D:ℝ))
    (hl : edgeLambda s d ≤ 0.49) :
    edgeLambda s d*(400*gridScale) ≤ (edgeTop S D:ℝ) ∧ (edgeTop S D:ℝ) ≤ 196*gridScale := by
  have hp := grid_pos
  let x := 100*(gridScale:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hi := edge_newton (S*S+D*D) (edge_newton_pos (S*S+D*D) (S+D))
  have hr : √(s^2+d^2)*x ≤ √((S*S+D*D:ℕ):ℝ) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast
    have ha := pow_le_pow_left₀ (mul_nonneg (abs_nonneg s) hx.le) hs 2
    have hb := pow_le_pow_left₀ (mul_nonneg (abs_nonneg d) hx.le) hd 2
    rw [mul_pow,sq_abs] at ha hb
    linarith
  change _ ≤ ((min (196*gridScale) (S+edgeNewton (S*S+D*D) (edgeNewton (S*S+D*D) (S+D))) : ℕ):ℝ) ∧ _
  constructor
  · rw [Nat.cast_min,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    apply le_min
    · linarith [mul_le_mul_of_nonneg_right hl hp.le]
    · have ht := (mul_le_mul_of_nonneg_right (le_abs_self s) hx.le).trans hs
      unfold edgeLambda
      unfold x at hr ht
      linarith only [ht,hr,hi]
  · exact_mod_cast (min_le_left (196*gridScale) (S+edgeNewton (S*S+D*D) (edgeNewton (S*S+D*D) (S+D))))


theorem edge_cost_upper {l : ℝ} {m : ℕ}
    (hm : l*(400*gridScale) ≤ (m:ℝ)) (hu : (m:ℝ) ≤ 196*gridScale)
    (hl : l ≤ 0.49) :
    spectralCost l*gridScale ≤
      ((101*m*gridScale / (800*(202*gridScale-m)) + 1 : ℕ):ℝ) := by
  have hp := grid_pos
  have ht : (m:ℝ) < 202*gridScale := by linarith
  have hc : m < 202*gridScale := by exact_mod_cast ht
  have hi := (grid_division (101*m*gridScale)
    (show 0 < 800*(202*gridScale-m) from Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hc))).2
  rw [Nat.cast_mul (m := 800),Nat.cast_sub hc.le] at hi
  push_cast at hi
  rw [Nat.cast_add,Nat.cast_one]
  refine le_trans (b := (101*(m:ℝ)*gridScale)/(800*(202*gridScale-m))) ?_ (by linarith only [hi])
  rw [spectralCost,div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right hm hp.le]

theorem edge_moment_upper (t : Bool) {s d : ℝ} {S D : ℕ}
    (hs : |s| *(100*gridScale) ≤ (S:ℝ)) (hd : |d| *(100*gridScale) ≤ (D:ℝ))
    (hl : edgeLambda s d ≤ 0.49) :
    edgeMoment t s d * edgeDenom t ≤ (edgeValue t S D:ℝ) := by
  cases t with
  | true =>
    obtain ⟨ha,hb⟩ := edge_top_bound hs hd hl
    exact edge_cost_upper ha hb hl
  | false =>
    have hp := grid_pos
    have ha := pow_le_pow_left₀ (by positivity) hs 2
    have hb := pow_le_pow_left₀ (by positivity) hd 2
    rw [mul_pow,sq_abs] at ha hb
    change (18*s^2+5*d^2)/32 * (320000*(gridScale:ℝ)^2) ≤ ((18*S*S+5*D*D:ℕ):ℝ)
    push_cast
    linarith only [ha,hb]

end
end GaussianComparison.Attention.Shortcut
