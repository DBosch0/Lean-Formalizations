import GaussianComparison.Attention.ShortcutLattice
namespace GaussianComparison.Attention.Shortcut
open Real

/- Fixed-point interval endpoints stored as upper bounds for x and -x.
   A truncated natural subtraction only widens an upper bound. -/
structure MeshHull where
  up : ℕ
  neg : ℕ
  deriving DecidableEq

def meshBias : ℕ := 10^48

def MeshHull.Has (a : MeshHull) (x : ℝ) :=
  x*gridScale+meshBias ≤ a.up ∧ (-x)*gridScale+meshBias ≤ a.neg

def MeshHull.flip (a : MeshHull) : MeshHull := ⟨a.neg,a.up⟩
def MeshHull.plus (a b : MeshHull) : MeshHull :=
  ⟨Nat.sub (Nat.add a.up b.up) meshBias,Nat.sub (Nat.add a.neg b.neg) meshBias⟩
def MeshHull.minus (a b : MeshHull) := a.plus b.flip

def hullMax (a b : ℕ) := bif Nat.ble a b then b else a

/-- Scaled corners with the bias added before truncation. -/
def cornerBias := Nat.mul meshBias gridScale

def cornerDirect (a b : ℕ) :=
  Nat.sub (Nat.add (Nat.add cornerBias (Nat.mul meshBias meshBias)) (Nat.mul a b))
    (Nat.mul meshBias (Nat.add a b))
def cornerOpposite (a b : ℕ) :=
  Nat.sub (Nat.add cornerBias (Nat.mul meshBias (Nat.add a b)))
    (Nat.add (Nat.mul meshBias meshBias) (Nat.mul a b))

def meshRound (a : ℕ) := Nat.div (Nat.add a (Nat.sub gridScale 1)) gridScale
def MeshHull.upperProduct (a b : MeshHull) :=
  meshRound (hullMax (hullMax (cornerDirect a.up b.up) (cornerDirect a.neg b.neg))
    (hullMax (cornerOpposite a.up b.neg) (cornerOpposite a.neg b.up)))

def MeshHull.times (a b : MeshHull) : MeshHull :=
  ⟨a.upperProduct b,a.flip.upperProduct b⟩

noncomputable section
attribute [local irreducible] gridScale meshBias
variable {a b : MeshHull} {x y : ℝ}

theorem MeshHull.Has.flip (ha : a.Has x) : a.flip.Has (-x) :=
  ⟨ha.2,by rw [neg_neg]; exact ha.1⟩

theorem upper_truncate (m n : ℕ) : (m:ℝ)-n ≤ (Nat.sub m n:ℕ) := by
  rw [Nat.sub_eq]
  rcases le_total n m with h|h
  · exact (Nat.cast_sub h).ge
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast h)

theorem MeshHull.Has.plus (ha : a.Has x) (hb : b.Has y) : (a.plus b).Has (x+y) := by
  constructor
  · apply le_trans _ (upper_truncate (a.up+b.up) meshBias)
    rw [Nat.cast_add]; linarith [ha.1,hb.1]
  · apply le_trans _ (upper_truncate (a.neg+b.neg) meshBias)
    rw [Nat.cast_add]; linarith [ha.2,hb.2]

theorem MeshHull.Has.minus (ha : a.Has x) (hb : b.Has y) : (a.minus b).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.plus hb.flip

theorem hull_maximum (m n : ℕ) : (hullMax m n:ℝ) = max (m:ℝ) n := by
  unfold hullMax
  simp only [Bool.cond_eq_ite,Nat.ble_eq]
  split
  next h => exact (max_eq_right (by exact_mod_cast h)).symm
  next h => exact (max_eq_left (by exact_mod_cast (le_of_not_ge h))).symm

theorem mesh_ceiling (m : ℕ) : (m:ℝ) ≤ (meshRound m:ℝ)*gridScale := by
  have hd : 0 < gridScale := by unfold gridScale; positivity
  have hh := Nat.mod_lt (m+(gridScale-1)) hd
  have he := Nat.mod_add_div (m+(gridScale-1)) gridScale
  have hu : m ≤ ((m+(gridScale-1))/gridScale)*gridScale := by
    rw [mul_comm]; omega
  exact_mod_cast hu

theorem direct_sound (m n : ℕ) :
    (meshBias:ℝ)*gridScale + (m-(meshBias:ℝ))*(n-(meshBias:ℝ)) ≤ (cornerDirect m n:ℝ) := by
  apply le_trans _ (upper_truncate (meshBias*gridScale+meshBias*meshBias+m*n) (meshBias*(m+n)))
  push_cast
  exact le_of_eq (by ring)

theorem opposite_sound (m n : ℕ) :
    (meshBias:ℝ)*gridScale + (m-(meshBias:ℝ))*(meshBias-(n:ℝ)) ≤ (cornerOpposite m n:ℝ) := by
  apply le_trans _ (upper_truncate (meshBias*gridScale+meshBias*(m+n)) (meshBias*meshBias+m*n))
  push_cast
  exact le_of_eq (by ring)

theorem hull_product {l r t u v : ℝ} (hl : l ≤ x) (hr : x ≤ r) (ht : t ≤ y) (hu : y ≤ u)
    (h₁ : r*u ≤ v) (h₂ : l*t ≤ v) (h₃ : r*t ≤ v) (h₄ : l*u ≤ v) : x*y ≤ v := by
  have hc (w : ℝ) (ha : r*w ≤ v) (hb : l*w ≤ v) : x*w ≤ v := by
    rcases le_total 0 w with h|h
    · exact (mul_le_mul_of_nonneg_right hr h).trans ha
    · exact (mul_le_mul_of_nonpos_right hl h).trans hb
  rcases le_total 0 x with h|h
  · exact (mul_le_mul_of_nonneg_left hu h).trans (hc _ h₁ h₄)
  · exact (mul_le_mul_of_nonpos_left ht h).trans (hc _ h₃ h₂)

theorem MeshHull.Has.product (ha : a.Has x) (hb : b.Has y) :
    x*y*gridScale+meshBias ≤ (a.upperProduct b:ℝ) := by
  apply le_of_mul_le_mul_right _ grid_pos
  unfold MeshHull.upperProduct
  apply le_trans _ (mesh_ceiling _)
  rw [show (x*y*gridScale+meshBias)*(gridScale:ℝ) =
    meshBias*gridScale + (x*gridScale)*(y*gridScale:ℝ) by ring]
  simp only [hull_maximum]
  rw [add_comm,← le_sub_iff_add_le]
  refine hull_product (l := meshBias-(a.neg:ℝ)) (r := a.up-(meshBias:ℝ))
    (t := meshBias-(b.neg:ℝ)) (u := b.up-(meshBias:ℝ))
    (by linarith [ha.2]) (by linarith [ha.1]) (by linarith [hb.2]) (by linarith [hb.1]) ?_ ?_ ?_ ?_
  · rw [le_sub_iff_add_le,add_comm]
    exact le_max_of_le_left (le_max_of_le_left (direct_sound _ _))
  · rw [le_sub_iff_add_le,add_comm]
    apply le_max_of_le_left
    apply le_max_of_le_right
    linarith only [direct_sound a.neg b.neg]
  · rw [le_sub_iff_add_le,add_comm]
    exact le_max_of_le_right (le_max_of_le_left (opposite_sound _ _))
  · rw [le_sub_iff_add_le,add_comm]
    apply le_max_of_le_right
    apply le_max_of_le_right
    linarith only [opposite_sound a.neg b.up]

theorem MeshHull.Has.times (ha : a.Has x) (hb : b.Has y) : (a.times b).Has (x*y) :=
  ⟨ha.product hb,by rw [← neg_mul]; exact ha.flip.product hb⟩
end
end GaussianComparison.Attention.Shortcut
