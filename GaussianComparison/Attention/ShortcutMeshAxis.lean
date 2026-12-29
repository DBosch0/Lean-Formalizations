import GaussianComparison.Attention.ShortcutMeshSum
namespace GaussianComparison.Attention.Shortcut
open Real Set

def meshMeanInput := MeshHull.units 56990249000000000000000000000000 56990237000000000000000000000000
def meshXX := MeshHull.units 16010176000000000000000000000000 16010165000000000000000000000000
def meshXY := (MeshHull.units 910184000000000000000000000000 910173000000000000000000000000).flip
def meshYY := MeshHull.units 14189819000000000000000000000000 14189807000000000000000000000000

structure AxisBox where
  shift : ℕ
  sem : Bool
  low : ℕ
  high : ℕ
  cell : MeshHull

def AxisBox.sig (c : AxisBox) (i j : ℕ) :=
  lookupSig c.low c.high (meshNum c.shift i j) (meshDen c.shift i j)
def AxisBox.label (c : AxisBox) (i j : ℕ) :=
  bif c.sem then meshTeacher i j else meshMeanInput

def MeshHull.d1 (s : MeshHull) := s.times ((MeshHull.int 1).minus s)
def MeshHull.d2 (s : MeshHull) := s.d1.times ((MeshHull.int 1).minus (s.plus s))
def MeshHull.factor (s t : MeshHull) := (s.minus t).times s.d1
def MeshHull.slope (s t : MeshHull) := (s.d1.times s.d1).plus ((s.minus t).times s.d2)

def AxisBox.gain (c : AxisBox) (i j : ℕ) :=
  let s := c.sig i j
  let t := c.label i j
  let l := meshEll c.shift i j
  (meshDensity i j).times (l.times (s.factor t))

def AxisBox.der (c : AxisBox) (i j : ℕ) :=
  let s := c.sig i j
  let t := c.label i j
  let l := meshEll c.shift i j
  (meshDensity i j).times ((l.times l).times (s.slope t))

def AxisBox.batch (c : AxisBox) (i k : ℕ) :=
  (hullBatch c.gain i k,hullBatch c.der i k)

noncomputable section
attribute [local irreducible] gridScale meshBias
variable {a b q x y : ℝ} {s t : MeshHull} {i j : ℕ} {c : AxisBox}

theorem MeshInputs.mean_hull (h : MeshInputs) : meshMeanInput.Has (meanTarget (0,0)) := by
  apply hull_units <;> norm_num [gridScale] <;> linarith [h.mean.1,h.mean.2]

theorem MeshInputs.correction (h : MeshInputs) :
    meshXX.Has targetXX ∧ meshXY.Has targetXY ∧ meshYY.Has targetYY := by
  refine ⟨?_,?_,?_⟩
  · apply hull_units <;> norm_num [gridScale] <;> linarith [h.xx.1,h.xx.2]
  · rw [show targetXY = -(-targetXY) by ring]
    apply MeshHull.Has.flip
    apply hull_units <;> norm_num [gridScale] <;> linarith [h.xy.1,h.xy.2]
  · apply hull_units <;> norm_num [gridScale] <;> linarith [h.yy.1,h.yy.2]

theorem hull_one : (MeshHull.int 1).Has 1 := by simpa using hull_int 1

theorem MeshHull.Has.d1 (hs : s.Has x) : s.d1.Has (x*(1-x)) :=
  hs.times (hull_one.minus hs)

theorem MeshHull.Has.d2 (hs : s.Has x) : s.d2.Has (x*(1-x)*(1-2*x)) := by
  rw [two_mul]
  exact hs.d1.times (hull_one.minus (hs.plus hs))

theorem MeshHull.Has.factor (hs : s.Has (sigmoid x)) (ht : t.Has y) :
    (s.factor t).Has (logisticFactor y x) :=
  (hs.minus ht).times hs.d1

theorem MeshHull.Has.slope (hs : s.Has (sigmoid x)) (ht : t.Has y) :
    (s.slope t).Has (logisticSlope y x) := by
  rw [logisticSlope,sq]
  exact (hs.d1.times hs.d1).plus ((hs.minus ht).times hs.d2)

def AxisBox.L (c : AxisBox) := shiftedAxis (c.shift/64)
def AxisBox.T (c : AxisBox) := if c.sem then trueTarget else meanTarget

structure AxisBox.Valid (c : AxisBox) (a b : ℝ) : Prop where
  shift : c.shift ≤ 64
  low : MeshBase c.low a
  high : MeshBase c.high b
  cover : ∀ q ∈ Icc a b, c.cell.Has q

theorem AxisBox.Valid.sig (h : c.Valid a b) (hq : q ∈ Icc a b)
    (hi : i ≤ 640) (hj : j ≤ 640) :
    (c.sig i j).Has (sigmoid (q*c.L (meshNode i,meshNode j))) :=
  lookup_node h.low h.high hq.1 hq.2 h.shift hi hj

theorem AxisBox.label_sound (c : AxisBox) (h : MeshInputs) (hi : i ≤ 640) (hj : j ≤ 640) :
    (c.label i j).Has (c.T (meshNode i,meshNode j)) := by
  cases he : c.sem <;> simp only [label,T,he,Bool.false_eq_true,↓reduceIte,Bool.cond_false,Bool.cond_true]
  · exact h.mean_hull
  · exact meshTeacher_sound hi hj

def AxisBox.F (c : AxisBox) (q : ℝ) (z : Fields) :=
  c.L z * logisticFactor (c.T z) (q*c.L z)
def AxisBox.DF (c : AxisBox) (q : ℝ) (z : Fields) :=
  c.L z^2 * logisticSlope (c.T z) (q*c.L z)

def AxisBatchCert (c : AxisBox) (i k : ℕ) (A : MeshHull × MeshHull) :=
  ∀ a b q, c.Valid a b → MeshInputs → q ∈ Icc a b →
    RowCert (c.F q) i k A.1 ∧ RowCert (c.DF q) i k A.2

def joinAxis (A B : MeshHull × MeshHull) := (A.1.plus B.1,A.2.plus B.2)

theorem AxisBatchCert.join {i k m : ℕ} {A B : MeshHull × MeshHull}
    (ha : AxisBatchCert c i k A) (hb : AxisBatchCert c (i+k) m B) :
    AxisBatchCert c i (k+m) (joinAxis A B) := by
  intro a b q h ht hq
  obtain ⟨h₁,h₂⟩ := ha a b q h ht hq
  obtain ⟨h₃,h₄⟩ := hb a b q h ht hq
  exact ⟨h₁.join h₃,h₂.join h₄⟩

theorem axis_batch {i k : ℕ} {A : MeshHull × MeshHull}
    (hk : i+k ≤ 641) (hh : c.batch i k = A) : AxisBatchCert c i k A := by
  subst A
  intro a b q h ht hq
  constructor
  · refine batch_valid (g := c.gain) ?_ hk
    intro i j hi hj
    exact (meshDensity_sound hi hj).times ((meshEll_sound c.shift i j).times
      ((h.sig hq hi hj).factor (c.label_sound ht hi hj)))
  · refine batch_valid (g := c.der) ?_ hk
    intro i j hi hj
    have he := meshEll_sound c.shift i j
    rw [meshWeighted,AxisBox.DF,sq]
    exact (meshDensity_sound hi hj).times ((he.times he).times
      ((h.sig hq hi hj).slope (c.label_sound ht hi hj)))
end
end GaussianComparison.Attention.Shortcut
