import GaussianComparison.Attention.ShortcutMeshVerify
namespace GaussianComparison.Attention.Shortcut
open Real Set

def MeshHull.square (a : MeshHull) := a.times a
def meshQuarter := MeshHull.literal 25000000000000000000000000000000
def meshHalf := MeshHull.literal 50000000000000000000000000000000
def MeshHull.meanWeight (q d x y : MeshHull) :=
  let r := (x.plus x).minus y
  ((q.times (r.square.plus x.square)).times meshQuarter).plus
    ((q.times d.square).times (r.plus x).square)
def MeshHull.test (s q t d x y : MeshHull) :=
  ((s.slope t).times (q.meanWeight d x y)).plus
    ((s.factor t).times (meshHalf.plus ((MeshHull.int 4).times d.square)))
def MeshHull.targetWeight (q x y : MeshHull) :=
  let r := (x.plus x).minus y
  q.times (((r.square.times meshXX).plus (x.square.times meshYY)).minus
    (((r.plus r).times x).times meshXY))
def MeshHull.corrected (s q x y : MeshHull) :=
  let z := (MeshHull.int 2).times (meshXX.minus meshXY)
  (s.test q (MeshHull.int 0) (MeshHull.int 0) x y).minus
    ((s.d2.times (q.targetWeight x y)).plus (s.d1.times z))

noncomputable section
attribute [local irreducible] gridScale meshBias
variable {s a b c d t : MeshHull} {q x y r u : ℝ}

theorem MeshHull.Has.square (h : a.Has x) : a.square.Has (x^2) := by
  rw [sq]; exact h.times h

theorem MeshHull.Has.meanWeight (hq : c.Has q) (hd : d.Has r) (hx : a.Has x) (hy : b.Has y) :
    (c.meanWeight d a b).Has (meanW q r (x,y)) := by
  have hr := (hx.plus hx).minus hy
  have hh : meshQuarter.Has (1/4) := hull_literal (by norm_num [gridScale])
  convert ((hq.times (hr.square.plus hx.square)).times hh).plus
    ((hq.times hd.square).times (hr.plus hx).square) using 1
  · rfl
  simp only [meanW]; ring

theorem MeshHull.Has.test (hs : s.Has (sigmoid (q*teacherLogit (x,y))))
    (hq : c.Has q) (ht : t.Has u) (hd : d.Has r) (hx : a.Has x) (hy : b.Has y) :
    (s.test c t d a b).Has (avgTest q u r (x,y)) := by
  have hh : meshHalf.Has (1/2) := hull_literal (by norm_num [gridScale])
  have hz : (meshHalf.plus ((MeshHull.int 4).times d.square)).Has (meanZ r) := by
    simpa [meanZ] using hh.plus ((hull_int 4).times hd.square)
  exact ((hs.slope ht).times (hq.meanWeight hd hx hy)).plus ((hs.factor ht).times hz)

theorem MeshHull.Has.targetWeight (hq : c.Has q) (hx : a.Has x) (hy : b.Has y)
    (h : MeshInputs) : (c.targetWeight a b).Has (targetW q (x,y)) := by
  have hr := (hx.plus hx).minus hy
  obtain ⟨h₁,h₂,h₃⟩ := h.correction
  convert hq.times (((hr.square.times h₁).plus (hx.square.times h₃)).minus
    (((hr.plus hr).times hx).times h₂)) using 1
  · rfl
  simp only [targetW]; ring

theorem MeshHull.Has.corrected (hs : s.Has (sigmoid (q*teacherLogit (x,y))))
    (hq : c.Has q) (hx : a.Has x) (hy : b.Has y) (h : MeshInputs) :
    (s.corrected c a b).Has (teacherTest q (x,y)) := by
  have hz : ((MeshHull.int 2).times (meshXX.minus meshXY)).Has targetZ := by
    simpa [targetZ] using (hull_int 2).times (h.correction.1.minus h.correction.2.1)
  have h₀ : (MeshHull.int 0).Has 0 := by simpa using hull_int 0
  exact (hs.test hq h₀ h₀ hx hy).minus
    ((hs.d2.times (hq.targetWeight hx hy h)).plus (hs.d1.times hz))

def AxisBox.cross (p : AxisBox) (i j : ℕ) :=
  let z := p.sig i j
  let x := nodeCoord i
  let y := nodeCoord j
  (meshDensity i j).times (bif p.sem then
    z.test p.cell (meshTeacher i j) (MeshHull.int 1) x y else
    z.corrected p.cell ((MeshHull.int 1).plus x) (y.minus (MeshHull.int 1)))

def AxisBox.rest (p : AxisBox) (i j : ℕ) :=
  let z := p.sig i j
  let x := nodeCoord i
  let y := nodeCoord j
  (meshDensity i j).times (bif p.sem then
    z.test p.cell (meshTeacher i j) (MeshHull.int 0) x y else
    z.test p.cell meshMeanInput (MeshHull.int 0) ((MeshHull.int 1).plus x) (y.minus (MeshHull.int 1)))

def AxisBox.Cross (p : AxisBox) (q : ℝ) := if p.sem then semanticTest q 1 else positionTest q
def AxisBox.Rest (p : AxisBox) (q : ℝ) := if p.sem then semanticTest q 0 else residualTest q

theorem AxisBox.Valid.tests {p : AxisBox} {l r : ℝ} {i j : ℕ}
    (hp : p.Valid l r) (hm : MeshInputs) (hq : q ∈ Icc l r)
    (he : p.shift = if p.sem then 0 else 64) (hi : i ≤ 640) (hj : j ≤ 640) :
    (p.cross i j).Has (meshWeighted (p.Cross q) (meshNode i) (meshNode j)) ∧
    (p.rest i j).Has (meshWeighted (p.Rest q) (meshNode i) (meshNode j)) := by
  have hs := hp.sig hq hi hj
  have hc := hp.cover q hq
  have hw := meshDensity_sound hi hj
  have hx := nodeCoord_sound i
  have hy := nodeCoord_sound j
  have h₀ : (MeshHull.int 0).Has 0 := by simpa using hull_int 0
  unfold AxisBox.L at hs
  rw [he] at hs
  cases hsem : p.sem <;> norm_num [hsem,AxisBox.cross,AxisBox.rest,AxisBox.Cross,AxisBox.Rest,
    shiftedAxis] at hs ⊢
  · have hy' := hy.minus hull_one
    rw [sub_eq_neg_add] at hy'
    exact ⟨hw.times (hs.corrected hc (hull_one.plus hx) hy' hm),
      hw.times (hs.test hc hm.mean_hull h₀ (hull_one.plus hx) hy')⟩
  · exact ⟨hw.times (hs.test hc (meshTeacher_sound hi hj) hull_one hx hy),
      hw.times (hs.test hc (meshTeacher_sound hi hj) h₀ hx hy)⟩
end
end GaussianComparison.Attention.Shortcut
