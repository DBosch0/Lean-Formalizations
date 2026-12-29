import GaussianComparison.Attention.ShortcutMeshNode
namespace GaussianComparison.Attention.Shortcut
open Real

def weightIndex (i : ℕ) :=
  let m := meshMag i 320
  Nat.mul 2 (Nat.mul m m)

def weightNode (i : ℕ) :=
  let n := meshPower meshUnitBase (weightIndex i)
  MeshHull.band n n

def meshNorm := MeshHull.units 63661977236759000000000000000000 63661977236758000000000000000000
def meshDensity (i j : ℕ) := (meshNorm.times (weightNode i)).times (weightNode j)

def meshTeacher (i j : ℕ) :=
  let t := lookupSig meshUnitBase meshUnitBase (meshNum 0 i j) (meshDen 0 i j)
  (MeshHull.literal 18000000000000000000000000000000).plus
    ((MeshHull.literal 70000000000000000000000000000000).times t)

def meshEll (s i j : ℕ) :=
  MeshHull.diff (Nat.mul (meshNum s i j) (Nat.div gridScale 4096))
    (Nat.mul (meshDen s i j) (Nat.div gridScale 4096))

noncomputable section
attribute [local irreducible] gridScale meshBias
variable {s i j : ℕ}

theorem weightIndex_eq (i : ℕ) : (weightIndex i:ℝ)/4096 = 2*meshNode i^2 := by
  change (↑(2*(meshMag i 320*meshMag i 320):ℕ):ℝ)/4096 = _
  rw [← sq,Nat.cast_mul,Nat.cast_pow,meshMag_eq,sq_abs]
  unfold meshNode
  push_cast
  ring

theorem weightNode_sound (hi : i ≤ 640) : (weightNode i).Has (exp (-2*meshNode i^2)) := by
  have hm : meshMag i 320 ≤ 320 := by
    unfold meshMag
    rw [Nat.add_eq,Nat.sub_eq,Nat.sub_eq]
    omega
  have hn : weightIndex i ≤ 1000000 := by
    change 2*(meshMag i 320*meshMag i 320) ≤ _
    exact (show _ ≤ 2*(320*320) by gcongr).trans (by decide)
  have hh := mesh_unit.uniform hn
  rw [mul_one,weightIndex_eq,← neg_mul] at hh
  have hu := hh.trans (by norm_num : (10:ℝ)^(-24:ℤ) ≤ 2*10^(-24:ℤ))
  exact mesh_band hu hu le_rfl le_rfl

theorem meshNorm_sound : meshNorm.Has (2/π) := by
  have h := abs_le.mp grid_pi_error
  norm_num [gridPi] at h
  apply hull_units <;> norm_num [gridScale] <;> linarith

theorem meshDensity_sound (hi : i ≤ 640) (hj : j ≤ 640) :
    (meshDensity i j).Has (density2 (1/4) (meshNode i,meshNode j)) := by
  have h := (meshNorm_sound.times (weightNode_sound hi)).times (weightNode_sound hj)
  rw [mul_assoc,← exp_add] at h
  unfold meshDensity
  convert h using 1
  norm_num [density2]
  ring_nf

theorem meshTeacher_sound (hi : i ≤ 640) (hj : j ≤ 640) :
    (meshTeacher i j).Has (trueTarget (meshNode i,meshNode j)) := by
  have h := lookup_node mesh_unit mesh_unit le_rfl le_rfl (by decide : 0 ≤ 64) hi hj
  have h₁ := hull_literal (a := 0.18) (l := 18000000000000000000000000000000)
    (by norm_num [gridScale])
  have h₂ := hull_literal (a := 0.7) (l := 70000000000000000000000000000000)
    (by norm_num [gridScale])
  unfold meshTeacher
  convert h₁.plus (h₂.times h) using 1
  simp [trueTarget,teacherField,deviationAt,shiftedAxis]
  ring

theorem meshEll_sound (s i j : ℕ) :
    (meshEll s i j).Has (shiftedAxis (s/64) (meshNode i,meshNode j)) := by
  have h (p : ℕ) : (MeshHull.literal (Nat.mul p (Nat.div gridScale 4096))).Has ((p:ℝ)/4096) := by
    apply hull_literal
    change _ = (↑(p*(gridScale/4096):ℕ):ℝ)
    rw [Nat.cast_mul]
    norm_num [gridScale]
    ring
  rw [nodeLogit,sub_div]
  exact (h _).minus (h _)
end
end GaussianComparison.Attention.Shortcut
