import GaussianComparison.Attention.ShortcutMeshWeights
namespace GaussianComparison.Attention.Shortcut
open Finset Real

def MeshHull.weight (i : ℕ) (x : MeshHull) :=
  bif Nat.beq i 0 then x else bif Nat.beq i 640 then x else x.plus x

def hullFold (g : ℕ → MeshHull) : ℕ → ℕ
  | 0 => meshBias
  | j+1 => Nat.sub (Nat.add (hullFold g j) (g j).up) meshBias

def hullTotal (g : ℕ → MeshHull) (k : ℕ) : MeshHull :=
  ⟨hullFold g k,hullFold (fun j => (g j).flip) k⟩

def hullLine (g : ℕ → ℕ → MeshHull) (i : ℕ) :=
  MeshHull.weight i (hullTotal (fun j => MeshHull.weight j (g i j)) 641)

def hullBatch (g : ℕ → ℕ → MeshHull) (i k : ℕ) := hullTotal (fun j => hullLine g (i+j)) k

inductive MeshMoment where
  | mean | xx | xy | yy
  deriving DecidableEq

def MeshMoment.node (m : MeshMoment) (i j : ℕ) : MeshHull :=
  let w := (meshDensity i j).times (meshTeacher i j)
  let x := nodeCoord i
  let y := nodeCoord j
  match m with
  | .mean => w
  | .xx => (w.times x).times x
  | .xy => (w.times x).times y
  | .yy => (w.times y).times y

structure FourHulls where
  mean : MeshHull
  xx : MeshHull
  xy : MeshHull
  yy : MeshHull
  deriving DecidableEq

def FourHulls.add (a b : FourHulls) : FourHulls :=
  ⟨a.mean.plus b.mean,a.xx.plus b.xx,a.xy.plus b.xy,a.yy.plus b.yy⟩

def teacherBatch (i k : ℕ) : FourHulls :=
  ⟨hullBatch MeshMoment.mean.node i k,hullBatch MeshMoment.xx.node i k,
    hullBatch MeshMoment.xy.node i k,hullBatch MeshMoment.yy.node i k⟩

noncomputable section
attribute [local irreducible] meshBias gridScale

theorem hullTotal_succ (g : ℕ → MeshHull) (k : ℕ) :
    hullTotal g (k+1) = (hullTotal g k).plus (g k) := rfl

theorem hullTotal_valid {g : ℕ → MeshHull} {f : ℕ → ℝ} {k : ℕ}
    (h : ∀ j < k, (g j).Has (f j)) :
    (hullTotal g k).Has (∑ j ∈ range k, f j) := by
  induction k with
  | zero => simp [hullTotal,hullFold,MeshHull.Has]
  | succ k ih =>
    rw [hullTotal_succ,sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).plus (h k (by omega))

def meshMultiplicity (i : ℕ) : ℝ := if i = 0 ∨ i = 640 then 1 else 2

theorem MeshHull.Has.weight {a : MeshHull} {x : ℝ} (h : a.Has x) (i : ℕ) :
    (MeshHull.weight i a).Has (meshMultiplicity i*x) := by
  simp only [meshMultiplicity,MeshHull.weight,Bool.cond_eq_ite,Nat.beq_eq]
  by_cases hi : i = 0
  · simpa [hi] using h
  by_cases hj : i = 640
  · simpa [hj] using h
  simpa [hi,hj,two_mul] using h.plus h

def MeshMoment.value (m : MeshMoment) (z : Fields) :=
  match m with
  | .mean => trueTarget z
  | .xx => trueTarget z * z.1^2
  | .xy => trueTarget z * (z.1*z.2)
  | .yy => trueTarget z * z.2^2

theorem MeshMoment.node_sound (m : MeshMoment) {i j : ℕ} (hi : i ≤ 640) (hj : j ≤ 640) :
    (m.node i j).Has (meshWeighted m.value (meshNode i) (meshNode j)) := by
  have hh := (meshDensity_sound hi hj).times (meshTeacher_sound hi hj)
  have hx := nodeCoord_sound i
  have hy := nodeCoord_sound j
  cases m
  · exact hh
  · simpa only [node,meshWeighted,value,sq,← mul_assoc] using (hh.times hx).times hx
  · simpa only [node,meshWeighted,value,← mul_assoc] using (hh.times hx).times hy
  · simpa only [node,meshWeighted,value,sq,← mul_assoc] using (hh.times hy).times hy

def weightedLine (F : Fields → ℝ) (i : ℕ) :=
  meshMultiplicity i * ∑ j ∈ range 641, meshMultiplicity j * meshWeighted F (meshNode i) (meshNode j)

def RowCert (F : Fields → ℝ) (i k : ℕ) (a : MeshHull) :=
  a.Has (∑ j ∈ range k, weightedLine F (i+j))

theorem RowCert.join {F : Fields → ℝ} {i k m : ℕ} {a b : MeshHull}
    (ha : RowCert F i k a) (hb : RowCert F (i+k) m b) :
    RowCert F i (k+m) (a.plus b) := by
  unfold RowCert
  rw [sum_range_add]
  simp only [← add_assoc]
  exact MeshHull.Has.plus ha hb

theorem batch_valid {F : Fields → ℝ} {i k : ℕ} {g : ℕ → ℕ → MeshHull}
    (h : ∀ i j : ℕ, i ≤ 640 → j ≤ 640 →
      (g i j).Has (meshWeighted F (meshNode i) (meshNode j))) (hk : i+k ≤ 641) :
    RowCert F i k (hullBatch g i k) := by
  apply hullTotal_valid
  intro j hj
  apply MeshHull.Has.weight
  apply hullTotal_valid
  intro l hl
  exact (h _ _ (by omega) (by omega)).weight l

structure TeacherBatchCert (i k : ℕ) (A : FourHulls) : Prop where
  mean : RowCert MeshMoment.mean.value i k A.mean
  xx : RowCert MeshMoment.xx.value i k A.xx
  xy : RowCert MeshMoment.xy.value i k A.xy
  yy : RowCert MeshMoment.yy.value i k A.yy

theorem teacher_batch {i k : ℕ} {A : FourHulls} (hk : i+k ≤ 641) (h : teacherBatch i k = A) :
    TeacherBatchCert i k A := by
  subst A
  constructor <;> exact batch_valid (fun _ _ => MeshMoment.node_sound _) hk

theorem TeacherBatchCert.join {i k m : ℕ} {A B : FourHulls}
    (ha : TeacherBatchCert i k A) (hb : TeacherBatchCert (i+k) m B) :
    TeacherBatchCert i (k+m) (A.add B) :=
  ⟨ha.mean.join hb.mean,ha.xx.join hb.xx,ha.xy.join hb.xy,ha.yy.join hb.yy⟩
end
end GaussianComparison.Attention.Shortcut
