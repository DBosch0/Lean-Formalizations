import GaussianComparison.Attention.ShortcutMeshPower
import GaussianComparison.Attention.ShortcutStripCorrection
namespace GaussianComparison.Attention.Shortcut
open Real

def meshNum (s i j : ℕ) := Nat.add (Nat.mul (i+s) (i+2*s)) (Nat.mul 320 j)
def meshDen (s i j : ℕ) := Nat.add (Nat.mul (i+s) j) (Nat.mul 320 (i+2*s))
def meshMag (p n : ℕ) := Nat.add (Nat.sub p n) (Nat.sub n p)

def MeshHull.units (a b : ℕ) : MeshHull :=
  ⟨Nat.add meshBias a,Nat.sub meshBias b⟩
def MeshHull.literal (a : ℕ) := MeshHull.units a a
def MeshHull.int (a : ℕ) := MeshHull.literal (Nat.mul a gridScale)
def MeshHull.diff (a b : ℕ) := (MeshHull.literal a).minus (MeshHull.literal b)

def nodeCoord (i : ℕ) :=
  MeshHull.diff (Nat.mul i (Nat.div gridScale 64)) (Nat.mul 5 gridScale)
def lookupSig (l r p n : ℕ) :=
  let m := meshMag p n
  let h := MeshHull.band (meshSigmoid l m) (meshSigmoid r m)
  bif Nat.ble n p then h else (MeshHull.int 1).minus h

noncomputable section
attribute [local irreducible] meshBias gridScale
variable {l r s i j p n : ℕ} {a b q : ℝ}

theorem hull_units (hu : a*gridScale ≤ (l:ℝ)) (hl : (r:ℝ) ≤ a*gridScale) :
    (MeshHull.units l r).Has a := by
  constructor
  · change _ ≤ (↑(meshBias+l:ℕ):ℝ)
    rw [Nat.cast_add]; linarith
  · exact le_trans (by linarith) (upper_truncate meshBias r)

theorem hull_literal (hu : a*gridScale = (l:ℝ)) : (MeshHull.literal l).Has a :=
  hull_units hu.le hu.ge

theorem hull_int (i : ℕ) : (MeshHull.int i).Has i :=
  hull_literal (by change _ = (↑(i*gridScale:ℕ):ℝ); rw [Nat.cast_mul])

theorem nodeCoord_sound (i : ℕ) : (nodeCoord i).Has (meshNode i) := by
  have he : (MeshHull.literal (Nat.mul i (Nat.div gridScale 64))).Has ((i:ℝ)/64) := by
    apply hull_literal
    change _ = (↑(i*(gridScale/64):ℕ):ℝ)
    rw [Nat.cast_mul]
    norm_num [gridScale]
    ring
  rw [meshNode,neg_add_eq_sub]
  exact he.minus (show (MeshHull.int 5).Has (5:ℝ) by simpa using hull_int 5)

theorem nodeLogit (s i j : ℕ) :
    shiftedAxis (s/64) (meshNode i,meshNode j) =
      ((meshNum s i j:ℝ)-meshDen s i j)/4096 := by
  simp only [shiftedAxis,teacherLogit,meshNode,meshNum,meshDen,Nat.add_eq,Nat.mul_eq]
  push_cast
  ring

theorem meshMag_eq (p n : ℕ) : (meshMag p n:ℝ) = |(p:ℝ)-n| := by
  unfold meshMag
  rw [Nat.add_eq,Nat.sub_eq,Nat.sub_eq]
  rcases le_total n p with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring

theorem meshMag_small (hs : s ≤ 64) (hi : i ≤ 640) (hj : j ≤ 640) :
    meshMag (meshNum s i j) (meshDen s i j) ≤ 1000000 := by
  have ha : meshNum s i j ≤ 1000000 := by
    change (i+s)*(i+2*s)+320*j ≤ _
    exact (show _ ≤ (640+64)*(640+2*64)+320*640 by gcongr).trans (by decide)
  have hb : meshDen s i j ≤ 1000000 := by
    change (i+s)*j+320*(i+2*s) ≤ _
    exact (show _ ≤ (640+64)*640+320*(640+2*64) by gcongr).trans (by decide)
  unfold meshMag
  rw [Nat.add_eq,Nat.sub_eq,Nat.sub_eq]
  omega

theorem lookupSig_sound (hl : MeshBase l a) (hr : MeshBase r b) (hlq : a ≤ q) (hqr : q ≤ b)
    (hm : meshMag p n ≤ 1000000) :
    (lookupSig l r p n).Has (sigmoid (q*((p-(n:ℝ))/4096))) := by
  have hh := mesh_sig_range hl hr hm hlq hqr
  rw [meshMag_eq] at hh
  simp only [lookupSig,Bool.cond_eq_ite,Nat.ble_eq]
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))] at hh
    rw [show q*((p-(n:ℝ))/4096) = (p-(n:ℝ))*q/4096 by ring]
    exact hh
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h)))] at hh
    rw [show q*((p-(n:ℝ))/4096) = -(-(p-(n:ℝ))*q/4096) by ring,sigmoid_neg]
    exact (show (MeshHull.int 1).Has (1:ℝ) by simpa using hull_int 1).minus hh

theorem lookup_node (hl : MeshBase l a) (hr : MeshBase r b) (hlq : a ≤ q) (hqr : q ≤ b)
    (hs : s ≤ 64) (hi : i ≤ 640) (hj : j ≤ 640) :
    (lookupSig l r (meshNum s i j) (meshDen s i j)).Has
      (sigmoid (q*shiftedAxis (s/64) (meshNode i,meshNode j))) := by
  rw [nodeLogit]
  exact lookupSig_sound hl hr hlq hqr (meshMag_small hs hi hj)
end
end GaussianComparison.Attention.Shortcut
