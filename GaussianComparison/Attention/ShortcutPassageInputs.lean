import GaussianComparison.Attention.ShortcutPassageRows
import GaussianComparison.Attention.ShortcutWitnessSwitch
namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section

inductive PassageSeed where
  | s100 | s101 | s103 | s105
  deriving DecidableEq

def passageBits : PassageSeed → ℕ → ℕ
  | .s100 => passage100
  | .s101 => passage101
  | .s103 => passage103
  | .s105 => passage105

/-- IEEE normal values, stored most significant digit first. -/
def normal64 (bits : ℕ) : ℝ :=
  let exponent : ℤ := ((bits / 2^52 % 2048 : ℕ) : ℤ) - 1075
  let value := ((2^52 + bits % 2^52 : ℕ) : ℝ) * (2:ℝ)^exponent
  if bits < 2^63 then value else -value

abbrev PassageSpace := EuclideanSpace ℝ (Fin 128)
def passageToken (seed : PassageSeed) (i : Fin 512) (j : Fin 2) : PassageSpace :=
  WithLp.toLp 2 fun k => normal64 (passageWord (passageBits seed (2*i.val+j.val)) k.val)

def passageU : PassageSpace := EuclideanSpace.single 0 1
def passageV : PassageSpace := EuclideanSpace.single 1 1
def passageStart := ((1/10000:ℝ) * (128:ℝ)^(-(3/10:ℝ))) • (passageU + passageV)
def passageRounded := (860571040360355/36893488147419103232:ℝ) • (passageU + passageV)

/-- The files already contain half-scale tokens, so undo the scale before sampleDesign. -/
def passageDesign (seed : PassageSeed) :=
  sampleDesign passageV 128 (fun i : Fin 512 =>
    ((2:ℝ) • passageToken seed i 0,(2:ℝ) • passageToken seed i 1))

theorem passage_axes : Axes passageU passageV := by
  constructor
  · simp [passageU]
  · simp [passageV]
  · simp [passageU,passageV,PiLp.inner_apply]

theorem passage_tokens (seed : PassageSeed) (i : Fin 512) :
    (passageDesign seed i).x = passageToken seed i 0 ∧
    (passageDesign seed i).y = passageToken seed i 1 := by
  simp [passageDesign,sampleDesign,gaussianExample,smul_smul]

theorem passage_rounding : dist passageStart passageRounded ≤ 1/10^18 := by
  let a := (1/10000:ℝ) * (128:ℝ)^(-(3/10:ℝ))
  let b := (860571040360355/36893488147419103232:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a^10 = 1/(10^40*128^3:ℝ) := by
    unfold a
    rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 128),
      show -(3/10:ℝ)*↑(10:ℕ) = -(↑(3:ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num),Real.rpow_natCast]
    norm_num
  have hl : b-1/10^19 < a := by
    by_contra! h
    have ht := pow_le_pow_left₀ ha h 10
    rw [he] at ht
    norm_num [b] at ht
  have hu : a < b+1/10^19 := by
    by_contra! h
    have ht := pow_le_pow_left₀ (by unfold b; positivity) h 10
    rw [he] at ht
    norm_num [b] at ht
  have hg : |a-b| ≤ 1/10^19 := abs_le.mpr ⟨by linarith,by linarith⟩
  change dist (a • (passageU+passageV)) (b • (passageU+passageV)) ≤ _
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  have hh := norm_add_le passageU passageV
  rw [passage_axes.unitU,passage_axes.unitV] at hh
  exact (mul_le_mul hg hh (norm_nonneg _) (by norm_num)).trans (by norm_num)
end
end GaussianComparison.Attention.Shortcut
