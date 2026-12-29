import GaussianComparison.Attention.ShortcutHull
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

structure MeshBase (b : ℕ) (q : ℝ) : Prop where
  nonneg : 0 ≤ q
  le : b ≤ gridScale
  error : |decodeGrid b-exp (-q/4096)| ≤ 2*gridUnit

def meshPower (b m : ℕ) :=
  gridMul (gridPow (gridPow b 512) (m/512)) (gridPow b (m%512))

def meshSigmoid (b m : ℕ) := gridScale^2/(gridScale+meshPower b m)

variable {b : ℕ} {q : ℝ}

theorem MeshBase.range (hb : MeshBase b q) (m : ℕ) : meshPower b m ≤ gridScale :=
  grid_mul_range (grid_pow_range (grid_pow_range hb.le _) _) (grid_pow_range hb.le _)

theorem MeshBase.power (hb : MeshBase b q) (m : ℕ) :
    |decodeGrid (meshPower b m) - exp (-((m:ℝ)*q/4096))| ≤
      (1+4*(m:ℝ))*gridUnit := by
  let x := exp (-q/4096)
  have h : |x| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by linarith [hb.nonneg])
  have hp (n : ℕ) : |x^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  have h₁ := grid_pow_error hb.le h hb.error
  have h₂ := grid_pow_error (grid_pow_range hb.le 512) (hp 512) (h₁ 512) (m/512)
  have he : exp (-((m:ℝ)*q/4096)) = (x^512)^(m/512)*x^(m%512) := by
    rw [← pow_mul,← pow_add,Nat.div_add_mod]
    unfold x
    rw [← exp_natCast_mul]
    congr 1
    ring
  rw [he]
  refine (grid_mul_stability (grid_pow_range (grid_pow_range hb.le 512) (m/512))
    (hp (m%512))).trans ?_
  have hs : (512:ℝ)*↑(m/512)+↑(m%512) = m := by exact_mod_cast Nat.div_add_mod m 512
  have hu := unit_pos
  push_cast at h₂
  linarith only [h₂,h₁ (m%512),congrArg (fun t => t*gridUnit) hs,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (m/512)) hu.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (m%512)) hu.le]

theorem MeshBase.uniform (hb : MeshBase b q) {m : ℕ} (hm : m ≤ 1000000) :
    |decodeGrid (meshPower b m) - exp (-((m:ℝ)*q/4096))| ≤ 10^(-24:ℤ) := by
  have hn : (m:ℝ) ≤ 1000000 := by exact_mod_cast hm
  refine (hb.power m).trans ?_
  norm_num [gridUnit,gridScale]
  linarith


theorem MeshBase.sigmoid (hb : MeshBase b q) {m : ℕ} (hm : m ≤ 1000000) :
    |decodeGrid (meshSigmoid b m)-sigmoid (((m:ℝ)*q/4096))| ≤ 2*10^(-24:ℤ) := by
  have hs := grid_pos
  have hn : 0 < gridScale+meshPower b m := by exact_mod_cast
    (show (0:ℝ) < gridScale+(meshPower b m:ℝ) by positivity)
  let x := decodeGrid (meshPower b m)
  let y := exp (-((m:ℝ)*q/4096))
  have hx : 0 ≤ x := (grid_range (hb.range m)).1
  have hy : 0 < y := exp_pos _
  have he : (1+x)⁻¹ = ((gridScale^2:ℕ):ℝ)/(↑(gridScale+meshPower b m:ℕ):ℝ)*gridUnit := by
    unfold x decodeGrid gridUnit
    push_cast
    field_simp
  have ha : |decodeGrid (meshSigmoid b m)-(1+x)⁻¹| ≤ gridUnit := by
    have hd := grid_division (gridScale^2) hn
    rw [he,decodeGrid,meshSigmoid,← sub_mul,abs_mul,abs_of_pos unit_pos]
    exact mul_le_of_le_one_left unit_pos.le (by rw [abs_le]; constructor <;> linarith)
  have hb : |(1+x)⁻¹-(1+y)⁻¹| ≤ 10^(-24:ℤ) := by
    have hl : 1 ≤ (1+x)*(1+y) := by nlinarith
    rw [show (1+x)⁻¹-(1+y)⁻¹ = (y-x)/((1+x)*(1+y)) by field_simp; ring,
      abs_div,abs_of_pos (by linarith : 0 < (1+x)*(1+y)),abs_sub_comm y x]
    exact (div_le_self (abs_nonneg _) hl).trans (hb.uniform hm)
  rw [sigmoid_def]
  refine (abs_sub_le _ (1+x)⁻¹ _).trans ((add_le_add ha hb).trans ?_)
  norm_num [gridUnit,gridScale]




def meshUnitBase : ℕ := 99975588917489721651309358766827

theorem mesh_unit : MeshBase meshUnitBase 1 := by
  refine ⟨by norm_num,by decide,?_⟩
  have he := exp_bound (x := -1/4096) (by norm_num) (n := 8) (by norm_num)
  rw [abs_le] at he ⊢
  norm_num [Finset.sum_range_succ,Nat.factorial,decodeGrid,meshUnitBase,gridUnit,gridScale] at he ⊢
  constructor <;> linarith

def MeshHull.band (l u : ℕ) : MeshHull :=
  ⟨Nat.add (Nat.add meshBias u) 200000000,Nat.sub (Nat.add meshBias 200000000) l⟩

theorem mesh_band {l u : ℕ} {x y z : ℝ} (hl : |decodeGrid l-x| ≤ 2*10^(-24:ℤ))
    (hu : |decodeGrid u-y| ≤ 2*10^(-24:ℤ)) (hx : x ≤ z) (hy : z ≤ y) :
    (MeshHull.band l u).Has z := by
  simp only [abs_le,decodeGrid,gridUnit,gridScale] at hl hu
  constructor
  · change z*gridScale+meshBias ≤ (↑(meshBias+u+200000000 : ℕ):ℝ)
    norm_num [gridScale] at hl hu ⊢
    linarith
  · apply le_trans _ (upper_truncate (meshBias+200000000) l)
    norm_num [gridScale] at hl hu ⊢
    linarith

theorem mesh_sig_range {b' m : ℕ} {q' t : ℝ} (hl : MeshBase b q) (hu : MeshBase b' q')
    (hm : m ≤ 1000000) (ht : q ≤ t) (ht' : t ≤ q') :
    (MeshHull.band (meshSigmoid b m) (meshSigmoid b' m)).Has (Real.sigmoid (m*t/4096)) := by
  apply mesh_band (hl.sigmoid hm) (hu.sigmoid hm)
  · apply Real.sigmoid_strictMono.monotone; gcongr
  · apply Real.sigmoid_strictMono.monotone; gcongr
end
end GaussianComparison.Attention.Shortcut
