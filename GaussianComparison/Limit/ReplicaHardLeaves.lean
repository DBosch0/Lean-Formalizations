/- A hard leaf uses the largest Boltzmann factor. The Poisson tilt retains
the maximum energy and the mark retains the least maximising index. -/
import GaussianComparison.Limit.ReplicaWinner
import GaussianComparison.Limit.ReplicaRawLeaves
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {n p m : ℕ}

def hardMark (α κ A B τ : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  (rawLaw κ B x).prod (hardTilt (bias A g C) (bulkField τ C) (κ*√α))

def hardDistinct (α κ β A B τ : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  distinct ((gaussPi n).prod (gaussPi p)) (κ/β)
    (fun z => ENNReal.ofReal (rawWeight β B x z.1) *
      ENNReal.ofReal (hardWeight (bias A g C) (bulkField τ C) (β*√α) z.2))

variable [Nonempty (Fin m)]

theorem hard_density {κ β α : ℝ} (hk : 0 < κ) (hb : κ < β)
    (a : Fin m → ℝ) (u : Fin m → Fin p → ℝ) :
    (gaussPi p).withDensity (fun y => ENNReal.ofReal (hardWeight a u (β*√α) y) ^ (κ/β)) =
      ENNReal.ofReal (hardZ a u (κ*√α)) • hardTilt a u (κ*√α) := by
  have hβ := hk.trans hb
  rw [hardTilt,smul_smul,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
    (hard_pos ..)).ne' ENNReal.ofReal_ne_top,one_smul]
  congr 1
  funext y
  unfold hardWeight
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
  congr 2
  field_simp

theorem hard_leaves (hn : 0 < n) {κ β : ℝ}
    (hk : 0 < κ) (hb : κ < β) (α A B τ : ℝ)
    (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m)
    {S : Set (((Fin n → ℝ) × (Fin p → ℝ)) × ((Fin n → ℝ) × (Fin p → ℝ)))}
    (hS : MeasurableSet S) :
    let ν := hardMark α κ A B τ x g C
    hardDistinct α κ β A B τ x g C S = separation (κ/β) * (ν.prod ν) S := by
  intro ν
  let b := bias A g C
  let u := bulkField τ C
  have hi := raw_prob hk B x
  have hd := diffuse_raw hn
  have : NullSingletonClass (rawLaw κ B x) := by
    constructor
    intro y
    unfold rawLaw
    rw [smul_apply,measure_singleton,smul_eq_mul,mul_zero]
  have hm : Measurable (fun y => ENNReal.ofReal (rawWeight β B x y)) := by
    unfold rawWeight hsq; fun_prop
  have hz := (hard_meas b u (β*√α)).ennreal_ofReal
  have ho := hard_prob b u (κ*√α)
  have hζ : κ/β ∈ Ioo (0:ℝ) 1 := ⟨div_pos hk (hk.trans hb),(div_lt_one (hk.trans hb)).mpr hb⟩
  let D := ENNReal.ofReal (Zin κ B x) * ENNReal.ofReal (hardZ b u (κ*√α))
  have hD : 0 < D := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Zin_pos B hk x)).ne'
    (ENNReal.ofReal_pos.mpr (hard_pos ..)).ne'
  have hD' : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  unfold hardDistinct
  refine distinct_marks (ν := (rawLaw κ B x).prod (hardTilt b u (κ*√α))) hζ
    ((hm.comp measurable_fst).mul (hz.comp measurable_snd))
    (ENNReal.rpow_pos_of_nonneg hD (inv_nonneg.mpr hζ.1.le)).ne'
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hζ.1.le) hD') ?_ hS
  simp only [Pi.mul_apply,Function.comp_apply,← ENNReal.rpow_mul,inv_mul_cancel₀ hζ.1.ne',ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ hζ.1.le]
  rw [← prod_withDensity (f := fun y => ENNReal.ofReal (rawWeight β B x y) ^ (κ/β))
    (g := fun z => ENNReal.ofReal (hardWeight b u (β*√α) z) ^ (κ/β)) (by fun_prop) (by fun_prop),
    raw_density hk hb B x,hard_density hk hb b u,Measure.prod_smul_right,Measure.prod_smul_left,
    smul_smul,mul_comm]
theorem hard_conditioned (hn : 0 < n) {κ β α : ℝ}
    (hk : 0 < κ) (hb : κ < β) (A B τ : ℝ)
    (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m)
    {S : Set (((Fin n → ℝ) × (Fin p → ℝ)) × ((Fin n → ℝ) × (Fin p → ℝ)))}
    (hS : MeasurableSet S) :
    let ν := hardMark α κ A B τ x g C
    let P := hardDistinct α κ β A B τ x g C
    P Set.univ = separation (κ/β) ∧ P S / P Set.univ = (ν.prod ν) S := by
  intro ν P
  have hζ : κ/β ∈ Ioo (0:ℝ) 1 := ⟨div_pos hk (hk.trans hb),(div_lt_one (hk.trans hb)).mpr hb⟩
  have hi := raw_prob hk B x
  have ho := hard_prob (bias A g C) (bulkField τ C) (κ*√α)
  have hv : IsProbabilityMeasure ν := by unfold ν hardMark; infer_instance
  have h (U) (hs : MeasurableSet U) : P U = separation (κ/β) * (ν.prod ν) U :=
    hard_leaves hn hk hb α A B τ x g C hs
  rw [h _ hS,h _ MeasurableSet.univ,measure_univ,mul_one,mul_comm,
    ENNReal.mul_div_cancel_right (separation_pos hζ).ne' (lt_of_le_of_lt (separation_le hζ)
      ENNReal.one_lt_top).ne]
  exact ⟨rfl,rfl⟩

end GaussianComparison.Limit.Replica
