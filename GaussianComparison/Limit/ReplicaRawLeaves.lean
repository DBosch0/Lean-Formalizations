/- The distinct-block law before rotation, for arbitrary fixed Gaussian roots. -/
import GaussianComparison.Limit.ReplicaOuterRotate
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {n p m : ℕ}

theorem diffuse_raw (hn : 0 < n) : NullSingletonClass (gaussPi n) := by
  let i : Fin n := ⟨0,hn⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  constructor
  intro x
  have h : ∀ᵐ y ∂gaussianReal 0 1, y ≠ x i :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := gaussianReal 0 1) (x i))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => gaussianReal (0:ℝ) 1) i).quasiMeasurePreserving.ae h]
    with y hy
  exact fun hh => hy (congrFun (show y = x from hh) i)

theorem raw_density {κ β : ℝ} (hk : 0 < κ) (hb : κ < β) (B : ℝ) (x : Fin n → ℝ) :
    (gaussPi n).withDensity (fun y => ENNReal.ofReal (rawWeight β B x y) ^ (κ/β)) =
      ENNReal.ofReal (Zin κ B x) • rawLaw κ B x := by
  have hβ := hk.trans hb
  rw [rawLaw,smul_smul,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
    (Zin_pos B hk _)).ne' ENNReal.ofReal_ne_top,one_smul]
  congr 1
  funext y
  unfold rawWeight
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
  congr 2
  field_simp

def markLaw (α κ β A B τ : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  (rawLaw κ B x).prod (tilt (bias A g C) (bulkField τ C) (β*√α) (κ*√α))

def rawDistinct (α κ β A B τ : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  distinct ((gaussPi n).prod (gaussPi p)) (κ/β)
    (fun z => ENNReal.ofReal (rawWeight β B x z.1) *
      ENNReal.ofReal (Z (bias A g C) (bulkField τ C) (β*√α) z.2))

theorem raw_leaves [Nonempty (Fin m)] (hn : 0 < n) {κ β α : ℝ}
    (hk : 0 < κ) (hb : κ < β) (ha : 0 < α) (A B τ : ℝ)
    (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m)
    {S : Set (((Fin n → ℝ) × (Fin p → ℝ)) × ((Fin n → ℝ) × (Fin p → ℝ)))}
    (hS : MeasurableSet S) :
    let ν := markLaw α κ β A B τ x g C
    rawDistinct α κ β A B τ x g C S = separation (κ/β) * (ν.prod ν) S := by
  intro ν
  let b := bias A g C
  let u := bulkField τ C
  have hi := raw_prob hk B x
  have hd := diffuse_raw hn
  have : NullSingletonClass (rawLaw κ B x) := by
    constructor
    intro x
    unfold rawLaw
    rw [smul_apply,measure_singleton,smul_eq_mul,mul_zero]
  have hm : Measurable (fun y => ENNReal.ofReal (rawWeight β B x y)) := by
    have := measurable_hsq B x
    unfold rawWeight; fun_prop
  have hs : κ*√α/(β*√α) = κ/β := mul_div_mul_right _ _ (sqrt_pos.mpr ha).ne'
  have he := cascade_pair b u (ρ := gaussPi n) (ν := rawLaw κ B x)
    (mul_lt_mul_of_pos_right hb (sqrt_pos.mpr ha)) (mul_pos hk (sqrt_pos.mpr ha)) hm
    (ENNReal.ofReal_pos.mpr (Zin_pos B hk x)) ENNReal.ofReal_ne_top
    (by rw [hs]; exact raw_density hk hb B x) hS
  rw [hs] at he
  exact he

theorem raw_conditioned [Nonempty (Fin m)] (hn : 0 < n) {κ β α : ℝ}
    (hk : 0 < κ) (hb : κ < β) (ha : 0 < α) (A B τ : ℝ)
    (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m)
    {S : Set (((Fin n → ℝ) × (Fin p → ℝ)) × ((Fin n → ℝ) × (Fin p → ℝ)))}
    (hS : MeasurableSet S) :
    let ν := markLaw α κ β A B τ x g C
    let P := rawDistinct α κ β A B τ x g C
    P Set.univ = separation (κ/β) ∧ P S / P Set.univ = (ν.prod ν) S := by
  intro ν P
  have hζ : κ/β ∈ Ioo (0:ℝ) 1 := ⟨div_pos hk (hk.trans hb),(div_lt_one (hk.trans hb)).mpr hb⟩
  have hi := raw_prob hk B x
  have ho := tilt_probability (bias A g C) (bulkField τ C) (mul_lt_mul_of_pos_right hb (sqrt_pos.mpr ha))
    (mul_pos (hk.trans hb) (sqrt_pos.mpr ha))
  have hv : IsProbabilityMeasure ν := by unfold ν markLaw; infer_instance
  have h (U) (hs : MeasurableSet U) : P U = separation (κ/β) * (ν.prod ν) U :=
    raw_leaves hn hk hb ha A B τ x g C hs
  rw [h _ hS,h _ MeasurableSet.univ,measure_univ,mul_one,mul_comm,
    ENNReal.mul_div_cancel_right (separation_pos hζ).ne' (lt_of_le_of_lt (separation_le hζ)
      ENNReal.one_lt_top).ne]
  exact ⟨rfl,rfl⟩

def sampleFail (A B τ b ε : ℝ) (g : Fin p → ℝ) (C : Code p m)
    (z : (Fin p → ℝ) × (Fin p → ℝ)) :=
  ∑ i, ∑ j, if i = j ∨ 3*ε < |gR0 C i j-(√B)^2| then
    sample (bias A g C) (bulkField τ C) b i z.1 *
    sample (bias A g C) (bulkField τ C) b j z.2 else 0

theorem raw_sample [Nonempty (Fin m)] {k β : ℝ} (hk : 0 < k) (hb : k < β)
    (A B τ ε : ℝ) (g : Fin p → ℝ) (C : Code p m) :
    let μ := tilt (bias A g C) (bulkField τ C) β k
    (∫ z, sampleFail A B τ β ε g C z ∂μ.prod μ) = outerFail A B τ k β ε g C := by
  unfold sampleFail
  let b := bias A g C
  let u := bulkField τ C
  intro μ
  have hβ := hk.trans hb
  have : IsProbabilityMeasure μ := tilt_probability b u hb hβ
  have hi (i) : Integrable (sample b u β i) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold sample Z field dotProduct; fun_prop
    filter_upwards with g
    have hz : exp (β * field b u i g) ≤ Z b u β g := single_le_sum
      (f := fun j => exp (β*field b u j g)) (fun _ _ => (exp_pos _).le) (mem_univ i)
    have hpos := (exp_pos _).trans_le hz
    unfold sample
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one hpos).mpr hz
  let f := fun i j (z : (Fin p → ℝ) × (Fin p → ℝ)) =>
    if i = j ∨ 3*ε < |gR0 C i j-(√B)^2| then sample b u β i z.1 * sample b u β j z.2 else 0
  have hf (i j) : Integrable (f i j) (μ.prod μ) := by
    unfold f
    split
    · exact (hi i).mul_prod (hi j)
    exact integrable_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  unfold outerFail repeatsOrFar
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  apply sum_congr rfl
  intro j _
  unfold f
  split
  · rw [integral_prod_mul]
    exact congrArg₂ (· * ·) (selected_index b u hb hβ i) (selected_index b u hb hβ j)
  simp
end GaussianComparison.Limit.Replica
