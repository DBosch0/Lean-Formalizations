/- Paper III. Conditional on the root and code, the outer field is affine
in a standard Gaussian. No independence of the energies is required. -/
import GaussianComparison.Limit.ReplicaLimit
import GaussianComparison.Limit.ReplicaMarks
import GaussianComparison.Static.MGordon
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica.Outer
variable {I : Type} [Fintype I] [Nonempty I] {p : ℕ}
variable (b : I → ℝ) (a : I → Fin p → ℝ) (β κ : ℝ)
def field (i : I) (g : Fin p → ℝ) := b i + (a i ⬝ᵥ g)
def Z (g : Fin p → ℝ) := ∑ i, exp (β * field b a i g)
def numerator (i : I) (g : Fin p → ℝ) :=
  exp (β * field b a i g) * Z b a β g ^ (κ/β-1)
def N := ∫ g, Z b a β g ^ (κ/β) ∂gaussPi p
def indexProb (i : I) := (∫ g, numerator b a β κ i g ∂gaussPi p) / N b a β κ
def majorant (i : I) := exp (κ*b i + κ^2*(a i ⬝ᵥ a i)/2) / N b a β κ

private theorem zp (g : Fin p → ℝ) : 0 < Z b a β g :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

omit [Nonempty I] in
private theorem zm : Measurable (Z b a β) := by unfold Z field dotProduct; fun_prop

private theorem total (g : Fin p → ℝ) :
    ∑ i, numerator b a β κ i g = Z b a β g ^ (κ/β) := by
  unfold numerator
  rw [← sum_mul]
  change Z b a β g * _ = _
  rw [Real.rpow_sub_one (zp b a β g).ne',mul_div_cancel₀ _ (zp b a β g).ne']

variable {β κ}
omit [Nonempty I] in
private theorem bound (hk : κ < β) (hb : 0 < β) (i : I) (g : Fin p → ℝ) :
    numerator b a β κ i g ≤ exp (κ*b i) * exp (κ * (a i ⬝ᵥ g)) := by
  rw [← exp_add,← mul_add]
  exact leaf_majorant hk hb (single_le_sum (f := fun j => exp (β * field b a j g))
    (fun _ _ => (exp_pos _).le) (mem_univ i))

private theorem num_nn (i : I) (g : Fin p → ℝ) : 0 ≤ numerator b a β κ i g :=
  mul_nonneg (exp_pos _).le (Real.rpow_nonneg (zp ..).le _)

private theorem num_int (hk : κ < β) (hb : 0 < β) (i : I) :
    Integrable (numerator b a β κ i) (gaussPi p) := by
  refine ((integrable_exp_linform (a i) κ).const_mul (exp (κ*b i))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have := zm b a β
    unfold numerator field dotProduct
    fun_prop
  filter_upwards with g
  rw [Real.norm_eq_abs,abs_of_nonneg (num_nn ..)]
  exact bound b a hk hb i g

theorem tilt_integrable (hk : κ < β) (hb : 0 < β) :
    Integrable (fun g => Z b a β g ^ (κ/β)) (gaussPi p) :=
  (integrable_finsetSum _ (fun i _ => num_int b a hk hb i)).congr
    (ae_of_all _ (total b a β κ))

theorem tilt_pos (hk : κ < β) (hb : 0 < β) : 0 < N b a β κ := by
  apply (integral_pos_iff_support_of_nonneg (fun g => (Real.rpow_pos_of_pos
    (zp b a β g) (κ/β)).le) (tilt_integrable b a hk hb)).mpr
  rw [show Function.support (fun g => Z b a β g ^ (κ/β)) = univ by
    ext g; simp [Function.mem_support,(Real.rpow_pos_of_pos (zp b a β g) (κ/β)).ne']]
  simp

theorem probabilities (hk : κ < β) (hb : 0 < β) :
    (∀ i, 0 ≤ indexProb b a β κ i) ∧ (∑ i, indexProb b a β κ i) = 1 ∧
    ∀ i, indexProb b a β κ i ≤ majorant b a β κ i := by
  have hn := tilt_pos b a hk hb
  refine ⟨fun i => div_nonneg (integral_nonneg (num_nn b a i)) hn.le,?_,?_⟩
  · unfold indexProb
    rw [← sum_div,← integral_finsetSum _ (fun i _ => num_int b a hk hb i)]
    simp_rw [total]
    exact div_self hn.ne'
  intro i
  apply div_le_div_of_nonneg_right _ hn.le
  refine (integral_mono (num_int b a hk hb i)
    ((integrable_exp_linform (a i) κ).const_mul (exp (κ*b i))) (bound b a hk hb i)).trans_eq ?_
  rw [integral_const_mul,mgf_linform,exp_add]

def tilt (β κ : ℝ) :=
  (ENNReal.ofReal (N b a β κ))⁻¹ • (gaussPi p).withDensity
    (fun g => ENNReal.ofReal (Z b a β g ^ (κ/β)))

theorem tilt_probability (hk : κ < β) (hb : 0 < β) :
    IsProbabilityMeasure (tilt b a β κ) := by
  constructor
  unfold tilt
  rw [smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tilt_integrable b a hk hb)
      (ae_of_all _ fun g => (Real.rpow_pos_of_pos (zp b a β g) _).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (tilt_pos b a hk hb)).ne' ENNReal.ofReal_ne_top

theorem selected_index (hk : κ < β) (hb : 0 < β) (i : I) :
    (∫ g, exp (β * field b a i g) / Z b a β g ∂tilt b a β κ) = indexProb b a β κ i := by
  have hm : Measurable (fun g => ENNReal.ofReal (Z b a β g ^ (κ/β))) := by
    have := zm b a β
    fun_prop
  rw [tilt, integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (tilt_pos b a hk hb).le,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    smul_eq_mul,indexProb,div_eq_inv_mul _ (N b a β κ)]
  congr 1
  apply integral_congr_ae
  filter_upwards with g
  rw [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (zp b a β g) _).le,smul_eq_mul,
    numerator,Real.rpow_sub_one (zp b a β g).ne']
  ring

theorem tilted_density (hk : κ < β) (hb : 0 < β) :
    (gaussPi p).withDensity (fun g => ENNReal.ofReal (Z b a β g) ^ (κ/β)) =
    ENNReal.ofReal (N b a β κ) • tilt b a β κ := by
  rw [tilt,smul_smul,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
    (tilt_pos b a hk hb)).ne' ENNReal.ofReal_ne_top,one_smul]
  simp_rw [ENNReal.ofReal_rpow_of_pos (zp b a β _)]

/-- The selected pair under the actual Poisson weights. The inner law is
specified by its unnormalised tilt. The outer tilt is computed above. -/
theorem cascade_pair {Ω : Type} [MeasurableSpace Ω] [MeasurableEq (Ω × (Fin p → ℝ))]
    {ρ ν : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    [NullSingletonClass ρ] [NullSingletonClass ν]
    (hk : κ < β) (hk0 : 0 < κ) {H : Ω → ℝ≥0∞} (hh : Measurable H)
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ⊤)
    (ht : ρ.withDensity (fun x => H x ^ (κ/β)) = d • ν)
    {A : Set ((Ω × (Fin p → ℝ)) × (Ω × (Fin p → ℝ)))} (ha : MeasurableSet A) :
    distinct (ρ.prod (gaussPi p)) (κ/β) (fun x => H x.1 * ENNReal.ofReal (Z b a β x.2)) A =
      separation (κ/β) * ((ν.prod (tilt b a β κ)).prod (ν.prod (tilt b a β κ))) A := by
  have hb := hk0.trans hk
  have hζ : κ/β ∈ Ioo (0:ℝ) 1 := ⟨div_pos hk0 hb,(div_lt_one hb).mpr hk⟩
  have := tilt_probability b a hk hb
  let D := d * ENNReal.ofReal (N b a β κ)
  have hD : 0 < D := ENNReal.mul_pos hd.ne' (ENNReal.ofReal_pos.mpr (tilt_pos b a hk hb)).ne'
  have hD' : D ≠ ⊤ := ENNReal.mul_ne_top hd' ENNReal.ofReal_ne_top
  have hz := zm b a β
  refine distinct_marks (ν := ν.prod (tilt b a β κ)) hζ (by fun_prop)
    (ENNReal.rpow_pos_of_nonneg hD (inv_nonneg.mpr hζ.1.le)).ne'
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hζ.1.le) hD') ?_ ha
  simp only [← ENNReal.rpow_mul,inv_mul_cancel₀ hζ.1.ne',ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ hζ.1.le]
  rw [← prod_withDensity (f := fun x => H x ^ (κ/β))
    (g := fun g => ENNReal.ofReal (Z b a β g) ^ (κ/β)) (by fun_prop) (by fun_prop),
    ht,tilted_density b a hk hb,Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,mul_comm]
end GaussianComparison.Limit.Replica.Outer
