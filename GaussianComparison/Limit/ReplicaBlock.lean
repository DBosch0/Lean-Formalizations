/- Exact probability of a repeated word or either atypical overlap under distinct blocks. -/
import GaussianComparison.Limit.ReplicaRawLeaves
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {n p m : ℕ}

private theorem int_unit {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [norm_eq_abs,abs_of_nonneg (hf x).1]; exact (hf x).2)

theorem pair_prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × X → ℝ} {g : Y × Y → ℝ}
    (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) (hg : ∀ y, g y ∈ Icc (0:ℝ) 1) :
    (∫ z, f (z.1.1,z.2.1) * g (z.1.2,z.2.2) ∂(μ.prod ν).prod (μ.prod ν)) =
      (∫ x, f x ∂μ.prod μ) * (∫ y, g y ∂ν.prod ν) := by
  rw [integral_prod _ (int_unit (by fun_prop) (fun z =>
    ⟨mul_nonneg (hf _).1 (hg _).1,(mul_le_of_le_one_left (hg _).1 (hf _).2).trans (hg _).2⟩)),
    integral_prod f (int_unit hm hf),integral_prod g (int_unit hn hg),← integral_prod_mul]
  exact integral_congr_ae (ae_of_all _ fun z =>
    integral_prod_mul (fun x => f (z.1,x)) (fun y => g (z.2,y)))

theorem sample_sum [Nonempty (Fin m)] (a : Fin m → ℝ) (u : Fin m → Fin p → ℝ)
    (b : ℝ) (g : Fin p → ℝ) : ∑ i, sample a u b i g = 1 := by
  unfold sample Z
  rw [← sum_div]
  exact div_self (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne'

theorem sample_box [Nonempty (Fin m)] (A B τ b ε : ℝ) (g : Fin p → ℝ) (C : Code p m)
    (z : (Fin p → ℝ) × (Fin p → ℝ)) : sampleFail A B τ b ε g C z ∈ Icc (0:ℝ) 1 := by
  let w := sample (bias A g C) (bulkField τ C) b
  have hw (i y) : 0 ≤ w i y := div_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split; exact mul_nonneg (hw i _) (hw j _); exact le_rfl
  · refine le_trans (b := ∑ i, ∑ j, w i z.1 * w j z.2)
      (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ?_
    · split; exact le_rfl; exact mul_nonneg (hw i _) (hw j _)
    unfold w
    simp_rw [← mul_sum,sample_sum,mul_one]
    exact (sample_sum ..).le

theorem sample_meas (A B τ b ε : ℝ) (g : Fin p → ℝ) (C : Code p m) :
    Measurable (sampleFail A B τ b ε g C) := by
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases h : i = j ∨ 3*ε < |gR0 C i j-(√B)^2|
  · simp only [h,ite_true,sample,Z,field,dotProduct]
    fun_prop
  simp [h]

/-- Complement of joint success. The two samples use distinct cascade leaves.
The success event requires different indices and both overlaps within tolerance. -/
def blockError (α k β A B τ ε : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  let ν := markLaw α k β A B τ x g C
  1 - ∫ z, (if |rawCos B x (z.1.1,z.2.1)-A| < ε then (1:ℝ) else 0) *
    (1 - sampleFail A B τ (β*√α) (ε/3) g C (z.1.2,z.2.2)) ∂ν.prod ν

theorem block_formula [Nonempty (Fin m)] {α k β : ℝ} (ha : 0 < α) (hk : 0 < k) (hb : k < β)
    (A B τ ε : ℝ) (x : Fin n → ℝ) (g : Fin p → ℝ) (C : Code p m) :
    blockError α k β A B τ ε x g C =
      1 - (1-rawFail k A B ε x)*(1-outerFail A B τ (k*√α) (β*√α) (ε/3) g C) := by
  let μ := rawLaw k B x
  let ν := tilt (bias A g C) (bulkField τ C) (β*√α) (k*√α)
  have hk' := mul_pos hk (sqrt_pos.mpr ha)
  have hb' := mul_lt_mul_of_pos_right hb (sqrt_pos.mpr ha)
  have : IsProbabilityMeasure μ := raw_prob hk B x
  have : IsProbabilityMeasure ν := tilt_probability _ _ hb' (hk'.trans hb')
  let E := {z | ε ≤ |rawCos B x z-A|}
  have hm : MeasurableSet E := measurableSet_le measurable_const ((raw_meas B x).sub measurable_const).abs
  let F := sampleFail A B τ (β*√α) (ε/3) g C
  have hf : Measurable F := sample_meas ..
  have hu (z) : F z ∈ Icc (0:ℝ) 1 := sample_box ..
  have h := pair_prod (μ := μ) (ν := ν) (measurable_const.indicator hm.compl)
    (measurable_const.sub hf) (fun z => by rw [Set.indicator]; split <;> simp)
    (fun z => ⟨sub_nonneg.mpr (hu z).2,sub_le_self _ (hu z).1⟩)
    (f := Eᶜ.indicator (fun _ => (1:ℝ))) (g := fun z => 1-F z)
  rw [integral_indicator_const _ hm.compl,measureReal_compl hm,
    integral_sub (integrable_const _) (int_unit hf hu),integral_const,probReal_univ,probReal_univ,one_smul,
    smul_eq_mul,mul_one,show (∫ z,F z ∂ν.prod ν) = _ from raw_sample hk' hb' A B τ (ε/3) g C] at h
  unfold blockError
  apply congrArg (fun r : ℝ => 1-r)
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  simp only [E,Set.indicator,mem_compl_iff,Set.mem_ofPred_eq,not_le,F]
end GaussianComparison.Limit.Replica
