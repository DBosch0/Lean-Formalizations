import GaussianComparison.Static.RandomLandscape
import GaussianComparison.Static.SpacingDensity

/-! Averaging the two crossing formulas over independent landscapes. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nontrivial IR] {N : ℕ}
local notation "γ" => gaussPi (N + 1)
variable {A B : Matrix (IL × IR) (Fin (N+1)) ℝ}
variable {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ]
variable (P : IL × IR → IL × IR → ℝ) (nd : NonDegen A B)

private lemma density_sm {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {M : X → Matrix (IL × IR) (IL × IR) ℝ} (hM : Continuous M)
    {f H : X → IL × IR → ℝ} (hf : Continuous f) (hH : Continuous H) :
    Measurable fun z => gaussDens (M z) (f z) (H z) := by
  have hi : ∀ i j, Measurable fun z => (M z)⁻¹ i j := by
    intro i j
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hM.matrix_det.measurable.inv.mul (by fun_prop)
  have he : ∀ i, Measurable fun z => (H z - f z) i := fun i =>
    (measurable_pi_apply i).comp (hH.sub hf).measurable
  unfold gaussDens
  refine (measurable_const.mul (hM.matrix_det.measurable.pow measurable_const)).mul
    (Measurable.exp (measurable_const.mul ?_))
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_fun_sum _ fun i _ => (he i).mul
    (Finset.measurable_fun_sum _ fun j _ => (hi i j).mul (he j))

lemma crossing_sm :
    StronglyMeasurable (Function.uncurry (crossingJ P A B)) := by
  unfold Function.uncurry crossingJ
  apply Measurable.stronglyMeasurable
  refine Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => ?_
  by_cases h : x.2 ≠ y.2
  · simp only [dite_eq_left h]
    refine measurable_const.mul ?_
    change Measurable fun z : (IL × IR → ℝ) × ℝ => crossingPair ((√z.2 • A + √(1-z.2) • B) * (√z.2 • A + √(1-z.2) • B)ᵀ) z.1 x y (fun he => h (congrArg Prod.snd he))
    unfold crossingPair
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    let W := {i : IL × IR // i ≠ y} → ℝ
    let Z := ((IL × IR → ℝ) × ℝ) × W
    have e : x ≠ y := fun he => h (congrArg Prod.snd he)
    have hc : Continuous (fun z : Z => ins y z.2 (z.2 ⟨x,e⟩)) := by
      dsimp only [Z, W]
      apply continuous_pi
      intro i
      unfold ins
      split_ifs <;> fun_prop
    have hs : Continuous (fun z : Z => √z.1.2 • A + √(1-z.1.2) • B) := by dsimp only [Z,W]; fun_prop
    exact ((density_sm (hs.matrix_mul hs.matrix_transpose) continuous_fst.fst hc).indicator
      ((isOpen_tieSet x y e).measurableSet.preimage measurable_snd)).stronglyMeasurable
  · simp [h]

def spacingBound (A B : Matrix (IL × IR) (Fin (N+1)) ℝ) (t : ℝ) :=
  let M := √t • A + √(1-t) • B
  ∑ x, ∑ y ∈ univ.erase x, 2 / √(2 * π * ((M*Mᵀ) x x + (M*Mᵀ) y y - 2*(M*Mᵀ) x y))

include nd
private lemma tie_bound {t h : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hh : 0 < h) (f : IL × IR → ℝ) :
    ‖tieRatio f P A B t h‖ ≤ (∑ x, ∑ y, |P x y|) * spacingBound A B t := by
  have hp : ∀ x y, |P x y| ≤ ∑ a, ∑ b, |P a b| := fun x y =>
    (single_le_sum (f := fun b => |P x b|) (fun _ _ => abs_nonneg _) (mem_univ y)).trans
      (single_le_sum (f := fun a => ∑ b, |P a b|) (fun _ _ => by positivity) (mem_univ x))
  rw [Real.norm_eq_abs]
  exact (abs_tieRatio_le f hp t hh).trans (mul_le_mul_of_nonneg_left
    ((inv_mul_le_iff₀ hh).mpr (spacing_small_le f nd ht hh)) (by positivity))

private lemma tie_sm {t h : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (hh : 0 < h) :
    Measurable fun f => tieRatio f P A B t h := by
  simp_rw [fun f => tieRatio_density P A B f ht.1.le ht.2.le (nd t ht) h hh]
  refine Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ => ?_
  by_cases e : x.2 ≠ y.2
  · simp only [dite_eq_left e]
    apply measurable_const.mul
    apply measurable_const.mul
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact ((density_sm continuous_const continuous_fst continuous_snd).mul
      ((measurable_const.indicator (isOpen_openTie x y h).measurableSet).comp measurable_snd)).stronglyMeasurable
  · simp [e]

theorem random_tie_limit {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun h => ∫ f, tieRatio f P A B t h ∂μ) (𝓝[>] 0) (𝓝 (∫ f, crossingJ P A B f t ∂μ)) := by
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _ => (∑ x, ∑ y, |P x y|) * spacingBound A B t)
    (Eventually.mono (eventually_mem_nhdsWithin) fun _ hh => (tie_sm P nd ht hh).aestronglyMeasurable)
    (Eventually.mono (eventually_mem_nhdsWithin) fun _ hh => ae_of_all _ (tie_bound P nd ht hh))
    (integrable_const _) (ae_of_all _ fun f => tendsto_tieRatio P A B f ht.1.le ht.2.le (nd t ht))

lemma j_bound {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (f : IL × IR → ℝ) :
    ‖crossingJ P A B f t‖ ≤ (∑ x, ∑ y, |P x y|) * spacingBound A B t :=
  le_of_tendsto (tendsto_tieRatio P A B f ht.1.le ht.2.le (nd t ht)).norm
    (Eventually.mono eventually_mem_nhdsWithin fun _ hh => tie_bound P nd ht hh f)

theorem random_conditional_tie {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let d := ∫ f, crossingJ (fun _ _ => 1) A B f t ∂μ
    let j := ∫ f, crossingJ P A B f t ∂μ
    0 < d ∧ Tendsto (fun h => ∫ f, tieRatio f (fun _ _ => 1) A B t h ∂μ) (𝓝[>] 0) (𝓝 d) ∧
    Tendsto (fun h => (∫ f, tieRatio f P A B t h ∂μ) /
      ∫ f, tieRatio f (fun _ _ => 1) A B t h ∂μ) (𝓝[>] 0) (𝓝 (j / d)) ∧ j = d * (j / d) := by
  let U : IL × IR → IL × IR → ℝ := fun _ _ => 1
  have hi : Integrable (fun f => crossingJ U A B f t) μ :=
    Integrable.of_bound ((crossing_sm U).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable _ (ae_of_all _ (j_bound U nd ht))
  have hd : 0 < ∫ f, crossingJ U A B f t ∂μ := by
    refine (integral_pos_iff_support_of_nonneg (fun f => (spacing_density_pos f nd ht).le) hi).mpr ?_
    have he : Function.support (fun f => crossingJ U A B f t) = Set.univ :=
      Set.eq_univ_of_forall fun f => (spacing_density_pos f nd ht).ne'
    rw [he,measure_univ]
    exact one_pos
  exact ⟨hd, random_tie_limit U nd ht,
    (random_tie_limit P nd ht).div (random_tie_limit U nd ht) hd.ne', (mul_div_cancel₀ _ hd.ne').symm⟩

private lemma spacing_cont : ContinuousOn (spacingBound A B) (Set.Ioo 0 1) := by
  unfold spacingBound
  refine continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun y hy => ?_
  have hxx := (mem_erase.mp hy).1.symm
  have hM : Continuous (fun t : ℝ => √t • A + √(1-t) • B) := by fun_prop
  refine continuousOn_const.div (Continuous.continuousOn (by fun_prop)) ?_
  intro t ht
  let M := √t • A + √(1-t) • B
  have hw : (Pi.single x 1 - Pi.single y 1 : IL × IR → ℝ) ≠ 0 := fun h0 => by
    have := congrFun h0 x; simp [hxx] at this
  have hq := (posDef_iff_dotProduct_mulVec.1 (nd t ht)).2 hw
  have hsym : (M * Mᵀ) y x = (M * Mᵀ) x y := by
    simp only [Matrix.mul_apply, transpose_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e : star (Pi.single x 1 - Pi.single y 1 : IL × IR → ℝ) ⬝ᵥ ((M * Mᵀ) *ᵥ (Pi.single x 1 - Pi.single y 1)) =
      (M * Mᵀ) x x + (M * Mᵀ) y y - 2 * (M * Mᵀ) x y := by
    simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single_one, single_dotProduct,
      one_mul, col_apply]
    rw [hsym]; ring
  rw [e] at hq
  exact (Real.sqrt_pos.mpr (mul_pos (by positivity) hq)).ne'

omit nd in
lemma invRootMix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a + b) :
    IntegrableOn (fun t => 2 / √(2 * π * (t*a + (1-t)*b))) (Set.Ioo (0:ℝ) 1) := by
  have hi : IntegrableOn (fun t : ℝ => (√t)⁻¹) (Set.Ioo (0:ℝ) 1) := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1/2:ℝ)) zero_lt_one).mpr (by norm_num)
    refine h.congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
  have hr : IntegrableOn (fun t : ℝ => (√(1-t))⁻¹) (Set.Ioo (0:ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    simpa using (hi.comp_sub_left 1).symm
  have hm : Measurable (fun t : ℝ => 2 / √(2 * π * (t*a + (1-t)*b))) := by fun_prop
  by_cases h : 0 < a
  · refine Integrable.mono' (hi.const_mul (2 / √(2*π*a))) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change ‖(2 : ℝ) / √(2*π*(t*a+(1-t)*b))‖ ≤ (2 / √(2*π*a)) * (√(t))⁻¹
    have ht0 := ht.1
    have ht1 := sub_pos.mpr ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_div]
    rw [← Real.sqrt_mul (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply Real.sqrt_le_sqrt
    rw [mul_assoc (2*π)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ht1.le hb]) (by positivity)
  · have h' : 0 < b := by linarith
    refine Integrable.mono' (hr.const_mul (2 / √(2*π*b))) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change ‖(2 : ℝ) / √(2*π*(t*a+(1-t)*b))‖ ≤ (2 / √(2*π*b)) * (√(1-t))⁻¹
    have ht0 := ht.1
    have ht1 := sub_pos.mpr ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_div]
    rw [← Real.sqrt_mul (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply Real.sqrt_le_sqrt
    rw [mul_assoc (2*π)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ht0.le ha]) (by positivity)
private lemma spacing_int (hAB : A * Bᵀ = 0) :
    IntegrableOn (spacingBound A B) (Set.Ioo (0:ℝ) 1) := by
  unfold spacingBound
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y hy => ?_
  let v := fun M : Matrix (IL × IR) (Fin (N+1)) ℝ =>
    (M*Mᵀ) x x + (M*Mᵀ) y y - 2*(M*Mᵀ) x y
  have hv (M : Matrix (IL × IR) (Fin (N+1)) ℝ) : 0 ≤ v M := by
    have he : v M = ∑ j, (M x j - M y j)^2 := by
      simp only [v, Matrix.mul_apply, transpose_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [he]; positivity
  have e (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      v (√t • A + √(1-t) • B) = t*v A + (1-t)*v B := by
    have hBA : B * Aᵀ = 0 := by simpa using congrArg Matrix.transpose hAB
    simp only [v, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hAB, hBA, smul_zero, zero_add, add_zero, smul_smul, Real.mul_self_sqrt ht.1.le,
      Real.mul_self_sqrt (sub_nonneg.mpr ht.2.le), Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hp : 0 < v A + v B := by
    let t : ℝ := 1/2
    have ht : t ∈ Set.Ioo (0:ℝ) 1 := by unfold t; constructor <;> norm_num
    have hxx := (mem_erase.mp hy).1.symm
    let M := √t • A + √(1-t) • B
    have hw : (Pi.single x 1 - Pi.single y 1 : IL × IR → ℝ) ≠ 0 := fun h0 => by
      have := congrFun h0 x; simp [hxx] at this
    have hq := (posDef_iff_dotProduct_mulVec.1 (nd t ht)).2 hw
    have hsym : (M * Mᵀ) y x = (M * Mᵀ) x y := by
      simp only [Matrix.mul_apply, transpose_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have eq : star (Pi.single x 1 - Pi.single y 1 : IL × IR → ℝ) ⬝ᵥ ((M * Mᵀ) *ᵥ (Pi.single x 1 - Pi.single y 1)) = v M := by
      simp only [v,star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single_one, single_dotProduct,
        one_mul, col_apply]
      rw [hsym]; ring
    rw [eq, show v M = _ from e t ht] at hq
    unfold t at hq; linarith
  refine (invRootMix (hv A) (hv B) hp).congr_fun ?_ measurableSet_Ioo
  intro t ht
  dsimp only; rw [← e t ht]

theorem spacing_density_integrable (hAB : A * Bᵀ = 0) :
    IntegrableOn (fun t => ∫ f, crossingJ (fun _ _ => 1) A B f t ∂μ) (Set.Ioo (0:ℝ) 1) := by
  let U : IL × IR → IL × IR → ℝ := fun _ _ => 1
  refine Integrable.mono' ((spacing_int nd hAB).const_mul (∑ x, ∑ y, |U x y|))
    (crossing_sm U).integral_prod_left.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_integral_le_of_norm_le_const (ae_of_all μ (j_bound U nd ht)) |>.trans (by simp)

variable (hf : Integrable id μ)
include hf
omit nd in
private lemma value_int (A B : Matrix (IL × IR) (Fin (N+1)) ℝ) (t : ℝ) :
    Integrable (fun f => ∫ g, Vmm (Ht A B f t g) ∂γ) μ := by
  simp_rw [Ht_eq]
  exact (random_value_int _ hf).integral_prod_left

variable (hAB : A * Bᵀ = 0) (n c : ℝ)
    (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c)
    (hP : ∀ x y, x.2 = y.2 → P x y = 0)
include hAB hD hP
theorem random_crossing_interval {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    (∫ f, ∫ g, Vmm (Ht A B f b g) ∂γ ∂μ) - (∫ f, ∫ g, Vmm (Ht A B f a g) ∂γ ∂μ) =
      n/2 * ∫ t in a..b, ∫ f, crossingJ P A B f t ∂μ := by
  have hs : Set.Icc a b ⊆ Set.Ioo (0:ℝ) 1 := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) ((spacing_cont nd).mono hs)
  have hi : Integrable (Function.uncurry (crossingJ P A B)) (μ.prod (volume.restrict (Set.Ioc a b))) := by
    refine Integrable.of_bound (crossing_sm P).aestronglyMeasurable
      ((∑ x, ∑ y, |P x y|) * spacingBound A B u) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := volume.restrict (Set.Ioc a b))).ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    have ht : z.2 ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hz
    exact (j_bound P nd (hs ht) z.1).trans (mul_le_mul_of_nonneg_left (hu ht) (by positivity))
  rw [intervalIntegral.integral_of_le hab, ← integral_integral_swap hi, ← integral_const_mul,
    ← integral_sub (value_int hf A B b) (value_int hf A B a)]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  dsimp only
  rw [crossing_on_Icc A B f hAB n c P hD hP ha.le hb.le hab (fun t ht => nd t (hs ht)),
    intervalIntegral.integral_of_le hab]

omit nd hAB hD hP in
lemma random_value_cont (A B : Matrix (IL × IR) (Fin (N+1)) ℝ) :
    ContinuousOn (fun t => ∫ f, ∫ g, Vmm (Ht A B f t g) ∂γ ∂μ) (Set.Icc (0:ℝ) 1) := by
  let v := fun t f => ∫ g, Vmm (Ht A B f t g) ∂γ
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_EVmm (A := A) (B := B) 0)
  intro t ht
  refine tendsto_integral_filter_of_dominated_convergence (fun f => C + ‖f‖)
    (Eventually.of_forall fun s => (value_int hf A B s).1) ?_
    ((integrable_const C).add hf.norm)
    (ae_of_all _ fun f => continuous_EVmm f t ht)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  refine ae_of_all _ fun f => ?_
  have hi : ∀ f, Integrable (fun g => Vmm (Ht A B f s g)) γ := by
    intro f
    simp_rw [Ht_eq]
    exact integrable_Vmm f zero_lt_one zero_lt_one _
  have hb : ‖v s f - v s 0‖ ≤ ‖f‖ := by
    unfold v
    rw [← integral_sub (hi f) (hi 0)]
    refine (norm_integral_le_of_norm_le_const (C := ‖f‖) (ae_of_all _ fun g => ?_)).trans (by simp)
    simp only [Ht, add_zero, Real.norm_eq_abs]
    refine (abs_Vmm_sub_le _ _).trans (sup'_le _ _ fun i _ => ?_)
    simpa using norm_le_pi_norm f i
  exact (norm_le_norm_sub_add (v s f) (v s 0)).trans
    ((add_le_add hb (hC s hs)).trans_eq (add_comm _ _))

theorem random_crossing :
    Tendsto (fun q : ℝ × ℝ => n / 2 * ∫ t in q.1..q.2, ∫ f, crossingJ P A B f t ∂μ)
      (𝓝[>] 0 ×ˢ 𝓝[<] 1) (𝓝 ((∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ) -
        (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ))) := by
  have hc := random_value_cont hf A B
  have h1 := (hc 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
    (show 𝓝[<] (1:ℝ) ≤ 𝓝[Set.Icc 0 1] 1 from le_inf nhdsWithin_le_nhds
      (Filter.le_principal_iff.2 (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ hx => ⟨hx.1.le, hx.2.le⟩)))
  have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[Set.Icc 0 1] 0 from le_inf nhdsWithin_le_nhds
      (Filter.le_principal_iff.2 (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hx => ⟨hx.1.le, hx.2.le⟩)))
  simp only [show ∀ f g, Ht A B f 1 g = A *ᵥ g + f from fun f g => by simp [Ht]] at h1
  simp only [show ∀ f g, Ht A B f 0 g = B *ᵥ g + f from fun f g => by simp [Ht]] at h0
  refine ((h1.comp tendsto_snd).sub (h0.comp tendsto_fst)).congr' ?_
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] 1, q.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ q.2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT (by norm_num)) (Ioo_mem_nhdsLT (by norm_num))
  filter_upwards [hev] with q ⟨ha,hb⟩
  exact random_crossing_interval P nd hf hAB n c hD hP ha.1 hb.2 (ha.2.trans hb.1).le

/-- The spacing criterion with the unconditional density. -/
theorem random_spacing (hn : 0 < n) {S : ℝ} (hb : ∀ x y, |P x y| ≤ S) :
    |(∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ)/n - (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ)/n| ≤
      S/2 * ∫ t in Set.Ioo (0:ℝ) 1, ∫ f, crossingJ (fun _ _ => 1) A B f t ∂μ := by
  let U : IL × IR → IL × IR → ℝ := fun _ _ => 1
  have hi := spacing_density_integrable (μ := μ) nd hAB
  let ρ := fun t => ∫ f, crossingJ U A B f t ∂μ
  have hs : 0 ≤ S := (abs_nonneg _).trans (hb (Classical.arbitrary _) (Classical.arbitrary _))
  have hj : ∀ t ∈ Set.Ioo (0:ℝ) 1, |∫ f, crossingJ P A B f t ∂μ| ≤ S * ρ t := by
    intro t ht
    have hu : Integrable (fun f => crossingJ U A B f t) μ :=
      Integrable.of_bound ((crossing_sm U).comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable _ (ae_of_all _ (j_bound U nd ht))
    unfold ρ
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (hu.const_mul S) (ae_of_all _ fun f => ?_))
    simp only [crossingJ,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
    by_cases h : x.2 ≠ y.2
    · simp only [dite_eq_left h,U,one_mul,abs_mul]
      have hp : 0 ≤ crossingPair ((√t • A + √(1-t) • B) * (√t • A + √(1-t) • B)ᵀ)
          f x y (fun he => h (congrArg Prod.snd he)) :=
        integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => gaussDens_nonneg (nd t ht) _ _) _
      rw [abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (hb x y) hp
    · simp [h]
  have hl := random_crossing (μ := μ) P nd hf hAB n c hD hP
  rw [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine le_of_tendsto hl.abs ?_
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[<] 1, q.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ q.2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT (by norm_num)) (Ioo_mem_nhdsLT (by norm_num))
  filter_upwards [hev] with q ⟨ha,hb'⟩
  have hab := (ha.2.trans hb'.1).le
  have sub : Set.Ioc q.1 q.2 ⊆ Set.Ioo (0:ℝ) 1 := fun _ ht => ⟨ha.1.trans ht.1,ht.2.trans_lt hb'.2⟩
  have ht : IntervalIntegrable ρ volume q.1 q.2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.mono_set sub)
  rw [abs_mul,abs_of_pos (show 0 < n/2 by positivity)]
  have he : |∫ t in q.1..q.2, ∫ f, crossingJ P A B f t ∂μ| ≤ ∫ t in q.1..q.2, S * ρ t := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun t h => by rw [Real.norm_eq_abs]; exact hj t (sub h)) (ht.const_mul S)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (f := ρ) hab] at he
  have hsub : (∫ t in Set.Ioc q.1 q.2, ρ t) ≤ ∫ t in Set.Ioo (0:ℝ) 1, ρ t :=
    setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun _ ht => (random_conditional_tie (μ := μ) U nd ht).1.le)) (ae_of_all _ fun _ hx => sub hx)
  exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hsub hs))
    (show 0 ≤ n/2 by positivity)).trans_eq (by unfold ρ U; ring)

omit nd hAB hD hP in
lemma jitter_shift {C : Matrix (IL × IR) (Fin (N+1)) ℝ} (hC : C*Cᵀ = 1) :
    Tendsto (fun η : ℝ => ∫ f, ∫ g, Vmm ((A + η • C) *ᵥ g + f) ∂γ ∂μ) (𝓝[>] 0)
      (𝓝 (∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ)) := by
  let L := √(2 * log (2 * Fintype.card (IL × IR)))
  have ht : Tendsto (fun η : ℝ => η * L) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hid.mul_const L
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [eventually_mem_nhdsWithin] with η hη
  rw [← integral_sub (random_value_int _ hf).integral_prod_left (random_value_int _ hf).integral_prod_left]
  refine (norm_integral_le_of_norm_le_const (C := η*L) (ae_of_all _ fun f => ?_)).trans (by simp)
  dsimp only
  rw [← integral_sub (integrable_Vmm f zero_lt_one zero_lt_one _) (integrable_Vmm f zero_lt_one zero_lt_one _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := jitter_value_le hC (le_of_lt hη) (fun g => A *ᵥ g + f)
  simpa only [Real.norm_eq_abs,add_mulVec,smul_mulVec,add_right_comm (A *ᵥ _) f,L] using h

/- Two independent copies of the jitter give covariance η² I at every time,
preserve the covariance difference and keep the endpoints independent. -/
omit nd in
theorem random_crossing_jitter {C D : Matrix (IL × IR) (Fin (N+1)) ℝ}
    (hC : C*Cᵀ = 1) (hD' : D*Dᵀ = 1) (hCD : C*Dᵀ = 0)
    (hAC : A*Cᵀ = 0) (hBC : B*Cᵀ = 0) (hAD : A*Dᵀ = 0) (hBD : B*Dᵀ = 0) :
    ∃ J : ℝ → ℝ → ℝ, ∃ V : ℝ → ℝ,
      (∀ η > 0, (∀ t ∈ Set.Ioo (0:ℝ) 1, Tendsto
        (fun h => ∫ f, tieRatio f P (A + η • C) (B + η • D) t h ∂μ) (𝓝[>] 0) (𝓝 (J η t))) ∧
        Tendsto (fun q : ℝ × ℝ => n/2 * ∫ t in q.1..q.2, J η t) (𝓝[>] 0 ×ˢ 𝓝[<] 1) (𝓝 (V η))) ∧
      Tendsto V (𝓝[>] 0) (𝓝 ((∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ) -
        (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ))) := by
  refine ⟨fun η t => ∫ f, crossingJ P (A+η • C) (B+η • D) f t ∂μ, _, ?_,
    (jitter_shift (A := A) hf hC).sub (jitter_shift (A := B) hf hD')⟩
  intro η hη
  have tr : ∀ X Y : Matrix (IL × IR) (Fin (N+1)) ℝ, X*Yᵀ = 0 → Y*Xᵀ = 0 := by
    intro X Y e
    simpa using congrArg Matrix.transpose e
  have hab : (A+η • C)*(B+η • D)ᵀ = 0 := by
    simp [Matrix.add_mul,Matrix.mul_add,hAB,hAD,tr _ _ hBC,hCD]
  have cov : ∀ X Y : Matrix (IL × IR) (Fin (N+1)) ℝ, X*Yᵀ = 0 → Y*Yᵀ = 1 →
      (X+η • Y)*(X+η • Y)ᵀ = X*Xᵀ + (η^2) • 1 := by
    intro X Y e h
    simp [Matrix.add_mul,Matrix.mul_add,e,tr _ _ e,h,smul_smul,sq]
  have hd : NonDegen (A+η • C) (B+η • D) := by
    intro t ht
    let X := √t • A + √(1-t) • B
    let Y := √t • C + √(1-t) • D
    have e : X*Yᵀ = 0 := by simp [X,Y,Matrix.add_mul,Matrix.mul_add,hAC,hBC,hAD,hBD]
    have h : Y*Yᵀ = 1 := by
      simp only [Y,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
        hC,hD',hCD,tr _ _ hCD,smul_zero,add_zero,zero_add,smul_smul,mul_self_sqrt ht.1.le,
        mul_self_sqrt (sub_nonneg.mpr ht.2.le), ← add_smul,add_sub_cancel,one_smul]
    have eq : √t • (A+η • C) + √(1-t) • (B+η • D) = X+η • Y := by
      simp only [X,Y,smul_add,smul_comm η,add_add_add_comm]
    rw [eq,cov X Y e h]
    have hp : (X*Xᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X
    have hd := (PosDef.one (n := IL × IR) (R := ℝ)).smul (sq_pos_of_pos hη)
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hp.isHermitian.add hd.isHermitian, fun w hw => ?_⟩
    rw [add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hp.dotProduct_mulVec_nonneg w) ((posDef_iff_dotProduct_mulVec.1 hd).2 hw)
  refine ⟨fun _ ht => random_tie_limit P hd ht,random_crossing P hd hf hab n c ?_ hP⟩
  intro x y
  rw [cov A C hAC hC,cov B D hBD hD',add_sub_add_right_eq_sub]
  exact hD x y
end GaussianComparison.Static
