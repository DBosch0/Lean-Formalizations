/-
Paper V, tools for `lem:functionals` (b) and the cavity lemmas: the interpolation bound of `GibbsInterp.lean` for a finite
measure on a countable set, with fields built from an infinite family of standard Gaussians (finitely many at each point).

`interp_inf`: for two fields with covariances `K_a`, `K_b` and no common Gaussians, `|φ| ≤ M` and `s` replicas,
`|E⟨φ⟩_b − E⟨φ⟩_a| ≤ 2s(s+1)M ∫₀^{π/2} E⟨|K_b − K_a|(x¹,x²)⟩_t dt`, where `⟨·⟩_t` is the Gibbs measure
`μ₀.tilted (cos t U_a + sin t U_b − ½ Var)`. Proof: restrict `μ₀` to finite sets and pass to the limit.
-/
import GaussianComparison.Cascade.GibbsInterp
import GaussianComparison.Cascade.Cavity

open Finset Real MeasureTheory Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.GI

section Trunc

variable {C : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]

lemma meas_all {X : Type*} [MeasurableSpace X] (f : C → X) : Measurable f := measurable_of_countable f

/-- The finite Gibbs average is the average for the Gibbs measure conditioned on the finite set. -/
lemma Av_eq_set [DecidableEq C] (μ₀ : Measure C) [IsFiniteMeasure μ₀] {h : C → ℝ} (hi : Integrable (fun c => exp (h c)) μ₀)
    (hZ : 0 < ∫ c, exp (h c) ∂μ₀) (F : Finset C) {s : ℕ} (φ : (Fin s → C) → ℝ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    Av (C := F) (fun c => μ₀.real {(c : C)}) s (fun x => φ fun i => x i) (fun c => h c) =
      ((μ₀.tilted h).real F ^ s)⁻¹ * ∫ x in Set.pi Set.univ fun _ => (F : Set C), φ x
        ∂Measure.pi fun _ : Fin s => μ₀.tilted h := by
  have hne : NeZero μ₀ := ⟨fun h0 => by rw [h0, integral_zero_measure] at hZ; exact lt_irrefl 0 hZ⟩
  have hP : IsProbabilityMeasure (μ₀.tilted h) := isProbabilityMeasure_tilted hi
  set G := μ₀.tilted h
  set Z := ∫ c, exp (h c) ∂μ₀
  have hG : ∀ c, G.real {c} = μ₀.real {c} * exp (h c) / Z := fun c => by
    have h1 : G.real {c} = ∫ x in ({c} : Set C), 1 ∂G := by simp [Measure.real]
    rw [h1, setIntegral_tilted' _ _ (measurableSet_singleton c), integral_singleton]
    simp [Z]; ring
  have hGF : G.real F = ∑ c : F, G.real {(c : C)} := by
    rw [← sum_measureReal_singleton, Finset.sum_coe_sort F fun c => G.real {c}]
  have hZF : Zw (C := F) (fun c => μ₀.real {(c : C)}) (fun c => h c) = Z * G.real F := by
    rw [hGF, Finset.mul_sum]; unfold Zw
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hG]; field_simp
  have hpr : ∀ c : F, pr (C := F) (fun c => μ₀.real {(c : C)}) (fun c => h c) c = (G.real F)⁻¹ * G.real {(c : C)} :=
    fun c => by
      unfold pr; rw [hZF, hG]
      by_cases hF : G.real F = 0
      · simp [hF]
      · field_simp
  have hpi : (Set.pi Set.univ fun _ : Fin s => (F : Set C)) = ((Fintype.piFinset fun _ : Fin s => F : Finset (Fin s → C)) : Set (Fin s → C)) := by
    ext x; simp
  have hint : IntegrableOn φ ((Fintype.piFinset fun _ : Fin s => F : Finset (Fin s → C)) : Set (Fin s → C))
      (Measure.pi fun _ : Fin s => G) :=
    ((integrable_const M).mono' (measurable_of_countable φ).aestronglyMeasurable (Eventually.of_forall hM)).integrableOn
  rw [hpi, setIntegral_finset _ hint, Finset.mul_sum]
  unfold Av
  simp_rw [hpr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_bij (fun x _ i => (x i : C)) (fun x _ => by simp) (fun x _ y _ hxy => ?_) (fun y hy => ?_) fun x _ => ?_
  · funext i; exact Subtype.ext (congrFun hxy i)
  · exact ⟨fun i => ⟨y i, (Fintype.mem_piFinset.1 hy) i⟩, mem_univ _, rfl⟩
  · have : (Measure.pi fun _ : Fin s => G).real {fun i => (x i : C)} = ∏ i, G.real {(x i : C)} := by
      simp only [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rw [this, inv_pow, smul_eq_mul]; ring

/-- Conditioning on finite sets that exhaust `C`. -/
lemma cond_tendsto (G : Measure C) [IsProbabilityMeasure G] {F : ℕ → Finset C} (hF : Monotone F) (hFu : ∀ c, ∃ N, c ∈ F N)
    {s : ℕ} (φ : (Fin s → C) → ℝ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    Tendsto (fun N => (G.real (F N) ^ s)⁻¹ * ∫ x in Set.pi Set.univ fun _ => (F N : Set C), φ x
        ∂Measure.pi fun _ : Fin s => G) atTop (𝓝 (∫ x, φ x ∂Measure.pi fun _ : Fin s => G)) := by
  have hU : ⋃ N, (F N : Set C) = Set.univ := Set.eq_univ_of_forall fun c => by simpa using hFu c
  have hFm : Monotone fun N => (F N : Set C) := fun a b hab => Finset.coe_subset.2 (hF hab)
  have h1 : Tendsto (fun N => G.real (F N)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := G) hFm
    rw [hU, measure_univ] at this
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
  have h2 : Tendsto (fun N => ∫ x in Set.pi Set.univ fun _ => (F N : Set C), φ x ∂Measure.pi fun _ : Fin s => G) atTop
      (𝓝 (∫ x, φ x ∂Measure.pi fun _ : Fin s => G)) := by
    have hU' : ⋃ N, (Set.pi Set.univ fun _ : Fin s => (F N : Set C)) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      choose N hN using fun i => hFu (x i)
      refine Set.mem_iUnion.2 ⟨∑ i, N i, fun i _ => hF (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) (hN i)⟩
    have := tendsto_setIntegral_of_monotone (μ := Measure.pi fun _ : Fin s => G) (f := φ)
      (s := fun N => Set.pi Set.univ fun _ : Fin s => (F N : Set C)) (fun N => (Set.to_countable _).measurableSet)
      (fun a b hab => Set.pi_mono fun i _ => hFm hab) (by
        rw [hU']
        exact ((integrable_const M).mono' (measurable_of_countable φ).aestronglyMeasurable
          (Eventually.of_forall hM)).integrableOn)
    rwa [hU', Measure.restrict_univ] at this
  have h3 := ((h1.pow s).inv₀ (by simp)).mul h2
  simpa using h3

end Trunc

/-! ### The infinite field -/

section Inf

variable {C J : Type} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
  (S : C → Finset J) (a b : C → J → ℝ)

/-- The interpolating exponent. -/
def HS (t : ℝ) (ξ : J → ℝ) (c : C) : ℝ := ∑ j ∈ S c, ξ j * cf a b t c j - 1 / 2 * ∑ j ∈ S c, cf a b t c j ^ 2

/-- The covariance of the field with coefficients `a`. -/
def Kc (a : C → J → ℝ) (c c' : C) : ℝ := ∑ j ∈ S c, a c j * a c' j

/-- The average over `s` replicas from `μ₀.tilted (HS t ξ)`. -/
def GA (μ₀ : Measure C) (s : ℕ) (φ : (Fin s → C) → ℝ) (t : ℝ) (ξ : J → ℝ) : ℝ :=
  ∫ x, φ x ∂Measure.pi fun _ : Fin s => μ₀.tilted (HS S a b t ξ)

instance : IsProbabilityMeasure (gInf J) := by unfold gInf; infer_instance

lemma measurable_HS (t : ℝ) (c : C) : Measurable fun ξ : J → ℝ => HS S a b t ξ c := by unfold HS; fun_prop

/-- `E e^{HS} = 1`. -/
lemma lintegral_exp_HS (t : ℝ) (c : C) : ∫⁻ ξ, ENNReal.ofReal (exp (HS S a b t ξ c)) ∂gInf J = 1 := by
  classical
  set u : S c → ℝ := fun j => cf a b t c j
  have e : ∀ ξ : J → ℝ, HS S a b t ξ c = ∑ j, u j * (S c).restrict ξ j - 1 / 2 * ∑ j, u j ^ 2 := fun ξ => by
    unfold HS
    rw [← Finset.sum_coe_sort (S c) fun j => ξ j * cf a b t c j, ← Finset.sum_coe_sort (S c) fun j => cf a b t c j ^ 2]
    simp [u, mul_comm]
  have hF : Measurable fun x : S c → ℝ => ENNReal.ofReal (exp (∑ j, u j * x j - 1 / 2 * ∑ j, u j ^ 2)) := by fun_prop
  calc _ = ∫⁻ ξ, ENNReal.ofReal (exp (∑ j, u j * (S c).restrict ξ j - 1 / 2 * ∑ j, u j ^ 2)) ∂gInf J := by simp_rw [e]
    _ = ∫⁻ x, ENNReal.ofReal (exp (∑ j, u j * x j - 1 / 2 * ∑ j, u j ^ 2)) ∂((gInf J).map (S c).restrict) :=
        (lintegral_map hF (Finset.measurable_restrict _)).symm
    _ = ∫⁻ x, ENNReal.ofReal (∏ j, exp (u j * x j - u j ^ 2 / 2))
          ∂(Measure.pi fun _ : S c => ProbabilityTheory.gaussianReal 0 1) := by
        rw [gInf, Measure.infinitePi_map_restrict]
        refine lintegral_congr fun x => ?_
        rw [← Real.exp_sum]
        congr 2
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 1 := by
        have hi : ∀ j, Integrable (fun x => exp (u j * x - u j ^ 2 / 2)) (ProbabilityTheory.gaussianReal 0 1) := fun j => by
          simp_rw [sub_eq_add_neg, exp_add]
          exact (ProbabilityTheory.integrable_exp_mul_gaussianReal _).mul_const _
        have h1 : ∀ j, ∫ x, exp (u j * x - u j ^ 2 / 2) ∂ProbabilityTheory.gaussianReal 0 1 = 1 := fun j => by
          simp_rw [sub_eq_add_neg, exp_add]
          have := ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)
          have h2 := congrFun this (u j)
          simp only [ProbabilityTheory.mgf, id] at h2
          rw [integral_mul_const, h2, ← exp_add]; simp
        rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f := fun j x => exp (u j * x - u j ^ 2 / 2)) hi)
          (Eventually.of_forall fun x => Finset.prod_nonneg fun j _ => (exp_pos _).le),
          integral_fintype_prod_eq_prod (f := fun j x => exp (u j * x - u j ^ 2 / 2))]
        simp [h1]

variable (μ₀ : Measure C) [IsFiniteMeasure μ₀]

lemma ae_integrable_HS (t : ℝ) : ∀ᵐ ξ ∂gInf J, Integrable (fun c => exp (HS S a b t ξ c)) μ₀ := by
  have hm : Measurable fun p : (J → ℝ) × C => ENNReal.ofReal (exp (HS S a b t p.1 p.2)) :=
    measurable_from_prod_countable_left fun c => (measurable_HS S a b t c).exp.ennreal_ofReal
  have h1 : ∫⁻ ξ, ∫⁻ c, ENNReal.ofReal (exp (HS S a b t ξ c)) ∂μ₀ ∂gInf J < ⊤ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [lintegral_exp_HS]
    simpa using measure_lt_top μ₀ Set.univ
  filter_upwards [ae_lt_top (Measurable.lintegral_prod_right' hm) h1.ne] with ξ hξ
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (exp_pos _).le)]
  exact hξ

/-! ### Restriction to a finite set -/

section Restr

variable [DecidableEq C] [DecidableEq J] (F : Finset C)

/-- The Gaussians used on `F`. -/
abbrev JF : Type := (F.biUnion S : Finset J)

/-- The coefficients on `F`. -/
def aF (a : C → J → ℝ) (c : F) (j : JF S F) : ℝ := a c j

/-- The truncated average, as a function of all marks. -/
def AN (s : ℕ) (φ : (Fin s → C) → ℝ) (t : ℝ) (ξ : J → ℝ) : ℝ :=
  Av (C := F) (fun c => μ₀.real {(c : C)}) s (fun x => φ fun i => x i)
    (Ht (aF S F a) (aF S F b) t ((F.biUnion S).restrict ξ))

variable (ha : ∀ c, ∀ j ∉ S c, a c j = 0) (hb : ∀ c, ∀ j ∉ S c, b c j = 0)

lemma sum_JF {c : C} (hc : c ∈ F) {f : J → ℝ} (hf : ∀ j ∉ S c, f j = 0) : ∑ j : JF S F, f j = ∑ j ∈ S c, f j := by
  rw [Finset.sum_coe_sort (F.biUnion S) f]
  exact (Finset.sum_subset (Finset.subset_biUnion_of_mem S hc) fun j _ hj => hf j hj).symm

include ha hb in
lemma Ht_restr (t : ℝ) (ξ : J → ℝ) (c : F) :
    Ht (aF S F a) (aF S F b) t ((F.biUnion S).restrict ξ) c = HS S a b t ξ c := by
  have h0 : ∀ j ∉ S (c : C), cf a b t c j = 0 := fun j hj => by simp [cf, ha _ _ hj, hb _ _ hj]
  unfold Ht HS
  rw [← sum_JF S F c.2 (f := fun j => ξ j * cf a b t c j) fun j hj => by rw [h0 j hj, mul_zero],
    ← sum_JF S F c.2 (f := fun j => cf a b t c j ^ 2) fun j hj => by rw [h0 j hj]; ring]
  rfl

include ha hb in
lemma Dt_restr (orth : ∀ c c', ∑ j ∈ S c, a c j * b c' j = 0) (t : ℝ) (c c' : F) :
    Dt (aF S F a) (aF S F b) t c c' = sin t * cos t * (Kc S b c c' - Kc S a c c') := by
  have h1 : ∑ j : JF S F, a c j * b c' j = 0 := by
    rw [sum_JF S F c.2 (f := fun j => a c j * b c' j) fun j hj => by rw [ha _ _ hj, zero_mul]]; exact orth c c'
  have h2 : ∑ j : JF S F, a c' j * b c j = 0 := by
    rw [sum_JF S F c'.2 (f := fun j => a c' j * b c j) fun j hj => by rw [ha _ _ hj, zero_mul]]; exact orth c' c
  have h3 : ∑ j : JF S F, a c j * a c' j = Kc S a c c' :=
    sum_JF S F c.2 (f := fun j => a c j * a c' j) fun j hj => by rw [ha _ _ hj, zero_mul]
  have h4 : ∑ j : JF S F, b c j * b c' j = Kc S b c c' :=
    sum_JF S F c.2 (f := fun j => b c j * b c' j) fun j hj => by rw [hb _ _ hj, zero_mul]
  have e : Dt (aF S F a) (aF S F b) t c c' = -(sin t * cos t) * ∑ j : JF S F, a c j * a c' j -
      sin t ^ 2 * ∑ j : JF S F, a c j * b c' j + cos t ^ 2 * ∑ j : JF S F, a c' j * b c j +
      sin t * cos t * ∑ j : JF S F, b c j * b c' j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dcf, cf, aF]; ring
  rw [e, h1, h2, h3, h4]; ring

lemma pos_of_mem {c : C} (hc : c ∈ F) (hcp : μ₀ {c} ≠ 0) : ∃ c : F, 0 < μ₀.real {(c : C)} :=
  ⟨⟨c, hc⟩, ENNReal.toReal_pos hcp (measure_ne_top _ _)⟩

lemma measurable_AN {c : C} (hc : c ∈ F) (hcp : μ₀ {c} ≠ 0) (s : ℕ) (φ : (Fin s → C) → ℝ) (t : ℝ) :
    Measurable (AN S a b μ₀ F s φ t) :=
  (continuous_Av_ξ (aF S F a) (aF S F b) (fun _ => measureReal_nonneg) (pos_of_mem μ₀ F hc hcp) t _).measurable.comp
    (Finset.measurable_restrict _)

lemma integral_AN {c : C} (hc : c ∈ F) (hcp : μ₀ {c} ≠ 0) (s : ℕ) (φ : (Fin s → C) → ℝ) (t : ℝ) :
    ∫ ξ, AN S a b μ₀ F s φ t ξ ∂gInf J = ∫ x, Av (C := F) (fun c => μ₀.real {(c : C)}) s (fun x => φ fun i => x i)
      (Ht (aF S F a) (aF S F b) t x) ∂gaussV (E := JF S F) 1 := by
  have h1 := Measure.infinitePi_map_restrict (μ := fun _ : J => ProbabilityTheory.gaussianReal 0 1) (I := F.biUnion S)
  have h2 : gaussV (E := JF S F) 1 = (gInf J).map (F.biUnion S).restrict := by rw [gInf, h1]
  rw [h2, integral_map (Finset.measurable_restrict _).aemeasurable]
  · rfl
  · exact (continuous_Av_ξ (aF S F a) (aF S F b) (fun _ => measureReal_nonneg) (pos_of_mem μ₀ F hc hcp) t _).aestronglyMeasurable

lemma abs_AN_le {c : C} (hc : c ∈ F) (hcp : μ₀ {c} ≠ 0) {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (t : ℝ) (ξ : J → ℝ) : |AN S a b μ₀ F s φ t ξ| ≤ M :=
  abs_Av_le (fun _ => measureReal_nonneg) (pos_of_mem μ₀ F hc hcp) (fun x => hM _) _

lemma continuous_AN {c : C} (hc : c ∈ F) (hcp : μ₀ {c} ≠ 0) (s : ℕ) (φ : (Fin s → C) → ℝ) :
    Continuous fun p : ℝ × (JF S F → ℝ) => Av (C := F) (fun c => μ₀.real {(c : C)}) s (fun x => φ fun i => x i)
      (Ht (aF S F a) (aF S F b) p.1 p.2) :=
  continuous_Av (h := fun p : ℝ × (JF S F → ℝ) => Ht (aF S F a) (aF S F b) p.1 p.2)
    (φ := fun _ x => φ fun i => x i) (fun _ => measureReal_nonneg) (pos_of_mem μ₀ F hc hcp) (continuous_Ht _ _)
    fun _ => continuous_const

lemma continuous_EAN {c : C} (hc : c ∈ F) (hcp : μ₀ {c} ≠ 0) {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) : Continuous fun t => ∫ ξ, AN S a b μ₀ F s φ t ξ ∂gInf J := by
  have h1 := continuous_AN S a b μ₀ F hc hcp s φ
  have h2 : ∀ t ξ, ‖Av (C := F) (fun c => μ₀.real {(c : C)}) s (fun x => φ fun i => x i)
      (Ht (aF S F a) (aF S F b) t ξ)‖ ≤ M := fun t ξ =>
    abs_Av_le (fun _ => measureReal_nonneg) (pos_of_mem μ₀ F hc hcp) (fun x => hM _) _
  rw [funext fun t => integral_AN S a b μ₀ F hc hcp s φ t]
  exact continuous_integral_of_bdd (G := fun t x => Av (C := F) (fun c => μ₀.real {(c : C)}) s (fun x => φ fun i => x i)
      (Ht (aF S F a) (aF S F b) t x)) h1 (integrable_const M) h2

/-- The truncated bound. -/
lemma AN_bound {c : C} (hc : c ∈ F) (hcp : μ₀ {c} ≠ 0) {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |φ x| ≤ M) (ha : ∀ c, ∀ j ∉ S c, a c j = 0) (hb : ∀ c, ∀ j ∉ S c, b c j = 0)
    (orth : ∀ c c', ∑ j ∈ S c, a c j * b c' j = 0) {B : ℝ} (hB : ∀ c c', |Kc S b c c' - Kc S a c c'| ≤ B) :
    |∫ ξ, AN S a b μ₀ F s φ (π / 2) ξ ∂gInf J - ∫ ξ, AN S a b μ₀ F s φ 0 ξ ∂gInf J| ≤
      2 * s * (s + 1) * M * ∫ t in (0 : ℝ)..(π / 2),
        ∫ ξ, AN S a b μ₀ F 2 (fun x => |Kc S b (x 0) (x 1) - Kc S a (x 0) (x 1)|) t ξ ∂gInf J := by
  have hw : ∀ c : F, 0 ≤ μ₀.real {(c : C)} := fun _ => measureReal_nonneg
  have hp := pos_of_mem μ₀ F hc hcp
  have hcont := continuous_EAN S a b μ₀ F hc hcp (φ := fun x : Fin 2 → C => |Kc S b (x 0) (x 1) - Kc S a (x 0) (x 1)|)
    (M := B) fun x => by rw [abs_abs]; exact hB _ _
  have key := EAv_sub_le (aF S F a) (aF S F b) hw hp (φ := fun x => φ fun i => x i) hM0 fun x => hM _
  rw [← integral_AN S a b μ₀ F hc hcp, ← integral_AN S a b μ₀ F hc hcp] at key
  refine key.trans ?_
  rw [show 4 * (s : ℝ) * (s + 1) * M = 2 * s * (s + 1) * M * 2 by ring, mul_assoc _ (2 : ℝ),
    ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on (by positivity)
    (((continuous_EAvD _ _ hw hp).const_mul 2).intervalIntegrable _ _) (hcont.intervalIntegrable _ _) fun t _ => ?_
  rw [integral_AN S a b μ₀ F hc hcp, ← integral_const_mul]
  refine integral_mono ((integrable_Av _ _ hw hp t _).const_mul 2) (integrable_Av _ _ hw hp t _) fun ξ => ?_
  dsimp only
  rw [← Av_smul]
  refine Av_mono hw hp (fun x => ?_) _
  rw [Dt_restr S a b F ha hb orth, abs_mul]
  have h1 : |sin t * cos t| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t + cos t), sq_nonneg (sin t - cos t)]
  have h2 := abs_nonneg (Kc S b (x 0 : C) (x 1) - Kc S a (x 0 : C) (x 1))
  show 2 * (|sin t * cos t| * |Kc S b (x 0 : C) (x 1) - Kc S a (x 0 : C) (x 1)|) ≤
    |Kc S b (x 0 : C) (x 1) - Kc S a (x 0 : C) (x 1)|
  nlinarith

include ha hb in
/-- The truncated averages converge. -/
lemma AN_tendsto (hμ : μ₀ ≠ 0) {F : ℕ → Finset C} (hF : Monotone F) (hFu : ∀ c, ∃ N, c ∈ F N) {s : ℕ}
    {φ : (Fin s → C) → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (t : ℝ) :
    ∀ᵐ ξ ∂gInf J, Tendsto (fun N => AN S a b μ₀ (F N) s φ t ξ) atTop (𝓝 (GA S a b μ₀ s φ t ξ)) := by
  have : NeZero μ₀ := ⟨hμ⟩
  filter_upwards [ae_integrable_HS S a b μ₀ t] with ξ hξ
  have hZ : 0 < ∫ c, exp (HS S a b t ξ c) ∂μ₀ := integral_exp_pos hξ
  have hP : IsProbabilityMeasure (μ₀.tilted (HS S a b t ξ)) := isProbabilityMeasure_tilted hξ
  refine (cond_tendsto (μ₀.tilted (HS S a b t ξ)) hF hFu φ hM).congr fun N => ?_
  rw [← Av_eq_set μ₀ hξ hZ (F N) φ hM]
  unfold AN
  congr 1
  funext c; exact (Ht_restr S a b (F N) ha hb t ξ c).symm

end Restr

include μ₀ in
lemma abs_GA_le (hμ : μ₀ ≠ 0) {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (t : ℝ) (ξ : J → ℝ)
    (hξ : Integrable (fun c => exp (HS S a b t ξ c)) μ₀) : |GA S a b μ₀ s φ t ξ| ≤ M := by
  have : NeZero μ₀ := ⟨hμ⟩
  have hP : IsProbabilityMeasure (μ₀.tilted (HS S a b t ξ)) := isProbabilityMeasure_tilted hξ
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin s => μ₀.tilted (HS S a b t ξ)) (f := φ)
    (C := M) (Eventually.of_forall hM)
  simpa [GA] using this

variable (ha : ∀ c, ∀ j ∉ S c, a c j = 0) (hb : ∀ c, ∀ j ∉ S c, b c j = 0)
include ha hb

/-- **The interpolation bound on a countable set.** -/
theorem interp_inf (orth : ∀ c c', ∑ j ∈ S c, a c j * b c' j = 0) (hμ : μ₀ ≠ 0) {B : ℝ}
    (hB : ∀ c c', |Kc S b c c' - Kc S a c c'| ≤ B) {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |φ x| ≤ M) :
    |∫ ξ, GA S a b μ₀ s φ (π / 2) ξ ∂gInf J - ∫ ξ, GA S a b μ₀ s φ 0 ξ ∂gInf J| ≤
      2 * s * (s + 1) * M * ∫ t in (0 : ℝ)..(π / 2),
        ∫ ξ, GA S a b μ₀ 2 (fun x => |Kc S b (x 0) (x 1) - Kc S a (x 0) (x 1)|) t ξ ∂gInf J := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat C
  set F : ℕ → Finset C := fun N => (range N).preimage f hf.injOn
  have hFm : Monotone F := fun m n h => Finset.monotone_preimage hf (Finset.range_mono h)
  have hFu : ∀ c, ∃ N, c ∈ F N := fun c => ⟨f c + 1, by simp [F]⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, μ₀ {c} ≠ 0 := by
    by_contra h
    push Not at h
    apply hμ
    rw [← Measure.measure_univ_eq_zero, ← Set.iUnion_of_singleton, measure_iUnion_null_iff]
    exact h
  obtain ⟨N₀, hN₀⟩ := hFu c₀
  have hmem : ∀ N ≥ N₀, c₀ ∈ F N := fun N hN => hFm hN hN₀
  set K : (Fin 2 → C) → ℝ := fun x => |Kc S b (x 0) (x 1) - Kc S a (x 0) (x 1)|
  have hK : ∀ x, |K x| ≤ B := fun x => by rw [abs_abs]; exact hB _ _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB c₀ c₀)
  -- convergence of the expectations
  have lim : ∀ {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ}, (∀ x, |φ x| ≤ M) → ∀ t,
      Tendsto (fun N => ∫ ξ, AN S a b μ₀ (F N) s φ t ξ ∂gInf J) atTop (𝓝 (∫ ξ, GA S a b μ₀ s φ t ξ ∂gInf J)) :=
    fun {s φ M} hM t => tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        ((eventually_ge_atTop N₀).mono fun N hN => (measurable_AN S a b μ₀ (F N) (hmem N hN) hc₀ s φ t).aestronglyMeasurable)
        ((eventually_ge_atTop N₀).mono fun N hN => Eventually.of_forall fun ξ =>
          abs_AN_le S a b μ₀ (F N) (hmem N hN) hc₀ hM t ξ) (integrable_const _)
        (AN_tendsto S a b μ₀ ha hb hμ hFm hFu hM t)
  have hAB : ∀ N ≥ N₀, ∀ t, ‖∫ ξ, AN S a b μ₀ (F N) 2 K t ξ ∂gInf J‖ ≤ B := fun N hN t => by
    have := norm_integral_le_of_norm_le_const (μ := gInf J) (f := fun ξ => AN S a b μ₀ (F N) 2 K t ξ) (C := B)
      (Eventually.of_forall fun ξ => abs_AN_le S a b μ₀ (F N) (hmem N hN) hc₀ hK t ξ)
    simpa using this
  have limI : Tendsto (fun N => ∫ t in (0 : ℝ)..(π / 2), ∫ ξ, AN S a b μ₀ (F N) 2 K t ξ ∂gInf J) atTop
      (𝓝 (∫ t in (0 : ℝ)..(π / 2), ∫ ξ, GA S a b μ₀ 2 K t ξ ∂gInf J)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      ((eventually_ge_atTop N₀).mono fun N hN =>
        (continuous_EAN S a b μ₀ (F N) (hmem N hN) hc₀ hK).aestronglyMeasurable)
      ((eventually_ge_atTop N₀).mono fun N hN => Eventually.of_forall fun t _ => hAB N hN t)
      intervalIntegrable_const (Eventually.of_forall fun t _ => lim hK t)
  exact le_of_tendsto_of_tendsto ((lim hM (π / 2)).sub (lim hM 0)).abs (limI.const_mul (2 * s * (s + 1) * M))
    ((eventually_ge_atTop N₀).mono fun N hN => AN_bound S a b μ₀ (F N) (hmem N hN) hc₀ hM0 hM ha hb orth hB)

end Inf

end GaussianComparison.Cascade.GI
