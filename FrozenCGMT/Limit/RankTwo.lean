/-
Paper III, `lem:ranktwo` (pairs given the spectrum: a lower bound).

The proof differs from the paper's in its middle step; the statement is the paper's.

* *Reduction to a Gaussian pair* (`haar_pair_ge`). As in `lem:pairangle`, the pair probability
  `g(w₁,w₂) = P(Vᵀw₁ ∈ A_s, Vᵀw₂ ∈ A_s)` depends only on the angle of `(w₁, w₂)`. Draw `z₁, z₂` i.i.d. standard
  Gaussian, put `x_i = z_i/|z_i|`, `ρ = x₁·x₂`, `b = (x₂ − ρx₁)/√(1−ρ²)` and `w_± = c x₁ ± d b`
  (`c² = (1+q)/2`, `d² = (1−q)/2`). Then `w₊·w₋ = q` exactly, and the law of `(z₁, z₂)` is rotation invariant, so
  `g(u₁,u₂) ≥ P_z(w₊ ∈ A_s, w₋ ∈ A_s)`.
* *Rank-two algebra* (`pair_quad_le`). `w_±ᵀΛw_± ≤ c²x₁ᵀΛx₁ + d²x₂ᵀΛx₂ + O(|ρ| + |x₁ᵀΛx₂|)`.
* *Joint tilt* (`pair_gauss_lower`, `pair_qlower_finite`). Instead of the paper's interlacing argument for the
  second vector, both vectors are tilted at once, as in `lem:qradial` (b), with *different* condensation
  coordinates `k₀ ≠ k₁`. The cross terms `Σ z₁ₖz₂ₖ` and `Σ dₖz₁ₖz₂ₖ` are then `O(√p)` on the special coordinates and
  `O(√p)` in `L²` elsewhere (`cheb_bilin`), hence `o(p)`.
* *Asymptotics* (`lem_ranktwo`). The tilt parameters come from `exists_good_tilt`; two distinct eigenvalues near
  the chosen points of the support exist with probability tending to one (`exists_two_eig_near`).

The "in particular" clause needs `s > w'₋` (for `s ≤ w'₋` the set defining `R_q` is empty; the paper defines `R_q`
only for `s ∈ (w'₋, w'₊)`).

**Status: proved** (no `sorry`).
-/
import FrozenCGMT.Limit.QRadial
import FrozenCGMT.Limit.Spread
import FrozenCGMT.Gaussian.Necessity

open Real MeasureTheory Set Filter Topology Finset ProbabilityTheory
open scoped ENNReal
open FrozenCGMT.Gauss FrozenCGMT.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-! ### Product-measure tools -/

section PairTools

variable {p : ℕ}

/-- The likelihood ratio `Π κ_k^{−1/2} e^{(κ_k − 1) z_k²/2}` of the standard Gaussian against the tilted law. -/
def lratio (κ : Fin p → ℝ) (z : Fin p → ℝ) : ℝ :=
  ∏ k, (κ k ^ (-(1 / 2 : ℝ)) * exp ((κ k - 1) / 2 * z k ^ 2))

instance isProbabilityMeasure_tiltPi (κ : Fin p → ℝ) : IsProbabilityMeasure (tiltPi κ) := by
  unfold tiltPi; infer_instance

lemma measurable_lratio (κ : Fin p → ℝ) : Measurable (lratio κ) := by
  unfold lratio; fun_prop

lemma gaussPi_eq_tilt_withDensity {κ : Fin p → ℝ} (hκ : ∀ k, 0 < κ k) :
    gaussPi p = (tiltPi κ).withDensity (fun z => ENNReal.ofReal (lratio κ z)) := by
  have hv : ∀ k, Real.toNNReal (κ k)⁻¹ ≠ 0 := fun k => by
    simp [Real.toNNReal_eq_zero, not_le, hκ k]
  have h1 : gaussPi p = (volume : Measure (Fin p → ℝ)).withDensity (fun x => ∏ r, gaussianPDF 0 1 (x r)) :=
    gaussPi_var_withDensity (fun _ : Fin p => (1 : NNReal)) (fun _ => one_ne_zero)
  have h2 := gaussPi_var_withDensity (fun k => Real.toNNReal (κ k)⁻¹) hv
  have hm1 : Measurable fun x : Fin p → ℝ => ∏ r, gaussianPDF 0 (Real.toNNReal (κ r)⁻¹) (x r) :=
    Finset.measurable_prod _ fun r _ => (measurable_gaussianPDF _ _).comp (measurable_pi_apply r)
  have hm2 : Measurable fun z : Fin p → ℝ => ENNReal.ofReal (lratio κ z) :=
    ENNReal.measurable_ofReal.comp (measurable_lratio κ)
  rw [tiltPi, h2, h1, ← withDensity_mul _ hm1 hm2]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [lratio, ENNReal.ofReal_prod_of_nonneg (fun r _ => mul_nonneg (rpow_nonneg (hκ r).le _) (exp_pos _).le),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [gaussianPDF_ratio (hκ r) (x r), mul_comm]

/-- **Change of measure for a pair.** -/
lemma tilt_lower_prod {κ1 κ2 : Fin p → ℝ} (hκ1 : ∀ k, 0 < κ1 k) (hκ2 : ∀ k, 0 < κ2 k)
    {E1 E2 : Set (Fin p → ℝ)} {L1 L2 : ℝ} (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (h1 : ∀ z ∈ E1, L1 ≤ lratio κ1 z) (h2 : ∀ z ∈ E2, L2 ≤ lratio κ2 z)
    {S : Set ((Fin p → ℝ) × (Fin p → ℝ))} (hS : MeasurableSet S) (hSE : S ⊆ E1 ×ˢ E2) :
    L1 * L2 * ((tiltPi κ1).prod (tiltPi κ2)).real S ≤ ((gaussPi p).prod (gaussPi p)).real S := by
  have hm1 : Measurable fun z => ENNReal.ofReal (lratio κ1 z) :=
    ENNReal.measurable_ofReal.comp (measurable_lratio κ1)
  have hm2 : Measurable fun z => ENNReal.ofReal (lratio κ2 z) :=
    ENNReal.measurable_ofReal.comp (measurable_lratio κ2)
  have hP : (gaussPi p).prod (gaussPi p) = ((tiltPi κ1).withDensity fun z => ENNReal.ofReal (lratio κ1 z)).prod
      ((tiltPi κ2).withDensity fun z => ENNReal.ofReal (lratio κ2 z)) := by
    rw [← gaussPi_eq_tilt_withDensity hκ1, ← gaussPi_eq_tilt_withDensity hκ2]
  have hge : ENNReal.ofReal (L1 * L2) * ((tiltPi κ1).prod (tiltPi κ2)) S ≤
      ((gaussPi p).prod (gaussPi p)) S := by
    rw [hP, prod_withDensity hm1 hm2, withDensity_apply _ hS, ← setLIntegral_const]
    refine setLIntegral_mono ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)) fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hSE hz
    have a1 := h1 _ hz1
    have a2 := h2 _ hz2
    rw [← ENNReal.ofReal_mul (le_trans hL1 a1)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul a1 a2 hL2 (le_trans hL1 a1))
  have := ENNReal.toReal_mono (measure_ne_top _ S) hge
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hL1 hL2)] at this

lemma gaussPi_measure_eq_ofReal (S : Set (Fin p → ℝ)) :
    gaussPi p S = ENNReal.ofReal ((gaussPi p).real S) := (ofReal_measureReal (measure_ne_top _ _)).symm

/-- Splitting off a coordinate of the first factor. -/
lemma split_fst (i0 : Fin p) {I : Set ℝ} (hI : MeasurableSet I) {T : Set ((Fin p → ℝ) × (Fin p → ℝ))}
    (hT : MeasurableSet T)
    (hTind : ∀ y y' : (Fin p → ℝ) × (Fin p → ℝ), (∀ k, k ≠ i0 → y.1 k = y'.1 k) → y.2 = y'.2 → y ∈ T → y' ∈ T) :
    ((gaussPi p).prod (gaussPi p)).real ({y | y.1 i0 ∈ I} ∩ T) =
      (gaussianReal 0 1).real I * ((gaussPi p).prod (gaussPi p)).real T := by
  have hA : MeasurableSet {y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 i0 ∈ I} :=
    ((measurable_pi_apply i0).comp measurable_fst) hI
  have hsec : ∀ y2 : Fin p → ℝ, gaussPi p ((fun x => (x, y2)) ⁻¹' ({y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 i0 ∈ I} ∩ T)) =
      ENNReal.ofReal ((gaussianReal 0 1).real I) * gaussPi p ((fun x => (x, y2)) ⁻¹' T) := fun y2 => by
    have hTs : MeasurableSet ((fun x => (x, y2)) ⁻¹' T) := measurable_prodMk_right hT
    have e : (fun x => (x, y2)) ⁻¹' ({y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 i0 ∈ I} ∩ T) = {x : Fin p → ℝ | x i0 ∈ I} ∩ ((fun x => (x, y2)) ⁻¹' T) := by
      ext x; simp
    have hsplit := pi_split i0 hI hTs fun y y' hyy hy => hTind (y, y2) (y', y2) hyy rfl hy
    rw [e, gaussPi_measure_eq_ofReal, gaussPi_measure_eq_ofReal ((fun x => (x, y2)) ⁻¹' T), hsplit,
      ENNReal.ofReal_mul measureReal_nonneg]
  rw [measureReal_def, Measure.prod_apply_symm (hA.inter hT)]
  simp_rw [hsec]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_right hT), ← Measure.prod_apply_symm hT, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal measureReal_nonneg, ← measureReal_def]

/-- Splitting off a coordinate of the second factor. -/
lemma split_snd (i1 : Fin p) {I : Set ℝ} (hI : MeasurableSet I) {T : Set ((Fin p → ℝ) × (Fin p → ℝ))}
    (hT : MeasurableSet T)
    (hTind : ∀ y y' : (Fin p → ℝ) × (Fin p → ℝ), y.1 = y'.1 → (∀ k, k ≠ i1 → y.2 k = y'.2 k) → y ∈ T → y' ∈ T) :
    ((gaussPi p).prod (gaussPi p)).real ({y | y.2 i1 ∈ I} ∩ T) =
      (gaussianReal 0 1).real I * ((gaussPi p).prod (gaussPi p)).real T := by
  have hA : MeasurableSet {y : (Fin p → ℝ) × (Fin p → ℝ) | y.2 i1 ∈ I} :=
    ((measurable_pi_apply i1).comp measurable_snd) hI
  have hsec : ∀ y1 : Fin p → ℝ, gaussPi p (Prod.mk y1 ⁻¹' ({y : (Fin p → ℝ) × (Fin p → ℝ) | y.2 i1 ∈ I} ∩ T)) =
      ENNReal.ofReal ((gaussianReal 0 1).real I) * gaussPi p (Prod.mk y1 ⁻¹' T) := fun y1 => by
    have hTs : MeasurableSet (Prod.mk y1 ⁻¹' T) := measurable_prodMk_left hT
    have e : Prod.mk y1 ⁻¹' ({y : (Fin p → ℝ) × (Fin p → ℝ) | y.2 i1 ∈ I} ∩ T) = {x : Fin p → ℝ | x i1 ∈ I} ∩ (Prod.mk y1 ⁻¹' T) := by
      ext x; simp
    have hsplit := pi_split i1 hI hTs fun y y' hyy hy => hTind (y1, y) (y1, y') rfl hyy hy
    rw [e, gaussPi_measure_eq_ofReal, gaussPi_measure_eq_ofReal (Prod.mk y1 ⁻¹' T), hsplit,
      ENNReal.ofReal_mul measureReal_nonneg]
  rw [measureReal_def, Measure.prod_apply (hA.inter hT)]
  simp_rw [hsec]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hT), ← Measure.prod_apply hT, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal measureReal_nonneg, ← measureReal_def]

/-- Markov's inequality for a square. -/
lemma meas_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) {τ : ℝ} (hτ : 0 < τ) :
    μ.real {x | τ ≤ |f x|} ≤ (∫ x, f x ^ 2 ∂μ) / τ ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg (f x)) hf (τ ^ 2)
  have hsub : {x | τ ≤ |f x|} ⊆ {x | τ ^ 2 ≤ f x ^ 2} := fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact (pow_le_pow_left₀ hτ.le hx 2).trans_eq (sq_abs _)
  rw [le_div_iff₀ (by positivity)]
  calc μ.real {x | τ ≤ |f x|} * τ ^ 2 ≤ τ ^ 2 * μ.real {x | τ ^ 2 ≤ f x ^ 2} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
    _ ≤ _ := h

/-- **Chebyshev for a Gaussian bilinear form.** `P(|Σ b_k y₁ₖ y₂ₖ| ≥ τ) ≤ Σ b_k²/τ²`. -/
lemma cheb_bilin (b : Fin p → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((gaussPi p).prod (gaussPi p)).real {y | τ ≤ |∑ k, b k * (y.1 k * y.2 k)|} ≤ (∑ k, b k ^ 2) / τ ^ 2 := by
  set μ := (gaussPi p).prod (gaussPi p)
  have hterm : ∀ k l : Fin p, Integrable (fun y : (Fin p → ℝ) × (Fin p → ℝ) =>
      b k * b l * ((y.1 k * y.1 l) * (y.2 k * y.2 l))) μ := fun k l =>
    ((FrozenCGMT.Necessity.integrable_coord_mul k l).mul_prod (FrozenCGMT.Necessity.integrable_coord_mul k l)).const_mul _
  have hexp : ∀ y : (Fin p → ℝ) × (Fin p → ℝ), (∑ k, b k * (y.1 k * y.2 k)) ^ 2 =
      ∑ k, ∑ l, b k * b l * ((y.1 k * y.1 l) * (y.2 k * y.2 l)) := fun y => by
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hint : Integrable (fun y : (Fin p → ℝ) × (Fin p → ℝ) => (∑ k, b k * (y.1 k * y.2 k)) ^ 2) μ := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hterm k l
  have hval : ∫ y, (∑ k, b k * (y.1 k * y.2 k)) ^ 2 ∂μ = ∑ k, b k ^ 2 := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hterm k l]
    simp_rw [integral_finsetSum _ fun l _ => hterm _ l]
    have e : ∀ k l : Fin p, ∫ y, b k * b l * ((y.1 k * y.1 l) * (y.2 k * y.2 l)) ∂μ =
        if k = l then b k ^ 2 else 0 := fun k l => by
      rw [integral_const_mul, integral_prod_mul (f := fun x : Fin p → ℝ => x k * x l)
        (g := fun x : Fin p → ℝ => x k * x l), FrozenCGMT.Necessity.integral_coord_mul]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have := meas_abs_ge_le hint hτ
  rwa [hval] at this

/-- `P(|y_j| ≥ B) ≤ 1/B²`. -/
lemma cheb_coord (j : Fin p) {B : ℝ} (hB : 0 < B) :
    (gaussPi p).real {y | B ≤ |y j|} ≤ 1 / B ^ 2 := by
  have hint : Integrable (fun y : Fin p → ℝ => y j ^ 2) (gaussPi p) := by
    simpa only [pow_two] using FrozenCGMT.Necessity.integrable_coord_mul (D := p) j j
  have h := meas_abs_ge_le (f := fun y : Fin p → ℝ => y j) hint hB
  have hv : ∫ y, y j ^ 2 ∂(gaussPi p) = 1 := by
    have := FrozenCGMT.Necessity.integral_coord_mul (D := p) j j
    simp only [pow_two]; rw [this, if_pos rfl]
  rwa [hv] at h

lemma prod_real_fst (S : Set (Fin p → ℝ)) (hS : MeasurableSet S) :
    ((gaussPi p).prod (gaussPi p)).real {y | y.1 ∈ S} = (gaussPi p).real S := by
  have : {y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 ∈ S} = S ×ˢ univ := by ext y; simp
  rw [this, measureReal_prod_prod, probReal_univ, mul_one]

lemma prod_real_snd (S : Set (Fin p → ℝ)) (hS : MeasurableSet S) :
    ((gaussPi p).prod (gaussPi p)).real {y | y.2 ∈ S} = (gaussPi p).real S := by
  have : {y : (Fin p → ℝ) × (Fin p → ℝ) | y.2 ∈ S} = univ ×ˢ S := by ext y; simp
  rw [this, measureReal_prod_prod, probReal_univ, one_mul]

end PairTools

/-! ### One side of the joint tilt -/

section Side

variable {p : ℕ}

/-- `M = Σ_{k ≠ i₀} c_k/κ_k`. -/
def sM (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) : ℝ := ∑ k, (if k = i0 then 0 else c k / (1 + 2 * t * c k))

/-- `V = Σ_{k ≠ i₀} 1/κ_k`. -/
def sV (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) : ℝ := ∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t * c k))

/-- The tilted event of one side (as in `gauss_lower`). -/
def sE (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) (w A ℓ : ℝ) : Set (Fin p → ℝ) :=
  {z | z i0 ^ 2 ∈ Icc A (A + ℓ) ∧ |∑ k, (if k = i0 then 0 else c k) * z k ^ 2 - sM c t i0| ≤ w ∧
    |∑ k, (if k = i0 then (0 : ℝ) else 1) * z k ^ 2 - sV c t i0| ≤ w}

/-- Its other coordinates, after scaling to standard Gaussians. -/
def sF (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) (w : ℝ) : Set (Fin p → ℝ) :=
  {y | |∑ k, (if k = i0 then 0 else c k / (1 + 2 * t * c k)) * y k ^ 2 - sM c t i0| ≤ w ∧
    |∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t * c k)) * y k ^ 2 - sV c t i0| ≤ w}

/-- The window of the special coordinate, after scaling. -/
def sI (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) (A ℓ : ℝ) : Set ℝ :=
  {x | x ^ 2 ∈ Icc ((1 + 2 * t * c i0) * A) ((1 + 2 * t * c i0) * (A + ℓ))}

/-- `y ↦ (y_k/√κ_k)`. -/
def scl (κ : Fin p → ℝ) (y : Fin p → ℝ) : Fin p → ℝ := fun k => (√(κ k))⁻¹ * y k

lemma measurable_scl (κ : Fin p → ℝ) : Measurable (scl κ) :=
  Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)

lemma measurableSet_sE (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) (w A ℓ : ℝ) : MeasurableSet (sE c t i0 w A ℓ) := by
  have h1 : MeasurableSet {z : Fin p → ℝ | z i0 ^ 2 ∈ Icc A (A + ℓ)} :=
    (by fun_prop : Measurable fun z : Fin p → ℝ => z i0 ^ 2) measurableSet_Icc
  have h2 : MeasurableSet {z : Fin p → ℝ | |∑ k, (if k = i0 then 0 else c k) * z k ^ 2 - sM c t i0| ≤ w} :=
    measurableSet_le (by fun_prop) measurable_const
  have h3 : MeasurableSet {z : Fin p → ℝ | |∑ k, (if k = i0 then (0 : ℝ) else 1) * z k ^ 2 - sV c t i0| ≤ w} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h1.inter (h2.inter h3)

lemma measurableSet_sF (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) (w : ℝ) : MeasurableSet (sF c t i0 w) := by
  have h2 : MeasurableSet {y : Fin p → ℝ |
      |∑ k, (if k = i0 then 0 else c k / (1 + 2 * t * c k)) * y k ^ 2 - sM c t i0| ≤ w} :=
    measurableSet_le (by fun_prop) measurable_const
  have h3 : MeasurableSet {y : Fin p → ℝ |
      |∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t * c k)) * y k ^ 2 - sV c t i0| ≤ w} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h2.inter h3

lemma measurableSet_sI (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) (A ℓ : ℝ) : MeasurableSet (sI c t i0 A ℓ) :=
  (by fun_prop : Measurable fun x : ℝ => x ^ 2) measurableSet_Icc

lemma side_sub {c : Fin p → ℝ} {t : ℝ} {i0 : Fin p} {w A ℓ : ℝ}
    (hwin : ∀ x ∈ Icc A (A + ℓ), |c i0 * x + sM c t i0| ≤ 2 * w) :
    sE c t i0 w A ℓ ⊆ {z | |∑ k, c k * z k ^ 2| ≤ 3 * w ∧ sV c t i0 - w ≤ ∑ k, z k ^ 2} := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hz
  have hsplit_c : ∑ k, c k * z k ^ 2 = c i0 * z i0 ^ 2 + ∑ k, (if k = i0 then 0 else c k) * z k ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    congr 1
    rw [← Finset.add_sum_erase _ (fun k => (if k = i0 then 0 else c k) * z k ^ 2) (Finset.mem_univ i0)]
    rw [if_pos rfl, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [(Finset.mem_erase.1 hk).1]
  have hsplit_b : ∑ k, (if k = i0 then (0 : ℝ) else 1) * z k ^ 2 ≤ ∑ k, z k ^ 2 :=
    Finset.sum_le_sum fun k _ => by split_ifs <;> simp [sq_nonneg]
  refine ⟨?_, ?_⟩
  · rw [hsplit_c]
    have h4 := hwin _ h1
    have : c i0 * z i0 ^ 2 + ∑ k, (if k = i0 then 0 else c k) * z k ^ 2 =
        (c i0 * z i0 ^ 2 + sM c t i0) + (∑ k, (if k = i0 then 0 else c k) * z k ^ 2 - sM c t i0) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  · linarith [(abs_le.1 h3).1]

lemma side_ratio {c : Fin p → ℝ} {t : ℝ} (hκ : ∀ k, 0 < 1 + 2 * t * c k) {i0 : Fin p} {w A ℓ : ℝ}
    (hwin : ∀ x ∈ Icc A (A + ℓ), |c i0 * x + sM c t i0| ≤ 2 * w) :
    ∀ z ∈ sE c t i0 w A ℓ, exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) * exp (-(3 * |t| * w)) ≤
      lratio (fun k => 1 + 2 * t * c k) z := by
  intro z hz
  rw [lratio, Finset.prod_mul_distrib]
  have e1 : ∏ k, (1 + 2 * t * c k) ^ (-(1 / 2 : ℝ)) = exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [rpow_def_of_pos (hκ k), mul_comm]
  have e2 : ∏ k, exp ((1 + 2 * t * c k - 1) / 2 * z k ^ 2) = exp (t * ∑ k, c k * z k ^ 2) := by
    rw [← Real.exp_sum]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_pos _).le
  have hS := (side_sub hwin hz).1
  have h' : -(|t| * (3 * w)) ≤ t * ∑ k, c k * z k ^ 2 := by
    have := neg_abs_le (t * ∑ k, c k * z k ^ 2)
    rw [abs_mul] at this
    have h5 : |t| * |∑ k, c k * z k ^ 2| ≤ |t| * (3 * w) := mul_le_mul_of_nonneg_left hS (abs_nonneg t)
    linarith
  linarith

lemma side_pre {c : Fin p → ℝ} {t : ℝ} (hκ : ∀ k, 0 < 1 + 2 * t * c k) (i0 : Fin p) (w A ℓ : ℝ) (y : Fin p → ℝ) :
    scl (fun k => 1 + 2 * t * c k) y ∈ sE c t i0 w A ℓ ↔ y i0 ∈ sI c t i0 A ℓ ∧ y ∈ sF c t i0 w := by
  set κ : Fin p → ℝ := fun k => 1 + 2 * t * c k
  have hsq : ∀ k, ((√(κ k))⁻¹ * y k) ^ 2 = y k ^ 2 / κ k := fun k => by
    rw [mul_pow, inv_pow, Real.sq_sqrt (hκ k).le]; ring
  have ha : ∑ k, (if k = i0 then 0 else c k) * ((√(κ k))⁻¹ * y k) ^ 2 =
      ∑ k, (if k = i0 then 0 else c k / (1 + 2 * t * c k)) * y k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsq]; split_ifs
    · simp
    · simp only [κ]; field_simp
  have hb : ∑ k, (if k = i0 then (0 : ℝ) else 1) * ((√(κ k))⁻¹ * y k) ^ 2 =
      ∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t * c k)) * y k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsq]; split_ifs
    · simp
    · simp only [κ]; field_simp
  simp only [sE, sF, sI, scl, Set.mem_ofPred_eq]
  rw [ha, hb, hsq, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ (hκ i0), div_le_iff₀ (hκ i0)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩

lemma side_Find (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) (w : ℝ) (y y' : Fin p → ℝ)
    (hyy : ∀ k, k ≠ i0 → y k = y' k) (hy : y ∈ sF c t i0 w) : y' ∈ sF c t i0 w := by
  have ea : ∀ a : Fin p → ℝ, ∑ k, (if k = i0 then 0 else a k) * y k ^ 2 =
      ∑ k, (if k = i0 then 0 else a k) * y' k ^ 2 := fun a => Finset.sum_congr rfl fun k _ => by
    by_cases hk : k = i0
    · simp [hk]
    · rw [hyy k hk]
  simp only [sF, Set.mem_ofPred_eq] at hy ⊢
  rw [← ea (fun k => c k / (1 + 2 * t * c k)), ← ea (fun k => 1 / (1 + 2 * t * c k))]
  exact hy

lemma side_F (c : Fin p → ℝ) (t : ℝ) (i0 : Fin p) {w : ℝ} (hw : 0 < w) :
    (gaussPi p).real (sF c t i0 w)ᶜ ≤
      V4 * (∑ k, (if k = i0 then 0 else c k / (1 + 2 * t * c k)) ^ 2) / w ^ 2 +
      V4 * (∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2) / w ^ 2 := by
  set a : Fin p → ℝ := fun k => if k = i0 then 0 else c k / (1 + 2 * t * c k)
  set b : Fin p → ℝ := fun k => if k = i0 then 0 else 1 / (1 + 2 * t * c k)
  have hc1 := cheb_wsum a hw
  have hc2 := cheb_wsum b hw
  have hcomp : (sF c t i0 w)ᶜ ⊆ {y | w ≤ |∑ k, a k * y k ^ 2 - ∑ k, a k|} ∪
      {y | w ≤ |∑ k, b k * y k ^ 2 - ∑ k, b k|} := by
    intro y hy
    simp only [sF, sM, sV, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  exact (measureReal_mono hcomp).trans ((measureReal_union_le _ _).trans (add_le_add hc1 hc2))

end Side

/-! ### The joint tilt -/

section PairTilt

variable {p : ℕ}

/-- `Σ_k e_k z₁ₖ z₂ₖ`. -/
def bil (e z1 z2 : Fin p → ℝ) : ℝ := ∑ k, e k * (z1 k * z2 k)

/-- `e` with the entries at `i₀` and `i₁` set to zero. -/
def drop2 (i0 i1 : Fin p) (e : Fin p → ℝ) : Fin p → ℝ := fun k => if k = i0 ∨ k = i1 then 0 else e k

lemma measurable_bil (e : Fin p → ℝ) : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => bil e z.1 z.2 := by
  unfold bil; fun_prop

lemma bil_split {i0 i1 : Fin p} (h01 : i0 ≠ i1) (e z1 z2 : Fin p → ℝ) :
    bil e z1 z2 = bil (drop2 i0 i1 e) z1 z2 + e i0 * (z1 i0 * z2 i0) + e i1 * (z1 i1 * z2 i1) := by
  classical
  unfold bil drop2
  have h : ∀ k, e k * (z1 k * z2 k) = (if k = i0 ∨ k = i1 then 0 else e k) * (z1 k * z2 k) +
      (if k = i0 then e k * (z1 k * z2 k) else 0) + (if k = i1 then e k * (z1 k * z2 k) else 0) := fun k => by
    by_cases h0 : k = i0
    · subst h0; simp [h01]
    · by_cases h1 : k = i1
      · subst h1; simp [h0]
      · simp [h0, h1]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

lemma bil_scl (e κ1 κ2 y1 y2 : Fin p → ℝ) :
    bil e (scl κ1 y1) (scl κ2 y2) = bil (fun k => e k * ((√(κ1 k))⁻¹ * (√(κ2 k))⁻¹)) y1 y2 := by
  unfold bil scl
  exact Finset.sum_congr rfl fun k _ => by ring

lemma bil_congr {e z1 z2 z1' z2' : Fin p → ℝ} (h : ∀ k, e k ≠ 0 → z1 k = z1' k ∧ z2 k = z2' k) :
    bil e z1 z2 = bil e z1' z2' := by
  unfold bil
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : e k = 0
  · simp [hk]
  · rw [(h k hk).1, (h k hk).2]

set_option maxHeartbeats 1000000 in
/-- **Joint tilted lower bound.** Both vectors are tilted as in `gauss_lower`, with distinct special coordinates
`i₀` (first vector) and `i₁` (second vector). The cross terms are controlled by Chebyshev away from `i₀, i₁` and
by `|z₂,ᵢ₀|, |z₁,ᵢ₁| ≤ B/√κ` on them. -/
lemma pair_gauss_lower {c1 c2 : Fin p → ℝ} {t1 t2 : ℝ} (hκ1 : ∀ k, 0 < 1 + 2 * t1 * c1 k)
    (hκ2 : ∀ k, 0 < 1 + 2 * t2 * c2 k) {i0 i1 : Fin p} (h01 : i0 ≠ i1) {w1 w2 A1 ℓ1 A2 ℓ2 B τ : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hB : 0 < B) (hτ : 0 < τ)
    (hwin1 : ∀ x ∈ Icc A1 (A1 + ℓ1), |c1 i0 * x + sM c1 t1 i0| ≤ 2 * w1)
    (hwin2 : ∀ x ∈ Icc A2 (A2 + ℓ2), |c2 i1 * x + sM c2 t2 i1| ≤ 2 * w2)
    (hy1 : (√((1 + 2 * t1 * c1 i0) * A1) + 1) ^ 2 ≤ (1 + 2 * t1 * c1 i0) * (A1 + ℓ1))
    (hy2 : (√((1 + 2 * t2 * c2 i1) * A2) + 1) ^ 2 ≤ (1 + 2 * t2 * c2 i1) * (A2 + ℓ2))
    (hcheb1 : V4 * (∑ k, (if k = i0 then 0 else c1 k / (1 + 2 * t1 * c1 k)) ^ 2) / w1 ^ 2 +
      V4 * (∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t1 * c1 k)) ^ 2) / w1 ^ 2 ≤ 1 / 8)
    (hcheb2 : V4 * (∑ k, (if k = i1 then 0 else c2 k / (1 + 2 * t2 * c2 k)) ^ 2) / w2 ^ 2 +
      V4 * (∑ k, (if k = i1 then 0 else 1 / (1 + 2 * t2 * c2 k)) ^ 2) / w2 ^ 2 ≤ 1 / 8)
    (e f : Fin p → ℝ)
    (hbil : (∑ k, (drop2 i0 i1 e k * ((√(1 + 2 * t1 * c1 k))⁻¹ * (√(1 + 2 * t2 * c2 k))⁻¹)) ^ 2) / τ ^ 2 +
      (∑ k, (drop2 i0 i1 f k * ((√(1 + 2 * t1 * c1 k))⁻¹ * (√(1 + 2 * t2 * c2 k))⁻¹)) ^ 2) / τ ^ 2 ≤ 1 / 8)
    (hB8 : 2 / B ^ 2 ≤ 1 / 8) :
    (exp (-(1 / 2) * ∑ k, log (1 + 2 * t1 * c1 k)) * exp (-(3 * |t1| * w1)) *
        ((√(2 * π))⁻¹ * exp (-(√((1 + 2 * t1 * c1 i0) * A1) + 1) ^ 2 / 2))) *
      (exp (-(1 / 2) * ∑ k, log (1 + 2 * t2 * c2 k)) * exp (-(3 * |t2| * w2)) *
        ((√(2 * π))⁻¹ * exp (-(√((1 + 2 * t2 * c2 i1) * A2) + 1) ^ 2 / 2))) * (1 / 2) ≤
    ((gaussPi p).prod (gaussPi p)).real {z |
      (|∑ k, c1 k * z.1 k ^ 2| ≤ 3 * w1 ∧ sV c1 t1 i0 - w1 ≤ ∑ k, z.1 k ^ 2) ∧
      (|∑ k, c2 k * z.2 k ^ 2| ≤ 3 * w2 ∧ sV c2 t2 i1 - w2 ≤ ∑ k, z.2 k ^ 2) ∧
      |bil e z.1 z.2| ≤ τ + (|e i0| * √(A1 + ℓ1) * (B / √(1 + 2 * t2 * c2 i0)) +
        |e i1| * (B / √(1 + 2 * t1 * c1 i1)) * √(A2 + ℓ2)) ∧
      |bil f z.1 z.2| ≤ τ + (|f i0| * √(A1 + ℓ1) * (B / √(1 + 2 * t2 * c2 i0)) +
        |f i1| * (B / √(1 + 2 * t1 * c1 i1)) * √(A2 + ℓ2))} := by
  classical
  set κ1 : Fin p → ℝ := fun k => 1 + 2 * t1 * c1 k with hκ1d
  set κ2 : Fin p → ℝ := fun k => 1 + 2 * t2 * c2 k with hκ2d
  set μ := (gaussPi p).prod (gaussPi p) with hμ
  set L1 := exp (-(1 / 2) * ∑ k, log (κ1 k)) * exp (-(3 * |t1| * w1))
  set L2 := exp (-(1 / 2) * ∑ k, log (κ2 k)) * exp (-(3 * |t2| * w2))
  have hL1 : 0 ≤ L1 := by positivity
  have hL2 : 0 ≤ L2 := by positivity
  set e' := drop2 i0 i1 e
  set f' := drop2 i0 i1 f
  -- the tilted event
  set Et : Set ((Fin p → ℝ) × (Fin p → ℝ)) := {z | z.1 ∈ sE c1 t1 i0 w1 A1 ℓ1 ∧ z.2 ∈ sE c2 t2 i1 w2 A2 ℓ2 ∧
    |z.2 i0| ≤ B / √(κ2 i0) ∧ |z.1 i1| ≤ B / √(κ1 i1) ∧ |bil e' z.1 z.2| ≤ τ ∧ |bil f' z.1 z.2| ≤ τ}
  have hEt : MeasurableSet Et := by
    have a1 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | z.1 ∈ sE c1 t1 i0 w1 A1 ℓ1} :=
      measurable_fst (measurableSet_sE c1 t1 i0 w1 A1 ℓ1)
    have a2 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | z.2 ∈ sE c2 t2 i1 w2 A2 ℓ2} :=
      measurable_snd (measurableSet_sE c2 t2 i1 w2 A2 ℓ2)
    have a3 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |z.2 i0| ≤ B / √(κ2 i0)} :=
      measurableSet_le (by fun_prop) measurable_const
    have a4 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |z.1 i1| ≤ B / √(κ1 i1)} :=
      measurableSet_le (by fun_prop) measurable_const
    have a5 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |bil e' z.1 z.2| ≤ τ} :=
      measurableSet_le (measurable_bil e').abs measurable_const
    have a6 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |bil f' z.1 z.2| ≤ τ} :=
      measurableSet_le (measurable_bil f').abs measurable_const
    exact a1.inter (a2.inter (a3.inter (a4.inter (a5.inter a6))))
  -- it lies in the target
  have hsub : Et ⊆ {z : (Fin p → ℝ) × (Fin p → ℝ) |
      (|∑ k, c1 k * z.1 k ^ 2| ≤ 3 * w1 ∧ sV c1 t1 i0 - w1 ≤ ∑ k, z.1 k ^ 2) ∧
      (|∑ k, c2 k * z.2 k ^ 2| ≤ 3 * w2 ∧ sV c2 t2 i1 - w2 ≤ ∑ k, z.2 k ^ 2) ∧
      |bil e z.1 z.2| ≤ τ + (|e i0| * √(A1 + ℓ1) * (B / √(1 + 2 * t2 * c2 i0)) +
        |e i1| * (B / √(1 + 2 * t1 * c1 i1)) * √(A2 + ℓ2)) ∧
      |bil f z.1 z.2| ≤ τ + (|f i0| * √(A1 + ℓ1) * (B / √(1 + 2 * t2 * c2 i0)) +
        |f i1| * (B / √(1 + 2 * t1 * c1 i1)) * √(A2 + ℓ2))} := by
    rintro z ⟨h1, h2, h3, h4, h5, h6⟩
    have hz1 : |z.1 i0| ≤ √(A1 + ℓ1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1.1.2
    have hz2 : |z.2 i1| ≤ √(A2 + ℓ2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2.1.2
    have hB1 : 0 ≤ B / √(κ1 i1) := div_nonneg hB.le (sqrt_nonneg _)
    have hcross : ∀ g : Fin p → ℝ, |bil (drop2 i0 i1 g) z.1 z.2| ≤ τ → |bil g z.1 z.2| ≤
        τ + (|g i0| * √(A1 + ℓ1) * (B / √(κ2 i0)) + |g i1| * (B / √(κ1 i1)) * √(A2 + ℓ2)) := by
      intro g hg
      rw [bil_split h01]
      have u1 : |g i0 * (z.1 i0 * z.2 i0)| ≤ |g i0| * √(A1 + ℓ1) * (B / √(κ2 i0)) := by
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hz1 h3 (abs_nonneg _) (sqrt_nonneg _)) (abs_nonneg _)
      have u2 : |g i1 * (z.1 i1 * z.2 i1)| ≤ |g i1| * (B / √(κ1 i1)) * √(A2 + ℓ2) := by
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h4 hz2 (abs_nonneg _) hB1) (abs_nonneg _)
      calc |bil (drop2 i0 i1 g) z.1 z.2 + g i0 * (z.1 i0 * z.2 i0) + g i1 * (z.1 i1 * z.2 i1)|
          ≤ |bil (drop2 i0 i1 g) z.1 z.2| + |g i0 * (z.1 i0 * z.2 i0)| + |g i1 * (z.1 i1 * z.2 i1)| :=
            abs_add_three _ _ _
        _ ≤ _ := by linarith
    exact ⟨side_sub hwin1 h1, side_sub hwin2 h2, hcross e h5, hcross f h6⟩
  -- change of measure
  have hT := tilt_lower_prod hκ1 hκ2 hL1 hL2 (side_ratio hκ1 hwin1) (side_ratio hκ2 hwin2) hEt
    (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hmap1 : tiltPi κ1 = (gaussPi p).map (scl κ1) := tiltPi_eq_map hκ1
  have hmap2 : tiltPi κ2 = (gaussPi p).map (scl κ2) := tiltPi_eq_map hκ2
  have hpm : Measurable (Prod.map (scl κ1) (scl κ2)) := (measurable_scl κ1).prodMap (measurable_scl κ2)
  rw [hmap1, hmap2, Measure.map_prod_map _ _ (measurable_scl κ1) (measurable_scl κ2), measureReal_def,
    Measure.map_apply hpm hEt, ← measureReal_def] at hT
  -- the preimage
  set e'' : Fin p → ℝ := fun k => e' k * ((√(κ1 k))⁻¹ * (√(κ2 k))⁻¹)
  set f'' : Fin p → ℝ := fun k => f' k * ((√(κ1 k))⁻¹ * (√(κ2 k))⁻¹)
  set Fp : Set ((Fin p → ℝ) × (Fin p → ℝ)) := {y | y.1 ∈ sF c1 t1 i0 w1 ∧ y.2 ∈ sF c2 t2 i1 w2 ∧
    |y.2 i0| ≤ B ∧ |y.1 i1| ≤ B ∧ |bil e'' y.1 y.2| ≤ τ ∧ |bil f'' y.1 y.2| ≤ τ}
  have hFp : MeasurableSet Fp := by
    have a1 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | z.1 ∈ sF c1 t1 i0 w1} :=
      measurable_fst (measurableSet_sF c1 t1 i0 w1)
    have a2 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | z.2 ∈ sF c2 t2 i1 w2} :=
      measurable_snd (measurableSet_sF c2 t2 i1 w2)
    have a3 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |z.2 i0| ≤ B} :=
      measurableSet_le (by fun_prop) measurable_const
    have a4 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |z.1 i1| ≤ B} :=
      measurableSet_le (by fun_prop) measurable_const
    have a5 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |bil e'' z.1 z.2| ≤ τ} :=
      measurableSet_le (measurable_bil e'').abs measurable_const
    have a6 : MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | |bil f'' z.1 z.2| ≤ τ} :=
      measurableSet_le (measurable_bil f'').abs measurable_const
    exact a1.inter (a2.inter (a3.inter (a4.inter (a5.inter a6))))
  have habs : ∀ (κ : ℝ) (x : ℝ), 0 < κ → (|(√κ)⁻¹ * x| ≤ B / √κ ↔ |x| ≤ B) := fun κ x hκ => by
    have hs : 0 < √κ := Real.sqrt_pos.2 hκ
    rw [abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_eq_div]
    exact div_le_div_iff_of_pos_right hs
  have hpre : Prod.map (scl κ1) (scl κ2) ⁻¹' Et =
      {y | y.1 i0 ∈ sI c1 t1 i0 A1 ℓ1} ∩ ({y | y.2 i1 ∈ sI c2 t2 i1 A2 ℓ2} ∩ Fp) := by
    ext y
    simp only [Set.mem_preimage, Prod.map_fst, Prod.map_snd, Set.mem_inter_iff, Set.mem_ofPred_eq, Et, Fp]
    rw [side_pre hκ1, side_pre hκ2, bil_scl, bil_scl]
    have h3 := habs (κ2 i0) (y.2 i0) (hκ2 i0)
    have h4 := habs (κ1 i1) (y.1 i1) (hκ1 i1)
    simp only [scl] at h3 h4 ⊢
    rw [h3, h4]
    tauto
  rw [hpre] at hT
  -- independence of `Fp` from the special coordinates
  have he''0 : e'' i0 = 0 := by simp [e'', e', drop2]
  have hf''0 : f'' i0 = 0 := by simp [f'', f', drop2]
  have he''1 : e'' i1 = 0 := by simp [e'', e', drop2]
  have hf''1 : f'' i1 = 0 := by simp [f'', f', drop2]
  have hind1 : ∀ y y' : (Fin p → ℝ) × (Fin p → ℝ), (∀ k, k ≠ i0 → y.1 k = y'.1 k) → y.2 = y'.2 →
      y ∈ {y : (Fin p → ℝ) × (Fin p → ℝ) | y.2 i1 ∈ sI c2 t2 i1 A2 ℓ2} ∩ Fp →
      y' ∈ {y : (Fin p → ℝ) × (Fin p → ℝ) | y.2 i1 ∈ sI c2 t2 i1 A2 ℓ2} ∩ Fp := by
    rintro y y' h1 h2 ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
    have hb : ∀ g : Fin p → ℝ, g i0 = 0 → bil g y.1 y.2 = bil g y'.1 y'.2 := fun g hg =>
      bil_congr fun k hk => ⟨h1 k fun h => hk (h ▸ hg), by rw [h2]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show y'.2 i1 ∈ sI c2 t2 i1 A2 ℓ2; rw [← h2]; exact hy0
    · show y'.1 ∈ sF c1 t1 i0 w1; exact side_Find _ _ _ _ _ _ h1 hy1
    · show y'.2 ∈ sF c2 t2 i1 w2; rw [← h2]; exact hy2
    · show |y'.2 i0| ≤ B; rw [← h2]; exact hy3
    · show |y'.1 i1| ≤ B; rw [← h1 i1 h01.symm]; exact hy4
    · show |bil e'' y'.1 y'.2| ≤ τ; rw [← hb e'' he''0]; exact hy5
    · show |bil f'' y'.1 y'.2| ≤ τ; rw [← hb f'' hf''0]; exact hy6
  have hind2 : ∀ y y' : (Fin p → ℝ) × (Fin p → ℝ), y.1 = y'.1 → (∀ k, k ≠ i1 → y.2 k = y'.2 k) →
      y ∈ Fp → y' ∈ Fp := by
    rintro y y' h1 h2 ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
    have hb : ∀ g : Fin p → ℝ, g i1 = 0 → bil g y.1 y.2 = bil g y'.1 y'.2 := fun g hg =>
      bil_congr fun k hk => ⟨by rw [h1], h2 k fun h => hk (h ▸ hg)⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show y'.1 ∈ sF c1 t1 i0 w1; rw [← h1]; exact hy1
    · show y'.2 ∈ sF c2 t2 i1 w2; exact side_Find _ _ _ _ _ _ h2 hy2
    · show |y'.2 i0| ≤ B; rw [← h2 i0 h01]; exact hy3
    · show |y'.1 i1| ≤ B; rw [← h1]; exact hy4
    · show |bil e'' y'.1 y'.2| ≤ τ; rw [← hb e'' he''1]; exact hy5
    · show |bil f'' y'.1 y'.2| ≤ τ; rw [← hb f'' hf''1]; exact hy6
  have hTm : MeasurableSet ({y : (Fin p → ℝ) × (Fin p → ℝ) | y.2 i1 ∈ sI c2 t2 i1 A2 ℓ2} ∩ Fp) :=
    (((measurable_pi_apply i1).comp measurable_snd) (measurableSet_sI c2 t2 i1 A2 ℓ2)).inter hFp
  rw [split_fst i0 (measurableSet_sI c1 t1 i0 A1 ℓ1) hTm hind1,
    split_snd i1 (measurableSet_sI c2 t2 i1 A2 ℓ2) hFp hind2] at hT
  -- `P(Fp) ≥ 1/2`
  have hFlow : 1 / 2 ≤ μ.real Fp := by
    have hcomp : Fpᶜ ⊆ (((({y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 ∈ (sF c1 t1 i0 w1)ᶜ} ∪
        {y | y.2 ∈ (sF c2 t2 i1 w2)ᶜ}) ∪ {y | B ≤ |y.2 i0|}) ∪ {y | B ≤ |y.1 i1|}) ∪
        {y | τ ≤ |∑ k, e'' k * (y.1 k * y.2 k)|}) ∪ {y | τ ≤ |∑ k, f'' k * (y.1 k * y.2 k)|} := by
      intro y hy
      simp only [Fp, bil, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hy
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases hy with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h.le)))
      · exact Or.inl (Or.inl (Or.inr h.le))
      · exact Or.inl (Or.inr h.le)
      · exact Or.inr h.le
    have m1 := prod_real_fst (p := p) _ (measurableSet_sF c1 t1 i0 w1).compl
    have m2 := prod_real_snd (p := p) _ (measurableSet_sF c2 t2 i1 w2).compl
    have m3 := prod_real_snd (p := p) {x | B ≤ |x i0|} (measurableSet_le measurable_const (by fun_prop))
    have m4 := prod_real_fst (p := p) {x | B ≤ |x i1|} (measurableSet_le measurable_const (by fun_prop))
    have c1' := side_F c1 t1 i0 hw1
    have c2' := side_F c2 t2 i1 hw2
    have c3 := cheb_coord (p := p) i0 hB
    have c4 := cheb_coord (p := p) i1 hB
    have c5 := cheb_bilin (p := p) e'' hτ
    have c6 := cheb_bilin (p := p) f'' hτ
    have hU := measureReal_mono (μ := μ) hcomp
    have u1 := measureReal_union_le (μ := μ) ((((({y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 ∈ (sF c1 t1 i0 w1)ᶜ} ∪
        {y | y.2 ∈ (sF c2 t2 i1 w2)ᶜ}) ∪ {y | B ≤ |y.2 i0|}) ∪ {y | B ≤ |y.1 i1|}) ∪
        {y | τ ≤ |∑ k, e'' k * (y.1 k * y.2 k)|})) {y | τ ≤ |∑ k, f'' k * (y.1 k * y.2 k)|}
    have u2 := measureReal_union_le (μ := μ) (((({y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 ∈ (sF c1 t1 i0 w1)ᶜ} ∪
        {y | y.2 ∈ (sF c2 t2 i1 w2)ᶜ}) ∪ {y | B ≤ |y.2 i0|}) ∪ {y | B ≤ |y.1 i1|}))
        {y | τ ≤ |∑ k, e'' k * (y.1 k * y.2 k)|}
    have u3 := measureReal_union_le (μ := μ) ((({y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 ∈ (sF c1 t1 i0 w1)ᶜ} ∪
        {y | y.2 ∈ (sF c2 t2 i1 w2)ᶜ}) ∪ {y | B ≤ |y.2 i0|})) {y | B ≤ |y.1 i1|}
    have u4 := measureReal_union_le (μ := μ) (({y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 ∈ (sF c1 t1 i0 w1)ᶜ} ∪
        {y | y.2 ∈ (sF c2 t2 i1 w2)ᶜ})) {y | B ≤ |y.2 i0|}
    have u5 := measureReal_union_le (μ := μ) {y : (Fin p → ℝ) × (Fin p → ℝ) | y.1 ∈ (sF c1 t1 i0 w1)ᶜ}
        {y | y.2 ∈ (sF c2 t2 i1 w2)ᶜ}
    have hc := probReal_compl_eq_one_sub (μ := μ) hFp
    simp only [Set.mem_ofPred_eq] at m3 m4
    have hB2 : 1 / B ^ 2 + 1 / B ^ 2 = 2 / B ^ 2 := by ring
    simp only [e', f'] at hbil
    linarith
  -- windows
  have hw1 := gauss_sq_window (B1 := κ1 i0 * A1) (B2 := κ1 i0 * (A1 + ℓ1)) (mul_nonneg (hκ1 i0).le hA1) hy1
  have hw2 := gauss_sq_window (B1 := κ2 i1 * A2) (B2 := κ2 i1 * (A2 + ℓ2)) (mul_nonneg (hκ2 i1).le hA2) hy2
  have hγ1 : (gaussianReal 0 1).real (sI c1 t1 i0 A1 ℓ1) = (gaussianReal 0 1).real {x | x ^ 2 ∈ Icc (κ1 i0 * A1) (κ1 i0 * (A1 + ℓ1))} := rfl
  have hγ2 : (gaussianReal 0 1).real (sI c2 t2 i1 A2 ℓ2) = (gaussianReal 0 1).real {x | x ^ 2 ∈ Icc (κ2 i1 * A2) (κ2 i1 * (A2 + ℓ2))} := rfl
  rw [hγ1, hγ2] at hT
  have hW1 : 0 ≤ (√(2 * π))⁻¹ * exp (-(√(κ1 i0 * A1) + 1) ^ 2 / 2) := by positivity
  have hW2 : 0 ≤ (√(2 * π))⁻¹ * exp (-(√(κ2 i1 * A2) + 1) ^ 2 / 2) := by positivity
  calc L1 * ((√(2 * π))⁻¹ * exp (-(√(κ1 i0 * A1) + 1) ^ 2 / 2)) *
        (L2 * ((√(2 * π))⁻¹ * exp (-(√(κ2 i1 * A2) + 1) ^ 2 / 2))) * (1 / 2)
      ≤ L1 * L2 * ((gaussianReal 0 1).real {x | x ^ 2 ∈ Icc (κ1 i0 * A1) (κ1 i0 * (A1 + ℓ1))} *
          ((gaussianReal 0 1).real {x | x ^ 2 ∈ Icc (κ2 i1 * A2) (κ2 i1 * (A2 + ℓ2))} * μ.real Fp)) := by
        have h1 := mul_le_mul hw1 (mul_le_mul hw2 hFlow (by norm_num) measureReal_nonneg)
          (mul_nonneg hW2 (by norm_num)) measureReal_nonneg
        calc _ = L1 * L2 * (((√(2 * π))⁻¹ * exp (-(√(κ1 i0 * A1) + 1) ^ 2 / 2)) *
              (((√(2 * π))⁻¹ * exp (-(√(κ2 i1 * A2) + 1) ^ 2 / 2)) * (1 / 2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hL1 hL2)
    _ ≤ μ.real Et := hT
    _ ≤ _ := measureReal_mono hsub

end PairTilt

/-! ### One side, from the hypotheses of `qlower_finite` -/

section Prep

open ProbabilityTheory

/-- The hypotheses of `qlower_finite` for one vector, with the Chebyshev budget `1/8` (instead of `1/2`) and a
lower bound `c_min ≤ |d_{k₀} − r|`. -/
structure QHyp {p : ℕ} (d : Fin p → ℝ) (r t ε η κmin κmax C L G cmin : ℝ) (k0 : Fin p) : Prop where
  hp2 : 2 ≤ p
  hε : 0 < ε
  hη : 0 < η
  hκmin : 0 < κmin
  hC : 0 < C
  hG : 0 ≤ G
  hcmin : 0 < cmin
  H0 : cmin ≤ |d k0 - r|
  H1 : ∀ k, κmin ≤ 1 + 2 * t * (d k - r) ∧ 1 + 2 * t * (d k - r) ≤ κmax ∧ |d k - r| ≤ C
  H2 : (1 / 2) * ((p : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (d k - r))) ≤ L + ε / 4
  H3 : 3 * |t| * η ≤ ε / 4
  H4 : (d k0 - r < 0 ∧ -(η * p) ≤ ∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))) ∨
    (0 < d k0 - r ∧ ∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r))) ≤ η * p)
  H5 : (1 + 2 * t * (d k0 - r)) * |∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))| /
    |d k0 - r| ≤ p * G
  H6 : 2 * √(p * G) + 1 ≤ κmin * (η * p) / C
  H7 : V4 * (p * (C / κmin) ^ 2) / (η * p) ^ 2 + V4 * (p * (1 / κmin) ^ 2) / (η * p) ^ 2 ≤ 1 / 8
  H8 : 3 * (η * p) ≤ ε * ((p - 1) / κmax - η * p)
  H8' : η * p < (p - 1) / κmax
  H9 : log (2 * √(2 * π)) + 1 ≤ p * ε / 4

set_option maxHeartbeats 1000000 in
/-- **One side of the pair, prepared** (the deterministic part of `qlower_finite`, unpacked). -/
lemma side_prep {p : ℕ} {d : Fin p → ℝ} {r t ε η κmin κmax C L G cmin : ℝ} {k0 : Fin p}
    (h : QHyp d r t ε η κmin κmax C L G cmin k0) :
    ∃ A ℓ : ℝ, 0 ≤ A ∧ 0 ≤ ℓ ∧
      (∀ x ∈ Icc A (A + ℓ), |(d k0 - r) * x + sM (fun k => d k - r) t k0| ≤ 2 * (η * p)) ∧
      (√((1 + 2 * t * (d k0 - r)) * A) + 1) ^ 2 ≤ (1 + 2 * t * (d k0 - r)) * (A + ℓ) ∧
      V4 * (∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r))) ^ 2) / (η * p) ^ 2 +
        V4 * (∑ k, (if k = k0 then 0 else 1 / (1 + 2 * t * (d k - r))) ^ 2) / (η * p) ^ 2 ≤ 1 / 8 ∧
      A + ℓ ≤ p * (G / κmin + η / cmin) ∧
      (∀ z : Fin p → ℝ, |∑ k, (d k - r) * z k ^ 2| ≤ 3 * (η * p) →
        sV (fun k => d k - r) t k0 - η * p ≤ ∑ k, z k ^ 2 →
        (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) ∈ Icc (r - ε) (r + ε) ∧ (p - 1) / κmax - η * p ≤ ∑ k, z k ^ 2) ∧
      exp (-(p * (L + G + ε))) ≤ exp (-(1 / 2) * ∑ k, log (1 + 2 * t * (d k - r))) *
        exp (-(3 * |t| * (η * p))) *
        ((√(2 * π))⁻¹ * exp (-(√((1 + 2 * t * (d k0 - r)) * A) + 1) ^ 2 / 2)) * (1 / 2) := by
  obtain ⟨hp2, hε, hη, hκmin, hC, hG, hcmin, H0, H1, H2, H3, H4, H5, H6, H7, H8, H8', H9⟩ := h
  classical
  set c : Fin p → ℝ := fun k => d k - r
  have hκ : ∀ k, 0 < 1 + 2 * t * c k := fun k => lt_of_lt_of_le hκmin (H1 k).1
  set c0 := c k0
  have hc0 : c0 ≠ 0 := by rcases H4 with h | h <;> [exact h.1.ne; exact h.1.ne']
  have hc0a : 0 < |c0| := abs_pos.2 hc0
  set M := ∑ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k))
  set κ0 := 1 + 2 * t * c0
  have hκ0 : 0 < κ0 := hκ k0
  set w := η * p
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hw : 0 < w := by positivity
  set A := max 0 (-M / c0)
  set ℓ := w / |c0|
  have hA : 0 ≤ A := le_max_left _ _
  have hℓ : 0 ≤ ℓ := by positivity
  -- the window: `|c₀ x + M| ≤ 2w` on `[A, A + ℓ]`
  have hwin : ∀ x ∈ Icc A (A + ℓ), |c0 * x + M| ≤ 2 * w := by
    intro x hx
    have hxs : |x - (-M / c0)| ≤ 2 * ℓ := by
      have h1 : |A - (-M / c0)| ≤ ℓ := by
        rcases H4 with ⟨hneg, hM⟩ | ⟨hpos, hM⟩
        · have habs : |c0| = -c0 := abs_of_neg hneg
          by_cases h0 : 0 ≤ -M / c0
          · simp [A, max_eq_right h0]; positivity
          · push Not at h0
            rw [show A = 0 from max_eq_left h0.le, zero_sub, abs_neg, abs_of_neg h0]
            simp only [ℓ, habs]
            have e : -(-M / c0) = (-M) / (-c0) := by field_simp
            rw [e, div_le_div_iff_of_pos_right (by linarith)]
            linarith
        · have habs : |c0| = c0 := abs_of_pos hpos
          by_cases h0 : 0 ≤ -M / c0
          · simp [A, max_eq_right h0]; positivity
          · push Not at h0
            rw [show A = 0 from max_eq_left h0.le, zero_sub, abs_neg, abs_of_neg h0]
            simp only [ℓ, habs]
            rw [neg_div, neg_neg, div_le_div_iff_of_pos_right hpos]
            linarith
      have h2 : |x - A| ≤ ℓ := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      calc |x - (-M / c0)| = |(x - A) + (A - (-M / c0))| := by ring_nf
        _ ≤ |x - A| + |A - (-M / c0)| := abs_add_le _ _
        _ ≤ 2 * ℓ := by linarith
    have : c0 * x + M = c0 * (x - (-M / c0)) := by field_simp; ring
    rw [this, abs_mul]
    calc |c0| * |x - (-M / c0)| ≤ |c0| * (2 * ℓ) := mul_le_mul_of_nonneg_left hxs (abs_nonneg _)
      _ = 2 * w := by simp only [ℓ]; field_simp
  -- `κ₀ A ≤ p G`
  have hκA : κ0 * A ≤ p * G := by
    by_cases h0 : 0 ≤ -M / c0
    · rw [show A = -M / c0 from max_eq_right h0]
      have : κ0 * (-M / c0) ≤ κ0 * |M| / |c0| := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hκ0.le
        calc -M / c0 ≤ |-M / c0| := le_abs_self _
          _ = |M| / |c0| := by rw [abs_div, abs_neg]
      exact this.trans H5
    · push Not at h0
      rw [show A = 0 from max_eq_left h0.le, mul_zero]; positivity
  -- the condition on `√(κ₀A)`
  have hy : (√(κ0 * A) + 1) ^ 2 ≤ κ0 * (A + ℓ) := by
    have hsq : √(κ0 * A) ≤ √(p * G) := Real.sqrt_le_sqrt hκA
    have hκℓ : κmin * w / C ≤ κ0 * ℓ := by
      simp only [ℓ]
      rw [mul_div_assoc']
      have hc0C : |c0| ≤ C := (H1 k0).2.2
      have h1 : κmin * w ≤ κ0 * w := mul_le_mul_of_nonneg_right (H1 k0).1 hw.le
      calc κmin * w / C ≤ κ0 * w / C := div_le_div_of_nonneg_right h1 hC.le
        _ ≤ κ0 * w / |c0| := div_le_div_of_nonneg_left (by positivity) hc0a hc0C
    have hs0 : 0 ≤ √(κ0 * A) := sqrt_nonneg _
    have e : (√(κ0 * A) + 1) ^ 2 = κ0 * A + (2 * √(κ0 * A) + 1) := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg hκ0.le hA)]; ring
    rw [e, mul_add]
    have : 2 * √(κ0 * A) + 1 ≤ κ0 * ℓ := by linarith
    linarith
  -- Chebyshev
  have hcheb : V4 * (∑ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k)) ^ 2) / w ^ 2 +
      V4 * (∑ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2) / w ^ 2 ≤ 1 / 8 := by
    have hV4 : 0 ≤ V4 := variance_nonneg _ _
    have hs1 : ∑ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k)) ^ 2 ≤ p * (C / κmin) ^ 2 := by
      have : ∀ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k)) ^ 2 ≤ (C / κmin) ^ 2 := fun k => by
        split_ifs
        · simp; positivity
        · rw [div_pow]
          have h1 : c k ^ 2 ≤ C ^ 2 := by
            have := (H1 k).2.2; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          have h2 : κmin ^ 2 ≤ (1 + 2 * t * c k) ^ 2 := pow_le_pow_left₀ hκmin.le (H1 k).1 2
          rw [div_pow]
          exact div_le_div₀ (sq_nonneg _) h1 (by positivity) h2
      calc _ ≤ ∑ _k : Fin p, (C / κmin) ^ 2 := Finset.sum_le_sum fun k _ => this k
        _ = _ := by simp
    have hs2 : ∑ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2 ≤ p * (1 / κmin) ^ 2 := by
      have : ∀ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2 ≤ (1 / κmin) ^ 2 := fun k => by
        split_ifs
        · simp; positivity
        · exact pow_le_pow_left₀ (by have := hκ k; positivity)
            (one_div_le_one_div_of_le hκmin (H1 k).1) 2
      calc _ ≤ ∑ _k : Fin p, (1 / κmin) ^ 2 := Finset.sum_le_sum fun k _ => this k
        _ = _ := by simp
    have e1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hV4) (sq_nonneg w)
    have e2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hV4) (sq_nonneg w)
    linarith
  -- the target event contains the event of `gauss_lower`
  set V := ∑ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k))
  have hV : (p - 1) / κmax ≤ V := by
    have : ∀ k, (if k = k0 then (0 : ℝ) else 1 / κmax) ≤ (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) :=
      fun k => by
        split_ifs
        · exact le_rfl
        · exact one_div_le_one_div_of_le (hκ k) (H1 k).2.1
    calc (p - 1) / κmax = ∑ k, (if k = k0 then (0 : ℝ) else 1 / κmax) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.cast_sub (by omega)]
          ring
      _ ≤ V := Finset.sum_le_sum fun k _ => this k
  have hsub : {z : Fin p → ℝ | |∑ k, c k * z k ^ 2| ≤ 3 * w ∧ V - w ≤ ∑ k, z k ^ 2} ⊆
      {z | (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) ∈ Icc (r - ε) (r + ε)} := by
    intro z ⟨h1, h2⟩
    have hpos : 0 < ∑ k, z k ^ 2 := by linarith
    have e : (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) - r = (∑ k, c k * z k ^ 2) / (∑ k, z k ^ 2) := by
      field_simp
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp only [c]; ring
    have h3 : |∑ k, c k * z k ^ 2| ≤ ε * ∑ k, z k ^ 2 := by
      calc |∑ k, c k * z k ^ 2| ≤ 3 * w := h1
        _ ≤ ε * ((p - 1) / κmax - w) := H8
        _ ≤ ε * (V - w) := by have := hε.le; nlinarith
        _ ≤ ε * ∑ k, z k ^ 2 := by nlinarith
    have h4 : |(∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) - r| ≤ ε := by
      rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact h3
    rw [abs_le] at h4
    exact ⟨by linarith, by linarith⟩
  have hAℓ : A + ℓ ≤ p * (G / κmin + η / cmin) := by
    have h1 : A ≤ p * G / κmin := by
      rw [le_div_iff₀ hκmin]
      calc A * κmin ≤ A * κ0 := mul_le_mul_of_nonneg_left (H1 k0).1 hA
        _ = κ0 * A := by ring
        _ ≤ p * G := hκA
    have h2 : ℓ ≤ η * p / cmin := by
      simp only [ℓ, w]
      exact div_le_div_of_nonneg_left (by positivity) hcmin H0
    have e : (p : ℝ) * (G / κmin + η / cmin) = p * G / κmin + η * p / cmin := by ring
    linarith
  refine ⟨A, ℓ, hA, hℓ, hwin, hy, hcheb, hAℓ, fun z h1 h2 => ⟨hsub ⟨h1, h2⟩, le_trans (by have : sV c t k0 = V := rfl; linarith) h2⟩, ?_⟩
  -- the exponent
  have hsumL : (1 / 2) * ∑ k, log (1 + 2 * t * c k) ≤ p * (L + ε / 4) := by
    have : (p : ℝ) * ((1 / 2) * ((p : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (d k - r)))) =
        (1 / 2) * ∑ k, log (1 + 2 * t * c k) := by
      simp only [c]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left H2 (by positivity)
  have hsq2 : (√(κ0 * A) + 1) ^ 2 / 2 ≤ p * G + 1 := by
    have hs0 : 0 ≤ √(κ0 * A) := sqrt_nonneg _
    have e : (√(κ0 * A)) ^ 2 = κ0 * A := Real.sq_sqrt (mul_nonneg hκ0.le hA)
    nlinarith [sq_nonneg (√(κ0 * A) - 1)]
  have hconst : (1 / 2) * (√(2 * π))⁻¹ = exp (-log (2 * √(2 * π))) := by
    rw [exp_neg, exp_log (by positivity)]; field_simp
  have h3w : 3 * |t| * w ≤ p * (ε / 4) := by
    simp only [w]; have := mul_le_mul_of_nonneg_right H3 (by positivity : (0 : ℝ) ≤ p); nlinarith
  calc exp (-(p * (L + G + ε)))
      ≤ exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k) + -(3 * |t| * w) + -((√(κ0 * A) + 1) ^ 2 / 2) +
          -log (2 * √(2 * π))) := by
        refine exp_le_exp.2 ?_
        nlinarith
    _ = exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) * exp (-(3 * |t| * w)) *
          ((√(2 * π))⁻¹ * exp (-(√(κ0 * A) + 1) ^ 2 / 2)) * (1 / 2) := by
        rw [exp_add, exp_add, exp_add, ← hconst, neg_div]; ring

set_option maxHeartbeats 2000000 in
/-- **Finite-`p` pair bound.** Two vectors tilted towards the radii `r₁`, `r₂`, with distinct condensation
coordinates `k₀ ≠ k₁`, are nearly orthogonal both in the Euclidean and in the `d`-weighted inner product. -/
lemma pair_qlower_finite {p : ℕ} {d : Fin p → ℝ}
    {r1 t1 ε η1 κmin1 κmax1 C1 L1 G1 cmin1 r2 t2 η2 κmin2 κmax2 C2 L2 G2 cmin2 : ℝ} {k0 k1 : Fin p}
    (h01 : k0 ≠ k1) (h1 : QHyp d r1 t1 ε η1 κmin1 κmax1 C1 L1 G1 cmin1 k0)
    (h2 : QHyp d r2 t2 ε η2 κmin2 κmax2 C2 L2 G2 cmin2 k1)
    {E θ θ0 : ℝ} (hE : 1 ≤ E) (hdE : ∀ k, |d k| ≤ E) (hθ0 : 0 < θ0)
    (Hbil : 2 * (p * (E ^ 2 / (κmin1 * κmin2))) / (θ0 * p) ^ 2 ≤ 1 / 8)
    (HX : θ0 * p + (E * √(p * (G1 / κmin1 + η1 / cmin1)) * (4 / √κmin2) +
        E * (4 / √κmin1) * √(p * (G2 / κmin2 + η2 / cmin2))) ≤
      θ * √(((p - 1) / κmax1 - η1 * p) * ((p - 1) / κmax2 - η2 * p))) :
    exp (-(p * (L1 + G1 + ε))) * exp (-(p * (L2 + G2 + ε))) ≤ ((gaussPi p).prod (gaussPi p)).real {z |
      0 < ∑ k, z.1 k ^ 2 ∧ 0 < ∑ k, z.2 k ^ 2 ∧
      (∑ k, d k * z.1 k ^ 2) / (∑ k, z.1 k ^ 2) ∈ Icc (r1 - ε) (r1 + ε) ∧
      (∑ k, d k * z.2 k ^ 2) / (∑ k, z.2 k ^ 2) ∈ Icc (r2 - ε) (r2 + ε) ∧
      |∑ k, z.1 k * z.2 k| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2) ∧
      |∑ k, d k * (z.1 k * z.2 k)| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2)} := by
  obtain ⟨A1, ℓ1, hA1, hℓ1, hwin1, hy1, hcheb1, hAℓ1, hsub1, hexp1⟩ := side_prep h1
  obtain ⟨A2, ℓ2, hA2, hℓ2, hwin2, hy2, hcheb2, hAℓ2, hsub2, hexp2⟩ := side_prep h2
  have hκ1 : ∀ k, 0 < 1 + 2 * t1 * (d k - r1) := fun k => lt_of_lt_of_le h1.hκmin (h1.H1 k).1
  have hκ2 : ∀ k, 0 < 1 + 2 * t2 * (d k - r2) := fun k => lt_of_lt_of_le h2.hκmin (h2.H1 k).1
  have hp0 : (0 : ℝ) < p := by have := h1.hp2; positivity
  have hw1 : 0 < η1 * p := mul_pos h1.hη hp0
  have hw2 : 0 < η2 * p := mul_pos h2.hη hp0
  have hτ : 0 < θ0 * p := mul_pos hθ0 hp0
  -- the bilinear Chebyshev budget
  have hsumb : ∀ g : Fin p → ℝ, (∀ k, |g k| ≤ E) →
      ∑ k, (drop2 k0 k1 g k * ((√(1 + 2 * t1 * (d k - r1)))⁻¹ * (√(1 + 2 * t2 * (d k - r2)))⁻¹)) ^ 2 ≤
        p * (E ^ 2 / (κmin1 * κmin2)) := by
    intro g hg
    have hk : ∀ k, (drop2 k0 k1 g k * ((√(1 + 2 * t1 * (d k - r1)))⁻¹ * (√(1 + 2 * t2 * (d k - r2)))⁻¹)) ^ 2 ≤
        E ^ 2 / (κmin1 * κmin2) := fun k => by
      have hg2 : drop2 k0 k1 g k ^ 2 ≤ E ^ 2 := by
        unfold drop2; split_ifs
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg k) 2
      have hs : ((√(1 + 2 * t1 * (d k - r1)))⁻¹ * (√(1 + 2 * t2 * (d k - r2)))⁻¹) ^ 2 =
          1 / ((1 + 2 * t1 * (d k - r1)) * (1 + 2 * t2 * (d k - r2))) := by
        rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (hκ1 k).le, Real.sq_sqrt (hκ2 k).le]; field_simp
      have hd : 1 / ((1 + 2 * t1 * (d k - r1)) * (1 + 2 * t2 * (d k - r2))) ≤ 1 / (κmin1 * κmin2) :=
        one_div_le_one_div_of_le (mul_pos h1.hκmin h2.hκmin)
          (mul_le_mul (h1.H1 k).1 (h2.H1 k).1 h2.hκmin.le (hκ1 k).le)
      rw [mul_pow, hs]
      calc drop2 k0 k1 g k ^ 2 * (1 / ((1 + 2 * t1 * (d k - r1)) * (1 + 2 * t2 * (d k - r2))))
          ≤ E ^ 2 * (1 / (κmin1 * κmin2)) :=
            mul_le_mul hg2 hd (one_div_nonneg.2 (mul_pos (hκ1 k) (hκ2 k)).le) (by positivity)
        _ = E ^ 2 / (κmin1 * κmin2) := by ring
    calc _ ≤ ∑ _k : Fin p, E ^ 2 / (κmin1 * κmin2) := Finset.sum_le_sum fun k _ => hk k
      _ = _ := by simp
  have hbil : (∑ k, (drop2 k0 k1 (fun _ => (1 : ℝ)) k * ((√(1 + 2 * t1 * (d k - r1)))⁻¹ *
        (√(1 + 2 * t2 * (d k - r2)))⁻¹)) ^ 2) / (θ0 * p) ^ 2 +
      (∑ k, (drop2 k0 k1 d k * ((√(1 + 2 * t1 * (d k - r1)))⁻¹ * (√(1 + 2 * t2 * (d k - r2)))⁻¹)) ^ 2) /
        (θ0 * p) ^ 2 ≤ 1 / 8 := by
    have a := div_le_div_of_nonneg_right (hsumb (fun _ => 1) fun k => by simpa using hE) (sq_nonneg (θ0 * p))
    have b := div_le_div_of_nonneg_right (hsumb d hdE) (sq_nonneg (θ0 * p))
    have e : 2 * (p * (E ^ 2 / (κmin1 * κmin2))) / (θ0 * p) ^ 2 =
        p * (E ^ 2 / (κmin1 * κmin2)) / (θ0 * p) ^ 2 + p * (E ^ 2 / (κmin1 * κmin2)) / (θ0 * p) ^ 2 := by ring
    linarith
  have hL := pair_gauss_lower (c1 := fun k => d k - r1) (c2 := fun k => d k - r2) hκ1 hκ2 h01 hw1 hw2 hA1 hA2
    (by norm_num : (0 : ℝ) < 4) hτ hwin1 hwin2 hy1 hy2 hcheb1 hcheb2 (fun _ => 1) d hbil (by norm_num)
  refine le_trans ?_ (hL.trans (measureReal_mono ?_))
  · -- the exponent
    have hS1 : 0 ≤ exp (-(1 / 2) * ∑ k, log (1 + 2 * t1 * (d k - r1))) * exp (-(3 * |t1| * (η1 * p))) *
        ((√(2 * π))⁻¹ * exp (-(√((1 + 2 * t1 * (d k0 - r1)) * A1) + 1) ^ 2 / 2)) := by positivity
    have hS2 : 0 ≤ exp (-(1 / 2) * ∑ k, log (1 + 2 * t2 * (d k - r2))) * exp (-(3 * |t2| * (η2 * p))) *
        ((√(2 * π))⁻¹ * exp (-(√((1 + 2 * t2 * (d k1 - r2)) * A2) + 1) ^ 2 / 2)) := by positivity
    have := mul_le_mul hexp1 hexp2 (by positivity) (by positivity)
    calc _ ≤ _ := this
      _ ≤ _ := by nlinarith
  · -- the target
    intro z hz
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hc1, hc2⟩ := hz
    obtain ⟨hr1, hV1⟩ := hsub1 z.1 a1 a2
    obtain ⟨hr2, hV2⟩ := hsub2 z.2 b1 b2
    have hV1p : 0 < (p - 1) / κmax1 - η1 * p := by linarith [h1.H8']
    have hV2p : 0 < (p - 1) / κmax2 - η2 * p := by linarith [h2.H8']
    have hroot : θ * √(((p - 1) / κmax1 - η1 * p) * ((p - 1) / κmax2 - η2 * p)) ≤
        θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2) := by
      have hθ : 0 ≤ θ := by
        by_contra hθ; push Not at hθ
        have h0 : 0 < θ0 * p + (E * √(p * (G1 / κmin1 + η1 / cmin1)) * (4 / √κmin2) +
            E * (4 / √κmin1) * √(p * (G2 / κmin2 + η2 / cmin2))) := by positivity
        have : θ * √(((p - 1) / κmax1 - η1 * p) * ((p - 1) / κmax2 - η2 * p)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hθ.le (sqrt_nonneg _)
        linarith
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hV1 hV2 hV2p.le (by linarith))) hθ
    have hX : ∀ g : Fin p → ℝ, (∀ k, |g k| ≤ E) →
        θ0 * p + (|g k0| * √(A1 + ℓ1) * (4 / √(1 + 2 * t2 * (d k0 - r2))) +
          |g k1| * (4 / √(1 + 2 * t1 * (d k1 - r1))) * √(A2 + ℓ2)) ≤
        θ0 * p + (E * √(p * (G1 / κmin1 + η1 / cmin1)) * (4 / √κmin2) +
          E * (4 / √κmin1) * √(p * (G2 / κmin2 + η2 / cmin2))) := by
      intro g hg
      have s1 : √(A1 + ℓ1) ≤ √(p * (G1 / κmin1 + η1 / cmin1)) := Real.sqrt_le_sqrt hAℓ1
      have s2 : √(A2 + ℓ2) ≤ √(p * (G2 / κmin2 + η2 / cmin2)) := Real.sqrt_le_sqrt hAℓ2
      have q1 : 4 / √(1 + 2 * t2 * (d k0 - r2)) ≤ 4 / √κmin2 :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 h2.hκmin) (Real.sqrt_le_sqrt (h2.H1 k0).1)
      have q2 : 4 / √(1 + 2 * t1 * (d k1 - r1)) ≤ 4 / √κmin1 :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 h1.hκmin) (Real.sqrt_le_sqrt (h1.H1 k1).1)
      have m1 : |g k0| * √(A1 + ℓ1) * (4 / √(1 + 2 * t2 * (d k0 - r2))) ≤
          E * √(p * (G1 / κmin1 + η1 / cmin1)) * (4 / √κmin2) :=
        mul_le_mul (mul_le_mul (hg k0) s1 (sqrt_nonneg _) (by linarith)) q1 (by positivity) (by positivity)
      have m2 : |g k1| * (4 / √(1 + 2 * t1 * (d k1 - r1))) * √(A2 + ℓ2) ≤
          E * (4 / √κmin1) * √(p * (G2 / κmin2 + η2 / cmin2)) :=
        mul_le_mul (mul_le_mul (hg k1) q2 (by positivity) (by linarith)) s2 (sqrt_nonneg _) (by positivity)
      linarith
    have he : bil (fun _ => (1 : ℝ)) z.1 z.2 = ∑ k, z.1 k * z.2 k := by simp [bil]
    refine ⟨by linarith, by linarith, hr1, hr2, ?_, ?_⟩
    · rw [← he]
      exact hc1.trans ((hX (fun _ => 1) fun k => by simpa using hE).trans (HX.trans hroot))
    · exact hc2.trans ((hX d hdE).trans (HX.trans hroot))

end Prep

/-! ### The pair from two Gaussian vectors -/

section GPair

open Matrix

variable {p : ℕ}

/-- A vector as a column. -/
def colv (v : Fin p → ℝ) : Mat p 1 := Matrix.of fun i _ => v i

lemma frob_colv (a b : Fin p → ℝ) : frob (colv a) (colv b) = a ⬝ᵥ b := by
  simp [frob, colv, dotProduct]

lemma sqn_colv (a : Fin p → ℝ) : sqn (colv a) = a ⬝ᵥ a := frob_colv a a

lemma mul_colv (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) : M * colv v = colv (M *ᵥ v) := by
  ext i j; simp [colv, Matrix.mul_apply, mulVec, dotProduct]

lemma dot_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (v w : Fin p → ℝ) :
    (O *ᵥ v) ⬝ᵥ (O *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]

/-- `z/|z|`. -/
def unitv (z : Fin p → ℝ) : Fin p → ℝ := (√(z ⬝ᵥ z))⁻¹ • z

/-- `ρ = x₁·x₂`. -/
def rho (z : (Fin p → ℝ) × (Fin p → ℝ)) : ℝ := unitv z.1 ⬝ᵥ unitv z.2

/-- `b = (x₂ − ρx₁)/√(1 − ρ²)`. -/
def bvG (z : (Fin p → ℝ) × (Fin p → ℝ)) : Fin p → ℝ := (√(1 - rho z ^ 2))⁻¹ • (unitv z.2 - rho z • unitv z.1)

/-- `w_σ = √((1+q)/2) x₁ + σ √((1−q)/2) b`. -/
def wv (q σ : ℝ) (z : (Fin p → ℝ) × (Fin p → ℝ)) : Fin p → ℝ :=
  √((1 + q) / 2) • unitv z.1 + (σ * √((1 - q) / 2)) • bvG z

/-- The pairs for which the construction is non-degenerate. -/
def Gd : Set ((Fin p → ℝ) × (Fin p → ℝ)) := {z | 0 < z.1 ⬝ᵥ z.1 ∧ 0 < z.2 ⬝ᵥ z.2 ∧ rho z ^ 2 < 1}

/-- The diagonal action of `O`. -/
def omap (O : Matrix (Fin p) (Fin p) ℝ) (z : (Fin p → ℝ) × (Fin p → ℝ)) : (Fin p → ℝ) × (Fin p → ℝ) :=
  (O *ᵥ z.1, O *ᵥ z.2)

lemma measurable_unitv : Measurable (unitv (p := p)) := by
  unfold unitv
  have : Measurable fun z : Fin p → ℝ => z ⬝ᵥ z := (continuous_id.dotProduct continuous_id).measurable
  fun_prop

lemma measurable_rho : Measurable (rho (p := p)) := by
  have h1 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => unitv z.1 := measurable_unitv.comp measurable_fst
  have h2 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => unitv z.2 := measurable_unitv.comp measurable_snd
  have hd : Continuous fun xy : (Fin p → ℝ) × (Fin p → ℝ) => xy.1 ⬝ᵥ xy.2 :=
    continuous_fst.dotProduct continuous_snd
  exact hd.measurable.comp (h1.prodMk h2)

lemma measurable_bvG : Measurable (bvG (p := p)) := by
  unfold bvG
  have := measurable_rho (p := p)
  have h1 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => unitv z.1 := measurable_unitv.comp measurable_fst
  have h2 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => unitv z.2 := measurable_unitv.comp measurable_snd
  fun_prop

lemma measurable_wv (q σ : ℝ) : Measurable (wv (p := p) q σ) := by
  unfold wv
  have h1 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => unitv z.1 := measurable_unitv.comp measurable_fst
  have h2 := measurable_bvG (p := p)
  fun_prop

lemma measurableSet_Gd : MeasurableSet (Gd (p := p)) := by
  have a1 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => z.1 ⬝ᵥ z.1 :=
    (continuous_fst.dotProduct continuous_fst).measurable
  have a2 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => z.2 ⬝ᵥ z.2 :=
    (continuous_snd.dotProduct continuous_snd).measurable
  unfold Gd
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) a1).inter
    ((measurableSet_lt (measurable_const (a := (0 : ℝ))) a2).inter
    (measurableSet_lt (measurable_rho.pow_const 2) (measurable_const (a := (1 : ℝ)))))

lemma unitv_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (z : Fin p → ℝ) :
    unitv (O *ᵥ z) = O *ᵥ unitv z := by
  simp only [unitv, dot_orth hO, mulVec_smul]

lemma rho_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (z : (Fin p → ℝ) × (Fin p → ℝ)) :
    rho (omap O z) = rho z := by
  simp only [rho, omap, unitv_orth hO, dot_orth hO]

lemma bvG_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (z : (Fin p → ℝ) × (Fin p → ℝ)) :
    bvG (omap O z) = O *ᵥ bvG z := by
  simp only [bvG, rho_orth hO, mulVec_smul, mulVec_sub]
  simp only [omap, unitv_orth hO]

lemma wv_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (q σ : ℝ) (z : (Fin p → ℝ) × (Fin p → ℝ)) :
    wv q σ (omap O z) = O *ᵥ wv q σ z := by
  simp only [wv, bvG_orth hO, mulVec_add, mulVec_smul]
  simp only [omap, unitv_orth hO]

lemma Gd_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (z : (Fin p → ℝ) × (Fin p → ℝ)) :
    omap O z ∈ Gd ↔ z ∈ Gd := by
  simp only [Gd, Set.mem_ofPred_eq, rho_orth hO]
  simp only [omap, dot_orth hO]

lemma unitv_dot {z : Fin p → ℝ} (h : 0 < z ⬝ᵥ z) : unitv z ⬝ᵥ unitv z = 1 := by
  simp only [unitv, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hs := Real.sqrt_pos.2 h
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma bvG_dots {z : (Fin p → ℝ) × (Fin p → ℝ)} (hz : z ∈ Gd) :
    unitv z.1 ⬝ᵥ bvG z = 0 ∧ bvG z ⬝ᵥ bvG z = 1 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have huu : unitv z.1 ⬝ᵥ unitv z.1 = 1 := unitv_dot h1
  have hvv : unitv z.2 ⬝ᵥ unitv z.2 = 1 := unitv_dot h2
  have huv : unitv z.1 ⬝ᵥ unitv z.2 = rho z := rfl
  have hvu : unitv z.2 ⬝ᵥ unitv z.1 = rho z := by rw [dotProduct_comm]; rfl
  have hs2 : 0 < 1 - rho z ^ 2 := by linarith
  have hsρ : √(1 - rho z ^ 2) ^ 2 = 1 - rho z ^ 2 := Real.sq_sqrt hs2.le
  have hsρ0 : √(1 - rho z ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs2).ne'
  unfold bvG
  simp only [dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct, smul_eq_mul, huu, hvv, huv, hvu]
  constructor
  · ring
  · field_simp
    nlinarith [hsρ]

/-- On `Gd`, `w_σ · w_τ = (1+q)/2 + στ(1−q)/2`. -/
lemma wv_dot {z : (Fin p → ℝ) × (Fin p → ℝ)} (hz : z ∈ Gd) {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) (σ τ : ℝ) :
    wv q σ z ⬝ᵥ wv q τ z = (1 + q) / 2 + σ * τ * ((1 - q) / 2) := by
  have huu : unitv z.1 ⬝ᵥ unitv z.1 = 1 := unitv_dot hz.1
  obtain ⟨hub, hbb⟩ := bvG_dots hz
  have hbu : bvG z ⬝ᵥ unitv z.1 = 0 := by rw [dotProduct_comm]; exact hub
  have hc : √((1 + q) / 2) ^ 2 = (1 + q) / 2 := Real.sq_sqrt (by linarith [hq.1])
  have hd : √((1 - q) / 2) ^ 2 = (1 - q) / 2 := Real.sq_sqrt (by linarith [hq.2])
  simp only [wv, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, huu, hub, hbu, hbb]
  linear_combination hc + σ * τ * hd

/-- The standard Gaussian on `ℝ^p` is invariant under orthogonal maps. -/
lemma gaussPi_map_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (gaussPi p).map (fun v => O *ᵥ v) = gaussPi p := by
  have hmv : Measurable fun v : Fin p → ℝ => O *ᵥ v := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hrot : Continuous fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2 := by
    have heq : (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) =
        fun g e => ∑ k : Fin p, O e.1 k * g (k, e.2) := by
      funext g e; simp [Matrix.mul_apply, Xof]
    rw [heq]; fun_prop
  rw [← (mp_col0 (p := p)).map_eq, Measure.map_map hmv (mp_col0 (p := p)).measurable]
  have e : (fun v => O *ᵥ v) ∘ col0 (p := p) = col0 ∘ fun g e => (O * Xof g) e.1 e.2 := by
    funext g; ext k; simp [col0, Xof, mulVec, dotProduct, Matrix.mul_apply]
  rw [e, ← Measure.map_map (mp_col0 (p := p)).measurable hrot.measurable, gaussV_map_orth hO]

lemma gpair_map_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    ((gaussPi p).prod (gaussPi p)).map (omap O) = (gaussPi p).prod (gaussPi p) := by
  have hmv : Measurable fun v : Fin p → ℝ => O *ᵥ v := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have : omap O = Prod.map (fun v => O *ᵥ v) (fun v => O *ᵥ v) := rfl
  rw [this, ← Measure.map_prod_map _ _ hmv hmv, gaussPi_map_orth hO]

end GPair

/-! ### From the Haar pair to the Gaussian pair -/

section HaarPair

open Matrix

variable {p : ℕ}


lemma continuous_quadF_mul (Λ : Matrix (Fin p) (Fin p) ℝ) :
    Continuous fun mv : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) => quadF Λ (mv.1ᵀ * colv mv.2) := by
  unfold quadF colv; fun_prop

lemma continuous_quadF_colv (Λ : Matrix (Fin p) (Fin p) ℝ) : Continuous fun v : Fin p → ℝ => quadF Λ (colv v) := by
  unfold quadF colv; fun_prop

lemma cv_colv (v : Fin p → ℝ) : cv (colv v) = v := rfl

lemma measurable_quadF_wv (Λ : Matrix (Fin p) (Fin p) ℝ) (q σ : ℝ) :
    Measurable fun x : Matrix (Fin p) (Fin p) ℝ × ((Fin p → ℝ) × (Fin p → ℝ)) =>
      quadF Λ (x.1ᵀ * colv (wv q σ x.2)) := by
  have hent : ∀ a, Measurable fun x : Matrix (Fin p) (Fin p) ℝ × ((Fin p → ℝ) × (Fin p → ℝ)) =>
      (x.1ᵀ *ᵥ wv q σ x.2) a := fun a => by
    simp only [mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun i _ => ((measurable_mat_entry i a).comp measurable_fst).mul
      ((measurable_pi_apply i).comp ((measurable_wv q σ).comp measurable_snd))
  have hvec : Measurable fun x : Matrix (Fin p) (Fin p) ℝ × ((Fin p → ℝ) × (Fin p → ℝ)) =>
      x.1ᵀ *ᵥ wv q σ x.2 := measurable_pi_iff.2 hent
  have hF : Continuous fun v : Fin p → ℝ => v ⬝ᵥ (Λ *ᵥ v) :=
    continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id)
  have e : (fun x : Matrix (Fin p) (Fin p) ℝ × ((Fin p → ℝ) × (Fin p → ℝ)) => quadF Λ (x.1ᵀ * colv (wv q σ x.2))) =
      (fun v : Fin p → ℝ => v ⬝ᵥ (Λ *ᵥ v)) ∘ fun x => x.1ᵀ *ᵥ wv q σ x.2 := by
    funext x; simp only [Function.comp, mul_colv, quadF_eq_dot, cv_colv]
  rw [e]; exact hF.measurable.comp hvec

lemma measurableSet_Sb (Λ : Matrix (Fin p) (Fin p) ℝ) (q y : ℝ) :
    MeasurableSet {x : Matrix (Fin p) (Fin p) ℝ × ((Fin p → ℝ) × (Fin p → ℝ)) | x.2 ∈ Gd ∧
      quadF Λ (x.1ᵀ * colv (wv q 1 x.2)) ≤ y ∧ quadF Λ (x.1ᵀ * colv (wv q (-1) x.2)) ≤ y} :=
  (measurable_snd measurableSet_Gd).inter ((measurableSet_le (measurable_quadF_wv Λ q 1) measurable_const).inter
      (measurableSet_le (measurable_quadF_wv Λ q (-1)) measurable_const))

lemma measurableSet_T (Λ : Matrix (Fin p) (Fin p) ℝ) (q y : ℝ) :
    MeasurableSet {z : (Fin p → ℝ) × (Fin p → ℝ) | z ∈ Gd ∧ quadF Λ (colv (wv q 1 z)) ≤ y ∧
      quadF Λ (colv (wv q (-1) z)) ≤ y} :=
  measurableSet_Gd.inter
    ((measurableSet_le ((continuous_quadF_colv Λ).measurable.comp (measurable_wv q 1)) measurable_const).inter
    (measurableSet_le ((continuous_quadF_colv Λ).measurable.comp (measurable_wv q (-1))) measurable_const))

set_option maxHeartbeats 1000000 in
/-- **Reduction to a Gaussian pair.** For `V` Haar on a coset of `SO(p)`, `p ≥ 3`, unit `u₁`, `u₂` with
`u₁·u₂ = q ∈ (−1,1)`: `P(Vᵀu₁ ∈ A_y, Vᵀu₂ ∈ A_y) ≥ P_z(z ∈ Gd, w₊(z) ∈ A_y, w₋(z) ∈ A_y)`. -/
theorem haar_pair_ge (hp : 3 ≤ p) {u₁ u₂ : Mat p 1} (hu₁ : sqn u₁ = 1) (hu₂ : sqn u₂ = 1) {q : ℝ}
    (hq : q ∈ Ioo (-1 : ℝ) 1) (hang : frob u₁ u₂ = q) (η : Measure (Matrix (Fin p) (Fin p) ℝ)) (hη : IsHaarSO p η)
    (V₀ : Matrix (Fin p) (Fin p) ℝ) (hV₀ : V₀ ∈ orthogonalGroup (Fin p) ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) (y : ℝ) :
    ((gaussPi p).prod (gaussPi p)).real {z | z ∈ Gd ∧ quadF Λ (colv (wv q 1 z)) ≤ y ∧
      quadF Λ (colv (wv q (-1) z)) ≤ y} ≤
    (haarCoset η V₀).real {V | quadF Λ (Vᵀ * u₁) ≤ y ∧ quadF Λ (Vᵀ * u₂) ≤ y} := by
  set i0 : Fin p := ⟨0, by omega⟩
  set i1 : Fin p := ⟨1, by omega⟩
  set i2 : Fin p := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have := hη.prob
  have hV₀m : Measurable fun V : Matrix (Fin p) (Fin p) ℝ => V₀ * V :=
    (continuous_const.matrix_mul continuous_id).measurable
  set η' := haarCoset η V₀
  have hη' : IsProbabilityMeasure η' :=
    (Measure.isProbabilityMeasure_map_iff hV₀m.aemeasurable).2 inferInstance
  have hV₀o : V₀ᵀ * V₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hV₀
  have hV₀o' : V₀ * V₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hV₀
  set g : Mat p 1 → Mat p 1 → ℝ≥0∞ := fun w₁ w₂ =>
    η' {V | quadF Λ (Vᵀ * w₁) ≤ y ∧ quadF Λ (Vᵀ * w₂) ≤ y}
  have hqc : ∀ w : Mat p 1, Continuous fun V : Matrix (Fin p) (Fin p) ℝ => quadF Λ (Vᵀ * w) := fun w => by
    unfold quadF; fun_prop
  have hset : ∀ (w₁ w₂ : Mat p 1), MeasurableSet
      {V : Matrix (Fin p) (Fin p) ℝ | quadF Λ (Vᵀ * w₁) ≤ y ∧ quadF Λ (Vᵀ * w₂) ≤ y} := fun w₁ w₂ =>
    ((isClosed_le (hqc w₁) continuous_const).inter (isClosed_le (hqc w₂) continuous_const)).measurableSet
  -- `g` is invariant under `SO(p)` (as in `lem_pairangle`)
  have hinv : ∀ w₁ w₂, ∀ O ∈ specialOrthogonalGroup (Fin p) ℝ, g (O * w₁) (O * w₂) = g w₁ w₂ := by
    intro w₁ w₂ O hO
    obtain ⟨hOo, hOd⟩ := (Matrix.mem_specialOrthogonalGroup_iff).1 hO
    have hOo' : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hOo
    set S := V₀ᵀ * Oᵀ * V₀
    have hS : S ∈ specialOrthogonalGroup (Fin p) ℝ := by
      refine (Matrix.mem_specialOrthogonalGroup_iff).2 ⟨(Matrix.mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
      · simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V₀ V₀ᵀ, hV₀o', Matrix.one_mul, ← Matrix.mul_assoc O Oᵀ, hOo', Matrix.one_mul, hV₀o]
      · have h := congrArg Matrix.det hV₀o
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        simp only [S, Matrix.det_mul, Matrix.det_transpose, hOd]
        linarith
    have hSm : Measurable fun W : Matrix (Fin p) (Fin p) ℝ => S * W :=
      (continuous_const.matrix_mul continuous_id).measurable
    simp only [g, η', haarCoset]
    rw [Measure.map_apply hV₀m (hset _ _), Measure.map_apply hV₀m (hset _ _)]
    conv_rhs => rw [← hη.inv S hS]
    rw [Measure.map_apply hSm (hV₀m (hset _ _))]
    congr 1
    ext W
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hVS : V₀ * (S * W) = Oᵀ * (V₀ * W) := by
      simp only [S, ← Matrix.mul_assoc, hV₀o', Matrix.one_mul]
    have e : ∀ w : Mat p 1, (V₀ * (S * W))ᵀ * w = (V₀ * W)ᵀ * (O * w) := fun w => by
      rw [hVS, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e, e]
  have hangle : ∀ (w₁ w₂ : Mat p 1), sqn w₁ = 1 → sqn w₂ = 1 → frob w₁ w₂ = q → g w₁ w₂ = g u₁ u₂ := by
    intro w₁ w₂ h1 h2 hc
    obtain ⟨O, hO, hO0, hO1⟩ := exists_SO_pair h01 h02 h12 h1 h2 hc hq
    obtain ⟨O', hO', hO0', hO1'⟩ := exists_SO_pair h01 h02 h12 hu₁ hu₂ hang hq
    rw [← hO0, ← hO1, hinv _ _ O hO, ← hO0', ← hO1', hinv _ _ O' hO']
  -- `V` is orthogonal almost surely
  have hae : ∀ᵐ V ∂η', V * Vᵀ = 1 := by
    have hms : MeasurableSet {V : Matrix (Fin p) (Fin p) ℝ | V * Vᵀ = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [show η' = η.map fun V => V₀ * V from rfl, ae_map_iff hV₀m.aemeasurable hms]
    filter_upwards [hη.supp] with W hW
    have hW' : W * Wᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).1 ((Matrix.mem_specialOrthogonalGroup_iff).1 hW).1
    show V₀ * W * (V₀ * W)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, hV₀o']
  -- the joint event
  set ν := (gaussPi p).prod (gaussPi p)
  set T : Set ((Fin p → ℝ) × (Fin p → ℝ)) := {z | z ∈ Gd ∧ quadF Λ (colv (wv q 1 z)) ≤ y ∧
      quadF Λ (colv (wv q (-1) z)) ≤ y}
  set Sb : Set (Matrix (Fin p) (Fin p) ℝ × ((Fin p → ℝ) × (Fin p → ℝ))) :=
    {x | x.2 ∈ Gd ∧ quadF Λ (x.1ᵀ * colv (wv q 1 x.2)) ≤ y ∧ quadF Λ (x.1ᵀ * colv (wv q (-1) x.2)) ≤ y}
  have hSb : MeasurableSet Sb := measurableSet_Sb Λ q y
  have hT : MeasurableSet T := measurableSet_T Λ q y
  -- (1) the sections in `z` all have measure `ν(T)`
  have h1 : (η'.prod ν) Sb = ν T := by
    rw [Measure.prod_apply hSb]
    have h : ∀ᵐ V ∂η', ν (Prod.mk V ⁻¹' Sb) = ν T := by
      filter_upwards [hae] with V hV
      have hO : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hV
      have hpre : Prod.mk V ⁻¹' Sb = omap Vᵀ ⁻¹' T := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sb, T, mul_colv, ← wv_orth hO, Gd_orth hO]
      have hom : Measurable (omap (p := p) Vᵀ) :=
        ((Continuous.matrix_mulVec continuous_const continuous_fst).prodMk
          (Continuous.matrix_mulVec continuous_const continuous_snd)).measurable
      rw [hpre, ← Measure.map_apply hom hT, gpair_map_orth hO]
    rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]
  -- (2) the sections in `V` are at most `g(u₁, u₂)`
  have h2 : (η'.prod ν) Sb ≤ g u₁ u₂ := by
    rw [Measure.prod_apply_symm hSb]
    have hle : ∀ z, η' ((fun V => (V, z)) ⁻¹' Sb) ≤ g u₁ u₂ := by
      intro z
      by_cases hz : z ∈ Gd
      · have hpre : (fun V => (V, z)) ⁻¹' Sb =
            {V | quadF Λ (Vᵀ * colv (wv q 1 z)) ≤ y ∧ quadF Λ (Vᵀ * colv (wv q (-1) z)) ≤ y} := by
          ext V; simp [Sb, hz]
        rw [hpre]
        refine le_of_eq (hangle _ _ ?_ ?_ ?_)
        · rw [sqn_colv, wv_dot hz hq]; ring
        · rw [sqn_colv, wv_dot hz hq]; ring
        · rw [frob_colv, wv_dot hz hq]; ring
      · have hpre : (fun V => (V, z)) ⁻¹' Sb = ∅ := by
          ext V; simp [Sb, hz]
        rw [hpre, measure_empty]; exact bot_le
    calc ∫⁻ z, η' ((fun V => (V, z)) ⁻¹' Sb) ∂ν ≤ ∫⁻ _z, g u₁ u₂ ∂ν := lintegral_mono hle
      _ = g u₁ u₂ := by rw [lintegral_const, measure_univ, mul_one]
  have hfin : ν T ≤ g u₁ u₂ := h1 ▸ h2
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hfin

end HaarPair

/-! ### Rank-two algebra -/

section Algebra

open Matrix

variable {p : ℕ}

set_option maxHeartbeats 1000000 in
/-- The scalar part of the rank-two bound. -/
lemma rank2_real {Q11 Q22 Q12 ρ θ K q σ A1 A2 : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) (hθ : 0 ≤ θ) (hθ2 : θ ≤ 1 / 2)
    (hρ : |ρ| ≤ θ) (h12 : |Q12| ≤ θ) (h11 : |Q11| ≤ K) (h22 : |Q22| ≤ K) (h11u : Q11 ≤ A1) (h22u : Q22 ≤ A2)
    (hσ : σ ^ 2 = 1) :
    √((1 + q) / 2) ^ 2 * Q11 +
      (σ * √((1 - q) / 2)) ^ 2 * ((√(1 - ρ ^ 2))⁻¹ * ((√(1 - ρ ^ 2))⁻¹ * (Q22 - ρ * Q12 - ρ * (Q12 - ρ * Q11)))) +
      2 * (√((1 + q) / 2) * (σ * √((1 - q) / 2))) * ((√(1 - ρ ^ 2))⁻¹ * (Q12 - ρ * Q11)) ≤
    ((1 + q) * A1 + (1 - q) * A2) / 2 + 6 * θ * (1 + K) := by
  have hρ2 : ρ ^ 2 ≤ θ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  have hθ2' : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have hs2 : 0 < 1 - ρ ^ 2 := by linarith
  have hsρ : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hs2.le
  have hsρ0 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hs2
  have hsρ1 : 1 / 2 ≤ √(1 - ρ ^ 2) := by
    rw [show (1 : ℝ) / 2 = √(1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  generalize √(1 - ρ ^ 2) = sρ at hsρ hsρ0 hsρ1
  have hc2 : √((1 + q) / 2) ^ 2 = (1 + q) / 2 := Real.sq_sqrt (by linarith [hq.1])
  have he2 : √((1 - q) / 2) ^ 2 = (1 - q) / 2 := Real.sq_sqrt (by linarith [hq.2])
  have hc0 : 0 ≤ √((1 + q) / 2) := Real.sqrt_nonneg _
  have he0 : 0 ≤ √((1 - q) / 2) := Real.sqrt_nonneg _
  have hc1 : √((1 + q) / 2) ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [hq.2])
  have he1 : √((1 - q) / 2) ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [hq.1])
  generalize √((1 + q) / 2) = c at hc2 hc0 hc1
  generalize √((1 - q) / 2) = e at he2 he0 he1
  have hσe : (σ * e) ^ 2 = e ^ 2 := by rw [mul_pow, hσ, one_mul]
  have hσ1 : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  rw [hσe]
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) h11
  have hinv2 : sρ⁻¹ * sρ⁻¹ = 1 / (1 - ρ ^ 2) := by rw [← hsρ]; field_simp
  have hbbdev : |sρ⁻¹ * (sρ⁻¹ * (Q22 - ρ * Q12 - ρ * (Q12 - ρ * Q11))) - Q22| ≤ 2 * θ * (1 + K) := by
    have e1 : sρ⁻¹ * (sρ⁻¹ * (Q22 - ρ * Q12 - ρ * (Q12 - ρ * Q11))) - Q22 =
        (ρ ^ 2 * Q22 - 2 * ρ * Q12 + ρ ^ 2 * Q11) / (1 - ρ ^ 2) := by
      rw [← mul_assoc, hinv2]; field_simp; ring
    rw [e1, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    have hρa : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
    have t1 : |ρ ^ 2 * Q22| ≤ θ * (θ * K) := by
      rw [abs_mul, abs_pow]
      have a := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
      calc |ρ| ^ 2 * |Q22| ≤ θ ^ 2 * K := mul_le_mul a h22 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have t2 : |2 * ρ * Q12| ≤ 2 * (θ * θ) := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul hρ h12 (abs_nonneg _) hθ
      linarith
    have t3 : |ρ ^ 2 * Q11| ≤ θ * (θ * K) := by
      rw [abs_mul, abs_pow]
      have a := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
      calc |ρ| ^ 2 * |Q11| ≤ θ ^ 2 * K := mul_le_mul a h11 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have ht : |ρ ^ 2 * Q22 - 2 * ρ * Q12 + ρ ^ 2 * Q11| ≤ 2 * θ * θ * (1 + K) := by
      calc _ ≤ |ρ ^ 2 * Q22 - 2 * ρ * Q12| + |ρ ^ 2 * Q11| := abs_add_le _ _
        _ ≤ |ρ ^ 2 * Q22| + |2 * ρ * Q12| + |ρ ^ 2 * Q11| := by
          linarith [abs_sub (ρ ^ 2 * Q22) (2 * ρ * Q12)]
        _ ≤ _ := by nlinarith
    have h3 : θ ≤ 1 - ρ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * θ * (1 + K))
    nlinarith
  have h1bdev : |sρ⁻¹ * (Q12 - ρ * Q11)| ≤ 2 * θ * (1 + K) := by
    rw [abs_mul, abs_inv, abs_of_pos hsρ0]
    have hnum : |Q12 - ρ * Q11| ≤ θ * (1 + K) := by
      calc |Q12 - ρ * Q11| ≤ |Q12| + |ρ * Q11| := abs_sub _ _
        _ ≤ θ + θ * K := by
          rw [abs_mul]; have := mul_le_mul hρ h11 (abs_nonneg _) hθ; linarith
        _ = _ := by ring
    have hinv : sρ⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hsρ0 (by norm_num)]; linarith
    calc sρ⁻¹ * |Q12 - ρ * Q11| ≤ 2 * (θ * (1 + K)) :=
          mul_le_mul hinv hnum (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hA : c ^ 2 * Q11 ≤ (1 + q) / 2 * A1 := by
    rw [hc2]; exact mul_le_mul_of_nonneg_left h11u (by linarith [hq.1])
  have hB : e ^ 2 * (sρ⁻¹ * (sρ⁻¹ * (Q22 - ρ * Q12 - ρ * (Q12 - ρ * Q11)))) ≤
      (1 - q) / 2 * A2 + 2 * θ * (1 + K) := by
    rw [he2]
    have := (abs_le.1 hbbdev).2
    have h0 : 0 ≤ (1 - q) / 2 := by linarith [hq.2]
    have h1 : (1 - q) / 2 ≤ 1 := by linarith [hq.1]
    have h2 : 0 ≤ 2 * θ * (1 + K) := by positivity
    nlinarith
  have hC : 2 * (c * (σ * e)) * (sρ⁻¹ * (Q12 - ρ * Q11)) ≤ 4 * θ * (1 + K) := by
    have hce : |2 * (c * (σ * e))| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, hσ1, abs_of_nonneg hc0, abs_of_nonneg he0]
      nlinarith
    calc 2 * (c * (σ * e)) * (sρ⁻¹ * (Q12 - ρ * Q11)) ≤ |2 * (c * (σ * e)) * (sρ⁻¹ * (Q12 - ρ * Q11))| :=
          le_abs_self _
      _ = |2 * (c * (σ * e))| * |sρ⁻¹ * (Q12 - ρ * Q11)| := abs_mul _ _
      _ ≤ 2 * (2 * θ * (1 + K)) := mul_le_mul hce h1bdev (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  linarith

lemma dmul_smul_dot (d z w : Fin p → ℝ) (a b : ℝ) : (d * (a • z)) ⬝ᵥ (b • w) = a * b * ((d * z) ⬝ᵥ w) := by
  simp only [mul_smul_comm, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

lemma dmul_dot_sum (d z w : Fin p → ℝ) : (d * z) ⬝ᵥ w = ∑ k, d k * (z k * w k) := by
  simp only [dotProduct, Pi.mul_apply]; exact Finset.sum_congr rfl fun k _ => by ring

lemma dmul_symm (d a b : Fin p → ℝ) : (d * a) ⬝ᵥ b = (d * b) ⬝ᵥ a := by
  rw [dmul_dot_sum, dmul_dot_sum]; exact Finset.sum_congr rfl fun k _ => by ring

lemma dot_eq_sum_sq (z : Fin p → ℝ) : z ⬝ᵥ z = ∑ k, z k ^ 2 := by
  simp [dotProduct, pow_two]

/-- `w_σᵀ D w_σ` through the inner products of `x₁` and `b`. -/
lemma wv_quad (d : Fin p → ℝ) (q σ : ℝ) (z : (Fin p → ℝ) × (Fin p → ℝ)) :
    (d * wv q σ z) ⬝ᵥ wv q σ z = √((1 + q) / 2) ^ 2 * ((d * unitv z.1) ⬝ᵥ unitv z.1) +
      (σ * √((1 - q) / 2)) ^ 2 * ((d * bvG z) ⬝ᵥ bvG z) +
      2 * (√((1 + q) / 2) * (σ * √((1 - q) / 2))) * ((d * unitv z.1) ⬝ᵥ bvG z) := by
  unfold wv
  simp only [mul_add, dotProduct_add, add_dotProduct, dmul_smul_dot]
  rw [dmul_symm d (bvG z) (unitv z.1)]
  ring

lemma bvG_quad (d : Fin p → ℝ) (z : (Fin p → ℝ) × (Fin p → ℝ)) :
    (d * bvG z) ⬝ᵥ bvG z = (√(1 - rho z ^ 2))⁻¹ * ((√(1 - rho z ^ 2))⁻¹ *
      ((d * unitv z.2) ⬝ᵥ unitv z.2 - rho z * ((d * unitv z.1) ⬝ᵥ unitv z.2) -
        rho z * ((d * unitv z.1) ⬝ᵥ unitv z.2 - rho z * ((d * unitv z.1) ⬝ᵥ unitv z.1)))) ∧
    (d * unitv z.1) ⬝ᵥ bvG z = (√(1 - rho z ^ 2))⁻¹ *
      ((d * unitv z.1) ⬝ᵥ unitv z.2 - rho z * ((d * unitv z.1) ⬝ᵥ unitv z.1)) := by
  unfold bvG
  constructor
  · rw [dmul_smul_dot]
    simp only [mul_sub, dotProduct_sub, sub_dotProduct, mul_smul_comm, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    rw [dmul_symm d (unitv z.2) (unitv z.1)]
    ring
  · simp only [mul_sub, dotProduct_smul, dotProduct_sub, smul_eq_mul]

lemma dot_unitv (d z w : Fin p → ℝ) :
    (d * unitv z) ⬝ᵥ unitv w = (∑ k, d k * (z k * w k)) / (√(∑ k, z k ^ 2) * √(∑ k, w k ^ 2)) := by
  rw [unitv, unitv, dmul_smul_dot, dmul_dot_sum, dot_eq_sum_sq, dot_eq_sum_sq, div_eq_inv_mul, mul_inv]

lemma dot_unitv_self (d z : Fin p → ℝ) (hz : 0 < ∑ k, z k ^ 2) :
    (d * unitv z) ⬝ᵥ unitv z = (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) := by
  rw [dot_unitv, ← Real.sqrt_mul hz.le, Real.sqrt_mul_self hz.le]
  congr 1; exact Finset.sum_congr rfl fun k _ => by ring

lemma rho_eq (z : (Fin p → ℝ) × (Fin p → ℝ)) :
    rho z = (∑ k, z.1 k * z.2 k) / (√(∑ k, z.1 k ^ 2) * √(∑ k, z.2 k ^ 2)) := by
  have h := dot_unitv (fun _ => (1 : ℝ)) z.1 z.2
  have e : (fun _ => (1 : ℝ)) * unitv z.1 = unitv z.1 := by funext k; simp
  rw [e] at h
  simp only [one_mul] at h
  exact h

/-- **Rank-two bound.** -/
lemma pair_quad_le {d : Fin p → ℝ} {z : (Fin p → ℝ) × (Fin p → ℝ)} {q r1 r2 ε θ K : ℝ}
    (hq : q ∈ Ioo (-1 : ℝ) 1) (hθ : 0 ≤ θ) (hθ2 : θ ≤ 1 / 2) (hK1 : |r1| + ε ≤ K) (hK2 : |r2| + ε ≤ K)
    (hz1 : 0 < ∑ k, z.1 k ^ 2) (hz2 : 0 < ∑ k, z.2 k ^ 2)
    (hr1 : (∑ k, d k * z.1 k ^ 2) / (∑ k, z.1 k ^ 2) ∈ Icc (r1 - ε) (r1 + ε))
    (hr2 : (∑ k, d k * z.2 k ^ 2) / (∑ k, z.2 k ^ 2) ∈ Icc (r2 - ε) (r2 + ε))
    (hc1 : |∑ k, z.1 k * z.2 k| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2))
    (hc2 : |∑ k, d k * (z.1 k * z.2 k)| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2)) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    z ∈ Gd ∧ (d * wv q σ z) ⬝ᵥ wv q σ z ≤ ((1 + q) * (r1 + ε) + (1 - q) * (r2 + ε)) / 2 + 6 * θ * (1 + K) := by
  have hsN0 : 0 < √(∑ k, z.1 k ^ 2) * √(∑ k, z.2 k ^ 2) :=
    mul_pos (Real.sqrt_pos.2 hz1) (Real.sqrt_pos.2 hz2)
  rw [Real.sqrt_mul hz1.le] at hc1 hc2
  have hρ : |rho z| ≤ θ := by
    rw [rho_eq, abs_div, abs_of_pos hsN0, div_le_iff₀ hsN0]; exact hc1
  have h12 : |(d * unitv z.1) ⬝ᵥ unitv z.2| ≤ θ := by
    rw [dot_unitv, abs_div, abs_of_pos hsN0, div_le_iff₀ hsN0]; exact hc2
  have h11 : |(d * unitv z.1) ⬝ᵥ unitv z.1| ≤ K := by
    rw [dot_unitv_self d z.1 hz1, abs_le]
    constructor <;> linarith [hr1.1, hr1.2, neg_abs_le r1, le_abs_self r1]
  have h22 : |(d * unitv z.2) ⬝ᵥ unitv z.2| ≤ K := by
    rw [dot_unitv_self d z.2 hz2, abs_le]
    constructor <;> linarith [hr2.1, hr2.2, neg_abs_le r2, le_abs_self r2]
  have h11u : (d * unitv z.1) ⬝ᵥ unitv z.1 ≤ r1 + ε := by rw [dot_unitv_self d z.1 hz1]; exact hr1.2
  have h22u : (d * unitv z.2) ⬝ᵥ unitv z.2 ≤ r2 + ε := by rw [dot_unitv_self d z.2 hz2]; exact hr2.2
  have hρ2 : rho z ^ 2 < 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hρ 2
    rw [sq_abs] at this; nlinarith
  refine ⟨⟨by rw [dot_eq_sum_sq]; exact hz1, by rw [dot_eq_sum_sq]; exact hz2, hρ2⟩, ?_⟩
  obtain ⟨hbb, h1b⟩ := bvG_quad d z
  rw [wv_quad, hbb, h1b]
  exact rank2_real hq hθ hθ2 hρ h12 h11 h22 h11u h22u hσ

end Algebra

/-! ### Diagonalisation -/

section Diag

open Matrix

variable {n p : ℕ}

/-- The orthogonal matrix of eigenvectors of a symmetric `A`. -/
def OA {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i k => evec hA k i

lemma OA_orth {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) : (OA hA)ᵀ * OA hA = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have := evec_dot hA k l
  simpa [OA, dotProduct] using this

lemma quadF_OA {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (v : Fin p → ℝ) :
    quadF A (colv (OA hA *ᵥ v)) = ∑ k, hA.eigenvalues k * v k ^ 2 := by
  have hv : OA hA *ᵥ v = ∑ k, v k • evec hA k := by
    funext i
    simp [OA, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hdot : ∀ k, evec hA k ⬝ᵥ (OA hA *ᵥ v) = v k := fun k => by
    rw [hv, dotProduct_sum]
    simp_rw [dotProduct_smul, evec_dot, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  rw [quadF_eq_dot, cv_colv, quad_evec hA]
  exact Finset.sum_congr rfl fun k _ => by rw [hdot]

lemma quadF_diagonal (e v : Fin p → ℝ) : quadF (diagonal e) (colv v) = ∑ k, e k * v k ^ 2 := by
  rw [quadF_eq_dot, cv_colv]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `specDiag α X` is orthogonally similar to `diag(dW α X)`. -/
lemma specDiag_rot {α : ℝ} (hα : 0 < α) (X : Matrix (Fin n) (Fin p) ℝ) :
    ∃ P : Matrix (Fin p) (Fin p) ℝ, Pᵀ * P = 1 ∧
      ∀ v : Fin p → ℝ, quadF (specDiag α X) (colv v) = (dW α X * (P *ᵥ v)) ⬝ᵥ (P *ᵥ v) := by
  set hH := isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)
  have hHW : (α ^ (-(1 / 2 : ℝ)) • X)ᴴ * (α ^ (-(1 / 2 : ℝ)) • X) = Wprime α X := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Wprime,
      conjTranspose_eq_transpose_of_trivial]
    congr 1
    rw [star_trivial, ← Real.rpow_add hα]; norm_num; exact Real.rpow_neg_one α
  have hOev' : Oev X * (Oev X)ᵀ = 1 := mul_eq_one_comm.1 (Oev_orth X)
  refine ⟨(Oev X)ᵀ * OA hH, ?_, fun v => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Oev X),
      hOev', Matrix.one_mul, OA_orth]
  · rw [specDiag, quadF_diagonal, ← quadF_OA hH, congrArg (fun M => quadF M (colv (OA hH *ᵥ v))) hHW]
    have e1 : colv (OA hH *ᵥ v) = Oev X * ((Oev X)ᵀ * colv (OA hH *ᵥ v)) := by
      rw [← Matrix.mul_assoc, hOev', Matrix.one_mul]
    rw [e1, quadF_Oev, mul_colv, ← mulVec_mulVec, dmul_dot_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [colv, pow_two]

lemma measurable_dquad (d : Fin p → ℝ) (q σ : ℝ) :
    Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) => (d * wv q σ z) ⬝ᵥ wv q σ z := by
  have hF : Continuous fun v : Fin p → ℝ => (d * v) ⬝ᵥ v :=
    (continuous_const.mul continuous_id).dotProduct continuous_id
  exact hF.measurable.comp (measurable_wv q σ)

/-- The Gaussian pair event for `Λ = specDiag α X` equals the one for `diag(dW α X)`. -/
lemma specDiag_event {α : ℝ} (hα : 0 < α) (X : Matrix (Fin n) (Fin p) ℝ) (q y : ℝ) :
    ((gaussPi p).prod (gaussPi p)).real {z | z ∈ Gd ∧ quadF (specDiag α X) (colv (wv q 1 z)) ≤ y ∧
      quadF (specDiag α X) (colv (wv q (-1) z)) ≤ y} =
    ((gaussPi p).prod (gaussPi p)).real {z | z ∈ Gd ∧ (dW α X * wv q 1 z) ⬝ᵥ wv q 1 z ≤ y ∧
      (dW α X * wv q (-1) z) ⬝ᵥ wv q (-1) z ≤ y} := by
  obtain ⟨P, hP, hPq⟩ := specDiag_rot hα X
  set S : Set ((Fin p → ℝ) × (Fin p → ℝ)) := {z | z ∈ Gd ∧ (dW α X * wv q 1 z) ⬝ᵥ wv q 1 z ≤ y ∧
      (dW α X * wv q (-1) z) ⬝ᵥ wv q (-1) z ≤ y}
  have hS : MeasurableSet S := measurableSet_Gd.inter
    ((measurableSet_le (measurable_dquad _ q 1) measurable_const).inter
      (measurableSet_le (measurable_dquad _ q (-1)) measurable_const))
  have hpre : {z : (Fin p → ℝ) × (Fin p → ℝ) | z ∈ Gd ∧ quadF (specDiag α X) (colv (wv q 1 z)) ≤ y ∧
      quadF (specDiag α X) (colv (wv q (-1) z)) ≤ y} = omap P ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, hPq, ← wv_orth hP, Gd_orth hP]
  have hom : Measurable (omap (p := p) P) :=
    ((Continuous.matrix_mulVec continuous_const continuous_fst).prodMk
      (Continuous.matrix_mulVec continuous_const continuous_snd)).measurable
  rw [hpre, measureReal_def, measureReal_def, ← Measure.map_apply hom hS, gpair_map_orth hP]

end Diag

/-! ### The asymptotic core -/

section Core

set_option maxHeartbeats 2000000 in
/-- **The hypotheses of one side, with probability tending to one** (adapted from `qradial_b_core`): at every
eigenvalue index `k₀` within `δ` of `e`, the bundle `QHyp` holds with constants independent of `p`. -/
theorem qhyp_core {α r t e ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p)
    (hpos : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r)) (he : e ∈ Icc (wm α) (wp α)) (her : e ≠ r)
    (hsign : (e < r ∧ 0 ≤ mt α r t) ∨ (r < e ∧ mt α r t ≤ 0)) (hε : 0 < ε) (hr0 : 0 < r) :
    ∃ δ > 0, δ ≤ e ∧ ∃ b η κmin κmax C : ℝ, 0 < b ∧ 0 < η ∧ 0 < κmin ∧ 0 < κmax ∧ η * κmax ≤ 1 / 2 ∧
      ∃ B : ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ), ProbTo0 (fun j => Xlaw (n j) (p j)) B ∧
        ∀ᶠ j in atTop, ∀ X ∉ B j, (∀ k, |dW α X k| ≤ b) ∧
        ∀ k0, |dW α X k0 - e| ≤ δ → QHyp (dW α X) r t ε η κmin κmax C (Lt α r t)
          ((1 + 2 * t * (e - r)) * |mt α r t| / |e - r| + ε / 2) (|e - r| / 2) k0 := by
  have hα0 : 0 < α := by linarith
  have hwm0 := wm_pos hα
  have hwl : wm α < wp α := lt_trans (wm_lt_one hα) (one_lt_wp hα)
  set m := mt α r t
  set κe := 1 + 2 * t * (e - r)
  have hκe : 0 < κe := hpos e he
  have her' : 0 < |e - r| := abs_pos.2 (sub_ne_zero.2 her)
  set g0 := κe * |m| / |e - r|
  have hg0 : 0 ≤ g0 := by positivity
  -- constants
  set κs := min (1 + 2 * t * (wm α - r)) (1 + 2 * t * (wp α - r))
  have hκs : 0 < κs := lt_min (hpos _ ⟨le_rfl, hwl.le⟩) (hpos _ ⟨hwl.le, le_rfl⟩)
  set δ0 := min (wm α / 2) (κs / (4 * |t| + 1))
  have hδ0 : 0 < δ0 := lt_min (by positivity) (by positivity)
  have hδ0w : δ0 ≤ wm α / 2 := min_le_left _ _
  have hδ0κ : 2 * |t| * δ0 ≤ κs / 2 := by
    have h := min_le_right (wm α / 2) (κs / (4 * |t| + 1))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg t]
  set a := wm α - δ0
  set b := wp α + δ0
  have ha0 : 0 < a := by simp only [a]; linarith
  set κmin := κs / 2
  have hκmin : 0 < κmin := by positivity
  set C := b + r
  have hC : 0 < C := by simp only [C, b]; linarith
  set κmax := 1 + 2 * |t| * C
  have hab : ∀ w ∈ Icc a b, κmin ≤ 1 + 2 * t * (w - r) ∧ 1 + 2 * t * (w - r) ≤ κmax ∧ |w - r| ≤ C := by
    intro w hw
    have hw1 : wm α - δ0 ≤ w := hw.1
    have hw2 : w ≤ wp α + δ0 := hw.2
    have hk1 : κs ≤ 1 + 2 * t * (wm α - r) := min_le_left _ _
    have hk2 : κs ≤ 1 + 2 * t * (wp α - r) := min_le_right _ _
    have hwr : |w - r| ≤ C := by
      rw [abs_le]; constructor <;> simp only [C, b] <;> linarith
    refine ⟨?_, ?_, hwr⟩
    · rcases le_total 0 t with ht | ht
      · have : 1 + 2 * t * (w - r) ≥ 1 + 2 * t * (wm α - r) - 2 * t * δ0 := by nlinarith
        rw [abs_of_nonneg ht] at hδ0κ
        have e : κmin = κs / 2 := rfl
        linarith
      · have : 1 + 2 * t * (w - r) ≥ 1 + 2 * t * (wp α - r) + 2 * t * δ0 := by nlinarith
        rw [abs_of_nonpos ht] at hδ0κ
        have e : κmin = κs / 2 := rfl
        linarith
    · have := le_abs_self (2 * t * (w - r))
      rw [abs_mul, abs_mul, abs_two] at this
      have h2 : |t| * |w - r| ≤ |t| * C := mul_le_mul_of_nonneg_left hwr (abs_nonneg t)
      simp only [κmax]; nlinarith
  have hpab : ∀ w ∈ Icc a b, 0 < 1 + 2 * t * (w - r) := fun w hw => lt_of_lt_of_le hκmin (hab w hw).1
  have haw : a < wm α := by simp only [a]; linarith
  have hbw : wp α < b := by simp only [b]; linarith
  have hκmax : 1 ≤ κmax := by
    have := mul_nonneg (mul_nonneg zero_le_two (abs_nonneg t)) hC.le
    simp only [κmax]; linarith
  -- the window parameter `η`
  set η := min (ε / (12 * |t| + 1)) (ε / (2 * κmax * (3 + ε)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hH3 : 3 * |t| * η ≤ ε / 4 := by
    have h := min_le_left (ε / (12 * |t| + 1)) (ε / (2 * κmax * (3 + ε)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg t]
  have hηκ : η * (3 + ε) ≤ ε / (2 * κmax) := by
    have h := min_le_right (ε / (12 * |t| + 1)) (ε / (2 * κmax * (3 + ε)))
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]; linarith
  -- continuity of `κ(d)/|d − r|` at `e`
  set R := κe / |e - r|
  set τ' := min 1 (ε / (8 * (|m| + 1)))
  have hτ' : 0 < τ' := lt_min one_pos (by positivity)
  have hcont : ContinuousAt (fun d : ℝ => (1 + 2 * t * (d - r)) / |d - r|) e := contAt_ratio t r her
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.1 hcont τ' hτ'
  set δ := min (min (δ1 / 2) (|e - r| / 2)) (wm α / 2)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδe : δ ≤ e := le_trans (min_le_right _ _) (by linarith [he.1])
  have hnear : ∀ d, |d - e| ≤ δ → (1 + 2 * t * (d - r)) / |d - r| ≤ R + τ' ∧ (d - r) * (e - r) > 0 := by
    intro d hd
    have hd1 : |d - e| < δ1 := lt_of_le_of_lt hd (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      (by linarith))
    have hd2 : |d - e| < |e - r| := lt_of_le_of_lt hd (lt_of_le_of_lt (le_trans (min_le_left _ _)
      (min_le_right _ _)) (by linarith))
    refine ⟨?_, ?_⟩
    · have := hδ1' (x := d) (by rw [Real.dist_eq]; exact hd1)
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).2
      simp only [R, κe]; linarith
    · rcases lt_or_gt_of_ne her with h | h
      · rw [abs_of_neg (by linarith : e - r < 0)] at hd2
        have := (abs_lt.1 hd2).2
        nlinarith
      · rw [abs_of_pos (by linarith : 0 < e - r)] at hd2
        have := (abs_lt.1 hd2).1
        nlinarith
  -- empirical tilted mean
  set τ := min (min (η / 2) 1) (ε / (8 * (R + 1)))
  have hτ : 0 < τ := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hRpos : 0 ≤ R := by positivity
  have hφm : Measurable fun w : ℝ => (w - r) / (1 + 2 * t * (w - r)) := meas_tiltφ t r
  have hφc : ContinuousOn (fun w : ℝ => (w - r) / (1 + 2 * t * (w - r))) (Icc a b) := contOn_tiltφ hpab
  have hB1 := logstat_conv hα hs (ε := ε / 2) (by positivity) ha0 haw hbw hpab
  have hB2 := emp_conv hα hs ha0 haw hbw hφm hφc hτ
  have hB := probTo0_union hB1 hB2
  -- deterministic size conditions
  have hpt := hs.tend
  set G := g0 + ε / 2
  have hG : 0 ≤ G := by positivity
  have hev : ∀ᶠ j in atTop, 2 ≤ (p j : ℝ) ∧ 2 * C / (κmin * η) ≤ (p j : ℝ) ∧
      ((2 * √G + 1) / (κmin * η / C)) ^ 2 + 1 ≤ (p j : ℝ) ∧
      (V4 * (C / κmin) ^ 2 + V4 * (1 / κmin) ^ 2) / η ^ 2 * 8 ≤ (p j : ℝ) ∧
      4 * (log (2 * √(2 * π)) + 1) / ε ≤ (p j : ℝ) ∧ 4 * ((R + 1) * (C / κmin)) / ε ≤ (p j : ℝ) := by
    filter_upwards [ev_ge_of_tend hpt 2, ev_ge_of_tend hpt _, ev_ge_of_tend hpt _, ev_ge_of_tend hpt _,
      ev_ge_of_tend hpt _, ev_ge_of_tend hpt _] with j h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hηκ' : η * κmax ≤ 1 / 2 := by
    have h0 : η * (3 + ε) * (2 * κmax) ≤ ε := (le_div_iff₀ (by positivity)).1 hηκ
    nlinarith
  refine ⟨δ, hδ, hδe, b, η, κmin, κmax, C, by simp only [b]; linarith [hwm0, wm_lt_one hα, one_lt_wp hα],
    hη, hκmin, by linarith, hηκ', ?_⟩
  refine ⟨_, hB, hev.mono fun j hj X hX' => ?_⟩
  obtain ⟨hp2, hpC, hpS, hpV, hp9, hpR1⟩ := hj
  simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_not, not_le] at hX'
  obtain ⟨⟨hin, hlog⟩, hemp⟩ := hX'
  refine ⟨fun k => abs_le.2 ⟨by linarith [(hin k).1, ha0], (hin k).2⟩, fun k0 hk0 => ?_⟩
  have hp0 : 0 < p j := (hs.pos j).2
  have hp2' : 2 ≤ p j := by exact_mod_cast hp2
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  set d := dW α X
  have H1 : ∀ k, κmin ≤ 1 + 2 * t * (d k - r) ∧ 1 + 2 * t * (d k - r) ≤ κmax ∧ |d k - r| ≤ C :=
    fun k => hab _ (hin k)
  -- the sums
  set F := ∑ k, (d k - r) / (1 + 2 * t * (d k - r))
  set M := ∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))
  have hMF : M = F - (d k0 - r) / (1 + 2 * t * (d k0 - r)) := by
    have h : F = ∑ k, ((if k = k0 then (d k - r) / (1 + 2 * t * (d k - r)) else 0) +
        (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))) :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k0, if_pos (Finset.mem_univ _)] at h
    linarith
  have hk0b : |(d k0 - r) / (1 + 2 * t * (d k0 - r))| ≤ C / κmin := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hκmin (H1 k0).1)]
    exact div_le_div₀ hC.le (H1 k0).2.2 hκmin (H1 k0).1
  have hFm : |F - p j * m| ≤ p j * τ := by
    have h : |(p j : ℝ)⁻¹ * F - m| ≤ τ := not_lt.1 hemp
    have e1 : F - p j * m = p j * ((p j : ℝ)⁻¹ * F - m) := by field_simp
    rw [e1, abs_mul, abs_of_pos hpR]
    exact mul_le_mul_of_nonneg_left h hpR.le
  have hMm : |M - p j * m| ≤ p j * τ + C / κmin := by
    rw [hMF]
    calc |F - (d k0 - r) / (1 + 2 * t * (d k0 - r)) - p j * m|
        = |(F - p j * m) - (d k0 - r) / (1 + 2 * t * (d k0 - r))| := by ring_nf
      _ ≤ |F - p j * m| + |(d k0 - r) / (1 + 2 * t * (d k0 - r))| := abs_sub _ _
      _ ≤ _ := add_le_add hFm hk0b
  have hτη : τ ≤ η / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hτ1 : τ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτR : τ * (R + 1) ≤ ε / 8 := by
    have h := min_le_right (min (η / 2) 1) (ε / (8 * (R + 1)))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hCη : C / κmin ≤ p j * η / 2 := by
    rw [div_le_iff₀ (by positivity)] at hpC
    rw [div_le_iff₀ hκmin]; nlinarith
  obtain ⟨hnR, hnsgn⟩ := hnear (d k0) hk0
  have hdr : d k0 - r ≠ 0 := fun h => by rw [h, zero_mul] at hnsgn; exact lt_irrefl _ hnsgn
  -- H4
  have H4 : (d k0 - r < 0 ∧ -(η * p j) ≤ M) ∨ (0 < d k0 - r ∧ M ≤ η * p j) := by
    have := abs_le.1 hMm
    rcases hsign with ⟨her2, hm⟩ | ⟨her2, hm⟩
    · left
      refine ⟨by nlinarith, ?_⟩
      have : 0 ≤ p j * m := mul_nonneg hpR.le hm
      nlinarith
    · right
      refine ⟨by nlinarith, ?_⟩
      have : p j * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpR.le hm
      nlinarith
  -- H5
  have H5 : (1 + 2 * t * (d k0 - r)) * |M| / |d k0 - r| ≤ p j * G := by
    have hMb : |M| ≤ p j * (|m| + τ) + C / κmin := by
      have := abs_sub_abs_le_abs_sub M (p j * m)
      rw [abs_mul, abs_of_pos hpR] at this; nlinarith
    have hκd : 0 < 1 + 2 * t * (d k0 - r) := lt_of_lt_of_le hκmin (H1 k0).1
    have hRτ : 0 ≤ R + τ' := by positivity
    calc (1 + 2 * t * (d k0 - r)) * |M| / |d k0 - r| = (1 + 2 * t * (d k0 - r)) / |d k0 - r| * |M| := by ring
      _ ≤ (R + τ') * (p j * (|m| + τ) + C / κmin) :=
          mul_le_mul hnR hMb (abs_nonneg _) hRτ
      _ ≤ p j * G := by
          have hτ'1 : τ' ≤ 1 := min_le_left _ _
          have hτ'm : τ' * (|m| + 1) ≤ ε / 8 := by
            have h := min_le_right 1 (ε / (8 * (|m| + 1)))
            rw [le_div_iff₀ (by positivity)] at h; linarith
          have hg : R * |m| = g0 := by simp only [R, g0]; ring
          have e1 : (R + τ') * (p j * (|m| + τ) + C / κmin) = p j * (R * |m|) + p j * (R * τ + τ' * (|m| + τ)) +
              (R + τ') * (C / κmin) := by ring
          have e2 : R * τ + τ' * (|m| + τ) ≤ ε / 4 := by
            have : τ' * (|m| + τ) ≤ τ' * (|m| + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ'.le
            nlinarith
          have e3 : (R + τ') * (C / κmin) ≤ p j * (ε / 4) := by
            have : (R + τ') * (C / κmin) ≤ (R + 1) * (C / κmin) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            rw [div_le_iff₀ hε] at hpR1; nlinarith
          rw [e1, hg]; simp only [G]
          have := mul_le_mul_of_nonneg_left e2 hpR.le
          nlinarith
  -- H2
  have H2 : (1 / 2) * ((p j : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (d k - r))) ≤ Lt α r t + ε / 4 := by
    have := (abs_le.1 hlog).2
    simp only [Lt]; linarith
  -- H6, H7, H8, H8', H9
  have H6 : 2 * √(p j * G) + 1 ≤ κmin * (η * p j) / C := by
    have h := sqrt_lin_le (P := p j) (by positivity : 0 < κmin * η / C) hG hpS
    have e : κmin * η / C * p j = κmin * (η * p j) / C := by ring
    linarith
  have H7 : V4 * (p j * (C / κmin) ^ 2) / (η * p j) ^ 2 + V4 * (p j * (1 / κmin) ^ 2) / (η * p j) ^ 2 ≤ 1 / 8 := by
    have hV4 : 0 ≤ V4 := ProbabilityTheory.variance_nonneg _ _
    have e : V4 * (p j * (C / κmin) ^ 2) / (η * p j) ^ 2 + V4 * (p j * (1 / κmin) ^ 2) / (η * p j) ^ 2 =
        (V4 * (C / κmin) ^ 2 + V4 * (1 / κmin) ^ 2) / η ^ 2 / p j := by field_simp
    rw [e, div_le_iff₀ hpR]; linarith
  have H8 : 3 * (η * p j) ≤ ε * ((p j - 1) / κmax - η * p j) := by
    have h1 : (p j : ℝ) ≤ 2 * (p j - 1) := by linarith
    have h2 : ε * (p j / (2 * κmax)) ≤ ε * ((p j - 1) / κmax) := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ κmax)
      linarith
    have h3 : η * (3 + ε) * p j ≤ ε / (2 * κmax) * p j := mul_le_mul_of_nonneg_right hηκ hpR.le
    have e : ε * (p j / (2 * κmax)) = ε / (2 * κmax) * p j := by ring
    have e2 : η * (3 + ε) * p j = 3 * (η * p j) + ε * (η * p j) := by ring
    have e3 : ε * ((p j - 1) / κmax - η * p j) = ε * ((p j - 1) / κmax) - ε * (η * p j) := by ring
    linarith
  have H8' : η * p j < (p j - 1) / κmax := by
    have hk2 : 0 < 2 * κmax := by positivity
    have h0 : η * (3 + ε) * (2 * κmax) ≤ ε := (le_div_iff₀ hk2).1 hηκ
    have h1 : η * (2 * κmax) < 1 := by
      by_contra hc; push Not at hc
      have : 1 * (3 + ε) ≤ η * (2 * κmax) * (3 + ε) := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : η * (2 * κmax) * (3 + ε) = η * (3 + ε) * (2 * κmax) := by ring
      linarith
    rw [lt_div_iff₀ (by positivity)]
    have h2 : η * (2 * κmax) * p j < 1 * p j := mul_lt_mul_of_pos_right h1 hpR
    have e : η * p j * κmax = (η * (2 * κmax) * p j) / 2 := by ring
    linarith
  have H9 : log (2 * √(2 * π)) + 1 ≤ p j * ε / 4 := by
    rw [div_le_iff₀ hε] at hp9; linarith
  have H0 : |e - r| / 2 ≤ |d k0 - r| := by
    have hδr : δ ≤ |e - r| / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have := abs_sub_abs_le_abs_sub (e - r) (d k0 - r)
    have e1 : |e - r - (d k0 - r)| = |d k0 - e| := by rw [abs_sub_comm]; ring_nf
    linarith
  exact ⟨hp2', hε, hη, hκmin, hC, hG, by positivity, H0, H1, H2, hH3, H4, H5, H6, H7, H8, H8', H9⟩

end Core

/-! ### Size conditions for large `p` -/

section Sizes

lemma sqrt_mul_nat (P X : ℝ) (hP : 0 ≤ P) : √(P * X) = √P * √X := Real.sqrt_mul hP X

set_option maxHeartbeats 1000000 in
/-- The two size conditions of `pair_qlower_finite` hold for all large `p`. -/
lemma pair_sizes {E θ κmin1 κmin2 κmax1 κmax2 η1 η2 X1 X2 : ℝ} (hE : 1 ≤ E) (hθ : 0 < θ) (hk1 : 0 < κmin1)
    (hk2 : 0 < κmin2) (hK1 : 0 < κmax1) (hK2 : 0 < κmax2) (hη1 : 0 ≤ η1) (hη2 : 0 ≤ η2)
    (hηK1 : η1 * κmax1 ≤ 1 / 2) (hηK2 : η2 * κmax2 ≤ 1 / 2) (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) :
    ∃ θ0 > 0, ∃ P0 : ℝ, ∀ P : ℝ, P0 ≤ P →
      2 * (P * (E ^ 2 / (κmin1 * κmin2))) / (θ0 * P) ^ 2 ≤ 1 / 8 ∧
      θ0 * P + (E * √(P * X1) * (4 / √κmin2) + E * (4 / √κmin1) * √(P * X2)) ≤
        θ * √(((P - 1) / κmax1 - η1 * P) * ((P - 1) / κmax2 - η2 * P)) := by
  set c := 1 / (16 * κmax1 * κmax2)
  have hc : 0 < c := by positivity
  set θ0 := θ * √c / 2
  have hθ0 : 0 < θ0 := by positivity
  set K := E * √X1 * (4 / √κmin2) + E * (4 / √κmin1) * √X2
  have hK : 0 ≤ K := by positivity
  refine ⟨θ0, hθ0, max (max 4 (16 * (E ^ 2 / (κmin1 * κmin2)) / θ0 ^ 2 + 1)) ((K / θ0) ^ 2 + 1), fun P hP => ?_⟩
  have hP4 : 4 ≤ P := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hP)
  have hPb : 16 * (E ^ 2 / (κmin1 * κmin2)) / θ0 ^ 2 + 1 ≤ P :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hP)
  have hPK : (K / θ0) ^ 2 + 1 ≤ P := le_trans (le_max_right _ _) hP
  have hP0 : 0 < P := by linarith
  constructor
  · have e : 2 * (P * (E ^ 2 / (κmin1 * κmin2))) / (θ0 * P) ^ 2 = 2 * (E ^ 2 / (κmin1 * κmin2)) / θ0 ^ 2 / P := by
      field_simp
    rw [e, div_le_iff₀ hP0]
    have : 0 ≤ E ^ 2 / (κmin1 * κmin2) := by positivity
    have h2 : 2 * (E ^ 2 / (κmin1 * κmin2)) / θ0 ^ 2 = (16 * (E ^ 2 / (κmin1 * κmin2)) / θ0 ^ 2) / 8 := by ring
    rw [h2]; linarith
  · -- lower bound for the right side
    have hA : P / (4 * κmax1) ≤ (P - 1) / κmax1 - η1 * P := by
      have : η1 * P ≤ P / (2 * κmax1) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have h2 : P / (4 * κmax1) + P / (2 * κmax1) ≤ (P - 1) / κmax1 := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hK1]
        nlinarith [mul_nonneg (sub_nonneg.2 hP4) (mul_pos hK1 hK1).le]
      linarith
    have hB : P / (4 * κmax2) ≤ (P - 1) / κmax2 - η2 * P := by
      have : η2 * P ≤ P / (2 * κmax2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have h2 : P / (4 * κmax2) + P / (2 * κmax2) ≤ (P - 1) / κmax2 := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hK2]
        nlinarith [mul_nonneg (sub_nonneg.2 hP4) (mul_pos hK2 hK2).le]
      linarith
    have hprod : P ^ 2 * c ≤ ((P - 1) / κmax1 - η1 * P) * ((P - 1) / κmax2 - η2 * P) := by
      have e : P ^ 2 * c = P / (4 * κmax1) * (P / (4 * κmax2)) := by simp only [c]; field_simp; ring
      rw [e]; exact mul_le_mul hA hB (by positivity) (le_trans (by positivity) hA)
    have hsq : P * √c ≤ √(((P - 1) / κmax1 - η1 * P) * ((P - 1) / κmax2 - η2 * P)) := by
      rw [show P * √c = √(P ^ 2 * c) by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hP0.le]]
      exact Real.sqrt_le_sqrt hprod
    -- the left side
    have hsP : √P * √P = P := Real.mul_self_sqrt hP0.le
    have hKs : K ≤ θ0 * √P := by
      have h1 : K / θ0 ≤ √P := by
        rw [show K / θ0 = √((K / θ0) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (by linarith)
      rwa [div_le_iff₀ hθ0, mul_comm] at h1
    have hL : E * √(P * X1) * (4 / √κmin2) + E * (4 / √κmin1) * √(P * X2) = √P * K := by
      rw [sqrt_mul_nat P X1 hP0.le, sqrt_mul_nat P X2 hP0.le]; simp only [K]; ring
    rw [hL]
    have h3 : √P * K ≤ θ0 * P := by
      have := mul_le_mul_of_nonneg_left hKs (Real.sqrt_nonneg P)
      nlinarith
    have h4 : θ * (P * √c) ≤ θ * √(((P - 1) / κmax1 - η1 * P) * ((P - 1) / κmax2 - η2 * P)) :=
      mul_le_mul_of_nonneg_left hsq hθ.le
    have h5 : θ0 * P + θ0 * P = θ * (P * √c) := by simp only [θ0]; ring
    linarith

end Sizes

/-! ### Two eigenvalues near a bulk point; intersections -/

section TwoEig

theorem exists_two_eig_near {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {e δ : ℝ}
    (he : e ∈ Icc (wm α) (wp α)) (hδ : 0 < δ) (hδe : δ ≤ e) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | ¬ ∃ k0 k1, k0 ≠ k1 ∧ |dW α X k0 - e| ≤ δ ∧
      |dW α X k1 - e| ≤ δ} := by
  have hα0 : 0 < α := by linarith
  have hgap := PhiM_gap hα he hδ
  set η := (PhiM α (e + δ) - PhiM α (e - δ)) / 3
  have hη : 0 < η := by simp only [η]; linarith
  have hU := cnt_upper hα hs (lam := e - δ) (by linarith) hη
  have hL := cnt_lower hα hs (lam := e + δ) (by linarith [wm_pos hα, he.1]) hη
  have hev := ev_ge_of_tend hs.tend (2 / η)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (hev.mono fun j hj => measureReal_mono ?_) (probTo0_union hU hL)
  intro X hX
  by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_le] at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hp0 : 0 < p j := (hs.pos j).2
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  have hlt : (cntX X (α * (e - δ)) : ℝ) + 2 ≤ cntX X (α * (e + δ)) := by
    have h3 : (cntX X (α * (e - δ)) : ℝ) / p j + η < cntX X (α * (e + δ)) / p j := by
      simp only [η] at h1 h2 ⊢; linarith
    have h4 : 2 ≤ η * p j := by rwa [div_le_iff₀ hη, mul_comm] at hj
    rw [div_add' _ _ _ hpR.ne', div_lt_div_iff_of_pos_right hpR] at h3
    linarith
  rw [cntX_eq, cntX_eq] at hlt
  set A := Finset.univ.filter fun k => Ridge.eig X k ≤ α * (e + δ)
  set B := Finset.univ.filter fun k => Ridge.eig X k ≤ α * (e - δ)
  have hcard : 1 < (A \ B).card := by
    have h := Finset.card_le_card_sdiff_add_card (s := A) (t := B)
    have h' : ((A.card : ℕ) : ℝ) ≤ (A \ B).card + B.card := by exact_mod_cast h
    have : (1 : ℝ) < (A \ B).card := by linarith
    exact_mod_cast this
  obtain ⟨k0, hk0, k1, hk1, hne⟩ := Finset.one_lt_card.1 hcard
  have hnear : ∀ k ∈ A \ B, |dW α X k - e| ≤ δ := by
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le, A, B] at hk
    refine abs_le.2 ⟨?_, ?_⟩
    · have : α * (e - δ) / α < Ridge.eig X k / α := div_lt_div_of_pos_right hk.2 hα0
      rw [mul_div_cancel_left₀ _ hα0.ne'] at this
      simp only [dW]; linarith
    · have : Ridge.eig X k / α ≤ α * (e + δ) / α := div_le_div_of_nonneg_right hk.1 hα0.le
      rw [mul_div_cancel_left₀ _ hα0.ne'] at this
      simp only [dW]; linarith
  exact hX ⟨k0, k1, hne, hnear k0 hk0, hnear k1 hk1⟩

lemma probTo1_of_probTo0 {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (μ j)] {B : ∀ j, Set (Ω j)} (hB : ProbTo0 μ B) :
    ProbTo1 μ fun j => (B j)ᶜ :=
  probTo1_of_compl (Eventually.of_forall fun j => by rw [compl_compl]) hB

end TwoEig

/-! ### `lem:ranktwo`: the lower bound -/

section Final

open Matrix

set_option maxHeartbeats 4000000 in
/-- **`lem:ranktwo`, main clause.** -/
theorem ranktwo_lower {α q s mp mm ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hq : q ∈ Ioo (-1 : ℝ) 1)
    (u₁ u₂ : ∀ j, Mat (p j) 1) (hu : ∀ j, sqn (u₁ j) = 1 ∧ sqn (u₂ j) = 1 ∧ frob (u₁ j) (u₂ j) = q)
    (η : ∀ j, Measure (Matrix (Fin (p j)) (Fin (p j)) ℝ)) (hη : ∀ j, IsHaarSO (p j) (η j))
    (V₀ : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℝ) (hV₀ : ∀ j, V₀ j ∈ orthogonalGroup (Fin (p j)) ℝ)
    (hmp : mp ∈ Ioo (wm α) (wp α)) (hmm : mm ∈ Ioo (wm α) (wp α)) (hlt : (1 + q) * mp + (1 - q) * mm < 2 * s)
    (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X | exp (-(p j) * (Iq α mp + Iq α mm + ε)) ≤
      (haarCoset (η j) (V₀ j)).real {V | quadF (specDiag α X) (Vᵀ * u₁ j) ≤ s ∧
        quadF (specDiag α X) (Vᵀ * u₂ j) ≤ s}} := by
  have hα0 : 0 < α := by linarith
  set gap := 2 * s - ((1 + q) * mp + (1 - q) * mm)
  have hgap : 0 < gap := by simp only [gap]; linarith
  set ε' := min (min (ε / 8) 1) (gap / 4)
  have hε' : 0 < ε' := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hε'8 : ε' ≤ ε / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'1 : ε' ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'g : ε' ≤ gap / 4 := min_le_right _ _
  -- tilts and cores
  obtain ⟨t1, e1, hpos1, he1, her1, hsign1, hb1⟩ := exists_good_tilt hα hmp (ε := ε' / 2) (by positivity)
  obtain ⟨t2, e2, hpos2, he2, her2, hsign2, hb2⟩ := exists_good_tilt hα hmm (ε := ε' / 2) (by positivity)
  have hr1 : 0 < mp := lt_trans (wm_pos hα) hmp.1
  have hr2 : 0 < mm := lt_trans (wm_pos hα) hmm.1
  obtain ⟨δ1, hδ1, hδe1, b1, η1, κmin1, κmax1, C1, hb1p, hη1, hκmin1, hκmax1, hηκ1, B1, hB1, hg1⟩ :=
    qhyp_core hα hs hpos1 he1 her1 hsign1 hε' hr1
  obtain ⟨δ2, hδ2, hδe2, b2, η2, κmin2, κmax2, C2, hb2p, hη2, hκmin2, hκmax2, hηκ2, B2, hB2, hg2⟩ :=
    qhyp_core hα hs hpos2 he2 her2 hsign2 hε' hr2
  have hT1 := exists_two_eig_near hα hs he1 hδ1 hδe1
  have hT2 := exists_two_eig_near hα hs he2 hδ2 hδe2
  -- the angle tolerance
  set K := max |mp| |mm| + 1
  have hK0 : 0 ≤ K := by positivity
  set θ := min (1 / 2) (gap / (24 * (1 + K)))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hθg : 6 * θ * (1 + K) ≤ gap / 4 := by
    have h := min_le_right (1 / 2 : ℝ) (gap / (24 * (1 + K)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set E := max 1 (max b1 b2)
  have hE : 1 ≤ E := le_max_left _ _
  set G1 := (1 + 2 * t1 * (e1 - mp)) * |mt α mp t1| / |e1 - mp| + ε' / 2
  set G2 := (1 + 2 * t2 * (e2 - mm)) * |mt α mm t2| / |e2 - mm| + ε' / 2
  have her1' : 0 < |e1 - mp| := abs_pos.2 (sub_ne_zero.2 her1)
  have her2' : 0 < |e2 - mm| := abs_pos.2 (sub_ne_zero.2 her2)
  have hG1 : 0 ≤ G1 := by
    have := hpos1 e1 he1; positivity
  have hG2 : 0 ≤ G2 := by
    have := hpos2 e2 he2; positivity
  obtain ⟨θ0, hθ0, P0, hsz⟩ := pair_sizes (θ := θ) hE hθ hκmin1 hκmin2 hκmax1 hκmax2 hη1.le hη2.le hηκ1 hηκ2
    (X1 := G1 / κmin1 + η1 / (|e1 - mp| / 2)) (X2 := G2 / κmin2 + η2 / (|e2 - mm| / 2)) (by positivity)
    (by positivity)
  have hB := probTo0_union (probTo0_union hB1 hB2) (probTo0_union hT1 hT2)
  have hev : ∀ᶠ j in atTop, 3 ≤ (p j : ℝ) ∧ P0 ≤ (p j : ℝ) := by
    filter_upwards [ev_ge_of_tend hs.tend 3, ev_ge_of_tend hs.tend P0] with j h1 h2
    exact ⟨h1, h2⟩
  refine probTo1_of_compl ((hev.and (hg1.and hg2)).mono fun j hj X hX => ?_) hB
  obtain ⟨⟨hp3, hpP⟩, hgj1, hgj2⟩ := hj
  by_contra hX'
  simp only [Set.mem_union, not_or] at hX'
  obtain ⟨⟨hXB1, hXB2⟩, hXT1, hXT2⟩ := hX'
  simp only [Set.mem_setOf_eq, not_not] at hXT1 hXT2
  obtain ⟨hdb1, hq1⟩ := hgj1 X hXB1
  obtain ⟨hdb2, hq2⟩ := hgj2 X hXB2
  obtain ⟨k0, k0', -, hk0, -⟩ := hXT1
  obtain ⟨k1a, k1b, hk1ab, hk1a, hk1b⟩ := hXT2
  obtain ⟨k1, h01, hk1⟩ : ∃ k1, k0 ≠ k1 ∧ |dW α X k1 - e2| ≤ δ2 := by
    by_cases h : k0 = k1a
    · exact ⟨k1b, fun h' => hk1ab (h.symm.trans h'), hk1b⟩
    · exact ⟨k1a, h, hk1a⟩
  apply hX
  show exp (-(p j) * (Iq α mp + Iq α mm + ε)) ≤ _
  set d := dW α X
  have hp3' : 3 ≤ p j := by exact_mod_cast hp3
  have hpR : (0 : ℝ) < p j := by linarith
  have hdE : ∀ k, |d k| ≤ E := fun k => le_trans (hdb1 k) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨Hbil, HX⟩ := hsz (p j) hpP
  have hfin := pair_qlower_finite (θ := θ) h01 (hq1 k0 hk0) (hq2 k1 hk1) hE hdE hθ0 Hbil HX
  -- the Gaussian event is inside the target event
  have hsub : {z : (Fin (p j) → ℝ) × (Fin (p j) → ℝ) |
      0 < ∑ k, z.1 k ^ 2 ∧ 0 < ∑ k, z.2 k ^ 2 ∧
      (∑ k, d k * z.1 k ^ 2) / (∑ k, z.1 k ^ 2) ∈ Icc (mp - ε') (mp + ε') ∧
      (∑ k, d k * z.2 k ^ 2) / (∑ k, z.2 k ^ 2) ∈ Icc (mm - ε') (mm + ε') ∧
      |∑ k, z.1 k * z.2 k| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2) ∧
      |∑ k, d k * (z.1 k * z.2 k)| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2)} ⊆
      {z | z ∈ Gd ∧ (d * wv q 1 z) ⬝ᵥ wv q 1 z ≤ s ∧ (d * wv q (-1) z) ⬝ᵥ wv q (-1) z ≤ s} := by
    intro z hz
    obtain ⟨hz1, hz2, hr1z, hr2z, hc1, hc2⟩ := hz
    have hK1 : |mp| + ε' ≤ K := by
      have := le_max_left |mp| |mm|; simp only [K]; linarith
    have hK2 : |mm| + ε' ≤ K := by
      have := le_max_right |mp| |mm|; simp only [K]; linarith
    have hval : ((1 + q) * (mp + ε') + (1 - q) * (mm + ε')) / 2 + 6 * θ * (1 + K) ≤ s := by
      have e : ((1 + q) * (mp + ε') + (1 - q) * (mm + ε')) / 2 = s - gap / 2 + ε' := by simp only [gap]; ring
      linarith
    obtain ⟨hGd, hw1⟩ := pair_quad_le hq hθ.le hθ2 hK1 hK2 hz1 hz2 hr1z hr2z hc1 hc2 1 (by norm_num)
    obtain ⟨-, hw2⟩ := pair_quad_le hq hθ.le hθ2 hK1 hK2 hz1 hz2 hr1z hr2z hc1 hc2 (-1) (by norm_num)
    exact ⟨hGd, le_trans hw1 hval, le_trans hw2 hval⟩
  obtain ⟨hu1, hu2, hang⟩ := hu j
  have hhaar := haar_pair_ge hp3' hu1 hu2 hq hang (η j) (hη j) (V₀ j) (hV₀ j) (specDiag α X) s
  rw [specDiag_event hα0 X q s] at hhaar
  refine le_trans ?_ (le_trans hfin (le_trans (measureReal_mono hsub (measure_ne_top _ _)) hhaar))
  -- exponents
  have hL1 : Lt α mp t1 + G1 + ε' ≤ Iq α mp + 2 * ε' := by simp only [G1]; linarith
  have hL2 : Lt α mm t2 + G2 + ε' ≤ Iq α mm + 2 * ε' := by simp only [G2]; linarith
  rw [← Real.exp_add]
  apply exp_le_exp.2
  have h : (Lt α mp t1 + G1 + ε') + (Lt α mm t2 + G2 + ε') ≤ Iq α mp + Iq α mm + ε := by linarith
  have := mul_le_mul_of_nonneg_left h hpR.le
  linarith

end Final

/-! ### `lem:ranktwo`: the `R_q` form -/

section RqForm

open Matrix

lemma zero_mem_Tset {α r : ℝ} (hr : r ∈ Ioo (wm α) (wp α)) : (0 : ℝ) ∈ Tset α r := by
  unfold Tset
  split_ifs with h
  · exact ⟨le_rfl, by have : 0 < r - wm α := by linarith [hr.1]
                      positivity⟩
  · exact ⟨by have : 0 < wp α - r := by linarith [hr.2]
              have : 0 < 1 / (2 * (wp α - r)) := by positivity
              linarith, le_rfl⟩

lemma Iq_nonneg {α r : ℝ} (hα : 1 < α) (hr : r ∈ Ioo (wm α) (wp α)) : 0 ≤ Iq α r := by
  have h := Lt_le_Iq hα hr (zero_mem_Tset hr)
  have h0 : Lt α r 0 = 0 := by simp [Lt]
  linarith

/-- Making the constraint strict at a small cost in `I_q(m₊) + I_q(m₋)`. -/
lemma strict_pair {α q s mp mm γ : ℝ} (hα : 1 < α) (hq : q ∈ Ioo (-1 : ℝ) 1) (hmp : mp ∈ Ioo (wm α) (wp α))
    (hmm : mm ∈ Ioo (wm α) (wp α)) (hc : (1 + q) * mp + (1 - q) * mm ≤ 2 * s) (hγ : 0 < γ) :
    ∃ mp' ∈ Ioo (wm α) (wp α), ∃ mm' ∈ Ioo (wm α) (wp α), (1 + q) * mp' + (1 - q) * mm' < 2 * s ∧
      Iq α mp' + Iq α mm' ≤ Iq α mp + Iq α mm + γ := by
  have hq1 : 0 < 1 + q := by linarith [hq.1]
  have hq2 : 0 < 1 - q := by linarith [hq.2]
  have hwm1 := wm_lt_one hα
  have hwp1 := one_lt_wp hα
  -- lowering one coordinate, keeping `I_q` within `γ`
  have lower : ∀ m ∈ Ioo (wm α) (wp α), ∃ m' ∈ Ioo (wm α) (wp α), m' < m ∧ Iq α m' ≤ Iq α m + γ := by
    intro m hm
    rcases lt_trichotomy m 1 with h | h | h
    · have hc := (continuousOn_Iq hα).continuousAt (Ioo_mem_nhds hm.1 h)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc γ hγ
      set m' := max (m - δ / 2) ((wm α + m) / 2)
      have hm'1 : m' < m := max_lt (by linarith) (by linarith [hm.1])
      have hm'2 : wm α < m' := lt_of_lt_of_le (by linarith [hm.1]) (le_max_right _ _)
      refine ⟨m', ⟨hm'2, by linarith [hm.2]⟩, hm'1, ?_⟩
      have hd : dist m' m < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have := le_max_left (m - δ / 2) ((wm α + m) / 2)
        linarith
      have := hδ' hd
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]
    · subst h
      obtain ⟨hsq, -, -⟩ := sq_spec hα hγ
      set m' := (sq α γ + 1) / 2
      have h1 : m' < 1 := by simp only [m']; linarith [hsq.2]
      have h2 : sq α γ < m' := by simp only [m']; linarith [hsq.2]
      refine ⟨m', ⟨by linarith [hsq.1], by linarith⟩, h1, ?_⟩
      have := Iq_lt_of_gt_sq hα hγ h1 h2
      linarith [Iq_nonneg hα hm]
    · set m' := (1 + m) / 2
      refine ⟨m', ⟨by simp only [m']; linarith, by simp only [m']; linarith [hm.2]⟩, by simp only [m']; linarith,
        ?_⟩
      have := Iq_mono_high hα (r := m') (r' := m) (by simp only [m']; linarith) (by simp only [m']; linarith) hm.2
      linarith
  obtain ⟨mp', hmp', hlt, hI⟩ := lower mp hmp
  refine ⟨mp', hmp', mm, hmm, ?_, by linarith⟩
  have := mul_lt_mul_of_pos_left hlt hq1
  linarith

theorem ranktwo_rq {α q s : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hq : q ∈ Ioo (-1 : ℝ) 1)
    (u₁ u₂ : ∀ j, Mat (p j) 1) (hu : ∀ j, sqn (u₁ j) = 1 ∧ sqn (u₂ j) = 1 ∧ frob (u₁ j) (u₂ j) = q)
    (η : ∀ j, Measure (Matrix (Fin (p j)) (Fin (p j)) ℝ)) (hη : ∀ j, IsHaarSO (p j) (η j))
    (V₀ : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℝ) (hV₀ : ∀ j, V₀ j ∈ orthogonalGroup (Fin (p j)) ℝ)
    (hsm : wm α < s) (hsp : s < wp α) {ε : ℝ} (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X | -Rq α s q - ε ≤
      log ((haarCoset (η j) (V₀ j)).real {V | quadF (specDiag α X) (Vᵀ * u₁ j) ≤ s ∧
        quadF (specDiag α X) (Vᵀ * u₂ j) ≤ s}) / p j} := by
  set Vs := {v | ∃ mp ∈ Ioo (wm α) (wp α), ∃ mm ∈ Ioo (wm α) (wp α),
    (1 + q) * mp + (1 - q) * mm ≤ 2 * s ∧ v = Iq α mp + Iq α mm}
  have hne : Vs.Nonempty := ⟨_, s, ⟨hsm, hsp⟩, s, ⟨hsm, hsp⟩, by linarith, rfl⟩
  have hbdd : BddBelow Vs := ⟨0, by
    rintro v ⟨mp, hmp, mm, hmm, -, rfl⟩
    linarith [Iq_nonneg hα hmp, Iq_nonneg hα hmm]⟩
  obtain ⟨v, ⟨mp, hmp, mm, hmm, hc, rfl⟩, hv⟩ :=
    exists_lt_of_csInf_lt hne (show sInf Vs < sInf Vs + ε / 4 by linarith)
  obtain ⟨mp', hmp', mm', hmm', hlt, hI⟩ := strict_pair hα hq hmp hmm hc (γ := ε / 4) (by positivity)
  have hlow := ranktwo_lower hα hs hq u₁ u₂ hu η hη V₀ hV₀ hmp' hmm' hlt (ε := ε / 2) (by positivity)
  refine probTo1_mono' (fun j X hX => ?_) hlow
  simp only [Set.mem_setOf_eq] at hX ⊢
  have hpR : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
  have hlog := Real.log_le_log (exp_pos _) hX
  rw [Real.log_exp] at hlog
  rw [le_div_iff₀ hpR]
  have hR : Rq α s q = sInf Vs := rfl
  have : Iq α mp' + Iq α mm' + ε / 2 ≤ Rq α s q + ε := by rw [hR]; linarith
  have := mul_le_mul_of_nonneg_left this hpR.le
  linarith

end RqForm

/-! ### `lem:ranktwo` -/

section Main

open Matrix

/-- **`lem:ranktwo`** (pairs given the spectrum: a lower bound). Let `u₁ · u₂ = q ∈ (−1,1)`, `V` Haar on a coset of
`SO(p)` independent of the spectrum, `Λ` the diagonal matrix of eigenvalues of `W'`, `A_y = {v : vᵀΛv ≤ y}`. If
`m_± ∈ (w'₋,w'₊)` and `(1+q)m₊ + (1−q)m₋ < 2s`, then for every `ε > 0`, with probability tending to one,
`P(Vᵀu₁ ∈ A_s, Vᵀu₂ ∈ A_s | Λ) ≥ e^{−p(I_q(m₊) + I_q(m₋) + ε)}`. In particular
`liminf (1/p) log P(Vᵀu₁ ∈ A_s, Vᵀu₂ ∈ A_s | Λ) ≥ −R_q(s,q)` in probability, for `s ∈ (w'₋, w'₊)`.

*Departure from the paper.* The "in particular" clause needs `s > w'₋` (for `s ≤ w'₋` the set defining `R_q` is
empty and Lean's `sInf ∅ = 0`; in the paper `R_q = +∞` there and the clause is vacuous). The proof does not use
Cauchy interlacing: the pair is realised as `w_± = c x̂₁ ± d b̂` from two independent Gaussian vectors (Gram–Schmidt),
both are tilted jointly on two distinct eigen-directions near the condensation points, and the cross terms are
`o(p)` by Chebyshev. -/
theorem lem_ranktwo {α q s mp mm : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hq : q ∈ Set.Ioo (-1) 1)
    (u₁ u₂ : ∀ j, Mat (p j) 1) (hu : ∀ j, sqn (u₁ j) = 1 ∧ sqn (u₂ j) = 1 ∧ frob (u₁ j) (u₂ j) = q)
    (η : ∀ j, Measure (Matrix (Fin (p j)) (Fin (p j)) ℝ)) (hη : ∀ j, IsHaarSO (p j) (η j))
    (V₀ : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℝ) (hV₀ : ∀ j, V₀ j ∈ orthogonalGroup (Fin (p j)) ℝ) :
    let Pr := fun j (X : Matrix (Fin (n j)) (Fin (p j)) ℝ) (y : ℝ) => (haarCoset (η j) (V₀ j)).real
      {V | quadF (specDiag α X) (Vᵀ * u₁ j) ≤ y ∧ quadF (specDiag α X) (Vᵀ * u₂ j) ≤ y}
    (mp ∈ Ioo (wm α) (wp α) → mm ∈ Ioo (wm α) (wp α) → (1 + q) * mp + (1 - q) * mm < 2 * s →
      ∀ ε > 0, ProbTo1 (fun j => Xlaw (n j) (p j))
        fun j => {X | exp (-(p j) * (Iq α mp + Iq α mm + ε)) ≤ Pr j X s}) ∧
    (wm α < s → s < wp α → ∀ ε > 0, ProbTo1 (fun j => Xlaw (n j) (p j))
        fun j => {X | -Rq α s q - ε ≤ log (Pr j X s) / p j}) := by
  intro Pr
  exact ⟨fun hmp hmm hlt ε hε => ranktwo_lower hα hs hq u₁ u₂ hu η hη V₀ hV₀ hmp hmm hlt hε,
    fun hsm hsp ε hε => ranktwo_rq hα hs hq u₁ u₂ hu η hη V₀ hV₀ hsm hsp hε⟩

end Main

end FrozenCGMT.Limit
