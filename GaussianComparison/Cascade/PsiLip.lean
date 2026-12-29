/-
Paper V, `lem:functionals` (a) for `ψ_f`: tools. The one-body functional at fixed depth is `1`-Lipschitz in
`δ Σ_l ‖q_l − q'_l‖_F` (`psiStep_lip`).

Proof (Guerra's interpolation). Double the marks, `ω_l ∈ ℝ^{k ⊕ k}`, and interpolate the field
`√2[√(1−θ)(q_l − q_{l−1})^{1/2} ω_l^{(1)} + √θ (q'_l − q'_{l−1})^{1/2} ω_l^{(2)}]` together with the self-overlap term
`xᵀ((1−θ)q_r + θq'_r)x`. At `θ = 0, 1` the cascade is that of `ψ_f(q)`, `ψ_f(q')` (`casc_map` with a projection). For
`θ ∈ (0,1)` the derivative (`hasDerivAt_casc`) is computed by Gaussian integration by parts along the recursion
(`ibp_tlt`): the one-replica terms cancel the derivative of the self-overlap term, and what is left is
`−δ Σ_i E⟨xᵀ(q'_i − q_i)y⟩_i`, which is at most `δ Σ_i ‖q'_i − q_i‖_F` since `|x| ≤ 1` on `Λ`.
-/
import GaussianComparison.Cascade.Types

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Continuity of the recursion -/

section CascCont

variable {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {r : ℕ}
  {P : ℕ → Measure M}

/-- `E X₀` is continuous along uniformly Lipschitz leaves that converge pointwise. -/
lemma casc_tendsto_of_lip {A : Type*} {F : Filter A} [F.IsCountablyGenerated] {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P)
    {L : A → Branch M r → ℝ} {L₀ : Branch M r → ℝ} (hL : ∀ᶠ a in F, LipB K (L a)) (hL₀ : LipB K L₀)
    (hlim : ∀ ω, Tendsto (fun a => L a ω) F (𝓝 (L₀ ω))) :
    Tendsto (fun a => casc P (L a)) F (𝓝 (casc P L₀)) := by
  have hX := xrec_tendsto hK hP hL hL₀ hlim r le_rfl
  unfold casc
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => |Xrec P L₀ r 0| + 1 + K * ∑ i, ‖ω i‖) ?_ ?_ ?_ (Eventually.of_forall hX)
  · exact hL.mono fun x hx => (hx.xrec hK hP r le_rfl).continuous.aestronglyMeasurable
  · filter_upwards [hL, eventually_abs_le (hX 0)] with x hx h0
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact ((hx.xrec hK hP r le_rfl).abs_le ω).trans (by linarith)
  · have hi : LipB K fun ω : Branch M r => K * ∑ i, ‖ω i‖ := fun ω ω' => by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
        have := norm_add_le (ω' i) (ω i - ω' i); rwa [add_sub_cancel] at this) hK
    have := brLaw_prob (r := r) hP
    exact (integrable_const _).add (hi.integrable hP)

end CascCont

/-! ### Finite sums -/

variable {k m r : ℕ}

lemma integral_muM {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (g : Fin m → ℝ) : ∫ x, g x ∂muM μ = ∑ x, μ x * g x := by
  have hint : ∀ x : Fin m, Integrable g (Measure.dirac x) := fun x => Integrable.of_finite
  simp only [muM]
  rw [integral_finsetSum_measure fun x _ => (hint x).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hμ x), smul_eq_mul]

lemma muM_ne_zero {μ : Fin m → ℝ} (hm : 0 < m) (hμ : ∀ x, 0 < μ x) : muM μ ≠ 0 := by
  intro h
  have h1 : ∫ x, (1 : ℝ) ∂muM μ = ∑ x, μ x * 1 := integral_muM (fun x => (hμ x).le) _
  rw [h, integral_zero_measure] at h1
  have : 0 < ∑ x, μ x * 1 := Finset.sum_pos (fun x _ => by simpa using hμ x) ⟨⟨0, hm⟩, mem_univ _⟩
  linarith

instance (μ : Fin m → ℝ) : IsFiniteMeasure (muM μ) := by
  constructor
  simp only [muM, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

/-! ### Bounds for the coefficients -/

lemma abs_coord_le_of_unit {V : Fin m → Fin k → ℝ} (hU : UnitV V) (x : Fin m) (b : Fin k) : |V x b| ≤ 1 := by
  have h1 : V x b ^ 2 ≤ V x ⬝ᵥ V x := by
    simp only [dotProduct]
    have := Finset.single_le_sum (f := fun c => V x c * V x c) (fun c _ => mul_self_nonneg (V x c)) (mem_univ b)
    nlinarith
  have := hU x
  have h2 : V x b ^ 2 ≤ 1 := h1.trans this
  simpa using Real.abs_le_sqrt h2

lemma abs_mulVec_le {V : Fin m → Fin k → ℝ} (hU : UnitV V) (A : KM k) (x : Fin m) (a : Fin k) :
    |(A *ᵥ V x) a| ≤ ∑ b, |A a b| := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le_of_unit hU x b)

lemma abs_quad_le {V : Fin m → Fin k → ℝ} (hU : UnitV V) (A : KM k) (x y : Fin m) :
    |V x ⬝ᵥ (A *ᵥ V y)| ≤ ∑ a, ∑ b, |A a b| := by
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  calc |V x a| * |(A *ᵥ V y) a| ≤ 1 * ∑ b, |A a b| :=
        mul_le_mul (abs_coord_le_of_unit hU x a) (abs_mulVec_le hU A y a) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `|xᵀAy| ≤ ‖A‖_F` for `|x|, |y| ≤ 1`. -/
lemma abs_quad_le_nF {V : Fin m → Fin k → ℝ} (hU : UnitV V) (A : KM k) (x y : Fin m) :
    |V x ⬝ᵥ (A *ᵥ V y)| ≤ nF A := by
  have e : V x ⬝ᵥ (A *ᵥ V y) = ∑ z : Fin k × Fin k, A z.1 z.2 * (V x z.1 * V y z.2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k × Fin k)) (fun z => A z.1 z.2)
    (fun z => V x z.1 * V y z.2)
  have h2 : ∑ z : Fin k × Fin k, (V x z.1 * V y z.2) ^ 2 = (V x ⬝ᵥ V x) * (V y ⬝ᵥ V y) := by
    simp only [dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hn : ∀ z : Fin m, 0 ≤ V z ⬝ᵥ V z := fun z => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h3 : (V x ⬝ᵥ V x) * (V y ⬝ᵥ V y) ≤ 1 := by
    have := mul_le_mul (hU x) (hU y) (hn y) zero_le_one; linarith
  have h4 : ∑ z : Fin k × Fin k, A z.1 z.2 ^ 2 = frob A A := by
    simp only [frob, pow_two, Fintype.sum_prod_type]
  rw [h2, h4] at hcs
  have h5 : 0 ≤ frob A A := by rw [← h4]; positivity
  rw [e, nF]
  refine Real.abs_le_sqrt ?_
  nlinarith

/-! ### The interpolation -/

/-- Doubled marks. -/
abbrev E2 (k : ℕ) := Fin k ⊕ Fin k

/-- Standard Gaussian doubled marks. -/
abbrev P2 (k : ℕ) : ℕ → Measure (E2 k → ℝ) := fun _ => gaussV (E := E2 k) 1

/-- `q_l − q_{l−1}`. -/
def incr (q : ℕ → KM k) (l : ℕ) : KM k := q l - prevM q l

/-- `√2 (D^{1/2} x)_a`. -/
def alf (D : KM k) (V : Fin m → Fin k → ℝ) (x : Fin m) (a : Fin k) : ℝ := √2 * (msq D *ᵥ V x) a

/-- The coefficients of the interpolating field. -/
def cfI (V : Fin m → Fin k → ℝ) (q q' : ℕ → KM k) (θ : ℝ) (l : ℕ) (e : E2 k) (x : Fin m) : ℝ :=
  Sum.elim (fun a => √(1 - θ) * alf (incr q l) V x a) (fun a => √θ * alf (incr q' l) V x a) e

/-- Their derivatives in `θ`. -/
def dcfI (V : Fin m → Fin k → ℝ) (q q' : ℕ → KM k) (θ : ℝ) (l : ℕ) (e : E2 k) (x : Fin m) : ℝ :=
  Sum.elim (fun a => -(2 * √(1 - θ))⁻¹ * alf (incr q l) V x a) (fun a => (2 * √θ)⁻¹ * alf (incr q' l) V x a) e

/-- The interpolating exponent. -/
def HI (V : Fin m → Fin k → ℝ) (f : Fin m → ℝ) (q q' : ℕ → KM k) (θ : ℝ) (ω : Branch (E2 k → ℝ) r) (x : Fin m) :
    ℝ :=
  (∑ l : Fin (r + 1), ∑ e, ω l e * cfI V q q' θ l e x) - V x ⬝ᵥ (((1 - θ) • q r + θ • q' r) *ᵥ V x) + f x

section Bounds

variable {V : Fin m → Fin k → ℝ} (hU : UnitV V) (f : Fin m → ℝ) (q q' : ℕ → KM k)
include hU

/-- `√2 Σ_{ab} |(D^{1/2})_{ab}|`. -/
def Aal (D : KM k) : ℝ := √2 * ∑ a, ∑ b, |msq D a b|

omit hU in
lemma Aal_nonneg (D : KM k) : 0 ≤ Aal D := mul_nonneg (Real.sqrt_nonneg _) (by positivity)

lemma abs_alf_le (D : KM k) (x : Fin m) (a : Fin k) : |alf D V x a| ≤ Aal D := by
  rw [alf, Aal, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((abs_mulVec_le hU _ x a).trans ?_) (Real.sqrt_nonneg _)
  exact Finset.single_le_sum (f := fun a => ∑ b, |msq D a b|) (fun _ _ => by positivity) (mem_univ a)

/-- The bound on the coefficients. -/
def Bc (r : ℕ) (q q' : ℕ → KM k) : ℝ := ∑ l ∈ range (r + 1), (Aal (incr q l) + Aal (incr q' l))

omit hU in
lemma Bc_nonneg : 0 ≤ Bc r q q' := Finset.sum_nonneg fun l _ => add_nonneg (Aal_nonneg _) (Aal_nonneg _)

lemma abs_cfI_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) (e : E2 k) (x : Fin m) :
    |cfI V q q' θ l e x| ≤ Bc r q q' := by
  have hl' : l ∈ range (r + 1) := Finset.mem_range.2 (by omega)
  have h1 : Aal (incr q l) + Aal (incr q' l) ≤ Bc r q q' :=
    Finset.single_le_sum (f := fun l => Aal (incr q l) + Aal (incr q' l))
      (fun _ _ => add_nonneg (Aal_nonneg _) (Aal_nonneg _)) hl'
  have s1 : √(1 - θ) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hθ.1])
  have s2 : √θ ≤ 1 := Real.sqrt_le_one.2 hθ.2
  rcases e with a | a
  · simp only [cfI, Sum.elim_inl, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := abs_alf_le hU (incr q l) x a
    have := Aal_nonneg (incr q' l)
    nlinarith [Real.sqrt_nonneg (1 - θ), abs_nonneg (alf (incr q l) V x a)]
  · simp only [cfI, Sum.elim_inr, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := abs_alf_le hU (incr q' l) x a
    have := Aal_nonneg (incr q l)
    nlinarith [Real.sqrt_nonneg θ, abs_nonneg (alf (incr q' l) V x a)]

omit hU in
lemma HI_sub (θ : ℝ) (ω ω' : Branch (E2 k → ℝ) r) (x : Fin m) :
    HI V f q q' θ ω x - HI V f q q' θ ω' x = ∑ l : Fin (r + 1), ∑ e, (ω l e - ω' l e) * cfI V q q' θ l e x := by
  simp only [HI, sub_mul, Finset.sum_sub_distrib]; ring

/-- The constant of the exponent at the zero branch. -/
def C0I (f : Fin m → ℝ) (r : ℕ) (q q' : ℕ → KM k) : ℝ := ∑ a, ∑ b, (|q r a b| + |q' r a b|) + ∑ x, |f x|

lemma HI_OK {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HOK (HI (r := r) V f q q' θ) (Fintype.card (E2 k) * Bc r q q') (C0I f r q q') where
  hK := mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q q')
  meas := by
    refine measurable_from_prod_countable_left fun x => ?_
    refine (?_ : Continuous fun ω : Branch (E2 k → ℝ) r => HI V f q q' θ ω x).measurable
    unfold HI
    fun_prop
  lip := fun x ω ω' => by
    have h := HI_sub (V := V) f q q' θ ω ω' x
    have hb : ∑ l : Fin (r + 1), ∑ e, (ω l e - ω' l e) * cfI V q q' θ l e x ≤
        ∑ l : Fin (r + 1), ∑ e : E2 k, ‖ω l - ω' l‖ * Bc r q q' := by
      refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun e _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (abs_cfI_le hU q q' hθ (by omega) e x) (abs_nonneg _) (norm_nonneg _)
      have := norm_le_pi_norm (ω l - ω' l) e
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have e2 : ∑ l : Fin (r + 1), ∑ e : E2 k, ‖ω l - ω' l‖ * Bc r q q' =
        (Fintype.card (E2 k) * Bc r q q') * ∑ i, ‖ω i - ω' i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    show HI V f q q' θ ω x ≤ HI V f q q' θ ω' x + _
    linarith
  bd0 x := by
    have e : HI (r := r) V f q q' θ 0 x = -(V x ⬝ᵥ (((1 - θ) • q r + θ • q' r) *ᵥ V x)) + f x := by
      simp [HI]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have h1 := abs_quad_le hU ((1 - θ) • q r + θ • q' r) x x
    have h2 : ∑ a, ∑ b, |((1 - θ) • q r + θ • q' r) a b| ≤ ∑ a, ∑ b, (|q r a b| + |q' r a b|) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2] : (0 : ℝ) ≤ 1 - θ), abs_of_nonneg hθ.1]
      have := abs_nonneg (q r a b); have := abs_nonneg (q' r a b)
      nlinarith [hθ.1, hθ.2]
    have h3 : |f x| ≤ ∑ x, |f x| := Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (mem_univ x)
    unfold C0I; linarith

end Bounds

/-! ### The two ends -/

section Ends

variable {V : Fin m → Fin k → ℝ} (f : Fin m → ℝ) (q q' : ℕ → KM k)

lemma dot_msq_eq (D : KM k) (z : Fin k → ℝ) (x : Fin m) :
    ∑ a, z a * alf D V x a = √2 * ((msq D *ᵥ z) ⬝ᵥ V x) := by
  have hs : ∀ a b, msq D a b = msq D b a := fun a b => by
    have := congrFun (congrFun (msq_transpose D) b) a; simpa [transpose_apply] using this
  simp only [alf, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs a b]; ring

/-- At `θ = 0` the exponent is that of `ψ_f(q)`, seen through the first half of the marks. -/
lemma HI_zero (ω : Branch (E2 k → ℝ) r) (x : Fin m) :
    HI V f q q' 0 ω x = Hq V f q (fun i a => ω i (Sum.inl a)) x := by
  simp only [HI, Hq, wq, cfI, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_zero, Real.sqrt_one,
    Real.sqrt_zero, one_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, one_smul, zero_smul]
  congr 2
  rw [sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := dot_msq_eq (V := V) (incr q l) (fun a => ω l (Sum.inl a)) x
  simp only [incr] at this ⊢
  rw [← this]

/-- At `θ = 1` the exponent is that of `ψ_f(q')`, seen through the second half of the marks. -/
lemma HI_one (ω : Branch (E2 k → ℝ) r) (x : Fin m) :
    HI V f q q' 1 ω x = Hq V f q' (fun i a => ω i (Sum.inr a)) x := by
  simp only [HI, Hq, wq, cfI, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_self, Real.sqrt_one,
    Real.sqrt_zero, one_mul, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, one_smul, zero_smul]
  congr 2
  rw [sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := dot_msq_eq (V := V) (incr q' l) (fun a => ω l (Sum.inr a)) x
  simp only [incr] at this ⊢
  rw [← this]

lemma map_inl_gauss : (gaussV (E := E2 k) 1).map (fun z a => z (Sum.inl a)) = gaussV (E := Fin k) 1 := by
  have h := (measurePreserving_sumPiEquivProdPi (X := fun _ : E2 k => ℝ) (fun _ => ProbabilityTheory.gaussianReal 0 1)).map_eq
  have e : (fun z : E2 k → ℝ => fun a => z (Sum.inl a)) = Prod.fst ∘ MeasurableEquiv.sumPiEquivProdPi _ := rfl
  rw [e, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), h, Measure.map_fst_prod]
  simp

lemma map_inr_gauss : (gaussV (E := E2 k) 1).map (fun z a => z (Sum.inr a)) = gaussV (E := Fin k) 1 := by
  have h := (measurePreserving_sumPiEquivProdPi (X := fun _ : E2 k => ℝ) (fun _ => ProbabilityTheory.gaussianReal 0 1)).map_eq
  have e : (fun z : E2 k → ℝ => fun a => z (Sum.inr a)) = Prod.snd ∘ MeasurableEquiv.sumPiEquivProdPi _ := rfl
  rw [e, ← Measure.map_map measurable_snd (MeasurableEquiv.measurable _), h, Measure.map_snd_prod]
  simp

end Ends

section EndCasc

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (q q' : ℕ → KM k)
include hV hU

lemma norm_elim_le (u : Fin k → ℝ) : ‖(Sum.elim u 0 : E2 k → ℝ)‖ ≤ ‖u‖ ∧ ‖(Sum.elim 0 u : E2 k → ℝ)‖ ≤ ‖u‖ := by
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_ <;> rcases e with a | a <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, norm_zero, norm_nonneg] <;> exact norm_le_pi_norm u a

/-- The leaf of `ψ_f(q)` is Lipschitz in the marks. -/
lemma lfE_Hq_lip : LipB (Fintype.card (E2 k) * Bc r q q) (lfE (muM μ) (Hq (r := r) V f q)) := by
  have hOK := HI_OK (r := r) hU f q q (θ := 0) ⟨le_rfl, zero_le_one⟩
  have hL := hOK.lfE_lip (π₀ := muM μ) (muM_ne_zero hV.ne hV.pos)
  have e : ∀ ω : Branch (Fin k → ℝ) r, lfE (muM μ) (Hq (r := r) V f q) ω =
      lfE (muM μ) (HI V f q q 0) (fun i => Sum.elim (ω i) 0) := fun ω => by
    simp only [lfE, HI_zero, Sum.elim_inl]
  intro ω ω'
  rw [e, e]
  refine (hL _ (fun i => Sum.elim (ω' i) 0)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hOK.hK) _)
  have : (Sum.elim (ω i) 0 : E2 k → ℝ) - Sum.elim (ω' i) 0 = Sum.elim (ω i - ω' i) 0 := by
    funext e; rcases e with a | a <;> simp
  rw [this]; exact (norm_elim_le hV hU (ω i - ω' i)).1

lemma measurable_inl : Measurable fun z : E2 k → ℝ => fun a => z (Sum.inl a) := by fun_prop

lemma measurable_inr : Measurable fun z : E2 k → ℝ => fun a => z (Sum.inr a) := by fun_prop

lemma casc_HI_zero : casc (P2 k) (lfE (muM μ) (HI (r := r) V f q q' 0)) = casc (gK k) (lfE (muM μ) (Hq (r := r) V f q)) := by
  have e : lfE (muM μ) (HI (r := r) V f q q' 0) = fun ω => lfE (muM μ) (Hq V f q) fun i a => ω i (Sum.inl a) :=
    funext fun ω => by simp only [lfE, HI_zero]
  rw [e]
  exact casc_map expMom_gauss (measurable_inl hV hU) (fun l => map_inl_gauss)
    (mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q q)) (lfE_Hq_lip hV hU f q)

lemma casc_HI_one : casc (P2 k) (lfE (muM μ) (HI (r := r) V f q q' 1)) = casc (gK k) (lfE (muM μ) (Hq (r := r) V f q')) := by
  have e : lfE (muM μ) (HI (r := r) V f q q' 1) = fun ω => lfE (muM μ) (Hq V f q') fun i a => ω i (Sum.inr a) :=
    funext fun ω => by simp only [lfE, HI_one]
  rw [e]
  exact casc_map expMom_gauss (measurable_inr hV hU) (fun l => map_inr_gauss)
    (mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q' q')) (lfE_Hq_lip hV hU f q')

/-- `θ ↦ E X₀(θ)` is continuous on `[0,1]`. -/
lemma casc_HI_contOn : ContinuousOn (fun θ => casc (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ))) (Set.Icc 0 1) := by
  intro θ₀ hθ₀
  have hπ := muM_ne_zero hV.ne hV.pos
  have hK := (HI_OK (r := r) hU f q q' hθ₀).hK
  refine casc_tendsto_of_lip hK expMom_gauss ?_ ((HI_OK hU f q q' hθ₀).lfE_lip hπ) fun ω => ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (HI_OK hU f q q' hθ).lfE_lip hπ
  · refine (Continuous.tendsto ?_ θ₀).mono_left nhdsWithin_le_nhds
    have e : (fun θ => lfE (muM μ) (HI (r := r) V f q q' θ) ω) =
        fun θ => log (∑ x, μ x * exp (HI V f q q' θ ω x)) := funext fun θ => by
      rw [lfE, integral_muM (fun x => (hV.pos x).le)]
    rw [e]
    have h1 : ∀ (l : ℕ) (e : E2 k) (x : Fin m), Continuous fun θ => cfI V q q' θ l e x := fun l e x => by
      rcases e with a | a
      · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const
      · exact Real.continuous_sqrt.mul continuous_const
    have hH : ∀ x, Continuous fun θ => HI (r := r) V f q q' θ ω x := fun x => by
      show Continuous fun θ => (∑ l : Fin (r + 1), ∑ e, ω l e * cfI V q q' θ l e x) -
        V x ⬝ᵥ (((1 - θ) • q r + θ • q' r) *ᵥ V x) + f x
      have hs : Continuous fun θ => ∑ l : Fin (r + 1), ∑ e, ω l e * cfI V q q' θ l e x :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun e _ => continuous_const.mul (h1 l e x)
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      fun_prop
    have hc : Continuous fun θ => ∑ x, μ x * exp (HI V f q q' θ ω x) :=
      continuous_finsetSum _ fun x _ => continuous_const.mul (Real.continuous_exp.comp (hH x))
    refine hc.log fun θ => (Finset.sum_pos (fun x _ => mul_pos (hV.pos x) (exp_pos _)) ⟨⟨0, hV.ne⟩, mem_univ _⟩).ne'

end EndCasc

/-! ### The derivative -/

lemma sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : |√a - √b| ≤ |a - b| / √b := by
  have hb' : 0 < √b := Real.sqrt_pos.2 hb
  rw [le_div_iff₀ hb']
  have e : (√a - √b) * (√a + √b) = a - b := by
    have := Real.sq_sqrt ha; have := Real.sq_sqrt hb.le; nlinarith
  have h1 : |√a - √b| * √b ≤ |√a - √b| * (√a + √b) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg a]) (abs_nonneg _)
  calc |√a - √b| * √b ≤ |√a - √b| * (√a + √b) := h1
    _ = |a - b| := by rw [← e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ √a + √b)]

/-- The derivative of the exponent in `θ`. -/
def HDI (V : Fin m → Fin k → ℝ) (q q' : ℕ → KM k) (θ : ℝ) (x : Branch (E2 k → ℝ) r × Fin m) : ℝ :=
  (∑ l : Fin (r + 1), ∑ e, x.1 l e * dcfI V q q' θ l e x.2) - V x.2 ⬝ᵥ ((q' r - q r) *ᵥ V x.2)

section Deriv

variable {V : Fin m → Fin k → ℝ} (f : Fin m → ℝ) (q q' : ℕ → KM k)

lemma quad_interp (θ : ℝ) (x : Fin m) (A B : KM k) :
    V x ⬝ᵥ (((1 - θ) • A + θ • B) *ᵥ V x) = V x ⬝ᵥ (A *ᵥ V x) + θ * (V x ⬝ᵥ ((B - A) *ᵥ V x)) := by
  simp only [add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  ring

lemma HI_sh (θ : ℝ) (j : Fin (r + 1)) (e : E2 k) (s : ℝ) (ω : Branch (E2 k → ℝ) r) (x : Fin m) :
    HI V f q q' θ (sh j (Pi.single e (1 : ℝ)) s ω) x = HI V f q q' θ ω x + s * cfI V q q' θ j e x := by
  have h1 : ∀ l : Fin (r + 1), ∀ e' : E2 k, sh j (Pi.single e (1 : ℝ)) s ω l e' =
      ω l e' + if l = j ∧ e' = e then s else 0 := fun l e' => by
    simp only [sh, Function.update_apply]
    by_cases hl : l = j
    · subst hl; by_cases he : e' = e
      · subst he; simp
      · simp [he]
    · simp [hl]
  have h2 : ∑ l : Fin (r + 1), ∑ e' : E2 k, (if l = j ∧ e' = e then s else 0) * cfI V q q' θ l e' x =
      s * cfI V q q' θ j e x := by
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    rw [Finset.sum_eq_single e (fun e' _ he => by simp [he]) (by simp)]
    simp
  simp only [HI, h1, add_mul, Finset.sum_add_distrib, h2]
  ring

lemma hasDerivAt_cfI {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (l : ℕ) (e : E2 k) (x : Fin m) :
    HasDerivAt (fun θ => cfI V q q' θ l e x) (dcfI V q q' θ₀ l e x) θ₀ := by
  rcases e with a | a
  · have h1 : HasDerivAt (fun θ : ℝ => 1 - θ) (-1) θ₀ := by simpa using (hasDerivAt_id θ₀).const_sub 1
    have h2 := (Real.hasDerivAt_sqrt (by linarith [hθ.2] : (1 - θ₀) ≠ 0)).comp θ₀ h1
    have h3 := h2.mul_const (alf (incr q l) V x a)
    simp only [cfI, dcfI, Sum.elim_inl]
    convert h3 using 1
    simp only [Function.comp_apply]; ring
  · have h3 := (Real.hasDerivAt_sqrt (ne_of_gt hθ.1)).mul_const (alf (incr q' l) V x a)
    simp only [cfI, dcfI, Sum.elim_inr]
    convert h3 using 1
    ring

lemma hasDerivAt_HI {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (ω : Branch (E2 k → ℝ) r) (x : Fin m) :
    HasDerivAt (fun θ => HI V f q q' θ ω x) (HDI V q q' θ₀ (ω, x)) θ₀ := by
  have h1 : HasDerivAt (fun θ => ∑ l : Fin (r + 1), ∑ e, ω l e * cfI V q q' θ l e x)
      (∑ l : Fin (r + 1), ∑ e, ω l e * dcfI V q q' θ₀ l e x) θ₀ :=
    HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun e _ => (hasDerivAt_cfI q q' hθ l e x).const_mul _
  have h2 : HasDerivAt (fun θ => V x ⬝ᵥ (q r *ᵥ V x) + θ * (V x ⬝ᵥ ((q' r - q r) *ᵥ V x)))
      (V x ⬝ᵥ ((q' r - q r) *ᵥ V x)) θ₀ := by
    simpa using ((hasDerivAt_id θ₀).mul_const (V x ⬝ᵥ ((q' r - q r) *ᵥ V x))).const_add (V x ⬝ᵥ (q r *ᵥ V x))
  have e : (fun θ => HI V f q q' θ ω x) = fun θ => (∑ l : Fin (r + 1), ∑ e, ω l e * cfI V q q' θ l e x) -
      (V x ⬝ᵥ (q r *ᵥ V x) + θ * (V x ⬝ᵥ ((q' r - q r) *ᵥ V x))) + f x := funext fun θ => by
    rw [HI, quad_interp]
  rw [e]
  exact (h1.sub h2).add_const _

end Deriv

/-! ### The pointwise identities -/

section Ident

variable {V : Fin m → Fin k → ℝ} {q q' : ℕ → KM k}

lemma alf_inner {D : KM k} (hD : D.PosSemidef) (x y : Fin m) :
    ∑ a, alf D V x a * alf D V y a = 2 * (V x ⬝ᵥ (D *ᵥ V y)) := by
  have e1 : ∑ a, alf D V x a * alf D V y a = 2 * ((msq D *ᵥ V x) ⬝ᵥ (msq D *ᵥ V y)) := by
    simp only [alf, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    calc √2 * (msq D *ᵥ V x) a * (√2 * (msq D *ᵥ V y) a) = (√2 * √2) * ((msq D *ᵥ V x) a * (msq D *ᵥ V y) a) := by ring
      _ = _ := by rw [this]
  rw [e1, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, msq_transpose, mulVec_mulVec, msq_mul_self hD,
    dotProduct_comm]

lemma incr_psd (hq : MonoT r q) {l : ℕ} (hl : l ≤ r) : (incr q l).PosSemidef := by
  rcases l with _ | l
  · simpa [incr, prevM] using hq.zero
  · simpa [incr, prevM] using hq.step l (by omega)

lemma sum_dcf_cf {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hq : MonoT r q) (hq' : MonoT r q') {l : ℕ} (hl : l ≤ r)
    (x y : Fin m) :
    ∑ e, dcfI V q q' θ l e x * cfI V q q' θ l e y = V x ⬝ᵥ ((incr q' l - incr q l) *ᵥ V y) := by
  have h1 : 0 < √(1 - θ) := Real.sqrt_pos.2 (by linarith [hθ.2])
  have h2 : 0 < √θ := Real.sqrt_pos.2 hθ.1
  simp only [Fintype.sum_sum_type, dcfI, cfI, Sum.elim_inl, Sum.elim_inr]
  have e1 : ∑ a, -(2 * √(1 - θ))⁻¹ * alf (incr q l) V x a * (√(1 - θ) * alf (incr q l) V y a) =
      -(1 / 2) * ∑ a, alf (incr q l) V x a * alf (incr q l) V y a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have e2 : ∑ a, (2 * √θ)⁻¹ * alf (incr q' l) V x a * (√θ * alf (incr q' l) V y a) =
      (1 / 2) * ∑ a, alf (incr q' l) V x a * alf (incr q' l) V y a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  rw [e1, e2, alf_inner (incr_psd hq hl), alf_inner (incr_psd hq' hl), sub_mulVec, dotProduct_sub]
  ring

lemma sum_range_incr (q : ℕ → KM k) (i : ℕ) : ∑ l ∈ range (i + 1), incr q l = q i := by
  induction i with
  | zero => simp [incr, prevM]
  | succ i ih => rw [Finset.sum_range_succ, ih]; simp [incr, prevM]

/-- `Σ_{l ≤ i} Σ_e (∂_θc_{le})(x) c_{le}(y) = xᵀ(q'_i − q_i)y`. -/
lemma sum_le_dcf_cf {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hq : MonoT r q) (hq' : MonoT r q') {i : ℕ} (hi : i ≤ r)
    (x y : Fin m) :
    ∑ l : Fin (r + 1), (if (l : ℕ) ≤ i then ∑ e, dcfI V q q' θ l e x * cfI V q q' θ l e y else 0) =
      V x ⬝ᵥ ((q' i - q i) *ᵥ V y) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ i then ∑ e, dcfI V q q' θ l e x * cfI V q q' θ l e y else 0),
    ← Finset.sum_filter]
  have hf : (range (r + 1)).filter (· ≤ i) = range (i + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  have : ∀ l ∈ range (i + 1), ∑ e, dcfI V q q' θ l e x * cfI V q q' θ l e y =
      V x ⬝ᵥ ((incr q' l - incr q l) *ᵥ V y) := fun l hl =>
    sum_dcf_cf hθ hq hq' (by have := Finset.mem_range.1 hl; omega) x y
  rw [Finset.sum_congr rfl this]
  simp only [sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib]
  have e : ∀ g : ℕ → KM k, ∑ l ∈ range (i + 1), V x ⬝ᵥ (g l *ᵥ V y) = V x ⬝ᵥ ((∑ l ∈ range (i + 1), g l) *ᵥ V y) :=
    fun g => by rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [e, e, sum_range_incr, sum_range_incr]

end Ident

/-! ### The derivative of the cascade -/

section CascDeriv

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (q q' : ℕ → KM k)
include hV hU

/-- `1/√θ + 1/√(1−θ)`. -/
def Lth (θ : ℝ) : ℝ := 1 / √θ + 1 / √(1 - θ)

lemma abs_cfI_sub_le {θ₀ s : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r)
    (e : E2 k) (x : Fin m) :
    |cfI V q q' s l e x - cfI V q q' θ₀ l e x| ≤ |s - θ₀| * (Lth θ₀ * Bc r q q') := by
  have hl' : l ∈ range (r + 1) := Finset.mem_range.2 (by omega)
  have hB : Aal (incr q l) + Aal (incr q' l) ≤ Bc r q q' :=
    Finset.single_le_sum (f := fun l => Aal (incr q l) + Aal (incr q' l))
      (fun _ _ => add_nonneg (Aal_nonneg _) (Aal_nonneg _)) hl'
  have hA := Aal_nonneg (incr q l)
  have hA' := Aal_nonneg (incr q' l)
  have h1 : 0 < √(1 - θ₀) := Real.sqrt_pos.2 (by linarith [hθ.2])
  have h2 : 0 < √θ₀ := Real.sqrt_pos.2 hθ.1
  have hp1 : 0 ≤ 1 / √θ₀ := by positivity
  have hp2 : 0 ≤ 1 / √(1 - θ₀) := by positivity
  have hL1 : 1 / √(1 - θ₀) ≤ Lth θ₀ := by unfold Lth; linarith
  have hL2 : 1 / √θ₀ ≤ Lth θ₀ := by unfold Lth; linarith
  have hsa : 0 ≤ |s - θ₀| := abs_nonneg _
  have hLt : 0 ≤ |s - θ₀| * Lth θ₀ := mul_nonneg hsa (by unfold Lth; positivity)
  rcases e with a | a
  · simp only [cfI, Sum.elim_inl, ← sub_mul, abs_mul]
    have hs1 := sqrt_sub_sqrt_le (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) (by linarith [hθ.2] : (0 : ℝ) < 1 - θ₀)
    rw [show (1 - s) - (1 - θ₀) = -(s - θ₀) by ring, abs_neg] at hs1
    have hα := abs_alf_le hU (incr q l) x a
    have k1 : |s - θ₀| / √(1 - θ₀) ≤ |s - θ₀| * Lth θ₀ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hL1 hsa
    calc |√(1 - s) - √(1 - θ₀)| * |alf (incr q l) V x a| ≤ (|s - θ₀| * Lth θ₀) * Bc r q q' :=
          mul_le_mul (hs1.trans k1) (hα.trans (by linarith)) (abs_nonneg _) hLt
      _ = _ := by ring
  · simp only [cfI, Sum.elim_inr, ← sub_mul, abs_mul]
    have hs1 := sqrt_sub_sqrt_le hs.1 hθ.1
    have hα := abs_alf_le hU (incr q' l) x a
    have k1 : |s - θ₀| / √θ₀ ≤ |s - θ₀| * Lth θ₀ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hL2 hsa
    calc |√s - √θ₀| * |alf (incr q' l) V x a| ≤ (|s - θ₀| * Lth θ₀) * Bc r q q' :=
          mul_le_mul (hs1.trans k1) (hα.trans (by linarith)) (abs_nonneg _) hLt
      _ = _ := by ring

/-- The constant of `hq` in `hasDerivAt_casc`. -/
def CqI (θ₀ : ℝ) (r : ℕ) (q q' : ℕ → KM k) : ℝ :=
  Fintype.card (E2 k) * (Lth θ₀ * Bc r q q') + ∑ a, ∑ b, |(q' r - q r) a b|

lemma HI_sub_theta {θ₀ s : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ω : Branch (E2 k → ℝ) r) (x : Fin m) :
    |HI V f q q' s ω x - HI V f q q' θ₀ ω x| ≤ |s - θ₀| * (CqI θ₀ r q q' * exp (1 * ∑ i, ‖ω i‖)) := by
  have e : HI V f q q' s ω x - HI V f q q' θ₀ ω x =
      (∑ l : Fin (r + 1), ∑ e, ω l e * (cfI V q q' s l e x - cfI V q q' θ₀ l e x)) -
        (s - θ₀) * (V x ⬝ᵥ ((q' r - q r) *ᵥ V x)) := by
    simp only [HI, quad_interp, mul_sub, Finset.sum_sub_distrib]; ring
  set N := ∑ i, ‖ω i‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hLB : 0 ≤ Lth θ₀ * Bc r q q' := by
    have h1 : 0 < √(1 - θ₀) := Real.sqrt_pos.2 (by linarith [hθ.2])
    have h2 : 0 < √θ₀ := Real.sqrt_pos.2 hθ.1
    exact mul_nonneg (by unfold Lth; positivity) (Bc_nonneg q q')
  have h1 : |∑ l : Fin (r + 1), ∑ e, ω l e * (cfI V q q' s l e x - cfI V q q' θ₀ l e x)| ≤
      |s - θ₀| * (Fintype.card (E2 k) * (Lth θ₀ * Bc r q q')) * N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ l : Fin (r + 1), |∑ e, ω l e * (cfI V q q' s l e x - cfI V q q' θ₀ l e x)| ≤
        Fintype.card (E2 k) * (|s - θ₀| * (Lth θ₀ * Bc r q q')) * ‖ω l‖ := fun l => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ e, |ω l e * (cfI V q q' s l e x - cfI V q q' θ₀ l e x)| ≤
            ∑ e : E2 k, ‖ω l‖ * (|s - θ₀| * (Lth θ₀ * Bc r q q')) := Finset.sum_le_sum fun e _ => by
            rw [abs_mul]
            exact mul_le_mul (by simpa using norm_le_pi_norm (ω l) e) (abs_cfI_sub_le hV hU q q' hθ hs (by omega) e x)
              (abs_nonneg _) (norm_nonneg _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    refine (Finset.sum_le_sum fun l _ => this l).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]; ring
  have h2 : |(s - θ₀) * (V x ⬝ᵥ ((q' r - q r) *ᵥ V x))| ≤ |s - θ₀| * ∑ a, ∑ b, |(q' r - q r) a b| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_quad_le hU _ x x) (abs_nonneg _)
  have hE1 : N ≤ exp (1 * N) := by rw [one_mul]; linarith [add_one_le_exp N]
  have hE2 : 1 ≤ exp (1 * N) := Real.one_le_exp (by linarith)
  have hC : 0 ≤ ∑ a, ∑ b, |(q' r - q r) a b| := by positivity
  rw [e]
  refine (abs_sub _ _).trans ?_
  have hsa := abs_nonneg (s - θ₀)
  have hcard : (0 : ℝ) ≤ Fintype.card (E2 k) := Nat.cast_nonneg _
  have k1 : |s - θ₀| * (Fintype.card (E2 k) * (Lth θ₀ * Bc r q q')) * N ≤
      |s - θ₀| * (Fintype.card (E2 k) * (Lth θ₀ * Bc r q q')) * exp (1 * N) :=
    mul_le_mul_of_nonneg_left hE1 (by positivity)
  have k2 : |s - θ₀| * ∑ a, ∑ b, |(q' r - q r) a b| ≤ |s - θ₀| * ((∑ a, ∑ b, |(q' r - q r) a b|) * exp (1 * N)) := by
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hC hE2) hsa
  unfold CqI
  have : |s - θ₀| * ((Fintype.card (E2 k) * (Lth θ₀ * Bc r q q') + ∑ a, ∑ b, |(q' r - q r) a b|) * exp (1 * N)) =
      |s - θ₀| * (Fintype.card (E2 k) * (Lth θ₀ * Bc r q q')) * exp (1 * N) +
        |s - θ₀| * ((∑ a, ∑ b, |(q' r - q r) a b|) * exp (1 * N)) := by ring
  rw [this]
  linarith

/-- The derivative of `θ ↦ E X₀(θ)` on `(0,1)`. -/
lemma hasDerivAt_casc_HI {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun θ => casc (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ)))
      (tlt (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ₀)) (av (muM μ) (HI V f q q' θ₀) (HDI V q q' θ₀))) θ₀ := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hnhd : Set.Icc (0 : ℝ) 1 ∈ 𝓝 θ₀ := Icc_mem_nhds hθ.1 hθ.2
  have hC : 0 ≤ CqI θ₀ r q q' := by
    have h1 : 0 < √(1 - θ₀) := Real.sqrt_pos.2 (by linarith [hθ.2])
    have h2 : 0 < √θ₀ := Real.sqrt_pos.2 hθ.1
    have := Bc_nonneg (r := r) q q'
    unfold CqI Lth; positivity
  refine hasDerivAt_casc (H := fun θ => HI (r := r) V f q q' θ) (H' := HDI V q q' θ₀) hπ expMom_gauss
    (Filter.mem_of_superset hnhd fun s hs => HI_OK hU f q q' hs) hC zero_le_one
    (Filter.mem_of_superset hnhd fun s hs => HI_sub_theta hV hU f q q' hθ hs)
    fun ω x => hasDerivAt_HI f q q' hθ ω x

end CascDeriv

/-! ### Integration by parts -/

section Compute

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
  {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1)

/-- The bound for the derivatives of the coefficients. -/
def Ld (θ : ℝ) : ℝ := (2 * √(1 - θ))⁻¹ + (2 * √θ)⁻¹

include hU hθ in
lemma abs_dcfI_le {l : ℕ} (hl : l ≤ r) (e : E2 k) (x : Fin m) : |dcfI V q q' θ₀ l e x| ≤ Ld θ₀ * Bc r q q' := by
  have hl' : l ∈ range (r + 1) := Finset.mem_range.2 (by omega)
  have hB : Aal (incr q l) + Aal (incr q' l) ≤ Bc r q q' :=
    Finset.single_le_sum (f := fun l => Aal (incr q l) + Aal (incr q' l))
      (fun _ _ => add_nonneg (Aal_nonneg _) (Aal_nonneg _)) hl'
  have hA := Aal_nonneg (incr q l)
  have hA' := Aal_nonneg (incr q' l)
  have h1 : 0 < √(1 - θ₀) := Real.sqrt_pos.2 (by linarith [hθ.2])
  have h2 : 0 < √θ₀ := Real.sqrt_pos.2 hθ.1
  have p1 : 0 ≤ (2 * √(1 - θ₀))⁻¹ := by positivity
  have p2 : 0 ≤ (2 * √θ₀)⁻¹ := by positivity
  have hB0 : 0 ≤ Bc r q q' := Bc_nonneg q q'
  rcases e with a | a
  · simp only [dcfI, Sum.elim_inl, abs_mul, abs_neg, abs_of_nonneg p1]
    have := abs_alf_le hU (incr q l) x a
    unfold Ld
    nlinarith
  · simp only [dcfI, Sum.elim_inr, abs_mul, abs_of_nonneg p2]
    have := abs_alf_le hU (incr q' l) x a
    unfold Ld
    nlinarith

include hV hU hθ in
lemma ibp_coord (l : Fin (r + 1)) (e : E2 k) :
    (tlt (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ₀)) fun ω =>
        ω l e * av (muM μ) (HI V f q q' θ₀) (fun x => dcfI V q q' θ₀ l e x.2) ω) =
      tlt (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ₀))
          (av (muM μ) (HI V f q q' θ₀) fun x => 0 + dcfI V q q' θ₀ l e x.2 * cfI V q q' θ₀ l e x.2) -
        dl r * ∑ i ∈ Icc (l : ℕ) r, lev (P2 k) (muM μ) (HI (r := r) V f q q' θ₀) i
          fun x y => dcfI V q q' θ₀ l e x.2 * cfI V q q' θ₀ l e y.2 := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hθI : θ₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  have hOK := HI_OK (r := r) hU f q q' hθI
  have hcf : OB (Bc r q q') fun x : Branch (E2 k → ℝ) r × Fin m => cfI V q q' θ₀ l e x.2 :=
    ⟨(measurable_of_finite (fun s : Fin m => cfI V q q' θ₀ l e s)).comp measurable_snd,
      fun x => abs_cfI_le hU q q' hθI (by omega) e x.2⟩
  have hdc : OB (Ld θ₀ * Bc r q q') fun x : Branch (E2 k → ℝ) r × Fin m => dcfI V q q' θ₀ l e x.2 :=
    ⟨(measurable_of_finite (fun s : Fin m => dcfI V q q' θ₀ l e s)).comp measurable_snd,
      fun x => abs_dcfI_le hU hθ (by omega) e x.2⟩
  have hH' : DirD l (Pi.single e (1 : ℝ)) (fun x => HI (r := r) V f q q' θ₀ x.1 x.2)
      (fun x => cfI V q q' θ₀ l e x.2) := fun ω x => by
    have e1 : (fun s => HI (r := r) V f q q' θ₀ (sh l (Pi.single e (1 : ℝ)) s ω) x) =
        fun s => HI V f q q' θ₀ ω x + s * cfI V q q' θ₀ l e x := funext fun s => HI_sh f q q' θ₀ l e s ω x
    show HasDerivAt (fun s => HI (r := r) V f q q' θ₀ (sh l (Pi.single e (1 : ℝ)) s ω) x) (cfI V q q' θ₀ l e x) 0
    rw [e1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (cfI V q q' θ₀ l e x)).const_add (HI V f q q' θ₀ ω x)
  have hud : DirD l (Pi.single e (1 : ℝ)) (fun x : Branch (E2 k → ℝ) r × Fin m => dcfI V q q' θ₀ l e x.2)
      fun _ => 0 := fun ω x => by
    show HasDerivAt (fun _ => dcfI V q q' θ₀ l e x) 0 0
    exact hasDerivAt_const _ _
  exact ibp_tlt (P := P2 k) (π₀ := muM μ) (H := HI (r := r) V f q q' θ₀) (g := fun z : E2 k → ℝ => z e)
    (u := fun x : Branch (E2 k → ℝ) r × Fin m => dcfI V q q' θ₀ l e x.2) (u' := fun _ => 0)
    (H' := fun x => cfI V q q' θ₀ l e x.2) hOK expMom_gauss hπ l (Pi.single e (1 : ℝ)) hH' hdc (OB.const 0) hcf hud
    (ibpDir_gauss e)

set_option maxHeartbeats 1600000 in
include hV hU hq hq' hθ in
/-- **The derivative, after integration by parts**: `−δ Σ_i E⟨xᵀ(q'_i − q_i)y⟩_i`. -/
theorem tlt_HDI :
    tlt (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ₀)) (av (muM μ) (HI V f q q' θ₀) (HDI V q q' θ₀)) =
      -(dl r * ∑ i ∈ range (r + 1), lev (P2 k) (muM μ) (HI (r := r) V f q q' θ₀) i
        fun x y => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2)) := by
  set H := HI (r := r) V f q q' θ₀ with hHdef
  have hπ := muM_ne_zero hV.ne hV.pos
  have hθI : θ₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  have hOK := HI_OK (r := r) hU f q q' hθI
  have hP : ExpMom (P2 k) := expMom_gauss
  have hL := hOK.lfE_lip (π₀ := muM μ) hπ
  set cf : Fin (r + 1) → E2 k → Branch (E2 k → ℝ) r × Fin m → ℝ := fun l e x => cfI V q q' θ₀ l e x.2 with hcfd
  set dc : Fin (r + 1) → E2 k → Branch (E2 k → ℝ) r × Fin m → ℝ := fun l e x => dcfI V q q' θ₀ l e x.2 with hdcd
  set cd : Branch (E2 k → ℝ) r × Fin m → ℝ := fun x => V x.2 ⬝ᵥ ((q' r - q r) *ᵥ V x.2) with hcdd
  have hcf : ∀ l e, OB (Bc r q q') (cf l e) := fun l e =>
    ⟨(measurable_of_finite (fun s : Fin m => cfI V q q' θ₀ l e s)).comp measurable_snd,
      fun x => abs_cfI_le hU q q' hθI (by omega) e x.2⟩
  have hdc : ∀ l e, OB (Ld θ₀ * Bc r q q') (dc l e) := fun l e =>
    ⟨(measurable_of_finite (fun s : Fin m => dcfI V q q' θ₀ l e s)).comp measurable_snd,
      fun x => abs_dcfI_le hU hθ (by omega) e x.2⟩
  have hcd : OB (∑ a, ∑ b, |(q' r - q r) a b|) cd :=
    ⟨(measurable_of_finite (fun s : Fin m => V s ⬝ᵥ ((q' r - q r) *ᵥ V s))).comp measurable_snd,
      fun x => abs_quad_le hU _ x.2 x.2⟩
  have hi : ∀ (ω : Branch (E2 k → ℝ) r) (g : Fin m → ℝ), Integrable g ((muM μ).tilted (H ω)) :=
    fun ω g => Integrable.of_finite
  -- the average of the derivative is linear
  have hA1 : av (muM μ) H (HDI V q q' θ₀) =
      fun ω => (∑ l, ∑ e, ω l e * av (muM μ) H (dc l e) ω) - av (muM μ) H cd ω := by
    funext ω
    simp only [av, HDI]
    rw [integral_sub ((integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hi ω _)) (hi ω _),
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hi ω _]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun e _ => hi ω _]
    exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _
  -- growth bounds
  have hEG : ∀ l e, EG (Ld θ₀ * Bc r q q') (1 + 0) fun ω : Branch (E2 k → ℝ) r =>
      ω l e * av (muM μ) H (dc l e) ω := fun l e => by
    have h1 := (hdc l e).av hOK hπ
    have h2 : EG (Ld θ₀ * Bc r q q') 0 (av (muM μ) H (dc l e)) :=
      ⟨h1.1, h1.nonneg 0, le_rfl, fun ω => by simpa using h1.2 ω⟩
    exact h2.mul_coord (continuous_apply e) (fun z => norm_le_pi_norm z e) l
  have hEGc : EG (∑ a, ∑ b, |(q' r - q r) a b|) 0 (av (muM μ) H cd) := by
    have h1 := hcd.av hOK hπ
    exact ⟨h1.1, h1.nonneg 0, le_rfl, fun ω => by simpa using h1.2 ω⟩
  have hint := fun {C c : ℝ} {φ : Branch (E2 k → ℝ) r → ℝ} (h : EG C c φ) => tlt_integrable_EG hOK.hK hP hL h
  have hA2 : tlt (P2 k) (lfE (muM μ) H) (fun ω => (∑ l, ∑ e, ω l e * av (muM μ) H (dc l e) ω) -
        av (muM μ) H cd ω) =
      (∑ l, ∑ e, tlt (P2 k) (lfE (muM μ) H) fun ω => ω l e * av (muM μ) H (dc l e) ω) -
        tlt (P2 k) (lfE (muM μ) H) (av (muM μ) H cd) := by
    simp only [tlt_exp, mul_sub, Finset.mul_sum]
    rw [integral_sub (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hint (hEG l e)) (hint hEGc),
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hint (hEG l e)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    exact integral_finsetSum _ fun e _ => hint (hEG l e)
  have hA3 : ∀ l e, (tlt (P2 k) (lfE (muM μ) H) fun ω => ω l e * av (muM μ) H (dc l e) ω) =
      tlt (P2 k) (lfE (muM μ) H) (av (muM μ) H fun x => 0 + dc l e x * cf l e x) -
        dl r * ∑ i ∈ Icc (l : ℕ) r, lev (P2 k) (muM μ) H i fun x y => dc l e x * cf l e y := fun l e =>
    ibp_coord hV hU f hθ l e
  -- the one-replica terms cancel
  have hA4 : (∑ l, ∑ e, tlt (P2 k) (lfE (muM μ) H) (av (muM μ) H fun x => 0 + dc l e x * cf l e x)) =
      tlt (P2 k) (lfE (muM μ) H) (av (muM μ) H cd) := by
    have hob : ∀ l e, OB (Ld θ₀ * Bc r q q' * Bc r q q') (av (muM μ) H fun x => 0 + dc l e x * cf l e x) :=
      fun l e => by
        have := ((hdc l e).mul (hcf l e)).av hOK hπ
        simpa only [zero_add] using this
    have e1 : ∀ l : Fin (r + 1), (∑ e, tlt (P2 k) (lfE (muM μ) H) (av (muM μ) H fun x => 0 + dc l e x * cf l e x)) =
        tlt (P2 k) (lfE (muM μ) H) fun ω => ∑ e, av (muM μ) H (fun x => 0 + dc l e x * cf l e x) ω := fun l =>
      (hOK.tlt_sum hP hπ univ fun e _ => hob l e).symm
    simp only [e1]
    rw [← hOK.tlt_sum hP hπ univ fun l _ => OB.sum univ fun e _ => hob l e]
    congr 1
    funext ω
    simp only [av]
    rw [Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun e _ => hi ω _).symm,
      ← integral_finsetSum _ fun l _ => hi ω _]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have := sum_le_dcf_cf (V := V) hθ hq hq' (le_refl r) s s
    rw [Finset.sum_congr rfl fun l _ => if_pos (Fin.is_le l)] at this -- all levels are ≤ r
    simp only [hdcd, hcfd, hcdd, zero_add]
    exact this
  -- the two-replica terms
  have hA5 : (∑ l : Fin (r + 1), ∑ e, ∑ i ∈ Icc (l : ℕ) r, lev (P2 k) (muM μ) H i fun x y => dc l e x * cf l e y) =
      ∑ i ∈ range (r + 1), lev (P2 k) (muM μ) H i fun x y => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2) := by
    have e1 : ∀ l : Fin (r + 1), ∀ e, (∑ i ∈ Icc (l : ℕ) r, lev (P2 k) (muM μ) H i fun x y => dc l e x * cf l e y) =
        ∑ i ∈ range (r + 1), if (l : ℕ) ≤ i then lev (P2 k) (muM μ) H i (fun x y => dc l e x * cf l e y) else 0 :=
      fun l e => by
        rw [← Finset.sum_filter]
        congr 1
        ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    simp only [e1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (univ : Finset (E2 k)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi' => ?_
    have hir : i ≤ r := by have := Finset.mem_range.1 hi'; omega
    have hPB : ∀ l : Fin (r + 1), PB (Fintype.card (E2 k) * (Ld θ₀ * Bc r q q' * Bc r q q'))
        fun x y => if (l : ℕ) ≤ i then ∑ e, dc l e x * cf l e y else 0 := fun l => by
      refine ⟨?_, fun x y => ?_⟩
      · by_cases hc : (l : ℕ) ≤ i
        · simp only [hc, ite_true]
          exact Finset.measurable_fun_sum _ fun e _ =>
            (((hdc l e).1.comp measurable_fst).mul ((hcf l e).1.comp measurable_snd))
        · simp only [hc, ite_false]; exact measurable_const
      · have hb : |∑ e, dc l e x * cf l e y| ≤ Fintype.card (E2 k) * (Ld θ₀ * Bc r q q' * Bc r q q') := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ e, |dc l e x * cf l e y| ≤ ∑ _e : E2 k, Ld θ₀ * Bc r q q' * Bc r q q' :=
                Finset.sum_le_sum fun e _ => by
                  rw [abs_mul]; exact mul_le_mul ((hdc l e).2 x) ((hcf l e).2 y) (abs_nonneg _) ((hdc l e).nonneg x)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        split_ifs
        · exact hb
        · simpa using (abs_nonneg _).trans hb
    have e2 : (fun x y : Branch (E2 k → ℝ) r × Fin m => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2)) =
        fun x y => ∑ l : Fin (r + 1), if (l : ℕ) ≤ i then ∑ e, dc l e x * cf l e y else 0 := by
      funext x y
      exact (sum_le_dcf_cf (V := V) hθ hq hq' hir x.2 y.2).symm
    rw [e2, hOK.lev_sum hP hπ hir univ fun l _ => hPB l]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : (l : ℕ) ≤ i
    · simp only [hl, ite_true]
      rw [hOK.lev_sum hP hπ hir univ fun e _ => (hdc l e).pair (hcf l e)]
    · simp only [hl, ite_false, Finset.sum_const_zero]
      exact (hOK.lev_const hP hπ hir 0).symm
  rw [hA1, hA2]
  simp only [hA3, Finset.sum_sub_distrib]
  rw [hA4, ← hA5, Finset.mul_sum]
  simp only [Finset.mul_sum]
  ring

end Compute

/-! ### The Lipschitz bound at fixed depth -/

lemma nF_sub_comm (A B : KM k) : nF (A - B) = nF (B - A) := by
  unfold nF frob; congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.sub_apply]; ring

lemma abs_lev_quad_le {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q q' : ℕ → KM k} {θ : ℝ} {K C₀ : ℝ} (hOK : HOK (HI (r := r) V f q q' θ) K C₀) {i : ℕ} (hir : i ≤ r) :
    |lev (P2 k) (muM μ) (HI (r := r) V f q q' θ) i (fun x y => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2))| ≤
      nF (q i - q' i) := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hm : Measurable (Function.uncurry fun x y : Branch (E2 k → ℝ) r × Fin m =>
      V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2)) := by
    have hg : ∀ a : Fin k, OB 1 fun x : Branch (E2 k → ℝ) r × Fin m => V x.2 a := fun a =>
      ⟨(measurable_of_finite (fun s : Fin m => V s a)).comp measurable_snd, fun x => abs_coord_le_of_unit hU x.2 a⟩
    have hh : ∀ a : Fin k, OB (∑ b, |(q' i - q i) a b|) fun x : Branch (E2 k → ℝ) r × Fin m =>
        ((q' i - q i) *ᵥ V x.2) a := fun a =>
      ⟨(measurable_of_finite (fun s : Fin m => ((q' i - q i) *ᵥ V s) a)).comp measurable_snd,
        fun x => abs_mulVec_le hU _ x.2 a⟩
    exact (PB.sum univ fun a _ => (hg a).pair (hh a)).1
  have hPB : PB (nF (q' i - q i)) fun x y : Branch (E2 k → ℝ) r × Fin m => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2) :=
    ⟨hm, fun x y => abs_quad_le_nF hU _ x.2 y.2⟩
  have h1 := hOK.lev_mono expMom_gauss hπ hir hPB (PB.const _) fun x y => (le_abs_self _).trans (hPB.2 x y)
  have h2 := hOK.lev_mono expMom_gauss hπ hir (PB.const (-nF (q' i - q i))) hPB fun x y =>
    neg_le_of_abs_le (hPB.2 x y)
  rw [hOK.lev_const expMom_gauss hπ hir] at h1 h2
  rw [nF_sub_comm]
  exact abs_le.2 ⟨h2, h1⟩

/-- **`ψ_f` is `1`-Lipschitz at fixed depth**: `|ψ_f(q) − ψ_f(q')| ≤ δ Σ_{l ≤ r} ‖q_l − q'_l‖_F` for monotone tuples. -/
theorem psiStep_lip {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') :
    |psiStep V μ f r q - psiStep V μ f r q'| ≤ dl r * ∑ l ∈ range (r + 1), nF (q l - q' l) := by
  have hπ := muM_ne_zero hV.ne hV.pos
  obtain ⟨c, hc, hF⟩ := exists_hasDerivAt_eq_slope (fun θ => casc (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ)))
    (fun θ => tlt (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ)) (av (muM μ) (HI V f q q' θ) (HDI V q q' θ)))
    zero_lt_one (casc_HI_contOn hV hU f q q') fun θ hθ => hasDerivAt_casc_HI hV hU f q q' hθ
  rw [tlt_HDI hV hU f hq hq' hc, casc_HI_zero hV hU f q q', casc_HI_one hV hU f q q', sub_zero, div_one] at hF
  have hOK := HI_OK (r := r) hU f q q' (Set.Ioo_subset_Icc_self hc)
  have hb : ∀ i ∈ range (r + 1), |lev (P2 k) (muM μ) (HI (r := r) V f q q' c) i
      (fun x y => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2))| ≤ nF (q i - q' i) := fun i hi =>
    abs_lev_quad_le hV hU f hOK (by have := Finset.mem_range.1 hi; omega)
  have hdl : 0 ≤ dl r := by unfold dl; positivity
  have e : psiStep V μ f r q - psiStep V μ f r q' =
      casc (gK k) (lfE (muM μ) (Hq (r := r) V f q')) - casc (gK k) (lfE (muM μ) (Hq (r := r) V f q)) := by
    simp only [psiStep]; ring
  rw [e, ← hF, abs_neg, abs_mul, abs_of_nonneg hdl]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)) hdl

/-! ### Refinement: levels with zero increment -/

section Refine

variable {M' : Type*} [NormedAddCommGroup M'] [MeasurableSpace M'] [BorelSpace M'] [SecondCountableTopology M']

lemma zt_refine {N r M j : ℕ} (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M) : zt N (j * M) = zt r j := by
  have h2 : (N : ℝ) + 1 = ((r : ℝ) + 1) * M := by exact_mod_cast hN
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [zt, dl, h2]
  push_cast
  field_simp

lemma div_pred_of_dvd {j M : ℕ} (hM : 1 ≤ M) (hj : 1 ≤ j) : (j * M - 1) / M = j - 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine Nat.div_eq_of_lt_le ?_ ?_
  · have : (i + 1) * M = i * M + M := by ring
    simp only [Nat.add_sub_cancel]; omega
  · have : (i + 1) * M = i * M + M := by ring
    simp only [Nat.add_sub_cancel]; omega

lemma div_pred_of_not_dvd {t M : ℕ} (hM : 1 ≤ M) (ht : t % M ≠ 0) : (t - 1) / M = t / M := by
  have h1 := Nat.div_add_mod t M
  have h2 := Nat.mod_lt t (show 0 < M by omega)
  refine Nat.div_eq_of_lt_le ?_ ?_
  · have : t / M * M = M * (t / M) := Nat.mul_comm _ _
    omega
  · have : (t / M + 1) * M = M * (t / M) + M := by ring
    omega

/-- **Refinement.** If the leaf of the tree of depth `N`, `N + 1 = (r+1)M`, sees only the marks of depths `jM`, the
recursion is that of the tree of depth `r`. -/
lemma xrec_refine {P₀ : Measure M'} [IsProbabilityMeasure P₀] {N r M : ℕ} (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M)
    (ι : Fin (r + 1) → Fin (N + 1)) (hι : ∀ j, (ι j : ℕ) = j * M)
    {L : Branch M' N → ℝ} {L₀ : Branch M' r → ℝ} (hL : ∀ ω, L ω = L₀ fun j => ω (ι j)) :
    ∀ m ≤ N, ∀ ω, Xrec (fun _ => P₀) L m ω = Xrec (fun _ => P₀) L₀ (r - (N - m) / M) fun j => ω (ι j)
  | 0, _, ω => by
      have : (N - 0) / M = r := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · have : (r + 1) * M = r * M + M := by ring
          omega
        · omega
      rw [this, Nat.sub_self]; exact hL ω
  | m + 1, hm, ω => by
      have ih := xrec_refine (P₀ := P₀) hM hN ι hι hL m (by omega)
      obtain ⟨t, ht⟩ : ∃ t, t = N - m := ⟨_, rfl⟩
      have ht1 : 1 ≤ t := by omega
      have htN : t ≤ N := by omega
      have e1 : m + 1 = N - t + 1 := by omega
      rw [e1, xrec_depth L ht1 htN]
      have e2 : N - (N - t + 1) = t - 1 := by omega
      rw [e2]
      simp only [show N - t = m by omega, ih, ← ht]
      by_cases hdiv : t % M = 0
      · obtain ⟨j, hj⟩ : ∃ j, t = j * M := ⟨t / M, by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)]⟩
        have hj1 : 1 ≤ j := by
          rcases j with _ | j
          · simp at hj; omega
          · omega
        have hjr : j ≤ r := by
          by_contra h
          have : (r + 1) * M ≤ j * M := Nat.mul_le_mul_right _ (by omega)
          omega
        have hq1 : t / M = j := by rw [hj, Nat.mul_div_cancel _ (by omega)]
        have hq2 : (t - 1) / M = j - 1 := by rw [hj]; exact div_pred_of_dvd hM hj1
        rw [hq1, hq2]
        have e3 : r - (j - 1) = r - j + 1 := by omega
        rw [e3, xrec_depth L₀ hj1 hjr]
        have hz : zt N t = zt r j := by rw [hj]; exact zt_refine hM hN
        rw [hz]
        congr 2
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        congr 3
        funext i
        by_cases hi : (i : ℕ) = j
        · have hi' : i = ⟨j, Nat.lt_succ_of_le hjr⟩ := Fin.ext hi
          have hιi : ι i = ⟨t, Nat.lt_succ_of_le htN⟩ := Fin.ext (by rw [hι, hi]; exact hj.symm)
          rw [hιi, hi', Function.update_self, Function.update_self]
        · have hne : ι i ≠ ⟨t, Nat.lt_succ_of_le htN⟩ := by
            intro h
            have := congrArg Fin.val h
            simp only [hι] at this
            exact hi (Nat.eq_of_mul_eq_mul_right (by omega) (this.trans hj))
          have hne' : i ≠ ⟨j, Nat.lt_succ_of_le hjr⟩ := fun h => hi (by rw [h])
          rw [Function.update_of_ne hne, Function.update_of_ne hne']
      · rw [div_pred_of_not_dvd hM hdiv]
        have hconst : ∀ z, (fun j => Function.update ω ⟨t, Nat.lt_succ_of_le htN⟩ z (ι j)) =
            fun j => ω (ι j) := fun z => by
          funext j
          have hne : ι j ≠ ⟨t, Nat.lt_succ_of_le htN⟩ := by
            intro h
            have := congrArg Fin.val h
            simp only [hι] at this
            exact hdiv (by rw [← this]; simp)
          rw [Function.update_of_ne hne]
        simp only [hconst, integral_const, smul_eq_mul, one_mul, probReal_univ, Real.log_exp]
        have hz : zt N t ≠ 0 := (zt_pos (by omega)).ne'
        field_simp

lemma casc_refine {P₀ : Measure M'} [IsProbabilityMeasure P₀] (hP : ExpMom fun _ : ℕ => P₀) {N r M : ℕ} (hM : 1 ≤ M)
    (hN : N + 1 = (r + 1) * M) (ι : Fin (r + 1) → Fin (N + 1)) (hι : ∀ j, (ι j : ℕ) = j * M)
    {L : Branch M' N → ℝ} {L₀ : Branch M' r → ℝ} (hL : ∀ ω, L ω = L₀ fun j => ω (ι j)) {K : ℝ} (hK : 0 ≤ K)
    (hL₀ : LipB K L₀) : casc (fun _ => P₀) L = casc (fun _ => P₀) L₀ := by
  have hg : Continuous fun z : M' => Xrec (fun _ => P₀) L₀ r fun _ => z :=
    (hL₀.xrec hK hP r le_rfl).continuous.comp (continuous_pi fun _ => continuous_id)
  have hroot : ∀ ω' : Branch M' r, Xrec (fun _ => P₀) L₀ r ω' = Xrec (fun _ => P₀) L₀ r fun _ => ω' 0 :=
    fun ω' => xrec_congr r le_rfl fun i hi => by
      have : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [this]
  have hι0 : ι 0 = 0 := Fin.ext (by rw [hι]; simp)
  have e1 : ∀ ω : Branch M' N, Xrec (fun _ => P₀) L N ω = Xrec (fun _ => P₀) L₀ r fun _ => ω 0 := fun ω => by
    rw [xrec_refine (P₀ := P₀) hM hN ι hι hL N le_rfl ω, Nat.sub_self, Nat.zero_div, Nat.sub_zero, hroot, hι0]
  have h1 : casc (fun _ => P₀) L = ∫ z, (Xrec (fun _ => P₀) L₀ r fun _ => z) ∂P₀ := by
    unfold casc brLaw
    simp only [e1]
    exact integral_comp_eval (μ := fun _ : Fin (N + 1) => P₀) (i := 0) hg.aestronglyMeasurable
  have h2 : casc (fun _ => P₀) L₀ = ∫ z, (Xrec (fun _ => P₀) L₀ r fun _ => z) ∂P₀ := by
    unfold casc brLaw
    calc ∫ ω, Xrec (fun _ => P₀) L₀ r ω ∂Measure.pi (fun _ : Fin (r + 1) => P₀)
        = ∫ ω : Branch M' r, (fun z : M' => Xrec (fun _ => P₀) L₀ r fun _ => z) (ω 0)
            ∂Measure.pi (fun _ : Fin (r + 1) => P₀) := integral_congr_ae (Eventually.of_forall hroot)
      _ = _ := integral_comp_eval (μ := fun _ : Fin (r + 1) => P₀) (i := 0)
            (f := fun z : M' => Xrec (fun _ => P₀) L₀ r fun _ => z) hg.aestronglyMeasurable
  rw [h1, h2]

end Refine

/-! ### Refinement of the one-body functional -/

/-- The refined tuple `l ↦ q_{⌊l/M⌋}`. -/
def rfq (M : ℕ) (q : ℕ → KM k) : ℕ → KM k := fun l => q (l / M)

lemma wq_refine {N r M : ℕ} (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M) (ι : Fin (r + 1) → Fin (N + 1))
    (hι : ∀ j, (ι j : ℕ) = j * M) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) N) :
    wq (rfq M q) ω = wq q fun j => ω (ι j) := by
  have hinj : Function.Injective ι := fun a b h => by
    have h' : (a : ℕ) * M = b * M := by rw [← hι, ← hι, h]
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) h')
  unfold wq
  have e1 : ∀ j : Fin (r + 1), msq (q j - prevM q j) *ᵥ ω (ι j) =
      msq (rfq M q (ι j) - prevM (rfq M q) (ι j)) *ᵥ ω (ι j) := fun j => by
    simp only [rfq, prevM, hι, Nat.mul_div_cancel _ (show 0 < M by omega)]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · simp [h]
    · have : (j : ℕ) * M ≠ 0 := by positivity
      simp only [h.ne', this, ite_false, div_pred_of_dvd hM h]
  rw [Finset.sum_congr rfl fun j _ => e1 j,
    ← Finset.sum_image (f := fun l : Fin (N + 1) => msq (rfq M q l - prevM (rfq M q) l) *ᵥ ω l)
      fun a _ b _ h => hinj h]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
  have hnd : (l : ℕ) % M ≠ 0 := by
    intro h0
    apply hl
    refine Finset.mem_image.2 ⟨⟨l / M, ?_⟩, mem_univ _, Fin.ext ?_⟩
    · have := l.2
      have : (l : ℕ) / M < r + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      exact this
    · rw [hι]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)
  have hl1 : (l : ℕ) ≠ 0 := fun h => hnd (by rw [h]; simp)
  simp only [rfq, prevM, hl1, ite_false, div_pred_of_not_dvd hM hnd, sub_self]
  rw [show msq (0 : KM k) = 0 from CFC.sqrt_zero, Matrix.zero_mulVec]

/-- **Refinement of `ψ_f`**: `ψ_f` of the tuple `l ↦ q_{⌊l/M⌋}` at depth `N`, `N + 1 = (r+1)M`, is `ψ_f(q)` at
depth `r`. -/
theorem psiStep_refine {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    (q : ℕ → KM k) {N r M : ℕ} (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M) :
    psiStep V μ f N (rfq M q) = psiStep V μ f r q := by
  let ι : Fin (r + 1) → Fin (N + 1) := fun j => ⟨j * M, by have := j.2; nlinarith⟩
  have hι : ∀ j, (ι j : ℕ) = j * M := fun j => rfl
  have hNM : N / M = r := by
    have : (r + 1) * M = r * M + M := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hL : ∀ ω, lfE (muM μ) (Hq (r := N) V f (rfq M q)) ω = lfE (muM μ) (Hq (r := r) V f q) fun j => ω (ι j) :=
    fun ω => by
      simp only [lfE, Hq, wq_refine hM hN ι hι q ω]
      simp only [rfq, hNM]
  unfold psiStep
  rw [casc_refine (P₀ := gaussV (E := Fin k) 1) expMom_gauss hM hN ι hι hL
    (mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q q)) (lfE_Hq_lip hV hU f q)]

end GaussianComparison.Cascade
