/-
Paper III, `sec:hier`: the proof of the hierarchical identity `thm:hierid` and of `cor:hierub`.

The identity is proved along the reparametrisation `t = sin²θ`, `θ ∈ [0, π/2]`, under which the coefficients
`√t`, `√(1−t)` of the interpolating field become `sin θ`, `cos θ`, smooth in `θ`.
-/
import GaussianComparison.Limit.HierAlg

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

variable {n p r : ℕ} {IL : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL] {M : ℕ} [NeZero M]

/-! ### The interpolating field along `θ` -/

/-- The coefficients of the field that carry `sin θ` (the `z_α` part). -/
def gam0 (A B : ℕ → ℝ) : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ := fun l e _ =>
  match e with
  | Sum.inr (Sum.inr _) => √((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l))
  | _ => 0

/-- The coefficients of the field that carry `cos θ` (the `g_α`, `h_α` parts). -/
def gam1 (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (A B : ℕ → ℝ) : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ :=
  fun l e x =>
    match e with
    | Sum.inl q => √((n : ℝ) / p) * √(A l - prevV A l) * Rf x.2 q.1 q.2
    | Sum.inr (Sum.inl q) => √(B l - prevV B l) * Lf x.1 q.1 q.2
    | Sum.inr (Sum.inr _) => 0

/-- The coefficients at `θ`. -/
def phiT (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (A B : ℕ → ℝ) (θ : ℝ) :
    Fin (r + 1) → DNoise n p → IL × Fin M → ℝ :=
  fun l e x => sin θ * gam0 A B l e x + cos θ * gam1 Lf Rf A B l e x

/-- The `X` part of the field, `u_X(L,R) = L·XR`. -/
def uX (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (X : Matrix (Fin n) (Fin p) ℝ) : IL × Fin M → ℝ :=
  fun x => frob (Lf x.1) (X * Rf x.2)

/-- The base field at `θ`: `sin θ u_X + f`. -/
def baseT (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (θ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : IL × Fin M → ℝ :=
  fun x => sin θ * uX Lf Rf X x + f (Lf x.1) x.2

lemma prevV_smul (c : ℝ) (a : ℕ → ℝ) (l : ℕ) : prevV (fun l => c * a l) l = c * prevV a l := by
  unfold prevV; split_ifs <;> simp

lemma sqrt_sq_mul {s x : ℝ} (hs : 0 ≤ s) : √(s ^ 2 * x) = s * √x := by
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma sum_DNoise (g : DNoise n p → ℝ) :
    ∑ e, g e = ∑ q : Fin p × Fin 1, g (Sum.inl q) + ∑ q : Fin n × Fin 1, g (Sum.inr (Sum.inl q)) +
      g (Sum.inr (Sum.inr ())) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  rw [← add_assoc]

/-- The field of `thm:hierid` at `t = sin²θ` is `baseT + Lin phiT`. -/
lemma Ufield_eq (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (A B : ℕ → ℝ) {θ : ℝ}
    (hs : 0 ≤ sin θ) (hc : 0 ≤ cos θ) (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) :
    Ufield Lf Rf f (sin θ ^ 2) (linProf A B (sin θ ^ 2)).1 (linProf A B (sin θ ^ 2)).2.1
      (linProf A B (sin θ ^ 2)).2.2 X ξ = baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ := by
  funext x
  have h1 : 1 - sin θ ^ 2 = cos θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
  simp only [Ufield, linProf, baseT, uX, Pi.add_apply, Lin, phiT, h1]
  rw [Real.sqrt_sq hs]
  -- expand the three path fields
  have hz : zPath (fun l => sin θ ^ 2 * A l * B l) ξ =
      ∑ l : Fin (r + 1), sin θ * √((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l)) *
        ξ l (Sum.inr (Sum.inr ())) := by
    unfold zPath
    refine sum_congr rfl fun l _ => ?_
    have : (n : ℝ) * (sin θ ^ 2 * A l * B l - prevV (fun l => sin θ ^ 2 * A l * B l) l) =
        sin θ ^ 2 * ((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l)) := by
      rw [show (fun l => sin θ ^ 2 * A l * B l) = fun l => sin θ ^ 2 * (A l * B l) from
        funext fun l => by ring, prevV_smul]; ring
    rw [this, sqrt_sq_mul hs]
  have hg : frob (gPath (fun l => cos θ ^ 2 * A l) ξ) (Rf x.2) =
      ∑ l : Fin (r + 1), ∑ q : Fin p × Fin 1, cos θ * √(A l - prevV A l) * Rf x.2 q.1 q.2 * ξ l (Sum.inl q) := by
    unfold frob gPath
    simp only [Matrix.sum_apply, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    simp_rw [Fintype.sum_prod_type (f := fun q : Fin p × Fin 1 => _), sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
    rw [show cos θ ^ 2 * A l - prevV (fun l => cos θ ^ 2 * A l) l = cos θ ^ 2 * (A l - prevV A l) by
      rw [prevV_smul]; ring, sqrt_sq_mul hc]
    ring
  have hh : frob (hPath (fun l => cos θ ^ 2 * B l) ξ) (Lf x.1) =
      ∑ l : Fin (r + 1), ∑ q : Fin n × Fin 1, cos θ * √(B l - prevV B l) * Lf x.1 q.1 q.2 *
        ξ l (Sum.inr (Sum.inl q)) := by
    unfold frob hPath
    simp only [Matrix.sum_apply, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    simp_rw [Fintype.sum_prod_type (f := fun q : Fin n × Fin 1 => _), sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
    rw [show cos θ ^ 2 * B l - prevV (fun l => cos θ ^ 2 * B l) l = cos θ ^ 2 * (B l - prevV B l) by
      rw [prevV_smul]; ring, sqrt_sq_mul hc]
    ring
  rw [show (fun l => sin θ ^ 2 * A l * B l) = (fun l => sin θ ^ 2 * A l * B l) from rfl, hz,
    show (fun l => cos θ ^ 2 * A l) = (fun l => cos θ ^ 2 * A l) from rfl, hg, hh]
  simp_rw [sum_DNoise]
  simp only [gam0, gam1, mul_zero, add_zero, sum_add_distrib, mul_sum]
  ring_nf

/-- The `θ`-derivative of the coefficients. -/
def phiTd (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (A B : ℕ → ℝ) (θ : ℝ) :
    Fin (r + 1) → DNoise n p → IL × Fin M → ℝ :=
  fun l e x => cos θ * gam0 A B l e x - sin θ * gam1 Lf Rf A B l e x

/-- A Lipschitz constant uniform in `θ`. -/
def Kg (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (A B : ℕ → ℝ) : ℝ :=
  Kof (gam0 (r := r) (n := n) (p := p) (IL := IL) (M := M) A B) + Kof (gam1 (r := r) Lf Rf A B)

lemma Kg_nonneg (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (A B : ℕ → ℝ) : 0 ≤ Kg (r := r) Lf Rf A B :=
  add_nonneg (Kof_nonneg _) (Kof_nonneg _)

lemma Kof_comb_le (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (A B : ℕ → ℝ) (c s : ℝ) (hc : |c| ≤ 1)
    (hs : |s| ≤ 1) :
    Kof (fun l e x => c * gam0 (r := r) (n := n) (p := p) A B l e x + s * gam1 Lf Rf A B l e x) ≤
      Kg (r := r) Lf Rf A B := by
  unfold Kg Kof
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs

section Theta

variable (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (A B : ℕ → ℝ) (β m : ℝ)

/-- The leaf at `θ`. -/
def leafT (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) : ℝ :=
  Fnest β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ)

/-- The `θ`-derivative of the leaf. -/
def DT (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) : ℝ :=
  ∑ y, wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ) y *
    (cos θ * uX Lf Rf X y + Lin (phiTd Lf Rf A B θ) ξ y)

variable {Lf Rf f A B β m}

lemma leafT_lip (hβ : β ≠ 0) (hm : m ≠ 0) (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    LipP (Kg (r := r) Lf Rf A B) (leafT (r := r) Lf Rf f A B β m θ X) :=
  (Fnest_Lin_lip hβ hm _ _).mono (Kof_comb_le Lf Rf A B _ _ (abs_sin_le_one θ) (abs_cos_le_one θ))

lemma hasDerivAt_leafT (hβ : β ≠ 0) (hm : m ≠ 0) (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) (θ : ℝ) :
    HasDerivAt (fun θ => leafT Lf Rf f A B β m θ X ξ) (DT Lf Rf f A B β m θ X ξ) θ := by
  refine hasDerivAt_Fnest_curve hβ hm (hasDerivAt_pi.2 fun x => ?_)
  simp only [baseT, Pi.add_apply, Lin, phiT, phiTd]
  have h1 : HasDerivAt (fun θ => sin θ * uX Lf Rf X x + f (Lf x.1) x.2) (cos θ * uX Lf Rf X x) θ := by
    simpa using ((hasDerivAt_sin θ).mul_const (uX Lf Rf X x)).add_const (f (Lf x.1) x.2)
  have h2 : HasDerivAt (fun θ => ∑ l, ∑ e, (sin θ * gam0 A B l e x + cos θ * gam1 Lf Rf A B l e x) * ξ l e)
      (∑ l, ∑ e, (cos θ * gam0 A B l e x - sin θ * gam1 Lf Rf A B l e x) * ξ l e) θ := by
    refine HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun e _ => ?_
    have := (((hasDerivAt_sin θ).mul_const (gam0 A B l e x)).add
      ((hasDerivAt_cos θ).mul_const (gam1 Lf Rf A B l e x))).mul_const (ξ l e)
    refine this.congr_deriv ?_
    ring
  exact h1.add h2

lemma measurable_DT (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : Measurable (DT (r := r) Lf Rf f A B β m θ X) := by
  unfold DT
  refine Finset.measurable_sum _ fun y _ => (measurable_wt_Lin _ _ y).mul ?_
  exact measurable_const.add ((continuous_apply y).comp (continuous_Lin _)).measurable

lemma abs_DT_le (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) :
    |DT Lf Rf f A B β m θ X ξ| ≤ ∑ y, |uX Lf Rf X y| + Kg (r := r) Lf Rf A B * pn ξ := by
  unfold DT
  refine (abs_sum_wt_mul_le _ _).trans ?_
  have hK : Kof (phiTd (r := r) Lf Rf A B θ) ≤ Kg (r := r) Lf Rf A B := by
    have := Kof_comb_le (r := r) Lf Rf A B (cos θ) (-sin θ) (abs_cos_le_one θ) (by rw [abs_neg]; exact abs_sin_le_one θ)
    refine le_of_eq_of_le ?_ this
    unfold Kof phiTd; simp only [neg_mul, sub_eq_add_neg]
  calc ∑ y, |cos θ * uX Lf Rf X y + Lin (phiTd Lf Rf A B θ) ξ y|
      ≤ ∑ y, (|uX Lf Rf X y| + |Lin (phiTd Lf Rf A B θ) ξ y|) := sum_le_sum fun y _ => by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    _ = ∑ y, |uX Lf Rf X y| + ∑ y, |Lin (phiTd Lf Rf A B θ) ξ y| := sum_add_distrib
    _ ≤ _ := add_le_add le_rfl ((sum_abs_Lin_le _ ξ).trans (mul_le_mul_of_nonneg_right hK (pn_nonneg ξ)))

/-! ### `u_X` -/

instance isProbabilityMeasure_Xlaw : IsProbabilityMeasure (Xlaw n p) := by
  rw [Xlaw]
  have hXof : Measurable (Xof : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => measurable_pi_apply (i, a)
  exact (Measure.isProbabilityMeasure_map_iff (μ := gaussV (E := Fin n × Fin p) 1)
    (hXof.const_smul ((√(p : ℝ))⁻¹)).aemeasurable).2 inferInstance

omit [Nonempty IL] [NeZero M] in
lemma uX_eq (X : Matrix (Fin n) (Fin p) ℝ) (x : IL × Fin M) :
    uX Lf Rf X x = ∑ i, ∑ j, (Lf x.1 i 0 * Rf x.2 j 0) * X i j := by
  unfold uX frob
  simp only [Fin.sum_univ_one, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [Nonempty IL] [NeZero M] in
lemma continuous_uX (x : IL × Fin M) : Continuous fun X : Matrix (Fin n) (Fin p) ℝ => uX Lf Rf X x := by
  simp_rw [uX_eq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

omit [Nonempty IL] [NeZero M] in
lemma uX_sub (X X' : Matrix (Fin n) (Fin p) ℝ) (x : IL × Fin M) :
    uX Lf Rf X x - uX Lf Rf X' x = uX Lf Rf (X - X') x := by
  simp only [uX_eq, ← sum_sub_distrib, ← mul_sub, Matrix.sub_apply]

omit [Nonempty IL] [NeZero M] in
lemma uX_zero (x : IL × Fin M) : uX Lf Rf (0 : Matrix (Fin n) (Fin p) ℝ) x = 0 := by
  simp [uX_eq]

lemma integrable_Xlaw_of_le {g : Matrix (Fin n) (Fin p) ℝ → ℝ} (hg : Continuous g) {C D : ℝ}
    (hb : ∀ X, |g X| ≤ C * ∑ i, ∑ j, |X i j| + D) : Integrable g (Xlaw n p) := by
  set c : ℝ := (√(p : ℝ))⁻¹
  have hXof : Measurable (Xof : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => measurable_pi_apply (i, a)
  have hT : Measurable fun x : Fin n × Fin p → ℝ => c • (Xof x : Matrix (Fin n) (Fin p) ℝ) := hXof.const_smul c
  rw [Xlaw, integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable]
  refine (((integrable_exp_sum_abs (ι := Fin n × Fin p) 1).const_mul (|C| * |c|)).add
    (integrable_const |D|)).mono' (hg.measurable.comp hT).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, Pi.add_apply, one_mul]
  refine (hb _).trans ?_
  have h1 : ∑ i, ∑ j, |(c • (Xof x : Matrix (Fin n) (Fin p) ℝ)) i j| = |c| * ∑ q, |x q| := by
    rw [Fintype.sum_prod_type (f := fun q => |x q|), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; rfl
  rw [h1]
  have h2 : ∑ q, |x q| ≤ exp (∑ q, |x q|) := by linarith [add_one_le_exp (∑ q, |x q|)]
  have h3 : 0 ≤ ∑ q, |x q| := sum_nonneg fun _ _ => abs_nonneg _
  calc C * (|c| * ∑ q, |x q|) + D ≤ |C| * (|c| * ∑ q, |x q|) + |D| :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (le_abs_self D)
    _ ≤ |C| * |c| * exp (∑ q, |x q|) + |D| := by
        rw [mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (abs_nonneg _)) le_rfl

omit [Nonempty IL] [NeZero M] in
lemma abs_uX_le (X : Matrix (Fin n) (Fin p) ℝ) (x : IL × Fin M) :
    |uX Lf Rf X x| ≤ (∑ i, ∑ j, |Lf x.1 i 0 * Rf x.2 j 0|) * ∑ i, ∑ j, |X i j| := by
  rw [uX_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |X i j| ≤ ∑ j, |X i j| := single_le_sum (f := fun j => |X i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    _ ≤ ∑ i, ∑ j, |X i j| := single_le_sum (f := fun i => ∑ j, |X i j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)

/-- The constant `Σ_x Σ_{ij} |L_i R_j|`. -/
def cU (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) : ℝ := ∑ x : IL × Fin M, ∑ i, ∑ j, |Lf x.1 i 0 * Rf x.2 j 0|

omit [Nonempty IL] [NeZero M] in
lemma sum_abs_uX_le (X : Matrix (Fin n) (Fin p) ℝ) :
    ∑ x, |uX Lf Rf X x| ≤ cU Lf Rf * ∑ i, ∑ j, |X i j| := by
  unfold cU; rw [sum_mul]; exact sum_le_sum fun x _ => abs_uX_le X x

omit [Nonempty IL] [NeZero M] in
lemma continuous_sum_abs_uX : Continuous fun X : Matrix (Fin n) (Fin p) ℝ => ∑ x, |uX Lf Rf X x| :=
  continuous_finsetSum _ fun x _ => (continuous_uX x).abs

lemma integrable_sum_abs_uX : Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => ∑ x, |uX Lf Rf X x|) (Xlaw n p) :=
  integrable_Xlaw_of_le continuous_sum_abs_uX (D := 0) fun X => by
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _), add_zero]; exact sum_abs_uX_le X

/-- A function controlled by a continuous modulus vanishing on the diagonal is continuous. -/
lemma continuous_of_abs_sub_le {E : Type*} [TopologicalSpace E] {F : E → ℝ} {g : E → E → ℝ}
    (hg : ∀ X0, Continuous fun X => g X X0) (hg0 : ∀ X0, g X0 X0 = 0) (h : ∀ X X0, |F X - F X0| ≤ g X X0) :
    Continuous F := by
  refine continuous_iff_continuousAt.2 fun X0 => ?_
  have h1 : Tendsto (fun X => g X X0) (𝓝 X0) (𝓝 0) := by rw [← hg0 X0]; exact (hg X0).tendsto X0
  have h2 : Tendsto (fun X => F X - F X0) (𝓝 X0) (𝓝 0) :=
    squeeze_zero_norm (fun X => by rw [Real.norm_eq_abs]; exact h X X0) h1
  have := h2.add_const (F X0)
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-! ### Differentiation in `θ` -/

variable (Lf Rf f A B β m) (κ : ℕ → ℝ)

/-- `E_ξ T₀` at `θ` and `X`. -/
def FX (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, Trec κ (leafT (r := r) Lf Rf f A B β m θ X) r ξ ∂pathGauss n p r

/-- Its `θ`-derivative. -/
def DX (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, Wavg κ (leafT (r := r) Lf Rf f A B β m θ X) (DT Lf Rf f A B β m θ X) r ξ ∂pathGauss n p r

/-- `E T₀` at `θ`. -/
def GT (θ : ℝ) : ℝ := ∫ X, FX (r := r) Lf Rf f A B β m κ θ X ∂Xlaw n p

variable {Lf Rf f A B β m κ}

lemma hasDerivAt_FX (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (X : Matrix (Fin n) (Fin p) ℝ) (θ0 : ℝ) :
    HasDerivAt (fun θ => FX (r := r) Lf Rf f A B β m κ θ X) (DX (r := r) Lf Rf f A B β m κ θ0 X) θ0 :=
  hasDerivAt_integral_Trec (Kg_nonneg Lf Rf A B) hκ (Kg_nonneg Lf Rf A B)
    (fun θ => leafT_lip hβ hm θ X) (fun θ ξ => hasDerivAt_leafT hβ hm X ξ θ) (fun θ => measurable_DT θ X)
    (fun θ ξ => abs_DT_le θ X ξ) θ0

lemma abs_DX_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    |DX (r := r) Lf Rf f A B β m κ θ X| ≤ ∑ y, |uX Lf Rf X y| +
      Kg (r := r) Lf Rf A B * tiltS (n := n) (p := p) (r := r) κ (Kg (r := r) Lf Rf A B) r +
      Kg (r := r) Lf Rf A B * ∫ ξ, pn ξ ∂pathGauss n p r :=
  abs_integral_Wavg_le (Kg_nonneg Lf Rf A B) hκ (Kg_nonneg Lf Rf A B) (leafT_lip hβ hm θ X)
    (measurable_DT θ X) (fun ξ => abs_DT_le θ X ξ)

lemma abs_FX_sub_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (θ : ℝ) (X X' : Matrix (Fin n) (Fin p) ℝ) :
    |FX (r := r) Lf Rf f A B β m κ θ X - FX (r := r) Lf Rf f A B β m κ θ X'| ≤ ∑ y, |uX Lf Rf (X - X') y| := by
  have hK := Kg_nonneg (r := r) Lf Rf A B
  have hpt : ∀ ξ, |Trec κ (leafT (r := r) Lf Rf f A B β m θ X) r ξ - Trec κ (leafT Lf Rf f A B β m θ X') r ξ| ≤
      ∑ y, |uX Lf Rf (X - X') y| := fun ξ => by
    refine Trec_abs_sub_le hK hκ (leafT_lip hβ hm θ X) (leafT_lip hβ hm θ X') (fun ξ => ?_) le_rfl ξ
    refine (Fnest_lip hβ hm _ _).trans (sum_le_sum fun y _ => ?_)
    simp only [Pi.add_apply, baseT, add_sub_add_right_eq_sub, ← mul_sub, uX_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
  unfold FX
  rw [← integral_sub ((Trec_lip hK hκ (leafT_lip hβ hm θ X) r le_rfl).integrable hK)
    ((Trec_lip hK hκ (leafT_lip hβ hm θ X') r le_rfl).integrable hK)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := pathGauss n p r) (∑ y, |uX Lf Rf (X - X') y|))
    (Eventually.of_forall fun ξ => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact hpt ξ
  · simp

lemma continuous_FX (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ) :
    Continuous (FX (r := r) Lf Rf f A B β m κ θ) :=
  continuous_of_abs_sub_le (g := fun X X0 => ∑ y, |uX Lf Rf (X - X0) y|)
    (fun X0 => continuous_finsetSum _ fun y _ =>
      ((continuous_uX (Lf := Lf) (Rf := Rf) y).comp (continuous_id.sub continuous_const)).abs)
    (fun X0 => by simp only [sub_self, uX_zero (Lf := Lf) (Rf := Rf), abs_zero, sum_const_zero])
    (abs_FX_sub_le hβ hm hκ θ)

lemma integrable_FX (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ) :
    Integrable (FX (r := r) Lf Rf f A B β m κ θ) (Xlaw n p) := by
  refine ((integrable_const |FX (r := r) Lf Rf f A B β m κ θ 0|).add (integrable_sum_abs_uX (Lf := Lf) (Rf := Rf))).mono'
    (continuous_FX hβ hm hκ θ).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  have := abs_FX_sub_le (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hm hκ θ X 0
  rw [sub_zero] at this
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have := abs_sub_abs_le_abs_sub (FX (r := r) Lf Rf f A B β m κ θ X) (FX (r := r) Lf Rf f A B β m κ θ 0)
  linarith

theorem hasDerivAt_GT (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ0 : ℝ) :
    HasDerivAt (GT (r := r) Lf Rf f A B β m κ) (∫ X, DX (r := r) Lf Rf f A B β m κ θ0 X ∂Xlaw n p) θ0 := by
  set c0 := Kg (r := r) Lf Rf A B * tiltS (n := n) (p := p) (r := r) κ (Kg (r := r) Lf Rf A B) r +
      Kg (r := r) Lf Rf A B * ∫ ξ, pn ξ ∂pathGauss n p r
  have hbd : Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => ∑ y, |uX Lf Rf X y| + c0) (Xlaw n p) :=
    (integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).add (integrable_const _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Xlaw n p) (x₀ := θ0)
    (F := fun θ X => FX (r := r) Lf Rf f A B β m κ θ X) (F' := fun θ X => DX (r := r) Lf Rf f A B β m κ θ X)
    (bound := fun X => ∑ y, |uX Lf Rf X y| + c0) Filter.univ_mem
    (Eventually.of_forall fun θ => (continuous_FX hβ hm hκ θ).aestronglyMeasurable)
    (integrable_FX hβ hm hκ θ0)
    (measurable_of_hasDerivAt_param (F := fun θ X => FX (r := r) Lf Rf f A B β m κ θ X)
      (fun θ => continuous_FX hβ hm hκ θ) θ0 (fun X => hasDerivAt_FX hβ hm hκ X θ0)).aestronglyMeasurable
    (Eventually.of_forall fun X θ _ => by
      rw [Real.norm_eq_abs]; exact (abs_DX_le hβ hm hκ θ X).trans_eq (by simp only [c0]; ring)) hbd
    (Eventually.of_forall fun X θ _ => hasDerivAt_FX hβ hm hκ X θ)).2

/-! ### Integration by parts in `X` for the cascade weights -/

lemma continuous_Trec_leafT (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ) {k : ℕ}
    (hk : k ≤ r) (ξ : HPath n p r) :
    Continuous fun X => Trec κ (leafT (r := r) Lf Rf f A B β m θ X) k ξ := by
  have hK := Kg_nonneg (r := r) Lf Rf A B
  refine continuous_of_abs_sub_le (g := fun X X0 => ∑ y, |uX Lf Rf (X - X0) y|)
    (fun X0 => continuous_finsetSum _ fun y _ =>
      ((continuous_uX (Lf := Lf) (Rf := Rf) y).comp (continuous_id.sub continuous_const)).abs)
    (fun X0 => by simp only [sub_self, uX_zero (Lf := Lf) (Rf := Rf), abs_zero, sum_const_zero]) fun X X0 => ?_
  refine Trec_abs_sub_le hK hκ (leafT_lip hβ hm θ X) (leafT_lip hβ hm θ X0) (fun ξ => ?_) hk ξ
  refine (Fnest_lip hβ hm _ _).trans (sum_le_sum fun y _ => ?_)
  simp only [Pi.add_apply, baseT, add_sub_add_right_eq_sub, ← mul_sub, uX_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)

lemma continuous_PiF_X (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (ξ : HPath n p r) :
    Continuous fun X => PiF β m (baseT Lf Rf f θ X) (phiT (r := r) Lf Rf A B θ) κ ξ := by
  simp only [PiF, prod_Wl_eq]
  refine continuous_exp.comp (continuous_finsetSum _ fun k hk => ?_)
  have hk' : k ≤ r := by simp at hk; omega
  exact (continuous_const.mul (continuous_Trec_leafT hβ hm hκ θ (by omega) ξ)).add
    (continuous_const.mul (continuous_Trec_leafT hβ hm hκ θ (by omega) ξ))

/-- The direction of `∂/∂X_ij` in the base field. -/
def dX (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (θ : ℝ) (i : Fin n) (j : Fin p) : IL × Fin M → ℝ :=
  fun y => sin θ * (Lf y.1 i 0 * Rf y.2 j 0)

omit [Nonempty IL] [NeZero M] in
lemma baseT_shift (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) (s : ℝ) :
    baseT Lf Rf f θ (X + s • Matrix.single i j (1 : ℝ)) = baseT Lf Rf f θ X + s • dX Lf Rf θ i j := by
  funext y
  simp only [baseT, dX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uX_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, mul_add, sum_add_distrib]
  have : ∑ a, ∑ b, Lf y.1 a 0 * Rf y.2 b 0 * (s * if i = a ∧ j = b then (1 : ℝ) else 0) =
      s * (Lf y.1 i 0 * Rf y.2 j 0) := by
    rw [sum_eq_single i, sum_eq_single j]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  rw [this]; ring

variable (Lf Rf f A B β m κ) in
/-- `Φ_x(X) = E_ξ[Π w(x)]`. -/
def PhiX (θ : ℝ) (x : IL × Fin M) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, PiF β m (baseT Lf Rf f θ X) (phiT (r := r) Lf Rf A B θ) κ ξ *
    wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ) x ∂pathGauss n p r

variable (Lf Rf f A B β m κ) in
/-- `∂_{ij}Φ_x(X)`. -/
def PhiXd (θ : ℝ) (x : IL × Fin M) (i : Fin n) (j : Fin p) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, PiF β m (baseT Lf Rf f θ X) (phiT (r := r) Lf Rf A B θ) κ ξ *
    (∑ y, dw β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ) x y * dX Lf Rf θ i j y +
      wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ) x *
        dlogB β m (baseT Lf Rf f θ X) (phiT Lf Rf A B θ) κ (dX Lf Rf θ i j) ξ) ∂pathGauss n p r

lemma integrable_PiF_bound (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (C : ℝ) :
    Integrable (fun ξ : HPath n p r => C * (CPi (n := n) (p := p) (r := r) κ (Kof φ) *
      exp (cPi (r := r) κ (Kof φ) * pn ξ))) (pathGauss n p r) :=
  ((integrable_exp_pn _).const_mul _).const_mul C

lemma hasDerivAt_PhiX (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (x : IL × Fin M) (i : Fin n) (j : Fin p) (X : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => PhiX (r := r) Lf Rf f A B β m κ θ x (X + s • Matrix.single i j (1 : ℝ)))
      (PhiXd (r := r) Lf Rf f A B β m κ θ x i j (X + s • Matrix.single i j (1 : ℝ))) s := by
  set φ := phiT (r := r) Lf Rf A B θ
  set d := dX Lf Rf θ i j
  set b0 := baseT Lf Rf f θ X
  set Cb : ℝ := 2 * |m * β| + 2 * |β|
  set Cd : ℝ := Cb * ∑ y, |d y| + ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |d y|)
  simp only [PhiX, PhiXd, baseT_shift]
  have hbound : ∀ (s' : ℝ) ξ, ‖PiF β m (b0 + s' • d) φ κ ξ *
      (∑ y, dw β m (b0 + s' • d + Lin φ ξ) x y * d y +
        wt β m (b0 + s' • d + Lin φ ξ) x * dlogB β m (b0 + s' • d) φ κ d ξ)‖ ≤
      Cd * (CPi (n := n) (p := p) (r := r) κ (Kof φ) * exp (cPi (r := r) κ (Kof φ) * pn ξ)) := by
    intro s' ξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos _ _ _ _), mul_comm]
    refine mul_le_mul ?_ (PiF_le hβ hm _ φ hκ ξ) (PiF_pos _ _ _ _).le (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_dw_le _ x y) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _ _)).trans ((dlogB_bdd hβ hm _ φ hκ d).2 ξ)
  have hmeas : ∀ s' : ℝ, Measurable fun ξ => PiF β m (b0 + s' • d) φ κ ξ *
      (∑ y, dw β m (b0 + s' • d + Lin φ ξ) x y * d y +
        wt β m (b0 + s' • d + Lin φ ξ) x * dlogB β m (b0 + s' • d) φ κ d ξ) := fun s' =>
    (ExpB.PiF hβ hm _ φ hκ).1.mul ((Finset.measurable_sum _ fun y _ =>
      (measurable_dw_Lin _ φ x y).mul measurable_const).add
      ((measurable_wt_Lin _ φ x).mul (dlogB_bdd hβ hm _ φ hκ d).1))
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := pathGauss n p r) (x₀ := s)
    (F := fun (s' : ℝ) ξ => PiF β m (b0 + s' • d) φ κ ξ * wt β m (b0 + s' • d + Lin φ ξ) x)
    (F' := fun (s' : ℝ) ξ => PiF β m (b0 + s' • d) φ κ ξ *
      (∑ y, dw β m (b0 + s' • d + Lin φ ξ) x y * d y +
        wt β m (b0 + s' • d + Lin φ ξ) x * dlogB β m (b0 + s' • d) φ κ d ξ))
    (bound := fun ξ => Cd * (CPi (n := n) (p := p) (r := r) κ (Kof φ) * exp (cPi (r := r) κ (Kof φ) * pn ξ)))
    Filter.univ_mem
    (Eventually.of_forall fun s' => ((ExpB.PiF hβ hm _ φ hκ).1.mul (measurable_wt_Lin _ φ x)).aestronglyMeasurable)
    ((ExpB.PiF hβ hm _ φ hκ).mul (ExpB.of_bounded (measurable_wt_Lin _ φ x) (C := 1) fun ξ => by
      rw [abs_of_nonneg (wt_nonneg _ _ _ _)]; exact wt_le_one _ _)).integrable
    (hmeas s).aestronglyMeasurable
    (Eventually.of_forall fun ξ s' _ => hbound s' ξ) (integrable_PiF_bound φ Cd)
    (Eventually.of_forall fun ξ s' _ => hasDerivAt_PiF_base hβ hm b0 φ hκ d ξ x s')
  simp only [add_assoc] at this ⊢
  exact this.2

instance firstCountable_mat : FirstCountableTopology (Matrix (Fin n) (Fin p) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin n → Fin p → ℝ))

omit [Nonempty IL] [NeZero M] in
lemma continuous_baseT (θ : ℝ) : Continuous fun X : Matrix (Fin n) (Fin p) ℝ => baseT Lf Rf f θ X :=
  continuous_pi fun y => (continuous_const.mul (continuous_uX y)).add continuous_const

lemma continuous_PhiX (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (x : IL × Fin M) : Continuous (PhiX (r := r) Lf Rf f A B β m κ θ x) := by
  set φ := phiT (r := r) Lf Rf A B θ
  refine continuous_of_dominated (bound := fun ξ => 1 * (CPi (n := n) (p := p) (r := r) κ (Kof φ) *
      exp (cPi (r := r) κ (Kof φ) * pn ξ))) (fun X => ?_) (fun X => Eventually.of_forall fun ξ => ?_)
    (integrable_PiF_bound φ 1) (Eventually.of_forall fun ξ => ?_)
  · exact ((ExpB.PiF hβ hm _ φ hκ).1.mul (measurable_wt_Lin _ φ x)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _), one_mul]
    exact mul_le_of_le_one_right (PiF_pos _ _ _ _).le (wt_le_one _ _) |>.trans (PiF_le hβ hm _ φ hκ ξ)
  · exact (continuous_PiF_X hβ hm hκ θ ξ).mul ((continuous_wt x).comp ((continuous_baseT θ).add continuous_const))

lemma abs_PhiX_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ) (x : IL × Fin M)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    |PhiX (r := r) Lf Rf f A B β m κ θ x X| ≤ ∫ ξ, 1 * (CPi (n := n) (p := p) (r := r) κ
      (Kof (phiT (r := r) Lf Rf A B θ)) * exp (cPi (r := r) κ (Kof (phiT (r := r) Lf Rf A B θ)) * pn ξ))
      ∂pathGauss n p r := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_PiF_bound _ 1) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _), one_mul]
  exact mul_le_of_le_one_right (PiF_pos _ _ _ _).le (wt_le_one _ _) |>.trans (PiF_le hβ hm _ _ hκ ξ)

lemma abs_PhiXd_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ) (x : IL × Fin M)
    (i : Fin n) (j : Fin p) (X : Matrix (Fin n) (Fin p) ℝ) :
    |PhiXd (r := r) Lf Rf f A B β m κ θ x i j X| ≤
      ∫ ξ, ((2 * |m * β| + 2 * |β|) * ∑ y, |dX Lf Rf θ i j y| +
        ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |dX Lf Rf θ i j y|)) * (CPi (n := n) (p := p) (r := r) κ
      (Kof (phiT (r := r) Lf Rf A B θ)) * exp (cPi (r := r) κ (Kof (phiT (r := r) Lf Rf A B θ)) * pn ξ))
      ∂pathGauss n p r := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_PiF_bound _ _) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos _ _ _ _), mul_comm]
  refine mul_le_mul ?_ (PiF_le hβ hm _ _ hκ ξ) (PiF_pos _ _ _ _).le (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_dw_le _ x y) (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _ _)).trans ((dlogB_bdd hβ hm _ _ hκ _).2 ξ)

/-- **Integration by parts in `X`** for `Φ_x`. -/
lemma Xibp_PhiX (hp : 0 < p) (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (x : IL × Fin M) (i : Fin n) (j : Fin p) :
    ∫ X, X i j * PhiX (r := r) Lf Rf f A B β m κ θ x X ∂Xlaw n p =
      (p : ℝ)⁻¹ * ∫ X, PhiXd (r := r) Lf Rf f A B β m κ θ x i j X ∂Xlaw n p := by
  have hd := hasDerivAt_PhiX (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hm hκ θ x i j
  refine Xlaw_ibp hp i j (continuous_PhiX hβ hm hκ θ x).measurable ?_ (abs_PhiX_le hβ hm hκ θ x)
    (abs_PhiXd_le hβ hm hκ θ x i j) hd
  refine measurable_of_hasDerivAt_param (F := fun s X => PhiX (r := r) Lf Rf f A B β m κ θ x
    (X + s • Matrix.single i j (1 : ℝ))) (fun s => (continuous_PhiX hβ hm hκ θ x).comp
    (continuous_id.add continuous_const)) 0 (fun X => ?_)
  have := hd X 0
  simpa using this

/-! ### The kernels -/

variable (Lf Rf A B) in
/-- The level-`l` kernel `Σ_e φ̇_l(e)(x) φ_l(e)(y)`. -/
def Sl (θ : ℝ) (l : Fin (r + 1)) (x y : IL × Fin M) : ℝ :=
  ∑ e : DNoise n p, phiTd Lf Rf A B θ l e x * phiT Lf Rf A B θ l e y

variable (Lf Rf) in
/-- The `X` kernel. -/
def SXk (θ : ℝ) (x y : IL × Fin M) : ℝ :=
  cos θ / p * ∑ i, ∑ j, (Lf x.1 i 0 * Rf x.2 j 0) * dX Lf Rf θ i j y

omit [Nonempty IL] [NeZero M] in
lemma frob_col {k : ℕ} (L L' : Mat k 1) : frob L L' = ∑ q : Fin k × Fin 1, L q.1 q.2 * L' q.1 q.2 := by
  unfold frob; rw [Fintype.sum_prod_type]

omit [Nonempty IL] [NeZero M] in
lemma Sl_eq (hp : 0 < p) (θ : ℝ) (l : Fin (r + 1)) (hA : 0 ≤ A l - prevV A l) (hB : 0 ≤ B l - prevV B l)
    (hAB : 0 ≤ A l * B l - prevV (fun l => A l * B l) l) (x y : IL × Fin M) :
    Sl Lf Rf A B θ l x y = sin θ * cos θ * ((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l) -
      (n : ℝ) / p * (A l - prevV A l) * frob (Rf x.2) (Rf y.2) - (B l - prevV B l) * frob (Lf x.1) (Lf y.1)) := by
  unfold Sl
  rw [sum_DNoise, frob_col (Rf x.2), frob_col (Lf x.1)]
  have h1 : √((n : ℝ) / p) * √(A l - prevV A l) * (√((n : ℝ) / p) * √(A l - prevV A l)) =
      (n : ℝ) / p * (A l - prevV A l) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt hA]
  have h2 : √(B l - prevV B l) * √(B l - prevV B l) = B l - prevV B l := Real.mul_self_sqrt hB
  have h3 : √((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l)) *
      √((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l)) =
      (n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l) := Real.mul_self_sqrt (by positivity)
  have e1 : ∑ q : Fin p × Fin 1, phiTd Lf Rf A B θ l (Sum.inl q) x * phiT Lf Rf A B θ l (Sum.inl q) y =
      ∑ q : Fin p × Fin 1, -(sin θ * cos θ * ((n : ℝ) / p * (A l - prevV A l))) *
        (Rf x.2 q.1 q.2 * Rf y.2 q.1 q.2) :=
    sum_congr rfl fun q _ => by
      simp only [phiTd, phiT, gam0, gam1]
      linear_combination (-(sin θ * cos θ) * Rf x.2 q.1 q.2 * Rf y.2 q.1 q.2) * h1
  have e2 : ∑ q : Fin n × Fin 1, phiTd Lf Rf A B θ l (Sum.inr (Sum.inl q)) x *
      phiT Lf Rf A B θ l (Sum.inr (Sum.inl q)) y =
      ∑ q : Fin n × Fin 1, -(sin θ * cos θ * (B l - prevV B l)) * (Lf x.1 q.1 q.2 * Lf y.1 q.1 q.2) :=
    sum_congr rfl fun q _ => by
      simp only [phiTd, phiT, gam0, gam1]
      linear_combination (-(sin θ * cos θ) * Lf x.1 q.1 q.2 * Lf y.1 q.1 q.2) * h2
  have e3 : phiTd Lf Rf A B θ l (Sum.inr (Sum.inr ())) x * phiT Lf Rf A B θ l (Sum.inr (Sum.inr ())) y =
      sin θ * cos θ * ((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l)) := by
    simp only [phiTd, phiT, gam0, gam1]
    linear_combination (sin θ * cos θ) * h3
  rw [e1, e2, e3, ← mul_sum, ← mul_sum]
  ring

omit [Nonempty IL] [NeZero M] in
lemma SXk_eq (θ : ℝ) (x y : IL × Fin M) :
    SXk Lf Rf θ x y = sin θ * cos θ / p * (frob (Lf x.1) (Lf y.1) * frob (Rf x.2) (Rf y.2)) := by
  unfold SXk dX
  rw [frob_col (Lf x.1), frob_col (Rf x.2), Fintype.sum_prod_type, Fintype.sum_prod_type, sum_mul_sum, mul_sum]
  simp only [Fin.sum_univ_one, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma sum_range_telescope (a : ℕ → ℝ) (j : ℕ) : ∑ l ∈ range (j + 1), (a l - prevV a l) = a j := by
  induction j with
  | zero => simp [prevV]
  | succ j ih => rw [sum_range_succ, ih]; simp [prevV]

lemma sum_fin_telescope (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ r) :
    ∑ l : Fin (r + 1), (if (l : ℕ) ≤ j then a l - prevV a l else 0) = a j := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ j then a l - prevV a l else 0), ← sum_range_telescope a j,
    ← sum_filter]
  congr 1
  ext l; simp only [mem_filter, mem_range]; omega

/-- The cumulative kernel at depth `j` is `sin θ cos θ · n (Γ_L − A_j)(Γ_R − B_j)`. -/
lemma cumKernel_eq (hn : 0 < n) (hp : 0 < p) (θ : ℝ) (hA : ∀ l ≤ r, 0 ≤ A l - prevV A l)
    (hB : ∀ l ≤ r, 0 ≤ B l - prevV B l) (hAB : ∀ l ≤ r, 0 ≤ A l * B l - prevV (fun l => A l * B l) l)
    {j : ℕ} (hj : j ≤ r) (x y : IL × Fin M) :
    SXk Lf Rf θ x y + ∑ l : Fin (r + 1), (if (l : ℕ) ≤ j then Sl Lf Rf A B θ l x y else 0) =
      sin θ * cos θ * (n * hierBracket Lf Rf A B j x y) := by
  have hS : ∀ l : Fin (r + 1), (if (l : ℕ) ≤ j then Sl Lf Rf A B θ l x y else 0) =
      sin θ * cos θ * ((n : ℝ) * (if (l : ℕ) ≤ j then A l * B l - prevV (fun l => A l * B l) l else 0) -
        (n : ℝ) / p * (if (l : ℕ) ≤ j then A l - prevV A l else 0) * frob (Rf x.2) (Rf y.2) -
        (if (l : ℕ) ≤ j then B l - prevV B l else 0) * frob (Lf x.1) (Lf y.1)) := fun l => by
    split_ifs
    · exact Sl_eq hp θ l (hA l (by omega)) (hB l (by omega)) (hAB l (by omega)) x y
    · ring
  simp_rw [hS]
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_mul, ← mul_sum,
    sum_fin_telescope _ hj, sum_fin_telescope _ hj, sum_fin_telescope (fun l => A l * B l) hj, SXk_eq]
  unfold hierBracket
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp' : (p : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ### The derivative at fixed `X` -/

lemma ExpB_DT (θ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ExpB (DT (r := r) Lf Rf f A B β m θ X) := by
  refine ExpB.of_le (measurable_DT θ X) (C := ∑ y, |uX Lf Rf X y| + Kg (r := r) Lf Rf A B) (c := 1)
    fun ξ => (abs_DT_le θ X ξ).trans ?_
  have h0 : 0 ≤ ∑ y, |uX Lf Rf X y| := sum_nonneg fun _ _ => abs_nonneg _
  have hK := Kg_nonneg (r := r) Lf Rf A B
  have h1 : pn ξ ≤ exp (pn ξ) := by linarith [add_one_le_exp (pn ξ)]
  have h2 : 1 ≤ exp (pn ξ) := one_le_exp (pn_nonneg ξ)
  rw [one_mul]
  nlinarith

/-- `DX = cos θ Σ_y u_X(y) Φ_y(X) + E[Π Σ_y w_y (Lin φ̇ ξ)_y]`. -/
lemma DX_split (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    DX (r := r) Lf Rf f A B β m κ θ X = cos θ * ∑ y, uX Lf Rf X y * PhiX (r := r) Lf Rf f A B β m κ θ y X +
      ∫ ξ, PiF β m (baseT Lf Rf f θ X) (phiT (r := r) Lf Rf A B θ) κ ξ *
        ∑ y, wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ) y * Lin (phiTd Lf Rf A B θ) ξ y
        ∂pathGauss n p r := by
  set b := baseT Lf Rf f θ X
  set φ := phiT (r := r) Lf Rf A B θ
  have hPi := ExpB.PiF hβ hm b φ hκ
  have hwt : ∀ y, ExpB fun ξ : HPath n p r => wt β m (b + Lin φ ξ) y := fun y =>
    ExpB.of_bounded (measurable_wt_Lin b φ y) (fun ξ => abs_wt_le _ y)
  unfold DX
  rw [← integral_Pi_eq (Kg_nonneg Lf Rf A B) hκ (leafT_lip hβ hm θ X) (ExpB_DT θ X)]
  have hpt : ∀ ξ, (∏ l ∈ Icc 1 r, Wl κ (leafT (r := r) Lf Rf f A B β m θ X) l ξ) * DT Lf Rf f A B β m θ X ξ =
      ∑ y, (cos θ * uX Lf Rf X y) * (PiF β m b φ κ ξ * wt β m (b + Lin φ ξ) y) +
        PiF β m b φ κ ξ * ∑ y, wt β m (b + Lin φ ξ) y * Lin (phiTd Lf Rf A B θ) ξ y := fun ξ => by
    change PiF β m b φ κ ξ * DT Lf Rf f A B β m θ X ξ = _
    simp only [DT, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  simp only [hpt]
  have hI1 : Integrable (fun ξ => ∑ y, (cos θ * uX Lf Rf X y) * (PiF β m b φ κ ξ * wt β m (b + Lin φ ξ) y))
      (pathGauss n p r) :=
    integrable_finsetSum _ fun y _ => ((hPi.mul (hwt y)).integrable).const_mul _
  have hI2 : Integrable (fun ξ => PiF β m b φ κ ξ * ∑ y, wt β m (b + Lin φ ξ) y * Lin (phiTd Lf Rf A B θ) ξ y)
      (pathGauss n p r) := by
    have : ∀ ξ, PiF β m b φ κ ξ * ∑ y, wt β m (b + Lin φ ξ) y * Lin (phiTd Lf Rf A B θ) ξ y =
        ∑ y, ∑ l, ∑ e, phiTd Lf Rf A B θ l e y * (ξ l e * (PiF β m b φ κ ξ * wt β m (b + Lin φ ξ) y)) :=
      fun ξ => by
        rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
        simp only [Lin, mul_sum]
        exact sum_congr rfl fun l _ => sum_congr rfl fun e _ => by ring
    simp only [this]
    exact integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ =>
      (((hPi.mul (hwt y)).mul_coord l e).integrable).const_mul _
  rw [integral_add hI1 hI2, integral_finsetSum _ fun y _ => ((hPi.mul (hwt y)).integrable).const_mul _, mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  simp only [PhiX]
  ring

/-- The coefficients of the `X` directions: `∂_θ` of `sin θ u_X` is `cos θ Σ_{ij} L_i R_j X_{ij}`, and each
`X_{ij}` contributes `p⁻¹` after integration by parts. -/
def cX (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (θ : ℝ) (q : Fin n × Fin p) (y : IL × Fin M) : ℝ :=
  cos θ / p * (Lf y.1 q.1 0 * Rf y.2 q.2 0)

lemma Bpart_eq (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    ∑ y, ∑ q : Fin n × Fin p, cX Lf Rf θ q y * PhiXd (r := r) Lf Rf f A B β m κ θ y q.1 q.2 X =
      ∫ ξ, PiF β m (baseT Lf Rf f θ X) (phiT (r := r) Lf Rf A B θ) κ ξ *
        ∑ y, ∑ q ∈ (univ : Finset (Fin n × Fin p)), cX Lf Rf θ q y *
          (∑ z, dw β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ) y z * dX Lf Rf θ q.1 q.2 z +
            wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ) y *
              dlogG (baseT Lf Rf f θ X) (phiT Lf Rf A B θ) κ β m 0 (dX Lf Rf θ q.1 q.2) ξ) ∂pathGauss n p r := by
  set b := baseT Lf Rf f θ X
  set φ := phiT (r := r) Lf Rf A B θ
  have hT := fun (y : IL × Fin M) (q : Fin n × Fin p) =>
    integrable_Pi_ibpTerm b φ hβ hm hκ 0 (dX Lf Rf θ q.1 q.2) y
  have hpt : ∀ ξ, PiF β m b φ κ ξ * ∑ y, ∑ q ∈ (univ : Finset (Fin n × Fin p)), cX Lf Rf θ q y *
        (∑ z, dw β m (b + Lin φ ξ) y z * dX Lf Rf θ q.1 q.2 z +
          wt β m (b + Lin φ ξ) y * dlogG b φ κ β m 0 (dX Lf Rf θ q.1 q.2) ξ) =
      ∑ y, ∑ q : Fin n × Fin p, cX Lf Rf θ q y * (PiF β m b φ κ ξ *
        (∑ z, dw β m (b + Lin φ ξ) y z * dX Lf Rf θ q.1 q.2 z +
          wt β m (b + Lin φ ξ) y * dlogG b φ κ β m 0 (dX Lf Rf θ q.1 q.2) ξ)) := fun ξ => by
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  simp only [hpt]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ => ((hT y q).integrable).const_mul _]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun q _ => ((hT y q).integrable).const_mul _]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, ← dlogB_eq_dlogG]
  rfl

omit [Nonempty IL] [NeZero M] in
lemma Kfam_path (θ : ℝ) (j : ℕ) (y z : IL × Fin M) :
    Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
      (fun q => phiTd Lf Rf A B θ q.1 q.2) (fun q => phiT Lf Rf A B θ q.1 q.2) j y z =
      ∑ l : Fin (r + 1), (if (l : ℕ) ≤ j then Sl Lf Rf A B θ l y z else 0) := by
  unfold Kfam
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Sl, *]

omit [Nonempty IL] [NeZero M] in
lemma Kfam_X (θ : ℝ) (j : ℕ) (y z : IL × Fin M) :
    Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cX Lf Rf θ q) (fun q => dX Lf Rf θ q.1 q.2) j y z =
      SXk Lf Rf θ y z := by
  unfold Kfam SXk cX
  simp only [Nat.zero_le, if_true]
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- **The derivative at fixed `X`**: `DX = cos θ Σ u_X Φ − Σ c_X Φ' + sin θ cos θ n λ ⟨hierBracket⟩_cascade`. -/
theorem DX_identity (hn : 0 < n) (hp : 0 < p) (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {lam : ℝ} (hlam : lam ≠ 0) (hbm : β * m = lam) (hA : ∀ l ≤ r, 0 ≤ A l - prevV A l)
    (hB : ∀ l ≤ r, 0 ≤ B l - prevV B l) (hAB : ∀ l ≤ r, 0 ≤ A l * B l - prevV (fun l => A l * B l) l)
    (hP : ∀ x y : IL × Fin M, x.2 = y.2 → hierBracket Lf Rf A B r x y = 0) (θ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    DX (r := r) Lf Rf f A B β m κ θ X = cos θ * ∑ y, uX Lf Rf X y * PhiX (r := r) Lf Rf f A B β m κ θ y X -
      ∑ y, ∑ q : Fin n × Fin p, cX Lf Rf θ q y * PhiXd (r := r) Lf Rf f A B β m κ θ y q.1 q.2 X +
      sin θ * cos θ * n * lam * cascPair (r := r) κ lam
        (fun ξ => Fnest β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ))
        (fun ξ => wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ)) (hierBracket Lf Rf A B) := by
  set b := baseT Lf Rf f θ X
  set φ := phiT (r := r) Lf Rf A B θ
  set ψ := phiTd (r := r) Lf Rf A B θ
  set C : ℝ := sin θ * cos θ * n
  have hPi := ExpB.PiF hβ hm b φ hκ
  have hsplit := DX_split (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) (κ := κ) hβ hm hκ θ X
  have hpath := path_ibp_sum b φ hβ hm hκ ψ
  have hBp := Bpart_eq (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) (κ := κ) hβ hm hκ θ X
  -- the two collected integrands
  set Fp : HPath n p r → ℝ := fun ξ => ∑ y, ∑ q ∈ (univ : Finset (Fin (r + 1) × DNoise n p)), ψ q.1 q.2 y *
    (∑ z, dw β m (b + Lin φ ξ) y z * φ q.1 q.2 z + wt β m (b + Lin φ ξ) y * dlogG b φ κ β m q.1 (φ q.1 q.2) ξ)
  set Fx : HPath n p r → ℝ := fun ξ => ∑ y, ∑ q ∈ (univ : Finset (Fin n × Fin p)), cX Lf Rf θ q y *
    (∑ z, dw β m (b + Lin φ ξ) y z * dX Lf Rf θ q.1 q.2 z +
      wt β m (b + Lin φ ξ) y * dlogG b φ κ β m 0 (dX Lf Rf θ q.1 q.2) ξ)
  have hEp : ExpB fun ξ => PiF β m b φ κ ξ * Fp ξ := hPi.mul (ExpB.sum _ fun y _ => ExpB.sum _ fun q _ =>
    (ExpB.of_bounded (ibpTerm_bdd b φ hβ hm hκ q.1 (φ q.1 q.2) y).1
      (ibpTerm_bdd b φ hβ hm hκ q.1 (φ q.1 q.2) y).2).const_mul _)
  have hEx : ExpB fun ξ => PiF β m b φ κ ξ * Fx ξ := hPi.mul (ExpB.sum _ fun y _ => ExpB.sum _ fun q _ =>
    (ExpB.of_bounded (ibpTerm_bdd b φ hβ hm hκ 0 (dX Lf Rf θ q.1 q.2) y).1
      (ibpTerm_bdd b φ hβ hm hκ 0 (dX Lf Rf θ q.1 q.2) y).2).const_mul _)
  -- the kernels
  have hK : ∀ j ≤ r, ∀ y z, Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
      (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) j y z +
      Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cX Lf Rf θ q) (fun q => dX Lf Rf θ q.1 q.2) j y z =
      C * hierBracket Lf Rf A B j y z := fun j hj y z => by
    rw [Kfam_path, Kfam_X, add_comm, cumKernel_eq hn hp θ hA hB hAB hj y z]
    simp only [C]; ring
  have hsum : ∀ ξ, PiF β m b φ κ ξ * Fp ξ + PiF β m b φ κ ξ * Fx ξ =
      PiF β m b φ κ ξ * (∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * (C * hierBracket Lf Rf A B r y z) +
        ∑ k ∈ Icc 1 r, -κ k * (V2 b φ κ β m k (fun y z => C * hierBracket Lf Rf A B k y z) ξ -
          V2 b φ κ β m (k - 1) (fun y z => C * hierBracket Lf Rf A B (k - 1) y z) ξ)) := fun ξ => by
    rw [← mul_add]
    congr 1
    simp only [Fp, Fx]
    rw [pointwise_family b φ hβ hm hκ (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
        (fun q _ => Fin.is_le q.1) (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) ξ,
      pointwise_family b φ hβ hm hκ (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q _ => Nat.zero_le r)
        (fun q => cX Lf Rf θ q) (fun q => dX Lf Rf θ q.1 q.2) ξ]
    have hV : ∀ j ≤ r, V2 b φ κ β m j (Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
        (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) j) ξ +
        V2 b φ κ β m j (Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cX Lf Rf θ q)
          (fun q => dX Lf Rf θ q.1 q.2) j) ξ =
        V2 b φ κ β m j (fun y z => C * hierBracket Lf Rf A B j y z) ξ := fun j hj => by
      simp only [V2, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [← mul_add, hK j hj y z]
    have hD : ∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * Kfam (univ : Finset (Fin (r + 1) × DNoise n p))
        (fun q => (q.1 : ℕ)) (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) r y z +
        ∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0)
          (fun q => cX Lf Rf θ q) (fun q => dX Lf Rf θ q.1 q.2) r y z =
        ∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * (C * hierBracket Lf Rf A B r y z) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [← mul_add, hK r le_rfl y z]
    rw [← hD]
    have hk : ∀ k ∈ Icc 1 r, -κ k * (V2 b φ κ β m k (fun y z => C * hierBracket Lf Rf A B k y z) ξ -
          V2 b φ κ β m (k - 1) (fun y z => C * hierBracket Lf Rf A B (k - 1) y z) ξ) =
        -κ k * (V2 b φ κ β m k (Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
          (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) k) ξ - V2 b φ κ β m (k - 1)
            (Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
              (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) (k - 1)) ξ) +
        -κ k * (V2 b φ κ β m k (Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cX Lf Rf θ q)
          (fun q => dX Lf Rf θ q.1 q.2) k) ξ - V2 b φ κ β m (k - 1)
            (Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cX Lf Rf θ q)
              (fun q => dX Lf Rf θ q.1 q.2) (k - 1)) ξ) := fun k hk => by
      have hk' : k ≤ r := by simp at hk; omega
      rw [← hV k hk', ← hV (k - 1) (by omega)]; ring
    rw [sum_congr rfl hk, sum_add_distrib]
    ring
  have htot := integral_total b φ hβ hm hκ hlam hbm C (hierBracket Lf Rf A B) hP
  have hcomb : ∫ ξ, PiF β m b φ κ ξ * Fp ξ ∂pathGauss n p r + ∫ ξ, PiF β m b φ κ ξ * Fx ξ ∂pathGauss n p r =
      C * lam * cascPair κ lam (fun ξ => Fnest β m (b + Lin φ ξ)) (fun ξ => wt β m (b + Lin φ ξ))
        (hierBracket Lf Rf A B) := by
    rw [← integral_add hEp.integrable hEx.integrable, ← htot]
    exact integral_congr_ae (Eventually.of_forall hsum)
  rw [hsplit, hpath]
  change _ + ∫ ξ, PiF β m b φ κ ξ * Fp ξ ∂pathGauss n p r = _
  rw [hBp]
  change _ = _ - ∫ ξ, PiF β m b φ κ ξ * Fx ξ ∂pathGauss n p r + _
  simp only [C] at hcomb
  linarith

/-! ### Integrating over `X` -/

lemma measurable_PhiXd (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (x : IL × Fin M) (i : Fin n) (j : Fin p) : Measurable (PhiXd (r := r) Lf Rf f A B β m κ θ x i j) := by
  have hd := hasDerivAt_PhiX (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hm hκ θ x i j
  refine measurable_of_hasDerivAt_param (F := fun s X => PhiX (r := r) Lf Rf f A B β m κ θ x
    (X + s • Matrix.single i j (1 : ℝ))) (fun s => (continuous_PhiX hβ hm hκ θ x).comp
    (continuous_id.add continuous_const)) 0 (fun X => ?_)
  have := hd X 0
  simpa using this

lemma integrable_PhiXd (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (x : IL × Fin M) (i : Fin n) (j : Fin p) :
    Integrable (PhiXd (r := r) Lf Rf f A B β m κ θ x i j) (Xlaw n p) :=
  (integrable_const _).mono' (measurable_PhiXd hβ hm hκ θ x i j).aestronglyMeasurable
    (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact abs_PhiXd_le hβ hm hκ θ x i j X)

lemma abs_coord_le_sum (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) : |X i j| ≤ ∑ i, ∑ j, |X i j| :=
  calc |X i j| ≤ ∑ j, |X i j| := single_le_sum (f := fun j => |X i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    _ ≤ ∑ i, ∑ j, |X i j| := single_le_sum (f := fun i => ∑ j, |X i j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)

lemma integrable_coord_PhiX (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ)
    (x : IL × Fin M) (i : Fin n) (j : Fin p) :
    Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => X i j * PhiX (r := r) Lf Rf f A B β m κ θ x X) (Xlaw n p) := by
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  refine integrable_Xlaw_of_le (hcont.mul (continuous_PhiX hβ hm hκ θ x))
    (C := ∫ ξ, 1 * (CPi (n := n) (p := p) (r := r) κ (Kof (phiT (r := r) Lf Rf A B θ)) *
      exp (cPi (r := r) κ (Kof (phiT (r := r) Lf Rf A B θ)) * pn ξ)) ∂pathGauss n p r) (D := 0) fun X => ?_
  rw [abs_mul, add_zero, mul_comm]
  have hb := abs_PhiX_le (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hm hκ θ x X
  exact mul_le_mul hb (abs_coord_le_sum X i j) (abs_nonneg _) ((abs_nonneg _).trans hb)

lemma integrable_DX (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (θ : ℝ) :
    Integrable (DX (r := r) Lf Rf f A B β m κ θ) (Xlaw n p) := by
  set c0 := Kg (r := r) Lf Rf A B * tiltS (n := n) (p := p) (r := r) κ (Kg (r := r) Lf Rf A B) r +
      Kg (r := r) Lf Rf A B * ∫ ξ, pn ξ ∂pathGauss n p r
  have hbd : Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => ∑ y, |uX Lf Rf X y| + c0) (Xlaw n p) :=
    (integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).add (integrable_const _)
  refine hbd.mono'
    (measurable_of_hasDerivAt_param (F := fun θ X => FX (r := r) Lf Rf f A B β m κ θ X)
      (fun θ => continuous_FX hβ hm hκ θ) θ (fun X => hasDerivAt_FX hβ hm hκ X θ)).aestronglyMeasurable
    (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_DX_le hβ hm hκ θ X).trans_eq (by simp only [c0]; ring)

/-- **The derivative of `E T₀` along `θ`**, in terms of the cascade pair average at `t = sin²θ`. -/
theorem integral_DX (hn : 0 < n) (hp : 0 < p) (hβ : β ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {lam : ℝ} (hlam : lam ≠ 0) (hA : ∀ l ≤ r, 0 ≤ A l - prevV A l)
    (hB : ∀ l ≤ r, 0 ≤ B l - prevV B l) (hAB : ∀ l ≤ r, 0 ≤ A l * B l - prevV (fun l => A l * B l) l)
    (hP : ∀ x y : IL × Fin M, x.2 = y.2 → hierBracket Lf Rf A B r x y = 0) {θ : ℝ} (hs : 0 ≤ sin θ)
    (hc : 0 ≤ cos θ) :
    ∫ X, DX (r := r) Lf Rf f A B β (lam / β) κ θ X ∂Xlaw n p =
      sin θ * cos θ * n * lam * hierPair (r := r) Lf Rf f κ β lam (linProf A B) (sin θ ^ 2)
        (hierBracket Lf Rf A B) := by
  set m := lam / β
  have hm : m ≠ 0 := div_ne_zero hlam hβ
  have hbm : β * m = lam := by simp only [m]; field_simp
  set Aterm : Matrix (Fin n) (Fin p) ℝ → ℝ := fun X =>
    cos θ * ∑ y, uX Lf Rf X y * PhiX (r := r) Lf Rf f A B β m κ θ y X
  set Bterm : Matrix (Fin n) (Fin p) ℝ → ℝ := fun X =>
    ∑ y, ∑ q : Fin n × Fin p, cX Lf Rf θ q y * PhiXd (r := r) Lf Rf f A B β m κ θ y q.1 q.2 X
  have hIu : ∀ y, Integrable (fun X => uX Lf Rf X y * PhiX (r := r) Lf Rf f A B β m κ θ y X) (Xlaw n p) :=
    fun y => by
      have : (fun X => uX Lf Rf X y * PhiX (r := r) Lf Rf f A B β m κ θ y X) =
          fun X => ∑ i, ∑ j, (Lf y.1 i 0 * Rf y.2 j 0) * (X i j * PhiX (r := r) Lf Rf f A B β m κ θ y X) := by
        funext X; rw [uX_eq, sum_mul]
        exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_coord_PhiX hβ hm hκ θ y i j).const_mul _
  have hIA : Integrable Aterm (Xlaw n p) := (integrable_finsetSum _ fun y _ => hIu y).const_mul _
  have hIB : Integrable Bterm (Xlaw n p) := integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ =>
    (integrable_PhiXd hβ hm hκ θ y q.1 q.2).const_mul _
  have hAB' : ∫ X, Aterm X ∂Xlaw n p = ∫ X, Bterm X ∂Xlaw n p := by
    simp only [Aterm, Bterm]
    rw [integral_const_mul, integral_finsetSum _ fun y _ => hIu y,
      integral_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ =>
        (integrable_PhiXd hβ hm hκ θ y q.1 q.2).const_mul _, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun q _ => (integrable_PhiXd hβ hm hκ θ y q.1 q.2).const_mul _]
    have : (fun X => uX Lf Rf X y * PhiX (r := r) Lf Rf f A B β m κ θ y X) =
        fun X => ∑ q : Fin n × Fin p, (Lf y.1 q.1 0 * Rf y.2 q.2 0) *
          (X q.1 q.2 * PhiX (r := r) Lf Rf f A B β m κ θ y X) := by
      funext X; rw [uX_eq, Fintype.sum_prod_type, sum_mul]
      exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [this, integral_finsetSum _ fun q _ => (integrable_coord_PhiX hβ hm hκ θ y q.1 q.2).const_mul _, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, integral_const_mul, Xibp_PhiX hp hβ hm hκ θ y q.1 q.2, cX]
    ring
  have hpt : ∀ X, sin θ * cos θ * n * lam * cascPair (r := r) κ lam
      (fun ξ => Fnest β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ))
      (fun ξ => wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ)) (hierBracket Lf Rf A B) =
      DX (r := r) Lf Rf f A B β m κ θ X - Aterm X + Bterm X := fun X => by
    rw [DX_identity hn hp hβ hm hκ hlam hbm hA hB hAB hP θ X]; ring
  have hcp : ∫ X, DX (r := r) Lf Rf f A B β m κ θ X ∂Xlaw n p =
      ∫ X, sin θ * cos θ * n * lam * cascPair (r := r) κ lam
        (fun ξ => Fnest β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ))
        (fun ξ => wt β m (baseT Lf Rf f θ X + Lin (phiT Lf Rf A B θ) ξ)) (hierBracket Lf Rf A B) ∂Xlaw n p := by
    simp only [hpt]
    have h1 := integral_add ((integrable_DX (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hm hκ θ).sub hIA) hIB
    have h2 := integral_sub (integrable_DX (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hm hκ θ) hIA
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, hAB']
    ring
  rw [hcp, integral_const_mul]
  unfold hierPair
  simp only [Ufield_eq Lf Rf f A B hs hc]
  rfl

end Theta

/-! ### The substitution `t = sin²θ` -/

lemma sin_sq_image : (fun θ => sin θ ^ 2) '' Set.Icc 0 (π / 2) = Set.Icc 0 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact ⟨sq_nonneg _, by nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]⟩
  · rintro ⟨h0, h1⟩
    refine ⟨arcsin (√t), ⟨arcsin_nonneg.2 (Real.sqrt_nonneg _), arcsin_le_pi_div_two _⟩, ?_⟩
    rw [sin_arcsin (by linarith [Real.sqrt_nonneg t]) (Real.sqrt_le_one.mpr h1), Real.sq_sqrt h0]

lemma sin_nonneg_Icc {θ : ℝ} (h : θ ∈ Set.Icc 0 (π / 2)) : 0 ≤ sin θ :=
  sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_pos])

lemma cos_nonneg_Icc {θ : ℝ} (h : θ ∈ Set.Icc 0 (π / 2)) : 0 ≤ cos θ :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩

/-- `∫_{[0,π/2]} 2 sin θ cos θ h(sin²θ) dθ = ∫₀¹ h`. -/
lemma integral_sin_sq_subst (h : ℝ → ℝ) :
    ∫ θ in Set.Icc 0 (π / 2), 2 * sin θ * cos θ * h (sin θ ^ 2) = ∫ t in (0 : ℝ)..1, h t := by
  have hinj : Set.InjOn (fun θ => sin θ ^ 2) (Set.Icc 0 (π / 2)) := by
    intro a ha b hb hab
    have hs := (sq_eq_sq₀ (sin_nonneg_Icc ha) (sin_nonneg_Icc hb)).1 hab
    exact injOn_sin ⟨by linarith [ha.1, pi_pos], ha.2⟩ ⟨by linarith [hb.1, pi_pos], hb.2⟩ hs
  have hd : ∀ θ ∈ Set.Icc 0 (π / 2), HasDerivWithinAt (fun θ => sin θ ^ 2) (2 * sin θ * cos θ)
      (Set.Icc 0 (π / 2)) θ := fun θ _ => by
    have := (hasDerivAt_sin θ).pow 2
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hinj h
  rw [sin_sq_image] at this
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, this]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  simp only [smul_eq_mul]
  rw [abs_of_nonneg (by have := sin_nonneg_Icc hθ; have := cos_nonneg_Icc hθ; positivity)]

/-! ### The fundamental theorem of calculus along `θ` -/

section Final

variable {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {f : Mat n 1 → Fin M → ℝ} {A B : ℕ → ℝ} {β : ℝ}
  {κ : ℕ → ℝ}

theorem GT_diff (hn : 0 < n) (hp : 0 < p) (hβ : β ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {lam : ℝ} (hlam : lam ≠ 0) (hA : ∀ l ≤ r, 0 ≤ A l - prevV A l)
    (hB : ∀ l ≤ r, 0 ≤ B l - prevV B l) (hAB : ∀ l ≤ r, 0 ≤ A l * B l - prevV (fun l => A l * B l) l)
    (hP : ∀ x y : IL × Fin M, x.2 = y.2 → hierBracket Lf Rf A B r x y = 0) :
    GT (r := r) Lf Rf f A B β (lam / β) κ (π / 2) - GT (r := r) Lf Rf f A B β (lam / β) κ 0 =
      lam * n / 2 * ∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (linProf A B) t
        (hierBracket Lf Rf A B) := by
  set m := lam / β
  have hm : m ≠ 0 := div_ne_zero hlam hβ
  set g : ℝ → ℝ := fun θ => ∫ X, DX (r := r) Lf Rf f A B β m κ θ X ∂Xlaw n p
  have hder : ∀ θ, HasDerivAt (GT (r := r) Lf Rf f A B β m κ) (g θ) θ := fun θ => hasDerivAt_GT hβ hm hκ θ
  have hmeas : Measurable g := by
    have : g = deriv (GT (r := r) Lf Rf f A B β m κ) := funext fun θ => (hder θ).deriv.symm
    rw [this]; exact measurable_deriv _
  set c0 := Kg (r := r) Lf Rf A B * tiltS (n := n) (p := p) (r := r) κ (Kg (r := r) Lf Rf A B) r +
      Kg (r := r) Lf Rf A B * ∫ ξ, pn ξ ∂pathGauss n p r
  have hbd : Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => ∑ y, |uX Lf Rf X y| + c0) (Xlaw n p) :=
    (integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).add (integrable_const _)
  have hgb : ∀ θ, ‖g θ‖ ≤ ∫ X, (∑ y, |uX Lf Rf X y| + c0) ∂Xlaw n p := fun θ =>
    norm_integral_le_of_norm_le hbd (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]; exact (abs_DX_le hβ hm hκ θ X).trans_eq (by simp only [c0]; ring))
  have hint : IntervalIntegrable g volume 0 (π / 2) :=
    (intervalIntegrable_const (c := ∫ X, (∑ y, |uX Lf Rf X y| + c0) ∂Xlaw n p)).mono_fun'
      hmeas.aestronglyMeasurable (ae_of_all _ hgb)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ) hint
  rw [← hftc, intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc,
    ← integral_sin_sq_subst, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  simp only [g]
  rw [integral_DX hn hp hβ hκ hlam hA hB hAB hP (sin_nonneg_Icc hθ) (cos_nonneg_Icc hθ)]
  ring

/-! ### The endpoints -/

omit [DecidableEq IL] in
lemma Vmm_le_add {IR : Type*} [Fintype IR] [Nonempty IR] {H H' : IL × IR → ℝ} {D : ℝ}
    (h : ∀ x, H x ≤ H' x + D) : Vmm H ≤ Vmm H' + D := by
  unfold Vmm
  rw [← sub_le_iff_le_add]
  refine Finset.le_inf' _ _ fun R _ => ?_
  rw [sub_le_iff_le_add]
  refine (Finset.inf'_le _ (mem_univ R)).trans ?_
  exact Finset.sup'_le _ _ fun L _ => (h (L, R)).trans
    (add_le_add (Finset.le_sup' (fun L => H' (L, R)) (mem_univ L)) le_rfl)

omit [DecidableEq IL] in
lemma abs_Vmm_sub_le {IR : Type*} [Fintype IR] [Nonempty IR] (H H' : IL × IR → ℝ) :
    |Vmm H - Vmm H'| ≤ ∑ x, |H x - H' x| := by
  have hx : ∀ x, |H x - H' x| ≤ ∑ x, |H x - H' x| := fun x =>
    single_le_sum (f := fun x => |H x - H' x|) (fun _ _ => abs_nonneg _) (mem_univ x)
  have h1 := Vmm_le_add (H := H) (H' := H') (D := ∑ x, |H x - H' x|) fun x => by
    linarith [(abs_le.1 (hx x)).2]
  have h2 := Vmm_le_add (H := H') (H' := H) (D := ∑ x, |H x - H' x|) fun x => by
    linarith [(abs_le.1 (hx x)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [DecidableEq IL] in
lemma Vmm_Lin_lip {IR : Type*} [Fintype IR] [Nonempty IR] (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) :
    LipP (Kof φ) (fun ξ => Vmm (base + Lin φ ξ)) := fun ξ ξ' => by
  refine (abs_Vmm_sub_le _ _).trans ?_
  unfold Kof
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  simp only [Pi.add_apply, add_sub_add_left_eq_sub, Lin]
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coord_le_pd ξ ξ' l e) (abs_nonneg _)

lemma integrable_coord_path (l : Fin (r + 1)) (e : DNoise n p) :
    Integrable (fun ξ : HPath n p r => ξ l e) (pathGauss n p r) := by
  simpa using ((ExpB.const (n := n) (p := p) (r := r) 1).mul_coord l e).integrable

lemma integral_coord_pathGauss (l : Fin (r + 1)) (e : DNoise n p) : ∫ ξ, ξ l e ∂pathGauss n p r = 0 := by
  have := path_ibp (n := n) (p := p) (r := r) l e (G := fun _ => 1) (G' := fun _ => 0)
    (fun ξ s => hasDerivAt_const s 1) (ExpB.const 1) (ExpB.const 0)
  simpa using this

omit [Nonempty IL] [NeZero M] in
lemma Lin_gam0 (ξ : HPath n p r) (x : IL × Fin M) :
    Lin (gam0 (n := n) (p := p) (r := r) (IL := IL) (M := M) A B) ξ x = zPath (fun l => A l * B l) ξ := by
  simp only [Lin, zPath]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_DNoise]
  simp [gam0]

/-- `E T₀` at `θ = π/2`: the leaf is `F(u_X + f) + z_α`. -/
lemma GT_pi_div_two (hβ : β ≠ 0) {m : ℝ} (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) :
    GT (r := r) Lf Rf f A B β m κ (π / 2) =
      ∫ X, Fnest β m (fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2) ∂Xlaw n p -
        (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * (A j * B j - prevV (fun l => A l * B l) j))) ^ 2 := by
  have hleaf : ∀ X, leafT (r := r) Lf Rf f A B β m (π / 2) X = fun ξ =>
      Fnest β m (fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2) + zPath (fun l => A l * B l) ξ := fun X => by
    funext ξ
    simp only [leafT]
    rw [← Fnest_add_const hβ hm]
    congr 1
    funext x
    have hφ : phiT (r := r) Lf Rf A B (π / 2) = gam0 A B := by
      funext l e x; simp [phiT, sin_pi_div_two, cos_pi_div_two]
    simp only [Pi.add_apply, baseT, sin_pi_div_two, one_mul]
    rw [hφ, Lin_gam0]
  have hFX : ∀ X, FX (r := r) Lf Rf f A B β m κ (π / 2) X =
      Fnest β m (fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2) -
        (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * (A j * B j - prevV (fun l => A l * B l) j))) ^ 2 := fun X => by
    unfold FX
    rw [hleaf X]
    simp_rw [Trec_const_add_zPath hκ _ r le_rfl, Nat.sub_self]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun l _ => by
      split_ifs
      · exact (integrable_coord_path l _).const_mul _
      · exact integrable_const _)]
    rw [integral_finsetSum _ fun l _ => by
      split_ifs
      · exact (integrable_coord_path l _).const_mul _
      · exact integrable_const _]
    have h0 : ∀ l : Fin (r + 1), ∫ ξ : HPath n p r, (if (l : ℕ) ≤ 0 then
        √((n : ℝ) * (A l * B l - prevV (fun l => A l * B l) l)) * ξ l (Sum.inr (Sum.inr ())) else 0)
        ∂pathGauss n p r = 0 := fun l => by
      split_ifs
      · rw [integral_const_mul, integral_coord_pathGauss, mul_zero]
      · simp
    simp only [h0, sum_const_zero, add_zero, integral_const]
    simp
  unfold GT
  simp only [hFX]
  rw [integral_sub _ (integrable_const _)]
  · simp
  · have := integrable_FX (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hm hκ (π / 2)
    refine (this.add (integrable_const ((1 / 2) * ∑ j ∈ Ioc 0 r, κ j *
      (√((n : ℝ) * (A j * B j - prevV (fun l => A l * B l) j))) ^ 2))).congr
      (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply, hFX]; ring

omit [DecidableEq IL] in
lemma Vmm_eq_iInf {IR : Type*} [Fintype IR] [Nonempty IR] (H : IL × IR → ℝ) :
    Vmm H = ⨅ R, ⨆ L, H (L, R) := by
  unfold Vmm
  simp_rw [Finset.sup'_univ_eq_ciSup]
  rw [Finset.inf'_eq_csInf_image, Finset.coe_univ, Set.image_univ]
  rfl

lemma leafV0_eq (ξ : HPath n p r) :
    leafV0 (Set.range Lf) Rf f A B ξ = Vmm (baseT Lf Rf f 0 0 + Lin (phiT (r := r) Lf Rf A B 0) ξ) := by
  rw [← Ufield_eq Lf Rf f A B (by simp) (by simp) 0 ξ, Vmm_eq_iInf, leafV0,
    show (Set.univ : Set (Fin M)) = Set.range id from Set.range_id.symm, mmSet_range]
  refine congrArg _ (funext fun b => congrArg _ (funext fun a => ?_))
  simp [Ufield, linProf, zPath, prevV]

/-- `E T₀` at `θ = 0` does not depend on `X`. -/
lemma GT_zero (hβ : β ≠ 0) {m : ℝ} (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) :
    GT (r := r) Lf Rf f A B β m κ 0 =
      ∫ ξ, Trec κ (fun ξ => Fnest β m (baseT Lf Rf f 0 0 + Lin (phiT (r := r) Lf Rf A B 0) ξ)) r ξ
        ∂pathGauss n p r := by
  have hb : ∀ X, baseT Lf Rf f 0 X = baseT Lf Rf f 0 0 := fun X => by
    funext x; simp [baseT]
  have hl : ∀ X, leafT (r := r) Lf Rf f A B β m 0 X =
      fun ξ => Fnest β m (baseT Lf Rf f 0 0 + Lin (phiT (r := r) Lf Rf A B 0) ξ) := fun X =>
    funext fun ξ => by simp only [leafT, hb X]
  unfold GT FX
  simp only [hl]
  simp

/-- `|E T₀(θ = 0) − 𝒫^sh_r T₀ term| ≤ log|I_L|/β + log M/λ`. -/
lemma abs_GT_zero_sub (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) :
    |GT (r := r) Lf Rf f A B β (lam / β) κ 0 - PshT0 r (Set.range Lf) Rf f A B κ| ≤
      log (Fintype.card IL) / β + log M / lam := by
  set m := lam / β
  have hm : 0 < m := div_pos hlam hβ
  have hbm : β * m = lam := by simp only [m]; field_simp
  set b := baseT Lf Rf f 0 (0 : Matrix (Fin n) (Fin p) ℝ)
  set φ := phiT (r := r) Lf Rf A B 0
  have hK := Kof_nonneg φ
  have hl1 := Fnest_Lin_lip (β := β) (m := m) hβ.ne' hm.ne' b φ
  have hl2 := Vmm_Lin_lip b φ
  have h0L : 0 ≤ log (Fintype.card IL) / β := div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hβ.le
  have h0M : 0 ≤ log M / lam := div_nonneg (log_nonneg (Nat.one_le_cast.2 (NeZero.pos M))) hlam.le
  have hpt : ∀ ξ, |Fnest β m (b + Lin φ ξ) - Vmm (b + Lin φ ξ)| ≤ log (Fintype.card IL) / β + log M / lam :=
    fun ξ => by
      have := Fnest_bounds (IL := IL) (IR := Fin M) hβ hm (b + Lin φ ξ)
      rw [hbm, Fintype.card_fin] at this
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [GT_zero hβ.ne' hm.ne' hκ, PshT0]
  rw [show leafV0 (Set.range Lf) Rf f A B = fun ξ : HPath n p r => Vmm (b + Lin φ ξ) from funext leafV0_eq]
  rw [← integral_sub ((Trec_lip hK hκ hl1 r le_rfl).integrable hK) ((Trec_lip hK hκ hl2 r le_rfl).integrable hK),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := pathGauss n p r)
    (log (Fintype.card IL) / β + log M / lam)) (Eventually.of_forall fun ξ => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  exact Trec_abs_sub_le hK hκ hl1 hl2 hpt le_rfl ξ

lemma CascParams.kappa_pos {A B κ : ℕ → ℝ} (hP : CascParams r A B κ) : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l := by
  intro l hl1 hlr
  induction l with
  | zero => omega
  | succ l ih =>
    rcases eq_or_lt_of_le hl1 with hl0 | hlt
    · rw [← hl0]; exact hP.κ1
    · exact lt_trans (ih (by omega) (by omega)) (hP.κmono l (by omega) (by omega))

lemma CascParams.A_nonneg {A B κ : ℕ → ℝ} (hP : CascParams r A B κ) : ∀ l ≤ r, 0 ≤ A l := by
  intro l hl
  induction l with
  | zero => exact hP.A0
  | succ l ih => exact (ih (by omega)).trans (hP.Amono l (by omega))

lemma CascParams.B_nonneg {A B κ : ℕ → ℝ} (hP : CascParams r A B κ) : ∀ l ≤ r, 0 ≤ B l := by
  intro l hl
  induction l with
  | zero => exact hP.B0
  | succ l ih => exact (ih (by omega)).trans (hP.Bmono l (by omega))

lemma CascParams.incr {A B κ : ℕ → ℝ} (hP : CascParams r A B κ) :
    (∀ l ≤ r, 0 ≤ A l - prevV A l) ∧ (∀ l ≤ r, 0 ≤ B l - prevV B l) ∧
      ∀ l ≤ r, 0 ≤ A l * B l - prevV (fun l => A l * B l) l := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩ <;> rcases l with _ | l
  · simpa [prevV] using hP.A0
  · simpa [prevV] using hP.Amono l (by omega)
  · simpa [prevV] using hP.B0
  · simpa [prevV] using hP.Bmono l (by omega)
  · simpa [prevV] using mul_nonneg hP.A0 hP.B0
  · simp only [prevV, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, sub_nonneg]
    exact mul_le_mul (hP.Amono l (by omega)) (hP.Bmono l (by omega)) (hP.B_nonneg l (by omega))
      (hP.A_nonneg (l + 1) hl)

lemma frob_self_shell {R : Mat p 1} (h : OnShell (p : ℝ) (sc 1) R) : frob R R = p := by
  have := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sc, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at this
  simp only [frob, Fin.sum_univ_one]
  exact this

/-- **`thm:hierid`** (hierarchical identity). For finite `I_L`, `I_R`, admissible `(A, B, κ)`, `β > 0` and
`λ > κ_r`:
`E V₁ = 𝒫^sh_r(A,B,κ) + (λn/2) ∫₀¹ E⟨(Γ_L¹² − A(α¹∧α²))(Γ_R¹² − B(α¹∧α²))⟩_t dt + rem`,
`|rem| ≤ 2(log|I_L|/β + log|I_R|/λ)`. -/
theorem thm_hierid {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {qL : ℝ} (hS : HierSetting Lf Rf qL)
    (f : Mat n 1 → Fin M → ℝ) {A B κ : ℕ → ℝ} (hP : CascParams r A B κ) {β lam : ℝ} (hβ : 0 < β)
    (hlam : κ r < lam) :
    ∃ rem, |rem| ≤ 2 * (log (Fintype.card IL) / β + log M / lam) ∧
      EV1h Lf Rf f = Psh r (Set.range Lf) Rf f A B κ +
        lam * n / 2 * (∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (linProf A B) t
          (hierBracket Lf Rf A B)) + rem := by
  have hn := hS.hn
  have hp := hS.hp
  have hκ := hP.kappa_pos
  have hlam0 : 0 < lam := lt_trans (hκ r hP.hr le_rfl) hlam
  obtain ⟨hA, hB, hAB⟩ := hP.incr
  have hPb : ∀ x y : IL × Fin M, x.2 = y.2 → hierBracket Lf Rf A B r x y = 0 := fun x y hxy => by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    simp only [hierBracket, ← hxy, frob_self_shell (hS.hR x.2), hP.Br, div_self hp', sub_self, mul_zero]
  set m := lam / β
  have hm : 0 < m := div_pos hlam0 hβ
  have hbm : β * m = lam := by simp only [m]; field_simp
  have hdiff := GT_diff (Lf := Lf) (Rf := Rf) (f := f) hn hp hβ.ne' hκ hlam0.ne' hA hB hAB hPb
  have hpi := GT_pi_div_two (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ.ne' hm.ne' hκ
  have h0 := abs_GT_zero_sub (Lf := Lf) (Rf := Rf) (f := f) (A := A) (B := B) hβ hlam0 hκ
  -- the `X` endpoint
  set H : Matrix (Fin n) (Fin p) ℝ → IL × Fin M → ℝ := fun X x => uX Lf Rf X x + f (Lf x.1) x.2
  have hHc : Continuous H := continuous_pi fun x => (continuous_uX x).add continuous_const
  have hVc : Continuous fun X => Vmm (H X) :=
    continuous_of_abs_sub_le (g := fun X X0 => ∑ y, |uX Lf Rf (X - X0) y|)
      (fun X0 => continuous_finsetSum _ fun y _ =>
        ((continuous_uX (Lf := Lf) (Rf := Rf) y).comp (continuous_id.sub continuous_const)).abs)
      (fun X0 => by simp only [sub_self, uX_zero (Lf := Lf) (Rf := Rf), abs_zero, sum_const_zero])
      fun X X0 => (abs_Vmm_sub_le _ _).trans (le_of_eq (sum_congr rfl fun y _ => by
        simp only [H, add_sub_add_right_eq_sub, uX_sub]))
  have hVi : Integrable (fun X => Vmm (H X)) (Xlaw n p) := by
    refine integrable_Xlaw_of_le hVc (C := cU Lf Rf) (D := |Vmm (H 0)|) fun X => ?_
    have h1 := abs_Vmm_sub_le (H X) (H 0)
    have h2 : ∑ x, |H X x - H 0 x| = ∑ x, |uX Lf Rf X x| := sum_congr rfl fun y _ => by
      simp only [H, add_sub_add_right_eq_sub, uX_sub, sub_zero]
    have h3 := sum_abs_uX_le (Lf := Lf) (Rf := Rf) X
    have h4 := abs_sub_abs_le_abs_sub (Vmm (H X)) (Vmm (H 0))
    linarith
  have hE := expect_Fnest_bounds (IL := IL) (IR := Fin M) (μ := Xlaw n p) hβ hm hHc.aestronglyMeasurable hVi
  rw [hbm, Fintype.card_fin] at hE
  have hEV : EV1h Lf Rf f = ∫ X, Vmm (H X) ∂Xlaw n p := rfl
  -- the quadratic term
  have hK : (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * (A j * B j - prevV (fun l => A l * B l) j))) ^ 2 =
      (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (A l * B l - A (l - 1) * B (l - 1)) := by
    have hI : Ioc 0 r = Icc 1 r := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    rw [hI, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (hAB j (mem_Icc.1 hj).2))]
    simp only [prevV, show j ≠ 0 by omega, if_false]
    ring
  have hL : 0 ≤ log (Fintype.card IL) / β := div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hβ.le
  have hM : 0 ≤ log M / lam := div_nonneg (log_nonneg (Nat.one_le_cast.2 (NeZero.pos M))) hlam0.le
  refine ⟨EV1h Lf Rf f - Psh r (Set.range Lf) Rf f A B κ - lam * n / 2 * (∫ t in (0 : ℝ)..1,
    hierPair (r := r) Lf Rf f κ β lam (linProf A B) t (hierBracket Lf Rf A B)), ?_, by ring⟩
  rw [Psh, ← hK, ← hdiff, hEV]
  have h0' := abs_le.1 h0
  rw [abs_le]
  constructor <;> nlinarith [hE.1, hE.2, h0'.1, h0'.2, hpi]

/-- **`cor:hierub`** (conditional glassy upper bound). If the integrand of `thm:hierid` is `≤ 0` for a.e. `t`, then
`E V₁ ≤ 𝒫^sh_r(A,B,κ) + 2(log|I_L|/β + log|I_R|/λ)`. -/
theorem cor_hierub {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {qL : ℝ} (hS : HierSetting Lf Rf qL)
    (f : Mat n 1 → Fin M → ℝ) {A B κ : ℕ → ℝ} (hP : CascParams r A B κ) {β lam : ℝ} (hβ : 0 < β)
    (hlam : κ r < lam)
    (hneg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      hierPair (r := r) Lf Rf f κ β lam (linProf A B) t (hierBracket Lf Rf A B) ≤ 0) :
    EV1h Lf Rf f ≤ Psh r (Set.range Lf) Rf f A B κ + 2 * (log (Fintype.card IL) / β + log M / lam) := by
  obtain ⟨rem, hrem, heq⟩ := thm_hierid hS f hP hβ hlam
  have hint : ∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (linProf A B) t (hierBracket Lf Rf A B) ≤ 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact integral_nonpos_of_ae hneg
  have hκ := hP.kappa_pos
  have hlam0 : 0 < lam := lt_trans (hκ r hP.hr le_rfl) hlam
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : lam * n / 2 * (∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (linProf A B) t
      (hierBracket Lf Rf A B)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hint
  rw [heq]
  linarith [(abs_le.1 hrem).2]

end Final

end GaussianComparison.Limit
