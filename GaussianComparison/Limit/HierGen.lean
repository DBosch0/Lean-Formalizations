/-
Paper III, `sec:hier` / `app:adaptive`: the derivative identity behind `thm:hierid`, for arbitrary coefficients.

`Limit/HierId.lean` differentiates along the curve `θ ↦ (sin θ, phiT θ)`. Here the field at a leaf is
`σ u_X + f + Lin φ ξ` for any `σ ∈ ℝ` and any coefficients `φ`, and its derivative along a direction
`(τ, ψ)` is `Σ_y w_y (τ u_X(y) + Lin ψ ξ y)`. The identity `integral_DXg` expresses `E_X` of the derivative of
`E T₀` as `C λ E_X cascPair(P)`, given the kernel identity
`Σ_{l ≤ j} Σ_e ψ_l(e)(y) φ_l(e)(z) + στ/p (L_y·L_z)(R_y·R_z) = C P_j(y,z)`.
This is used for the adaptive interpolation (`prop:hierad`, `Limit/HierAd.lean`).
-/
import GaussianComparison.Limit.HierId

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

variable {n p r : ℕ}

/-- **Local differentiation of `E T₀`**: as `hasDerivAt_integral_Trec`, with the hypotheses on an open set. -/
theorem hasDerivAt_integral_Trec_loc {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {U : Set ℝ} (hU : IsOpen U) {leaf D : ℝ → HPath n p r → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hlip : ∀ θ ∈ U, LipP K (leaf θ)) (hder : ∀ θ ∈ U, ∀ ξ, HasDerivAt (fun θ => leaf θ ξ) (D θ ξ) θ)
    (hDm : ∀ θ ∈ U, Measurable (D θ)) (hDb : ∀ θ ∈ U, ∀ ξ, |D θ ξ| ≤ a + b * pn ξ) {θ0 : ℝ} (hθ0 : θ0 ∈ U) :
    HasDerivAt (fun θ => ∫ ξ, Trec κ (leaf θ) r ξ ∂pathGauss n p r)
      (∫ ξ, Wavg κ (leaf θ0) (D θ0) r ξ ∂pathGauss n p r) θ0 := by
  have hT := Trec_hasDerivAt hK hκ hU (leaf := leaf) (D := D) hb hlip hder hDm hDb r le_rfl
  have hbd : Integrable (fun ξ : HPath n p r => a + b * tiltS (n := n) (p := p) (r := r) κ K r + b * pn ξ)
      (pathGauss n p r) := (integrable_const _).add (integrable_pn.const_mul b)
  have hUn : U ∈ 𝓝 θ0 := hU.mem_nhds hθ0
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := pathGauss n p r) (x₀ := θ0)
    (F := fun θ ξ => Trec κ (leaf θ) r ξ) (F' := fun θ ξ => Wavg κ (leaf θ) (D θ) r ξ)
    (bound := fun ξ => a + b * tiltS (n := n) (p := p) (r := r) κ K r + b * pn ξ) hUn
    (Filter.eventually_of_mem hUn fun θ hθ =>
      ((Trec_lip hK hκ (hlip θ hθ) r le_rfl).continuous hK).aestronglyMeasurable)
    ((Trec_lip hK hκ (hlip θ0 hθ0) r le_rfl).integrable hK)
    (Wavg_growth hK hκ (hlip θ0 hθ0) (hDm θ0 hθ0) hb (hDb θ0 hθ0) r le_rfl).1.aestronglyMeasurable
    (Eventually.of_forall fun ξ θ hθ => by
      rw [Real.norm_eq_abs]; exact (Wavg_growth hK hκ (hlip θ hθ) (hDm θ hθ) hb (hDb θ hθ) r le_rfl).2 ξ) hbd
    (Eventually.of_forall fun ξ θ hθ => hT.2.2 θ hθ ξ)).2

variable {IL : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL] {M : ℕ} [NeZero M]

/-! ### Generic leaves -/

section Gen

variable (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (β m : ℝ) (κ : ℕ → ℝ)

/-- The base field `σ u_X + f`. -/
def baseG (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : IL × Fin M → ℝ :=
  fun x => σ * uX Lf Rf X x + f (Lf x.1) x.2

/-- The leaf `F(σ u_X + f + Lin φ ξ)`. -/
def leafG (σ : ℝ) (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (ξ : HPath n p r) : ℝ :=
  Fnest β m (baseG Lf Rf f σ X + Lin φ ξ)

/-- The derivative of the leaf in the direction `(τ, ψ)`. -/
def DTg (σ τ : ℝ) (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (ξ : HPath n p r) : ℝ :=
  ∑ y, wt β m (baseG Lf Rf f σ X + Lin φ ξ) y * (τ * uX Lf Rf X y + Lin ψ ξ y)

/-- `E_ξ T₀`. -/
def FXg (σ : ℝ) (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, Trec κ (leafG Lf Rf f β m σ φ X) r ξ ∂pathGauss n p r

/-- The derivative of `E_ξ T₀` in the direction `(τ, ψ)`. -/
def DXg (σ τ : ℝ) (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, Wavg κ (leafG Lf Rf f β m σ φ X) (DTg Lf Rf f β m σ τ φ ψ X) r ξ ∂pathGauss n p r

/-- `φ + s ψ`. -/
def linC (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (s : ℝ) :
    Fin (r + 1) → DNoise n p → IL × Fin M → ℝ := fun l e x => φ l e x + s * ψ l e x

end Gen

variable {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {f : Mat n 1 → Fin M → ℝ} {β m : ℝ} {κ : ℕ → ℝ}

omit [Nonempty IL] [NeZero M] in
lemma Lin_linC (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (s : ℝ) (ξ : HPath n p r) :
    Lin (linC φ ψ s) ξ = Lin φ ξ + s • Lin ψ ξ := by
  funext x
  simp only [Lin, linC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => sum_congr rfl fun e _ => by ring

omit [Nonempty IL] [NeZero M] in
lemma Kof_linC_le (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (s : ℝ) :
    Kof (linC φ ψ s) ≤ Kof φ + |s| * Kof ψ := by
  unfold Kof linC
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  refine (abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [abs_mul]

lemma leafG_lip (hβ : β ≠ 0) (hm : m ≠ 0) (σ : ℝ) (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : LipP (Kof φ) (leafG (r := r) Lf Rf f β m σ φ X) :=
  Fnest_Lin_lip hβ hm _ _

omit [Nonempty IL] [NeZero M] in
lemma continuous_baseG (σ : ℝ) : Continuous fun X : Matrix (Fin n) (Fin p) ℝ => baseG Lf Rf f σ X :=
  continuous_pi fun y => (continuous_const.mul (continuous_uX y)).add continuous_const

lemma measurable_DTg (σ τ : ℝ) (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Measurable (DTg (r := r) Lf Rf f β m σ τ φ ψ X) := by
  unfold DTg
  refine Finset.measurable_sum _ fun y _ => (measurable_wt_Lin _ _ y).mul ?_
  exact measurable_const.add ((continuous_apply y).comp (continuous_Lin _)).measurable

lemma abs_DTg_le (σ τ : ℝ) (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) :
    |DTg Lf Rf f β m σ τ φ ψ X ξ| ≤ |τ| * ∑ y, |uX Lf Rf X y| + Kof ψ * pn ξ := by
  unfold DTg
  refine (abs_sum_wt_mul_le _ _).trans ?_
  calc ∑ y, |τ * uX Lf Rf X y + Lin ψ ξ y|
      ≤ ∑ y, (|τ| * |uX Lf Rf X y| + |Lin ψ ξ y|) := sum_le_sum fun y _ => by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl); rw [abs_mul]
    _ = |τ| * ∑ y, |uX Lf Rf X y| + ∑ y, |Lin ψ ξ y| := by rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add le_rfl (sum_abs_Lin_le _ ξ)

/-- The derivative of the leaf along a curve. -/
lemma hasDerivAt_leafG_curve (hβ : β ≠ 0) (hm : m ≠ 0) {σc : ℝ → ℝ}
    {φc : ℝ → Fin (r + 1) → DNoise n p → IL × Fin M → ℝ} {τ0 : ℝ} {ψ0 : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ}
    {θ : ℝ} (hσ : HasDerivAt σc τ0 θ) (hφ : ∀ l e x, HasDerivAt (fun θ => φc θ l e x) (ψ0 l e x) θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) :
    HasDerivAt (fun θ => leafG Lf Rf f β m (σc θ) (φc θ) X ξ) (DTg Lf Rf f β m (σc θ) τ0 (φc θ) ψ0 X ξ) θ := by
  refine hasDerivAt_Fnest_curve hβ hm (hasDerivAt_pi.2 fun x => ?_)
  simp only [baseG, Pi.add_apply, Lin]
  have h1 : HasDerivAt (fun θ => σc θ * uX Lf Rf X x + f (Lf x.1) x.2) (τ0 * uX Lf Rf X x) θ :=
    (hσ.mul_const _).add_const _
  have h2 : HasDerivAt (fun θ => ∑ l, ∑ e, φc θ l e x * ξ l e) (∑ l, ∑ e, ψ0 l e x * ξ l e) θ :=
    HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun e _ => (hφ l e x).mul_const _
  exact h1.add h2

/-- `E_ξ T₀` is differentiable along a curve, on an open set where the curve is controlled. -/
lemma hasDerivAt_FXg_curve (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {U : Set ℝ}
    (hU : IsOpen U) {σc τc : ℝ → ℝ} {φc ψc : ℝ → Fin (r + 1) → DNoise n p → IL × Fin M → ℝ} {K T K' : ℝ}
    (hσ : ∀ θ ∈ U, HasDerivAt σc (τc θ) θ)
    (hφ : ∀ θ ∈ U, ∀ l e x, HasDerivAt (fun θ => φc θ l e x) (ψc θ l e x) θ)
    (hK : ∀ θ ∈ U, Kof (φc θ) ≤ K) (hT : ∀ θ ∈ U, |τc θ| ≤ T) (hK' : ∀ θ ∈ U, Kof (ψc θ) ≤ K')
    (X : Matrix (Fin n) (Fin p) ℝ) {θ0 : ℝ} (hθ0 : θ0 ∈ U) :
    HasDerivAt (fun θ => FXg (r := r) Lf Rf f β m κ (σc θ) (φc θ) X)
      (DXg Lf Rf f β m κ (σc θ0) (τc θ0) (φc θ0) (ψc θ0) X) θ0 := by
  have hK0 : 0 ≤ K := (Kof_nonneg _).trans (hK θ0 hθ0)
  have hK'0 : 0 ≤ K' := (Kof_nonneg _).trans (hK' θ0 hθ0)
  refine hasDerivAt_integral_Trec_loc hK0 hκ hU (a := T * ∑ y, |uX Lf Rf X y|) hK'0
    (fun θ hθ => (leafG_lip hβ hm _ _ X).mono (hK θ hθ))
    (fun θ hθ ξ => hasDerivAt_leafG_curve hβ hm (hσ θ hθ) (hφ θ hθ) X ξ)
    (fun θ _ => measurable_DTg _ _ _ _ X) (fun θ hθ ξ => (abs_DTg_le _ _ _ _ X ξ).trans ?_) hθ0
  exact add_le_add (mul_le_mul_of_nonneg_right (hT θ hθ) (sum_nonneg fun _ _ => abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hK' θ hθ) (pn_nonneg ξ))

/-- Along the line `s ↦ (σ + sτ, φ + sψ)`. -/
lemma hasDerivAt_FXg_line (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ τ : ℝ)
    (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (s0 : ℝ) :
    HasDerivAt (fun s => FXg (r := r) Lf Rf f β m κ (σ + s * τ) (linC φ ψ s) X)
      (DXg Lf Rf f β m κ (σ + s0 * τ) τ (linC φ ψ s0) ψ X) s0 := by
  refine hasDerivAt_FXg_curve (U := Set.Ioo (s0 - 1) (s0 + 1)) (K := Kof φ + (|s0| + 1) * Kof ψ)
    (T := |τ|) (K' := Kof ψ) hβ hm hκ isOpen_Ioo (fun s _ => ?_) (fun s _ l e x => ?_) (fun s hs => ?_)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) X ⟨by linarith, by linarith⟩
  · simpa using ((hasDerivAt_id s).mul_const τ).const_add σ
  · simp only [linC]
    simpa using ((hasDerivAt_id s).mul_const (ψ l e x)).const_add (φ l e x)
  · refine (Kof_linC_le φ ψ s).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Kof_nonneg ψ)))
    have := abs_sub_abs_le_abs_sub s s0
    have : |s - s0| < 1 := abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    linarith

omit [Nonempty IL] [NeZero M] in
lemma linC_zero (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) : linC φ ψ 0 = φ := by
  funext l e x; simp [linC]

lemma abs_DXg_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ τ : ℝ)
    (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    |DXg (r := r) Lf Rf f β m κ σ τ φ ψ X| ≤ |τ| * ∑ y, |uX Lf Rf X y| +
      Kof ψ * tiltS (n := n) (p := p) (r := r) κ (Kof φ) r + Kof ψ * ∫ ξ, pn ξ ∂pathGauss n p r :=
  abs_integral_Wavg_le (Kof_nonneg φ) hκ (Kof_nonneg ψ) (leafG_lip hβ hm σ φ X)
    (measurable_DTg _ _ _ _ X) (fun ξ => abs_DTg_le _ _ _ _ X ξ)

lemma abs_FXg_sub_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X X' : Matrix (Fin n) (Fin p) ℝ) :
    |FXg (r := r) Lf Rf f β m κ σ φ X - FXg (r := r) Lf Rf f β m κ σ φ X'| ≤
      |σ| * ∑ y, |uX Lf Rf (X - X') y| := by
  have hK := Kof_nonneg φ
  have hpt : ∀ ξ, |Trec κ (leafG (r := r) Lf Rf f β m σ φ X) r ξ - Trec κ (leafG Lf Rf f β m σ φ X') r ξ| ≤
      |σ| * ∑ y, |uX Lf Rf (X - X') y| := fun ξ => by
    refine Trec_abs_sub_le hK hκ (leafG_lip hβ hm σ φ X) (leafG_lip hβ hm σ φ X') (fun ξ => ?_) le_rfl ξ
    refine (Fnest_lip hβ hm _ _).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [Pi.add_apply, baseG, add_sub_add_right_eq_sub, ← mul_sub, uX_sub, abs_mul]
  unfold FXg
  rw [← integral_sub ((Trec_lip hK hκ (leafG_lip hβ hm σ φ X) r le_rfl).integrable hK)
    ((Trec_lip hK hκ (leafG_lip hβ hm σ φ X') r le_rfl).integrable hK)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := pathGauss n p r)
    (|σ| * ∑ y, |uX Lf Rf (X - X') y|)) (Eventually.of_forall fun ξ => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact hpt ξ
  · simp

lemma continuous_FXg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) : Continuous (FXg (r := r) Lf Rf f β m κ σ φ) :=
  continuous_of_abs_sub_le (g := fun X X0 => |σ| * ∑ y, |uX Lf Rf (X - X0) y|)
    (fun X0 => continuous_const.mul (continuous_finsetSum _ fun y _ =>
      ((continuous_uX (Lf := Lf) (Rf := Rf) y).comp (continuous_id.sub continuous_const)).abs))
    (fun X0 => by simp only [sub_self, uX_zero (Lf := Lf) (Rf := Rf), abs_zero, sum_const_zero, mul_zero])
    (abs_FXg_sub_le hβ hm hκ σ φ)

lemma integrable_FXg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) :
    Integrable (FXg (r := r) Lf Rf f β m κ σ φ) (Xlaw n p) := by
  refine ((integrable_const |FXg (r := r) Lf Rf f β m κ σ φ 0|).add
    ((integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).const_mul |σ|)).mono'
    (continuous_FXg hβ hm hκ σ φ).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  have := abs_FXg_sub_le (Lf := Lf) (Rf := Rf) (f := f) hβ hm hκ σ φ X 0
  rw [sub_zero] at this
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have := abs_sub_abs_le_abs_sub (FXg (r := r) Lf Rf f β m κ σ φ X) (FXg (r := r) Lf Rf f β m κ σ φ 0)
  linarith

lemma measurable_DXg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ τ : ℝ)
    (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) :
    Measurable (DXg (r := r) Lf Rf f β m κ σ τ φ ψ) := by
  have := measurable_of_hasDerivAt_param (F := fun s X => FXg (r := r) Lf Rf f β m κ (σ + s * τ) (linC φ ψ s) X)
    (fun s => continuous_FXg hβ hm hκ _ _) 0 (fun X => hasDerivAt_FXg_line hβ hm hκ σ τ φ ψ X 0)
  simpa [linC_zero] using this

lemma integrable_DXg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ τ : ℝ)
    (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) :
    Integrable (DXg (r := r) Lf Rf f β m κ σ τ φ ψ) (Xlaw n p) := by
  refine (((integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).const_mul |τ|).add (integrable_const
    (Kof ψ * tiltS (n := n) (p := p) (r := r) κ (Kof φ) r + Kof ψ * ∫ ξ, pn ξ ∂pathGauss n p r))).mono'
    (measurable_DXg hβ hm hκ σ τ φ ψ).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_DXg_le hβ hm hκ σ τ φ ψ X).trans_eq (by simp only [Pi.add_apply]; ring)

/-! ### Integration by parts in `X` -/

section XIBP

variable (Lf Rf f β m κ) in
/-- `Φ_x(X) = E_ξ[Π w(x)]`. -/
def PhiXg (σ : ℝ) (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, PiF β m (baseG Lf Rf f σ X) φ κ ξ * wt β m (baseG Lf Rf f σ X + Lin φ ξ) x ∂pathGauss n p r

variable (Lf Rf) in
/-- The direction of `∂/∂X_ij` in the base field. -/
def dXg (σ : ℝ) (i : Fin n) (j : Fin p) : IL × Fin M → ℝ := fun y => σ * (Lf y.1 i 0 * Rf y.2 j 0)

variable (Lf Rf f β m κ) in
/-- `∂_{ij}Φ_x(X)`. -/
def PhiXdg (σ : ℝ) (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M) (i : Fin n) (j : Fin p)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, PiF β m (baseG Lf Rf f σ X) φ κ ξ *
    (∑ y, dw β m (baseG Lf Rf f σ X + Lin φ ξ) x y * dXg Lf Rf σ i j y +
      wt β m (baseG Lf Rf f σ X + Lin φ ξ) x * dlogB β m (baseG Lf Rf f σ X) φ κ (dXg Lf Rf σ i j) ξ)
    ∂pathGauss n p r

omit [Nonempty IL] [NeZero M] in
lemma baseG_shift (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) (s : ℝ) :
    baseG Lf Rf f σ (X + s • Matrix.single i j (1 : ℝ)) = baseG Lf Rf f σ X + s • dXg Lf Rf σ i j := by
  funext y
  simp only [baseG, dXg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uX_eq, Matrix.add_apply, Matrix.smul_apply,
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

lemma continuous_Trec_leafG (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) {k : ℕ} (hk : k ≤ r) (ξ : HPath n p r) :
    Continuous fun X => Trec κ (leafG (r := r) Lf Rf f β m σ φ X) k ξ := by
  have hK := Kof_nonneg φ
  refine continuous_of_abs_sub_le (g := fun X X0 => |σ| * ∑ y, |uX Lf Rf (X - X0) y|)
    (fun X0 => continuous_const.mul (continuous_finsetSum _ fun y _ =>
      ((continuous_uX (Lf := Lf) (Rf := Rf) y).comp (continuous_id.sub continuous_const)).abs))
    (fun X0 => by simp only [sub_self, uX_zero (Lf := Lf) (Rf := Rf), abs_zero, sum_const_zero, mul_zero])
    fun X X0 => ?_
  refine Trec_abs_sub_le hK hκ (leafG_lip hβ hm σ φ X) (leafG_lip hβ hm σ φ X0) (fun ξ => ?_) hk ξ
  refine (Fnest_lip hβ hm _ _).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, baseG, add_sub_add_right_eq_sub, ← mul_sub, uX_sub, abs_mul]

lemma continuous_PiF_Xg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (ξ : HPath n p r) :
    Continuous fun X => PiF β m (baseG Lf Rf f σ X) φ κ ξ := by
  simp only [PiF, prod_Wl_eq]
  refine continuous_exp.comp (continuous_finsetSum _ fun k hk => ?_)
  have hk' : k ≤ r := by simp at hk; omega
  exact (continuous_const.mul (continuous_Trec_leafG (f := f) hβ hm hκ σ φ (by omega) ξ)).add
    (continuous_const.mul (continuous_Trec_leafG (f := f) hβ hm hκ σ φ (by omega) ξ))

lemma hasDerivAt_PhiXg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ)
    (x : IL × Fin M) (i : Fin n) (j : Fin p) (X : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => PhiXg (r := r) Lf Rf f β m κ σ φ x (X + s • Matrix.single i j (1 : ℝ)))
      (PhiXdg (r := r) Lf Rf f β m κ σ φ x i j (X + s • Matrix.single i j (1 : ℝ))) s := by
  set d := dXg Lf Rf σ i j
  set b0 := baseG Lf Rf f σ X
  set Cb : ℝ := 2 * |m * β| + 2 * |β|
  set Cd : ℝ := Cb * ∑ y, |d y| + ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |d y|)
  simp only [PhiXg, PhiXdg, baseG_shift]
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

lemma continuous_PhiXg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M) :
    Continuous (PhiXg (r := r) Lf Rf f β m κ σ φ x) := by
  refine continuous_of_dominated (bound := fun ξ => 1 * (CPi (n := n) (p := p) (r := r) κ (Kof φ) *
      exp (cPi (r := r) κ (Kof φ) * pn ξ))) (fun X => ?_) (fun X => Eventually.of_forall fun ξ => ?_)
    (integrable_PiF_bound φ 1) (Eventually.of_forall fun ξ => ?_)
  · exact ((ExpB.PiF hβ hm _ φ hκ).1.mul (measurable_wt_Lin _ φ x)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _), one_mul]
    exact mul_le_of_le_one_right (PiF_pos _ _ _ _).le (wt_le_one _ _) |>.trans (PiF_le hβ hm _ φ hκ ξ)
  · exact (continuous_PiF_Xg hβ hm hκ σ φ ξ).mul ((continuous_wt x).comp ((continuous_baseG σ).add continuous_const))

lemma abs_PhiXg_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M) (X : Matrix (Fin n) (Fin p) ℝ) :
    |PhiXg (r := r) Lf Rf f β m κ σ φ x X| ≤ ∫ ξ, 1 * (CPi (n := n) (p := p) (r := r) κ
      (Kof φ) * exp (cPi (r := r) κ (Kof φ) * pn ξ)) ∂pathGauss n p r := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_PiF_bound _ 1) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _), one_mul]
  exact mul_le_of_le_one_right (PiF_pos _ _ _ _).le (wt_le_one _ _) |>.trans (PiF_le hβ hm _ _ hκ ξ)

lemma abs_PhiXdg_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M)
    (i : Fin n) (j : Fin p) (X : Matrix (Fin n) (Fin p) ℝ) :
    |PhiXdg (r := r) Lf Rf f β m κ σ φ x i j X| ≤
      ∫ ξ, ((2 * |m * β| + 2 * |β|) * ∑ y, |dXg Lf Rf σ i j y| +
        ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |dXg Lf Rf σ i j y|)) * (CPi (n := n) (p := p) (r := r) κ
      (Kof φ) * exp (cPi (r := r) κ (Kof φ) * pn ξ)) ∂pathGauss n p r := by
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

lemma Xibp_PhiXg (hp : 0 < p) (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M) (i : Fin n) (j : Fin p) :
    ∫ X, X i j * PhiXg (r := r) Lf Rf f β m κ σ φ x X ∂Xlaw n p =
      (p : ℝ)⁻¹ * ∫ X, PhiXdg (r := r) Lf Rf f β m κ σ φ x i j X ∂Xlaw n p := by
  have hd := hasDerivAt_PhiXg (Lf := Lf) (Rf := Rf) (f := f) hβ hm hκ σ φ x i j
  refine Xlaw_ibp hp i j (continuous_PhiXg hβ hm hκ σ φ x).measurable ?_ (abs_PhiXg_le hβ hm hκ σ φ x)
    (abs_PhiXdg_le hβ hm hκ σ φ x i j) hd
  refine measurable_of_hasDerivAt_param (F := fun s X => PhiXg (r := r) Lf Rf f β m κ σ φ x
    (X + s • Matrix.single i j (1 : ℝ))) (fun s => (continuous_PhiXg hβ hm hκ σ φ x).comp
    (continuous_id.add continuous_const)) 0 (fun X => ?_)
  have := hd X 0
  simpa using this

lemma measurable_PhiXdg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M) (i : Fin n) (j : Fin p) :
    Measurable (PhiXdg (r := r) Lf Rf f β m κ σ φ x i j) := by
  have hd := hasDerivAt_PhiXg (Lf := Lf) (Rf := Rf) (f := f) hβ hm hκ σ φ x i j
  refine measurable_of_hasDerivAt_param (F := fun s X => PhiXg (r := r) Lf Rf f β m κ σ φ x
    (X + s • Matrix.single i j (1 : ℝ))) (fun s => (continuous_PhiXg hβ hm hκ σ φ x).comp
    (continuous_id.add continuous_const)) 0 (fun X => ?_)
  have := hd X 0
  simpa using this

lemma integrable_PhiXdg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M) (i : Fin n) (j : Fin p) :
    Integrable (PhiXdg (r := r) Lf Rf f β m κ σ φ x i j) (Xlaw n p) :=
  (integrable_const _).mono' (measurable_PhiXdg hβ hm hκ σ φ x i j).aestronglyMeasurable
    (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact abs_PhiXdg_le hβ hm hκ σ φ x i j X)

lemma integrable_coord_PhiXg (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (x : IL × Fin M) (i : Fin n) (j : Fin p) :
    Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => X i j * PhiXg (r := r) Lf Rf f β m κ σ φ x X) (Xlaw n p) := by
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  refine integrable_Xlaw_of_le (hcont.mul (continuous_PhiXg hβ hm hκ σ φ x))
    (C := ∫ ξ, 1 * (CPi (n := n) (p := p) (r := r) κ (Kof φ) *
      exp (cPi (r := r) κ (Kof φ) * pn ξ)) ∂pathGauss n p r) (D := 0) fun X => ?_
  rw [abs_mul, add_zero, mul_comm]
  have hb := abs_PhiXg_le (Lf := Lf) (Rf := Rf) (f := f) hβ hm hκ σ φ x X
  exact mul_le_mul hb (abs_coord_le_sum X i j) (abs_nonneg _) ((abs_nonneg _).trans hb)

end XIBP

/-! ### The derivative identity at fixed `X` -/

lemma ExpB_DTg (σ τ : ℝ) (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    ExpB (DTg (r := r) Lf Rf f β m σ τ φ ψ X) := by
  refine ExpB.of_le (measurable_DTg σ τ φ ψ X) (C := |τ| * ∑ y, |uX Lf Rf X y| + Kof ψ) (c := 1)
    fun ξ => (abs_DTg_le σ τ φ ψ X ξ).trans ?_
  have h0 : 0 ≤ |τ| * ∑ y, |uX Lf Rf X y| := mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hK := Kof_nonneg ψ
  have h1 : pn ξ ≤ exp (pn ξ) := by linarith [add_one_le_exp (pn ξ)]
  have h2 : 1 ≤ exp (pn ξ) := one_le_exp (pn_nonneg ξ)
  rw [one_mul]
  nlinarith

lemma DXg_split (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ τ : ℝ)
    (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    DXg (r := r) Lf Rf f β m κ σ τ φ ψ X = τ * ∑ y, uX Lf Rf X y * PhiXg (r := r) Lf Rf f β m κ σ φ y X +
      ∫ ξ, PiF β m (baseG Lf Rf f σ X) φ κ ξ *
        ∑ y, wt β m (baseG Lf Rf f σ X + Lin φ ξ) y * Lin ψ ξ y ∂pathGauss n p r := by
  set b := baseG Lf Rf f σ X
  have hPi := ExpB.PiF hβ hm b φ hκ
  have hwt : ∀ y, ExpB fun ξ : HPath n p r => wt β m (b + Lin φ ξ) y := fun y =>
    ExpB.of_bounded (measurable_wt_Lin b φ y) (fun ξ => abs_wt_le _ y)
  unfold DXg
  rw [← integral_Pi_eq (Kof_nonneg φ) hκ (leafG_lip hβ hm σ φ X) (ExpB_DTg σ τ φ ψ X)]
  have hpt : ∀ ξ, (∏ l ∈ Icc 1 r, Wl κ (leafG (r := r) Lf Rf f β m σ φ X) l ξ) * DTg Lf Rf f β m σ τ φ ψ X ξ =
      ∑ y, (τ * uX Lf Rf X y) * (PiF β m b φ κ ξ * wt β m (b + Lin φ ξ) y) +
        PiF β m b φ κ ξ * ∑ y, wt β m (b + Lin φ ξ) y * Lin ψ ξ y := fun ξ => by
    change PiF β m b φ κ ξ * DTg Lf Rf f β m σ τ φ ψ X ξ = _
    simp only [DTg, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  simp only [hpt]
  have hI1 : Integrable (fun ξ => ∑ y, (τ * uX Lf Rf X y) * (PiF β m b φ κ ξ * wt β m (b + Lin φ ξ) y))
      (pathGauss n p r) :=
    integrable_finsetSum _ fun y _ => ((hPi.mul (hwt y)).integrable).const_mul _
  have hI2 : Integrable (fun ξ => PiF β m b φ κ ξ * ∑ y, wt β m (b + Lin φ ξ) y * Lin ψ ξ y)
      (pathGauss n p r) := by
    have : ∀ ξ, PiF β m b φ κ ξ * ∑ y, wt β m (b + Lin φ ξ) y * Lin ψ ξ y =
        ∑ y, ∑ l, ∑ e, ψ l e y * (ξ l e * (PiF β m b φ κ ξ * wt β m (b + Lin φ ξ) y)) :=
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
  simp only [PhiXg]
  ring

variable (Lf Rf) in
/-- The coefficients of the `X` directions after integration by parts. -/
def cXg (τ : ℝ) (q : Fin n × Fin p) (y : IL × Fin M) : ℝ := τ / p * (Lf y.1 q.1 0 * Rf y.2 q.2 0)

lemma Bpart_eq_g (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (σ τ : ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    ∑ y, ∑ q : Fin n × Fin p, cXg Lf Rf τ q y * PhiXdg (r := r) Lf Rf f β m κ σ φ y q.1 q.2 X =
      ∫ ξ, PiF β m (baseG Lf Rf f σ X) φ κ ξ *
        ∑ y, ∑ q ∈ (univ : Finset (Fin n × Fin p)), cXg Lf Rf τ q y *
          (∑ z, dw β m (baseG Lf Rf f σ X + Lin φ ξ) y z * dXg Lf Rf σ q.1 q.2 z +
            wt β m (baseG Lf Rf f σ X + Lin φ ξ) y *
              dlogG (baseG Lf Rf f σ X) φ κ β m 0 (dXg Lf Rf σ q.1 q.2) ξ) ∂pathGauss n p r := by
  set b := baseG Lf Rf f σ X
  have hT := fun (y : IL × Fin M) (q : Fin n × Fin p) =>
    integrable_Pi_ibpTerm b φ hβ hm hκ 0 (dXg Lf Rf σ q.1 q.2) y
  have hpt : ∀ ξ, PiF β m b φ κ ξ * ∑ y, ∑ q ∈ (univ : Finset (Fin n × Fin p)), cXg Lf Rf τ q y *
        (∑ z, dw β m (b + Lin φ ξ) y z * dXg Lf Rf σ q.1 q.2 z +
          wt β m (b + Lin φ ξ) y * dlogG b φ κ β m 0 (dXg Lf Rf σ q.1 q.2) ξ) =
      ∑ y, ∑ q : Fin n × Fin p, cXg Lf Rf τ q y * (PiF β m b φ κ ξ *
        (∑ z, dw β m (b + Lin φ ξ) y z * dXg Lf Rf σ q.1 q.2 z +
          wt β m (b + Lin φ ξ) y * dlogG b φ κ β m 0 (dXg Lf Rf σ q.1 q.2) ξ)) := fun ξ => by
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
lemma Kfam_X_g (σ τ : ℝ) (j : ℕ) (y z : IL × Fin M) :
    Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cXg Lf Rf τ q) (fun q => dXg Lf Rf σ q.1 q.2) j y z =
      σ * τ / p * (frob (Lf y.1) (Lf z.1) * frob (Rf y.2) (Rf z.2)) := by
  unfold Kfam cXg dXg
  simp only [Nat.zero_le, ite_true]
  rw [frob_col (Lf y.1), frob_col (Rf y.2), Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_mul_sum, mul_sum]
  simp only [Fin.sum_univ_one, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The derivative identity at fixed `X`**, given the kernel identity. -/
theorem DXg_identity (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {lam : ℝ} (hlam : lam ≠ 0) (hbm : β * m = lam) (σ τ : ℝ) (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ)
    (C : ℝ) (P : ℕ → IL × Fin M → IL × Fin M → ℝ) (hP : ∀ x y : IL × Fin M, x.2 = y.2 → P r x y = 0)
    (hK : ∀ j ≤ r, ∀ y z, Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
      (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) j y z +
      σ * τ / p * (frob (Lf y.1) (Lf z.1) * frob (Rf y.2) (Rf z.2)) = C * P j y z)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    DXg (r := r) Lf Rf f β m κ σ τ φ ψ X = τ * ∑ y, uX Lf Rf X y * PhiXg (r := r) Lf Rf f β m κ σ φ y X -
      ∑ y, ∑ q : Fin n × Fin p, cXg Lf Rf τ q y * PhiXdg (r := r) Lf Rf f β m κ σ φ y q.1 q.2 X +
      C * lam * cascPair (r := r) κ lam
        (fun ξ => Fnest β m (baseG Lf Rf f σ X + Lin φ ξ))
        (fun ξ => wt β m (baseG Lf Rf f σ X + Lin φ ξ)) P := by
  set b := baseG Lf Rf f σ X
  have hPi := ExpB.PiF hβ hm b φ hκ
  have hsplit := DXg_split (Lf := Lf) (Rf := Rf) (f := f) (κ := κ) hβ hm hκ σ τ φ ψ X
  have hpath := path_ibp_sum b φ hβ hm hκ ψ
  have hBp := Bpart_eq_g (Lf := Lf) (Rf := Rf) (f := f) (κ := κ) hβ hm hκ σ τ φ X
  set Fp : HPath n p r → ℝ := fun ξ => ∑ y, ∑ q ∈ (univ : Finset (Fin (r + 1) × DNoise n p)), ψ q.1 q.2 y *
    (∑ z, dw β m (b + Lin φ ξ) y z * φ q.1 q.2 z + wt β m (b + Lin φ ξ) y * dlogG b φ κ β m q.1 (φ q.1 q.2) ξ)
  set Fx : HPath n p r → ℝ := fun ξ => ∑ y, ∑ q ∈ (univ : Finset (Fin n × Fin p)), cXg Lf Rf τ q y *
    (∑ z, dw β m (b + Lin φ ξ) y z * dXg Lf Rf σ q.1 q.2 z +
      wt β m (b + Lin φ ξ) y * dlogG b φ κ β m 0 (dXg Lf Rf σ q.1 q.2) ξ)
  have hEp : ExpB fun ξ => PiF β m b φ κ ξ * Fp ξ := hPi.mul (ExpB.sum _ fun y _ => ExpB.sum _ fun q _ =>
    (ExpB.of_bounded (ibpTerm_bdd b φ hβ hm hκ q.1 (φ q.1 q.2) y).1
      (ibpTerm_bdd b φ hβ hm hκ q.1 (φ q.1 q.2) y).2).const_mul _)
  have hEx : ExpB fun ξ => PiF β m b φ κ ξ * Fx ξ := hPi.mul (ExpB.sum _ fun y _ => ExpB.sum _ fun q _ =>
    (ExpB.of_bounded (ibpTerm_bdd b φ hβ hm hκ 0 (dXg Lf Rf σ q.1 q.2) y).1
      (ibpTerm_bdd b φ hβ hm hκ 0 (dXg Lf Rf σ q.1 q.2) y).2).const_mul _)
  have hK2 : ∀ j ≤ r, ∀ y z, Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
      (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) j y z +
      Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cXg Lf Rf τ q) (fun q => dXg Lf Rf σ q.1 q.2) j y z =
      C * P j y z := fun j hj y z => by
    rw [Kfam_X_g]; exact hK j hj y z
  have hsum : ∀ ξ, PiF β m b φ κ ξ * Fp ξ + PiF β m b φ κ ξ * Fx ξ =
      PiF β m b φ κ ξ * (∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * (C * P r y z) +
        ∑ k ∈ Icc 1 r, -κ k * (V2 b φ κ β m k (fun y z => C * P k y z) ξ -
          V2 b φ κ β m (k - 1) (fun y z => C * P (k - 1) y z) ξ)) := fun ξ => by
    rw [← mul_add]
    congr 1
    simp only [Fp, Fx]
    rw [pointwise_family b φ hβ hm hκ (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
        (fun q _ => Fin.is_le q.1) (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) ξ,
      pointwise_family b φ hβ hm hκ (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q _ => Nat.zero_le r)
        (fun q => cXg Lf Rf τ q) (fun q => dXg Lf Rf σ q.1 q.2) ξ]
    have hV : ∀ j ≤ r, V2 b φ κ β m j (Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
        (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) j) ξ +
        V2 b φ κ β m j (Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cXg Lf Rf τ q)
          (fun q => dXg Lf Rf σ q.1 q.2) j) ξ =
        V2 b φ κ β m j (fun y z => C * P j y z) ξ := fun j hj => by
      simp only [V2, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [← mul_add, hK2 j hj y z]
    have hD : ∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * Kfam (univ : Finset (Fin (r + 1) × DNoise n p))
        (fun q => (q.1 : ℕ)) (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) r y z +
        ∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0)
          (fun q => cXg Lf Rf τ q) (fun q => dXg Lf Rf σ q.1 q.2) r y z =
        ∑ y, ∑ z, dw β m (b + Lin φ ξ) y z * (C * P r y z) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [← mul_add, hK2 r le_rfl y z]
    rw [← hD]
    have hk : ∀ k ∈ Icc 1 r, -κ k * (V2 b φ κ β m k (fun y z => C * P k y z) ξ -
          V2 b φ κ β m (k - 1) (fun y z => C * P (k - 1) y z) ξ) =
        -κ k * (V2 b φ κ β m k (Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
          (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) k) ξ - V2 b φ κ β m (k - 1)
            (Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
              (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) (k - 1)) ξ) +
        -κ k * (V2 b φ κ β m k (Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cXg Lf Rf τ q)
          (fun q => dXg Lf Rf σ q.1 q.2) k) ξ - V2 b φ κ β m (k - 1)
            (Kfam (univ : Finset (Fin n × Fin p)) (fun _ => 0) (fun q => cXg Lf Rf τ q)
              (fun q => dXg Lf Rf σ q.1 q.2) (k - 1)) ξ) := fun k hk => by
      have hk' : k ≤ r := by simp at hk; omega
      rw [← hV k hk', ← hV (k - 1) (by omega)]; ring
    rw [sum_congr rfl hk, sum_add_distrib]
    ring
  have htot := integral_total b φ hβ hm hκ hlam hbm C P hP
  have hcomb : ∫ ξ, PiF β m b φ κ ξ * Fp ξ ∂pathGauss n p r + ∫ ξ, PiF β m b φ κ ξ * Fx ξ ∂pathGauss n p r =
      C * lam * cascPair κ lam (fun ξ => Fnest β m (b + Lin φ ξ)) (fun ξ => wt β m (b + Lin φ ξ)) P := by
    rw [← integral_add hEp.integrable hEx.integrable, ← htot]
    exact integral_congr_ae (Eventually.of_forall hsum)
  rw [hsplit, hpath]
  change _ + ∫ ξ, PiF β m b φ κ ξ * Fp ξ ∂pathGauss n p r = _
  rw [hBp]
  change _ = _ - ∫ ξ, PiF β m b φ κ ξ * Fx ξ ∂pathGauss n p r + _
  linarith

/-- **The integrated derivative identity**: `E_X DXg = C λ E_X cascPair(P)`. -/
theorem integral_DXg (hp : 0 < p) (hβ : β ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {lam : ℝ} (hlam : lam ≠ 0) (σ τ : ℝ) (φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ)
    (C : ℝ) (P : ℕ → IL × Fin M → IL × Fin M → ℝ) (hP : ∀ x y : IL × Fin M, x.2 = y.2 → P r x y = 0)
    (hK : ∀ j ≤ r, ∀ y z, Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
      (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2) j y z +
      σ * τ / p * (frob (Lf y.1) (Lf z.1) * frob (Rf y.2) (Rf z.2)) = C * P j y z) :
    ∫ X, DXg (r := r) Lf Rf f β (lam / β) κ σ τ φ ψ X ∂Xlaw n p =
      C * lam * ∫ X, cascPair (r := r) κ lam
        (fun ξ => Fnest β (lam / β) (baseG Lf Rf f σ X + Lin φ ξ))
        (fun ξ => wt β (lam / β) (baseG Lf Rf f σ X + Lin φ ξ)) P ∂Xlaw n p := by
  set m := lam / β
  have hm : m ≠ 0 := div_ne_zero hlam hβ
  have hbm : β * m = lam := by simp only [m]; field_simp
  set Aterm : Matrix (Fin n) (Fin p) ℝ → ℝ := fun X =>
    τ * ∑ y, uX Lf Rf X y * PhiXg (r := r) Lf Rf f β m κ σ φ y X
  set Bterm : Matrix (Fin n) (Fin p) ℝ → ℝ := fun X =>
    ∑ y, ∑ q : Fin n × Fin p, cXg Lf Rf τ q y * PhiXdg (r := r) Lf Rf f β m κ σ φ y q.1 q.2 X
  have hIu : ∀ y, Integrable (fun X => uX Lf Rf X y * PhiXg (r := r) Lf Rf f β m κ σ φ y X) (Xlaw n p) :=
    fun y => by
      have : (fun X => uX Lf Rf X y * PhiXg (r := r) Lf Rf f β m κ σ φ y X) =
          fun X => ∑ i, ∑ j, (Lf y.1 i 0 * Rf y.2 j 0) * (X i j * PhiXg (r := r) Lf Rf f β m κ σ φ y X) := by
        funext X; rw [uX_eq, sum_mul]
        exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_coord_PhiXg hβ hm hκ σ φ y i j).const_mul _
  have hIA : Integrable Aterm (Xlaw n p) := (integrable_finsetSum _ fun y _ => hIu y).const_mul _
  have hIB : Integrable Bterm (Xlaw n p) := integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ =>
    (integrable_PhiXdg hβ hm hκ σ φ y q.1 q.2).const_mul _
  have hAB' : ∫ X, Aterm X ∂Xlaw n p = ∫ X, Bterm X ∂Xlaw n p := by
    simp only [Aterm, Bterm]
    rw [integral_const_mul, integral_finsetSum _ fun y _ => hIu y,
      integral_finsetSum _ fun y _ => integrable_finsetSum _ fun q _ =>
        (integrable_PhiXdg hβ hm hκ σ φ y q.1 q.2).const_mul _, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun q _ => (integrable_PhiXdg hβ hm hκ σ φ y q.1 q.2).const_mul _]
    have : (fun X => uX Lf Rf X y * PhiXg (r := r) Lf Rf f β m κ σ φ y X) =
        fun X => ∑ q : Fin n × Fin p, (Lf y.1 q.1 0 * Rf y.2 q.2 0) *
          (X q.1 q.2 * PhiXg (r := r) Lf Rf f β m κ σ φ y X) := by
      funext X; rw [uX_eq, Fintype.sum_prod_type, sum_mul]
      exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [this, integral_finsetSum _ fun q _ => (integrable_coord_PhiXg hβ hm hκ σ φ y q.1 q.2).const_mul _,
      mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, integral_const_mul, Xibp_PhiXg hp hβ hm hκ σ φ y q.1 q.2, cXg]
    ring
  have hpt : ∀ X, C * lam * cascPair (r := r) κ lam
      (fun ξ => Fnest β m (baseG Lf Rf f σ X + Lin φ ξ))
      (fun ξ => wt β m (baseG Lf Rf f σ X + Lin φ ξ)) P =
      DXg (r := r) Lf Rf f β m κ σ τ φ ψ X - Aterm X + Bterm X := fun X => by
    rw [DXg_identity hβ hm hκ hlam hbm σ τ φ ψ C P hP hK X]; ring
  have hDi := integrable_DXg (Lf := Lf) (Rf := Rf) (f := f) hβ hm hκ σ τ φ ψ
  rw [← integral_const_mul]
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  have h1 := integral_add (hDi.sub hIA) hIB
  have h2 := integral_sub hDi hIA
  simp only [Pi.sub_apply] at h1 h2
  rw [h1, h2, hAB']
  ring

end GaussianComparison.Limit
