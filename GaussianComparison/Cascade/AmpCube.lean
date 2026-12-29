/-
Paper V, `prop:ampcube` (AMP upper bound on the hypercube), using `ampSEFact`.

Route.
* *Operator norm* (`opn_ae`): `P(‖X‖ > √α + 1 + ε) ≤ 3e^{−cp}` (`opnorm_tail_exp`), and the sizes are strictly increasing,
  so by Borel–Cantelli `‖X‖ ≤ √α + 1 + ε` eventually, almost surely.
* *Rounding* (`vcube_le`): with `σ = sign(m^K)`, `V₁/n ≤ |Xm^K|/√n + ‖X‖ √(p/n) (p⁻¹Σ(σ_a − m_a)²)^{1/2}`, and
  `(sign m − m)² = (1 − |m|)²` is continuous, so `lem_ampse` (ii), (iii) give the limits.
* *Approximation*: `w_ε = ((1−m²)_+ + ε)^θ − ε^θ` is Lipschitz, bounded, and within `ε^θ` of `w`; `h_T → id`.
  The chain, `a_j`, `χβ_j`, `𝓔_K` and `d_K` converge by dominated convergence.
* *Expectation*: a subsequence with strictly increasing sizes, realised on a product space, and
  `E V₁/n ≤ B + E min((V₁/n − B)_+, M) + E(V₁/n)²/(4M)` with `E(V₁/n)² ≤ E|X1|²/n = 1`.
-/
import GaussianComparison.Cascade.AmpSE
import GaussianComparison.Cascade.AmpOpNorm

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

namespace AmpCube

/-! ### Rounding -/

section Round

open GaussianComparison.Gauss

lemma enrm_add_le' {d : ℕ} (u v : Fin d → ℝ) : enrm (u + v) ≤ enrm u + enrm v := by
  have e : ∀ w : Fin d → ℝ, enrm w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := fun w => by
    rw [EuclideanSpace.norm_eq]; unfold enrm; simp [sq_abs]
  rw [e, e, e, WithLp.toLp_add]; exact norm_add_le _ _

lemma enrm_mulVec_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) :
    enrm (X *ᵥ v) ≤ Limit.opn X * enrm v := by
  have h := Limit.norm_mulVec_le_opn X v
  have e : ∀ {d} (u : Fin d → ℝ), u ⬝ᵥ u = ∑ i, u i ^ 2 := fun u => by simp only [dotProduct, pow_two]
  rw [e, e] at h; exact h

lemma sg_sub_sq (x : ℝ) : (sg x - x) ^ 2 = (1 - |x|) ^ 2 := by
  unfold sg
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

lemma vcube_le_of {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (c : Fin p → Bool) :
    vcube X ≤ enrm (X *ᵥ fun j => if c j then (1 : ℝ) else -1) / √(n : ℝ) := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, rfl⟩
  rintro _ ⟨c', rfl⟩
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Rounding**: `V₁/n ≤ (n⁻¹|Xm|²)^{1/2} + ‖X‖ (p/n)^{1/2} (p⁻¹Σ(1 − |m_a|)²)^{1/2}`. -/
lemma vcube_le {n p : ℕ} (hp : 0 < p) (X : Matrix (Fin n) (Fin p) ℝ) (m : Fin p → ℝ) :
    vcube X ≤ √((n : ℝ)⁻¹ * ∑ i, (X *ᵥ m) i ^ 2) +
      Limit.opn X * √((p : ℝ) / n) * √((p : ℝ)⁻¹ * ∑ a, (1 - |m a|) ^ 2) := by
  set σ : Fin p → ℝ := fun j => if decide (0 ≤ m j) then (1 : ℝ) else -1
  have hσ : σ = m + (σ - m) := by abel
  have h1 := vcube_le_of X fun j => decide (0 ≤ m j)
  have h2 : enrm (X *ᵥ σ) ≤ enrm (X *ᵥ m) + Limit.opn X * enrm (σ - m) := by
    conv_lhs => rw [hσ, Matrix.mulVec_add]
    exact (enrm_add_le' _ _).trans (add_le_add_right (enrm_mulVec_le _ _) _)
  have h3 : enrm (σ - m) = √(∑ a, (1 - |m a|) ^ 2) := by
    unfold enrm; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sg_sub_sq]; simp only [σ, sg, Pi.sub_apply, decide_eq_true_eq]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with hn | hn
  · have : vcube X ≤ 0 := h1.trans (by rw [← hn]; simp)
    refine this.trans (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (opn_nonneg _)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn
  refine h1.trans ?_
  rw [div_le_iff₀ hsn]
  refine h2.trans (le_of_eq ?_)
  rw [h3, add_mul, Real.sqrt_mul (inv_nonneg.2 hn.le), Real.sqrt_mul (inv_nonneg.2 hpR.le),
    Real.sqrt_div hpR.le, Real.sqrt_inv, Real.sqrt_inv]
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hpR
  unfold enrm
  field_simp

end Round

/-! ### The Lipschitz approximations of `w` and the convergence of the chain -/

section Approx

open ProbabilityTheory

variable {θ : ℝ}

/-- `w_ε(m) = ((1 − m²)_+ + ε)^θ − ε^θ`. -/
def Weps (θ ε m : ℝ) : ℝ := (max (1 - m ^ 2) 0 + ε) ^ θ - ε ^ θ

lemma Weps_zero (hθ : 0 < θ) (m : ℝ) : Weps θ 0 m = wth θ m := by
  simp [Weps, wth, Real.zero_rpow hθ.ne']

lemma continuous_Weps (hθ : 0 < θ) : Continuous fun q : ℝ × ℝ => Weps θ q.1 q.2 := by
  unfold Weps
  refine ((Real.continuous_rpow_const hθ.le).comp ?_).sub ((Real.continuous_rpow_const hθ.le).comp continuous_fst)
  exact ((continuous_const.sub (continuous_snd.pow 2)).max continuous_const).add continuous_fst

lemma continuous_wth (hθ : 0 < θ) : Continuous (wth θ) := by
  unfold wth
  exact (Real.continuous_rpow_const hθ.le).comp ((continuous_const.sub (continuous_id'.pow 2)).max continuous_const)

lemma Weps_mem (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (m : ℝ) : 0 ≤ Weps θ ε m ∧ Weps θ ε m ≤ 1 := by
  have hs : 0 ≤ max (1 - m ^ 2) 0 := le_max_right _ _
  have hs1 : max (1 - m ^ 2) 0 ≤ 1 := max_le (by nlinarith) zero_le_one
  unfold Weps
  refine ⟨sub_nonneg.2 (Real.rpow_le_rpow hε (le_add_of_nonneg_left hs) hθ.1.le), ?_⟩
  have := Real.rpow_add_le_add_rpow hs hε hθ.1.le hθ.2
  have := Real.rpow_le_one hs hs1 hθ.1.le
  linarith

lemma abs_Weps_le (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (m : ℝ) : |Weps θ ε m| ≤ 1 := by
  have := Weps_mem hθ hε m; rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma abs_wth_le (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (m : ℝ) : |wth θ m| ≤ 1 := by
  rw [← Weps_zero hθ.1]; exact abs_Weps_le hθ le_rfl m

/-- `m ↦ (1 − m²)_+ = 1 − min(|m|,1)²` is `2`-Lipschitz. -/
lemma lip_clip : LipschitzWith 2 fun m : ℝ => max (1 - m ^ 2) 0 := by
  have e : (fun m : ℝ => max (1 - m ^ 2) 0) = fun m => 1 - min |m| 1 ^ 2 := by
    funext m
    rcases le_total |m| 1 with h | h
    · rw [min_eq_left h, sq_abs, max_eq_left (by nlinarith [abs_nonneg m, sq_abs m])]
    · rw [min_eq_right h, max_eq_right (by nlinarith [sq_abs m, abs_nonneg m])]; ring
  rw [e]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq]
  have hx := (min_le_right |x| 1); have hy := (min_le_right |y| 1)
  have hx0 : 0 ≤ min |x| 1 := le_min (abs_nonneg _) zero_le_one
  have hy0 : 0 ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
  have hm : |min |x| 1 - min |y| 1| ≤ |x - y| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (by simp [abs_abs_sub_abs_le_abs_sub])
  have : (1 - min |x| 1 ^ 2) - (1 - min |y| 1 ^ 2) = (min |y| 1 - min |x| 1) * (min |y| 1 + min |x| 1) := by ring
  rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ min |y| 1 + min |x| 1), abs_sub_comm]
  push_cast
  nlinarith [abs_nonneg (min |x| 1 - min |y| 1), abs_nonneg (x - y)]

lemma lip_Weps (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) : ∃ c, LipschitzWith c (Weps θ ε) := by
  set C : ℝ≥0 := ⟨θ * ε ^ (θ - 1), mul_nonneg hθ.1.le (Real.rpow_nonneg hε.le _)⟩
  have hon : LipschitzOnWith C (fun s : ℝ => (s + ε) ^ θ) (Set.Ici 0) := by
    refine (convex_Ici 0).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun s => θ * (s + ε) ^ (θ - 1)) (fun s hs => ?_) fun s hs => ?_
    · have hs0 : s + ε ≠ 0 := by have : (0 : ℝ) ≤ s := hs; linarith
      exact (((hasDerivAt_id s).add_const ε).rpow_const (Or.inl hs0)).hasDerivWithinAt.congr_deriv (by simp)
    · have hs' : (0 : ℝ) ≤ s := hs
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.1.le
        (Real.rpow_nonneg (by linarith) _))]
      show θ * (s + ε) ^ (θ - 1) ≤ θ * ε ^ (θ - 1)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith [hθ.2]))
        hθ.1.le
  refine ⟨C * 2, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  set a := max (1 - x ^ 2) 0
  set b := max (1 - y ^ 2) 0
  have h1 : |(a + ε) ^ θ - (b + ε) ^ θ| ≤ (C : ℝ) * |a - b| := by
    have := hon.dist_le_mul a (Set.mem_Ici.2 (le_max_right _ _)) b (Set.mem_Ici.2 (le_max_right _ _))
    simpa only [Real.dist_eq] using this
  have h2 : |a - b| ≤ 2 * |x - y| := by
    have := lip_clip.dist_le_mul x y
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using this
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
  have e : Weps θ ε x - Weps θ ε y = (a + ε) ^ θ - (b + ε) ^ θ := by simp only [Weps, a, b]; ring
  rw [e]
  calc _ ≤ (C : ℝ) * |a - b| := h1
    _ ≤ C * (2 * |x - y|) := mul_le_mul_of_nonneg_left h2 C.2
    _ = _ := by ring

/-- `h_T(x) → x` as `T → ∞`. -/
lemma hT_tendsto (x : ℝ) : Tendsto (fun k : ℕ => hT ((k : ℝ) + 1) x) atTop (𝓝 x) := by
  have hT1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hT]
  have hd := (AmpSE.hasDerivAt_tanh 0)
  simp only [Real.cosh_zero, one_pow, div_one] at hd
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hy : Tendsto (fun k : ℕ => x / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_const_nhds (x := x)).div_atTop hT1
    · exact div_ne_zero hx (by positivity)
  have := (hs.comp hy).const_mul x
  rw [mul_one] at this
  refine this.congr fun k => ?_
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp, slope_def_field, Real.tanh_zero, sub_zero, hT]
  field_simp

lemma abs_hT_le {T : ℝ} (hT0 : T ≠ 0) (x : ℝ) : |hT T x| ≤ |x| := by
  have := (AmpSE.hT_lip hT0).dist_le_mul x 0
  simpa [Real.dist_eq, hT] using this

/-- The chain grows at most like `√τ Σ_{i<j}|ξ_i|`. -/
lemma abs_Mch_le {w h : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hw : ∀ x, |w x| ≤ 1) (hh : ∀ x, |h x| ≤ |x|) (ξ : ℕ → ℝ) :
    ∀ j, |Mch w h τ j ξ| ≤ √τ * ∑ i ∈ range j, |ξ i|
  | 0 => by simp [Mch]
  | 1 => by simp [Mch, abs_mul, abs_of_nonneg (Real.sqrt_nonneg τ)]
  | j + 2 => by
      have ih := abs_Mch_le hτ hw hh ξ (j + 1)
      simp only [Mch]
      rw [Finset.sum_range_succ, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ih ?_)
      rw [abs_mul]
      calc |w (Mch w h τ (j + 1) ξ)| * |h (√τ * ξ (j + 1))| ≤ 1 * |√τ * ξ (j + 1)| :=
            mul_le_mul (hw _) (hh _) (abs_nonneg _) zero_le_one
        _ = √τ * |ξ (j + 1)| := by rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg τ)]

/-- The approximating speeds and truncations. -/
def wk (θ : ℝ) (k : ℕ) : ℝ → ℝ := Weps θ (1 / ((k : ℝ) + 1))

def hk (k : ℕ) : ℝ → ℝ := hT ((k : ℝ) + 1)

lemma eps_tendsto : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The chain converges** pointwise. -/
lemma Mch_tendsto (hθ : 0 < θ) (τ : ℝ) (ξ : ℕ → ℝ) :
    ∀ j, Tendsto (fun k => Mch (wk θ k) (hk k) τ j ξ) atTop (𝓝 (Mch (wth θ) id τ j ξ))
  | 0 => by simp [Mch]
  | 1 => by simp [Mch]
  | j + 2 => by
      have ih := Mch_tendsto hθ τ ξ (j + 1)
      simp only [Mch]
      refine ih.add (Tendsto.mul ?_ (hT_tendsto _))
      have := ((continuous_Weps hθ).tendsto (0, Mch (wth θ) id τ (j + 1) ξ)).comp (eps_tendsto.prodMk_nhds ih)
      rw [Function.comp_def] at this
      simpa only [Weps_zero hθ, wk] using this

end Approx

/-! ### Convergence of the state-evolution quantities -/

section SEConv

open ProbabilityTheory

variable {θ τ : ℝ}

lemma continuous_wk (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) : Continuous (wk θ k) :=
  (lip_Weps hθ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).choose_spec.continuous

lemma continuous_hk (k : ℕ) : Continuous (hk k) := AmpSE.continuous_hT (by positivity)

lemma measurable_Mch_k (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (k j : ℕ) : Measurable (Mch (wk θ k) (hk k) τ j) :=
  AmpSE.measurable_Mch _ _ _ (continuous_wk hθ k).measurable (continuous_hk k).measurable j

lemma measurable_Mch_0 (hθ : 0 < θ) (j : ℕ) : Measurable (Mch (wth θ) id τ j) :=
  AmpSE.measurable_Mch _ _ _ (continuous_wth hθ).measurable measurable_id j

/-- `∫ φ(w_k(M_k))` converges for continuous bounded `φ`. -/
lemma int_w_tendsto (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : Continuous φ) (hb : ∀ x, |x| ≤ 1 → |φ x| ≤ 1)
    (j : ℕ) :
    Tendsto (fun k => ∫ ξ, φ (wk θ k (Mch (wk θ k) (hk k) τ j ξ)) ∂gInf ℕ) atTop
      (𝓝 (∫ ξ, φ (wth θ (Mch (wth θ) id τ j ξ)) ∂gInf ℕ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_) (integrable_const _)
    (fun k => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · exact (hφ.measurable.comp ((continuous_wk hθ k).measurable.comp (measurable_Mch_k hθ k j))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact hb _ (abs_Weps_le hθ (by positivity) _)
  · refine (hφ.tendsto _).comp ?_
    have := ((continuous_Weps hθ.1).tendsto (0, Mch (wth θ) id τ j ξ)).comp
      (eps_tendsto.prodMk_nhds (Mch_tendsto hθ.1 τ ξ j))
    rw [Function.comp_def] at this
    simpa only [Weps_zero hθ.1, wk] using this

lemma int_h2_tendsto (hτ : 0 ≤ τ) :
    Tendsto (fun k => ∫ x, hk k (√τ * x) ^ 2 ∂gaussianReal 0 1) atTop (𝓝 (∫ x, id (√τ * x) ^ 2 ∂gaussianReal 0 1)) := by
  have hI : Integrable (fun x : ℝ => (√τ * x) ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).const_mul √τ).integrable_sq
  refine tendsto_integral_of_dominated_convergence (fun x => (√τ * x) ^ 2) (fun k => ?_) hI
    (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact (((continuous_hk k).comp (continuous_const.mul continuous_id')).pow 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (√τ * x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_hT_le (by positivity) _) 2
  · exact ((hT_tendsto _).pow 2)

lemma int_dh_tendsto :
    Tendsto (fun k => ∫ x, deriv (hk k) (√τ * x) ∂gaussianReal 0 1) atTop
      (𝓝 (∫ x, deriv id (√τ * x) ∂gaussianReal 0 1)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_) (integrable_const _)
    (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact ((measurable_deriv _).comp (measurable_const_mul _)).aestronglyMeasurable
  · have := AmpSE.deriv_hT_mem (T := (k : ℝ) + 1) (by positivity) (√τ * x)
    show |deriv (hT ((k : ℝ) + 1)) (√τ * x)| ≤ 1
    rw [abs_of_nonneg this.1]; exact this.2
  · simp only [deriv_id, hk]
    have e : ∀ k : ℕ, deriv (hT ((k : ℝ) + 1)) (√τ * x) = 1 / Real.cosh (√τ * x / ((k : ℝ) + 1)) ^ 2 :=
      fun k => AmpSE.deriv_hT (by positivity) _
    simp_rw [e]
    have h0 : Tendsto (fun k : ℕ => √τ * x / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := √τ * x)).div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have := ((Real.continuous_cosh.tendsto 0).comp h0).pow 2
    simp only [Real.cosh_zero, one_pow] at this
    simpa using this.inv₀ one_ne_zero

lemma ach_tendsto (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 ≤ τ) (j : ℕ) :
    Tendsto (fun k => ach (wk θ k) (hk k) τ j) atTop (𝓝 (ach (wth θ) id τ j)) := by
  unfold ach
  split_ifs
  · exact tendsto_const_nhds
  · exact (int_h2_tendsto hτ).mul (int_w_tendsto hθ (continuous_pow 2) (fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_nonneg x, sq_abs x]) j)

lemma bch_tendsto (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (j : ℕ) :
    Tendsto (fun k => bch (wk θ k) (hk k) τ j) atTop (𝓝 (bch (wth θ) id τ j)) :=
  int_dh_tendsto.mul (int_w_tendsto hθ continuous_id' (fun x hx => hx) j)

lemma cch_tendsto (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α) {j : ℕ}
    (ha : 0 < ach (wth θ) id τ j) :
    Tendsto (fun k => cch α (wk θ k) (hk k) τ j) atTop (𝓝 (cch α (wth θ) id τ j)) := by
  unfold cch
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  exact tendsto_const_nhds.div (tendsto_const_nhds.mul (ach_tendsto hθ hτ j)) (by positivity)

lemma EK_tendsto (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α) {K : ℕ}
    (ha : ∀ j < K, 0 < ach (wth θ) id τ j) :
    Tendsto (fun k => EK α (wk θ k) (hk k) τ K) atTop (𝓝 (EK α (wth θ) id τ K)) := by
  unfold EK
  refine (tendsto_finsetSum _ fun j hj => ?_).add (ach_tendsto hθ hτ _)
  have hjK : j < K := by simp only [Finset.mem_range] at hj; omega
  exact (((tendsto_const_nhds.sub ((bch_tendsto hθ _).mul (cch_tendsto hθ hτ hα (ha j hjK)))).pow 2).mul
    (ach_tendsto hθ hτ j))

lemma memLp_sum_abs (τ : ℝ) (K : ℕ) :
    MemLp (fun ξ : ℕ → ℝ => 1 + √τ * ∑ i ∈ range K, |ξ i|) 2 (gInf ℕ) := by
  have hi : ∀ i, MemLp (fun ξ : ℕ → ℝ => ξ i) 2 (gInf ℕ) := fun i =>
    (memLp_id_gaussianReal 2).comp_measurePreserving ⟨measurable_pi_apply i, AmpSE.gInf_map_eval i⟩
  refine (memLp_const 1).add (MemLp.const_mul ?_ _)
  exact memLp_finsetSum (range K) fun i _ => (hi i).norm

lemma dK_tendsto (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 ≤ τ) (K : ℕ) :
    Tendsto (fun k => dK (wk θ k) (hk k) τ K) atTop (𝓝 (dK (wth θ) id τ K)) := by
  unfold dK
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  simp_rw [sg_sub_sq]
  have hI := (memLp_sum_abs τ K).integrable_sq
  refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) hI
    (fun k => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · exact (((continuous_const.sub continuous_abs).pow 2).measurable.comp
      (measurable_Mch_k hθ k K)).aestronglyMeasurable
  · have hM := abs_Mch_le hτ (abs_Weps_le hθ (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)))
      (abs_hT_le (T := (k : ℝ) + 1) (by positivity)) ξ K
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_nonneg (Mch (wk θ k) (hk k) τ K ξ)
    have h0 : 0 ≤ √τ * ∑ i ∈ range K, |ξ i| :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hM' : |Mch (wk θ k) (hk k) τ K ξ| ≤ √τ * ∑ i ∈ range K, |ξ i| := hM
    rw [abs_le]; constructor <;> linarith
  · exact ((continuous_const.sub continuous_abs).pow 2).tendsto _ |>.comp (Mch_tendsto hθ.1 τ ξ K)

end SEConv

/-! ### The almost sure bound for a fixed approximation -/

section AsBound

lemma limsupLe_of_tendsto {x a : ℕ → ℝ} {L : ℝ} (h : ∀ᶠ i in atTop, x i ≤ a i) (ha : Tendsto a atTop (𝓝 L)) :
    LimsupLe x L := fun ε hε => by
  filter_upwards [h, (ha.eventually (gt_mem_nhds (by linarith : L < L + ε)))] with i h1 h2
  exact h1.trans h2.le

lemma sqrt_ratio_tendsto {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    Tendsto (fun i => √((p i : ℝ) / n i)) atTop (𝓝 (√α)⁻¹) := by
  have : Tendsto (fun i => ((n i : ℝ) / p i)⁻¹) atTop (𝓝 α⁻¹) := hs.ratio.inv₀ hα.ne'
  have e : ∀ i, ((n i : ℝ) / p i)⁻¹ = (p i : ℝ) / n i := fun i => inv_div _ _
  simp_rw [e] at this
  rw [← Real.sqrt_inv]
  exact (Real.continuous_sqrt.tendsto _).comp this

/-- For a fixed approximation `(w_k, h_k)` and `δ > 0`, almost surely
`limsup V₁/n ≤ 𝓔_K^{1/2} + (√α + 1 + δ) α^{−1/2} d_K`. -/
lemma as_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α θ τ : ℝ} {n p : ℕ → ℕ}
    {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ}
    (hX : AmpArr P α n p X u0) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ) {K : ℕ} (hK : 2 ≤ K) (k : ℕ)
    (hak : ∀ j < K, 0 < ach (wk θ k) (hk k) τ j) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, LimsupLe (fun i => vcube (X i ω))
      (√(EK α (wk θ k) (hk k) τ K) + (√α + 1 + δ) * (√α)⁻¹ * dK (wk θ k) (hk k) τ K) := by
  have hα := hX.hα
  have hT0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hSEk := lem_ampse (w := wk θ k) (T := (k : ℝ) + 1) hX
    (lip_Weps hθ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))) ⟨1, abs_Weps_le hθ (by positivity)⟩ hτ hT0 hK hak
  filter_upwards [hSEk, opn_ae hX hδ] with ω ⟨_, hm, hE⟩ hop
  set m : ∀ i, Fin (p i) → ℝ := fun i => (amp α (wk θ k) (hT ((k : ℝ) + 1)) τ (X i ω) (u0 i ω) (K - 1)).m
  -- the rounding error
  have hφ : Continuous fun x : Fin 1 → ℝ => (1 - |x 0|) ^ 2 :=
    (continuous_const.sub (continuous_abs.comp (continuous_apply 0))).pow 2
  have h2 := hm _ hφ ⟨2, fun x => by
    have : x 0 ^ 2 ≤ ∑ i, x i ^ 2 := by simp
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (x 0), sq_abs (x 0)]⟩
  have hmeas : Measurable fun ξ : ℕ → ℝ => fun _ : Fin 1 => Mch (wk θ k) (hT ((k : ℝ) + 1)) τ K ξ :=
    measurable_pi_iff.2 fun _ => measurable_Mch_k (τ := τ) hθ k K
  rw [integral_map hmeas.aemeasurable hφ.aestronglyMeasurable] at h2
  have hd : Tendsto (fun i => √((p i : ℝ)⁻¹ * ∑ a, (1 - |m i a|) ^ 2)) atTop (𝓝 (dK (wk θ k) (hk k) τ K)) := by
    unfold dK; simp_rw [sg_sub_sq]
    exact (Real.continuous_sqrt.tendsto _).comp h2
  have hE' := (Real.continuous_sqrt.tendsto _).comp hE
  refine limsupLe_of_tendsto (a := fun i => √((n i : ℝ)⁻¹ * ∑ a, (X i ω *ᵥ m i) a ^ 2) +
    (√α + 1 + δ) * √((p i : ℝ) / n i) * √((p i : ℝ)⁻¹ * ∑ a, (1 - |m i a|) ^ 2)) ?_ ?_
  · filter_upwards [hop] with i hi
    refine (vcube_le (hX.sizes.pos i).2 (X i ω) (m i)).trans ?_
    gcongr
  · refine hE'.add ((tendsto_const_nhds.mul (sqrt_ratio_tendsto hα hX.sizes)).mul hd)

lemma Bk_tendsto {α θ τ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 ≤ τ) {K : ℕ}
    (ha : ∀ j < K, 0 < ach (wth θ) id τ j) (k0 : ℕ) :
    Tendsto (fun k => √(EK α (wk θ (k + k0)) (hk (k + k0)) τ K) +
      (√α + 1 + 1 / (((k + k0 : ℕ) : ℝ) + 1)) * (√α)⁻¹ * dK (wk θ (k + k0)) (hk (k + k0)) τ K) atTop
      (𝓝 (√(EK α (wth θ) id τ K) + (1 + (√α)⁻¹) * dK (wth θ) id τ K)) := by
  have hs : Tendsto (fun k : ℕ => k + k0) atTop atTop := tendsto_add_atTop_nat k0
  have h1 := ((Real.continuous_sqrt.tendsto _).comp (EK_tendsto hθ hτ hα ha)).comp hs
  have h2 := (dK_tendsto hθ hτ K).comp hs
  have h3 := (eps_tendsto.comp hs)
  have := h1.add (((tendsto_const_nhds (x := √α + 1)).add h3).mul_const (√α)⁻¹ |>.mul h2)
  have hsa : √α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  convert this using 2
  · simp only [Function.comp, add_assoc]
  · field_simp; ring

/-- **The almost sure part of `prop:ampcube`.** -/
lemma as_main {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α θ τ : ℝ} {n p : ℕ → ℕ}
    {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ}
    (hX : AmpArr P α n p X u0) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ) {K : ℕ} (hK : 2 ≤ K)
    (ha : ∀ j < K, 0 < ach (wth θ) id τ j) :
    ∀ᵐ ω ∂P, LimsupLe (fun i => vcube (X i ω)) (√(EK α (wth θ) id τ K) + (1 + (√α)⁻¹) * dK (wth θ) id τ K) := by
  have hev : ∀ᶠ k in atTop, ∀ j : Fin K, 0 < ach (wk θ k) (hk k) τ j :=
    Filter.eventually_all.2 fun j => (ach_tendsto hθ hτ.le j).eventually (lt_mem_nhds (ha j j.2))
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, LimsupLe (fun i => vcube (X i ω))
      (√(EK α (wk θ (k + k0)) (hk (k + k0)) τ K) +
        (√α + 1 + 1 / (((k + k0 : ℕ) : ℝ) + 1)) * (√α)⁻¹ * dK (wk θ (k + k0)) (hk (k + k0)) τ K) :=
    ae_all_iff.2 fun k => as_bound hX hθ hτ hK (k + k0) (fun j hj => hk0 (k + k0) (by omega) ⟨j, hj⟩)
      (by positivity)
  filter_upwards [hall] with ω hω ε hε
  set B := √(EK α (wth θ) id τ K) + (1 + (√α)⁻¹) * dK (wth θ) id τ K
  obtain ⟨k, hk⟩ := ((Bk_tendsto hX.hα hθ hτ.le ha k0).eventually
    (gt_mem_nhds (show B < B + ε / 2 by linarith))).exists
  filter_upwards [hω k (ε / 2) (by positivity)] with i hi
  linarith

end AsBound

/-! ### Moments of `V₁/n` -/

section Moments

open GaussianComparison.Gauss

variable {n p : ℕ}

lemma Xlaw_prob : IsProbabilityMeasure (Xlaw n p) := by unfold Xlaw; infer_instance

lemma continuous_vcube_term (σ : Fin p → ℝ) :
    Continuous fun X : Matrix (Fin n) (Fin p) ℝ => √(∑ i, (X *ᵥ σ) i ^ 2) / √(n : ℝ) := by
  refine (Continuous.sqrt (continuous_finsetSum _ fun i _ => ?_)).div_const _
  exact ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).pow 2

lemma measurable_vcube : Measurable (vcube (n := n) (p := p)) := by
  unfold vcube
  exact Measurable.iInf fun c => (continuous_vcube_term _).measurable

lemma vcube_nonneg (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ vcube X :=
  le_csInf (Set.range_nonempty _) fun _ ⟨c, hc⟩ => hc ▸ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `(V₁/n)² ≤ n⁻¹|X𝟏|²`. -/
lemma vcube_sq_le (X : Matrix (Fin n) (Fin p) ℝ) : vcube X ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, (∑ j, X i j) ^ 2 := by
  have h := vcube_le_of X fun _ => true
  have h2 := pow_le_pow_left₀ (vcube_nonneg X) h 2
  refine h2.trans (le_of_eq ?_)
  unfold enrm
  rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    div_eq_inv_mul]
  simp [Matrix.mulVec, dotProduct]

/-- `E n⁻¹|X𝟏|² ≤ 1`. -/
lemma int_sumsq (hp : 0 < p) :
    Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => (n : ℝ)⁻¹ * ∑ i, (∑ j, X i j) ^ 2) (Xlaw n p) ∧
    ∫ X, (n : ℝ)⁻¹ * ∑ i, (∑ j, X i j) ^ 2 ∂Xlaw n p ≤ 1 := by
  set g : Matrix (Fin n) (Fin p) ℝ → ℝ := fun X => (n : ℝ)⁻¹ * ∑ i, (∑ j, X i j) ^ 2
  have hgc : Continuous g := by simp only [g]; fun_prop
  set f : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun x => (√(p : ℝ))⁻¹ • Xof x
  have hfc : Continuous f := by simp only [f, Xof]; fun_prop
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have e : ∀ x, g (f x) = (n : ℝ)⁻¹ * (p : ℝ)⁻¹ * ∑ i, ∑ j, ∑ l, x (i, j) * x (i, l) := fun x => by
    have h1 : ∀ i, (∑ j, (√(p : ℝ))⁻¹ * x (i, j)) ^ 2 = (p : ℝ)⁻¹ * ∑ j, ∑ l, x (i, j) * x (i, l) := fun i => by
      rw [← Finset.mul_sum, mul_pow, inv_pow, Real.sq_sqrt hpR.le, _root_.sq (∑ j, x (i, j)), Finset.sum_mul_sum]
    simp only [g, f, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    simp_rw [h1, ← Finset.mul_sum]; ring
  have hI3 : ∀ i j l, Integrable (fun x : Fin n × Fin p → ℝ => x (i, j) * x (i, l)) (gaussV 1) :=
    fun i j l => integrable_coord_mul 1 _ _
  have hI : Integrable (fun x : Fin n × Fin p → ℝ => (n : ℝ)⁻¹ * (p : ℝ)⁻¹ * ∑ i, ∑ j, ∑ l, x (i, j) * x (i, l))
      (gaussV (E := Fin n × Fin p) 1) :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      hI3 i j l).const_mul _
  have hcalc : ∫ x : Fin n × Fin p → ℝ, ∑ i, ∑ j, ∑ l, x (i, j) * x (i, l) ∂gaussV (E := Fin n × Fin p) 1 =
      n * p := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      hI3 i j l]
    have hi : ∀ i, ∫ x : Fin n × Fin p → ℝ, ∑ j, ∑ l, x (i, j) * x (i, l) ∂gaussV (E := Fin n × Fin p) 1 = p :=
      fun i => by
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hI3 i j l]
        have hj : ∀ j, ∫ x : Fin n × Fin p → ℝ, ∑ l, x (i, j) * x (i, l) ∂gaussV (E := Fin n × Fin p) 1 = 1 :=
          fun j => by
            rw [integral_finsetSum _ fun l _ => hI3 i j l]
            simp [cov_coord]
        simp [hj]
    simp [hi]
  have hXl : Xlaw n p = (gaussV (E := Fin n × Fin p) 1).map f := rfl
  refine ⟨?_, ?_⟩
  · rw [hXl, integrable_map_measure hgc.aestronglyMeasurable hfc.aemeasurable]
    exact hI.congr (Eventually.of_forall fun x => (e x).symm)
  · rw [hXl, integral_map hfc.aemeasurable hgc.aestronglyMeasurable]
    simp_rw [e]
    rw [integral_const_mul, hcalc]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      rw [show (n : ℝ)⁻¹ * (p : ℝ)⁻¹ * (n * p) = 1 by field_simp]

lemma int_vcube (hp : 0 < p) :
    Integrable (vcube (n := n) (p := p)) (Xlaw n p) ∧ Integrable (fun X => vcube (n := n) (p := p) X ^ 2) (Xlaw n p) ∧
      ∫ X, vcube X ^ 2 ∂Xlaw n p ≤ 1 := by
  have := Xlaw_prob (n := n) (p := p)
  obtain ⟨hI, hle⟩ := int_sumsq (n := n) hp
  have h2 : Integrable (fun X => vcube (n := n) (p := p) X ^ 2) (Xlaw n p) :=
    hI.mono' (measurable_vcube.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact vcube_sq_le X)
  refine ⟨?_, h2, (integral_mono h2 hI fun X => vcube_sq_le X).trans hle⟩
  refine ((integrable_const 1).add h2).mono' measurable_vcube.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (vcube_nonneg X)]
  show vcube X ≤ 1 + vcube X ^ 2
  nlinarith [vcube_nonneg X]

/-- `v ≤ c + min((v − c)_+, M) + v²/M` for `v, c ≥ 0`, `M > 0`. -/
lemma trunc_le {v c M : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (hM : 0 < M) : v ≤ c + min (max (v - c) 0) M + v ^ 2 / M := by
  have hq : 0 ≤ v ^ 2 / M := div_nonneg (sq_nonneg _) hM.le
  rcases le_total v c with h | h
  · have : max (v - c) 0 = 0 := max_eq_right (by linarith)
    rw [this, min_eq_left hM.le]; linarith
  · rw [max_eq_left (by linarith : 0 ≤ v - c)]
    rcases le_total (v - c) M with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']
      have : v ≤ v ^ 2 / M := by rw [le_div_iff₀ hM]; nlinarith
      linarith

/-- **Expectation from the almost sure bound**, by uniform integrability (`E(V₁/n)² ≤ 1`). -/
lemma exp_of_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} {n p : ℕ → ℕ}
    {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ} (hX : AmpArr P α n p X u0)
    {B : ℝ} (hB : 0 ≤ B) (hae : ∀ᵐ ω ∂P, LimsupLe (fun i => vcube (X i ω)) B) :
    LimsupLe (fun i => ∫ X, vcube X ∂Xlaw (n i) (p i)) B := by
  intro ε hε
  have := hX.prob
  set c := B + ε / 2
  set M := 8 / ε
  have hM : 0 < M := by positivity
  have hc : 0 ≤ c := by positivity
  set φ : ℝ → ℝ := fun v => min (max (v - c) 0) M
  have hφc : Continuous φ := ((continuous_id.sub continuous_const).max continuous_const).min continuous_const
  have hφb : ∀ v, |φ v| ≤ M := fun v => by
    rw [abs_of_nonneg (le_min (le_max_right _ _) hM.le)]; exact min_le_right _ _
  have hlim : Tendsto (fun i => ∫ ω, φ (vcube (X i ω)) ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := fun i ω => φ (vcube (X i ω)))
      (f := fun _ => 0) (fun _ => M) (fun i => (hφc.measurable.comp (measurable_vcube.comp (hX.measX i))).aestronglyMeasurable)
      (integrable_const _) (fun i => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφb _) ?_
    · simpa using this
    · filter_upwards [hae] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω (ε / 2) (by positivity)] with i hi
      simp only [φ]
      rw [max_eq_right (by simp only [c]; linarith), min_eq_left hM.le]
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with i hi
  have hp := (hX.sizes.pos i).2
  obtain ⟨h1, h2, h3⟩ := int_vcube (n := n i) hp
  have := Xlaw_prob (n := n i) (p := p i)
  have hφI : Integrable (fun X => φ (vcube (n := n i) (p := p i) X)) (Xlaw (n i) (p i)) :=
    (integrable_const M).mono' (hφc.measurable.comp measurable_vcube).aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hφb _)
  have hmap : ∫ X, φ (vcube X) ∂Xlaw (n i) (p i) = ∫ ω, φ (vcube (X i ω)) ∂P := by
    rw [← map_X hX i]
    exact integral_map (hX.measX i).aemeasurable (hφc.measurable.comp measurable_vcube).aestronglyMeasurable
  have key : ∫ X, vcube X ∂Xlaw (n i) (p i) ≤ ∫ X, (c + φ (vcube X) + vcube X ^ 2 / M) ∂Xlaw (n i) (p i) :=
    integral_mono h1 (((integrable_const c).add hφI).add (h2.div_const M)) fun X =>
      trunc_le (vcube_nonneg X) hc hM
  have hA : Integrable (fun X => c + φ (vcube (n := n i) (p := p i) X)) (Xlaw (n i) (p i)) :=
    (integrable_const c).add hφI
  have hB2 : Integrable (fun X => vcube (n := n i) (p := p i) X ^ 2 / M) (Xlaw (n i) (p i)) := h2.div_const M
  rw [integral_add hA hB2, integral_add (integrable_const c) hφI, integral_const, integral_div, hmap] at key
  simp only [probReal_univ, smul_eq_mul, one_mul] at key
  have : (∫ X, vcube X ^ 2 ∂Xlaw (n i) (p i)) / M ≤ ε / 8 := by
    rw [div_le_iff₀ hM]; simp only [M]; rw [show ε / 8 * (8 / ε) = 1 by field_simp]; exact h3
  have hcdef : c = B + ε / 2 := rfl
  linarith

end Moments

end AmpCube

open AmpCube

/-- **`prop:ampcube`** (AMP upper bound): for `α > 0`, `θ ∈ (0,1]`, `τ > 0` and
`K ≥ 2` with `a_j > 0` for `j < K`, almost surely `limsup V₁/n ≤ 𝓔_K^{1/2} + (1 + α^{−1/2})d_K`, and the same for `E V₁/n`.
No synchronization is used. -/
theorem prop_ampcube {α θ τ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ) {K : ℕ}
    (hK : 2 ≤ K) (ha : ∀ j < K, 0 < ach (wth θ) id τ j) :
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ → ℕ}
      {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ}, AmpArr P α n p X u0 →
      ∀ᵐ ω ∂P, LimsupLe (fun i => vcube (X i ω)) (√(EK α (wth θ) id τ K) + (1 + (√α)⁻¹) * dK (wth θ) id τ K)) ∧
    ∀ {n p : ℕ → ℕ}, Sizes α n p → LimsupLe (fun j => ∫ X, vcube X ∂Xlaw (n j) (p j))
      (√(EK α (wth θ) id τ K) + (1 + (√α)⁻¹) * dK (wth θ) id τ K) := by
  refine ⟨fun hX => as_main hX hθ hτ hK ha, ?_⟩
  intro n p hs
  set B := √(EK α (wth θ) id τ K) + (1 + (√α)⁻¹) * dK (wth θ) id τ K
  have hB : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  by_contra hcon
  simp only [LimsupLe, not_forall, not_eventually, not_le] at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  obtain ⟨ψ1, hψ1, hP1⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ2, hψ2, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hs.tend.comp hψ1.tendsto_atTop)
  have hφ : StrictMono (ψ1 ∘ ψ2) := hψ1.comp hψ2
  set n' : ℕ → ℕ := fun k => n (ψ1 (ψ2 k))
  set p' : ℕ → ℕ := fun k => p (ψ1 (ψ2 k))
  have hs' : Sizes α n' p' :=
    ⟨fun j => hs.pos _, hs.tend.comp hφ.tendsto_atTop, hs.ratio.comp hφ.tendsto_atTop⟩
  let μ : ∀ k, Measure (Matrix (Fin (n' k)) (Fin (p' k)) ℝ × (Fin (p' k) → ℝ)) :=
    fun k => (Xlaw (n' k) (p' k)).prod (gaussV (E := Fin (p' k)) 1)
  haveI : ∀ k, IsProbabilityMeasure (μ k) := fun k => by
    haveI := Xlaw_prob (n := n' k) (p := p' k); infer_instance
  have hX : AmpArr (Measure.infinitePi μ) α n' p' (fun k ω => (ω k).1) (fun k ω => (ω k).2) :=
    { prob := inferInstance
      hα := hα
      sizes := hs'
      mono := hmono
      measX := fun k => measurable_fst.comp (measurable_pi_apply k)
      measu := fun k => measurable_snd.comp (measurable_pi_apply k)
      law := fun k => by simpa using Measure.infinitePi_map_eval μ k }
  obtain ⟨k, hk⟩ := (exp_of_ae hX hB (as_main hX hθ hτ hK ha) ε hε).exists
  have := hP1 (ψ2 k)
  simp only [n', p'] at hk
  linarith

end GaussianComparison.Cascade
