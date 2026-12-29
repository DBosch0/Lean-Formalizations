/-
Paper V, `lem:functionals` (a) for `𝖳_in^Q` with a Lipschitz loss: from smooth bounded losses (`TinLip.lean`) to
Lipschitz losses, and the extension to paths.

* `TinExt.tin_close`: `|𝖳(u) − 𝖳(v)| ≤ sup|u − v|` at fixed depth.
* `TinExt.smB_mollify`: a bounded `c`-Lipschitz loss (sup norm) is uniformly within `cδ` of a smooth bounded loss whose
  partial derivatives are bounded by `c`.
* `TinExt.tinStep_lip_bdd`, `TinExt.tinStep_lip`: the Lipschitz bound `(λ/2)c²δΣ_lΣ_ab|(q_l − q'_l)_ab|` for bounded and
  then for all `c`-Lipschitz losses (clamping `u` at `±T`, `T → ∞`).
-/
import GaussianComparison.Cascade.TinLip
import GaussianComparison.W2.Mollify
import GaussianComparison.Cascade.TwoPoint

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

namespace TinExt

open TinLip

variable {k r : ℕ}

/-! ### Leaves of a Lipschitz loss -/

section Leaf

variable {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) {lam : ℝ} (hlam : 0 ≤ lam) (Q : KM k)
  (q : ℕ → KM k)

include hu in
lemma abs_u_le (y : Fin k → ℝ) : |u y| ≤ |u 0| + c * ‖y‖ := by
  have := hu.dist_le_mul y 0
  rw [Real.dist_eq, dist_zero_right] at this
  have h2 := abs_sub_abs_le_abs_sub (u y) (u 0)
  linarith

lemma norm_wq_le (ω : Branch (Fin k → ℝ) r) : ‖wq q ω‖ ≤ BM r q q * ∑ l, ‖ω l‖ := by
  unfold wq
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => (norm_mulVec_le' _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hl : (l : ℕ) ∈ range (r + 1) := Finset.mem_range.2 l.2
  exact (le_add_of_nonneg_right (sA_nonneg _)).trans
    (Finset.single_le_sum (f := fun l => sA (msq (incr q l)) + sA (msq (incr q l)))
      (fun j _ => add_nonneg (sA_nonneg _) (sA_nonneg _)) hl)

lemma wq_sub (ω ω' : Branch (Fin k → ℝ) r) : wq q ω - wq q ω' = wq q (ω - ω') := by
  unfold wq
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp [mulVec_sub, prevM]

include hu hlam in
lemma int_leaf (ω : Branch (Fin k → ℝ) r) :
    Integrable (fun ξ => exp (Hk lam u Q r q ω ξ)) (gaussV (E := Fin k) 1) := by
  have hm : Measurable fun ξ : Fin k → ℝ => exp (Hk lam u Q r q ω ξ) := by
    unfold Hk
    exact (continuous_const.mul (hu.continuous.comp (by fun_prop))).rexp.measurable
  have h0 := (expMom_gauss (E := Fin k)).exp 0 (lam * c * sA (msq (Q - q r)))
  refine (h0.const_mul (exp (lam * |u 0| + lam * c * ‖wq q ω‖))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := abs_u_le hu (wq q ω + msq (Q - q r) *ᵥ ξ)
  have h2a : ‖msq (Q - q r) *ᵥ ξ‖ ≤ sA (msq (Q - q r)) * ‖ξ‖ := norm_mulVec_le' _ _
  have h2b := norm_add_le (wq q ω) (msq (Q - q r) *ᵥ ξ)
  have h2 : ‖wq q ω + msq (Q - q r) *ᵥ ξ‖ ≤ ‖wq q ω‖ + sA (msq (Q - q r)) * ‖ξ‖ := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  have h3 : -lam * u (wq q ω + msq (Q - q r) *ᵥ ξ) ≤ lam * |u (wq q ω + msq (Q - q r) *ᵥ ξ)| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs (u (wq q ω + msq (Q - q r) *ᵥ ξ))) hlam
    linarith
  have h5 : |u (wq q ω + msq (Q - q r) *ᵥ ξ)| ≤ |u 0| + c * (‖wq q ω‖ + sA (msq (Q - q r)) * ‖ξ‖) := by
    have := mul_le_mul_of_nonneg_left h2 hc
    linarith
  have h4 : lam * |u (wq q ω + msq (Q - q r) *ᵥ ξ)| ≤
      lam * (|u 0| + c * (‖wq q ω‖ + sA (msq (Q - q r)) * ‖ξ‖)) := mul_le_mul_of_nonneg_left h5 hlam
  have e : lam * (|u 0| + c * (‖wq q ω‖ + sA (msq (Q - q r)) * ‖ξ‖)) =
      lam * |u 0| + lam * c * ‖wq q ω‖ + lam * c * sA (msq (Q - q r)) * ‖ξ‖ := by ring
  have e2 : Hk lam u Q r q ω ξ = -lam * u (wq q ω + msq (Q - q r) *ᵥ ξ) := rfl
  rw [e2]
  linarith

include hu hlam in
lemma lip_leaf : LipB (lam * c * BM r q q) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q)) := by
  refine lfE_lip (NeZero.ne _) (int_leaf hu hlam Q q) (Eventually.of_forall fun ξ ω ω' => ?_)
  have h1 := hu.dist_le_mul (wq q ω + msq (Q - q r) *ᵥ ξ) (wq q ω' + msq (Q - q r) *ᵥ ξ)
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub, wq_sub] at h1
  have h2 := norm_wq_le q (ω - ω')
  have hc : (0 : ℝ) ≤ c := c.2
  have h3 : |u (wq q ω + msq (Q - q r) *ᵥ ξ) - u (wq q ω' + msq (Q - q r) *ᵥ ξ)| ≤
      c * (BM r q q * ∑ l, ‖ω l - ω' l‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hc)
  show -lam * u _ ≤ -lam * u _ + _
  have := neg_le_of_abs_le h3
  have e : lam * c * BM r q q * ∑ i, ‖ω i - ω' i‖ = lam * (c * (BM r q q * ∑ l, ‖ω l - ω' l‖)) := by ring
  rw [e]
  nlinarith

end Leaf

/-! ### Uniformly close losses -/

theorem tin_close {u v : (Fin k → ℝ) → ℝ} {c c' : NNReal} (hu : LipschitzWith c u) (hv : LipschitzWith c' v)
    {lam : ℝ} (hlam : 0 < lam) (Q : KM k) (q : ℕ → KM k) {η : ℝ} (hη : ∀ y, |u y - v y| ≤ η) :
    |TinStep lam u Q r q - TinStep lam v Q r q| ≤ η := by
  set K := lam * (max c c' : NNReal) * BM r q q
  have hcm : (c : ℝ) ≤ (max c c' : NNReal) := by exact_mod_cast le_max_left c c'
  have hcm' : (c' : ℝ) ≤ (max c c' : NNReal) := by exact_mod_cast le_max_right c c'
  have hu' : LipschitzWith (max c c') u := hu.weaken (le_max_left _ _)
  have hv' : LipschitzWith (max c c') v := hv.weaken (le_max_right _ _)
  have hK : 0 ≤ K := by have := BM_nonneg (r := r) q q; positivity
  have hLu := lip_leaf hu' hlam.le Q q (r := r)
  have hLv := lip_leaf hv' hlam.le Q q (r := r)
  have hcmp : ∀ {f g : (Fin k → ℝ) → ℝ} {d d' : NNReal} (hf : LipschitzWith d f) (hg : LipschitzWith d' g),
      (∀ y, f y ≤ g y + η) → ∀ ω : Branch (Fin k → ℝ) r,
        lfE (gaussV (E := Fin k) 1) (Hk lam g Q r q) ω ≤ lfE (gaussV (E := Fin k) 1) (Hk lam f Q r q) ω + lam * η :=
    fun {f g d d'} hf hg hfg ω => by
      have hif := int_leaf hf hlam.le Q q ω
      have hig := int_leaf hg hlam.le Q q ω
      have hle : ∫ ξ, exp (Hk lam g Q r q ω ξ) ∂gaussV (E := Fin k) 1 ≤
          ∫ ξ, exp (Hk lam f Q r q ω ξ) * exp (lam * η) ∂gaussV (E := Fin k) 1 :=
        integral_mono hig (hif.mul_const _) fun ξ => by
          rw [← exp_add]; refine exp_le_exp.2 ?_
          simp only [Hk]
          have := hfg (wq q ω + msq (Q - q r) *ᵥ ξ); nlinarith
      rw [integral_mul_const] at hle
      have hp : 0 < ∫ ξ, exp (Hk lam g Q r q ω ξ) ∂gaussV (E := Fin k) 1 := integral_exp_pos hig
      unfold lfE
      calc log (∫ ξ, exp (Hk lam g Q r q ω ξ) ∂gaussV (E := Fin k) 1)
          ≤ log ((∫ ξ, exp (Hk lam f Q r q ω ξ) ∂gaussV (E := Fin k) 1) * exp (lam * η)) := log_le_log hp hle
        _ = _ := by rw [log_mul (integral_exp_pos hif).ne' (exp_pos _).ne', log_exp]
  have h1 := casc_le_add expMom_gauss hK hLv hLu (hcmp hu' hv' fun y => by linarith [(abs_le.1 (hη y)).2])
  have h2 := casc_le_add expMom_gauss hK hLu hLv (hcmp hv' hu' fun y => by linarith [(abs_le.1 (hη y)).1])
  simp only [TinStep_eq]
  rw [abs_le]
  have hi : 0 < lam⁻¹ := inv_pos.2 hlam
  constructor
  · have : -lam⁻¹ * casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q)) -
        -lam⁻¹ * casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam v Q r q)) ≥ -lam⁻¹ * (lam * η) := by nlinarith
    rwa [show -lam⁻¹ * (lam * η) = -η by field_simp] at this
  · have : -lam⁻¹ * casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q)) -
        -lam⁻¹ * casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam v Q r q)) ≤ lam⁻¹ * (lam * η) := by nlinarith
    rwa [show lam⁻¹ * (lam * η) = η by field_simp] at this

/-! ### Mollification -/

section Moll

open GaussianComparison.Bridge

local notation "EK" k => EuclideanSpace ℝ (Fin k)

/-- `toLp` as a continuous linear map. -/
def eL (k : ℕ) : (Fin k → ℝ) →L[ℝ] (EK k) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap

lemma eL_apply (y : Fin k → ℝ) : eL k y = WithLp.toLp 2 y := rfl

lemma eL_eq_sum (v : Fin k → ℝ) : eL k v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
  ext i
  simp [eL_apply, Pi.single_apply]

/-- A functional on `ℝ^k` (Euclidean) pulled back to `Fin k → ℝ` is `dotL` of its values on the basis. -/
lemma comp_eL (ℓ : (EK k) →L[ℝ] ℝ) : ℓ.comp (eL k) = dotL fun a => ℓ (EuclideanSpace.single a 1) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, eL_eq_sum, map_sum, map_smul, smul_eq_mul, dotL_apply, dotProduct]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

variable {φ : (EK k) → ℝ} {L δ : ℝ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : IsLip φ L)

/-- The mollified loss on `Fin k → ℝ`. -/
def uS (φ : (EK k) → ℝ) (δ : ℝ) (y : Fin k → ℝ) : ℝ := molF φ δ (eL k y)
/-- Its gradient. -/
def gS (φ : (EK k) → ℝ) (δ : ℝ) (y : Fin k → ℝ) (a : Fin k) : ℝ := molD φ δ (eL k y) (EuclideanSpace.single a 1)
/-- Its Hessian. -/
def GS (φ : (EK k) → ℝ) (δ : ℝ) (y : Fin k → ℝ) : KM k :=
  Matrix.of fun a b => fderiv ℝ (molD φ δ) (eL k y) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)

lemma norm_single_one (a : Fin k) : ‖(EuclideanSpace.single a (1 : ℝ) : EK k)‖ = 1 := by simp

include hδ hL0 hL

lemma contDiff_molD : ContDiff ℝ 2 (molD φ δ) := by
  have h3 : ContDiff ℝ 3 (molF φ δ) := contDiff_molF hδ hL0 hL
  have := h3.fderiv_right (m := 2) (by norm_num)
  rwa [fderiv_molF hδ hL0 hL] at this

lemma norm_molD_le (x : EK k) : ‖molD φ δ x‖ ≤ L := by
  rw [← fderiv_molF hδ hL0 hL]
  refine norm_fderiv_le_of_lip' ℝ hL0 (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]; exact molF_lip hδ hL0 hL z x

lemma norm_fderiv_molD_le (x : EK k) : ‖fderiv ℝ (molD φ δ) x‖ ≤ cK (Fin k) * L / δ := by
  have hc : 0 ≤ cK (Fin k) * L / δ := by have := cK_nonneg (K := Fin k); positivity
  exact norm_fderiv_le_of_lip' ℝ hc (Eventually.of_forall fun z => molD_lip hδ hL0 hL z x)

/-- **The mollified loss is a smooth bounded loss** with gradient bound `L`. -/
lemma smB_mollify {T : ℝ} (hT : ∀ x, |φ x| ≤ T) :
    SmB (uS φ δ) (gS φ δ) (GS φ δ) (T + L * δ) L (cK (Fin k) * L / δ) where
  du y := by
    have := (hasFDerivAt_molF hδ hL0 hL (eL k y)).comp y (eL k).hasFDerivAt
    rwa [comp_eL] at this
  dg y a := by
    have h1 : HasFDerivAt (molD φ δ) (fderiv ℝ (molD φ δ) (eL k y)) (eL k y) :=
      ((contDiff_molD hδ hL0 hL).differentiable (by norm_num) _).hasFDerivAt
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp _ h1).comp y
      (eL k).hasFDerivAt
    have e : ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).comp
        (fderiv ℝ (molD φ δ) (eL k y))).comp (eL k) = dotL (GS φ δ y a) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have := congrArg (fun ℓ : (Fin k → ℝ) →L[ℝ] ℝ => ℓ v)
        (comp_eL (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).comp
          (fderiv ℝ (molD φ δ) (eL k y)))))
      exact this
    exact h2.congr_fderiv e
  cG := by
    have hc : Continuous (fderiv ℝ (molD φ δ)) := (contDiff_molD hδ hL0 hL).continuous_fderiv (by norm_num)
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [GS, Matrix.of_apply]
    exact ((hc.comp (eL k).continuous).clm_apply continuous_const).clm_apply continuous_const
  bu y := by
    have h1 := molF_approx hδ hL0 hL (eL k y)
    have h2 := hT (eL k y)
    unfold uS
    have := abs_sub_abs_le_abs_sub (molF φ δ (eL k y)) (φ (eL k y))
    linarith
  bg y a := by
    unfold gS
    refine ((molD φ δ (eL k y)).le_opNorm _).trans ?_
    rw [norm_single_one, mul_one]
    exact norm_molD_le hδ hL0 hL _
  bG y a b := by
    simp only [GS, Matrix.of_apply]
    refine ((fderiv ℝ (molD φ δ) (eL k y) (EuclideanSpace.single b 1)).le_opNorm _).trans ?_
    rw [norm_single_one, mul_one]
    refine ((fderiv ℝ (molD φ δ) (eL k y)).le_opNorm _).trans ?_
    rw [norm_single_one, mul_one]
    exact norm_fderiv_molD_le hδ hL0 hL _
  nn1 := hL0

lemma uS_close (y : Fin k → ℝ) : |uS φ δ y - φ (eL k y)| ≤ L * δ := molF_approx hδ hL0 hL _

end Moll

/-! ### The Lipschitz bound for Lipschitz losses -/

section LipBound

open GaussianComparison.Bridge

/-- The partial sums `δ Σ_{l ≤ r} Σ_ab |(q_l − q'_l)_ab|`. -/
def dS (r : ℕ) (q q' : ℕ → KM k) : ℝ := dl r * ∑ i ∈ range (r + 1), ∑ a, ∑ b, |(q i - q' i) a b|

lemma dS_nonneg (r : ℕ) (q q' : ℕ → KM k) : 0 ≤ dS r q q' := by
  unfold dS dl; positivity

lemma lip_of_SmB {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
    (h : SmB u g G B0 B1 B2) : LipschitzWith (k * B1).toNNReal u :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) h.nn1)]
    exact h.lip y y'

/-- **Bounded Lipschitz losses.** -/
theorem tinStep_lip_bdd {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) {T : ℝ} (hT : ∀ y, |u y| ≤ T)
    {lam : ℝ} (hlam : 0 < lam) {Q : KM k} {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q')
    (hQ : (Q - q r).PosSemidef) (hQ' : (Q - q' r).PosSemidef) :
    |TinStep lam u Q r q - TinStep lam u Q r q'| ≤ lam / 2 * c ^ 2 * dS r q q' := by
  set φ : EuclideanSpace ℝ (Fin k) → ℝ := fun x => u (WithLp.ofLp x)
  have hc : (0 : ℝ) ≤ c := c.2
  have hφ : IsLip φ c := fun a b => by
    have h1 := hu.dist_le_mul (WithLp.ofLp a) (WithLp.ofLp b)
    rw [Real.dist_eq, dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (a - b) i
    simpa using this
  have hφT : ∀ x, |φ x| ≤ T := fun x => hT _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (2 * c + 1)
  have hδ : 0 < δ := by positivity
  have hS := smB_mollify hδ hc hφ hφT
  have hv := lip_of_SmB hS
  have hclose : ∀ y, |u y - uS φ δ y| ≤ c * δ := fun y => by
    rw [abs_sub_comm]; exact uS_close hδ hc hφ y
  have h1 := tin_close hu hv hlam Q q hclose (r := r)
  have h2 := tin_close hu hv hlam Q q' hclose (r := r)
  have h3 := tinStep_lip_smooth hS hlam hq hq' hQ hQ'
  have e : (2 * c + 1) * δ = ε := by simp only [δ]; field_simp
  have h4 : |TinStep lam u Q r q - TinStep lam u Q r q'| ≤
      |TinStep lam u Q r q - TinStep lam (uS φ δ) Q r q| + |TinStep lam (uS φ δ) Q r q - TinStep lam (uS φ δ) Q r q'| +
        |TinStep lam (uS φ δ) Q r q' - TinStep lam u Q r q'| := by
    have := abs_sub_le (TinStep lam u Q r q) (TinStep lam (uS φ δ) Q r q) (TinStep lam u Q r q')
    have h' := abs_sub_le (TinStep lam (uS φ δ) Q r q) (TinStep lam (uS φ δ) Q r q') (TinStep lam u Q r q')
    linarith
  rw [abs_sub_comm (TinStep lam (uS φ δ) Q r q')] at h4
  unfold dS
  nlinarith

/-- `u` clamped to `[−T, T]`. -/
def clampU (T : ℝ) (u : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) : ℝ := max (min (u y) T) (-T)

lemma clampU_lip {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) (T : ℝ) :
    LipschitzWith c (clampU T u) :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← Real.dist_eq]
    exact hu.dist_le_mul y y'

lemma clampU_abs_le {u : (Fin k → ℝ) → ℝ} {T : ℝ} (hT : 0 ≤ T) (y : Fin k → ℝ) : |clampU T u y| ≤ T := by
  unfold clampU
  rw [abs_le]
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by linarith)

lemma clampU_abs_le' {u : (Fin k → ℝ) → ℝ} {T : ℝ} (hT : 0 ≤ T) (y : Fin k → ℝ) : |clampU T u y| ≤ |u y| := by
  unfold clampU
  rw [abs_le]
  have := abs_nonneg (u y)
  have h1 := neg_abs_le (u y)
  have h2 := le_abs_self (u y)
  constructor
  · refine le_max_of_le_left (le_min h1 (by linarith))
  · refine max_le ((min_le_left _ _).trans h2) (by linarith)

lemma clampU_eq {u : (Fin k → ℝ) → ℝ} {T : ℝ} {y : Fin k → ℝ} (h : |u y| ≤ T) : clampU T u y = u y := by
  unfold clampU
  rw [abs_le] at h
  rw [min_eq_left h.2, max_eq_left h.1]

/-- The leaves of the clamped losses converge. -/
lemma lfE_clamp_tendsto {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) {lam : ℝ} (hlam : 0 ≤ lam)
    (Q : KM k) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) :
    Tendsto (fun T : ℕ => lfE (gaussV (E := Fin k) 1) (Hk lam (clampU T u) Q r q) ω) atTop
      (𝓝 (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q) ω)) := by
  have hna : LipschitzWith c fun y => -|u y| := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq, neg_sub_neg, abs_sub_comm]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [← Real.dist_eq]; exact hu.dist_le_mul y y')
  have hdom := int_leaf hna hlam Q q ω
  have hint : Tendsto (fun T : ℕ => ∫ ξ, exp (Hk lam (clampU T u) Q r q ω ξ) ∂gaussV (E := Fin k) 1) atTop
      (𝓝 (∫ ξ, exp (Hk lam u Q r q ω ξ) ∂gaussV (E := Fin k) 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ => exp (Hk lam (fun y => -|u y|) Q r q ω ξ))
      (fun T => (int_leaf (clampU_lip hu T) hlam Q q ω).aestronglyMeasurable) hdom (fun T => ?_) ?_
    · refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      refine exp_le_exp.2 ?_
      simp only [Hk]
      have h1 := clampU_abs_le' (u := u) (Nat.cast_nonneg T) (wq q ω + msq (Q - q r) *ᵥ ξ)
      have h2 := neg_abs_le (clampU T u (wq q ω + msq (Q - q r) *ᵥ ξ))
      nlinarith
    · refine Eventually.of_forall fun ξ => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |u (wq q ω + msq (Q - q r) *ᵥ ξ)|
      filter_upwards [eventually_ge_atTop N] with T hT
      simp only [Hk]
      rw [clampU_eq (hN.trans (by exact_mod_cast hT))]
  exact ((Real.continuousAt_log (integral_exp_pos (int_leaf hu hlam Q q ω)).ne').tendsto).comp hint

/-- `𝖳(u_T) → 𝖳(u)` for the clamped losses. -/
lemma tinStep_clamp_tendsto {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) {lam : ℝ} (hlam : 0 < lam)
    (Q : KM k) (q : ℕ → KM k) :
    Tendsto (fun T : ℕ => TinStep lam (clampU T u) Q r q) atTop (𝓝 (TinStep lam u Q r q)) := by
  simp only [TinStep_eq]
  refine Tendsto.const_mul _ ?_
  have hK : 0 ≤ lam * c * BM r q q := by have := BM_nonneg (r := r) q q; have := c.2; positivity
  exact casc_tendsto_of_lip hK expMom_gauss (Eventually.of_forall fun T => lip_leaf (clampU_lip hu T) hlam.le Q q)
    (lip_leaf hu hlam.le Q q) fun ω => lfE_clamp_tendsto hu hlam.le Q q ω

/-- **`𝖳_in^Q` is Lipschitz at fixed depth, for a `c`-Lipschitz loss** (sup norm on `ℝ^k`). -/
theorem tinStep_lip {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u)
    {lam : ℝ} (hlam : 0 < lam) {Q : KM k} {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q')
    (hQ : (Q - q r).PosSemidef) (hQ' : (Q - q' r).PosSemidef) :
    |TinStep lam u Q r q - TinStep lam u Q r q'| ≤ lam / 2 * c ^ 2 * dS r q q' := by
  have hl := ((tinStep_clamp_tendsto hu hlam Q q (r := r)).sub (tinStep_clamp_tendsto hu hlam Q q' (r := r))).abs
  exact le_of_tendsto' hl fun T =>
    tinStep_lip_bdd (clampU_lip hu T) (clampU_abs_le (Nat.cast_nonneg T)) hlam hq hq' hQ hQ'

end LipBound

/-! ### Across depths, and the extension to paths -/

section Ext

lemma sumabs_le_nF (A : KM k) : ∑ a, ∑ b, |A a b| ≤ k * nF A := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k × Fin k)) (fun x => |A x.1 x.2|) fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product] at hcs
  dsimp only at hcs
  have hf : ∑ x : Fin k, ∑ y : Fin k, A x y ^ 2 = frob A A := by
    unfold frob; simp only [pow_two]
  rw [hf] at hcs
  have hS : 0 ≤ ∑ a, ∑ b, |A a b| := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  unfold nF
  rw [show (k : ℝ) * √(frob A A) = √((k * k : ℝ) * frob A A) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self hk]]
  refine Real.le_sqrt_of_sq_le ?_
  push_cast at hcs
  linarith

lemma dS_le (r : ℕ) (q q' : ℕ → KM k) : dS r q q' ≤ k * (dl r * ∑ i ∈ range (r + 1), nF (q i - q' i)) := by
  unfold dS
  have hdl : 0 ≤ dl r := by unfold dl; positivity
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := sumabs_le_nF (q i - q' i)
  nlinarith

variable {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) {lam : ℝ} (hlam : 0 < lam)

include hu hlam in
theorem tinStep_refine (Q : KM k) (q : ℕ → KM k) {N r M : ℕ} (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M) :
    TinStep lam u Q N (rfq M q) = TinStep lam u Q r q := by
  let ι : Fin (r + 1) → Fin (N + 1) := fun j => ⟨j * M, by have := j.2; nlinarith⟩
  have hι : ∀ j, (ι j : ℕ) = j * M := fun j => rfl
  have hNM : N / M = r := by
    have : (r + 1) * M = r * M + M := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hL : ∀ ω, lfE (gaussV (E := Fin k) 1) (Hk lam u Q N (rfq M q)) ω =
      lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q) fun j => ω (ι j) := fun ω => by
    simp only [lfE, Hk, wq_refine hM hN ι hι q ω]
    simp only [rfq, hNM]
  have hK : 0 ≤ lam * c * BM r q q := by have := BM_nonneg (r := r) q q; have := c.2; positivity
  simp only [TinStep_eq]
  rw [casc_refine (P₀ := gaussV (E := Fin k) 1) expMom_gauss hM hN ι hι hL hK (lip_leaf hu hlam.le Q q)]

/-- The constant `λc²k/2`. -/
def CT (lam : ℝ) (c : NNReal) (k : ℕ) : ℝ := lam / 2 * c ^ 2 * k

lemma CT_nonneg (hlam : 0 ≤ lam) : 0 ≤ CT lam c k := by unfold CT; positivity

include hu hlam in
/-- **Across depths**: `|𝖳(a) − 𝖳(b)| ≤ (λc²k/2) ∫‖a − b‖_F` for step paths of any depths. -/
theorem tinStep_dist {Q : KM k} {R R' : ℕ} {a b : ℕ → KM k} (ha : MonoT R a) (hb : MonoT R' b)
    (hQa : (Q - a R).PosSemidef) (hQb : (Q - b R').PosSemidef) :
    |TinStep lam u Q R a - TinStep lam u Q R' b| ≤ CT lam c k * L1d (stp R a) (stp R' b) := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = (R + 1) * (R' + 1) := ⟨(R + 1) * (R' + 1) - 1, by
    have : 1 ≤ (R + 1) * (R' + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega⟩
  have hN' : N + 1 = (R' + 1) * (R + 1) := by rw [hN]; ring
  rw [← tinStep_refine hu hlam Q a (by omega) hN, ← tinStep_refine hu hlam Q b (by omega) hN', L1d_stp hN]
  have hNa : rfq (R' + 1) a N = a R := by
    simp only [rfq]; congr 1
    have : (R + 1) * (R' + 1) = R * (R' + 1) + (R' + 1) := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hNb : rfq (R + 1) b N = b R' := by
    simp only [rfq]; congr 1
    have : (R' + 1) * (R + 1) = R' * (R + 1) + (R + 1) := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have h := tinStep_lip hu hlam (ha.rfq (by omega) hN) (hb.rfq (by omega) hN') (by rwa [hNa]) (by rwa [hNb])
  refine h.trans ?_
  have := dS_le N (rfq (R' + 1) a) (rfq (R + 1) b)
  have hc : 0 ≤ lam / 2 * (c : ℝ) ^ 2 := by positivity
  calc lam / 2 * (c : ℝ) ^ 2 * dS N (rfq (R' + 1) a) (rfq (R + 1) b)
      ≤ lam / 2 * (c : ℝ) ^ 2 * (k * (dl N * ∑ i ∈ range (N + 1), nF (rfq (R' + 1) a i - rfq (R + 1) b i))) :=
        mul_le_mul_of_nonneg_left this hc
    _ = _ := by unfold CT; ring

lemma smp_le_Q {q : ℝ → KM k} {Q : KM k} (hQ : ∀ s ∈ Set.Ico (0 : ℝ) 1, (Q - q s).PosSemidef) (R : ℕ) :
    (Q - smp R q R).PosSemidef := hQ _ (zt_mem le_rfl)

include hu hlam in
/-- The samples converge at rate `δ`. -/
theorem tin_tendsto {Q : KM k} {q : ℝ → KM k} {T : ℝ} (hq : WPath q T)
    (hQ : ∀ s ∈ Set.Ico (0 : ℝ) 1, (Q - q s).PosSemidef) :
    Tendsto (fun r => TinStep lam u Q r (smp r q)) atTop (𝓝 (TinQ lam u Q q)) ∧
      ∀ r, |TinStep lam u Q r (smp r q) - TinQ lam u Q q| ≤ CT lam c k * (k * (T - trK (q 0))) * dl r := by
  set v := fun r => TinStep lam u Q r (smp r q) with hv
  set C := CT lam c k * (k * (T - trK (q 0)))
  have hC : 0 ≤ C := mul_nonneg (CT_nonneg hlam.le) (mul_nonneg (Nat.cast_nonneg _) hq.C_nonneg)
  have hcl : ∀ R R', |v R - v R'| ≤ C * (dl R + dl R') := fun R R' => by
    refine (tinStep_dist hu hlam (hq.monoT R) (hq.monoT R') (smp_le_Q hQ R) (smp_le_Q hQ R')).trans ?_
    simp only [C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by have := hq.L1d_smp R R'; linarith) (CT_nonneg hlam.le)
  have hcau : CauchySeq v := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hcl n N
    have h2 := dl_anti hn
    have h3 : 2 * C * dl N < ε := by
      unfold dl
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have ht : Tendsto v atTop (𝓝 (TinQ lam u Q q)) := tendsto_nhds_limUnder ⟨L, hL⟩
  refine ⟨ht, fun r => ?_⟩
  have h1 : Tendsto (fun R' => |v r - v R'|) atTop (𝓝 |v r - TinQ lam u Q q|) := (tendsto_const_nhds.sub ht).abs
  have h2 : Tendsto (fun R' => C * (dl r + dl R')) atTop (𝓝 (C * dl r)) := by
    simpa using (tendsto_const_nhds.add dl_tendsto).const_mul C
  exact le_of_tendsto_of_tendsto' h1 h2 fun R' => hcl r R'

lemma stp_le {Q : KM k} {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (hQ : (Q - q r).PosSemidef) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, (Q - stp r q s).PosSemidef := fun s hs => by
  have h := hq.le_last (floor_cell (R := r) hs).1
  have e : Q - stp r q s = (Q - q r) + (q r - q ⌊s * (r + 1)⌋₊) := by simp only [stp]; abel
  rw [e]; exact hQ.add h

include hu hlam in
theorem tinQ_stp {Q : KM k} {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (hQ : (Q - q r).PosSemidef) :
    TinQ lam u Q (stp r q) = TinStep lam u Q r q := by
  have ht := (tin_tendsto hu hlam (WPath.stp hq) (stp_le hq hQ)).1
  have hg : Tendsto (fun M : ℕ => (r + 1) * (M + 1) - 1) atTop atTop :=
    tendsto_atTop_mono (fun M => by
      have : M + 1 ≤ (r + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
      show M ≤ _; omega) tendsto_id
  have hc : ∀ M : ℕ, TinStep lam u Q ((r + 1) * (M + 1) - 1) (smp ((r + 1) * (M + 1) - 1) (stp r q)) =
      TinStep lam u Q r q := fun M => by
    have hR : (r + 1) * (M + 1) - 1 + 1 = (r + 1) * (M + 1) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
    rw [smp_stp hR, tinStep_refine hu hlam Q q (by omega) hR]
  exact tendsto_nhds_unique ((ht.comp hg).congr hc) tendsto_const_nhds

include hu hlam in
theorem tinQ_lip {Q : KM k} {q q' : ℝ → KM k} (hq : q ∈ QLe Q) (hq' : q' ∈ QLe Q) :
    |TinQ lam u Q q - TinQ lam u Q q'| ≤ CT lam c k * L1d q q' := by
  obtain ⟨T, hT⟩ := QP.wpath hq.1
  obtain ⟨T', hT'⟩ := QP.wpath hq'.1
  have hlim := (((tin_tendsto hu hlam hT hq.2).1).sub (tin_tendsto hu hlam hT' hq'.2).1).abs
  have hb : Tendsto (fun R => CT lam c k * (L1d q q' + k * dl R * ((T - trK (q 0)) + (T' - trK (q' 0))))) atTop
      (𝓝 (CT lam c k * L1d q q')) := by
    have := (tendsto_const_nhds (x := L1d q q')).add
      ((dl_tendsto.const_mul (k : ℝ)).mul_const ((T - trK (q 0)) + (T' - trK (q' 0))))
    simpa using this.const_mul (CT lam c k)
  exact le_of_tendsto_of_tendsto' hlim hb fun R =>
    (tinStep_dist hu hlam (hT.monoT R) (hT'.monoT R) (smp_le_Q hq.2 R) (smp_le_Q hq'.2 R)).trans
      (mul_le_mul_of_nonneg_left (hT.L1d_smp_two hT' R (hT.nF_intg hT')) (CT_nonneg hlam.le))

end Ext

/-! ### Changing the leaf covariance -/

section LeafCov

/-- The exponent with a general leaf matrix `A`. -/
def HA (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (A : KM k) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (ξ : Fin k → ℝ) : ℝ :=
  -lam * u (wq q ω + A *ᵥ ξ)

/-- `𝖳` with leaf matrix `A`. -/
def TinA (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (A : KM k) (r : ℕ) (q : ℕ → KM k) : ℝ :=
  -lam⁻¹ * casc (r := r) (gK k) (lfE (gaussV (E := Fin k) 1) (HA lam u A q))

lemma TinStep_eq_A (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (r : ℕ) (q : ℕ → KM k) :
    TinStep lam u Q r q = TinA lam u (msq (Q - q r)) r q := rfl

/-- `M(K) = E[‖ξ‖e^{(K+1)‖ξ‖}] / E[e^{−K‖ξ‖}]`. -/
def Mk (k : ℕ) (K : ℝ) : ℝ :=
  (∫ ξ, ‖ξ‖ * exp ((K + 1) * ‖ξ‖) ∂gaussV (E := Fin k) 1) / ∫ ξ, exp (-K * ‖ξ‖) ∂gaussV (E := Fin k) 1

lemma int_nexp (a : ℝ) : Integrable (fun ξ : Fin k → ℝ => ‖ξ‖ * exp (a * ‖ξ‖)) (gaussV (E := Fin k) 1) := by
  refine ((expMom_gauss (E := Fin k)).exp 0 (a + 1)).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul, exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖ξ‖]) (exp_pos _).le

lemma Mk_nonneg (K : ℝ) : 0 ≤ Mk k K := by
  unfold Mk
  exact div_nonneg (integral_nonneg fun ξ => by positivity) (integral_nonneg fun ξ => (exp_pos _).le)

lemma exp_mul_le {β x : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hx : 0 ≤ x) : exp (β * x) ≤ 1 + β * x * exp x := by
  have h1 := Real.add_one_le_exp (-(β * x))
  have h2 : exp (β * x) ≤ exp x := exp_le_exp.2 (by nlinarith)
  have h3 : (1 - β * x) * exp (β * x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (β * x)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith
  have h4 : 0 ≤ β * x := mul_nonneg hβ hx
  nlinarith

variable {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) {lam : ℝ} (hlam : 0 ≤ lam) (q : ℕ → KM k)

include hu hlam in
lemma int_leafA (A : KM k) (ω : Branch (Fin k → ℝ) r) :
    Integrable (fun ξ => exp (HA lam u A q ω ξ)) (gaussV (E := Fin k) 1) := by
  have hm : Measurable fun ξ : Fin k → ℝ => exp (HA lam u A q ω ξ) := by
    unfold HA
    exact (continuous_const.mul (hu.continuous.comp (by fun_prop))).rexp.measurable
  have h0 := (expMom_gauss (E := Fin k)).exp 0 (lam * c * sA A)
  refine (h0.const_mul (exp (lam * |u 0| + lam * c * ‖wq q ω‖))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := abs_u_le hu (wq q ω + A *ᵥ ξ)
  have h2a : ‖A *ᵥ ξ‖ ≤ sA A * ‖ξ‖ := norm_mulVec_le' _ _
  have h2b := norm_add_le (wq q ω) (A *ᵥ ξ)
  have h2 : ‖wq q ω + A *ᵥ ξ‖ ≤ ‖wq q ω‖ + sA A * ‖ξ‖ := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  have h3 : -lam * u (wq q ω + A *ᵥ ξ) ≤ lam * |u (wq q ω + A *ᵥ ξ)| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs (u (wq q ω + A *ᵥ ξ))) hlam
    linarith
  have h5 : |u (wq q ω + A *ᵥ ξ)| ≤ |u 0| + c * (‖wq q ω‖ + sA A * ‖ξ‖) := by
    have := mul_le_mul_of_nonneg_left h2 hc
    linarith
  have h4 : lam * |u (wq q ω + A *ᵥ ξ)| ≤ lam * (|u 0| + c * (‖wq q ω‖ + sA A * ‖ξ‖)) :=
    mul_le_mul_of_nonneg_left h5 hlam
  have e : lam * (|u 0| + c * (‖wq q ω‖ + sA A * ‖ξ‖)) =
      lam * |u 0| + lam * c * ‖wq q ω‖ + lam * c * sA A * ‖ξ‖ := by ring
  have e2 : HA lam u A q ω ξ = -lam * u (wq q ω + A *ᵥ ξ) := rfl
  rw [e2]
  linarith

include hu hlam in
lemma lip_leafA (A : KM k) : LipB (lam * c * BM r q q) (lfE (gaussV (E := Fin k) 1) (HA (r := r) lam u A q)) := by
  refine lfE_lip (NeZero.ne _) (int_leafA hu hlam q A) (Eventually.of_forall fun ξ ω ω' => ?_)
  have h1 := hu.dist_le_mul (wq q ω + A *ᵥ ξ) (wq q ω' + A *ᵥ ξ)
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub, wq_sub] at h1
  have h2 := norm_wq_le q (ω - ω')
  have hc : (0 : ℝ) ≤ c := c.2
  have h3 : |u (wq q ω + A *ᵥ ξ) - u (wq q ω' + A *ᵥ ξ)| ≤ c * (BM r q q * ∑ l, ‖ω l - ω' l‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hc)
  show -lam * u _ ≤ -lam * u _ + _
  have := neg_le_of_abs_le h3
  have e : lam * c * BM r q q * ∑ i, ‖ω i - ω' i‖ = lam * (c * (BM r q q * ∑ l, ‖ω l - ω' l‖)) := by ring
  rw [e]
  nlinarith

include hu hlam in
/-- **Coupling the leaf variables**: `L_A ≤ L_{A'} + β M(λcB)`, `β = λc·sA(A − A') ≤ 1`. -/
lemma leaf_cov_le {A A' : KM k} {B : ℝ} (hA' : sA A' ≤ B) (hβ : lam * c * sA (A - A') ≤ 1)
    (ω : Branch (Fin k → ℝ) r) :
    lfE (gaussV (E := Fin k) 1) (HA lam u A q) ω ≤
      lfE (gaussV (E := Fin k) 1) (HA lam u A' q) ω + lam * c * sA (A - A') * Mk k (lam * c * B) := by
  set γ := gaussV (E := Fin k) 1
  set β := lam * c * sA (A - A')
  set K := lam * c * B
  have hc : (0 : ℝ) ≤ c := c.2
  have hβ0 : 0 ≤ β := by have := sA_nonneg (A - A'); positivity
  have hB : 0 ≤ B := (sA_nonneg _).trans hA'
  have hK : 0 ≤ K := by positivity
  set g := fun ξ => HA lam u A' q ω ξ
  set f := fun ξ => HA lam u A q ω ξ
  have hfg : ∀ ξ, f ξ ≤ g ξ + β * ‖ξ‖ := fun ξ => by
    have h1 := hu.dist_le_mul (wq q ω + A' *ᵥ ξ) (wq q ω + A *ᵥ ξ)
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mulVec] at h1
    have h2 := norm_mulVec_le' (A' - A) ξ
    have h3 : sA (A' - A) = sA (A - A') := by
      unfold sA
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => by
        rw [Matrix.sub_apply, Matrix.sub_apply, abs_sub_comm]
    have h4 := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hc))
    simp only [f, g, HA, β]
    rw [h3] at h4
    nlinarith
  have hg0 : ∀ ξ, |g ξ - g 0| ≤ K * ‖ξ‖ := fun ξ => by
    have h1 := hu.dist_le_mul (wq q ω + A' *ᵥ ξ) (wq q ω + A' *ᵥ 0)
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, mulVec_zero, sub_zero] at h1
    have h2 := (norm_mulVec_le' A' ξ).trans (mul_le_mul_of_nonneg_right hA' (norm_nonneg _))
    simp only [g, HA, K]
    rw [show -lam * u (wq q ω + A' *ᵥ ξ) - -lam * u (wq q ω + A' *ᵥ 0) =
      -lam * (u (wq q ω + A' *ᵥ ξ) - u (wq q ω + A' *ᵥ 0)) by ring, abs_mul, abs_neg, abs_of_nonneg hlam,
      mulVec_zero]
    have := h1.trans (mul_le_mul_of_nonneg_left h2 hc)
    calc lam * |u (wq q ω + A' *ᵥ ξ) - u (wq q ω + 0)| ≤ lam * (c * (B * ‖ξ‖)) := by
          rw [add_zero]; rw [add_zero] at this; exact mul_le_mul_of_nonneg_left this hlam
      _ = lam * c * B * ‖ξ‖ := by ring
  have hif := int_leafA hu hlam q A ω
  have hig := int_leafA hu hlam q A' ω
  have hiN := int_nexp (k := k) (K + 1)
  have hin : Integrable (fun ξ => exp (g ξ) * (‖ξ‖ * exp ‖ξ‖)) γ := by
    refine (hiN.const_mul (exp (g 0))).mono' ((hig.aestronglyMeasurable).mul (by fun_prop)) ?_
    refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : exp (g ξ) ≤ exp (g 0) * exp (K * ‖ξ‖) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith [(abs_le.1 (hg0 ξ)).2])
    calc exp (g ξ) * (‖ξ‖ * exp ‖ξ‖) ≤ exp (g 0) * exp (K * ‖ξ‖) * (‖ξ‖ * exp ‖ξ‖) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = exp (g 0) * (‖ξ‖ * exp ((K + 1) * ‖ξ‖)) := by rw [add_mul, one_mul, exp_add]; ring
  -- the three integral bounds
  have s1 : ∫ ξ, exp (f ξ) ∂γ ≤ (∫ ξ, exp (g ξ) ∂γ) + β * ∫ ξ, exp (g ξ) * (‖ξ‖ * exp ‖ξ‖) ∂γ := by
    rw [← integral_const_mul, ← integral_add hig (hin.const_mul β)]
    refine integral_mono hif (hig.add (hin.const_mul β)) fun ξ => ?_
    have h1 : exp (f ξ) ≤ exp (g ξ) * exp (β * ‖ξ‖) := by rw [← exp_add]; exact exp_le_exp.2 (hfg ξ)
    have h2 := exp_mul_le hβ0 hβ (norm_nonneg ξ)
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (g ξ)).le
    simp only
    nlinarith
  have s2 : ∫ ξ, exp (g ξ) * (‖ξ‖ * exp ‖ξ‖) ∂γ ≤ exp (g 0) * ∫ ξ, ‖ξ‖ * exp ((K + 1) * ‖ξ‖) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono hin (hiN.const_mul _) fun ξ => ?_
    have : exp (g ξ) ≤ exp (g 0) * exp (K * ‖ξ‖) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith [(abs_le.1 (hg0 ξ)).2])
    calc exp (g ξ) * (‖ξ‖ * exp ‖ξ‖) ≤ exp (g 0) * exp (K * ‖ξ‖) * (‖ξ‖ * exp ‖ξ‖) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = exp (g 0) * (‖ξ‖ * exp ((K + 1) * ‖ξ‖)) := by rw [add_mul, one_mul, exp_add]; ring
  have hie : Integrable (fun ξ : Fin k → ℝ => exp (-K * ‖ξ‖)) γ := (expMom_gauss (E := Fin k)).exp 0 (-K)
  have s3 : exp (g 0) * ∫ ξ, exp (-K * ‖ξ‖) ∂γ ≤ ∫ ξ, exp (g ξ) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono (hie.const_mul _) hig fun ξ => ?_
    rw [← exp_add]; exact exp_le_exp.2 (by linarith [(abs_le.1 (hg0 ξ)).1])
  have hZ : 0 < ∫ ξ, exp (-K * ‖ξ‖) ∂γ := integral_exp_pos hie
  have hZg : 0 < ∫ ξ, exp (g ξ) ∂γ := integral_exp_pos hig
  have hM : exp (g 0) * ∫ ξ, ‖ξ‖ * exp ((K + 1) * ‖ξ‖) ∂γ ≤ (∫ ξ, exp (g ξ) ∂γ) * Mk k K := by
    unfold Mk
    rw [mul_div_assoc', le_div_iff₀ hZ]
    have hN : 0 ≤ ∫ ξ, ‖ξ‖ * exp ((K + 1) * ‖ξ‖) ∂γ := integral_nonneg fun ξ => by positivity
    nlinarith
  have hfin : ∫ ξ, exp (f ξ) ∂γ ≤ (∫ ξ, exp (g ξ) ∂γ) * (1 + β * Mk k K) := by nlinarith
  have hMk := Mk_nonneg (k := k) K
  unfold lfE
  calc log (∫ ξ, exp (f ξ) ∂γ) ≤ log ((∫ ξ, exp (g ξ) ∂γ) * (1 + β * Mk k K)) :=
        log_le_log (integral_exp_pos hif) hfin
    _ = log (∫ ξ, exp (g ξ) ∂γ) + log (1 + β * Mk k K) := log_mul hZg.ne' (by positivity)
    _ ≤ log (∫ ξ, exp (g ξ) ∂γ) + β * Mk k K := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + β * Mk k K by positivity)
        linarith

include hu in
/-- **`𝖳` is Lipschitz in the leaf matrix**: `|𝖳_A − 𝖳_{A'}| ≤ c·sA(A − A')·M(λcB)`. -/
theorem tinA_cov (hlam : 0 < lam) {A A' : KM k} {B : ℝ} (hA : sA A ≤ B) (hA' : sA A' ≤ B)
    (hβ : lam * c * sA (A - A') ≤ 1) :
    |TinA lam u A r q - TinA lam u A' r q| ≤ c * sA (A - A') * Mk k (lam * c * B) := by
  have hβ' : lam * c * sA (A' - A) ≤ 1 := by
    have h3 : sA (A' - A) = sA (A - A') := by
      unfold sA
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => by
        rw [Matrix.sub_apply, Matrix.sub_apply, abs_sub_comm]
    rwa [h3]
  have h3 : sA (A' - A) = sA (A - A') := by
    unfold sA
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => by
      rw [Matrix.sub_apply, Matrix.sub_apply, abs_sub_comm]
  have hK : 0 ≤ lam * c * BM r q q := by have := BM_nonneg (r := r) q q; have := c.2; positivity
  have h1 := casc_le_add expMom_gauss hK (lip_leafA hu hlam.le q A) (lip_leafA hu hlam.le q A')
    (leaf_cov_le hu hlam.le q hA' hβ)
  have h2 := casc_le_add expMom_gauss hK (lip_leafA hu hlam.le q A') (lip_leafA hu hlam.le q A)
    (leaf_cov_le hu hlam.le q hA hβ')
  rw [h3] at h2
  unfold TinA
  set D := lam * c * sA (A - A') * Mk k (lam * c * B)
  have e : c * sA (A - A') * Mk k (lam * c * B) = lam⁻¹ * D := by simp only [D]; field_simp
  rw [e, abs_le]
  have hi : 0 < lam⁻¹ := inv_pos.2 hlam
  constructor <;> nlinarith

end LeafCov

/-! ### Continuity in `(Q, q)` -/

section QCont

/-- PSD matrices with entries at most `R`. -/
def SR (k : ℕ) (R : ℝ) : Set (KM k) := {A | A.PosSemidef ∧ ∀ i j, |A i j| ≤ R}

lemma isClosed_psdK : IsClosed {S : KM k | S.PosSemidef} := by
  have : {S : KM k | S.PosSemidef} = {S | Sᵀ = S} ∩ ⋂ w : Fin k → ℝ, {S | 0 ≤ w ⬝ᵥ (S *ᵥ w)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [posSemidef_iff_dotProduct_mulVec]
    simp only [star_trivial, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [this]
  exact (isClosed_eq (by fun_prop) continuous_id).inter
    (isClosed_iInter fun w => isClosed_le continuous_const (by fun_prop))

lemma SR_compact (R : ℝ) : IsCompact (SR k R) := by
  have hc : IsClosed (SR k R) := by
    have h2 : IsClosed {A : KM k | ∀ i j, |A i j| ≤ R} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((continuous_id.matrix_elem i j).abs) continuous_const
    exact isClosed_psdK.inter h2
  have h : IsCompact (Set.univ.pi fun _ : Fin k => Set.univ.pi fun _ : Fin k => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact h.of_isClosed_subset hc fun A hA i _ j _ => abs_le.1 (hA.2 i j)

lemma msq_contOn (R : ℝ) : ContinuousOn (fun A : KM k => msq A) (SR k R) :=
  (Bridge.cont_sqrt_psd (K := Fin k)).mono fun A hA => hA.1

lemma msq_bdd (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ A ∈ SR k R, sA (msq A) ≤ B := by
  have hc : ContinuousOn (fun A : KM k => sA (msq A)) (SR k R) := by
    have : Continuous fun A : KM k => sA A := by unfold sA; fun_prop
    exact this.comp_continuousOn (msq_contOn R)
  obtain ⟨C, hC⟩ := (SR_compact R).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun A hA => ?_⟩
  have := hC A hA
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

lemma sA_le_norm (A : KM k) : sA A ≤ k * k * ‖A‖ := by
  unfold sA
  have : ∀ i e, |A i e| ≤ ‖A‖ := fun i e => by
    have := Matrix.norm_apply_le_norm A (i := i) (j := e); rwa [Real.norm_eq_abs] at this
  calc ∑ i, ∑ e, |A i e| ≤ ∑ _i : Fin k, ∑ _e : Fin k, ‖A‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => this i e
    _ = k * k * ‖A‖ := by simp; ring

/-- The trace-like bound `Σ_i Q_ii`. -/
def dQ (Q : KM k) : ℝ := ∑ i, Q i i

lemma entries_le {Q a : KM k} (ha : a.PosSemidef) (hQa : (Q - a).PosSemidef) (i j : Fin k) :
    |(Q - a) i j| ≤ dQ Q := by
  have hQ : Q.PosSemidef := by simpa using hQa.add ha
  refine (psd_abs_le hQa i j).trans ?_
  have hi : Q i i ≤ dQ Q := Finset.single_le_sum (f := fun l => Q l l) (fun l _ => psd_diag_nonneg hQ l) (mem_univ i)
  have hj : Q j j ≤ dQ Q := Finset.single_le_sum (f := fun l => Q l l) (fun l _ => psd_diag_nonneg hQ l) (mem_univ j)
  have ai := psd_diag_nonneg ha i
  have aj := psd_diag_nonneg ha j
  simp only [Matrix.sub_apply]
  linarith

lemma dQ_mono {Q Q' : KM k} (h : (Q' - Q).PosSemidef) : dQ Q ≤ dQ Q' := by
  unfold dQ
  refine Finset.sum_le_sum fun i _ => ?_
  have := psd_diag_nonneg h i
  simp only [Matrix.sub_apply] at this
  linarith

lemma dQ_add_smul (Q : KM k) (η : ℝ) : dQ (Q + η • (1 : KM k)) = dQ Q + k * η := by
  simp [dQ, Matrix.add_apply, Finset.sum_add_distrib, Matrix.one_apply_eq]

lemma norm_smul_one_le {η : ℝ} (hη : 0 ≤ η) : ‖η • (1 : KM k)‖ ≤ η := by
  refine (Matrix.norm_le_iff hη).2 fun i j => ?_
  rw [Matrix.smul_apply, Matrix.one_apply, Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_nonneg hη, hη]

/-- Small perturbations are dominated by `ηI`. -/
lemma psd_small {Q Q' : KM k} (hQ : Q.PosSemidef) (hQ' : Q'.PosSemidef) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i j, |Q' i j - Q i j| ≤ η / (k + 1)) : (Q + η • (1 : KM k) - Q').PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (hQ.isHermitian.add ((PosSemidef.one.smul hη).isHermitian)).sub hQ'.isHermitian
  · simp only [star_trivial]
    have e : x ⬝ᵥ ((Q + η • (1 : KM k) - Q') *ᵥ x) = η * (x ⬝ᵥ x) - x ⬝ᵥ ((Q' - Q) *ᵥ x) := by
      simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [e]
    have h2 : x ⬝ᵥ ((Q' - Q) *ᵥ x) ≤ η / (k + 1) * (∑ i, |x i|) ^ 2 := by
      have hsq : (∑ i, |x i|) ^ 2 = ∑ i, ∑ j, |x i| * |x j| := by rw [pow_two, Finset.sum_mul_sum]
      rw [hsq]
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have := h i j
      have hb : x i * ((Q' - Q) i j * x j) ≤ |x i| * (|Q' i j - Q i j| * |x j|) := by
        rw [Matrix.sub_apply, ← abs_mul, ← abs_mul]; exact le_abs_self _
      have h3 : |x i| * (|Q' i j - Q i j| * |x j|) ≤ |x i| * (η / (k + 1) * |x j|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (abs_nonneg _)
      linarith [show |x i| * (η / (k + 1) * |x j|) = η / (k + 1) * (|x i| * |x j|) by ring]
    have h3 : (∑ i, |x i|) ^ 2 ≤ k * (x ⬝ᵥ x) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => |x i|) fun _ => (1 : ℝ)
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq_abs]
        at this
      have e2 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp only [dotProduct, pow_two]
      rw [e2]
      linarith
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hxx : 0 ≤ x ⬝ᵥ x := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h4 : η / (k + 1) * (∑ i, |x i|) ^ 2 ≤ η * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_left h3 (div_nonneg hη hk.le)
      have h5 : η / (k + 1) * (k * (x ⬝ᵥ x)) ≤ η * (x ⬝ᵥ x) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk]; nlinarith
      linarith
    linarith

variable {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) {lam : ℝ} (hlam : 0 < lam)

include hu hlam in
/-- `𝖳_in^Q[q]` moves little with `Q`, uniformly in the path. -/
theorem tinQ_cov {Q Q' : KM k} {q : ℝ → KM k} (hq : q ∈ QLe Q) (hq' : q ∈ QLe Q') {B D : ℝ}
    (hB : ∀ s ∈ Set.Ico (0 : ℝ) 1, sA (msq (Q - q s)) ≤ B ∧ sA (msq (Q' - q s)) ≤ B)
    (hD : ∀ s ∈ Set.Ico (0 : ℝ) 1, sA (msq (Q - q s) - msq (Q' - q s)) ≤ D) (hβ : lam * c * D ≤ 1) :
    |TinQ lam u Q q - TinQ lam u Q' q| ≤ c * D * Mk k (lam * c * B) := by
  obtain ⟨T, hT⟩ := QP.wpath hq.1
  have hl := (((tin_tendsto hu hlam hT hq.2).1).sub (tin_tendsto hu hlam hT hq'.2).1).abs
  refine le_of_tendsto' hl fun r => ?_
  have hs := zt_mem (R := r) le_rfl
  obtain ⟨b1, b2⟩ := hB _ hs
  have hd := hD _ hs
  have hc : (0 : ℝ) ≤ c := c.2
  have hlc : 0 ≤ lam * c := by positivity
  rw [TinStep_eq_A, TinStep_eq_A]
  refine (tinA_cov hu (smp r q) hlam b1 b2 ((mul_le_mul_of_nonneg_left hd hlc).trans hβ)).trans ?_
  have := Mk_nonneg (k := k) (lam * c * B)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc) this

include hu hlam in
/-- **Continuity of `𝖳_in^Q[q]` in `(Q, q)`.** -/
theorem tinQ_cont (Q : ℕ → KM k) (Q₀ : KM k) (q : ℕ → ℝ → KM k) (q₀ : ℝ → KM k) (hQj : ∀ j, (Q j).PosSemidef)
    (hQ₀ : Q₀.PosSemidef) (hqj : ∀ j, q j ∈ QLe (Q j)) (hq₀ : q₀ ∈ QLe Q₀) (hQt : Tendsto Q atTop (𝓝 Q₀))
    (hL : Tendsto (fun j => L1d (q j) q₀) atTop (𝓝 0)) :
    Tendsto (fun j => TinQ lam u (Q j) (q j)) atTop (𝓝 (TinQ lam u Q₀ q₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc : (0 : ℝ) ≤ c := c.2
  set R := dQ Q₀ + k + 1
  obtain ⟨B, hB0, hB⟩ := msq_bdd (k := k) R
  set M := Mk k (lam * c * B)
  have hM := Mk_nonneg (k := k) (lam * c * B)
  set kk : ℝ := (k : ℝ) * k
  have hkk : 0 ≤ kk := by positivity
  set ε₁ := min (ε / (4 * (c * kk * M + 1))) (1 / (lam * c * kk + 1))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁a : c * (kk * ε₁) * M ≤ ε / 4 := by
    have h1 : ε₁ ≤ ε / (4 * (c * kk * M + 1)) := min_le_left _ _
    have h2 : c * (kk * ε₁) * M = (c * kk * M) * ε₁ := by ring
    rw [h2]
    have h3 : (c * kk * M) * ε₁ ≤ (c * kk * M) * (ε / (4 * (c * kk * M + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (c * kk * M) * (ε / (4 * (c * kk * M + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hε₁b : lam * c * (kk * ε₁) ≤ 1 := by
    have h1 : ε₁ ≤ 1 / (lam * c * kk + 1) := min_le_right _ _
    have h2 : lam * c * (kk * ε₁) = (lam * c * kk) * ε₁ := by ring
    rw [h2]
    have h3 : (lam * c * kk) * ε₁ ≤ (lam * c * kk) * (1 / (lam * c * kk + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (lam * c * kk) * (1 / (lam * c * kk + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((SR_compact (k := k) R).uniformContinuousOn_of_continuous (msq_contOn R)) ε₁ hε₁
  set η := min (δ₁ / 4) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηδ : η ≤ δ₁ / 4 := min_le_left _ _
  set Qt := Q₀ + η • (1 : KM k)
  have hQt0 : (Qt - Q₀).PosSemidef := by
    simp only [Qt, add_sub_cancel_left]
    exact PosSemidef.one.smul hη.le
  have hdQt : dQ Qt ≤ R := by
    simp only [Qt, R]; rw [dQ_add_smul]
    have : (k : ℝ) * η ≤ k := by have := Nat.cast_nonneg (α := ℝ) k; nlinarith
    linarith
  -- the eventual conditions
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have e1 := Metric.tendsto_atTop.1 hQt (min (δ₁ / 2) (η / (k + 1))) (lt_min (by positivity) (by positivity))
  have hCT := CT_nonneg (c := c) (k := k) hlam.le
  have e2 := Metric.tendsto_atTop.1 hL (ε / (4 * (CT lam c k + 1))) (by positivity)
  obtain ⟨N1, hN1⟩ := e1
  obtain ⟨N2, hN2⟩ := e2
  refine ⟨max N1 N2, fun j hj => ?_⟩
  have hj1 := hN1 j (le_of_max_le_left hj)
  have hj2 := hN2 j (le_of_max_le_right hj)
  rw [dist_eq_norm] at hj1
  rw [Real.dist_eq, sub_zero] at hj2
  have hj1a : ‖Q j - Q₀‖ < δ₁ / 2 := lt_of_lt_of_le hj1 (min_le_left _ _)
  have hj1b : ‖Q j - Q₀‖ < η / (k + 1) := lt_of_lt_of_le hj1 (min_le_right _ _)
  have hQtj : (Qt - Q j).PosSemidef := psd_small hQ₀ (hQj j) hη.le fun a b => by
    have := Matrix.norm_apply_le_norm (Q j - Q₀) (i := a) (j := b)
    rw [Real.norm_eq_abs, Matrix.sub_apply] at this
    linarith
  -- paths below `Q̃`
  have hle : ∀ {Q' : KM k} {p : ℝ → KM k}, p ∈ QLe Q' → (Qt - Q').PosSemidef → p ∈ QLe Qt := fun {Q' p} hp h =>
    ⟨hp.1, fun s hs => by
      have := h.add (hp.2 s hs)
      rwa [sub_add_sub_cancel] at this⟩
  have hqjt := hle (hqj j) hQtj
  have hq0t := hle hq₀ hQt0
  -- membership in `SR`
  have hpsd : ∀ {p : ℝ → KM k}, p ∈ QP k → ∀ s ∈ Set.Ico (0 : ℝ) 1, (p s).PosSemidef := fun hp s hs => hp.1 s hs
  have hmem : ∀ {Q' : KM k} {p : ℝ → KM k}, p ∈ QLe Q' → dQ Q' ≤ R → ∀ s ∈ Set.Ico (0 : ℝ) 1, Q' - p s ∈ SR k R :=
    fun {Q' p} hp hd s hs => ⟨hp.2 s hs, fun a b => (entries_le (hpsd hp.1 s hs) (hp.2 s hs) a b).trans hd⟩
  have hdQj : dQ (Q j) ≤ R := (dQ_mono hQtj).trans hdQt
  have hdQ0 : dQ Q₀ ≤ R := (dQ_mono hQt0).trans hdQt
  have hnI := norm_smul_one_le (k := k) hη.le
  -- the change of `Q`, uniformly in the path
  have hcov : ∀ {Q₁ Q₂ : KM k} {p : ℝ → KM k}, p ∈ QLe Q₁ → p ∈ QLe Q₂ → dQ Q₁ ≤ R → dQ Q₂ ≤ R →
      ‖Q₁ - Q₂‖ < δ₁ → |TinQ lam u Q₁ p - TinQ lam u Q₂ p| ≤ ε / 4 := fun {Q₁ Q₂ p} h1 h2 d1 d2 hd => by
    refine (tinQ_cov hu hlam h1 h2 (B := B) (D := kk * ε₁) (fun s hs => ⟨hB _ (hmem h1 d1 s hs), hB _ (hmem h2 d2 s hs)⟩)
      (fun s hs => ?_) hε₁b).trans hε₁a
    have hdist : dist (Q₁ - p s) (Q₂ - p s) < δ₁ := by
      rw [dist_eq_norm, sub_sub_sub_cancel_right]; exact hd
    have := hU _ (hmem h1 d1 s hs) _ (hmem h2 d2 s hs) hdist
    rw [dist_eq_norm] at this
    exact (sA_le_norm _).trans (mul_le_mul_of_nonneg_left this.le hkk)
  have t1 := hcov (hqj j) hqjt hdQj hdQt (by
    have e : Q j - Qt = (Q j - Q₀) - η • (1 : KM k) := by simp only [Qt]; abel
    rw [e]
    calc ‖(Q j - Q₀) - η • (1 : KM k)‖ ≤ ‖Q j - Q₀‖ + ‖η • (1 : KM k)‖ := norm_sub_le _ _
      _ < δ₁ := by linarith)
  have t3 := hcov hq0t hq₀ hdQt hdQ0 (by
    have e : Qt - Q₀ = η • (1 : KM k) := by simp only [Qt]; abel
    rw [e]; linarith)
  have t2 := tinQ_lip hu hlam hqjt hq0t
  have t2' : CT lam c k * L1d (q j) q₀ ≤ ε / 4 := by
    have hpos : 0 ≤ L1d (q j) q₀ := by
      unfold L1d; exact intervalIntegral.integral_nonneg zero_le_one fun s _ => nF_nonneg' _
    rw [abs_of_nonneg hpos] at hj2
    have h1 : CT lam c k * L1d (q j) q₀ ≤ CT lam c k * (ε / (4 * (CT lam c k + 1))) :=
      mul_le_mul_of_nonneg_left hj2.le hCT
    have h2 : CT lam c k * (ε / (4 * (CT lam c k + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  rw [Real.dist_eq]
  have := abs_sub_le (TinQ lam u (Q j) (q j)) (TinQ lam u Qt (q j)) (TinQ lam u Q₀ q₀)
  have := abs_sub_le (TinQ lam u Qt (q j)) (TinQ lam u Qt q₀) (TinQ lam u Q₀ q₀)
  linarith

end QCont

/-- **`lem:functionals` (a) for `𝖳_in^Q`, Lipschitz losses**: the conclusion of `lem_functionals_a_in`, with the
constant `C = λc²k/2` for a `c`-Lipschitz loss (sup norm on `ℝ^k`). -/
theorem lem_functionals_a_in_lip {lam : ℝ} (hlam : 0 < lam) {u : (Fin k → ℝ) → ℝ} {c : NNReal}
    (hu : LipschitzWith c u) :
    (∀ Q : KM k, Q.PosSemidef →
      (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → (Q - q r).PosSemidef →
        TinQ lam u Q (stp r q) = TinStep lam u Q r q) ∧
      (∀ q ∈ QLe Q, Tendsto (fun r => TinStep lam u Q r (smp r q)) atTop (𝓝 (TinQ lam u Q q))) ∧
      ∃ C, ∀ q ∈ QLe Q, ∀ q' ∈ QLe Q, |TinQ lam u Q q - TinQ lam u Q q'| ≤ C * L1d q q') ∧
    ∀ (Q : ℕ → KM k) (Q₀ : KM k) (q : ℕ → ℝ → KM k) (q₀ : ℝ → KM k), (∀ j, (Q j).PosSemidef) → Q₀.PosSemidef →
      (∀ j, q j ∈ QLe (Q j)) → q₀ ∈ QLe Q₀ → Tendsto Q atTop (𝓝 Q₀) → Tendsto (fun j => L1d (q j) q₀) atTop (𝓝 0) →
        Tendsto (fun j => TinQ lam u (Q j) (q j)) atTop (𝓝 (TinQ lam u Q₀ q₀)) := by
  refine ⟨fun Q _ => ⟨fun r q hq hQ => tinQ_stp hu hlam hq hQ, fun q hq => ?_,
    ⟨CT lam c k, fun q hq q' hq' => tinQ_lip hu hlam hq hq'⟩⟩,
    fun Q Q₀ q q₀ hQj hQ₀ hqj hq₀ hQt hL => tinQ_cont hu hlam Q Q₀ q q₀ hQj hQ₀ hqj hq₀ hQt hL⟩
  obtain ⟨T, hT⟩ := QP.wpath hq.1
  exact (tin_tendsto hu hlam hT hq.2).1

end TinExt

end GaussianComparison.Cascade
