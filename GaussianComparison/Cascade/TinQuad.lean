/-
Paper V, `lem:tinquad_k`, the scalar case `eq:tinquad`: for `k = 1`, `H = 1`, `Q = 1`,
`𝖳_in^1[B] = ½ ∫₀¹ dx/(1 + λD_B(x))`, `D_B(x) = ∫₀¹(1 − max(x,B(s))) ds`.

* At fixed depth the recursion of a quadratic leaf stays quadratic (`xrec_quad`): one Gaussian integral per level,
  with `D_j = 1/λ + F_j`, `D_j = D_{j+1} + ζ_j(q_j − q_{j−1})`.
* For a step path the formula holds exactly at every depth (`tinStep_quad`): on `[q_{j−1}, q_j]` the function `D(x)` is
  affine with slope `−ζ_j`, and each piece of `∫ dx/(1+λD)` is one logarithm.
* The limit (`lem_tinquad_scalar`): `|D_r(x) − D_B(x)| ≤ ∫|B − B_r|`, which is a Riemann-sum error.
-/
import GaussianComparison.Cascade.TwoPoint
import GaussianComparison.Limit.HierCode
import GaussianComparison.Limit.PureCode

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Scalar Gaussian integrals -/

lemma integral_gaussV1 (g : ℝ → ℝ) : ∫ z, g (z 0) ∂gaussV (E := Fin 1) 1 = ∫ x, g x ∂gaussianReal 0 1 := by
  have h := measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) (gaussV (E := Fin 1) 1) (gaussianReal 0 1) :=
    ⟨(MeasurableEquiv.funUnique (Fin 1) ℝ).measurable, by
      have := h.map_eq
      convert this using 2
      funext x; rfl⟩
  exact hmp.integral_comp' (g := g)

lemma gauss_sq {α β w : ℝ} (h : 0 < 1 + 2 * α * β ^ 2) :
    ∫ z, exp (-α * (w + β * z) ^ 2) ∂gaussianReal 0 1 =
      exp (-α * w ^ 2 / (1 + 2 * α * β ^ 2) - 1 / 2 * log (1 + 2 * α * β ^ 2)) := by
  have ha : 0 < 1 + 2 * (α * β ^ 2) := by linarith
  have e : ∀ z : ℝ, exp (-α * (w + β * z) ^ 2) =
      exp (-α * w ^ 2) * exp (-(α * β ^ 2) * z ^ 2 + (-2 * α * w * β) * z) := fun z => by
    rw [← exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_const_mul, (HierCode.integral_exp_quad_lin ha).2, ← exp_add]
  congr 1
  have h1 : (1 + 2 * (α * β ^ 2)) = 1 + 2 * α * β ^ 2 := by ring
  rw [h1]
  have hne : 1 + 2 * α * β ^ 2 ≠ 0 := h.ne'
  have key : (-2 * α * w * β) ^ 2 / (2 * (1 + 2 * α * β ^ 2)) = -α * w ^ 2 / (1 + 2 * α * β ^ 2) + α * w ^ 2 := by
    field_simp; ring
  linarith

/-! ### The field for `k = 1` -/

section Field

variable {r : ℕ}

/-- The scalar values `q_l`. -/
def qs (q : ℕ → KM 1) (l : ℕ) : ℝ := q l 0 0

/-- The increments `q_l − q_{l−1}` (`q_{−1} = 0`). -/
def dq (q : ℕ → KM 1) (l : ℕ) : ℝ := qs q l - if l = 0 then 0 else qs q (l - 1)

lemma incr_entry (q : ℕ → KM 1) (l : ℕ) : (q l - prevM q l) 0 0 = dq q l := by
  unfold prevM dq qs
  split_ifs <;> simp

lemma dq_nonneg {q : ℕ → KM 1} (hq : MonoT r q) {l : ℕ} (hl : l ≤ r) : 0 ≤ dq q l := by
  rw [← incr_entry]
  exact psd_diag_nonneg (incr_psd hq hl) 0

lemma wq_one {q : ℕ → KM 1} (hq : MonoT r q) (ω : Branch (Fin 1 → ℝ) r) :
    wq q ω 0 = ∑ l : Fin (r + 1), √(dq q l) * ω l 0 := by
  unfold wq
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h0 : 0 ≤ (q l - prevM q l) 0 0 := by rw [incr_entry]; exact dq_nonneg hq (Nat.lt_succ_iff.1 l.2)
  rw [msq_one h0, smul_mulVec, one_mulVec, incr_entry]
  rfl

/-- The partial field `Σ_{l ≤ r−m} √(q_l − q_{l−1}) ω_l`. -/
def Sp (q : ℕ → KM 1) (r m : ℕ) (ω : Branch (Fin 1 → ℝ) r) : ℝ :=
  ∑ l : Fin (r + 1), if (l : ℕ) ≤ r - m then √(dq q l) * ω l 0 else 0

lemma Sp_zero {q : ℕ → KM 1} (hq : MonoT r q) (ω : Branch (Fin 1 → ℝ) r) : Sp q r 0 ω = wq q ω 0 := by
  rw [wq_one hq]
  unfold Sp
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos (by omega)]

lemma Sp_update (q : ℕ → KM 1) {m : ℕ} (hm : m < r) (ω : Branch (Fin 1 → ℝ) r) (z : Fin 1 → ℝ) :
    Sp q r m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) =
      Sp q r (m + 1) ω + √(dq q (r - m)) * z 0 := by
  set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
  unfold Sp
  have e : ∀ l : Fin (r + 1), (if (l : ℕ) ≤ r - m then √(dq q l) * Function.update ω i z l 0 else 0) =
      (if (l : ℕ) ≤ r - (m + 1) then √(dq q l) * ω l 0 else 0) + if l = i then √(dq q (r - m)) * z 0 else 0 := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self, ite_true]
      rw [if_pos le_rfl, if_neg (show ¬ (r - m ≤ r - (m + 1)) by omega)]
      simp [i]
    · have hl' : (l : ℕ) ≠ r - m := fun h => hl (Fin.ext h)
      rw [Function.update_of_ne hl, if_neg hl]
      by_cases h1 : (l : ℕ) ≤ r - m
      · rw [if_pos h1, if_pos (by omega)]; ring
      · rw [if_neg h1, if_neg (by omega)]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ i]
  simp

/-! #### The recursion of a quadratic leaf -/

/-- `F_j = δ[j(1 − q_{j−1}) + Σ_{i=j}^r (1 − q_i)]`, the value `D(q_{j−1})` of the function `D` of the step path. -/
def Fq (q : ℕ → KM 1) (r j : ℕ) : ℝ := dl r * ((j : ℝ) * (1 - qs q (j - 1)) + ∑ i ∈ Icc j r, (1 - qs q i))

/-- `D_j = 1/λ + F_j`. -/
def DD (lam : ℝ) (q : ℕ → KM 1) (r j : ℕ) : ℝ := 1 / lam + Fq q r j

lemma Fq_step (q : ℕ → KM 1) {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) :
    Fq q r j = Fq q r (j + 1) + zt r j * dq q j := by
  unfold Fq dq zt
  have hI : Icc j r = insert j (Icc (j + 1) r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp), if_neg (by omega), Nat.add_sub_cancel]
  push_cast; ring

lemma DD_step (lam : ℝ) (q : ℕ → KM 1) {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) :
    DD lam q r j = DD lam q r (j + 1) + zt r j * dq q j := by
  unfold DD; rw [Fq_step q hj hjr]; ring

lemma Fq_last (q : ℕ → KM 1) (r : ℕ) : Fq q r (r + 1) = 1 - qs q r := by
  unfold Fq
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.add_sub_cancel, add_zero]
  unfold dl; push_cast; field_simp

lemma qs_le_one {q : ℕ → KM 1} (hq : MonoT r q) (h1 : ((1 : KM 1) - q r).PosSemidef) {i : ℕ} (hi : i ≤ r) :
    qs q i ≤ 1 := by
  have a := psd_diag_nonneg (hq.sub_psd hi le_rfl) 0
  have b := psd_diag_nonneg h1 0
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at a b
  unfold qs; linarith

lemma qs_nonneg {q : ℕ → KM 1} (hq : MonoT r q) {i : ℕ} (hi : i ≤ r) : 0 ≤ qs q i := by
  have a := psd_diag_nonneg (hq.sub_psd (Nat.zero_le i) hi) 0
  have b := psd_diag_nonneg hq.zero 0
  simp only [Matrix.sub_apply] at a
  unfold qs; linarith

lemma Fq_nonneg {q : ℕ → KM 1} (hq : MonoT r q) (h1 : ((1 : KM 1) - q r).PosSemidef) {j : ℕ} (hj : 1 ≤ j)
    (hjr : j ≤ r + 1) : 0 ≤ Fq q r j := by
  unfold Fq
  refine mul_nonneg (dl_pos r).le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_)
    (Finset.sum_nonneg fun i hi => ?_))
  · linarith [qs_le_one hq h1 (show j - 1 ≤ r by omega)]
  · linarith [qs_le_one hq h1 (Finset.mem_Icc.1 hi).2]

lemma DD_pos {lam : ℝ} (hlam : 0 < lam) {q : ℕ → KM 1} (hq : MonoT r q) (h1 : ((1 : KM 1) - q r).PosSemidef)
    {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r + 1) : 0 < DD lam q r j := by
  unfold DD; have := Fq_nonneg hq h1 hj hjr; positivity

/-- The constants of the recursion. -/
def Cc (lam : ℝ) (q : ℕ → KM 1) (r m : ℕ) : ℝ :=
  -(1 / 2) * log (lam * DD lam q r (r + 1)) -
    ∑ j ∈ Ioc (r - m) r, log (DD lam q r j / DD lam q r (j + 1)) / (2 * zt r j)

lemma Cc_succ (lam : ℝ) (q : ℕ → KM 1) {m : ℕ} (hm : m < r) :
    Cc lam q r (m + 1) = Cc lam q r m -
      log (DD lam q r (r - m) / DD lam q r (r - m + 1)) / (2 * zt r (r - m)) := by
  unfold Cc
  have hI : Ioc (r - (m + 1)) r = insert (r - m) (Ioc (r - m) r) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  ring

/-- The leaf of `𝖳_in^1` for `u(y) = y²/2`. -/
def Lq (lam : ℝ) (q : ℕ → KM 1) (r : ℕ) : Branch (Fin 1 → ℝ) r → ℝ :=
  lfE (gaussV (E := Fin 1) 1) fun ω ξ => -lam * quadU (1 : KM 1) (wq q ω + msq (1 - q r) *ᵥ ξ)

lemma Lq_eq {lam : ℝ} (hlam : 0 < lam) {q : ℕ → KM 1} (hq : MonoT r q) (h1 : ((1 : KM 1) - q r).PosSemidef)
    (ω : Branch (Fin 1 → ℝ) r) :
    Lq lam q r ω = -(wq q ω 0) ^ 2 / (2 * DD lam q r (r + 1)) - 1 / 2 * log (lam * DD lam q r (r + 1)) := by
  have h0 : 0 ≤ ((1 : KM 1) - q r) 0 0 := psd_diag_nonneg h1 0
  have e0 : ((1 : KM 1) - q r) 0 0 = 1 - qs q r := by simp [qs]
  have hD := DD_pos hlam hq h1 le_add_self le_rfl
  have hDe : lam * DD lam q r (r + 1) = 1 + 2 * (lam / 2) * √(1 - qs q r) ^ 2 := by
    rw [Real.sq_sqrt (by rw [← e0]; exact h0), DD, Fq_last]; field_simp
  have e : ∀ ξ : Fin 1 → ℝ, -lam * quadU (1 : KM 1) (wq q ω + msq (1 - q r) *ᵥ ξ) =
      -(lam / 2) * (wq q ω 0 + √(1 - qs q r) * ξ 0) ^ 2 := fun ξ => by
    rw [msq_one h0, e0]
    simp only [quadU, one_mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, smul_mulVec, smul_eq_mul,
      Pi.smul_apply]
    ring
  unfold Lq lfE
  simp_rw [e]
  rw [integral_gaussV1 (fun x => exp (-(lam / 2) * (wq q ω 0 + √(1 - qs q r) * x) ^ 2)),
    gauss_sq (by rw [← hDe]; positivity), Real.log_exp, ← hDe]
  have hLD : lam * DD lam q r (r + 1) ≠ 0 := by positivity
  field_simp

lemma integral_exp_level {ζ D Δ C S : ℝ} (hζ : 0 < ζ) (hD : 0 < D) (hΔ : 0 ≤ Δ) :
    ζ⁻¹ * log (∫ z, exp (ζ * (-(S + √Δ * z 0) ^ 2 / (2 * D) + C)) ∂gaussV (E := Fin 1) 1) =
      -S ^ 2 / (2 * (D + ζ * Δ)) + C - log ((D + ζ * Δ) / D) / (2 * ζ) := by
  have h1 : 0 < 1 + 2 * (ζ / (2 * D)) * √Δ ^ 2 := by rw [Real.sq_sqrt hΔ]; positivity
  have hr : 1 + 2 * (ζ / (2 * D)) * √Δ ^ 2 = (D + ζ * Δ) / D := by rw [Real.sq_sqrt hΔ]; field_simp
  have e : ∀ x : ℝ, exp (ζ * (-(S + √Δ * x) ^ 2 / (2 * D) + C)) =
      exp (ζ * C) * exp (-(ζ / (2 * D)) * (S + √Δ * x) ^ 2) := fun x => by
    rw [← exp_add]; congr 1; ring
  rw [integral_gaussV1 (fun x => exp (ζ * (-(S + √Δ * x) ^ 2 / (2 * D) + C))), integral_congr_ae
    (Eventually.of_forall e), integral_const_mul, gauss_sq h1, ← exp_add, Real.log_exp, hr]
  have hDζ : 0 < D + ζ * Δ := by positivity
  field_simp
  ring

/-- **The recursion of a quadratic leaf**: `X_{r−m} = −S_m²/(2D_{r−m+1}) + C_m`. -/
theorem xrec_quad {lam : ℝ} (hlam : 0 < lam) {q : ℕ → KM 1} (hq : MonoT r q)
    (h1 : ((1 : KM 1) - q r).PosSemidef) :
    ∀ m ≤ r, ∀ ω, Xrec (gK 1) (Lq lam q r) m ω =
      -(Sp q r m ω) ^ 2 / (2 * DD lam q r (r - m + 1)) + Cc lam q r m
  | 0, _, ω => by
      show Lq lam q r ω = _
      rw [Lq_eq hlam hq h1 ω, Sp_zero hq, Nat.sub_zero]
      simp [Cc]
      ring
  | m + 1, hm, ω => by
      have ih := xrec_quad hlam hq h1 m (by omega)
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      have hζ : 0 < zt r (r - m) := zt_pos (by omega)
      have hD := DD_pos hlam hq h1 (j := r - m + 1) (by omega) (by omega)
      have hΔ := dq_nonneg hq (l := r - m) (by omega)
      show (zt r (r - m))⁻¹ * log (∫ z, exp (zt r (r - m) *
        Xrec (gK 1) (Lq lam q r) m (Function.update ω i z)) ∂gK 1 (r - m)) = _
      have e : ∀ z, Xrec (gK 1) (Lq lam q r) m (Function.update ω i z) =
          -(Sp q r (m + 1) ω + √(dq q (r - m)) * z 0) ^ 2 / (2 * DD lam q r (r - m + 1)) + Cc lam q r m :=
        fun z => by rw [ih, Sp_update q (by omega) ω z]
      simp_rw [e]
      rw [integral_exp_level hζ hD hΔ, Cc_succ lam q (by omega), ← DD_step lam q (by omega) (by omega),
        show r - (m + 1) + 1 = r - m by omega]
      ring

lemma Sp_root (q : ℕ → KM 1) (ω : Branch (Fin 1 → ℝ) r) : Sp q r r ω = √(dq q 0) * ω 0 0 := by
  unfold Sp
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp
  · intro l _ hl
    rw [if_neg]; intro h; exact hl (Fin.ext (by simp at h ⊢; omega))
  · simp

lemma integral_root {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω, g (ω 0 0) ∂brLaw (gK 1) r = ∫ x, g x ∂gaussianReal 0 1 := by
  have h := measurePreserving_eval (fun i : Fin (r + 1) => gK 1 i) 0
  have hm : (brLaw (gK 1) r).map (fun ω => ω 0) = gaussV (E := Fin 1) 1 := h.map_eq
  rw [← integral_gaussV1 g, ← hm]
  have hc : Continuous fun z : Fin 1 → ℝ => g (z 0) := hg.comp (continuous_apply 0)
  exact (integral_map (μ := brLaw (gK 1) r) (φ := fun ω : Branch (Fin 1 → ℝ) r => ω 0)
    (f := fun z : Fin 1 → ℝ => g (z 0)) (measurable_pi_apply 0).aemeasurable hc.aestronglyMeasurable).symm

/-- **`𝖳_in^1` at fixed depth**, the recursion form. -/
theorem tinStep_rec {lam : ℝ} (hlam : 0 < lam) {q : ℕ → KM 1} (hq : MonoT r q)
    (h1 : ((1 : KM 1) - q r).PosSemidef) :
    TinStep lam (quadU (1 : KM 1)) 1 r q = lam⁻¹ * (dq q 0 / (2 * DD lam q r 1) - Cc lam q r r) := by
  have hc : casc (gK 1) (Lq lam q r) = -(dq q 0) / (2 * DD lam q r 1) + Cc lam q r r := by
    unfold casc
    have e : ∀ ω, Xrec (gK 1) (Lq lam q r) r ω =
        (fun x => -(√(dq q 0) * x) ^ 2 / (2 * DD lam q r 1) + Cc lam q r r) (ω 0 0) := fun ω => by
      rw [xrec_quad hlam hq h1 r le_rfl ω, Sp_root, Nat.sub_self]
    rw [integral_congr_ae (Eventually.of_forall e),
      integral_root (g := fun x => -(√(dq q 0) * x) ^ 2 / (2 * DD lam q r 1) + Cc lam q r r) (by fun_prop)]
    have e2 : (fun x : ℝ => -(√(dq q 0) * x) ^ 2 / (2 * DD lam q r 1) + Cc lam q r r) =
        fun x => (-(dq q 0) / (2 * DD lam q r 1)) * x ^ 2 + Cc lam q r r := by
      funext x; rw [mul_pow, Real.sq_sqrt (dq_nonneg hq (Nat.zero_le r))]; ring
    rw [e2, integral_add (integrable_sq_gauss.const_mul _) (integrable_const _), integral_const_mul,
      integral_sq_gauss, integral_const, probReal_univ, one_smul, mul_one]
  show -lam⁻¹ * casc (gK 1) (Lq lam q r) = _
  rw [hc]; ring

/-! #### The function `D` of a step path -/

/-- `D(x) = δ Σ_l (1 − max(x, q_l))`. -/
def Dx (q : ℕ → KM 1) (r : ℕ) (x : ℝ) : ℝ := dl r * ∑ l ∈ range (r + 1), (1 - max x (qs q l))

lemma Dx_eq_integral (q : ℕ → KM 1) (r : ℕ) (x : ℝ) :
    ∫ s in (0 : ℝ)..1, (1 - max x (stp r q s 0 0)) = Dx q r x :=
  integral_floor (fun l => 1 - max x (qs q l)) r

lemma qs_mono {q : ℕ → KM 1} (hq : MonoT r q) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : qs q i ≤ qs q j := by
  have a := psd_diag_nonneg (hq.sub_psd hij hj) 0
  simp only [Matrix.sub_apply] at a
  unfold qs; linarith

lemma Dx_nonneg {q : ℕ → KM 1} (hq : MonoT r q) (h1 : ((1 : KM 1) - q r).PosSemidef) {x : ℝ} (hx : x ≤ 1) :
    0 ≤ Dx q r x :=
  mul_nonneg (dl_pos r).le (Finset.sum_nonneg fun l hl => by
    have := qs_le_one hq h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
    have : max x (qs q l) ≤ 1 := max_le hx this
    linarith)

lemma continuous_Dx (q : ℕ → KM 1) (r : ℕ) : Continuous (Dx q r) := by
  unfold Dx; fun_prop

/-- On `[q_{j−1}, q_j]` (and `[q_r, 1]` for `j = r+1`), `D(x) = F_j − ζ_j(x − q_{j−1})`. -/
lemma Dx_piece {q : ℕ → KM 1} (hq : MonoT r q) {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r + 1) {x : ℝ}
    (hxa : qs q (j - 1) ≤ x) (hxb : j ≤ r → x ≤ qs q j) :
    Dx q r x = Fq q r j - zt r j * (x - qs q (j - 1)) := by
  unfold Dx Fq zt
  rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ r + 1 from hjr)]
  have h1 : ∀ l ∈ range j, 1 - max x (qs q l) = 1 - x := fun l hl => by
    have := qs_mono hq (show l ≤ j - 1 by have := Finset.mem_range.1 hl; omega) (by omega)
    rw [max_eq_left (this.trans hxa)]
  have h2 : ∀ l ∈ Ico j (r + 1), 1 - max x (qs q l) = 1 - qs q l := fun l hl => by
    obtain ⟨a, b⟩ := Finset.mem_Ico.1 hl
    rw [max_eq_right ((hxb (by omega)).trans (qs_mono hq a (by omega)))]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show Ico j (r + 1) = Icc j r by ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  ring

lemma sum_Icc_one (f : ℕ → ℝ) (r : ℕ) : ∑ i ∈ Icc 1 r, f i = ∑ i ∈ range r, f (i + 1) := by
  rw [show Icc 1 r = Ico 1 (r + 1) by ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

lemma Dx_piece0 {q : ℕ → KM 1} (hq : MonoT r q) {x : ℝ} (hx : x ≤ qs q 0) : Dx q r x = Fq q r 1 := by
  unfold Dx Fq
  rw [Finset.sum_congr rfl fun l hl => by
    rw [max_eq_right (hx.trans (qs_mono hq (Nat.zero_le l) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))))],
    Finset.sum_range_succ', sum_Icc_one (fun i => 1 - qs q i)]
  simp only [Nat.cast_one, one_mul, Nat.sub_self]
  ring

lemma piece_int {lam ζ F a b : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) (hab : a ≤ b) (hpos : 0 ≤ F - ζ * (b - a)) :
    ∫ x in a..b, (1 + lam * (F - ζ * (x - a)))⁻¹ =
      (log (1 + lam * F) - log (1 + lam * (F - ζ * (b - a)))) / (lam * ζ) := by
  have hp : ∀ x ∈ Set.uIcc a b, 0 < 1 + lam * (F - ζ * (x - a)) := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx
    have : F - ζ * (b - a) ≤ F - ζ * (x - a) := by nlinarith [hx.2]
    have : 0 ≤ lam * (F - ζ * (x - a)) := mul_nonneg hlam.le (hpos.trans this)
    linarith
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => -log (1 + lam * (F - ζ * (x - a))) / (lam * ζ))
      (1 + lam * (F - ζ * (x - a)))⁻¹ x := fun x hx => by
    have h1 : HasDerivAt (fun x => 1 + lam * (F - ζ * (x - a))) (-(lam * ζ)) x := by
      have := ((((hasDerivAt_id' x).sub_const a).const_mul ζ).const_sub F).const_mul lam |>.const_add 1
      convert this using 1; ring
    have h2 := (h1.log (hp x hx).ne').neg.div_const (lam * ζ)
    convert h2 using 1
    field_simp
  have hc : ContinuousOn (fun x => (1 + lam * (F - ζ * (x - a)))⁻¹) (Set.uIcc a b) :=
    (by fun_prop : Continuous fun x => 1 + lam * (F - ζ * (x - a))).continuousOn.inv₀ fun x hx => (hp x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [sub_self, mul_zero, sub_zero]
  ring

/-- The breakpoints `0, q_0, …, q_r, 1`. -/
def tp (q : ℕ → KM 1) (r j : ℕ) : ℝ := if j = 0 then 0 else if j ≤ r + 1 then qs q (j - 1) else 1

/-- **The formula at fixed depth**: for a step path, `½ ∫₀¹ dx/(1 + λD(x))` is the value of the recursion. -/
theorem xint_step {lam : ℝ} (hlam : 0 < lam) {q : ℕ → KM 1} (hq : MonoT r q)
    (h1 : ((1 : KM 1) - q r).PosSemidef) :
    1 / 2 * ∫ x in (0 : ℝ)..1, (1 + lam * Dx q r x)⁻¹ = lam⁻¹ * (dq q 0 / (2 * DD lam q r 1) - Cc lam q r r) := by
  set f := fun x => (1 + lam * Dx q r x)⁻¹
  have hq0 := qs_nonneg hq (Nat.zero_le r)
  have hle1 : ∀ i ≤ r, qs q i ≤ 1 := fun i hi => qs_le_one hq h1 hi
  have htp0 : ∀ j, 0 ≤ tp q r j := fun j => by
    unfold tp; split_ifs
    · exact le_rfl
    · exact qs_nonneg hq (by omega)
    · exact zero_le_one
  have htp1 : ∀ j, tp q r j ≤ 1 := fun j => by
    unfold tp; split_ifs
    · exact zero_le_one
    · exact hle1 _ (by omega)
    · exact le_rfl
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_const.add (continuous_const.mul (continuous_Dx q r))).continuousOn.inv₀ fun x hx => by
      have := mul_nonneg hlam.le (Dx_nonneg hq h1 hx.2)
      exact (by linarith : (0 : ℝ) < 1 + lam * Dx q r x).ne'
  have hii : ∀ j < r + 2, IntervalIntegrable f volume (tp q r j) (tp q r (j + 1)) := fun j _ => by
    refine (hfc.mono ?_).intervalIntegrable
    exact Set.uIcc_subset_Icc ⟨htp0 _, htp1 _⟩ ⟨htp0 _, htp1 _⟩
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hii
  have e0 : tp q r 0 = 0 := by simp [tp]
  have eE : tp q r (r + 2) = 1 := by simp [tp]
  have eM : ∀ i ≤ r, tp q r (i + 1) = qs q i := fun i hi => by simp [tp, show i + 1 ≤ r + 1 by omega]
  rw [e0, eE] at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
  -- the first piece
  have hP0 : ∫ x in tp q r 0..tp q r (0 + 1), f x = qs q 0 * (1 + lam * Fq q r 1)⁻¹ := by
    rw [e0, eM 0 (Nat.zero_le r)]
    rw [intervalIntegral.integral_congr (g := fun _ => (1 + lam * Fq q r 1)⁻¹) fun x hx => by
      rw [Set.uIcc_of_le hq0] at hx
      simp only [f, Dx_piece0 hq hx.2]]
    simp
  -- the middle pieces
  have hPm : ∀ i ∈ range r, ∫ x in tp q r (i + 1)..tp q r (i + 1 + 1), f x =
      (log (1 + lam * Fq q r (i + 1)) - log (1 + lam * Fq q r (i + 1 + 1))) / (lam * zt r (i + 1)) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have ha : tp q r (i + 1) = qs q i := eM i (by omega)
    have hb : tp q r (i + 1 + 1) = qs q (i + 1) := eM (i + 1) (by omega)
    rw [ha, hb]
    have hab := qs_mono hq (Nat.le_succ i) (by omega : i + 1 ≤ r)
    rw [intervalIntegral.integral_congr (g := fun x => (1 + lam * (Fq q r (i + 1) - zt r (i + 1) * (x - qs q i)))⁻¹)
      fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        simp only [f]
        rw [Dx_piece hq (j := i + 1) (by omega) (by omega) (by simpa using hx.1) (fun _ => by simpa using hx.2)]
        simp]
    have hst := Fq_step (r := r) q (j := i + 1) (by omega) (by omega)
    have hdq : dq q (i + 1) = qs q (i + 1) - qs q i := by simp [dq]
    have hF : Fq q r (i + 1) - zt r (i + 1) * (qs q (i + 1) - qs q i) = Fq q r (i + 1 + 1) := by
      rw [hst, hdq]; ring
    rw [piece_int hlam (zt_pos (by omega)) hab (by rw [hF]; exact Fq_nonneg hq h1 (by omega) (by omega)), hF]
  -- the last piece
  have hPl : ∫ x in tp q r (r + 1)..tp q r (r + 1 + 1), f x = log (1 + lam * Fq q r (r + 1)) / lam := by
    rw [eM r le_rfl, show r + 1 + 1 = r + 2 by ring, eE]
    have hab := hle1 r le_rfl
    rw [intervalIntegral.integral_congr (g := fun x => (1 + lam * (Fq q r (r + 1) - zt r (r + 1) * (x - qs q r)))⁻¹)
      fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        simp only [f]
        rw [Dx_piece hq (j := r + 1) (by omega) le_rfl (by simpa using hx.1) (fun h => by omega)]
        simp]
    rw [piece_int hlam (zt_pos (by omega)) hab (by rw [zt_last, Fq_last]; simp), zt_last, Fq_last]
    simp
  rw [Finset.sum_congr rfl hPm, hP0, hPl]
  -- algebra
  have hDD : ∀ j, 1 + lam * Fq q r j = lam * DD lam q r j := fun j => by
    unfold DD; field_simp
  have hDpos : ∀ j, 1 ≤ j → j ≤ r + 1 → 0 < DD lam q r j := fun j hj hjr => DD_pos hlam hq h1 hj hjr
  have hterm : ∀ i ∈ range r, (log (1 + lam * Fq q r (i + 1)) - log (1 + lam * Fq q r (i + 1 + 1))) /
      (lam * zt r (i + 1)) = 2 * lam⁻¹ * (log (DD lam q r (i + 1) / DD lam q r (i + 1 + 1)) / (2 * zt r (i + 1))) :=
    fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have hz := (zt_pos (r := r) (l := i + 1) (by omega)).ne'
      rw [hDD, hDD, Real.log_mul hlam.ne' (hDpos (i + 1) (by omega) (by omega)).ne',
        Real.log_mul hlam.ne' (hDpos (i + 1 + 1) (by omega) (by omega)).ne',
        Real.log_div (hDpos (i + 1) (by omega) (by omega)).ne' (hDpos (i + 1 + 1) (by omega) (by omega)).ne']
      field_simp
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hDD, hDD]
  unfold Cc
  rw [show Ioc (r - r) r = Icc 1 r by ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
    sum_Icc_one (fun j => log (DD lam q r j / DD lam q r (j + 1)) / (2 * zt r j))]
  have hd0 : dq q 0 = qs q 0 := by simp [dq]
  rw [hd0]
  have hD1 := hDpos 1 le_add_self (by omega)
  field_simp
  ring

/-- `𝖳_in^1` at fixed depth equals `½ ∫₀¹ dx/(1 + λD(x))`. -/
theorem tinStep_quad {lam : ℝ} (hlam : 0 < lam) {q : ℕ → KM 1} (hq : MonoT r q)
    (h1 : ((1 : KM 1) - q r).PosSemidef) :
    TinStep lam (quadU (1 : KM 1)) 1 r q = 1 / 2 * ∫ x in (0 : ℝ)..1, (1 + lam * Dx q r x)⁻¹ := by
  rw [tinStep_rec hlam hq h1, xint_step hlam hq h1]

end Field

/-! ### The limit -/

section Limit

/-- `(1,…,1) ∈ ℝ¹`. -/
def one1 : Fin 1 → ℝ := fun _ => 1

lemma dot_one1 (A : KM 1) : one1 ⬝ᵥ (A *ᵥ one1) = A 0 0 := by simp [one1, dotProduct, mulVec]

lemma l1_one1 : l1 one1 = 1 := by simp [l1, one1]

/-- `D_B(x) = ∫₀¹(1 − max(x, B(s))) ds`. -/
def DB (B : ℝ → KM 1) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, (1 - max x (B s 0 0))

variable {B : ℝ → KM 1} {T : ℝ}

lemma WPath.entry_intg (hB : WPath B T) : IntervalIntegrable (fun s => B s 0 0) volume 0 1 := by
  have := hB.bil_intg one1 one1
  simpa only [dot_one1] using this

lemma WPath.max_intg (hB : WPath B T) (x : ℝ) : IntervalIntegrable (fun s => 1 - max x (B s 0 0)) volume 0 1 := by
  have h := hB.entry_intg
  have e : (fun s => 1 - max x (B s 0 0)) = fun s => 1 - (x + B s 0 0 + |x - B s 0 0|) / 2 := by
    funext s; rw [max_def]; split_ifs with h' <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_pos (by linarith)]] <;> ring
  rw [e]
  exact intervalIntegrable_const.sub (((intervalIntegrable_const.add h).add (intervalIntegrable_const.sub h).abs).div_const 2)

lemma DB_lip (hB : WPath B T) (x y : ℝ) : |DB B x - DB B y| ≤ |x - y| := by
  unfold DB
  rw [← intervalIntegral.integral_sub (hB.max_intg x) (hB.max_intg y)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc ∫ s in (0 : ℝ)..1, |1 - max x (B s 0 0) - (1 - max y (B s 0 0))| ≤ ∫ s in (0 : ℝ)..1, |x - y| := by
        refine intervalIntegral.integral_mono_on zero_le_one ((hB.max_intg x).sub (hB.max_intg y)).abs
          intervalIntegrable_const fun s _ => ?_
        rw [show 1 - max x (B s 0 0) - (1 - max y (B s 0 0)) = -(max x (B s 0 0) - max y (B s 0 0)) by ring,
          abs_neg]
        exact abs_max_sub_max_le_abs _ _ _
    _ = |x - y| := by simp

lemma continuous_DB (hB : WPath B T) : Continuous (DB B) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using DB_lip hB x y).continuous

lemma DB_nonneg (hB : WPath B T) (h1 : ∀ s ∈ Set.Ico (0 : ℝ) 1, ((1 : KM 1) - B s).PosSemidef) {x : ℝ}
    (hx : x ≤ 1) : 0 ≤ DB B x := by
  have := integral_le_of_Ioo (F := fun _ => (0 : ℝ)) (fun _ => le_rfl) (hB.max_intg x) fun s hs => by
    have h := psd_diag_nonneg (h1 s ⟨hs.1.le, hs.2⟩) 0
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h
    have : max x (B s 0 0) ≤ 1 := max_le hx (by linarith)
    linarith
  simpa [DB] using this

/-- The sampling error of `D`: `0 ≤ D_r(x) − D_B(x) ≤ (T − tr B(0)) δ_r`. -/
lemma Dx_sub_DB (hB : WPath B T) (r : ℕ) (x : ℝ) :
    |Dx (smp r B) r x - DB B x| ≤ (T - trK (B 0)) * dl r := by
  have hst : IntervalIntegrable (fun s => stp r (smp r B) s 0 0) volume 0 1 := by
    have := ii_floor (fun l => smp r B l 0 0) r; exact this
  have hst' : IntervalIntegrable (fun s => 1 - max x (stp r (smp r B) s 0 0)) volume 0 1 := by
    have := ii_floor (fun l => 1 - max x (smp r B l 0 0)) r; exact this
  rw [← Dx_eq_integral, DB, ← intervalIntegral.integral_sub hst' (hB.max_intg x)]
  -- `0 ≤ max x B − max x B_r ≤ B − B_r` on the cells
  have hcell : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ B s 0 0 - stp r (smp r B) s 0 0 := fun s hs => by
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    obtain ⟨a1, a2, -⟩ := floor_cell (R := r) hs'
    have := psd_diag_nonneg (hB.mono _ (zt_mem a1) s hs' a2) 0
    simpa [GaussianComparison.Cascade.stp, smp] using this
  have hdiff : IntervalIntegrable (fun s => B s 0 0 - stp r (smp r B) s 0 0) volume 0 1 := hB.entry_intg.sub hst
  have hI : ∫ s in (0 : ℝ)..1, (B s 0 0 - stp r (smp r B) s 0 0) ≤ (T - trK (B 0)) * dl r := by
    have h := hB.riemann one1 one1 r
    rw [l1_one1] at h
    rw [intervalIntegral.integral_sub hB.entry_intg hst]
    have e1 : ∫ s in (0 : ℝ)..1, one1 ⬝ᵥ (B s *ᵥ one1) = ∫ s in (0 : ℝ)..1, B s 0 0 := by simp only [dot_one1]
    have e2 : Rs r (smp r B) one1 one1 = ∫ s in (0 : ℝ)..1, stp r (smp r B) s 0 0 := by
      rw [Rs_eq_integral]; simp only [dot_one1]
    rw [e1, e2] at h
    have := (abs_le.1 h).1
    linarith
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((integral_le_of_Ioo (fun s => abs_nonneg _) hdiff fun s hs => ?_).trans hI)
  have hc := hcell s hs
  rw [show 1 - max x (stp r (smp r B) s 0 0) - (1 - max x (B s 0 0)) =
    max x (B s 0 0) - max x (stp r (smp r B) s 0 0) by ring]
  rw [abs_le]
  constructor
  · have : max x (stp r (smp r B) s 0 0) ≤ max x (B s 0 0) := max_le_max le_rfl (by linarith)
    linarith
  · have := abs_max_sub_max_le_abs (B s 0 0) (stp r (smp r B) s 0 0) x
    rw [max_comm x, max_comm x]
    linarith [le_abs_self (max (B s 0 0) x - max (stp r (smp r B) s 0 0) x), abs_of_nonneg hc]

lemma inv_sub_inv_le {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 + lam * a)⁻¹ - (1 + lam * b)⁻¹| ≤ lam * |a - b| := by
  have h1 : 0 < 1 + lam * a := by positivity
  have h2 : 0 < 1 + lam * b := by positivity
  rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2),
    show 1 + lam * b - (1 + lam * a) = lam * (b - a) by ring, abs_mul, abs_of_pos hlam, abs_sub_comm]
  rw [div_le_iff₀ (mul_pos h1 h2)]
  have : 1 ≤ (1 + lam * a) * (1 + lam * b) := by nlinarith [mul_nonneg (mul_nonneg hlam.le ha) (mul_nonneg hlam.le hb)]
  nlinarith [mul_nonneg hlam.le (abs_nonneg (a - b))]

/-- **`lem:tinquad_k`, the scalar case `eq:tinquad`**: for `k = 1`, `H = 1`, `Q = 1`,
`𝖳_in^1[B] = ½ ∫₀¹ dx/(1 + λD_B(x))`, `D_B(x) = ∫₀¹(1 − max(x,B(s))) ds`. (Moved here from `Product.lean`.) -/
theorem lem_tinquad_scalar {lam : ℝ} (hlam : 0 < lam) {B : ℝ → KM 1} (hB : B ∈ QLe (1 : KM 1)) :
    TinQ lam (quadU (1 : KM 1)) 1 B =
      1 / 2 * ∫ x in (0 : ℝ)..1, (1 + lam * ∫ s in (0 : ℝ)..1, (1 - max x (B s 0 0)))⁻¹ := by
  obtain ⟨T, hT⟩ := QP.wpath hB.1
  have h1 : ∀ r, ((1 : KM 1) - smp r B r).PosSemidef := fun r => hB.2 _ (zt_mem le_rfl)
  set g := fun x => (1 + lam * DB B x)⁻¹
  have hgc : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_const.add (continuous_const.mul (continuous_DB hT))).continuousOn.inv₀ fun x hx =>
      (by linarith [mul_nonneg hlam.le (DB_nonneg hT hB.2 hx.2)] : (0 : ℝ) < 1 + lam * DB B x).ne'
  have hgi : IntervalIntegrable g volume 0 1 := hgc.intervalIntegrable_of_Icc zero_le_one
  have hfi : ∀ r, IntervalIntegrable (fun x => (1 + lam * Dx (smp r B) r x)⁻¹) volume 0 1 := fun r =>
    ((continuous_const.add (continuous_const.mul (continuous_Dx _ r))).continuousOn.inv₀ fun x hx =>
      (by linarith [mul_nonneg hlam.le (Dx_nonneg (hT.monoT r) (h1 r) hx.2)] :
        (0 : ℝ) < 1 + lam * Dx (smp r B) r x).ne').intervalIntegrable_of_Icc zero_le_one
  have hbound : ∀ r, |TinStep lam (quadU (1 : KM 1)) 1 r (smp r B) - 1 / 2 * ∫ x in (0 : ℝ)..1, g x| ≤
      1 / 2 * (lam * ((T - trK (B 0)) * dl r)) := fun r => by
    rw [tinStep_quad hlam (hT.monoT r) (h1 r), ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← intervalIntegral.integral_sub (hfi r) hgi]
    refine mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_)
      (by norm_num)
    calc ∫ x in (0 : ℝ)..1, |(1 + lam * Dx (smp r B) r x)⁻¹ - g x| ≤ ∫ x in (0 : ℝ)..1, lam * ((T - trK (B 0)) * dl r) := by
          refine intervalIntegral.integral_mono_on zero_le_one ((hfi r).sub hgi).abs intervalIntegrable_const
            fun x hx => ?_
          exact (inv_sub_inv_le hlam (Dx_nonneg (hT.monoT r) (h1 r) hx.2) (DB_nonneg hT hB.2 hx.2)).trans
            (mul_le_mul_of_nonneg_left (Dx_sub_DB hT r x) hlam.le)
      _ = lam * ((T - trK (B 0)) * dl r) := by simp
  have ht : Tendsto (fun r => TinStep lam (quadU (1 : KM 1)) 1 r (smp r B)) atTop
      (𝓝 (1 / 2 * ∫ x in (0 : ℝ)..1, g x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun r => norm_nonneg _) (fun r => (hbound r).trans_eq' (Real.norm_eq_abs _)) ?_
    have := (dl_tendsto.const_mul (T - trK (B 0))).const_mul lam |>.const_mul (1 / 2 : ℝ)
    simpa only [mul_zero] using this
  exact ht.limUnder_eq

end Limit


end GaussianComparison.Cascade
