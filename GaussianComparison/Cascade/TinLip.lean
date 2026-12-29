/-
Paper V, `lem:functionals` (a) for `𝖳_in^Q`: the Lipschitz bound at fixed depth, for a smooth bounded loss.

Proof (Guerra's interpolation, as for `ψ_f` in `PsiLip.lean`). Double the marks and the leaf variable,
`ω_l, ξ ∈ ℝ^{k ⊕ k}`, and interpolate the field
`Y_θ = Σ_l [√(1−θ) (q_l − q_{l−1})^{1/2} ω_l^{(1)} + √θ (q'_l − q'_{l−1})^{1/2} ω_l^{(2)}]
  + √(1−θ) (Q − q_r)^{1/2} ξ^{(1)} + √θ (Q − q'_r)^{1/2} ξ^{(2)}`.
Its self-covariance is `Q` for every `θ`. At `θ = 0, 1` the cascade is that of `𝖳_in^Q(q)`, `𝖳_in^Q(q')`. For
`θ ∈ (0,1)` the derivative is computed by Gaussian integration by parts in the marks (`ibp_tlt`) and in the leaf
(`av_ibp_leaf`). The one-replica terms cancel, since the self-covariance does not move, and what is left is
`−(λ²/2) δ Σ_i E⟨∇u(y¹)ᵀ(q'_i − q_i)∇u(y²)⟩_i`.

Unlike `ψ_f`, the leaf space is not finite and the derivative of the exponent in `θ` is not bounded in the leaf
variable, so `hasDerivAt_casc` does not apply; the derivative of the leaf is computed directly
(`hasDerivAt_lfT`) and fed to `hasDerivAt_casc_leaf`.

The loss is assumed `C²` and bounded with bounded derivatives (`SmB`); the general Lipschitz case follows by
approximation (`TinExt.lean`).
-/
import GaussianComparison.Cascade.PsiExt

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

namespace TinLip

variable {k r : ℕ}

/-! ### Smooth bounded losses -/

/-- `w ↦ v ⬝ᵥ w` as a continuous linear functional. -/
def dotL (v : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ := ∑ a, v a • ContinuousLinearMap.proj a

@[simp] lemma dotL_apply (v w : Fin k → ℝ) : dotL v w = v ⬝ᵥ w := by
  simp [dotL, dotProduct]

/-- A `C²` loss, bounded with bounded first and second derivatives: gradient `g`, Hessian `G`. -/
structure SmB (u : (Fin k → ℝ) → ℝ) (g : (Fin k → ℝ) → Fin k → ℝ) (G : (Fin k → ℝ) → KM k)
    (B0 B1 B2 : ℝ) : Prop where
  du : ∀ y, HasFDerivAt u (dotL (g y)) y
  dg : ∀ y a, HasFDerivAt (fun y => g y a) (dotL (G y a)) y
  cG : Continuous G
  bu : ∀ y, |u y| ≤ B0
  bg : ∀ y a, |g y a| ≤ B1
  bG : ∀ y a b, |G y a b| ≤ B2
  nn1 : 0 ≤ B1

section SmBlemmas

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2)
include h

lemma SmB.cu : Continuous u := continuous_iff_continuousAt.2 fun y => (h.du y).continuousAt

lemma SmB.cg : Continuous g := continuous_pi fun a => continuous_iff_continuousAt.2 fun y => (h.dg y a).continuousAt

lemma SmB.B0_nonneg : 0 ≤ B0 := (abs_nonneg _).trans (h.bu 0)

lemma SmB.B2_nonneg [NeZero k] : 0 ≤ B2 := (abs_nonneg _).trans (h.bG 0 0 0)

/-- Directional derivative of `u`. -/
lemma SmB.line (y v : Fin k → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => u (y + s • v)) (g (y + s • v) ⬝ᵥ v) s := by
  have h1 : HasDerivAt (fun s : ℝ => y + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have := (h.du (y + s • v)).comp_hasDerivAt s h1
  simpa [Function.comp_def] using this

/-- Directional derivative of the gradient. -/
lemma SmB.lineg (y v : Fin k → ℝ) (a : Fin k) (s : ℝ) :
    HasDerivAt (fun s : ℝ => g (y + s • v) a) ((G (y + s • v) *ᵥ v) a) s := by
  have h1 : HasDerivAt (fun s : ℝ => y + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have := (h.dg (y + s • v) a).comp_hasDerivAt s h1
  simpa [mulVec, dotProduct, Function.comp_def] using this

end SmBlemmas

/-! ### Block matrices -/

/-- `[s A | t A']`, a `k × (k ⊕ k)` matrix. -/
def blk (s t : ℝ) (A A' : KM k) : Matrix (Fin k) (E2 k) ℝ :=
  Matrix.of fun i e => Sum.elim (fun j => s * A i j) (fun j => t * A' i j) e

lemma blk_mulVec (s t : ℝ) (A A' : KM k) (z : E2 k → ℝ) :
    blk s t A A' *ᵥ z = s • (A *ᵥ fun j => z (Sum.inl j)) + t • (A' *ᵥ fun j => z (Sum.inr j)) := by
  funext i
  simp [blk, mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]

lemma blk_mul_tr (s t s' t' : ℝ) (A A' : KM k) :
    blk s t A A' * (blk s' t' A A')ᵀ = (s * s') • (A * Aᵀ) + (t * t') • (A' * A'ᵀ) := by
  ext i j
  simp only [blk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma msq_mul_tr {D : KM k} (hD : D.PosSemidef) : msq D * (msq D)ᵀ = D := by
  rw [msq_transpose, msq_mul_self hD]

/-- The column `e` of a matrix. -/
def col (A : Matrix (Fin k) (E2 k) ℝ) (e : E2 k) : Fin k → ℝ := fun i => A i e

lemma mulVec_single (A : Matrix (Fin k) (E2 k) ℝ) (e : E2 k) (s : ℝ) :
    A *ᵥ (s • Pi.single e (1 : ℝ)) = s • col A e := by
  funext i
  simp [mulVec, dotProduct, col, Pi.single_apply, mul_comm]

lemma mulVec_eq_sum_col (A : Matrix (Fin k) (E2 k) ℝ) (z : E2 k → ℝ) : A *ᵥ z = ∑ e, z e • col A e := by
  funext i
  simp [mulVec, dotProduct, col, Finset.sum_apply, mul_comm]

/-- `Σ_e (dᵀ G c_e)` and `Σ_e (gᵀd_e)(hᵀc_e)` through `d cᵀ`. -/
lemma sum_col_quad (Dm Cm : Matrix (Fin k) (E2 k) ℝ) (G : KM k) :
    ∑ e, (G *ᵥ col Cm e) ⬝ᵥ col Dm e = ∑ a, ∑ b, G a b * (Dm * Cmᵀ) a b := by
  simp only [col, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring

lemma sum_col_pair (Dm Cm : Matrix (Fin k) (E2 k) ℝ) (v w : Fin k → ℝ) :
    ∑ e, (v ⬝ᵥ col Dm e) * (w ⬝ᵥ col Cm e) = v ⬝ᵥ ((Dm * Cmᵀ) *ᵥ w) := by
  have e1 : ∀ e, (v ⬝ᵥ col Dm e) * (w ⬝ᵥ col Cm e) = ∑ a, ∑ b, v a * (Dm a e * Cm b e * w b) := fun e => by
    simp only [col, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : v ⬝ᵥ ((Dm * Cmᵀ) *ᵥ w) = ∑ a, ∑ b, ∑ e, v a * (Dm a e * Cm b e * w b) := by
    simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun e _ => e1 e, e2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-! ### The interpolation -/

section Interp

variable (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (g : (Fin k → ℝ) → Fin k → ℝ) (Q : KM k) (q q' : ℕ → KM k)

/-- The coefficient of the marks of depth `l`. -/
def cM (θ : ℝ) (l : ℕ) : Matrix (Fin k) (E2 k) ℝ := blk (√(1 - θ)) (√θ) (msq (incr q l)) (msq (incr q' l))

/-- Its derivative in `θ`. -/
def dM (θ : ℝ) (l : ℕ) : Matrix (Fin k) (E2 k) ℝ :=
  blk (-(2 * √(1 - θ))⁻¹) ((2 * √θ)⁻¹) (msq (incr q l)) (msq (incr q' l))

/-- The coefficient of the leaf variable. -/
def cL (r : ℕ) (θ : ℝ) : Matrix (Fin k) (E2 k) ℝ := blk (√(1 - θ)) (√θ) (msq (Q - q r)) (msq (Q - q' r))

/-- Its derivative in `θ`. -/
def dL (r : ℕ) (θ : ℝ) : Matrix (Fin k) (E2 k) ℝ :=
  blk (-(2 * √(1 - θ))⁻¹) ((2 * √θ)⁻¹) (msq (Q - q r)) (msq (Q - q' r))

/-- The interpolating field. -/
def Yv (θ : ℝ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) : Fin k → ℝ :=
  (∑ l : Fin (r + 1), cM q q' θ l *ᵥ ω l) + cL Q q q' r θ *ᵥ ξ

/-- Its derivative in `θ`. -/
def dYv (θ : ℝ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) : Fin k → ℝ :=
  (∑ l : Fin (r + 1), dM q q' θ l *ᵥ ω l) + dL Q q q' r θ *ᵥ ξ

/-- The interpolating exponent. -/
def HT (θ : ℝ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) : ℝ := -lam * u (Yv Q q q' θ ω ξ)

/-- Its derivative in `θ`. -/
def HDT (θ : ℝ) (x : Branch (E2 k → ℝ) r × (E2 k → ℝ)) : ℝ :=
  -lam * (g (Yv Q q q' θ x.1 x.2) ⬝ᵥ dYv Q q q' θ x.1 x.2)

end Interp


/-! ### Bounds -/

/-- `Σ_{i,e} |A_{ie}|`. -/
def sA {E : Type*} [Fintype E] (A : Matrix (Fin k) E ℝ) : ℝ := ∑ i, ∑ e, |A i e|

lemma sA_nonneg {E : Type*} [Fintype E] (A : Matrix (Fin k) E ℝ) : 0 ≤ sA A := by unfold sA; positivity

lemma norm_mulVec_le' {E : Type*} [Fintype E] (A : Matrix (Fin k) E ℝ) (z : E → ℝ) : ‖A *ᵥ z‖ ≤ sA A * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by have := sA_nonneg A; positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ e, |A i e * z e| ≤ ∑ e, |A i e| * ‖z‖ := Finset.sum_le_sum fun e _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z e)
      (abs_nonneg _)
  have h2 : ∑ e, |A i e| ≤ sA A :=
    Finset.single_le_sum (f := fun i => ∑ e, |A i e|) (fun _ _ => by positivity) (mem_univ i)
  rw [← Finset.sum_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

lemma sA_blk (s t : ℝ) (A A' : KM k) : sA (blk s t A A') = |s| * sA A + |t| * sA A' := by
  simp only [sA, blk, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, abs_mul, Finset.mul_sum,
    Finset.sum_add_distrib]

lemma abs_dot_le {v w : Fin k → ℝ} {B : ℝ} (hv : ∀ a, |v a| ≤ B) : |v ⬝ᵥ w| ≤ k * B * ‖w‖ := by
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |v a * w a| ≤ ∑ _a : Fin k, B * ‖w‖ := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul (hv a) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w a) (abs_nonneg _)
          ((abs_nonneg _).trans (hv a))
    _ = k * B * ‖w‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

section SmBlip

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2)
include h

/-- A smooth bounded loss is `k B₁`-Lipschitz. -/
lemma SmB.lip (y y' : Fin k → ℝ) : |u y - u y'| ≤ k * B1 * ‖y - y'‖ := by
  obtain ⟨c, hc, hF⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => u (y' + s • (y - y')))
    (fun s => g (y' + s • (y - y')) ⬝ᵥ (y - y')) zero_lt_one
    (fun s _ => (h.line y' (y - y') s).continuousAt.continuousWithinAt) fun s _ => h.line y' (y - y') s
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at hF
  rw [← hF]
  exact abs_dot_le fun a => h.bg _ a

end SmBlip

/-! ### Linear fields -/

section Lin

variable {E F : Type*} [Fintype E] [Fintype F] {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ}
  {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ} (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam)
  (A : Fin (r + 1) → Matrix (Fin k) E ℝ) (C : Matrix (Fin k) F ℝ) {Bd : ℝ} (hA : ∀ l, sA (A l) ≤ Bd)

/-- The exponent `−λ u(Σ_l A_l ω_l + C ξ)`. -/
def Hlin (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (A : Fin (r + 1) → Matrix (Fin k) E ℝ) (C : Matrix (Fin k) F ℝ)
    (ω : Branch (E → ℝ) r) (ξ : F → ℝ) : ℝ :=
  -lam * u ((∑ l, A l *ᵥ ω l) + C *ᵥ ξ)

include h hlam hA

lemma hok_lin : HOK (Hlin lam u A C) (lam * (k * B1) * Bd) (lam * B0) where
  hK := by
    have := (sA_nonneg (A 0)).trans (hA 0)
    have := h.nn1
    positivity
  meas := by
    have hc : Continuous fun x : Branch (E → ℝ) r × (F → ℝ) => Hlin lam u A C x.1 x.2 := by
      unfold Hlin
      exact continuous_const.mul (h.cu.comp (by fun_prop))
    exact hc.measurable
  lip ξ ω ω' := by
    have h1 := h.lip ((∑ l, A l *ᵥ ω l) + C *ᵥ ξ) ((∑ l, A l *ᵥ ω' l) + C *ᵥ ξ)
    have e : ((∑ l, A l *ᵥ ω l) + C *ᵥ ξ) - ((∑ l, A l *ᵥ ω' l) + C *ᵥ ξ) = ∑ l, A l *ᵥ (ω l - ω' l) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => (mulVec_sub _ _ _).symm
    rw [e] at h1
    have h2 : ‖∑ l, A l *ᵥ (ω l - ω' l)‖ ≤ Bd * ∑ l, ‖ω l - ω' l‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => (norm_mulVec_le' _ _).trans
        (mul_le_mul_of_nonneg_right (hA l) (norm_nonneg _))
    have hkB : 0 ≤ (k : ℝ) * B1 := mul_nonneg (Nat.cast_nonneg _) h.nn1
    have h3 : |u ((∑ l, A l *ᵥ ω l) + C *ᵥ ξ) - u ((∑ l, A l *ᵥ ω' l) + C *ᵥ ξ)| ≤
        k * B1 * (Bd * ∑ l, ‖ω l - ω' l‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hkB)
    show -lam * u _ ≤ -lam * u _ + _
    have := neg_le_of_abs_le h3
    nlinarith
  bd0 ξ := by
    show |-lam * u _| ≤ lam * B0
    rw [abs_mul, abs_neg, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left (h.bu _) hlam

end Lin

/-! ### The interpolating exponent is admissible -/

/-- The bound on the coefficients of the marks. -/
def BM (r : ℕ) (q q' : ℕ → KM k) : ℝ := ∑ l ∈ range (r + 1), (sA (msq (incr q l)) + sA (msq (incr q' l)))

lemma sA_cM_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (q q' : ℕ → KM k) {l : ℕ} (hl : l ≤ r) :
    sA (cM q q' θ l) ≤ BM r q q' := by
  rw [cM, sA_blk, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have s1 : √(1 - θ) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hθ.1])
  have s2 : √θ ≤ 1 := Real.sqrt_le_one.2 hθ.2
  have h1 := sA_nonneg (msq (incr q l))
  have h2 := sA_nonneg (msq (incr q' l))
  have h3 : sA (msq (incr q l)) + sA (msq (incr q' l)) ≤ BM r q q' :=
    Finset.single_le_sum (f := fun l => sA (msq (incr q l)) + sA (msq (incr q' l))) (fun j _ => add_nonneg (sA_nonneg (msq (incr q j))) (sA_nonneg (msq (incr q' j))))
      (Finset.mem_range.2 (by omega))
  nlinarith [Real.sqrt_nonneg (1 - θ), Real.sqrt_nonneg θ]

lemma HT_eq (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (q q' : ℕ → KM k) (θ : ℝ) :
    HT (r := r) lam u Q q q' θ = Hlin lam u (fun l => cM q q' θ l) (cL Q q q' r θ) := rfl

lemma HT_OK {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
    (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam) (Q : KM k) (q q' : ℕ → KM k) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HOK (HT (r := r) lam u Q q q' θ) (lam * (k * B1) * BM r q q') (lam * B0) := by
  rw [HT_eq]
  exact hok_lin h hlam _ _ fun l => sA_cM_le hθ q q' (by have := l.2; omega)


/-! ### The two ends -/

section Ends

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam) (Q : KM k) (q q' : ℕ → KM k)

/-- The exponent of `𝖳_in^Q(q)` at depth `r`. -/
def Hk (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (r : ℕ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r)
    (ξ : Fin k → ℝ) : ℝ := -lam * u (wq q ω + msq (Q - q r) *ᵥ ξ)

lemma Hk_eq (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (r : ℕ) (q : ℕ → KM k) :
    Hk lam u Q r q = Hlin lam u (fun l => msq (incr q l)) (msq (Q - q r)) := rfl

lemma TinStep_eq (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (r : ℕ) (q : ℕ → KM k) :
    TinStep lam u Q r q = -lam⁻¹ * casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q)) := rfl

include h hlam in
lemma Hk_OK : HOK (Hk lam u Q r q) (lam * (k * B1) * BM r q q') (lam * B0) := by
  rw [Hk_eq]
  refine hok_lin h hlam _ _ fun l => ?_
  have hl : (l : ℕ) ∈ range (r + 1) := Finset.mem_range.2 l.2
  exact (le_add_of_nonneg_right (sA_nonneg _)).trans
    (Finset.single_le_sum (f := fun l => sA (msq (incr q l)) + sA (msq (incr q' l)))
      (fun j _ => add_nonneg (sA_nonneg _) (sA_nonneg _)) hl)

include h hlam in
lemma Hk_OK' : HOK (Hk lam u Q r q') (lam * (k * B1) * BM r q q') (lam * B0) := by
  rw [Hk_eq]
  refine hok_lin h hlam _ _ fun l => ?_
  have hl : (l : ℕ) ∈ range (r + 1) := Finset.mem_range.2 l.2
  exact (le_add_of_nonneg_left (sA_nonneg _)).trans
    (Finset.single_le_sum (f := fun l => sA (msq (incr q l)) + sA (msq (incr q' l)))
      (fun j _ => add_nonneg (sA_nonneg _) (sA_nonneg _)) hl)

lemma meas_inl : Measurable fun z : E2 k → ℝ => fun a => z (Sum.inl a) := by fun_prop

lemma meas_inr : Measurable fun z : E2 k → ℝ => fun a => z (Sum.inr a) := by fun_prop

lemma Yv_zero (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    Yv Q q q' 0 ω ξ = wq q (fun i a => ω i (Sum.inl a)) + msq (Q - q r) *ᵥ fun a => ξ (Sum.inl a) := by
  simp only [Yv, cM, cL, blk_mulVec, sub_zero, Real.sqrt_one, Real.sqrt_zero, one_smul, zero_smul, add_zero, wq,
    incr]

lemma Yv_one (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    Yv Q q q' 1 ω ξ = wq q' (fun i a => ω i (Sum.inr a)) + msq (Q - q' r) *ᵥ fun a => ξ (Sum.inr a) := by
  simp only [Yv, cM, cL, blk_mulVec, sub_self, Real.sqrt_one, Real.sqrt_zero, one_smul, zero_smul, zero_add, wq,
    incr]

include h in
lemma lfE_HT_zero (ω : Branch (E2 k → ℝ) r) :
    lfE (gaussV (E := E2 k) 1) (HT lam u Q q q' 0) ω =
      lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q) fun i a => ω i (Sum.inl a) := by
  simp only [lfE, HT, Yv_zero]
  congr 1
  have hc : Continuous fun ζ : Fin k → ℝ => exp (Hk lam u Q r q (fun i a => ω i (Sum.inl a)) ζ) := by
    unfold Hk; exact Real.continuous_exp.comp (continuous_const.mul (h.cu.comp (by fun_prop)))
  rw [← map_inl_gauss (k := k), integral_map meas_inl.aemeasurable hc.aestronglyMeasurable]
  rfl

include h in
lemma lfE_HT_one (ω : Branch (E2 k → ℝ) r) :
    lfE (gaussV (E := E2 k) 1) (HT lam u Q q q' 1) ω =
      lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q') fun i a => ω i (Sum.inr a) := by
  simp only [lfE, HT, Yv_one]
  congr 1
  have hc : Continuous fun ζ : Fin k → ℝ => exp (Hk lam u Q r q' (fun i a => ω i (Sum.inr a)) ζ) := by
    unfold Hk; exact Real.continuous_exp.comp (continuous_const.mul (h.cu.comp (by fun_prop)))
  rw [← map_inr_gauss (k := k), integral_map meas_inr.aemeasurable hc.aestronglyMeasurable]
  rfl

include h hlam in
lemma casc_HT_zero : casc (P2 k) (lfE (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' 0)) =
    casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q)) := by
  have e : lfE (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' 0) =
      fun ω => lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q) fun i => (fun z a => z (Sum.inl a)) (ω i) :=
    funext fun ω => lfE_HT_zero h Q q q' ω
  rw [e]
  have hOK := Hk_OK h hlam Q q q' (r := r)
  exact casc_map expMom_gauss meas_inl (fun l => map_inl_gauss) hOK.hK (hOK.lfE_lip (NeZero.ne _))

include h hlam in
lemma casc_HT_one : casc (P2 k) (lfE (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' 1)) =
    casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q')) := by
  have e : lfE (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' 1) =
      fun ω => lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q') fun i => (fun z a => z (Sum.inr a)) (ω i) :=
    funext fun ω => lfE_HT_one h Q q q' ω
  rw [e]
  have hOK := Hk_OK' h hlam Q q q' (r := r)
  exact casc_map expMom_gauss meas_inr (fun l => map_inr_gauss) hOK.hK (hOK.lfE_lip (NeZero.ne _))

include h hlam in
lemma HT_abs_le (θ : ℝ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) : |HT lam u Q q q' θ ω ξ| ≤ lam * B0 := by
  unfold HT; rw [abs_mul, abs_neg, abs_of_nonneg hlam]
  exact mul_le_mul_of_nonneg_left (h.bu _) hlam

include h in
lemma cont_Yv (ω : Branch (E2 k → ℝ) r) : Continuous fun p : ℝ × (E2 k → ℝ) => Yv Q q q' p.1 ω p.2 := by
  simp only [Yv, cM, cL, blk_mulVec]
  have h1 : Continuous fun θ : ℝ => √(1 - θ) := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have h2 : Continuous fun θ : ℝ => √θ := Real.continuous_sqrt
  fun_prop

include h in
lemma cont_expHT (ω : Branch (E2 k → ℝ) r) :
    Continuous fun p : ℝ × (E2 k → ℝ) => exp (HT lam u Q q q' p.1 ω p.2) := by
  unfold HT; exact Real.continuous_exp.comp (continuous_const.mul (h.cu.comp (cont_Yv h Q q q' ω)))

include h hlam in
lemma int_expHT (θ : ℝ) (ω : Branch (E2 k → ℝ) r) :
    Integrable (fun ξ => exp (HT lam u Q q q' θ ω ξ)) (gaussV (E := E2 k) 1) := by
  refine (integrable_const (exp (lam * B0))).mono'
    ((cont_expHT h Q q q' ω).comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 ((le_abs_self _).trans (HT_abs_le h hlam Q q q' θ ω ξ))

include h hlam in
/-- `θ ↦ E X₀(θ)` is continuous on `[0,1]`. -/
lemma casc_HT_contOn : ContinuousOn (fun θ => casc (P2 k) (lfE (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' θ)))
    (Set.Icc 0 1) := by
  intro θ₀ hθ₀
  have hπ : (gaussV (E := E2 k) 1) ≠ 0 := NeZero.ne _
  have hK := (HT_OK h hlam Q q q' (r := r) hθ₀).hK
  refine casc_tendsto_of_lip hK expMom_gauss ?_ ((HT_OK h hlam Q q q' hθ₀).lfE_lip hπ) fun ω => ?_
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact (HT_OK h hlam Q q q' hθ).lfE_lip hπ
  · refine (Continuous.tendsto ?_ θ₀).mono_left nhdsWithin_le_nhds
    have hF := cont_expHT h Q q q' ω (lam := lam)
    have hZ : Continuous fun θ => ∫ ξ, exp (HT lam u Q q q' θ ω ξ) ∂gaussV (E := E2 k) 1 := by
      refine continuous_of_dominated (bound := fun _ => exp (lam * B0)) (fun θ => ?_) (fun θ => ?_)
        (integrable_const _) (Eventually.of_forall fun ξ => ?_)
      · exact (hF.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun ξ => ?_
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.2 ((le_abs_self _).trans (HT_abs_le h hlam Q q q' θ ω ξ))
      · have := hF.comp (Continuous.prodMk continuous_id (continuous_const (y := ξ)))
        exact this
    show Continuous fun θ => log (∫ ξ, exp (HT lam u Q q q' θ ω ξ) ∂gaussV (E := E2 k) 1)
    exact hZ.log fun θ => (integral_exp_pos (int_expHT h hlam Q q q' θ ω)).ne'

end Ends


/-! ### The derivative of the leaf -/

section LeafDer

lemma hasDerivAt_sqrt_one_sub {θ : ℝ} (hθ : θ < 1) : HasDerivAt (fun θ : ℝ => √(1 - θ)) (-(2 * √(1 - θ))⁻¹) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => 1 - θ) (-1) θ := by simpa using (hasDerivAt_id θ).const_sub 1
  have h2 := (Real.hasDerivAt_sqrt (by linarith : (1 - θ) ≠ 0)).comp θ h1
  convert h2 using 1
  · rfl
  · rw [one_div]; ring

lemma hasDerivAt_sqrt' {θ : ℝ} (hθ : 0 < θ) : HasDerivAt (fun θ : ℝ => √θ) ((2 * √θ)⁻¹) θ := by
  convert Real.hasDerivAt_sqrt hθ.ne' using 1; field_simp

lemma hasDerivAt_blk {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (A A' : KM k) (z : E2 k → ℝ) :
    HasDerivAt (fun θ => blk (√(1 - θ)) (√θ) A A' *ᵥ z) (blk (-(2 * √(1 - θ))⁻¹) ((2 * √θ)⁻¹) A A' *ᵥ z) θ := by
  have e : (fun θ : ℝ => blk (√(1 - θ)) (√θ) A A' *ᵥ z) = fun θ : ℝ =>
      √(1 - θ) • (A *ᵥ fun j => z (Sum.inl j)) + √θ • (A' *ᵥ fun j => z (Sum.inr j)) :=
    funext fun θ => blk_mulVec _ _ _ _ _
  rw [e, blk_mulVec]
  exact ((hasDerivAt_sqrt_one_sub hθ.2).smul_const _).add ((hasDerivAt_sqrt' hθ.1).smul_const _)

variable (Q : KM k) (q q' : ℕ → KM k)

lemma hasDerivAt_Yv {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    HasDerivAt (fun θ => Yv Q q q' θ ω ξ) (dYv Q q q' θ ω ξ) θ := by
  unfold Yv dYv
  exact (HasDerivAt.fun_sum fun l _ => hasDerivAt_blk hθ _ _ (ω l)).add (hasDerivAt_blk hθ _ _ ξ)

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam)

include h in
lemma hasDerivAt_HT {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    HasDerivAt (fun θ => HT lam u Q q q' θ ω ξ) (HDT lam g Q q q' θ (ω, ξ)) θ := by
  have := ((h.du (Yv Q q q' θ ω ξ)).comp_hasDerivAt θ (hasDerivAt_Yv Q q q' hθ ω ξ)).const_mul (-lam)
  simpa [HT, HDT, Function.comp_def] using this

/-- The bound on the coefficients of the leaf variable. -/
def BL (r : ℕ) (Q : KM k) (q q' : ℕ → KM k) : ℝ := sA (msq (Q - q r)) + sA (msq (Q - q' r))

lemma BL_nonneg : 0 ≤ BL r Q q q' := add_nonneg (sA_nonneg _) (sA_nonneg _)

lemma BM_nonneg : 0 ≤ BM r q q' :=
  Finset.sum_nonneg fun j _ => add_nonneg (sA_nonneg (msq (incr q j))) (sA_nonneg (msq (incr q' j)))

/-- The coefficients of the derivative on `[ρ, 1 − ρ]`. -/
lemma dcoef_le {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ θ) (h2 : θ ≤ 1 - ρ) :
    |(-(2 * √(1 - θ))⁻¹)| ≤ (2 * √ρ)⁻¹ ∧ |(2 * √θ)⁻¹| ≤ (2 * √ρ)⁻¹ := by
  have hr : 0 < √ρ := Real.sqrt_pos.2 hρ
  have a1 : √ρ ≤ √(1 - θ) := Real.sqrt_le_sqrt (by linarith)
  have a2 : √ρ ≤ √θ := Real.sqrt_le_sqrt h1
  have b1 : 0 < √(1 - θ) := hr.trans_le a1
  have b2 : 0 < √θ := hr.trans_le a2
  rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact ⟨inv_anti₀ (by positivity) (by linarith), inv_anti₀ (by positivity) (by linarith)⟩

lemma sA_blk_le {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ θ) (h2 : θ ≤ 1 - ρ) (A A' : KM k) :
    sA (blk (-(2 * √(1 - θ))⁻¹) ((2 * √θ)⁻¹) A A') ≤ (2 * √ρ)⁻¹ * (sA A + sA A') := by
  rw [sA_blk]
  obtain ⟨c1, c2⟩ := dcoef_le hρ h1 h2
  have := sA_nonneg A; have := sA_nonneg A'
  nlinarith

lemma norm_dYv_le {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ θ) (h2 : θ ≤ 1 - ρ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    ‖dYv Q q q' θ ω ξ‖ ≤ (2 * √ρ)⁻¹ * (BM r q q' * (∑ l, ‖ω l‖) + BL r Q q q' * ‖ξ‖) := by
  have hc : 0 ≤ (2 * √ρ)⁻¹ := by positivity
  have e1 : ∀ l : Fin (r + 1), sA (dM q q' θ l) ≤ (2 * √ρ)⁻¹ * BM r q q' := fun l => by
    refine (sA_blk_le hρ h1 h2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact Finset.single_le_sum (f := fun l => sA (msq (incr q l)) + sA (msq (incr q' l)))
      (fun j _ => add_nonneg (sA_nonneg _) (sA_nonneg _)) (Finset.mem_range.2 l.2)
  have e2 : sA (dL Q q q' r θ) ≤ (2 * √ρ)⁻¹ * BL r Q q q' := sA_blk_le hρ h1 h2 _ _
  unfold dYv
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖∑ l : Fin (r + 1), dM q q' θ l *ᵥ ω l‖ ≤ (2 * √ρ)⁻¹ * BM r q q' * ∑ l, ‖ω l‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (norm_mulVec_le' _ _).trans (mul_le_mul_of_nonneg_right (e1 l) (norm_nonneg _))
  have h4 := (norm_mulVec_le' (dL Q q q' r θ) ξ).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg ξ))
  nlinarith

include h hlam in
lemma abs_HDT_le {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ θ) (h2 : θ ≤ 1 - ρ) (x : Branch (E2 k → ℝ) r × (E2 k → ℝ)) :
    |HDT lam g Q q q' θ x| ≤ lam * (k * B1) * ((2 * √ρ)⁻¹ * (BM r q q' * (∑ l, ‖x.1 l‖) + BL r Q q q' * ‖x.2‖)) := by
  unfold HDT
  rw [abs_mul, abs_neg, abs_of_nonneg hlam, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_dot_le (v := g (Yv Q q q' θ x.1 x.2)) (w := dYv Q q q' θ x.1 x.2)
    fun a => h.bg _ a).trans ?_) hlam
  exact mul_le_mul_of_nonneg_left (norm_dYv_le Q q q' hρ h1 h2 x.1 x.2) (mul_nonneg (Nat.cast_nonneg _) h.nn1)

/-- `E‖ξ‖` for a standard Gaussian vector. -/
def m1 (k : ℕ) : ℝ := ∫ ξ, ‖ξ‖ ∂gaussV (E := E2 k) 1

lemma integrable_norm_gauss : Integrable (fun ξ : E2 k → ℝ => ‖ξ‖) (gaussV (E := E2 k) 1) := by
  refine (expMom_gauss (E := E2 k) |>.exp 0 1).mono' continuous_norm.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), one_mul]
  have := Real.add_one_le_exp ‖ξ‖; linarith [norm_nonneg ξ]

lemma m1_nonneg : 0 ≤ m1 k := integral_nonneg fun _ => norm_nonneg _

lemma int_aff (A B : ℝ) : Integrable (fun ξ : E2 k → ℝ => A + B * ‖ξ‖) (gaussV (E := E2 k) 1) :=
  (integrable_const A).add (integrable_norm_gauss.const_mul B)

/-- The leaf of the interpolation. -/
def lfT (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (Q : KM k) (q q' : ℕ → KM k) (θ : ℝ) : Branch (E2 k → ℝ) r → ℝ :=
  lfE (gaussV (E := E2 k) 1) (HT lam u Q q q' θ)

include h hlam in
/-- **The derivative of the leaf in `θ`.** -/
lemma hasDerivAt_lfT {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (ω : Branch (E2 k → ℝ) r) :
    HasDerivAt (fun θ => lfT lam u Q q q' θ ω)
      (av (gaussV (E := E2 k) 1) (HT lam u Q q q' θ₀) (HDT lam g Q q q' θ₀) ω) θ₀ := by
  set ρ := min θ₀ (1 - θ₀) / 2 with hρdef
  have hρ : 0 < ρ := by have := hθ.1; have := hθ.2; positivity
  have hρ1 : ρ ≤ θ₀ / 2 := by have := min_le_left θ₀ (1 - θ₀); linarith
  have hρ2 : ρ ≤ (1 - θ₀) / 2 := by have := min_le_right θ₀ (1 - θ₀); linarith
  have hball : ∀ x ∈ Metric.ball θ₀ ρ, ρ ≤ x ∧ x ≤ 1 - ρ ∧ x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  set γ := gaussV (E := E2 k) 1
  set F : ℝ → (E2 k → ℝ) → ℝ := fun θ ξ => exp (HT lam u Q q q' θ ω ξ)
  set F' : ℝ → (E2 k → ℝ) → ℝ := fun θ ξ => exp (HT lam u Q q q' θ ω ξ) * HDT lam g Q q q' θ (ω, ξ)
  set S := ∑ l, ‖ω l‖
  set c := lam * (k * B1) * (2 * √ρ)⁻¹
  have hc : 0 ≤ c := by have := h.nn1; positivity
  have hcont : ∀ θ, Continuous (F θ) := fun θ => by
    have := (cont_expHT h Q q q' ω (lam := lam)).comp (Continuous.prodMk (continuous_const (y := θ)) continuous_id)
    exact this
  have hcontD : ∀ θ, Continuous fun ξ => HDT lam g Q q q' θ (ω, ξ) := fun θ => by
    unfold HDT dYv
    have := cont_Yv h Q q q' ω
    exact continuous_const.mul ((h.cg.comp (this.comp (Continuous.prodMk continuous_const continuous_id))).dotProduct
      (by fun_prop))
  have hbd : ∀ θ ∈ Metric.ball θ₀ ρ, ∀ ξ, ‖F' θ ξ‖ ≤ exp (lam * B0) * (c * (BM r q q' * S + BL r Q q q' * ‖ξ‖)) :=
    fun θ hθ' ξ => by
      obtain ⟨a1, a2, -⟩ := hball θ hθ'
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans (HT_abs_le h hlam Q q q' θ ω ξ))) ?_ (abs_nonneg _)
        (exp_pos _).le
      have := abs_HDT_le Q q q' h hlam hρ a1 a2 (ω, ξ)
      simp only at this
      calc |HDT lam g Q q q' θ (ω, ξ)| ≤ _ := this
        _ = c * (BM r q q' * S + BL r Q q q' * ‖ξ‖) := by simp only [c]; ring
  have hbi : Integrable (fun ξ : E2 k → ℝ => exp (lam * B0) * (c * (BM r q q' * S + BL r Q q q' * ‖ξ‖))) γ :=
    (int_aff (exp (lam * B0) * (c * (BM r q q' * S))) (exp (lam * B0) * (c * BL r Q q q'))).congr
      (Eventually.of_forall fun ξ => by ring)
  obtain ⟨-, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (F := F) (F' := F') (x₀ := θ₀)
    (Metric.ball_mem_nhds θ₀ hρ) (Eventually.of_forall fun θ => (hcont θ).aestronglyMeasurable)
    (int_expHT h hlam Q q q' θ₀ ω) ((hcont θ₀).mul (hcontD θ₀)).aestronglyMeasurable
    (Eventually.of_forall fun ξ θ hθ' => hbd θ hθ' ξ) hbi
    (Eventually.of_forall fun ξ θ hθ' => (hasDerivAt_HT Q q q' h (hball θ hθ').2.2 ω ξ).exp)
  have hZ := integral_exp_pos (int_expHT h hlam Q q q' θ₀ ω)
  have hlog := hD.log hZ.ne'
  have e : av γ (HT lam u Q q q' θ₀) (HDT lam g Q q q' θ₀) ω = (∫ ξ, F' θ₀ ξ ∂γ) / ∫ ξ, F θ₀ ξ ∂γ := by
    simp only [av, integral_tilted, smul_eq_mul, F, F']
    rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only; ring)
  rw [e]
  exact hlog

include h hlam in
/-- The derivative of the leaf is bounded on `[ρ, 1 − ρ]`. -/
lemma abs_av_HDT_le {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ θ) (h2 : θ ≤ 1 - ρ) (ω : Branch (E2 k → ℝ) r) :
    |av (gaussV (E := E2 k) 1) (HT lam u Q q q' θ) (HDT lam g Q q q' θ) ω| ≤
      exp (2 * (lam * B0)) * (lam * (k * B1) * ((2 * √ρ)⁻¹ * (BM r q q' * (∑ l, ‖ω l‖) + BL r Q q q' * m1 k))) := by
  set γ := gaussV (E := E2 k) 1
  have hZ := integral_exp_pos (int_expHT h hlam Q q q' θ ω)
  have hZlow : exp (-(lam * B0)) ≤ ∫ ξ, exp (HT lam u Q q q' θ ω ξ) ∂γ := by
    have : ∫ _ξ, exp (-(lam * B0)) ∂γ ≤ ∫ ξ, exp (HT lam u Q q q' θ ω ξ) ∂γ :=
      integral_mono (integrable_const _) (int_expHT h hlam Q q q' θ ω) fun ξ =>
        exp_le_exp.2 (neg_le_of_abs_le (HT_abs_le h hlam Q q q' θ ω ξ))
    simpa using this
  set c := lam * (k * B1) * (2 * √ρ)⁻¹
  have hc : 0 ≤ c := by have := h.nn1; positivity
  have hb : ∀ ξ, |exp (HT lam u Q q q' θ ω ξ) / (∫ ξ, exp (HT lam u Q q q' θ ω ξ) ∂γ) * HDT lam g Q q q' θ (ω, ξ)| ≤
      exp (2 * (lam * B0)) * (c * (BM r q q' * (∑ l, ‖ω l‖) + BL r Q q q' * ‖ξ‖)) := fun ξ => by
    rw [abs_mul, abs_div, abs_of_pos (exp_pos _), abs_of_pos hZ]
    have h3 : exp (HT lam u Q q q' θ ω ξ) / (∫ ξ, exp (HT lam u Q q q' θ ω ξ) ∂γ) ≤ exp (2 * (lam * B0)) := by
      rw [div_le_iff₀ hZ]
      calc exp (HT lam u Q q q' θ ω ξ) ≤ exp (lam * B0) := exp_le_exp.2 ((le_abs_self _).trans (HT_abs_le h hlam Q q q' θ ω ξ))
        _ = exp (2 * (lam * B0)) * exp (-(lam * B0)) := by rw [← exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left hZlow (exp_pos _).le
    have h4 := abs_HDT_le Q q q' h hlam hρ h1 h2 (ω, ξ)
    simp only at h4
    have h5 : |HDT lam g Q q q' θ (ω, ξ)| ≤ c * (BM r q q' * (∑ l, ‖ω l‖) + BL r Q q q' * ‖ξ‖) := by
      simp only [c]; linarith
    exact mul_le_mul h3 h5 (abs_nonneg _) (exp_pos _).le
  have hint : Integrable (fun ξ : E2 k → ℝ => exp (2 * (lam * B0)) * (c * (BM r q q' * (∑ l, ‖ω l‖) +
      BL r Q q q' * ‖ξ‖))) γ :=
    (int_aff (exp (2 * (lam * B0)) * (c * (BM r q q' * ∑ l, ‖ω l‖)))
      (exp (2 * (lam * B0)) * (c * BL r Q q q'))).congr (Eventually.of_forall fun ξ => by ring)
  simp only [av, integral_tilted, smul_eq_mul]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    hint (Eventually.of_forall hb)).trans (le_of_eq ?_))
  rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) (integrable_norm_gauss.const_mul _),
    integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul, m1, c]
  ring

end LeafDer


/-! ### Integration by parts in the leaf -/

section LeafIbp

variable {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {E : Type*} [Fintype E] [DecidableEq E] {H : Branch M r → (E → ℝ) → ℝ} {K C₀ : ℝ}

lemma integrable_coord_gauss (e : E) : Integrable (fun ξ : E → ℝ => ξ e) (gaussV (E := E) 1) := by
  refine (expMom_gauss (E := E) |>.exp 0 1).mono' (continuous_apply e).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, one_mul]
  have h1 : |ξ e| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ e
  have := Real.add_one_le_exp ‖ξ‖; linarith [norm_nonneg ξ]

/-- **Gaussian integration by parts in the leaf**: `⟨ξ_e φ⟩ = ⟨∂_e φ + φ ∂_e H⟩`. -/
lemma av_ibp_leaf (hH : HOK H K C₀) (e : E) {φ φ' H' : Branch M r × (E → ℝ) → ℝ} {C C' D : ℝ}
    (hφ : OB C φ) (hφ' : OB C' φ') (hD : OB D H')
    (hdH : ∀ ω ξ, HasDerivAt (fun s : ℝ => H ω (ξ + s • Pi.single e 1)) (H' (ω, ξ)) 0)
    (hdφ : ∀ ω ξ, HasDerivAt (fun s : ℝ => φ (ω, ξ + s • Pi.single e 1)) (φ' (ω, ξ)) 0) (ω : Branch M r) :
    av (gaussV (E := E) 1) H (fun x => x.2 e * φ x) ω = av (gaussV (E := E) 1) H (fun x => φ' x + φ x * H' x) ω := by
  have hπ : (gaussV (E := E) 1) ≠ 0 := NeZero.ne _
  rw [hH.av_eq hπ, hH.av_eq hπ]
  set L := lfE (gaussV (E := E) 1) H ω
  set f : (E → ℝ) → ℝ := fun ξ => exp (H ω ξ - L) * φ (ω, ξ)
  set f' : (E → ℝ) → ℝ := fun ξ => exp (H ω ξ - L) * (H' (ω, ξ) * φ (ω, ξ) + φ' (ω, ξ))
  have hmH : Measurable (H ω) := hH.meas.comp measurable_prodMk_left
  have hmφ : Measurable fun ξ => φ (ω, ξ) := hφ.1.comp measurable_prodMk_left
  have hmφ' : Measurable fun ξ => φ' (ω, ξ) := hφ'.1.comp measurable_prodMk_left
  have hmD : Measurable fun ξ => H' (ω, ξ) := hD.1.comp measurable_prodMk_left
  set B := exp (C₀ + K * ∑ i, ‖ω i‖ - L)
  have hE : ∀ ξ, exp (H ω ξ - L) ≤ B := fun ξ =>
    exp_le_exp.2 (by linarith [(le_abs_self _).trans (hH.abs_le ω ξ)])
  have hf : ∀ ξ, |f ξ| ≤ B * C := fun ξ => by
    simp only [f]; rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hE ξ) (hφ.2 _) (abs_nonneg _) (exp_pos _).le
  have hf' : ∀ ξ, |f' ξ| ≤ B * (D * C + C') := fun ξ => by
    simp only [f']; rw [abs_mul, abs_of_pos (exp_pos _)]
    refine mul_le_mul (hE ξ) ((abs_add_le _ _).trans (add_le_add ?_ (hφ'.2 _))) (abs_nonneg _) (exp_pos _).le
    rw [abs_mul]; exact mul_le_mul (hD.2 _) (hφ.2 _) (abs_nonneg _) ((abs_nonneg _).trans (hD.2 (ω, ξ)))
  have hmf : Measurable f := ((hmH.sub measurable_const).exp).mul hmφ
  have hmf' : Measurable f' := ((hmH.sub measurable_const).exp).mul ((hmD.mul hmφ).add hmφ')
  have hif : Integrable f (gaussV (E := E) 1) :=
    (integrable_const (B * C)).mono' hmf.aestronglyMeasurable (Eventually.of_forall fun ξ => hf ξ)
  have hif' : Integrable f' (gaussV (E := E) 1) :=
    (integrable_const (B * (D * C + C'))).mono' hmf'.aestronglyMeasurable (Eventually.of_forall fun ξ => hf' ξ)
  have hig : Integrable (fun ξ => ξ e * f ξ) (gaussV (E := E) 1) := by
    refine ((integrable_coord_gauss e).norm.mul_const (B * C)).mono'
      ((continuous_apply e).measurable.mul hmf).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf ξ) (abs_nonneg _)
  have hd : ∀ ξ, HasDerivAt (fun s : ℝ => f (ξ + s • Pi.single e 1)) (f' ξ) 0 := fun ξ => by
    have h1 := ((hdH ω ξ).sub_const L).exp.mul (hdφ ω ξ)
    simp only [zero_smul, add_zero] at h1
    convert h1 using 1
    simp only [f']; ring
  have key := (ibpDir_gauss (E := E) e).ibp f f' hd hig hif' hif
  calc ∫ s, exp (H ω s - L) * (s e * φ (ω, s)) ∂gaussV (E := E) 1 = ∫ ξ, ξ e * f ξ ∂gaussV (E := E) 1 :=
        integral_congr_ae (Eventually.of_forall fun ξ => by simp only [f]; ring)
    _ = ∫ ξ, f' ξ ∂gaussV (E := E) 1 := key
    _ = _ := integral_congr_ae (Eventually.of_forall fun ξ => by simp only [f']; ring)

lemma int_tilt_OB (hH : HOK H K C₀) (ω : Branch M r) {φ : Branch M r × (E → ℝ) → ℝ} {C : ℝ} (hφ : OB C φ) :
    Integrable (fun s => φ (ω, s)) ((gaussV (E := E) 1).tilted (H ω)) := by
  have := isProbabilityMeasure_tilted (hH.int (π₀ := gaussV (E := E) 1) ω)
  exact (integrable_const C).mono' (hφ.1.comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hφ.2 _)

lemma int_tilt_coord (hH : HOK H K C₀) (ω : Branch M r) (e : E) {φ : Branch M r × (E → ℝ) → ℝ} {C : ℝ}
    (hφ : OB C φ) : Integrable (fun s => s e * φ (ω, s)) ((gaussV (E := E) 1).tilted (H ω)) := by
  rw [integrable_tilted_iff (hH.int ω)]
  set B := exp (C₀ + K * ∑ i, ‖ω i‖)
  have hm : Measurable fun s : E → ℝ => exp (H ω s) • (s e * φ (ω, s)) :=
    (hH.meas.comp measurable_prodMk_left).exp.smul ((continuous_apply e).measurable.mul
      (hφ.1.comp measurable_prodMk_left))
  refine ((integrable_coord_gauss e).norm.mul_const (B * C)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs, smul_eq_mul]
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  have h1 : exp (H ω s) ≤ B := exp_le_exp.2 ((le_abs_self _).trans (hH.abs_le ω s))
  have h2 := hφ.2 (ω, s)
  have h3 := abs_nonneg (s e)
  calc exp (H ω s) * (|s e| * |φ (ω, s)|) ≤ B * (|s e| * C) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) (exp_pos _).le
    _ = |s e| * (B * C) := by ring

end LeafIbp

/-! ### The observables of the integration by parts -/

section Obs

variable (lam : ℝ) (g : (Fin k → ℝ) → Fin k → ℝ) (G : (Fin k → ℝ) → KM k) (Q : KM k) (q q' : ℕ → KM k) (θ : ℝ)

/-- `−λ ∇u(Y)·d` for a column `d`. -/
def oG (d : Fin k → ℝ) (x : Branch (E2 k → ℝ) r × (E2 k → ℝ)) : ℝ := -lam * (g (Yv Q q q' θ x.1 x.2) ⬝ᵥ d)

/-- `−λ dᵀ ∇²u(Y) c`. -/
def oH (c d : Fin k → ℝ) (x : Branch (E2 k → ℝ) r × (E2 k → ℝ)) : ℝ :=
  -lam * ((G (Yv Q q q' θ x.1 x.2) *ᵥ c) ⬝ᵥ d)

end Obs

section ObsLemmas

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam) (Q : KM k) (q q' : ℕ → KM k) (θ : ℝ)

include h in
lemma cont_Yx : Continuous fun x : Branch (E2 k → ℝ) r × (E2 k → ℝ) => Yv Q q q' θ x.1 x.2 := by
  unfold Yv; fun_prop

include h hlam in
lemma oG_OB (d : Fin k → ℝ) : OB (lam * (k * B1 * ‖d‖)) (oG (r := r) lam g Q q q' θ d) := by
  refine ⟨(continuous_const.mul ((h.cg.comp (cont_Yx h Q q q' θ)).dotProduct continuous_const)).measurable,
    fun x => ?_⟩
  unfold oG; rw [abs_mul, abs_neg, abs_of_nonneg hlam]
  exact mul_le_mul_of_nonneg_left (abs_dot_le fun a => h.bg _ a) hlam

include h in
lemma abs_Gc_le (y c : Fin k → ℝ) (a : Fin k) : |(G y *ᵥ c) a| ≤ k * B2 * ‖c‖ := by
  simp only [mulVec]
  exact abs_dot_le fun b => h.bG y a b

include h hlam in
lemma oH_OB (c d : Fin k → ℝ) : OB (lam * (k * (k * B2 * ‖c‖) * ‖d‖)) (oH (r := r) lam G Q q q' θ c d) := by
  refine ⟨(continuous_const.mul (((h.cG.comp (cont_Yx h Q q q' θ)).matrix_mulVec continuous_const).dotProduct
    continuous_const)).measurable, fun x => ?_⟩
  unfold oH; rw [abs_mul, abs_neg, abs_of_nonneg hlam]
  exact mul_le_mul_of_nonneg_left (abs_dot_le fun a => abs_Gc_le h _ c a) hlam

/-- Shifting a mark moves the field along a column. -/
lemma Yv_sh (l : Fin (r + 1)) (e : E2 k) (s : ℝ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    Yv Q q q' θ (sh l (Pi.single e (1 : ℝ)) s ω) ξ = Yv Q q q' θ ω ξ + s • col (cM q q' θ l) e := by
  have h1 : ∀ j : Fin (r + 1), cM q q' θ j *ᵥ sh l (Pi.single e (1 : ℝ)) s ω j =
      cM q q' θ j *ᵥ ω j + if j = l then s • col (cM q q' θ l) e else 0 := fun j => by
    by_cases hj : j = l
    · subst hj; simp [sh, mulVec_add, mulVec_single]
    · simp [sh, hj]
  simp only [Yv, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

/-- Shifting the leaf variable moves the field along a column. -/
lemma Yv_shL (e : E2 k) (s : ℝ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    Yv Q q q' θ ω (ξ + s • Pi.single e (1 : ℝ)) = Yv Q q q' θ ω ξ + s • col (cL Q q q' r θ) e := by
  simp only [Yv, mulVec_add, mulVec_single]; abel

include h in
lemma dirD_HT (l : Fin (r + 1)) (e : E2 k) :
    DirD l (Pi.single e (1 : ℝ)) (fun x => HT lam u Q q q' θ x.1 x.2) (oG lam g Q q q' θ (col (cM q q' θ l) e)) :=
  fun ω ξ => by
    have := (h.line (Yv Q q q' θ ω ξ) (col (cM q q' θ l) e) 0).const_mul (-lam)
    simp only [zero_smul, add_zero] at this
    show HasDerivAt (fun s => -lam * u (Yv Q q q' θ (sh l (Pi.single e (1 : ℝ)) s ω) ξ)) _ 0
    simp only [Yv_sh]
    exact this

include h in
lemma dirD_oG (l : Fin (r + 1)) (e : E2 k) (d : Fin k → ℝ) :
    DirD l (Pi.single e (1 : ℝ)) (oG lam g Q q q' θ d) (oH lam G Q q q' θ (col (cM q q' θ l) e) d) :=
  fun ω ξ => by
    show HasDerivAt (fun s => -lam * (g (Yv Q q q' θ (sh l (Pi.single e (1 : ℝ)) s ω) ξ) ⬝ᵥ d)) _ 0
    simp only [Yv_sh, dotProduct]
    have : HasDerivAt (fun s : ℝ => ∑ a, g (Yv Q q q' θ ω ξ + s • col (cM q q' θ l) e) a * d a)
        (∑ a, (G (Yv Q q q' θ ω ξ) *ᵥ col (cM q q' θ l) e) a * d a) 0 := by
      refine HasDerivAt.fun_sum fun a _ => ?_
      have := (h.lineg (Yv Q q q' θ ω ξ) (col (cM q q' θ l) e) a 0).mul_const (d a)
      simpa using this
    exact this.const_mul (-lam)

include h in
lemma dirL_HT (e : E2 k) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    HasDerivAt (fun s : ℝ => HT lam u Q q q' θ ω (ξ + s • Pi.single e 1))
      (oG lam g Q q q' θ (col (cL Q q q' r θ) e) (ω, ξ)) 0 := by
  have := (h.line (Yv Q q q' θ ω ξ) (col (cL Q q q' r θ) e) 0).const_mul (-lam)
  simp only [zero_smul, add_zero] at this
  show HasDerivAt (fun s : ℝ => -lam * u (Yv Q q q' θ ω (ξ + s • Pi.single e 1))) _ 0
  simp only [Yv_shL]
  exact this

include h in
lemma dirL_oG (e : E2 k) (d : Fin k → ℝ) (ω : Branch (E2 k → ℝ) r) (ξ : E2 k → ℝ) :
    HasDerivAt (fun s : ℝ => oG lam g Q q q' θ d (ω, ξ + s • Pi.single e 1))
      (oH lam G Q q q' θ (col (cL Q q q' r θ) e) d (ω, ξ)) 0 := by
  show HasDerivAt (fun s : ℝ => -lam * (g (Yv Q q q' θ ω (ξ + s • Pi.single e 1)) ⬝ᵥ d)) _ 0
  simp only [Yv_shL, dotProduct]
  have : HasDerivAt (fun s : ℝ => ∑ a, g (Yv Q q q' θ ω ξ + s • col (cL Q q q' r θ) e) a * d a)
      (∑ a, (G (Yv Q q q' θ ω ξ) *ᵥ col (cL Q q q' r θ) e) a * d a) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have := (h.lineg (Yv Q q q' θ ω ξ) (col (cL Q q q' r θ) e) a 0).mul_const (d a)
    simpa using this
  exact this.const_mul (-lam)

/-- The derivative of the exponent, split along the coordinates of the marks and the leaf. -/
lemma HDT_split (x : Branch (E2 k → ℝ) r × (E2 k → ℝ)) :
    HDT lam g Q q q' θ x = (∑ l : Fin (r + 1), ∑ e, x.1 l e * oG lam g Q q q' θ (col (dM q q' θ l) e) x) +
      ∑ e, x.2 e * oG lam g Q q q' θ (col (dL Q q q' r θ) e) x := by
  simp only [HDT, dYv, oG, mulVec_eq_sum_col, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

end ObsLemmas

/-! ### The covariance identities -/

section Cov

variable {Q : KM k} {q q' : ℕ → KM k}

lemma dM_cM {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hq : MonoT r q) (hq' : MonoT r q') {l : ℕ} (hl : l ≤ r) :
    dM q q' θ l * (cM q q' θ l)ᵀ = (1 / 2 : ℝ) • (incr q' l - incr q l) := by
  have h1 : 0 < √(1 - θ) := Real.sqrt_pos.2 (by linarith [hθ.2])
  have h2 : 0 < √θ := Real.sqrt_pos.2 hθ.1
  rw [dM, cM, blk_mul_tr, msq_mul_tr (incr_psd hq hl), msq_mul_tr (incr_psd hq' hl)]
  have e1 : -(2 * √(1 - θ))⁻¹ * √(1 - θ) = -(1 / 2) := by field_simp
  have e2 : (2 * √θ)⁻¹ * √θ = 1 / 2 := by field_simp
  rw [e1, e2, smul_sub, neg_smul]; abel

lemma dL_cL {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hQ : (Q - q r).PosSemidef) (hQ' : (Q - q' r).PosSemidef) :
    dL Q q q' r θ * (cL Q q q' r θ)ᵀ = (1 / 2 : ℝ) • (q r - q' r) := by
  have h1 : 0 < √(1 - θ) := Real.sqrt_pos.2 (by linarith [hθ.2])
  have h2 : 0 < √θ := Real.sqrt_pos.2 hθ.1
  rw [dL, cL, blk_mul_tr, msq_mul_tr hQ, msq_mul_tr hQ']
  have e1 : -(2 * √(1 - θ))⁻¹ * √(1 - θ) = -(1 / 2) := by field_simp
  have e2 : (2 * √θ)⁻¹ * √θ = 1 / 2 := by field_simp
  rw [e1, e2]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- `Σ_{l ≤ i} d_l c_lᵀ = ½(q'_i − q_i)`. -/
lemma sum_dM_cM {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hq : MonoT r q) (hq' : MonoT r q') {i : ℕ} (hi : i ≤ r) :
    ∑ l ∈ range (i + 1), dM q q' θ l * (cM q q' θ l)ᵀ = (1 / 2 : ℝ) • (q' i - q i) := by
  rw [Finset.sum_congr rfl fun l hl => dM_cM hθ hq hq' (by have := Finset.mem_range.1 hl; omega), ← Finset.smul_sum,
    Finset.sum_sub_distrib, sum_range_incr, sum_range_incr]

/-- The self-covariance does not move: `Σ_l d_l c_lᵀ + d_L c_Lᵀ = 0`. -/
lemma sum_dc_total {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hq : MonoT r q) (hq' : MonoT r q')
    (hQ : (Q - q r).PosSemidef) (hQ' : (Q - q' r).PosSemidef) :
    (∑ l : Fin (r + 1), dM q q' θ l * (cM q q' θ l)ᵀ) + dL Q q q' r θ * (cL Q q q' r θ)ᵀ = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => dM q q' θ l * (cM q q' θ l)ᵀ), sum_dM_cM hθ hq hq' le_rfl,
    dL_cL hθ hQ hQ', ← smul_add]
  simp

end Cov


/-! ### The derivative after integration by parts -/

section Main

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam) {Q : KM k} {q q' : ℕ → KM k}

/-- The linear form `M ↦ −λ⟨G, M⟩ + λ² vᵀMw`. -/
def Phi (lam : ℝ) (Gm : KM k) (v w : Fin k → ℝ) (A : KM k) : ℝ :=
  -lam * ∑ a, ∑ b, Gm a b * A a b + lam ^ 2 * (v ⬝ᵥ (A *ᵥ w))

lemma Phi_add (lam : ℝ) (Gm : KM k) (v w : Fin k → ℝ) (A B : KM k) :
    Phi lam Gm v w (A + B) = Phi lam Gm v w A + Phi lam Gm v w B := by
  simp only [Phi, Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_mulVec, dotProduct_add]; ring

lemma Phi_zero (lam : ℝ) (Gm : KM k) (v w : Fin k → ℝ) : Phi lam Gm v w 0 = 0 := by simp [Phi]

lemma Phi_sum (lam : ℝ) (Gm : KM k) (v w : Fin k → ℝ) {ι : Type*} (I : Finset ι) (A : ι → KM k) :
    Phi lam Gm v w (∑ i ∈ I, A i) = ∑ i ∈ I, Phi lam Gm v w (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Phi_zero]
  | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Phi_add, ih]

/-- The one-replica terms of one block of coefficients. -/
lemma one_rep_block (Dm Cm : Matrix (Fin k) (E2 k) ℝ) (θ : ℝ) (x : Branch (E2 k → ℝ) r × (E2 k → ℝ)) :
    ∑ e, (oH lam G Q q q' θ (col Cm e) (col Dm e) x + oG lam g Q q q' θ (col Dm e) x * oG lam g Q q q' θ (col Cm e) x) =
      Phi lam (G (Yv Q q q' θ x.1 x.2)) (g (Yv Q q q' θ x.1 x.2)) (g (Yv Q q q' θ x.1 x.2)) (Dm * Cmᵀ) := by
  simp only [oH, oG, Finset.sum_add_distrib, Phi]
  rw [← sum_col_quad Dm Cm, ← sum_col_pair Dm Cm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The two-replica terms of the levels `≤ i`. -/
lemma two_rep (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hq : MonoT r q) (hq' : MonoT r q') {i : ℕ} (hi : i ≤ r)
    (x y : Branch (E2 k → ℝ) r × (E2 k → ℝ)) :
    ∑ l : Fin (r + 1), (if (l : ℕ) ≤ i then ∑ e, oG lam g Q q q' θ (col (dM q q' θ l) e) x *
        oG lam g Q q q' θ (col (cM q q' θ l) e) y else 0) =
      lam ^ 2 / 2 * (g (Yv Q q q' θ x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' θ y.1 y.2))) := by
  have e1 : ∀ l : Fin (r + 1), (∑ e, oG lam g Q q q' θ (col (dM q q' θ l) e) x *
      oG lam g Q q q' θ (col (cM q q' θ l) e) y) =
      lam ^ 2 * (g (Yv Q q q' θ x.1 x.2) ⬝ᵥ ((dM q q' θ l * (cM q q' θ l)ᵀ) *ᵥ g (Yv Q q q' θ y.1 y.2))) := fun l => by
    simp only [oG]
    rw [← sum_col_pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [e1]
  have e2 : (∑ l : Fin (r + 1), if (l : ℕ) ≤ i then lam ^ 2 * (g (Yv Q q q' θ x.1 x.2) ⬝ᵥ
      ((dM q q' θ l * (cM q q' θ l)ᵀ) *ᵥ g (Yv Q q q' θ y.1 y.2))) else 0) =
      ∑ l ∈ range (i + 1), lam ^ 2 * (g (Yv Q q q' θ x.1 x.2) ⬝ᵥ
        ((dM q q' θ l * (cM q q' θ l)ᵀ) *ᵥ g (Yv Q q q' θ y.1 y.2))) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ i then lam ^ 2 * (g (Yv Q q q' θ x.1 x.2) ⬝ᵥ
      ((dM q q' θ l * (cM q q' θ l)ᵀ) *ᵥ g (Yv Q q q' θ y.1 y.2))) else 0), ← Finset.sum_filter]
    congr 1
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e2, ← Finset.mul_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, sum_dM_cM hθ hq hq' hi, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

end Main


section MainThm

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam) {Q : KM k} {q q' : ℕ → KM k}
  (hq : MonoT r q) (hq' : MonoT r q') (hQ : (Q - q r).PosSemidef) (hQ' : (Q - q' r).PosSemidef)
  {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1)

set_option maxHeartbeats 3200000 in
include h hlam hq hq' hQ hQ' hθ in
/-- **The derivative, after integration by parts**: `−(λ²/2) δ Σ_i E⟨∇u(y¹)ᵀ(q'_i − q_i)∇u(y²)⟩_i`. -/
theorem tlt_HDT :
    tlt (P2 k) (lfE (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' θ₀))
        (av (gaussV (E := E2 k) 1) (HT lam u Q q q' θ₀) (HDT lam g Q q q' θ₀)) =
      -(dl r * ∑ i ∈ range (r + 1), lev (P2 k) (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' θ₀) i
        fun x y => lam ^ 2 / 2 * (g (Yv Q q q' θ₀ x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' θ₀ y.1 y.2)))) := by
  set π₀ := gaussV (E := E2 k) 1 with hπdef
  set H := HT (r := r) lam u Q q q' θ₀ with hHdef
  have hπ : π₀ ≠ 0 := NeZero.ne _
  have hθI : θ₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  have hOK : HOK H _ _ := HT_OK h hlam Q q q' (r := r) hθI
  have hP : ExpMom (P2 k) := expMom_gauss
  have hLip := hOK.lfE_lip (π₀ := π₀) hπ
  -- the observables
  set cMc : Fin (r + 1) → E2 k → Fin k → ℝ := fun l e => col (cM q q' θ₀ l) e
  set dMc : Fin (r + 1) → E2 k → Fin k → ℝ := fun l e => col (dM q q' θ₀ l) e
  set cLc : E2 k → Fin k → ℝ := fun e => col (cL Q q q' r θ₀) e
  set dLc : E2 k → Fin k → ℝ := fun e => col (dL Q q q' r θ₀) e
  set uM := fun l e => oG (r := r) lam g Q q q' θ₀ (dMc l e)
  set hM := fun l e => oG (r := r) lam g Q q q' θ₀ (cMc l e)
  set uM' := fun l e => oH (r := r) lam G Q q q' θ₀ (cMc l e) (dMc l e)
  set uL := fun e => oG (r := r) lam g Q q q' θ₀ (dLc e)
  set hL := fun e => oG (r := r) lam g Q q q' θ₀ (cLc e)
  set uL' := fun e => oH (r := r) lam G Q q q' θ₀ (cLc e) (dLc e)
  have obG : ∀ d, OB (lam * (k * B1 * ‖d‖)) (oG (r := r) lam g Q q q' θ₀ d) := fun d => oG_OB h hlam Q q q' θ₀ d
  have obH : ∀ c d, OB (lam * (k * (k * B2 * ‖c‖) * ‖d‖)) (oH (r := r) lam G Q q q' θ₀ c d) :=
    fun c d => oH_OB h hlam Q q q' θ₀ c d
  -- Step A: split the average of the derivative
  have hA : av π₀ H (HDT lam g Q q q' θ₀) = fun ω =>
      (∑ l : Fin (r + 1), ∑ e, ω l e * av π₀ H (uM l e) ω) + ∑ e, av π₀ H (fun x => x.2 e * uL e x) ω := by
    funext ω
    have e0 : (fun s => HDT lam g Q q q' θ₀ (ω, s)) = fun s =>
        (∑ l : Fin (r + 1), ∑ e, ω l e * uM l e (ω, s)) + ∑ e, s e * uL e (ω, s) :=
      funext fun s => HDT_split Q q q' θ₀ (ω, s)
    simp only [av]
    rw [e0, integral_add (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ =>
        (int_tilt_OB hOK ω (obG _)).const_mul _) (integrable_finsetSum _ fun e _ => int_tilt_coord hOK ω e (obG _)),
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => (int_tilt_OB hOK ω (obG _)).const_mul _,
      integral_finsetSum _ fun e _ => int_tilt_coord hOK ω e (obG _)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun e _ => (int_tilt_OB hOK ω (obG _)).const_mul _]
    exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _
  -- Step B: integration by parts in the leaf
  have hB : ∀ e ω, av π₀ H (fun x => x.2 e * uL e x) ω = av π₀ H (fun x => uL' e x + uL e x * hL e x) ω :=
    fun e ω => av_ibp_leaf hOK e (obG _) (obH _ _) (obG _) (fun ω ξ => dirL_HT h Q q q' θ₀ e ω ξ)
      (fun ω ξ => dirL_oG h Q q q' θ₀ e (dLc e) ω ξ) ω
  -- Step C: linearity of `Ẽ`
  have hEG : ∀ l e, EG (lam * (k * B1 * ‖dMc l e‖)) (1 + 0) fun ω : Branch (E2 k → ℝ) r =>
      ω l e * av π₀ H (uM l e) ω := fun l e => by
    have h1 := (obG (dMc l e)).av hOK hπ
    have h2 : EG (lam * (k * B1 * ‖dMc l e‖)) 0 (av π₀ H (uM l e)) :=
      ⟨h1.1, h1.nonneg 0, le_rfl, fun ω => by simpa using h1.2 ω⟩
    exact h2.mul_coord (continuous_apply e) (fun z => norm_le_pi_norm z e) l
  have hint := fun {C c : ℝ} {φ : Branch (E2 k → ℝ) r → ℝ} (h : EG C c φ) => tlt_integrable_EG hOK.hK hP hLip h
  have hobL : ∀ e, OB _ (av π₀ H fun x => uL' e x + uL e x * hL e x) := fun e =>
    (((obH (cLc e) (dLc e)).add ((obG (dLc e)).mul (obG (cLc e)))).av hOK hπ)
  have hC : tlt (P2 k) (lfE π₀ H) (av π₀ H (HDT lam g Q q q' θ₀)) =
      (∑ l : Fin (r + 1), ∑ e, tlt (P2 k) (lfE π₀ H) fun ω => ω l e * av π₀ H (uM l e) ω) +
        ∑ e, tlt (P2 k) (lfE π₀ H) (av π₀ H fun x => uL' e x + uL e x * hL e x) := by
    rw [hA]
    simp only [hB]
    simp only [tlt_exp, mul_add, Finset.mul_sum]
    have hi2 : ∀ e, Integrable (fun ω => exp (lgW (P2 k) (lfE π₀ H) (Icc 1 r) ω) *
        av π₀ H (fun x => uL' e x + uL e x * hL e x) ω) (brLaw (P2 k) r) := fun e => hOK.tlt_int hP hπ (hobL e)
    rw [integral_add (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hint (hEG l e))
        (integrable_finsetSum _ fun e _ => hi2 e),
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hint (hEG l e),
      integral_finsetSum _ fun e _ => hi2 e]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    exact integral_finsetSum _ fun e _ => hint (hEG l e)
  -- Step D: integration by parts in the marks
  have hD : ∀ l e, (tlt (P2 k) (lfE π₀ H) fun ω => ω l e * av π₀ H (uM l e) ω) =
      tlt (P2 k) (lfE π₀ H) (av π₀ H fun x => uM' l e x + uM l e x * hM l e x) -
        dl r * ∑ i ∈ Icc (l : ℕ) r, lev (P2 k) π₀ H i fun x y => uM l e x * hM l e y := fun l e =>
    ibp_tlt (P := P2 k) (π₀ := π₀) (H := H) (g := fun z : E2 k → ℝ => z e) (u := uM l e) (u' := uM' l e)
      (H' := hM l e) hOK hP hπ l (Pi.single e (1 : ℝ)) (dirD_HT h Q q q' θ₀ l e) (obG _) (obH _ _) (obG _)
      (dirD_oG h Q q q' θ₀ l e (dMc l e)) (ibpDir_gauss e)
  -- Step E: the one-replica terms cancel
  have hobM : ∀ l e, OB _ (av π₀ H fun x => uM' l e x + uM l e x * hM l e x) := fun l e =>
    (((obH (cMc l e) (dMc l e)).add ((obG (dMc l e)).mul (obG (cMc l e)))).av hOK hπ)
  have hE : (∑ l : Fin (r + 1), ∑ e, tlt (P2 k) (lfE π₀ H) (av π₀ H fun x => uM' l e x + uM l e x * hM l e x)) +
      ∑ e, tlt (P2 k) (lfE π₀ H) (av π₀ H fun x => uL' e x + uL e x * hL e x) = 0 := by
    have e1 : ∀ l : Fin (r + 1), (∑ e, tlt (P2 k) (lfE π₀ H) (av π₀ H fun x => uM' l e x + uM l e x * hM l e x)) =
        tlt (P2 k) (lfE π₀ H) fun ω => ∑ e, av π₀ H (fun x => uM' l e x + uM l e x * hM l e x) ω := fun l =>
      (hOK.tlt_sum hP hπ univ fun e _ => hobM l e).symm
    simp only [e1]
    rw [← hOK.tlt_sum hP hπ univ fun l _ => OB.sum univ fun e _ => hobM l e,
      ← hOK.tlt_sum hP hπ univ fun e _ => hobL e,
      ← hOK.tlt_add hP hπ (OB.sum univ fun l _ => OB.sum univ fun e _ => hobM l e) (OB.sum univ fun e _ => hobL e)]
    have hz : (fun ω => (∑ l : Fin (r + 1), ∑ e, av π₀ H (fun x => uM' l e x + uM l e x * hM l e x) ω) +
        ∑ e, av π₀ H (fun x => uL' e x + uL e x * hL e x) ω) = fun _ => 0 := by
      funext ω
      have hi : ∀ (φ : Branch (E2 k → ℝ) r × (E2 k → ℝ) → ℝ) (C : ℝ), OB C φ →
          Integrable (fun s => φ (ω, s)) (π₀.tilted (H ω)) := fun φ C hφ => int_tilt_OB hOK ω hφ
      have hiM : ∀ l e, Integrable (fun s => uM' l e (ω, s) + uM l e (ω, s) * hM l e (ω, s)) (π₀.tilted (H ω)) :=
        fun l e => hi _ _ ((obH (cMc l e) (dMc l e)).add ((obG (dMc l e)).mul (obG (cMc l e))))
      have hiL : ∀ e, Integrable (fun s => uL' e (ω, s) + uL e (ω, s) * hL e (ω, s)) (π₀.tilted (H ω)) :=
        fun e => hi _ _ ((obH (cLc e) (dLc e)).add ((obG (dLc e)).mul (obG (cLc e))))
      simp only [av]
      rw [Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun e _ => hiM l e).symm,
        ← integral_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hiM l e,
        ← integral_finsetSum _ fun e _ => hiL e,
        ← integral_add (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hiM l e)
          (integrable_finsetSum _ fun e _ => hiL e)]
      have hpt : ∀ s, ((∑ l : Fin (r + 1), ∑ e, (uM' l e (ω, s) + uM l e (ω, s) * hM l e (ω, s))) +
          ∑ e, (uL' e (ω, s) + uL e (ω, s) * hL e (ω, s))) = 0 := fun s => by
        have e2 := fun l : Fin (r + 1) => one_rep_block (lam := lam) (G := G) (g := g) (Q := Q) (q := q) (q' := q')
          (dM q q' θ₀ l) (cM q q' θ₀ l) θ₀ (ω, s)
        have e3 := one_rep_block (lam := lam) (G := G) (g := g) (Q := Q) (q := q) (q' := q')
          (dL Q q q' r θ₀) (cL Q q q' r θ₀) θ₀ (ω, s)
        simp only [uM', uM, hM, uL', uL, hL, cMc, dMc, cLc, dLc]
        rw [Finset.sum_congr rfl fun l _ => e2 l, e3, ← Phi_sum, ← Phi_add, sum_dc_total hθ hq hq' hQ hQ', Phi_zero]
      simp only [hpt, integral_zero]
    rw [hz, hOK.tlt_const hP hπ]
  -- Step F: the two-replica terms
  have hF : (∑ l : Fin (r + 1), ∑ e, ∑ i ∈ Icc (l : ℕ) r, lev (P2 k) π₀ H i fun x y => uM l e x * hM l e y) =
      ∑ i ∈ range (r + 1), lev (P2 k) π₀ H i fun x y =>
        lam ^ 2 / 2 * (g (Yv Q q q' θ₀ x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' θ₀ y.1 y.2))) := by
    have e1 : ∀ l : Fin (r + 1), ∀ e, (∑ i ∈ Icc (l : ℕ) r, lev (P2 k) π₀ H i fun x y => uM l e x * hM l e y) =
        ∑ i ∈ range (r + 1), if (l : ℕ) ≤ i then lev (P2 k) π₀ H i (fun x y => uM l e x * hM l e y) else 0 :=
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
    have hPB : ∀ l : Fin (r + 1), PB (∑ e : E2 k, lam * (k * B1 * ‖dMc l e‖) * (lam * (k * B1 * ‖cMc l e‖)))
        fun x y => if (l : ℕ) ≤ i then ∑ e, uM l e x * hM l e y else 0 := fun l => by
      have hs := PB.sum univ fun e _ => (obG (dMc l e)).pair (obG (cMc l e))
      refine ⟨?_, fun x y => ?_⟩
      · by_cases hc : (l : ℕ) ≤ i
        · simp only [hc, ite_true]; exact hs.1
        · simp only [hc, ite_false]; exact measurable_const
      · split_ifs
        · exact hs.2 x y
        · simpa using (abs_nonneg _).trans (hs.2 x y)
    have e2 : (fun x y : Branch (E2 k → ℝ) r × (E2 k → ℝ) =>
        lam ^ 2 / 2 * (g (Yv Q q q' θ₀ x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' θ₀ y.1 y.2)))) =
        fun x y => ∑ l : Fin (r + 1), if (l : ℕ) ≤ i then ∑ e, uM l e x * hM l e y else 0 := by
      funext x y
      exact (two_rep θ₀ hθ hq hq' hir x y).symm
    rw [e2, hOK.lev_sum hP hπ hir univ fun l _ => hPB l]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : (l : ℕ) ≤ i
    · simp only [hl, ite_true]
      rw [hOK.lev_sum hP hπ hir univ fun e _ => (obG (dMc l e)).pair (obG (cMc l e))]
    · simp only [hl, ite_false, Finset.sum_const_zero]
      exact (hOK.lev_const hP hπ hir 0).symm
  rw [hC]
  simp only [hD, Finset.sum_sub_distrib]
  rw [← hF, Finset.mul_sum]
  simp only [Finset.mul_sum]
  linarith [hE]

end MainThm


/-! ### The Lipschitz bound at fixed depth -/

section Final

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}
  (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 ≤ lam) {Q : KM k} {q q' : ℕ → KM k}

include h hlam in
/-- The derivative of `θ ↦ E X₀(θ)`. -/
lemma hasDerivAt_casc_HT {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun θ => casc (P2 k) (lfT (r := r) lam u Q q q' θ))
      (tlt (P2 k) (lfT (r := r) lam u Q q q' θ₀)
        (av (gaussV (E := E2 k) 1) (HT lam u Q q q' θ₀) (HDT lam g Q q q' θ₀))) θ₀ := by
  set ρ := min θ₀ (1 - θ₀) / 2 with hρdef
  have hρ : 0 < ρ := by have := hθ.1; have := hθ.2; positivity
  have hρ1 : ρ ≤ θ₀ / 2 := by have := min_le_left θ₀ (1 - θ₀); linarith
  have hρ2 : ρ ≤ (1 - θ₀) / 2 := by have := min_le_right θ₀ (1 - θ₀); linarith
  have hball : ∀ x ∈ Metric.ball θ₀ ρ, ρ ≤ x ∧ x ≤ 1 - ρ ∧ x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hπ : (gaussV (E := E2 k) 1) ≠ 0 := NeZero.ne _
  have hK := (HT_OK h hlam Q q q' (r := r) (Set.Ioo_subset_Icc_self hθ)).hK
  have hnhd : Set.Icc (0 : ℝ) 1 ∈ 𝓝 θ₀ := Icc_mem_nhds hθ.1 hθ.2
  set C := exp (2 * (lam * B0)) * (lam * (k * B1) * ((2 * √ρ)⁻¹ * (BM r q q' + BL r Q q q' * m1 k)))
  have hC : 0 ≤ C := by
    have := h.nn1; have := BM_nonneg (r := r) q q'; have := BL_nonneg (r := r) Q q q'; have := m1_nonneg (k := k)
    positivity
  refine hasDerivAt_casc_leaf hK expMom_gauss (Filter.mem_of_superset hnhd fun s hs =>
    (HT_OK h hlam Q q q' hs).lfE_lip hπ) hC zero_le_one ?_ (fun ω => hasDerivAt_lfT Q q q' h hlam hθ ω)
  filter_upwards [Metric.ball_mem_nhds θ₀ hρ] with s hs ω
  have hmvt := (convex_ball θ₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ => lfT (r := r) lam u Q q q' θ ω)
    (f' := fun θ => av (gaussV (E := E2 k) 1) (HT lam u Q q q' θ) (HDT lam g Q q q' θ) ω)
    (C := exp (2 * (lam * B0)) * (lam * (k * B1) * ((2 * √ρ)⁻¹ * (BM r q q' * (∑ l, ‖ω l‖) + BL r Q q q' * m1 k))))
    (fun t ht => (hasDerivAt_lfT Q q q' h hlam (hball t ht).2.2 ω).hasDerivWithinAt)
    (fun t ht => by
      obtain ⟨a1, a2, -⟩ := hball t ht
      rw [Real.norm_eq_abs]; exact abs_av_HDT_le Q q q' h hlam hρ a1 a2 ω)
    (Metric.mem_ball_self hρ) hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  refine hmvt.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set S := ∑ l, ‖ω l‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSe : 1 + S ≤ exp S := by linarith [Real.add_one_le_exp S]
  have hbm := BM_nonneg (r := r) q q'
  have hbl := BL_nonneg (r := r) Q q q'
  have hm1 := m1_nonneg (k := k)
  have hA : BM r q q' * S + BL r Q q q' * m1 k ≤ (BM r q q' + BL r Q q q' * m1 k) * exp (1 * S) := by
    rw [one_mul]
    have : BM r q q' * S + BL r Q q q' * m1 k ≤ (BM r q q' + BL r Q q q' * m1 k) * (1 + S) := by
      nlinarith [mul_nonneg hbl hm1, mul_nonneg (mul_nonneg hbl hm1) hS]
    exact this.trans (mul_le_mul_of_nonneg_left hSe (by positivity))
  have hc0 : 0 ≤ exp (2 * (lam * B0)) * (lam * (k * B1) * (2 * √ρ)⁻¹) := by have := h.nn1; positivity
  calc exp (2 * (lam * B0)) * (lam * (k * B1) * ((2 * √ρ)⁻¹ * (BM r q q' * S + BL r Q q q' * m1 k)))
      = exp (2 * (lam * B0)) * (lam * (k * B1) * (2 * √ρ)⁻¹) * (BM r q q' * S + BL r Q q q' * m1 k) := by ring
    _ ≤ exp (2 * (lam * B0)) * (lam * (k * B1) * (2 * √ρ)⁻¹) * ((BM r q q' + BL r Q q q' * m1 k) * exp (1 * S)) :=
        mul_le_mul_of_nonneg_left hA hc0
    _ = C * exp (1 * S) := by simp only [C]; ring

lemma abs_quad_B1 {v w : Fin k → ℝ} {B : ℝ} (hv : ∀ a, |v a| ≤ B) (hw : ∀ a, |w a| ≤ B) (D : KM k) :
    |v ⬝ᵥ (D *ᵥ w)| ≤ B ^ 2 * ∑ a, ∑ b, |D a b| := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := hv a; have h2 := hw b; have h3 := abs_nonneg (D a b)
  calc |v a| * (|D a b| * |w b|) ≤ B * (|D a b| * B) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) ((abs_nonneg _).trans h1)
    _ = B ^ 2 * |D a b| := by ring

end Final

section FinalThm

variable {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ} {G : (Fin k → ℝ) → KM k} {B0 B1 B2 : ℝ}

/-- **`𝖳_in^Q` is Lipschitz at fixed depth, for a smooth bounded loss**:
`|𝖳_in^Q(q) − 𝖳_in^Q(q')| ≤ (λ/2) B₁² δ Σ_{l ≤ r} Σ_{ab} |(q_l − q'_l)_{ab}|`, where `|∂_a u| ≤ B₁`. -/
theorem tinStep_lip_smooth (h : SmB u g G B0 B1 B2) {lam : ℝ} (hlam : 0 < lam) {Q : KM k} {q q' : ℕ → KM k}
    (hq : MonoT r q) (hq' : MonoT r q') (hQ : (Q - q r).PosSemidef) (hQ' : (Q - q' r).PosSemidef) :
    |TinStep lam u Q r q - TinStep lam u Q r q'| ≤
      lam / 2 * B1 ^ 2 * (dl r * ∑ i ∈ range (r + 1), ∑ a, ∑ b, |(q i - q' i) a b|) := by
  obtain ⟨c, hc, hF⟩ := exists_hasDerivAt_eq_slope (fun θ => casc (P2 k) (lfT (r := r) lam u Q q q' θ))
    (fun θ => tlt (P2 k) (lfT (r := r) lam u Q q q' θ)
      (av (gaussV (E := E2 k) 1) (HT lam u Q q q' θ) (HDT lam g Q q q' θ))) zero_lt_one
    (casc_HT_contOn h hlam.le Q q q') fun θ hθ => hasDerivAt_casc_HT h hlam.le hθ
  have hT := tlt_HDT h hlam.le hq hq' hQ hQ' hc
  simp only [lfT] at hF
  rw [hT, casc_HT_zero h hlam.le Q q q', casc_HT_one h hlam.le Q q q', sub_zero, div_one] at hF
  have hOK := HT_OK h hlam.le Q q q' (r := r) (Set.Ioo_subset_Icc_self hc)
  have hπ : (gaussV (E := E2 k) 1) ≠ 0 := NeZero.ne _
  have hb : ∀ i ∈ range (r + 1), |lev (P2 k) (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' c) i
      (fun x y => lam ^ 2 / 2 * (g (Yv Q q q' c x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' c y.1 y.2))))| ≤
      lam ^ 2 / 2 * (B1 ^ 2 * ∑ a, ∑ b, |(q i - q' i) a b|) := fun i hi => by
    have hir : i ≤ r := by have := Finset.mem_range.1 hi; omega
    set Bd := lam ^ 2 / 2 * (B1 ^ 2 * ∑ a, ∑ b, |(q i - q' i) a b|)
    have hcont : Continuous fun z : (Branch (E2 k → ℝ) r × (E2 k → ℝ)) × (Branch (E2 k → ℝ) r × (E2 k → ℝ)) =>
        lam ^ 2 / 2 * (g (Yv Q q q' c z.1.1 z.1.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' c z.2.1 z.2.2))) := by
      have h1 : Continuous fun z : (Branch (E2 k → ℝ) r × (E2 k → ℝ)) × (Branch (E2 k → ℝ) r × (E2 k → ℝ)) =>
          g (Yv Q q q' c z.1.1 z.1.2) := h.cg.comp ((cont_Yx h Q q q' c (r := r)).comp continuous_fst)
      have h2 : Continuous fun z : (Branch (E2 k → ℝ) r × (E2 k → ℝ)) × (Branch (E2 k → ℝ) r × (E2 k → ℝ)) =>
          g (Yv Q q q' c z.2.1 z.2.2) := h.cg.comp ((cont_Yx h Q q q' c (r := r)).comp continuous_snd)
      exact continuous_const.mul (h1.dotProduct (continuous_const.matrix_mulVec h2))
    have hbd : ∀ x y : Branch (E2 k → ℝ) r × (E2 k → ℝ),
        |lam ^ 2 / 2 * (g (Yv Q q q' c x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' c y.1 y.2)))| ≤ Bd := fun x y => by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := abs_quad_B1 (fun a => h.bg (Yv Q q q' c x.1 x.2) a) (fun a => h.bg (Yv Q q q' c y.1 y.2) a) (q' i - q i)
      have e : ∑ a, ∑ b, |(q' i - q i) a b| = ∑ a, ∑ b, |(q i - q' i) a b| :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          simp only [Matrix.sub_apply]; rw [abs_sub_comm]
      rwa [e] at this
    have hPB : PB Bd fun x y : Branch (E2 k → ℝ) r × (E2 k → ℝ) =>
        lam ^ 2 / 2 * (g (Yv Q q q' c x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' c y.1 y.2))) :=
      ⟨hcont.measurable, hbd⟩
    have h1 := hOK.lev_mono expMom_gauss hπ hir hPB (PB.const Bd) fun x y => (le_abs_self _).trans (hbd x y)
    have h2 := hOK.lev_mono expMom_gauss hπ hir (PB.const (-Bd)) hPB fun x y => neg_le_of_abs_le (hbd x y)
    rw [hOK.lev_const expMom_gauss hπ hir] at h1 h2
    exact abs_le.2 ⟨h2, h1⟩
  have hdl : 0 ≤ dl r := by unfold dl; positivity
  have e : TinStep lam u Q r q - TinStep lam u Q r q' =
      lam⁻¹ * (casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q')) -
        casc (gK k) (lfE (gaussV (E := Fin k) 1) (Hk lam u Q r q))) := by
    simp only [TinStep_eq]; ring
  rw [e, ← hF, abs_mul, abs_neg, abs_mul, abs_of_nonneg hdl, abs_of_pos (inv_pos.2 hlam)]
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)
  rw [← Finset.mul_sum] at hs
  calc lam⁻¹ * (dl r * |∑ i ∈ range (r + 1), lev (P2 k) (gaussV (E := E2 k) 1) (HT (r := r) lam u Q q q' c) i
        (fun x y => lam ^ 2 / 2 * (g (Yv Q q q' c x.1 x.2) ⬝ᵥ ((q' i - q i) *ᵥ g (Yv Q q q' c y.1 y.2))))|) ≤
      lam⁻¹ * (dl r * (lam ^ 2 / 2 * ∑ i ∈ range (r + 1), B1 ^ 2 * ∑ a, ∑ b, |(q i - q' i) a b|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hdl) (inv_pos.2 hlam).le
    _ = lam / 2 * B1 ^ 2 * (dl r * ∑ i ∈ range (r + 1), ∑ a, ∑ b, |(q i - q' i) a b|) := by
        rw [← Finset.mul_sum]; field_simp

end FinalThm

end TinLip

end GaussianComparison.Cascade
