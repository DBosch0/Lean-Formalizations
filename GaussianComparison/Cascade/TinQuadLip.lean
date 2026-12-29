/-
Paper V, `lem:functionals` (a) for `𝖳_in^Q` with a quadratic loss `u(y) = ½yᵀHy`, `H ≻ 0`.

Route (not the paper's): the depth-`r` value has the closed form of `tinStepK_rec`,
`2λ𝖳 = tr(S₁⁻¹q₀) + log det S_{r+1} − log det Λ + Σ_{j=1}^r ζ_j⁻¹ (log det S_j − log det S_{j+1})`,
with `S_j = Λ + Q − q_r + Σ_{i=j}^r ζ_i(q_i − q_{i−1})` and `Λ = (λH)⁻¹`. Along a line `(q + tΔ, Q + tE)` its
derivative is, after two summations by parts (`deriv_nice`),
`2λ d𝖳 = tr(L_{r+1}E) − tr(L₁EL₁q₀) − Σ_j tr(N_jE) + δ[Σ_i tr(L₁Δ_iL₁q₀) + Σ_{j≤i} tr(N_jΔ_i)]`,
`L_j = S_j⁻¹`, `N_j = L_j(q_j − q_{j−1})L_{j+1}`. Every coefficient of `Δ` carries a factor `δ`, so the value is
Lipschitz in `(q, Q)` uniformly in the depth (`tinStepK_lip`).
-/
import GaussianComparison.Cascade.TinExt
import GaussianComparison.Cascade.TinQuadK

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

namespace TinQL

open TinLip TinExt

variable {k r : ℕ}

/-! ### Jacobi's formula and the derivative of the inverse along a line -/

section Jacobi

lemma hasDerivAt_det_one_add (M : KM k) : HasDerivAt (fun h : ℝ => (1 + h • M).det) (trace M) 0 := by
  set p := (det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have e : (fun h : ℝ => (1 + h • M).det) = fun h => 1 + trace M * h + p.eval h * h ^ 2 := by
    funext h; exact det_one_add_smul h M
  rw [e]
  have h1 : HasDerivAt (fun h : ℝ => 1 + trace M * h) (trace M) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (trace M)).const_add 1
  have h2 := (Polynomial.hasDerivAt p 0).mul (hasDerivAt_pow 2 (0 : ℝ))
  convert h1.add h2 using 1
  simp

/-- **Jacobi's formula** along a line. -/
lemma hasDerivAt_logdet {A E : KM k} {t₀ : ℝ} (h : (A + t₀ • E).PosDef) :
    HasDerivAt (fun t : ℝ => log (A + t • E).det) (trace ((A + t₀ • E)⁻¹ * E)) t₀ := by
  set B := A + t₀ • E
  set M := B⁻¹ * E
  have hB : IsUnit B.det := (isUnit_iff_ne_zero).2 h.det_pos.ne'
  have e : ∀ t : ℝ, (A + t • E).det = B.det * (1 + (t - t₀) • M).det := fun t => by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hB, Matrix.one_mul]
    congr 1; simp only [B, sub_smul]; abel
  have hd : HasDerivAt (fun t : ℝ => (A + t • E).det) (B.det * trace M) t₀ := by
    have h0 : HasDerivAt (fun h : ℝ => (1 + h • M).det) (trace M) (t₀ - t₀) := by
      rw [sub_self]; exact hasDerivAt_det_one_add M
    have h1 := h0.comp_sub_const t₀ t₀
    have := h1.const_mul B.det
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => e t)
  have hpos : (A + t₀ • E).det ≠ 0 := h.det_pos.ne'
  have := hd.log hpos
  convert this using 1
  field_simp
  rfl

lemma continuousAt_inv_line {A E : KM k} {t₀ : ℝ} (h : (A + t₀ • E).PosDef) :
    ContinuousAt (fun t : ℝ => (A + t • E)⁻¹) t₀ := by
  have hc : Continuous fun t : ℝ => A + t • E := by fun_prop
  have hdet : ContinuousAt (fun t : ℝ => ((A + t • E).det)⁻¹) t₀ :=
    (hc.matrix_det.continuousAt).inv₀ h.det_pos.ne'
  have e : (fun t : ℝ => (A + t • E)⁻¹) = fun t => ((A + t • E).det)⁻¹ • (A + t • E).adjugate := by
    funext t; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact hdet.smul hc.matrix_adjugate.continuousAt

/-- `d/dt tr((A + tE)⁻¹ X(t)) = −tr(L E L X) + tr(L X')` for affine `X`. -/
lemma hasDerivAt_trinv {A E X Y : KM k} {t₀ : ℝ} (h : (A + t₀ • E).PosDef) :
    HasDerivAt (fun t : ℝ => trace ((A + t • E)⁻¹ * (X + t • Y)))
      (-trace ((A + t₀ • E)⁻¹ * E * (A + t₀ • E)⁻¹ * (X + t₀ • Y)) + trace ((A + t₀ • E)⁻¹ * Y)) t₀ := by
  set f := fun t : ℝ => (A + t • E)⁻¹
  set B := A + t₀ • E
  have hcf : ContinuousAt f t₀ := continuousAt_inv_line h
  have hc : Continuous fun t : ℝ => A + t • E := by fun_prop
  have hev : ∀ᶠ t in 𝓝 t₀, (A + t • E).det ≠ 0 :=
    (hc.matrix_det.continuousAt).eventually_ne h.det_pos.ne'
  have hB : IsUnit B.det := (isUnit_iff_ne_zero).2 h.det_pos.ne'
  set φ := fun t : ℝ => -trace (f t * E * f t₀ * (X + t • Y)) + trace (f t₀ * Y)
  have hφ : ContinuousAt φ t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => f t * E * f t₀ * (X + t • Y)) t₀ :=
      (((hcf.mul continuousAt_const).mul continuousAt_const).mul (by fun_prop))
    exact ((continuous_id.matrix_trace.continuousAt.comp h1).neg).add continuousAt_const
  have hid : ∀ᶠ t in 𝓝 t₀, trace (f t * (X + t • Y)) - trace (f t₀ * (X + t₀ • Y)) = (t - t₀) * φ t := by
    filter_upwards [hev] with t ht
    have hu : IsUnit (A + t • E).det := (isUnit_iff_ne_zero).2 ht
    have e1 : f t - f t₀ = -(t - t₀) • (f t * E * f t₀) := by
      have a1 : f t * (A + t • E) = 1 := nonsing_inv_mul _ hu
      have a2 : B * f t₀ = 1 := mul_nonsing_inv _ hB
      have : f t - f t₀ = f t * (B - (A + t • E)) * f t₀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (f t) B, a2, Matrix.mul_one, a1, Matrix.one_mul]
      rw [this]
      have e2 : B - (A + t • E) = -(t - t₀) • E := by simp only [B]; rw [neg_sub, sub_smul]; abel
      rw [e2, Matrix.mul_smul, Matrix.smul_mul]
    have e3 : f t * (X + t • Y) - f t₀ * (X + t₀ • Y) =
        (f t - f t₀) * (X + t • Y) + (t - t₀) • (f t₀ * Y) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, sub_smul]
      module
    rw [← trace_sub, e3, e1, trace_add, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [φ]; ring
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto φ (𝓝[≠] t₀) (𝓝 (φ t₀)) := hφ.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hid, self_mem_nhdsWithin] with t h1 h2
  rw [slope_def_field, h1]
  have : t - t₀ ≠ 0 := sub_ne_zero.2 h2
  field_simp

end Jacobi

/-! ### The closed form and its derivative -/

section Ident

variable (lam : ℝ) (H : KM k) (r : ℕ)

/-- `λ·𝖳` at depth `r` (`tinStepK_rec` with the logarithms split). -/
def Tf (Q : KM k) (q : ℕ → KM k) : ℝ :=
  1 / 2 * trace ((Cascade.SS lam H Q q r 1)⁻¹ * q 0) +
    1 / 2 * (log (Cascade.SS lam H Q q r (r + 1)).det - log ((lam • H)⁻¹).det) +
    ∑ j ∈ Ioc 0 r, (log (Cascade.SS lam H Q q r j).det - log (Cascade.SS lam H Q q r (j + 1)).det) / (2 * zt r j)

/-- The velocity of `S_j` along `(Q + tE, q + tΔ)`. -/
def dSS (E : KM k) (Δ : ℕ → KM k) (j : ℕ) : KM k := E - Δ r + ∑ i ∈ Icc j r, zt r i • incr Δ i

/-- `L_j = S_j⁻¹`. -/
def LQ (Q : KM k) (q : ℕ → KM k) (j : ℕ) : KM k := (Cascade.SS lam H Q q r j)⁻¹

/-- `N_j = L_j(q_j − q_{j−1})L_{j+1}`. -/
def NQ (Q : KM k) (q : ℕ → KM k) (j : ℕ) : KM k := LQ lam H r Q q j * incr q j * LQ lam H r Q q (j + 1)

/-- The raw derivative of `2λ𝖳`. -/
def DrQ (Q : KM k) (q : ℕ → KM k) (E : KM k) (Δ : ℕ → KM k) : ℝ :=
  -trace (LQ lam H r Q q 1 * dSS r E Δ 1 * LQ lam H r Q q 1 * q 0) + trace (LQ lam H r Q q 1 * Δ 0) +
    trace (LQ lam H r Q q (r + 1) * dSS r E Δ (r + 1)) +
    ∑ j ∈ Ioc 0 r, (trace (LQ lam H r Q q j * dSS r E Δ j) -
      trace (LQ lam H r Q q (j + 1) * dSS r E Δ (j + 1))) / zt r j

/-- The derivative after summation by parts: every `Δ` carries a factor `δ`. -/
def DnQ (Q : KM k) (q : ℕ → KM k) (E : KM k) (Δ : ℕ → KM k) : ℝ :=
  trace (LQ lam H r Q q (r + 1) * E) - trace (LQ lam H r Q q 1 * E * LQ lam H r Q q 1 * q 0) -
    ∑ j ∈ Ioc 0 r, trace (NQ lam H r Q q j * E) +
    dl r * (∑ i ∈ range (r + 1), trace (LQ lam H r Q q 1 * Δ i * LQ lam H r Q q 1 * q 0) +
      ∑ j ∈ Ioc 0 r, ∑ i ∈ Icc j r, trace (NQ lam H r Q q j * Δ i))

variable {lam H r}

lemma incr_add_smul (q Δ : ℕ → KM k) (t : ℝ) (i : ℕ) : incr (q + t • Δ) i = incr q i + t • incr Δ i := by
  unfold incr; rw [prevM_add, prevM_smul]; simp only [Pi.add_apply, Pi.smul_apply]; module

lemma SS_line (Q E : KM k) (q Δ : ℕ → KM k) (t : ℝ) (j : ℕ) :
    Cascade.SS lam H (Q + t • E) (q + t • Δ) r j = Cascade.SS lam H Q q r j + t • dSS r E Δ j := by
  unfold SS dSS
  simp only [incr_add_smul, smul_add, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, Finset.smul_sum,
    smul_smul, mul_comm t]
  module

lemma dSS_step (E : KM k) (Δ : ℕ → KM k) {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) :
    dSS r E Δ j = dSS r E Δ (j + 1) + zt r j • incr Δ j := by
  unfold dSS
  have hI : Icc j r = insert j (Icc (j + 1) r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  abel

lemma incr_succ (q : ℕ → KM k) (j : ℕ) : incr q (j + 1) = q (j + 1) - q j := by
  simp [incr, prevM]

lemma dSS_closed (E : KM k) (Δ : ℕ → KM k) : ∀ m : ℕ, m ≤ r →
    dSS r E Δ (r + 1 - m) = E - zt r (r + 1 - m) • Δ (r - m) - dl r • ∑ i ∈ Icc (r + 1 - m) r, Δ i
  | 0, _ => by
    simp only [Nat.sub_zero, dSS, zt_last, one_smul]
    rw [Finset.Icc_eq_empty (by omega)]; simp
  | m + 1, hm => by
    have ih := dSS_closed E Δ m (by omega)
    have hj : r + 1 - (m + 1) = (r - m - 1) + 1 := by omega
    have hj' : r + 1 - (m + 1) + 1 = r + 1 - m := by omega
    rw [dSS_step E Δ (by omega) (by omega), hj', ih, hj, incr_succ]
    have hrm : r - m = r - m - 1 + 1 := by omega
    have hI : Icc (r - m - 1 + 1) r = insert (r - m - 1 + 1) (Icc (r + 1 - m) r) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hz : zt r (r + 1 - m) = zt r (r - m - 1 + 1) + dl r := by
      rw [show r + 1 - m = r - m - 1 + 1 + 1 by omega, ← zt_succ_sub r (r - m - 1 + 1)]; ring
    have hrm1 : r - (m + 1) = r - m - 1 := by omega
    rw [hI, Finset.sum_insert (by simp; omega), hz, hrm1, ← hrm]
    module

lemma dSS_last (E : KM k) (Δ : ℕ → KM k) : dSS r E Δ (r + 1) = E - Δ r := by
  have := dSS_closed (r := r) E Δ 0 (Nat.zero_le _)
  simpa [zt_last, Finset.Icc_eq_empty] using this

lemma dSS_one (E : KM k) (Δ : ℕ → KM k) : dSS r E Δ 1 = E - dl r • ∑ i ∈ range (r + 1), Δ i := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [dSS_last]; simp [dl]
  have := dSS_closed (r := r) E Δ r le_rfl
  rw [show r + 1 - r = 1 by omega, Nat.sub_self] at this
  rw [this]
  have hz : zt r 1 = dl r := by simp [zt]
  have hR : range (r + 1) = insert 0 (Icc 1 r) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hz, hR, Finset.sum_insert (by simp)]
  module

lemma dSS_succ (E : KM k) (Δ : ℕ → KM k) {j : ℕ} (hj : j ≤ r) :
    dSS r E Δ (j + 1) = E - zt r (j + 1) • Δ j - dl r • ∑ i ∈ Icc (j + 1) r, Δ i := by
  have := dSS_closed (r := r) E Δ (r - j) (by omega)
  rwa [show r + 1 - (r - j) = j + 1 by omega, show r - (r - j) = j by omega] at this

/-- Abel summation for the boundary terms. -/
lemma telescope (a Δ : ℕ → KM k) : ∀ r : ℕ,
    ∑ j ∈ Ioc 0 r, trace (a j * incr Δ j) + trace (a 1 * Δ 0) - trace (a (r + 1) * Δ r) =
      ∑ j ∈ Ioc 0 r, trace ((a j - a (j + 1)) * Δ j)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), Finset.sum_Ioc_succ_top (Nat.zero_le _), ← telescope a Δ r,
      incr_succ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    ring

lemma LL_diff {Q : KM k} {q : ℕ → KM k} {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r)
    (h1 : (Cascade.SS lam H Q q r j).det ≠ 0) (h2 : (Cascade.SS lam H Q q r (j + 1)).det ≠ 0) :
    LQ lam H r Q q j - LQ lam H r Q q (j + 1) = -zt r j • NQ lam H r Q q j := by
  have hS := Cascade.SS_step lam H Q q hj hjr
  set A := Cascade.SS lam H Q q r j
  set B := Cascade.SS lam H Q q r (j + 1)
  have a1 : A⁻¹ * A = 1 := nonsing_inv_mul _ h1.isUnit
  have a2 : B * B⁻¹ = 1 := mul_nonsing_inv _ h2.isUnit
  unfold NQ LQ
  have e : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, Matrix.mul_one, a1, Matrix.one_mul]
  rw [e, show B - A = -(zt r j • incr q j) by rw [hS]; abel]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul, A, B]

theorem DrQ_eq_DnQ {Q : KM k} {q : ℕ → KM k} (hdet : ∀ j, 1 ≤ j → j ≤ r + 1 → (Cascade.SS lam H Q q r j).det ≠ 0)
    (E : KM k) (Δ : ℕ → KM k) : DrQ lam H r Q q E Δ = DnQ lam H r Q q E Δ := by
  set L := LQ lam H r Q q with hL
  set N := NQ lam H r Q q with hN
  -- per `j`
  have hj : ∀ j ∈ Ioc 0 r, (trace (L j * dSS r E Δ j) - trace (L (j + 1) * dSS r E Δ (j + 1))) / zt r j =
      -trace (N j * E) + zt r (j + 1) * trace (N j * Δ j) +
        dl r * ∑ i ∈ Icc (j + 1) r, trace (N j * Δ i) + trace (L j * incr Δ j) := fun j hjm => by
    obtain ⟨hj1, hjr⟩ := Finset.mem_Ioc.1 hjm
    have hz : zt r j ≠ 0 := (zt_pos hj1).ne'
    have hd := LL_diff (lam := lam) (H := H) (Q := Q) (q := q) hj1 hjr (hdet j hj1 (by omega)) (hdet (j + 1) (by omega)
      (by omega))
    rw [← hL, ← hN] at hd
    have e1 : trace (L j * dSS r E Δ j) - trace (L (j + 1) * dSS r E Δ (j + 1)) =
        trace ((L j - L (j + 1)) * dSS r E Δ (j + 1)) + zt r j * trace (L j * incr Δ j) := by
      rw [dSS_step E Δ hj1 hjr, Matrix.mul_add, trace_add, Matrix.sub_mul, trace_sub, Matrix.mul_smul, trace_smul,
        smul_eq_mul]; ring
    rw [e1, hd, dSS_succ E Δ hjr]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_sub, trace_sub, Matrix.mul_smul,
      Matrix.mul_sum, trace_sum, Matrix.neg_mul, trace_neg, neg_smul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have h1 := Finset.sum_congr rfl hj
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
  have h2 := telescope L Δ r
  have h2' : ∑ j ∈ Ioc 0 r, trace ((L j - L (j + 1)) * Δ j) = -∑ j ∈ Ioc 0 r, zt r j * trace (N j * Δ j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hjm => ?_
    obtain ⟨hj1, hjr⟩ := Finset.mem_Ioc.1 hjm
    rw [LL_diff hj1 hjr (hdet j hj1 (by omega)) (hdet (j + 1) (by omega) (by omega))]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, neg_smul, Matrix.neg_mul, trace_neg]; ring
  have h3 : ∑ j ∈ Ioc 0 r, ∑ i ∈ Icc j r, trace (N j * Δ i) =
      ∑ j ∈ Ioc 0 r, trace (N j * Δ j) + ∑ j ∈ Ioc 0 r, ∑ i ∈ Icc (j + 1) r, trace (N j * Δ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hjm => ?_
    obtain ⟨hj1, hjr⟩ := Finset.mem_Ioc.1 hjm
    have hI : Icc j r = insert j (Icc (j + 1) r) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
  have h4 : ∑ j ∈ Ioc 0 r, zt r (j + 1) * trace (N j * Δ j) - ∑ j ∈ Ioc 0 r, zt r j * trace (N j * Δ j) =
      dl r * ∑ j ∈ Ioc 0 r, trace (N j * Δ j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← zt_succ_sub r j]; ring
  have h5 : trace (L (r + 1) * dSS r E Δ (r + 1)) = trace (L (r + 1) * E) - trace (L (r + 1) * Δ r) := by
    rw [dSS_last, Matrix.mul_sub, trace_sub]
  have h6 : trace (L 1 * dSS r E Δ 1 * L 1 * q 0) =
      trace (L 1 * E * L 1 * q 0) - dl r * ∑ i ∈ range (r + 1), trace (L 1 * Δ i * L 1 * q 0) := by
    rw [dSS_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  have h7 : dl r * ∑ j ∈ Ioc 0 r, ∑ i ∈ Icc (j + 1) r, trace (N j * Δ i) =
      ∑ j ∈ Ioc 0 r, dl r * ∑ i ∈ Icc (j + 1) r, trace (N j * Δ i) := Finset.mul_sum _ _ _
  unfold DrQ DnQ
  rw [h1, h5, h6, h3]
  linarith

end Ident

/-! ### The derivative along a line, the bound, and the mean value theorem -/

section Deriv

variable {lam : ℝ} {H : KM k} {r : ℕ} {q : ℕ → KM k}

theorem hasDerivAt_Tf (Q E : KM k) (q Δ : ℕ → KM k) (t₀ : ℝ)
    (hpd : ∀ j, 1 ≤ j → j ≤ r + 1 → (SS lam H (Q + t₀ • E) (q + t₀ • Δ) r j).PosDef) :
    HasDerivAt (fun t => Tf lam H r (Q + t • E) (q + t • Δ))
      (1 / 2 * DrQ lam H r (Q + t₀ • E) (q + t₀ • Δ) E Δ) t₀ := by
  have hpd' : ∀ j, 1 ≤ j → j ≤ r + 1 → (SS lam H Q q r j + t₀ • dSS r E Δ j).PosDef := fun j h1 h2 => by
    rw [← SS_line]; exact hpd j h1 h2
  set c := log ((lam • H)⁻¹).det
  have eq : (fun t => Tf lam H r (Q + t • E) (q + t • Δ)) = fun t : ℝ =>
      1 / 2 * trace ((SS lam H Q q r 1 + t • dSS r E Δ 1)⁻¹ * (q 0 + t • Δ 0)) +
        1 / 2 * (log (SS lam H Q q r (r + 1) + t • dSS r E Δ (r + 1)).det - c) +
        ∑ j ∈ Ioc 0 r, (log (SS lam H Q q r j + t • dSS r E Δ j).det -
          log (SS lam H Q q r (j + 1) + t • dSS r E Δ (j + 1)).det) / (2 * zt r j) := by
    funext t; simp only [Tf, SS_line, Pi.add_apply, Pi.smul_apply, c]
  rw [eq]
  have d1 := (hasDerivAt_trinv (X := q 0) (Y := Δ 0) (hpd' 1 le_rfl (by omega))).const_mul (1 / 2)
  have d2 := ((hasDerivAt_logdet (hpd' (r + 1) (by omega) le_rfl)).sub_const c).const_mul (1 / 2)
  have d3 := HasDerivAt.fun_sum (u := Ioc 0 r) (x := t₀) fun j hj => by
    obtain ⟨hj1, hjr⟩ := Finset.mem_Ioc.1 hj
    exact ((hasDerivAt_logdet (hpd' j hj1 (by omega))).sub
      (hasDerivAt_logdet (hpd' (j + 1) (by omega) (by omega)))).div_const (2 * zt r j)
  convert (d1.add d2).add d3 using 1
  unfold DrQ LQ
  simp only [SS_line, Pi.add_apply, Pi.smul_apply]
  rw [mul_add, mul_add, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (2 : ℝ), ← div_div]; ring

/-! #### Entry and trace bounds -/

lemma SS_sub_psd (hq : MonoT r q) {Q : KM k} (hQ : (Q - q r).PosSemidef) (j : ℕ) :
    (SS lam H Q q r j - (lam • H)⁻¹).PosSemidef := by
  have e : SS lam H Q q r j - (lam • H)⁻¹ = (Q - q r) + ∑ i ∈ Icc j r, zt r i • incr q i := by
    unfold SS; abel
  rw [e]
  refine hQ.add ?_
  refine Finset.sum_induction _ (fun A : KM k => A.PosSemidef) (fun A B hA hB => hA.add hB) PosSemidef.zero fun i hi => ?_
  exact (incr_psd hq (Finset.mem_Icc.1 hi).2).smul (zt_nonneg r i)

lemma diag_le_trK {A : KM k} (h : A.PosSemidef) (a : Fin k) : A a a ≤ trK A :=
  Finset.single_le_sum (f := fun i => A i i) (fun i _ => psd_diag_nonneg h i) (Finset.mem_univ a)

lemma inv_entry_le (hlam : 0 < lam) (hH : H.PosDef) {S : KM k} (hS : S.PosDef)
    (hle : (S - (lam • H)⁻¹).PosSemidef) (a b : Fin k) : |S⁻¹ a b| ≤ trK (lam • H) := by
  have hΛ := lamH_pd hlam hH
  have hinv : ((lam • H)⁻¹)⁻¹ = lam • H :=
    Matrix.nonsing_inv_nonsing_inv _ ((hH.smul hlam).det_pos).ne'.isUnit
  have hd : ∀ c, S⁻¹ c c ≤ (lam • H) c c := fun c => by
    have := quad_inv_le hS hΛ hle (Pi.single c 1)
    rw [hinv] at this
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  have hP : (lam • H).PosSemidef := (hH.smul hlam).posSemidef
  have := psd_abs_le hS.inv.posSemidef a b
  have h1 := diag_le_trK hP a
  have h2 := diag_le_trK hP b
  linarith [hd a, hd b]

lemma abs_mul_apply_le (P M : KM k) (a d : Fin k) : |(P * M) a d| ≤ ∑ c, |P a c| * |M c d| := by
  rw [Matrix.mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))

lemma abs_trace_le (M : KM k) : |trace M| ≤ ∑ a, |M a a| := Finset.abs_sum_le_sum_abs _ _

lemma tr2_le {L M : KM k} {c : ℝ} (hL : ∀ a b, |L a b| ≤ c) : |trace (L * M)| ≤ c * sA M := by
  refine (abs_trace_le _).trans ?_
  have : ∀ a, |(L * M) a a| ≤ ∑ b, c * |M b a| := fun a =>
    (abs_mul_apply_le L M a a).trans (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hL a b) (abs_nonneg _))
  refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
  unfold sA
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [Finset.mul_sum]

lemma tr4_le {L A L' M : KM k} {c : ℝ} (hc : 0 ≤ c) (hL : ∀ a b, |L a b| ≤ c) (hL' : ∀ a b, |L' a b| ≤ c) :
    |trace (L * A * L' * M)| ≤ c ^ 2 * sA A * sA M := by
  have h1 : ∀ a b, |(L * A) a b| ≤ c * ∑ x, |A x b| := fun a b => by
    refine (abs_mul_apply_le L A a b).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hL a x) (abs_nonneg _)
  have h2 : ∀ a d, |(L * A * L') a d| ≤ c ^ 2 * sA A := fun a d => by
    refine (abs_mul_apply_le _ L' a d).trans ?_
    have : ∀ b, |(L * A) a b| * |L' b d| ≤ c ^ 2 * ∑ x, |A x b| := fun b => by
      have := h1 a b
      have h3 : 0 ≤ ∑ x, |A x b| := by positivity
      calc |(L * A) a b| * |L' b d| ≤ (c * ∑ x, |A x b|) * c :=
            mul_le_mul this (hL' b d) (abs_nonneg _) (by positivity)
        _ = c ^ 2 * ∑ x, |A x b| := by ring
    refine (Finset.sum_le_sum fun b _ => this b).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]; unfold sA; rw [Finset.sum_comm]
  refine (abs_trace_le _).trans ?_
  have : ∀ a, |(L * A * L' * M) a a| ≤ ∑ d, c ^ 2 * sA A * |M d a| := fun a =>
    (abs_mul_apply_le _ M a a).trans (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h2 a d) (abs_nonneg _))
  refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rfl

lemma sA_psd_le {A : KM k} (h : A.PosSemidef) : sA A ≤ k * trK A := by
  unfold sA
  have : ∀ a b, |A a b| ≤ (A a a + A b b) / 2 := psd_abs_le h
  calc ∑ a, ∑ b, |A a b| ≤ ∑ a, ∑ b, (A a a + A b b) / 2 := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => this a b
    _ = k * trK A := by
      unfold trK
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
      ring

lemma trK_sum {ι : Type*} (s : Finset ι) (f : ι → KM k) : trK (∑ i ∈ s, f i) = ∑ i ∈ s, trK (f i) := by
  unfold trK; simp only [Matrix.sum_apply]; rw [Finset.sum_comm]

lemma trK_le_of_psd {A B : KM k} (h : (B - A).PosSemidef) : trK A ≤ trK B := by
  have := trK_nonneg h
  unfold trK at *; simp only [Matrix.sub_apply, Finset.sum_sub_distrib] at this; linarith

lemma range_eq_insert_Ioc (r : ℕ) : range (r + 1) = insert 0 (Ioc 0 r) := by
  ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega

lemma incr_zero (q : ℕ → KM k) : incr q 0 = q 0 := by simp [incr, prevM]

lemma sA_incr_sum (hq : MonoT r q) {Q : KM k} (hQ : (Q - q r).PosSemidef) :
    sA (q 0) + ∑ j ∈ Ioc 0 r, sA (incr q j) ≤ k * trK Q := by
  have h0 := sA_psd_le hq.zero
  have hj : ∀ j ∈ Ioc 0 r, sA (incr q j) ≤ k * trK (incr q j) := fun j hj =>
    sA_psd_le (incr_psd hq (Finset.mem_Ioc.1 hj).2)
  have hs := Finset.sum_le_sum hj
  have htr : trK (q r) = trK (q 0) + ∑ j ∈ Ioc 0 r, trK (incr q j) := by
    rw [← sum_range_incr q r, trK_sum, range_eq_insert_Ioc, Finset.sum_insert (by simp), incr_zero]
  have hle := trK_le_of_psd hQ
  rw [← Finset.mul_sum] at hs
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

/-- The constant `trK(λH)`. -/
def cL (lam : ℝ) (H : KM k) : ℝ := trK (lam • H)

lemma cL_nonneg (hlam : 0 < lam) (hH : H.PosDef) : 0 ≤ cL lam H := trK_nonneg (hH.smul hlam).posSemidef

theorem DnQ_bound (hlam : 0 < lam) (hH : H.PosDef) (hq : MonoT r q) {Q : KM k} (hQ : (Q - q r).PosSemidef)
    {B : ℝ} (hB : trK Q ≤ B) (E : KM k) (Δ : ℕ → KM k) :
    |DnQ lam H r Q q E Δ| ≤
      (cL lam H + cL lam H ^ 2 * (k * B)) * (sA E + dl r * ∑ i ∈ range (r + 1), sA (Δ i)) := by
  set c := cL lam H
  have hc : 0 ≤ c := cL_nonneg hlam hH
  have hL : ∀ j a b, |LQ lam H r Q q j a b| ≤ c := fun j a b =>
    inv_entry_le hlam hH (SS_pd hlam hH hq hQ j) (SS_sub_psd hq hQ j) a b
  set P := sA (q 0) + ∑ j ∈ Ioc 0 r, sA (incr q j)
  have hP : P ≤ k * B := (sA_incr_sum hq hQ).trans
    (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  have hdl : 0 ≤ dl r := (dl_pos r).le
  set Sd := ∑ i ∈ range (r + 1), sA (Δ i)
  have hSd : 0 ≤ Sd := Finset.sum_nonneg fun i _ => sA_nonneg _
  have hE := sA_nonneg E
  have hq0 := sA_nonneg (q 0)
  have hinc : 0 ≤ ∑ j ∈ Ioc 0 r, sA (incr q j) := Finset.sum_nonneg fun j _ => sA_nonneg _
  -- the five terms
  have t1 : |trace (LQ lam H r Q q (r + 1) * E)| ≤ c * sA E := tr2_le (hL (r + 1))
  have t2 : |trace (LQ lam H r Q q 1 * E * LQ lam H r Q q 1 * q 0)| ≤ c ^ 2 * sA E * sA (q 0) :=
    tr4_le hc (hL 1) (hL 1)
  have t3 : |∑ j ∈ Ioc 0 r, trace (NQ lam H r Q q j * E)| ≤ c ^ 2 * sA E * ∑ j ∈ Ioc 0 r, sA (incr q j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := tr4_le (A := incr q j) (M := E) hc (hL j) (hL (j + 1))
    unfold NQ; linarith
  have t4 : |∑ i ∈ range (r + 1), trace (LQ lam H r Q q 1 * Δ i * LQ lam H r Q q 1 * q 0)| ≤ c ^ 2 * Sd * sA (q 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => tr4_le hc (hL 1) (hL 1)
  have t5 : |∑ j ∈ Ioc 0 r, ∑ i ∈ Icc j r, trace (NQ lam H r Q q j * Δ i)| ≤
      c ^ 2 * Sd * ∑ j ∈ Ioc 0 r, sA (incr q j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : Icc j r ⊆ range (r + 1) := fun i hi => by
      simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
    calc ∑ i ∈ Icc j r, |trace (NQ lam H r Q q j * Δ i)| ≤ ∑ i ∈ Icc j r, c ^ 2 * sA (incr q j) * sA (Δ i) :=
          Finset.sum_le_sum fun i _ => by
            have := tr4_le (A := incr q j) (M := Δ i) hc (hL j) (hL (j + 1)); unfold NQ; exact this
      _ = c ^ 2 * sA (incr q j) * ∑ i ∈ Icc j r, sA (Δ i) := by rw [Finset.mul_sum]
      _ ≤ c ^ 2 * sA (incr q j) * Sd := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sA_nonneg _)
          (mul_nonneg (pow_nonneg hc 2) (sA_nonneg _))
      _ = c ^ 2 * Sd * sA (incr q j) := by ring
  unfold DnQ
  have habs : ∀ x y z w v : ℝ, |x - y - z + dl r * (w + v)| ≤ |x| + |y| + |z| + dl r * (|w| + |v|) := by
    intro x y z w v
    have := abs_add_le (x - y - z) (dl r * (w + v))
    have h2 := abs_sub (x - y) z
    have h3 := abs_sub x y
    have h4 : |dl r * (w + v)| ≤ dl r * (|w| + |v|) := by
      rw [abs_mul, abs_of_nonneg hdl]; exact mul_le_mul_of_nonneg_left (abs_add_le w v) hdl
    linarith
  refine (habs _ _ _ _ _).trans ?_
  have hc2 : 0 ≤ c ^ 2 := pow_nonneg hc 2
  have key : c * sA E + c ^ 2 * sA E * sA (q 0) + c ^ 2 * sA E * ∑ j ∈ Ioc 0 r, sA (incr q j) +
      dl r * (c ^ 2 * Sd * sA (q 0) + c ^ 2 * Sd * ∑ j ∈ Ioc 0 r, sA (incr q j)) ≤
      (c + c ^ 2 * (k * B)) * (sA E + dl r * Sd) := by
    have e : c * sA E + c ^ 2 * sA E * sA (q 0) + c ^ 2 * sA E * ∑ j ∈ Ioc 0 r, sA (incr q j) +
        dl r * (c ^ 2 * Sd * sA (q 0) + c ^ 2 * Sd * ∑ j ∈ Ioc 0 r, sA (incr q j)) =
        c * sA E + c ^ 2 * P * (sA E + dl r * Sd) := by simp only [P]; ring
    rw [e]
    have : c ^ 2 * P * (sA E + dl r * Sd) ≤ c ^ 2 * (k * B) * (sA E + dl r * Sd) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hc2) (by positivity)
    have h5 : c * sA E ≤ c * (sA E + dl r * Sd) := mul_le_mul_of_nonneg_left (by nlinarith) hc
    nlinarith
  refine le_trans ?_ key
  have := mul_le_mul_of_nonneg_left (add_le_add t4 t5) hdl
  linarith

/-- The constant of the fixed-depth bound. -/
def KQ (lam : ℝ) (H : KM k) (B : ℝ) : ℝ := cL lam H + cL lam H ^ 2 * (k * B)

lemma line_fun (q q' : ℕ → KM k) (t : ℝ) : q + t • (q' - q) = (1 - t) • q + t • q' := by
  funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; module

/-- **Fixed depth**: `λ𝖳` is Lipschitz in `(Q,q)`, with the `q`-distance weighted by `δ = 1/(r+1)`. -/
theorem Tf_lip (hlam : 0 < lam) (hH : H.PosDef) {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q')
    {Q Q' : KM k} (hQ : (Q - q r).PosSemidef) (hQ' : (Q' - q' r).PosSemidef) {B : ℝ} (hB : trK Q ≤ B)
    (hB' : trK Q' ≤ B) :
    |Tf lam H r Q' q' - Tf lam H r Q q| ≤ 1 / 2 * KQ lam H B * (sA (Q' - Q) + dS r q q') := by
  set E := Q' - Q
  set Δ := q' - q
  set g := fun t : ℝ => Tf lam H r (Q + t • E) (q + t • Δ)
  have hmono : ∀ t ∈ Set.Icc (0 : ℝ) 1, MonoT r (q + t • Δ) := fun t ht => by
    rw [line_fun]; exact (hq.smul (by linarith [ht.2])).add (hq'.smul ht.1)
  have hQt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q + t • E - (q + t • Δ) r).PosSemidef := fun t ht => by
    have e : Q + t • E - (q + t • Δ) r = (1 - t) • (Q - q r) + t • (Q' - q' r) := by
      simp only [E, Δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; module
    rw [e]; exact (hQ.smul (by linarith [ht.2])).add (hQ'.smul ht.1)
  have hBt : ∀ t ∈ Set.Icc (0 : ℝ) 1, trK (Q + t • E) ≤ B := fun t ht => by
    have e : trK (Q + t • E) = (1 - t) * trK Q + t * trK Q' := by
      simp only [E, trK, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [e]; nlinarith [ht.1, ht.2]
  have hpd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j, (SS lam H (Q + t • E) (q + t • Δ) r j).PosDef := fun t ht j =>
    SS_pd hlam hH (hmono t ht) (hQt t ht) j
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (1 / 2 * DnQ lam H r (Q + t • E) (q + t • Δ) E Δ) t := fun t ht => by
    rw [← DrQ_eq_DnQ fun j _ _ => (hpd t ht j).det_pos.ne']
    exact hasDerivAt_Tf Q E q Δ t fun j _ _ => hpd t ht j
  have hcont : ContinuousOn g (Set.Icc 0 1) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one hcont fun t ht => hder t (Set.Ioo_subset_Icc_self ht)
  have g0 : g 0 = Tf lam H r Q q := by simp [g]
  have g1 : g 1 = Tf lam H r Q' q' := by
    simp only [g, one_smul, E, Δ, add_sub_cancel]
  rw [g0, g1, sub_zero, div_one] at hgc
  rw [← hgc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hc' := Set.Ioo_subset_Icc_self hc
  refine (DnQ_bound hlam hH (hmono c hc') (hQt c hc') (hBt c hc') E Δ).trans (le_of_eq ?_)
  congr 2
  unfold dS
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sA
  simp only [Δ, Pi.sub_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, abs_sub_comm]

end Deriv

/-! ### From the closed form to `𝖳_in^Q` -/

section Paths

variable {lam : ℝ} {H : KM k} (hlam : 0 < lam) (hH : H.PosDef)

include hlam hH

lemma tinStep_eq_Tf {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) {Q : KM k} (hQ : (Q - q r).PosSemidef) :
    TinStep lam (quadU H) Q r q = lam⁻¹ * Tf lam H r Q q := by
  rw [tinStepK_rec hlam hH hq hQ]
  have hS := SS_pd hlam hH hq hQ
  have hΛ := (lamH_pd hlam hH).det_pos
  have e : ∑ j ∈ Ioc (r - r) r, log ((SS lam H Q q r j).det / (SS lam H Q q r (j + 1)).det) / (2 * zt r j) =
      ∑ j ∈ Ioc 0 r, (log (SS lam H Q q r j).det - log (SS lam H Q q r (j + 1)).det) / (2 * zt r j) := by
    rw [Nat.sub_self]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.log_div (hS j).det_pos.ne' (hS (j + 1)).det_pos.ne']
  unfold Ck Tf
  rw [e, Real.log_div (hS _).det_pos.ne' hΛ.ne']
  ring

/-- `λ⁻¹ · ½ · KQ`. -/
def CQ (lam : ℝ) (H : KM k) (B : ℝ) : ℝ := lam⁻¹ * (1 / 2 * KQ lam H B)

omit hH in
lemma CQ_nonneg' (hH : H.PosDef) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ CQ lam H B := by
  have := cL_nonneg hlam hH
  unfold CQ KQ; positivity

theorem tinStepQ_lip {r : ℕ} {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {Q Q' : KM k}
    (hQ : (Q - q r).PosSemidef) (hQ' : (Q' - q' r).PosSemidef) {B : ℝ} (hB : trK Q ≤ B) (hB' : trK Q' ≤ B) :
    |TinStep lam (quadU H) Q r q - TinStep lam (quadU H) Q' r q'| ≤ CQ lam H B * (sA (Q' - Q) + dS r q q') := by
  rw [tinStep_eq_Tf hlam hH hq hQ, tinStep_eq_Tf hlam hH hq' hQ', ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hlam),
    abs_sub_comm, CQ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Tf_lip hlam hH hq hq' hQ hQ' hB hB') (inv_pos.2 hlam).le

theorem tinStepQ_refine {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) {Q : KM k} (hQ : (Q - q r).PosSemidef) {N M : ℕ}
    (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M) :
    TinStep lam (quadU H) Q N (rfq M q) = TinStep lam (quadU H) Q r q := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hNr : rfq (M' + 1) q N = q r := by
    simp only [rfq]; congr 1
    have : (r + 1) * (M' + 1) = r * (M' + 1) + (M' + 1) := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [tinStepK_formula hlam hH (hq.rfq hM hN) (by rwa [hNr]), tinStepK_formula hlam hH hq hQ]
  congr 1
  funext s
  rw [stp_refine hN q s]; rfl

lemma sA_sub_comm (A B : KM k) : sA (A - B) = sA (B - A) := by
  unfold sA; simp only [Matrix.sub_apply, abs_sub_comm]

/-- **Across depths**. -/
theorem tinStepQ_dist {R R' : ℕ} {a b : ℕ → KM k} (ha : MonoT R a) (hb : MonoT R' b) {Q Q' : KM k}
    (hQa : (Q - a R).PosSemidef) (hQb : (Q' - b R').PosSemidef) {B : ℝ} (hB : trK Q ≤ B) (hB' : trK Q' ≤ B) :
    |TinStep lam (quadU H) Q R a - TinStep lam (quadU H) Q' R' b| ≤
      CQ lam H B * (sA (Q' - Q) + k * L1d (stp R a) (stp R' b)) := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = (R + 1) * (R' + 1) := ⟨(R + 1) * (R' + 1) - 1, by
    have : 1 ≤ (R + 1) * (R' + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega⟩
  have hN' : N + 1 = (R' + 1) * (R + 1) := by rw [hN]; ring
  have hNa : rfq (R' + 1) a N = a R := by
    simp only [rfq]; congr 1
    have : (R + 1) * (R' + 1) = R * (R' + 1) + (R' + 1) := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hNb : rfq (R + 1) b N = b R' := by
    simp only [rfq]; congr 1
    have : (R' + 1) * (R + 1) = R' * (R + 1) + (R + 1) := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [← tinStepQ_refine hlam hH ha hQa (by omega) hN, ← tinStepQ_refine hlam hH hb hQb (by omega) hN', L1d_stp hN]
  have h := tinStepQ_lip hlam hH (ha.rfq (by omega) hN) (hb.rfq (by omega) hN') (by rwa [hNa]) (by rwa [hNb]) hB hB'
  refine h.trans ?_
  have haR : (a R).PosSemidef := by
    have := (ha.le_last (Nat.zero_le R)).add ha.zero; rwa [sub_add_cancel] at this
  have hB0 : 0 ≤ B := by
    have := trK_nonneg (hQa.add haR); rw [sub_add_cancel] at this; linarith
  have := dS_le N (rfq (R' + 1) a) (rfq (R + 1) b)
  have hC := CQ_nonneg' hlam hH hB0
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith

end Paths

section Lim

variable {lam : ℝ} {H : KM k} (hlam : 0 < lam) (hH : H.PosDef)

lemma sA_zero : sA (0 : KM k) = 0 := by simp [sA]

lemma trK_nonneg_of_QLe {Q : KM k} {q : ℝ → KM k} (hq : q ∈ QLe Q) : 0 ≤ trK Q := by
  have h0 := hq.2 0 ⟨le_rfl, zero_lt_one⟩
  have h1 := hq.1.1 0 ⟨le_rfl, zero_lt_one⟩
  have := trK_nonneg (h0.add h1); rwa [sub_add_cancel] at this

include hlam hH

theorem tinQ_tendsto {Q : KM k} (hQ0 : 0 ≤ trK Q) {q : ℝ → KM k} {T : ℝ} (hq : WPath q T)
    (hQ : ∀ s ∈ Set.Ico (0 : ℝ) 1, (Q - q s).PosSemidef) :
    Tendsto (fun r => TinStep lam (quadU H) Q r (smp r q)) atTop (𝓝 (TinQ lam (quadU H) Q q)) := by
  set v := fun r => TinStep lam (quadU H) Q r (smp r q) with hv
  have hC0 := CQ_nonneg' hlam hH hQ0
  set C := CQ lam H (trK Q) * (k * (k * (T - trK (q 0))))
  have hC : 0 ≤ C := mul_nonneg hC0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hq.C_nonneg))
  have hcl : ∀ R R', |v R - v R'| ≤ C * (dl R + dl R') := fun R R' => by
    refine (tinStepQ_dist hlam hH (hq.monoT R) (hq.monoT R') (smp_le_Q hQ R) (smp_le_Q hQ R') le_rfl le_rfl).trans ?_
    rw [sub_self, sA_zero, zero_add]
    simp only [C, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hC0
    have := hq.L1d_smp R R'; linarith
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
  exact tendsto_nhds_limUnder ⟨L, hL⟩

theorem tinQQ_stp {Q : KM k} {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) (hQ : (Q - q r).PosSemidef) :
    TinQ lam (quadU H) Q (stp r q) = TinStep lam (quadU H) Q r q := by
  have hQ0 : 0 ≤ trK Q := by
    have hqr : (q r).PosSemidef := by
      have := (hq.le_last (Nat.zero_le r)).add hq.zero; rwa [sub_add_cancel] at this
    have := trK_nonneg (hQ.add hqr); rwa [sub_add_cancel] at this
  have ht := tinQ_tendsto hlam hH hQ0 (WPath.stp hq) (stp_le hq hQ)
  have hg : Tendsto (fun M : ℕ => (r + 1) * (M + 1) - 1) atTop atTop :=
    tendsto_atTop_mono (fun M => by
      have : M + 1 ≤ (r + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
      show M ≤ _; omega) tendsto_id
  have hc : ∀ M : ℕ, TinStep lam (quadU H) Q ((r + 1) * (M + 1) - 1) (smp ((r + 1) * (M + 1) - 1) (stp r q)) =
      TinStep lam (quadU H) Q r q := fun M => by
    have hR : (r + 1) * (M + 1) - 1 + 1 = (r + 1) * (M + 1) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
    rw [smp_stp hR, tinStepQ_refine hlam hH hq hQ (by omega) hR]
  exact tendsto_nhds_unique ((ht.comp hg).congr hc) tendsto_const_nhds

/-- **Lipschitz in `(Q,q)`** on `{trK Q ≤ B}`. -/
theorem tinQQ_dist {Q Q' : KM k} {q q' : ℝ → KM k} (hq : q ∈ QLe Q) (hq' : q' ∈ QLe Q') {B : ℝ}
    (hB : trK Q ≤ B) (hB' : trK Q' ≤ B) :
    |TinQ lam (quadU H) Q q - TinQ lam (quadU H) Q' q'| ≤ CQ lam H B * (sA (Q' - Q) + k * L1d q q') := by
  obtain ⟨T, hT⟩ := QP.wpath hq.1
  obtain ⟨T', hT'⟩ := QP.wpath hq'.1
  have hB0 : 0 ≤ B := (trK_nonneg_of_QLe hq).trans hB
  have hlim := (((tinQ_tendsto hlam hH (trK_nonneg_of_QLe hq) hT hq.2)).sub
    (tinQ_tendsto hlam hH (trK_nonneg_of_QLe hq') hT' hq'.2)).abs
  have hb : Tendsto (fun R => CQ lam H B * (sA (Q' - Q) + k * (L1d q q' + k * dl R * ((T - trK (q 0)) +
      (T' - trK (q' 0)))))) atTop (𝓝 (CQ lam H B * (sA (Q' - Q) + k * L1d q q'))) := by
    have := (tendsto_const_nhds (x := L1d q q')).add
      ((dl_tendsto.const_mul (k : ℝ)).mul_const ((T - trK (q 0)) + (T' - trK (q' 0))))
    have := ((this.const_mul (k : ℝ)).const_add (sA (Q' - Q))).const_mul (CQ lam H B)
    simpa using this
  refine le_of_tendsto_of_tendsto' hlim hb fun R => ?_
  refine (tinStepQ_dist hlam hH (hT.monoT R) (hT'.monoT R) (smp_le_Q hq.2 R) (smp_le_Q hq'.2 R) hB hB').trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) _)
    (CQ_nonneg' hlam hH hB0)
  exact hT.L1d_smp_two hT' R (hT.nF_intg hT')

end Lim

lemma continuous_trK : Continuous fun A : KM k => trK A := by
  unfold trK; fun_prop

lemma continuous_sA_sub (Q₀ : KM k) : Continuous fun A : KM k => sA (Q₀ - A) := by
  unfold sA; fun_prop

/-- **`lem:functionals` (a) for `𝖳_in^Q`, quadratic losses** `u(y) = ½yᵀHy`, `H ≻ 0`: the conclusion of
`lem_functionals_a_in`; the Lipschitz constant in `q` is `CQ λ H (trK Q) · k`. -/
theorem lem_functionals_a_in_quad {lam : ℝ} (hlam : 0 < lam) {H : KM k} (hH : H.PosDef) :
    (∀ Q : KM k, Q.PosSemidef →
      (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → (Q - q r).PosSemidef →
        TinQ lam (quadU H) Q (stp r q) = TinStep lam (quadU H) Q r q) ∧
      (∀ q ∈ QLe Q, Tendsto (fun r => TinStep lam (quadU H) Q r (smp r q)) atTop (𝓝 (TinQ lam (quadU H) Q q))) ∧
      ∃ C, ∀ q ∈ QLe Q, ∀ q' ∈ QLe Q, |TinQ lam (quadU H) Q q - TinQ lam (quadU H) Q q'| ≤ C * L1d q q') ∧
    ∀ (Q : ℕ → KM k) (Q₀ : KM k) (q : ℕ → ℝ → KM k) (q₀ : ℝ → KM k), (∀ j, (Q j).PosSemidef) → Q₀.PosSemidef →
      (∀ j, q j ∈ QLe (Q j)) → q₀ ∈ QLe Q₀ → Tendsto Q atTop (𝓝 Q₀) → Tendsto (fun j => L1d (q j) q₀) atTop (𝓝 0) →
        Tendsto (fun j => TinQ lam (quadU H) (Q j) (q j)) atTop (𝓝 (TinQ lam (quadU H) Q₀ q₀)) := by
  refine ⟨fun Q hQ => ⟨fun r q hq hQr => tinQQ_stp hlam hH hq hQr, fun q hq => ?_,
    ⟨CQ lam H (trK Q) * k, fun q hq q' hq' => ?_⟩⟩, fun Q Q₀ q q₀ hQj hQ₀ hqj hq₀ hQt hL => ?_⟩
  · obtain ⟨T, hT⟩ := QP.wpath hq.1
    exact tinQ_tendsto hlam hH (trK_nonneg hQ) hT hq.2
  · have := tinQQ_dist hlam hH hq hq' le_rfl le_rfl
    rw [sub_self, sA_zero, zero_add] at this
    linarith
  · set B := trK Q₀ + 1
    have hev : ∀ᶠ j in atTop, trK (Q j) ≤ B := by
      have := (continuous_trK.tendsto Q₀).comp hQt
      exact ((tendsto_order.1 this).2 B (show trK Q₀ < trK Q₀ + 1 by linarith)).mono fun _ h => h.le
    have hs : Tendsto (fun j => sA (Q₀ - Q j)) atTop (𝓝 0) := by
      have := ((continuous_sA_sub Q₀).tendsto Q₀).comp hQt
      simpa [Function.comp_def, sA_zero] using this
    have hbound : Tendsto (fun j => CQ lam H B * (sA (Q₀ - Q j) + k * L1d (q j) q₀)) atTop (𝓝 0) := by
      simpa using (hs.add (hL.const_mul (k : ℝ))).const_mul (CQ lam H B)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hbound
    filter_upwards [hev] with j hj
    rw [Real.norm_eq_abs]
    exact tinQQ_dist hlam hH (hqj j) hq₀ hj (show trK Q₀ ≤ trK Q₀ + 1 by linarith)

end TinQL

/-- **`lem:functionals` (a)** for `𝖳_in^Q` (`Types.lean`'s statement): Lipschitz or quadratic losses. -/
theorem lem_functionals_a_in {lam : ℝ} (hlam : 0 < lam) {u : (Fin k → ℝ) → ℝ} (hu : LipOrQuad u) :
    (∀ Q : KM k, Q.PosSemidef →
      (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → (Q - q r).PosSemidef →
        TinQ lam u Q (stp r q) = TinStep lam u Q r q) ∧
      (∀ q ∈ QLe Q, Tendsto (fun r => TinStep lam u Q r (smp r q)) atTop (𝓝 (TinQ lam u Q q))) ∧
      ∃ C, ∀ q ∈ QLe Q, ∀ q' ∈ QLe Q, |TinQ lam u Q q - TinQ lam u Q q'| ≤ C * L1d q q') ∧
    ∀ (Q : ℕ → KM k) (Q₀ : KM k) (q : ℕ → ℝ → KM k) (q₀ : ℝ → KM k), (∀ j, (Q j).PosSemidef) → Q₀.PosSemidef →
      (∀ j, q j ∈ QLe (Q j)) → q₀ ∈ QLe Q₀ → Tendsto Q atTop (𝓝 Q₀) → Tendsto (fun j => L1d (q j) q₀) atTop (𝓝 0) →
        Tendsto (fun j => TinQ lam u (Q j) (q j)) atTop (𝓝 (TinQ lam u Q₀ q₀)) := by
  rcases hu with ⟨c, hc⟩ | ⟨H, hH, rfl⟩
  · exact TinExt.lem_functionals_a_in_lip hlam hc
  · exact TinQL.lem_functionals_a_in_quad hlam hH


end GaussianComparison.Cascade
