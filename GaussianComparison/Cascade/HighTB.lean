/-
Paper V, `thm:highT` (b) (Stiefel manifolds, any `k`).

**Status:** `thm_highT_b_of` is proved (no `sorry`), with the bound of `thm:conc_k` and the convergence `G_p → G` of
`prop:stiefel_cvx` (a) as hypotheses; `thm_highT_b` follows from `thm_conc_k` and `prop_stiefel_cvx_a`.

* `Tout_stief`: `𝖳_out[A] = −(p/λn) G_p(q)`, `q_l = (λ²(n/p)/2) Q_R^{1/2}A_lQ_R^{1/2}`, exactly (`casc_stief`).
* `Gst_nonneg`, `Gst_le`: `0 ≤ G(q) ≤ (r+1) tr q_r`; with the concavity of `c ↦ G(c q)` (from `prop:stiefel_cvx` (b))
  this makes `c ↦ G(cq)` Lipschitz with constant `(r+1) tr q_r` (`Gst_scale_lip`), which absorbs `n/p → α`.
* `thm:upper_brouwer` (d) (`upper_approx`) with `T̂ = ψ^St(q)/(αλ) − (λ/2)⟨A_r,Q_R⟩`, convex, replaces `hyp:Cjoint`.
-/
import GaussianComparison.Cascade.ConcMain
import GaussianComparison.Cascade.StiefelT

open Matrix MeasureTheory ProbabilityTheory Finset Real Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### The outer term -/

lemma Tout_stief (hp : 0 < p) {lam : ℝ} {A : ℕ → KM k} (hA : MonoT r A) {Q : KM k} (hQ : Q.PosSemidef) :
    Tout n lam (stiefM p Q) r A = -(lam * n)⁻¹ * (p * GpSt p r (qS (lam ^ 2 * ((n : ℝ) / p) / 2) Q A)) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Tout, GpSt, casc_stief (n := n) hA hQ]
  field_simp

/-! ### Bounds on `G` -/

lemma qS_mono {s : ℝ} (hs : 0 ≤ s) {Q : KM k} {A : ℕ → KM k} (hA : MonoT r A) : MonoT r (qS s Q A) := by
  have hc : ∀ D : KM k, D.PosSemidef → (s • (msq Q * D * msq Q)).PosSemidef := fun D hD => by
    have := hD.mul_mul_conjTranspose_same (msq Q)
    rw [conjTranspose_eq_transpose_of_trivial, msq_symm] at this
    exact this.smul hs
  refine ⟨hc _ hA.zero, fun l hl => ?_⟩
  have e : qS s Q A (l + 1) - qS s Q A l = s • (msq Q * (A (l + 1) - A l) * msq Q) := by
    simp only [qS, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  rw [e]; exact hc _ (hA.step l hl)

lemma qS_smul (s : ℝ) (Q : KM k) (A : ℕ → KM k) : qS s Q A = s • qS 1 Q A := by
  funext l; simp [qS, smul_smul]

lemma sum_Icc_tele (f : ℕ → ℝ) : ∀ N : ℕ, ∑ l ∈ Icc 1 N, (f l - f (l - 1)) = f N - f 0
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_tele f N]
    simp

lemma Ist_one_le (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) : Ist r q 1 ≤ (r + 1) * trace (q r) := by
  have hΔ : ∀ l ∈ Icc 1 r, 0 ≤ trace (q l - q (l - 1)) := fun l hl => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
    have := hq.step (l - 1) (by omega)
    rw [show l - 1 + 1 = l by omega] at this
    exact this.trace_nonneg
  have hT := sum_Icc_tele (fun l => trace (q l)) r
  simp only [← trace_sub] at hT
  set T := ∑ l ∈ Icc 1 r, trace (q l - q (l - 1))
  have hq0 := hq.zero.trace_nonneg
  have hS1 : ∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1))) ≤ 2 * T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [trace_smul, smul_eq_mul]
    have := ztl (r := r) (Finset.mem_Icc.1 hl).2
    have h0 := ztp (r := r) l (Finset.mem_Icc.1 hl).1
    nlinarith [hΔ l hl]
  have hlog : ∀ l, l ≤ r + 1 → log (Cst r q 1 l).det ≤ 2 * T := fun l hl => by
    have h1 := trace_sub_logdet (Cst_pd hq PosDef.one hl)
    have h2 : trace (Cst r q 1 l) - k ≤ 2 * T := by
      simp only [Cst, trace_add, trace_one, Fintype.card_fin, trace_sum, trace_smul, smul_eq_mul]
      have : ∑ i ∈ Ico 1 l, 2 * zt r i * trace (q i - q (i - 1)) ≤ ∑ i ∈ Icc 1 r, 2 * trace (q i - q (i - 1)) := by
        refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega) fun i hi _ => by
            nlinarith [hΔ i hi])
        have hi' : i ∈ Icc 1 r := by simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega
        have := ztl (r := r) (Finset.mem_Icc.1 hi').2
        have h0 := ztp (r := r) i (Finset.mem_Icc.1 hi').1
        nlinarith [hΔ i hi']
      rw [← Finset.mul_sum] at this
      linarith
    linarith
  have hc : ∀ l ∈ Icc 2 r, 0 ≤ 1 / zt r (l - 1) - 1 / zt r l := fun l hl => by
    obtain ⟨h1, -⟩ := Finset.mem_Icc.1 hl
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ztp (l - 1) (by omega)) (ztm (by omega))
  have hcr : 0 ≤ 1 / zt r r - 1 := by
    rw [sub_nonneg, le_div_iff₀ (ztp r hr), one_mul]; exact ztl le_rfl
  have hT1 : ∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q 1 l).det ≤
      (∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l)) * (2 * T) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left (hlog l (by have := (Finset.mem_Icc.1 hl).2; omega)) (hc l hl)
  have hT2 := mul_le_mul_of_nonneg_left (hlog (r + 1) le_rfl) hcr
  have htel := tele_sum (fun l => 1 / zt r l) hr
  have hz1 : 1 / zt r 1 = r + 1 := by simp [zt, dl]
  have hC1 : Cst r q 1 1 = 1 := by simp [Cst]
  unfold Ist
  rw [hC1, det_one, log_one, inv_one, Matrix.one_mul, trace_one, Fintype.card_fin]
  rw [htel, hz1] at hT1
  have hT0 : 0 ≤ T := Finset.sum_nonneg hΔ
  have hT' : T = trace (q r) - trace (q 0) := by rw [hT, trace_sub]
  have hsum : ((r : ℝ) + 1 - 1 / zt r r) * (2 * T) + (1 / zt r r - 1) * (2 * T) = 2 * r * T := by ring
  have hrT : (r : ℝ) * T ≤ r * trace (q r) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
  have hk : ((k : ℝ) + ∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1))) - k + 2 * trace (q 0) -
      1 / zt r 1 * 0 + ∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q 1 l).det +
      (1 / zt r r - 1) * log (Cst r q 1 (r + 1)).det) ≤ 2 * T + 2 * trace (q 0) + 2 * r * T := by
    linarith
  linarith

lemma Gst_bdd (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) : BddBelow (Ist r q '' {L | L.PosDef}) :=
  ⟨0, by
    rintro _ ⟨L, hL, rfl⟩
    refine le_trans ?_ (Ist_ge hr hq hL)
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun l hl => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
    have := hq.step (l - 1) (by omega)
    rw [show l - 1 + 1 = l by omega] at this
    exact mul_nonneg (ztp l h1).le ((this.smul (by norm_num : (0 : ℝ) ≤ 2)).trace_nonneg)⟩

lemma Gst_nonneg (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) : 0 ≤ Gst r q := by
  refine le_csInf ⟨_, 1, PosDef.one, rfl⟩ ?_
  rintro _ ⟨L, hL, rfl⟩
  refine le_trans ?_ (Ist_ge hr hq hL)
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun l hl => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
  have := hq.step (l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at this
  exact mul_nonneg (ztp l h1).le ((this.smul (by norm_num : (0 : ℝ) ≤ 2)).trace_nonneg)

lemma Gst_le (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) : Gst r q ≤ (r + 1) * trace (q r) :=
  (csInf_le (Gst_bdd hr hq) ⟨1, PosDef.one, rfl⟩).trans (Ist_one_le hr hq)

lemma monoT_smul {q : ℕ → KM k} (hq : MonoT r q) {c : ℝ} (hc : 0 ≤ c) : MonoT r (c • q) :=
  ⟨by simpa using hq.zero.smul hc, fun l hl => by
    have := (hq.step l hl).smul hc
    simpa [Pi.smul_apply, smul_sub] using this⟩

/-- `c ↦ G(c q)` is concave on `[0, ∞)`. -/
lemma Gst_scale_concave (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Gst r (x • q) + b * Gst r (y • q) ≤ Gst r ((a * x + b * y) • q) := by
  have hcv := (prop_stiefel_cvx_b (k := k) hr).2 (monoT_smul hq hx) (monoT_smul hq hy) ha hb hab
  have e : a • (x • q) + b • (y • q) = (a * x + b * y) • q := by
    rw [smul_smul, smul_smul, ← add_smul]
  rw [e] at hcv
  simp only [psiSt, Pi.smul_apply, trace_smul, smul_eq_mul] at hcv
  nlinarith

/-- `c ↦ G(cq)` is Lipschitz on `(0,∞)` with constant `(r+1) tr q_r`. -/
lemma Gst_scale_lip (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    |Gst r (c • q) - Gst r (c' • q)| ≤ (r + 1) * trace (q r) * |c - c'| := by
  set B := ((r : ℝ) + 1) * trace (q r)
  have hB : 0 ≤ B := (Gst_nonneg hr hq).trans (Gst_le hr hq)
  have hg0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Gst r (x • q) := fun x hx => Gst_nonneg hr (monoT_smul hq hx)
  have hgB : ∀ x : ℝ, 0 ≤ x → Gst r (x • q) ≤ x * B := fun x hx => by
    have := Gst_le hr (monoT_smul hq hx)
    simp only [Pi.smul_apply, trace_smul, smul_eq_mul] at this
    simp only [B]; nlinarith
  -- the two one-sided bounds, for `u ≤ v`
  have key : ∀ u v : ℝ, 0 < u → u ≤ v → |Gst r (u • q) - Gst r (v • q)| ≤ B * (v - u) := by
    intro u v hu huv
    have hv : 0 < v := hu.trans_le huv
    rw [abs_le]
    constructor
    · -- `g(v) − g(u) ≤ B (v − u)`: concavity between `0` and `v`
      have hθ : 0 ≤ u / v := by positivity
      have hθ1 : u / v ≤ 1 := (div_le_one hv).2 huv
      have h := Gst_scale_concave hr hq (le_refl 0) hv.le (sub_nonneg.2 hθ1) hθ (by ring) (x := 0) (y := v)
      rw [show (1 - u / v) * 0 + u / v * v = u by field_simp; ring] at h
      have h0 := hg0 0 le_rfl
      have hvB := hgB v hv.le
      have : (1 - u / v) * Gst r (v • q) ≤ (1 - u / v) * (v * B) :=
        mul_le_mul_of_nonneg_left hvB (sub_nonneg.2 hθ1)
      have e : (1 - u / v) * (v * B) = B * (v - u) := by field_simp
      nlinarith
    · -- `g(u) − g(v) ≤ B (v − u)`
      by_cases h2 : 2 * u ≤ v
      · have := hgB u hu.le
        have := hg0 v hv.le
        nlinarith
      · push Not at h2
        set θ := (v - u) / u
        have hθ : 0 ≤ θ := div_nonneg (by linarith) hu.le
        have hθ1 : θ ≤ 1 := (div_le_one hu).2 (by linarith)
        have h := Gst_scale_concave hr hq hu.le (by linarith : (0 : ℝ) ≤ 2 * u) (sub_nonneg.2 hθ1) hθ (by ring)
          (x := u) (y := 2 * u)
        rw [show (1 - θ) * u + θ * (2 * u) = v by simp only [θ]; field_simp; ring] at h
        have h0 := hg0 (2 * u) (by linarith)
        have huB := hgB u hu.le
        have : θ * Gst r (u • q) ≤ θ * (u * B) := mul_le_mul_of_nonneg_left huB hθ
        have e : θ * (u * B) = B * (v - u) := by simp only [θ]; field_simp
        nlinarith
  rcases le_total c c' with h | h
  · rw [abs_sub_comm c c', abs_of_nonneg (sub_nonneg.2 h)]; exact key c c' hc h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key c' c hc' h

/-! ### Matrix facts -/

lemma psd_le_trace {X : KM k} (hX : X.PosSemidef) : (trace X • (1 : KM k) - X).PosSemidef := by
  obtain ⟨U, d, hU, hU', hd, rfl⟩ := spec_psd hX
  have e : trace (U * diagonal d * Uᵀ) • (1 : KM k) - U * diagonal d * Uᵀ =
      U * diagonal (fun i => (∑ j, d j) - d i) * Uᵀ := by
    have hd' : diagonal (fun i => (∑ j, d j) - d i) = (∑ j, d j) • (1 : KM k) - diagonal d := by
      ext i j; by_cases h : i = j <;> simp [diagonal, Matrix.one_apply, h]
    rw [trace_conj_diag hU hU', hd', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hU']
  rw [e]
  exact conj_diag_psd hU hU' fun i => sub_nonneg.2 (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i))

lemma congr_psd {Q D : KM k} (hD : D.PosSemidef) : (msq Q * D * msq Q).PosSemidef := by
  have := hD.mul_mul_conjTranspose_same (msq Q)
  rwa [conjTranspose_eq_transpose_of_trivial, msq_symm] at this

lemma frob_eq_trace {Q : KM k} (hQ : Q.PosSemidef) (B : KM k) : frob B Q = trace (msq Q * B * msq Q) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, msq_mul_self hQ]
  have hs : ∀ i a, Q a i = Q i a := fun i a => by
    have := congrFun (congrFun hQ.isHermitian.eq a) i
    simpa using this.symm
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hs i a, mul_comm]

/-! ### `thm:highT` (b), the outer term -/

/-- The convergence `G_p → G` of `prop:stiefel_cvx` (a), as a hypothesis. -/
def GpConv (k r : ℕ) : Prop := ∀ M : ℝ, ∀ ε > 0, ∀ᶠ p in atTop, ∀ q : ℕ → KM k, MonoT r q →
  (M • (1 : KM k) - q r).PosSemidef → |GpSt p r q - Gst r q| ≤ ε

set_option maxHeartbeats 1000000 in
/-- **`thm:highT` (b)**, second claim: `𝖳_out[A] + (λ/2)⟨A_r,Q_R⟩ = ψ^St(q)/(αλ) + o(1)` uniformly on `𝒦_A`. -/
theorem stief_outer_unif (hconv : GpConv k r) (hr : 1 ≤ r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {QL QR : KM k} (hQL : QL.PosSemidef) (hQR : QR.PosSemidef) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ A ∈ KA r QL,
      |Tout (n j) lam (stiefM (p j) QR) r A + lam / 2 * frob (A r) QR -
        (α * lam)⁻¹ * psiSt r (fun l => (lam ^ 2 * α / 2) • (msq QR * A l * msq QR))| ≤ ε := by
  set ρ : ℕ → ℝ := fun j => (n j : ℝ) / p j
  set τ := trace (msq QR * QL * msq QR)
  have hτ : 0 ≤ τ := (congr_psd hQL).trace_nonneg
  set Bm := ((r : ℝ) + 1) * τ
  have hBm : 0 ≤ Bm := by positivity
  set cα := lam ^ 2 * α / 2
  set F : ℝ → ℝ := fun x => Bm * (|lam ^ 2 * x / 2 - cα| / (lam * x) + cα * |1 / (lam * x) - 1 / (lam * α)|)
  have hF : Tendsto (fun j => F (ρ j)) atTop (𝓝 0) := by
    have hc : ContinuousAt F α := by
      have : lam * α ≠ 0 := by positivity
      simp only [F]
      fun_prop (disch := assumption)
    have h0 : F α = 0 := by simp [F, cα]
    have := hc.tendsto.comp hs.ratio
    rw [h0] at this
    exact this
  intro ε hε
  have h1 : ∀ᶠ j in atTop, F (ρ j) ≤ ε / 2 := hF.eventually (ge_mem_nhds (by linarith))
  have h2 : ∀ᶠ j in atTop, α / 2 ≤ ρ j ∧ ρ j ≤ 2 * α :=
    (hs.ratio.eventually (Icc_mem_nhds (by linarith) (by linarith))).mono fun j hj => hj
  set M := lam ^ 2 * α * τ
  have h3 : ∀ᶠ j in atTop, ∀ q : ℕ → KM k, MonoT r q → (M • (1 : KM k) - q r).PosSemidef →
      |GpSt (p j) r q - Gst r q| ≤ ε * lam * α / 4 :=
    hs.tend.eventually (hconv M _ (by positivity))
  filter_upwards [h1, h2, h3] with j hj1 hj2 hj3
  intro A hA
  have hp : 0 < p j := (hs.pos j).2
  have hρ : 0 < ρ j := by linarith [hj2.1, half_pos hα]
  set q₁ := qS 1 QR A
  have hq₁ : MonoT r q₁ := qS_mono zero_le_one hA.1
  set X := msq QR * A r * msq QR
  have hq₁r : q₁ r = X := by simp [q₁, qS, X]
  have ht₁ : frob (A r) QR = trace X := frob_eq_trace hQR (A r)
  have hAr : (A r).PosSemidef := hA.1.psd r le_rfl
  have hX : X.PosSemidef := congr_psd hAr
  have hYX : (msq QR * QL * msq QR - X).PosSemidef := by
    have := congr_psd (Q := QR) hA.2
    simpa [X, Matrix.mul_sub, Matrix.sub_mul] using this
  have htX : 0 ≤ trace X := hX.trace_nonneg
  have htXτ : trace X ≤ τ := by have := hYX.trace_nonneg; rw [trace_sub] at this; linarith
  set cj := lam ^ 2 * ρ j / 2
  have hcj : 0 < cj := by positivity
  have hcα : 0 < cα := by positivity
  have hqj : qS (lam ^ 2 * ((n j : ℝ) / p j) / 2) QR A = cj • q₁ := qS_smul _ _ _
  have hqα : (fun l => cα • (msq QR * A l * msq QR)) = cα • q₁ := by funext l; simp [q₁, qS]
  rw [Tout_stief hp hA.1 hQR, hqj, hqα, ht₁]
  set G1 := GpSt (p j) r (cj • q₁)
  set G2 := Gst r (cj • q₁)
  set G3 := Gst r (cα • q₁)
  have hps : psiSt r (cα • q₁) = cα * trace X - G3 := by
    simp only [psiSt, Pi.smul_apply, trace_smul, smul_eq_mul, hq₁r, G3]
  rw [hps]
  -- the three bounds
  have hPSD : (M • (1 : KM k) - (cj • q₁) r).PosSemidef := by
    have hc2 : cj ≤ lam ^ 2 * α := by simp only [cj]; nlinarith [hj2.2]
    have e : M • (1 : KM k) - (cj • q₁) r = ((lam ^ 2 * α - cj) * τ) • (1 : KM k) +
        cj • (τ • (1 : KM k) - msq QR * QL * msq QR) + cj • (msq QR * QL * msq QR - X) := by
      simp only [Pi.smul_apply, hq₁r, M]
      module
    rw [e]
    refine ((PosSemidef.one.smul (mul_nonneg (by linarith) hτ)).add
      ((psd_le_trace (congr_psd hQL)).smul hcj.le)).add (hYX.smul hcj.le)
  have hb1 : |G1 - G2| ≤ ε * lam * α / 4 := hj3 _ (monoT_smul hq₁ hcj.le) hPSD
  have hb2 : |G2 - G3| ≤ Bm * |cj - cα| := by
    have := Gst_scale_lip hr hq₁ hcj hcα
    rw [hq₁r] at this
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htXτ (by positivity))
      (abs_nonneg _))
  have hG3 : 0 ≤ G3 := Gst_nonneg hr (monoT_smul hq₁ hcα.le)
  have hG3' : G3 ≤ cα * Bm := by
    have := Gst_le hr (monoT_smul hq₁ hcα.le)
    simp only [Pi.smul_apply, trace_smul, smul_eq_mul, hq₁r] at this
    have : ((r : ℝ) + 1) * (cα * trace X) ≤ ((r : ℝ) + 1) * (cα * τ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htXτ hcα.le) (by positivity)
    simp only [Bm]; nlinarith
  set a := 1 / (lam * ρ j)
  set b := 1 / (lam * α)
  have ha : 0 < a := by positivity
  have hn' : (0 : ℝ) < n j := by exact_mod_cast (hs.pos j).1
  have hp' : (0 : ℝ) < p j := by exact_mod_cast hp
  have hE : -(lam * (n j : ℝ))⁻¹ * ((p j : ℝ) * G1) + lam / 2 * trace X - (α * lam)⁻¹ * (cα * trace X - G3) =
      -a * (G1 - G2) - a * (G2 - G3) + (b - a) * G3 := by
    simp only [a, b, cα, ρ]
    field_simp
    ring
  rw [hE]
  have hF' : F (ρ j) = Bm * (|cj - cα| / (lam * ρ j) + cα * |a - b|) := rfl
  have hab : a * (ε * lam * α / 4) ≤ ε / 2 := by
    simp only [a]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hj2.1 (by positivity : (0 : ℝ) ≤ ε * lam)]
  calc |-a * (G1 - G2) - a * (G2 - G3) + (b - a) * G3|
      ≤ a * |G1 - G2| + a * |G2 - G3| + |a - b| * G3 := by
        have e1 : |-a * (G1 - G2)| = a * |G1 - G2| := by rw [abs_mul, abs_neg, abs_of_pos ha]
        have e2 : |a * (G2 - G3)| = a * |G2 - G3| := by rw [abs_mul, abs_of_pos ha]
        have e3 : |(b - a) * G3| = |a - b| * G3 := by rw [abs_mul, abs_sub_comm, abs_of_nonneg hG3]
        calc _ ≤ |-a * (G1 - G2) - a * (G2 - G3)| + |(b - a) * G3| := abs_add_le _ _
          _ ≤ |-a * (G1 - G2)| + |a * (G2 - G3)| + |(b - a) * G3| := by
              gcongr; exact abs_sub _ _
          _ = _ := by rw [e1, e2, e3]
    _ ≤ a * (ε * lam * α / 4) + a * (Bm * |cj - cα|) + |a - b| * (cα * Bm) := by
        gcongr
    _ = a * (ε * lam * α / 4) + F (ρ j) := by rw [hF']; simp only [a]; ring
    _ ≤ ε := by linarith

/-! ### The convex outer function -/

/-- `T̂[A] = ψ^St(q)/(αλ) − (λ/2)⟨A_r,Q_R⟩`, `q_l = (λ²α/2) Q_R^{1/2}A_lQ_R^{1/2}`. -/
def ThatSt (r : ℕ) (α lam : ℝ) (QR : KM k) (A : ℕ → KM k) : ℝ :=
  (α * lam)⁻¹ * psiSt r (fun l => (lam ^ 2 * α / 2) • (msq QR * A l * msq QR)) - lam / 2 * frob (A r) QR

lemma ThatSt_convex (hr : 1 ≤ r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (QL QR : KM k) :
    ConvexOn ℝ (KA r QL) (ThatSt r α lam QR) := by
  refine ⟨convex_KA QL, fun A hA A' hA' a b ha hb hab => ?_⟩
  set c := lam ^ 2 * α / 2
  have hc : 0 ≤ c := by positivity
  have hlin : (fun l => c • (msq QR * (a • A + b • A') l * msq QR)) =
      a • (fun l => c • (msq QR * A l * msq QR)) + b • (fun l => c • (msq QR * A' l * msq QR)) := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_comm c a, smul_comm c b]
  have hq : MonoT r (fun l => c • (msq QR * A l * msq QR)) := qS_mono hc hA.1
  have hq' : MonoT r (fun l => c • (msq QR * A' l * msq QR)) := qS_mono hc hA'.1
  have hcv := (prop_stiefel_cvx_b (k := k) hr).2 hq hq' ha hb hab
  simp only [smul_eq_mul] at hcv
  have hfr : frob ((a • A + b • A') r) QR = a * frob (A r) QR + b * frob (A' r) QR := by
    simp only [Pi.add_apply, Pi.smul_apply, frob, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simp only [ThatSt, smul_eq_mul]
  rw [hlin, hfr]
  have hk : 0 ≤ (α * lam)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hcv hk
  nlinarith [mul_comm (α * lam)⁻¹ a, mul_comm (α * lam)⁻¹ b]

/-! ### Assembly -/

section Assembly

variable {α lam : ℝ} {n p : ℕ → ℕ} {QL QR : KM k} {μ : ∀ j, Measure (Mat (p j) k)} {Φ : ∀ j, Mat (n j) k → ℝ}

/-- `highT_assembly` with an approximate two-sided bound in place of `hyp:Cjoint`. -/
theorem assembly_of_bound {Cc : ℝ} (hCc : 0 ≤ Cc) (hα : 0 < α) (hs : Sizes α n p) (hlam : 0 < lam)
    (hQL : QL.PosSemidef) (hQR : QR.PosSemidef) {r : ℕ}
    (hbd : ∀ η > 0, ∀ᶠ j in atTop,
      |(Sys.mk lam (μ j) fun _ => Φ j).FF - (Sys.mk lam (μ j) fun _ => Φ j).Snr r QL QR| ≤
        errB (n j) (p j) r QL QR lam (√(p j : ℝ))⁻¹ (Cc * (trace QR ^ 2 *
          (lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace QR) ^ (-(1 / 3) : ℝ)) +
            Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ)) + η) :
    HighTConcl ((√(Cc + 10 * √k) + 1) / 2) r QL QR lam μ Φ := by
  set ε : ℕ → ℝ := fun j => (√(p j : ℝ))⁻¹ with hε
  set u : ℕ → ℝ := fun j => trace QR ^ 2 *
    (lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j * trace QR) ^ (-(1 / 3) : ℝ) with hu
  set om : ℕ → ℝ := fun j => Cc * u j + Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) with hom
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_Tterm hα hs hlam hQR
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.tend))
  set L := lam / 2 * trace QL * (√(Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
    5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) + dl r * trace QR) with hL
  have herr : ∀ j, errB (n j) (p j) r QL QR lam (ε j) (om j) = lam * ε j * trace QR + lam / 2 * trace QL *
      (√((Cc + 5 * √k) * u j + (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
        5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) + dl r * trace QR) := fun j => by
    simp only [errB, thetaP, hom, hu]; congr 3; ring
  have hlim : Tendsto (fun j => errB (n j) (p j) r QL QR lam (ε j) (om j)) atTop (𝓝 L) := by
    simp_rw [herr]
    have h1 : Tendsto (fun j => lam * ε j * trace QR) atTop (𝓝 0) := by
      simpa using (hε0.const_mul lam).mul_const (trace QR)
    have h2 : Tendsto (fun j => (Cc + 5 * √k) * u j + (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
        5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) atTop
        (𝓝 (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) := by
      simpa using (hu0.const_mul (Cc + 5 * √k)).add_const _
    have h3 := ((Real.continuous_sqrt.tendsto _).comp h2).add_const (dl r * trace QR)
    simpa [hL] using h1.add (h3.const_mul (lam / 2 * trace QL))
  have hLle := errLim_le (k := k) hCc hlam.le hQL.trace_nonneg hQR.trace_nonneg r (Cc := Cc)
  intro η hη
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right L (half_pos hη))), hbd (η / 2) (half_pos hη)]
    with j hj hj'
  have : L ≤ (√(Cc + 10 * √k) + 1) / 2 * lam * trace QL * trace QR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) := hLle
  have e : errB (n j) (p j) r QL QR lam (√(p j : ℝ))⁻¹ (Cc * (trace QR ^ 2 *
      (lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace QR) ^ (-(1 / 3) : ℝ)) +
        Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ)) = errB (n j) (p j) r QL QR lam (ε j) (om j) := rfl
  rw [e] at hj'
  linarith

end Assembly

/-! ### `thm:highT` (b) -/

/-- **`thm:highT` (b)**, given the bound of `thm:conc_k` (`hconc`, constant `Cc`) and the convergence `G_p → G` of
`prop:stiefel_cvx` (a) (`hconv`). -/
theorem thm_highT_b_of {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hconc : ∀ {n p r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε : ℝ} {π₀ : Measure (Mat p k)}
      {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)},
      (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR → 1 ≤ r → ε ∈ Set.Ioc (0 : ℝ) 1 → ConvexOn ℝ Set.univ Φ → 0 ≤ K →
      HessLe K Φ → (1 - (lam * K) • QR).PosSemidef → SymSet SR π₀ 𝒪 → ∀ s : State k, SEps r QL QR ε s →
        (Sys.mk lam π₀ fun _ => Φ).Wbr r s ≤ Cc * trace QR ^ 2 *
          ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)))
    (hconv : ∀ r ≥ 1, GpConv k r) {α lam K : ℝ} {QL QR : KM k} {n p : ℕ → ℕ}
    {Φ : ∀ j, Mat (n j) k → ℝ} (hα : 0 < α) (hs : Sizes α n p) (hlam : 0 < lam) (hQL : QL.PosSemidef)
    (hQR : QR.PosSemidef) (hΦ : ∀ j, HighPhi QL K (Φ j)) (hK : (1 - (lam * K) • QR).PosSemidef) {r : ℕ}
    (hr : 1 ≤ r) :
    HighTConcl ((√(Cc + 10 * √k) + 1) / 2) r QL QR lam (fun j => stiefM (p j) QR) Φ ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ A ∈ KA r QL,
        |Tout (n j) lam (stiefM (p j) QR) r A + lam / 2 * frob (A r) QR -
          (α * lam)⁻¹ * psiSt r (fun l => (lam ^ 2 * α / 2) • (msq QR * A l * msq QR))| ≤ ε := by
  have hout := stief_outer_unif (hconv r hr) hr hα hlam hQL hQR hs
  refine ⟨assembly_of_bound hCc hα hs hlam hQL hQR fun η hη => ?_, hout⟩
  filter_upwards [hs.tend.eventually (eventually_ge_atTop k), hout (η / 2) (half_pos hη)] with j hkp hj
  set ε := (√(p j : ℝ))⁻¹
  have hεI : ε ∈ Set.Ioc (0 : ℝ) 1 := by
    have hp : (1 : ℝ) ≤ p j := by exact_mod_cast (hs.pos j).2
    refine ⟨inv_pos.2 (Real.sqrt_pos.2 (by linarith)), inv_le_one_of_one_le₀ ?_⟩
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hp
  have hG := stief_good (hs.pos j).1 (hs.pos j).2 hkp hlam hQL hQR (hΦ j)
  have hW : ∀ s : State k, SEps r QL QR ε s → (Sys.mk lam (stiefM (p j) QR) fun _ => Φ j).Wbr r s ≤
      Cc * (trace QR ^ 2 * (lam ^ 2 * ((n j : ℝ) / p j) * ε * p j * trace QR) ^ (-(1 / 3) : ℝ)) +
        Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) := fun s hs' =>
    (hconc hG hr hεI (hΦ j).conv (hΦ j).hK (hΦ j).hess hK (stief_symSet QR) s hs').trans (le_of_eq (by ring))
  have h1 := thm_upper_brouwer_a hG hr hεI hW
  have h2 := upper_approx hG hr hεI hW (ThatSt_convex hr hα hlam QL QR) (ζ := η / 2) fun A hA => by
    have := hj A hA
    rwa [show Tout (n j) lam (stiefM (p j) QR) r A - ThatSt r α lam QR A =
      Tout (n j) lam (stiefM (p j) QR) r A + lam / 2 * frob (A r) QR -
        (α * lam)⁻¹ * psiSt r (fun l => (lam ^ 2 * α / 2) • (msq QR * A l * msq QR)) by simp only [ThatSt]; ring]
  rw [abs_sub_le_iff]
  constructor <;> linarith

-- `thm_highT_b` is stated and proved in `StiefelConv.lean`.

end GaussianComparison.Cascade
