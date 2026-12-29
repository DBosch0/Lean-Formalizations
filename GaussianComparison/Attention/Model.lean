/-
Paper IV, `sec:setting`: tied rank-one dot-product attention with two Gaussian tokens (`def:model`), the per-sample
field loss `g` and the field form of the risk (`lem:gram`).

**Status: proved (`lem_gram`), zero `sorry`.**

Formulation.
* A data set of `n` samples in dimension `d` is `x : Fin n → Matrix (Fin 2) (Fin d) ℝ` (`Data n d`), of law
  `dataLaw σ n d`: all entries i.i.d. `N(0, σ²)`.
* The positional direction `u` and the teacher `Q*` are deterministic sequences. The model takes them orthogonal
  (`AttnSeq.orth`). The paper reduces to this case (`sec:split`): the reduction changes `m` by `O(d^{-1/2})` when
  `u·Q*/|Q*| = O(d^{-1/2})`, which holds for a random teacher; for a fixed teacher this is an assumption.
* Minima over `Q ∈ ℝ^d` are infima (`sInf` of the range); the risk is bounded below by `0`.
* Asymptotics use `Sizes α n d` of `Limit/Setting.lean` (`d → ∞`, `n/d → α`).
-/
import GaussianComparison.Limit.Setting
import GaussianComparison.Gaussian.OpNormExp

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Attention

/-- The fixed parameters: token variance `σ² > 0`, mixing `ω ∈ [0,1]`, a stochastic `2 × 2` matrix `A`, ridge
`λ > 0`. -/
structure Params where
  σ : ℝ
  ω : ℝ
  A : Matrix (Fin 2) (Fin 2) ℝ
  lam : ℝ
  hσ : 0 < σ
  hω : ω ∈ Set.Icc (0 : ℝ) 1
  hA : (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1
  hlam : 0 < lam

/-- The signs `π = (+1, −1)`. -/
def piS (l : Fin 2) : ℝ := if l = 0 then 1 else -1

/-- `logit(z) = 1/(1 + e^{−z})`. -/
def logit (z : ℝ) : ℝ := 1 / (1 + exp (-z))

/-- `s₁(h) = logit(h₁(h₁ − h₂))`. -/
def s1 (h : Fin 2 → ℝ) : ℝ := logit (h 0 * (h 0 - h 1))

/-- `s₂(h) = logit(h₂(h₂ − h₁))`. -/
def s2 (h : Fin 2 → ℝ) : ℝ := logit (h 1 * (h 1 - h 0))

/-- The attention matrix `S(h)`, the row-wise softmax of the scores `h_lh_{l'}`. -/
def Sm (h : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s1 h, 1 - s1 h; 1 - s2 h, s2 h]

/-- The target attention matrix `T(h*) = (1 − ω)S(h*) + ωA`. -/
def Tm (P : Params) (hs : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 - P.ω) • Sm hs + P.ω • P.A

/-- The squared Frobenius norm. -/
def fro2 {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- The per-sample field loss `g(h,h*) = σ²[(T₁₁(h*) − s₁(h))² + (T₂₂(h*) − s₂(h))²]` (`eq:g`). -/
def gLoss (P : Params) (h hs : Fin 2 → ℝ) : ℝ :=
  P.σ ^ 2 * ((Tm P hs 0 0 - s1 h) ^ 2 + (Tm P hs 1 1 - s2 h) ^ 2)

/-- A data set: `n` samples of two tokens in `ℝ^d`. -/
abbrev Data (n d : ℕ) := Fin n → Matrix (Fin 2) (Fin d) ℝ

/-- The law of the data: all entries i.i.d. `N(0, σ²)`. -/
def dataLaw (σ : ℝ) (n d : ℕ) : Measure (Data n d) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 (Real.toNNReal (σ ^ 2))

instance (σ : ℝ) (n d : ℕ) : IsProbabilityMeasure (dataLaw σ n d) := by
  change IsProbabilityMeasure
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin 2 =>
      Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
  infer_instance

/-- The positional overlap `m(Q) = u·Q/√d`. -/
def mOv {d : ℕ} (u Q : Fin d → ℝ) : ℝ := u ⬝ᵥ Q / √(d : ℝ)

/-- The semantic overlap `θ'(Q) = Q·Q*/d`. -/
def thOv {d : ℕ} (Qs Q : Fin d → ℝ) : ℝ := Q ⬝ᵥ Qs / d

/-- The student's token fields `h_l = x_l·Q/√d + π_l m(Q)` (`eq:fields`). -/
def fields {d : ℕ} (u Q : Fin d → ℝ) (x : Matrix (Fin 2) (Fin d) ℝ) : Fin 2 → ℝ :=
  fun l => x l ⬝ᵥ Q / √(d : ℝ) + piS l * mOv u Q

/-- The teacher's token fields `h*_l = x_l·Q*/√d`. -/
def tfields {d : ℕ} (Qs : Fin d → ℝ) (x : Matrix (Fin 2) (Fin d) ℝ) : Fin 2 → ℝ :=
  fun l => x l ⬝ᵥ Qs / √(d : ℝ)

/-- The ERM objective `𝓛_n(Q) = n⁻¹[Σ_μ (2d)⁻¹|T(h*_μ)x_μ − S(h_μ)x_μ|_F² + (λ/2)|Q|²]` (`eq:risk`). -/
def risk (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (Q : Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ μ, (2 * d : ℝ)⁻¹ * fro2 (Tm P (tfields Qs (x μ)) * x μ - Sm (fields u Q (x μ)) * x μ) +
    P.lam / 2 * (Q ⬝ᵥ Q))

/-- The field form of the risk `𝓛̃_n(Q) = n⁻¹[Σ_μ g(h_μ, h*_μ) + (λ/2)|Q|²]`. -/
def riskF (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (Q : Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ μ, gLoss P (fields u Q (x μ)) (tfields Qs (x μ)) + P.lam / 2 * (Q ⬝ᵥ Q))

/-- `min_Q 𝓛_n(Q)` over a set of weights (`Set.univ` for the global minimum). -/
def minRisk (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (S : Set (Fin d → ℝ)) : ℝ :=
  sInf (risk P u Qs x '' S)

/-- The weights whose overlaps `(θ'(Q), m(Q))` lie in `C`. -/
def ovSet {d : ℕ} (u Qs : Fin d → ℝ) (C : Set (ℝ × ℝ)) : Set (Fin d → ℝ) := {Q | (thOv Qs Q, mOv u Q) ∈ C}

/-- A sequence of problems: sizes `n_j`, `d_j` with `n/d → α > 0`, unit positional directions `u_j`, teachers `Q*_j`
with `|Q*|²/d → 1`, `u ⊥ Q*`. -/
structure AttnSeq (α : ℝ) (n d : ℕ → ℕ) (u Qs : ∀ j, Fin (d j) → ℝ) : Prop where
  hα : 0 < α
  sizes : GaussianComparison.Limit.Sizes α n d
  unit : ∀ j, u j ⬝ᵥ u j = 1
  teacher : Tendsto (fun j => Qs j ⬝ᵥ Qs j / d j) atTop (𝓝 1)
  orth : ∀ j, u j ⬝ᵥ Qs j = 0

private lemma logit_mem_Ioo (z : ℝ) : logit z ∈ Set.Ioo (0 : ℝ) 1 := by
  have he : 0 < exp (-z) := exp_pos _
  refine ⟨by unfold logit; positivity, ?_⟩
  unfold logit
  rw [div_lt_one (by linarith)]
  linarith

private lemma Sm_stoch (h : Fin 2 → ℝ) :
    (∀ i j, 0 ≤ Sm h i j) ∧ ∀ i, ∑ j, Sm h i j = 1 := by
  have h1 := logit_mem_Ioo (h 0 * (h 0 - h 1))
  have h2 := logit_mem_Ioo (h 1 * (h 1 - h 0))
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Sm, s1, s2] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · fin_cases i <;> simp [Sm, Fin.sum_univ_two]

private lemma Tm_stoch (P : Params) (hs : Fin 2 → ℝ) :
    (∀ i j, 0 ≤ Tm P hs i j) ∧ ∀ i, ∑ j, Tm P hs i j = 1 := by
  have hS := Sm_stoch hs
  have hω0 : 0 ≤ P.ω := P.hω.1
  have hω1 : 0 ≤ 1 - P.ω := sub_nonneg.2 P.hω.2
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Tm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hω1 (hS.1 i j)) (mul_nonneg hω0 (P.hA.1 i j))
  · simp only [Tm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hS.2 i, P.hA.2 i, mul_one]
    ring

lemma sample_diff_eq (P : Params) {d : ℕ} (h hs : Fin 2 → ℝ) (x : Matrix (Fin 2) (Fin d) ℝ) :
    (2 * d : ℝ)⁻¹ * fro2 (Tm P hs * x - Sm h * x) - gLoss P h hs =
      ((Tm P hs 0 0 - s1 h) ^ 2 + (Tm P hs 1 1 - s2 h) ^ 2) *
        ((2 * d : ℝ)⁻¹ * (∑ k : Fin d, (x 0 k - x 1 k) ^ 2) - P.σ ^ 2) := by
  have hT := (Tm_stoch P hs).2
  have hT0 : Tm P hs 0 1 = 1 - Tm P hs 0 0 := by
    have := hT 0; rw [Fin.sum_univ_two] at this; linarith
  have hT1 : Tm P hs 1 0 = 1 - Tm P hs 1 1 := by
    have := hT 1; rw [Fin.sum_univ_two] at this; linarith
  have hfro : fro2 (Tm P hs * x - Sm h * x) =
      ((Tm P hs 0 0 - s1 h) ^ 2 + (Tm P hs 1 1 - s2 h) ^ 2) *
        ∑ k : Fin d, (x 0 k - x 1 k) ^ 2 := by
    unfold fro2
    rw [Fin.sum_univ_two]
    have h0 : ∑ k : Fin d, (Tm P hs * x - Sm h * x) 0 k ^ 2 =
        (Tm P hs 0 0 - s1 h) ^ 2 * ∑ k : Fin d, (x 0 k - x 1 k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Sm, of_apply,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hT0]
      ring
    have h1 : ∑ k : Fin d, (Tm P hs * x - Sm h * x) 1 k ^ 2 =
        (Tm P hs 1 1 - s2 h) ^ 2 * ∑ k : Fin d, (x 0 k - x 1 k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Sm, of_apply,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hT1]
      ring
    rw [h0, h1]; ring
  rw [hfro, gLoss]; ring

lemma diag_diff_sq_le (P : Params) (h hs : Fin 2 → ℝ) :
    (Tm P hs 0 0 - s1 h) ^ 2 + (Tm P hs 1 1 - s2 h) ^ 2 ≤ 2 := by
  have hT := Tm_stoch P hs
  have hT00_le : Tm P hs 0 0 ≤ 1 := by
    have := hT.2 0; rw [Fin.sum_univ_two] at this; linarith [hT.1 0 1]
  have hT11_le : Tm P hs 1 1 ≤ 1 := by
    have := hT.2 1; rw [Fin.sum_univ_two] at this; linarith [hT.1 1 0]
  have h1 : s1 h ∈ Set.Ioo (0 : ℝ) 1 := logit_mem_Ioo _
  have h2 : s2 h ∈ Set.Ioo (0 : ℝ) 1 := logit_mem_Ioo _
  have hd0 : |Tm P hs 0 0 - s1 h| ≤ 1 := abs_le.2 ⟨by linarith [hT.1 0 0, h1.2], by linarith [h1.1]⟩
  have hd1 : |Tm P hs 1 1 - s2 h| ≤ 1 := abs_le.2 ⟨by linarith [hT.1 1 1, h2.2], by linarith [h2.1]⟩
  have hs0 : (Tm P hs 0 0 - s1 h) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Tm P hs 0 0 - s1 h)]
  have hs1 : (Tm P hs 1 1 - s2 h) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Tm P hs 1 1 - s2 h)]
  linarith

lemma gLoss_nonneg (P : Params) (h hs : Fin 2 → ℝ) : 0 ≤ gLoss P h hs := by
  unfold gLoss; positivity

lemma gLoss_le (P : Params) (h hs : Fin 2 → ℝ) : gLoss P h hs ≤ 2 * P.σ ^ 2 := by
  unfold gLoss
  nlinarith [diag_diff_sq_le P h hs, sq_nonneg P.σ]

lemma continuous_gLoss (P : Params) : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) := by
  have hlogit : Continuous logit := by
    unfold logit
    exact continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun z => ne_of_gt (add_pos one_pos (Real.exp_pos (-z)))
  have hs1 : Continuous s1 := hlogit.comp (by fun_prop)
  have hs2 : Continuous s2 := hlogit.comp (by fun_prop)
  unfold gLoss Tm Sm
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one]
  exact continuous_const.mul
    (((continuous_const.mul (hs1.comp continuous_snd) |>.add continuous_const |>.sub
        (hs1.comp continuous_fst)).pow 2).add
     ((continuous_const.mul (hs2.comp continuous_snd) |>.add continuous_const |>.sub
        (hs2.comp continuous_fst)).pow 2))

private lemma risk_sub_riskF_le (P : Params) {n d : ℕ} (hn : 0 < n) (u Qs : Fin d → ℝ)
    (x : Data n d) (Q : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ μ : Fin n, |(2 * d : ℝ)⁻¹ * (∑ k : Fin d, (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2| ≤ t) :
    |risk P u Qs x Q - riskF P u Qs x Q| ≤ 2 * t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hdiff : risk P u Qs x Q - riskF P u Qs x Q =
      (n : ℝ)⁻¹ * ∑ μ : Fin n, ((2 * d : ℝ)⁻¹ *
        fro2 (Tm P (tfields Qs (x μ)) * x μ - Sm (fields u Q (x μ)) * x μ) -
        gLoss P (fields u Q (x μ)) (tfields Qs (x μ))) := by
    unfold risk riskF
    rw [← mul_sub, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.2 hn'.le)]
  calc (n : ℝ)⁻¹ * |∑ μ : Fin n, ((2 * d : ℝ)⁻¹ *
        fro2 (Tm P (tfields Qs (x μ)) * x μ - Sm (fields u Q (x μ)) * x μ) -
        gLoss P (fields u Q (x μ)) (tfields Qs (x μ)))|
      ≤ (n : ℝ)⁻¹ * ∑ μ : Fin n, |(2 * d : ℝ)⁻¹ *
          fro2 (Tm P (tfields Qs (x μ)) * x μ - Sm (fields u Q (x μ)) * x μ) -
          gLoss P (fields u Q (x μ)) (tfields Qs (x μ))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hn'.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _μ : Fin n, (2 * t) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => ?_) (inv_nonneg.2 hn'.le)
        rw [sample_diff_eq, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (diag_diff_sq_le P _ _) (hx μ) (abs_nonneg _) (by positivity)
    _ = 2 * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]

private lemma log_one_add_ge {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h1u)
  rw [Real.log_inv] at hlog
  have hdiv : u / (1 + u) ≤ Real.log (1 + u) := by
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
    linarith
  have hpoly : u - 2 * u ^ 2 ≤ u / (1 + u) := by
    rw [le_div_iff₀ h1u]
    nlinarith [sq_nonneg u]
  exact hpoly.trans hdiv

private lemma exp_sub_lam_mul_inv_sqrt_le {lam : ℝ} (hlam : |lam| ≤ 1 / 4) :
    rexp (-lam) * (√(1 - 2 * lam))⁻¹ ≤ rexp (4 * lam ^ 2) := by
  have h1 : 0 < 1 - 2 * lam := by linarith [(abs_le.1 hlam).2]
  have hlog := log_one_add_ge (u := -2 * lam) (by linarith [(abs_le.1 hlam).2])
  have hsqrt : (√(1 - 2 * lam))⁻¹ = rexp (-(1 / 2) * Real.log (1 - 2 * lam)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le, Real.rpow_def_of_pos h1]
    congr 1; ring
  rw [hsqrt, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h2 : 1 + -2 * lam = 1 - 2 * lam := by ring
  rw [h2] at hlog
  nlinarith

lemma chisq_two_sided_tail (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (GaussianComparison.Gauss.gaussPi d).real {y : Fin d → ℝ | ε * d < |∑ k : Fin d, y k ^ 2 - d|} ≤
      2 * rexp (-(d : ℝ) * ε ^ 2 / 16) := by
  have hsub : {y : Fin d → ℝ | ε * d < |∑ k : Fin d, y k ^ 2 - d|} ⊆
      {y : Fin d → ℝ | (1 + ε) * d < ∑ k : Fin d, y k ^ 2} ∪
      {y : Fin d → ℝ | ∑ k : Fin d, y k ^ 2 < (1 - ε) * d} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, lt_abs, Set.mem_union] at hy ⊢
    rcases hy with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hupper : (GaussianComparison.Gauss.gaussPi d).real
      {y : Fin d → ℝ | (1 + ε) * d < ∑ k : Fin d, y k ^ 2} ≤
      rexp (-(d : ℝ) * ε ^ 2 / 16) := by
    set lam : ℝ := ε / 8
    have hlam_pos : 0 < lam := by positivity
    have hlam_abs : |lam| ≤ 1 / 4 := by rw [abs_of_pos hlam_pos]; simp only [lam]; linarith
    have hlam_lt : lam < 1 / 2 := by linarith [(abs_le.1 hlam_abs).2]
    have hs : {y : Fin d → ℝ | (1 + ε) * d < ∑ k : Fin d, y k ^ 2} ⊆
        {y : Fin d → ℝ | rexp (lam * ((1 + ε) * d)) ≤ rexp (lam * ∑ k : Fin d, y k ^ 2)} :=
      fun y hy => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hy) hlam_pos.le)
    have hint := GaussianComparison.Gauss.integrable_exp_sum_sq_gaussPi d hlam_lt
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (μ := GaussianComparison.Gauss.gaussPi d) (ae_of_all _ fun _ => (Real.exp_pos _).le) hint
      (rexp (lam * ((1 + ε) * d)))
    rw [GaussianComparison.Gauss.integral_exp_sum_sq_gaussPi d hlam_lt] at hmarkov
    have h1 : (GaussianComparison.Gauss.gaussPi d).real
        {y : Fin d → ℝ | (1 + ε) * d < ∑ k : Fin d, y k ^ 2} ≤
        ((√(1 - 2 * lam))⁻¹) ^ d / rexp (lam * ((1 + ε) * d)) := by
      calc (GaussianComparison.Gauss.gaussPi d).real _
          ≤ (GaussianComparison.Gauss.gaussPi d).real
              {y : Fin d → ℝ | rexp (lam * ((1 + ε) * d)) ≤ rexp (lam * ∑ k : Fin d, y k ^ 2)} :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hs)
        _ ≤ _ := by rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmarkov
    refine h1.trans ?_
    have hpow : ((√(1 - 2 * lam))⁻¹) ^ d / rexp (lam * ((1 + ε) * d)) =
        (rexp (-lam * (1 + ε)) * (√(1 - 2 * lam))⁻¹) ^ d := by
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm, mul_pow, ← Real.exp_natCast_mul]
      congr 1; congr 1; ring
    rw [hpow]
    have hbase : rexp (-lam * (1 + ε)) * (√(1 - 2 * lam))⁻¹ ≤ rexp (-(ε ^ 2 / 16)) := by
      have hsplit : rexp (-lam * (1 + ε)) = rexp (-lam * ε) * rexp (-lam) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, mul_assoc]
      calc rexp (-lam * ε) * (rexp (-lam) * (√(1 - 2 * lam))⁻¹)
          ≤ rexp (-lam * ε) * rexp (4 * lam ^ 2) :=
            mul_le_mul_of_nonneg_left (exp_sub_lam_mul_inv_sqrt_le hlam_abs) (Real.exp_pos _).le
        _ = rexp (-(ε ^ 2 / 16)) := by rw [← Real.exp_add]; congr 1; simp only [lam]; ring
    calc (rexp (-lam * (1 + ε)) * (√(1 - 2 * lam))⁻¹) ^ d
        ≤ (rexp (-(ε ^ 2 / 16))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = rexp (-(d : ℝ) * ε ^ 2 / 16) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hlower : (GaussianComparison.Gauss.gaussPi d).real
      {y : Fin d → ℝ | ∑ k : Fin d, y k ^ 2 < (1 - ε) * d} ≤
      rexp (-(d : ℝ) * ε ^ 2 / 16) := by
    set lam : ℝ := -(ε / 8)
    have hlam_neg : lam < 0 := by simp only [lam]; linarith
    have hlam_abs : |lam| ≤ 1 / 4 := by rw [abs_of_neg hlam_neg]; simp only [lam]; linarith
    have hlam_lt : lam < 1 / 2 := by linarith
    have hs : {y : Fin d → ℝ | ∑ k : Fin d, y k ^ 2 < (1 - ε) * d} ⊆
        {y : Fin d → ℝ | rexp (lam * ((1 - ε) * d)) ≤ rexp (lam * ∑ k : Fin d, y k ^ 2)} :=
      fun y hy => Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (le_of_lt hy) hlam_neg.le)
    have hint := GaussianComparison.Gauss.integrable_exp_sum_sq_gaussPi d hlam_lt
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (μ := GaussianComparison.Gauss.gaussPi d) (ae_of_all _ fun _ => (Real.exp_pos _).le) hint
      (rexp (lam * ((1 - ε) * d)))
    rw [GaussianComparison.Gauss.integral_exp_sum_sq_gaussPi d hlam_lt] at hmarkov
    have h1 : (GaussianComparison.Gauss.gaussPi d).real
        {y : Fin d → ℝ | ∑ k : Fin d, y k ^ 2 < (1 - ε) * d} ≤
        ((√(1 - 2 * lam))⁻¹) ^ d / rexp (lam * ((1 - ε) * d)) := by
      calc (GaussianComparison.Gauss.gaussPi d).real _
          ≤ (GaussianComparison.Gauss.gaussPi d).real
              {y : Fin d → ℝ | rexp (lam * ((1 - ε) * d)) ≤ rexp (lam * ∑ k : Fin d, y k ^ 2)} :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hs)
        _ ≤ _ := by rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmarkov
    refine h1.trans ?_
    have hpow : ((√(1 - 2 * lam))⁻¹) ^ d / rexp (lam * ((1 - ε) * d)) =
        (rexp (-lam * (1 - ε)) * (√(1 - 2 * lam))⁻¹) ^ d := by
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm, mul_pow, ← Real.exp_natCast_mul]
      congr 1; congr 1; ring
    rw [hpow]
    have hbase : rexp (-lam * (1 - ε)) * (√(1 - 2 * lam))⁻¹ ≤ rexp (-(ε ^ 2 / 16)) := by
      have hsplit : rexp (-lam * (1 - ε)) = rexp (lam * ε) * rexp (-lam) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, mul_assoc]
      calc rexp (lam * ε) * (rexp (-lam) * (√(1 - 2 * lam))⁻¹)
          ≤ rexp (lam * ε) * rexp (4 * lam ^ 2) :=
            mul_le_mul_of_nonneg_left (exp_sub_lam_mul_inv_sqrt_le hlam_abs) (Real.exp_pos _).le
        _ = rexp (-(ε ^ 2 / 16)) := by rw [← Real.exp_add]; congr 1; simp only [lam]; ring
    calc (rexp (-lam * (1 - ε)) * (√(1 - 2 * lam))⁻¹) ^ d
        ≤ (rexp (-(ε ^ 2 / 16))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = rexp (-(d : ℝ) * ε ^ 2 / 16) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hunion : (GaussianComparison.Gauss.gaussPi d).real
      {y : Fin d → ℝ | ε * d < |∑ k : Fin d, y k ^ 2 - d|} ≤
      (GaussianComparison.Gauss.gaussPi d).real {y : Fin d → ℝ | (1 + ε) * d < ∑ k : Fin d, y k ^ 2} +
      (GaussianComparison.Gauss.gaussPi d).real {y : Fin d → ℝ | ∑ k : Fin d, y k ^ 2 < (1 - ε) * d} :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (measureReal_union_le _ _)
  linarith

private lemma map_diff_gaussianReal {σ : ℝ} (hσ : 0 < σ) :
    Measure.map (fun p : ℝ × ℝ => (p.1 - p.2) / (√2 * σ))
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))) =
      gaussianReal 0 1 := by
  set c : ℝ := (√2 * σ)⁻¹
  have hfun : (fun p : ℝ × ℝ => (p.1 - p.2) / (√2 * σ)) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (fun x => c * x) (fun x => (-c) * x) := by
    ext ⟨a, b⟩; simp only [Function.comp_apply, Prod.map_apply, c]; ring
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  change (Measure.map (fun x => c * x) (gaussianReal 0 (Real.toNNReal (σ ^ 2)))) ∗
      (Measure.map (fun x => (-c) * x) (gaussianReal 0 (Real.toNNReal (σ ^ 2)))) = gaussianReal 0 1
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  simp only [mul_zero, add_zero]
  congr 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ (sq_nonneg _)]
  have hsq : (√2 * σ) ^ 2 = 2 * σ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hne : (2 : ℝ) * σ ^ 2 ≠ 0 := by positivity
  simp only [c, neg_sq, inv_pow, hsq, NNReal.coe_mk]
  field_simp [hne, hσ.ne']
  ring

private lemma measurePreserving_zipPi (ν : Measure ℝ) [IsProbabilityMeasure ν] (d : ℕ) :
    MeasurePreserving (fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun k : Fin d => (p.1 k, p.2 k))
      ((Measure.pi fun _ : Fin d => ν).prod (Measure.pi fun _ : Fin d => ν))
      (Measure.pi fun _ : Fin d => ν.prod ν) := by
  refine ⟨by fun_prop, ?_⟩
  symm
  induction d with
  | zero =>
    refine Measure.pi_eq fun s hs => ?_
    have : (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) => fun k : Fin 0 => (p.1 k, p.2 k)) ⁻¹'
        Set.univ.pi s = Set.univ := by ext p; simp
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), this, measure_univ,
      Fin.prod_univ_zero]
  | succ d ih =>
    refine Measure.pi_eq fun s hs => ?_
    have hsucc := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => ν) 0
    have hprod_succ := hsucc.prod hsucc
    have hswap : MeasurePreserving
        (fun q : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        ((ν.prod (Measure.pi fun _ : Fin d => ν)).prod (ν.prod (Measure.pi fun _ : Fin d => ν)))
        ((ν.prod ν).prod ((Measure.pi fun _ : Fin d => ν).prod (Measure.pi fun _ : Fin d => ν))) := by
      refine ⟨by fun_prop, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
      rw [Measure.prod_apply ((hs.prod ht).preimage (by fun_prop))]
      have hinner : ∀ x : ℝ × (Fin d → ℝ),
          (ν.prod (Measure.pi fun _ : Fin d => ν))
            (Prod.mk x ⁻¹' ((fun q : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) =>
              ((q.1.1, q.2.1), (q.1.2, q.2.2))) ⁻¹' (s ×ˢ t))) =
          ν (Prod.mk x.1 ⁻¹' s) * (Measure.pi fun _ : Fin d => ν) (Prod.mk x.2 ⁻¹' t) := by
        intro x
        have hset : Prod.mk x ⁻¹' ((fun q : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) =>
            ((q.1.1, q.2.1), (q.1.2, q.2.2))) ⁻¹' (s ×ˢ t)) =
            (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := rfl
        rw [hset, Measure.prod_prod]
      simp_rw [hinner]
      rw [lintegral_prod_mul (f := fun a : ℝ => ν (Prod.mk a ⁻¹' s))
        (g := fun u : Fin d → ℝ => (Measure.pi fun _ : Fin d => ν) (Prod.mk u ⁻¹' t))
        (measurable_measure_prodMk_left hs).aemeasurable
        (measurable_measure_prodMk_left ht).aemeasurable]
      rw [Measure.prod_apply hs, Measure.prod_apply ht]
    have hcomp := hswap.comp hprod_succ
    have hpre : ((fun q : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘
        Prod.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)) ⁻¹'
        (s 0 ×ˢ ((fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun k : Fin d => (p.1 k, p.2 k)) ⁻¹'
          Set.univ.pi (fun k : Fin d => s k.succ))) =
        (fun p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) =>
          fun k : Fin (d + 1) => (p.1 k, p.2 k)) ⁻¹' Set.univ.pi s := by
      ext ⟨x0, x1⟩
      simp only [Set.mem_preimage, Function.comp_apply, Prod.map_apply, Set.mem_prod,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Set.mem_univ_pi, Fin.forall_fin_succ, Fin.removeNth, Fin.succAbove_zero]
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), ← hpre,
      hcomp.measure_preimage
        ((hs 0).prod ((MeasurableSet.univ_pi fun k : Fin d => hs k.succ).preimage (by fun_prop))).nullMeasurableSet,
      Measure.prod_prod, ← Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi fun k : Fin d => hs k.succ),
      ← ih, Measure.pi_pi, Fin.prod_univ_succ]

lemma measurePreserving_diffMap {σ : ℝ} (hσ : 0 < σ) (d : ℕ) :
    MeasurePreserving (fun x : Matrix (Fin 2) (Fin d) ℝ => fun k : Fin d => (x 0 k - x 1 k) / (√2 * σ))
      (Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (σ ^ 2)))
      (GaussianComparison.Gauss.gaussPi d) := by
  set ν := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hmp1 : MeasurePreserving (fun x : Matrix (Fin 2) (Fin d) ℝ => (x 0, x 1))
      (Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin d => ν)
      ((Measure.pi fun _ : Fin d => ν).prod (Measure.pi fun _ : Fin d => ν)) :=
    MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => Measure.pi fun _ : Fin d => ν)
  have hmp2 := measurePreserving_zipPi ν d
  have hmp3 : MeasurePreserving
      (fun p : Fin d → ℝ × ℝ => fun k : Fin d => ((p k).1 - (p k).2) / (√2 * σ))
      (Measure.pi fun _ : Fin d => ν.prod ν)
      (GaussianComparison.Gauss.gaussPi d) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_diff_gaussianReal hσ⟩
  exact (hmp3.comp hmp2).comp hmp1

/-- **`lem:gram`** (reduction to the fields, uniformly in `Q`). There is `C = C(σ, α)` such that, for all large `j`,
with probability at least `1 − n^{-2}`, `sup_Q |𝓛_n(Q) − 𝓛̃_n(Q)| ≤ C√(log n/d)`. -/
theorem lem_gram (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : GaussianComparison.Limit.Sizes α n d) :
    ∃ C > 0, ∀ᶠ j in atTop,
      1 - ((n j : ℝ) ^ 2)⁻¹ ≤ (dataLaw P.σ (n j) (d j)).real {x | ∀ Q,
        |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ C * √(log (n j) / d j)} := by
  set C0 : ℝ := 10
  have hσ2_pos : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  refine ⟨2 * P.σ ^ 2 * C0, by positivity, ?_⟩
  have hratio_bd : ∀ᶠ j in atTop, (n j : ℝ) / d j ≤ |α| + 1 := by
    have h := hS.ratio.eventually (Iio_mem_nhds (lt_add_of_le_of_pos (le_abs_self α) one_pos))
    exact h.mono fun j hj => le_of_lt hj
  have hlog_tend : Tendsto (fun j => Real.log (n j) / d j) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun j => Real.log ((|α| + 1) * d j) / d j)
      (Eventually.of_forall fun j => by
        have hn1 : (1 : ℝ) ≤ n j := Nat.one_le_cast.2 (hS.pos j).1
        exact div_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)) ?_ ?_
    · filter_upwards [hratio_bd] with j hj
      have hdpos : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.pos j).2
      have hnpos : (0 : ℝ) < n j := Nat.cast_pos.2 (hS.pos j).1
      have hle : (n j : ℝ) ≤ (|α| + 1) * d j := (div_le_iff₀ hdpos).1 hj
      exact div_le_div_of_nonneg_right (Real.log_le_log hnpos hle) hdpos.le
    · have h1 : Tendsto (fun x : ℝ => Real.log ((|α| + 1) * x) / x) atTop (𝓝 0) := by
        have hconst : Tendsto (fun x : ℝ => Real.log (|α| + 1) / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        refine ((by simpa using hconst.add hlogx : Tendsto (fun x : ℝ => Real.log (|α| + 1) / x + Real.log x / x) atTop (𝓝 0))).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.log_mul (by positivity) hx.ne', add_div]
      exact h1.comp (tendsto_natCast_atTop_atTop.comp hS.tend)
  have ht_small : ∀ᶠ j in atTop, C0 * √(Real.log (n j) / d j) ≤ 1 := by
    have hsqrt : Tendsto (fun j => C0 * √(Real.log (n j) / d j)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hlog_tend).const_mul C0
    exact (hsqrt.eventually (Iic_mem_nhds one_pos))
  filter_upwards [ht_small] with j htj
  have hn_pos : 0 < n j := (hS.pos j).1
  have hd_pos : 0 < d j := (hS.pos j).2
  by_cases hn1 : n j = 1
  · rw [hn1]; simp only [Nat.cast_one, one_pow, inv_one, sub_self]; exact ENNReal.toReal_nonneg
  have hn2 : 2 ≤ n j := by omega
  have hlog_pos : 0 < Real.log (n j) := Real.log_pos (by exact_mod_cast (by omega : 1 < n j))
  set ε : ℝ := C0 * √(Real.log (n j) / d j)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := htj
  set good : Set (Data (n j) (d j)) :=
    {x | ∀ μ : Fin (n j), |(2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2| ≤
      P.σ ^ 2 * ε}
  have hgood_meas : MeasurableSet good := by
    have : good = ⋂ μ : Fin (n j), {x : Data (n j) (d j) |
        |(2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2| ≤ P.σ ^ 2 * ε} := by
      ext x; simp [good]
    rw [this]
    refine MeasurableSet.iInter fun μ => measurableSet_le ?_ measurable_const
    fun_prop
  have hsub_good : good ⊆ {x | ∀ Q,
      |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤
        2 * P.σ ^ 2 * C0 * √(Real.log (n j) / d j)} := by
    intro x hx Q
    have h := risk_sub_riskF_le P hn_pos (u j) (Qs j) x Q (by positivity) hx
    calc |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q|
        ≤ 2 * (P.σ ^ 2 * ε) := h
      _ = 2 * P.σ ^ 2 * C0 * √(Real.log (n j) / d j) := by simp only [ε]; ring
  have hbad_le : (dataLaw P.σ (n j) (d j)).real goodᶜ ≤ ((n j : ℝ) ^ 2)⁻¹ := by
    have hcompl : goodᶜ = ⋃ μ : Fin (n j), {x : Data (n j) (d j) |
        P.σ ^ 2 * ε < |(2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2|} := by
      ext x; simp [good]
    rw [hcompl]
    have hunion : (dataLaw P.σ (n j) (d j)).real (⋃ μ : Fin (n j), {x : Data (n j) (d j) |
        P.σ ^ 2 * ε < |(2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2|}) ≤
        ∑ μ : Fin (n j), (dataLaw P.σ (n j) (d j)).real {x : Data (n j) (d j) |
          P.σ ^ 2 * ε < |(2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2|} :=
      measureReal_iUnion_fintype_le _
    refine hunion.trans ?_
    have hterm : ∀ μ : Fin (n j),
        (dataLaw P.σ (n j) (d j)).real {x : Data (n j) (d j) |
          P.σ ^ 2 * ε < |(2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2|} ≤
        2 * rexp (-(d j : ℝ) * ε ^ 2 / 16) := by
      intro μ
      have hmp_eval := MeasureTheory.measurePreserving_eval
        (fun _ : Fin (n j) => Measure.pi fun _ : Fin 2 =>
          Measure.pi fun _ : Fin (d j) => gaussianReal 0 (Real.toNNReal (P.σ ^ 2))) μ
      have hmp : MeasurePreserving
          (fun x : Data (n j) (d j) => fun k : Fin (d j) => (x μ 0 k - x μ 1 k) / (√2 * P.σ))
          (dataLaw P.σ (n j) (d j)) (GaussianComparison.Gauss.gaussPi (d j)) :=
        (measurePreserving_diffMap P.hσ (d j)).comp hmp_eval
      have hpre : (fun x : Data (n j) (d j) => fun k : Fin (d j) =>
          (x μ 0 k - x μ 1 k) / (√2 * P.σ)) ⁻¹'
          {y : Fin (d j) → ℝ | ε * d j < |∑ k : Fin (d j), y k ^ 2 - d j|} =
          {x : Data (n j) (d j) |
            P.σ ^ 2 * ε < |(2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2|} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hd' : (0 : ℝ) < d j := Nat.cast_pos.2 hd_pos
        have hsum : ∑ k : Fin (d j), ((x μ 0 k - x μ 1 k) / (√2 * P.σ)) ^ 2 =
            (2 * P.σ ^ 2)⁻¹ * ∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]
        rw [hsum]
        have heq : (2 * d j : ℝ)⁻¹ * (∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2) - P.σ ^ 2 =
            P.σ ^ 2 / d j * ((2 * P.σ ^ 2)⁻¹ * ∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2 - d j) := by
          field_simp [hd'.ne', P.hσ.ne']
        rw [heq, abs_mul, abs_of_pos (div_pos hσ2_pos hd')]
        constructor <;> intro h
        · calc P.σ ^ 2 * ε = P.σ ^ 2 / d j * (ε * d j) := by field_simp [hd'.ne']
            _ < _ := mul_lt_mul_of_pos_left h (div_pos hσ2_pos hd')
        · have h' : P.σ ^ 2 / d j * (ε * d j) <
              P.σ ^ 2 / d j * |(2 * P.σ ^ 2)⁻¹ * ∑ k : Fin (d j), (x μ 0 k - x μ 1 k) ^ 2 - d j| := by
            convert h using 1; field_simp [hd'.ne']
          exact lt_of_mul_lt_mul_left h' (div_pos hσ2_pos hd').le
      have hmeas_set : MeasurableSet {y : Fin (d j) → ℝ | ε * d j < |∑ k : Fin (d j), y k ^ 2 - d j|} :=
        measurableSet_lt measurable_const (by fun_prop)
      rw [← hpre, Measure.real, hmp.measure_preimage hmeas_set.nullMeasurableSet]
      exact chisq_two_sided_tail (d j) hε_pos hε_le1
    calc ∑ μ : Fin (n j), _
        ≤ ∑ _μ : Fin (n j), (2 * rexp (-(d j : ℝ) * ε ^ 2 / 16)) := Finset.sum_le_sum fun μ _ => hterm μ
      _ = (n j : ℝ) * (2 * rexp (-(d j : ℝ) * ε ^ 2 / 16)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((n j : ℝ) ^ 2)⁻¹ := by
          have hd' : (0 : ℝ) < d j := Nat.cast_pos.2 hd_pos
          have hn' : (0 : ℝ) < n j := Nat.cast_pos.2 hn_pos
          have hεsq : (d j : ℝ) * ε ^ 2 / 16 = (25 / 4 : ℝ) * Real.log (n j) := by
            simp only [ε, C0]
            rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hd'.le)]
            field_simp [hd'.ne']; ring
          have hexp : rexp (-(d j : ℝ) * ε ^ 2 / 16) ≤ ((n j : ℝ) ^ 4)⁻¹ := by
            rw [show -(d j : ℝ) * ε ^ 2 / 16 = -((d j : ℝ) * ε ^ 2 / 16) by ring, hεsq]
            have hle : -((25 / 4 : ℝ) * Real.log (n j)) ≤ -(4 * Real.log (n j)) := by nlinarith
            calc rexp (-((25 / 4 : ℝ) * Real.log (n j)))
                ≤ rexp (-(4 * Real.log (n j))) := Real.exp_le_exp.2 hle
              _ = ((n j : ℝ) ^ 4)⁻¹ := by
                  rw [Real.exp_neg, show (4 : ℝ) * Real.log (n j) = Real.log ((n j : ℝ) ^ 4) by
                    rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn' 4)]
          have hn2' : (2 : ℝ) ≤ n j := Nat.cast_le.2 hn2
          calc (n j : ℝ) * (2 * rexp (-(d j : ℝ) * ε ^ 2 / 16))
              ≤ (n j : ℝ) * (2 * ((n j : ℝ) ^ 4)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) hn'.le
            _ ≤ ((n j : ℝ) ^ 2)⁻¹ := by
                have hrew : (n j : ℝ) * (2 * ((n j : ℝ) ^ 4)⁻¹) = 2 / (n j : ℝ) ^ 3 := by
                  field_simp [hn'.ne']
                rw [hrew, inv_eq_one_div, div_le_div_iff₀ (pow_pos hn' 3) (pow_pos hn' 2)]
                nlinarith [sq_nonneg ((n j : ℝ) - 2)]
  have hgood_prob : 1 - ((n j : ℝ) ^ 2)⁻¹ ≤ (dataLaw P.σ (n j) (d j)).real good := by
    have hcompl_eq : (dataLaw P.σ (n j) (d j)).real goodᶜ = 1 - (dataLaw P.σ (n j) (d j)).real good := by
      rw [probReal_compl_eq_one_sub hgood_meas]
    linarith
  exact hgood_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_good))

end GaussianComparison.Attention
