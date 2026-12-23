/-
Paper IV, `sec:ub`: jumps of the unsmoothed proximal map (`lem:jump`) and the failure of two-time convergence for a
recursion with any schedule `τ_t, a_t → τ` (`prop:noconv`, `cor:noconv`).

**Status: proved (`lem_jump_a`–`d`, `prop_noconv_a`–`b`, `cor_noconv`), zero `sorry`.**

Formulation.
* `aMax = ½ − ω + (ω/2)(A₁₁ + A₂₂)`; the paper's condition `Λ < σ² a_max` (equivalently `τ > 1/(2σ² a_max)`).
* `minSet P Λ h*` is the set of minimisers of `h ↦ g(h,h*) + Λ|h|²` (the proximal objective at `w = 0`).
* `lem:jump`(c) is stated in the `w`-plane with a unit vector `e`, its rotation `e⊥ = (−e₂, e₁)`, and a graph
  `x_e = f(x_⊥)`; "every minimiser" is `IsMinOn (proxObj P Λ w (hstar P z)) univ h`.
* `prop:noconv` (a) is `¬ TwoTimeConv` for every schedule `τ_t, a_t → τ`, plus `v_t > 0` (`vRes`); (b) is the
  stationary constant-step case (`IsSE` at every horizon, `sSched`, `τ_t = τ`, `a_0` free, `a_t = τ` for `t ≥ 1`;
  `D_t = 2(Q − K_{t,t−1})`).
* `cor:noconv` is `¬ HypConv` when every optimal `Λ` is below `σ² a_max`.
-/
import FrozenCGMT.Attention.Limit
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

/-- `a_max = ½ − ω + (ω/2)(A₁₁ + A₂₂)`. -/
def aMax (P : Params) : ℝ := 1 / 2 - P.ω + P.ω / 2 * (P.A 0 0 + P.A 1 1)

/-- The minimisers of `h ↦ g(h,h*) + Λ|h|²`. -/
def minSet (P : Params) (Λ : ℝ) (hs : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {h | IsMinOn (fun h' => gLoss P h' hs + Λ * ∑ l, h' l ^ 2) Set.univ h}

/-- `⟨h, e⟩` on `ℝ²`. -/
def dot2 (h e : Fin 2 → ℝ) : ℝ := ∑ l, h l * e l

/-- The rotation `e⊥ = (−e₂, e₁)`. -/
def perp2 (e : Fin 2 → ℝ) : Fin 2 → ℝ := ![-e 1, e 0]

private lemma logit_strictMono : StrictMono logit := by
  intro a b hab
  unfold logit
  have h1 : 0 < 1 + rexp (-b) := add_pos one_pos (Real.exp_pos _)
  have h2 : 1 + rexp (-b) < 1 + rexp (-a) := by linarith [Real.exp_lt_exp.2 (neg_lt_neg hab)]
  exact div_lt_div_of_pos_left one_pos h1 h2

private lemma minSet_nonempty (P : Params) {Λ : ℝ} (hΛ : 0 < Λ) (hs : Fin 2 → ℝ) :
    (minSet P Λ hs).Nonempty := by
  let F : (Fin 2 → ℝ) → ℝ := fun h => gLoss P h hs + Λ * ∑ l, h l ^ 2
  have hF_cont : Continuous F :=
    ((continuous_gLoss P).comp (continuous_id.prodMk continuous_const)).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ => (continuous_apply l).pow 2))
  set R : ℝ := √(2 * P.σ ^ 2 / Λ) + 1
  have hR_pos : 0 < R := by have := sq_pos_of_pos P.hσ; positivity
  have hcomp : IsCompact (Metric.closedBall (0 : Fin 2 → ℝ) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : Fin 2 → ℝ) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨h0, _, hh0⟩ := hcomp.exists_isMinOn hne hF_cont.continuousOn
  refine ⟨h0, fun h _ => ?_⟩
  by_cases hmem : h ∈ Metric.closedBall (0 : Fin 2 → ℝ) R
  · exact hh0 hmem
  · have hnorm : R < ‖h‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have h0_le : F h0 ≤ F 0 := hh0 (Metric.mem_closedBall_self hR_pos.le)
    have hF0 : F 0 ≤ 2 * P.σ ^ 2 := by
      simp only [F, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero]
      exact gLoss_le P 0 hs
    have hnorm_sq : 2 * P.σ ^ 2 / Λ < ∑ l : Fin 2, h l ^ 2 := by
      have hex : ∃ l : Fin 2, R < |h l| := by
        by_contra hall; push Not at hall
        have : ‖h‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_pos.le).2 fun l => by
          simpa [Real.norm_eq_abs] using hall l
        linarith
      obtain ⟨l, hl⟩ := hex
      have hsq1 : R ^ 2 < h l ^ 2 := by
        rw [← sq_abs (h l)]; exact sq_lt_sq' (by linarith) hl
      have hsq2 : 2 * P.σ ^ 2 / Λ < R ^ 2 := by
        have h1 : √(2 * P.σ ^ 2 / Λ) < R := by simp only [R]; linarith
        have h2 : (√(2 * P.σ ^ 2 / Λ)) ^ 2 < R ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * P.σ ^ 2 / Λ)]) h1
        rwa [Real.sq_sqrt (by have := sq_pos_of_pos P.hσ; positivity)] at h2
      have hsq3 : h l ^ 2 ≤ ∑ i : Fin 2, h i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (h i)) (Finset.mem_univ l)
      linarith
    have hFh : 2 * P.σ ^ 2 < F h := by
      have h1 : 2 * P.σ ^ 2 < Λ * ∑ l : Fin 2, h l ^ 2 := by
        have := (div_lt_iff₀ hΛ).1 hnorm_sq; linarith [mul_comm Λ (∑ l : Fin 2, h l ^ 2)]
      have h2 := gLoss_nonneg P h hs
      simp only [F]; linarith
    exact le_of_lt (lt_of_le_of_lt (h0_le.trans hF0) hFh)

private def psiT (P : Params) (Λ : ℝ) (T : Fin 2 → ℝ) : ℝ :=
  sInf (Set.range fun h : Fin 2 → ℝ =>
    -2 * P.σ ^ 2 * (T 0 * s1 h + T 1 * s2 h) + P.σ ^ 2 * (s1 h ^ 2 + s2 h ^ 2) + Λ * ∑ l, h l ^ 2)

private lemma psiT_bddBelow (P : Params) {Λ : ℝ} (hΛ : 0 < Λ) (T : Fin 2 → ℝ) :
    BddBelow (Set.range fun h : Fin 2 → ℝ =>
      -2 * P.σ ^ 2 * (T 0 * s1 h + T 1 * s2 h) + P.σ ^ 2 * (s1 h ^ 2 + s2 h ^ 2) + Λ * ∑ l, h l ^ 2) := by
  refine ⟨-(P.σ ^ 2 * (T 0 ^ 2 + T 1 ^ 2)), ?_⟩
  rintro _ ⟨h, rfl⟩
  have h1 : P.σ ^ 2 * ((T 0 - s1 h) ^ 2 + (T 1 - s2 h) ^ 2) + Λ * ∑ l, h l ^ 2 ≥ 0 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (mul_nonneg hΛ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  nlinarith

private lemma psiT_lipschitz (P : Params) {Λ : ℝ} (hΛ : 0 < Λ) :
    LipschitzWith (Real.toNNReal (4 * P.σ ^ 2)) (psiT P Λ) := by
  have h4 : 0 ≤ 4 * P.σ ^ 2 := by positivity
  rw [lipschitzWith_iff_dist_le_mul]
  intro T T'
  rw [Real.coe_toNNReal _ h4, Real.dist_eq, dist_eq_norm]
  have hstep : ∀ A B : Fin 2 → ℝ, psiT P Λ A - psiT P Λ B ≤ 4 * P.σ ^ 2 * ‖A - B‖ := by
    intro A B
    have hle : psiT P Λ A ≤ psiT P Λ B + 4 * P.σ ^ 2 * ‖A - B‖ := by
      have hsub : psiT P Λ A - 4 * P.σ ^ 2 * ‖A - B‖ ≤ psiT P Λ B := by
        refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
        rintro _ ⟨h, rfl⟩
        have hA : psiT P Λ A ≤ -2 * P.σ ^ 2 * (A 0 * s1 h + A 1 * s2 h) +
            P.σ ^ 2 * (s1 h ^ 2 + s2 h ^ 2) + Λ * ∑ l, h l ^ 2 :=
          csInf_le (psiT_bddBelow P hΛ A) ⟨h, rfl⟩
        have hs1 : |s1 h| ≤ 1 := by
          unfold s1 logit
          rw [abs_of_pos (by positivity)]
          exact (div_le_one (add_pos one_pos (Real.exp_pos _))).2 (by linarith [Real.exp_pos (-(h 0 * (h 0 - h 1)))])
        have hs2 : |s2 h| ≤ 1 := by
          unfold s2 logit
          rw [abs_of_pos (by positivity)]
          exact (div_le_one (add_pos one_pos (Real.exp_pos _))).2 (by linarith [Real.exp_pos (-(h 1 * (h 1 - h 0)))])
        have h0 : |A 0 - B 0| ≤ ‖A - B‖ := norm_le_pi_norm (A - B) 0
        have h1 : |A 1 - B 1| ≤ ‖A - B‖ := norm_le_pi_norm (A - B) 1
        have hdiff : |-2 * P.σ ^ 2 * (A 0 * s1 h + A 1 * s2 h) -
            (-2 * P.σ ^ 2 * (B 0 * s1 h + B 1 * s2 h))| ≤ 4 * P.σ ^ 2 * ‖A - B‖ := by
          have heq : -2 * P.σ ^ 2 * (A 0 * s1 h + A 1 * s2 h) - (-2 * P.σ ^ 2 * (B 0 * s1 h + B 1 * s2 h)) =
              -(2 * P.σ ^ 2) * ((A 0 - B 0) * s1 h + (A 1 - B 1) * s2 h) := by ring
          rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * P.σ ^ 2)]
          have htri : |(A 0 - B 0) * s1 h + (A 1 - B 1) * s2 h| ≤ 2 * ‖A - B‖ := by
            calc |(A 0 - B 0) * s1 h + (A 1 - B 1) * s2 h|
                ≤ |(A 0 - B 0) * s1 h| + |(A 1 - B 1) * s2 h| := abs_add_le _ _
              _ = |A 0 - B 0| * |s1 h| + |A 1 - B 1| * |s2 h| := by rw [abs_mul, abs_mul]
              _ ≤ ‖A - B‖ * 1 + ‖A - B‖ * 1 :=
                  add_le_add (mul_le_mul h0 hs1 (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul h1 hs2 (abs_nonneg _) (norm_nonneg _))
              _ = 2 * ‖A - B‖ := by ring
          nlinarith [sq_nonneg P.σ]
        have hdiff_le : -2 * P.σ ^ 2 * (A 0 * s1 h + A 1 * s2 h) -
            (-2 * P.σ ^ 2 * (B 0 * s1 h + B 1 * s2 h)) ≤ 4 * P.σ ^ 2 * ‖A - B‖ :=
          (abs_le.1 hdiff).2
        dsimp only
        linarith
      linarith
    linarith
  exact abs_le.2 ⟨by have := hstep T' T; rw [norm_sub_rev] at this; linarith, hstep T T'⟩

private lemma diag_measure_zero : (volume : Measure (Fin 2 → ℝ)) {h | h 0 = h 1} = 0 := by
  let S : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {h | h 0 = h 1}
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; linarith
      zero_mem' := by simp
      smul_mem' := fun c _ hx => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx] }
  have hne : S ≠ ⊤ := by
    intro h
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ S := by rw [h]; trivial
    simp [S] at hmem
  exact MeasureTheory.Measure.addHaar_submodule volume S hne

private lemma diff_log_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => Real.log (f y)) x :=
  (Real.differentiableAt_log hx).comp x hf

private lemma diff_sqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => √(f y)) x :=
  (Real.hasDerivAt_sqrt hx).differentiableAt.comp x hf

private lemma diff_div_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  have h1 : DifferentiableAt ℝ (fun y => (g y)⁻¹) x := (differentiableAt_inv hx).comp x hg
  simpa only [div_eq_mul_inv] using hf.fun_mul h1

private noncomputable def invT (P : Params) (T : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let u0 := (T 0 - P.ω * P.A 0 0) / (1 - P.ω)
  let u1 := (T 1 - P.ω * P.A 1 1) / (1 - P.ω)
  let φ0 := Real.log (u0 / (1 - u0))
  let φ1 := Real.log (u1 / (1 - u1))
  ![φ0 / √(φ0 + φ1), -φ1 / √(φ0 + φ1)]

private lemma differentiableOn_invT (P : Params) :
    DifferentiableOn ℝ (invT P)
      {T : Fin 2 → ℝ |
        let u0 := (T 0 - P.ω * P.A 0 0) / (1 - P.ω)
        let u1 := (T 1 - P.ω * P.A 1 1) / (1 - P.ω)
        0 < u0 ∧ u0 < 1 ∧ 0 < u1 ∧ u1 < 1 ∧
        0 < Real.log (u0 / (1 - u0)) + Real.log (u1 / (1 - u1))} := by
  intro T hT
  have hu0_d : DifferentiableAt ℝ (fun T : Fin 2 → ℝ => (T 0 - P.ω * P.A 0 0) / (1 - P.ω)) T := by
    fun_prop
  have hu1_d : DifferentiableAt ℝ (fun T : Fin 2 → ℝ => (T 1 - P.ω * P.A 1 1) / (1 - P.ω)) T := by
    fun_prop
  have h1u0_ne : 1 - (T 0 - P.ω * P.A 0 0) / (1 - P.ω) ≠ 0 := by linarith [hT.2.1]
  have h1u1_ne : 1 - (T 1 - P.ω * P.A 1 1) / (1 - P.ω) ≠ 0 := by linarith [hT.2.2.2.1]
  have hq0_ne : ((T 0 - P.ω * P.A 0 0) / (1 - P.ω)) / (1 - (T 0 - P.ω * P.A 0 0) / (1 - P.ω)) ≠ 0 :=
    (div_pos hT.1 (by linarith [hT.2.1])).ne'
  have hq1_ne : ((T 1 - P.ω * P.A 1 1) / (1 - P.ω)) / (1 - (T 1 - P.ω * P.A 1 1) / (1 - P.ω)) ≠ 0 :=
    (div_pos hT.2.2.1 (by linarith [hT.2.2.2.1])).ne'
  have h1c : DifferentiableAt ℝ (fun _ : Fin 2 → ℝ => (1 : ℝ)) T := differentiableAt_const (1 : ℝ)
  have hq0_d : DifferentiableAt ℝ (fun T : Fin 2 → ℝ =>
      ((T 0 - P.ω * P.A 0 0) / (1 - P.ω)) / (1 - (T 0 - P.ω * P.A 0 0) / (1 - P.ω))) T :=
    diff_div_comp hu0_d (h1c.fun_sub hu0_d) h1u0_ne
  have hq1_d : DifferentiableAt ℝ (fun T : Fin 2 → ℝ =>
      ((T 1 - P.ω * P.A 1 1) / (1 - P.ω)) / (1 - (T 1 - P.ω * P.A 1 1) / (1 - P.ω))) T :=
    diff_div_comp hu1_d (h1c.fun_sub hu1_d) h1u1_ne
  have hφ0_d := diff_log_comp hq0_d hq0_ne
  have hφ1_d := diff_log_comp hq1_d hq1_ne
  have hsum_pos : 0 < Real.log (((T 0 - P.ω * P.A 0 0) / (1 - P.ω)) / (1 - (T 0 - P.ω * P.A 0 0) / (1 - P.ω))) +
      Real.log (((T 1 - P.ω * P.A 1 1) / (1 - P.ω)) / (1 - (T 1 - P.ω * P.A 1 1) / (1 - P.ω))) :=
    hT.2.2.2.2
  have hsq_d := diff_sqrt_comp (hφ0_d.fun_add hφ1_d) hsum_pos.ne'
  have hsq_ne : √(Real.log (((T 0 - P.ω * P.A 0 0) / (1 - P.ω)) / (1 - (T 0 - P.ω * P.A 0 0) / (1 - P.ω))) +
      Real.log (((T 1 - P.ω * P.A 1 1) / (1 - P.ω)) / (1 - (T 1 - P.ω * P.A 1 1) / (1 - P.ω)))) ≠ 0 :=
    (Real.sqrt_pos.2 hsum_pos).ne'
  have hΨ_at : DifferentiableAt ℝ (invT P) T := by
    rw [differentiableAt_pi]
    intro l; fin_cases l
    · exact diff_div_comp hφ0_d hsq_d hsq_ne
    · exact diff_div_comp hφ1_d.fun_neg hsq_d hsq_ne
  exact hΨ_at.differentiableWithinAt

/-- **`lem:jump`** (a): for Lebesgue-a.e. `h*` (assuming `ω < 1`), the minimiser set at `w = 0` is `{0}` or a pair
`{h₀, −h₀}`, `h₀ ≠ 0`. -/
theorem lem_jump_a (P : Params) (hω1 : P.ω < 1) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∀ᵐ hs ∂(volume : Measure (Fin 2 → ℝ)),
      minSet P Λ hs = {0} ∨ ∃ h0 : Fin 2 → ℝ, h0 ≠ 0 ∧ minSet P Λ hs = {h0, -h0} := by
  have hσ2 : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  -- Step 1: `psiT P Λ` is differentiable a.e. by Rademacher's theorem
  have hdiff_ae : ∀ᵐ T ∂(volume : Measure (Fin 2 → ℝ)), DifferentiableAt ℝ (psiT P Λ) T :=
    (psiT_lipschitz P hΛ).ae_differentiableAt_of_real
  -- Step 2: Pull back the null set `N = {T | ¬ DifferentiableAt ℝ (psiT P Λ) T}` under `Td : hs ↦ ![Tm 0 0, Tm 1 1]`
  set N : Set (Fin 2 → ℝ) := {T | ¬ DifferentiableAt ℝ (psiT P Λ) T}
  have hN_zero : (volume : Measure (Fin 2 → ℝ)) N = 0 := ae_iff.1 hdiff_ae
  set Td : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun hs => ![Tm P hs 0 0, Tm P hs 1 1]
  have hpre_zero : (volume : Measure (Fin 2 → ℝ)) {hs | Td hs ∈ N} = 0 := by
    have h1ω : 0 < 1 - P.ω := sub_pos.2 hω1
    let u0 : (Fin 2 → ℝ) → ℝ := fun T => (T 0 - P.ω * P.A 0 0) / (1 - P.ω)
    let u1 : (Fin 2 → ℝ) → ℝ := fun T => (T 1 - P.ω * P.A 1 1) / (1 - P.ω)
    let φ0 : (Fin 2 → ℝ) → ℝ := fun T => Real.log (u0 T / (1 - u0 T))
    let φ1 : (Fin 2 → ℝ) → ℝ := fun T => Real.log (u1 T / (1 - u1 T))
    let Ψp : (Fin 2 → ℝ) → (Fin 2 → ℝ) := invT P
    let Ψm : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun T => -invT P T
    let V : Set (Fin 2 → ℝ) := {T | 0 < u0 T ∧ u0 T < 1 ∧ 0 < u1 T ∧ u1 T < 1 ∧ 0 < φ0 T + φ1 T}
    have hΨp_diff : DifferentiableOn ℝ Ψp V := differentiableOn_invT P
    have hΨm_diff : DifferentiableOn ℝ Ψm V := hΨp_diff.neg
    have hlogit_inv : ∀ x : ℝ, Real.log (logit x / (1 - logit x)) = x := fun x => by
      have he : 0 < rexp (-x) := Real.exp_pos _
      have h1 : 1 - logit x = rexp (-x) / (1 + rexp (-x)) := by
        unfold logit; field_simp [(add_pos one_pos he).ne']; ring
      have h2 : logit x / (1 - logit x) = rexp x := by
        rw [h1]; unfold logit
        rw [div_div_div_cancel_right₀ (add_pos one_pos he).ne', Real.exp_neg, div_inv_eq_mul, one_mul]
      rw [h2, Real.log_exp]
    have hTd_u0 : ∀ hs, u0 (Td hs) = s1 hs := fun hs => by
      simp only [u0, Td, Tm, Sm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one]
      field_simp [h1ω.ne']; ring
    have hTd_u1 : ∀ hs, u1 (Td hs) = s2 hs := fun hs => by
      simp only [u1, Td, Tm, Sm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
        cons_val', cons_val_one, cons_val_fin_one]
      field_simp [h1ω.ne']; ring
    have hTd_φ0 : ∀ hs, φ0 (Td hs) = hs 0 * (hs 0 - hs 1) := fun hs => by
      simp only [φ0, hTd_u0, s1, hlogit_inv]
    have hTd_φ1 : ∀ hs, φ1 (Td hs) = hs 1 * (hs 1 - hs 0) := fun hs => by
      simp only [φ1, hTd_u1, s2, hlogit_inv]
    have hTd_sum : ∀ hs, φ0 (Td hs) + φ1 (Td hs) = (hs 0 - hs 1) ^ 2 := fun hs => by
      rw [hTd_φ0, hTd_φ1]; ring
    have hTd_memV : ∀ hs, hs 0 ≠ hs 1 → Td hs ∈ V := fun hs hne => by
      have hs1_pos : 0 < s1 hs := by unfold s1 logit; positivity
      have hs1_lt : s1 hs < 1 := by
        unfold s1 logit; rw [div_lt_one (add_pos one_pos (Real.exp_pos _))]; linarith [Real.exp_pos (-(hs 0 * (hs 0 - hs 1)))]
      have hs2_pos : 0 < s2 hs := by unfold s2 logit; positivity
      have hs2_lt : s2 hs < 1 := by
        unfold s2 logit; rw [div_lt_one (add_pos one_pos (Real.exp_pos _))]; linarith [Real.exp_pos (-(hs 1 * (hs 1 - hs 0)))]
      refine ⟨by rwa [hTd_u0], by rwa [hTd_u0], by rwa [hTd_u1], by rwa [hTd_u1], ?_⟩
      rw [hTd_sum]; exact sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    have hinv_pos : ∀ hs, hs 1 < hs 0 → Ψp (Td hs) = hs := fun hs hlt => by
      have hpos : 0 < hs 0 - hs 1 := sub_pos.2 hlt
      ext l; fin_cases l
      · change φ0 (Td hs) / √(φ0 (Td hs) + φ1 (Td hs)) = hs 0
        rw [hTd_sum, hTd_φ0, Real.sqrt_sq hpos.le]
        field_simp [hpos.ne']
      · change -φ1 (Td hs) / √(φ0 (Td hs) + φ1 (Td hs)) = hs 1
        rw [hTd_sum, hTd_φ1, Real.sqrt_sq hpos.le]
        field_simp [hpos.ne']; ring
    have hinv_neg : ∀ hs, hs 0 < hs 1 → Ψm (Td hs) = hs := fun hs hlt => by
      have hpos : 0 < hs 1 - hs 0 := sub_pos.2 hlt
      have hsq : √((hs 0 - hs 1) ^ 2) = hs 1 - hs 0 := by
        rw [show (hs 0 - hs 1) ^ 2 = (hs 1 - hs 0) ^ 2 by ring, Real.sqrt_sq hpos.le]
      ext l; fin_cases l
      · change -(φ0 (Td hs) / √(φ0 (Td hs) + φ1 (Td hs))) = hs 0
        rw [hTd_sum, hTd_φ0, hsq]
        field_simp [hpos.ne']; ring
      · change -(-φ1 (Td hs) / √(φ0 (Td hs) + φ1 (Td hs))) = hs 1
        rw [hTd_sum, hTd_φ1, hsq]
        field_simp [hpos.ne']
    have hsub : {hs : Fin 2 → ℝ | Td hs ∈ N} ⊆
        {hs | hs 0 = hs 1} ∪ (Ψp '' (N ∩ V)) ∪ (Ψm '' (N ∩ V)) := by
      intro hs hhs
      rcases lt_trichotomy (hs 0) (hs 1) with hlt | heq | hgt
      · exact Or.inr ⟨Td hs, ⟨hhs, hTd_memV hs hlt.ne⟩, hinv_neg hs hlt⟩
      · exact Or.inl (Or.inl heq)
      · exact Or.inl (Or.inr ⟨Td hs, ⟨hhs, hTd_memV hs hgt.ne'⟩, hinv_pos hs hgt⟩)
    have hNV_zero : (volume : Measure (Fin 2 → ℝ)) (N ∩ V) = 0 :=
      measure_mono_null Set.inter_subset_left hN_zero
    have hIm1 : (volume : Measure (Fin 2 → ℝ)) (Ψp '' (N ∩ V)) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        (μ := (volume : Measure (Fin 2 → ℝ))) (hΨp_diff.mono Set.inter_subset_right) hNV_zero
    have hIm2 : (volume : Measure (Fin 2 → ℝ)) (Ψm '' (N ∩ V)) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        (μ := (volume : Measure (Fin 2 → ℝ))) (hΨm_diff.mono Set.inter_subset_right) hNV_zero
    exact measure_mono_null hsub (by
      rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨⟨diag_measure_zero, hIm1⟩, hIm2⟩)
  -- Step 3: At every `hs` where `psiT P Λ` is differentiable at `Td hs`, `minSet P Λ hs` is `{0}` or `{h0, -h0}`
  rw [ae_iff]
  refine measure_mono_null ?_ hpre_zero
  intro hs hnot
  by_contra hdiff
  simp only [Set.mem_ofPred_eq, N, not_not] at hdiff
  apply hnot
  set L := fderiv ℝ (psiT P Λ) (Td hs)
  have hF_psi : ∀ h : Fin 2 → ℝ, h ∈ minSet P Λ hs →
      -2 * P.σ ^ 2 * (Td hs 0 * s1 h + Td hs 1 * s2 h) + P.σ ^ 2 * (s1 h ^ 2 + s2 h ^ 2) + Λ * ∑ l, h l ^ 2 =
        psiT P Λ (Td hs) := by
    intro h hh
    refine le_antisymm ?_ (csInf_le (psiT_bddBelow P hΛ (Td hs)) ⟨h, rfl⟩)
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨h', rfl⟩
    have hmin : gLoss P h hs + Λ * ∑ l, h l ^ 2 ≤ gLoss P h' hs + Λ * ∑ l, h' l ^ 2 := hh (Set.mem_univ h')
    simp only [gLoss, Td, cons_val_zero, cons_val_one, cons_val_fin_one] at hmin ⊢
    nlinarith
  have hSd_eq : ∀ h : Fin 2 → ℝ, h ∈ minSet P Λ hs → ∀ v : Fin 2 → ℝ,
      L v = -2 * P.σ ^ 2 * (v 0 * s1 h + v 1 * s2 h) := by
    intro h hh
    have hle_v : ∀ v : Fin 2 → ℝ, L v ≤ -2 * P.σ ^ 2 * (v 0 * s1 h + v 1 * s2 h) := by
      intro v
      have hderiv : HasDerivAt (fun t : ℝ => psiT P Λ (Td hs + t • v)) (L v) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => Td hs + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (Td hs)
        have hfd : HasFDerivAt (psiT P Λ) L (Td hs + (0 : ℝ) • v) := by
          simpa [zero_smul, add_zero] using hdiff.hasFDerivAt
        exact hfd.comp_hasDerivAt (0 : ℝ) h1
      have hslope : Tendsto (fun t : ℝ => (psiT P Λ (Td hs + t • v) - psiT P Λ (Td hs)) / t)
          (𝓝[>] 0) (𝓝 (L v)) := by
        have h := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
          (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht =>
            Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 ht).ne'))
        refine h.congr fun t => ?_
        simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
      refine le_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpsi_t : psiT P Λ (Td hs + t • v) ≤
          -2 * P.σ ^ 2 * ((Td hs 0 + t * v 0) * s1 h + (Td hs 1 + t * v 1) * s2 h) +
            P.σ ^ 2 * (s1 h ^ 2 + s2 h ^ 2) + Λ * ∑ l, h l ^ 2 := by
        have hle : psiT P Λ (Td hs + t • v) ≤
            -2 * P.σ ^ 2 * ((Td hs + t • v) 0 * s1 h + (Td hs + t • v) 1 * s2 h) +
              P.σ ^ 2 * (s1 h ^ 2 + s2 h ^ 2) + Λ * ∑ l, h l ^ 2 :=
          csInf_le (psiT_bddBelow P hΛ (Td hs + t • v)) ⟨h, rfl⟩
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hle
      have hnum : psiT P Λ (Td hs + t • v) - psiT P Λ (Td hs) ≤
          t * (-2 * P.σ ^ 2 * (v 0 * s1 h + v 1 * s2 h)) := by
        rw [← hF_psi h hh]; linarith
      exact (div_le_iff₀ ht).2 (by linarith)
    intro v
    have h1 := hle_v v
    have h2 := hle_v (-v)
    simp only [map_neg, Pi.neg_apply] at h2
    linarith
  obtain ⟨h0, hh0⟩ := minSet_nonempty P hΛ hs
  have hS_const : ∀ h ∈ minSet P Λ hs, s1 h = s1 h0 ∧ s2 h = s2 h0 := by
    intro h hh
    have h0' := hSd_eq h hh (Pi.single 0 1)
    have h0'' := hSd_eq h0 hh0 (Pi.single 0 1)
    have h1' := hSd_eq h hh (Pi.single 1 1)
    have h1'' := hSd_eq h0 hh0 (Pi.single 1 1)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), one_mul, zero_mul, add_zero, zero_add] at h0' h0'' h1' h1''
    exact ⟨by nlinarith, by nlinarith⟩
  have hphi_const : ∀ h ∈ minSet P Λ hs,
      h 0 * (h 0 - h 1) = h0 0 * (h0 0 - h0 1) ∧ h 1 * (h 1 - h 0) = h0 1 * (h0 1 - h0 0) := by
    intro h hh
    obtain ⟨hs1, hs2⟩ := hS_const h hh
    exact ⟨logit_strictMono.injective hs1, logit_strictMono.injective hs2⟩
  by_cases hdiag : h0 0 = h0 1
  · left
    ext h
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hh
      obtain ⟨hφ0, hφ1⟩ := hphi_const h hh
      have hsq : (h 0 - h 1) ^ 2 = 0 := by nlinarith [hdiag]
      have hhd : h 0 = h 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      have hs1_eq : s1 h = s1 0 := by simp [s1, hhd]
      have hs2_eq : s2 h = s2 0 := by simp [s2, hhd]
      have hg_eq : gLoss P h hs = gLoss P 0 hs := by simp [gLoss, hs1_eq, hs2_eq]
      have hle0 : gLoss P h hs + Λ * ∑ l, h l ^ 2 ≤ gLoss P 0 hs + Λ * ∑ l, ((0 : Fin 2 → ℝ) l) ^ 2 :=
        hh (Set.mem_univ 0)
      simp only [hg_eq, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero] at hle0
      have hsum0 : ∑ l : Fin 2, h l ^ 2 = 0 :=
        le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ext l
      have hlsq : h l ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (fun i _ => sq_nonneg (h i)) (Finset.mem_univ l)).trans hsum0.le) (sq_nonneg _)
      exact sq_eq_zero_iff.1 hlsq
    · rintro rfl
      have hs1_eq : s1 0 = s1 h0 := by simp [s1, hdiag]
      have hs2_eq : s2 0 = s2 h0 := by simp [s2, hdiag]
      have hg_eq : gLoss P 0 hs = gLoss P h0 hs := by simp [gLoss, hs1_eq, hs2_eq]
      intro h' _
      have hmin : gLoss P h0 hs + Λ * ∑ l, h0 l ^ 2 ≤ gLoss P h' hs + Λ * ∑ l, h' l ^ 2 :=
        hh0 (Set.mem_univ h')
      have h0le : Λ * ∑ l : Fin 2, ((0 : Fin 2 → ℝ) l) ^ 2 ≤ Λ * ∑ l : Fin 2, h0 l ^ 2 := by
        simp only [Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hΛ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [Set.mem_ofPred_eq]
      linarith
  · right
    have hh0_ne : h0 ≠ 0 := by
      intro h; apply hdiag; rw [h]; simp
    refine ⟨h0, hh0_ne, ?_⟩
    have hneg_mem : -h0 ∈ minSet P Λ hs := by
      intro h' _
      have hs1_neg : s1 (-h0) = s1 h0 := by simp [s1]; congr 1; ring
      have hs2_neg : s2 (-h0) = s2 h0 := by simp [s2]; congr 1; ring
      have hg_neg : gLoss P (-h0) hs = gLoss P h0 hs := by simp [gLoss, hs1_neg, hs2_neg]
      have hsq_neg : ∑ l : Fin 2, (-h0) l ^ 2 = ∑ l : Fin 2, h0 l ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => by simp
      have hmin : gLoss P h0 hs + Λ * ∑ l, h0 l ^ 2 ≤ gLoss P h' hs + Λ * ∑ l, h' l ^ 2 :=
        hh0 (Set.mem_univ h')
      change gLoss P (-h0) hs + Λ * ∑ l, (-h0) l ^ 2 ≤ gLoss P h' hs + Λ * ∑ l, h' l ^ 2
      rw [hg_neg, hsq_neg]
      exact hmin
    ext h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hh
      obtain ⟨hφ0, hφ1⟩ := hphi_const h hh
      have hsq : (h 0 - h 1) ^ 2 = (h0 0 - h0 1) ^ 2 := by nlinarith
      have hne0 : h0 0 - h0 1 ≠ 0 := sub_ne_zero.2 hdiag
      have hne1 : h0 1 - h0 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hdiag)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
      · left
        ext l; fin_cases l
        · change h 0 = h0 0
          refine mul_right_cancel₀ hne0 ?_
          calc h 0 * (h0 0 - h0 1) = h 0 * (h 0 - h 1) := by rw [hpos]
            _ = h0 0 * (h0 0 - h0 1) := hφ0
        · change h 1 = h0 1
          have hpos' : h 1 - h 0 = h0 1 - h0 0 := by linarith
          refine mul_right_cancel₀ hne1 ?_
          calc h 1 * (h0 1 - h0 0) = h 1 * (h 1 - h 0) := by rw [hpos']
            _ = h0 1 * (h0 1 - h0 0) := hφ1
      · right
        ext l; fin_cases l
        · change h 0 = -h0 0
          refine mul_right_cancel₀ hne0 ?_
          calc h 0 * (h0 0 - h0 1) = -(h 0 * (h 0 - h 1)) := by rw [hneg]; ring
            _ = -(h0 0 * (h0 0 - h0 1)) := by rw [hφ0]
            _ = (-h0 0) * (h0 0 - h0 1) := by ring
        · change h 1 = -h0 1
          have hneg' : h 1 - h 0 = -(h0 1 - h0 0) := by linarith
          refine mul_right_cancel₀ hne1 ?_
          calc h 1 * (h0 1 - h0 0) = -(h 1 * (h 1 - h 0)) := by rw [hneg']; ring
            _ = -(h0 1 * (h0 1 - h0 0)) := by rw [hφ1]
            _ = (-h0 1) * (h0 1 - h0 0) := by ring
    · rintro (rfl | rfl)
      · exact hh0
      · exact hneg_mem

/-- **`lem:jump`** (b): if `ω < 1` and `0 < Λ < σ² a_max`, the set of `h*` with `T₁₁ + T₂₂ > 1 + 2Λ/σ²` is open and
non-empty, and for a.e. such `h*` the minimiser set is a pair `{±h₀}` with `h₀ ≠ 0`. -/
theorem lem_jump_b (P : Params) (hω1 : P.ω < 1) {Λ : ℝ} (hΛ : 0 < Λ) (hΛm : Λ < P.σ ^ 2 * aMax P) :
    let S := {hs : Fin 2 → ℝ | 1 + 2 * Λ / P.σ ^ 2 < Tm P hs 0 0 + Tm P hs 1 1}
    IsOpen S ∧ S.Nonempty ∧
      ∀ᵐ hs ∂(volume : Measure (Fin 2 → ℝ)), hs ∈ S →
        ∃ h0 : Fin 2 → ℝ, h0 ≠ 0 ∧ minSet P Λ hs = {h0, -h0} := by
  have hσ2 : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  have hlogit_cont : Continuous logit := by
    unfold logit
    exact continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun x => ne_of_gt (add_pos one_pos (Real.exp_pos (-x)))
  have hT_cont : Continuous (fun hs : Fin 2 → ℝ => Tm P hs 0 0 + Tm P hs 1 1) := by
    have hs1 : Continuous s1 := hlogit_cont.comp ((continuous_apply 0).mul ((continuous_apply 0).sub (continuous_apply 1)))
    have hs2 : Continuous s2 := hlogit_cont.comp ((continuous_apply 1).mul ((continuous_apply 1).sub (continuous_apply 0)))
    simp only [Tm, Sm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    exact ((continuous_const.mul hs1).add continuous_const).add ((continuous_const.mul hs2).add continuous_const)
  refine ⟨isOpen_lt continuous_const hT_cont, ?_, ?_⟩
  · -- `S.Nonempty`: along `hs = ![t, -t]`, `Tm 0 0 + Tm 1 1 → 1 + 2 * aMax P > 1 + 2 * Λ / σ²`
    have hlogit_top : Tendsto logit atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => rexp (-x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun x : ℝ => 1 / (1 + rexp (-x))) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by norm_num)
      have h3 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
      rw [h3] at h2; exact h2
    have hsq_top : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := Filter.tendsto_pow_atTop two_ne_zero
    have hT_lim : Tendsto (fun t : ℝ => Tm P ![t, -t] 0 0 + Tm P ![t, -t] 1 1) atTop (𝓝 (1 + 2 * aMax P)) := by
      have hfun : (fun t : ℝ => Tm P ![t, -t] 0 0 + Tm P ![t, -t] 1 1) =
          fun t => 2 * (1 - P.ω) * logit (2 * t ^ 2) + P.ω * (P.A 0 0 + P.A 1 1) := by
        ext t
        have hs1 : s1 ![t, -t] = logit (2 * t ^ 2) := by simp [s1]; congr 1; ring
        have hs2 : s2 ![t, -t] = logit (2 * t ^ 2) := by simp [s2]; congr 1; ring
        simp only [Tm, Sm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
          cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hs1, hs2]
        ring
      rw [hfun]
      have hlim := ((hlogit_top.comp (hsq_top.const_mul_atTop two_pos)).const_mul (2 * (1 - P.ω))).add
        (tendsto_const_nhds (x := P.ω * (P.A 0 0 + P.A 1 1)))
      have heq : 2 * (1 - P.ω) * 1 + P.ω * (P.A 0 0 + P.A 1 1) = 1 + 2 * aMax P := by
        unfold aMax; ring
      rw [heq] at hlim; exact hlim
    have hlt : 1 + 2 * Λ / P.σ ^ 2 < 1 + 2 * aMax P := by
      have : Λ / P.σ ^ 2 < aMax P := (div_lt_iff₀ hσ2).2 (by linarith [mul_comm (P.σ ^ 2) (aMax P)])
      rw [mul_div_assoc]; linarith
    obtain ⟨t, ht⟩ := (hT_lim.eventually (Ioi_mem_nhds hlt)).exists
    exact ⟨![t, -t], ht⟩
  · -- For a.e. `hs ∈ S`, `0 ∉ minSet P Λ hs`, so `lem_jump_a` forces `minSet P Λ hs = {h0, -h0}`
    filter_upwards [lem_jump_a P hω1 hΛ] with hs ha hS
    rcases ha with h0 | ⟨h0, hne, hset⟩
    · exfalso
      -- Show `0 ∉ minSet P Λ hs` by testing `h_ε = ![ε, -ε]` as `ε → 0⁺`
      have hderiv_logit : HasDerivAt logit (1 / 4) 0 := by
        have h1 : HasDerivAt (fun x : ℝ => 1 + rexp (-x)) (-1) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).neg.exp).const_add 1
          simpa using this
        have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (ne_of_gt (add_pos one_pos (Real.exp_pos (-0))))
        refine h2.congr_deriv ?_
        simp only [neg_zero, Real.exp_zero]; norm_num
      have hslope : Tendsto (fun x : ℝ => (logit x - 1 / 2) / x) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
        have h := hasDerivAt_iff_tendsto_slope.1 hderiv_logit
        have hl0 : logit 0 = 1 / 2 := by simp [logit]; norm_num
        refine h.congr fun x => ?_
        simp only [slope, hl0, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul]
      have hlim_ratio : Tendsto (fun ε : ℝ =>
          ((gLoss P ![ε, -ε] hs + Λ * ∑ l, (![ε, -ε] l) ^ 2) -
            (gLoss P 0 hs + Λ * ∑ l, ((0 : Fin 2 → ℝ) l) ^ 2)) / (2 * ε ^ 2))
          (𝓝[>] 0) (𝓝 (Λ - P.σ ^ 2 / 2 * (Tm P hs 0 0 + Tm P hs 1 1 - 1))) := by
        have h2eps : Tendsto (fun ε : ℝ => 2 * ε ^ 2) (𝓝[>] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : Tendsto (fun ε : ℝ => 2 * ε ^ 2) (𝓝 0) (𝓝 (2 * (0 : ℝ) ^ 2)) :=
              (continuous_const.mul (continuous_pow 2)).continuousAt.tendsto
            simpa using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact Set.mem_compl_singleton_iff.2 (by positivity)
        have hu_lim : Tendsto (fun ε : ℝ => (logit (2 * ε ^ 2) - 1 / 2) / (2 * ε ^ 2)) (𝓝[>] 0) (𝓝 (1 / 4)) :=
          hslope.comp h2eps
        have h0_lim : Tendsto (fun ε : ℝ => logit (2 * ε ^ 2) - 1 / 2) (𝓝[>] 0) (𝓝 0) := by
          have hl0 : logit 0 = 1 / 2 := by simp [logit]; norm_num
          have hc : Continuous (fun ε : ℝ => logit (2 * ε ^ 2) - 1 / 2) :=
            (hlogit_cont.comp (continuous_const.mul (continuous_pow 2))).sub continuous_const
          have h : Tendsto (fun ε : ℝ => logit (2 * ε ^ 2) - 1 / 2) (𝓝[>] 0)
              (𝓝 (logit (2 * (0 : ℝ) ^ 2) - 1 / 2)) :=
            hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa [hl0] using h
        have hcomb : Tendsto (fun ε : ℝ =>
            Λ - 2 * P.σ ^ 2 * (Tm P hs 0 0 + Tm P hs 1 1 - 1) * ((logit (2 * ε ^ 2) - 1 / 2) / (2 * ε ^ 2)) +
              2 * P.σ ^ 2 * (logit (2 * ε ^ 2) - 1 / 2) * ((logit (2 * ε ^ 2) - 1 / 2) / (2 * ε ^ 2)))
            (𝓝[>] 0) (𝓝 (Λ - 2 * P.σ ^ 2 * (Tm P hs 0 0 + Tm P hs 1 1 - 1) * (1 / 4) +
              2 * P.σ ^ 2 * 0 * (1 / 4))) :=
          (tendsto_const_nhds.sub (hu_lim.const_mul _)).add ((h0_lim.const_mul _).mul hu_lim)
        have hlim_eq : Λ - 2 * P.σ ^ 2 * (Tm P hs 0 0 + Tm P hs 1 1 - 1) * (1 / 4) +
            2 * P.σ ^ 2 * 0 * (1 / 4) =
            Λ - P.σ ^ 2 / 2 * (Tm P hs 0 0 + Tm P hs 1 1 - 1) := by ring
        rw [hlim_eq] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hs1e : s1 ![ε, -ε] = logit (2 * ε ^ 2) := by simp [s1]; congr 1; ring
        have hs2e : s2 ![ε, -ε] = logit (2 * ε ^ 2) := by simp [s2]; congr 1; ring
        have hs10 : s1 0 = 1 / 2 := by simp [s1, logit]; norm_num
        have hs20 : s2 0 = 1 / 2 := by simp [s2, logit]; norm_num
        have hsum_e : ∑ l : Fin 2, (![ε, -ε] l) ^ 2 = 2 * ε ^ 2 := by simp [Fin.sum_univ_two]; ring
        have hsum_0 : ∑ l : Fin 2, ((0 : Fin 2 → ℝ) l) ^ 2 = 0 := by simp
        simp only [gLoss, hs1e, hs2e, hs10, hs20, hsum_e, hsum_0, mul_zero, add_zero]
        have hne : (2 : ℝ) * ε ^ 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      have hneg : Λ - P.σ ^ 2 / 2 * (Tm P hs 0 0 + Tm P hs 1 1 - 1) < 0 := by
        have h1 : 1 + 2 * Λ / P.σ ^ 2 < Tm P hs 0 0 + Tm P hs 1 1 := hS
        have h2 : 2 * Λ / P.σ ^ 2 < Tm P hs 0 0 + Tm P hs 1 1 - 1 := by linarith
        have h3 : 2 * Λ < (Tm P hs 0 0 + Tm P hs 1 1 - 1) * P.σ ^ 2 := (div_lt_iff₀ hσ2).1 h2
        linarith
      obtain ⟨ε, hlt, hε⟩ := ((hlim_ratio.eventually (Iio_mem_nhds hneg)).and self_mem_nhdsWithin).exists
      have hε_pos : 0 < ε := hε
      have h2pos : (0 : ℝ) < 2 * ε ^ 2 := by positivity
      have hnum_neg : (gLoss P ![ε, -ε] hs + Λ * ∑ l, (![ε, -ε] l) ^ 2) -
          (gLoss P 0 hs + Λ * ∑ l, ((0 : Fin 2 → ℝ) l) ^ 2) < 0 :=
        ((div_neg_iff.1 hlt).resolve_left (fun h => not_lt_of_ge h.2.le h2pos)).1
      have h0_mem : (0 : Fin 2 → ℝ) ∈ minSet P Λ hs := by rw [h0]; exact Set.mem_singleton 0
      have hmin0 : gLoss P 0 hs + Λ * ∑ l, ((0 : Fin 2 → ℝ) l) ^ 2 ≤
          gLoss P ![ε, -ε] hs + Λ * ∑ l, (![ε, -ε] l) ^ 2 := h0_mem (Set.mem_univ ![ε, -ε])
      linarith
    · exact ⟨h0, hne, hset⟩

private lemma dot2_cauchy_schwarz (u v : Fin 2 → ℝ) :
    dot2 u v ^ 2 ≤ dot2 u u * dot2 v v := by
  simp only [dot2, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

private lemma abs_dot2_le_of_sq_le {u v : Fin 2 → ℝ} {ρ : ℝ}
    (hu : dot2 u u ≤ ρ ^ 2) (hρ : 0 ≤ ρ) (hv : dot2 v v = 1) :
    |dot2 u v| ≤ ρ := by
  have h1 : dot2 u v ^ 2 ≤ ρ ^ 2 := by
    have := dot2_cauchy_schwarz u v; rw [hv, mul_one] at this; linarith
  nlinarith [sq_abs (dot2 u v), abs_nonneg (dot2 u v)]

private lemma gLoss_neg (P : Params) (h hs : Fin 2 → ℝ) : gLoss P (-h) hs = gLoss P h hs := by
  have hs1 : s1 (-h) = s1 h := by simp only [s1, Pi.neg_apply]; congr 1; ring
  have hs2 : s2 (-h) = s2 h := by simp only [s2, Pi.neg_apply]; congr 1; ring
  simp only [gLoss, hs1, hs2]

private lemma isCompact_eBall (c : Fin 2 → ℝ) (ρ : ℝ) :
    IsCompact {h : Fin 2 → ℝ | dot2 (h - c) (h - c) ≤ ρ ^ 2} := by
  have hclosed : IsClosed {h : Fin 2 → ℝ | dot2 (h - c) (h - c) ≤ ρ ^ 2} := by
    have hcont : Continuous fun h : Fin 2 → ℝ => dot2 (h - c) (h - c) := by
      simp only [dot2, Pi.sub_apply]
      exact continuous_finsetSum Finset.univ fun l _ => ((continuous_apply l).sub continuous_const).mul
        ((continuous_apply l).sub continuous_const)
    exact isClosed_le hcont continuous_const
  have hsub : {h : Fin 2 → ℝ | dot2 (h - c) (h - c) ≤ ρ ^ 2} ⊆ Metric.closedBall c |ρ| := by
    intro h hh
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (abs_nonneg ρ)]
    intro l
    have hsq : (h l - c l) ^ 2 ≤ ρ ^ 2 := by
      have hle : (h l - c l) * (h l - c l) ≤ ∑ i : Fin 2, (h i - c i) * (h i - c i) :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg (h i - c i)) (Finset.mem_univ l)
      simpa only [sq, dot2, Pi.sub_apply] using hle.trans hh
    rw [Real.norm_eq_abs, Pi.sub_apply]
    nlinarith [sq_abs (h l - c l), sq_abs ρ, abs_nonneg (h l - c l), abs_nonneg ρ]
  exact (isCompact_closedBall c |ρ|).of_isClosed_subset hclosed hsub

private lemma prox_localise (P : Params) {Λ : ℝ} (hΛ : 0 < Λ) {hs_bar h_bar : Fin 2 → ℝ}
    (hmin_eq : minSet P Λ hs_bar = {h_bar, -h_bar}) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε₁ > 0, ∃ r₁ > 0, ∃ η > 0, r₁ ≤ 1 ∧ η ≤ Λ / 2 ∧
      ∀ hs w : Fin 2 → ℝ, ∀ Λ' : ℝ,
        ‖hs - hs_bar‖ < ε₁ → dot2 w w ≤ r₁ ^ 2 → |Λ' - Λ| ≤ η →
        ∀ h, IsMinOn (proxObj P Λ' w hs) Set.univ h →
          dot2 (h - h_bar) (h - h_bar) < ρ ^ 2 ∨ dot2 (h + h_bar) (h + h_bar) < ρ ^ 2 := by
  by_contra hnot
  push Not at hnot
  -- Construct counterexample sequences at scale `1 / (n + 1)`
  have hex : ∀ n : ℕ, ∃ hs w : Fin 2 → ℝ, ∃ Λ' : ℝ, ∃ h : Fin 2 → ℝ,
      ‖hs - hs_bar‖ < (1 : ℝ) / (n + 1) ∧
      dot2 w w ≤ (min 1 ((1 : ℝ) / (n + 1))) ^ 2 ∧
      |Λ' - Λ| ≤ min (Λ / 2) ((1 : ℝ) / (n + 1)) ∧
      IsMinOn (proxObj P Λ' w hs) Set.univ h ∧
      ρ ^ 2 ≤ dot2 (h - h_bar) (h - h_bar) ∧
      ρ ^ 2 ≤ dot2 (h + h_bar) (h + h_bar) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hr1 : 0 < min (1 : ℝ) (1 / (n + 1)) := lt_min one_pos hpos
    have hη : 0 < min (Λ / 2) (1 / (n + 1)) := lt_min (half_pos hΛ) hpos
    obtain ⟨hs, w, Λ', h1, h2, h3, h, h4, h5, h6⟩ :=
      hnot _ hpos _ hr1 _ hη (min_le_left _ _) (min_le_left _ _)
    exact ⟨hs, w, Λ', h, h1, h2, h3, h4, h5, h6⟩
  choose hs w Λ' h hhs hw hΛ' hmin hfar1 hfar2 using hex
  -- Uniform bound on `‖h n‖`
  set R : ℝ := 1 + √(4 * P.σ ^ 2 / Λ)
  have hR_nonneg : 0 ≤ R := by positivity
  have hh_mem : ∀ n, h n ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := by
    intro n
    have hΛn_ge : Λ / 2 ≤ Λ' n := by
      have := (abs_le.1 (hΛ' n)).1
      linarith [min_le_left (Λ / 2) ((1 : ℝ) / (n + 1))]
    have hwn_le : dot2 (w n) (w n) ≤ 1 := by
      have h1 : min (1 : ℝ) (1 / (n + 1)) ≤ 1 := min_le_left _ _
      have h2 : 0 ≤ min (1 : ℝ) (1 / (n + 1)) := le_min zero_le_one (by positivity)
      nlinarith [hw n]
    have hle : proxObj P (Λ' n) (w n) (hs n) (h n) ≤ proxObj P (Λ' n) (w n) (hs n) (w n) :=
      hmin n (Set.mem_univ (w n))
    have hdiff_sq : ∑ l : Fin 2, (h n l - w n l) ^ 2 ≤ 4 * P.σ ^ 2 / Λ := by
      have h1 : proxObj P (Λ' n) (w n) (hs n) (w n) = gLoss P (w n) (hs n) := by
        simp [proxObj]
      have h2 : gLoss P (w n) (hs n) ≤ 2 * P.σ ^ 2 := gLoss_le P (w n) (hs n)
      have h3 : 0 ≤ gLoss P (h n) (hs n) := gLoss_nonneg P (h n) (hs n)
      have h4 : (Λ / 2) * ∑ l : Fin 2, (h n l - w n l) ^ 2 ≤ 2 * P.σ ^ 2 := by
        have hsum_nn : 0 ≤ ∑ l : Fin 2, (h n l - w n l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        unfold proxObj at hle
        simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero] at hle
        nlinarith
      rw [le_div_iff₀ hΛ]; linarith
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro l
    rw [Real.norm_eq_abs]
    have hwl : |w n l| ≤ 1 := by
      have h1 : w n l * w n l ≤ ∑ i : Fin 2, w n i * w n i :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg (w n i)) (Finset.mem_univ l)
      have h2 : w n l ^ 2 ≤ 1 := by simpa only [sq, dot2] using h1.trans hwn_le
      nlinarith [sq_abs (w n l), abs_nonneg (w n l)]
    have hdl : |h n l - w n l| ≤ √(4 * P.σ ^ 2 / Λ) := by
      have h1 : (h n l - w n l) ^ 2 ≤ 4 * P.σ ^ 2 / Λ :=
        (Finset.single_le_sum (fun i _ => sq_nonneg (h n i - w n i)) (Finset.mem_univ l)).trans hdiff_sq
      have h2 : (h n l - w n l) ^ 2 ≤ (√(4 * P.σ ^ 2 / Λ)) ^ 2 := by
        rwa [Real.sq_sqrt (by have := sq_pos_of_pos P.hσ; positivity)]
      nlinarith [sq_abs (h n l - w n l), abs_nonneg (h n l - w n l),
        Real.sqrt_nonneg (4 * P.σ ^ 2 / Λ)]
    have htri : |h n l| ≤ |w n l| + |h n l - w n l| := by
      calc |h n l| = |w n l + (h n l - w n l)| := by ring_nf
        _ ≤ |w n l| + |h n l - w n l| := abs_add_le _ _
    linarith
  -- Extract convergent subsequence
  obtain ⟨h_inf, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).tendsto_subseq hh_mem
  have hinv_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
  have hhs_lim : Tendsto (fun n => hs (φ n)) atTop (𝓝 hs_bar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hhs (φ n)).le) hinv_lim
  have hw_lim : Tendsto (fun n => w (φ n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hinv_lim
    rw [sub_zero, pi_norm_le_iff_of_nonneg (by positivity)]
    intro l; rw [Real.norm_eq_abs]
    have h1 : w (φ n) l ^ 2 ≤ (1 / ((φ n : ℝ) + 1)) ^ 2 := by
      have ha : w (φ n) l * w (φ n) l ≤ dot2 (w (φ n)) (w (φ n)) :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg (w (φ n) i)) (Finset.mem_univ l)
      have hb : min (1 : ℝ) (1 / ((φ n : ℝ) + 1)) ≤ 1 / ((φ n : ℝ) + 1) := min_le_right _ _
      have hc : 0 ≤ min (1 : ℝ) (1 / ((φ n : ℝ) + 1)) := le_min zero_le_one (by positivity)
      have hd : (min (1 : ℝ) (1 / ((φ n : ℝ) + 1))) ^ 2 ≤ (1 / ((φ n : ℝ) + 1)) ^ 2 := by nlinarith
      simpa only [sq] using ha.trans ((hw (φ n)).trans hd)
    nlinarith [sq_abs (w (φ n) l), abs_nonneg (w (φ n) l), show (0 : ℝ) ≤ 1 / ((φ n : ℝ) + 1) by positivity]
  have hΛ_lim : Tendsto (fun n => Λ' (φ n)) atTop (𝓝 Λ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hΛ' (φ n)).trans (min_le_right _ _)) hinv_lim
  -- Show `h_inf ∈ minSet P Λ hs_bar`
  have hprox_cont : ∀ h_seq : ℕ → Fin 2 → ℝ, ∀ h0 : Fin 2 → ℝ,
      Tendsto h_seq atTop (𝓝 h0) →
      Tendsto (fun n => proxObj P (Λ' (φ n)) (w (φ n)) (hs (φ n)) (h_seq n)) atTop
        (𝓝 (proxObj P Λ 0 hs_bar h0)) := by
    intro h_seq h0 hh0
    unfold proxObj
    refine (((continuous_gLoss P).tendsto (h0, hs_bar)).comp (hh0.prodMk_nhds hhs_lim)).add ?_
    refine hΛ_lim.mul (tendsto_finsetSum Finset.univ fun l _ => ?_)
    exact (((continuous_apply l).tendsto h0 |>.comp hh0).sub
      ((continuous_apply l).tendsto 0 |>.comp hw_lim)).pow 2
  have hinf_min : h_inf ∈ minSet P Λ hs_bar := by
    intro h' _
    have hle : ∀ n, proxObj P (Λ' (φ n)) (w (φ n)) (hs (φ n)) (h (φ n)) ≤
        proxObj P (Λ' (φ n)) (w (φ n)) (hs (φ n)) h' := fun n => hmin (φ n) (Set.mem_univ h')
    have hlim := le_of_tendsto_of_tendsto' (hprox_cont (h ∘ φ) h_inf hφ_lim)
      (hprox_cont (fun _ => h') h' tendsto_const_nhds) hle
    show gLoss P h_inf hs_bar + Λ * ∑ l, h_inf l ^ 2 ≤ gLoss P h' hs_bar + Λ * ∑ l, h' l ^ 2
    simpa only [proxObj, Pi.zero_apply, sub_zero] using hlim
  -- Contradiction: `h_inf ∈ {h_bar, -h_bar}`, yet `h_inf` is at distance `≥ ρ` from both
  have hdot_cont : ∀ c : Fin 2 → ℝ,
      Tendsto (fun n => dot2 (h (φ n) - c) (h (φ n) - c)) atTop (𝓝 (dot2 (h_inf - c) (h_inf - c))) := by
    intro c
    simp only [dot2, Pi.sub_apply]
    exact tendsto_finsetSum Finset.univ fun l _ =>
      (((continuous_apply l).tendsto h_inf |>.comp hφ_lim).sub tendsto_const_nhds).mul
        (((continuous_apply l).tendsto h_inf |>.comp hφ_lim).sub tendsto_const_nhds)
  have hfar1_inf : ρ ^ 2 ≤ dot2 (h_inf - h_bar) (h_inf - h_bar) :=
    ge_of_tendsto' (hdot_cont h_bar) (fun n => hfar1 (φ n))
  have hfar2_inf : ρ ^ 2 ≤ dot2 (h_inf + h_bar) (h_inf + h_bar) := by
    have h1 := ge_of_tendsto' (hdot_cont (-h_bar)) (fun n => by simpa [sub_neg_eq_add] using hfar2 (φ n))
    simpa [sub_neg_eq_add] using h1
  rw [hmin_eq] at hinf_min
  rcases hinf_min with rfl | rfl
  · simp [dot2] at hfar1_inf; nlinarith
  · simp [dot2] at hfar2_inf; nlinarith

private lemma jump_curve_exists (P : Params) {Λ' J ρ L r : ℝ} (hΛ'_pos : 0 < Λ')
    (hJ_pos : 0 < J) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ J / 2) (hL : 0 < L) (hL1 : L ≤ 1)
    (hratio : ρ / (J - ρ) = L) (hr_pos : 0 < r)
    {h_bar e hs : Fin 2 → ℝ} (he_unit : dot2 e e = 1) (he_perp_unit : dot2 (perp2 e) (perp2 e) = 1)
    (he_ortho : dot2 e (perp2 e) = 0) (hbar_dot_e : dot2 h_bar e = J)
    (hbar_dot_perp : dot2 h_bar (perp2 e) = 0)
    (hloc : ∀ w : Fin 2 → ℝ, dot2 w w ≤ (3 * r) ^ 2 →
      ∀ h, IsMinOn (proxObj P Λ' w hs) Set.univ h →
        dot2 (h - h_bar) (h - h_bar) < ρ ^ 2 ∨ dot2 (h + h_bar) (h + h_bar) < ρ ^ 2) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧
      LipschitzOnWith (⟨L, hL.le⟩ : ℝ≥0) f (Set.Icc (-r) r) ∧ Set.MapsTo f (Set.Icc (-r) r) (Set.Icc (-r) r) ∧
      ∀ xe xp : ℝ, |xp| ≤ r → |xe| ≤ 2 * r →
        let w : Fin 2 → ℝ := fun l => xe * e l + xp * perp2 e l
        ∀ h, IsMinOn (proxObj P Λ' w hs) Set.univ h →
          (f xp < xe → J / 2 ≤ dot2 h e) ∧ (xe < f xp → dot2 h e ≤ -(J / 2)) := by
  have hJρ_pos : 0 < J - ρ := by linarith
  set F : (Fin 2 → ℝ) → ℝ := fun h => gLoss P h hs + Λ' * dot2 h h
  have hF_cont : Continuous F :=
    ((continuous_gLoss P).comp (continuous_id.prodMk continuous_const)).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ =>
        (continuous_apply l).mul (continuous_apply l)))
  have hF_even : ∀ h, F (-h) = F h := fun h => by
    simp only [F, gLoss_neg, dot2, Pi.neg_apply, neg_mul_neg]
  set Bp : Set (Fin 2 → ℝ) := {h | dot2 (h - h_bar) (h - h_bar) ≤ ρ ^ 2}
  set Bm : Set (Fin 2 → ℝ) := {h | dot2 (h + h_bar) (h + h_bar) ≤ ρ ^ 2}
  have hBp_comp : IsCompact Bp := isCompact_eBall h_bar ρ
  have hBm_comp : IsCompact Bm := by
    simpa only [sub_neg_eq_add] using isCompact_eBall (-h_bar) ρ
  have hBp_ne : Bp.Nonempty := ⟨h_bar, by simp [Bp, dot2, sq_nonneg]⟩
  have hBm_ne : Bm.Nonempty := ⟨-h_bar, by simp [Bm, dot2, sq_nonneg]⟩
  set obj : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun w h => 2 * Λ' * dot2 h w - F h
  have hobj_cont : ∀ w, Continuous (obj w) := fun w =>
    (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ =>
      (continuous_apply l).mul continuous_const)).sub hF_cont
  have hprox_eq : ∀ w h, proxObj P Λ' w hs h = F h - 2 * Λ' * dot2 h w + Λ' * dot2 w w := by
    intro w h; simp only [proxObj, F, dot2, Fin.sum_univ_two]; ring
  set ψp : (Fin 2 → ℝ) → ℝ := fun w => sSup (obj w '' Bp)
  set ψm : (Fin 2 → ℝ) → ℝ := fun w => sSup (obj w '' Bm)
  set Δ : (Fin 2 → ℝ) → ℝ := fun w => ψp w - ψm w
  have hψp_att : ∀ w, ∃ hp ∈ Bp, obj w hp = ψp w ∧ ∀ h ∈ Bp, obj w h ≤ ψp w := by
    intro w
    obtain ⟨hp, hhp, hmax⟩ := hBp_comp.exists_isMaxOn hBp_ne (hobj_cont w).continuousOn
    have hsup : ψp w = obj w hp := le_antisymm
      (csSup_le (hBp_ne.image _) (by rintro _ ⟨h, hh, rfl⟩; exact hmax hh))
      (le_csSup (hBp_comp.image (hobj_cont w)).bddAbove ⟨hp, hhp, rfl⟩)
    exact ⟨hp, hhp, hsup.symm, fun h hh => hsup ▸ hmax hh⟩
  have hψm_att : ∀ w, ∃ hm ∈ Bm, obj w hm = ψm w ∧ ∀ h ∈ Bm, obj w h ≤ ψm w := by
    intro w
    obtain ⟨hm, hhm, hmax⟩ := hBm_comp.exists_isMaxOn hBm_ne (hobj_cont w).continuousOn
    have hsup : ψm w = obj w hm := le_antisymm
      (csSup_le (hBm_ne.image _) (by rintro _ ⟨h, hh, rfl⟩; exact hmax hh))
      (le_csSup (hBm_comp.image (hobj_cont w)).bddAbove ⟨hm, hhm, rfl⟩)
    exact ⟨hm, hhm, hsup.symm, fun h hh => hsup ▸ hmax hh⟩
  have hΔ0 : Δ 0 = 0 := by
    have himg : obj 0 '' Bp = obj 0 '' Bm := by
      ext y; constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨-h, ?_, ?_⟩
        · show dot2 (-h + h_bar) (-h + h_bar) ≤ ρ ^ 2
          have : dot2 (-h + h_bar) (-h + h_bar) = dot2 (h - h_bar) (h - h_bar) := by
            simp only [dot2, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Fin.sum_univ_two]; ring
          rw [this]; exact hh
        · simp only [obj, dot2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, hF_even]
      · rintro ⟨h, hh, rfl⟩
        refine ⟨-h, ?_, ?_⟩
        · show dot2 (-h - h_bar) (-h - h_bar) ≤ ρ ^ 2
          have : dot2 (-h - h_bar) (-h - h_bar) = dot2 (h + h_bar) (h + h_bar) := by
            simp only [dot2, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Fin.sum_univ_two]; ring
          rw [this]; exact hh
        · simp only [obj, dot2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, hF_even]
    simp only [Δ, ψp, ψm, himg, sub_self]
  have hBp_e : ∀ h ∈ Bp, J - ρ ≤ dot2 h e := by
    intro h hh
    have h1 := abs_dot2_le_of_sq_le hh hρ_pos.le he_unit
    have h2 : dot2 (h - h_bar) e = dot2 h e - J := by
      rw [← hbar_dot_e]; simp only [dot2, Pi.sub_apply, Fin.sum_univ_two]; ring
    linarith [(abs_le.1 h1).1]
  have hBm_e : ∀ h ∈ Bm, dot2 h e ≤ -(J - ρ) := by
    intro h hh
    have h1 := abs_dot2_le_of_sq_le hh hρ_pos.le he_unit
    have h2 : dot2 (h + h_bar) e = dot2 h e + J := by
      rw [← hbar_dot_e]; simp only [dot2, Pi.add_apply, Fin.sum_univ_two]; ring
    linarith [(abs_le.1 h1).2]
  have hBp_p : ∀ h ∈ Bp, |dot2 h (perp2 e)| ≤ ρ := by
    intro h hh
    have h1 := abs_dot2_le_of_sq_le hh hρ_pos.le he_perp_unit
    have h2 : dot2 (h - h_bar) (perp2 e) = dot2 h (perp2 e) := by
      have := hbar_dot_perp; simp only [dot2, Pi.sub_apply, Fin.sum_univ_two] at this ⊢; linarith
    rwa [h2] at h1
  have hBm_p : ∀ h ∈ Bm, |dot2 h (perp2 e)| ≤ ρ := by
    intro h hh
    have h1 := abs_dot2_le_of_sq_le hh hρ_pos.le he_perp_unit
    have h2 : dot2 (h + h_bar) (perp2 e) = dot2 h (perp2 e) := by
      have := hbar_dot_perp; simp only [dot2, Pi.add_apply, Fin.sum_univ_two] at this ⊢; linarith
    rwa [h2] at h1
  have hΔ_e : ∀ (w : Fin 2 → ℝ) (t : ℝ), 0 ≤ t →
      4 * Λ' * (J - ρ) * t ≤ Δ (fun l => w l + t * e l) - Δ w := by
    intro w t ht
    obtain ⟨hp, hhp, hp_eq, _⟩ := hψp_att w
    obtain ⟨_, _, _, hp_le⟩ := hψp_att (fun l => w l + t * e l)
    obtain ⟨hm, hhm, hm_eq, _⟩ := hψm_att (fun l => w l + t * e l)
    obtain ⟨_, _, _, hm_le⟩ := hψm_att w
    have h2Λt : 0 ≤ 2 * Λ' * t := by positivity
    have hp_inc : 2 * Λ' * (J - ρ) * t ≤ ψp (fun l => w l + t * e l) - ψp w := by
      have h1 : obj (fun l => w l + t * e l) hp - obj w hp = 2 * Λ' * t * dot2 hp e := by
        simp only [obj, dot2, Fin.sum_univ_two]; ring
      have h2 := hp_le hp hhp
      have h3 : (2 * Λ' * t) * (J - ρ) ≤ (2 * Λ' * t) * dot2 hp e :=
        mul_le_mul_of_nonneg_left (hBp_e hp hhp) h2Λt
      linarith
    have hm_dec : 2 * Λ' * (J - ρ) * t ≤ ψm w - ψm (fun l => w l + t * e l) := by
      have h1 : obj w hm - obj (fun l => w l + t * e l) hm = -2 * Λ' * t * dot2 hm e := by
        simp only [obj, dot2, Fin.sum_univ_two]; ring
      have h2 := hm_le hm hhm
      have h3 : (2 * Λ' * t) * (J - ρ) ≤ (2 * Λ' * t) * (-dot2 hm e) :=
        mul_le_mul_of_nonneg_left (by linarith [hBm_e hm hhm]) h2Λt
      linarith
    simp only [Δ]; linarith
  have hΔ_p : ∀ (w : Fin 2 → ℝ) (s : ℝ),
      |Δ (fun l => w l + s * perp2 e l) - Δ w| ≤ 4 * Λ' * ρ * |s| := by
    intro w s
    set w' : Fin 2 → ℝ := fun l => w l + s * perp2 e l
    have h2Λ : 0 ≤ 2 * Λ' := by positivity
    have h1 : ψp w' - ψp w ≤ 2 * Λ' * ρ * |s| := by
      obtain ⟨hp, hhp, hp_eq, _⟩ := hψp_att w'
      obtain ⟨_, _, _, hp_le⟩ := hψp_att w
      have ha : obj w' hp - obj w hp = 2 * Λ' * (s * dot2 hp (perp2 e)) := by
        simp only [obj, dot2, Fin.sum_univ_two, w']; ring
      have hb := hp_le hp hhp
      have hc : s * dot2 hp (perp2 e) ≤ |s| * ρ :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBp_p hp hhp) (abs_nonneg s))
      have hd := mul_le_mul_of_nonneg_left hc h2Λ
      linarith
    have h2 : ψp w - ψp w' ≤ 2 * Λ' * ρ * |s| := by
      obtain ⟨hp, hhp, hp_eq, _⟩ := hψp_att w
      obtain ⟨_, _, _, hp_le⟩ := hψp_att w'
      have ha : obj w hp - obj w' hp = 2 * Λ' * (-(s * dot2 hp (perp2 e))) := by
        simp only [obj, dot2, Fin.sum_univ_two, w']; ring
      have hb := hp_le hp hhp
      have hc : -(s * dot2 hp (perp2 e)) ≤ |s| * ρ :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBp_p hp hhp) (abs_nonneg s))
      have hd := mul_le_mul_of_nonneg_left hc h2Λ
      linarith
    have h3 : ψm w' - ψm w ≤ 2 * Λ' * ρ * |s| := by
      obtain ⟨hm, hhm, hm_eq, _⟩ := hψm_att w'
      obtain ⟨_, _, _, hm_le⟩ := hψm_att w
      have ha : obj w' hm - obj w hm = 2 * Λ' * (s * dot2 hm (perp2 e)) := by
        simp only [obj, dot2, Fin.sum_univ_two, w']; ring
      have hb := hm_le hm hhm
      have hc : s * dot2 hm (perp2 e) ≤ |s| * ρ :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBm_p hm hhm) (abs_nonneg s))
      have hd := mul_le_mul_of_nonneg_left hc h2Λ
      linarith
    have h4 : ψm w - ψm w' ≤ 2 * Λ' * ρ * |s| := by
      obtain ⟨hm, hhm, hm_eq, _⟩ := hψm_att w
      obtain ⟨_, _, _, hm_le⟩ := hψm_att w'
      have ha : obj w hm - obj w' hm = 2 * Λ' * (-(s * dot2 hm (perp2 e))) := by
        simp only [obj, dot2, Fin.sum_univ_two, w']; ring
      have hb := hm_le hm hhm
      have hc : -(s * dot2 hm (perp2 e)) ≤ |s| * ρ :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBm_p hm hhm) (abs_nonneg s))
      have hd := mul_le_mul_of_nonneg_left hc h2Λ
      linarith
    rw [abs_le]; simp only [Δ]; constructor <;> linarith
  have hΔ_cont_e : ∀ xp : ℝ, Continuous fun xe : ℝ => Δ (fun l => xe * e l + xp * perp2 e l) := by
    intro xp
    have h2Λ : 0 ≤ 2 * Λ' := by positivity
    have hBp_abs : ∀ h ∈ Bp, |dot2 h e| ≤ J + ρ := fun h hh => by
      have h1 := abs_dot2_le_of_sq_le hh hρ_pos.le he_unit
      have h2 : dot2 (h - h_bar) e = dot2 h e - J := by
        rw [← hbar_dot_e]; simp only [dot2, Pi.sub_apply, Fin.sum_univ_two]; ring
      rw [abs_le] at h1 ⊢; constructor <;> linarith
    have hBm_abs : ∀ h ∈ Bm, |dot2 h e| ≤ J + ρ := fun h hh => by
      have h1 := abs_dot2_le_of_sq_le hh hρ_pos.le he_unit
      have h2 : dot2 (h + h_bar) e = dot2 h e + J := by
        rw [← hbar_dot_e]; simp only [dot2, Pi.add_apply, Fin.sum_univ_two]; ring
      rw [abs_le] at h1 ⊢; constructor <;> linarith
    have hlip : ∀ (xe₁ xe₂ : ℝ),
        |Δ (fun l => xe₁ * e l + xp * perp2 e l) - Δ (fun l => xe₂ * e l + xp * perp2 e l)| ≤
          4 * Λ' * (J + ρ) * |xe₁ - xe₂| := by
      intro xe₁ xe₂
      have hbd_p : ∀ a b : ℝ,
          ψp (fun l => a * e l + xp * perp2 e l) - ψp (fun l => b * e l + xp * perp2 e l) ≤
            2 * Λ' * (J + ρ) * |a - b| := by
        intro a b
        obtain ⟨hp, hhp, hp_eq, _⟩ := hψp_att (fun l => a * e l + xp * perp2 e l)
        obtain ⟨_, _, _, hp_le⟩ := hψp_att (fun l => b * e l + xp * perp2 e l)
        have h1 : obj (fun l => a * e l + xp * perp2 e l) hp -
            obj (fun l => b * e l + xp * perp2 e l) hp = 2 * Λ' * ((a - b) * dot2 hp e) := by
          simp only [obj, dot2, Fin.sum_univ_two]; ring
        have h2 := hp_le hp hhp
        have h3 : (a - b) * dot2 hp e ≤ |a - b| * (J + ρ) :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBp_abs hp hhp) (abs_nonneg _))
        have h4 := mul_le_mul_of_nonneg_left h3 h2Λ
        linarith
      have hbd_m : ∀ a b : ℝ,
          ψm (fun l => a * e l + xp * perp2 e l) - ψm (fun l => b * e l + xp * perp2 e l) ≤
            2 * Λ' * (J + ρ) * |a - b| := by
        intro a b
        obtain ⟨hm, hhm, hm_eq, _⟩ := hψm_att (fun l => a * e l + xp * perp2 e l)
        obtain ⟨_, _, _, hm_le⟩ := hψm_att (fun l => b * e l + xp * perp2 e l)
        have h1 : obj (fun l => a * e l + xp * perp2 e l) hm -
            obj (fun l => b * e l + xp * perp2 e l) hm = 2 * Λ' * ((a - b) * dot2 hm e) := by
          simp only [obj, dot2, Fin.sum_univ_two]; ring
        have h2 := hm_le hm hhm
        have h3 : (a - b) * dot2 hm e ≤ |a - b| * (J + ρ) :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBm_abs hm hhm) (abs_nonneg _))
        have h4 := mul_le_mul_of_nonneg_left h3 h2Λ
        linarith
      rw [abs_le]; simp only [Δ]
      have h1 := hbd_p xe₁ xe₂
      have h2 := hbd_p xe₂ xe₁
      have h3 := hbd_m xe₁ xe₂
      have h4 := hbd_m xe₂ xe₁
      rw [abs_sub_comm xe₂ xe₁] at h2 h4
      constructor <;> linarith
    exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (4 * Λ' * (J + ρ))) fun a b => by
      simpa [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * Λ' * (J + ρ))] using hlip a b).continuous
  have hex_zero : ∀ xp : ℝ, |xp| ≤ r →
      ∃ xe ∈ Set.Icc (-(2 * r)) (2 * r), Δ (fun l => xe * e l + xp * perp2 e l) = 0 := by
    intro xp hxp
    have h0_bd : |Δ (fun l => xp * perp2 e l)| ≤ 4 * Λ' * ρ * r := by
      have h1 := hΔ_p 0 xp
      simp only [Pi.zero_apply, zero_add, hΔ0, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hxp (by positivity))
    have h4Λr : 0 ≤ 4 * Λ' * r := by positivity
    have hmargin : 0 ≤ (4 * Λ' * r) * (2 * (J - ρ) - ρ) :=
      mul_nonneg h4Λr (by linarith)
    have hpos_val : 0 ≤ Δ (fun l => (2 * r) * e l + xp * perp2 e l) := by
      have h1 := hΔ_e (fun l => xp * perp2 e l) (2 * r) (by linarith)
      have heq : (fun l => xp * perp2 e l + 2 * r * e l) = (fun l => 2 * r * e l + xp * perp2 e l) := by
        funext l; ring
      rw [heq] at h1
      have h2 := (abs_le.1 h0_bd).1
      linarith
    have hneg_val : Δ (fun l => (-(2 * r)) * e l + xp * perp2 e l) ≤ 0 := by
      have h1 := hΔ_e (fun l => (-(2 * r)) * e l + xp * perp2 e l) (2 * r) (by linarith)
      have heq : (fun l => -(2 * r) * e l + xp * perp2 e l + 2 * r * e l) = (fun l => xp * perp2 e l) := by
        funext l; ring
      rw [heq] at h1
      have h2 := (abs_le.1 h0_bd).2
      linarith
    exact intermediate_value_Icc (by linarith : -(2 * r) ≤ 2 * r) (hΔ_cont_e xp).continuousOn
      ⟨hneg_val, hpos_val⟩
  let f : ℝ → ℝ := fun xp =>
    if h : |xp| ≤ r then Classical.choose (hex_zero xp h) else 0
  have hf_mem : ∀ xp, |xp| ≤ r → f xp ∈ Set.Icc (-(2 * r)) (2 * r) ∧
      Δ (fun l => f xp * e l + xp * perp2 e l) = 0 := fun xp hxp => by
    simp only [f, hxp, dite_true]; exact Classical.choose_spec (hex_zero xp hxp)
  have hΔ_strict : ∀ (xp xe₁ xe₂ : ℝ), xe₁ < xe₂ →
      Δ (fun l => xe₁ * e l + xp * perp2 e l) < Δ (fun l => xe₂ * e l + xp * perp2 e l) := by
    intro xp xe₁ xe₂ hlt
    have h1 := hΔ_e (fun l => xe₁ * e l + xp * perp2 e l) (xe₂ - xe₁) (by linarith)
    have heq : (fun l => xe₁ * e l + xp * perp2 e l + (xe₂ - xe₁) * e l) =
        (fun l => xe₂ * e l + xp * perp2 e l) := by funext l; ring
    rw [heq] at h1
    have hpos : 0 < 4 * Λ' * (J - ρ) * (xe₂ - xe₁) := by
      have : 0 < xe₂ - xe₁ := by linarith
      positivity
    linarith
  have hf0 : f 0 = 0 := by
    have h0r : |(0 : ℝ)| ≤ r := by simp [hr_pos.le]
    have hzero := (hf_mem 0 h0r).2
    have hΔ0' : Δ (fun l => (0 : ℝ) * e l + 0 * perp2 e l) = 0 := by
      convert hΔ0 using 1; congr 1; funext l; simp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hΔ_strict 0 (f 0) 0 hlt]
    · linarith [hΔ_strict 0 0 (f 0) hgt]
  have hf_lip : LipschitzOnWith (⟨L, hL.le⟩ : ℝ≥0) f (Set.Icc (-r) r) := by
    have hLnn : (⟨L, hL.le⟩ : ℝ≥0) = Real.toNNReal L := by ext; simp [Real.coe_toNNReal L hL.le]
    rw [hLnn, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : |x| ≤ r := abs_le.2 hx
    have hy' : |y| ≤ r := abs_le.2 hy
    have hle_dir : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → f a ≤ f b → f b - f a ≤ L * |a - b| := by
      intro a b ha hb hfab
      have h1 := hΔ_e (fun l => f a * e l + a * perp2 e l) (f b - f a) (by linarith)
      have heq1 : (fun l => f a * e l + a * perp2 e l + (f b - f a) * e l) =
          (fun l => f b * e l + a * perp2 e l) := by funext l; ring
      rw [heq1, (hf_mem a ha).2, sub_zero] at h1
      have h2 := hΔ_p (fun l => f b * e l + b * perp2 e l) (a - b)
      have heq2 : (fun l => f b * e l + b * perp2 e l + (a - b) * perp2 e l) =
          (fun l => f b * e l + a * perp2 e l) := by funext l; ring
      rw [heq2, (hf_mem b hb).2, sub_zero] at h2
      have h3 : (4 * Λ') * ((J - ρ) * (f b - f a)) ≤ (4 * Λ') * (ρ * |a - b|) := by
        have := h1.trans ((le_abs_self _).trans h2); linarith
      have h4 : (J - ρ) * (f b - f a) ≤ ρ * |a - b| :=
        le_of_mul_le_mul_left h3 (by positivity)
      calc f b - f a ≤ ρ / (J - ρ) * |a - b| := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hJρ_pos]; linarith
        _ = L * |a - b| := by rw [hratio]
    simp only [Real.dist_eq, Real.coe_toNNReal L hL.le]
    rcases le_total (f x) (f y) with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hle_dir x y hx' hy' hxy
    · rw [abs_of_nonneg (by linarith), abs_sub_comm]; exact hle_dir y x hy' hx' hyx
  have hf_maps : Set.MapsTo f (Set.Icc (-r) r) (Set.Icc (-r) r) := by
    intro x hx
    have h0mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr_pos.le⟩
    have h1 := (lipschitzOnWith_iff_dist_le_mul.1 hf_lip) x hx 0 h0mem
    rw [hf0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
    change |f x| ≤ L * |x| at h1
    have hx' : |x| ≤ r := abs_le.2 hx
    exact abs_le.1 (h1.trans (by nlinarith [abs_nonneg x]))
  refine ⟨f, hf0, hf_lip, hf_maps, ?_⟩
  intro xe xp hxp hxe w h hmin
  have hw_sq : dot2 w w ≤ (3 * r) ^ 2 := by
    have hdot_w : dot2 w w = xe ^ 2 + xp ^ 2 := by
      have h1 : dot2 w w = xe ^ 2 * dot2 e e + 2 * xe * xp * dot2 e (perp2 e) +
          xp ^ 2 * dot2 (perp2 e) (perp2 e) := by
        simp only [w, dot2, Fin.sum_univ_two]; ring
      rw [h1, he_unit, he_ortho, he_perp_unit]; ring
    rw [hdot_w]
    have hxp2 : xp ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs xp, abs_nonneg xp]
    have hxe2 : xe ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [sq_abs xe, abs_nonneg xe]
    nlinarith
  have hloc_h := hloc w hw_sq h hmin
  have hzero_xp : Δ (fun l => f xp * e l + xp * perp2 e l) = 0 := (hf_mem xp hxp).2
  constructor
  · intro hlt
    have hΔ_pos : 0 < Δ w := by
      have := hΔ_strict xp (f xp) xe hlt; linarith
    have hBp_h : h ∈ Bp := by
      rcases hloc_h with h1 | h2
      · exact h1.le
      · exfalso
        obtain ⟨hp, hhp, hp_eq, _⟩ := hψp_att w
        obtain ⟨_, _, _, hm_le⟩ := hψm_att w
        have hobj_lt : obj w h < obj w hp := by
          have := hm_le h h2.le
          simp only [Δ] at hΔ_pos; linarith
        have hprox_lt : proxObj P Λ' w hs hp < proxObj P Λ' w hs h := by
          rw [hprox_eq w hp, hprox_eq w h]; simp only [obj] at hobj_lt; linarith
        have hle : proxObj P Λ' w hs h ≤ proxObj P Λ' w hs hp := hmin (Set.mem_univ hp)
        linarith
    have := hBp_e h hBp_h
    linarith
  · intro hlt
    have hΔ_neg : Δ w < 0 := by
      have := hΔ_strict xp xe (f xp) hlt; linarith
    have hBm_h : h ∈ Bm := by
      rcases hloc_h with h1 | h2
      · exfalso
        obtain ⟨hm, hhm, hm_eq, _⟩ := hψm_att w
        obtain ⟨_, _, _, hp_le⟩ := hψp_att w
        have hobj_lt : obj w h < obj w hm := by
          have := hp_le h h1.le
          simp only [Δ] at hΔ_neg; linarith
        have hprox_lt : proxObj P Λ' w hs hm < proxObj P Λ' w hs h := by
          rw [hprox_eq w hm, hprox_eq w h]; simp only [obj] at hobj_lt; linarith
        have hle : proxObj P Λ' w hs h ≤ proxObj P Λ' w hs hm := hmin (Set.mem_univ hm)
        linarith
      · exact h2.le
    have := hBm_e h hBm_h
    linarith

/-- **`lem:jump`** (c): a jump across a Lipschitz graph near `w = 0`, uniformly on a set of `z` of positive probability
and uniformly in `Λ'` near `Λ`, with a direction `e` that does not depend on `Λ'`. Any Lipschitz constant `L ∈ (0,1]`. -/
theorem lem_jump_c (P : Params) (hω1 : P.ω < 1) {Λ : ℝ} (hΛ : 0 < Λ) (hΛm : Λ < P.σ ^ 2 * aMax P) (th m : ℝ)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∃ η > 0, ∃ Z0 : Set (Fin 2 × Fin 2 → ℝ), MeasurableSet Z0 ∧ 0 < zLaw Z0 ∧
    ∃ J r B : ℝ, 0 < J ∧ 0 < r ∧ 0 < B ∧ ∀ z ∈ Z0,
      (∑ l, bvec P th m z l ^ 2) ≤ B ^ 2 ∧
      ∃ e : Fin 2 → ℝ, dot2 e e = 1 ∧ ∀ Λ', |Λ' - Λ| ≤ η → ∃ f : ℝ → ℝ, f 0 = 0 ∧
        LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc (-r) r) ∧ Set.MapsTo f (Set.Icc (-r) r) (Set.Icc (-r) r) ∧
        ∀ xe xp : ℝ, |xp| ≤ r → |xe| ≤ 2 * r →
          let w : Fin 2 → ℝ := fun l => xe * e l + xp * perp2 e l
          ∀ h, IsMinOn (proxObj P Λ' w (hstar P z)) Set.univ h →
            (f xp < xe → J / 2 ≤ dot2 h e) ∧ (xe < f xp → dot2 h e ≤ -(J / 2)) := by
  -- Step 1: Obtain `hs_bar` with `minSet P Λ hs_bar = {h_bar, -h_bar}`, `h_bar ≠ 0` from `lem_jump_b`
  set S : Set (Fin 2 → ℝ) := {hs | 1 + 2 * Λ / P.σ ^ 2 < Tm P hs 0 0 + Tm P hs 1 1}
  obtain ⟨hS_open, hS_ne, hS_ae⟩ := lem_jump_b P hω1 hΛ hΛm
  have hS_pos : 0 < (volume : Measure (Fin 2 → ℝ)) S := hS_open.measure_pos volume hS_ne
  have hex_bar : ∃ hs_bar : Fin 2 → ℝ, ∃ h_bar : Fin 2 → ℝ, h_bar ≠ 0 ∧ minSet P Λ hs_bar = {h_bar, -h_bar} := by
    by_contra hnot; push Not at hnot
    have hsub : S ⊆ {hs | ¬ (hs ∈ S → ∃ h0, h0 ≠ 0 ∧ minSet P Λ hs = {h0, -h0})} := by
      intro hs hhs himp
      obtain ⟨h0, hne, heq⟩ := himp hhs
      exact hnot hs h0 hne heq
    have hzero : (volume : Measure (Fin 2 → ℝ)) S = 0 :=
      measure_mono_null hsub (ae_iff.1 hS_ae)
    exact hS_pos.ne' hzero
  obtain ⟨hs_bar, h_bar, hbar_ne, hmin_eq⟩ := hex_bar
  -- Step 2: Set up direction `e`, scale `J = ‖h_bar‖₂`, `κ = L/(1+L)`, `ρ = κ J`
  have hdot_pos : 0 < dot2 h_bar h_bar := by
    simp only [dot2, Fin.sum_univ_two]
    by_contra hle; push Not at hle
    have h0 : h_bar 0 = 0 := by nlinarith [sq_nonneg (h_bar 0), sq_nonneg (h_bar 1)]
    have h1 : h_bar 1 = 0 := by nlinarith [sq_nonneg (h_bar 0), sq_nonneg (h_bar 1)]
    exact hbar_ne (funext fun l => by fin_cases l <;> assumption)
  set J : ℝ := √(dot2 h_bar h_bar)
  have hJ_pos : 0 < J := Real.sqrt_pos.2 hdot_pos
  have hJ_sq : J ^ 2 = dot2 h_bar h_bar := Real.sq_sqrt hdot_pos.le
  set e : Fin 2 → ℝ := fun l => h_bar l / J
  have he_unit : dot2 e e = 1 := by
    simp only [dot2, e, Fin.sum_univ_two]
    have hne : J ^ 2 ≠ 0 := (sq_pos_of_pos hJ_pos).ne'
    have hsum : h_bar 0 * h_bar 0 + h_bar 1 * h_bar 1 = J ^ 2 := by
      simpa only [dot2, Fin.sum_univ_two] using hJ_sq.symm
    field_simp [hJ_pos.ne']
    linarith
  have he_perp_unit : dot2 (perp2 e) (perp2 e) = 1 := by
    have : dot2 (perp2 e) (perp2 e) = dot2 e e := by
      simp only [dot2, perp2, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]; ring
    rw [this, he_unit]
  have he_ortho : dot2 e (perp2 e) = 0 := by
    simp only [dot2, perp2, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]; ring
  have hbar_dot_e : dot2 h_bar e = J := by
    simp only [dot2, e, Fin.sum_univ_two]
    have hsum : h_bar 0 * h_bar 0 + h_bar 1 * h_bar 1 = J ^ 2 := by
      simpa only [dot2, Fin.sum_univ_two] using hJ_sq.symm
    field_simp [hJ_pos.ne']
    linarith
  have hbar_dot_perp : dot2 h_bar (perp2 e) = 0 := by
    simp only [dot2, perp2, e, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
    field_simp [hJ_pos.ne']; ring
  set κ : ℝ := L / (1 + L)
  have hκ_pos : 0 < κ := div_pos hL (by linarith)
  have hκ_le : κ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + L)]; linarith
  set ρ : ℝ := κ * J
  have hρ_pos : 0 < ρ := mul_pos hκ_pos hJ_pos
  have hρ_le : ρ ≤ J / 2 := by nlinarith
  have hJρ_pos : 0 < J - ρ := by linarith
  have hratio : ρ / (J - ρ) = L := by
    simp only [ρ, κ]
    have h1 : (1 : ℝ) + L ≠ 0 := by linarith
    have h2 : J - L / (1 + L) * J = J / (1 + L) := by field_simp [h1]; ring
    rw [h2]; field_simp [h1, hJ_pos.ne']
  -- Step 3: Localisation
  obtain ⟨ε₁, hε₁_pos, r₁, hr₁_pos, η, hη_pos, _, hη_le, hloc⟩ :=
    prox_localise P hΛ hmin_eq hρ_pos
  set r : ℝ := r₁ / 3
  have hr_pos : 0 < r := by positivity
  -- Step 4: Construct `Z0` of positive `zLaw` measure
  set U : Set (Fin 2 × Fin 2 → ℝ) := {z | ‖hstar P z - hs_bar‖ < ε₁}
  have hU_open : IsOpen U := by
    have hcont : Continuous fun z : Fin 2 × Fin 2 → ℝ => ‖hstar P z - hs_bar‖ := by
      have hh_cont : Continuous (hstar P) :=
        continuous_pi fun l => continuous_const.mul (continuous_apply (0, l))
      exact (hh_cont.sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have hU_ne : U.Nonempty := by
    refine ⟨fun p => if p.1 = 0 then hs_bar p.2 / P.σ else 0, ?_⟩
    have hhs_eq : hstar P (fun p => if p.1 = 0 then hs_bar p.2 / P.σ else 0) = hs_bar := by
      funext l; simp only [hstar, ite_true]; exact mul_div_cancel₀ _ P.hσ.ne'
    show ‖hstar P _ - hs_bar‖ < ε₁
    rw [hhs_eq, sub_self, norm_zero]; exact hε₁_pos
  have hU_pos : 0 < zLaw U := by
    let c : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = 0 then hs_bar p.2 / P.σ else 0
    set δ : ℝ := ε₁ / (2 * P.σ)
    have hδ_pos : 0 < δ := by have := P.hσ; positivity
    set box : Set (Fin 2 × Fin 2 → ℝ) := Set.univ.pi fun p => Set.Ioo (c p - δ) (c p + δ)
    have hbox_sub : box ⊆ U := by
      intro z hz
      show ‖hstar P z - hs_bar‖ < ε₁
      rw [pi_norm_lt_iff hε₁_pos]
      intro l
      have hzl := hz (0, l) (Set.mem_univ _)
      simp only [Set.mem_Ioo, c, ite_true] at hzl
      have habs : |z (0, l) - hs_bar l / P.σ| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have hmul : P.σ * z (0, l) - hs_bar l = P.σ * (z (0, l) - hs_bar l / P.σ) := by
        field_simp [P.hσ.ne']
      simp only [hstar, hmul, abs_mul, abs_of_pos P.hσ]
      have h1 : P.σ * |z (0, l) - hs_bar l / P.σ| < P.σ * δ := mul_lt_mul_of_pos_left habs P.hσ
      have h2 : P.σ * δ = ε₁ / 2 := by simp only [δ]; field_simp [P.hσ.ne']
      linarith
    have hbox_pos : 0 < zLaw box := by
      unfold zLaw
      rw [Measure.pi_pi, pos_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.2 fun p _ => ne_of_gt ?_
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
      have hpdf_pos : ∀ x : ℝ, 0 < gaussianPDF 0 1 x := fun x => by
        rw [gaussianPDF, ENNReal.ofReal_pos]
        exact gaussianPDFReal_pos 0 1 x one_ne_zero
      rw [MeasureTheory.setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
      have heq : Function.support (gaussianPDF 0 1) ∩ Set.Ioo (c p - δ) (c p + δ) = Set.Ioo (c p - δ) (c p + δ) :=
        Set.inter_eq_right.2 fun x _ => (hpdf_pos x).ne'
      rw [heq, Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact lt_of_lt_of_le hbox_pos (measure_mono hbox_sub)
  set ZB : ℕ → Set (Fin 2 × Fin 2 → ℝ) := fun B =>
    U ∩ {z | ∑ l, bvec P th m z l ^ 2 ≤ ((B + 1 : ℕ) : ℝ) ^ 2}
  have hZB_mono : Monotone ZB := fun a b hab z hz => by
    refine ⟨hz.1, ?_⟩
    have hle : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
    have ha0 : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by positivity
    have hsq : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ ((b + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact hz.2.trans hsq
  have hZB_union : ⋃ B : ℕ, ZB B = U := by
    ext z; simp only [Set.mem_iUnion, ZB, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h1, _⟩; exact h1
    · intro hz
      obtain ⟨B, hB⟩ := exists_nat_gt (∑ l, bvec P th m z l ^ 2)
      refine ⟨B, hz, ?_⟩
      have h1 : (∑ l, bvec P th m z l ^ 2) ≤ ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B
      nlinarith
  have hlim_Z : Tendsto (fun B => zLaw (ZB B)) atTop (𝓝 (zLaw U)) := by
    rw [← hZB_union]; exact MeasureTheory.tendsto_measure_iUnion_atTop hZB_mono
  obtain ⟨B0, hB0_pos⟩ := (hlim_Z.eventually (Ioi_mem_nhds hU_pos)).exists
  set B : ℝ := ((B0 + 1 : ℕ) : ℝ)
  have hB_pos : 0 < B := by positivity
  have hZB_meas : MeasurableSet (ZB B0) := by
    refine hU_open.measurableSet.inter ?_
    have hb_cont : Continuous fun z : Fin 2 × Fin 2 → ℝ => ∑ l, bvec P th m z l ^ 2 := by
      refine continuous_finsetSum Finset.univ fun l _ => (Continuous.pow ?_ 2)
      unfold bvec hExpl
      fun_prop
    exact isClosed_le hb_cont continuous_const |>.measurableSet
  -- Step 5: For each `z ∈ ZB B0` and `|Λ' - Λ| ≤ η`, construct the jump curve `f`
  refine ⟨η, hη_pos, ZB B0, hZB_meas, hB0_pos, J, r, B, hJ_pos, hr_pos, hB_pos, ?_⟩
  intro z hz
  refine ⟨hz.2, e, he_unit, ?_⟩
  intro Λ' hΛ'
  have hΛ'_pos : 0 < Λ' := by have := (abs_le.1 hΛ').1; linarith
  exact jump_curve_exists P hΛ'_pos hJ_pos hρ_pos hρ_le hL hL1 hratio hr_pos
    he_unit he_perp_unit he_ortho hbar_dot_e hbar_dot_perp
    (fun w hw h hmin => hloc (hstar P z) w Λ' hz.1 (by simpa only [r, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hw) hΛ' h hmin)

/-- **`lem:jump`** (d): for every `Λ' > 0` and `h*`, no measurable selection of minimisers has `ĥ(w) − w` a.e. constant. -/
theorem lem_jump_d (P : Params) {Λ' : ℝ} (hΛ : 0 < Λ') (hs : Fin 2 → ℝ) {hh : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hmeas : Measurable hh) (hmin : ∀ w, IsMinOn (proxObj P Λ' w hs) Set.univ (hh w)) :
    ¬ ∃ c : Fin 2 → ℝ, ∀ᵐ w ∂(volume : Measure (Fin 2 → ℝ)), hh w - w = c := by
  rintro ⟨c, hc⟩
  -- Step 1: For every `w` and `h`, `gLoss (w + c) hs + Λ' |c|² ≤ gLoss h hs + Λ' |h - w|²`.
  have hpoint : ∀ w h : Fin 2 → ℝ,
      gLoss P (w + c) hs + Λ' * ∑ l, c l ^ 2 ≤ gLoss P h hs + Λ' * ∑ l, (h l - w l) ^ 2 := by
    intro w h
    have hae : ∀ᵐ y ∂(volume : Measure (Fin 2 → ℝ)),
        gLoss P (y + c) hs + Λ' * ∑ l, c l ^ 2 ≤ gLoss P h hs + Λ' * ∑ l, (h l - y l) ^ 2 := by
      filter_upwards [hc] with y hy
      have hhy : hh y = y + c := by rw [← hy]; abel
      have hle : proxObj P Λ' y hs (hh y) ≤ proxObj P Λ' y hs h := hmin y (Set.mem_univ h)
      unfold proxObj at hle
      rw [hhy] at hle
      simpa only [Pi.add_apply, add_sub_cancel_left] using hle
    -- Both sides are continuous in `y`, so the a.e. inequality holds everywhere
    set f1 : (Fin 2 → ℝ) → ℝ := fun y => gLoss P (y + c) hs + Λ' * ∑ l, c l ^ 2
    set f2 : (Fin 2 → ℝ) → ℝ := fun y => gLoss P h hs + Λ' * ∑ l, (h l - y l) ^ 2
    have hf1 : Continuous f1 :=
      ((continuous_gLoss P).comp ((continuous_id.add continuous_const).prodMk continuous_const)).add continuous_const
    have hf2 : Continuous f2 :=
      continuous_const.add (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ =>
        (continuous_const.sub (continuous_apply l)).pow 2))
    by_contra hlt
    push Not at hlt
    set U : Set (Fin 2 → ℝ) := {y | f2 y < f1 y}
    have hU_open : IsOpen U := isOpen_lt hf2 hf1
    have hU_ne : U.Nonempty := ⟨w, hlt⟩
    have hU_pos : 0 < (volume : Measure (Fin 2 → ℝ)) U := hU_open.measure_pos volume hU_ne
    have hU_zero : (volume : Measure (Fin 2 → ℝ)) U = 0 := by
      have hsub : U ⊆ {y | ¬ f1 y ≤ f2 y} := fun y hy => not_le_of_gt hy
      exact measure_mono_null hsub (ae_iff.1 hae)
    exact hU_pos.ne' hU_zero
  -- Step 2: Deduce `c = 0` by stepping along `-c`
  have hc0 : c = 0 := by
    by_contra hne
    have hc_pos : 0 < ∑ l : Fin 2, c l ^ 2 := by
      have hne' : ∃ l : Fin 2, c l ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨l, hl⟩ := hne'
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hl)
        (Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (Finset.mem_univ l))
    have hstep : ∀ x : Fin 2 → ℝ, gLoss P x hs + Λ' * ∑ l, c l ^ 2 ≤ gLoss P (x - c) hs := by
      intro x
      have h := hpoint (x - c) (x - c)
      simp only [sub_add_cancel, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero,
        mul_zero, add_zero] at h
      exact h
    have hind : ∀ N : ℕ, gLoss P 0 hs + (N : ℝ) * (Λ' * ∑ l, c l ^ 2) ≤ gLoss P (-(N : ℝ) • c) hs := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 := hstep (-(N : ℝ) • c)
        have heq : -(N : ℝ) • c - c = -((N + 1 : ℕ) : ℝ) • c := by
          ext l; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
        rw [heq] at h1
        have hcast : ((N + 1 : ℕ) : ℝ) * (Λ' * ∑ l, c l ^ 2) =
            (N : ℝ) * (Λ' * ∑ l, c l ^ 2) + Λ' * ∑ l, c l ^ 2 := by push_cast; ring
        linarith
    have hpos : 0 < Λ' * ∑ l, c l ^ 2 := mul_pos hΛ hc_pos
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * P.σ ^ 2 + 1) / (Λ' * ∑ l, c l ^ 2))
    have h1 := hind N
    have h2 := gLoss_nonneg P 0 hs
    have h3 := gLoss_le P (-(N : ℝ) • c) hs
    have h4 : 2 * P.σ ^ 2 + 1 < (N : ℝ) * (Λ' * ∑ l, c l ^ 2) := (div_lt_iff₀ hpos).1 hN
    linarith
  -- Step 3: With `c = 0`, `gLoss P (·) hs` is constant (by telescoping `N` equal steps)
  have hconst : ∀ x h : Fin 2 → ℝ, gLoss P x hs = gLoss P h hs := by
    have hle : ∀ x h : Fin 2 → ℝ, gLoss P x hs ≤ gLoss P h hs := by
      intro x h
      have hstep : ∀ u v : Fin 2 → ℝ, gLoss P u hs ≤ gLoss P v hs + Λ' * ∑ l, (v l - u l) ^ 2 := by
        intro u v
        have hp := hpoint u v
        simp only [hc0, add_zero, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero,
          mul_zero, add_zero] at hp
        exact hp
      have hN_le : ∀ N : ℕ, 0 < N →
          gLoss P x hs ≤ gLoss P h hs + Λ' * (∑ l, (h l - x l) ^ 2) / (N : ℝ) := by
        intro N hN
        have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
        let pt : ℕ → Fin 2 → ℝ := fun k => x + ((k : ℝ) / N) • (h - x)
        have htele : ∀ k : ℕ, k ≤ N →
            gLoss P x hs ≤ gLoss P (pt k) hs + (k : ℝ) * (Λ' * (∑ l, (h l - x l) ^ 2) / (N : ℝ) ^ 2) := by
          intro k _
          induction k with
          | zero => simp [pt]
          | succ k ih =>
            have h1 := hstep (pt k) (pt (k + 1))
            have hdiff : ∀ l : Fin 2, pt (k + 1) l - pt k l = (h l - x l) / N := fun l => by
              simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              push_cast; field_simp [hN'.ne']; ring
            have hsum : ∑ l : Fin 2, (pt (k + 1) l - pt k l) ^ 2 = (∑ l, (h l - x l) ^ 2) / (N : ℝ) ^ 2 := by
              simp_rw [hdiff, div_pow, ← Finset.sum_div]
            rw [hsum] at h1
            have hk1 : ((k + 1 : ℕ) : ℝ) * (Λ' * (∑ l, (h l - x l) ^ 2) / (N : ℝ) ^ 2) =
                (k : ℝ) * (Λ' * (∑ l, (h l - x l) ^ 2) / (N : ℝ) ^ 2) +
                Λ' * ((∑ l, (h l - x l) ^ 2) / (N : ℝ) ^ 2) := by push_cast; ring
            linarith [ih (by omega)]
        have hfinal := htele N (le_refl N)
        have hptN : pt N = h := by
          ext l; simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            div_self hN'.ne', one_mul, add_sub_cancel]
        rw [hptN] at hfinal
        have hrew : (N : ℝ) * (Λ' * (∑ l, (h l - x l) ^ 2) / (N : ℝ) ^ 2) =
            Λ' * (∑ l, (h l - x l) ^ 2) / (N : ℝ) := by field_simp [hN'.ne']
        linarith
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (Λ' * (∑ l, (h l - x l) ^ 2) / ε)
      have hNpos : 0 < N + 1 := Nat.succ_pos N
      have h1 := hN_le (N + 1) hNpos
      have h2 : Λ' * (∑ l, (h l - x l) ^ 2) / ((N + 1 : ℕ) : ℝ) ≤ ε := by
        rw [div_le_iff₀ (Nat.cast_pos.2 hNpos)]
        have h3 : Λ' * (∑ l, (h l - x l) ^ 2) / ε < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith [(div_lt_iff₀ hε).1 h3]
      linarith
    exact fun x h => le_antisymm (hle x h) (hle h x)
  -- Step 4: Contradiction — `gLoss P (·) hs` is not constant (check limits along `(t,-t)`, `(t,t/2)`, `(t/2,t)` and `0`)
  have hlogit_top : Tendsto logit atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => rexp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun x : ℝ => 1 / (1 + rexp (-x))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h1) (by norm_num)
    have h3 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    rw [h3] at h2; exact h2
  have hlogit_bot : Tendsto logit atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => rexp (-x)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun x : ℝ => 1 / (1 + rexp (-x))) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 h1)
    exact h2
  set C : ℝ := gLoss P 0 hs
  have hC_lim : ∀ (f : ℝ → Fin 2 → ℝ) (a b : ℝ),
      Tendsto (fun t => s1 (f t)) atTop (𝓝 a) → Tendsto (fun t => s2 (f t)) atTop (𝓝 b) →
      C = P.σ ^ 2 * ((Tm P hs 0 0 - a) ^ 2 + (Tm P hs 1 1 - b) ^ 2) := by
    intro f a b ha hb
    have hlim : Tendsto (fun t => gLoss P (f t) hs) atTop
        (𝓝 (P.σ ^ 2 * ((Tm P hs 0 0 - a) ^ 2 + (Tm P hs 1 1 - b) ^ 2))) := by
      unfold gLoss
      exact (((tendsto_const_nhds.sub ha).pow 2).add ((tendsto_const_nhds.sub hb).pow 2)).const_mul _
    have hconst_f : (fun t => gLoss P (f t) hs) = fun _ => C := funext fun t => hconst (f t) 0
    rw [hconst_f] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hsq_top : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop two_ne_zero
  -- Limit 1: `f t = ![t, -t]` → `(s1, s2) → (1, 1)`
  have hlim1 : C = P.σ ^ 2 * ((Tm P hs 0 0 - 1) ^ 2 + (Tm P hs 1 1 - 1) ^ 2) := by
    refine hC_lim (fun t => ![t, -t]) 1 1 ?_ ?_
    · have : (fun t : ℝ => s1 ![t, -t]) = fun t => logit (2 * t ^ 2) := by
        ext t; simp [s1]; congr 1; ring
      rw [this]; exact hlogit_top.comp (hsq_top.const_mul_atTop two_pos)
    · have : (fun t : ℝ => s2 ![t, -t]) = fun t => logit (2 * t ^ 2) := by
        ext t; simp [s2]; congr 1; ring
      rw [this]; exact hlogit_top.comp (hsq_top.const_mul_atTop two_pos)
  -- Limit 2: `f t = ![t, t/2]` → `(s1, s2) → (1, 0)`
  have hlim2 : C = P.σ ^ 2 * ((Tm P hs 0 0 - 1) ^ 2 + (Tm P hs 1 1 - 0) ^ 2) := by
    refine hC_lim (fun t => ![t, t / 2]) 1 0 ?_ ?_
    · have : (fun t : ℝ => s1 ![t, t / 2]) = fun t => logit ((1 / 2) * t ^ 2) := by
        ext t; simp [s1]; congr 1; ring
      rw [this]; exact hlogit_top.comp (hsq_top.const_mul_atTop (by norm_num))
    · have : (fun t : ℝ => s2 ![t, t / 2]) = fun t => logit (-((1 / 4) * t ^ 2)) := by
        ext t; simp [s2]; congr 1; ring
      rw [this]; exact hlogit_bot.comp (tendsto_neg_atTop_atBot.comp (hsq_top.const_mul_atTop (by norm_num)))
  -- Limit 3: `f t = ![t/2, t]` → `(s1, s2) → (0, 1)`
  have hlim3 : C = P.σ ^ 2 * ((Tm P hs 0 0 - 0) ^ 2 + (Tm P hs 1 1 - 1) ^ 2) := by
    refine hC_lim (fun t => ![t / 2, t]) 0 1 ?_ ?_
    · have : (fun t : ℝ => s1 ![t / 2, t]) = fun t => logit (-((1 / 4) * t ^ 2)) := by
        ext t; simp [s1]; congr 1; ring
      rw [this]; exact hlogit_bot.comp (tendsto_neg_atTop_atBot.comp (hsq_top.const_mul_atTop (by norm_num)))
    · have : (fun t : ℝ => s2 ![t / 2, t]) = fun t => logit ((1 / 2) * t ^ 2) := by
        ext t; simp [s2]; congr 1; ring
      rw [this]; exact hlogit_top.comp (hsq_top.const_mul_atTop (by norm_num))
  -- Value at 0: `C = σ² [(T₁₁ - 1/2)² + (T₂₂ - 1/2)²]`
  have hval0 : C = P.σ ^ 2 * ((Tm P hs 0 0 - 1 / 2) ^ 2 + (Tm P hs 1 1 - 1 / 2) ^ 2) := by
    have hs10 : s1 0 = 1 / 2 := by simp [s1, logit]; norm_num
    have hs20 : s2 0 = 1 / 2 := by simp [s2, logit]; norm_num
    simp only [C, gLoss, hs10, hs20]
  have hσ2 : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  have hT2 : (Tm P hs 1 1 - 1) ^ 2 = (Tm P hs 1 1) ^ 2 := by nlinarith
  have hT1 : (Tm P hs 0 0 - 1) ^ 2 = (Tm P hs 0 0) ^ 2 := by nlinarith
  have hT1_eq : Tm P hs 0 0 = 1 / 2 := by linarith
  have hT2_eq : Tm P hs 1 1 = 1 / 2 := by linarith
  rw [hT1_eq, hT2_eq] at hval0 hlim1
  nlinarith

/-- `v_t = K_{t,t} − K_{t,t−1}² / K_{t−1,t−1}`: the per-coordinate variance of the part of `P^t` not proportional to `P^{t−1}`. -/
def vRes (K : ℕ → ℕ → ℝ) (t : ℕ) : ℝ := K t t - K t (t - 1) ^ 2 / K (t - 1) (t - 1)

/-! ### State-evolution and Gaussian marginal helpers for `prop:noconv` -/

instance isProb_seLaw (T : ℕ) (M : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) :
    IsProbabilityMeasure (seLaw T M) := by
  unfold seLaw; infer_instance

lemma sHard_abs_le (P : Params) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsel : ProxSel P hhat) (th m : ℝ) {τ : ℝ} (hτ : 0 < τ) (p : Fin 2 → ℝ)
    (z : Fin 2 × Fin 2 → ℝ) (l : Fin 2) :
    |sHard P hhat th m τ p z l| ≤ 2 * P.σ / √τ := by
  set Λ : ℝ := 1 / (2 * τ)
  have hΛ : 0 < Λ := by positivity
  set w : Fin 2 → ℝ := fun l' => bvec P th m z l' + p l'
  have hmin : proxObj P Λ w (hstar P z) (hhat Λ w (hstar P z)) ≤ proxObj P Λ w (hstar P z) w :=
    hsel.isMin Λ hΛ w (hstar P z) (Set.mem_univ w)
  have h1 : proxObj P Λ w (hstar P z) w = gLoss P w (hstar P z) := by simp [proxObj]
  have h2 : gLoss P w (hstar P z) ≤ 2 * P.σ ^ 2 := gLoss_le P w (hstar P z)
  have h3 : 0 ≤ gLoss P (hhat Λ w (hstar P z)) (hstar P z) := gLoss_nonneg P _ _
  have hsum : Λ * ∑ l', (hhat Λ w (hstar P z) l' - w l') ^ 2 ≤ 2 * P.σ ^ 2 := by
    unfold proxObj at hmin h1; linarith
  have hsq : (hhat Λ w (hstar P z) l - w l) ^ 2 ≤ 4 * P.σ ^ 2 * τ := by
    have hle : (hhat Λ w (hstar P z) l - w l) ^ 2 ≤ ∑ l', (hhat Λ w (hstar P z) l' - w l') ^ 2 :=
      Finset.single_le_sum (f := fun l' : Fin 2 => (hhat Λ w (hstar P z) l' - w l') ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ l)
    have h4 : ∑ l', (hhat Λ w (hstar P z) l' - w l') ^ 2 ≤ 2 * P.σ ^ 2 / Λ := by
      rw [le_div_iff₀ hΛ]; linarith
    have h5 : 2 * P.σ ^ 2 / Λ = 4 * P.σ ^ 2 * τ := by simp only [Λ]; field_simp [hτ.ne']; ring
    linarith
  have habs : |hhat Λ w (hstar P z) l - w l| ≤ 2 * P.σ * √τ := by
    have hsq' : (hhat Λ w (hstar P z) l - w l) ^ 2 ≤ (2 * P.σ * √τ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le]; linarith
    have hnn : 0 ≤ 2 * P.σ * √τ := by have := P.hσ; positivity
    nlinarith [sq_abs (hhat Λ w (hstar P z) l - w l), abs_nonneg (hhat Λ w (hstar P z) l - w l)]
  unfold sHard
  have hsub : hhat Λ w (hstar P z) l - bvec P th m z l - p l = hhat Λ w (hstar P z) l - w l := by
    simp only [w]; ring
  rw [hsub, abs_div, abs_of_pos hτ]
  calc |hhat Λ w (hstar P z) l - w l| / τ ≤ (2 * P.σ * √τ) / τ :=
        div_le_div_of_nonneg_right habs hτ.le
    _ = 2 * P.σ / √τ := by
        have hsqτ : (√τ) ^ 2 = τ := Real.sq_sqrt hτ.le
        have hne : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
        field_simp [hne, hτ.ne']; rw [hsqτ]

lemma sHard_measurable (P : Params) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsel : ProxSel P hhat) (th m τ : ℝ) :
    Measurable fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => sHard P hhat th m τ q.1 q.2 := by
  unfold sHard
  have hb_meas : Measurable fun z : Fin 2 × Fin 2 → ℝ => bvec P th m z := by
    refine Measurable.of_eval fun l => ?_
    unfold bvec hExpl
    fun_prop
  have hhs_meas : Measurable (hstar P) :=
    Measurable.of_eval fun l => measurable_const.mul (measurable_pi_apply (0, l))
  have hw_meas : Measurable fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) =>
      fun l' => bvec P th m q.2 l' + q.1 l' :=
    Measurable.of_eval fun l' =>
      ((measurable_pi_apply l').comp (hb_meas.comp measurable_snd)).add
        ((measurable_pi_apply l').comp measurable_fst)
  have hh_meas : Measurable fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) =>
      hhat (1 / (2 * τ)) (fun l' => bvec P th m q.2 l' + q.1 l') (hstar P q.2) :=
    (hsel.meas (1 / (2 * τ))).comp (hw_meas.prodMk (hhs_meas.comp measurable_snd))
  refine Measurable.of_eval fun l => ?_
  exact ((((measurable_pi_apply l).comp hh_meas).sub
    ((measurable_pi_apply l).comp (hb_meas.comp measurable_snd))).sub
    ((measurable_pi_apply l).comp measurable_fst)).div_const τ

lemma sSched_measurable (P : Params) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsel : ProxSel P hhat) (th m : ℝ) {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hs0 : AdmOut s0) (τs : ℕ → ℝ) (t : ℕ) :
    Measurable fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => sSched P hhat th m s0 τs t q.1 q.2 := by
  cases t with
  | zero => exact hs0.1
  | succ k => exact sHard_measurable P hsel th m (τs (k + 1))

lemma sSched_bdd (P : Params) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsel : ProxSel P hhat) (th m : ℝ) {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hs0 : AdmOut s0) {τs : ℕ → ℝ} (hτs : ∀ t, 0 < τs t) (t : ℕ) :
    ∃ B : ℝ, ∀ p z l, |sSched P hhat th m s0 τs t p z l| ≤ B := by
  cases t with
  | zero => exact hs0.2.1
  | succ k => exact ⟨2 * P.σ / √(τs (k + 1)), fun p z l => sHard_abs_le P hsel th m (hτs (k + 1)) p z l⟩

lemma pat_measurable {T : ℕ} (t : Fin (T + 1)) :
    Measurable fun Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1)) => Pat Pv t :=
  Measurable.of_eval fun l =>
    (EuclideanSpace.proj t).continuous.measurable.comp (measurable_pi_apply l)

lemma Kfin_posSemidef (P : Params) {α : ℝ} (hα : 0 < α) (th m : ℝ)
    {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0)
    {τs as : ℕ → ℝ} (hτs : ∀ t, 0 < τs t) {K : ℕ → ℕ → ℝ} {T : ℕ}
    (hK : IsSE α T (Kfin K T) as (sSched P hhat th m s0 τs)) :
    (Kfin K T).PosSemidef := by
  set s := sSched P hhat th m s0 τs
  set M := Kfin K T
  have hsymm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
    · rw [(hK.1 j).1, (hK.1 j).2]
    · rw [(hK.1 i'.succ).2, (hK.1 i'.succ).1]
    · rw [hK.2 i' j', hK.2 j' i']
      have hmul : α * as j' * as i' = α * as i' * as j' := by ring
      rw [hmul]; congr 1; apply MeasureTheory.integral_congr_ae
      exact ae_of_all _ fun ω => Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun c => ?_⟩
  simp only [star_trivial]
  have hint : ∀ (t r : Fin T) (l : Fin 2),
      Integrable (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) =>
        s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l) (seLaw T M) := by
    intro t r l
    obtain ⟨Bt, hBt⟩ := sSched_bdd P hsel th m hs0 hτs t
    obtain ⟨Br, hBr⟩ := sSched_bdd P hsel th m hs0 hτs r
    have hmt : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) =>
        s t (Pat ω.2 t.castSucc) ω.1 l :=
      (measurable_pi_apply l).comp ((sSched_measurable P hsel th m hs0 τs t).comp
        (((pat_measurable t.castSucc).comp measurable_snd).prodMk measurable_fst))
    have hmr : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) =>
        s r (Pat ω.2 r.castSucc) ω.1 l :=
      (measurable_pi_apply l).comp ((sSched_measurable P hsel th m hs0 τs r).comp
        (((pat_measurable r.castSucc).comp measurable_snd).prodMk measurable_fst))
    refine Integrable.of_bound (hmt.mul hmr).aestronglyMeasurable (max 0 Bt * max 0 Br) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hBt _ _ _).trans (le_max_right _ _)) ((hBr _ _ _).trans (le_max_right _ _))
      (abs_nonneg _) (le_max_left _ _)
  have hquad : c ⬝ᵥ M *ᵥ c = α * ∫ ω, ∑ l : Fin 2,
      (∑ t : Fin T, c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) ^ 2 ∂seLaw T M := by
    have h1 : c ⬝ᵥ M *ᵥ c = ∑ t : Fin T, ∑ r : Fin T, c t.succ * M t.succ r.succ * c r.succ := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, (hK.1 _).1, (hK.1 _).2,
        mul_zero, zero_mul, zero_add, Finset.sum_const_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h1]
    have h2 : ∑ t : Fin T, ∑ r : Fin T, c t.succ * M t.succ r.succ * c r.succ =
        α * ∑ t : Fin T, ∑ r : Fin T, ∑ l : Fin 2,
          ∫ ω, (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
            (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l) ∂seLaw T M := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hK.2 t r, MeasureTheory.integral_finsetSum Finset.univ (fun l _ => hint t r l)]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hpull : ∫ ω, (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
          (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l) ∂seLaw T M =
          (c t.succ * c r.succ * (as t * as r)) *
            ∫ ω, s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l ∂seLaw T M := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by ring)
      rw [hpull]; ring
    rw [h2]; congr 1
    have hint_prod : ∀ (t r : Fin T) (l : Fin 2),
        Integrable (fun ω => (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
          (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l)) (seLaw T M) := fun t r l => by
      have heq : (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) =>
          (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
            (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l)) =
          fun ω => (c t.succ * c r.succ * (as t * as r)) *
            (s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l) := by ext ω; ring
      rw [heq]; exact (hint t r l).const_mul _
    simp_rw [← MeasureTheory.integral_finsetSum Finset.univ (fun l _ => hint_prod _ _ l)]
    simp_rw [← MeasureTheory.integral_finsetSum Finset.univ (fun r _ =>
      integrable_finsetSum Finset.univ fun l _ => hint_prod _ r l)]
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun t _ =>
      integrable_finsetSum Finset.univ fun r _ => integrable_finsetSum Finset.univ fun l _ => hint_prod t r l)]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hswap : ∀ l : Fin 2, ∑ t : Fin T, ∑ r : Fin T,
        (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
          (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l) =
        (∑ t : Fin T, c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) ^ 2 := fun l => by
      rw [sq, Finset.sum_mul_sum]
    calc ∑ t : Fin T, ∑ r : Fin T, ∑ l : Fin 2,
          (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
            (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l)
        = ∑ t : Fin T, ∑ l : Fin 2, ∑ r : Fin T,
          (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
            (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l) :=
          Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ l : Fin 2, ∑ t : Fin T, ∑ r : Fin T,
          (c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) *
            (c r.succ * as r * s r (Pat ω.2 r.castSucc) ω.1 l) := Finset.sum_comm
      _ = ∑ l : Fin 2, (∑ t : Fin T, c t.succ * as t * s t (Pat ω.2 t.castSucc) ω.1 l) ^ 2 :=
          Finset.sum_congr rfl fun l _ => hswap l
  rw [hquad]
  exact mul_nonneg hα.le (MeasureTheory.integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma seLaw_eval_mp {T : ℕ} {M : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ}
    (hM : M.PosSemidef) (t : Fin (T + 1)) :
    MeasurePreserving (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) =>
        (ω.1, Pat ω.2 t))
      (seLaw T M) (zPLaw (M t t)) := by
  have h1 : MeasurePreserving (fun Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1)) => Pat Pv t)
      (Measure.pi fun _ : Fin 2 => multivariateGaussian 0 M) (gaussV (E := Fin 2) (M t t).toNNReal) := by
    have hcomp : ∀ l : Fin 2, MeasurePreserving (fun x : EuclideanSpace ℝ (Fin (T + 1)) => x t)
        (multivariateGaussian 0 M) (gaussianReal 0 (M t t).toNNReal) := fun _ => by
      simpa using measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin (T + 1)))) hM (i := t)
    exact MeasureTheory.measurePreserving_pi _ _ (fun l => hcomp l)
  exact (MeasurePreserving.id zLaw).prod h1

private lemma multivar_pair_eq {T : ℕ} {M : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ}
    (hM : M.PosSemidef) (i j : Fin (T + 1)) (hii : 0 < M i i) :
    let γ := M j i / M i i
    let v := M j j - M j i ^ 2 / M i i
    0 ≤ v ∧
    Measure.map (fun x : EuclideanSpace ℝ (Fin (T + 1)) => (x i, x j)) (multivariateGaussian 0 M) =
      Measure.map (fun p : ℝ × ℝ => (p.1, γ * p.1 + p.2))
        ((gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal)) := by
  intro γ v
  have hsymm : M i j = M j i := by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hv_nn : 0 ≤ v := by
    let c : Fin (T + 1) → ℝ := Pi.single j (1 : ℝ) - γ • Pi.single i (1 : ℝ)
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hM).2 c
    simp only [star_trivial] at h0
    have hcalc : c ⬝ᵥ M *ᵥ c = v := by
      simp only [c, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
        mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsymm]
      simp only [v, γ]; field_simp [hii.ne']; ring
    linarith
  refine ⟨hv_nn, ?_⟩
  -- Compare via `charFun` on `EuclideanSpace ℝ (Fin 2)`
  let toE : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.toLp 2 ![p.1, p.2]
  let fromE : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun y => (y 0, y 1)
  have htoE_m : Measurable toE := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
    refine Measurable.of_eval fun k => by fin_cases k <;> [exact measurable_fst; exact measurable_snd]
  have hfromE_m : Measurable fromE :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).prodMk
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  have hE_eq :
      Measure.map (fun x : EuclideanSpace ℝ (Fin (T + 1)) => toE (x i, x j)) (multivariateGaussian 0 M) =
      Measure.map (fun p : ℝ × ℝ => toE (p.1, γ * p.1 + p.2))
        ((gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal)) := by
    apply Measure.ext_of_charFun
    ext u
    have hL_m : Measurable fun x : EuclideanSpace ℝ (Fin (T + 1)) => toE (x i, x j) :=
      htoE_m.comp (((EuclideanSpace.proj i).continuous.measurable).prodMk
        ((EuclideanSpace.proj j).continuous.measurable))
    have hR_m : Measurable fun p : ℝ × ℝ => toE (p.1, γ * p.1 + p.2) :=
      htoE_m.comp (measurable_fst.prodMk ((measurable_const.mul measurable_fst).add measurable_snd))
    -- LHS `charFun`
    have hlhs : charFun (Measure.map (fun x : EuclideanSpace ℝ (Fin (T + 1)) => toE (x i, x j))
        (multivariateGaussian 0 M)) u =
        Complex.exp (-((u 0 ^ 2 * M i i + 2 * u 0 * u 1 * M j i + u 1 ^ 2 * M j j : ℝ) : ℂ) / 2) := by
      let t : EuclideanSpace ℝ (Fin (T + 1)) :=
        WithLp.toLp 2 (u 0 • Pi.single i (1 : ℝ) + u 1 • Pi.single j (1 : ℝ))
      have hinner : ∀ x : EuclideanSpace ℝ (Fin (T + 1)),
          ⟪toE (x i, x j), u⟫ = ⟪x, t⟫ := fun x => by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toE, t,
          Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, add_mul,
          Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [charFun_apply, integral_map hL_m.aemeasurable (by fun_prop)]
      have heq : (∫ x, Complex.exp (⟪toE (x i, x j), u⟫ * Complex.I) ∂multivariateGaussian 0 M) =
          charFun (multivariateGaussian 0 M) t := by
        rw [charFun_apply]
        exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hinner x])
      rw [heq, charFun_multivariateGaussian hM t]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
      have hquad : t ⬝ᵥ M *ᵥ t = u 0 ^ 2 * M i i + 2 * u 0 * u 1 * M j i + u 1 ^ 2 * M j j := by
        simp only [t, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
          mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, hsymm]
        ring
      rw [hquad, neg_div]
    -- RHS `charFun`
    have hrhs : charFun (Measure.map (fun p : ℝ × ℝ => toE (p.1, γ * p.1 + p.2))
        ((gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal))) u =
        Complex.exp (-((u 0 ^ 2 * M i i + 2 * u 0 * u 1 * M j i + u 1 ^ 2 * M j j : ℝ) : ℂ) / 2) := by
      rw [charFun_apply, integral_map hR_m.aemeasurable (by fun_prop)]
      have hfactor : ∀ p : ℝ × ℝ,
          Complex.exp (⟪toE (p.1, γ * p.1 + p.2), u⟫ * Complex.I) =
            Complex.exp (((u 0 + γ * u 1) * p.1 : ℝ) * Complex.I) *
              Complex.exp ((u 1 * p.2 : ℝ) * Complex.I) := fun p => by
        rw [← Complex.exp_add]
        congr 1
        have hdot : ⟪toE (p.1, γ * p.1 + p.2), u⟫ = (u 0 + γ * u 1) * p.1 + u 1 * p.2 := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toE,
            Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
          ring
        rw [hdot, Complex.ofReal_add, add_mul]
      simp_rw [hfactor]
      rw [MeasureTheory.integral_prod_mul
        (f := fun x : ℝ => Complex.exp (((u 0 + γ * u 1) * x : ℝ) * Complex.I))
        (g := fun y : ℝ => Complex.exp ((u 1 * y : ℝ) * Complex.I))]
      have hc1 : (∫ x, Complex.exp (((u 0 + γ * u 1) * x : ℝ) * Complex.I) ∂gaussianReal 0 (M i i).toNNReal) =
          charFun (gaussianReal 0 (M i i).toNNReal) (u 0 + γ * u 1) := by
        rw [charFun_apply_real]
        exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
      have hc2 : (∫ y, Complex.exp ((u 1 * y : ℝ) * Complex.I) ∂gaussianReal 0 v.toNNReal) =
          charFun (gaussianReal 0 v.toNNReal) (u 1) := by
        rw [charFun_apply_real]
        exact MeasureTheory.integral_congr_ae (ae_of_all _ fun y => by simp [mul_comm])
      rw [hc1, hc2, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, Real.coe_toNNReal _ hii.le,
        Real.coe_toNNReal _ hv_nn]
      have halg : (u 0 + γ * u 1) ^ 2 * M i i + u 1 ^ 2 * v =
          u 0 ^ 2 * M i i + 2 * u 0 * u 1 * M j i + u 1 ^ 2 * M j j := by
        simp only [γ, v]; field_simp [hii.ne']; ring
      push_cast [← halg]; ring
    rw [hlhs, hrhs]
  have hmap := congrArg (Measure.map fromE) hE_eq
  rw [Measure.map_map hfromE_m (by fun_prop), Measure.map_map hfromE_m (by fun_prop)] at hmap
  simpa only [Function.comp_def, fromE, toE, WithLp.ofLp_toLp, cons_val_zero, cons_val_one,
    cons_val_fin_one] using hmap

private lemma gaussV_ortho_mp {e : Fin 2 → ℝ} (he : dot2 e e = 1) (v : ℝ≥0) :
    MeasurePreserving (fun q : ℝ × ℝ => (fun l : Fin 2 => q.1 * e l + q.2 * perp2 e l))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) (gaussV (E := Fin 2) v) := by
  have hmeas : Measurable fun q : ℝ × ℝ => (fun l : Fin 2 => q.1 * e l + q.2 * perp2 e l) := by
    fun_prop
  refine ⟨hmeas, ?_⟩
  let toE : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  let fromE : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := WithLp.ofLp
  have htoE_m : Measurable toE := WithLp.measurable_toLp 2 (Fin 2 → ℝ)
  have hfromE_m : Measurable fromE := WithLp.measurable_ofLp 2 (Fin 2 → ℝ)
  have hE_eq :
      Measure.map (toE ∘ fun q : ℝ × ℝ => (fun l : Fin 2 => q.1 * e l + q.2 * perp2 e l))
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) =
      Measure.map toE (gaussV (E := Fin 2) v) := by
    apply Measure.ext_of_charFun
    ext u
    have he_p : dot2 (perp2 e) (perp2 e) = 1 := by
      have : dot2 (perp2 e) (perp2 e) = dot2 e e := by
        simp only [dot2, perp2, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]; ring
      rw [this, he]
    have he_o : dot2 e (perp2 e) = 0 := by
      simp only [dot2, perp2, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]; ring
    have hparseval : (dot2 (WithLp.ofLp u) e) ^ 2 + (dot2 (WithLp.ofLp u) (perp2 e)) ^ 2 =
        u 0 ^ 2 + u 1 ^ 2 := by
      have h0 : e 0 ^ 2 + e 1 ^ 2 = 1 := by simpa only [dot2, Fin.sum_univ_two, sq] using he
      simp only [dot2, perp2, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
      nlinarith
    -- LHS
    rw [charFun_apply, integral_map (htoE_m.comp hmeas).aemeasurable (by fun_prop)]
    have hfac : ∀ q : ℝ × ℝ,
        Complex.exp (⟪toE (fun l => q.1 * e l + q.2 * perp2 e l), u⟫ * Complex.I) =
          Complex.exp ((dot2 (WithLp.ofLp u) e * q.1 : ℝ) * Complex.I) *
            Complex.exp ((dot2 (WithLp.ofLp u) (perp2 e) * q.2 : ℝ) * Complex.I) := fun q => by
      rw [← Complex.exp_add]; congr 1
      have hdot : ⟪toE (fun l => q.1 * e l + q.2 * perp2 e l), u⟫ =
          dot2 (WithLp.ofLp u) e * q.1 + dot2 (WithLp.ofLp u) (perp2 e) * q.2 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toE,
          dot2, Fin.sum_univ_two]; ring
      rw [hdot, Complex.ofReal_add, add_mul]
    simp_rw [Function.comp_apply, hfac]
    rw [MeasureTheory.integral_prod_mul
      (f := fun x : ℝ => Complex.exp ((dot2 (WithLp.ofLp u) e * x : ℝ) * Complex.I))
      (g := fun y : ℝ => Complex.exp ((dot2 (WithLp.ofLp u) (perp2 e) * y : ℝ) * Complex.I))]
    have hc1 : (∫ x, Complex.exp ((dot2 (WithLp.ofLp u) e * x : ℝ) * Complex.I) ∂gaussianReal 0 v) =
        charFun (gaussianReal 0 v) (dot2 (WithLp.ofLp u) e) := by
      rw [charFun_apply_real]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
    have hc2 : (∫ y, Complex.exp ((dot2 (WithLp.ofLp u) (perp2 e) * y : ℝ) * Complex.I) ∂gaussianReal 0 v) =
        charFun (gaussianReal 0 v) (dot2 (WithLp.ofLp u) (perp2 e)) := by
      rw [charFun_apply_real]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun y => by simp [mul_comm])
    rw [hc1, hc2, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    -- RHS
    rw [charFun_apply, integral_map htoE_m.aemeasurable (by fun_prop)]
    have hfac2 : ∀ y : Fin 2 → ℝ,
        Complex.exp (⟪toE y, u⟫ * Complex.I) =
          ∏ l : Fin 2, Complex.exp ((u l * y l : ℝ) * Complex.I) := fun y => by
      rw [Fin.prod_univ_two, ← Complex.exp_add]; congr 1
      have hdot : ⟪toE y, u⟫ = u 0 * y 0 + u 1 * y 1 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toE, Fin.sum_univ_two]
      rw [hdot, Complex.ofReal_add, add_mul]
    simp_rw [hfac2]
    unfold gaussV
    rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => gaussianReal 0 v)
      (f := fun l x => Complex.exp ((u l * x : ℝ) * Complex.I)), Fin.prod_univ_two]
    have hcr : ∀ l : Fin 2,
        (∫ x, Complex.exp ((u l * x : ℝ) * Complex.I) ∂gaussianReal 0 v) =
          charFun (gaussianReal 0 v) (u l) := fun l => by
      rw [charFun_apply_real]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
    rw [hcr 0, hcr 1, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero]
    have : (((dot2 (WithLp.ofLp u) e) ^ 2 + (dot2 (WithLp.ofLp u) (perp2 e)) ^ 2 : ℝ) : ℂ) =
        ((u 0 ^ 2 + u 1 ^ 2 : ℝ) : ℂ) := by rw [hparseval]
    push_cast at this
    linear_combination -((v : ℂ) / 2) * this
  have hmap := congrArg (Measure.map fromE) hE_eq
  rw [Measure.map_map hfromE_m (htoE_m.comp hmeas), Measure.map_map hfromE_m htoE_m] at hmap
  simpa only [Function.comp_def, fromE, toE, WithLp.ofLp_toLp, Measure.map_id'] using hmap

lemma seLaw_pair_eq {T : ℕ} {M : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ}
    (hM : M.PosSemidef) (i j : Fin (T + 1)) (hii : 0 < M i i) :
    let γ := M j i / M i i
    let v := M j j - M j i ^ 2 / M i i
    0 ≤ v ∧
    Measure.map (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) =>
        (ω.1, Pat ω.2 i, Pat ω.2 j)) (seLaw T M) =
      Measure.map (fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          (q.1, q.2.1, fun l => γ * q.2.1 l + q.2.2 l))
        (zLaw.prod ((gaussV (E := Fin 2) (M i i).toNNReal).prod (gaussV (E := Fin 2) v.toNNReal))) := by
  intro γ v
  obtain ⟨hv_nn, hpair⟩ := multivar_pair_eq hM i j hii
  refine ⟨hv_nn, ?_⟩
  -- Step 1: Lift `hpair` across `Measure.pi` over `l : Fin 2`
  have hpi_eq :
      Measure.map (fun Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1)) => (Pat Pv i, Pat Pv j))
        (Measure.pi fun _ : Fin 2 => multivariateGaussian 0 M) =
      Measure.map (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (q.1, fun l => γ * q.1 l + q.2 l))
        ((gaussV (E := Fin 2) (M i i).toNNReal).prod (gaussV (E := Fin 2) v.toNNReal)) := by
    let swap1 : (Fin 2 → ℝ × ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun f => (fun l => (f l).1, fun l => (f l).2)
    have hswap1_m : Measurable swap1 := by fun_prop
    have h1 : Measure.map (fun Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1)) => (fun l => (Pv l i, Pv l j)))
        (Measure.pi fun _ : Fin 2 => multivariateGaussian 0 M) =
        Measure.pi fun _ : Fin 2 => Measure.map (fun x : EuclideanSpace ℝ (Fin (T + 1)) => (x i, x j))
          (multivariateGaussian 0 M) :=
      Measure.pi_map_pi (f := fun (_ : Fin 2) (x : EuclideanSpace ℝ (Fin (T + 1))) => (x i, x j))
        (fun _ => (((EuclideanSpace.proj i).continuous.measurable).prodMk
          ((EuclideanSpace.proj j).continuous.measurable)).aemeasurable)
    have h2 : Measure.map (fun f : Fin 2 → ℝ × ℝ => (fun l => ((f l).1, γ * (f l).1 + (f l).2)))
        (Measure.pi fun _ : Fin 2 => (gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal)) =
        Measure.pi fun _ : Fin 2 => Measure.map (fun p : ℝ × ℝ => (p.1, γ * p.1 + p.2))
          ((gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal)) :=
      Measure.pi_map_pi (f := fun (_ : Fin 2) (p : ℝ × ℝ) => (p.1, γ * p.1 + p.2))
        (fun _ => (measurable_fst.prodMk ((measurable_const.mul measurable_fst).add measurable_snd)).aemeasurable)
    have h3 : Measure.map swap1
        (Measure.pi fun _ : Fin 2 => (gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal)) =
        (gaussV (E := Fin 2) (M i i).toNNReal).prod (gaussV (E := Fin 2) v.toNNReal) := by
      -- Both are probability measures on `(Fin 2 → ℝ) × (Fin 2 → ℝ)`; check on rectangles via `Measure.prod_eq`
      symm
      apply Measure.prod_eq
      intro s t hs ht
      rw [Measure.map_apply hswap1_m (hs.prod ht)]
      have hpre : swap1 ⁻¹' (s ×ˢ t) =
          (fun f : Fin 2 → ℝ × ℝ => fun l => (f l).1) ⁻¹' s ∩
            (fun f : Fin 2 → ℝ × ℝ => fun l => (f l).2) ⁻¹' t := rfl
      -- Use `measurePreserving_piFinTwo` to reduce to `(ℝ × ℝ) × (ℝ × ℝ)`
      let φ : (Fin 2 → ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun f => (f 0, f 1)
      let ψ : (ℝ × ℝ) × (ℝ × ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun q => (![q.1.1, q.2.1], ![q.1.2, q.2.2])
      have hφ_mp : MeasurePreserving φ
          (Measure.pi fun _ : Fin 2 => (gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal))
          (((gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal)).prod
            ((gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal))) :=
        MeasureTheory.measurePreserving_piFinTwo _
      have hcomp : swap1 = ψ ∘ φ := by
        ext f l <;> fin_cases l <;> rfl
      rw [hcomp, Set.preimage_comp, hφ_mp.measure_preimage (((by fun_prop : Measurable ψ) (hs.prod ht)).nullMeasurableSet)]
      -- Compute on `(ℝ × ℝ) × (ℝ × ℝ)` via Tonelli `lintegral_indicator`
      set μ1 := gaussianReal 0 (M i i).toNNReal
      set μ2 := gaussianReal 0 v.toNNReal
      have hmeas_ind : Measurable ((ψ ⁻¹' (s ×ˢ t)).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator ((by fun_prop : Measurable ψ) (hs.prod ht))
      rw [← MeasureTheory.lintegral_indicator_one ((by fun_prop : Measurable ψ) (hs.prod ht)),
          MeasureTheory.lintegral_prod _ hmeas_ind.aemeasurable]
      have hinner : ∀ p : ℝ × ℝ,
          ∫⁻ q, (ψ ⁻¹' (s ×ˢ t)).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (p, q) ∂(μ1.prod μ2) =
          (∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) ![p.1, a] ∂μ1) *
            (∫⁻ b, t.indicator (fun _ => (1 : ℝ≥0∞)) ![p.2, b] ∂μ2) := fun p => by
        have hfac : ∀ q : ℝ × ℝ,
            (ψ ⁻¹' (s ×ˢ t)).indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (p, q) =
              s.indicator (fun _ => (1 : ℝ≥0∞)) ![p.1, q.1] *
                t.indicator (fun _ => (1 : ℝ≥0∞)) ![p.2, q.2] := fun q => by
          by_cases h1 : ![p.1, q.1] ∈ s <;> by_cases h2 : ![p.2, q.2] ∈ t <;>
            simp [Set.indicator, ψ, h1, h2]
        simp_rw [hfac]
        exact MeasureTheory.lintegral_prod_mul
          (f := fun a => s.indicator (fun _ => (1 : ℝ≥0∞)) ![p.1, a])
          (g := fun b => t.indicator (fun _ => (1 : ℝ≥0∞)) ![p.2, b])
          (measurable_const.indicator ((by fun_prop : Measurable fun a : ℝ => ![p.1, a]) hs)).aemeasurable
          (measurable_const.indicator ((by fun_prop : Measurable fun b : ℝ => ![p.2, b]) ht)).aemeasurable
      simp_rw [hinner]
      rw [MeasureTheory.lintegral_prod_mul
        (f := fun a => ∫⁻ a', s.indicator (fun _ => (1 : ℝ≥0∞)) ![a, a'] ∂μ1)
        (g := fun b => ∫⁻ b', t.indicator (fun _ => (1 : ℝ≥0∞)) ![b, b'] ∂μ2)]
      · have hpi1 : ∫⁻ a, ∫⁻ a', s.indicator (fun _ => (1 : ℝ≥0∞)) ![a, a'] ∂μ1 ∂μ1 = gaussV (M i i).toNNReal s := by
          rw [← MeasureTheory.lintegral_prod (f := fun q : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ≥0∞)) ![q.1, q.2])
            ((measurable_const.indicator hs).comp (by fun_prop : Measurable fun q : ℝ × ℝ => ![q.1, q.2])).aemeasurable]
          have hmp1 := (MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => μ1)).symm
          have hmp2 : MeasurePreserving (fun q : ℝ × ℝ => ![q.1, q.2]) (μ1.prod μ1) (gaussV (M i i).toNNReal) := by
            convert hmp1 using 1
            ext q l; fin_cases l <;> rfl
          rw [← MeasureTheory.lintegral_indicator_one hs,
              ← hmp2.lintegral_comp (f := s.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞)) (measurable_const.indicator hs)]
          rfl
        have hpi2 : ∫⁻ b, ∫⁻ b', t.indicator (fun _ => (1 : ℝ≥0∞)) ![b, b'] ∂μ2 ∂μ2 = gaussV v.toNNReal t := by
          rw [← MeasureTheory.lintegral_prod (f := fun q : ℝ × ℝ => t.indicator (fun _ => (1 : ℝ≥0∞)) ![q.1, q.2])
            ((measurable_const.indicator ht).comp (by fun_prop : Measurable fun q : ℝ × ℝ => ![q.1, q.2])).aemeasurable]
          have hmp1 := (MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => μ2)).symm
          have hmp2 : MeasurePreserving (fun q : ℝ × ℝ => ![q.1, q.2]) (μ2.prod μ2) (gaussV v.toNNReal) := by
            convert hmp1 using 1
            ext q l; fin_cases l <;> rfl
          rw [← MeasureTheory.lintegral_indicator_one ht,
              ← hmp2.lintegral_comp (f := t.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞)) (measurable_const.indicator ht)]
          rfl
        rw [hpi1, hpi2]
      · exact (Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ≥0∞)) ![q.1, q.2])
          (measurable_const.indicator ((by fun_prop : Measurable fun q : ℝ × ℝ => ![q.1, q.2]) hs))).aemeasurable
      · exact (Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => t.indicator (fun _ => (1 : ℝ≥0∞)) ![q.1, q.2])
          (measurable_const.indicator ((by fun_prop : Measurable fun q : ℝ × ℝ => ![q.1, q.2]) ht))).aemeasurable
    have hcomb : Measure.map (fun Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1)) => (fun l => (Pv l i, Pv l j)))
        (Measure.pi fun _ : Fin 2 => multivariateGaussian 0 M) =
        Measure.map (fun f : Fin 2 → ℝ × ℝ => (fun l => ((f l).1, γ * (f l).1 + (f l).2)))
          (Measure.pi fun _ : Fin 2 => (gaussianReal 0 (M i i).toNNReal).prod (gaussianReal 0 v.toNNReal)) := by
      rw [h1, h2]; congr 1; funext l; exact hpair
    have hmap := congrArg (Measure.map swap1) hcomb
    rw [Measure.map_map hswap1_m (by fun_prop), Measure.map_map hswap1_m (by fun_prop)] at hmap
    have hfactor : swap1 ∘ (fun f : Fin 2 → ℝ × ℝ => (fun l => ((f l).1, γ * (f l).1 + (f l).2))) =
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (q.1, fun l => γ * q.1 l + q.2 l)) ∘ swap1 := rfl
    rw [hfactor, ← Measure.map_map (by fun_prop) hswap1_m, h3] at hmap
    exact hmap
  -- Step 2: Take product with `zLaw`
  unfold seLaw
  have hl : Measure.map (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) =>
      (ω.1, Pat ω.2 i, Pat ω.2 j)) (zLaw.prod (Measure.pi fun _ => multivariateGaussian 0 M)) =
      zLaw.prod (Measure.map (fun Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1)) => (Pat Pv i, Pat Pv j))
        (Measure.pi fun _ : Fin 2 => multivariateGaussian 0 M)) := by
    have hm_pat : Measurable fun Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1)) => (Pat Pv i, Pat Pv j) :=
      (pat_measurable i).prodMk (pat_measurable j)
    have h := (Measure.map_prod_map zLaw (Measure.pi fun _ => multivariateGaussian 0 M)
      measurable_id hm_pat).symm
    rw [Measure.map_id] at h
    exact h
  have hr : Measure.map (fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (q.1, q.2.1, fun l => γ * q.2.1 l + q.2.2 l))
      (zLaw.prod ((gaussV (E := Fin 2) (M i i).toNNReal).prod (gaussV (E := Fin 2) v.toNNReal))) =
      zLaw.prod (Measure.map (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (q.1, fun l => γ * q.1 l + q.2 l))
        ((gaussV (E := Fin 2) (M i i).toNNReal).prod (gaussV (E := Fin 2) v.toNNReal))) := by
    have hm_aff : Measurable fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (q.1, fun l => γ * q.1 l + q.2 l) :=
      measurable_fst.prodMk (Measurable.of_eval fun l =>
        (measurable_const.mul ((measurable_pi_apply l).comp measurable_fst)).add
          ((measurable_pi_apply l).comp measurable_snd))
    have h := (Measure.map_prod_map zLaw
      ((gaussV (E := Fin 2) (M i i).toNNReal).prod (gaussV (E := Fin 2) v.toNNReal))
      measurable_id hm_aff).symm
    rw [Measure.map_id] at h
    exact h
  rw [hl, hr, hpi_eq]

private lemma se_diff_sq_eq (P : Params) {α : ℝ} (th m : ℝ)
    {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0)
    {τs as : ℕ → ℝ} (hτs : ∀ t, 0 < τs t) {K : ℕ → ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hK : IsSE α (t + 1) (Kfin K (t + 1)) as (sSched P hhat th m s0 τs)) (ϖ : ℝ) :
    K (t + 1) (t + 1) - 2 * ϖ * K (t + 1) t + ϖ ^ 2 * K t t =
      α * ∫ ω, ∑ l : Fin 2,
        (as t * sSched P hhat th m s0 τs t (Pat ω.2 ⟨t, by omega⟩) ω.1 l -
          ϖ * as (t - 1) * sSched P hhat th m s0 τs (t - 1) (Pat ω.2 ⟨t - 1, by omega⟩) ω.1 l) ^ 2
        ∂seLaw (t + 1) (Kfin K (t + 1)) := by
  set s := sSched P hhat th m s0 τs
  set M := Kfin K (t + 1)
  let it : Fin (t + 1) := ⟨t, by omega⟩
  let itm : Fin (t + 1) := ⟨t - 1, by omega⟩
  have hKtt : K (t + 1) (t + 1) = α * as t * as t *
      ∫ ω, ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s t (Pat ω.2 it.castSucc) ω.1 l ∂seLaw (t + 1) M := by
    simpa only [M, Kfin, it, Fin.val_succ] using hK.2 it it
  have hKtm : K (t + 1) t = α * as t * as (t - 1) *
      ∫ ω, ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l ∂seLaw (t + 1) M := by
    have h := hK.2 it itm
    have hsucc : t - 1 + 1 = t := Nat.sub_add_cancel ht
    simpa only [M, Kfin, it, itm, Fin.val_succ, hsucc] using h
  have hKmm : K t t = α * as (t - 1) * as (t - 1) *
      ∫ ω, ∑ l, s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l ∂seLaw (t + 1) M := by
    have h := hK.2 itm itm
    have hsucc : t - 1 + 1 = t := Nat.sub_add_cancel ht
    simpa only [M, Kfin, itm, Fin.val_succ, hsucc] using h
  have hint : ∀ (u v : Fin (t + 1)),
      Integrable (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (t + 2))) =>
        ∑ l : Fin 2, s u (Pat ω.2 u.castSucc) ω.1 l * s v (Pat ω.2 v.castSucc) ω.1 l) (seLaw (t + 1) M) := by
    intro u v
    refine integrable_finsetSum Finset.univ fun l _ => ?_
    obtain ⟨Bu, hBu⟩ := sSched_bdd P hsel th m hs0 hτs u
    obtain ⟨Bv, hBv⟩ := sSched_bdd P hsel th m hs0 hτs v
    have hmu : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (t + 2))) =>
        s u (Pat ω.2 u.castSucc) ω.1 l :=
      (measurable_pi_apply l).comp ((sSched_measurable P hsel th m hs0 τs u).comp
        (((pat_measurable u.castSucc).comp measurable_snd).prodMk measurable_fst))
    have hmv : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (t + 2))) =>
        s v (Pat ω.2 v.castSucc) ω.1 l :=
      (measurable_pi_apply l).comp ((sSched_measurable P hsel th m hs0 τs v).comp
        (((pat_measurable v.castSucc).comp measurable_snd).prodMk measurable_fst))
    refine Integrable.of_bound (hmu.mul hmv).aestronglyMeasurable (max 0 Bu * max 0 Bv) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hBu _ _ _).trans (le_max_right _ _)) ((hBv _ _ _).trans (le_max_right _ _))
      (abs_nonneg _) (le_max_left _ _)
  have h1 := ((hint it it).const_mul (as t * as t))
  have h2 := ((hint it itm).const_mul (2 * ϖ * as t * as (t - 1)))
  have h3 := ((hint itm itm).const_mul (ϖ ^ 2 * as (t - 1) * as (t - 1)))
  dsimp only [it, itm] at h1 h2 h3
  have h12 : Integrable (fun ω =>
      as t * as t * ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s t (Pat ω.2 it.castSucc) ω.1 l -
      2 * ϖ * as t * as (t - 1) * ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l)
      (seLaw (t + 1) M) := h1.sub h2
  have hcomb : (as t * as t) * ∫ ω, ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s t (Pat ω.2 it.castSucc) ω.1 l ∂seLaw (t + 1) M -
      (2 * ϖ * as t * as (t - 1)) * ∫ ω, ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l ∂seLaw (t + 1) M +
      (ϖ ^ 2 * as (t - 1) * as (t - 1)) * ∫ ω, ∑ l, s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l ∂seLaw (t + 1) M =
      ∫ ω, ∑ l : Fin 2,
        (as t * s t (Pat ω.2 it.castSucc) ω.1 l - ϖ * as (t - 1) * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l) ^ 2
        ∂seLaw (t + 1) M := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_sub h1 h2, ← MeasureTheory.integral_add h12 h3]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Fin.sum_univ_two]; ring
  have hcast1 : it.castSucc = ⟨t, by omega⟩ := rfl
  have hcast2 : itm.castSucc = ⟨t - 1, by omega⟩ := rfl
  rw [hcast1, hcast2] at hcomb
  have hscaled := congrArg (α * ·) hcomb
  have hfinal : K (t + 1) (t + 1) - 2 * ϖ * K (t + 1) t + ϖ ^ 2 * K t t =
      α * ((as t * as t) * ∫ ω, ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s t (Pat ω.2 it.castSucc) ω.1 l ∂seLaw (t + 1) M -
        (2 * ϖ * as t * as (t - 1)) * ∫ ω, ∑ l, s t (Pat ω.2 it.castSucc) ω.1 l * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l ∂seLaw (t + 1) M +
        (ϖ ^ 2 * as (t - 1) * as (t - 1)) * ∫ ω, ∑ l, s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l * s (t - 1) (Pat ω.2 itm.castSucc) ω.1 l ∂seLaw (t + 1) M) := by
    rw [hKtt, hKtm, hKmm]; ring
  rw [hfinal, hcast1, hcast2, hscaled]

private lemma ae_gaussV_imp_ae_volume {v : ℝ≥0} (hv : v ≠ 0) {Q : (Fin 2 → ℝ) → Prop}
    (hQ : ∀ᵐ p ∂gaussV (E := Fin 2) v, Q p) :
    ∀ᵐ p ∂(volume : Measure (Fin 2 → ℝ)), Q p := by
  have hnull : gaussV (E := Fin 2) v {p | ¬ Q p} = 0 := ae_iff.1 hQ
  rw [ae_iff]
  by_contra hpos
  have hpos' : 0 < (volume : Measure (Fin 2 → ℝ)) {p | ¬ Q p} := pos_iff_ne_zero.2 hpos
  -- Use `Measure.pi_withDensity` via `measurePreserving_piFinTwo`
  have hmp1 := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 v)
  have hmp2 := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))
  let S : Set (ℝ × ℝ) := (fun p : Fin 2 → ℝ => (p 0, p 1)) '' {p | ¬ Q p}
  have hpre : (fun p : Fin 2 → ℝ => (p 0, p 1)) ⁻¹' S = {p | ¬ Q p} := by
    ext p; constructor
    · rintro ⟨q, hq, hqp⟩
      have : p = q := funext fun l => by fin_cases l <;> [exact (Prod.ext_iff.1 hqp).1.symm; exact (Prod.ext_iff.1 hqp).2.symm]
      rwa [this]
    · intro hp; exact ⟨p, hp, rfl⟩
  -- Take a measurable hull `T ⊇ {p | ¬ Q p}` with `gaussV v T = 0`
  obtain ⟨T, hsub, hTm, hT0⟩ := exists_measurable_superset_of_null hnull
  have hT_vol : (volume : Measure (Fin 2 → ℝ)) T = 0 := by
    let T' : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => ![q.1, q.2]) ⁻¹' T
    have hT'm : MeasurableSet T' := (by fun_prop : Measurable fun q : ℝ × ℝ => ![q.1, q.2]) hTm
    have hmp_g : MeasurePreserving (fun q : ℝ × ℝ => ![q.1, q.2])
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) (gaussV (E := Fin 2) v) := by
      convert hmp1.symm using 1; ext q l; fin_cases l <;> rfl
    have hmp_v : MeasurePreserving (fun q : ℝ × ℝ => ![q.1, q.2])
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) (volume : Measure (Fin 2 → ℝ)) := by
      convert hmp2.symm using 1; ext q l; fin_cases l <;> rfl
    have hT'0 : ((gaussianReal 0 v).prod (gaussianReal 0 v)) T' = 0 := by
      rw [hmp_g.measure_preimage hTm.nullMeasurableSet]; exact hT0
    have hT'v : ((volume : Measure ℝ).prod (volume : Measure ℝ)) T' = 0 := by
      rw [Measure.prod_apply hT'm] at hT'0 ⊢
      have hae1 : ∀ᵐ x ∂gaussianReal 0 v, gaussianReal 0 v (Prod.mk x ⁻¹' T') = 0 :=
        (lintegral_eq_zero_iff (measurable_measure_prodMk_left hT'm)).1 hT'0
      have h1d : ∀ {A : Set ℝ}, MeasurableSet A → gaussianReal 0 v A = 0 → volume A = 0 := by
        intro A hAm hA0
        rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ hAm] at hA0
        have hae : ∀ᵐ x ∂volume, x ∈ A → gaussianPDF 0 v x = 0 :=
          (setLIntegral_eq_zero_iff hAm (measurable_gaussianPDF 0 v)).1 hA0
        have hsubA : A ⊆ {x | ¬ (x ∈ A → gaussianPDF 0 v x = 0)} := fun x hx himp =>
          (ENNReal.ofReal_pos.2 (gaussianPDFReal_pos 0 v x hv)).ne' (himp hx)
        exact measure_mono_null hsubA (ae_iff.1 hae)
      have h1d_ae : ∀ᵐ x ∂(volume : Measure ℝ), volume (Prod.mk x ⁻¹' T') = 0 := by
        have hnull1 : gaussianReal 0 v {x | gaussianReal 0 v (Prod.mk x ⁻¹' T') ≠ 0} = 0 := ae_iff.1 hae1
        have hmeas1 : MeasurableSet {x | gaussianReal 0 v (Prod.mk x ⁻¹' T') ≠ 0} :=
          (measurable_measure_prodMk_left hT'm) (measurableSet_singleton 0).compl
        have hv1 := h1d hmeas1 hnull1
        rw [ae_iff]
        refine measure_mono_null (fun x hx => ?_) hv1
        intro hgx
        exact hx (h1d (hT'm.preimage (measurable_prodMk_left)) hgx)
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hT'm)).2 h1d_ae
    exact (hmp_v.measure_preimage hTm.nullMeasurableSet).symm.trans hT'v
  exact hpos (measure_mono_null hsub hT_vol)

private lemma gaussV_zero_eq_dirac : gaussV (E := Fin 2) 0 = Measure.dirac (0 : Fin 2 → ℝ) := by
  have hmp := (MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal (0 : ℝ) (0 : ℝ≥0))).symm
  have hmp2 : MeasurePreserving (fun q : ℝ × ℝ => ![q.1, q.2])
      ((gaussianReal (0 : ℝ) (0 : ℝ≥0)).prod (gaussianReal (0 : ℝ) (0 : ℝ≥0))) (gaussV (E := Fin 2) 0) := by
    convert hmp using 1; ext q l; fin_cases l <;> rfl
  rw [← hmp2.map_eq, gaussianReal_zero_var, Measure.dirac_prod_dirac,
      Measure.map_dirac' (by fun_prop : Measurable fun q : ℝ × ℝ => ![q.1, q.2]) (0, 0)]
  congr 1; funext l; fin_cases l <;> simp

private lemma vRes_pos_all (P : Params) {α : ℝ} (hα : 0 < α) (th m : ℝ)
    {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0) {τs as : ℕ → ℝ}
    (hτs : ∀ t, 0 < τs t) (has : ∀ t, 0 < as t)
    {K : ℕ → ℕ → ℝ} (hK : ∀ T, IsSE α T (Kfin K T) as (sSched P hhat th m s0 τs))
    (hpos : ∀ t, 1 ≤ t → 0 < K t t) :
    ∀ t, 2 ≤ t → 0 < vRes K t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    -- `t = 2`: `vRes K 2 ≥ 0`, and if `vRes K 2 = 0` then `sHard (τs 1)` is a.e. constant in `p`
    have hK11 : 0 < K 1 1 := hpos 1 le_rfl
    have hM : (Kfin K 2).PosSemidef := Kfin_posSemidef P hα th m hsel hs0 hτs (hK 2)
    have hv_nn : 0 ≤ vRes K 2 := by
      have h := (multivar_pair_eq hM (1 : Fin 3) (2 : Fin 3) hK11).1
      simpa only [Kfin, vRes, Fin.val_one, Fin.val_two] using h
    by_contra hle; push Not at hle
    have hv0 : vRes K 2 = 0 := le_antisymm hle hv_nn
    set γ2 : ℝ := K 2 1 / K 1 1
    have hdiff := se_diff_sq_eq P th m hsel hs0 hτs (t := 1) le_rfl (hK 2) γ2
    have hlhs : K 2 2 - 2 * γ2 * K 2 1 + γ2 ^ 2 * K 1 1 = 0 := by
      have : K 2 2 - 2 * γ2 * K 2 1 + γ2 ^ 2 * K 1 1 = vRes K 2 := by
        simp only [γ2, vRes]; field_simp [hK11.ne']; ring
      rw [this, hv0]
    rw [hlhs] at hdiff
    have hint0 : ∫ ω, ∑ l : Fin 2,
        (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l -
          γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l) ^ 2 ∂seLaw 2 (Kfin K 2) = 0 := by
      have : α * ∫ ω, ∑ l : Fin 2,
          (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l -
            γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l) ^ 2 ∂seLaw 2 (Kfin K 2) = 0 := hdiff.symm
      exact (mul_eq_zero.1 this).resolve_left hα.ne'
    have hmeas_f : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) =>
        ∑ l : Fin 2, (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l -
          γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l) ^ 2 := by
      refine Finset.measurable_sum Finset.univ fun l _ => Measurable.pow_const ?_ 2
      have hm1 : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) =>
          sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l :=
        (measurable_pi_apply l).comp ((sHard_measurable P hsel th m (τs 1)).comp
          (((pat_measurable (1 : Fin 3)).comp measurable_snd).prodMk measurable_fst))
      have hm0 : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) =>
          s0 (Pat ω.2 0) ω.1 l :=
        (measurable_pi_apply l).comp (hs0.1.comp
          (((pat_measurable (0 : Fin 3)).comp measurable_snd).prodMk measurable_fst))
      exact (measurable_const.mul hm1).sub (measurable_const.mul hm0)
    obtain ⟨B1, hB1⟩ := sSched_bdd P hsel th m hs0 hτs 1
    obtain ⟨B0, hB0⟩ := sSched_bdd P hsel th m hs0 hτs 0
    have hint_f : Integrable (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) =>
        ∑ l : Fin 2, (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l -
          γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l) ^ 2) (seLaw 2 (Kfin K 2)) := by
      refine Integrable.of_bound hmeas_f.aestronglyMeasurable
        (2 * (|as 1| * max 0 B1 + |γ2 * as 0| * max 0 B0) ^ 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      have hbd : ∀ l : Fin 2, (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l -
          γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l) ^ 2 ≤ (|as 1| * max 0 B1 + |γ2 * as 0| * max 0 B0) ^ 2 := fun l => by
        have h1 : |as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l - γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l| ≤
            |as 1| * max 0 B1 + |γ2 * as 0| * max 0 B0 := by
          calc _ ≤ |as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l| + |γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l| :=
                abs_sub _ _
            _ = |as 1| * |sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l| + |γ2 * as 0| * |s0 (Pat ω.2 0) ω.1 l| := by
                rw [abs_mul, abs_mul]
            _ ≤ |as 1| * max 0 B1 + |γ2 * as 0| * max 0 B0 := add_le_add
                (mul_le_mul_of_nonneg_left ((hB1 _ _ _).trans (le_max_right _ _)) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left ((hB0 _ _ _).trans (le_max_right _ _)) (abs_nonneg _))
        have hnn : 0 ≤ |as 1| * max 0 B1 + |γ2 * as 0| * max 0 B0 := by positivity
        nlinarith [sq_abs (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l - γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l),
          abs_nonneg (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l - γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l)]
      linarith [hbd 0, hbd 1]
    have hae0 : ∀ᵐ ω ∂seLaw 2 (Kfin K 2),
        ∑ l : Fin 2, (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l -
          γ2 * as 0 * s0 (Pat ω.2 0) ω.1 l) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hint_f).1 hint0
    -- Also `Pat ω.2 0 = 0` a.e. under `seLaw 2 (Kfin K 2)` since `K 0 0 = 0`
    have hP0_ae : ∀ᵐ ω ∂seLaw 2 (Kfin K 2), Pat ω.2 0 = 0 := by
      have hmp := seLaw_eval_mp hM (0 : Fin 3)
      have hK00 : (Kfin K 2) 0 0 = 0 := ((hK 2).1 0).1
      have hdirac : ∀ᵐ q ∂zPLaw ((Kfin K 2) 0 0), q.2 = 0 := by
        rw [hK00, zPLaw, Real.toNNReal_zero, gaussV_zero_eq_dirac, ae_iff]
        have hset : {q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) | ¬ q.2 = 0} = Set.univ ×ˢ ({0}ᶜ) := by
          ext q; simp
        rw [hset, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
        simp
      exact hmp.quasiMeasurePreserving.ae_eq_comp hdirac
    -- Combine: for `zPLaw (K 1 1)`-a.e. `(z, p)`, `as 1 * sHard ... p z = γ2 * as 0 * s0 0 z`
    have hae_zp : ∀ᵐ q ∂zPLaw (K 1 1),
        ∀ l : Fin 2, as 1 * sHard P hhat th m (τs 1) q.2 q.1 l = γ2 * as 0 * s0 0 q.1 l := by
      have hmp1 := seLaw_eval_mp hM (1 : Fin 3)
      have hset_m : MeasurableSet {q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) |
          ∀ l : Fin 2, as 1 * sHard P hhat th m (τs 1) q.2 q.1 l = γ2 * as 0 * s0 0 q.1 l} := by
        have : {q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) |
            ∀ l : Fin 2, as 1 * sHard P hhat th m (τs 1) q.2 q.1 l = γ2 * as 0 * s0 0 q.1 l} =
            ⋂ l : Fin 2, {q | as 1 * sHard P hhat th m (τs 1) q.2 q.1 l = γ2 * as 0 * s0 0 q.1 l} := by
          ext q; simp
        rw [this]
        refine MeasurableSet.iInter fun l => measurableSet_eq_fun ?_ ?_
        · exact measurable_const.mul ((measurable_pi_apply l).comp
            ((sHard_measurable P hsel th m (τs 1)).comp (measurable_snd.prodMk measurable_fst)))
        · exact measurable_const.mul ((measurable_pi_apply l).comp
            (hs0.1.comp (measurable_const.prodMk measurable_fst)))
      have hmap_eq : Measure.map (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) =>
          (ω.1, Pat ω.2 1)) (seLaw 2 (Kfin K 2)) = zPLaw (K 1 1) := hmp1.map_eq
      rw [← hmap_eq, ae_map_iff hmp1.measurable.aemeasurable hset_m]
      filter_upwards [hae0, hP0_ae] with ω hω h0 l
      rw [h0] at hω
      have hsq : (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l - γ2 * as 0 * s0 0 ω.1 l) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 2 =>
          (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 i - γ2 * as 0 * s0 0 ω.1 i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ l)
        linarith [sq_nonneg (as 1 * sHard P hhat th m (τs 1) (Pat ω.2 1) ω.1 l - γ2 * as 0 * s0 0 ω.1 l)]
      linarith [sq_eq_zero_iff.1 hsq]
    -- Pick one `z` by Fubini, translate by `b(z)`, contradict `lem_jump_d`
    have hae_z : ∀ᵐ z ∂zLaw, ∀ᵐ p ∂gaussV (E := Fin 2) (K 1 1).toNNReal,
        ∀ l : Fin 2, as 1 * sHard P hhat th m (τs 1) p z l = γ2 * as 0 * s0 0 z l := by
      exact Measure.ae_ae_of_ae_prod hae_zp
    obtain ⟨z, hz⟩ := hae_z.exists
    have hv1_ne : (K 1 1).toNNReal ≠ 0 := by
      intro heq; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) heq
      rw [Real.coe_toNNReal _ hK11.le, NNReal.coe_zero] at this; linarith
    have hz_vol := ae_gaussV_imp_ae_volume hv1_ne hz
    let c : Fin 2 → ℝ := fun l => τs 1 / as 1 * (γ2 * as 0 * s0 0 z l)
    have hconst : ∀ᵐ w ∂(volume : Measure (Fin 2 → ℝ)),
        hhat (1 / (2 * τs 1)) w (hstar P z) - w = c := by
      have hshift : MeasurePreserving (fun p : Fin 2 → ℝ => bvec P th m z + p)
          (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ)) :=
        MeasureTheory.measurePreserving_add_left volume (bvec P th m z)
      have hset_m : MeasurableSet {w : Fin 2 → ℝ | hhat (1 / (2 * τs 1)) w (hstar P z) - w = c} :=
        measurableSet_eq_fun
          (((hsel.meas (1 / (2 * τs 1))).comp (measurable_id.prodMk measurable_const)).sub measurable_id)
          measurable_const
      rw [← hshift.map_eq, ae_map_iff hshift.measurable.aemeasurable hset_m]
      filter_upwards [hz_vol] with p hp
      funext l
      have hpl := hp l
      unfold sHard at hpl
      have ha1 : as 1 ≠ 0 := (has 1).ne'
      have hτ1 : τs 1 ≠ 0 := (hτs 1).ne'
      simp only [Pi.sub_apply, Pi.add_apply, c]
      have : hhat (1 / (2 * τs 1)) (fun l' => bvec P th m z l' + p l') (hstar P z) l - (bvec P th m z l + p l) =
          τs 1 / as 1 * (γ2 * as 0 * s0 0 z l) := by
        field_simp [ha1, hτ1] at hpl ⊢; linarith
      exact this
    exact lem_jump_d P (by have := hτs 1; positivity : 0 < 1 / (2 * τs 1)) (hstar P z)
      ((hsel.meas (1 / (2 * τs 1))).comp (measurable_id.prodMk measurable_const))
      (fun w => hsel.isMin _ (by have := hτs 1; positivity) w (hstar P z)) ⟨c, hconst⟩
  | succ k hk ih =>
    -- Inductive step: `k ≥ 2`, `0 < vRes K k`, prove `0 < vRes K (k + 1)`
    have hKk : 0 < K k k := hpos k (by omega)
    have hKkm : 0 < K (k - 1) (k - 1) := hpos (k - 1) (by omega)
    have hM : (Kfin K (k + 1)).PosSemidef := Kfin_posSemidef P hα th m hsel hs0 hτs (hK (k + 1))
    have hv_nn : 0 ≤ vRes K (k + 1) := by
      have h := (multivar_pair_eq hM ⟨k, by omega⟩ ⟨k + 1, by omega⟩ hKk).1
      simpa only [Kfin, vRes, Nat.add_sub_cancel] using h
    by_contra hle; push Not at hle
    have hv0 : vRes K (k + 1) = 0 := le_antisymm hle hv_nn
    set γk1 : ℝ := K (k + 1) k / K k k
    have hdiff := se_diff_sq_eq P th m hsel hs0 hτs (t := k) (by omega) (hK (k + 1)) γk1
    have hlhs : K (k + 1) (k + 1) - 2 * γk1 * K (k + 1) k + γk1 ^ 2 * K k k = 0 := by
      have : K (k + 1) (k + 1) - 2 * γk1 * K (k + 1) k + γk1 ^ 2 * K k k = vRes K (k + 1) := by
        simp only [γk1, vRes, Nat.add_sub_cancel]; field_simp [hKk.ne']; ring
      rw [this, hv0]
    rw [hlhs] at hdiff
    have hint0 : ∫ ω, ∑ l : Fin 2,
        (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l) ^ 2
        ∂seLaw (k + 1) (Kfin K (k + 1)) = 0 :=
      (mul_eq_zero.1 hdiff.symm).resolve_left hα.ne'
    have hmeas_f : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (k + 2))) =>
        ∑ l : Fin 2, (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l) ^ 2 := by
      refine Finset.measurable_sum Finset.univ fun l _ => Measurable.pow_const ?_ 2
      have hmk := (measurable_pi_apply l).comp ((sSched_measurable P hsel th m hs0 τs k).comp
        (((pat_measurable (T := k + 1) ⟨k, by omega⟩).comp measurable_snd).prodMk measurable_fst))
      have hmkm := (measurable_pi_apply l).comp ((sSched_measurable P hsel th m hs0 τs (k - 1)).comp
        (((pat_measurable (T := k + 1) ⟨k - 1, by omega⟩).comp measurable_snd).prodMk measurable_fst))
      exact (measurable_const.mul hmk).sub (measurable_const.mul hmkm)
    obtain ⟨Bk, hBk⟩ := sSched_bdd P hsel th m hs0 hτs k
    obtain ⟨Bkm, hBkm⟩ := sSched_bdd P hsel th m hs0 hτs (k - 1)
    have hint_f : Integrable (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (k + 2))) =>
        ∑ l : Fin 2, (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l) ^ 2)
        (seLaw (k + 1) (Kfin K (k + 1))) := by
      refine Integrable.of_bound hmeas_f.aestronglyMeasurable
        (2 * (|as k| * max 0 Bk + |γk1 * as (k - 1)| * max 0 Bkm) ^ 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      have hbd : ∀ l : Fin 2, (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l) ^ 2 ≤
          (|as k| * max 0 Bk + |γk1 * as (k - 1)| * max 0 Bkm) ^ 2 := fun l => by
        have h1 : |as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
            γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l| ≤
            |as k| * max 0 Bk + |γk1 * as (k - 1)| * max 0 Bkm := by
          calc _ ≤ |as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l| +
                |γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l| :=
                abs_sub _ _
            _ = |as k| * |sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l| +
                |γk1 * as (k - 1)| * |sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l| := by
                rw [abs_mul, abs_mul]
            _ ≤ |as k| * max 0 Bk + |γk1 * as (k - 1)| * max 0 Bkm := add_le_add
                (mul_le_mul_of_nonneg_left ((hBk _ _ _).trans (le_max_right _ _)) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left ((hBkm _ _ _).trans (le_max_right _ _)) (abs_nonneg _))
        have hnn : 0 ≤ |as k| * max 0 Bk + |γk1 * as (k - 1)| * max 0 Bkm := by positivity
        nlinarith [sq_abs (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
            γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l),
          abs_nonneg (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
            γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l)]
      linarith [hbd 0, hbd 1]
    have hae0 : ∀ᵐ ω ∂seLaw (k + 1) (Kfin K (k + 1)),
        ∑ l : Fin 2, (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hint_f).1 hint0
    -- Use `seLaw_pair_eq` on `(k - 1, k)` where `v = vRes K k > 0`
    obtain ⟨_, hpair_k⟩ := seLaw_pair_eq hM ⟨k - 1, by omega⟩ ⟨k, by omega⟩ hKkm
    set γk : ℝ := K k (k - 1) / K (k - 1) (k - 1)
    have hset_m : MeasurableSet {q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        ∀ l : Fin 2, as k * sSched P hhat th m s0 τs k q.2.2 q.1 l =
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) q.2.1 q.1 l} := by
      have : {q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
          ∀ l : Fin 2, as k * sSched P hhat th m s0 τs k q.2.2 q.1 l =
            γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) q.2.1 q.1 l} =
          ⋂ l : Fin 2, {q | as k * sSched P hhat th m s0 τs k q.2.2 q.1 l =
            γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) q.2.1 q.1 l} := by ext q; simp
      rw [this]
      refine MeasurableSet.iInter fun l => measurableSet_eq_fun ?_ ?_
      · exact measurable_const.mul ((measurable_pi_apply l).comp
          ((sSched_measurable P hsel th m hs0 τs k).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
      · exact measurable_const.mul ((measurable_pi_apply l).comp
          ((sSched_measurable P hsel th m hs0 τs (k - 1)).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))
    have hae_map1 : ∀ᵐ q ∂Measure.map (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (k + 2))) =>
        (ω.1, Pat ω.2 ⟨k - 1, by omega⟩, Pat ω.2 ⟨k, by omega⟩)) (seLaw (k + 1) (Kfin K (k + 1))),
        ∀ l : Fin 2, as k * sSched P hhat th m s0 τs k q.2.2 q.1 l =
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) q.2.1 q.1 l := by
      have hm_trip : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (k + 2))) =>
          (ω.1, Pat ω.2 ⟨k - 1, by omega⟩, Pat ω.2 ⟨k, by omega⟩) :=
        measurable_fst.prodMk (((pat_measurable (T := k + 1) ⟨k - 1, by omega⟩).comp measurable_snd).prodMk
          ((pat_measurable (T := k + 1) ⟨k, by omega⟩).comp measurable_snd))
      rw [ae_map_iff hm_trip.aemeasurable hset_m]
      filter_upwards [hae0] with ω hω l
      have hsq : (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 2 =>
          (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 i -
            γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ l)
        linarith [sq_nonneg (as k * sSched P hhat th m s0 τs k (Pat ω.2 ⟨k, by omega⟩) ω.1 l -
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) (Pat ω.2 ⟨k - 1, by omega⟩) ω.1 l)]
      linarith [sq_eq_zero_iff.1 hsq]
    have hm_aff : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (q.1, q.2.1, fun l => γk * q.2.1 l + q.2.2 l) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun l =>
        (measurable_const.mul ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))).add
          ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))))
    simp only [Kfin] at hpair_k
    rw [hpair_k, ae_map_iff hm_aff.aemeasurable hset_m] at hae_map1
    have hae_z := Measure.ae_ae_of_ae_prod hae_map1
    obtain ⟨z, hz⟩ := hae_z.exists
    have hae_p := Measure.ae_ae_of_ae_prod hz
    obtain ⟨p, hp⟩ := hae_p.exists
    have hvk_ne : (vRes K k).toNNReal ≠ 0 := by
      intro heq; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) heq
      rw [Real.coe_toNNReal _ ih.le, NNReal.coe_zero] at this; linarith
    have hp_vol : ∀ᵐ δ ∂(volume : Measure (Fin 2 → ℝ)),
        ∀ l : Fin 2, as k * sSched P hhat th m s0 τs k (fun l' => γk * p l' + δ l') z l =
          γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) p z l := by
      exact ae_gaussV_imp_ae_volume hvk_ne hp
    -- Since `k ≥ 2`, `sSched ... k = sHard ... (τs k)`
    have hsk_eq : sSched P hhat th m s0 τs k = sHard P hhat th m (τs k) := by
      cases k with
      | zero => omega
      | succ k' => rfl
    rw [hsk_eq] at hp_vol
    let c : Fin 2 → ℝ := fun l => τs k / as k * (γk1 * as (k - 1) * sSched P hhat th m s0 τs (k - 1) p z l)
    let shift : Fin 2 → ℝ := fun l => bvec P th m z l + γk * p l
    have hconst : ∀ᵐ w ∂(volume : Measure (Fin 2 → ℝ)),
        hhat (1 / (2 * τs k)) w (hstar P z) - w = c := by
      have hshift : MeasurePreserving (fun δ : Fin 2 → ℝ => shift + δ)
          (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ)) :=
        MeasureTheory.measurePreserving_add_left volume shift
      have hset_m' : MeasurableSet {w : Fin 2 → ℝ | hhat (1 / (2 * τs k)) w (hstar P z) - w = c} :=
        measurableSet_eq_fun
          (((hsel.meas (1 / (2 * τs k))).comp (measurable_id.prodMk measurable_const)).sub measurable_id)
          measurable_const
      rw [← hshift.map_eq, ae_map_iff hshift.measurable.aemeasurable hset_m']
      filter_upwards [hp_vol] with δ hδ
      funext l
      have hδl := hδ l
      unfold sHard at hδl
      have hak : as k ≠ 0 := (has k).ne'
      have hτk : τs k ≠ 0 := (hτs k).ne'
      have hw_eq : (fun l' => bvec P th m z l' + (γk * p l' + δ l')) = shift + δ := by
        funext l'; simp only [shift, Pi.add_apply]; ring
      rw [hw_eq] at hδl
      simp only [Pi.sub_apply, Pi.add_apply, c, shift] at hδl ⊢
      field_simp [hak, hτk] at hδl ⊢; linarith
    exact lem_jump_d P (by have := hτs k; positivity : 0 < 1 / (2 * τs k)) (hstar P z)
      ((hsel.meas (1 / (2 * τs k))).comp (measurable_id.prodMk measurable_const))
      (fun w => hsel.isMin _ (by have := hτs k; positivity) w (hstar P z)) ⟨c, hconst⟩

private lemma gaussianReal_Ioo_ge {v M a b : ℝ} (hv : 0 < v) (hM : 0 ≤ M) (hab : a ≤ b)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    (√(2 * Real.pi * v))⁻¹ * rexp (-(M ^ 2 / (2 * v))) * (b - a) ≤
      (gaussianReal 0 v.toNNReal).real (Set.Ioo a b) := by
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    rw [Real.coe_toNNReal _ hv.le, NNReal.coe_zero] at this; linarith
  have hpdf_ge : ∀ x ∈ Set.Ioo a b,
      (√(2 * Real.pi * v))⁻¹ * rexp (-(M ^ 2 / (2 * v))) ≤ gaussianPDFReal 0 v.toNNReal x := by
    intro x hx
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ hv.le, sub_zero]
    have hx_abs : |x| ≤ M := abs_le.2 ⟨by linarith [(abs_le.1 ha).1, hx.1], by linarith [(abs_le.1 hb).2, hx.2]⟩
    have hx_sq : x ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hexp : rexp (-(M ^ 2 / (2 * v))) ≤ rexp (-x ^ 2 / (2 * v)) := by
      rw [neg_div]; exact Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hx_sq (by positivity)))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  set c0 : ℝ := (√(2 * Real.pi * v))⁻¹ * rexp (-(M ^ 2 / (2 * v)))
  have hc0_nn : 0 ≤ c0 := by positivity
  have hmeas_ge : ENNReal.ofReal (c0 * (b - a)) ≤ gaussianReal 0 v.toNNReal (Set.Ioo a b) := by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ measurableSet_Ioo]
    calc ENNReal.ofReal (c0 * (b - a))
        = ENNReal.ofReal c0 * ENNReal.ofReal (b - a) := ENNReal.ofReal_mul hc0_nn
      _ = ENNReal.ofReal c0 * volume (Set.Ioo a b) := by rw [Real.volume_Ioo]
      _ = ∫⁻ _ in Set.Ioo a b, ENNReal.ofReal c0 := (MeasureTheory.setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Set.Ioo a b, gaussianPDF 0 v.toNNReal x :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun x hx =>
            ENNReal.ofReal_le_ofReal (hpdf_ge x hx)
  have hfin : gaussianReal 0 v.toNNReal (Set.Ioo a b) ≠ ⊤ := measure_ne_top _ _
  have htoReal := ENNReal.toReal_mono hfin hmeas_ge
  rwa [ENNReal.toReal_ofReal (mul_nonneg hc0_nn (sub_nonneg.2 hab))] at htoReal

private lemma ortho_decomp_2 {e : Fin 2 → ℝ} (he : dot2 e e = 1) (v : Fin 2 → ℝ) :
    v = fun l => dot2 v e * e l + dot2 v (perp2 e) * perp2 e l := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by simpa only [dot2, Fin.sum_univ_two, sq] using he
  funext l; fin_cases l
  · simp only [dot2, perp2, Fin.sum_univ_two, Fin.zero_eta, cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination -v 0 * he2
  · simp only [dot2, perp2, Fin.sum_univ_two, Fin.mk_one, cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination -v 1 * he2

set_option maxHeartbeats 600000 in
private lemma crossing_lb_pointwise (P : Params) (th m : ℝ)
    {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {J r B Qw : ℝ} (hJ : 0 < J) (hr : 0 < r) (hB : 0 < B) (hQw : 0 < Qw)
    {z : Fin 2 × Fin 2 → ℝ} (hb : ∑ l, bvec P th m z l ^ 2 ≤ B ^ 2)
    {e : Fin 2 → ℝ} (he : dot2 e e = 1)
    {τ₁ τ₂ a₁ a₂ q γ v ϖ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁_0 : f₁ 0 = 0) (hf₁_lip : LipschitzOnWith (⟨1 / 4, by norm_num⟩ : ℝ≥0) f₁ (Set.Icc (-r) r))
    (hf₁_sign : ∀ xe xp : ℝ, |xp| ≤ r → |xe| ≤ 2 * r →
      let w : Fin 2 → ℝ := fun l => xe * e l + xp * perp2 e l
      ∀ h, IsMinOn (proxObj P (1 / (2 * τ₁)) w (hstar P z)) Set.univ h →
        (f₁ xp < xe → J / 2 ≤ dot2 h e) ∧ (xe < f₁ xp → dot2 h e ≤ -(J / 2)))
    (hf₂_0 : f₂ 0 = 0) (hf₂_lip : LipschitzOnWith (⟨1 / 4, by norm_num⟩ : ℝ≥0) f₂ (Set.Icc (-r) r))
    (hf₂_sign : ∀ xe xp : ℝ, |xp| ≤ r → |xe| ≤ 2 * r →
      let w : Fin 2 → ℝ := fun l => xe * e l + xp * perp2 e l
      ∀ h, IsMinOn (proxObj P (1 / (2 * τ₂)) w (hstar P z)) Set.univ h →
        (f₂ xp < xe → J / 2 ≤ dot2 h e) ∧ (xe < f₂ xp → dot2 h e ≤ -(J / 2)))
    (hρ₁ : |a₁ / τ₁ - 1| ≤ min (1 / 8) (min (r / (8 * (B + r))) (J / (48 * (2 * r + B + 1)))))
    (hρ₂ : |a₂ / τ₂ - 1| ≤ min (1 / 8) (min (r / (8 * (B + r))) (J / (48 * (2 * r + B + 1)))))
    (hγ : |γ - 1| ≤ min (1 / 8) (min (r / (8 * (B + r))) (J / (48 * (2 * r + B + 1)))))
    (hϖ : |ϖ - 1| ≤ min (1 / 8) (min (r / (8 * (B + r))) (J / (48 * (2 * r + B + 1)))))
    (hq1 : Qw / 2 ≤ q) (hq2 : q ≤ 2 * Qw) (hv : 0 < v) (hε : √v ≤ min (r / 8) (J / 48)) :
    let φ0 := (√(4 * Real.pi * Qw))⁻¹ * rexp (-((B + 2 * r) ^ 2 / Qw))
    let p0 := ((√(2 * Real.pi))⁻¹ * rexp (-(9 / 2))) * (2 * (√(2 * Real.pi))⁻¹ * rexp (-(1 / 2)))
    (J ^ 2 / 4) * p0 * φ0 ^ 2 * r * √v ≤
      ∫ pd : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        ∑ l : Fin 2, (a₂ * sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l -
          ϖ * a₁ * sHard P hhat th m τ₁ pd.1 z l) ^ 2
        ∂((gaussV (E := Fin 2) q.toNNReal).prod (gaussV (E := Fin 2) v.toNNReal)) := by
  intro φ0 p0
  set δ : ℝ := min (1 / 8) (min (r / (8 * (B + r))) (J / (48 * (2 * r + B + 1))))
  set ε : ℝ := √v
  have hε_pos : 0 < ε := Real.sqrt_pos.2 hv
  have hε_sq : ε ^ 2 = v := Real.sq_sqrt hv.le
  have hδ_18 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_r : δ ≤ r / (8 * (B + r)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_J : δ ≤ J / (48 * (2 * r + B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hε_r : ε ≤ r / 8 := hε.trans (min_le_left _ _)
  have hε_J : ε ≤ J / 48 := hε.trans (min_le_right _ _)
  have hq_pos : 0 < q := by linarith
  have he_p : dot2 (perp2 e) (perp2 e) = 1 := by
    have : dot2 (perp2 e) (perp2 e) = dot2 e e := by
      simp only [dot2, perp2, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]; ring
    rw [this, he]
  have he_o : dot2 e (perp2 e) = 0 := by
    simp only [dot2, perp2, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]; ring
  set be : ℝ := dot2 (bvec P th m z) e
  set bp : ℝ := dot2 (bvec P th m z) (perp2 e)
  have hb_dot : dot2 (bvec P th m z) (bvec P th m z) ≤ B ^ 2 := by
    simpa only [dot2, sq] using hb
  have hbe_le : |be| ≤ B := abs_dot2_le_of_sq_le hb_dot hB.le he
  have hbp_le : |bp| ≤ B := abs_dot2_le_of_sq_le hb_dot hB.le he_p
  have hb_dec : bvec P th m z = fun l => be * e l + bp * perp2 e l := ortho_decomp_2 he (bvec P th m z)
  -- Rotate both `gaussV q` and `gaussV v` into the `(e, perp2 e)` basis
  let rot : ℝ × ℝ → (Fin 2 → ℝ) := fun u l => u.1 * e l + u.2 * perp2 e l
  have hmp_q : MeasurePreserving rot ((gaussianReal 0 q.toNNReal).prod (gaussianReal 0 q.toNNReal))
      (gaussV (E := Fin 2) q.toNNReal) := gaussV_ortho_mp he q.toNNReal
  have hmp_v : MeasurePreserving rot ((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal))
      (gaussV (E := Fin 2) v.toNNReal) := gaussV_ortho_mp he v.toNNReal
  have hmp_prod := hmp_q.prod hmp_v
  set G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun pd =>
    ∑ l : Fin 2, (a₂ * sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l -
      ϖ * a₁ * sHard P hhat th m τ₁ pd.1 z l) ^ 2
  have hG_nn : ∀ pd, 0 ≤ G pd := fun pd => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG_meas : Measurable G := by
    have hlin : Measurable fun pd : (Fin 2 → ℝ) × (Fin 2 → ℝ) => fun l' : Fin 2 => γ * pd.1 l' + pd.2 l' :=
      Measurable.of_eval fun l' =>
        (measurable_const.mul ((measurable_pi_apply l').comp measurable_fst)).add
          ((measurable_pi_apply l').comp measurable_snd)
    refine Finset.measurable_sum Finset.univ fun l _ => Measurable.pow_const ?_ 2
    have h1 : Measurable fun pd : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l :=
      (measurable_pi_apply l).comp ((sHard_measurable P hsel th m τ₂).comp
        (hlin.prodMk measurable_const))
    have h2 : Measurable fun pd : (Fin 2 → ℝ) × (Fin 2 → ℝ) => sHard P hhat th m τ₁ pd.1 z l :=
      (measurable_pi_apply l).comp ((sHard_measurable P hsel th m τ₁).comp
        (measurable_fst.prodMk measurable_const))
    exact (measurable_const.mul h1).sub (measurable_const.mul h2)
  have hG_bdd : ∃ C : ℝ, ∀ pd, G pd ≤ C := by
    refine ⟨2 * (|a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁)) ^ 2, fun pd => ?_⟩
    simp only [G, Fin.sum_univ_two]
    have hbd : ∀ l : Fin 2, (a₂ * sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l -
        ϖ * a₁ * sHard P hhat th m τ₁ pd.1 z l) ^ 2 ≤
        (|a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁)) ^ 2 := fun l => by
      have h1 : |a₂ * sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l -
          ϖ * a₁ * sHard P hhat th m τ₁ pd.1 z l| ≤
          |a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁) := by
        calc _ ≤ |a₂ * sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l| +
              |ϖ * a₁ * sHard P hhat th m τ₁ pd.1 z l| := abs_sub _ _
          _ = |a₂| * |sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l| +
              |ϖ * a₁| * |sHard P hhat th m τ₁ pd.1 z l| := by rw [abs_mul, abs_mul]
          _ ≤ _ := add_le_add
              (mul_le_mul_of_nonneg_left (sHard_abs_le P hsel th m hτ₂ _ z l) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (sHard_abs_le P hsel th m hτ₁ _ z l) (abs_nonneg _))
      have hnn : 0 ≤ |a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁) := by
        have := P.hσ; positivity
      nlinarith [sq_abs (a₂ * sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l -
          ϖ * a₁ * sHard P hhat th m τ₁ pd.1 z l),
        abs_nonneg (a₂ * sHard P hhat th m τ₂ (fun l' => γ * pd.1 l' + pd.2 l') z l -
          ϖ * a₁ * sHard P hhat th m τ₁ pd.1 z l)]
    linarith [hbd 0, hbd 1]
  obtain ⟨CG, hCG⟩ := hG_bdd
  have hG_int : Integrable G ((gaussV (E := Fin 2) q.toNNReal).prod (gaussV (E := Fin 2) v.toNNReal)) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable CG (ae_of_all _ fun pd => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn pd)]; exact hCG pd)
  set μq := gaussianReal 0 q.toNNReal
  set μv := gaussianReal 0 v.toNNReal
  have hrot_eq : ∫ pd, G pd ∂((gaussV (E := Fin 2) q.toNNReal).prod (gaussV (E := Fin 2) v.toNNReal)) =
      ∫ u : (ℝ × ℝ) × (ℝ × ℝ), G (rot u.1, rot u.2) ∂((μq.prod μq).prod (μv.prod μv)) := by
    rw [← hmp_prod.map_eq, integral_map hmp_prod.measurable.aemeasurable hG_meas.aestronglyMeasurable]
    rfl
  rw [hrot_eq]
  have hGrot_int : Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) => G (rot u.1, rot u.2)) ((μq.prod μq).prod (μv.prod μv)) :=
    hmp_prod.integrable_comp_of_integrable hG_int
  -- Pointwise lower bound on the crossing region
  have hpoint : ∀ (pp pe de dp : ℝ),
      |bp + pp| ≤ r / 2 →
      let xp := bp + pp
      let xp' := γ * xp + (1 - γ) * bp
      let y' := (f₂ xp' - (1 - γ) * be) / γ
      let xe := be + pe
      ((f₁ xp ≤ y' ∧ xe ∈ Set.Ioo y' (y' + ε) ∧ de ∈ Set.Ioo (-(3 * ε)) (-(2 * ε))) ∨
       (y' < f₁ xp ∧ xe ∈ Set.Ioo (y' - ε) y' ∧ de ∈ Set.Ioo (2 * ε) (3 * ε))) →
      dp ∈ Set.Ioo (-ε) ε →
      J ^ 2 / 4 ≤ G (rot (pe, pp), rot (de, dp)) := by
    intro pp pe de dp hpp xp xp' y' xe hcase hdp
    set ρ₁ : ℝ := a₁ / τ₁
    set ρ₂ : ℝ := a₂ / τ₂
    have hγ_ge : 7 / 8 ≤ γ := by linarith [(abs_le.1 hγ).1]
    have hγ_le : γ ≤ 9 / 8 := by linarith [(abs_le.1 hγ).2]
    have hρ₁_ge : 7 / 8 ≤ ρ₁ := by linarith [(abs_le.1 hρ₁).1]
    have hρ₁_le : ρ₁ ≤ 9 / 8 := by linarith [(abs_le.1 hρ₁).2]
    have hρ₂_ge : 7 / 8 ≤ ρ₂ := by linarith [(abs_le.1 hρ₂).1]
    have hρ₂_le : ρ₂ ≤ 9 / 8 := by linarith [(abs_le.1 hρ₂).2]
    have hϖ_ge : 7 / 8 ≤ ϖ := by linarith [(abs_le.1 hϖ).1]
    have hϖ_le : ϖ ≤ 9 / 8 := by linarith [(abs_le.1 hϖ).2]
    have hγ_pos : 0 < γ := by linarith
    have hδBr : δ * (B + r) ≤ r / 8 := by
      have := mul_le_mul_of_nonneg_right hδ_r (by positivity : 0 ≤ B + r)
      have hne : (8 : ℝ) * (B + r) ≠ 0 := by positivity
      calc δ * (B + r) ≤ r / (8 * (B + r)) * (B + r) := this
        _ = r / 8 := by field_simp [hne]
    have hδB : δ * B ≤ r / 8 := by nlinarith
    have hxp'_le : |xp'| ≤ 5 * r / 8 := by
      have h1 : |xp'| ≤ |γ| * |xp| + |1 - γ| * |bp| := by
        calc |γ * xp + (1 - γ) * bp| ≤ |γ * xp| + |(1 - γ) * bp| := abs_add_le _ _
          _ = |γ| * |xp| + |1 - γ| * |bp| := by rw [abs_mul, abs_mul]
      have h1γ : |1 - γ| ≤ δ := by rw [abs_sub_comm]; exact hγ
      have hγ_abs : |γ| ≤ 1 + δ := by rw [abs_of_pos hγ_pos]; linarith [(abs_le.1 hγ).2]
      have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hγ
      have h2 : |γ| * |xp| ≤ (1 + δ) * (r / 2) :=
        mul_le_mul hγ_abs hpp (abs_nonneg _) (by linarith)
      have h3 : |1 - γ| * |bp| ≤ δ * B :=
        mul_le_mul h1γ hbp_le (abs_nonneg _) hδ_nn
      have h4 : δ * (r / 2) + δ * B ≤ r / 8 := by nlinarith [hδBr, hr]
      linarith
    have hf₂_xp' : |f₂ xp'| ≤ r / 4 := by
      have hmem : xp' ∈ Set.Icc (-r) r := abs_le.1 (by linarith)
      have h0mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr.le⟩
      have h1 := (lipschitzOnWith_iff_dist_le_mul.1 hf₂_lip) xp' hmem 0 h0mem
      rw [hf₂_0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
      change |f₂ xp'| ≤ (1 / 4 : ℝ) * |xp'| at h1
      linarith
    have hy'_le : |y'| ≤ r / 2 := by
      rw [show y' = (f₂ xp' - (1 - γ) * be) / γ from rfl, abs_div, abs_of_pos hγ_pos,
        div_le_iff₀ hγ_pos]
      have h1 : |f₂ xp' - (1 - γ) * be| ≤ |f₂ xp'| + |1 - γ| * |be| := by
        calc _ ≤ |f₂ xp'| + |(1 - γ) * be| := abs_sub _ _
          _ = |f₂ xp'| + |1 - γ| * |be| := by rw [abs_mul]
      have h1γ : |1 - γ| ≤ δ := by rw [abs_sub_comm]; exact hγ
      have h2 : |1 - γ| * |be| ≤ δ * B :=
        mul_le_mul h1γ hbe_le (abs_nonneg _) (by linarith [abs_nonneg (1 - γ)])
      have h3 : (7 / 8) * (r / 2) ≤ γ * (r / 2) := mul_le_mul_of_nonneg_right hγ_ge (by positivity)
      linarith
    have hxe_le : |xe| ≤ 5 * r / 8 := by
      have hdiff : |xe - y'| ≤ ε := by
        rcases hcase with ⟨_, hxe_i, _⟩ | ⟨_, hxe_i, _⟩ <;>
          exact abs_le.2 ⟨by linarith [hxe_i.1, hxe_i.2], by linarith [hxe_i.1, hxe_i.2]⟩
      have htri : |xe| ≤ |y'| + |xe - y'| := by
        calc |xe| = |y' + (xe - y')| := by ring_nf
          _ ≤ |y'| + |xe - y'| := abs_add_le _ _
      linarith
    set x'e : ℝ := γ * xe + (1 - γ) * be + de
    set x'p : ℝ := xp' + dp
    have hdp_abs : |dp| ≤ ε := abs_le.2 ⟨hdp.1.le, hdp.2.le⟩
    have hde_abs : |de| ≤ 3 * ε := by
      rcases hcase with ⟨_, _, hde_i⟩ | ⟨_, _, hde_i⟩ <;>
        exact abs_le.2 ⟨by linarith [hde_i.1, hde_i.2], by linarith [hde_i.1, hde_i.2]⟩
    have hx'p_le : |x'p| ≤ r := by
      calc |xp' + dp| ≤ |xp'| + |dp| := abs_add_le _ _
        _ ≤ 5 * r / 8 + ε := add_le_add hxp'_le hdp_abs
        _ ≤ r := by linarith
    have hx'e_le : |x'e| ≤ 2 * r := by
      have h1 : |γ * xe + (1 - γ) * be| ≤ |γ| * |xe| + |1 - γ| * |be| := by
        calc _ ≤ |γ * xe| + |(1 - γ) * be| := abs_add_le _ _
          _ = |γ| * |xe| + |1 - γ| * |be| := by rw [abs_mul, abs_mul]
      have h1γ : |1 - γ| ≤ δ := by rw [abs_sub_comm]; exact hγ
      have h2 : |1 - γ| * |be| ≤ δ * B :=
        mul_le_mul h1γ hbe_le (abs_nonneg _) (by linarith [abs_nonneg (1 - γ)])
      have h3 : |γ| * |xe| ≤ (9 / 8) * (5 * r / 8) := by
        rw [abs_of_pos hγ_pos]; exact mul_le_mul hγ_le hxe_le (abs_nonneg _) (by norm_num)
      calc |x'e| ≤ |γ * xe + (1 - γ) * be| + |de| := abs_add_le _ _
        _ ≤ (9 / 8) * (5 * r / 8) + r / 8 + 3 * ε := by linarith
        _ ≤ 2 * r := by linarith
    have hf₂_diff : |f₂ xp' - f₂ x'p| ≤ (1 / 4) * ε := by
      have h1 := (lipschitzOnWith_iff_dist_le_mul.1 hf₂_lip) xp' (abs_le.1 (by linarith)) x'p (abs_le.1 hx'p_le)
      rw [Real.dist_eq, Real.dist_eq] at h1
      change |f₂ xp' - f₂ x'p| ≤ (1 / 4 : ℝ) * |xp' - x'p| at h1
      have hsub : |xp' - x'p| = |dp| := by simp only [x'p]; rw [sub_add_cancel_left, abs_neg]
      rw [hsub] at h1; linarith
    -- Identify `w` and `w'` in `(e, perp2 e)` coordinates
    set w : Fin 2 → ℝ := fun l => xe * e l + xp * perp2 e l
    set w' : Fin 2 → ℝ := fun l => x'e * e l + x'p * perp2 e l
    have hw_eq : (fun l => bvec P th m z l + rot (pe, pp) l) = w := by
      funext l; rw [hb_dec]; simp only [rot, w, xe, xp]; ring
    have hw'_eq : (fun l => bvec P th m z l + (γ * rot (pe, pp) l + rot (de, dp) l)) = w' := by
      funext l; rw [hb_dec]; simp only [rot, w', x'e, x'p, xp', xe, xp]; ring
    set h₁ := hhat (1 / (2 * τ₁)) w (hstar P z)
    set h₂ := hhat (1 / (2 * τ₂)) w' (hstar P z)
    have hh₁_min : IsMinOn (proxObj P (1 / (2 * τ₁)) w (hstar P z)) Set.univ h₁ :=
      hsel.isMin _ (by positivity) w (hstar P z)
    have hh₂_min : IsMinOn (proxObj P (1 / (2 * τ₂)) w' (hstar P z)) Set.univ h₂ :=
      hsel.isMin _ (by positivity) w' (hstar P z)
    -- Opposite signs of `dot2 h₁ e` and `dot2 h₂ e`
    have hopp : (3 * J / 4) ≤ |ρ₂ * dot2 h₂ e - ϖ * ρ₁ * dot2 h₁ e| := by
      have hϖρ1_ge : 49 / 64 ≤ ϖ * ρ₁ := by
        have := mul_le_mul hϖ_ge hρ₁_ge (by norm_num) (by linarith)
        linarith
      have hsum_coeff : 3 / 2 ≤ ρ₂ + ϖ * ρ₁ := by linarith
      have hϖρ1_nn : 0 ≤ ϖ * ρ₁ := by linarith
      have hρ2_nn : 0 ≤ ρ₂ := by linarith
      rcases hcase with ⟨hcmp, hxe_i, hde_i⟩ | ⟨hcmp, hxe_i, hde_i⟩
      · have hh₁_ge : J / 2 ≤ dot2 h₁ e :=
          (hf₁_sign xe xp (by linarith) (by linarith) h₁ hh₁_min).1 (lt_of_le_of_lt hcmp hxe_i.1)
        have hx'e_lt : x'e < f₂ x'p := by
          have hlin : γ * xe + (1 - γ) * be - f₂ xp' = γ * (xe - y') := by
            simp only [y']; field_simp [hγ_pos.ne']; ring
          have h1 : x'e - f₂ x'p = γ * (xe - y') + de + (f₂ xp' - f₂ x'p) := by
            simp only [x'e]; linarith
          have h2 : γ * (xe - y') < (9 / 8) * ε :=
            mul_lt_mul' hγ_le (by linarith [hxe_i.2]) (by linarith [hxe_i.1]) (by norm_num)
          linarith [(abs_le.1 hf₂_diff).2, hde_i.2]
        have hh₂_le : dot2 h₂ e ≤ -(J / 2) :=
          (hf₂_sign x'e x'p hx'p_le hx'e_le h₂ hh₂_min).2 hx'e_lt
        have hneg : ρ₂ * dot2 h₂ e - ϖ * ρ₁ * dot2 h₁ e ≤ -(3 * J / 4) := by
          have h1 : ρ₂ * dot2 h₂ e ≤ ρ₂ * (-(J / 2)) := mul_le_mul_of_nonneg_left hh₂_le hρ2_nn
          have h2 : ϖ * ρ₁ * (J / 2) ≤ ϖ * ρ₁ * dot2 h₁ e := mul_le_mul_of_nonneg_left hh₁_ge hϖρ1_nn
          have h3 : (3 / 2) * (J / 2) ≤ (ρ₂ + ϖ * ρ₁) * (J / 2) :=
            mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
          linarith
        exact le_trans (by linarith) (neg_le_abs _)
      · have hh₁_le : dot2 h₁ e ≤ -(J / 2) :=
          (hf₁_sign xe xp (by linarith) (by linarith) h₁ hh₁_min).2 (lt_trans hxe_i.2 hcmp)
        have hx'e_gt : f₂ x'p < x'e := by
          have hlin : γ * xe + (1 - γ) * be - f₂ xp' = γ * (xe - y') := by
            simp only [y']; field_simp [hγ_pos.ne']; ring
          have h1 : x'e - f₂ x'p = γ * (xe - y') + de + (f₂ xp' - f₂ x'p) := by
            simp only [x'e]; linarith
          have h2 : γ * (y' - xe) < (9 / 8) * ε :=
            mul_lt_mul' hγ_le (by linarith [hxe_i.1]) (by linarith [hxe_i.2]) (by norm_num)
          linarith [(abs_le.1 hf₂_diff).1, hde_i.1]
        have hh₂_ge : J / 2 ≤ dot2 h₂ e :=
          (hf₂_sign x'e x'p hx'p_le hx'e_le h₂ hh₂_min).1 hx'e_gt
        have hpos : 3 * J / 4 ≤ ρ₂ * dot2 h₂ e - ϖ * ρ₁ * dot2 h₁ e := by
          have h1 : ρ₂ * (J / 2) ≤ ρ₂ * dot2 h₂ e := mul_le_mul_of_nonneg_left hh₂_ge hρ2_nn
          have h2 : ϖ * ρ₁ * dot2 h₁ e ≤ ϖ * ρ₁ * (-(J / 2)) := mul_le_mul_of_nonneg_left hh₁_le hϖρ1_nn
          have h3 : (3 / 2) * (J / 2) ≤ (ρ₂ + ϖ * ρ₁) * (J / 2) :=
            mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
          linarith
        exact hpos.trans (le_abs_self _)
    -- Bound the `w`/`w'` terms in `dot2 u e`
    set u : Fin 2 → ℝ := fun l =>
      a₂ * sHard P hhat th m τ₂ (fun l' => γ * rot (pe, pp) l' + rot (de, dp) l') z l -
        ϖ * a₁ * sHard P hhat th m τ₁ (rot (pe, pp)) z l
    have hu_eq : ∀ l, u l = ρ₂ * (h₂ l - w' l) - ϖ * ρ₁ * (h₁ l - w l) := fun l => by
      simp only [u, sHard, hw_eq, hw'_eq, h₁, h₂, ρ₁, ρ₂]
      have h1 : bvec P th m z l + (γ * rot (pe, pp) l + rot (de, dp) l) = w' l := congrFun hw'_eq l
      have h2 : bvec P th m z l + rot (pe, pp) l = w l := congrFun hw_eq l
      field_simp [hτ₁.ne', hτ₂.ne']; rw [← h1, ← h2]; ring
    have hw_dot : dot2 w e = xe := by
      have : dot2 w e = xe * dot2 e e + xp * dot2 (perp2 e) e := by
        simp only [w, dot2, Fin.sum_univ_two]; ring
      rw [this, he, show dot2 (perp2 e) e = dot2 e (perp2 e) from by simp only [dot2, Fin.sum_univ_two]; ring,
        he_o]; ring
    have hw'_dot : dot2 w' e = x'e := by
      have : dot2 w' e = x'e * dot2 e e + x'p * dot2 (perp2 e) e := by
        simp only [w', dot2, Fin.sum_univ_two]; ring
      rw [this, he, show dot2 (perp2 e) e = dot2 e (perp2 e) from by simp only [dot2, Fin.sum_univ_two]; ring,
        he_o]; ring
    have hu_dot : dot2 u e = (ρ₂ * dot2 h₂ e - ϖ * ρ₁ * dot2 h₁ e) -
        ((ρ₂ - ϖ * ρ₁) * xe + ρ₂ * (x'e - xe)) := by
      have h1 : dot2 u e = ρ₂ * (dot2 h₂ e - dot2 w' e) - ϖ * ρ₁ * (dot2 h₁ e - dot2 w e) := by
        simp only [dot2, hu_eq, Fin.sum_univ_two]; ring
      rw [h1, hw_dot, hw'_dot]; ring
    have herr_le : |(ρ₂ - ϖ * ρ₁) * xe + ρ₂ * (x'e - xe)| ≤ J / 4 := by
      have hdiff_c : |ρ₂ - ϖ * ρ₁| ≤ 4 * δ := by
        have : ρ₂ - ϖ * ρ₁ = (ρ₂ - 1) - (ϖ - 1) * ρ₁ - (ρ₁ - 1) := by ring
        rw [this]
        have h1 : |(ρ₂ - 1) - (ϖ - 1) * ρ₁ - (ρ₁ - 1)| ≤ |ρ₂ - 1| + |(ϖ - 1) * ρ₁| + |ρ₁ - 1| := by
          calc _ ≤ |(ρ₂ - 1) - (ϖ - 1) * ρ₁| + |ρ₁ - 1| := abs_sub _ _
            _ ≤ |ρ₂ - 1| + |(ϖ - 1) * ρ₁| + |ρ₁ - 1| := add_le_add (abs_sub _ _) le_rfl
        rw [abs_mul, abs_of_pos (by linarith : 0 < ρ₁)] at h1
        have h2 : |ϖ - 1| * ρ₁ ≤ δ * (9 / 8) := mul_le_mul hϖ hρ₁_le (by linarith) (by linarith [abs_nonneg (ϖ - 1)])
        have h3 : |ρ₂ - 1| ≤ δ := hρ₂
        have h4 : |ρ₁ - 1| ≤ δ := hρ₁
        have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hγ
        linarith
      have hx'e_diff : |x'e - xe| ≤ δ * (2 * r + B) + 3 * ε := by
        have : x'e - xe = (γ - 1) * (xe - be) + de := by simp only [x'e]; ring
        rw [this]
        have h1 : |xe - be| ≤ 2 * r + B := by
          calc |xe - be| ≤ |xe| + |be| := abs_sub _ _
            _ ≤ 2 * r + B := by linarith
        calc |(γ - 1) * (xe - be) + de| ≤ |(γ - 1) * (xe - be)| + |de| := abs_add_le _ _
          _ = |γ - 1| * |xe - be| + |de| := by rw [abs_mul]
          _ ≤ δ * (2 * r + B) + 3 * ε := add_le_add
              (mul_le_mul hγ h1 (abs_nonneg _) (by linarith [abs_nonneg (γ - 1)])) hde_abs
      have hδJ' : 6 * δ * (2 * r + B + 1) ≤ J / 8 := by
        have := mul_le_mul_of_nonneg_right hδ_J (by positivity : 0 ≤ 2 * r + B + 1)
        have hne : (48 : ℝ) * (2 * r + B + 1) ≠ 0 := by positivity
        have h1 : δ * (2 * r + B + 1) ≤ J / 48 := by
          calc δ * (2 * r + B + 1) ≤ J / (48 * (2 * r + B + 1)) * (2 * r + B + 1) := this
            _ = J / 48 := by field_simp [hne]
        linarith
      calc |(ρ₂ - ϖ * ρ₁) * xe + ρ₂ * (x'e - xe)|
          ≤ |(ρ₂ - ϖ * ρ₁) * xe| + |ρ₂ * (x'e - xe)| := abs_add_le _ _
        _ = |ρ₂ - ϖ * ρ₁| * |xe| + |ρ₂| * |x'e - xe| := by rw [abs_mul, abs_mul]
        _ ≤ (4 * δ) * (5 * r / 8) + (9 / 8) * (δ * (2 * r + B) + 3 * ε) := by
            rw [abs_of_pos (by linarith : 0 < ρ₂)]
            exact add_le_add
              (mul_le_mul hdiff_c hxe_le (abs_nonneg _) (by linarith [abs_nonneg (ρ₂ - ϖ * ρ₁)]))
              (mul_le_mul hρ₂_le hx'e_diff (abs_nonneg _) (by norm_num))
        _ ≤ 6 * δ * (2 * r + B + 1) + 6 * ε := by nlinarith [abs_nonneg (γ - 1)]
        _ ≤ J / 8 + J / 8 := add_le_add hδJ' (by linarith)
        _ = J / 4 := by ring
    have hu_dot_ge : J / 2 ≤ |dot2 u e| := by
      have htri : |ρ₂ * dot2 h₂ e - ϖ * ρ₁ * dot2 h₁ e| ≤
          |dot2 u e| + |(ρ₂ - ϖ * ρ₁) * xe + ρ₂ * (x'e - xe)| := by
        have : ρ₂ * dot2 h₂ e - ϖ * ρ₁ * dot2 h₁ e =
            dot2 u e + ((ρ₂ - ϖ * ρ₁) * xe + ρ₂ * (x'e - xe)) := by rw [hu_dot]; ring
        rw [this]; exact abs_add_le _ _
      linarith
    have hcs := dot2_cauchy_schwarz u e
    rw [he, mul_one] at hcs
    have hsum_eq : G (rot (pe, pp), rot (de, dp)) = dot2 u u := by
      simp only [G, u, dot2, sq]
    rw [hsum_eq]
    have hsq1 : (J / 2) ^ 2 ≤ |dot2 u e| ^ 2 := by
      have := mul_le_mul hu_dot_ge hu_dot_ge (by positivity) (abs_nonneg _)
      simpa only [sq] using this
    rw [sq_abs] at hsq1
    have hJ4 : J ^ 2 / 4 = (J / 2) ^ 2 := by ring
    linarith
  -- Integrate `hpoint` over `(de, dp)`, then `pe`, then `pp`
  rw [MeasureTheory.integral_prod _ hGrot_int]
  have houter_int : Integrable (fun u : ℝ × ℝ => ∫ d : ℝ × ℝ, G (rot u, rot d) ∂(μv.prod μv)) (μq.prod μq) :=
    hGrot_int.integral_prod_left
  rw [MeasureTheory.integral_prod_symm _ houter_int]
  -- Lower bound on inner `(de, dp)` integral for fixed `(pe, pp)` in the crossing strip
  have hinner_d : ∀ (pp pe : ℝ), |bp + pp| ≤ r / 2 →
      let xp := bp + pp
      let xp' := γ * xp + (1 - γ) * bp
      let y' := (f₂ xp' - (1 - γ) * be) / γ
      let xe := be + pe
      ((f₁ xp ≤ y' ∧ xe ∈ Set.Ioo y' (y' + ε)) ∨ (y' < f₁ xp ∧ xe ∈ Set.Ioo (y' - ε) y')) →
      (J ^ 2 / 4) * p0 ≤ ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) := by
    intro pp pe hpp xp xp' y' xe hstrip
    have hInt_d : Integrable (fun d : ℝ × ℝ => G (rot (pe, pp), rot d)) (μv.prod μv) := by
      refine Integrable.of_bound ((hG_meas.comp (measurable_const.prodMk hmp_v.measurable)).aestronglyMeasurable)
        CG (ae_of_all _ fun d => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn _)]; exact hCG _)
    set Ne : Set ℝ := if f₁ xp ≤ y' then Set.Ioo (-(3 * ε)) (-(2 * ε)) else Set.Ioo (2 * ε) (3 * ε)
    set Np : Set ℝ := Set.Ioo (-ε) ε
    have hNe_m : MeasurableSet Ne := by simp only [Ne]; split_ifs <;> exact measurableSet_Ioo
    have hNp_m : MeasurableSet Np := measurableSet_Ioo
    have hge_on : ∀ d ∈ Ne ×ˢ Np, J ^ 2 / 4 ≤ G (rot (pe, pp), rot d) := by
      rintro ⟨de, dp⟩ ⟨hde, hdp⟩
      refine hpoint pp pe de dp hpp ?_ hdp
      rcases hstrip with ⟨hc, hx⟩ | ⟨hc, hx⟩
      · left; exact ⟨hc, hx, by simpa only [Ne, if_pos hc] using hde⟩
      · right; exact ⟨hc, hx, by simpa only [Ne, if_neg (not_le.2 hc)] using hde⟩
    have hset_le : (J ^ 2 / 4) * (μv.prod μv).real (Ne ×ˢ Np) ≤
        ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) := by
      calc (J ^ 2 / 4) * (μv.prod μv).real (Ne ×ˢ Np)
          = ∫ _ in Ne ×ˢ Np, (J ^ 2 / 4 : ℝ) ∂(μv.prod μv) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ d in Ne ×ˢ Np, G (rot (pe, pp), rot d) ∂(μv.prod μv) :=
            MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hInt_d.integrableOn (hNe_m.prod hNp_m) hge_on
        _ ≤ ∫ d, G (rot (pe, pp), rot d) ∂(μv.prod μv) :=
            MeasureTheory.setIntegral_le_integral hInt_d (ae_of_all _ fun d => hG_nn _)
    have hprod_real : (μv.prod μv).real (Ne ×ˢ Np) = μv.real Ne * μv.real Np := by
      simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hNe_ge : (√(2 * Real.pi))⁻¹ * rexp (-(9 / 2)) ≤ μv.real Ne := by
      have hsimp : (√(2 * Real.pi * v))⁻¹ * rexp (-((3 * ε) ^ 2 / (2 * v))) * ε =
          (√(2 * Real.pi))⁻¹ * rexp (-(9 / 2)) := by
        have hsq : √(2 * Real.pi * v) = √(2 * Real.pi) * ε := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
        have hexp : (3 * ε) ^ 2 / (2 * v) = 9 / 2 := by
          rw [mul_pow, hε_sq]; field_simp [hv.ne']; ring
        rw [hsq, hexp, mul_inv]
        have hne : ε ≠ 0 := hε_pos.ne'
        field_simp [hne]
      by_cases hc : f₁ xp ≤ y'
      · simp only [Ne, if_pos hc]
        have h1 := gaussianReal_Ioo_ge hv (by positivity : 0 ≤ 3 * ε) (by linarith : -(3 * ε) ≤ -(2 * ε))
          (by rw [abs_neg, abs_of_pos (by positivity)]) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
        have hlen : -(2 * ε) - -(3 * ε) = ε := by ring
        rw [hlen, hsimp] at h1; exact h1
      · simp only [Ne, if_neg hc]
        have h1 := gaussianReal_Ioo_ge hv (by positivity : 0 ≤ 3 * ε) (by linarith : 2 * ε ≤ 3 * ε)
          (by rw [abs_of_pos (by positivity)]; linarith) (by rw [abs_of_pos (by positivity)])
        have hlen : 3 * ε - 2 * ε = ε := by ring
        rw [hlen, hsimp] at h1; exact h1
    have hNp_ge : 2 * (√(2 * Real.pi))⁻¹ * rexp (-(1 / 2)) ≤ μv.real Np := by
      have h1 := gaussianReal_Ioo_ge hv hε_pos.le (by linarith : -ε ≤ ε)
        (by rw [abs_neg, abs_of_pos hε_pos]) (by rw [abs_of_pos hε_pos])
      have hsimp : (√(2 * Real.pi * v))⁻¹ * rexp (-(ε ^ 2 / (2 * v))) * (ε - -ε) =
          2 * (√(2 * Real.pi))⁻¹ * rexp (-(1 / 2)) := by
        have hsq : √(2 * Real.pi * v) = √(2 * Real.pi) * ε := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
        have hexp : ε ^ 2 / (2 * v) = 1 / 2 := by rw [hε_sq]; field_simp [hv.ne']
        rw [hsq, hexp, mul_inv]
        have hne : ε ≠ 0 := hε_pos.ne'
        field_simp [hne]; ring
      rw [hsimp] at h1; exact h1
    have hp0_le : p0 ≤ (μv.prod μv).real (Ne ×ˢ Np) := by
      rw [hprod_real]
      exact mul_le_mul hNe_ge hNp_ge (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hp0_le (by positivity)).trans hset_le
  -- Lower bound on `pe` integral for fixed `pp` with `|bp + pp| ≤ r / 2`
  have hphi_le : ∀ (a b : ℝ), a ≤ b → |a| ≤ B + 2 * r → |b| ≤ B + 2 * r →
      φ0 * (b - a) ≤ μq.real (Set.Ioo a b) := by
    intro a b hab ha hb
    have h1 := gaussianReal_Ioo_ge hq_pos (by positivity : 0 ≤ B + 2 * r) hab ha hb
    have hden : (√(4 * Real.pi * Qw))⁻¹ ≤ (√(2 * Real.pi * q))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
    have hexp : rexp (-((B + 2 * r) ^ 2 / Qw)) ≤ rexp (-((B + 2 * r) ^ 2 / (2 * q))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hcoef : φ0 ≤ (√(2 * Real.pi * q))⁻¹ * rexp (-((B + 2 * r) ^ 2 / (2 * q))) :=
      mul_le_mul hden hexp (Real.exp_pos _).le (by positivity)
    exact (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.2 hab)).trans h1
  have hmid_pe : ∀ pp : ℝ, pp ∈ Set.Ioo (-(r / 2) - bp) (r / 2 - bp) →
      (J ^ 2 / 4) * p0 * φ0 * ε ≤ ∫ pe : ℝ, ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) ∂μq := by
    intro pp hpp_i
    have hpp : |bp + pp| ≤ r / 2 := abs_le.2 ⟨by linarith [hpp_i.1], by linarith [hpp_i.2]⟩
    set xp := bp + pp
    set xp' := γ * xp + (1 - γ) * bp
    set y' := (f₂ xp' - (1 - γ) * be) / γ
    -- Re-verify `|y'| ≤ r / 2`
    have hy'_le : |y'| ≤ r / 2 := by
      have hγ_ge : 7 / 8 ≤ γ := by linarith [(abs_le.1 hγ).1]
      have hγ_pos : 0 < γ := by linarith
      have h1γ : |1 - γ| ≤ δ := by rw [abs_sub_comm]; exact hγ
      have hδBr : δ * (B + r) ≤ r / 8 := by
        have := mul_le_mul_of_nonneg_right hδ_r (by positivity : 0 ≤ B + r)
        have hne : (8 : ℝ) * (B + r) ≠ 0 := by positivity
        calc δ * (B + r) ≤ r / (8 * (B + r)) * (B + r) := this
          _ = r / 8 := by field_simp [hne]
      have hδB : δ * B ≤ r / 8 := by nlinarith
      have hxp'_le : |xp'| ≤ r := by
        have h1 : |xp'| ≤ |γ| * |xp| + |1 - γ| * |bp| := by
          calc |γ * xp + (1 - γ) * bp| ≤ |γ * xp| + |(1 - γ) * bp| := abs_add_le _ _
            _ = |γ| * |xp| + |1 - γ| * |bp| := by rw [abs_mul, abs_mul]
        have h2 : |γ| * |xp| ≤ (9 / 8) * (r / 2) := by
          rw [abs_of_pos hγ_pos]; exact mul_le_mul (by linarith [(abs_le.1 hγ).2]) hpp (abs_nonneg _) (by norm_num)
        have h3 : |1 - γ| * |bp| ≤ δ * B := mul_le_mul h1γ hbp_le (abs_nonneg _) (by linarith [abs_nonneg (1 - γ)])
        linarith
      have hf₂_xp' : |f₂ xp'| ≤ r / 4 := by
        have h1 := (lipschitzOnWith_iff_dist_le_mul.1 hf₂_lip) xp' (abs_le.1 hxp'_le) 0 ⟨by linarith, hr.le⟩
        rw [hf₂_0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
        change |f₂ xp'| ≤ (1 / 4 : ℝ) * |xp'| at h1; linarith
      rw [show y' = (f₂ xp' - (1 - γ) * be) / γ from rfl, abs_div, abs_of_pos hγ_pos, div_le_iff₀ hγ_pos]
      have h1 : |f₂ xp' - (1 - γ) * be| ≤ |f₂ xp'| + |1 - γ| * |be| := by
        calc _ ≤ |f₂ xp'| + |(1 - γ) * be| := abs_sub _ _
          _ = |f₂ xp'| + |1 - γ| * |be| := by rw [abs_mul]
      have h2 : |1 - γ| * |be| ≤ δ * B := mul_le_mul h1γ hbe_le (abs_nonneg _) (by linarith [abs_nonneg (1 - γ)])
      have h3 : (7 / 8) * (r / 2) ≤ γ * (r / 2) := mul_le_mul_of_nonneg_right hγ_ge (by positivity)
      linarith
    set Ie : Set ℝ := if f₁ xp ≤ y' then Set.Ioo (y' - be) (y' + ε - be) else Set.Ioo (y' - ε - be) (y' - be)
    have hIe_m : MeasurableSet Ie := by simp only [Ie]; split_ifs <;> exact measurableSet_Ioo
    have hInt_pe : Integrable (fun pe : ℝ => ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv)) μq := by
      have hm_pe_fn : Measurable fun q : ℝ × (ℝ × ℝ) => G (rot (q.1, pp), rot q.2) :=
        hG_meas.comp ((hmp_q.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
          (hmp_v.measurable.comp measurable_snd))
      have hm_pe : StronglyMeasurable (fun pe : ℝ => ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv)) :=
        hm_pe_fn.stronglyMeasurable.integral_prod_right'
      refine Integrable.of_bound hm_pe.aestronglyMeasurable CG (ae_of_all _ fun pe => ?_)
      have hnn : 0 ≤ ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) :=
        MeasureTheory.integral_nonneg fun d => hG_nn _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv)
          ≤ ∫ _ : ℝ × ℝ, CG ∂(μv.prod μv) :=
            MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun d => hG_nn _) (integrable_const CG)
              (ae_of_all _ fun d => hCG _)
        _ = CG := by simp
    have hIe_ge : φ0 * ε ≤ μq.real Ie := by
      by_cases hc : f₁ xp ≤ y'
      · simp only [Ie, if_pos hc]
        have h1 := hphi_le (y' - be) (y' + ε - be) (by linarith)
          (by calc |y' - be| ≤ |y'| + |be| := abs_sub _ _
                _ ≤ B + 2 * r := by linarith)
          (by calc |y' + ε - be| ≤ |y' - be| + |ε| := by
                    have : y' + ε - be = (y' - be) + ε := by ring
                    rw [this]; exact abs_add_le _ _
                _ ≤ |y'| + |be| + ε := by linarith [abs_sub y' be, abs_of_pos hε_pos]
                _ ≤ B + 2 * r := by linarith)
        have hlen : y' + ε - be - (y' - be) = ε := by ring
        rwa [hlen] at h1
      · simp only [Ie, if_neg hc]
        have h1 := hphi_le (y' - ε - be) (y' - be) (by linarith)
          (by calc |y' - ε - be| ≤ |y' - be| + |ε| := by
                    have : y' - ε - be = (y' - be) - ε := by ring
                    rw [this]; exact abs_sub _ _
                _ ≤ |y'| + |be| + ε := by linarith [abs_sub y' be, abs_of_pos hε_pos]
                _ ≤ B + 2 * r := by linarith)
          (by calc |y' - be| ≤ |y'| + |be| := abs_sub _ _
                _ ≤ B + 2 * r := by linarith)
        have hlen : y' - be - (y' - ε - be) = ε := by ring
        rwa [hlen] at h1
    calc (J ^ 2 / 4) * p0 * φ0 * ε
        = ((J ^ 2 / 4) * p0) * (φ0 * ε) := by ring
      _ ≤ ((J ^ 2 / 4) * p0) * μq.real Ie := mul_le_mul_of_nonneg_left hIe_ge (by positivity)
      _ = ∫ _ in Ie, ((J ^ 2 / 4) * p0) ∂μq := by rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ pe in Ie, ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) ∂μq := by
          refine MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hInt_pe.integrableOn hIe_m fun pe hpe => hinner_d pp pe hpp ?_
          by_cases hc : f₁ xp ≤ y'
          · left; simp only [Ie, if_pos hc, Set.mem_Ioo] at hpe
            exact ⟨hc, by linarith, by linarith⟩
          · right; simp only [Ie, if_neg hc, Set.mem_Ioo] at hpe
            exact ⟨lt_of_not_ge hc, by linarith, by linarith⟩
      _ ≤ ∫ pe, ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) ∂μq :=
          MeasureTheory.setIntegral_le_integral hInt_pe (ae_of_all _ fun pe =>
            MeasureTheory.integral_nonneg fun d => hG_nn _)
  -- Finally integrate over `pp ∈ Set.Ioo (-(r/2) - bp) (r/2 - bp)`
  set Ip : Set ℝ := Set.Ioo (-(r / 2) - bp) (r / 2 - bp)
  have hIp_ge : φ0 * r ≤ μq.real Ip := by
    have h1 := hphi_le (-(r / 2) - bp) (r / 2 - bp) (by linarith)
      (by calc |-(r / 2) - bp| ≤ |-(r / 2)| + |bp| := abs_sub _ _
            _ = r / 2 + |bp| := by rw [abs_neg, abs_of_pos (by positivity)]
            _ ≤ B + 2 * r := by linarith)
      (by calc |r / 2 - bp| ≤ |r / 2| + |bp| := abs_sub _ _
            _ = r / 2 + |bp| := by rw [abs_of_pos (by positivity)]
            _ ≤ B + 2 * r := by linarith)
    have hlen : r / 2 - bp - (-(r / 2) - bp) = r := by ring
    rwa [hlen] at h1
  have houter_pp_int : Integrable (fun pp : ℝ => ∫ pe : ℝ, ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) ∂μq) μq :=
    houter_int.integral_prod_right
  calc (J ^ 2 / 4) * p0 * φ0 ^ 2 * r * ε
      = ((J ^ 2 / 4) * p0 * φ0 * ε) * (φ0 * r) := by ring
    _ ≤ ((J ^ 2 / 4) * p0 * φ0 * ε) * μq.real Ip := mul_le_mul_of_nonneg_left hIp_ge (by positivity)
    _ = ∫ _ in Ip, ((J ^ 2 / 4) * p0 * φ0 * ε) ∂μq := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ pp in Ip, ∫ pe : ℝ, ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) ∂μq ∂μq :=
        MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          houter_pp_int.integrableOn measurableSet_Ioo hmid_pe
    _ ≤ ∫ pp, ∫ pe : ℝ, ∫ d : ℝ × ℝ, G (rot (pe, pp), rot d) ∂(μv.prod μv) ∂μq ∂μq :=
        MeasureTheory.setIntegral_le_integral houter_pp_int (ae_of_all _ fun pp =>
          MeasureTheory.integral_nonneg fun pe => MeasureTheory.integral_nonneg fun d => hG_nn _)

private lemma crossing_lb (P : Params) (hω1 : P.ω < 1) {α : ℝ} (hα : 0 < α) (th m τ : ℝ)
    (hτ : 1 / (2 * P.σ ^ 2 * aMax P) < τ) (haM : 0 < aMax P)
    {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {Qw : ℝ} (hQw : 0 < Qw) :
    ∃ η δ ε₀ c : ℝ, 0 < η ∧ 0 < δ ∧ 0 < ε₀ ∧ 0 < c ∧
      ∀ τ₁ τ₂ a₁ a₂ q γ v ϖ : ℝ,
        0 < τ₁ → 0 < τ₂ →
        |1 / (2 * τ₁) - 1 / (2 * τ)| ≤ η → |1 / (2 * τ₂) - 1 / (2 * τ)| ≤ η →
        |a₁ / τ₁ - 1| ≤ δ → |a₂ / τ₂ - 1| ≤ δ → |γ - 1| ≤ δ → |ϖ - 1| ≤ δ →
        Qw / 2 ≤ q → q ≤ 2 * Qw → 0 < v → √v ≤ ε₀ →
        c * √v ≤ α * ∫ q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
          ∑ l : Fin 2, (a₂ * sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l -
            ϖ * a₁ * sHard P hhat th m τ₁ q3.2.1 q3.1 l) ^ 2
          ∂(zLaw.prod ((gaussV (E := Fin 2) q.toNNReal).prod (gaussV (E := Fin 2) v.toNNReal))) := by
  have hσ2 : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  set Λ : ℝ := 1 / (2 * τ)
  have hΛ : 0 < Λ := by positivity
  have hΛm : Λ < P.σ ^ 2 * aMax P := by
    have h1 : 1 / (2 * P.σ ^ 2 * aMax P) < τ := hτ
    have h2 : 1 < τ * (2 * P.σ ^ 2 * aMax P) := (div_lt_iff₀ (by positivity)).1 h1
    rw [show Λ = 1 / (2 * τ) from rfl, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨η, hη_pos, Z0, hZ0_m, hZ0_pos, J, r, B, hJ, hr, hB, hZ0⟩ :=
    lem_jump_c P hω1 hΛ hΛm th m (L := 1 / 4) (by norm_num) (by norm_num)
  set δ : ℝ := min (1 / 8) (min (r / (8 * (B + r))) (J / (48 * (2 * r + B + 1))))
  set ε₀ : ℝ := min (r / 8) (J / 48)
  set φ0 : ℝ := (√(4 * Real.pi * Qw))⁻¹ * rexp (-((B + 2 * r) ^ 2 / Qw))
  set p0 : ℝ := ((√(2 * Real.pi))⁻¹ * rexp (-(9 / 2))) * (2 * (√(2 * Real.pi))⁻¹ * rexp (-(1 / 2)))
  have hZ0_real_pos : 0 < zLaw.real Z0 :=
    ENNReal.toReal_pos hZ0_pos.ne' (measure_ne_top zLaw Z0)
  set c : ℝ := α * zLaw.real Z0 * ((J ^ 2 / 4) * p0 * φ0 ^ 2 * r)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hc_pos : 0 < c := by have := Real.pi_pos; positivity
  refine ⟨η, δ, ε₀, c, hη_pos, hδ_pos, hε₀_pos, hc_pos, ?_⟩
  intro τ₁ τ₂ a₁ a₂ q γ v ϖ hτ₁ hτ₂ hΛ₁ hΛ₂ hρ₁ hρ₂ hγ hϖ hq1 hq2 hv hε
  set μpd := (gaussV (E := Fin 2) q.toNNReal).prod (gaussV (E := Fin 2) v.toNNReal)
  set H : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q3 =>
    ∑ l : Fin 2, (a₂ * sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l -
      ϖ * a₁ * sHard P hhat th m τ₁ q3.2.1 q3.1 l) ^ 2
  have hH_nn : ∀ q3, 0 ≤ H q3 := fun q3 => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH_meas : Measurable H := by
    have hlin : Measurable fun q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        fun l' : Fin 2 => γ * q3.2.1 l' + q3.2.2 l' :=
      Measurable.of_eval fun l' =>
        (measurable_const.mul ((measurable_pi_apply l').comp (measurable_fst.comp measurable_snd))).add
          ((measurable_pi_apply l').comp (measurable_snd.comp measurable_snd))
    refine Finset.measurable_sum Finset.univ fun l _ => Measurable.pow_const ?_ 2
    have h1 : Measurable fun q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l :=
      (measurable_pi_apply l).comp ((sHard_measurable P hsel th m τ₂).comp
        (hlin.prodMk measurable_fst))
    have h2 : Measurable fun q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        sHard P hhat th m τ₁ q3.2.1 q3.1 l :=
      (measurable_pi_apply l).comp ((sHard_measurable P hsel th m τ₁).comp
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
    exact (measurable_const.mul h1).sub (measurable_const.mul h2)
  have hH_int : Integrable H (zLaw.prod μpd) := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable
      (2 * (|a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁)) ^ 2) (ae_of_all _ fun q3 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn q3)]
    simp only [H, Fin.sum_univ_two]
    have hbd : ∀ l : Fin 2, (a₂ * sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l -
        ϖ * a₁ * sHard P hhat th m τ₁ q3.2.1 q3.1 l) ^ 2 ≤
        (|a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁)) ^ 2 := fun l => by
      have h1 : |a₂ * sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l -
          ϖ * a₁ * sHard P hhat th m τ₁ q3.2.1 q3.1 l| ≤
          |a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁) := by
        calc _ ≤ |a₂ * sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l| +
              |ϖ * a₁ * sHard P hhat th m τ₁ q3.2.1 q3.1 l| := abs_sub _ _
          _ = |a₂| * |sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l| +
              |ϖ * a₁| * |sHard P hhat th m τ₁ q3.2.1 q3.1 l| := by rw [abs_mul, abs_mul]
          _ ≤ _ := add_le_add
              (mul_le_mul_of_nonneg_left (sHard_abs_le P hsel th m hτ₂ _ q3.1 l) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (sHard_abs_le P hsel th m hτ₁ _ q3.1 l) (abs_nonneg _))
      have hnn : 0 ≤ |a₂| * (2 * P.σ / √τ₂) + |ϖ * a₁| * (2 * P.σ / √τ₁) := by
        have := P.hσ; positivity
      nlinarith [sq_abs (a₂ * sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l -
          ϖ * a₁ * sHard P hhat th m τ₁ q3.2.1 q3.1 l),
        abs_nonneg (a₂ * sHard P hhat th m τ₂ (fun l' => γ * q3.2.1 l' + q3.2.2 l') q3.1 l -
          ϖ * a₁ * sHard P hhat th m τ₁ q3.2.1 q3.1 l)]
    linarith [hbd 0, hbd 1]
  rw [MeasureTheory.integral_prod _ hH_int]
  have houter_int : Integrable (fun z => ∫ pd, H (z, pd) ∂μpd) zLaw := hH_int.integral_prod_left
  have hge_Z0 : ∀ z ∈ Z0, (J ^ 2 / 4) * p0 * φ0 ^ 2 * r * √v ≤ ∫ pd, H (z, pd) ∂μpd := by
    intro z hz
    obtain ⟨hb, e, he, hΛ_fn⟩ := hZ0 z hz
    obtain ⟨f₁, hf₁_0, hf₁_lip, _, hf₁_sign⟩ := hΛ_fn (1 / (2 * τ₁)) hΛ₁
    obtain ⟨f₂, hf₂_0, hf₂_lip, _, hf₂_sign⟩ := hΛ_fn (1 / (2 * τ₂)) hΛ₂
    exact crossing_lb_pointwise P th m hsel hJ hr hB hQw hb he hτ₁ hτ₂
      hf₁_0 hf₁_lip hf₁_sign hf₂_0 hf₂_lip hf₂_sign hρ₁ hρ₂ hγ hϖ hq1 hq2 hv hε
  have hint_ge : zLaw.real Z0 * ((J ^ 2 / 4) * p0 * φ0 ^ 2 * r * √v) ≤ ∫ z, ∫ pd, H (z, pd) ∂μpd ∂zLaw := by
    calc zLaw.real Z0 * ((J ^ 2 / 4) * p0 * φ0 ^ 2 * r * √v)
        = ∫ _ in Z0, ((J ^ 2 / 4) * p0 * φ0 ^ 2 * r * √v) ∂zLaw := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in Z0, ∫ pd, H (z, pd) ∂μpd ∂zLaw :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            houter_int.integrableOn hZ0_m hge_Z0
      _ ≤ ∫ z, ∫ pd, H (z, pd) ∂μpd ∂zLaw :=
          MeasureTheory.setIntegral_le_integral houter_int (ae_of_all _ fun z =>
            MeasureTheory.integral_nonneg fun pd => hH_nn (z, pd))
  calc c * √v = α * (zLaw.real Z0 * ((J ^ 2 / 4) * p0 * φ0 ^ 2 * r * √v)) := by simp only [c]; ring
    _ ≤ α * ∫ z, ∫ pd, H (z, pd) ∂μpd ∂zLaw := mul_le_mul_of_nonneg_left hint_ge hα.le

/-- **`prop:noconv`** (a) (no two-time convergence, any schedule). Fix `θ', m` and `τ > 1/(2σ² a_max)`. For any measurable
selection `ĥ`, admissible `s₀`, and `τ_t, a_t > 0` with `τ_t, a_t → τ`, run the unsmoothed recursion with `K_{t,t} > 0`
(`t ≥ 1`). Then `v_t > 0` for all `t ≥ 2`, and the recursion does not converge in the two-time sense to any `Q > 0`. -/
theorem prop_noconv_a (P : Params) (hω1 : P.ω < 1) {α : ℝ} (hα : 0 < α) (th m τ : ℝ) (hτ : 1 / (2 * P.σ ^ 2 * aMax P) < τ)
    (haM : 0 < aMax P) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0) {τs as : ℕ → ℝ}
    (hτs : ∀ t, 0 < τs t) (has : ∀ t, 0 < as t) (hτl : Tendsto τs atTop (𝓝 τ)) (hal : Tendsto as atTop (𝓝 τ))
    {K : ℕ → ℕ → ℝ} (hK : ∀ T, IsSE α T (Kfin K T) as (sSched P hhat th m s0 τs)) (hpos : ∀ t, 1 ≤ t → 0 < K t t) :
    (∀ t, 2 ≤ t → 0 < vRes K t) ∧ ∀ Q : ℝ, 0 < Q → ¬ TwoTimeConv P α th m hhat s0 τs as K Q := by
  have hv_pos : ∀ t, 2 ≤ t → 0 < vRes K t := vRes_pos_all P hα th m hsel hs0 hτs has hK hpos
  refine ⟨hv_pos, fun Q hQ hconv => ?_⟩
  obtain ⟨_, _, hKdiag, hKoff⟩ := hconv
  have hσ2 : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  obtain ⟨η, δ, ε₀, c, hη, hδ, hε₀, hc, hcross⟩ := crossing_lb P hω1 hα th m τ hτ haM hsel hQ
  -- Limits of `1/(2τ_t)`, `a_t/τ_t`, `K_{t,t-1}/K_{t-1,t-1}`, `vRes K t`
  have hΛ_lim : Tendsto (fun t => 1 / (2 * τs t)) atTop (𝓝 (1 / (2 * τ))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hτl) (by positivity)
  have hρ_lim : Tendsto (fun t => as t / τs t) atTop (𝓝 1) := by
    have h : Tendsto (fun t => as t / τs t) atTop (𝓝 (τ / τ)) := hal.div hτl hτ_pos.ne'
    rwa [div_self hτ_pos.ne'] at h
  have hKprev_lim : Tendsto (fun t => K (t - 1) (t - 1)) atTop (𝓝 Q) :=
    hKdiag.comp (tendsto_sub_atTop_nat 1)
  have hKoff_shift : Tendsto (fun t => K t (t - 1)) atTop (𝓝 Q) := by
    have h1 := hKoff.comp (tendsto_sub_atTop_nat 1)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp [Nat.sub_add_cancel ht]
  have hγ_lim : Tendsto (fun t => K t (t - 1) / K (t - 1) (t - 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun t => K t (t - 1) / K (t - 1) (t - 1)) atTop (𝓝 (Q / Q)) :=
      hKoff_shift.div hKprev_lim hQ.ne'
    rwa [div_self hQ.ne'] at h
  have hv_lim : Tendsto (fun t => vRes K t) atTop (𝓝 0) := by
    unfold vRes
    have h1 : Tendsto (fun t => K t t - K t (t - 1) ^ 2 / K (t - 1) (t - 1)) atTop (𝓝 (Q - Q ^ 2 / Q)) :=
      hKdiag.sub ((hKoff_shift.pow 2).div hKprev_lim hQ.ne')
    have hQ0 : Q - Q ^ 2 / Q = 0 := by field_simp [hQ.ne']; ring
    rwa [hQ0] at h1
  -- Eventually all crossing hypotheses hold and `vRes K t < min (ε₀^2) ((c/2)^2)`
  have hev : ∀ᶠ t : ℕ in atTop,
      2 ≤ t ∧
      |1 / (2 * τs (t - 1)) - 1 / (2 * τ)| ≤ η ∧ |1 / (2 * τs t) - 1 / (2 * τ)| ≤ η ∧
      |as (t - 1) / τs (t - 1) - 1| ≤ δ ∧ |as t / τs t - 1| ≤ δ ∧
      |K t (t - 1) / K (t - 1) (t - 1) - 1| ≤ δ ∧
      |K (t + 1) t / K t t - 1| ≤ δ ∧
      Q / 2 ≤ K (t - 1) (t - 1) ∧ K (t - 1) (t - 1) ≤ 2 * Q ∧
      vRes K t < min (ε₀ ^ 2) ((c / 2) ^ 2) := by
    have h1 : ∀ᶠ t in atTop, |1 / (2 * τs t) - 1 / (2 * τ)| ≤ η := by
      filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hΛ_lim η hη)] with t ht
      exact (Real.dist_eq _ _ ▸ ht).le
    have h1' : ∀ᶠ t in atTop, |1 / (2 * τs (t - 1)) - 1 / (2 * τ)| ≤ η :=
      (tendsto_sub_atTop_nat 1).eventually h1
    have h2 : ∀ᶠ t in atTop, |as t / τs t - 1| ≤ δ := by
      filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hρ_lim δ hδ)] with t ht
      exact (Real.dist_eq _ _ ▸ ht).le
    have h2' : ∀ᶠ t in atTop, |as (t - 1) / τs (t - 1) - 1| ≤ δ :=
      (tendsto_sub_atTop_nat 1).eventually h2
    have h3 : ∀ᶠ t in atTop, |K t (t - 1) / K (t - 1) (t - 1) - 1| ≤ δ := by
      filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hγ_lim δ hδ)] with t ht
      exact (Real.dist_eq _ _ ▸ ht).le
    have h3' : ∀ᶠ t in atTop, |K (t + 1) t / K t t - 1| ≤ δ := by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually h3] with t ht
      simpa [Nat.add_sub_cancel] using ht
    have h4 : ∀ᶠ t in atTop, Q / 2 ≤ K (t - 1) (t - 1) ∧ K (t - 1) (t - 1) ≤ 2 * Q := by
      filter_upwards [hKprev_lim.eventually (Ioo_mem_nhds (by linarith : Q / 2 < Q) (by linarith : Q < 2 * Q))]
        with t ht; exact ⟨ht.1.le, ht.2.le⟩
    have h5 : ∀ᶠ t in atTop, vRes K t < min (ε₀ ^ 2) ((c / 2) ^ 2) :=
      hv_lim.eventually (Iio_mem_nhds (lt_min (sq_pos_of_pos hε₀) (sq_pos_of_pos (half_pos hc))))
    filter_upwards [eventually_ge_atTop 2, h1', h1, h2', h2, h3, h3', h4, h5] with
      t ht h1' h1 h2' h2 h3 h3' h4 h5
    exact ⟨ht, h1', h1, h2', h2, h3, h3', h4.1, h4.2, h5⟩
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 hev
  -- For every `t ≥ t0`, `vRes K (t + 1) ≥ 2 * vRes K t`
  have hstep : ∀ t, t0 ≤ t → 2 * vRes K t ≤ vRes K (t + 1) := by
    intro t ht
    obtain ⟨ht2, hΛ1, hΛ2, hρ1, hρ2, hγt, hγt1, hq1, hq2, hv_lt⟩ := ht0 t ht
    have hvt_pos : 0 < vRes K t := hv_pos t ht2
    have hsqrt_le : √(vRes K t) ≤ ε₀ := by
      rw [Real.sqrt_le_iff]; exact ⟨hε₀.le, (hv_lt.trans_le (min_le_left _ _)).le⟩
    have hcross_t := hcross (τs (t - 1)) (τs t) (as (t - 1)) (as t) (K (t - 1) (t - 1))
      (K t (t - 1) / K (t - 1) (t - 1)) (vRes K t) (K (t + 1) t / K t t)
      (hτs _) (hτs _) hΛ1 hΛ2 hρ1 hρ2 hγt hγt1 hq1 hq2 hvt_pos hsqrt_le
    -- Rewrite the RHS of `hcross_t` as `vRes K (t + 1)` via `se_diff_sq_eq` + `seLaw_pair_eq`
    have hM := Kfin_posSemidef P hα th m hsel hs0 hτs (hK (t + 1))
    have hdiff := se_diff_sq_eq P th m hsel hs0 hτs (t := t) (by omega) (hK (t + 1)) (K (t + 1) t / K t t)
    have hKtt_pos : 0 < K t t := hpos t (by omega)
    have hKmm_pos : 0 < K (t - 1) (t - 1) := hpos (t - 1) (by omega)
    have hlhs : K (t + 1) (t + 1) - 2 * (K (t + 1) t / K t t) * K (t + 1) t +
        (K (t + 1) t / K t t) ^ 2 * K t t = vRes K (t + 1) := by
      simp only [vRes, Nat.add_sub_cancel]; field_simp [hKtt_pos.ne']; ring
    rw [hlhs] at hdiff
    obtain ⟨_, hpair⟩ := seLaw_pair_eq hM ⟨t - 1, by omega⟩ ⟨t, by omega⟩ hKmm_pos
    simp only [Kfin] at hpair
    have hst_eq : sSched P hhat th m s0 τs t = sHard P hhat th m (τs t) := by
      cases t with | zero => omega | succ k => rfl
    have hstm_eq : sSched P hhat th m s0 τs (t - 1) = sHard P hhat th m (τs (t - 1)) := by
      cases h : t - 1 with | zero => omega | succ k => rfl
    set F : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q3 =>
      ∑ l : Fin 2, (as t * sHard P hhat th m (τs t) q3.2.2 q3.1 l -
        (K (t + 1) t / K t t) * as (t - 1) * sHard P hhat th m (τs (t - 1)) q3.2.1 q3.1 l) ^ 2
    have hF_meas : Measurable F := by
      refine Finset.measurable_sum Finset.univ fun l _ => Measurable.pow_const ?_ 2
      have h1 : Measurable fun q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          sHard P hhat th m (τs t) q3.2.2 q3.1 l :=
        (measurable_pi_apply l).comp ((sHard_measurable P hsel th m (τs t)).comp
          ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
      have h2 : Measurable fun q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          sHard P hhat th m (τs (t - 1)) q3.2.1 q3.1 l :=
        (measurable_pi_apply l).comp ((sHard_measurable P hsel th m (τs (t - 1))).comp
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
      exact (measurable_const.mul h1).sub (measurable_const.mul h2)
    have hm_trip : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (t + 2))) =>
        (ω.1, Pat ω.2 ⟨t - 1, by omega⟩, Pat ω.2 ⟨t, by omega⟩) :=
      measurable_fst.prodMk (((pat_measurable (T := t + 1) ⟨t - 1, by omega⟩).comp measurable_snd).prodMk
        ((pat_measurable (T := t + 1) ⟨t, by omega⟩).comp measurable_snd))
    have hm_aff : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (q.1, q.2.1, fun l => (K t (t - 1) / K (t - 1) (t - 1)) * q.2.1 l + q.2.2 l) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun l =>
        (measurable_const.mul ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))).add
          ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))))
    have hint_eq : ∫ ω, F (ω.1, Pat ω.2 ⟨t - 1, by omega⟩, Pat ω.2 ⟨t, by omega⟩) ∂seLaw (t + 1) (Kfin K (t + 1)) =
        ∫ q3, F (q3.1, q3.2.1, fun l => (K t (t - 1) / K (t - 1) (t - 1)) * q3.2.1 l + q3.2.2 l)
          ∂(zLaw.prod ((gaussV (E := Fin 2) (K (t - 1) (t - 1)).toNNReal).prod
            (gaussV (E := Fin 2) (vRes K t).toNNReal))) := by
      rw [← integral_map hm_trip.aemeasurable hF_meas.aestronglyMeasurable,
          hpair, integral_map hm_aff.aemeasurable hF_meas.aestronglyMeasurable]
      rfl
    have hv_ge : c * √(vRes K t) ≤ vRes K (t + 1) := by
      rw [hdiff, hst_eq, hstm_eq]
      exact hcross_t.trans_eq (congrArg (α * ·) hint_eq.symm)
    have hsqrt_lt : √(vRes K t) < c / 2 := by
      have h1 : vRes K t < (c / 2) ^ 2 := hv_lt.trans_le (min_le_right _ _)
      have h2 : (√(vRes K t)) ^ 2 < (c / 2) ^ 2 := by rwa [Real.sq_sqrt hvt_pos.le]
      nlinarith [Real.sqrt_nonneg (vRes K t)]
    have h2v : 2 * vRes K t ≤ c * √(vRes K t) := by
      have hsq : √(vRes K t) * √(vRes K t) = vRes K t := Real.mul_self_sqrt hvt_pos.le
      nlinarith [Real.sqrt_pos.2 hvt_pos]
    exact h2v.trans hv_ge
  -- Induction: `2 ^ k * vRes K t0 ≤ vRes K (t0 + k)` for all `k`, contradicting boundedness
  have hgrow : ∀ k : ℕ, (2 : ℝ) ^ k * vRes K t0 ≤ vRes K (t0 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (2 : ℝ) ^ (k + 1) * vRes K t0 = 2 * ((2 : ℝ) ^ k * vRes K t0) := by ring
        _ ≤ 2 * vRes K (t0 + k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ vRes K (t0 + k + 1) := hstep (t0 + k) (Nat.le_add_right t0 k)
        _ = vRes K (t0 + (k + 1)) := by ring_nf
  have hvt0_pos : 0 < vRes K t0 := hv_pos t0 (ht0 t0 le_rfl).1
  have hbound : ∀ k : ℕ, vRes K (t0 + k) < min (ε₀ ^ 2) ((c / 2) ^ 2) :=
    fun k => (ht0 (t0 + k) (Nat.le_add_right t0 k)).2.2.2.2.2.2.2.2.2
  obtain ⟨k, hk⟩ := exists_nat_gt (min (ε₀ ^ 2) ((c / 2) ^ 2) / vRes K t0)
  have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
  have hcontra : min (ε₀ ^ 2) ((c / 2) ^ 2) < (2 : ℝ) ^ k * vRes K t0 := by
    have h1 : min (ε₀ ^ 2) ((c / 2) ^ 2) < (k : ℝ) * vRes K t0 := (div_lt_iff₀ hvt0_pos).1 hk
    nlinarith
  linarith [hgrow k, hbound k]

/-- **`prop:noconv`** (b) (stationary constant step). Fix `θ', m` and `τ > 1/(2σ² a_max)`, let `Q > 0` solve
`Q = ατ²E|s^hard_τ(P;z)|²` (`P ∼ N(0, Q I₂)`), and run the recursion with `τ_t = τ`, `a_t = τ` for `t ≥ 1` and
`K_{1,1} = Q`. Then `K_{t,t} = Q` for `t ≥ 1`, and with `D_t = 2(Q − K_{t,t−1})` there are `c, D₀ > 0` with
`D_{t+1} ≥ c√D_t` whenever `D_t ≤ D₀` (`t ≥ 2`). -/
theorem prop_noconv_b (P : Params) (hω1 : P.ω < 1) {α : ℝ} (hα : 0 < α) (th m τ : ℝ) (hτ : 1 / (2 * P.σ ^ 2 * aMax P) < τ)
    (haM : 0 < aMax P) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {Q : ℝ} (hQ : 0 < Q)
    (hfix : Q = α * τ ^ 2 * ∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l ^ 2 ∂zPLaw Q)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0) (a0 : ℝ)
    {K : ℕ → ℕ → ℝ}
    (hK : ∀ T, IsSE α T (Kfin K T) (fun t => if t = 0 then a0 else τ) (sSched P hhat th m s0 fun _ => τ))
    (hK11 : K 1 1 = Q) :
    (∀ t, 1 ≤ t → K t t = Q) ∧
    (∃ c D0 : ℝ, 0 < c ∧ 0 < D0 ∧ ∀ t, 2 ≤ t → 2 * (Q - K t (t - 1)) ≤ D0 →
      c * √(2 * (Q - K t (t - 1))) ≤ 2 * (Q - K (t + 1) t)) := by
  have hσ2 : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  set as : ℕ → ℝ := fun t => if t = 0 then a0 else τ
  set τs : ℕ → ℝ := fun _ => τ
  have hτs : ∀ t, 0 < τs t := fun _ => hτ_pos
  -- Part 1: `K t t = Q` for all `t ≥ 1` by induction
  have hKdiag : ∀ t, 1 ≤ t → K t t = Q := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hK11
    | succ k hk ih =>
      have hM := Kfin_posSemidef P hα th m hsel hs0 hτs (hK (k + 1))
      let ik : Fin (k + 1) := ⟨k, by omega⟩
      have hse := (hK (k + 1)).2 ik ik
      have has_k : as k = τ := ite_eq_right (by omega)
      have hsk : sSched P hhat th m s0 τs k = sHard P hhat th m τ := by
        cases k with | zero => omega | succ k' => rfl
      have hmp := seLaw_eval_mp hM ik.castSucc
      have hMk : (Kfin K (k + 1)) ik.castSucc ik.castSucc = Q := by
        simpa only [Kfin, ik, Fin.val_castSucc] using ih
      rw [hMk] at hmp
      have hint_eq : ∫ ω, ∑ l : Fin 2, sHard P hhat th m τ (Pat ω.2 ik.castSucc) ω.1 l *
          sHard P hhat th m τ (Pat ω.2 ik.castSucc) ω.1 l ∂seLaw (k + 1) (Kfin K (k + 1)) =
          ∫ ω, ∑ l : Fin 2, sHard P hhat th m τ ω.2 ω.1 l ^ 2 ∂zPLaw Q := by
        have hg_m : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) =>
            ∑ l : Fin 2, sHard P hhat th m τ q.2 q.1 l ^ 2 :=
          Finset.measurable_sum Finset.univ fun l _ =>
            ((measurable_pi_apply l).comp ((sHard_measurable P hsel th m τ).comp
              (measurable_snd.prodMk measurable_fst))).pow_const 2
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_m.aestronglyMeasurable]
        exact MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => Finset.sum_congr rfl fun l _ => (sq _).symm)
      have hK_eq : K (k + 1) (k + 1) = α * τ * τ *
          ∫ ω, ∑ l : Fin 2, sHard P hhat th m τ (Pat ω.2 ik.castSucc) ω.1 l *
            sHard P hhat th m τ (Pat ω.2 ik.castSucc) ω.1 l ∂seLaw (k + 1) (Kfin K (k + 1)) := by
        simpa only [Kfin, ik, Fin.val_succ, has_k, hsk] using hse
      rw [hK_eq, hint_eq, show α * τ * τ = α * τ ^ 2 by ring, ← hfix]
  refine ⟨hKdiag, ?_⟩
  -- Part 2: Apply `crossing_lb` with `ϖ = 1`
  obtain ⟨η, δ, ε₀, c, hη, hδ, hε₀, hc, hcross⟩ := crossing_lb P hω1 hα th m τ hτ haM hsel hQ
  set D0 : ℝ := min (2 * Q) (min (2 * Q * δ) (ε₀ ^ 2))
  have hD0_pos : 0 < D0 := lt_min (by positivity) (lt_min (by positivity) (sq_pos_of_pos hε₀))
  refine ⟨c / √2, D0, by positivity, hD0_pos, ?_⟩
  intro t ht hDt_le
  set Dt : ℝ := 2 * (Q - K t (t - 1))
  have hKt : K t t = Q := hKdiag t (by omega)
  have hKm : K (t - 1) (t - 1) = Q := hKdiag (t - 1) (by omega)
  have hKt1 : K (t + 1) (t + 1) = Q := hKdiag (t + 1) (by omega)
  have hM := Kfin_posSemidef P hα th m hsel hs0 hτs (hK (t + 1))
  -- First show `0 ≤ D_{t+1}` and `0 ≤ D_t`
  have hdiff_t1 := se_diff_sq_eq P th m hsel hs0 hτs (t := t) (by omega) (hK (t + 1)) 1
  have hDt1_eq : 2 * (Q - K (t + 1) t) = K (t + 1) (t + 1) - 2 * 1 * K (t + 1) t + 1 ^ 2 * K t t := by
    rw [hKt1, hKt]; ring
  have hDt1_nn : 0 ≤ 2 * (Q - K (t + 1) t) := by
    rw [hDt1_eq, hdiff_t1]
    exact mul_nonneg hα.le (MeasureTheory.integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hDt_nn : 0 ≤ Dt := by
    have h1 : t - 1 + 1 = t := by omega
    have hKt_se : IsSE α (t - 1 + 1) (Kfin K (t - 1 + 1)) as (sSched P hhat th m s0 τs) :=
      h1.symm ▸ hK t
    have hdiff_t := se_diff_sq_eq P th m hsel hs0 hτs (t := t - 1) (by omega) hKt_se 1
    have h2 : Dt = K (t - 1 + 1) (t - 1 + 1) - 2 * 1 * K (t - 1 + 1) (t - 1) + 1 ^ 2 * K (t - 1) (t - 1) := by
      rw [h1]; simp only [Dt, hKt, hKm]; ring
    rw [h2, hdiff_t]
    exact mul_nonneg hα.le (MeasureTheory.integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hDt_nn with hDt0 | hDt_pos
  · rw [← hDt0, Real.sqrt_zero, mul_zero]; exact hDt1_nn
  -- When `0 < Dt ≤ D0`, `vRes K t = Dt - Dt^2 / (4 Q) ≥ Dt / 2 > 0`
  have hv_eq : vRes K t = Dt - Dt ^ 2 / (4 * Q) := by
    simp only [vRes, hKt, hKm, Dt]; field_simp [hQ.ne']; ring
  have hDt_2Q : Dt ≤ 2 * Q := hDt_le.trans (min_le_left _ _)
  have hDt_δ : Dt ≤ 2 * Q * δ := hDt_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hDt_ε : Dt ≤ ε₀ ^ 2 := hDt_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv_ge : Dt / 2 ≤ vRes K t := by
    rw [hv_eq]
    have h1 : Dt ^ 2 / (4 * Q) ≤ Dt / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  have hv_pos : 0 < vRes K t := lt_of_lt_of_le (half_pos hDt_pos) hv_ge
  have hv_le_ε : √(vRes K t) ≤ ε₀ := by
    rw [Real.sqrt_le_iff]
    refine ⟨hε₀.le, ?_⟩
    have h1 : vRes K t ≤ Dt := by
      rw [hv_eq]
      have hnn : 0 ≤ Dt ^ 2 / (4 * Q) := by positivity
      linarith
    exact h1.trans hDt_ε
  have hγ_bd : |K t (t - 1) / K (t - 1) (t - 1) - 1| ≤ δ := by
    rw [hKm]
    have h1 : K t (t - 1) / Q - 1 = -(Dt / (2 * Q)) := by simp only [Dt]; field_simp [hQ.ne']; ring
    rw [h1, abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hcross_t := hcross τ τ τ τ Q (K t (t - 1) / Q) (vRes K t) 1
    hτ_pos hτ_pos (by simp [hη.le]) (by simp [hη.le])
    (by simp [div_self hτ_pos.ne', hδ.le]) (by simp [div_self hτ_pos.ne', hδ.le])
    (by simpa [hKm] using hγ_bd) (by simp [hδ.le])
    (by linarith) (by linarith) hv_pos hv_le_ε
  -- Rewrite the RHS of `hcross_t` as `2 * (Q - K (t + 1) t)` via `se_diff_sq_eq` + `seLaw_pair_eq`
  obtain ⟨_, hpair⟩ := seLaw_pair_eq hM ⟨t - 1, by omega⟩ ⟨t, by omega⟩ (by simpa [Kfin, hKm] using hQ)
  simp only [Kfin, hKm] at hpair
  have hst_eq : sSched P hhat th m s0 τs t = sHard P hhat th m τ := by
    cases t with | zero => omega | succ k => rfl
  have hstm_eq : sSched P hhat th m s0 τs (t - 1) = sHard P hhat th m τ := by
    cases h : t - 1 with | zero => omega | succ k => rfl
  have hast_eq : as t = τ := ite_eq_right (by omega)
  have hastm_eq : as (t - 1) = τ := ite_eq_right (by omega)
  set F : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q3 =>
    ∑ l : Fin 2, (τ * sHard P hhat th m τ q3.2.2 q3.1 l -
      1 * τ * sHard P hhat th m τ q3.2.1 q3.1 l) ^ 2
  have hF_meas : Measurable F := by
    refine Finset.measurable_sum Finset.univ fun l _ => Measurable.pow_const ?_ 2
    have h1 : Measurable fun q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        sHard P hhat th m τ q3.2.2 q3.1 l :=
      (measurable_pi_apply l).comp ((sHard_measurable P hsel th m τ).comp
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
    have h2 : Measurable fun q3 : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        sHard P hhat th m τ q3.2.1 q3.1 l :=
      (measurable_pi_apply l).comp ((sHard_measurable P hsel th m τ).comp
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
    exact (measurable_const.mul h1).sub (measurable_const.mul h2)
  have hm_trip : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (t + 2))) =>
      (ω.1, Pat ω.2 ⟨t - 1, by omega⟩, Pat ω.2 ⟨t, by omega⟩) :=
    measurable_fst.prodMk (((pat_measurable (T := t + 1) ⟨t - 1, by omega⟩).comp measurable_snd).prodMk
      ((pat_measurable (T := t + 1) ⟨t, by omega⟩).comp measurable_snd))
  have hm_aff : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (q.1, q.2.1, fun l => (K t (t - 1) / Q) * q.2.1 l + q.2.2 l) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun l =>
      (measurable_const.mul ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))).add
        ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))))
  have hv_pair_eq : K t t - K t (t - 1) ^ 2 / Q = vRes K t := by simp only [vRes, hKm]
  rw [hv_pair_eq] at hpair
  have hint_eq : ∫ ω, F (ω.1, Pat ω.2 ⟨t - 1, by omega⟩, Pat ω.2 ⟨t, by omega⟩) ∂seLaw (t + 1) (Kfin K (t + 1)) =
      ∫ q3, F (q3.1, q3.2.1, fun l => (K t (t - 1) / Q) * q3.2.1 l + q3.2.2 l)
        ∂(zLaw.prod ((gaussV (E := Fin 2) Q.toNNReal).prod (gaussV (E := Fin 2) (vRes K t).toNNReal))) := by
    rw [← integral_map hm_trip.aemeasurable hF_meas.aestronglyMeasurable,
        hpair, integral_map hm_aff.aemeasurable hF_meas.aestronglyMeasurable]
  have hDt1_ge : c * √(vRes K t) ≤ 2 * (Q - K (t + 1) t) := by
    rw [hDt1_eq, hdiff_t1, hst_eq, hstm_eq, hast_eq, hastm_eq]
    exact hcross_t.trans_eq (congrArg (α * ·) hint_eq.symm)
  calc c / √2 * √Dt = c * √(Dt / 2) := by
        rw [Real.sqrt_div hDt_pos.le]; ring
    _ ≤ c * √(vRes K t) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_ge) hc.le
    _ ≤ 2 * (Q - K (t + 1) t) := hDt1_ge

/-- **`cor:noconv`** (`hyp:conv` fails). If every optimal `Λ` of the inner infimum at `(θ'⋆, m⋆, Q_{w⋆})` satisfies
`Λ < σ² a_max`, then `hyp:conv` does not hold there. (The paper's numerics give `Λ⋆ ≤ 0.081 < 0.095`.) -/
theorem cor_noconv (P : Params) (hω1 : P.ω < 1) {α : ℝ} (hα : 0 < α) (th m Qw : ℝ) (haM : 0 < aMax P)
    (hsmall : ∀ β Λ : ℝ, 0 < Λ →
      IsLeast ((fun L => eBracket P α th m Qw β L) '' Set.Ioi 0) (eBracket P α th m Qw β Λ) →
        Λ < P.σ ^ 2 * aMax P) :
    ¬ HypConv P α th m Qw := by
  rintro ⟨_, hQw, β, Λ, _, hΛ, _, hleast, _, hhat, hsel, s0, hs0, τs, as, hτs, has, hτl, hal, K, httc⟩
  have hΛm : Λ < P.σ ^ 2 * aMax P := hsmall β Λ hΛ hleast
  have hσ2 : 0 < P.σ ^ 2 := sq_pos_of_pos P.hσ
  have hτ : 1 / (2 * P.σ ^ 2 * aMax P) < 1 / (2 * Λ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact (prop_noconv_a P hω1 hα th m (1 / (2 * Λ)) hτ haM hsel hs0 hτs has hτl hal httc.1 httc.2.1).2
    Qw hQw httc

end FrozenCGMT.Attention
