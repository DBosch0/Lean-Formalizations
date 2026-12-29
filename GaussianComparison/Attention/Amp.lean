/-
Paper IV, `sec:ub` and `sec:limit`: the GAMP upper bound (`def:softprox`, `prop:ampub`), stationary points of the Gordon
bracket as fixed points of state evolution (`lem:se-fixed`), and achievability under two-time convergence (`prop:amp`).

**Status: proved, no `sorry`.** This file has the definitions and `softProx_adm`. `prop_ampub` is in `AmpUB.lean`, and
`lem_se_fixed`, `prop_amp` are in `SEFixed.lean`.

Formulation.
* *State evolution.* The array `K` of `prop:ampub` is defined in the paper by a recursion in which `K_{t+1,·}` involves
  only `P⁰, …, Pᵗ`. Here `K` is any matrix satisfying the recursion (`IsSE`); by induction on `t` there is exactly one.
  The law of `(z, P)` is `seLaw`: `z ∼ zLaw`, and, independently, the two coordinates of `(P⁰, …, P^T)` are independent
  centred Gaussian vectors of covariance `K` (`multivariateGaussian`). Output maps and step sizes are sequences
  indexed by `ℕ`; only `t < T` is used.
* *Measurable selection of the proximal map* (`lem:se-fixed`, `prop:amp`): a measurable `hhat` with
  `hhat Λ w h*` a minimiser of `h ↦ g(h,h*) + Λ|h − w|²`, for every `Λ > 0`. A minimiser exists since `g` is continuous
  and bounded.
* *The infinite recursion* of `prop:amp` is a function `K : ℕ → ℕ → ℝ` whose restriction to `{0,…,T}²` satisfies
  `IsSE` for every `T`.
* `lem:se-fixed`: `Φ(β,Λ,Q)` is `PhiFn`; stationarity is `HasFDerivAt Φ 0`. The paper's identification of
  `(eq:se-fixed)` with the state-evolution fixed point (with `τ_r = −Q/(αE⟨s,P⟩)`) is the last conjunct.
-/
import GaussianComparison.Attention.Upper
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

/-- `e` as a function of `(θ', m, Q_w)`. -/
def ePot3 (P : Params) (α : ℝ) (v : ℝ × ℝ × ℝ) : ℝ := ePot P α v.1 v.2.1 v.2.2

/-- The bracket of `eq:potential` at `(β, Λ)`: `−β√(2Q_w/α) + β²/(2Λ) + M_Λ`. -/
def eBracket (P : Params) (α th m Qw β Λ : ℝ) : ℝ := -β * √(2 * Qw / α) + β ^ 2 / (2 * Λ) + Menv P Λ th m Qw

/-- The ridge term `(λ/(2α))(θ'² + m² + Q/σ²)`. -/
def ridgeT (P : Params) (α th m Q : ℝ) : ℝ := P.lam / (2 * α) * (th ^ 2 + m ^ 2 + Q / P.σ ^ 2)

/-- `Φ(β,Λ,Q)` of `sec:limit`: the bracket plus the ridge term, at fixed `(θ', m)`. -/
def PhiFn (P : Params) (α th m : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  eBracket P α th m v.2.2 v.1 v.2.1 + ridgeT P α th m v.2.2

/-- The objective of the proximal map: `h ↦ g(h,h*) + Λ|h − w|²`. -/
def proxObj (P : Params) (Λ : ℝ) (w hs : Fin 2 → ℝ) (h : Fin 2 → ℝ) : ℝ :=
  gLoss P h hs + Λ * ∑ l, (h l - w l) ^ 2

/-- A measurable selection of minimisers of the proximal objective, for every `Λ > 0`. -/
structure ProxSel (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop where
  meas : ∀ Λ, Measurable fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ y.1 y.2
  isMin : ∀ Λ > 0, ∀ w hs, IsMinOn (proxObj P Λ w hs) Set.univ (hhat Λ w hs)

/-! ### `def:softprox` -/

/-- The unnormalised Gibbs density of `μ_p`: `exp(−β[g(b(z) + h, h*(z)) + |h − p|²/(2τ)])`. -/
def gibbsD (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) (h : Fin 2 → ℝ) : ℝ :=
  exp (-β * (gLoss P (fun l => bvec P th m z l + h l) (hstar P z) + (∑ l, (h l - p l) ^ 2) / (2 * τ)))

/-- **`def:softprox`**: `F_τ(p;z) = ∫ h μ_p(dh)`. -/
def softF (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ := fun l =>
  (∫ h, h l * gibbsD P th m β τ p z h) / ∫ h, gibbsD P th m β τ p z h

/-- **`def:softprox`**: `s_τ(p;z) = (F_τ(p;z) − p)/τ`. -/
def softProx (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun l => (softF P th m β τ p z l - p l) / τ

/-! ### State evolution -/

/-- The law of `(z, P)`: `z` standard on `ℝ⁴`, and the two coordinates of `(P⁰,…,P^T)` independent `N(0, K)`. -/
def seLaw (T : ℕ) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) :
    Measure ((Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1)))) :=
  zLaw.prod (Measure.pi fun _ => multivariateGaussian 0 K)

/-- `Pᵗ ∈ ℝ²`. -/
def Pat {T : ℕ} (Pv : Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) (t : Fin (T + 1)) : Fin 2 → ℝ := fun l => Pv l t

/-- `K` satisfies the state-evolution recursion of `prop:ampub` up to time `T`: `K_{0,r} = K_{t,0} = 0` and
`K_{t+1,r+1} = α a_t a_r E⟨s_t(Pᵗ;z), s_r(Pʳ;z)⟩` for `t, r < T`. -/
def IsSE (α : ℝ) (T : ℕ) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) (a : ℕ → ℝ)
    (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  (∀ t, K 0 t = 0 ∧ K t 0 = 0) ∧
  ∀ t r : Fin T, K t.succ r.succ = α * a t * a r *
    ∫ ω, ∑ l, s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l ∂seLaw T K

/-- Admissible output maps: jointly measurable, bounded, Lipschitz in the first argument uniformly in the second. -/
def AdmOut (s : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => s q.1 q.2) ∧
  (∃ B, ∀ p z l, |s p z l| ≤ B) ∧ ∃ Lc, ∀ z, LipschitzWith Lc fun p => s p z

/-- `U_amp = E g(b(z) + P^T + a_{T−1} s_{T−1}(P^{T−1};z), h*(z)) + (λ/(2α))(θ'² + m² + K_{T,T}/σ²)`. -/
def Uamp (P : Params) (α th m : ℝ) (T : ℕ) (hT : 0 < T) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ)
    (a : ℕ → ℝ) (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  (∫ ω, gLoss P (fun l => bvec P th m ω.1 l + Pat ω.2 (Fin.last T) l +
      a (T - 1) * s (T - 1) (Pat ω.2 ⟨T - 1, by omega⟩) ω.1 l) (hstar P ω.1) ∂seLaw T K) +
    ridgeT P α th m (K (Fin.last T) (Fin.last T))

private lemma integrable_exp_neg_sum_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : Fin 2 → ℝ => rexp (-c * ∑ l : Fin 2, u l ^ 2)) (volume : Measure (Fin 2 → ℝ)) := by
  have hmp : MeasurePreserving (fun u : Fin 2 → ℝ => (u 0, u 1))
      (volume : Measure (Fin 2 → ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))
  have h1 : Integrable (fun x : ℝ => rexp (-c * x ^ 2)) volume := integrable_exp_neg_mul_sq hc
  have hprod : Integrable (fun q : ℝ × ℝ => rexp (-c * q.1 ^ 2) * rexp (-c * q.2 ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := h1.mul_prod h1
  have hcomp := hmp.integrable_comp_of_integrable hprod
  refine hcomp.congr (ae_of_all _ fun u => ?_)
  simp only [Function.comp_apply, Fin.sum_univ_two, mul_add, Real.exp_add]

private lemma integral_exp_neg_sum_sq_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫ u : Fin 2 → ℝ, rexp (-c * ∑ l : Fin 2, u l ^ 2) := by
  have heq : (fun u : Fin 2 → ℝ => rexp (-c * ∑ l : Fin 2, u l ^ 2)) =
      fun u => ∏ l : Fin 2, rexp (-c * u l ^ 2) := by
    ext u; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => (volume : Measure ℝ))
    (f := fun _ x => rexp (-c * x ^ 2))
  change 0 < ∫ u : Fin 2 → ℝ, ∏ l : Fin 2, rexp (-c * u l ^ 2) ∂(Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
  rw [hprod, Fin.prod_univ_two, integral_gaussian c]
  positivity

private lemma sq_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x ^ 2 * rexp (-c * x ^ 2) ≤ (2 / c) * rexp (-(c / 2) * x ^ 2) := by
  have h1 : (c / 2) * x ^ 2 ≤ rexp ((c / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * x ^ 2)]
  have h2 : x ^ 2 * rexp (-c * x ^ 2) = (2 / c) * ((c / 2) * x ^ 2 * rexp (-(c / 2) * x ^ 2)) * rexp (-(c / 2) * x ^ 2) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    have hexp : -(c / 2) * x ^ 2 + -(c / 2) * x ^ 2 = -c * x ^ 2 := by ring
    rw [hexp]; field_simp [hc.ne']
  rw [h2]
  have h3 : (c / 2) * x ^ 2 * rexp (-(c / 2) * x ^ 2) ≤ 1 := by
    rw [show -(c / 2) * x ^ 2 = -((c / 2) * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)]
    exact h1
  calc 2 / c * (c / 2 * x ^ 2 * rexp (-(c / 2) * x ^ 2)) * rexp (-(c / 2) * x ^ 2)
      ≤ 2 / c * 1 * rexp (-(c / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (Real.exp_pos _).le
    _ = 2 / c * rexp (-(c / 2) * x ^ 2) := by ring

private lemma integrable_sum_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : Fin 2 → ℝ => (∑ l : Fin 2, u l ^ 2) * rexp (-c * ∑ l : Fin 2, u l ^ 2))
      (volume : Measure (Fin 2 → ℝ)) := by
  refine ((integrable_exp_neg_sum_sq (half_pos hc)).const_mul (4 / c)).mono' ?_ (ae_of_all _ fun u => ?_)
  · exact ((Finset.measurable_sum Finset.univ fun l _ => (measurable_pi_apply l).pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun l _ => (measurable_pi_apply l).pow_const 2)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)]
    have hsum : (∑ l : Fin 2, u l ^ 2) * rexp (-c * ∑ l : Fin 2, u l ^ 2) =
        u 0 ^ 2 * rexp (-c * u 0 ^ 2) * rexp (-c * u 1 ^ 2) +
        u 1 ^ 2 * rexp (-c * u 1 ^ 2) * rexp (-c * u 0 ^ 2) := by
      rw [Fin.sum_univ_two, mul_add, Real.exp_add]; ring
    rw [hsum]
    have h0 := sq_mul_exp_neg_le hc (u 0)
    have h1 := sq_mul_exp_neg_le hc (u 1)
    have he0 : rexp (-c * u 0 ^ 2) ≤ rexp (-(c / 2) * u 0 ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg (u 0)])
    have he1 : rexp (-c * u 1 ^ 2) ≤ rexp (-(c / 2) * u 1 ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg (u 1)])
    have hprod : rexp (-(c / 2) * u 0 ^ 2) * rexp (-(c / 2) * u 1 ^ 2) =
        rexp (-(c / 2) * ∑ l : Fin 2, u l ^ 2) := by
      rw [← Real.exp_add, Fin.sum_univ_two]; congr 1; ring
    have hA : u 0 ^ 2 * rexp (-c * u 0 ^ 2) * rexp (-c * u 1 ^ 2) ≤
        (2 / c) * rexp (-(c / 2) * ∑ l : Fin 2, u l ^ 2) := by
      rw [← hprod, ← mul_assoc]
      exact mul_le_mul h0 he1 (Real.exp_pos _).le (by positivity)
    have hB : u 1 ^ 2 * rexp (-c * u 1 ^ 2) * rexp (-c * u 0 ^ 2) ≤
        (2 / c) * rexp (-(c / 2) * ∑ l : Fin 2, u l ^ 2) := by
      rw [← hprod, mul_comm (rexp (-(c / 2) * u 0 ^ 2)), ← mul_assoc]
      exact mul_le_mul h1 he0 (Real.exp_pos _).le (by positivity)
    have h4c : 2 / c * rexp (-(c / 2) * ∑ l : Fin 2, u l ^ 2) +
        2 / c * rexp (-(c / 2) * ∑ l : Fin 2, u l ^ 2) =
        4 / c * rexp (-(c / 2) * ∑ l : Fin 2, u l ^ 2) := by ring
    linarith

private lemma gibbsD_pos (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) (h : Fin 2 → ℝ) :
    0 < gibbsD P th m β τ p z h := Real.exp_pos _

private lemma gibbsD_shift (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) (u : Fin 2 → ℝ) :
    gibbsD P th m β τ p z (p + u) =
      rexp (-β * gLoss P (fun l => bvec P th m z l + (p l + u l)) (hstar P z)) *
        rexp (-(β / (2 * τ)) * ∑ l : Fin 2, u l ^ 2) := by
  unfold gibbsD
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.add_apply, add_sub_cancel_left]
  ring

private lemma gibbsD_le_gauss (P : Params) (th m β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ)
    (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) (h : Fin 2 → ℝ) :
    gibbsD P th m β τ p z h ≤ rexp (-(β / (2 * τ)) * ∑ l : Fin 2, (h l - p l) ^ 2) := by
  unfold gibbsD
  apply Real.exp_le_exp.2
  have hg := gLoss_nonneg P (fun l => bvec P th m z l + h l) (hstar P z)
  have h1 : -β * (gLoss P (fun l => bvec P th m z l + h l) (hstar P z) +
      (∑ l, (h l - p l) ^ 2) / (2 * τ)) =
      -β * gLoss P (fun l => bvec P th m z l + h l) (hstar P z) +
      -(β / (2 * τ)) * ∑ l, (h l - p l) ^ 2 := by ring
  rw [h1]; nlinarith

private lemma gibbsD_ge_gauss (P : Params) (th m β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ)
    (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) (h : Fin 2 → ℝ) :
    rexp (-2 * β * P.σ ^ 2) * rexp (-(β / (2 * τ)) * ∑ l : Fin 2, (h l - p l) ^ 2) ≤
      gibbsD P th m β τ p z h := by
  unfold gibbsD
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hg := gLoss_le P (fun l => bvec P th m z l + h l) (hstar P z)
  have h1 : -β * (gLoss P (fun l => bvec P th m z l + h l) (hstar P z) +
      (∑ l, (h l - p l) ^ 2) / (2 * τ)) =
      -β * gLoss P (fun l => bvec P th m z l + h l) (hstar P z) +
      -(β / (2 * τ)) * ∑ l, (h l - p l) ^ 2 := by ring
  rw [h1]; nlinarith

private lemma continuous_gibbsD_h (P : Params) (th m β τ : ℝ) (p : Fin 2 → ℝ) (z : Fin 2 × Fin 2 → ℝ) :
    Continuous (fun h : Fin 2 → ℝ => gibbsD P th m β τ p z h) := by
  unfold gibbsD
  have hb : Continuous (fun h : Fin 2 → ℝ => fun i : Fin 2 => bvec P th m z i + h i) :=
    continuous_pi fun i => continuous_const.add (continuous_apply i)
  exact Real.continuous_exp.comp (continuous_const.mul
    (((continuous_gLoss P).comp (hb.prodMk continuous_const)).add
      ((continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).sub continuous_const).pow 2).div_const _)))

private lemma continuous_gibbsD_shift (P : Params) (th m β τ : ℝ) (u : Fin 2 → ℝ) :
    Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) =>
      gibbsD P th m β τ q.1 q.2 (q.1 + u)) := by
  simp_rw [gibbsD_shift]
  have hb : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) =>
      fun l : Fin 2 => bvec P th m q.2 l + (q.1 l + u l)) :=
    continuous_pi fun l => by
      unfold bvec hExpl
      exact ((continuous_const.mul ((continuous_const.mul ((continuous_apply (0, l)).comp continuous_snd)).add
        (continuous_const.mul ((continuous_apply (1, l)).comp continuous_snd)))).add continuous_const).add
        (((continuous_apply l).comp continuous_fst).add continuous_const)
  have hhs : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => hstar P q.2) :=
    continuous_pi fun l => by
      unfold hstar
      exact continuous_const.mul ((continuous_apply (0, l)).comp continuous_snd)
  exact (Real.continuous_exp.comp (continuous_const.mul ((continuous_gLoss P).comp (hb.prodMk hhs)))).mul
    continuous_const

set_option maxHeartbeats 400000 in
/-- The smoothed maps of `def:softprox` are admissible for `β, τ > 0` (`app:ampub`, Step 1). -/
theorem softProx_adm (P : Params) (th m β τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ) :
    AdmOut (softProx P th m β τ) := by
  set c : ℝ := β / (2 * τ)
  have hc : 0 < c := by positivity
  set γ : (Fin 2 → ℝ) → ℝ := fun u => rexp (-c * ∑ l : Fin 2, u l ^ 2)
  have hγ_int : Integrable γ volume := integrable_exp_neg_sum_sq hc
  have hγ_sq_int : Integrable (fun u => (∑ l : Fin 2, u l ^ 2) * γ u) volume :=
    integrable_sum_sq_mul_exp_neg hc
  have hγ_lin_int : ∀ l : Fin 2, Integrable (fun u => |u l| * γ u) volume := fun l => by
    refine (hγ_int.add hγ_sq_int).mono' ?_ (ae_of_all _ fun u => ?_)
    · exact ((continuous_abs.comp (continuous_apply l)).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_apply i).pow 2)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
      have h1 : |u l| ≤ 1 + ∑ i : Fin 2, u i ^ 2 := by
        have hsq : u l ^ 2 ≤ ∑ i : Fin 2, u i ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ l)
        nlinarith [sq_nonneg (|u l| - 1), sq_abs (u l)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * ∑ i : Fin 2, u i ^ 2)).le
      simpa only [Pi.add_apply, γ, add_mul, one_mul] using h2
  set I0 : ℝ := ∫ u : Fin 2 → ℝ, γ u
  have hI0_pos : 0 < I0 := integral_exp_neg_sum_sq_pos hc
  set I2 : ℝ := ∫ u : Fin 2 → ℝ, (∑ l : Fin 2, u l ^ 2) * γ u
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun u =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  -- Shifted integral representation of `Z` and `softProx`
  have hZ_eq : ∀ p z, ∫ h, gibbsD P th m β τ p z h = ∫ u, gibbsD P th m β τ p z (p + u) := fun p z =>
    (MeasureTheory.integral_add_left_eq_self (fun h => gibbsD P th m β τ p z h) p).symm
  have hZ_ge : ∀ p z, rexp (-2 * β * P.σ ^ 2) * I0 ≤ ∫ h, gibbsD P th m β τ p z h := fun p z => by
    rw [hZ_eq]
    have hmeas : AEStronglyMeasurable (fun u => gibbsD P th m β τ p z (p + u)) volume := by
      have hc1 : Continuous (fun u : Fin 2 → ℝ => gibbsD P th m β τ p z (p + u)) := by
        simp_rw [gibbsD_shift]
        have hb : Continuous (fun u : Fin 2 → ℝ => fun l : Fin 2 => bvec P th m z l + (p l + u l)) :=
          continuous_pi fun l => continuous_const.add (continuous_const.add (continuous_apply l))
        exact (Real.continuous_exp.comp (continuous_const.mul
          ((continuous_gLoss P).comp (hb.prodMk continuous_const)))).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ =>
            (continuous_apply l).pow 2)))
      exact hc1.aestronglyMeasurable
    have hint : Integrable (fun u => gibbsD P th m β τ p z (p + u)) volume :=
      hγ_int.mono' hmeas (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gibbsD_pos P th m β τ p z (p + u)).le]
        simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ p z (p + u))
    calc rexp (-2 * β * P.σ ^ 2) * I0
        = ∫ u, rexp (-2 * β * P.σ ^ 2) * γ u := (integral_const_mul _ _).symm
      _ ≤ ∫ u, gibbsD P th m β τ p z (p + u) :=
          integral_mono (hγ_int.const_mul _) hint fun u => by
            simpa [c, γ] using gibbsD_ge_gauss P th m β τ hβ hτ p z (p + u)
  have hZ_pos : ∀ p z, 0 < ∫ h, gibbsD P th m β τ p z h := fun p z =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hI0_pos) (hZ_ge p z)
  have hnum_eq : ∀ p z l, (∫ h, h l * gibbsD P th m β τ p z h) - p l * (∫ h, gibbsD P th m β τ p z h) =
      ∫ u, u l * gibbsD P th m β τ p z (p + u) := fun p z l => by
    have hshift := (MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun h => h l * gibbsD P th m β τ p z h) p).symm
    have hcm : p l * ∫ u, gibbsD P th m β τ p z (p + u) =
        ∫ u, p l * gibbsD P th m β τ p z (p + u) :=
      (MeasureTheory.integral_const_mul (p l) (fun u => gibbsD P th m β τ p z (p + u))).symm
    rw [hshift, hZ_eq p z, hcm]
    have hW_int : Integrable (fun u => gibbsD P th m β τ p z (p + u)) volume := by
      refine hγ_int.mono' ?_ (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gibbsD_pos P th m β τ p z (p + u)).le]
        simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ p z (p + u))
      have hc1 : Continuous (fun u : Fin 2 → ℝ => gibbsD P th m β τ p z (p + u)) := by
        simp_rw [gibbsD_shift]
        have hb : Continuous (fun u : Fin 2 → ℝ => fun l : Fin 2 => bvec P th m z l + (p l + u l)) :=
          continuous_pi fun l => continuous_const.add (continuous_const.add (continuous_apply l))
        exact (Real.continuous_exp.comp (continuous_const.mul
          ((continuous_gLoss P).comp (hb.prodMk continuous_const)))).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
            (continuous_apply i).pow 2)))
      exact hc1.aestronglyMeasurable
    have huW_int : Integrable (fun u => u l * gibbsD P th m β τ p z (p + u)) volume := by
      refine (hγ_lin_int l).mono' ?_ (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ p z (p + u)).le]
        exact mul_le_mul_of_nonneg_left (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ p z (p + u))
          (abs_nonneg _))
      exact (continuous_apply l).aestronglyMeasurable.mul hW_int.aestronglyMeasurable
    have hadd_eq : (fun u : Fin 2 → ℝ => (p + u) l * gibbsD P th m β τ p z (p + u)) =
        fun u => p l * gibbsD P th m β τ p z (p + u) + u l * gibbsD P th m β τ p z (p + u) := by
      ext u; simp only [Pi.add_apply, add_mul]
    rw [hadd_eq, integral_add (hW_int.const_mul (p l)) huW_int, add_sub_cancel_left]
  have hs_eq : ∀ p z l, softProx P th m β τ p z l =
      (∫ u, u l * gibbsD P th m β τ p z (p + u)) / (τ * ∫ u, gibbsD P th m β τ p z (p + u)) := fun p z l => by
    unfold softProx softF
    have hZne : (∫ h, gibbsD P th m β τ p z h) ≠ 0 := (hZ_pos p z).ne'
    rw [← hZ_eq p z, ← hnum_eq p z l]
    field_simp [hZne, hτ.ne']
  -- Part 1: Joint measurability (via joint continuity of each coordinate)
  have hmeas : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => softProx P th m β τ q.1 q.2) := by
    rw [measurable_pi_iff]
    intro l
    have hcontZ : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) =>
        ∫ u, gibbsD P th m β τ q.1 q.2 (q.1 + u)) := by
      refine continuous_of_dominated (bound := γ) ?_ ?_ hγ_int ?_
      · intro q
        have hc1 : Continuous (fun u : Fin 2 → ℝ => gibbsD P th m β τ q.1 q.2 (q.1 + u)) := by
          simp_rw [gibbsD_shift]
          have hb : Continuous (fun u : Fin 2 → ℝ => fun i : Fin 2 => bvec P th m q.2 i + (q.1 i + u i)) :=
            continuous_pi fun i => continuous_const.add (continuous_const.add (continuous_apply i))
          exact (Real.continuous_exp.comp (continuous_const.mul
            ((continuous_gLoss P).comp (hb.prodMk continuous_const)))).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
              (continuous_apply i).pow 2)))
        exact hc1.aestronglyMeasurable
      · intro q
        exact ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gibbsD_pos P th m β τ q.1 q.2 (q.1 + u)).le]
          simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ q.1 q.2 (q.1 + u)
      · exact ae_of_all _ fun u => continuous_gibbsD_shift P th m β τ u
    have hcontN : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) =>
        ∫ u, u l * gibbsD P th m β τ q.1 q.2 (q.1 + u)) := by
      refine continuous_of_dominated (bound := fun u => |u l| * γ u) ?_ ?_ (hγ_lin_int l) ?_
      · intro q
        have hc1 : Continuous (fun u : Fin 2 → ℝ => gibbsD P th m β τ q.1 q.2 (q.1 + u)) := by
          simp_rw [gibbsD_shift]
          have hb : Continuous (fun u : Fin 2 → ℝ => fun i : Fin 2 => bvec P th m q.2 i + (q.1 i + u i)) :=
            continuous_pi fun i => continuous_const.add (continuous_const.add (continuous_apply i))
          exact (Real.continuous_exp.comp (continuous_const.mul
            ((continuous_gLoss P).comp (hb.prodMk continuous_const)))).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
              (continuous_apply i).pow 2)))
        exact ((continuous_apply l).mul hc1).aestronglyMeasurable
      · intro q
        exact ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ q.1 q.2 (q.1 + u)).le]
          exact mul_le_mul_of_nonneg_left
            (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ q.1 q.2 (q.1 + u)) (abs_nonneg _)
      · exact ae_of_all _ fun u => continuous_const.mul (continuous_gibbsD_shift P th m β τ u)
    have hcontS : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => softProx P th m β τ q.1 q.2 l) := by
      simp_rw [hs_eq]
      refine hcontN.div (continuous_const.mul hcontZ) fun q => ?_
      have hpos := hZ_pos q.1 q.2
      rw [hZ_eq] at hpos
      exact (mul_pos hτ hpos).ne'
    exact hcontS.measurable
  -- Part 2: Uniform boundedness
  have hbdd : ∃ B, ∀ p z l, |softProx P th m β τ p z l| ≤ B := by
    refine ⟨(I0 + I2) / (τ * (rexp (-2 * β * P.σ ^ 2) * I0)), fun p z l => ?_⟩
    rw [hs_eq, abs_div]
    have hZ_lb : τ * (rexp (-2 * β * P.σ ^ 2) * I0) ≤ τ * ∫ u, gibbsD P th m β τ p z (p + u) := by
      rw [← hZ_eq]; exact mul_le_mul_of_nonneg_left (hZ_ge p z) hτ.le
    have hZ_p : 0 < τ * ∫ u, gibbsD P th m β τ p z (p + u) := by
      rw [← hZ_eq]; exact mul_pos hτ (hZ_pos p z)
    rw [abs_of_pos hZ_p]
    have hnum_le : |∫ u, u l * gibbsD P th m β τ p z (p + u)| ≤ I0 + I2 := by
      calc |∫ u, u l * gibbsD P th m β τ p z (p + u)|
          ≤ ∫ u, |u l * gibbsD P th m β τ p z (p + u)| := abs_integral_le_integral_abs
        _ ≤ ∫ u, (γ u + (∑ i : Fin 2, u i ^ 2) * γ u) := by
            refine integral_mono ?_ (hγ_int.add hγ_sq_int) fun u => ?_
            · refine (hγ_lin_int l).mono' ?_ (ae_of_all _ fun u => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ p z (p + u)).le]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ p z (p + u)) (abs_nonneg _))
              have hc1 : Continuous (fun u : Fin 2 → ℝ => gibbsD P th m β τ p z (p + u)) := by
                simp_rw [gibbsD_shift]
                have hb : Continuous (fun u : Fin 2 → ℝ => fun i : Fin 2 => bvec P th m z i + (p i + u i)) :=
                  continuous_pi fun i => continuous_const.add (continuous_const.add (continuous_apply i))
                exact (Real.continuous_exp.comp (continuous_const.mul
                  ((continuous_gLoss P).comp (hb.prodMk continuous_const)))).mul
                  (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
                    (continuous_apply i).pow 2)))
              exact ((continuous_apply l).mul hc1).abs.aestronglyMeasurable
            · rw [abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ p z (p + u)).le]
              have h1 : |u l| ≤ 1 + ∑ i : Fin 2, u i ^ 2 := by
                have hsq : u l ^ 2 ≤ ∑ i : Fin 2, u i ^ 2 :=
                  Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ l)
                nlinarith [sq_nonneg (|u l| - 1), sq_abs (u l)]
              have hg := gibbsD_le_gauss P th m β τ hβ hτ p z (p + u)
              calc |u l| * gibbsD P th m β τ p z (p + u)
                  ≤ |u l| * γ u := mul_le_mul_of_nonneg_left (by simpa [c, γ] using hg) (abs_nonneg _)
                _ ≤ (1 + ∑ i : Fin 2, u i ^ 2) * γ u := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
                _ = γ u + (∑ i : Fin 2, u i ^ 2) * γ u := by ring
        _ = I0 + I2 := integral_add hγ_int hγ_sq_int
    exact div_le_div₀ (by linarith [hI0_pos, hI2_nonneg]) hnum_le
      (by positivity) hZ_lb
  -- Part 3: Uniform Lipschitzness in `p` (via 1D differentiation along `t ↦ p + t • (q - p)`)
  set M : ℝ := 8 * c * (I2 / (rexp (-2 * β * P.σ ^ 2) * I0))
  have hM_nonneg : 0 ≤ M := by positivity
  set Lc : NNReal := Real.toNNReal ((M + 1) / τ)
  have hlip : ∀ z, LipschitzWith Lc fun p => softProx P th m β τ p z := by
    intro z
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro l
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    set v : Fin 2 → ℝ := q - p
    have hF_lip : |softF P th m β τ q z l - softF P th m β τ p z l| ≤ M * ‖v‖ := by
      -- Differentiate `t ↦ softF (p + t • v) z l` on `[0, 1]`
      let D : ℝ → ℝ := fun t => ∫ h, gibbsD P th m β τ (p + t • v) z h
      let N : ℝ → ℝ := fun t => ∫ h, h l * gibbsD P th m β τ (p + t • v) z h
      let D' : ℝ → ℝ := fun t =>
        ∫ h, (2 * c * ∑ j : Fin 2, (h j - (p j + t * v j)) * v j) * gibbsD P th m β τ (p + t • v) z h
      let N' : ℝ → ℝ := fun t =>
        ∫ h, h l * ((2 * c * ∑ j : Fin 2, (h j - (p j + t * v j)) * v j) * gibbsD P th m β τ (p + t • v) z h)
      set R : ℝ := ‖p‖ + 2 * ‖v‖ + 1
      have hR_pos : 0 < R := by positivity
      have hdom_g : ∀ t ∈ Metric.ball (0 : ℝ) 2, ∀ h : Fin 2 → ℝ,
          gibbsD P th m β τ (p + t • v) z h ≤
            rexp (2 * c * R ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2) := by
        intro t ht h
        have ht_abs : |t| < 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 ht
        have hle := gibbsD_le_gauss P th m β τ hβ hτ (p + t • v) z h
        refine hle.trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have hsum_ge : ∑ j : Fin 2, (h j - (p + t • v) j) ^ 2 ≥
            (1 / 2) * (∑ j : Fin 2, h j ^ 2) - 2 * R ^ 2 := by
          have hterm : ∀ j : Fin 2, (h j - (p + t • v) j) ^ 2 ≥ (1 / 2) * h j ^ 2 - R ^ 2 := fun j => by
            have hpt : |(p + t • v) j| ≤ R := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              calc |p j + t * v j| ≤ |p j| + |t * v j| := abs_add_le _ _
                _ = |p j| + |t| * |v j| := by rw [abs_mul]
                _ ≤ ‖p‖ + 2 * ‖v‖ := by
                    have hpj : |p j| ≤ ‖p‖ := norm_le_pi_norm p j
                    have hvj : |v j| ≤ ‖v‖ := norm_le_pi_norm v j
                    nlinarith [norm_nonneg v, abs_nonneg (v j), abs_nonneg t]
                _ ≤ R := by linarith [show R = ‖p‖ + 2 * ‖v‖ + 1 from rfl]
            have hsq : ((p + t • v) j) ^ 2 ≤ R ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((p + t • v) j)]) hpt
            have hhalf : (1 / 2) * h j ^ 2 - ((p + t • v) j) ^ 2 ≤ (h j - (p + t • v) j) ^ 2 := by
              nlinarith [sq_nonneg (h j - 2 * (p + t • v) j)]
            linarith
          have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at hs
          linarith
        have hrew : -(β / (2 * τ)) = -c := rfl
        rw [hrew]; nlinarith
      -- Bound `|deriv|` uniformly on `ball 0 2`
      set Kdom : ℝ := 2 * c * (2 * ‖v‖ + 1) * rexp (2 * c * R ^ 2) * (2 * R + 2)
      have hKdom_nonneg : 0 ≤ Kdom := by positivity
      have hdom_int : Integrable (fun h : Fin 2 → ℝ =>
          Kdom * (1 + ∑ j : Fin 2, h j ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) volume := by
        have h1 := integrable_exp_neg_sum_sq (half_pos hc)
        have h2 := integrable_sum_sq_mul_exp_neg (half_pos hc)
        have h3 := (h1.add h2).const_mul Kdom
        refine h3.congr (ae_of_all _ fun h => ?_)
        simp only [Pi.add_apply]; ring
      have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt D (D' t) t := by
        intro t ht
        have ht_ball : t ∈ Metric.ball (0 : ℝ) 2 := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
        have hopen : Metric.ball (0 : ℝ) 2 ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht_ball
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
          (F := fun s h => gibbsD P th m β τ (p + s • v) z h)
          (F' := fun s h => (2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j) *
            gibbsD P th m β τ (p + s • v) z h)
          (bound := fun h => Kdom * (1 + ∑ j : Fin 2, h j ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2))
          hopen ?_ ?_ ?_ ?_ hdom_int ?_).2
        · exact Eventually.of_forall fun s => (continuous_gibbsD_h P th m β τ (p + s • v) z).aestronglyMeasurable
        · exact (integrable_exp_neg_sum_sq (half_pos hc) |>.const_mul (rexp (2 * c * R ^ 2))).mono'
            (continuous_gibbsD_h P th m β τ (p + t • v) z).aestronglyMeasurable
            (ae_of_all _ fun h => by
              rw [Real.norm_eq_abs, abs_of_nonneg (gibbsD_pos P th m β τ (p + t • v) z h).le]
              exact hdom_g t ht_ball h)
        · exact ((continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
              ((continuous_apply j).sub continuous_const).mul continuous_const)).mul
              (continuous_gibbsD_h P th m β τ (p + t • v) z)).aestronglyMeasurable
        · refine ae_of_all _ fun h s hs => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ (p + s • v) z h).le]
          have hs_abs : |s| < 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs
          have hlin : |∑ j : Fin 2, (h j - (p j + s * v j)) * v j| ≤
              ‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2) := by
            calc |∑ j : Fin 2, (h j - (p j + s * v j)) * v j|
                ≤ ∑ j : Fin 2, |(h j - (p j + s * v j)) * v j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin 2, (|h j| + R) * ‖v‖ := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul]
                  refine mul_le_mul ?_ (norm_le_pi_norm v j) (abs_nonneg _) (by positivity)
                  calc |h j - (p j + s * v j)| ≤ |h j| + |p j + s * v j| := abs_sub _ _
                    _ ≤ |h j| + (|p j| + |s| * |v j|) := by
                        linarith [abs_add_le (p j) (s * v j), abs_mul s (v j)]
                    _ ≤ |h j| + R := by
                        have hpj : |p j| ≤ ‖p‖ := norm_le_pi_norm p j
                        have hvj : |v j| ≤ ‖v‖ := norm_le_pi_norm v j
                        have hReq : R = ‖p‖ + 2 * ‖v‖ + 1 := rfl
                        nlinarith [norm_nonneg v, abs_nonneg (v j), abs_nonneg s]
              _ ≤ ‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2) := by
                  rw [Fin.sum_univ_two, Fin.sum_univ_two]
                  have h0 : |h 0| ≤ 1 + h 0 ^ 2 := by nlinarith [sq_nonneg (|h 0| - 1), sq_abs (h 0)]
                  have h1 : |h 1| ≤ 1 + h 1 ^ 2 := by nlinarith [sq_nonneg (|h 1| - 1), sq_abs (h 1)]
                  nlinarith [norm_nonneg v]
          calc |2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j| * gibbsD P th m β τ (p + s • v) z h
              = (2 * c) * |∑ j : Fin 2, (h j - (p j + s * v j)) * v j| * gibbsD P th m β τ (p + s • v) z h := by
                rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
            _ ≤ (2 * c) * (‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2)) *
                  (rexp (2 * c * R ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity))
                  (hdom_g s hs h) (gibbsD_pos P th m β τ (p + s • v) z h).le (by positivity)
            _ ≤ Kdom * (1 + ∑ j : Fin 2, h j ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2) := by
                have hfac : (2 * c) * (‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2)) * rexp (2 * c * R ^ 2) ≤
                    Kdom * (1 + ∑ j : Fin 2, h j ^ 2) := by
                  simp only [Kdom]
                  have hsum0 : 0 ≤ ∑ j : Fin 2, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                  have hlin2 : 2 * R + 2 + ∑ j : Fin 2, h j ^ 2 ≤ (2 * R + 2) * (1 + ∑ j : Fin 2, h j ^ 2) := by
                    nlinarith
                  have hv2 : ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith [norm_nonneg v]
                  have hpos1 : 0 ≤ 2 * c * rexp (2 * c * R ^ 2) := by positivity
                  nlinarith [mul_le_mul hv2 hlin2 (by positivity) (by positivity)]
                have hrew : (2 * c) * (‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2)) *
                    (rexp (2 * c * R ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) =
                    ((2 * c) * (‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2)) * rexp (2 * c * R ^ 2)) *
                    rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2) := by ring
                rw [hrew]
                exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
        · refine ae_of_all _ fun h s _ => ?_
          unfold gibbsD
          have hinner : HasDerivAt
              (fun s : ℝ => -β * (gLoss P (fun i => bvec P th m z i + h i) (hstar P z) +
                (∑ j : Fin 2, (h j - (p + s • v) j) ^ 2) / (2 * τ)))
              (2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j) s := by
            have hterm : ∀ j : Fin 2, HasDerivAt (fun s : ℝ => (h j - (p j + s * v j)) ^ 2)
                (-2 * (h j - (p j + s * v j)) * v j) s := fun j => by
              have h1 : HasDerivAt (fun s : ℝ => h j - (p j + s * v j)) (-v j) s := by
                have := ((hasDerivAt_id s).mul_const (v j)).const_add (p j) |>.const_sub (h j)
                simpa using this
              have h2 := h1.pow 2
              convert h2 using 1; ring
            have hsum : HasDerivAt (fun s : ℝ => ∑ j : Fin 2, (h j - (p j + s * v j)) ^ 2)
                (∑ j : Fin 2, (-2 * (h j - (p j + s * v j)) * v j)) s :=
              HasDerivAt.fun_sum fun j _ => hterm j
            have hdiv := ((hsum.div_const (2 * τ)).const_add
              (gLoss P (fun i => bvec P th m z i + h i) (hstar P z))).const_mul (-β)
            have hfun_eq : (fun s : ℝ => -β * (gLoss P (fun i => bvec P th m z i + h i) (hstar P z) +
                (∑ j : Fin 2, (h j - (p + s • v) j) ^ 2) / (2 * τ))) =
                (fun s : ℝ => -β * (gLoss P (fun i => bvec P th m z i + h i) (hstar P z) +
                  (∑ j : Fin 2, (h j - (p j + s * v j)) ^ 2) / (2 * τ))) := by
              ext s'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [hfun_eq]
            refine hdiv.congr_deriv ?_
            simp only [c]
            have : ∑ j : Fin 2, (-2 * (h j - (p j + s * v j)) * v j) =
                (-2) * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [this]; field_simp [hτ.ne']
          have hexp := hinner.exp
          convert hexp using 1; ring
      -- Similarly for `N`
      have hdom_N_int : Integrable (fun h : Fin 2 → ℝ =>
          Kdom * (1 + ∑ j : Fin 2, h j ^ 2) ^ 2 * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) volume := by
        -- Dominate `(1 + S)^2 * exp(-(c/2) S)` by `C * exp(-(c/4) S)`
        have h4 : 0 < c / 4 := by positivity
        refine ((integrable_exp_neg_sum_sq h4).const_mul (Kdom * (1 + 4 / c) ^ 2 * 4)).mono' ?_ (ae_of_all _ fun h => ?_)
        · exact ((continuous_const.mul ((continuous_const.add (continuous_finsetSum Finset.univ fun j _ =>
            (continuous_apply j).pow 2)).pow 2)).mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
                (continuous_apply j).pow 2)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          set S : ℝ := ∑ j : Fin 2, h j ^ 2
          have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp_ge : 1 + (c / 4) * S ≤ rexp ((c / 4) * S) := by
            linarith [Real.add_one_le_exp ((c / 4) * S)]
          have hS_le : 1 + S ≤ (1 + 4 / c) * rexp ((c / 4) * S) := by
            have : 1 + S ≤ (1 + 4 / c) * (1 + (c / 4) * S) := by
              have hc1 : (4 / c) * (c / 4) = 1 := by field_simp [hc.ne']
              nlinarith [show (0 : ℝ) < 4 / c by positivity]
            exact this.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
          have hsq : (1 + S) ^ 2 * rexp (-(c / 2) * S) ≤ (1 + 4 / c) ^ 2 * 1 := by
            have hsq1 : (1 + S) ^ 2 ≤ ((1 + 4 / c) * rexp ((c / 4) * S)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hS_le 2
            rw [mul_pow, ← Real.exp_natCast_mul] at hsq1
            calc (1 + S) ^ 2 * rexp (-(c / 2) * S)
                ≤ (1 + 4 / c) ^ 2 * rexp ((2 : ℕ) * ((c / 4) * S)) * rexp (-(c / 2) * S) :=
                  mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le
              _ = (1 + 4 / c) ^ 2 * 1 := by
                  rw [mul_assoc, ← Real.exp_add]
                  have : (2 : ℕ) * ((c / 4) * S) + -(c / 2) * S = 0 := by push_cast; ring
                  rw [this, Real.exp_zero]
          -- Actually use `c / 8` so we keep `rexp (-(c / 4) * S)`!
          have hexp8 : 1 + (c / 8) * S ≤ rexp ((c / 8) * S) := by
            linarith [Real.add_one_le_exp ((c / 8) * S)]
          have hS8 : 1 + S ≤ (2 * (1 + 4 / c)) * rexp ((c / 8) * S) := by
            have : 1 + S ≤ (2 * (1 + 4 / c)) * (1 + (c / 8) * S) := by
              have hc1 : (4 / c) * (c / 8) = 1 / 2 := by field_simp [hc.ne']; ring
              nlinarith [show (0 : ℝ) < 4 / c by positivity]
            exact this.trans (mul_le_mul_of_nonneg_left hexp8 (by positivity))
          have hsq8 : (1 + S) ^ 2 * rexp (-(c / 2) * S) ≤
              (1 + 4 / c) ^ 2 * 4 * rexp (-(c / 4) * S) := by
            have hsq1 : (1 + S) ^ 2 ≤ ((2 * (1 + 4 / c)) * rexp ((c / 8) * S)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hS8 2
            rw [mul_pow, ← Real.exp_natCast_mul] at hsq1
            calc (1 + S) ^ 2 * rexp (-(c / 2) * S)
                ≤ (2 * (1 + 4 / c)) ^ 2 * rexp ((2 : ℕ) * ((c / 8) * S)) * rexp (-(c / 2) * S) :=
                  mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le
              _ = (1 + 4 / c) ^ 2 * 4 * rexp (-(c / 4) * S) := by
                  rw [mul_assoc, ← Real.exp_add]
                  have : (2 : ℕ) * ((c / 8) * S) + -(c / 2) * S = -(c / 4) * S := by push_cast; ring
                  rw [this]; ring
          calc Kdom * (1 + S) ^ 2 * rexp (-(c / 2) * S)
              = Kdom * ((1 + S) ^ 2 * rexp (-(c / 2) * S)) := by ring
            _ ≤ Kdom * ((1 + 4 / c) ^ 2 * 4 * rexp (-(c / 4) * S)) :=
                mul_le_mul_of_nonneg_left hsq8 hKdom_nonneg
            _ = Kdom * (1 + 4 / c) ^ 2 * 4 * rexp (-(c / 4) * S) := by ring
      have hN_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt N (N' t) t := by
        intro t ht
        have ht_ball : t ∈ Metric.ball (0 : ℝ) 2 := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
        have hopen : Metric.ball (0 : ℝ) 2 ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht_ball
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
          (F := fun s h => h l * gibbsD P th m β τ (p + s • v) z h)
          (F' := fun s h => h l * ((2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j) *
            gibbsD P th m β τ (p + s • v) z h))
          (bound := fun h => Kdom * (1 + ∑ j : Fin 2, h j ^ 2) ^ 2 * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2))
          hopen ?_ ?_ ?_ ?_ hdom_N_int ?_).2
        · exact Eventually.of_forall fun s =>
            ((continuous_apply l).mul (continuous_gibbsD_h P th m β τ (p + s • v) z)).aestronglyMeasurable
        · refine ((integrable_exp_neg_sum_sq (half_pos hc)).add
            (integrable_sum_sq_mul_exp_neg (half_pos hc)) |>.const_mul (rexp (2 * c * R ^ 2))).mono'
            ((continuous_apply l).mul (continuous_gibbsD_h P th m β τ (p + t • v) z)).aestronglyMeasurable
            (ae_of_all _ fun h => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ (p + t • v) z h).le]
          have hl1 : |h l| ≤ 1 + ∑ j : Fin 2, h j ^ 2 := by
            have hsq : h l ^ 2 ≤ ∑ j : Fin 2, h j ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg (h j)) (Finset.mem_univ l)
            nlinarith [sq_nonneg (|h l| - 1), sq_abs (h l)]
          have hd := hdom_g t ht_ball h
          calc |h l| * gibbsD P th m β τ (p + t • v) z h
              ≤ (1 + ∑ j : Fin 2, h j ^ 2) * (rexp (2 * c * R ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) :=
                mul_le_mul hl1 hd (gibbsD_pos P th m β τ (p + t • v) z h).le (by positivity)
            _ = rexp (2 * c * R ^ 2) * (rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2) +
                  (∑ j : Fin 2, h j ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) := by ring
        · exact ((continuous_apply l).mul ((continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
              ((continuous_apply j).sub continuous_const).mul continuous_const)).mul
              (continuous_gibbsD_h P th m β τ (p + t • v) z))).aestronglyMeasurable
        · refine ae_of_all _ fun h s hs => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ (p + s • v) z h).le]
          have hs_abs : |s| < 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs
          have hl1 : |h l| ≤ 1 + ∑ j : Fin 2, h j ^ 2 := by
            have hsq : h l ^ 2 ≤ ∑ j : Fin 2, h j ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg (h j)) (Finset.mem_univ l)
            nlinarith [sq_nonneg (|h l| - 1), sq_abs (h l)]
          have hlin : |∑ j : Fin 2, (h j - (p j + s * v j)) * v j| ≤
              ‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2) := by
            calc |∑ j : Fin 2, (h j - (p j + s * v j)) * v j|
                ≤ ∑ j : Fin 2, |(h j - (p j + s * v j)) * v j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin 2, (|h j| + R) * ‖v‖ := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul]
                  refine mul_le_mul ?_ (norm_le_pi_norm v j) (abs_nonneg _) (by positivity)
                  calc |h j - (p j + s * v j)| ≤ |h j| + |p j + s * v j| := abs_sub _ _
                    _ ≤ |h j| + (|p j| + |s| * |v j|) := by
                        linarith [abs_add_le (p j) (s * v j), abs_mul s (v j)]
                    _ ≤ |h j| + R := by
                        have hpj : |p j| ≤ ‖p‖ := norm_le_pi_norm p j
                        have hvj : |v j| ≤ ‖v‖ := norm_le_pi_norm v j
                        have hReq : R = ‖p‖ + 2 * ‖v‖ + 1 := rfl
                        nlinarith [norm_nonneg v, abs_nonneg (v j), abs_nonneg s]
              _ ≤ ‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2) := by
                  rw [Fin.sum_univ_two, Fin.sum_univ_two]
                  have h0 : |h 0| ≤ 1 + h 0 ^ 2 := by nlinarith [sq_nonneg (|h 0| - 1), sq_abs (h 0)]
                  have h1 : |h 1| ≤ 1 + h 1 ^ 2 := by nlinarith [sq_nonneg (|h 1| - 1), sq_abs (h 1)]
                  nlinarith [norm_nonneg v]
          have hfac : (2 * c) * (‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2)) * rexp (2 * c * R ^ 2) ≤
              Kdom * (1 + ∑ j : Fin 2, h j ^ 2) := by
            simp only [Kdom]
            have hsum0 : 0 ≤ ∑ j : Fin 2, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hlin2 : 2 * R + 2 + ∑ j : Fin 2, h j ^ 2 ≤ (2 * R + 2) * (1 + ∑ j : Fin 2, h j ^ 2) := by
              nlinarith
            have hv2 : ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith [norm_nonneg v]
            have hpos1 : 0 ≤ 2 * c * rexp (2 * c * R ^ 2) := by positivity
            nlinarith [mul_le_mul hv2 hlin2 (by positivity) (by positivity)]
          have hinner_le : |2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j| * gibbsD P th m β τ (p + s • v) z h ≤
              Kdom * (1 + ∑ j : Fin 2, h j ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2) := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 * c))
              (hdom_g s hs h) (gibbsD_pos P th m β τ (p + s • v) z h).le (by positivity)
            refine h1.trans ?_
            have hrew : (2 * c) * (‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2)) *
                (rexp (2 * c * R ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) =
                ((2 * c) * (‖v‖ * (2 * R + 2 + ∑ j : Fin 2, h j ^ 2)) * rexp (2 * c * R ^ 2)) *
                rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
          have hpos_inner : 0 ≤ |2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j| *
              gibbsD P th m β τ (p + s • v) z h :=
            mul_nonneg (abs_nonneg _) (gibbsD_pos P th m β τ (p + s • v) z h).le
          calc |h l| * (|2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j| * gibbsD P th m β τ (p + s • v) z h)
              ≤ (1 + ∑ j : Fin 2, h j ^ 2) *
                  (Kdom * (1 + ∑ j : Fin 2, h j ^ 2) * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2)) :=
                mul_le_mul hl1 hinner_le hpos_inner (by positivity)
            _ = Kdom * (1 + ∑ j : Fin 2, h j ^ 2) ^ 2 * rexp (-(c / 2) * ∑ j : Fin 2, h j ^ 2) := by ring
        · refine ae_of_all _ fun h s _ => ?_
          have h1 : HasDerivAt (fun s => gibbsD P th m β τ (p + s • v) z h)
              ((2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j) * gibbsD P th m β τ (p + s • v) z h) s := by
            unfold gibbsD
            have hinner : HasDerivAt
                (fun s : ℝ => -β * (gLoss P (fun i => bvec P th m z i + h i) (hstar P z) +
                  (∑ j : Fin 2, (h j - (p + s • v) j) ^ 2) / (2 * τ)))
                (2 * c * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j) s := by
              have hterm : ∀ j : Fin 2, HasDerivAt (fun s : ℝ => (h j - (p j + s * v j)) ^ 2)
                  (-2 * (h j - (p j + s * v j)) * v j) s := fun j => by
                have h1 : HasDerivAt (fun s : ℝ => h j - (p j + s * v j)) (-v j) s := by
                  have := ((hasDerivAt_id s).mul_const (v j)).const_add (p j) |>.const_sub (h j)
                  simpa using this
                have h2 := h1.pow 2
                convert h2 using 1; ring
              have hsum : HasDerivAt (fun s : ℝ => ∑ j : Fin 2, (h j - (p j + s * v j)) ^ 2)
                  (∑ j : Fin 2, (-2 * (h j - (p j + s * v j)) * v j)) s :=
                HasDerivAt.fun_sum fun j _ => hterm j
              have hdiv := ((hsum.div_const (2 * τ)).const_add
                (gLoss P (fun i => bvec P th m z i + h i) (hstar P z))).const_mul (-β)
              have hfun_eq : (fun s : ℝ => -β * (gLoss P (fun i => bvec P th m z i + h i) (hstar P z) +
                  (∑ j : Fin 2, (h j - (p + s • v) j) ^ 2) / (2 * τ))) =
                  (fun s : ℝ => -β * (gLoss P (fun i => bvec P th m z i + h i) (hstar P z) +
                    (∑ j : Fin 2, (h j - (p j + s * v j)) ^ 2) / (2 * τ))) := by
                ext s'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [hfun_eq]
              refine hdiv.congr_deriv ?_
              simp only [c]
              have : ∑ j : Fin 2, (-2 * (h j - (p j + s * v j)) * v j) =
                  (-2) * ∑ j : Fin 2, (h j - (p j + s * v j)) * v j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              rw [this]; field_simp [hτ.ne']
            have hexp := hinner.exp
            convert hexp using 1; ring
          exact h1.const_mul (h l)
      -- Now bound `|(N / D)' t| ≤ M * ‖v‖` for `t ∈ [0, 1]`
      have hquot_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s => N s / D s) ((N' t * D t - N t * D' t) / D t ^ 2) t := fun t ht =>
        (hN_deriv t ht).div (hD_deriv t ht) (hZ_pos (p + t • v) z).ne'
      have hderiv_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(N' t * D t - N t * D' t) / D t ^ 2| ≤ M * ‖v‖ := by
        intro t _
        set pt : Fin 2 → ℝ := p + t • v
        set Zt : ℝ := D t
        have hZt_pos : 0 < Zt := hZ_pos pt z
        set mt : ℝ := N t / Zt
        -- Shift `h = pt + u` in `N' t - mt * D' t`
        have hW_int : Integrable (fun u => gibbsD P th m β τ pt z (pt + u)) volume := by
          refine hγ_int.mono' ?_ (ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (gibbsD_pos P th m β τ pt z (pt + u)).le]
            simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ pt z (pt + u))
          exact ((continuous_gibbsD_h P th m β τ pt z).comp (continuous_const.add continuous_id)).aestronglyMeasurable
        have hW_lin : ∀ j : Fin 2, Integrable (fun u => u j * gibbsD P th m β τ pt z (pt + u)) volume := fun j =>
          (hγ_lin_int j).mono' ((continuous_apply j).aestronglyMeasurable.mul hW_int.aestronglyMeasurable)
            (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ pt z (pt + u)).le]
              exact mul_le_mul_of_nonneg_left
                (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ pt z (pt + u)) (abs_nonneg _))
        have hW_quad : ∀ i j : Fin 2, Integrable (fun u => (u i * u j) * gibbsD P th m β τ pt z (pt + u)) volume := fun i j =>
          hγ_sq_int.mono'
            (((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable.mul hW_int.aestronglyMeasurable)
            (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ pt z (pt + u)).le]
              have h1 : |u i * u j| ≤ ∑ k : Fin 2, u k ^ 2 := by
                have hi : u i ^ 2 ≤ ∑ k : Fin 2, u k ^ 2 :=
                  Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
                have hj : u j ^ 2 ≤ ∑ k : Fin 2, u k ^ 2 :=
                  Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
                rw [abs_mul]; nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
              exact mul_le_mul h1 (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ pt z (pt + u))
                (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        -- Write `(N' t * D t - N t * D' t) / D t ^ 2 = 2 * c * (E[u_l * ∑_j u_j v_j] - E[u_l] * E[∑_j u_j v_j])`
        have hD'_eq : D' t = 2 * c * ∑ j : Fin 2, v j * ∫ u, u j * gibbsD P th m β τ pt z (pt + u) := by
          have hsh := (MeasureTheory.integral_add_left_eq_self (μ := volume)
            (fun h => (2 * c * ∑ j : Fin 2, (h j - (p j + t * v j)) * v j) * gibbsD P th m β τ pt z h) pt).symm
          change ∫ h, (2 * c * ∑ j : Fin 2, (h j - (p j + t * v j)) * v j) * gibbsD P th m β τ pt z h = _
          rw [hsh]
          have hfun : (fun u : Fin 2 → ℝ =>
              (2 * c * ∑ j : Fin 2, ((pt + u) j - (p j + t * v j)) * v j) * gibbsD P th m β τ pt z (pt + u)) =
              fun u => 2 * c * ∑ j : Fin 2, v j * (u j * gibbsD P th m β τ pt z (pt + u)) := by
            ext u
            simp only [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
            rw [mul_assoc, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfun, MeasureTheory.integral_const_mul, integral_finsetSum _ fun j _ => (hW_lin j).const_mul (v j)]
          congr 1; refine Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
        have hN'_eq : N' t = pt l * D' t +
            2 * c * ∑ j : Fin 2, v j * ∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u) := by
          have hsh := (MeasureTheory.integral_add_left_eq_self (μ := volume)
            (fun h => h l * ((2 * c * ∑ j : Fin 2, (h j - (p j + t * v j)) * v j) * gibbsD P th m β τ pt z h)) pt).symm
          change ∫ h, h l * ((2 * c * ∑ j : Fin 2, (h j - (p j + t * v j)) * v j) * gibbsD P th m β τ pt z h) = _
          rw [hsh]
          have hfun : (fun u : Fin 2 → ℝ =>
              (pt + u) l * ((2 * c * ∑ j : Fin 2, ((pt + u) j - (p j + t * v j)) * v j) * gibbsD P th m β τ pt z (pt + u))) =
              fun u => pt l * (2 * c * ∑ j : Fin 2, v j * (u j * gibbsD P th m β τ pt z (pt + u))) +
                2 * c * ∑ j : Fin 2, v j * ((u l * u j) * gibbsD P th m β τ pt z (pt + u)) := by
            ext u
            simp only [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Fin.sum_univ_two]
            ring
          have hint1 : Integrable (fun u => pt l * (2 * c * ∑ j : Fin 2, v j * (u j * gibbsD P th m β τ pt z (pt + u)))) volume :=
            ((integrable_finsetSum _ fun j _ => (hW_lin j).const_mul (v j)).const_mul _).const_mul _
          have hint2 : Integrable (fun u => 2 * c * ∑ j : Fin 2, v j * ((u l * u j) * gibbsD P th m β τ pt z (pt + u))) volume :=
            (integrable_finsetSum _ fun j _ => (hW_quad l j).const_mul (v j)).const_mul _
          rw [hfun, integral_add hint1 hint2, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            integral_finsetSum _ fun j _ => (hW_lin j).const_mul (v j),
            integral_finsetSum _ fun j _ => (hW_quad l j).const_mul (v j)]
          simp_rw [MeasureTheory.integral_const_mul]
          rw [hD'_eq]
        set El : ℝ := (∫ u, u l * gibbsD P th m β τ pt z (pt + u)) / Zt
        have hN_eq : N t = pt l * Zt + El * Zt := by
          have h1 := hnum_eq pt z l
          have h2 : N t - pt l * Zt = ∫ u, u l * gibbsD P th m β τ pt z (pt + u) := h1
          have h3 : El * Zt = ∫ u, u l * gibbsD P th m β τ pt z (pt + u) := div_mul_cancel₀ _ hZt_pos.ne'
          linarith
        -- Now compute `(N' t * Zt - N t * D' t) / Zt ^ 2`
        have hcov_eq : (N' t * Zt - N t * D' t) / Zt ^ 2 =
            2 * c * (∑ j : Fin 2, v j * (∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)) / Zt -
              El * (∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt)) := by
          rw [hN'_eq, hN_eq, hD'_eq]
          simp only [← Finset.sum_div]
          field_simp [hZt_pos.ne']
          ring
        rw [hcov_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
        -- Bound each of the two terms by `‖v‖ * (I2 / (exp(-2βσ²) * I0))`!
        -- Actually `|∫ (u l - El) * (∑ j, u j v j) * W| / Zt ≤ (∫ (u l - El)^2 W / Zt)^{1/2} * (∫ (∑ u j v j)^2 W / Zt)^{1/2}`
        -- Or even simpler: `(u l * u j) - El * u j`:
        -- `|∑ j, v j * ∫ u l u j W / Zt| ≤ ‖v‖ * ∑ j, ∫ |u l * u j| W / Zt ≤ ‖v‖ * (I2 / Zt)` (Wait: `|u_0|*|u_1| ≤ (u_0² + u_1²)/2`, so `|u_l u_0| + |u_l u_1| ≤ u_l² + (u_0² + u_1²)/2 ≤ (3/2)(u_0² + u_1²)`!)
        -- And `|El| * |∑ j, v j * ∫ u j W / Zt| ≤ (∫ |u l| W / Zt) * (‖v‖ * ∑ j, ∫ |u j| W / Zt)`
        -- By Cauchy-Schwarz: `(∫ |u l| W)^2 ≤ (∫ u l^2 W) * Zt`!
        have hCS : ∀ j : Fin 2, |∫ u, u j * gibbsD P th m β τ pt z (pt + u)| ^ 2 ≤
            (∫ u, u j ^ 2 * gibbsD P th m β τ pt z (pt + u)) * Zt := fun j => by
          have h1 : |∫ u, u j * gibbsD P th m β τ pt z (pt + u)| ≤
              ∫ u, |u j| * gibbsD P th m β τ pt z (pt + u) := by
            calc |∫ u, u j * gibbsD P th m β τ pt z (pt + u)|
                ≤ ∫ u, |u j * gibbsD P th m β τ pt z (pt + u)| := abs_integral_le_integral_abs
              _ = ∫ u, |u j| * gibbsD P th m β τ pt z (pt + u) :=
                  integral_congr_ae (ae_of_all _ fun u => by
                    change |u j * gibbsD P th m β τ pt z (pt + u)| = |u j| * gibbsD P th m β τ pt z (pt + u)
                    rw [abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ pt z (pt + u)).le])
          have hnonneg : ∀ a : ℝ, 0 ≤ a ^ 2 * Zt - 2 * a * (∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) +
              (∫ u, u j ^ 2 * gibbsD P th m β τ pt z (pt + u)) := fun a => by
            have h0 : 0 ≤ ∫ u, (a - |u j|) ^ 2 * gibbsD P th m β τ pt z (pt + u) :=
              integral_nonneg fun u => mul_nonneg (sq_nonneg _) (gibbsD_pos P th m β τ pt z (pt + u)).le
            have hexp : (fun u : Fin 2 → ℝ => (a - |u j|) ^ 2 * gibbsD P th m β τ pt z (pt + u)) =
                fun u => a ^ 2 * gibbsD P th m β τ pt z (pt + u) -
                  (2 * a) * (|u j| * gibbsD P th m β τ pt z (pt + u)) +
                  u j ^ 2 * gibbsD P th m β τ pt z (pt + u) := by
              ext u; rw [sub_sq, sq_abs]; ring
            have hA : Integrable (fun u => a ^ 2 * gibbsD P th m β τ pt z (pt + u)) volume :=
              hW_int.const_mul _
            have hB : Integrable (fun u => (2 * a) * (|u j| * gibbsD P th m β τ pt z (pt + u))) volume :=
              ((hγ_lin_int j).mono' (f := fun u => |u j| * gibbsD P th m β τ pt z (pt + u))
                ((continuous_abs.comp (continuous_apply j)).aestronglyMeasurable.mul
                  hW_int.aestronglyMeasurable) (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (gibbsD_pos P th m β τ pt z (pt + u)).le]
                  exact mul_le_mul_of_nonneg_left
                    (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ pt z (pt + u)) (abs_nonneg _))).const_mul _
            have hAB : Integrable (fun u => a ^ 2 * gibbsD P th m β τ pt z (pt + u) -
                (2 * a) * (|u j| * gibbsD P th m β τ pt z (pt + u))) volume := hA.sub hB
            have hC : Integrable (fun u => u j ^ 2 * gibbsD P th m β τ pt z (pt + u)) volume := by
              simpa [sq] using hW_quad j j
            have hint_eq : ∫ u, (a - |u j|) ^ 2 * gibbsD P th m β τ pt z (pt + u) =
                a ^ 2 * Zt - 2 * a * (∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) +
                ∫ u, u j ^ 2 * gibbsD P th m β τ pt z (pt + u) := by
              rw [hexp, integral_add hAB hC, integral_sub hA hB,
                MeasureTheory.integral_const_mul (a ^ 2),
                MeasureTheory.integral_const_mul (2 * a)]
              have hZt_eq : ∫ u, gibbsD P th m β τ pt z (pt + u) = Zt := (hZ_eq pt z).symm
              rw [hZt_eq]
            linarith
          have hspec := hnonneg ((∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) / Zt)
          have h2 : (∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) ^ 2 ≤
              (∫ u, u j ^ 2 * gibbsD P th m β τ pt z (pt + u)) * Zt := by
            have : ((∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) / Zt) ^ 2 * Zt -
                2 * ((∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) / Zt) *
                  (∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) =
                -((∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) ^ 2 / Zt) := by
              field_simp [hZt_pos.ne']; ring
            rw [this] at hspec
            have hdiv : (∫ u, |u j| * gibbsD P th m β τ pt z (pt + u)) ^ 2 / Zt ≤
                ∫ u, u j ^ 2 * gibbsD P th m β τ pt z (pt + u) := by linarith
            exact (div_le_iff₀ hZt_pos).1 hdiv
          exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2
        have hsq_le_I2 : ∀ j : Fin 2, ∫ u, u j ^ 2 * gibbsD P th m β τ pt z (pt + u) ≤ I2 := fun j =>
          integral_mono (by simpa [sq] using hW_quad j j) hγ_sq_int fun u =>
            mul_le_mul (Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j))
              (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ pt z (pt + u))
              (gibbsD_pos P th m β τ pt z (pt + u)).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hterm1 : |∑ j : Fin 2, v j * (∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)) / Zt| ≤
            2 * ‖v‖ * (I2 / Zt) := by
          calc |∑ j : Fin 2, v j * (∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)) / Zt|
              ≤ ∑ j : Fin 2, |v j * (∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)) / Zt| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin 2, (‖v‖ * (I2 / Zt)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_div, abs_mul, abs_of_pos hZt_pos, mul_div_assoc]
                refine mul_le_mul (norm_le_pi_norm v j) ?_ (div_nonneg (abs_nonneg _) hZt_pos.le) (norm_nonneg v)
                refine div_le_div_of_nonneg_right ?_ hZt_pos.le
                calc |∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)|
                    ≤ ∫ u, |(u l * u j) * gibbsD P th m β τ pt z (pt + u)| := abs_integral_le_integral_abs
                  _ ≤ I2 := by
                      refine integral_mono (hW_quad l j).abs hγ_sq_int fun u => ?_
                      rw [abs_mul, abs_of_nonneg (gibbsD_pos P th m β τ pt z (pt + u)).le]
                      have h1 : |u l * u j| ≤ ∑ k : Fin 2, u k ^ 2 := by
                        have hl' : u l ^ 2 ≤ ∑ k : Fin 2, u k ^ 2 :=
                          Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ l)
                        have hj' : u j ^ 2 ≤ ∑ k : Fin 2, u k ^ 2 :=
                          Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
                        rw [abs_mul]; nlinarith [sq_nonneg (|u l| - |u j|), sq_abs (u l), sq_abs (u j)]
                      exact mul_le_mul h1 (by simpa [c, γ] using gibbsD_le_gauss P th m β τ hβ hτ pt z (pt + u))
                        (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = 2 * ‖v‖ * (I2 / Zt) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        have hEl_le : ∀ j : Fin 2, |(∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt| ≤ √(I2 / Zt) := fun j => by
          rw [abs_div, abs_of_pos hZt_pos]
          have hsq : (|∫ u, u j * gibbsD P th m β τ pt z (pt + u)| / Zt) ^ 2 ≤ I2 / Zt := by
            rw [div_pow, div_le_div_iff₀ (pow_pos hZt_pos 2) hZt_pos]
            have := (hCS j).trans (mul_le_mul_of_nonneg_right (hsq_le_I2 j) hZt_pos.le)
            nlinarith
          exact (Real.le_sqrt (by positivity) (by positivity)).2 hsq
        have hterm2 : |El * (∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt)| ≤
            2 * ‖v‖ * (I2 / Zt) := by
          rw [abs_mul]
          have hsum_le : |∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt| ≤
              2 * ‖v‖ * √(I2 / Zt) := by
            calc |∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt|
                ≤ ∑ j : Fin 2, |v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin 2, (‖v‖ * √(I2 / Zt)) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [mul_div_assoc, abs_mul]
                  exact mul_le_mul (norm_le_pi_norm v j) (hEl_le j) (abs_nonneg _) (norm_nonneg v)
              _ = 2 * ‖v‖ * √(I2 / Zt) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
          calc |El| * |∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt|
              ≤ √(I2 / Zt) * (2 * ‖v‖ * √(I2 / Zt)) :=
                mul_le_mul (hEl_le l) hsum_le (abs_nonneg _) (Real.sqrt_nonneg _)
            _ = 2 * ‖v‖ * (√(I2 / Zt) * √(I2 / Zt)) := by ring
            _ = 2 * ‖v‖ * (I2 / Zt) := by rw [Real.mul_self_sqrt (div_nonneg hI2_nonneg hZt_pos.le)]
        have hZt_lb : rexp (-2 * β * P.σ ^ 2) * I0 ≤ Zt := hZ_ge pt z
        have hI2Z : I2 / Zt ≤ I2 / (rexp (-2 * β * P.σ ^ 2) * I0) :=
          div_le_div_of_nonneg_left hI2_nonneg (mul_pos (Real.exp_pos _) hI0_pos) hZt_lb
        have hsum_bd : |∑ j : Fin 2, v j * (∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)) / Zt -
            El * (∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt)| ≤
            4 * ‖v‖ * (I2 / (rexp (-2 * β * P.σ ^ 2) * I0)) := by
          have hab := abs_sub
            (∑ j : Fin 2, v j * (∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)) / Zt)
            (El * (∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt))
          nlinarith [norm_nonneg v]
        calc 2 * c * |∑ j : Fin 2, v j * (∫ u, (u l * u j) * gibbsD P th m β τ pt z (pt + u)) / Zt -
              El * (∑ j : Fin 2, v j * (∫ u, u j * gibbsD P th m β τ pt z (pt + u)) / Zt)|
            ≤ 2 * c * (4 * ‖v‖ * (I2 / (rexp (-2 * β * P.σ ^ 2) * I0))) :=
              mul_le_mul_of_nonneg_left hsum_bd (by positivity)
          _ = M * ‖v‖ := by simp only [M]; ring
      -- Mean Value Theorem on `[0, 1]`
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => N s / D s)
        (f' := fun s => (N' s * D s - N s * D' s) / D s ^ 2) (s := Set.Icc (0 : ℝ) 1)
        (C := M * ‖v‖)
        (fun t ht => (hquot_deriv t ht).hasDerivWithinAt)
        (fun t ht => by simpa only [Real.norm_eq_abs] using hderiv_bd t ht)
        (convex_Icc 0 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      have h0 : N 0 / D 0 = softF P th m β τ p z l := by simp [N, D, softF]
      have h1 : N 1 / D 1 = softF P th m β τ q z l := by simp [N, D, softF, v]
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
      exact hmvt
    unfold softProx
    have hdiff : (softF P th m β τ p z l - p l) / τ - (softF P th m β τ q z l - q l) / τ =
        ((softF P th m β τ p z l - softF P th m β τ q z l) - (p l - q l)) / τ := by ring
    rw [hdiff, abs_div, abs_of_pos hτ]
    have h1 : |softF P th m β τ p z l - softF P th m β τ q z l| ≤ M * ‖p - q‖ := by
      rw [abs_sub_comm, show ‖p - q‖ = ‖v‖ by simp [v, norm_sub_rev]]
      exact hF_lip
    have h2 : |p l - q l| ≤ ‖p - q‖ := norm_le_pi_norm (p - q) l
    have h3 : |(softF P th m β τ p z l - softF P th m β τ q z l) - (p l - q l)| ≤ (M + 1) * ‖p - q‖ := by
      linarith [abs_sub (softF P th m β τ p z l - softF P th m β τ q z l) (p l - q l)]
    have h4 : ((M + 1) * ‖p - q‖) / τ = (Lc : ℝ) * ‖p - q‖ := by
      simp only [Lc, Real.coe_toNNReal _ (by positivity : 0 ≤ (M + 1) / τ)]; ring
    exact (div_le_div_of_nonneg_right h3 hτ.le).trans_eq h4
  exact ⟨hmeas, hbdd, Lc, hlip⟩

/-! ### `lem:se-fixed` -/

/-- The law of `(z, P)` with `P ∼ N(0, Q I₂)` independent of `z`. -/
def zPLaw (Q : ℝ) : Measure ((Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)) := zLaw.prod (gaussV (E := Fin 2) Q.toNNReal)

/-- `w = b(z) + P`. -/
def wOf (P : Params) (th m : ℝ) (ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  fun l => bvec P th m ω.1 l + ω.2 l

/-- The unsmoothed output map `s^hard_τ(p;z) = (ĥ_{1/(2τ)}(b(z) + p, h*(z)) − b(z) − p)/τ`. -/
def sHard (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (th m τ : ℝ) (p : Fin 2 → ℝ)
    (z : Fin 2 × Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun l => (hhat (1 / (2 * τ)) (fun l' => bvec P th m z l' + p l') (hstar P z) l - bvec P th m z l - p l) / τ

/-! ### `prop:amp` -/

/-- The restriction of `K : ℕ → ℕ → ℝ` to `{0,…,T}²`. -/
def Kfin (K : ℕ → ℕ → ℝ) (T : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ := fun i j => K i j

/-- The unsmoothed recursion of `prop:amp`: output map `s₀` at `t = 0` and `s^hard_{τ_t}` for `t ≥ 1`. -/
def sSched (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (th m : ℝ)
    (s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) (τs : ℕ → ℝ) :
    ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0 => s0
  | t + 1 => sHard P hhat th m (τs (t + 1))

/-- Two-time convergence of the unsmoothed recursion: `K` solves it at every horizon, `K_{t,t} > 0` for `t ≥ 1`,
and `K_{t,t}, K_{t,t−1} → Q`. -/
def TwoTimeConv (P : Params) (α th m : ℝ) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) (τs as : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (Q : ℝ) : Prop :=
  (∀ T, IsSE α T (Kfin K T) as (sSched P hhat th m s0 τs)) ∧ (∀ t, 1 ≤ t → 0 < K t t) ∧
  Tendsto (fun t => K t t) atTop (𝓝 Q) ∧ Tendsto (fun t => K (t + 1) t) atTop (𝓝 Q)

end GaussianComparison.Attention
