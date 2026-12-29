/-
Paper V, `app:cavity`: the perturbed systems.

* `CavB` holds the data that the constants may depend on: `(α, λ, c, ϰ, C_K, Λ, μ, ν)`, the row loss `u`, its gradient `G`, its
  Hessian `Hs`, and one constant `L` for all bounds on them (`U3`).
* A configuration of size `p` is a leaf `γ ∈ ℕ^r` and an assignment `c : Fin p → Fin m`, with rows `V (c j)`.
* The disorder is `n ~ Poisson(αp)`, an infinite array `g` of standard Gaussians, and the cascade with marks indexed by the
  finite set `CI` (the entries of `w`, and the tensors of the fields `Y_e`).
* The exponent at scale `s` is `en + base`. The energy `en` depends on `(n,g)` only through the rows `y_i = s Σ_m g_{im}R_m`;
  `base` does not depend on `(n,g)`, and it is linear in the marks, with coefficients `wf`.
* The perturbations depend on `R` only: `p^{3/4} Σ_x z_x ν̂_x(R)` and `p^{3/8} Σ_e z_e Y_e(R,γ)`, where `Y_e` has the covariance
  `𝖪_v^{a₀}Ĵ^{b₀}` with `𝖪_v(R¹,R²) = C_K⁻¹[q¹² + √(C_K − q¹¹)√(C_K − q²²)]`, `q^{ℓℓ'} = p⁻¹(R^ℓv)·(R^{ℓ'}v)`.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavLin
import GaussianComparison.Cascade.CavAdd
import GaussianComparison.Cascade.CavCore

open Finset Real MeasureTheory Matrix ProbabilityTheory
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m : ℕ}

/-! ### The data -/

/-- The data of the cavity systems. -/
structure CavB (k m : ℕ) where
  /-- the ratio `α` -/
  α : ℝ
  /-- the inverse temperature -/
  lam : ℝ
  /-- the strength `c` of the retained outer field -/
  c : ℝ
  /-- the strength `ϰ` of the potential that holds the type -/
  vk : ℝ
  /-- the constant of the kernels -/
  CK : ℝ
  /-- the points of `Λ` -/
  V : Fin m → Fin k → ℝ
  /-- the measure on `Λ` -/
  μ : Fin m → ℝ
  /-- the target type -/
  ν : Fin m → ℝ
  /-- the row loss -/
  u : (Fin k → ℝ) → ℝ
  /-- its gradient -/
  G : (Fin k → ℝ) → Fin k → ℝ
  /-- its Hessian -/
  Hs : (Fin k → ℝ) → KM k
  /-- the bound on the derivatives -/
  L : ℝ

/-- A loss with bounded derivatives up to order three, in the form used here: first, second and third order expansions with
uniform remainders. -/
structure U3 (u : (Fin k → ℝ) → ℝ) (G : (Fin k → ℝ) → Fin k → ℝ) (Hs : (Fin k → ℝ) → KM k) (L : ℝ) : Prop where
  L0 : 0 ≤ L
  cG : Continuous G
  cH : Continuous Hs
  bG : ∀ y a, |G y a| ≤ L
  bH : ∀ y a b, |Hs y a b| ≤ L
  t1 : ∀ y δ, |u (y + δ) - u y| ≤ L * ‖δ‖
  t2 : ∀ y δ, |u (y + δ) - u y - G y ⬝ᵥ δ| ≤ L * ‖δ‖ ^ 2
  t3 : ∀ y δ, |u (y + δ) - u y - G y ⬝ᵥ δ - 1 / 2 * (δ ⬝ᵥ (Hs y *ᵥ δ))| ≤ L * ‖δ‖ ^ 3

/-- The kernels are indexed by pairs `(a,b)`, which give the directions `v`. -/
abbrev Dir (k : ℕ) := Fin k × Fin k

/-- `v = e_a` if `a = b`, and `v = e_a + e_b` otherwise. -/
def dirV (d : Dir k) : Fin k → ℝ := Pi.single d.1 1 + if d.1 = d.2 then 0 else Pi.single d.2 1

/-- The standing assumptions. -/
structure CavB.OK (B : CavB k m) : Prop where
  hα : 0 < B.α
  hlam : 0 < B.lam
  hc : B.c ∈ Set.Ioc (0 : ℝ) 1
  hvk : 0 ≤ B.vk
  hV : FinSet B.V B.μ
  hU : UnitV B.V
  hν : B.ν ∈ stdSimplex ℝ (Fin m)
  hu : U3 B.u B.G B.Hs B.L
  CK0 : 0 < B.CK
  CK2 : ∀ x d, 2 * (B.V x ⬝ᵥ dirV d) ^ 2 ≤ B.CK

variable {t : ℕ}

/-- The indices of the marks at a vertex: the entries of `w ∈ ℝ^{p×k}` and the tensors of the fields `Y_e`. -/
abbrev CI (k p : ℕ) {t : ℕ} (T : Fin t → DIdx) :=
  (Fin p × Fin k) ⊕ (Σ e : Dir k × Fin t, Fin (T e.2).a0 → Option (Fin p))

/-- The perturbation parameters. -/
abbrev ZPar (k m t : ℕ) := (Fin m ⊕ (Dir k × Fin t)) → ℝ

/-- `z ∈ [1,2]^{…}`. -/
def ZOK (z : ZPar k m t) : Prop := ∀ i, z i ∈ Set.Icc (1 : ℝ) 2

namespace CavB

variable (B : CavB k m)

/-- `y_i(R) = s Σ_{m<p} g_{im} R_m`. -/
def y (s : ℝ) {p : ℕ} (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ) : Fin k → ℝ := s • ∑ j : Fin p, g (i, j) • B.V (c j)

/-- `Υ(ν') = ϰ|ν' − ν|²`. -/
def Ups (ν' : Fin m → ℝ) : ℝ := B.vk * ∑ x, (ν' x - B.ν x) ^ 2

/-- `∇Υ(ν')`. -/
def dUps (ν' : Fin m → ℝ) (x : Fin m) : ℝ := 2 * B.vk * (ν' x - B.ν x)

/-- The coordinates `R_i·v/√(pC_K)`, and the added coordinate `√(1 − q¹¹/C_K)`. -/
def feat (d : Dir k) {p : ℕ} (c : Fin p → Fin m) : Option (Fin p) → ℝ
  | some i => (B.V (c i) ⬝ᵥ dirV d) / √(p * B.CK)
  | none => √(1 - (∑ i, (B.V (c i) ⬝ᵥ dirV d) ^ 2) / (p * B.CK))

/-- The kernel `𝖪_v`. -/
def Kr (d : Dir k) {p : ℕ} (c c' : Fin p → Fin m) : ℝ := ∑ i, B.feat d c i * B.feat d c' i

/-- `p^{3/8}`. -/
def tp (p : ℕ) : ℝ := (p : ℝ) ^ (3 / 8 : ℝ)

/-- The coefficients of the exponent at depth `l`. -/
def wf (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} (c : Fin p → Fin m) (l : ℕ) : CI k p T → ℝ
  | .inl q => -B.lam * √B.α * √(B.c * inc r l) * B.V (c q.1) q.2
  | .inr τ => tp p * z (.inr τ.1) * √(Jinc r (T τ.1.2).b0 l) * ∏ j, B.feat τ.1.1 c (τ.2 j)

/-- The part of the exponent that depends on the assignment only. -/
def Dd (r : ℕ) (z : ZPar k m t) {p : ℕ} (c : Fin p → Fin m) : ℝ :=
  -(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * ∑ j, B.V (c j) ⬝ᵥ B.V (c j)) - p * B.Ups (typ c) +
    (p : ℝ) ^ (3 / 4 : ℝ) * ∑ x, z (.inl x) * typ c x

/-- The energy. -/
def en (s : ℝ) {p : ℕ} (x : ℕ × (ℕ × ℕ → ℝ)) (c : Fin p → Fin m) : ℝ := -B.lam * ∑ i ∈ range x.1, B.u (B.y s x.2 c i)

/-- The exponent `H_p(R,γ)` (`eq:cavH`) at scale `s`. -/
def H (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) {p : ℕ} (x : ℕ × (ℕ × ℕ → ℝ)) (ω : Branch (CI k p T → ℝ) r)
    (c : Fin p → Fin m) : ℝ := B.en s x c + B.Dd r z c + bEv ω fun l => toF (B.wf r T z c l)

/-- The law of `(n, g)`. -/
def Q (p : ℕ) : Measure (ℕ × (ℕ × ℕ → ℝ)) := (poissonMeasure (B.α * p).toNNReal).prod (gInf (ℕ × ℕ))

end CavB

instance (B : CavB k m) (p : ℕ) : IsProbabilityMeasure (B.Q p) := by unfold CavB.Q; infer_instance

/-- The law of the marks. -/
abbrev Pg (I : Type) [Fintype I] : ℕ → Measure (I → ℝ) := fun _ => gaussV (E := I) 1

/-- `μ^{⊗p}` on assignments. -/
def muP (p : ℕ) (μ : Fin m → ℝ) : Measure (Fin p → Fin m) := Measure.pi fun _ => muM μ

/-- The scale `p^{−1/2}`. -/
def scP (p : ℕ) : ℝ := (√(p : ℝ))⁻¹

/-! ### Elementary facts -/

section Elem

variable {B : CavB k m}

lemma dot_le_one {a b : Fin k → ℝ} (ha : a ⬝ᵥ a ≤ 1) (hb : b ⬝ᵥ b ≤ 1) : |a ⬝ᵥ b| ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ a b
  have h1 : (a ⬝ᵥ b) ^ 2 ≤ 1 := by
    refine h.trans ?_
    have e1 : ∑ i, a i ^ 2 = a ⬝ᵥ a := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, b i ^ 2 = b ⬝ᵥ b := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    exact mul_le_one₀ ha (by rw [← e2]; positivity) hb
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

lemma V_abs (hB : B.OK) (x : Fin m) (a : Fin k) : |B.V x a| ≤ 1 := by
  have h := hB.hU x
  have : B.V x a ^ 2 ≤ B.V x ⬝ᵥ B.V x := by
    have := Finset.single_le_sum (f := fun i => B.V x i * B.V x i) (fun i _ => mul_self_nonneg _) (mem_univ a)
    rw [pow_two]; exact this
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

lemma muM_prob (hV : FinSet B.V B.μ) : IsProbabilityMeasure (muM B.μ) := by
  refine ⟨?_⟩
  unfold muM
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => (hV.pos x).le, hV.sum, ENNReal.ofReal_one]

lemma muP_prob (hV : FinSet B.V B.μ) (p : ℕ) : IsProbabilityMeasure (muP p B.μ) := by
  have := muM_prob hV; unfold muP; infer_instance

/-- `Σ_i (R_iv)²/(pC_K) ≤ 1/2`. -/
lemma feat_half (hB : B.OK) (d : Dir k) {p : ℕ} (c : Fin p → Fin m) :
    (∑ i, (B.V (c i) ⬝ᵥ dirV d) ^ 2) / (p * B.CK) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp
  have hp : (0 : ℝ) < p := by exact_mod_cast h
  rw [div_le_iff₀ (mul_pos hp hB.CK0)]
  calc ∑ i, (B.V (c i) ⬝ᵥ dirV d) ^ 2 ≤ ∑ _i : Fin p, B.CK / 2 := Finset.sum_le_sum fun i _ => by have := hB.CK2 (c i) d; linarith
    _ = _ := by simp; ring

lemma feat_sq (hB : B.OK) (d : Dir k) {p : ℕ} (hp : 0 < p) (c : Fin p → Fin m) : ∑ i, B.feat d c i ^ 2 = 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hC := mul_pos hp' hB.CK0
  have h := feat_half hB d c
  rw [Fintype.sum_option]
  simp only [CavB.feat, div_pow, Real.sq_sqrt hC.le]
  rw [Real.sq_sqrt (by linarith), ← Finset.sum_div]; ring

lemma Kr_self (hB : B.OK) (d : Dir k) {p : ℕ} (hp : 0 < p) (c : Fin p → Fin m) : B.Kr d c c = 1 := by
  rw [← feat_sq hB d hp c]; exact Finset.sum_congr rfl fun i _ => (pow_two _).symm

lemma Kr_abs (hB : B.OK) (d : Dir k) {p : ℕ} (hp : 0 < p) (c c' : Fin p → Fin m) : |B.Kr d c c'| ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (B.feat d c) (B.feat d c')
  rw [feat_sq hB d hp, feat_sq hB d hp, one_mul] at h
  exact abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two]; exact h)

lemma tens_dot {p : ℕ} (f g : Option (Fin p) → ℝ) (a : ℕ) :
    ∑ i : Fin a → Option (Fin p), (∏ j, f (i j)) * ∏ j, g (i j) = (∑ i, f i * g i) ^ a := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun i _ => (Finset.prod_mul_distrib).symm

/-- The covariances of the coefficients. -/
lemma wf_dot (hB : B.OK) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} (c c' : Fin p → Fin m) (l : ℕ) :
    ∑ i, B.wf r T z c l i * B.wf r T z c' l i = B.lam ^ 2 * B.α * (B.c * inc r l) * ∑ j, B.V (c j) ⬝ᵥ B.V (c' j) +
      CavB.tp p ^ 2 * ∑ e, z (.inr e) ^ 2 * (Jinc r (T e.2).b0 l * B.Kr e.1 c c' ^ (T e.2).a0) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [CavB.wf]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := Real.mul_self_sqrt hB.hα.le
    have h2 := Real.mul_self_sqrt (mul_nonneg hB.hc.1.le (inc_nonneg r l))
    calc _ = B.lam ^ 2 * (√B.α * √B.α) * (√(B.c * inc r l) * √(B.c * inc r l)) * (B.V (c j) a * B.V (c' j) a) := by ring
      _ = _ := by rw [h1, h2]
  · rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [CavB.wf]
    have h1 := Real.mul_self_sqrt (Jinc_nonneg r (T e.2).b0 l)
    calc _ = ∑ i : Fin (T e.2).a0 → Option (Fin p), CavB.tp p ^ 2 * z (.inr e) ^ 2 * (√(Jinc r (T e.2).b0 l) * √(Jinc r (T e.2).b0 l)) *
          ((∏ j, B.feat e.1 c (i j)) * ∏ j, B.feat e.1 c' (i j)) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← Finset.mul_sum, tens_dot, h1, CavB.Kr]; ring

end Elem

/-! ### Regularity in the marks -/

section Reg

variable {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ}

lemma bEv_zero {I : Type} (φ : ℕ → I →₀ ℝ) : bEv (0 : Branch (I → ℝ) r) φ = 0 := by
  unfold bEv
  exact Finset.sum_eq_zero fun l _ => by simp [lc_def, Finsupp.sum]

lemma bEv_lip {I : Type} [Fintype I] (φ : ℕ → I → ℝ) {K : ℝ} (hK : ∀ l ≤ r, ∑ i, |φ l i| ≤ K) :
    LipB (r := r) K fun ω => bEv ω fun l => toF (φ l) := fun ω ω' => by
  dsimp only
  rw [bEv_toF, bEv_toF, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  have h1 : ∑ i, ω l i * φ l i - ∑ i, ω' l i * φ l i ≤ ∑ i, |φ l i| * ‖ω l - ω' l‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : |ω l i - ω' l i| ≤ ‖ω l - ω' l‖ := by simpa using norm_le_pi_norm (ω l - ω' l) i
    calc ω l i * φ l i - ω' l i * φ l i = φ l i * (ω l i - ω' l i) := by ring
      _ ≤ |φ l i * (ω l i - ω' l i)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  rw [← Finset.sum_mul] at h1
  have := mul_le_mul_of_nonneg_right (hK l hl) (norm_nonneg (ω l - ω' l))
  linarith

lemma measurable_bEv {I : Type} (φ : ℕ → I →₀ ℝ) : Measurable fun ω : Branch (I → ℝ) r => bEv ω φ := by
  unfold bEv; exact Finset.measurable_sum _ fun l _ => (measurable_lc _).comp (measurable_pi_apply l)

/-- A deterministic function plus a linear function of the marks is an admissible exponent, over a finite set. -/
lemma HOK_lin {I S : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] (h : S → ℝ) (φ : S → ℕ → I → ℝ) :
    ∃ K C : ℝ, HOK (r := r) (fun ω s => h s + bEv ω fun l => toF (φ s l)) K C := by
  have := Fintype.ofFinite S
  refine ⟨∑ s, ∑ l ∈ range (r + 1), ∑ i, |φ s l i|, ∑ s, |h s|, by positivity, ?_, fun s => ?_, fun s => ?_⟩
  · refine measurable_from_prod_countable_left fun s => ?_
    have h1 : Measurable fun ω : Branch (I → ℝ) r => bEv ω fun l => toF (φ s l) := measurable_bEv _
    have h2 : Measurable fun ω : Branch (I → ℝ) r => h s + (bEv ω fun l => toF (φ s l)) := h1.const_add (h s)
    exact h2
  · intro ω ω'
    have h1 := bEv_lip (r := r) (φ s) (K := ∑ s, ∑ l ∈ range (r + 1), ∑ i, |φ s l i|) (fun l hl => by
      refine (Finset.single_le_sum (f := fun l => ∑ i, |φ s l i|) (fun l _ => by positivity)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans ?_
      exact Finset.single_le_sum (f := fun s => ∑ l ∈ range (r + 1), ∑ i, |φ s l i|) (fun s _ => by positivity) (mem_univ s)) ω ω'
    dsimp only at h1 ⊢; linarith
  · rw [bEv_zero, add_zero]
    exact Finset.single_le_sum (f := fun s => |h s|) (fun s _ => abs_nonneg _) (mem_univ s)

lemma H_HOK (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) {p : ℕ} (x : ℕ × (ℕ × ℕ → ℝ)) :
    ∃ K C : ℝ, HOK (B.H r T z s (p := p) x) K C :=
  HOK_lin (fun c => B.en s x c + B.Dd r z c) fun c => B.wf r T z c

lemma measurable_y (B : CavB k m) (s : ℝ) (c : Fin p → Fin m) (i : ℕ) : Measurable fun g : ℕ × ℕ → ℝ => B.y s g c i := by
  unfold CavB.y; fun_prop

lemma U3.cont {u : (Fin k → ℝ) → ℝ} {G Hs} {L : ℝ} (h : U3 u G Hs L) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (g := fun y' => L * ‖y' - y‖) (fun y' => ?_) ?_)
  · rw [Real.dist_eq]; have := h.t1 y (y' - y); rwa [add_sub_cancel] at this
  · have : Filter.Tendsto (fun y' => L * ‖y' - y‖) (nhds y) (nhds (L * ‖y - y‖)) := by
      exact (Continuous.tendsto (by fun_prop) y)
    simpa using this

lemma measurable_en (hB : B.OK) (s : ℝ) (c : Fin p → Fin m) : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => B.en s x c := by
  refine measurable_from_prod_countable_right fun n => ?_
  have h : Measurable fun g : ℕ × ℕ → ℝ => ∑ i ∈ range n, B.u (B.y s g c i) :=
    Finset.measurable_fun_sum _ fun i _ => hB.hu.cont.measurable.comp (measurable_y B s c i)
  exact h.const_mul _

lemma measurable_H (hB : B.OK) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) :
    Measurable fun q : (ℕ × (ℕ × ℕ → ℝ)) × Branch (CI k p T → ℝ) r × (Fin p → Fin m) => B.H r T z s q.1 q.2.1 q.2.2 := by
  have : Measurable fun q : ((ℕ × (ℕ × ℕ → ℝ)) × Branch (CI k p T → ℝ) r) × (Fin p → Fin m) => B.H r T z s q.1.1 q.1.2 q.2 :=
    measurable_from_prod_countable_left fun c => by
      have h1 : Measurable fun q : (ℕ × (ℕ × ℕ → ℝ)) × Branch (CI k p T → ℝ) r => B.en s q.1 c :=
        (measurable_en hB s c).comp measurable_fst
      have h2 : Measurable fun q : (ℕ × (ℕ × ℕ → ℝ)) × Branch (CI k p T → ℝ) r => bEv q.2 fun l => toF (B.wf r T z c l) :=
        (measurable_bEv fun l => toF (B.wf r T z c l)).comp measurable_snd
      exact (h1.add_const (B.Dd r z c)).add h2
  exact this.comp (f := fun q : (ℕ × (ℕ × ℕ → ℝ)) × Branch (CI k p T → ℝ) r × (Fin p → Fin m) => ((q.1, q.2.1), q.2.2)) (by fun_prop)

end Reg

end GaussianComparison.Cascade.Cav
