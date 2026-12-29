/-
Paper V, `lem:gtype` (a): the functional at fixed type `g_ν(q) = sup_f {ψ_f(q) + Σ_x ν_x f(x)}`.

* `g_ν(0) = KL(ν|μ)` (the Gibbs variational principle): `ψ_f(0) = −log Σ_x μ_x e^{f(x)}`, Jensen's inequality for
  `exp` gives `≤`, and `f = log(ν/μ)` on the support of `ν`, `f = −N` off it, gives `≥` as `N → ∞`.
* `g_ν` is `1`-Lipschitz in `∫‖·‖_F`, since each `ψ_f` is (`lem_functionals_a_psi`).
* Continuity in `ν` on the simplex: lower semicontinuity since `g` is a supremum of affine functions of `ν`; upper
  semicontinuity by writing `ν_j = (1 − t_j)ν + t_j w_j` with `w_j` in the simplex and `t_j ≤ ‖ν_j − ν‖/min_{ν_x>0} ν_x`,
  and using convexity together with the bound `g_w(q) ≤ max_x log(1/μ_x) + ∫‖q‖_F`.
-/
import GaussianComparison.Cascade.PsiExt

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-! ### `ψ_f` at `q = 0` -/

lemma zero_eq_stp : (0 : ℝ → KM k) = stp 0 (0 : ℕ → KM k) := by funext s; simp [stp]

lemma zero_mem_QP : (0 : ℝ → KM k) ∈ QP k := by
  refine ⟨fun s _ => Matrix.PosSemidef.zero, fun s _ t _ _ => by simpa using Matrix.PosSemidef.zero,
    fun s _ => continuousWithinAt_const, 0, fun s _ => by simpa using Matrix.PosSemidef.zero⟩

lemma psiF_zero {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) :
    psiF V μ f 0 = -log (∑ x, μ x * exp (f x)) := by
  rw [zero_eq_stp, (lem_functionals_a_psi hV hU f).1 0 _ (monoT_zero (r := 0) (k := k))]
  have hH : ∀ ω x, Hq (r := 0) V f (0 : ℕ → KM k) ω x = f x := fun ω x => by
    simp [Hq, wq, prevM, show msq (0 : KM k) = 0 from CFC.sqrt_zero]
  simp only [psiStep, casc, Xrec, lfE, hH, integral_muM (fun x => (hV.pos x).le), integral_const,
    smul_eq_mul]
  have : IsProbabilityMeasure (brLaw (gK k) 0) := by unfold brLaw; infer_instance
  rw [probReal_univ, one_mul]

/-! ### The Gibbs variational principle -/

/-- `KL(ν|μ) = Σ_x ν_x log(ν_x/μ_x)`. -/
def KLd (ν μ : Fin m → ℝ) : ℝ := ∑ x, ν x * log (ν x / μ x)

/-- `Σ ν f − log Σ μ e^f ≤ KL(ν|μ)`. -/
lemma gibbs_le {μ ν : Fin m → ℝ} (hμ : ∀ x, 0 < μ x) (hν : ν ∈ stdSimplex ℝ (Fin m)) (f : Fin m → ℝ) :
    ∑ x, ν x * f x - log (∑ x, μ x * exp (f x)) ≤ KLd ν μ := by
  set S := Finset.univ.filter fun x => 0 < ν x
  have hS : ∑ x ∈ S, ν x = 1 := by
    rw [← hν.2, Finset.sum_filter_of_ne fun x _ hx => lt_of_le_of_ne (hν.1 x) (Ne.symm hx)]
  have hoff : ∀ g : Fin m → ℝ, ∑ x, ν x * g x = ∑ x ∈ S, ν x * g x := fun g => by
    rw [Finset.sum_filter_of_ne]
    intro x _ hx
    exact lt_of_le_of_ne (hν.1 x) (fun h => hx (by rw [← h, zero_mul]))
  have hj := (convexOn_exp.map_sum_le (t := S) (w := ν) (p := fun x => f x - log (ν x / μ x))
    (fun x hx => (hν.1 x)) hS (fun _ _ => Set.mem_univ _))
  simp only [smul_eq_mul] at hj
  have e1 : ∀ x ∈ S, ν x * exp (f x - log (ν x / μ x)) = μ x * exp (f x) := fun x hx => by
    have hx' : 0 < ν x := (Finset.mem_filter.1 hx).2
    rw [Real.exp_sub, Real.exp_log (div_pos hx' (hμ x))]
    field_simp
  rw [Finset.sum_congr rfl e1] at hj
  have h2 : ∑ x ∈ S, μ x * exp (f x) ≤ ∑ x, μ x * exp (f x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => (mul_pos (hμ x) (exp_pos _)).le
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_of_sum_ne_zero (s := S) (f := ν) (by rw [hS]; exact one_ne_zero)
  have hZ : 0 < ∑ x, μ x * exp (f x) :=
    Finset.sum_pos (fun x _ => mul_pos (hμ x) (exp_pos _)) ⟨x₀, mem_univ _⟩
  have h3 := Real.log_le_log (exp_pos _) (hj.trans h2)
  rw [Real.log_exp] at h3
  have e2 : ∑ x ∈ S, ν x * (f x - log (ν x / μ x)) = ∑ x, ν x * f x - KLd ν μ := by
    rw [hoff f, KLd, hoff fun x => log (ν x / μ x), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  linarith

/-- A uniform bound: `Σ ν f − log Σ μ e^f ≤ Σ_x log(1/μ_x)`. -/
lemma val_zero_le {μ ν : Fin m → ℝ} (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) (hν : ν ∈ stdSimplex ℝ (Fin m))
    (f : Fin m → ℝ) : ∑ x, ν x * f x - log (∑ x, μ x * exp (f x)) ≤ ∑ x, -log (μ x) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hν.2; rw [h, Finset.sum_empty] at this; exact zero_ne_one this
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ f hne
  have h1 : ∑ x, ν x * f x ≤ f x₀ := by
    calc ∑ x, ν x * f x ≤ ∑ x, ν x * f x₀ := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hx₀ x (mem_univ _)) (hν.1 x)
      _ = f x₀ := by rw [← Finset.sum_mul, hν.2, one_mul]
  have h2 : log (μ x₀) + f x₀ ≤ log (∑ x, μ x * exp (f x)) := by
    rw [← Real.log_exp (f x₀), ← Real.log_mul (hμ x₀).ne' (exp_pos _).ne']
    exact Real.log_le_log (mul_pos (hμ x₀) (exp_pos _))
      (Finset.single_le_sum (f := fun x => μ x * exp (f x)) (fun x _ => (mul_pos (hμ x) (exp_pos _)).le)
        (mem_univ x₀))
  have h3 : ∀ x, 0 ≤ -log (μ x) := fun x => by
    have : μ x ≤ 1 := hμ1 ▸ Finset.single_le_sum (fun y _ => (hμ y).le) (mem_univ x)
    linarith [Real.log_nonpos (hμ x).le this]
  have h4 : -log (μ x₀) ≤ ∑ x, -log (μ x) := Finset.single_le_sum (fun x _ => h3 x) (mem_univ x₀)
  linarith

lemma L1d_comm (q q' : ℝ → KM k) : L1d q q' = L1d q' q := by
  unfold L1d; congr 1; funext s; exact nF_sub_comm _ _

section G

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)

include hV hU in
lemma val_le (f : Fin m → ℝ) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {q : ℝ → KM k} (hq : q ∈ QP k) :
    psiF V μ f q + ∑ x, ν x * f x ≤ ∑ x, -log (μ x) + L1d q 0 := by
  have h1 := (lem_functionals_a_psi hV hU f).2.2 q hq 0 zero_mem_QP
  have h2 := val_zero_le hV.pos hV.sum hν f
  rw [psiF_zero hV hU] at h1
  linarith [le_abs_self (psiF V μ f q - -log (∑ x, μ x * exp (f x)))]

include hV hU in
lemma gnu_bdd {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {q : ℝ → KM k} (hq : q ∈ QP k) :
    BddAbove (Set.range fun f : Fin m → ℝ => psiF V μ f q + ∑ x, ν x * f x) :=
  ⟨_, Set.forall_mem_range.2 fun f => val_le hV hU f hν hq⟩

include hV hU in
lemma le_gnu {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {q : ℝ → KM k} (hq : q ∈ QP k) (f : Fin m → ℝ) :
    psiF V μ f q + ∑ x, ν x * f x ≤ gnu V μ ν q :=
  le_csSup (gnu_bdd hV hU hν hq) ⟨f, rfl⟩

lemma gnu_le {ν : Fin m → ℝ} {q : ℝ → KM k} {c : ℝ} (h : ∀ f : Fin m → ℝ, psiF V μ f q + ∑ x, ν x * f x ≤ c) :
    gnu V μ ν q ≤ c :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 h)

include hV hU in
lemma gnu_zero {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) : gnu V μ ν 0 = KLd ν μ := by
  refine le_antisymm (gnu_le fun f => ?_) (le_of_forall_lt fun w hw => ?_)
  · rw [psiF_zero hV hU]; linarith [gibbs_le hV.pos hν f]
  set N : ℝ := -log (KLd ν μ - w) + 1
  set fN : Fin m → ℝ := fun x => if 0 < ν x then log (ν x / μ x) else -N
  have hsum : ∑ x, ν x * fN x = KLd ν μ := by
    unfold KLd
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : 0 < ν x
    · simp [fN, h]
    · have : ν x = 0 := le_antisymm (not_lt.1 h) (hν.1 x)
      simp [this]
  have hterm : ∀ x, μ x * exp (fN x) ≤ ν x + μ x * exp (-N) := fun x => by
    by_cases h : 0 < ν x
    · simp only [fN, h, if_true]
      rw [Real.exp_log (div_pos h (hV.pos x)), mul_div_cancel₀ _ (hV.pos x).ne']
      linarith [mul_pos (hV.pos x) (exp_pos (-N))]
    · simp only [fN, h, if_false]; linarith [hν.1 x]
  have hZ : 0 < ∑ x, μ x * exp (fN x) := by
    obtain ⟨x₀⟩ : Nonempty (Fin m) := ⟨⟨0, hV.ne⟩⟩
    exact Finset.sum_pos (fun x _ => mul_pos (hV.pos x) (exp_pos _)) ⟨x₀, mem_univ _⟩
  have hZle : ∑ x, μ x * exp (fN x) ≤ 1 + exp (-N) := by
    refine (Finset.sum_le_sum fun x _ => hterm x).trans_eq ?_
    rw [Finset.sum_add_distrib, hν.2, ← Finset.sum_mul, hV.sum, one_mul]
  have hlog : log (∑ x, μ x * exp (fN x)) ≤ exp (-N) := by
    have := Real.log_le_sub_one_of_pos hZ
    linarith
  have hwN : exp (-N) < KLd ν μ - w := by
    have hp : 0 < KLd ν μ - w := by linarith
    have : exp (-N) = (KLd ν μ - w) * exp (-1) := by
      rw [show -N = log (KLd ν μ - w) + -1 by ring, Real.exp_add, Real.exp_log hp]
    rw [this]
    exact mul_lt_of_lt_one_right hp (by rw [Real.exp_lt_one_iff]; norm_num)
  have hval := le_gnu hV hU hν zero_mem_QP fN
  rw [psiF_zero hV hU, hsum] at hval
  linarith

include hV hU in
lemma gnu_lip {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {q q' : ℝ → KM k} (hq : q ∈ QP k)
    (hq' : q' ∈ QP k) : |gnu V μ ν q - gnu V μ ν q'| ≤ L1d q q' := by
  have one : ∀ {a b : ℝ → KM k}, a ∈ QP k → b ∈ QP k → gnu V μ ν a ≤ gnu V μ ν b + L1d a b :=
    fun {a b} ha hb => gnu_le fun f => by
      have h1 := (lem_functionals_a_psi hV hU f).2.2 a ha b hb
      have h2 := le_gnu hV hU hν hb f
      linarith [le_abs_self (psiF V μ f a - psiF V μ f b)]
  have h1 := one hq hq'
  have h2 := one hq' hq
  rw [L1d_comm] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

include hV hU in
lemma gnu_convex {ν w : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) (hw : w ∈ stdSimplex ℝ (Fin m)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q : ℝ → KM k} (hq : q ∈ QP k) :
    gnu V μ ((1 - t) • ν + t • w) q ≤ (1 - t) * gnu V μ ν q + t * gnu V μ w q := gnu_le fun f => by
  have h1 := le_gnu hV hU hν hq f
  have h2 := le_gnu hV hU hw hq f
  have e : psiF V μ f q + ∑ x, ((1 - t) • ν + t • w) x * f x =
      (1 - t) * (psiF V μ f q + ∑ x, ν x * f x) + t * (psiF V μ f q + ∑ x, w x * f x) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    rw [show psiF V μ f q = (1 - t) * psiF V μ f q + t * psiF V μ f q by ring]
    simp only [mul_assoc]; ring
  rw [e]
  nlinarith

end G

/-! ### Continuity in the type -/

lemma exists_pos_lb (ν₀ : Fin m → ℝ) : ∃ c > 0, ∀ x, 0 < ν₀ x → c ≤ ν₀ x := by
  by_cases h : ∃ x, 0 < ν₀ x
  · set S := Finset.univ.filter fun x => 0 < ν₀ x
    have hS : S.Nonempty := by obtain ⟨x, hx⟩ := h; exact ⟨x, by simp [S, hx]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := S.exists_min_image ν₀ hS
    exact ⟨ν₀ x₀, (Finset.mem_filter.1 hx₀).2, fun x hx => hmin x (by simp [S, hx])⟩
  · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ h⟩

lemma abs_comp_le (ν ν₀ : Fin m → ℝ) (x : Fin m) : |ν x - ν₀ x| ≤ ‖ν - ν₀‖ := by
  have := norm_le_pi_norm (ν - ν₀) x
  rwa [Real.norm_eq_abs, Pi.sub_apply] at this

section GC

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)

include hV hU in
/-- Upper semicontinuity in `ν`, with a rate, by convexity. -/
lemma gnu_upper {ν₀ ν : Fin m → ℝ} (h0 : ν₀ ∈ stdSimplex ℝ (Fin m)) (hν : ν ∈ stdSimplex ℝ (Fin m)) {c : ℝ}
    (hc : 0 < c) (hcl : ∀ x, 0 < ν₀ x → c ≤ ν₀ x) (hd : ‖ν - ν₀‖ ≤ c) {q : ℝ → KM k} (hq : q ∈ QP k) :
    gnu V μ ν q ≤ gnu V μ ν₀ q + ‖ν - ν₀‖ / c * |∑ x, -log (μ x) + L1d q 0 - gnu V μ ν₀ q| := by
  set d := ‖ν - ν₀‖ with hd_def
  set t := d / c with ht_def
  have hdn : 0 ≤ d := norm_nonneg _
  by_cases ht : t = 0
  · have hd0 : d = 0 := by
      rcases div_eq_zero_iff.1 ht with h | h
      · exact h
      · exact absurd h hc.ne'
    have : ν = ν₀ := sub_eq_zero.1 (norm_eq_zero.1 hd0)
    subst this
    rw [ht, zero_mul, add_zero]
  have ht0 : 0 < t := lt_of_le_of_ne (div_nonneg hdn hc.le) (Ne.symm ht)
  have ht1 : t ≤ 1 := (div_le_one hc).2 hd
  set w : Fin m → ℝ := t⁻¹ • (ν - (1 - t) • ν₀) with hw_def
  have hwx : ∀ x, w x = t⁻¹ * (ν x - (1 - t) * ν₀ x) := fun x => by
    simp [w, Pi.smul_apply, smul_eq_mul]
  have hw : w ∈ stdSimplex ℝ (Fin m) := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [hwx]
      refine mul_nonneg (inv_nonneg.2 ht0.le) ?_
      by_cases hx : 0 < ν₀ x
      · have h1 := hcl x hx
        have h2 := (abs_le.1 (abs_comp_le ν ν₀ x)).1
        have h3 : d ≤ t * ν₀ x := by
          rw [ht_def, div_mul_eq_mul_div, le_div_iff₀ hc]
          exact mul_le_mul_of_nonneg_left h1 hdn
        linarith
      · have : ν₀ x = 0 := le_antisymm (not_lt.1 hx) (h0.1 x)
        rw [this, mul_zero, sub_zero]; exact hν.1 x
    · simp only [hwx, ← Finset.mul_sum, Finset.sum_sub_distrib, hν.2, h0.2, mul_one]
      field_simp; ring
  have hrep : ν = (1 - t) • ν₀ + t • w := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwx]
    field_simp
    ring
  have hcv := gnu_convex hV hU h0 hw ht0.le ht1 hq
  rw [← hrep] at hcv
  have hwb : gnu V μ w q ≤ ∑ x, -log (μ x) + L1d q 0 := gnu_le fun f => val_le hV hU f hw hq
  have e1 := mul_le_mul_of_nonneg_left hwb ht0.le
  have e2 := mul_le_mul_of_nonneg_left (le_abs_self (∑ x, -log (μ x) + L1d q 0 - gnu V μ ν₀ q)) ht0.le
  linarith

include hV hU in
/-- Lower semicontinuity in `ν`, with a rate depending on `ε`. -/
lemma gnu_lower {ν₀ : Fin m → ℝ} (h0 : ν₀ ∈ stdSimplex ℝ (Fin m)) {q : ℝ → KM k} (hq : q ∈ QP k) {ε : ℝ}
    (hε : 0 < ε) : ∃ C ≥ 0, ∀ ν ∈ stdSimplex ℝ (Fin m), gnu V μ ν₀ q - ε - ‖ν - ν₀‖ * C ≤ gnu V μ ν q := by
  obtain ⟨y, ⟨f, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty
    (fun f : Fin m → ℝ => psiF V μ f q + ∑ x, ν₀ x * f x)) (show gnu V μ ν₀ q - ε < gnu V μ ν₀ q by linarith)
  refine ⟨∑ x, |f x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun ν hν => ?_⟩
  have h1 := le_gnu hV hU hν hq f
  have h2 : |∑ x, (ν x - ν₀ x) * f x| ≤ ‖ν - ν₀‖ * ∑ x, |f x| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_comp_le ν ν₀ x) (abs_nonneg _)
  have e : ∑ x, ν x * f x = ∑ x, ν₀ x * f x + ∑ x, (ν x - ν₀ x) * f x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  dsimp only at hy
  linarith [neg_abs_le (∑ x, (ν x - ν₀ x) * f x)]

end GC

/-- **`lem:gtype` (a)**: `g_ν(0) = KL(ν|μ)`, `g_ν` is `1`-Lipschitz, and `(ν,q) ↦ g_ν(q)` is continuous on `𝒫(Λ) × 𝒬`.
(Moved here from `Types.lean`.) -/
theorem lem_gtype_a {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) :
    (∀ ν ∈ stdSimplex ℝ (Fin m), gnu V μ ν 0 = ∑ x, ν x * log (ν x / μ x) ∧
      (∀ q ∈ QP k, BddAbove (Set.range fun f : Fin m → ℝ => psiF V μ f q + ∑ x, ν x * f x)) ∧
      ∀ q ∈ QP k, ∀ q' ∈ QP k, |gnu V μ ν q - gnu V μ ν q'| ≤ L1d q q') ∧
    ∀ (ν : ℕ → Fin m → ℝ) (ν₀ : Fin m → ℝ) (q : ℕ → ℝ → KM k) (q₀ : ℝ → KM k),
      (∀ j, ν j ∈ stdSimplex ℝ (Fin m)) → (∀ j, q j ∈ QP k) → q₀ ∈ QP k → Tendsto ν atTop (𝓝 ν₀) →
      Tendsto (fun j => L1d (q j) q₀) atTop (𝓝 0) →
        Tendsto (fun j => gnu V μ (ν j) (q j)) atTop (𝓝 (gnu V μ ν₀ q₀)) := by
  refine ⟨fun ν hν => ⟨gnu_zero hV hU hν, fun q hq => gnu_bdd hV hU hν hq,
    fun q hq q' hq' => gnu_lip hV hU hν hq hq'⟩, ?_⟩
  intro ν ν₀ q q₀ hν hq hq₀ hνt hqt
  have h0 : ν₀ ∈ stdSimplex ℝ (Fin m) := (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).mem_of_tendsto hνt (Eventually.of_forall hν)
  obtain ⟨c, hc, hcl⟩ := exists_pos_lb ν₀
  set D := |∑ x, -log (μ x) + L1d q₀ 0 - gnu V μ ν₀ q₀|
  have hd : Tendsto (fun j => ‖ν j - ν₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hνt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := gnu_lower hV hU h0 hq₀ (show 0 < ε / 4 by linarith)
  have hD : 0 ≤ D := abs_nonneg _
  set δ := min c (min (ε / 4 / (D / c + 1)) (ε / 4 / (C + 1)))
  have hδ : 0 < δ := lt_min hc (lt_min (by positivity) (by positivity))
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hd δ hδ
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hqt (ε / 4) (by linarith)
  refine ⟨max N1 N2, fun j hj => ?_⟩
  have hj1 : ‖ν j - ν₀‖ < δ := by
    have := hN1 j (le_of_max_le_left hj)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have hj2 : |L1d (q j) q₀| < ε / 4 := by
    have := hN2 j (le_of_max_le_right hj)
    rwa [Real.dist_eq, sub_zero] at this
  set d := ‖ν j - ν₀‖
  have hdn : 0 ≤ d := norm_nonneg _
  have hdc : d ≤ c := hj1.le.trans (min_le_left _ _)
  have hd1 : d < ε / 4 / (D / c + 1) := hj1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd2 : d < ε / 4 / (C + 1) := hj1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb1 : d / c * D ≤ ε / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hd1
    have : d / c * D = d * (D / c) := by ring
    rw [this]; nlinarith [div_nonneg hD hc.le]
  have hb2 : d * C ≤ ε / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hd2; nlinarith
  have hl := gnu_lip hV hU (hν j) (hq j) hq₀
  have hu := gnu_upper hV hU h0 (hν j) hc hcl hdc hq₀
  have hlo := hC (ν j) (hν j)
  rw [Real.dist_eq, abs_lt]
  have := abs_lt.1 hj2
  constructor <;> linarith [abs_le.1 hl]

end GaussianComparison.Cascade
