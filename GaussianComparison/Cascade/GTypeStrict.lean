/-
Paper V, `lem:gtype` (c): strict concavity of `f ↦ ψ_f(q)` modulo constants, uniformly in the depth.

* `casc_le_log`: `E X₀ ≤ log E e^{X_r}` (each step `ζ⁻¹ log E e^{ζX}`, `ζ ≤ 1`, is at most `log E e^X`).
* `log_gibbs_ge`: the tilted average of `log p(x)`, `p` the Gibbs law at the leaf, is bounded below uniformly in the depth:
  the tangent inequality with `L' = 2L − H(·,x)` and `casc_le_log`.
* `leaf_gap`: at a leaf `log Σp e^h ≥ Σp h + c p(x₁)p(x₂)` if `h(x₁) ≠ h(x₂)`.
* `phR_strict`: hence `φ_r(f+h) − φ_r(f) − ν_r(f)·h ≥ c > 0` for large depth, unless `h` is constant.
-/
import GaussianComparison.Cascade.GTypeB
import GaussianComparison.Cascade.FunctionalsC

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### `E X₀ ≤ log E e^{X_r}` -/

section Jensen

variable {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {r : ℕ}
  {P : ℕ → Measure M}

lemma integral_lin3 {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} (c : ℝ) {f g h : Ω → ℝ} (hf : Integrable f Q)
    (hg : Integrable g Q) (hh : Integrable h Q) :
    ∫ ω, (c * f ω - g ω - h ω) ∂Q = c * ∫ ω, f ω ∂Q - ∫ ω, g ω ∂Q - ∫ ω, h ω ∂Q := by
  have h1 := integral_sub ((hf.const_mul c).sub hg) hh
  have h2 := integral_sub (hf.const_mul c) hg
  simp only [Pi.sub_apply] at h1
  rw [h1, h2, integral_const_mul]

/-- `ζ⁻¹ log E e^{ζX} ≤ log E e^X` for `0 < ζ ≤ 1`, exponentiated. -/
lemma exp_step_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ} {ζ : ℝ} (h0 : 0 < ζ)
    (h1 : ζ ≤ 1) (hX : Integrable (fun z => exp (X z)) Q) (hζ : Integrable (fun z => exp (ζ * X z)) Q) :
    exp (ζ⁻¹ * log (∫ z, exp (ζ * X z) ∂Q)) ≤ ∫ z, exp (X z) ∂Q := by
  have hpos := integral_exp_pos hX
  have hpos' := integral_exp_pos hζ
  set A := log (∫ z, exp (X z) ∂Q) with hA
  have hAe : exp A = ∫ z, exp (X z) ∂Q := Real.exp_log hpos
  have hb : ∫ z, exp (ζ * X z) ∂Q ≤ exp (ζ * A) := by
    have hpt : ∀ z, exp (ζ * X z) ≤ exp (ζ * A) * ((1 - ζ) + ζ * exp (-A) * exp (X z)) := fun z => by
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (X z - A)) (by linarith : 0 ≤ 1 - ζ) h0.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
      have e1 : exp (ζ * X z) = exp (ζ * A) * exp (ζ * (X z - A)) := by rw [← exp_add]; ring_nf
      have e2 : exp (X z - A) = exp (-A) * exp (X z) := by rw [← exp_add]; ring_nf
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [e2] at hc; linarith
    have hi : Integrable (fun z => (1 - ζ) + ζ * exp (-A) * exp (X z)) Q := (integrable_const _).add (hX.const_mul _)
    refine (integral_mono hζ (hi.const_mul _) hpt).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (integrable_const _) (hX.const_mul _), integral_const, integral_const_mul,
      probReal_univ, one_smul, ← hAe, mul_assoc ζ, ← exp_add]
    simp
  rw [← hAe, exp_le_exp]
  have := Real.log_le_log hpos' hb
  rw [Real.log_exp] at this
  calc ζ⁻¹ * log (∫ z, exp (ζ * X z) ∂Q) ≤ ζ⁻¹ * (ζ * A) := mul_le_mul_of_nonneg_left this (inv_nonneg.2 h0.le)
    _ = A := by field_simp

lemma xrec_succ_le (hP : ExpMom P) {K : ℝ} (hK : 0 ≤ K) {L : Branch M r → ℝ} {m : ℕ} (hm : m < r) (hX : LipB K (Xrec P L m))
    (ω : Branch M r) :
    exp (Xrec P L (m + 1) ω) ≤
      ∫ z, exp (Xrec P L m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z)) ∂P (r - m) := by
  have hPj := hP.prob (r - m)
  have i1 := hX.integrable_exp_update hK hP 1 ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ (r - m)
  have i2 := hX.integrable_exp_update hK hP (zt r (r - m)) ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ (r - m)
  simp only [one_mul] at i1
  have h := exp_step_le (Q := P (r - m)) (ζ := zt r (r - m)) (zt_pos (by omega)) (zt_mem (by omega : r - m ≤ r)).2.le i1 i2
  rw [Xrec]; exact h

lemma exp_xrec_step (hP : ExpMom P) {K : ℝ} (hK : 0 ≤ K) {L : Branch M r → ℝ} {m : ℕ} (hm : m < r) (hX : LipB K (Xrec P L m))
    (h1 : Integrable (fun ω => exp (Xrec P L m ω)) (brLaw P r)) (h2 : Integrable (fun ω => exp (Xrec P L (m + 1) ω)) (brLaw P r)) :
    ∫ ω, exp (Xrec P L (m + 1) ω) ∂brLaw P r ≤ ∫ ω, exp (Xrec P L m ω) ∂brLaw P r := by
  have hmeas : Measurable fun ω => exp (Xrec P L m ω) := hX.continuous.rexp.measurable
  have e := integral_coord hP ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ hmeas h1
  have i := integrable_coord_integral hP ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ hmeas h1
  rw [e]
  exact integral_mono h2 i (xrec_succ_le hP hK hm hX)

lemma casc_le_log (hP : ExpMom P) {K : ℝ} (hK : 0 ≤ K) {L : Branch M r → ℝ} (hL : LipB K L) :
    casc P L ≤ log (∫ ω, exp (L ω) ∂brLaw P r) := by
  have := brLaw_prob (r := r) hP
  have hint : ∀ m ≤ r, Integrable (fun ω => exp (Xrec P L m ω)) (brLaw P r) := fun m hm => by
    have hX := hL.xrec hK hP m hm
    refine (hX.integrable_exp hP 1).mono' hX.continuous.rexp.measurable.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp, one_mul]; exact le_abs_self _
  have step : ∀ m ≤ r, ∫ ω, exp (Xrec P L m ω) ∂brLaw P r ≤ ∫ ω, exp (L ω) ∂brLaw P r := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      exact (exp_xrec_step hP hK hm (hL.xrec hK hP m (Nat.le_of_succ_le hm)) (hint m (Nat.le_of_succ_le hm)) (hint (m + 1) hm)).trans
        (ih (Nat.le_of_succ_le hm))
  have hX := hL.xrec hK hP r le_rfl
  have hXi := hX.integrable hP
  have hpos : 0 < ∫ ω, exp (L ω) ∂brLaw P r := integral_exp_pos (hint 0 (Nat.zero_le _))
  rw [← Real.exp_le_exp, Real.exp_log hpos]
  refine le_trans ?_ (step r le_rfl)
  -- Jensen
  have hpt : ∀ ω, exp (casc P L) * (1 + (Xrec P L r ω - casc P L)) ≤ exp (Xrec P L r ω) := fun ω => by
    have h1 := Real.add_one_le_exp (Xrec P L r ω - casc P L)
    have e : exp (Xrec P L r ω) = exp (casc P L) * exp (Xrec P L r ω - casc P L) := by rw [← exp_add]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hi : Integrable (fun ω => 1 + (Xrec P L r ω - casc P L)) (brLaw P r) :=
    (integrable_const _).add (hXi.sub (integrable_const _))
  have h := integral_mono (hi.const_mul (exp (casc P L))) (hint r le_rfl) hpt
  have e : ∫ ω, (1 + (Xrec P L r ω - casc P L)) ∂brLaw P r = 1 := by
    have e1 : ∀ ω, 1 + (Xrec P L r ω - casc P L) = Xrec P L r ω + (1 - casc P L) := fun ω => by ring
    simp_rw [e1]
    rw [integral_add hXi (integrable_const _), integral_const, probReal_univ, one_smul]
    show casc P L + _ = _
    ring
  rw [integral_const_mul, e, mul_one] at h
  exact h

end Jensen

/-! ### The Gaussian moment of the field -/

section Gauss

variable {k m r : ℕ}

lemma integral_exp_wq {q : ℕ → KM k} (hq : MonoT r q) (v : Fin k → ℝ) :
    ∫ ω, exp (√2 * (wq (r := r) q ω ⬝ᵥ v)) ∂brLaw (gK k) r = exp (v ⬝ᵥ (q r *ᵥ v)) := by
  have hs : ∀ (A : KM k) (hA : Aᵀ = A) (z : Fin k → ℝ), (A *ᵥ z) ⬝ᵥ v = ∑ a, z a * (A *ᵥ v) a := fun A hA z => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]; rfl
  set w : ℕ → Fin k → ℝ := fun l a => √2 * (msq (incr q l) *ᵥ v) a
  have e1 : ∀ ω : Branch (Fin k → ℝ) r, exp (√2 * (wq (r := r) q ω ⬝ᵥ v)) = ∏ l : Fin (r + 1), ∏ a, exp (w l a * ω l a) := fun ω => by
    simp only [← exp_sum]
    congr 1
    unfold wq
    rw [sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hs _ (msq_transpose _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [w, incr]; ring
  have e2 : ∀ l : Fin (r + 1), ∫ z : Fin k → ℝ, ∏ a, exp (w l a * z a) ∂gaussV (E := Fin k) 1 = exp (∑ a, w l a ^ 2 / 2) := fun l => by
    unfold gaussV
    rw [integral_fintype_prod_eq_prod (f := fun a x => exp (w l a * x)), exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    have := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) (w l a)
    simpa [ProbabilityTheory.mgf] using this
  simp_rw [e1]
  unfold brLaw
  rw [integral_fintype_prod_eq_prod (f := fun (l : Fin (r + 1)) (z : Fin k → ℝ) => ∏ a, exp (w l a * z a))]
  simp_rw [e2]
  rw [← exp_sum]
  congr 1
  have e3 : ∀ l ∈ range (r + 1), ∑ a, w l a ^ 2 / 2 = v ⬝ᵥ (incr q l *ᵥ v) := fun l hl => by
    have h1 := alf_inner (V := fun _ : Fin 1 => v) (incr_psd hq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) 0 0
    simp only [alf] at h1
    rw [← Finset.sum_div]
    simp only [w, pow_two]
    rw [h1]; ring
  rw [Fin.sum_univ_eq_sum_range (fun l => ∑ a, w l a ^ 2 / 2) (r + 1), Finset.sum_congr rfl e3, ← dotProduct_sum,
    ← sum_mulVec, sum_range_incr]

end Gauss

/-! ### The gap at a leaf -/

/-- `log(1+x) ≥ x/(1+B)` for `0 ≤ x ≤ B`. -/
lemma log_one_add_ge {x B : ℝ} (h0 : 0 ≤ x) (hB : x ≤ B) : x / (1 + B) ≤ log (1 + x) := by
  have h1 : 1 - (1 + x)⁻¹ ≤ log (1 + x) := Real.one_sub_inv_le_log_of_pos (by linarith)
  refine le_trans ?_ h1
  have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_left h0 (by linarith) (by linarith)

/-- `e^u ≥ 1 + u + κu²` for `|u| ≤ B`, `κ = 1/(4+2B)`. -/
lemma exp_ge_quad {u B : ℝ} (hu : |u| ≤ B) : 1 + u + (4 + 2 * B)⁻¹ * u ^ 2 ≤ exp u := by
  have hB : 0 ≤ B := (abs_nonneg u).trans hu
  have hκ : (4 + 2 * B)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith)
  have hκ0 : 0 < (4 + 2 * B)⁻¹ := by positivity
  by_cases h : -2 ≤ u
  · have h1 := Real.add_one_le_exp (u / 2)
    have h2 : exp u = exp (u / 2) ^ 2 := by rw [pow_two, ← exp_add]; ring_nf
    have h3 : (u / 2 + 1) ^ 2 ≤ exp (u / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [h2]
    nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_right hκ (sq_nonneg u)]
  · push Not at h
    have hu' : -u ≤ B := (neg_le_abs u).trans hu
    have h1 : (4 + 2 * B)⁻¹ * u ^ 2 ≤ -u / 2 := by
      rw [inv_mul_le_iff₀ (by linarith)]; nlinarith
    linarith [exp_pos u]

lemma leaf_gap {m : ℕ} {p h : Fin m → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) {b : ℝ} (hb : ∀ x, |h x| ≤ b)
    {x₁ x₂ : Fin m} (hx : x₁ ≠ x₂) :
    ∑ x, p x * h x + (4 + 4 * b)⁻¹ * (h x₁ - h x₂) ^ 2 / (1 + (4 + 4 * b)⁻¹ * (2 * b) ^ 2) * (p x₁ * p x₂) ≤
      log (∑ x, p x * exp (h x)) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb x₁)
  set c := ∑ x, p x * h x with hc
  set κ := (4 + 4 * b)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hcb : |c| ≤ b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |p x * h x| ≤ ∑ x, p x * b := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hp x)]; exact mul_le_mul_of_nonneg_left (hb x) (hp x)
      _ = b := by rw [← Finset.sum_mul, hs, one_mul]
  have hu : ∀ x, |h x - c| ≤ 2 * b := fun x => (abs_sub _ _).trans (by linarith [hb x])
  have h1 : 1 + κ * ∑ x, p x * (h x - c) ^ 2 ≤ ∑ x, p x * exp (h x - c) := by
    have e : 1 + κ * ∑ x, p x * (h x - c) ^ 2 = ∑ x, p x * (1 + (h x - c) + κ * (h x - c) ^ 2) := by
      simp only [mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, ← Finset.sum_mul, ← hc,
        Finset.mul_sum]
      rw [one_mul, sub_self, add_zero]
      congr 1; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
    have := exp_ge_quad (hu x)
    rwa [show 4 + 2 * (2 * b) = 4 + 4 * b by ring] at this
  have h12 : p x₁ + p x₂ ≤ 1 := by
    rw [← hs, ← Finset.sum_pair hx]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hp x
  have h2 : p x₁ * p x₂ * (h x₁ - h x₂) ^ 2 ≤ ∑ x, p x * (h x - c) ^ 2 := by
    have h3 : p x₁ * (h x₁ - c) ^ 2 + p x₂ * (h x₂ - c) ^ 2 ≤ ∑ x, p x * (h x - c) ^ 2 := by
      rw [← Finset.sum_pair (f := fun x => p x * (h x - c) ^ 2) hx]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => mul_nonneg (hp x) (sq_nonneg _)
    refine le_trans ?_ h3
    set A := h x₁ - c
    set B := h x₂ - c
    rw [show h x₁ - h x₂ = A - B by simp only [A, B]; ring]
    have a1 := hp x₁; have a2 := hp x₂
    have e : p x₁ * A ^ 2 + p x₂ * B ^ 2 - p x₁ * p x₂ * (A - B) ^ 2 =
        (p x₁ * A + p x₂ * B) ^ 2 + (1 - p x₁ - p x₂) * (p x₁ * A ^ 2 + p x₂ * B ^ 2) := by ring
    have : 0 ≤ (1 - p x₁ - p x₂) * (p x₁ * A ^ 2 + p x₂ * B ^ 2) := by
      apply mul_nonneg <;> [linarith; positivity]
    nlinarith [sq_nonneg (p x₁ * A + p x₂ * B)]
  set y := κ * (p x₁ * p x₂ * (h x₁ - h x₂) ^ 2) with hy
  have hy0 : 0 ≤ y := mul_nonneg hκ0.le (mul_nonneg (mul_nonneg (hp _) (hp _)) (sq_nonneg _))
  have hyB : y ≤ κ * (2 * b) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hκ0.le
    have h4 : (h x₁ - h x₂) ^ 2 ≤ (2 * b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hb x₁, hb x₂])) 2
    have h5 : p x₁ * p x₂ ≤ 1 := mul_le_one₀ (by linarith [hp x₂]) (hp _) (by linarith [hp x₁])
    calc _ ≤ 1 * (h x₁ - h x₂) ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h4
  have h6 := log_one_add_ge hy0 hyB
  have h7 : log (1 + y) ≤ log (∑ x, p x * exp (h x - c)) :=
    Real.log_le_log (by linarith) ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hκ0.le)).trans h1)
  have h8 : ∑ x, p x * exp (h x) = exp c * ∑ x, p x * exp (h x - c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : exp (h x) = exp c * exp (h x - c) := by rw [← exp_add]; ring_nf
    rw [this]; ring
  have h9 : 0 < ∑ x, p x * exp (h x - c) := lt_of_lt_of_le (by
    have := mul_le_mul_of_nonneg_left h2 hκ0.le
    linarith) h1
  rw [h8, Real.log_mul (exp_pos _).ne' h9.ne', Real.log_exp]
  have e : κ * (h x₁ - h x₂) ^ 2 / (1 + κ * (2 * b) ^ 2) * (p x₁ * p x₂) = y / (1 + κ * (2 * b) ^ 2) := by rw [hy]; ring
  rw [e]; linarith

/-! ### The tilted average of `p(x₁)p(x₂)` -/

section Lower

variable {k m r : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)
include hV hU

/-- `Ẽ[L − H(·,x)]` is bounded above uniformly in the depth. -/
lemma tlt_L_sub_H (f : Fin m → ℝ) {q : ℕ → KM k} (hq : MonoT r q) (x : Fin m) :
    tlt (gK k) (lfE (muM μ) (Hq (r := r) V f q)) (fun ω => lfE (muM μ) (Hq V f q) ω - Hq V f q ω x) ≤
      log (∑ y, μ y * exp (2 * f y - f x + 8 * nF (q r))) - phR V μ r q f := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  have hOK := Hq_OK (r := r) hU f q
  have hK := hOK.hK
  set K := (Fintype.card (E2 k) : ℝ) * Bc r q q
  set L := lfE (muM μ) (Hq (r := r) V f q) with hLdef
  have hL : LipB K L := hOK.lfE_lip hπ
  have hL' : LipB (3 * K) fun ω => 2 * L ω - Hq V f q ω x := by
    have := (hL.const_mul zero_le_two).sub (hOK.lip x)
    convert this using 1; ring
  have h1 := tlt_sub_le (r := r) (P := gK k) (by positivity : 0 ≤ 3 * K) expMom_gauss (hL.mono (by linarith)) hL'
  have h2 := casc_le_log (r := r) (P := gK k) expMom_gauss (by positivity : 0 ≤ 3 * K) hL'
  have e1 : (fun ω => 2 * L ω - Hq V f q ω x - L ω) = fun ω => L ω - Hq V f q ω x := funext fun ω => by ring
  rw [e1] at h1
  refine h1.trans (sub_le_sub_right (h2.trans ?_) _)
  have hexp : ∀ c : ℝ, ∀ v : Fin k → ℝ, Integrable (fun ω => c * exp (√2 * (wq (r := r) q ω ⬝ᵥ v))) (brLaw (gK k) r) := fun c v => by
    refine Integrable.const_mul ?_ c
    by_contra h
    have := integral_exp_wq hq v
    rw [integral_undef h] at this
    exact (exp_pos _).ne this
  have hpt : ∀ ω : Branch (Fin k → ℝ) r, exp (2 * L ω - Hq V f q ω x) ≤
      ∑ y, (μ y * exp (2 * f y - f x - 2 * (V y ⬝ᵥ (q r *ᵥ V y)) + V x ⬝ᵥ (q r *ᵥ V x))) *
        exp (√2 * (wq (r := r) q ω ⬝ᵥ ((2 : ℝ) • V y - V x))) := fun ω => by
    have e2 : exp (2 * L ω) = (∑ y, μ y * exp (Hq V f q ω y)) ^ 2 := by
      rw [hLdef, lfE_muM hμ, mul_comm, exp_mul, Real.exp_log (Z_pos hV.ne hV.pos _ ω)]; norm_cast
    have h3 : (∑ y, μ y * exp (Hq V f q ω y)) ^ 2 ≤ ∑ y, μ y * exp (Hq V f q ω y) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun y => √(μ y)) (fun y => √(μ y) * exp (Hq V f q ω y))
      simp only [← mul_assoc, Real.mul_self_sqrt (hμ _), Real.sq_sqrt (hμ _), mul_pow, hV.sum, one_mul] at this
      exact this
    rw [exp_sub, e2]
    refine (div_le_div_of_nonneg_right h3 (exp_pos _).le).trans (le_of_eq ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, mul_div_assoc, ← exp_add, pow_two, ← exp_add, ← exp_sub]
    congr 2
    simp only [Hq, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  have hint : Integrable (fun ω : Branch (Fin k → ℝ) r => ∑ y, (μ y * exp (2 * f y - f x - 2 * (V y ⬝ᵥ (q r *ᵥ V y)) + V x ⬝ᵥ (q r *ᵥ V x))) *
        exp (√2 * (wq (r := r) q ω ⬝ᵥ ((2 : ℝ) • V y - V x)))) (brLaw (gK k) r) := integrable_finsetSum _ fun y _ => hexp _ _
  have hi' : Integrable (fun ω : Branch (Fin k → ℝ) r => exp (2 * L ω - Hq V f q ω x)) (brLaw (gK k) r) :=
    hint.mono' hL'.continuous.rexp.measurable.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact hpt ω)
  have : IsProbabilityMeasure (brLaw (gK k) r) := brLaw_prob expMom_gauss
  refine Real.log_le_log (integral_exp_pos hi') ((integral_mono hi' hint hpt).trans ?_)
  rw [integral_finsetSum _ fun y _ => hexp _ _]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_const_mul, integral_exp_wq hq, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hμ y)
  have b1 := abs_le.1 (abs_quad_le_nF hU (q r) y y)
  have b2 := abs_le.1 (abs_quad_le_nF hU (q r) x x)
  have b3 := abs_le.1 (abs_quad_le_nF hU (q r) x y)
  have b4 := abs_le.1 (abs_quad_le_nF hU (q r) y x)
  have e3 : ((2 : ℝ) • V y - V x) ⬝ᵥ (q r *ᵥ ((2 : ℝ) • V y - V x)) = 4 * (V y ⬝ᵥ (q r *ᵥ V y)) - 2 * (V y ⬝ᵥ (q r *ᵥ V x)) -
      2 * (V x ⬝ᵥ (q r *ᵥ V y)) + V x ⬝ᵥ (q r *ᵥ V x) := by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [e3]
  linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The Gibbs weight of the point `x` at a leaf. -/
def pL (V : Fin m → Fin k → ℝ) (μ f : Fin m → ℝ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (x : Fin m) : ℝ :=
  μ x * exp (Hq V f q ω x) / ∑ y, μ y * exp (Hq V f q ω y)

omit hU in
lemma pL_pos (f : Fin m → ℝ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (x : Fin m) : 0 < pL V μ f q ω x :=
  div_pos (mul_pos (hV.pos x) (exp_pos _)) (Z_pos hV.ne hV.pos _ ω)

omit hU in
lemma pL_sum (f : Fin m → ℝ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) : ∑ x, pL V μ f q ω x = 1 := by
  unfold pL; rw [← Finset.sum_div]; exact div_self (Z_pos hV.ne hV.pos _ ω).ne'

omit hU in
lemma log_pL (f : Fin m → ℝ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (x : Fin m) :
    log (pL V μ f q ω x) = log (μ x) + Hq V f q ω x - lfE (muM μ) (Hq V f q) ω := by
  rw [pL, Real.log_div (mul_pos (hV.pos x) (exp_pos _)).ne' (Z_pos hV.ne hV.pos _ ω).ne', Real.log_mul (hV.pos x).ne'
    (exp_pos _).ne', Real.log_exp, lfE_muM fun x => (hV.pos x).le]

/-- **`Ẽ[p(x₁)p(x₂)]` is bounded below uniformly in the depth.** -/
lemma tlt_pp_ge (f : Fin m → ℝ) {q : ℕ → KM k} (hq : MonoT r q) (x₁ x₂ : Fin m) :
    exp (log (μ x₁) + log (μ x₂) - (log (∑ y, μ y * exp (2 * f y - f x₁ + 8 * nF (q r))) +
      log (∑ y, μ y * exp (2 * f y - f x₂ + 8 * nF (q r))) - 2 * phR V μ r q f)) ≤
      tlt (gK k) (lfE (muM μ) (Hq (r := r) V f q)) fun ω => pL V μ f q ω x₁ * pL V μ f q ω x₂ := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hOK := Hq_OK (r := r) hU f q
  have hK := hOK.hK
  set K := (Fintype.card (E2 k) : ℝ) * Bc r q q
  set L := lfE (muM μ) (Hq (r := r) V f q) with hLdef
  have hL : LipB K L := hOK.lfE_lip hπ
  set A : ℝ := log (μ x₁) + log (μ x₂) - (log (∑ y, μ y * exp (2 * f y - f x₁ + 8 * nF (q r))) +
      log (∑ y, μ y * exp (2 * f y - f x₂ + 8 * nF (q r))) - 2 * phR V μ r q f) with hA
  have b1 := tlt_L_sub_H hV hU f hq x₁
  have b2 := tlt_L_sub_H hV hU f hq x₂
  have hD : ∀ x, LipB (2 * K) fun ω => L ω - Hq V f q ω x := fun x => by
    have := hL.sub (hOK.lip x); convert this using 1; ring
  have hG := lgW_lip hK (expMom_gauss (E := Fin k)) hL (I := Icc 1 r) subset_rfl
  have hiD : ∀ x, Integrable (fun ω => exp (lgW (gK k) L (Icc 1 r) ω) * (L ω - Hq V f q ω x)) (brLaw (gK k) r) := fun x =>
    integrable_exp_mul_lip expMom_gauss hG (hD x)
  have hi1 : Integrable (fun ω => exp (lgW (gK k) L (Icc 1 r) ω) * 1) (brLaw (gK k) r) :=
    integrable_exp_mul expMom_gauss hG measurable_const (C := 1) fun _ => by simp
  have hone : ∫ ω, exp (lgW (gK k) L (Icc 1 r) ω) * 1 ∂brLaw (gK k) r = 1 := by
    have := tlt_const hK (expMom_gauss (E := Fin k)) hL 1
    rwa [tlt_exp] at this
  have hp1 : ∀ (ω : Branch (Fin k → ℝ) r) x, pL V μ f q ω x ≤ 1 := fun ω x => by
    rw [← pL_sum hV f q ω]
    exact Finset.single_le_sum (f := fun x => pL V μ f q ω x) (fun y _ => (pL_pos hV f q ω y).le) (mem_univ x)
  have hpm : ∀ x, Measurable fun ω : Branch (Fin k → ℝ) r => pL V μ f q ω x := fun x => by
    unfold pL
    have h := fun y => (continuous_Hq (V := V) (r := r) f q y).measurable
    exact ((h x).exp.const_mul _).div (Finset.measurable_sum _ fun y _ => (h y).exp.const_mul _)
  have hpp : Integrable (fun ω => exp (lgW (gK k) L (Icc 1 r) ω) * (pL V μ f q ω x₁ * pL V μ f q ω x₂)) (brLaw (gK k) r) :=
    integrable_exp_mul expMom_gauss hG ((hpm x₁).mul (hpm x₂)) (C := 1) fun ω => by
      rw [abs_of_nonneg (mul_nonneg (pL_pos hV f q ω _).le (pL_pos hV f q ω _).le)]
      exact mul_le_one₀ (hp1 _ _) (pL_pos hV f q ω _).le (hp1 _ _)
  rw [tlt_exp] at b1 b2 ⊢
  -- the tangent line of `exp` at `A`
  have hpt : ∀ ω, exp A * ((1 + log (μ x₁) + log (μ x₂) - A) * (exp (lgW (gK k) L (Icc 1 r) ω) * 1) -
      exp (lgW (gK k) L (Icc 1 r) ω) * (L ω - Hq V f q ω x₁) - exp (lgW (gK k) L (Icc 1 r) ω) * (L ω - Hq V f q ω x₂)) ≤
      exp (lgW (gK k) L (Icc 1 r) ω) * (pL V μ f q ω x₁ * pL V μ f q ω x₂) := fun ω => by
    have h1 := pL_pos hV f q ω x₁
    have h2 := pL_pos hV f q ω x₂
    have h3 : pL V μ f q ω x₁ * pL V μ f q ω x₂ = exp A * exp (log (pL V μ f q ω x₁) + log (pL V μ f q ω x₂) - A) := by
      rw [← exp_add, show A + (log (pL V μ f q ω x₁) + log (pL V μ f q ω x₂) - A) =
        log (pL V μ f q ω x₁) + log (pL V μ f q ω x₂) by ring, exp_add, Real.exp_log h1, Real.exp_log h2]
    have h4 := Real.add_one_le_exp (log (pL V μ f q ω x₁) + log (pL V μ f q ω x₂) - A)
    rw [log_pL hV, log_pL hV, ← hLdef] at h4
    rw [h3, log_pL hV, log_pL hV, ← hLdef]
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos (exp_pos (lgW (gK k) L (Icc 1 r) ω)) (exp_pos A)).le
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_)) <;> ring
  have hiL := ((hi1.const_mul (1 + log (μ x₁) + log (μ x₂) - A)).sub (hiD x₁)).sub (hiD x₂)
  have h := integral_mono (hiL.const_mul (exp A)) hpp hpt
  refine le_trans ?_ h
  rw [integral_const_mul]
  have e : ∫ ω, ((1 + log (μ x₁) + log (μ x₂) - A) * (exp (lgW (gK k) L (Icc 1 r) ω) * 1) -
      exp (lgW (gK k) L (Icc 1 r) ω) * (L ω - Hq V f q ω x₁) - exp (lgW (gK k) L (Icc 1 r) ω) * (L ω - Hq V f q ω x₂)) ∂brLaw (gK k) r =
      (1 + log (μ x₁) + log (μ x₂) - A) - (∫ ω, exp (lgW (gK k) L (Icc 1 r) ω) * (L ω - Hq V f q ω x₁) ∂brLaw (gK k) r) -
        ∫ ω, exp (lgW (gK k) L (Icc 1 r) ω) * (L ω - Hq V f q ω x₂) ∂brLaw (gK k) r := by
    rw [integral_lin3 _ hi1 (hiD x₁) (hiD x₂), hone, mul_one]
  refine le_mul_of_one_le_right (exp_pos _).le ?_
  refine le_trans ?_ (le_of_eq e.symm)
  linarith

/-- **Strict concavity, at every depth**: the gap in the tangent inequality is at least `c·Ẽ[p(x₁)p(x₂)]`. -/
lemma phR_gap (f h : Fin m → ℝ) (q : ℕ → KM k) {b : ℝ} (hb : ∀ x, |h x| ≤ b) {x₁ x₂ : Fin m} (hx : x₁ ≠ x₂) :
    nuR V μ r q f h + (4 + 4 * b)⁻¹ * (h x₁ - h x₂) ^ 2 / (1 + (4 + 4 * b)⁻¹ * (2 * b) ^ 2) *
        tlt (gK k) (lfE (muM μ) (Hq (r := r) V f q)) (fun ω => pL V μ f q ω x₁ * pL V μ f q ω x₂) ≤
      phR V μ r q (f + h) - phR V μ r q f := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hK := K_nonneg hV hU q (r := r)
  have hL := lip_Hq hV hU q f (r := r)
  have hL' := lip_Hq hV hU q (f + h) (r := r)
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  refine le_trans ?_ (tlt_sub_le hK expMom_gauss hL hL')
  set c := (4 + 4 * b)⁻¹ * (h x₁ - h x₂) ^ 2 / (1 + (4 + 4 * b)⁻¹ * (2 * b) ^ 2)
  have hG := lgW_lip hK (expMom_gauss (E := Fin k)) hL (I := Icc 1 r) subset_rfl
  have hp1 : ∀ (ω : Branch (Fin k → ℝ) r) x, pL V μ f q ω x ≤ 1 := fun ω x => by
    rw [← pL_sum hV f q ω]
    exact Finset.single_le_sum (f := fun x => pL V μ f q ω x) (fun y _ => (pL_pos hV f q ω y).le) (mem_univ x)
  have hpm : ∀ x, Measurable fun ω : Branch (Fin k → ℝ) r => pL V μ f q ω x := fun x => by
    unfold pL
    have h := fun y => (continuous_Hq (V := V) (r := r) f q y).measurable
    exact ((h x).exp.const_mul _).div (Finset.measurable_sum _ fun y _ => (h y).exp.const_mul _)
  have hpp : Integrable (fun ω => exp (lgW (gK k) (lfE (muM μ) (Hq (r := r) V f q)) (Icc 1 r) ω) * (pL V μ f q ω x₁ * pL V μ f q ω x₂))
      (brLaw (gK k) r) :=
    integrable_exp_mul expMom_gauss hG ((hpm x₁).mul (hpm x₂)) (C := 1) fun ω => by
      rw [abs_of_nonneg (mul_nonneg (pL_pos hV f q ω _).le (pL_pos hV f q ω _).le)]
      exact mul_le_one₀ (hp1 _ _) (pL_pos hV f q ω _).le (hp1 _ _)
  have hi1 := tlt_int hV hU q f h (r := r)
  have hi3 := integrable_exp_mul_lip expMom_gauss hG (hL'.sub hL)
  unfold nuR
  rw [tlt_exp, tlt_exp, tlt_exp]
  simp only [prod_Wt] at hi1
  rw [← integral_const_mul, ← integral_add hi1 (hpp.const_mul c)]
  refine integral_mono (hi1.add (hpp.const_mul c)) hi3 fun ω => ?_
  have hZ := Z_pos hV.ne hV.pos (Hq V f q) ω
  have e1 : av (muM μ) (Hq V f q) (fun x => h x.2) ω = ∑ x, pL V μ f q ω x * h x := by
    rw [av_muM hμ, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by unfold pL; ring
  have e2 : lfE (muM μ) (Hq V (f + h) q) ω - lfE (muM μ) (Hq V f q) ω = log (∑ x, pL V μ f q ω x * exp (h x)) := by
    rw [lfE_muM hμ, lfE_muM hμ, ← Real.log_div (Z_pos hV.ne hV.pos _ ω).ne' hZ.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have : Hq V (f + h) q ω x = Hq V f q ω x + h x := by simp only [Hq, Pi.add_apply]; ring
    rw [this, exp_add]; unfold pL; ring
  have hg := leaf_gap (fun x => (pL_pos hV f q ω x).le) (pL_sum hV f q ω) hb hx
  dsimp only
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hg (exp_pos (lgW (gK k) (lfE (muM μ) (Hq (r := r) V f q)) (Icc 1 r) ω)).le
  refine le_trans (le_of_eq ?_) this
  ring

end Lower

/-! ### Strict concavity on `𝒬` -/

/-- `ψ_f(q) − ψ_{f+h}(q) > ν*(q,f)·h` unless `h` is constant. -/
theorem psiF_strict {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {q : ℝ → KM k}
    (hq : q ∈ QP k) (f h : Fin m → ℝ) {x₁ x₂ : Fin m} (hx : h x₁ ≠ h x₂) :
    ∑ x, h x * nuStar V μ f q x < psiF V μ f q - psiF V μ (f + h) q := by
  have hne : x₁ ≠ x₂ := fun e => hx (by rw [e])
  obtain ⟨T, hT⟩ := QP.wpath hq
  set b := ∑ x, |h x|
  have hb : ∀ x, |h x| ≤ b := fun x => Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _) (mem_univ x)
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set c := (4 + 4 * b)⁻¹ * (h x₁ - h x₂) ^ 2 / (1 + (4 + 4 * b)⁻¹ * (2 * b) ^ 2)
  have hc : 0 < c := by
    have : 0 < (h x₁ - h x₂) ^ 2 := by have := sub_ne_zero.2 hx; positivity
    positivity
  have hφ := phR_tendsto hV hU hq f
  -- a lower bound for the variance, uniform in the depth
  set N : ℝ := k * T
  have hN : ∀ R, nF (smp R q R) ≤ N := fun R => (nF_le_tr (hT.psd _ (zt_mem le_rfl))).trans
    (mul_le_mul_of_nonneg_left (hT.tr _ (zt_mem le_rfl)) (Nat.cast_nonneg _))
  set S : Fin m → ℝ := fun x => log (∑ y, μ y * exp (2 * f y - f x + 8 * N))
  set a := exp (log (μ x₁) + log (μ x₂) - (S x₁ + S x₂ - 2 * (-psiF V μ f q - 1)))
  have ha : ∀ᶠ R in atTop, c * a ≤ phR V μ R (smp R q) (f + h) - phR V μ R (smp R q) f - nuR V μ R (smp R q) f h := by
    filter_upwards [hφ.eventually (lt_mem_nhds (show -psiF V μ f q - 1 < -psiF V μ f q by linarith))] with R hR
    have h1 := tlt_pp_ge hV hU f (hT.monoT R) x₁ x₂
    have h2 := phR_gap (r := R) hV hU f h (smp R q) hb hne
    have hS : ∀ x, log (∑ y, μ y * exp (2 * f y - f x + 8 * nF (smp R q R))) ≤ S x := fun x => by
      refine Real.log_le_log (Finset.sum_pos (fun y _ => mul_pos (hV.pos y) (exp_pos _)) ⟨x₁, mem_univ _⟩) ?_
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [hN R])) (hV.pos y).le
    have h3 : a ≤ _ := le_trans (exp_le_exp.2 (by linarith [hS x₁, hS x₂])) h1
    have := mul_le_mul_of_nonneg_left h3 hc.le
    linarith
  have hν : Tendsto (fun R => nuR V μ R (smp R q) f h) atTop (𝓝 (∑ x, h x * nuStar V μ f q x)) := by
    simp_rw [nuR_eq_sum hV hU _ f h]
    exact tendsto_finsetSum _ fun x _ => (nuR_tendsto hV hU hq f x).const_mul (h x)
  have hlim := ((phR_tendsto hV hU hq (f + h)).sub hφ).sub hν
  have h4 := ge_of_tendsto hlim ha
  have : 0 < c * a := mul_pos hc (exp_pos _)
  linarith

end GaussianComparison.Cascade
