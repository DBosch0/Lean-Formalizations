/-
`prop:remclass` (first-moment limit for random codes with rotation-invariant landscapes).

**Status: complete.** `prop_remclass` is proved (no `sorry`).

Route (as in the paper, with three departures noted in `docs/paper3.md`):
* `ψ_n(x, |y|²/n) = P(Φ(y) ≤ xn)` by invariance (`rotPsi_eq_psiN`) and the Lipschitz shift `eq:psilip` (`psiN_lip`).
* Finite-`n` tails (`v1_le_bound`, `v1_gt_bound`, `v0_le_bound`, `v0_gt_bound`) from `rotinv_tail_v1/v0`.
* (i) lower: union bound, a grid of `[r_min, r_max]`, Chernoff bounds (`chi2_interval_ub`), comparison at the
  minimiser of `I` on each cell (`remclass_lower_v1`). (i) upper: `lem_radial` (`remclass_upper_v1`).
  (ii): Chebyshev for `|h|²/n` (`remclass_lower_v0`, `remclass_upper_v0`).
* The threshold sets are non-empty (`SFM_nonempty`, …), so `sSup`/`sInf` are attained from the right side.
* `L¹`: a dominating function with bounded second moment (`convL1_of_dom`); for `V₁` via log-sum-exp
  (`integral_Smax_le`, `v1_dom`) instead of the operator norm.
-/
import GaussianComparison.Limit.Radial

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### The function `ψ_n` -/

section Psi

variable {n : ℕ} {Cf : ℝ} {ν : Measure (Mat n 1 → ℝ)}

lemma sqn_theta0 (hn : 0 < n) : sqn (theta0 n) = 1 := by
  simp only [sqn, frob, theta0, Matrix.of_apply, Fin.sum_univ_one]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma theta0_orth (hn : 0 < n) : (theta0 n)ᵀ * theta0 n = 1 := by
  ext a b; fin_cases a; fin_cases b
  have h := sqn_theta0 hn
  simp only [sqn, frob, Fin.sum_univ_one] at h
  simpa [Matrix.mul_apply] using h

/-- `ψ` at a field `y` depends only on `|y|`: `P(Φ(y) ≤ xn) = ψ_n(x, |y|²/n)`. -/
lemma rotPsi_eq_psiN (hn : 0 < n) (hν : InvLaw n 1 one1 Cf ν) (x : ℝ) (y : Mat n 1) :
    rotPsi ν (x * n) y = psiN ν x (sqn y / n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hr : √(sqn y / n * n) = √(sqn y) := by rw [div_mul_cancel₀ _ hn0.ne']
  simp only [psiN, rotPsi]
  rw [hr]
  by_cases hy : sqn y = 0
  · have hy0 : y = 0 := by
      ext r a
      simp only [sqn, frob] at hy
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun a _ =>
        mul_self_nonneg (y r a))).1 hy r (Finset.mem_univ r)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (y r a))).1 h a (Finset.mem_univ a)
      simpa using mul_self_eq_zero.1 this
    rw [hy, Real.sqrt_zero, zero_smul, hy0]
  have hpos : 0 < sqn y := lt_of_le_of_ne (frob_self_nonneg y) (Ne.symm hy)
  have hs := Real.sqrt_pos.2 hpos
  set u : Mat n 1 := (√(sqn y))⁻¹ • y
  have hu : uᵀ * u = 1 := by
    ext a b; fin_cases a; fin_cases b
    have h1 : (yᵀ * y) 0 0 = sqn y := by simp [sqn, frob, Matrix.mul_apply]
    simp only [u, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq]
    rw [h1, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨O, hO, hOe⟩ := exists_orth_map_orthonormal_cols hn (theta0 n) u (theta0_orth hn) hu
  have hOy : O * (√(sqn y) • theta0 n) = y := by
    rw [Matrix.mul_smul, hOe]
    simp only [u, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hmap := hν.inv (√(sqn y) • theta0 n) O hO
  have hm1 : Measurable (fun Φ : Mat n 1 → ℝ => Φ (O * (√(sqn y) • theta0 n))) := measurable_pi_apply _
  have hm2 : Measurable (fun Φ : Mat n 1 → ℝ => Φ (√(sqn y) • theta0 n)) := measurable_pi_apply _
  have e1 : ν.real {Φ | Φ y ≤ x * n} =
      (ν.map (fun Φ : Mat n 1 → ℝ => Φ (O * (√(sqn y) • theta0 n)))).real (Iic (x * n)) := by
    rw [Measure.real, Measure.real, Measure.map_apply hm1 measurableSet_Iic, hOy]; rfl
  have e2 : (ν.map (fun Φ : Mat n 1 → ℝ => Φ (√(sqn y) • theta0 n))).real (Iic (x * n)) =
      ν.real {Φ | Φ (√(sqn y) • theta0 n) ≤ x * n} := by
    rw [Measure.real, Measure.real, Measure.map_apply hm2 measurableSet_Iic]; rfl
  rw [e1, hmap, e2]

/-- Lipschitz shift (`eq:psilip`): `ψ_n(x, r') ≥ ψ_n(x − |√r − √r'|, r)`. -/
lemma psiN_lip (hn : 0 < n) (hν : InvLaw n 1 one1 Cf ν) (x : ℝ) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    psiN ν (x - |√r - √r'|) r ≤ psiN ν x r' := by
  have := hν.prob
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlip : ∀ᵐ Φ ∂ν, |Φ (√(r * n) • theta0 n) - Φ (√(r' * n) • theta0 n)| ≤ |√r - √r'| * n := by
    filter_upwards [hν.form] with Φ hΦ
    have h := (rotinv_lip_of_form hn hΦ).2.1 (√(r * n) • theta0 n) (√(r' * n) • theta0 n)
    have htr : trace (one1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [one1]
    rw [htr, mul_one] at h
    have hd : sqn (√(r * n) • theta0 n - √(r' * n) • theta0 n) = (√(r * n) - √(r' * n)) ^ 2 := by
      rw [← sub_smul]
      simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul] at *
      have h1 := sqn_theta0 hn
      simp only [sqn, frob] at h1
      calc ∑ i, ∑ j, (√(r * n) - √(r' * n)) * theta0 n i j * ((√(r * n) - √(r' * n)) * theta0 n i j)
          = (√(r * n) - √(r' * n)) ^ 2 * ∑ i, ∑ j, theta0 n i j * theta0 n i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [h1, mul_one]
    have hd' : √(sqn (√(r * n) • theta0 n - √(r' * n) • theta0 n)) = |√r - √r'| * √(n : ℝ) := by
      rw [hd, Real.sqrt_sq_eq_abs, Real.sqrt_mul hr, Real.sqrt_mul hr', ← sub_mul, abs_mul,
        abs_of_pos (Real.sqrt_pos.2 hn0)]
    rw [hd'] at h
    calc _ ≤ √(n : ℝ) * (|√r - √r'| * √(n : ℝ)) := h
      _ = |√r - √r'| * n := by rw [mul_comm, mul_assoc, Real.mul_self_sqrt hn0.le]
  simp only [psiN, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hlip] with Φ hΦ hmem
  change Φ (√(r * n) • theta0 n) ≤ (x - |√r - √r'|) * n at hmem
  change Φ (√(r' * n) • theta0 n) ≤ x * n
  have := (abs_le.1 hΦ).1
  have h2 : (x - |√r - √r'|) * n = x * n - |√r - √r'| * n := by ring
  linarith

lemma psiN_mono (x x' r : ℝ) (h : x ≤ x') [IsProbabilityMeasure ν] (hn : 0 ≤ (n : ℝ)) :
    psiN ν x r ≤ psiN ν x' r := by
  simp only [psiN]
  refine measureReal_mono (fun Φ hΦ => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hΦ ⊢
  nlinarith

end Psi

/-! ### Rates from `J⁻` and `J⁺` -/

section Rates

lemma negLogRate_nonneg {q : ℝ} {p : ℕ} (hq : q ≤ 1) : 0 ≤ negLogRate q p := by
  unfold negLogRate
  split_ifs with h
  · exact le_top
  · push_neg at h
    exact EReal.coe_nonneg.2 (div_nonneg (neg_nonneg.2 (Real.log_nonpos h.le hq)) (Nat.cast_nonneg _))

/-- `c < negLogRate q p` with `p > 0` gives `q ≤ e^{−pc}` (for `0 ≤ q`). -/
lemma le_exp_of_lt_negLogRate {q c : ℝ} {p : ℕ} (hp : 0 < p) (hq : 0 ≤ q) (h : (c : EReal) < negLogRate q p) :
    q ≤ exp (-(p : ℝ) * c) := by
  unfold negLogRate at h
  split_ifs at h with hq0
  · exact (le_antisymm hq0 hq).symm ▸ (exp_pos _).le
  · push_neg at hq0
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
    have h1 : c < -(log q) / p := EReal.coe_lt_coe_iff.1 h
    rw [lt_div_iff₀ hp0] at h1
    calc q = exp (log q) := (exp_log hq0).symm
      _ ≤ exp (-(p : ℝ) * c) := exp_le_exp.2 (by linarith)

/-- `negLogRate q p < c` with `p > 0` gives `e^{−pc} ≤ q`. -/
lemma exp_le_of_negLogRate_lt {q c : ℝ} {p : ℕ} (hp : 0 < p) (h : negLogRate q p < (c : EReal)) :
    exp (-(p : ℝ) * c) ≤ q := by
  unfold negLogRate at h
  split_ifs at h with hq0
  · exact absurd h (not_lt.2 le_top)
  · push_neg at hq0
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
    have h1 : -(log q) / p < c := EReal.coe_lt_coe_iff.1 h
    rw [div_lt_iff₀ hp0] at h1
    calc exp (-(p : ℝ) * c) ≤ exp (log q) := exp_le_exp.2 (by linarith)
      _ = q := exp_log hq0

variable {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma psi_le_of_lt_Jm (hp : Tendsto p atTop atTop) {x r c : ℝ} (h : (c : EReal) < Jm p ν x r) :
    ∀ᶠ j in atTop, psiN (ν j) x r ≤ exp (-(p j : ℝ) * c) := by
  filter_upwards [eventually_lt_of_lt_liminf h, hp.eventually_gt_atTop 0] with j hj hpj
  exact le_exp_of_lt_negLogRate hpj measureReal_nonneg hj

lemma psi_ge_of_Jp_lt (hp : Tendsto p atTop atTop) {x r c : ℝ} (h : Jp p ν x r < (c : EReal)) :
    ∀ᶠ j in atTop, exp (-(p j : ℝ) * c) ≤ psiN (ν j) x r := by
  filter_upwards [eventually_lt_of_limsup_lt h, hp.eventually_gt_atTop 0] with j hj hpj
  exact exp_le_of_negLogRate_lt hpj hj

/-- `L < a + b` in `EReal` with `a` real gives `L − a < b`. -/
lemma ereal_sub_lt_of_coe_add {L a : ℝ} {b : EReal} (h : (L : EReal) < (a : EReal) + b) :
    ((L - a : ℝ) : EReal) < b := by
  induction b using EReal.rec with
  | bot => simp at h
  | top => exact EReal.coe_lt_top _
  | coe b =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
    exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- `a + b < L` in `EReal` with `a` real gives `b < L − a`. -/
lemma ereal_lt_sub_of_coe_add_lt {L a : ℝ} {b : EReal} (h : (a : EReal) + b < (L : EReal)) :
    b < ((L - a : ℝ) : EReal) := by
  induction b using EReal.rec with
  | bot => exact EReal.bot_lt_coe _
  | top => simp at h
  | coe b =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
    exact EReal.coe_lt_coe_iff.2 (by linarith)

end Rates

/-! ### Chi-square tails -/

section Chi

variable {n p : ℕ}

lemma integrable_of_integral_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : ∫ x, f x ∂μ ≠ 0) : Integrable f μ := by
  by_contra hf; exact h (integral_undef hf)

/-- `E e^{−u|h|²} = (1+2u)^{−n/2}` for `u > −1/2`. -/
lemma mgf_hc (hu : -(1 / 2 : ℝ) < u) :
    ∫ ω, exp (-u * sqn (hc ω)) ∂(gam n p 1) = (1 + 2 * u) ^ (-(n : ℝ) / 2) := by
  let f : Noise n p 1 → ℝ → ℝ := fun e x =>
    match e with
    | Sum.inr (Sum.inr _) => exp (-u * x ^ 2)
    | _ => 1
  have hprod : ∀ ω : Noise n p 1 → ℝ, exp (-u * sqn (hc ω)) = ∏ e : Noise n p 1, f e (ω e) := fun ω => by
    have hsq : sqn (hc ω) = ∑ r : Fin n, ω (Sum.inr (Sum.inr (r, 0))) ^ 2 := by
      simp [sqn, frob, hc, Xof, Matrix.of_apply, pow_two]
    rw [hsq, Finset.mul_sum, Real.exp_sum]
    have hsplit : ∏ e : Noise n p 1, f e (ω e) =
        (∏ _e : Fin n × Fin p, (1 : ℝ)) * ((∏ _e : Fin p × Fin 1, (1 : ℝ)) *
          ∏ e : Fin n × Fin 1, exp (-u * ω (Sum.inr (Sum.inr e)) ^ 2)) := by
      simp [Fintype.prod_sum_type, f]
    rw [hsplit]
    simp [Fintype.prod_prod_type]
  simp_rw [hprod]
  have hpi := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
  change ∫ ω, (∏ e : Noise n p 1, f e (ω e)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = _
  rw [hpi]
  have hsplit : ∏ e : Noise n p 1, ∫ x, f e x ∂(ProbabilityTheory.gaussianReal 0 1) =
      ∏ _e : Fin n × Fin 1, (1 + 2 * u) ^ (-(1 / 2 : ℝ)) := by
    simp only [Fintype.prod_sum_type, f, integral_const, probReal_univ, one_smul, Finset.prod_const_one, one_mul]
    exact Finset.prod_congr rfl fun _ _ => integral_exp_neg_mul_sq_N01' hu
  rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1; ring

/-- Upper chi-square tail: `P(|h|² ≥ sn) ≤ e^{−(n/2)(s−1−log s)}` for `s > 1`. -/
lemma chi2_upper_tail_ub (hs : 1 < s) :
    (gam n p 1).real {ω | s * n ≤ sqn (hc ω)} ≤ exp (-((n : ℝ) / 2) * (s - 1 - log s)) := by
  have hs0 : 0 < s := by linarith
  set u : ℝ := (1 - s) / (2 * s)
  have hu : -(1 / 2 : ℝ) < u := by
    simp only [u]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hu0 : u < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hmgf := mgf_hc (n := n) (p := p) hu
  have h12u : 1 + 2 * u = s⁻¹ := by simp only [u]; field_simp [hs0.ne']; ring
  have hint : Integrable (fun ω : Noise n p 1 → ℝ => exp (-u * sqn (hc ω))) (gam n p 1) := by
    refine integrable_of_integral_ne_zero ?_
    rw [hmgf, h12u]; exact (Real.rpow_pos_of_pos (inv_pos.2 hs0) _).ne'
  have hsub : {ω : Noise n p 1 → ℝ | s * n ≤ sqn (hc ω)} ⊆
      {ω | exp (-u * s * n) ≤ exp (-u * sqn (hc ω))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine Real.exp_le_exp.2 ?_
    have : (-u) * (s * n) ≤ (-u) * sqn (hc ω) := mul_le_mul_of_nonneg_left hω (by linarith)
    linarith
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gam n p 1)
    (f := fun ω => exp (-u * sqn (hc ω))) (ae_of_all _ fun ω => (exp_pos _).le) hint (exp (-u * s * n))
  have h2 : (gam n p 1).real {ω | s * n ≤ sqn (hc ω)} ≤
      (gam n p 1).real {ω | exp (-u * s * n) ≤ exp (-u * sqn (hc ω))} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have h3 : exp (-u * s * n) * (gam n p 1).real {ω | s * n ≤ sqn (hc ω)} ≤
      ∫ ω, exp (-u * sqn (hc ω)) ∂(gam n p 1) :=
    (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans h1
  have h4 : exp (u * s * n) * exp (-u * s * n) = 1 := by rw [← Real.exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (u * s * n)).le
  rw [← mul_assoc, h4, one_mul, hmgf] at h5
  refine h5.trans (le_of_eq ?_)
  rw [h12u, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, Real.rpow_def_of_pos hs0, ← Real.exp_add]
  congr 1
  simp only [u]
  field_simp [hs0.ne']
  ring

/-- `φ(r) = r − 1 − log r`. -/
def phiR (r : ℝ) : ℝ := r - 1 - log r

lemma phiR_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ phiR r := by
  unfold phiR; linarith [Real.log_le_sub_one_of_pos hr]

/-- Chernoff bound on an interval: `P(an ≤ |h|² ≤ bn) ≤ e^{−(n/2)φ(c)}`, `c = max a (min 1 b)`. -/
lemma chi2_interval_ub (hn : 0 < n) {a b : ℝ} (ha : 0 < a) :
    (gam n p 1).real {ω | a * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b * n} ≤
      exp (-((n : ℝ) / 2) * phiR (max a (min 1 b))) := by
  have hprob : (gam n p 1).real {ω | a * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b * n} ≤ 1 := measureReal_le_one
  rcases lt_or_ge b 1 with hb | hb
  · have hab : a ≤ b ∨ b < a := le_or_gt a b
    rcases hab with hab | hab
    · have hcl : max a (min 1 b) = b := by rw [min_eq_right hb.le, max_eq_right hab]
      rw [hcl]
      exact (measureReal_mono (s₂ := {ω : Noise n p 1 → ℝ | sqn (hc ω) ≤ b * n})
        (fun ω hω => (show a * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b * n from hω).2) (measure_ne_top _ _)).trans
        (chi2_lower_tail_ub hn ⟨by linarith, hb⟩)
    · have : {ω : Noise n p 1 → ℝ | a * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b * n} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro h1
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
        nlinarith
      rw [this, measureReal_empty]; exact (exp_pos _).le
  · rcases lt_or_ge 1 a with ha1 | ha1
    · have hcl : max a (min 1 b) = a := by rw [min_eq_left hb, max_eq_left ha1.le]
      rw [hcl]
      exact (measureReal_mono (s₂ := {ω : Noise n p 1 → ℝ | a * n ≤ sqn (hc ω)})
        (fun ω hω => (show a * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b * n from hω).1) (measure_ne_top _ _)).trans
        (chi2_upper_tail_ub ha1)
    · have hcl : max a (min 1 b) = 1 := by rw [min_eq_left hb, max_eq_right ha1]
      rw [hcl]; simpa [phiR] using hprob

end Chi

/-! ### Finite-`n` reductions in the random-code model -/

section Model

variable {n p M : ℕ} {Cf : ℝ} {ν : Measure (Mat n 1 → ℝ)}

/-- `∫ f ≤ c + μ(Gᶜ)` when `0 ≤ f ≤ 1` and `f ≤ c` on `G` (no measurability of `f` or `G` needed). -/
lemma integral_le_of_good {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {G : Set α} {c : ℝ} (hc0 : 0 ≤ c) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hG : ∀ x ∈ G, f x ≤ c) : ∫ x, f x ∂μ ≤ c + μ.real Gᶜ := by
  set T := toMeasurable μ Gᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hle : ∀ x, f x ≤ c + T.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx]; linarith [hf1 x]
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact hG x (by by_contra h; exact hx (subset_toMeasurable _ _ h))
  calc ∫ x, f x ∂μ ≤ ∫ x, (c + T.indicator (fun _ => (1 : ℝ)) x) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ hf0)
          ((integrable_const c).add ((integrable_const (1 : ℝ)).indicator hT)) (ae_of_all _ hle)
    _ = c + μ.real Gᶜ := by
      rw [integral_add (integrable_const c) ((integrable_const (1 : ℝ)).indicator hT),
        integral_indicator_const _ hT, integral_const]
      simp [T, measureReal_def, measure_toMeasurable]

lemma ae_shell_unif (hp : 0 < p) : ∀ᵐ R ∂shellUnif p, R ∈ shell p one1 (m := p) := by
  filter_upwards [ae_sqn_shellUnif hp] with R hR using (mem_shell_one1_iff R).2 hR

lemma measurable_Xc_mul_joint' :
    Measurable (fun q : (Noise n p 1 → ℝ) × Mat p 1 => Xc q.1 * q.2) := by
  refine Continuous.measurable ?_
  refine continuous_pi fun r => continuous_pi fun a => ?_
  simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
  fun_prop

lemma measurable_sqn' {m l : ℕ} : Measurable (fun A : Matrix (Fin m) (Fin l) ℝ => sqn A) :=
  continuous_sqn.measurable

lemma sqn_hc_one1 (ω : Noise n p 1 → ℝ) : sqn (hc ω * one1ᵀ) = sqn (hc ω) := by
  simp [one1]

/-- Integrals of functions of `|XR|²` over `X` and a codeword on the shell are those of `|h|²`. -/
lemma integral_prod_sqn_Xc (hp : 0 < p) {B : ℝ → ℝ} (hB : Measurable B) (hBb : ∃ C, ∀ s, |B s| ≤ C) :
    ∫ q, B (sqn (Xc q.1 * q.2)) ∂((gam n p 1).prod (shellUnif p)) = ∫ ω, B (sqn (hc ω)) ∂(gam n p 1) := by
  have := isProbabilityMeasure_shellUnif p
  obtain ⟨C, hC⟩ := hBb
  have hm : Measurable (fun q : (Noise n p 1 → ℝ) × Mat p 1 => B (sqn (Xc q.1 * q.2))) :=
    hB.comp (measurable_sqn'.comp measurable_Xc_mul_joint')
  have hint : Integrable (fun q : (Noise n p 1 → ℝ) × Mat p 1 => B (sqn (Xc q.1 * q.2)))
      ((gam n p 1).prod (shellUnif p)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_prod_symm _ hint]
  have hR : ∀ᵐ R ∂shellUnif p, ∫ ω, B (sqn (Xc ω * R)) ∂(gam n p 1) = ∫ ω, B (sqn (hc ω)) ∂(gam n p 1) := by
    filter_upwards [ae_shell_unif hp] with R hRs
    have h1 : Measurable (fun ω : Noise n p 1 → ℝ => Xc ω * R) :=
      measurable_Xc_mul_joint'.comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (fun ω : Noise n p 1 → ℝ => hc ω * one1ᵀ) := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
      simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
      fun_prop
    have hBs : Measurable (fun y : Mat n 1 => B (sqn y)) := hB.comp measurable_sqn'
    rw [← integral_map h1.aemeasurable hBs.aestronglyMeasurable, map_Xc_code hp hRs,
      integral_map h2.aemeasurable hBs.aestronglyMeasurable]
    simp_rw [sqn_hc_one1]
  rw [integral_congr_ae hR, integral_const, probReal_univ, one_smul]

/-- `P(V ≤ c) = 1 − P(c < V)` for an a.e.-measurable `V`. -/
lemma prob_le_eq_one_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {V : α → ℝ} (hV : AEMeasurable V μ) (c : ℝ) :
    μ.real {y | V y ≤ c} = 1 - μ.real {y | c < V y} := by
  have hnull : NullMeasurableSet {y | c < V y} μ := hV.nullMeasurable measurableSet_Ioi
  have : {y | V y ≤ c} = {y | c < V y}ᶜ := by ext y; simp
  rw [this, measureReal_compl₀ hnull, probReal_univ]

lemma one_sub_pow_le_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (M : ℕ) : 1 - (1 - a) ^ M ≤ M * a := by
  have := one_add_mul_le_pow (a := -a) (by linarith) M
  have e : 1 + -a = 1 - a := by ring
  rw [e] at this
  nlinarith

lemma one_sub_pow_le_exp {a : ℝ} (ha1 : a ≤ 1) (M : ℕ) : (1 - a) ^ M ≤ exp (-(M * a)) := by
  have h0 : 0 ≤ 1 - a := by linarith
  calc (1 - a) ^ M ≤ (exp (-a)) ^ M := pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-a)]) M
    _ = exp (-(M * a)) := by rw [← Real.exp_natCast_mul]; ring_nf

lemma rotPsi_nonneg (c : ℝ) (y : Mat n 1) : 0 ≤ rotPsi ν c y := measureReal_nonneg

lemma rotPsi_le_one [IsProbabilityMeasure ν] (c : ℝ) (y : Mat n 1) : rotPsi ν c y ≤ 1 := measureReal_le_one

end Model

section Bounds

variable {n p M : ℕ} {Cf : ℝ} {ν : Measure (Mat n 1 → ℝ)}

lemma v1_integrable (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) :
    Integrable (RotModel.v1 hM) (RotModel.μ (M := M) (shellUnif p) ν) := by
  have := isProbabilityMeasure_shellUnif p
  exact (rotinv_v0_v1_integrable_and_bounds hn hp hM (QR := one1) (Bh := one1) (by simp [one1])
    (shellUnif p) (ae_shell_unif hp) ν hν).2.2.2.1

lemma v0_integrable (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) :
    Integrable (RotModel.v0 hM one1) (RotModel.μ (M := M) (shellUnif p) ν) := by
  have := isProbabilityMeasure_shellUnif p
  exact (rotinv_v0_v1_integrable_and_bounds hn hp hM (QR := one1) (Bh := one1) (by simp [one1])
    (shellUnif p) (ae_shell_unif hp) ν hν).2.2.1

/-- The conditional probability `a(X) = P(Φ(XR) ≤ c | X)` and `P(c < V₁) = E(1 − a)^M`. -/
lemma tail_v1_eq (hn : 0 < n) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) (c : ℝ) :
    (RotModel.μ (M := M) (shellUnif p) ν).real {y | c < RotModel.v1 hM y} =
      ∫ ω, (1 - ∫ R, rotPsi ν c (Xc ω * R) ∂shellUnif p) ^ M ∂(gam n p 1) ∧
    Integrable (fun q : (Noise n p 1 → ℝ) × Mat p 1 => rotPsi ν c (Xc q.1 * q.2)) ((gam n p 1).prod (shellUnif p)) ∧
    ∀ ω : Noise n p 1 → ℝ, 0 ≤ ∫ R, rotPsi ν c (Xc ω * R) ∂shellUnif p ∧ ∫ R, rotPsi ν c (Xc ω * R) ∂shellUnif p ≤ 1 := by
  have := isProbabilityMeasure_shellUnif p
  have := hν.prob
  have hgω : ∀ ω : Noise n p 1 → ℝ, Integrable (fun R => rotPsi ν c (Xc ω * R)) (shellUnif p) := by
    intro ω
    have hY : Measurable (fun R : Mat p 1 => Xc ω * R) :=
      measurable_Xc_mul_joint'.comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (rotPsi_aemeasurable hn hν hY c).aestronglyMeasurable 1 (ae_of_all _ fun R => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rotPsi_nonneg c _)]; exact rotPsi_le_one c _
  refine ⟨?_, ?_, fun ω => ⟨integral_nonneg fun R => rotPsi_nonneg c _, ?_⟩⟩
  · rw [rotinv_tail_v1 hn hM (shellUnif p) ν hν c]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [integral_sub (integrable_const 1) (hgω ω), integral_const, probReal_univ, one_smul]
  · refine Integrable.of_bound (rotPsi_aemeasurable hn hν measurable_Xc_mul_joint' c).aestronglyMeasurable 1
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rotPsi_nonneg c _)]; exact rotPsi_le_one c _
  · calc ∫ R, rotPsi ν c (Xc ω * R) ∂shellUnif p ≤ ∫ R, (1 : ℝ) ∂shellUnif p :=
          integral_mono (hgω ω) (integrable_const 1) fun R => rotPsi_le_one c _
      _ = 1 := by simp

/-- **Lower tail of `V₁` by the union bound.** If `ψ_n(x, s) ≤ B(s)` then `P(V₁ ≤ xn) ≤ M E B(|h|²/n)`. -/
lemma v1_le_bound (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) (x : ℝ)
    {B : ℝ → ℝ} (hB : Measurable B) (hBb : ∃ C, ∀ s, |B s| ≤ C) (hψB : ∀ s, psiN ν x s ≤ B s) :
    (RotModel.μ (M := M) (shellUnif p) ν).real {y | RotModel.v1 hM y ≤ x * n} ≤
      M * ∫ ω, B (sqn (hc ω) / n) ∂(gam n p 1) := by
  have := isProbabilityMeasure_shellUnif p
  have := hν.prob
  have : IsProbabilityMeasure (RotModel.μ (M := M) (shellUnif p) ν) := by unfold RotModel.μ; infer_instance
  obtain ⟨htail, hg_int, ha01⟩ := tail_v1_eq (p := p) hn hM hν (x * n)
  set a : (Noise n p 1 → ℝ) → ℝ := fun ω => ∫ R, rotPsi ν (x * n) (Xc ω * R) ∂shellUnif p with ha_def
  have ha_int : Integrable a (gam n p 1) := hg_int.integral_prod_left
  have hpow_int : Integrable (fun ω => (1 - a ω) ^ M) (gam n p 1) := by
    refine Integrable.of_bound ((continuous_pow M).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub ha_int.1)) 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [(ha01 ω).2]) _)]
    exact pow_le_one₀ (by linarith [(ha01 ω).2]) (by linarith [(ha01 ω).1])
  rw [prob_le_eq_one_sub (v1_integrable hn hp hM hν).aemeasurable, htail]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hBm : Measurable (fun s : ℝ => B (s / n)) := hB.comp (measurable_id.div_const _)
  obtain ⟨C, hC⟩ := hBb
  have hBq_int : Integrable (fun q : (Noise n p 1 → ℝ) × Mat p 1 => B (sqn (Xc q.1 * q.2) / n))
      ((gam n p 1).prod (shellUnif p)) :=
    Integrable.of_bound (hBm.comp (measurable_sqn'.comp measurable_Xc_mul_joint')).aestronglyMeasurable C
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC _)
  calc 1 - ∫ ω, (1 - a ω) ^ M ∂(gam n p 1) = ∫ ω, (1 - (1 - a ω) ^ M) ∂(gam n p 1) := by
        rw [integral_sub (integrable_const 1) hpow_int, integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, (M : ℝ) * a ω ∂(gam n p 1) :=
        integral_mono ((integrable_const 1).sub hpow_int) (ha_int.const_mul _)
          fun ω => one_sub_pow_le_mul (ha01 ω).1 (ha01 ω).2 M
    _ = M * ∫ q, rotPsi ν (x * n) (Xc q.1 * q.2) ∂((gam n p 1).prod (shellUnif p)) := by
        rw [integral_const_mul, integral_prod _ hg_int]
    _ ≤ M * ∫ q, B (sqn (Xc q.1 * q.2) / n) ∂((gam n p 1).prod (shellUnif p)) := by
        refine mul_le_mul_of_nonneg_left (integral_mono hg_int hBq_int fun q => ?_) (Nat.cast_nonneg _)
        rw [rotPsi_eq_psiN hn hν]; exact hψB _
    _ = M * ∫ ω, B (sqn (hc ω) / n) ∂(gam n p 1) := by
        rw [integral_prod_sqn_Xc (B := fun s => B (s / n)) hp hBm ⟨C, fun s => hC _⟩]

/-- **Upper tail of `V₁`.** If `a(X) ≥ A` on `G`, then `P(xn < V₁) ≤ e^{−MA} + P(Gᶜ)`. -/
lemma v1_gt_bound (hn : 0 < n) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) (x A : ℝ)
    (G : Set (Noise n p 1 → ℝ)) (hG : ∀ ω ∈ G, A ≤ ∫ R, rotPsi ν (x * n) (Xc ω * R) ∂shellUnif p) :
    (RotModel.μ (M := M) (shellUnif p) ν).real {y | x * n < RotModel.v1 hM y} ≤
      exp (-(M * A)) + (gam n p 1).real Gᶜ := by
  obtain ⟨htail, -, ha01⟩ := tail_v1_eq (p := p) hn hM hν (x * n)
  rw [htail]
  refine integral_le_of_good (exp_pos _).le (fun ω => pow_nonneg (by linarith [(ha01 ω).2]) _)
    (fun ω => pow_le_one₀ (by linarith [(ha01 ω).2]) (by linarith [(ha01 ω).1])) fun ω hω => ?_
  refine (one_sub_pow_le_exp (ha01 ω).2 M).trans (exp_le_exp.2 ?_)
  have := hG ω hω
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  nlinarith

lemma tail_v0_eq (hn : 0 < n) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) (x : ℝ) :
    (RotModel.μ (M := M) (shellUnif p) ν).real {y | x * n < RotModel.v0 hM one1 y} =
      ∫ ω, (1 - psiN ν x (sqn (hc ω) / n)) ^ M ∂(gam n p 1) ∧
    Integrable (fun ω : Noise n p 1 → ℝ => (1 - psiN ν x (sqn (hc ω) / n)) ^ M) (gam n p 1) := by
  have := isProbabilityMeasure_shellUnif p
  have := hν.prob
  have heq : ∀ ω : Noise n p 1 → ℝ, rotPsi ν (x * n) (hc ω * one1ᵀ) = psiN ν x (sqn (hc ω) / n) := by
    intro ω; rw [rotPsi_eq_psiN hn hν, sqn_hc_one1]
  have h2 : Measurable (fun ω : Noise n p 1 → ℝ => hc ω * one1ᵀ) := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
    simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
    fun_prop
  have haem := rotPsi_aemeasurable (μA := gam n p 1) hn hν h2 (x * n)
  simp_rw [heq] at haem
  refine ⟨?_, ?_⟩
  · rw [rotinv_tail_v0 hn hM (Bh := one1) (shellUnif p) ν hν (x * n)]
    simp_rw [heq]
  · refine Integrable.of_bound ((continuous_pow M).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub haem.aestronglyMeasurable)) 1 (ae_of_all _ fun ω => ?_)
    have h0 := measureReal_nonneg (μ := ν) (s := {Φ | Φ (√(sqn (hc ω) / n * n) • theta0 n) ≤ x * n})
    have h1 := measureReal_le_one (μ := ν) (s := {Φ | Φ (√(sqn (hc ω) / n * n) • theta0 n) ≤ x * n})
    simp only [psiN] at *
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact pow_le_one₀ (by linarith) (by linarith)

lemma psiN_nonneg (x r : ℝ) : 0 ≤ psiN ν x r := measureReal_nonneg
lemma psiN_le_one [IsProbabilityMeasure ν] (x r : ℝ) : psiN ν x r ≤ 1 := measureReal_le_one

/-- **Lower tail of `V₀⁰`.** If `ψ_n(x, |h|²/n) ≤ A` on `G`, then `P(V₀⁰ ≤ xn) ≤ MA + P(Gᶜ)`. -/
lemma v0_le_bound (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) (x A : ℝ) (hA : 0 ≤ A)
    (G : Set (Noise n p 1 → ℝ)) (hG : ∀ ω ∈ G, psiN ν x (sqn (hc ω) / n) ≤ A) :
    (RotModel.μ (M := M) (shellUnif p) ν).real {y | RotModel.v0 hM one1 y ≤ x * n} ≤
      M * A + (gam n p 1).real Gᶜ := by
  have := isProbabilityMeasure_shellUnif p
  have := hν.prob
  have : IsProbabilityMeasure (RotModel.μ (M := M) (shellUnif p) ν) := by unfold RotModel.μ; infer_instance
  obtain ⟨htail, hint⟩ := tail_v0_eq (p := p) hn hM hν x
  rw [prob_le_eq_one_sub (v0_integrable hn hp hM hν).aemeasurable, htail]
  have e1 : 1 - ∫ ω, (1 - psiN ν x (sqn (hc ω) / n)) ^ M ∂(gam n p 1) =
      ∫ ω, (1 - (1 - psiN ν x (sqn (hc ω) / n)) ^ M) ∂(gam n p 1) := by
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul]
  rw [e1]
  have h01 : ∀ ω : Noise n p 1 → ℝ, 0 ≤ 1 - psiN ν x (sqn (hc ω) / n) ∧ 1 - psiN ν x (sqn (hc ω) / n) ≤ 1 := fun ω =>
    ⟨by linarith [psiN_le_one (ν := ν) x (sqn (hc ω) / n)], by linarith [psiN_nonneg (ν := ν) x (sqn (hc ω) / n)]⟩
  refine integral_le_of_good (mul_nonneg (Nat.cast_nonneg _) hA)
    (fun ω => by linarith [pow_le_one₀ (h01 ω).1 (h01 ω).2 (n := M)])
    (fun ω => by linarith [pow_nonneg (h01 ω).1 M]) fun ω hω => ?_
  have h := one_sub_pow_le_mul (psiN_nonneg (ν := ν) x (sqn (hc ω) / n)) (psiN_le_one x _) M
  exact h.trans (mul_le_mul_of_nonneg_left (hG ω hω) (Nat.cast_nonneg _))

/-- **Upper tail of `V₀⁰`.** If `ψ_n(x, |h|²/n) ≥ A` on `G`, then `P(xn < V₀⁰) ≤ e^{−MA} + P(Gᶜ)`. -/
lemma v0_gt_bound (hn : 0 < n) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) (x A : ℝ)
    (G : Set (Noise n p 1 → ℝ)) (hG : ∀ ω ∈ G, A ≤ psiN ν x (sqn (hc ω) / n)) :
    (RotModel.μ (M := M) (shellUnif p) ν).real {y | x * n < RotModel.v0 hM one1 y} ≤
      exp (-(M * A)) + (gam n p 1).real Gᶜ := by
  have := hν.prob
  obtain ⟨htail, -⟩ := tail_v0_eq (p := p) hn hM hν x
  rw [htail]
  have h01 : ∀ ω : Noise n p 1 → ℝ, 0 ≤ 1 - psiN ν x (sqn (hc ω) / n) ∧ 1 - psiN ν x (sqn (hc ω) / n) ≤ 1 := fun ω =>
    ⟨by linarith [psiN_le_one (ν := ν) x (sqn (hc ω) / n)], by linarith [psiN_nonneg (ν := ν) x (sqn (hc ω) / n)]⟩
  refine integral_le_of_good (exp_pos _).le (fun ω => pow_nonneg (h01 ω).1 _)
    (fun ω => pow_le_one₀ (h01 ω).1 (h01 ω).2) fun ω hω => ?_
  refine (one_sub_pow_le_exp (psiN_le_one x _) M).trans (exp_le_exp.2 ?_)
  have := hG ω hω
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  nlinarith

end Bounds

/-! ### Real-variable facts -/

section Real

lemma Mcode_le (γ : ℝ) (hγ : 0 ≤ γ) (p : ℕ) : (Mcode γ p : ℝ) ≤ 2 * exp (γ * p) := by
  have h1 : (Mcode γ p : ℝ) < exp (γ * p) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have h2 : 1 ≤ exp (γ * p) := Real.one_le_exp (mul_nonneg hγ (Nat.cast_nonneg _))
  linarith

lemma exp_le_Mcode (γ : ℝ) (p : ℕ) : exp (γ * p) ≤ (Mcode γ p : ℝ) := Nat.le_ceil _

lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |√a - √b| ≤ √|a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hab)), abs_of_nonneg (sub_nonneg.2 hab)]
  have h1 : √a ≤ √b + √(a - b) := by
    rw [Real.sqrt_le_left]
    · nlinarith [Real.sq_sqrt hb, Real.sq_sqrt (sub_nonneg.2 hab), Real.sqrt_nonneg b, Real.sqrt_nonneg (a - b),
        mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg (a - b)), Real.sq_sqrt ha]
    · positivity
  linarith

lemma sqrt_sub_le_of_abs_le {s r e : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (h : |s - r| ≤ e) :
    |√s - √r| ≤ e / √r := by
  have hsr : 0 < √s + √r := by positivity
  have hprod : (√s - √r) * (√s + √r) = s - r := by
    nlinarith [Real.sq_sqrt hs, Real.sq_sqrt hr.le]
  have : |√s - √r| = |s - r| / (√s + √r) := by
    rw [← hprod, abs_mul, abs_of_pos hsr, mul_div_cancel_right₀ _ hsr.ne']
  rw [this]
  calc |s - r| / (√s + √r) ≤ e / (√s + √r) := div_le_div_of_nonneg_right h hsr.le
    _ ≤ e / √r := div_le_div_of_nonneg_left ((abs_nonneg _).trans h) (Real.sqrt_pos.2 hr)
        (by linarith [Real.sqrt_nonneg s])

lemma phiR_ge (r : ℝ) (hr : 0 < r) : r / 2 - 1 ≤ phiR r := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < r / 2)
  rw [Real.log_div hr.ne' two_ne_zero] at h1
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  unfold phiR; linarith

/-- Radii outside which the rate exceeds any given level. -/
lemma exists_rmin_rmax {α L : ℝ} (hα : 0 < α) :
    ∃ rmin rmax : ℝ, 0 < rmin ∧ rmin < 1 ∧ 1 < rmax ∧ L < α / 2 * phiR rmin ∧ L < α / 2 * phiR rmax := by
  set T := 2 * |L| / α + 2 with hT
  have hT0 : 2 * |L| / α ≥ 0 := by positivity
  have hLT : L < α / 2 * (T - 1) := by
    have : α / 2 * (T - 1) = |L| + α / 2 := by rw [hT]; field_simp; ring
    rw [this]; linarith [le_abs_self L]
  refine ⟨exp (-T), 2 * T, exp_pos _, Real.exp_lt_one_iff.2 (by linarith), by linarith, ?_, ?_⟩
  · have : phiR (exp (-T)) = exp (-T) - 1 + T := by unfold phiR; rw [Real.log_exp]; ring
    rw [this]
    have := exp_pos (-T)
    nlinarith
  · have h := phiR_ge (2 * T) (by linarith)
    have : α / 2 * (T - 1) ≤ α / 2 * phiR (2 * T) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- A uniform grid of `[rmin, rmax]` with `K` cells of width `h`. -/
lemma grid_cover {rmin rmax : ℝ} (hlt : rmin < rmax) {K : ℕ} (hK : 0 < K) {s : ℝ}
    (hs1 : rmin ≤ s) (hs2 : s ≤ rmax) :
    ∃ k : Fin K, rmin + k * ((rmax - rmin) / K) ≤ s ∧ s ≤ rmin + (k + 1) * ((rmax - rmin) / K) := by
  set h := (rmax - rmin) / K with hh
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hh0 : 0 < h := div_pos (by linarith) hK0
  set t := (s - rmin) / h
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hh0.le
  have hKh : (K : ℝ) * h = rmax - rmin := by rw [hh]; field_simp
  by_cases hfl : ⌊t⌋₊ < K
  · refine ⟨⟨⌊t⌋₊, hfl⟩, ?_, ?_⟩
    · have := Nat.floor_le ht0
      have : (⌊t⌋₊ : ℝ) * h ≤ s - rmin := by
        calc (⌊t⌋₊ : ℝ) * h ≤ t * h := mul_le_mul_of_nonneg_right this hh0.le
          _ = s - rmin := by simp only [t]; field_simp
      simp only; linarith
    · have := Nat.lt_floor_add_one t
      have : s - rmin ≤ ((⌊t⌋₊ : ℝ) + 1) * h := by
        calc s - rmin = t * h := by simp only [t]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right this.le hh0.le
      simp only; linarith
  · push_neg at hfl
    refine ⟨⟨K - 1, by omega⟩, ?_, ?_⟩
    · have h1 : ((K - 1 : ℕ) : ℝ) ≤ t := by
        calc ((K - 1 : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ ⌊t⌋₊)
          _ ≤ t := Nat.floor_le ht0
      have : ((K - 1 : ℕ) : ℝ) * h ≤ s - rmin := by
        calc ((K - 1 : ℕ) : ℝ) * h ≤ t * h := mul_le_mul_of_nonneg_right h1 hh0.le
          _ = s - rmin := by simp only [t]; field_simp
      simp only; linarith
    · have : ((K - 1 : ℕ) : ℝ) + 1 = K := by
        rw [Nat.cast_sub (by omega)]; simp
      simp only [Fin.val_mk]; rw [this, hKh]; linarith

end Real

/-! ### Part (i): the lower bound on `V₁` -/

section LowerV1

variable {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma Irate_eq_phiR (α r : ℝ) : Irate α r = α / 2 * phiR r := by simp [Irate, phiR]

/-- The integral of the covering function. -/
lemma integral_cover {N P K : ℕ} (hN : 0 < N) (a b : Fin K → ℝ) (c : Fin K → ℝ) (rmin rmax : ℝ) :
    ∫ ω, ((∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) (sqn (hc ω) / N)) +
        (Iio rmin).indicator (fun _ => (1 : ℝ)) (sqn (hc ω) / N) +
        (Ioi rmax).indicator (fun _ => (1 : ℝ)) (sqn (hc ω) / N)) ∂(gam N P 1) =
      (∑ k, c k * (gam N P 1).real {ω | a k * N ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b k * N}) +
        (gam N P 1).real {ω | sqn (hc ω) < rmin * N} + (gam N P 1).real {ω | rmax * N < sqn (hc ω)} := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hf : Measurable (fun ω : Noise N P 1 → ℝ => sqn (hc ω) / N) :=
    (measurable_sqn'.comp measurable_hc).div_const _
  have hind : ∀ (S : Set ℝ) (hS : MeasurableSet S) (c : ℝ),
      Integrable (fun ω : Noise N P 1 → ℝ => S.indicator (fun _ => c) (sqn (hc ω) / N)) (gam N P 1) ∧
      ∫ ω, S.indicator (fun _ => c) (sqn (hc ω) / N) ∂(gam N P 1) =
        c * (gam N P 1).real {ω | sqn (hc ω) / N ∈ S} := by
    intro S hS c
    have heq : (fun ω : Noise N P 1 → ℝ => S.indicator (fun _ => c) (sqn (hc ω) / N)) =
        ((fun ω : Noise N P 1 → ℝ => sqn (hc ω) / N) ⁻¹' S).indicator (fun _ => c) := by
      funext ω; rfl
    have hm : MeasurableSet ((fun ω : Noise N P 1 → ℝ => sqn (hc ω) / N) ⁻¹' S) := hf hS
    rw [heq]
    refine ⟨(integrable_const c).indicator hm, ?_⟩
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]; rfl
  have hset : ∀ k, {ω : Noise N P 1 → ℝ | sqn (hc ω) / N ∈ Icc (a k) (b k)} =
      {ω | a k * N ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b k * N} := by
    intro k; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_div_iff₀ hN0, div_le_iff₀ hN0]
  have hset1 : {ω : Noise N P 1 → ℝ | sqn (hc ω) / N ∈ Iio rmin} = {ω | sqn (hc ω) < rmin * N} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Iio, div_lt_iff₀ hN0]
  have hset2 : {ω : Noise N P 1 → ℝ | sqn (hc ω) / N ∈ Ioi rmax} = {ω | rmax * N < sqn (hc ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_div_iff₀ hN0]
  set F1 : (Noise N P 1 → ℝ) → ℝ := fun ω => ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) (sqn (hc ω) / N)
  set F2 : (Noise N P 1 → ℝ) → ℝ := fun ω => (Iio rmin).indicator (fun _ => (1 : ℝ)) (sqn (hc ω) / N)
  set F3 : (Noise N P 1 → ℝ) → ℝ := fun ω => (Ioi rmax).indicator (fun _ => (1 : ℝ)) (sqn (hc ω) / N)
  have hF1 : Integrable F1 (gam N P 1) := integrable_finsetSum _ fun k _ => (hind _ measurableSet_Icc _).1
  have hF2 : Integrable F2 (gam N P 1) := (hind _ measurableSet_Iio _).1
  have hF3 : Integrable F3 (gam N P 1) := (hind _ measurableSet_Ioi _).1
  change ∫ ω, (F1 ω + F2 ω + F3 ω) ∂(gam N P 1) = _
  rw [integral_add (f := fun ω => F1 ω + F2 ω) (hF1.add hF2) hF3, integral_add hF1 hF2]
  simp only [F1, F2, F3]
  rw [integral_finsetSum _ fun k _ => (hind _ measurableSet_Icc _).1, (hind _ measurableSet_Iio _).2,
    (hind _ measurableSet_Ioi _).2, one_mul, one_mul, hset1, hset2]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hind _ measurableSet_Icc _).2, hset]

/-- **`prop:remclass`(i), lower bound**, given a level `L > γ` below `Λ⁻(x')` with `x' > x`. -/
lemma remclass_lower_v1 (h : RemClass α γ Cf n p ν) {x x' L : ℝ} (hxx : x < x') (hγL : γ < L)
    (hL : (L : EReal) < LamM α p ν x') :
    ProbTo0 (remμ γ n p ν) fun j => {y | RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ) ≤ x} := by
  have hα0 : 0 < α := by linarith [h.hα]
  have hγ0 := h.hγ
  have hs := h.sizes
  have hp_top : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  set δ := (L - γ) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨rmin, rmax, hr0, hr1, hR1, hLmin, hLmax⟩ := exists_rmin_rmax (L := L) hα0
  -- the grid
  set K : ℕ := ⌈(rmax - rmin) / (x' - x) ^ 2⌉₊ + 1 with hK
  have hK0 : 0 < K := Nat.succ_pos _
  have hK0' : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  set hw := (rmax - rmin) / K with hhw
  have hw0 : 0 < hw := div_pos (by linarith) hK0'
  have hwle : hw ≤ (x' - x) ^ 2 := by
    have hxx2 : 0 < (x' - x) ^ 2 := by nlinarith
    rw [hhw, div_le_iff₀ hK0']
    have h1 := Nat.le_ceil ((rmax - rmin) / (x' - x) ^ 2)
    rw [div_le_iff₀ hxx2] at h1
    have : ((K : ℕ) : ℝ) = (⌈(rmax - rmin) / (x' - x) ^ 2⌉₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
    rw [this]; nlinarith
  set a : Fin K → ℝ := fun k => rmin + k * hw
  set b : Fin K → ℝ := fun k => rmin + (k + 1) * hw
  set sk : Fin K → ℝ := fun k => max (a k) (min 1 (b k))
  have ha0 : ∀ k, 0 < a k := fun k => by simp only [a]; positivity
  have hsk_mem : ∀ k, a k ≤ sk k ∧ sk k ≤ b k := fun k => by
    simp only [sk, a, b]
    refine ⟨le_max_left _ _, max_le (by nlinarith) (min_le_right _ _)⟩
  have hsk0 : ∀ k, 0 < sk k := fun k => (ha0 k).trans_le (hsk_mem k).1
  -- the rates at the grid points
  have hJ : ∀ k, ((L - Irate α (sk k) : ℝ) : EReal) < Jm p ν x' (sk k) := by
    intro k
    have h1 : LamM α p ν x' ≤ (Irate α (sk k) : EReal) + Jm p ν x' (sk k) :=
      iInf₂_le (f := fun r (_ : r ∈ Ioi (0 : ℝ)) => ((Irate α r : ℝ) : EReal) + Jm p ν x' r) (sk k) (hsk0 k)
    exact ereal_sub_lt_of_coe_add (hL.trans_le h1)
  have hE1 : ∀ᶠ j in atTop, ∀ k, psiN (ν j) x' (sk k) ≤ exp (-(p j : ℝ) * (L - Irate α (sk k))) :=
    eventually_all.2 fun k => psi_le_of_lt_Jm hs.tend (hJ k)
  have hratio := hs.ratio
  have hE2 : ∀ᶠ j in atTop, ∀ k, (p j : ℝ) * (Irate α (sk k) - δ) ≤ (n j : ℝ) / 2 * phiR (sk k) := by
    refine eventually_all.2 fun k => ?_
    have ht : Tendsto (fun j => ((n j : ℝ) / p j / 2 - α / 2) * phiR (sk k)) atTop (𝓝 0) := by
      have := ((hratio.div_const 2).sub_const (α / 2)).mul_const (phiR (sk k))
      simpa using this
    filter_upwards [ht.eventually (lt_mem_nhds (neg_lt_zero.2 hδ0)), hs.tend.eventually_gt_atTop 0] with j hj hpj
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
    have e : (n j : ℝ) / 2 * phiR (sk k) = p j * ((n j : ℝ) / p j / 2 * phiR (sk k)) := by field_simp
    rw [e, Irate_eq_phiR]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hp0.le
  have hE3 : ∀ r, L < α / 2 * phiR r → ∀ᶠ j in atTop, (p j : ℝ) * (L - δ) ≤ (n j : ℝ) / 2 * phiR r := by
    intro r hr
    have ht : Tendsto (fun j => (n j : ℝ) / p j / 2 * phiR r) atTop (𝓝 (α / 2 * phiR r)) :=
      (hratio.div_const 2).mul_const _
    filter_upwards [ht.eventually (lt_mem_nhds (show L - δ < α / 2 * phiR r by linarith)),
      hs.tend.eventually_gt_atTop 0] with j hj hpj
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
    have e : (n j : ℝ) / 2 * phiR r = p j * ((n j : ℝ) / p j / 2 * phiR r) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hj.le hp0.le
  -- the bound
  have hbound : ∀ᶠ j in atTop, (remμ γ n p ν j).real
      {y | RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ) ≤ x} ≤
        2 * (K + 2) * exp (-(p j : ℝ) * (3 * δ)) := by
    filter_upwards [hE1, hE2, hE3 rmin hLmin, hE3 rmax hLmax] with j h1 h2 h3 h4
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
    have := (h.inv j).prob
    have hset : {y : RotModel.Ω (n j) (p j) 1 (Mcode γ (p j)) | RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ) ≤ x} =
        {y | RotModel.v1 (Mcode_pos γ (p j)) y ≤ x * n j} := by
      ext y; simp only [Set.mem_ofPred_eq, div_le_iff₀ hn0]
    rw [hset]
    set c : Fin K → ℝ := fun k => psiN (ν j) x' (sk k)
    set B : ℝ → ℝ := fun s => (∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) s) +
        (Iio rmin).indicator (fun _ => (1 : ℝ)) s + (Ioi rmax).indicator (fun _ => (1 : ℝ)) s with hB
    have hc01 : ∀ k, 0 ≤ c k ∧ c k ≤ 1 := fun k => ⟨psiN_nonneg _ _, psiN_le_one _ _⟩
    have hBm : Measurable B := by
      have h1 : Measurable (fun s : ℝ => ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) s) :=
        Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Icc
      have h2 : Measurable (fun s : ℝ => (Iio rmin).indicator (fun _ => (1 : ℝ)) s) :=
        measurable_const.indicator measurableSet_Iio
      have h3 : Measurable (fun s : ℝ => (Ioi rmax).indicator (fun _ => (1 : ℝ)) s) :=
        measurable_const.indicator measurableSet_Ioi
      exact (h1.add h2).add h3
    have hB0 : ∀ s, 0 ≤ (∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) s) :=
      fun s => Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => (hc01 k).1) _
    have hBb : ∃ C, ∀ s, |B s| ≤ C := by
      refine ⟨K + 2, fun s => ?_⟩
      have e1 : (∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) s) ≤ K := by
        calc _ ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              unfold Set.indicator; split_ifs <;> linarith [hc01 k]
          _ = K := by simp
      have e2 : (Iio rmin).indicator (fun _ => (1 : ℝ)) s ≤ 1 := by
        unfold Set.indicator; split_ifs <;> norm_num
      have e3 : (Ioi rmax).indicator (fun _ => (1 : ℝ)) s ≤ 1 := by
        unfold Set.indicator; split_ifs <;> norm_num
      have e4 : 0 ≤ (Iio rmin).indicator (fun _ => (1 : ℝ)) s := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have e5 : 0 ≤ (Ioi rmax).indicator (fun _ => (1 : ℝ)) s := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      rw [abs_of_nonneg (by simp only [hB]; linarith [hB0 s])]
      simp only [hB]; linarith
    have hψB : ∀ s, psiN (ν j) x s ≤ B s := by
      intro s
      have e4 : 0 ≤ (Iio rmin).indicator (fun _ => (1 : ℝ)) s := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have e5 : 0 ≤ (Ioi rmax).indicator (fun _ => (1 : ℝ)) s := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hψ1 := psiN_le_one (ν := ν j) x s
      rcases lt_or_ge s rmin with hs1 | hs1
      · have : (Iio rmin).indicator (fun _ => (1 : ℝ)) s = 1 := Set.indicator_of_mem hs1 _
        simp only [hB]; linarith [hB0 s]
      rcases lt_or_ge rmax s with hs2 | hs2
      · have : (Ioi rmax).indicator (fun _ => (1 : ℝ)) s = 1 := Set.indicator_of_mem hs2 _
        simp only [hB]; linarith [hB0 s]
      obtain ⟨k, hk1, hk2⟩ := grid_cover (by linarith : rmin < rmax) hK0 hs1 hs2
      have hsk : s ∈ Icc (a k) (b k) := ⟨hk1, hk2⟩
      have hs0 : 0 ≤ s := by linarith
      have hsq : |√s - √(sk k)| ≤ x' - x := by
        refine (abs_sqrt_sub_sqrt_le hs0 (hsk0 k).le).trans ?_
        have : |s - sk k| ≤ hw := by
          rw [abs_le]; constructor
          · have := (hsk_mem k).2; simp only [b, a] at this hk1; nlinarith
          · have := (hsk_mem k).1; simp only [b, a] at this hk2; nlinarith
        calc √|s - sk k| ≤ √((x' - x) ^ 2) := Real.sqrt_le_sqrt (this.trans hwle)
          _ = x' - x := Real.sqrt_sq (by linarith)
      have hle : psiN (ν j) x s ≤ c k := by
        calc psiN (ν j) x s ≤ psiN (ν j) (x' - |√s - √(sk k)|) s :=
              psiN_mono _ _ _ (by linarith) (Nat.cast_nonneg _)
          _ ≤ c k := psiN_lip hnj (h.inv j) x' hs0 (hsk0 k).le
      have hterm : c k ≤ ∑ k', (Icc (a k') (b k')).indicator (fun _ => c k') s := by
        have := Finset.single_le_sum (f := fun k' => (Icc (a k') (b k')).indicator (fun _ => c k') s)
          (fun k' _ => Set.indicator_nonneg (fun _ _ => (hc01 k').1) _) (Finset.mem_univ k)
        simpa [Set.indicator_of_mem hsk] using this
      simp only [hB]; linarith
    have hv := v1_le_bound (M := Mcode γ (p j)) hnj hpj (Mcode_pos γ (p j)) (h.inv j) x hBm hBb hψB
    have hint := integral_cover (P := p j) hnj a b c rmin rmax
    simp only [hB] at hv
    rw [hint] at hv
    refine (hv.trans ?_)
    -- bound each piece by `e^{−p(L−δ)}`
    set E := exp (-(p j : ℝ) * (L - δ))
    have hpiece : ∀ k, c k * (gam (n j) (p j) 1).real {ω | a k * n j ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b k * n j} ≤ E := by
      intro k
      have hch := chi2_interval_ub (p := p j) hnj (b := b k) (ha0 k)
      calc _ ≤ exp (-(p j : ℝ) * (L - Irate α (sk k))) * exp (-((n j : ℝ) / 2) * phiR (sk k)) :=
            mul_le_mul (h1 k) hch measureReal_nonneg (exp_pos _).le
        _ = exp (-(p j : ℝ) * (L - Irate α (sk k)) - (n j : ℝ) / 2 * phiR (sk k)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ E := exp_le_exp.2 (by have := h2 k; nlinarith)
    have hlow : (gam (n j) (p j) 1).real {ω | sqn (hc ω) < rmin * n j} ≤ E := by
      calc _ ≤ (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ rmin * n j} :=
            measureReal_mono (Set.setOf_subset_setOf.2 fun ω hω => le_of_lt hω)
              (measure_ne_top _ _)
        _ ≤ exp (-((n j : ℝ) / 2) * (rmin - 1 - log rmin)) := chi2_lower_tail_ub hnj ⟨hr0, hr1⟩
        _ ≤ E := exp_le_exp.2 (by have := h3; unfold phiR at this; nlinarith)
    have hhigh : (gam (n j) (p j) 1).real {ω | rmax * n j < sqn (hc ω)} ≤ E := by
      calc _ ≤ (gam (n j) (p j) 1).real {ω | rmax * n j ≤ sqn (hc ω)} :=
            measureReal_mono (Set.setOf_subset_setOf.2 fun ω hω => le_of_lt hω)
              (measure_ne_top _ _)
        _ ≤ exp (-((n j : ℝ) / 2) * (rmax - 1 - log rmax)) := chi2_upper_tail_ub hR1
        _ ≤ E := exp_le_exp.2 (by have := h4; unfold phiR at this; nlinarith)
    have hsum : (∑ k, c k * (gam (n j) (p j) 1).real {ω | a k * n j ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b k * n j}) +
        (gam (n j) (p j) 1).real {ω | sqn (hc ω) < rmin * n j} +
        (gam (n j) (p j) 1).real {ω | rmax * n j < sqn (hc ω)} ≤ (K + 2) * E := by
      have : (∑ k, c k * (gam (n j) (p j) 1).real {ω | a k * n j ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b k * n j}) ≤ K * E := by
        calc _ ≤ ∑ _k : Fin K, E := Finset.sum_le_sum fun k _ => hpiece k
          _ = K * E := by simp
      linarith
    have hM := Mcode_le γ hγ0.le (p j)
    have hE0 : 0 ≤ E := (exp_pos _).le
    have hsum0 : 0 ≤ (∑ k, c k * (gam (n j) (p j) 1).real {ω | a k * n j ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ b k * n j}) +
        (gam (n j) (p j) 1).real {ω | sqn (hc ω) < rmin * n j} +
        (gam (n j) (p j) 1).real {ω | rmax * n j < sqn (hc ω)} :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hc01 k).1 measureReal_nonneg)
        measureReal_nonneg) measureReal_nonneg
    calc (Mcode γ (p j) : ℝ) * _ ≤ (2 * exp (γ * p j)) * ((K + 2) * E) :=
          mul_le_mul hM hsum hsum0 (by positivity)
      _ = 2 * (K + 2) * exp (-(p j : ℝ) * (3 * δ)) := by
          simp only [E]; rw [mul_assoc, mul_left_comm (exp _), ← Real.exp_add]
          have : γ * p j + -(p j : ℝ) * (L - δ) = -(p j : ℝ) * (3 * δ) := by rw [hδ]; ring
          rw [this]; ring
  have hlim : Tendsto (fun j => 2 * (K + 2) * exp (-(p j : ℝ) * (3 * δ))) atTop (𝓝 0) := by
    have : Tendsto (fun j => exp (-(p j : ℝ) * (3 * δ))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun j => (p j : ℝ) * (3 * δ)) atTop atTop := hp_top.atTop_mul_const (by linarith)
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h3
      refine this.congr fun j => ?_
      simp [Function.comp]
    simpa using this.const_mul (2 * ((K : ℝ) + 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) hbound

end LowerV1

/-! ### Part (i) upper bound and part (ii) -/

section UpperV1

variable {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma exp_neg_tendsto_zero (hp : Tendsto p atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j => exp (-((p j : ℝ) * c))) atTop (𝓝 0) := by
  have h3 : Tendsto (fun j => (p j : ℝ) * c) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hp).atTop_mul_const hc
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h3

/-- `e^{−M e^{−pb}} → 0` when `M ≥ e^{γp}`, `b < γ`. -/
lemma exp_neg_M_tendsto (hp : Tendsto p atTop atTop) {γ b : ℝ} (hb : b < γ) :
    Tendsto (fun j => exp (-((Mcode γ (p j) : ℝ) * exp (-(p j : ℝ) * b)))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (exp_neg_tendsto_zero hp (sub_pos.2 hb))
    (fun j => (exp_pos _).le) fun j => exp_le_exp.2 ?_
  have h1 := exp_le_Mcode γ (p j)
  have h2 : (Mcode γ (p j) : ℝ) * exp (-(p j : ℝ) * b) ≥ exp ((p j : ℝ) * (γ - b)) := by
    calc (Mcode γ (p j) : ℝ) * exp (-(p j : ℝ) * b) ≥ exp (γ * p j) * exp (-(p j : ℝ) * b) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp ((p j : ℝ) * (γ - b)) := by rw [← Real.exp_add]; ring_nf
  have h3 := Real.add_one_le_exp ((p j : ℝ) * (γ - b))
  linarith

lemma cheb_tendsto (hα : 0 < α) (hs : Sizes α n p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => (gam (n j) (p j) 1).real {ω | ε < |sqn (hc ω) / n j - 1|}) atTop (𝓝 0) := by
  set C4 : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)
  have hn := tendsto_n_atTop hα hs
  have hlim : Tendsto (fun j => C4 / (n j : ℝ) / ε ^ 2) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := C4)).div_atTop hn
    simpa using this.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) (Eventually.of_forall fun j => ?_)
  exact cheb_hc (p := p j) (hs.pos j).1 hε

lemma measurableSet_good {N P : ℕ} (c r ε : ℝ) :
    MeasurableSet {ω : Noise N P 1 → ℝ | c ≤ (shellUnif P).real {R | |sqn (Xc ω * R) / N - r| ≤ ε}} := by
  have := isProbabilityMeasure_shellUnif P
  have hS : MeasurableSet {q : (Noise N P 1 → ℝ) × Mat P 1 | |sqn (Xc q.1 * q.2) / N - r| ≤ ε} :=
    measurableSet_le ((((measurable_sqn'.comp measurable_Xc_mul_joint').div_const _).sub_const _).abs)
      measurable_const
  have hm := (measurable_measure_prodMk_left (ν := shellUnif P) hS).ennreal_toReal
  exact measurableSet_le measurable_const hm

/-- **`prop:remclass`(i), upper bound**, given `x' < x` and `r ∈ 𝒲` with `I(r) + J⁺(x', r) < γ`. -/
lemma remclass_upper_v1 (h : RemClass α γ Cf n p ν) {x x' r : ℝ} (hxx : x' < x) (hr : r ∈ window α)
    (hJ : ((Irate α r : ℝ) : EReal) + Jp p ν x' r < (γ : EReal)) :
    ProbTo0 (remμ γ n p ν) fun j => {y | x < RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)} := by
  have hα1 := h.hα
  have hα0 : 0 < α := by linarith
  have hs := h.sizes
  have hr0 : 0 < r := by
    have h1 : α ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα1 (by norm_num)
    have := hr.1; linarith
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 (ereal_lt_sub_of_coe_add_lt hJ)
  have hb2' : b < γ - Irate α r := EReal.coe_lt_coe_iff.1 hb2
  set ε := (γ - Irate α r - b) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set ε' := min ε (√r * (x - x')) with hε'
  have hε'0 : 0 < ε' := lt_min hε0 (mul_pos (Real.sqrt_pos.2 hr0) (by linarith))
  have hrad := lem_radial hα1 hs hr hε'0
  set G : ∀ j, Set (Noise (n j) (p j) 1 → ℝ) := fun j =>
    {ω | exp (-(p j) * (Irate α r + ε')) ≤ (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε'}}
  have hGm : ∀ j, MeasurableSet (G j) := fun j => measurableSet_good _ _ _
  have hGc : Tendsto (fun j => (gam (n j) (p j) 1).real (G j)ᶜ) atTop (𝓝 0) := by
    have : ∀ j, (gam (n j) (p j) 1).real (G j)ᶜ = 1 - (gam (n j) (p j) 1).real (G j) := fun j => by
      rw [measureReal_compl (hGm j), probReal_univ]
    simp_rw [this]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrad
  have hψ := psi_ge_of_Jp_lt hs.tend hb1
  have hbound : ∀ᶠ j in atTop, (remμ γ n p ν j).real
      {y | x < RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)} ≤
        exp (-((Mcode γ (p j) : ℝ) * exp (-(p j : ℝ) * (γ - ε)))) + (gam (n j) (p j) 1).real (G j)ᶜ := by
    filter_upwards [hψ] with j hψj
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have := (h.inv j).prob
    have := isProbabilityMeasure_shellUnif (p j)
    have hset : {y : RotModel.Ω (n j) (p j) 1 (Mcode γ (p j)) | x < RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)} =
        {y | x * n j < RotModel.v1 (Mcode_pos γ (p j)) y} := by
      ext y; simp only [Set.mem_ofPred_eq, lt_div_iff₀ hn0]
    rw [hset]
    refine (v1_gt_bound hnj (Mcode_pos γ (p j)) (h.inv j) x
      (exp (-(p j : ℝ) * b) * exp (-(p j) * (Irate α r + ε'))) (G j) fun ω hω => ?_).trans
      (add_le_add (exp_le_exp.2 ?_) le_rfl)
    · -- the conditional probability on the good event
      set S := {R : Mat (p j) 1 | |sqn (Xc ω * R) / n j - r| ≤ ε'}
      have hSm : MeasurableSet S :=
        measurableSet_le ((((measurable_sqn'.comp measurable_Xc_mul_joint').comp
          (measurable_const.prodMk measurable_id)).div_const _).sub_const _).abs measurable_const
      have hY : Measurable (fun R : Mat (p j) 1 => Xc ω * R) :=
        measurable_Xc_mul_joint'.comp (measurable_const.prodMk measurable_id)
      have hint : Integrable (fun R => rotPsi (ν j) (x * n j) (Xc ω * R)) (shellUnif (p j)) := by
        refine Integrable.of_bound (rotPsi_aemeasurable hnj (h.inv j) hY _).aestronglyMeasurable 1
          (ae_of_all _ fun R => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (rotPsi_nonneg _ _)]; exact rotPsi_le_one _ _
      have hpt : ∀ R, S.indicator (fun _ => psiN (ν j) x' r) R ≤ rotPsi (ν j) (x * n j) (Xc ω * R) := by
        intro R
        by_cases hR : R ∈ S
        · rw [Set.indicator_of_mem hR, rotPsi_eq_psiN hnj (h.inv j)]
          have hs0 : 0 ≤ sqn (Xc ω * R) / n j := div_nonneg (frob_self_nonneg _) hn0.le
          have hsq : |√r - √(sqn (Xc ω * R) / n j)| ≤ x - x' := by
            rw [abs_sub_comm]
            refine (sqrt_sub_le_of_abs_le hs0 hr0 hR).trans ?_
            rw [div_le_iff₀ (Real.sqrt_pos.2 hr0)]
            calc ε' ≤ √r * (x - x') := min_le_right _ _
              _ = (x - x') * √r := mul_comm _ _
          calc psiN (ν j) x' r ≤ psiN (ν j) (x - |√r - √(sqn (Xc ω * R) / n j)|) r :=
                psiN_mono _ _ _ (by linarith) (Nat.cast_nonneg _)
            _ ≤ _ := psiN_lip hnj (h.inv j) x hr0.le hs0
        · rw [Set.indicator_of_notMem hR]; exact rotPsi_nonneg _ _
      calc exp (-(p j : ℝ) * b) * exp (-(p j) * (Irate α r + ε'))
          ≤ psiN (ν j) x' r * (shellUnif (p j)).real S := mul_le_mul hψj hω (exp_pos _).le (psiN_nonneg _ _)
        _ = ∫ R, S.indicator (fun _ => psiN (ν j) x' r) R ∂shellUnif (p j) := by
            rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
        _ ≤ _ := integral_mono ((integrable_const _).indicator hSm) hint hpt
    · have hM0 : (0 : ℝ) ≤ Mcode γ (p j) := Nat.cast_nonneg _
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hM0)
      rw [← Real.exp_add]
      refine exp_le_exp.2 ?_
      have hp0 : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
      have : ε' ≤ ε := min_le_left _ _
      have : (p j : ℝ) * ε' ≤ p j * ε := mul_le_mul_of_nonneg_left this hp0
      have e : -(p j : ℝ) * b + -(p j) * (Irate α r + ε') = -(p j) * (b + Irate α r) - p j * ε' := by ring
      rw [e]
      have : b + Irate α r = γ - 3 * ε := by rw [hε]; ring
      rw [this]; nlinarith
  have hlim := (exp_neg_M_tendsto hs.tend (show γ - ε < γ by linarith)).add hGc
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) hbound

/-- **`prop:remclass`(ii), lower bound**, given `x' > x` with `γ < J⁻(x', 1)`. -/
lemma remclass_lower_v0 (h : RemClass α γ Cf n p ν) {x x' : ℝ} (hxx : x < x')
    (hJ : (γ : EReal) < Jm p ν x' 1) :
    ProbTo0 (remμ γ n p ν) fun j => {y | RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ) ≤ x} := by
  have hα0 : 0 < α := by linarith [h.hα]
  have hs := h.sizes
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hJ
  have hb1' : γ < b := EReal.coe_lt_coe_iff.1 hb1
  set G : ∀ j, Set (Noise (n j) (p j) 1 → ℝ) := fun j => {ω | |sqn (hc ω) / n j - 1| ≤ x' - x}
  have hGc : ∀ j, (G j)ᶜ = {ω | x' - x < |sqn (hc ω) / n j - 1|} := fun j => by
    ext ω; simp [G]
  have hψ := psi_le_of_lt_Jm hs.tend hb2
  have hbound : ∀ᶠ j in atTop, (remμ γ n p ν j).real
      {y | RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ) ≤ x} ≤
        2 * exp (-((p j : ℝ) * (b - γ))) + (gam (n j) (p j) 1).real {ω | x' - x < |sqn (hc ω) / n j - 1|} := by
    filter_upwards [hψ] with j hψj
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have := (h.inv j).prob
    have hset : {y : RotModel.Ω (n j) (p j) 1 (Mcode γ (p j)) |
          RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ) ≤ x} =
        {y | RotModel.v0 (Mcode_pos γ (p j)) one1 y ≤ x * n j} := by
      ext y; simp only [Set.mem_ofPred_eq, div_le_iff₀ hn0]
    rw [hset, ← hGc]
    refine (v0_le_bound hnj hpj (Mcode_pos γ (p j)) (h.inv j) x (exp (-(p j : ℝ) * b)) (exp_pos _).le (G j)
      fun ω hω => ?_).trans
      (add_le_add ?_ le_rfl)
    · have hs0 : 0 ≤ sqn (hc ω) / n j := div_nonneg (frob_self_nonneg _) hn0.le
      have hsq : |√(sqn (hc ω) / n j) - √1| ≤ x' - x := by
        have := sqrt_sub_le_of_abs_le hs0 one_pos hω
        simpa using this
      calc psiN (ν j) x (sqn (hc ω) / n j) ≤ psiN (ν j) (x' - |√(sqn (hc ω) / n j) - √1|) (sqn (hc ω) / n j) :=
            psiN_mono _ _ _ (by linarith) (Nat.cast_nonneg _)
        _ ≤ psiN (ν j) x' 1 := psiN_lip hnj (h.inv j) x' hs0 zero_le_one
        _ ≤ _ := hψj
    · calc (Mcode γ (p j) : ℝ) * exp (-(p j : ℝ) * b) ≤ 2 * exp (γ * p j) * exp (-(p j : ℝ) * b) :=
            mul_le_mul_of_nonneg_right (Mcode_le γ h.hγ.le _) (exp_pos _).le
        _ = 2 * exp (-((p j : ℝ) * (b - γ))) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hlim := ((exp_neg_tendsto_zero hs.tend (sub_pos.2 hb1')).const_mul 2).add
    (cheb_tendsto hα0 hs (sub_pos.2 hxx))
  rw [mul_zero, add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) hbound

/-- **`prop:remclass`(ii), upper bound**, given `x' < x` with `J⁺(x', 1) < γ`. -/
lemma remclass_upper_v0 (h : RemClass α γ Cf n p ν) {x x' : ℝ} (hxx : x' < x)
    (hJ : Jp p ν x' 1 < (γ : EReal)) :
    ProbTo0 (remμ γ n p ν) fun j => {y | x < RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ)} := by
  have hα0 : 0 < α := by linarith [h.hα]
  have hs := h.sizes
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hJ
  have hb2' : b < γ := EReal.coe_lt_coe_iff.1 hb2
  set G : ∀ j, Set (Noise (n j) (p j) 1 → ℝ) := fun j => {ω | |sqn (hc ω) / n j - 1| ≤ x - x'}
  have hGc : ∀ j, (G j)ᶜ = {ω | x - x' < |sqn (hc ω) / n j - 1|} := fun j => by
    ext ω; simp [G]
  have hψ := psi_ge_of_Jp_lt hs.tend hb1
  have hbound : ∀ᶠ j in atTop, (remμ γ n p ν j).real
      {y | x < RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ)} ≤
        exp (-((Mcode γ (p j) : ℝ) * exp (-(p j : ℝ) * b))) +
          (gam (n j) (p j) 1).real {ω | x - x' < |sqn (hc ω) / n j - 1|} := by
    filter_upwards [hψ] with j hψj
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have := (h.inv j).prob
    have hset : {y : RotModel.Ω (n j) (p j) 1 (Mcode γ (p j)) |
          x < RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ)} =
        {y | x * n j < RotModel.v0 (Mcode_pos γ (p j)) one1 y} := by
      ext y; simp only [Set.mem_ofPred_eq, lt_div_iff₀ hn0]
    rw [hset, ← hGc]
    refine v0_gt_bound hnj (Mcode_pos γ (p j)) (h.inv j) x (exp (-(p j : ℝ) * b)) (G j) fun ω hω => ?_
    have hs0 : 0 ≤ sqn (hc ω) / n j := div_nonneg (frob_self_nonneg _) hn0.le
    have hsq : |√1 - √(sqn (hc ω) / n j)| ≤ x - x' := by
      rw [abs_sub_comm]
      have := sqrt_sub_le_of_abs_le hs0 one_pos hω
      simpa using this
    calc exp (-(p j : ℝ) * b) ≤ psiN (ν j) x' 1 := hψj
      _ ≤ psiN (ν j) (x - |√1 - √(sqn (hc ω) / n j)|) 1 := psiN_mono _ _ _ (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := psiN_lip hnj (h.inv j) x zero_le_one hs0
  have hlim := (exp_neg_M_tendsto hs.tend hb2').add (cheb_tendsto hα0 hs (sub_pos.2 hxx))
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) hbound

end UpperV1

/-! ### The threshold sets are non-empty -/

section Thresholds

variable {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma sqn_smul_theta0 {N : ℕ} (hN : 0 < N) (c : ℝ) : sqn (c • theta0 N) = c ^ 2 := by
  have h1 := sqn_theta0 hN
  simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  calc ∑ i, ∑ j, c * theta0 N i j * (c * theta0 N i j) = c ^ 2 * ∑ i, ∑ j, theta0 N i j * theta0 N i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = c ^ 2 := by rw [h1, mul_one]

lemma abs_Phi_theta0 {N : ℕ} (hN : 0 < N) {μ : Measure (Mat N 1 → ℝ)} (hμ : InvLaw N 1 one1 Cf μ) {r : ℝ}
    (hr : 0 ≤ r) : ∀ᵐ Φ ∂μ, |Φ (√(r * N) • theta0 N)| ≤ (√r + Cf) * N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  filter_upwards [hμ.form] with Φ hΦ
  have h := (rotinv_lip_of_form hN hΦ).2.2 (√(r * N) • theta0 N)
  have htr : trace (one1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [one1]
  rw [htr, mul_one, sqn_smul_theta0 hN, Real.sqrt_sq (Real.sqrt_nonneg _)] at h
  have e : √(r * N) = √r * √(N : ℝ) := Real.sqrt_mul hr _
  calc _ ≤ √(N : ℝ) * √(r * N) + Cf * N := h
    _ = √(N : ℝ) * (√r * √(N : ℝ)) + Cf * N := by rw [e]
    _ = (√r + Cf) * N := by rw [mul_comm √r, ← mul_assoc, Real.mul_self_sqrt hN0.le]; ring

lemma psiN_eq_zero {N : ℕ} (hN : 0 < N) {μ : Measure (Mat N 1 → ℝ)} (hμ : InvLaw N 1 one1 Cf μ) {x r : ℝ}
    (hr : 0 ≤ r) (hx : x < -√r - Cf) : psiN μ x r = 0 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  simp only [psiN, Measure.real]
  rw [ENNReal.toReal_eq_zero_iff]; left
  have hae : ∀ᵐ Φ ∂μ, ¬ Φ (√(r * N) • theta0 N) ≤ x * N := by
    filter_upwards [abs_Phi_theta0 hN hμ hr] with Φ hΦ
    have := (abs_le.1 hΦ).1
    push_neg; nlinarith
  have := ae_iff.1 hae
  simpa using this

lemma psiN_eq_one {N : ℕ} (hN : 0 < N) {μ : Measure (Mat N 1 → ℝ)} (hμ : InvLaw N 1 one1 Cf μ) {x r : ℝ}
    (hr : 0 ≤ r) (hx : √r + Cf ≤ x) : psiN μ x r = 1 := by
  have := hμ.prob
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hm : MeasurableSet {Φ : Mat N 1 → ℝ | Φ (√(r * N) • theta0 N) ≤ x * N} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have hae : ∀ᵐ Φ ∂μ, Φ ∈ {Φ : Mat N 1 → ℝ | Φ (√(r * N) • theta0 N) ≤ x * N} := by
    filter_upwards [abs_Phi_theta0 hN hμ hr] with Φ hΦ
    have := (abs_le.1 hΦ).2
    show Φ (√(r * N) • theta0 N) ≤ x * N
    nlinarith
  have h1 : μ {Φ : Mat N 1 → ℝ | Φ (√(r * N) • theta0 N) ≤ x * N} = 1 := by
    rw [← prob_compl_eq_zero_iff hm]
    exact ae_iff.1 hae
  simp only [psiN, Measure.real, h1, ENNReal.toReal_one]

lemma Jm_eq_top (hs : Sizes α n p) (hν : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)) {x r : ℝ} (hr : 0 ≤ r)
    (hx : x < -√r - Cf) : Jm p ν x r = ⊤ := by
  have : (fun j => negLogRate (psiN (ν j) x r) (p j)) = fun _ => ⊤ := by
    funext j; simp [negLogRate, psiN_eq_zero (hs.pos j).1 (hν j) hr hx]
  simp only [Jm, this, liminf_const]

lemma Jp_eq_zero (hs : Sizes α n p) (hν : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)) {x r : ℝ} (hr : 0 ≤ r)
    (hx : √r + Cf ≤ x) : Jp p ν x r = 0 := by
  have : (fun j => negLogRate (psiN (ν j) x r) (p j)) = fun _ => 0 := by
    funext j; simp [negLogRate, psiN_eq_one (hs.pos j).1 (hν j) hr hx]
  simp only [Jp, this, limsup_const]

lemma Jm_nonneg (hν : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)) (x r : ℝ) : 0 ≤ Jm p ν x r := by
  refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun j => ?_)
  have := (hν j).prob
  exact negLogRate_nonneg (psiN_le_one x r)

lemma one_mem_window (hα : 1 < α) : (1 : ℝ) ∈ window α := by
  have h0 : 0 < α ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  exact ⟨by linarith, by linarith⟩

lemma Cf_nonneg (hs : Sizes α n p) (hν : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)) : 0 ≤ Cf := by
  have := (hν 0).prob
  obtain ⟨Φ, S, -, -, fL, hfL, -⟩ := (hν 0).form.exists
  have hn0 : (0 : ℝ) < n 0 := Nat.cast_pos.2 (hs.pos 0).1
  have := (abs_nonneg (fL 0)).trans (hfL 0)
  nlinarith

lemma S00m_nonempty (h : RemClass α γ Cf n p ν) : {x | (γ : EReal) < Jm p ν x 1}.Nonempty :=
  ⟨-Cf - 2, by
    show (γ : EReal) < Jm p ν (-Cf - 2) 1
    rw [Jm_eq_top h.sizes h.inv zero_le_one (by simp; linarith)]; exact EReal.coe_lt_top _⟩

lemma S00_nonempty (h : RemClass α γ Cf n p ν) : {x | Jp p ν x 1 < (γ : EReal)}.Nonempty :=
  ⟨1 + Cf, by
    show Jp p ν (1 + Cf) 1 < (γ : EReal)
    rw [Jp_eq_zero h.sizes h.inv zero_le_one (by simp)]; exact EReal.coe_pos.2 h.hγ⟩

lemma SW_nonempty (h : RemClass α γ Cf n p ν) : {x | LamPW α p ν x < (γ : EReal)}.Nonempty := by
  refine ⟨1 + Cf, ?_⟩
  show LamPW α p ν (1 + Cf) < (γ : EReal)
  have h1 : LamPW α p ν (1 + Cf) ≤ ((Irate α 1 : ℝ) : EReal) + Jp p ν (1 + Cf) 1 :=
    iInf₂_le (f := fun r (_ : r ∈ window α) => ((Irate α r : ℝ) : EReal) + Jp p ν (1 + Cf) r) 1
      (one_mem_window h.hα)
  rw [Jp_eq_zero h.sizes h.inv zero_le_one (by simp)] at h1
  have hI : Irate α 1 = 0 := by simp [Irate]
  rw [hI] at h1
  simp only [EReal.coe_zero, add_zero] at h1
  exact h1.trans_lt (EReal.coe_pos.2 h.hγ)

lemma SFM_nonempty (h : RemClass α γ Cf n p ν) : {x | (γ : EReal) < LamM α p ν x}.Nonempty := by
  have hα0 : 0 < α := by linarith [h.hα]
  set R := 2 * (2 * (|γ| + 1) / α + 1) with hR
  have hR0 : 0 < R := by positivity
  refine ⟨-√R - Cf - 1, ?_⟩
  show (γ : EReal) < LamM α p ν (-√R - Cf - 1)
  have hle : ((γ + 1 : ℝ) : EReal) ≤ LamM α p ν (-√R - Cf - 1) := by
    refine le_iInf₂ fun r hr => ?_
    have hr0 : 0 < r := hr
    rcases lt_or_ge r R with hrR | hrR
    · rw [Jm_eq_top h.sizes h.inv hr0.le (by have := Real.sqrt_lt_sqrt hr0.le hrR; linarith)]
      rw [EReal.coe_add_top]; exact le_top
    · have hI : γ + 1 ≤ Irate α r := by
        rw [Irate_eq_phiR]
        have h1 := phiR_ge r hr0
        have h2 : α / 2 * (R / 2 - 1) ≤ α / 2 * phiR r :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h3 : α / 2 * (R / 2 - 1) = |γ| + 1 := by rw [hR]; field_simp; ring
        linarith [le_abs_self γ]
      calc ((γ + 1 : ℝ) : EReal) ≤ ((Irate α r : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hI
        _ ≤ ((Irate α r : ℝ) : EReal) + Jm p ν (-√R - Cf - 1) r :=
            le_add_of_nonneg_right (Jm_nonneg h.inv _ _)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hle

lemma exists_mem_gt_of_lt_sSup {S : Set ℝ} (hne : S.Nonempty) {x : ℝ} (h : x < sSup S) : ∃ y ∈ S, x < y := by
  by_cases hb : BddAbove S
  · exact exists_lt_of_lt_csSup hne h
  · obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 hb x
    exact ⟨y, hy, hxy⟩

lemma exists_mem_lt_of_sInf_lt {S : Set ℝ} (hne : S.Nonempty) {x : ℝ} (h : sInf S < x) : ∃ y ∈ S, y < x := by
  by_cases hb : BddBelow S
  · exact exists_lt_of_csInf_lt hne h
  · obtain ⟨y, hy, hxy⟩ := not_bddBelow_iff.1 hb x
    exact ⟨y, hy, hxy⟩

end Thresholds

/-! ### Uniform integrability -/

section UI

/-- Convergence in probability plus a dominating function with bounded second moments gives `L¹`. -/
lemma convL1_of_dom {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)] {Y U : ∀ j, Ω j → ℝ} {c C2 : ℝ} (hP : ConvProb P Y c)
    (hY : ∀ j, Integrable (Y j) (P j)) (hU : ∀ j, Integrable (U j) (P j))
    (hU2 : ∀ j, Integrable (fun ω => U j ω ^ 2) (P j)) (hdom : ∀ j, ∀ᵐ ω ∂P j, |Y j ω| ≤ U j ω)
    (hbd : ∀ᶠ j in atTop, ∫ ω, U j ω ^ 2 ∂P j ≤ C2) : ConvL1 P Y c := by
  rw [ConvL1, Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 4
  have hη : 0 < η := by positivity
  set C2' := max C2 0
  set t := η / (C2' + c ^ 2 + 1)
  have hden : 0 < C2' + c ^ 2 + 1 := by positivity
  have ht : 0 < t := div_pos hη hden
  have ht_le : (t / 2) * (2 * (C2' + |c| ^ 2)) ≤ η := by
    rw [sq_abs]
    have : t * (C2' + c ^ 2 + 1) = η := by simp only [t]; field_simp
    have hC : 0 ≤ C2' + c ^ 2 := by positivity
    nlinarith
  have hA := (hP η hη).eventually (gt_mem_nhds (show (0 : ℝ) < 2 * t * η by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hA.and hbd)
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨hAj, hbdj⟩ := hN j hj
  have hnull : NullMeasurableSet {ω | η < |Y j ω - c|} (P j) :=
    ((hY j).aemeasurable.sub_const c).abs.nullMeasurable measurableSet_Ioi
  have hYc : Integrable (fun ω => |Y j ω - c|) (P j) := ((hY j).sub (integrable_const c)).abs
  have hAc : ∀ᵐ ω ∂((P j).restrict {ω | η < |Y j ω - c|}ᶜ), |Y j ω - c| ≤ η := by
    rw [ae_restrict_iff'₀ hnull.compl]
    exact Eventually.of_forall fun ω hω => le_of_not_gt hω
  have hAin : ∀ᵐ ω ∂((P j).restrict {ω | η < |Y j ω - c|}), |Y j ω - c| ≤ U j ω + |c| := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hdom j] with ω hω
    exact (abs_sub _ _).trans (by linarith)
  have hint := rotinv_tail_upper (m := P j) (Y := fun ω => |Y j ω - c|) (U := U j) hη (abs_nonneg c)
    (le_max_right C2 0) ht hnull hYc (hU j) (hU2 j) (hbdj.trans (le_max_left _ _)) hAc hAin hAj ht_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  have hηε : η = ε / 4 := rfl
  have : ∫ ω, |Y j ω - c| ∂(P j) ≤ 3 * η := hint
  linarith

end UI

/-! ### A dominating function for `V₁` (log-sum-exp) -/

section DomV1

variable {N P M : ℕ} {Cf : ℝ} {ν : Measure (Mat N 1 → ℝ)}

/-- `E e^{|XR|²/4} = 2^{N/2}` (written `(1/2)^{−N/2}`) for `R` on the shell. -/
lemma mgf_XcR (hN : 0 < N) (hP : 0 < P) {R : Mat P 1} (hR : R ∈ shell P one1 (m := P)) :
    ∫ ω, exp (sqn (Xc ω * R) / 4) ∂(gam N P 1) = (1 / 2 : ℝ) ^ (-(N : ℝ) / 2) := by
  have h := pair_mgf (n := N) hN hP hR hR (u := -(1 / 4)) (by norm_num)
  have hf : frob R R / P = 1 := by
    have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 hP
    rw [show frob R R = sqn R from rfl, (mem_shell_one1_iff R).1 hR, div_self hP0.ne']
  rw [hf] at h
  have e1 : ∀ ω : Noise N P 1 → ℝ, exp (-(-(1 / 4 : ℝ) / 2) * (sqn (Xc ω * R) + sqn (Xc ω * R))) =
      exp (sqn (Xc ω * R) / 4) := fun ω => by ring_nf
  simp_rw [e1] at h
  rw [h]; norm_num

/-- The largest squared field over the code. -/
def Smax (hM : 0 < M) (y : RotModel.Ω N P 1 M) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun i => sqn (Xc y.1 * y.2.1 i)

lemma measurable_sqn_coord (i : Fin M) :
    Measurable (fun y : RotModel.Ω N P 1 M => sqn (Xc y.1 * y.2.1 i)) := by
  have h1 : Measurable (fun y : RotModel.Ω N P 1 M => (y.1, y.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have h2 : Measurable (fun q : (Noise N P 1 → ℝ) × Mat P 1 => sqn (Xc q.1 * q.2)) :=
    continuous_sqn.measurable.comp measurable_Xc_mul_joint'
  have h3 := h2.comp h1
  exact h3

lemma measurable_Smax (hM : 0 < M) : Measurable (Smax (N := N) (P := P) hM) := by
  have h := Finset.measurable_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
    (f := fun i (y : RotModel.Ω N P 1 M) => sqn (Xc y.1 * y.2.1 i)) fun i _ => measurable_sqn_coord i
  have e : Smax (N := N) (P := P) hM = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      (fun i (y : RotModel.Ω N P 1 M) => sqn (Xc y.1 * y.2.1 i)) := by
    funext y; simp [Smax, Finset.sup'_apply]
  rw [e]; exact h

lemma Smax_nonneg (hM : 0 < M) (y : RotModel.Ω N P 1 M) : 0 ≤ Smax hM y :=
  (frob_self_nonneg _).trans (Finset.le_sup' (fun i => sqn (Xc y.1 * y.2.1 i)) (Finset.mem_univ ⟨0, hM⟩))

/-- **Log-sum-exp bound**: `E max_i |XR_i|² ≤ 4 (log M + (N/2) log 2)`. -/
lemma integral_Smax_le (hN : 0 < N) (hP : 0 < P) (hM : 0 < M) [IsProbabilityMeasure ν] :
    Integrable (Smax (N := N) (P := P) hM) (RotModel.μ (M := M) (shellUnif P) ν) ∧
    ∫ y, Smax hM y ∂(RotModel.μ (M := M) (shellUnif P) ν) ≤ 4 * (log M + N / 2 * log 2) := by
  have := isProbabilityMeasure_shellUnif P
  set μM := RotModel.μ (M := M) (shellUnif P) ν
  have : IsProbabilityMeasure μM := by unfold μM RotModel.μ; infer_instance
  set V : ℝ := (1 / 2 : ℝ) ^ (-(N : ℝ) / 2) with hV
  have hV0 : 0 < V := Real.rpow_pos_of_pos (by norm_num) _
  -- one term
  set f : (Noise N P 1 → ℝ) × Mat P 1 → ℝ := fun q => exp (sqn (Xc q.1 * q.2) / 4)
  have hfm : Measurable f := Real.measurable_exp.comp
    ((measurable_sqn'.comp measurable_Xc_mul_joint').div_const _)
  have hsec : ∀ᵐ R ∂shellUnif P, Integrable (fun ω => f (ω, R)) (gam N P 1) ∧
      ∫ ω, f (ω, R) ∂(gam N P 1) = V := by
    filter_upwards [ae_shell_unif hP] with R hR
    have h := mgf_XcR (N := N) hN hP hR
    exact ⟨integrable_of_integral_ne_zero (by rw [h]; exact hV0.ne'), h⟩
  have hf_int : Integrable f ((gam N P 1).prod (shellUnif P)) := by
    rw [integrable_prod_iff' hfm.aestronglyMeasurable]
    refine ⟨hsec.mono fun R hR => hR.1, ?_⟩
    refine (integrable_const V).congr ?_
    filter_upwards [hsec] with R hR
    have e : ∀ ω, ‖f (ω, R)‖ = f (ω, R) := fun ω => by
      simp only [f, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    simp_rw [e]; exact hR.2.symm
  have hf_eq : ∫ q, f q ∂((gam N P 1).prod (shellUnif P)) = V := by
    rw [integral_prod_symm _ hf_int, integral_congr_ae (hsec.mono fun R hR => hR.2)]
    simp
  have hmp : ∀ i : Fin M, MeasurePreserving (fun y : RotModel.Ω N P 1 M => (y.1, y.2.1 i)) μM
      ((gam N P 1).prod (shellUnif P)) := fun i =>
    (MeasurePreserving.id (gam N P 1)).prod
      ((measurePreserving_eval (fun _ : Fin M => shellUnif P) i).comp MeasureTheory.measurePreserving_fst)
  have hterm_int : ∀ i : Fin M, Integrable (fun y : RotModel.Ω N P 1 M => f (y.1, y.2.1 i)) μM := fun i =>
    (hmp i).integrable_comp hfm.aestronglyMeasurable |>.2 hf_int
  have hterm_eq : ∀ i : Fin M, ∫ y, f (y.1, y.2.1 i) ∂μM = V := fun i => by
    rw [integral_comp_mp' (hmp i) hfm.aestronglyMeasurable, hf_eq]
  -- the sum
  set S : RotModel.Ω N P 1 M → ℝ := fun y => ∑ i, f (y.1, y.2.1 i)
  have hS_int : Integrable S μM := integrable_finsetSum _ fun i _ => hterm_int i
  have hS_eq : ∫ y, S y ∂μM = M * V := by
    simp only [S]; rw [integral_finsetSum _ fun i _ => hterm_int i]; simp [hterm_eq]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hS1 : ∀ y, 1 ≤ S y := fun y => by
    have : ∀ i, 1 ≤ f (y.1, y.2.1 i) := fun i => Real.one_le_exp (div_nonneg (frob_self_nonneg _) (by norm_num))
    calc (1 : ℝ) ≤ M := hM1
      _ = ∑ _i : Fin M, (1 : ℝ) := by simp
      _ ≤ S y := Finset.sum_le_sum fun i _ => this i
  set K := (M : ℝ) * V
  have hK : 0 < K := mul_pos (by linarith) hV0
  -- pointwise bounds
  have hpt : ∀ y, Smax hM y ≤ 4 * (S y / K + log K - 1) := by
    intro y
    have h1 : Smax hM y ≤ 4 * log (S y) := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have : f (y.1, y.2.1 i) ≤ S y :=
        Finset.single_le_sum (f := fun i => f (y.1, y.2.1 i)) (fun i _ => (exp_pos _).le) (Finset.mem_univ i)
      have h2 := Real.log_le_log (exp_pos _) this
      simp only [f, Real.log_exp] at h2
      linarith
    have h2 : log (S y / K) ≤ S y / K - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith [hS1 y]) hK)
    rw [Real.log_div (by linarith [hS1 y]) hK.ne'] at h2
    linarith
  have hS_int' : Integrable (fun y => 4 * (S y / K + log K - 1)) μM :=
    ((hS_int.div_const K).add (integrable_const (log K - 1))).const_mul 4 |>.congr
      (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
  have hSmax_int : Integrable (Smax (N := N) (P := P) hM) μM :=
    hS_int'.mono' (measurable_Smax hM).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Smax_nonneg hM y)]; exact hpt y)
  refine ⟨hSmax_int, ?_⟩
  calc ∫ y, Smax hM y ∂μM ≤ ∫ y, 4 * (S y / K + log K - 1) ∂μM := integral_mono hSmax_int hS_int' hpt
    _ = 4 * log K := by
        have e1 : (fun y => 4 * (S y / K + log K - 1)) = fun y => 4 * (S y / K + (log K - 1)) := by
          funext y; ring
        rw [e1, integral_const_mul, integral_add (hS_int.div_const K) (integrable_const _), integral_div, hS_eq]
        simp only [integral_const, probReal_univ, one_smul]
        rw [div_self hK.ne']; ring
    _ = 4 * (log M + N / 2 * log 2) := by
        rw [Real.log_mul (by linarith) hV0.ne', hV, Real.log_rpow (by norm_num)]
        rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; ring

end DomV1

section DomV1'

variable {N P M : ℕ} {Cf : ℝ} {ν : Measure (Mat N 1 → ℝ)}

lemma trace_one1 : trace (one1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [one1]

/-- **A dominating function for `V₁/N`** with an explicit second-moment bound. -/
lemma v1_dom (hN : 0 < N) (hP : 0 < P) (hM : 0 < M) (hν : InvLaw N 1 one1 Cf ν) (hCf : 0 ≤ Cf) :
    ∃ U : RotModel.Ω N P 1 M → ℝ, Integrable U (RotModel.μ (M := M) (shellUnif P) ν) ∧
      Integrable (fun y => U y ^ 2) (RotModel.μ (M := M) (shellUnif P) ν) ∧
      (∀ᵐ y ∂(RotModel.μ (M := M) (shellUnif P) ν), |RotModel.v1 hM y / N| ≤ U y) ∧
      ∫ y, U y ^ 2 ∂(RotModel.μ (M := M) (shellUnif P) ν) ≤
        3 * (2 * (1 + Cf ^ 2) + 4 * (log M + N / 2 * log 2) / N + Cf ^ 2) := by
  have := isProbabilityMeasure_shellUnif P
  have := hν.prob
  set μM := RotModel.μ (M := M) (shellUnif P) ν
  have : IsProbabilityMeasure μM := by unfold μM RotModel.μ; infer_instance
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨-, -, -, hv1_int, -, -, hU1_int, hU1sq_int, -, hv1_le, -, hU1_bd⟩ :=
    rotinv_v0_v1_integrable_and_bounds hN hP hM (QR := one1) (Bh := one1) (by simp [one1])
      (shellUnif P) (ae_shell_unif hP) ν hν
  simp only [trace_one1, Real.sqrt_one, one_mul, mul_one] at hU1_int hU1sq_int hv1_le hU1_bd
  obtain ⟨hSm_int, hSm_le⟩ := integral_Smax_le (ν := ν) hN hP hM
  set U1 : RotModel.Ω N P 1 M → ℝ := fun y => √(sqn (Xc y.1 * y.2.1 ⟨0, hM⟩) / N) + Cf
  set W : RotModel.Ω N P 1 M → ℝ := fun y => √(Smax hM y / N)
  have hWm : Measurable W := Real.continuous_sqrt.measurable.comp ((measurable_Smax hM).div_const _)
  have hW_int : Integrable W μM := by
    refine ((hSm_int.div_const (N : ℝ)).add (integrable_const 1)).mono' hWm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h0 : 0 ≤ Smax hM y / N := div_nonneg (Smax_nonneg hM y) hN0.le
    have := Real.sqrt_le_sqrt (show Smax hM y / N ≤ (Smax hM y / N + 1) ^ 2 by nlinarith)
    rw [Real.sqrt_sq (by linarith)] at this
    simpa using this
  have hU1_nn : ∀ y, 0 ≤ U1 y := fun y => add_nonneg (Real.sqrt_nonneg _) hCf
  -- the lower bound on `V₁`
  have hform : ∀ᵐ y ∂μM, ∀ i : Fin M, ∃ S ⊆ shell N one1 (m := N), S.Nonempty ∧ ∃ fL : Mat N 1 → ℝ,
      (∀ L, |fL L| ≤ Cf * N) ∧ ∀ z, y.2.2 i z = sSup ((fun L => trace (Lᵀ * z) + fL L) '' S) := by
    rw [ae_all_iff]
    intro i
    have hmp : MeasurePreserving (fun y : RotModel.Ω N P 1 M => y.2.2 i) μM ν :=
      (measurePreserving_eval (fun _ : Fin M => ν) i).comp
        (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd)
    exact hmp.quasiMeasurePreserving.ae hν.form
  have hlow : ∀ᵐ y ∂μM, -(W y + Cf) ≤ RotModel.v1 hM y / N := by
    filter_upwards [hform] with y hy
    rw [le_div_iff₀ hN0]
    refine Finset.le_inf' _ _ fun i _ => ?_
    have h1 := (rotinv_lip_of_form hN (hy i)).2.2 (Xc y.1 * y.2.1 i)
    rw [trace_one1, mul_one] at h1
    have h2 : sqn (Xc y.1 * y.2.1 i) ≤ Smax hM y :=
      Finset.le_sup' (fun i => sqn (Xc y.1 * y.2.1 i)) (Finset.mem_univ i)
    have h3 : √(sqn (Xc y.1 * y.2.1 i)) ≤ √(Smax hM y) := Real.sqrt_le_sqrt h2
    have h4 : √(N : ℝ) * √(Smax hM y) = W y * N := by
      simp only [W]
      rw [Real.sqrt_div (Smax_nonneg hM y)]
      field_simp
      rw [Real.sq_sqrt hN0.le]; ring
    have h5 : √(N : ℝ) * √(sqn (Xc y.1 * y.2.1 i)) ≤ √(N : ℝ) * √(Smax hM y) :=
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    have := (abs_le.1 h1).1
    nlinarith
  refine ⟨fun y => U1 y + W y + Cf, ?_, ?_, ?_, ?_⟩
  · exact (hU1_int.add hW_int).add (integrable_const _)
  · refine (((hU1sq_int.add (hSm_int.div_const (N : ℝ))).add (integrable_const (Cf ^ 2))).const_mul 3).mono'
      ((((hU1_int.add hW_int).add (integrable_const Cf)).aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun y => ?_)
    have hW2 : W y ^ 2 = Smax hM y / N := Real.sq_sqrt (div_nonneg (Smax_nonneg hM y) hN0.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (U1 y - W y), sq_nonneg (U1 y - Cf), sq_nonneg (W y - Cf)]
  · filter_upwards [hlow, hv1_le] with y h1 h2
    have hW0 : 0 ≤ W y := Real.sqrt_nonneg _
    rw [abs_le]; constructor
    · linarith [hU1_nn y]
    · simp only [U1] at h2 ⊢; linarith
  · have hpt : ∀ y, (U1 y + W y + Cf) ^ 2 ≤ 3 * (U1 y ^ 2 + Smax hM y / N + Cf ^ 2) := by
      intro y
      have hW2 : W y ^ 2 = Smax hM y / N := Real.sq_sqrt (div_nonneg (Smax_nonneg hM y) hN0.le)
      nlinarith [sq_nonneg (U1 y - W y), sq_nonneg (U1 y - Cf), sq_nonneg (W y - Cf)]
    have hint3 : Integrable (fun y => 3 * (U1 y ^ 2 + Smax hM y / N + Cf ^ 2)) μM :=
      ((hU1sq_int.add (hSm_int.div_const (N : ℝ))).add (integrable_const (Cf ^ 2))).const_mul 3
    have hsqint : Integrable (fun y => (U1 y + W y + Cf) ^ 2) μM :=
      hint3.mono' ((((hU1_int.add hW_int).add (integrable_const Cf)).aestronglyMeasurable).pow 2)
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt y)
    calc ∫ y, (U1 y + W y + Cf) ^ 2 ∂μM ≤ ∫ y, 3 * (U1 y ^ 2 + Smax hM y / N + Cf ^ 2) ∂μM :=
          integral_mono hsqint hint3 hpt
      _ = 3 * (∫ y, U1 y ^ 2 ∂μM + (∫ y, Smax hM y ∂μM) / N + Cf ^ 2) := by
          rw [integral_const_mul, integral_add (f := fun y => U1 y ^ 2 + Smax hM y / N)
            (hU1sq_int.add (hSm_int.div_const _)) (integrable_const _),
            integral_add (f := fun y => U1 y ^ 2) hU1sq_int (hSm_int.div_const _), integral_div]
          simp [μM]
      _ ≤ 3 * (2 * (1 + Cf ^ 2) + 4 * (log M + N / 2 * log 2) / N + Cf ^ 2) := by
          have h1 : (∫ y, Smax hM y ∂μM) / N ≤ 4 * (log M + N / 2 * log 2) / N :=
            div_le_div_of_nonneg_right hSm_le hN0.le
          have h2 : ∫ y, U1 y ^ 2 ∂μM ≤ 2 * (1 + Cf ^ 2) := hU1_bd
          linarith

end DomV1'

/-! ### `prop:remclass` -/

section Main

variable {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma convProb_of_tails {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    [∀ j, IsFiniteMeasure (P j)]
    {Y : ∀ j, Ω j → ℝ} {c : ℝ} (hlow : ∀ x < c, ProbTo0 P fun j => {y | Y j y ≤ x})
    (hup : ∀ x > c, ProbTo0 P fun j => {y | x < Y j y}) : ConvProb P Y c := by
  intro η hη
  have h := (hlow (c - η) (by linarith)).add (hup (c + η) (by linarith))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun j => measureReal_nonneg)
    fun j => ?_
  refine (measureReal_mono (s₂ := {y | Y j y ≤ c - η} ∪ {y | c + η < Y j y}) ?_ ?_).trans
    (measureReal_union_le _ _)
  · intro y (hy : η < |Y j y - c|)
    rcases lt_abs.1 hy with h1 | h1
    · exact Or.inr (show c + η < Y j y by linarith)
    · exact Or.inl (show Y j y ≤ c - η by linarith)
  · exact measure_union_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- **`prop:remclass`** (first-moment limit for random codes with invariant landscapes).
(i) `P(V₁ ≤ xn) → 0` for `x < x_FM` and `P(V₁ > xn) → 0` for `x > x_W`;
(ii) `P(V₀⁰ ≤ xn) → 0` for `x < x₀₀⁻` and `P(V₀⁰ > xn) → 0` for `x > x₀₀`;
if `x_FM = x_W` then `V₁/n → x_FM`, and if `x₀₀⁻ = x₀₀` then `V₀⁰/n → x₀₀`, in probability and in `L¹`. -/
theorem prop_remclass (h : RemClass α γ Cf n p ν) :
    let V1j := fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)
    let V0j := fun j y => RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ)
    (∀ x < xFM α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V1j j y ≤ x}) ∧
    (∀ x > xW α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V1j j y}) ∧
    (∀ x < x00m γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V0j j y ≤ x}) ∧
    (∀ x > x00 γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V0j j y}) ∧
    (xFM α γ p ν = xW α γ p ν →
      ConvProb (remμ γ n p ν) V1j (xFM α γ p ν) ∧ ConvL1 (remμ γ n p ν) V1j (xFM α γ p ν)) ∧
    (x00m γ p ν = x00 γ p ν →
      ConvProb (remμ γ n p ν) V0j (x00 γ p ν) ∧ ConvL1 (remμ γ n p ν) V0j (x00 γ p ν)) := by
  intro V1j V0j
  have hs := h.sizes
  have hα0 : 0 < α := by linarith [h.hα]
  have hCf := Cf_nonneg hs h.inv
  have hprob : ∀ j, IsProbabilityMeasure (remμ γ n p ν j) := fun j => by
    have := isProbabilityMeasure_shellUnif (p j)
    have := (h.inv j).prob
    unfold remμ RotModel.μ; infer_instance
  -- the four tails
  have h1 : ∀ x < xFM α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V1j j y ≤ x} := by
    intro x hx
    obtain ⟨x', hx'S, hxx'⟩ := exists_mem_gt_of_lt_sSup (SFM_nonempty h) hx
    obtain ⟨L, hL1, hL2⟩ := EReal.lt_iff_exists_real_btwn.1 (show (γ : EReal) < LamM α p ν x' from hx'S)
    exact remclass_lower_v1 h hxx' (EReal.coe_lt_coe_iff.1 hL1) hL2
  have h2 : ∀ x > xW α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V1j j y} := by
    intro x hx
    obtain ⟨x', hx'S, hx'x⟩ := exists_mem_lt_of_sInf_lt (SW_nonempty h) hx
    have hlt : LamPW α p ν x' < (γ : EReal) := hx'S
    unfold LamPW at hlt
    obtain ⟨r, hr⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hrW, hr'⟩ := iInf_lt_iff.1 hr
    exact remclass_upper_v1 h hx'x hrW hr'
  have h3 : ∀ x < x00m γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V0j j y ≤ x} := by
    intro x hx
    obtain ⟨x', hx'S, hxx'⟩ := exists_mem_gt_of_lt_sSup (S00m_nonempty h) hx
    exact remclass_lower_v0 h hxx' hx'S
  have h4 : ∀ x > x00 γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V0j j y} := by
    intro x hx
    obtain ⟨x', hx'S, hx'x⟩ := exists_mem_lt_of_sInf_lt (S00_nonempty h) hx
    exact remclass_upper_v0 h hx'x hx'S
  refine ⟨h1, h2, h3, h4, fun heq => ?_, fun heq => ?_⟩
  · -- `V₁`
    have hP : ConvProb (remμ γ n p ν) V1j (xFM α γ p ν) :=
      convProb_of_tails h1 fun x hx => h2 x (by rw [← heq]; exact hx)
    refine ⟨hP, ?_⟩
    choose U hU hU2 hdom hbd using fun j => v1_dom (M := Mcode γ (p j)) (hs.pos j).1 (hs.pos j).2
      (Mcode_pos γ (p j)) (h.inv j) hCf
    set C2 := 3 * (2 * (1 + Cf ^ 2) + (6 + 8 * γ / α) + Cf ^ 2)
    have hev : ∀ᶠ j in atTop, (p j : ℝ) / n j ≤ 2 / α := by
      have := hs.ratio.eventually (lt_mem_nhds (show α / 2 < α by linarith))
      filter_upwards [this] with j hj
      obtain ⟨hnj, hpj⟩ := hs.pos j
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
      have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
      rw [lt_div_iff₀ hp0] at hj
      rw [div_le_div_iff₀ hn0 hα0]; linarith
    refine convL1_of_dom (U := U) (C2 := C2) hP (fun j => (v1_integrable (hs.pos j).1 (hs.pos j).2
      (Mcode_pos γ (p j)) (h.inv j)).div_const _) hU hU2 hdom ?_
    filter_upwards [hev] with j hj
    refine (hbd j).trans ?_
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have hn1 : (1 : ℝ) ≤ n j := by exact_mod_cast hnj
    have hl2 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
    have hM1 : (1 : ℝ) ≤ Mcode γ (p j) := by exact_mod_cast Mcode_pos γ (p j)
    have hlogM : log (Mcode γ (p j)) ≤ log 2 + γ * p j := by
      calc log (Mcode γ (p j)) ≤ log (2 * exp (γ * p j)) :=
            Real.log_le_log (by linarith) (Mcode_le γ h.hγ.le _)
        _ = log 2 + γ * p j := by rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp]
    have hkey : 4 * (log (Mcode γ (p j)) + n j / 2 * log 2) / n j ≤ 6 + 8 * γ / α := by
      rw [div_le_iff₀ hn0]
      have e1 : γ * p j ≤ (2 * γ / α) * n j := by
        rw [div_le_iff₀ hn0] at hj
        have := mul_le_mul_of_nonneg_left hj h.hγ.le
        calc γ * p j ≤ γ * (2 / α * n j) := this
          _ = (2 * γ / α) * n j := by ring
      have h5 : (n j : ℝ) * log 2 ≤ n j := by nlinarith
      have e2 : (6 + 8 * γ / α) * n j = 6 * n j + 4 * ((2 * γ / α) * n j) := by ring
      rw [e2]
      linarith
    have : 4 * (log (Mcode γ (p j)) + n j / 2 * log 2) / n j ≤ 6 + 8 * γ / α := hkey
    simp only [C2]; linarith
  · -- `V₀⁰`
    have hP : ConvProb (remμ γ n p ν) V0j (x00 γ p ν) :=
      convProb_of_tails (fun x hx => h3 x (by rw [heq]; exact hx)) h4
    refine ⟨hP, ?_⟩
    have := fun j => isProbabilityMeasure_shellUnif (p j)
    have hdata := fun j => rotinv_v0_v1_integrable_and_bounds (hs.pos j).1 (hs.pos j).2 (Mcode_pos γ (p j))
      (QR := one1) (Bh := one1) (by simp [one1]) (shellUnif (p j)) (ae_shell_unif (hs.pos j).2) (ν j) (h.inv j)
    refine convL1_of_dom (C2 := 2 * (1 * 1 + Cf ^ 2)) hP (fun j => (hdata j).2.2.1.div_const _)
      (fun j => (hdata j).2.2.2.2.1) (fun j => (hdata j).2.2.2.2.2.1) (fun j => (hdata j).2.2.2.2.2.2.2.2.1)
      (Eventually.of_forall fun j => ?_)
    have := (hdata j).2.2.2.2.2.2.2.2.2.2.1
    exact this.trans (le_of_eq (by simp [trace_one1]))

end Main

end GaussianComparison.Limit
