/-
Paper V, `lem:huber`, the inner functionals (`lem_huber_in`): the paper's argument with `P = Σ_γ v_γ E_ξ`.

At fixed depth `r ≥ 1`, `eq:ruelle` (`ruelle_log`) writes both inner functionals as expectations of the random free
energies `log Σ_γ v_γ ∫ e^{−λu(y_γ(ξ))} dξ` of a genuine cascade. For every realisation the reference measure
`ρ = Σ_γ v_γ δ_γ ⊗ N(0, I)` is a probability measure (`rpcW_sum`), and the tail bound of the first half of `lem:huber`
holds for `ρ` (`huber_meas`, the measure form of `gibbs_tail` and `log_sum_gap`). Its expectation is controlled by
`E ρ(s⁴) = E_{brLaw ⊗ N} s⁴` (`lintegral_rpc`), a fourth moment of a Gaussian vector with covariance `Q ⪯ I`. The bound
is uniform in `r`, so it passes to `𝖳_in^Q` (`lem:functionals` (a)).
-/
import GaussianComparison.Cascade.Huber
import GaussianComparison.Cascade.Genuine
import GaussianComparison.Cascade.TinExt
import GaussianComparison.Cascade.TinQuadK
import GaussianComparison.Cascade.StiefelM
import GaussianComparison.Cascade.Usc

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k : ℕ}

/-! ### The tail bound for a probability measure -/

lemma hTr_nonneg {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) : 0 ≤ hTr T s := by
  unfold hTr; split_ifs with h
  · positivity
  · push Not at h; nlinarith

/-- The pointwise core of `gibbs_tail`. -/
lemma tail_pt {lam T D s : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hD : 0 ≤ D) (hs : 0 ≤ s) :
    exp (-(lam * hTr T s)) * (if T < s then s ^ 2 / 2 else 0) ≤
      16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) + 2 * D ^ 2 / T ^ 2 * exp (-(lam * hTr T s)) := by
  split_ifs with h
  · rcases le_or_gt (2 * D) (T * s) with h2 | h2
    · have hh := hTr_ge hT.le h
      have e1 : exp (-(lam * hTr T s)) ≤ exp (-(lam * T / 4 * s)) * exp (-(lam * D / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have e2 := sq_exp_le (show 0 < lam * T / 4 by positivity) hs
      have e3 : exp (-(lam * hTr T s)) * (s ^ 2 / 2) ≤ 16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) := by
        calc exp (-(lam * hTr T s)) * (s ^ 2 / 2)
            ≤ exp (-(lam * T / 4 * s)) * exp (-(lam * D / 2)) * (s ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right e1 (by positivity)
          _ = (s ^ 2 * exp (-(lam * T / 4 * s))) / 2 * exp (-(lam * D / 2)) := by ring
          _ ≤ (2 / (lam * T / 4) ^ 2) / 2 * exp (-(lam * D / 2)) :=
              mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
          _ = 16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) := by field_simp; ring
      have h0 : 0 ≤ 2 * D ^ 2 / T ^ 2 * exp (-(lam * hTr T s)) := by positivity
      linarith
    · have hsT : s ^ 2 / 2 ≤ 2 * D ^ 2 / T ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_self_lt_mul_self (mul_nonneg hs hT.le) (show s * T < 2 * D by linarith)
        nlinarith
      have h0 : 0 ≤ 16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) := by positivity
      have := mul_le_mul_of_nonneg_left hsT (exp_pos (-(lam * hTr T s))).le
      nlinarith
  · rw [mul_zero]; positivity

section Meas

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ]

lemma integrable_exp_neg {a : α → ℝ} (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x) :
    Integrable (fun x => exp (-a x)) ρ :=
  (integrable_const (1 : ℝ)).mono' (ha.neg.exp).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_one_iff]; linarith [ha0 x])

/-- Jensen by the tangent line: `∫ e^{−b} ≥ e^{−∫ b}`. -/
lemma exp_neg_int_le {b : α → ℝ} (hb : Integrable b ρ) (hb' : Integrable (fun x => exp (-b x)) ρ) :
    exp (-∫ x, b x ∂ρ) ≤ ∫ x, exp (-b x) ∂ρ := by
  set B := ∫ x, b x ∂ρ
  have key : ∀ x, exp (-B) * (1 - (b x - B)) ≤ exp (-b x) := fun x => by
    have := Real.add_one_le_exp (-(b x - B))
    have e : exp (-b x) = exp (-B) * exp (-(b x - B)) := by rw [← exp_add]; congr 1; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hi : Integrable (fun x => exp (-B) * (1 - (b x - B))) ρ :=
    ((integrable_const _).sub (hb.sub (integrable_const _))).const_mul _
  have h := integral_mono hi hb' key
  have hI : ∫ x, (1 - (b x - B)) ∂ρ = 1 := by
    rw [integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => b x - B) (integrable_const _)
      (hb.sub (integrable_const _)), integral_sub (f := b) (g := fun _ => B) hb (integrable_const _)]
    simp [B]
  rw [integral_const_mul, hI, mul_one] at h
  exact h

/-- `log ∫ e^{−a} − log ∫ e^{−b} ≤ ∫(b − a)e^{−a} / ∫ e^{−a}`. -/
lemma log_int_gap {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) (ha0 : ∀ x, 0 ≤ a x)
    (hab : ∀ x, a x ≤ b x) (hi : Integrable (fun x => (b x - a x) * exp (-a x)) ρ) :
    log (∫ x, exp (-a x) ∂ρ) - log (∫ x, exp (-b x) ∂ρ) ≤
      (∫ x, (b x - a x) * exp (-a x) ∂ρ) / ∫ x, exp (-a x) ∂ρ := by
  have hia := integrable_exp_neg (ρ := ρ) ha ha0
  have hib := integrable_exp_neg (ρ := ρ) hb fun x => (ha0 x).trans (hab x)
  set Za := ∫ x, exp (-a x) ∂ρ
  set m := (∫ x, (b x - a x) * exp (-a x) ∂ρ) / Za
  have hZa : 0 < Za := integral_exp_pos hia
  have key : ∀ x, exp (-m) * ((1 + m) * exp (-a x) - (b x - a x) * exp (-a x)) ≤ exp (-b x) := fun x => by
    have := Real.add_one_le_exp (-(b x - a x) + m)
    have e1 : exp (-b x) = exp (-m) * (exp (-(b x - a x) + m) * exp (-a x)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have := mul_le_mul_of_nonneg_right this (exp_pos (-a x)).le
    nlinarith
  have hk : Integrable (fun x => exp (-m) * ((1 + m) * exp (-a x) - (b x - a x) * exp (-a x))) ρ :=
    ((hia.const_mul _).sub hi).const_mul _
  have h1 := integral_mono hk hib key
  rw [integral_const_mul, integral_sub (hia.const_mul _) hi, integral_const_mul] at h1
  have h2 : (1 + m) * Za - ∫ x, (b x - a x) * exp (-a x) ∂ρ = Za := by
    simp only [m]; field_simp; ring
  rw [h2] at h1
  have hZb : 0 < ∫ x, exp (-b x) ∂ρ := integral_exp_pos hib
  have := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (exp_pos _).ne' hZa.ne', Real.log_exp] at this
  linarith

/-- **The tail bound of `lem:huber` for a probability measure.** -/
theorem huber_meas {s : α → ℝ} (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x) (h4 : Integrable (fun x => s x ^ 4) ρ)
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    log (∫ x, exp (-(lam * hTr T (s x))) ∂ρ) - log (∫ x, exp (-(lam * (s x ^ 2 / 2))) ∂ρ) ≤
      16 / (lam * T ^ 2) + 2 * lam / T ^ 2 * ∫ x, s x ^ 4 ∂ρ := by
  have hcT : Continuous (hTr T) := continuous_hTr T
  have ha : Measurable fun x => lam * hTr T (s x) := (hcT.measurable.comp hs).const_mul _
  have hb : Measurable fun x => lam * (s x ^ 2 / 2) := ((hs.pow_const 2).div_const _).const_mul _
  have ha0 : ∀ x, 0 ≤ lam * hTr T (s x) := fun x => mul_nonneg hlam.le (hTr_nonneg hT.le (hs0 x))
  have hab : ∀ x, lam * hTr T (s x) ≤ lam * (s x ^ 2 / 2) := fun x =>
    mul_le_mul_of_nonneg_left (hTr_le_sq T (s x)) hlam.le
  have h2 : Integrable (fun x => s x ^ 2) ρ :=
    ((h4.add (integrable_const 1))).mono' (hs.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
      nlinarith [sq_nonneg (s x ^ 2 - 1)])
  have hia := integrable_exp_neg (ρ := ρ) ha ha0
  have hgm : Measurable fun x => (lam * (s x ^ 2 / 2) - lam * hTr T (s x)) * exp (-(lam * hTr T (s x))) :=
    (hb.sub ha).mul ha.neg.exp
  have hi : Integrable (fun x => (lam * (s x ^ 2 / 2) - lam * hTr T (s x)) * exp (-(lam * hTr T (s x)))) ρ := by
    refine ((h2.const_mul (lam / 2))).mono' hgm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have e1 : 0 ≤ lam * (s x ^ 2 / 2) - lam * hTr T (s x) := by linarith [hab x]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg e1 (exp_pos _).le)]
    have e2 : exp (-(lam * hTr T (s x))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ha0 x])
    calc _ ≤ (lam * (s x ^ 2 / 2) - lam * hTr T (s x)) * 1 := mul_le_mul_of_nonneg_left e2 e1
      _ ≤ lam / 2 * s x ^ 2 := by nlinarith [ha0 x]
  have hgap := log_int_gap ha hb ha0 hab hi
  set D := ∫ x, s x ^ 2 ∂ρ
  have hD : 0 ≤ D := integral_nonneg fun x => sq_nonneg _
  set Za := ∫ x, exp (-(lam * hTr T (s x))) ∂ρ
  have hZa : 0 < Za := integral_exp_pos hia
  -- `Za ≥ e^{−λD/2}`
  have hJ : exp (-(lam * D / 2)) ≤ Za := by
    have hbI : Integrable (fun x => lam * (s x ^ 2 / 2)) ρ := (h2.div_const 2).const_mul lam
    have := exp_neg_int_le hbI (integrable_exp_neg hb fun x => (ha0 x).trans (hab x))
    rw [integral_const_mul, integral_div] at this
    refine (le_of_eq (by congr 1; ring)).trans (this.trans (integral_mono
      (integrable_exp_neg hb fun x => (ha0 x).trans (hab x)) hia fun x => Real.exp_le_exp.2 (by linarith [hab x])))
  -- the numerator
  have htail : ∀ x, (lam * (s x ^ 2 / 2) - lam * hTr T (s x)) * exp (-(lam * hTr T (s x))) ≤
      lam * (16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) +
        2 * D ^ 2 / T ^ 2 * exp (-(lam * hTr T (s x)))) := fun x => by
    have h1 := sq_sub_hTr (s := s x) hT.le
    have h3 := tail_pt hlam hT hD (hs0 x)
    have e : (lam * (s x ^ 2 / 2) - lam * hTr T (s x)) = lam * (s x ^ 2 / 2 - hTr T (s x)) := by ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    calc (s x ^ 2 / 2 - hTr T (s x)) * exp (-(lam * hTr T (s x)))
        ≤ (if T < s x then s x ^ 2 / 2 else 0) * exp (-(lam * hTr T (s x))) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ ≤ _ := by rw [mul_comm]; exact h3
  have hR : Integrable (fun x => lam * (16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) +
      2 * D ^ 2 / T ^ 2 * exp (-(lam * hTr T (s x))))) ρ := ((integrable_const _).add (hia.const_mul _)).const_mul lam
  have hnum := integral_mono hi hR htail
  rw [integral_const_mul, integral_add (f := fun _ => 16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)))
    (g := fun x => 2 * D ^ 2 / T ^ 2 * exp (-(lam * hTr T (s x)))) (integrable_const _) (hia.const_mul _),
    integral_const, integral_const_mul, probReal_univ, one_smul] at hnum
  have hnum2 : ∫ x, (lam * (s x ^ 2 / 2) - lam * hTr T (s x)) * exp (-(lam * hTr T (s x))) ∂ρ ≤
      lam * (16 / (lam ^ 2 * T ^ 2) + 2 * D ^ 2 / T ^ 2) * Za := by
    refine hnum.trans ?_
    have : 16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) ≤ 16 / (lam ^ 2 * T ^ 2) * Za :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    nlinarith
  have hD2 : D ^ 2 ≤ ∫ x, s x ^ 4 ∂ρ := by
    have h0 : 0 ≤ ∫ x, (s x ^ 2 - D) ^ 2 ∂ρ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (s x ^ 2 - D) ^ 2 = s x ^ 4 - 2 * D * s x ^ 2 + D ^ 2 := fun x => by ring
    simp_rw [e] at h0
    rw [integral_add (f := fun x => s x ^ 4 - 2 * D * s x ^ 2) (g := fun _ => D ^ 2) (h4.sub (h2.const_mul _))
      (integrable_const _), integral_sub (f := fun x => s x ^ 4) (g := fun x => 2 * D * s x ^ 2) h4 (h2.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    nlinarith
  have hfin : (∫ x, (lam * (s x ^ 2 / 2) - lam * hTr T (s x)) * exp (-(lam * hTr T (s x))) ∂ρ) / Za ≤
      lam * (16 / (lam ^ 2 * T ^ 2) + 2 * D ^ 2 / T ^ 2) := by
    rw [div_le_iff₀ hZa]; exact hnum2
  have e2 : lam * (16 / (lam ^ 2 * T ^ 2) + 2 * D ^ 2 / T ^ 2) = 16 / (lam * T ^ 2) + 2 * lam / T ^ 2 * D ^ 2 := by
    field_simp
  have h5 : 2 * lam / T ^ 2 * D ^ 2 ≤ 2 * lam / T ^ 2 * ∫ x, s x ^ 4 ∂ρ :=
    mul_le_mul_of_nonneg_left hD2 (by positivity)
  linarith

end Meas

/-! ### The fourth moment of the cascade field -/

section Field

variable {r : ℕ}

/-- The field `y = w^q + (Q − q_r)^{1/2}ξ` along one branch. -/
def yF (Q : KM k) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (ξ : Fin k → ℝ) : Fin k → ℝ :=
  wq q ω + msq (Q - q r) *ᵥ ξ

lemma sum_incr_diag (q : ℕ → KM k) (a : Fin k) : ∀ r : ℕ, ∑ l ∈ range (r + 1), incr q l a a = q r a a
  | 0 => by simp [incr, prevM]
  | r + 1 => by
      rw [Finset.sum_range_succ, sum_incr_diag q a r]
      simp [incr, prevM]

lemma msq_row_sq {A : KM k} (hA : A.PosSemidef) (a : Fin k) : ∑ b, msq A a b ^ 2 = A a a := by
  have h := congrFun (congrFun (msq_mul_self hA) a) a
  rw [Matrix.mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : msq A b a = msq A a b := by
    have := congrFun (congrFun (msq_symm A) a) b; rwa [Matrix.transpose_apply] at this
  rw [this, pow_two]

/-- The Gaussian coordinates of a branch and a leaf noise. -/
def bfE (r k : ℕ) (z : (Fin (r + 1) × Fin k) ⊕ Fin k → ℝ) : Branch (Fin k → ℝ) r × (Fin k → ℝ) :=
  (fun l b => z (Sum.inl (l, b)), fun b => z (Sum.inr b))

lemma mp_bfE : MeasurePreserving (bfE r k) (gaussV (E := (Fin (r + 1) × Fin k) ⊕ Fin k) 1)
    ((brLaw (gK k) r).prod (gaussV (E := Fin k) 1)) := by
  have h1 := measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin (r + 1) × Fin k) ⊕ Fin k => ProbabilityTheory.gaussianReal (0 : ℝ) 1)
  have h2 := (mp_curry' (A := Fin (r + 1)) (B := Fin k)).prod (MeasurePreserving.id (gaussV (E := Fin k) 1))
  have h3 := h2.comp h1
  exact h3

lemma yF_bfE (Q : KM k) (q : ℕ → KM k) (z : (Fin (r + 1) × Fin k) ⊕ Fin k → ℝ) (a : Fin k) :
    yF Q q (bfE r k z).1 (bfE r k z).2 a =
      ∑ e, Sum.elim (fun lb : Fin (r + 1) × Fin k => msq (incr q lb.1) a lb.2) (fun b => msq (Q - q r) a b) e * z e := by
  simp only [yF, bfE, wq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Pi.add_apply,
    Finset.sum_apply, mulVec, dotProduct, incr]

lemma bF_sq {Q : KM k} {q : ℕ → KM k} (hq : MonoT r q) (hQ : (Q - q r).PosSemidef) (a : Fin k) :
    ∑ e, Sum.elim (fun lb : Fin (r + 1) × Fin k => msq (incr q lb.1) a lb.2) (fun b => msq (Q - q r) a b) e ^ 2 =
      Q a a := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun l _ => msq_row_sq (incr_psd hq (Nat.lt_succ_iff.1 l.2)) a, msq_row_sq hQ a,
    Fin.sum_univ_eq_sum_range (fun l => incr q l a a) (r + 1), sum_incr_diag q a r]
  simp

lemma continuous_yF (Q : KM k) (q : ℕ → KM k) :
    Continuous fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => yF Q q p.1 p.2 := by
  unfold yF wq; fun_prop

/-- **The fourth moment**: `E (yᵀHy)² ≤ C_H²k²C₄` when the diagonal of `Q` is at most `1`. -/
theorem yF_four (H : KM k) {Q : KM k} {q : ℕ → KM k} (hq : MonoT r q) (hQ : (Q - q r).PosSemidef)
    (hQ1 : ∀ a, Q a a ≤ 1) :
    Integrable (fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => qfH H (yF Q q p.1 p.2) ^ 2)
      ((brLaw (gK k) r).prod (gaussV (E := Fin k) 1)) ∧
    ∫ p, qfH H (yF Q q p.1 p.2) ^ 2 ∂((brLaw (gK k) r).prod (gaussV (E := Fin k) 1)) ≤
      (∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4) := by
  classical
  set μ := (brLaw (gK k) r).prod (gaussV (E := Fin k) 1)
  set G := gaussV (E := (Fin (r + 1) × Fin k) ⊕ Fin k) 1
  have hmp := mp_bfE (r := r) (k := k)
  set bA : Fin k → (Fin (r + 1) × Fin k) ⊕ Fin k → ℝ := fun a =>
    Sum.elim (fun lb : Fin (r + 1) × Fin k => msq (incr q lb.1) a lb.2) (fun b => msq (Q - q r) a b)
  set cH := ∑ a, ∑ b, |H a b|
  have hlin := fun a => gauss_lin4 (E := (Fin (r + 1) × Fin k) ⊕ Fin k) (bA a)
  have hQa : ∀ a, 0 ≤ Q a a := fun a => by
    rw [← bF_sq hq hQ a]; exact Finset.sum_nonneg fun e _ => sq_nonneg _
  set B : Branch (Fin k → ℝ) r × (Fin k → ℝ) → ℝ := fun p => cH ^ 2 * (k * ∑ a, yF Q q p.1 p.2 a ^ 4)
  have hBc : Continuous B := by
    have h1 : ∀ a, Continuous fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => yF Q q p.1 p.2 a :=
      fun a => (continuous_apply a).comp (continuous_yF (r := r) Q q)
    have h2 : Continuous fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => ∑ a, yF Q q p.1 p.2 a ^ 4 :=
      continuous_finsetSum (univ : Finset (Fin k)) fun a _ => (h1 a).pow 4
    exact continuous_const.mul (continuous_const.mul h2)
  have hBG : ∀ z, B (bfE r k z) = cH ^ 2 * (k * ∑ a, (∑ e, bA a e * z e) ^ 4) := fun z => by
    simp only [B, yF_bfE]; rfl
  have hBi' : Integrable (fun z => cH ^ 2 * (k * ∑ a, (∑ e, bA a e * z e) ^ 4)) G :=
    ((integrable_finsetSum _ fun a _ => (hlin a).1).const_mul _).const_mul _
  have hmap : G.map (bfE r k) = μ := hmp.map_eq
  have hBi : Integrable B μ := by
    rw [← hmap]
    refine (integrable_map_measure hBc.aestronglyMeasurable hmp.measurable.aemeasurable).2 ?_
    exact hBi'.congr (Eventually.of_forall fun z => (hBG z).symm)
  have hBv : ∫ p, B p ∂μ = cH ^ 2 * (k * ∑ a, Q a a ^ 2 * C4) := by
    rw [← hmap, integral_map hmp.measurable.aemeasurable hBc.aestronglyMeasurable]
    simp_rw [hBG]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => (hlin a).1]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hlin a).2, bF_sq hq hQ a]
  have hFc : Continuous fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => qfH H (yF Q q p.1 p.2) ^ 2 :=
    ((continuous_qfH H).comp (continuous_yF Q q)).pow 2
  have hFB : ∀ p, ‖qfH H (yF Q q p.1 p.2) ^ 2‖ ≤ B p := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact qfH_sq_le H _
  have hFi : Integrable (fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => qfH H (yF Q q p.1 p.2) ^ 2) μ :=
    hBi.mono' hFc.aestronglyMeasurable (Eventually.of_forall hFB)
  refine ⟨hFi, ?_⟩
  refine (integral_mono hFi hBi fun p => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hFB p))).trans ?_
  rw [hBv]
  have hsum : ∑ a, Q a a ^ 2 * C4 ≤ k * C4 := by
    calc ∑ a, Q a a ^ 2 * C4 ≤ ∑ _a : Fin k, 1 * C4 := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (by nlinarith [hQa a, hQ1 a]) C4_nonneg
      _ = k * C4 := by simp
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (k : ℝ) * ∑ a, Q a a ^ 2 * C4 ≤ k ^ 2 * C4 := by
    calc (k : ℝ) * ∑ a, Q a a ^ 2 * C4 ≤ k * (k * C4) := mul_le_mul_of_nonneg_left hsum hk
      _ = k ^ 2 * C4 := by ring
  exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

end Field

/-! ### One depth -/

section Step

variable {r : ℕ}

/-- `s = |H^{1/2}y|` along one branch. -/
def sF (H Q : KM k) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (ξ : Fin k → ℝ) : ℝ := √(qfH H (yF Q q ω ξ))

lemma continuous_sF (H Q : KM k) (q : ℕ → KM k) :
    Continuous fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => sF H Q q p.1 p.2 :=
  Real.continuous_sqrt.comp ((continuous_qfH H).comp (continuous_yF Q q))

lemma sF_four {H : KM k} (hH : H.PosSemidef) (Q : KM k) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r)
    (ξ : Fin k → ℝ) : sF H Q q ω ξ ^ 4 = qfH H (yF Q q ω ξ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sF, Real.sq_sqrt (qfH_nonneg hH _)]

lemma recFin_quad {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) {Q : KM k} {q : ℕ → KM k}
    (hq : MonoT r q) (hQ : (Q - q r).PosSemidef) :
    RecFin (r := r) (gK k) (gaussV (E := Fin k) 1)
      fun (ω : Branch (Fin k → ℝ) r) ξ => -lam * quadU H (wq q ω + msq (Q - q r) *ᵥ ξ) := by
  have hSinv : ∀ j, ((SS lam H Q q r j)⁻¹).PosSemidef := fun j => (SS_pd hlam hH hq hQ j).inv.posSemidef
  have hqf : ∀ (M : KM k), M.PosSemidef → ∀ v : Fin k → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := fun M hM v => by
    simpa using hM.dotProduct_mulVec_nonneg v
  refine ⟨Eventually.of_forall fun ω => ?_, fun m hm => Eventually.of_forall fun ω => ?_, ?_⟩
  · have hc : Continuous fun ξ : Fin k → ℝ => lam * quadU H (wq q ω + msq (Q - q r) *ᵥ ξ) := by
      unfold quadU; fun_prop
    have := integrable_exp_neg (ρ := gaussV (E := Fin k) 1) hc.measurable fun ξ =>
      mul_nonneg hlam.le (by unfold quadU; have := hqf H hH.posSemidef (wq q ω + msq (Q - q r) *ᵥ ξ); linarith)
    simpa [neg_mul] using this
  · set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
    set ζ := zt r (r - m)
    have hζ : 0 < ζ := zt_pos (by omega)
    set M := (SS lam H Q q r (r - m + 1))⁻¹
    set C := Ck lam H Q q r m
    have e : ∀ z, exp (ζ * Xrec (gK k) (Lk lam H Q q r) m (Function.update ω i z)) =
        exp (ζ * (-(1 / 2) * ((Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z) ⬝ᵥ
          (M *ᵥ (Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z))) + C)) := fun z => by
      rw [xrec_quadK hlam hH hq hQ m hm.le, Spk_update q hm ω z]
    show Integrable (fun z => exp (ζ * Xrec (gK k) (Lk lam H Q q r) m (Function.update ω i z))) (gK k (r - m))
    simp_rw [e]
    have hc : Continuous fun z : Fin k → ℝ => exp (ζ * (-(1 / 2) * ((Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z) ⬝ᵥ
        (M *ᵥ (Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z))) + C)) := by fun_prop
    refine (integrable_const (exp (ζ * C))).mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := hqf M (hSinv _) (Spk q r (m + 1) ω + msq (incr q (r - m)) *ᵥ z)
    nlinarith
  · show Integrable (Xrec (gK k) (Lk lam H Q q r) r) (brLaw (gK k) r)
    set A := msq (q 0)
    set P := (SS lam H Q q r 1)⁻¹
    have hA : Aᵀ = A := msq_symm _
    have e : Xrec (gK k) (Lk lam H Q q r) r =
        (fun z => -(1 / 2) * (z ⬝ᵥ ((A * P * A) *ᵥ z)) + Ck lam H Q q r r) ∘ fun ω => ω 0 := funext fun ω => by
      rw [xrec_quadK hlam hH hq hQ r le_rfl ω, Spk_root, Nat.sub_self, zero_add]
      simp only [Function.comp_apply]
      rw [dot_conj, hA]
    rw [e]
    have hm := (measurePreserving_eval (fun i : Fin (r + 1) => gK k i) 0).map_eq
    refine Integrable.comp_measurable ?_ (measurable_pi_apply 0)
    rw [show (brLaw (gK k) r).map (fun ω => ω 0) = gaussV (E := Fin k) 1 from hm]
    exact ((integrable_quad_gaussV _).const_mul _).add (integrable_const _)

lemma measurable_sF {r : ℕ} (H Q : KM k) (q : ℕ → KM k) :
    Measurable fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => sF (r := r) H Q q p.1 p.2 :=
  (continuous_sF (r := r) H Q q).measurable

lemma measurable_sF_br {r : ℕ} (H Q : KM k) (q : ℕ → KM k) (γ : Leaf r) :
    Measurable fun p : ((List ℕ → ℝ) × (List ℕ → (Fin k → ℝ))) × (Fin k → ℝ) =>
      sF (r := r) H Q q (br p.1.2 γ) p.2 := by
  have h1 : Measurable fun p : ((List ℕ → ℝ) × (List ℕ → (Fin k → ℝ))) × (Fin k → ℝ) =>
      ((br p.1.2 γ : Branch (Fin k → ℝ) r), p.2) :=
    ((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact Measurable.comp (g := fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => sF (r := r) H Q q p.1 p.2)
    (f := fun p : ((List ℕ → ℝ) × (List ℕ → (Fin k → ℝ))) × (Fin k → ℝ) =>
      ((br p.1.2 γ : Branch (Fin k → ℝ) r), p.2)) (measurable_sF H Q q) h1

lemma continuous_sF_right {r : ℕ} (H Q : KM k) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) :
    Continuous fun ξ => sF (r := r) H Q q ω ξ :=
  Continuous.comp (g := fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => sF (r := r) H Q q p.1 p.2)
    (f := fun ξ : Fin k → ℝ => (ω, ξ)) (continuous_sF H Q q) (continuous_const.prodMk continuous_id)

/-- `s⁴` on the tree. -/
def s4F (H Q : KM k) (q : ℕ → KM k) (x : (List ℕ → ℝ) × (List ℕ → (Fin k → ℝ))) (c : Leaf r × (Fin k → ℝ)) :
    ENNReal := ENNReal.ofReal (sF H Q q (br x.2 c.1) c.2 ^ 4)

/-- `ρ(s⁴)` for the reference measure `ρ = Σ_γ v_γ δ_γ ⊗ N(0, I)`. -/
def I4F (H Q : KM k) (q : ℕ → KM k) (x : (List ℕ → ℝ) × (List ℕ → (Fin k → ℝ))) : ENNReal :=
  ∫⁻ c, s4F (r := r) H Q q x c ∂treeMeas r x.1 (gaussV (E := Fin k) 1)

/-- `ρ(s⁴)` as a real number. -/
def PhF (H Q : KM k) (q : ℕ → KM k) (x : (List ℕ → ℝ) × (List ℕ → (Fin k → ℝ))) : ℝ := (I4F (r := r) H Q q x).toReal

set_option maxHeartbeats 1600000 in
/-- **`lem:huber` for `𝖳_in^Q` at depth `r ≥ 1`**: `0 ≤ 𝖳(u) − 𝖳(u_T) ≤ ε(T)` when the diagonal of `Q` is at most `1`
(from `eq:ruelle`, the hypothesis `RuelleFact`). -/
theorem tinStep_gap (hR : RuelleFact) (hr : 1 ≤ r) {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) {T : ℝ} (hT : 1 ≤ T)
    {Q : KM k} {q : ℕ → KM k} (hq : MonoT r q) (hQ : (Q - q r).PosSemidef) (hQ1 : ∀ a, Q a a ≤ 1) :
    0 ≤ TinStep lam (quadU H) Q r q - TinStep lam (uTr H T) Q r q ∧
      TinStep lam (quadU H) Q r q - TinStep lam (uTr H T) Q r q ≤ epsH lam H T := by
  classical
  have hH' := hH.posSemidef
  have hT0 : 0 < T := by linarith
  set π₀ := gaussV (E := Fin k) 1
  set HT : Branch (Fin k → ℝ) r → (Fin k → ℝ) → ℝ := fun ω ξ => -lam * uTr H T (wq q ω + msq (Q - q r) *ᵥ ξ)
  set Hu : Branch (Fin k → ℝ) r → (Fin k → ℝ) → ℝ := fun ω ξ => -lam * quadU H (wq q ω + msq (Q - q r) *ᵥ ξ)
  have eT : ∀ ω ξ, HT ω ξ = -(lam * hTr T (sF (r := r) H Q q ω ξ)) := fun ω ξ => by
    simp only [HT, uTr, sF, yF, qfH]; ring
  have eu : ∀ ω ξ, Hu ω ξ = -(lam * (sF (r := r) H Q q ω ξ ^ 2 / 2)) := fun ω ξ => by
    simp only [Hu, sF, yF]; rw [quadU_eq hH']; simp only [qfH]; ring
  have hcT : Continuous (Function.uncurry HT) := by
    have : Function.uncurry HT = fun p => -(lam * hTr T (sF (r := r) H Q q p.1 p.2)) := funext fun p => eT p.1 p.2
    rw [this]; exact (((continuous_hTr T).comp (continuous_sF (r := r) H Q q)).const_mul lam).neg
  have hcu : Continuous (Function.uncurry Hu) := by
    have : Function.uncurry Hu = fun p => -(lam * (sF (r := r) H Q q p.1 p.2 ^ 2 / 2)) := funext fun p => eu p.1 p.2
    rw [this]; exact ((((continuous_sF (r := r) H Q q).pow 2).div_const 2).const_mul lam).neg
  -- the recursions are finite
  have hfinT : RecFin (gK k) π₀ HT := by
    obtain ⟨c, hc⟩ := uTr_lip hH' hT0.le
    have hK : 0 ≤ lam * c * TinLip.BM r q q := mul_nonneg (mul_nonneg hlam.le c.2) (TinLip.BM_nonneg q q)
    have hL := TinExt.lip_leaf hc hlam.le Q q (r := r)
    exact ⟨Eventually.of_forall (TinExt.int_leaf hc hlam.le Q q), fun m hm => Eventually.of_forall fun ω =>
      (hL.xrec hK expMom_gauss m hm.le).integrable_exp_update hK expMom_gauss (zt r (r - m)) ω
        ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ (r - m),
      (hL.xrec hK expMom_gauss r le_rfl).integrable expMom_gauss⟩
  have hfinu : RecFin (gK k) π₀ Hu := recFin_quad hH hlam hq hQ
  have hP : ∀ l, IsProbabilityMeasure (gK k l) := fun l => inferInstance
  have RT := hR hr (gK k) hP π₀ (NeZero.ne _) HT hcT.measurable hfinT
  have Ru := hR hr (gK k) hP π₀ (NeZero.ne _) Hu hcu.measurable hfinu
  have hTs : TinStep lam (uTr H T) Q r q = -lam⁻¹ * casc (gK k) (lfE π₀ HT) := rfl
  have hus : TinStep lam (quadU H) Q r q = -lam⁻¹ * casc (gK k) (lfE π₀ Hu) := rfl
  haveI : ∀ u : List ℕ, IsProbabilityMeasure (gK k u.length) := fun u => inferInstance
  haveI : IsProbabilityMeasure (markLaw (gK k)) := by unfold markLaw; infer_instance
  haveI : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  haveI : IsProbabilityMeasure (treeLaw (gK k)) := by unfold treeLaw; infer_instance
  haveI : IsProbabilityMeasure (brLaw (gK k) r) := by unfold brLaw; infer_instance
  -- the fourth moment of the reference measure
  have hsj : ∀ γ : Leaf r, Measurable fun p : ((List ℕ → ℝ) × (List ℕ → (Fin k → ℝ))) × (Fin k → ℝ) =>
      sF (r := r) H Q q (br p.1.2 γ) p.2 := measurable_sF_br H Q q
  have hI4m : Measurable (I4F (r := r) H Q q) :=
    measurable_lintegral_treeMeas (F := s4F H Q q) π₀ measurable_fst fun γ => ((hsj γ).pow_const 4).ennreal_ofReal
  obtain ⟨hY4i, hY4⟩ := yF_four H hq hQ hQ1
  set B := (∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4)
  have hg : Measurable fun ω : Branch (Fin k → ℝ) r => ∫⁻ ξ, ENNReal.ofReal (sF (r := r) H Q q ω ξ ^ 4) ∂π₀ :=
    (((measurable_sF (r := r) H Q q).pow_const 4).ennreal_ofReal).lintegral_prod_right'
  have hI4 : ∫⁻ x, I4F (r := r) H Q q x ∂treeLaw (gK k) =
      ENNReal.ofReal (∫ p, qfH H (yF Q q p.1 p.2) ^ 2 ∂((brLaw (gK k) r).prod π₀)) := by
    have e1 : ∀ x, I4F (r := r) H Q q x = ∑' γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ) *
        (fun ω => ∫⁻ ξ, ENNReal.ofReal (sF (r := r) H Q q ω ξ ^ 4) ∂π₀) (br x.2 γ) := fun x =>
      lintegral_treeMeas x.1 π₀ fun γ =>
        (((continuous_sF_right H Q q (br x.2 γ)).pow 4).measurable.ennreal_ofReal)
    simp_rw [e1]
    rw [lintegral_rpc hR hr (gK k) hP hg,
      ← lintegral_prod (f := fun p : Branch (Fin k → ℝ) r × (Fin k → ℝ) => ENNReal.ofReal (sF (r := r) H Q q p.1 p.2 ^ 4))
        ((measurable_sF (r := r) H Q q).pow_const 4).ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hY4i (Eventually.of_forall fun p => sq_nonneg _)]
    simp_rw [sF_four hH']
    rfl
  have hfinI : ∫⁻ x, I4F (r := r) H Q q x ∂treeLaw (gK k) ≠ ⊤ := by rw [hI4]; exact ENNReal.ofReal_ne_top
  -- the good set
  have hgood : ∀ᵐ x ∂treeLaw (gK k), (∀ u, 0 < x.1 u) ∧
      ∑' γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ) = 1 ∧ I4F (r := r) H Q q x < ⊤ := by
    have h0 : ∀ᵐ e ∂expLaw, (∀ u, 0 < e u) ∧ ∑' γ : Leaf r, ENNReal.ofReal (rpcW e γ) = 1 := by
      filter_upwards [expLaw_pos, rpcW_sum (r := r) hR hr] with e h1 h2 using ⟨h1, h2.2⟩
    have h1 : ∀ᵐ x ∂treeLaw (gK k), (∀ u, 0 < x.1 u) ∧ ∑' γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ) = 1 := by
      unfold treeLaw
      exact (Measure.quasiMeasurePreserving_fst (μ := expLaw) (ν := markLaw (gK k))).ae h0
    filter_upwards [h1, ae_lt_top hI4m hfinI] with x hx hx'
    exact ⟨hx.1, hx.2, hx'⟩
  -- pointwise bounds
  have hpt : ∀ x, (∀ u, 0 < x.1 u) → ∑' γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ) = 1 → I4F (r := r) H Q q x < ⊤ →
      logZT π₀ Hu x ≤ logZT π₀ HT x ∧ logZT π₀ HT x ≤ 0 ∧ -(lam / 2 * (1 + PhF (r := r) H Q q x)) ≤ logZT π₀ Hu x ∧
        logZT π₀ HT x - logZT π₀ Hu x ≤ 16 / (lam * T ^ 2) + 2 * lam / T ^ 2 * PhF (r := r) H Q q x := by
    intro x hx hsum hfin
    set ρ := treeMeas r x.1 π₀
    haveI : IsProbabilityMeasure ρ := ⟨by simp only [ρ]; rw [treeMeas_univ]; exact hsum⟩
    set sx : Leaf r × (Fin k → ℝ) → ℝ := fun c => sF (r := r) H Q q (br x.2 c.1) c.2
    have hsm : Measurable sx := measurable_leafProd fun γ => (continuous_sF_right H Q q (br x.2 γ)).measurable
    have hs0 : ∀ c, 0 ≤ sx c := fun c => Real.sqrt_nonneg _
    have h4 : Integrable (fun c => sx c ^ 4) ρ := by
      refine ⟨(hsm.pow_const 4).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun c => by positivity)]
      exact hfin
    have hΦ : ∫ c, sx c ^ 4 ∂ρ = PhF (r := r) H Q q x := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun c => by positivity)
        (hsm.pow_const 4).aestronglyMeasurable]
      rfl
    have eZT : logZT π₀ HT x = log (∫ c, exp (-(lam * hTr T (sx c))) ∂ρ) := by
      unfold logZT; simp_rw [eT]; rfl
    have eZu : logZT π₀ Hu x = log (∫ c, exp (-(lam * (sx c ^ 2 / 2))) ∂ρ) := by
      unfold logZT; simp_rw [eu]; rfl
    have ha : Measurable fun c => lam * hTr T (sx c) := ((continuous_hTr T).measurable.comp hsm).const_mul _
    have hb : Measurable fun c => lam * (sx c ^ 2 / 2) := ((hsm.pow_const 2).div_const _).const_mul _
    have hia := integrable_exp_neg (ρ := ρ) ha fun c => mul_nonneg hlam.le (hTr_nonneg hT0.le (hs0 c))
    have hib := integrable_exp_neg (ρ := ρ) hb fun c => by have := hs0 c; positivity
    have hpa : 0 < ∫ c, exp (-(lam * hTr T (sx c))) ∂ρ := integral_exp_pos hia
    have hpb : 0 < ∫ c, exp (-(lam * (sx c ^ 2 / 2))) ∂ρ := integral_exp_pos hib
    have h2 : Integrable (fun c => sx c ^ 2) ρ :=
      ((h4.add (integrable_const 1))).mono' (hsm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
        nlinarith [sq_nonneg (sx c ^ 2 - 1)])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eZT, eZu]
      refine Real.log_le_log hpb (integral_mono hib hia fun c => Real.exp_le_exp.2 ?_)
      have := hTr_le_sq T (sx c); nlinarith
    · rw [eZT]
      refine Real.log_nonpos hpa.le ?_
      calc ∫ c, exp (-(lam * hTr T (sx c))) ∂ρ ≤ ∫ c, (1 : ℝ) ∂ρ := integral_mono hia (integrable_const _) fun c =>
            Real.exp_le_one_iff.2 (by have := mul_nonneg hlam.le (hTr_nonneg hT0.le (hs0 c)); linarith)
        _ = 1 := by simp
    · rw [eZu]
      have hbI : Integrable (fun c => lam * (sx c ^ 2 / 2)) ρ := (h2.div_const 2).const_mul lam
      have hj := exp_neg_int_le hbI hib
      have hl := Real.log_le_log (exp_pos _) hj
      rw [Real.log_exp] at hl
      have hs2 : ∫ c, sx c ^ 2 ∂ρ ≤ 1 + PhF (r := r) H Q q x := by
        rw [← hΦ]
        have h14 : Integrable (fun c => 1 + sx c ^ 4) ρ := (integrable_const (1 : ℝ)).add h4
        have hle : ∀ c, sx c ^ 2 ≤ 1 + sx c ^ 4 := fun c => by nlinarith [sq_nonneg (sx c ^ 2 - 1)]
        have := integral_mono h2 h14 hle
        have e14 : ∫ c, (1 + sx c ^ 4) ∂ρ = 1 + ∫ c, sx c ^ 4 ∂ρ := by
          rw [integral_add (f := fun _ => (1 : ℝ)) (g := fun c => sx c ^ 4) (integrable_const 1) h4, integral_const,
            probReal_univ, one_smul]
        rw [e14] at this
        exact this
      rw [integral_const_mul, integral_div] at hl
      nlinarith
    · rw [eZT, eZu, ← hΦ]
      exact huber_meas hsm hs0 h4 hlam hT0
  have hΦi : Integrable (PhF (r := r) H Q q) (treeLaw (gK k)) := integrable_toReal_of_lintegral_ne_top hI4m.aemeasurable hfinI
  have hΦint : ∫ x, PhF (r := r) H Q q x ∂treeLaw (gK k) ≤ B := by
    simp only [PhF]
    rw [integral_toReal hI4m.aemeasurable (ae_lt_top hI4m hfinI), hI4,
      ENNReal.toReal_ofReal (integral_nonneg fun p => sq_nonneg _)]
    exact hY4
  have hbd : Integrable (fun x => lam / 2 * (1 + PhF (r := r) H Q q x)) (treeLaw (gK k)) :=
    ((integrable_const 1).add hΦi).const_mul _
  have hTi : Integrable (logZT π₀ HT) (treeLaw (gK k)) := by
    refine hbd.mono' (measurable_logZT π₀ hcT.measurable).aestronglyMeasurable ?_
    filter_upwards [hgood] with x hx
    obtain ⟨h1, h2, h3, -⟩ := hpt x hx.1 hx.2.1 hx.2.2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hui : Integrable (logZT π₀ Hu) (treeLaw (gK k)) := by
    refine hbd.mono' (measurable_logZT π₀ hcu.measurable).aestronglyMeasurable ?_
    filter_upwards [hgood] with x hx
    obtain ⟨h1, h2, h3, -⟩ := hpt x hx.1 hx.2.1 hx.2.2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hdiff : casc (gK k) (lfE π₀ HT) - casc (gK k) (lfE π₀ Hu) =
      ∫ x, (logZT π₀ HT x - logZT π₀ Hu x) ∂treeLaw (gK k) := by
    rw [← RT, ← Ru, integral_sub hTi hui]
  have hlo : 0 ≤ casc (gK k) (lfE π₀ HT) - casc (gK k) (lfE π₀ Hu) := by
    rw [hdiff]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hgood] with x hx
    have := (hpt x hx.1 hx.2.1 hx.2.2).1
    simp only [Pi.zero_apply]; linarith
  have hhi : casc (gK k) (lfE π₀ HT) - casc (gK k) (lfE π₀ Hu) ≤ 16 / (lam * T ^ 2) + 2 * lam / T ^ 2 * B := by
    rw [hdiff]
    have hR : Integrable (fun x => 16 / (lam * T ^ 2) + 2 * lam / T ^ 2 * PhF (r := r) H Q q x) (treeLaw (gK k)) :=
      (integrable_const _).add (hΦi.const_mul _)
    refine (integral_mono_ae (hTi.sub hui) hR ?_).trans ?_
    · filter_upwards [hgood] with x hx
      exact (hpt x hx.1 hx.2.1 hx.2.2).2.2.2
    · rw [integral_add (integrable_const _) (hΦi.const_mul _), integral_const, integral_const_mul, probReal_univ,
        one_smul]
      have : 2 * lam / T ^ 2 * ∫ x, PhF (r := r) H Q q x ∂treeLaw (gK k) ≤ 2 * lam / T ^ 2 * B :=
        mul_le_mul_of_nonneg_left hΦint (by positivity)
      linarith
  rw [hTs, hus]
  have e : -lam⁻¹ * casc (gK k) (lfE π₀ Hu) - -lam⁻¹ * casc (gK k) (lfE π₀ HT) =
      lam⁻¹ * (casc (gK k) (lfE π₀ HT) - casc (gK k) (lfE π₀ Hu)) := by ring
  rw [e]
  refine ⟨mul_nonneg (inv_nonneg.2 hlam.le) hlo, ?_⟩
  calc lam⁻¹ * (casc (gK k) (lfE π₀ HT) - casc (gK k) (lfE π₀ Hu))
      ≤ lam⁻¹ * (16 / (lam * T ^ 2) + 2 * lam / T ^ 2 * B) := mul_le_mul_of_nonneg_left hhi (inv_nonneg.2 hlam.le)
    _ = epsH lam H T := by unfold epsH; field_simp; simp only [B]; ring

end Step

/-! ### `lem:huber` -/

lemma Qty_diag_le {m : ℕ} {V : Fin m → Fin k → ℝ} (hU : UnitV V) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m))
    (a : Fin k) : Qty V ν a a ≤ 1 := by
  have e : Qty V ν a a = ∑ x, ν x * V x a ^ 2 := by
    simp only [Qty, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, pow_two]
  rw [e, ← hν.2]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : V x a ^ 2 ≤ V x ⬝ᵥ V x := by
    simp only [dotProduct, ← pow_two]
    exact Finset.single_le_sum (f := fun b => V x b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  have := (h1.trans (hU x))
  have h0 := hν.1 x
  nlinarith

/-- **`lem:huber`, inner functionals, with the explicit `ε`** (from `eq:ruelle`, the hypothesis `RuelleFact`). -/
theorem tinQ_gap (hR : RuelleFact) {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) {T : ℝ} (hT : 1 ≤ T) {m : ℕ}
    {V : Fin m → Fin k → ℝ} (hU : UnitV V) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {B : ℝ → KM k}
    (hB : B ∈ QLe (Qty V ν)) :
    0 ≤ TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ∧
      TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ≤ epsH lam H T := by
  have hQ : (Qty V ν).PosSemidef := Qty_psd hν.1
  have hQ1 : ∀ a, Qty V ν a a ≤ 1 := Qty_diag_le hU hν
  obtain ⟨c, hc⟩ := uTr_lip hH.posSemidef (by linarith : (0 : ℝ) ≤ T)
  have h1 := ((lem_functionals_a_in hlam (u := quadU H) (Or.inr ⟨H, hH, rfl⟩)).1 _ hQ).2.1 B hB
  have h2 := ((lem_functionals_a_in hlam (u := uTr H T) (Or.inl ⟨c, hc⟩)).1 _ hQ).2.1 B hB
  have hd := h1.sub h2
  obtain ⟨Tw, hTw⟩ := QP.wpath hB.1
  have hstep : ∀ r ≥ 1, 0 ≤ TinStep lam (quadU H) (Qty V ν) r (smp r B) - TinStep lam (uTr H T) (Qty V ν) r (smp r B) ∧
      TinStep lam (quadU H) (Qty V ν) r (smp r B) - TinStep lam (uTr H T) (Qty V ν) r (smp r B) ≤ epsH lam H T :=
    fun r hr => tinStep_gap hR hr hH hlam hT (hTw.monoT r) (TinExt.smp_le_Q hB.2 r) hQ1
  exact ⟨ge_of_tendsto hd (eventually_atTop.2 ⟨1, fun r hr => (hstep r hr).1⟩),
    le_of_tendsto hd (eventually_atTop.2 ⟨1, fun r hr => (hstep r hr).2⟩)⟩

/-- **`lem:huber`, inner functionals** (from `ruelle_log`, via `tinQ_gap`): the inner functionals at every `ν ∈ 𝒫(Λ)` change by at most
`ε(T) = (16/λ² + 2C_H²k²C₄)/T²`, the same `ε` as for the free energies. -/
theorem lem_huber_in {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ T ≥ (1 : ℝ), ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ},
      FinSet V μ → UnitV V →
        ∀ ν ∈ stdSimplex ℝ (Fin m), ∀ B ∈ QLe (Qty V ν),
          0 ≤ TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ∧
          TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ≤ ε T :=
  ⟨epsH lam H, epsH_tendsto lam H, fun T hT m V μ hV hU ν hν B hB => tinQ_gap ruelleFact hH hlam hT hU hν hB⟩

/-- **`lem:huber`** from `eq:ruelle` (sorry-free form, `RuelleFact` as a hypothesis): `u_T` is Lipschitz, `u_T ≤ u`,
and the free energies (at types, `fnu_gap`) and the inner functionals (at every `ν ∈ 𝒫(Λ)`, `tinQ_gap`) change by at
most `ε(T) = (16/λ² + 2C_H²k²C₄)/T² → 0`, which depends on `λ, H, k` only. -/
theorem lem_huber_of (hR : RuelleFact) {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (∀ T ≥ (1 : ℝ), (∃ c, LipschitzWith c (uTr H T)) ∧ ∀ y, uTr H T y ≤ quadU H y) ∧
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ T ≥ (1 : ℝ), ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ},
      FinSet V μ → UnitV V →
        (∀ n p : ℕ, 0 < n → 0 < p → ∀ ν, IsType p ν →
          0 ≤ Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ∧
          Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ≤ ε T) ∧
        ∀ ν ∈ stdSimplex ℝ (Fin m), ∀ B ∈ QLe (Qty V ν),
          0 ≤ TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ∧
          TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ≤ ε T :=
  ⟨fun T hT => ⟨uTr_lip hH.posSemidef (by linarith), uTr_le_quadU hH.posSemidef T⟩,
    epsH lam H, epsH_tendsto lam H, fun T hT m V μ hV hU =>
      ⟨fun n p hn hp ν hν => fnu_gap hV hU hH hlam hT hn hp hν, fun ν hν B hB => tinQ_gap hR hH hlam hT hU hν hB⟩⟩

/-- **`lem:huber`** (truncation of quadratic losses), from `ruelle_log`. -/
theorem lem_huber {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (∀ T ≥ (1 : ℝ), (∃ c, LipschitzWith c (uTr H T)) ∧ ∀ y, uTr H T y ≤ quadU H y) ∧
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ T ≥ (1 : ℝ), ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ},
      FinSet V μ → UnitV V →
        (∀ n p : ℕ, 0 < n → 0 < p → ∀ ν, IsType p ν →
          0 ≤ Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ∧
          Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ≤ ε T) ∧
        ∀ ν ∈ stdSimplex ℝ (Fin m), ∀ B ∈ QLe (Qty V ν),
          0 ≤ TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ∧
          TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ≤ ε T :=
  lem_huber_of ruelleFact hH hlam

end GaussianComparison.Cascade
