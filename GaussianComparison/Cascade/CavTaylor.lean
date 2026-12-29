/-
Paper V, `app:cavity`, `lem:cavinc`: rows perturbed by small independent Gaussian vectors.

`δ_i` (`i < n`) are independent Gaussian vectors in `ℝ^k` with covariance entries at most `e ≤ 1`. We compare
`Σ_i [u(y_i+δ_i) − u(y_i)]` with `Σ_i [∇u(y_i)·δ_i + ½ tr(D²u(y_i) Cov δ_i)]`. The mean square of the difference is at most
`C(n e² + n² e³)`, and both sums have exponential moments bounded by `2e^{C n e}`.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavRowC

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Independent rows -/

section Rows

variable {J : Type}

/-- The row `i`. -/
def rw' (ζ : ℕ × J → ℝ) (i : ℕ) : J → ℝ := fun j => ζ (i, j)

/-- The array without the row `n`. -/
def insJ (n : ℕ) (q : ℕ × J) : ℕ × J := (if q.1 < n then q.1 else q.1 + 1, q.2)

lemma rowJ_mp (n : ℕ) : MeasurePreserving (fun g : ℕ × J → ℝ => ((fun q => g (insJ n q)), rw' g n)) (gInf (ℕ × J)) ((gInf (ℕ × J)).prod (gInf J)) := by
  refine gInf_split (f := insJ n) (f' := fun j => (n, j)) ?_ (fun a b h => (Prod.ext_iff.1 h).2) ?_
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [insJ, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    congr 1
    split_ifs at h1 <;> omega
  · rintro ⟨a, b⟩ j h
    simp only [insJ, Prod.mk.injEq] at h
    have := h.1
    split_ifs at this <;> omega

lemma rw_ins {n i : ℕ} (hi : i < n) (g : ℕ × J → ℝ) : rw' (fun q => g (insJ n q)) i = rw' g i := by
  funext j; simp only [rw', insJ, if_pos hi]

lemma meas_rw (i : ℕ) : Measurable fun g : ℕ × J → ℝ => rw' g i := measurable_pi_iff.2 fun j => measurable_pi_apply _

/-- Products over independent rows. -/
lemma prod_rows {F : ℕ → (J → ℝ) → ℝ} (hF : ∀ i, Integrable (F i) (gInf J)) (n : ℕ) :
    Integrable (fun ζ : ℕ × J → ℝ => ∏ i ∈ range n, F i (rw' ζ i)) (gInf (ℕ × J)) ∧
      ∫ ζ : ℕ × J → ℝ, ∏ i ∈ range n, F i (rw' ζ i) ∂gInf (ℕ × J) = ∏ i ∈ range n, ∫ x, F i x ∂gInf J := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := rowJ_mp (J := J) n
    have i1 := ih.1.mul_prod (hF n)
    have e : (fun ζ : ℕ × J → ℝ => ∏ i ∈ range (n + 1), F i (rw' ζ i)) =
        (fun q : (ℕ × J → ℝ) × (J → ℝ) => (∏ i ∈ range n, F i (rw' q.1 i)) * F n q.2) ∘ fun g => ((fun q => g (insJ n q)), rw' g n) := by
      funext ζ
      simp only [Function.comp, Finset.prod_range_succ]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [rw_ins (Finset.mem_range.1 hi)]
    rw [e]
    refine ⟨(h.integrable_comp i1.aestronglyMeasurable).2 i1, ?_⟩
    refine (mp_int h i1.aestronglyMeasurable).trans ?_
    refine (integral_prod_mul (μ := gInf (ℕ × J)) (ν := gInf J) (fun ζ : ℕ × J → ℝ => ∏ i ∈ range n, F i (rw' ζ i)) (F n)).trans ?_
    rw [ih.2, Finset.prod_range_succ]

/-- Sums over independent rows, in mean square. -/
lemma sq_rows {q : ℕ → (J → ℝ) → ℝ} (hq : ∀ i, Measurable (q i)) (h2 : ∀ i, Integrable (fun x => q i x ^ 2) (gInf J)) {a b : ℝ}
    (ha : ∀ i, ∫ x, q i x ^ 2 ∂gInf J ≤ a) (hb0 : 0 ≤ b) (hb : ∀ i, |∫ x, q i x ∂gInf J| ≤ b) (n : ℕ) :
    Integrable (fun ζ : ℕ × J → ℝ => (∑ i ∈ range n, q i (rw' ζ i)) ^ 2) (gInf (ℕ × J)) ∧
      ∫ ζ : ℕ × J → ℝ, (∑ i ∈ range n, q i (rw' ζ i)) ^ 2 ∂gInf (ℕ × J) ≤ n * a + n ^ 2 * b ^ 2 := by
  have L1 : ∀ {E : Type} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}, AEStronglyMeasurable f P → Integrable (fun x => f x ^ 2) P → Integrable f P :=
    fun {E _ P _ f} hf hi => ((integrable_const (1 : ℝ)).add hi).mono' hf (Eventually.of_forall fun x => by
      simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)])
  have q1 : ∀ i, Integrable (q i) (gInf J) := fun i => L1 (hq i).aestronglyMeasurable (h2 i)
  have mS : ∀ n, Measurable fun ζ : ℕ × J → ℝ => ∑ i ∈ range n, q i (rw' ζ i) := fun n =>
    Finset.measurable_fun_sum _ fun i _ => (hq i).comp (meas_rw i)
  suffices H : Integrable (fun ζ : ℕ × J → ℝ => (∑ i ∈ range n, q i (rw' ζ i)) ^ 2) (gInf (ℕ × J)) ∧
      |∫ ζ : ℕ × J → ℝ, ∑ i ∈ range n, q i (rw' ζ i) ∂gInf (ℕ × J)| ≤ n * b ∧
      ∫ ζ : ℕ × J → ℝ, (∑ i ∈ range n, q i (rw' ζ i)) ^ 2 ∂gInf (ℕ × J) ≤ n * a + n ^ 2 * b ^ 2 from ⟨H.1, H.2.2⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i2, m1, s1⟩ := ih
    have i1 := L1 (mS n).aestronglyMeasurable i2
    have h := rowJ_mp (J := J) n
    have e : ∀ ζ : ℕ × J → ℝ, ∑ i ∈ range (n + 1), q i (rw' ζ i) = ∑ i ∈ range n, q i (rw' (fun q => ζ (insJ n q)) i) + q n (rw' ζ n) := fun ζ => by
      rw [Finset.sum_range_succ]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [rw_ins (Finset.mem_range.1 hi)]
    have a1 : Integrable (fun p : (ℕ × J → ℝ) × (J → ℝ) => ∑ i ∈ range n, q i (rw' p.1 i)) ((gInf (ℕ × J)).prod (gInf J)) := i1.comp_fst _
    have a2 : Integrable (fun p : (ℕ × J → ℝ) × (J → ℝ) => q n p.2) ((gInf (ℕ × J)).prod (gInf J)) := (q1 n).comp_snd _
    have a3 : Integrable (fun p : (ℕ × J → ℝ) × (J → ℝ) => (∑ i ∈ range n, q i (rw' p.1 i)) ^ 2) ((gInf (ℕ × J)).prod (gInf J)) := i2.comp_fst (gInf J)
    have a4 : Integrable (fun p : (ℕ × J → ℝ) × (J → ℝ) => q n p.2 ^ 2) ((gInf (ℕ × J)).prod (gInf J)) := (h2 n).comp_snd (gInf (ℕ × J))
    have a5 : Integrable (fun p : (ℕ × J → ℝ) × (J → ℝ) => (∑ i ∈ range n, q i (rw' p.1 i)) * q n p.2) ((gInf (ℕ × J)).prod (gInf J)) := i1.mul_prod (q1 n)
    have a6 : Integrable (fun p : (ℕ × J → ℝ) × (J → ℝ) => (∑ i ∈ range n, q i (rw' p.1 i) + q n p.2) ^ 2) ((gInf (ℕ × J)).prod (gInf J)) :=
      ((a3.add (a5.const_mul 2)).add a4).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
    have v1 : ∫ p : (ℕ × J → ℝ) × (J → ℝ), (∑ i ∈ range n, q i (rw' p.1 i)) ^ 2 ∂(gInf (ℕ × J)).prod (gInf J) = ∫ ζ : ℕ × J → ℝ, (∑ i ∈ range n, q i (rw' ζ i)) ^ 2 ∂gInf (ℕ × J) := by
      have := integral_fun_fst (μ := gInf (ℕ × J)) (ν := gInf J) (f := fun ζ : ℕ × J → ℝ => (∑ i ∈ range n, q i (rw' ζ i)) ^ 2); simpa using this
    have v1' : ∫ p : (ℕ × J → ℝ) × (J → ℝ), (∑ i ∈ range n, q i (rw' p.1 i)) ∂(gInf (ℕ × J)).prod (gInf J) = ∫ ζ : ℕ × J → ℝ, (∑ i ∈ range n, q i (rw' ζ i)) ∂gInf (ℕ × J) := by
      have := integral_fun_fst (μ := gInf (ℕ × J)) (ν := gInf J) (f := fun ζ : ℕ × J → ℝ => (∑ i ∈ range n, q i (rw' ζ i))); simpa using this
    have v2 : ∫ p : (ℕ × J → ℝ) × (J → ℝ), q n p.2 ^ 2 ∂(gInf (ℕ × J)).prod (gInf J) = ∫ x, q n x ^ 2 ∂gInf J := by
      have := integral_fun_snd (μ := gInf (ℕ × J)) (ν := gInf J) (f := fun x => q n x ^ 2); simpa using this
    have v2' : ∫ p : (ℕ × J → ℝ) × (J → ℝ), q n p.2 ∂(gInf (ℕ × J)).prod (gInf J) = ∫ x, q n x ∂gInf J := by
      have := integral_fun_snd (μ := gInf (ℕ × J)) (ν := gInf J) (f := fun x => q n x); simpa using this
    have v3 : ∫ p : (ℕ × J → ℝ) × (J → ℝ), (∑ i ∈ range n, q i (rw' p.1 i)) * q n p.2 ∂(gInf (ℕ × J)).prod (gInf J) =
        (∫ ζ : ℕ × J → ℝ, ∑ i ∈ range n, q i (rw' ζ i) ∂gInf (ℕ × J)) * ∫ x, q n x ∂gInf J :=
      integral_prod_mul (μ := gInf (ℕ × J)) (ν := gInf J) (fun ζ : ℕ × J → ℝ => ∑ i ∈ range n, q i (rw' ζ i)) (q n)
    simp only [e]
    refine ⟨(h.integrable_comp a6.aestronglyMeasurable).2 a6, ?_, ?_⟩
    · have := mp_int h (a1.add a2).aestronglyMeasurable
      simp only [Pi.add_apply] at this
      rw [this, integral_add a1 a2, v1', v2']
      refine (abs_add_le _ _).trans ?_
      have := hb n; push_cast; linarith
    · have := mp_int h a6.aestronglyMeasurable
      rw [this]
      have e2 : ∫ p : (ℕ × J → ℝ) × (J → ℝ), (∑ i ∈ range n, q i (rw' p.1 i) + q n p.2) ^ 2 ∂(gInf (ℕ × J)).prod (gInf J) =
          ∫ ζ : ℕ × J → ℝ, (∑ i ∈ range n, q i (rw' ζ i)) ^ 2 ∂gInf (ℕ × J) + 2 * ((∫ ζ : ℕ × J → ℝ, ∑ i ∈ range n, q i (rw' ζ i) ∂gInf (ℕ × J)) * ∫ x, q n x ∂gInf J) + ∫ x, q n x ^ 2 ∂gInf J := by
        have a7 : Integrable (fun p : (ℕ × J → ℝ) × (J → ℝ) => (∑ i ∈ range n, q i (rw' p.1 i)) ^ 2 + 2 * ((∑ i ∈ range n, q i (rw' p.1 i)) * q n p.2)) ((gInf (ℕ × J)).prod (gInf J)) :=
          a3.add (a5.const_mul 2)
        rw [← v1, ← v2, ← v3, ← integral_const_mul, ← integral_add a3 (a5.const_mul 2), ← integral_add a7 a4]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
      rw [e2]
      have h3 : (∫ ζ : ℕ × J → ℝ, ∑ i ∈ range n, q i (rw' ζ i) ∂gInf (ℕ × J)) * ∫ x, q n x ∂gInf J ≤ n * b * b := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul m1 (hb n) (abs_nonneg _) (by positivity)
      have := ha n
      push_cast
      nlinarith [sq_nonneg b]

end Rows

/-! ### One row -/

lemma exp_two_le (x : ℝ) : exp x ≤ 1 + x + x ^ 2 * exp |x| := by
  have h1 : exp x ≤ 1 + x * exp x := by
    have h := Real.add_one_le_exp (-x)
    have h2 := mul_le_mul_of_nonneg_right h (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h2; nlinarith
  have h2 : |exp x - 1| ≤ |x| * exp |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (by have := Real.add_one_le_exp x; linarith)]; linarith
    · have h3 := Real.add_one_le_exp x
      have h4 : exp x ≤ 1 := exp_le_one_iff.2 hx
      rw [abs_of_nonpos (by linarith), abs_of_nonpos hx]
      have h5 : 1 ≤ exp (-x) := one_le_exp (by linarith)
      nlinarith
  have h3 : x * (exp x - 1) ≤ x ^ 2 * exp |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← sq_abs]
    calc _ ≤ |x| * (|x| * exp |x|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := by ring
  linarith

section One

variable {k : ℕ} {J : Type} [Countable J] {D : Fin k → J →₀ ℝ} {e : ℝ}

/-- The Gaussian vector. -/
def dl' (D : Fin k → J →₀ ℝ) (x : J → ℝ) : Fin k → ℝ := fun a => lc x (D a)

lemma meas_dl : Measurable (dl' D) := measurable_pi_iff.2 fun a => measurable_lc _

lemma dl_two (he : 0 < e) (hD : ∀ a, lc (D a) (D a) ≤ e) : Integrable (fun x => ‖dl' D x‖ ^ 2) (gInf J) ∧ ∫ x, ‖dl' D x‖ ^ 2 ∂gInf J ≤ k * e := by
  have hb : ∀ x, ‖dl' D x‖ ^ 2 ≤ ∑ a, lc x (D a) * lc x (D a) := fun x => by
    have h : ‖dl' D x‖ ≤ √(∑ a, lc x (D a) * lc x (D a)) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [Real.norm_eq_abs, sq_abs, pow_two]
      exact Finset.single_le_sum (f := fun a => lc x (D a) * lc x (D a)) (fun a _ => mul_self_nonneg _) (mem_univ a)
    calc _ ≤ √(∑ a, lc x (D a) * lc x (D a)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
  have i : Integrable (fun x => ∑ a, lc x (D a) * lc x (D a)) (gInf J) := integrable_finsetSum _ fun a _ => (lc_cov (D a) (D a)).1
  have i2 := i.mono' ((meas_dl (D := D)).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]; exact hb x)
  refine ⟨i2, (integral_mono i2 i hb).trans ?_⟩
  rw [integral_finsetSum _ fun a _ => (lc_cov (D a) (D a)).1]
  calc _ ≤ ∑ _a : Fin k, e := Finset.sum_le_sum fun a _ => by rw [(lc_cov (D a) (D a)).2]; exact hD a
    _ = _ := by simp

lemma dl_four (he : 0 < e) (hD : ∀ a, lc (D a) (D a) ≤ e) : Integrable (fun x => ‖dl' D x‖ ^ 4) (gInf J) ∧ ∫ x, ‖dl' D x‖ ^ 4 ∂gInf J ≤ k * (100 * e ^ 2) := by
  have hb : ∀ x, ‖dl' D x‖ ^ 4 ≤ ∑ a, lc x (D a) ^ 4 := fun x => by
    by_cases hk : k = 0
    · subst hk
      have : ‖dl' D x‖ = 0 := by rw [norm_eq_zero]; exact Subsingleton.elim _ _
      rw [this]; simp
    · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖dl' D x a‖
      have h : ‖dl' D x‖ ≤ ‖dl' D x a‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha
      calc _ ≤ ‖dl' D x a‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h 4
        _ = lc x (D a) ^ 4 := by rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]; rfl
        _ ≤ _ := Finset.single_le_sum (f := fun a => lc x (D a) ^ 4) (fun a _ => by positivity) (mem_univ a)
  have i : Integrable (fun x => ∑ a, lc x (D a) ^ 4) (gInf J) := integrable_finsetSum _ fun a _ => (lc_four (D a) (hD a)).1
  have i2 := i.mono' ((meas_dl (D := D)).norm.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]; exact hb x)
  refine ⟨i2, (integral_mono i2 i hb).trans ?_⟩
  rw [integral_finsetSum _ fun a _ => (lc_four (D a) (hD a)).1]
  calc _ ≤ ∑ _a : Fin k, 100 * e ^ 2 := Finset.sum_le_sum fun a _ => (lc_four (D a) (hD a)).2
    _ = _ := by simp

lemma dl_exp (he1 : e ≤ 1) (hD : ∀ a, lc (D a) (D a) ≤ e) {a : ℝ} (ha : 0 ≤ a) : Integrable (fun x => exp (a * ‖dl' D x‖)) (gInf J) ∧
    ∫ x, exp (a * ‖dl' D x‖) ∂gInf J ≤ 1 + k * (2 * exp (a ^ 2 / 2)) := by
  have := exp_norm (x := a) D fun b => (hD b).trans he1
  rw [abs_of_nonneg ha, mul_one] at this
  exact this

lemma lc_lin (f : J →₀ ℝ) : Integrable (fun x : J → ℝ => lc x f) (gInf J) ∧ ∫ x : J → ℝ, lc x f ∂gInf J = 0 := by
  have := lc_int (f := f) (g := fun x => x) measurable_id (IsGaussian.integrable_id (μ := gaussianReal 0 (lc f f).toNNReal) : Integrable (id : ℝ → ℝ) _)
  exact ⟨this.1, by rw [this.2]; exact integral_id_gaussianReal⟩

/-- The constant of `row_mgf`. -/
def cR (k : ℕ) (a : ℝ) : ℝ := a * (k + 1) + 2 * a ^ 2 * exp a * (50 * k + 3 / 2 * (1 + k * (2 * exp ((2 * a) ^ 2 / 2))))

lemma cR_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cR k a := by unfold cR; positivity

/-- **Exponential moments of one row**: the first order term has mean zero. -/
lemma row_mgf (he : 0 < e) (he1 : e ≤ 1) (hD : ∀ a, lc (D a) (D a) ≤ e) {x : (J → ℝ) → ℝ} (hx : Measurable x) (f : J →₀ ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ ξ, |x ξ - lc ξ f| ≤ a * (‖dl' D ξ‖ ^ 2 + e)) (h2 : ∀ ξ, |x ξ| ≤ a * (‖dl' D ξ‖ + e)) :
    Integrable (fun ξ => exp (x ξ)) (gInf J) ∧ ∫ ξ, exp (x ξ) ∂gInf J ≤ exp (cR k a * e) := by
  obtain ⟨i2, m2⟩ := dl_two he hD
  obtain ⟨i4, m4⟩ := dl_four he hD
  obtain ⟨iE, mE⟩ := dl_exp he1 hD (a := 2 * a) (by positivity)
  obtain ⟨iℓ, mℓ⟩ := lc_lin f
  have hb : ∀ ξ, exp (x ξ) ≤ 1 + lc ξ f + a * (‖dl' D ξ‖ ^ 2 + e) + 2 * a ^ 2 * exp a * ((2 * e)⁻¹ * ‖dl' D ξ‖ ^ 4 + 3 / 2 * e * exp (2 * a * ‖dl' D ξ‖)) := fun ξ => by
    set n := ‖dl' D ξ‖
    have hn : 0 ≤ n := norm_nonneg _
    set E := exp (a * n)
    have hE1 : 1 ≤ E := one_le_exp (by positivity)
    have hE2 : exp (2 * a * n) = E ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have b1 := exp_two_le (x ξ)
    have b2 : x ξ ≤ lc ξ f + a * (n ^ 2 + e) := by have := (abs_le.1 (h1 ξ)).2; linarith
    have b3 : x ξ ^ 2 * exp |x ξ| ≤ (a * (n + e)) ^ 2 * (exp a * E) := by
      refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 ξ) 2
      · rw [← exp_add]; refine exp_le_exp.2 ((h2 ξ).trans ?_); nlinarith
    have b4 : (n + e) ^ 2 * E ≤ 2 * ((2 * e)⁻¹ * n ^ 4 + 3 / 2 * e * E ^ 2) := by
      have c1 : n ^ 2 * E ≤ (2 * e)⁻¹ * n ^ 4 + e / 2 * E ^ 2 := by
        have : (2 * e)⁻¹ * n ^ 4 + e / 2 * E ^ 2 - n ^ 2 * E = (2 * e)⁻¹ * (n ^ 2 - e * E) ^ 2 := by field_simp; ring
        have h3 : 0 ≤ (2 * e)⁻¹ * (n ^ 2 - e * E) ^ 2 := by positivity
        linarith
      have c2 : e ^ 2 * E ≤ e * E ^ 2 := by
        have : e ^ 2 ≤ e := by nlinarith
        have h3 : E ≤ E ^ 2 := by nlinarith
        calc e ^ 2 * E ≤ e * E := mul_le_mul_of_nonneg_right this (by linarith)
          _ ≤ e * E ^ 2 := mul_le_mul_of_nonneg_left h3 he.le
      have c3 : (n + e) ^ 2 * E ≤ 2 * (n ^ 2 * E) + 2 * (e ^ 2 * E) := by
        have : (n + e) ^ 2 ≤ 2 * n ^ 2 + 2 * e ^ 2 := by nlinarith [sq_nonneg (n - e)]
        nlinarith
      linarith
    have b5 : (a * (n + e)) ^ 2 * (exp a * E) ≤ 2 * a ^ 2 * exp a * ((2 * e)⁻¹ * n ^ 4 + 3 / 2 * e * E ^ 2) := by
      calc _ = a ^ 2 * exp a * ((n + e) ^ 2 * E) := by ring
        _ ≤ a ^ 2 * exp a * (2 * ((2 * e)⁻¹ * n ^ 4 + 3 / 2 * e * E ^ 2)) := mul_le_mul_of_nonneg_left b4 (by positivity)
        _ = _ := by ring
    rw [hE2]; linarith
  have j1 : Integrable (fun ξ => 1 + lc ξ f) (gInf J) := (integrable_const _).add iℓ
  have j2 : Integrable (fun ξ => a * (‖dl' D ξ‖ ^ 2 + e)) (gInf J) := (i2.add (integrable_const _)).const_mul _
  have j3 : Integrable (fun ξ => 2 * a ^ 2 * exp a * ((2 * e)⁻¹ * ‖dl' D ξ‖ ^ 4 + 3 / 2 * e * exp (2 * a * ‖dl' D ξ‖))) (gInf J) :=
    ((i4.const_mul _).add (iE.const_mul _)).const_mul _
  have j12 : Integrable (fun ξ => 1 + lc ξ f + a * (‖dl' D ξ‖ ^ 2 + e)) (gInf J) := j1.add j2
  have jj := j12.add j3
  have ix : Integrable (fun ξ => exp (x ξ)) (gInf J) := jj.mono' hx.exp.aestronglyMeasurable (Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb ξ)
  refine ⟨ix, (integral_mono ix jj hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add j12 j3, integral_add j1 j2, integral_add (integrable_const _) iℓ, integral_const_mul, integral_const_mul,
    integral_add i2 (integrable_const _), integral_add (i4.const_mul _) (iE.const_mul _), integral_const_mul, integral_const_mul, mℓ]
  simp only [integral_const, probReal_univ, one_smul, add_zero]
  have c1 : a * (∫ ξ, ‖dl' D ξ‖ ^ 2 ∂gInf J + e) ≤ a * (k + 1) * e := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left m2 e) ha; linarith
  have c2 : (2 * e)⁻¹ * ∫ ξ, ‖dl' D ξ‖ ^ 4 ∂gInf J ≤ 50 * k * e := by
    refine (mul_le_mul_of_nonneg_left m4 (by positivity)).trans (le_of_eq ?_); field_simp; ring
  have c3 : 3 / 2 * e * ∫ ξ, exp (2 * a * ‖dl' D ξ‖) ∂gInf J ≤ 3 / 2 * e * (1 + k * (2 * exp ((2 * a) ^ 2 / 2))) := mul_le_mul_of_nonneg_left mE (by positivity)
  have c4 := mul_le_mul_of_nonneg_left (add_le_add c2 c3) (show 0 ≤ 2 * a ^ 2 * exp a by positivity)
  have c5 := Real.add_one_le_exp (cR k a * e)
  have c6 : cR k a * e = a * (k + 1) * e + 2 * a ^ 2 * exp a * (50 * k * e + 3 / 2 * e * (1 + k * (2 * exp ((2 * a) ^ 2 / 2)))) := by unfold cR; ring
  linarith

variable {u : (Fin k → ℝ) → ℝ} {G : (Fin k → ℝ) → Fin k → ℝ} {Hs : (Fin k → ℝ) → KM k} {L : ℝ} (hu : U3 u G Hs L)

/-- The exact change of one row. -/
def dR (u : (Fin k → ℝ) → ℝ) (D : Fin k → J →₀ ℝ) (y : Fin k → ℝ) (x : J → ℝ) : ℝ := u (y + dl' D x) - u y

/-- `½ tr(D²u(y) Cov)`. -/
def hC (Hs : (Fin k → ℝ) → KM k) (D : Fin k → J →₀ ℝ) (y : Fin k → ℝ) : ℝ := 1 / 2 * ∑ a, ∑ b, Hs y a b * lc (D a) (D b)

/-- The approximate change of one row. -/
def wR (G : (Fin k → ℝ) → Fin k → ℝ) (Hs : (Fin k → ℝ) → KM k) (D : Fin k → J →₀ ℝ) (y : Fin k → ℝ) (x : J → ℝ) : ℝ := G y ⬝ᵥ dl' D x + hC Hs D y

include hu

lemma hC_abs (he : 0 < e) (hD : ∀ a, lc (D a) (D a) ≤ e) (y : Fin k → ℝ) : |hC Hs D y| ≤ k ^ 2 * L * e := by
  unfold hC
  have h : |∑ a, ∑ b, Hs y a b * lc (D a) (D b)| ≤ ∑ _a : Fin k, ∑ _b : Fin k, L * e :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
      rw [abs_mul]; exact mul_le_mul (hu.bH _ _ _) (lc_abs_two _ _ (hD a) (hD b)) (abs_nonneg _) hu.L0))
  have h2 : ∑ _a : Fin k, ∑ _b : Fin k, L * e = k ^ 2 * L * e := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have := hu.L0
  have h3 : 0 ≤ k ^ 2 * L * e := by positivity
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

lemma G_abs (y δ : Fin k → ℝ) : |G y ⬝ᵥ δ| ≤ k * L * ‖δ‖ := by
  unfold dotProduct
  calc _ ≤ ∑ _a : Fin k, L * ‖δ‖ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
        rw [abs_mul]; exact mul_le_mul (hu.bG _ _) (by simpa using norm_le_pi_norm δ a) (abs_nonneg _) hu.L0)
    _ = _ := by simp; ring

omit hu in
lemma G_lc (y : Fin k → ℝ) (x : J → ℝ) : G y ⬝ᵥ dl' D x = lc x (∑ a, G y a • D a) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl

lemma meas_dR (y : Fin k → ℝ) : Measurable (dR u D y) := (hu.cont.measurable.comp (measurable_const.add meas_dl)).sub_const _

omit hu in
lemma meas_wR (y : Fin k → ℝ) : Measurable (wR G Hs D y) := by
  unfold wR; simp only [G_lc]; exact (measurable_lc _).add_const _

/-- The constant. -/
def aR (k : ℕ) (L s₀ : ℝ) : ℝ := s₀ * (L + k * L + k ^ 2 * L)

omit hu in
lemma smul_mgf {x : (J → ℝ) → ℝ} {g : J →₀ ℝ} {b s₀ s : ℝ} (hs : |s| ≤ s₀) (hb : 0 ≤ b) (he : 0 < e) (he1 : e ≤ 1) (hD : ∀ a, lc (D a) (D a) ≤ e) (hx : Measurable x)
    (h1 : ∀ ξ, |x ξ - lc ξ g| ≤ b * (‖dl' D ξ‖ ^ 2 + e)) (h2 : ∀ ξ, |x ξ| ≤ b * (‖dl' D ξ‖ + e)) :
    Integrable (fun ξ => exp (s * x ξ)) (gInf J) ∧ ∫ ξ, exp (s * x ξ) ∂gInf J ≤ exp (cR k (s₀ * b) * e) := by
  have hs0 := (abs_nonneg s).trans hs
  refine row_mgf he he1 hD (hx.const_mul s) (s • g) (by positivity) (fun ξ => ?_) fun ξ => ?_
  · rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul hs (h1 ξ) (abs_nonneg _) hs0
  · rw [abs_mul, mul_assoc]; exact mul_le_mul hs (h2 ξ) (abs_nonneg _) hs0

lemma dR_mgf {s₀ s : ℝ} (hs : |s| ≤ s₀) (he : 0 < e) (he1 : e ≤ 1) (hD : ∀ a, lc (D a) (D a) ≤ e) (y : Fin k → ℝ) :
    Integrable (fun ξ => exp (s * dR u D y ξ)) (gInf J) ∧ ∫ ξ, exp (s * dR u D y ξ) ∂gInf J ≤ exp (cR k (aR k L s₀) * e) := by
  have hL := hu.L0
  have hb : 0 ≤ L + k * L + k ^ 2 * L := by positivity
  refine smul_mgf (g := ∑ a, G y a • D a) hs hb he he1 hD (meas_dR hu y) (fun ξ => ?_) fun ξ => ?_
  · rw [← G_lc]
    refine (hu.t2 _ _).trans ?_
    have : L ≤ L + k * L + k ^ 2 * L := by have : 0 ≤ (k : ℝ) * L + k ^ 2 * L := by positivity
                                           linarith
    exact mul_le_mul this (le_add_of_nonneg_right he.le) (by positivity) hb
  · refine (hu.t1 _ _).trans ?_
    have : L ≤ L + k * L + k ^ 2 * L := by have : 0 ≤ (k : ℝ) * L + k ^ 2 * L := by positivity
                                           linarith
    exact mul_le_mul this (le_add_of_nonneg_right he.le) (norm_nonneg _) hb

lemma wR_mgf {s₀ s : ℝ} (hs : |s| ≤ s₀) (he : 0 < e) (he1 : e ≤ 1) (hD : ∀ a, lc (D a) (D a) ≤ e) (y : Fin k → ℝ) :
    Integrable (fun ξ => exp (s * wR G Hs D y ξ)) (gInf J) ∧ ∫ ξ, exp (s * wR G Hs D y ξ) ∂gInf J ≤ exp (cR k (aR k L s₀) * e) := by
  have hL := hu.L0
  have hb : 0 ≤ L + k * L + k ^ 2 * L := by positivity
  have hc := hC_abs hu he hD y
  refine smul_mgf (g := ∑ a, G y a • D a) hs hb he he1 hD (meas_wR y) (fun ξ => ?_) fun ξ => ?_
  · unfold wR; rw [G_lc, add_sub_cancel_left]
    refine hc.trans ?_
    have h1 : k ^ 2 * L ≤ L + k * L + k ^ 2 * L := by have : 0 ≤ L + (k : ℝ) * L := by positivity
                                                      linarith
    exact mul_le_mul h1 (le_add_of_nonneg_left (by positivity)) he.le hb
  · unfold wR
    refine (abs_add_le _ _).trans ((add_le_add (G_abs hu y _) hc).trans ?_)
    have hn := norm_nonneg (dl' D ξ)
    have h1 : 0 ≤ (L + k ^ 2 * L) * ‖dl' D ξ‖ + (L + k * L) * e := by positivity
    linarith

/-- **The remainder of one row.** -/
lemma row_rem (he : 0 < e) (he1 : e ≤ 1) (hD : ∀ a, lc (D a) (D a) ≤ e) (y : Fin k → ℝ) :
    Integrable (fun ξ => (dR u D y ξ - wR G Hs D y ξ) ^ 2) (gInf J) ∧
    ∫ ξ, (dR u D y ξ - wR G Hs D y ξ) ^ 2 ∂gInf J ≤ (200 * k + 2 * k ^ 4) * L ^ 2 * e ^ 2 ∧
    |∫ ξ, (dR u D y ξ - wR G Hs D y ξ) ∂gInf J| ≤ 51 * k * L * (e * √e) := by
  have hL := hu.L0
  obtain ⟨i2, m2⟩ := dl_two he hD
  obtain ⟨i4, m4⟩ := dl_four he hD
  have hc := hC_abs hu he hD y
  have mq : Measurable fun ξ => dR u D y ξ - wR G Hs D y ξ := (meas_dR hu y).sub (meas_wR y)
  have b1 : ∀ ξ, |dR u D y ξ - wR G Hs D y ξ| ≤ L * ‖dl' D ξ‖ ^ 2 + k ^ 2 * L * e := fun ξ => by
    have : dR u D y ξ - wR G Hs D y ξ = (u (y + dl' D ξ) - u y - G y ⬝ᵥ dl' D ξ) - hC Hs D y := by unfold dR wR; ring
    rw [this]; exact (abs_sub _ _).trans (add_le_add (hu.t2 _ _) hc)
  have b2 : ∀ ξ, (dR u D y ξ - wR G Hs D y ξ) ^ 2 ≤ 2 * L ^ 2 * ‖dl' D ξ‖ ^ 4 + 2 * k ^ 4 * L ^ 2 * e ^ 2 := fun ξ => by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (b1 ξ) 2).trans ?_
    nlinarith [sq_nonneg (L * ‖dl' D ξ‖ ^ 2 - k ^ 2 * L * e)]
  have j1 : Integrable (fun ξ => 2 * L ^ 2 * ‖dl' D ξ‖ ^ 4 + 2 * k ^ 4 * L ^ 2 * e ^ 2) (gInf J) := (i4.const_mul _).add (integrable_const _)
  have j2 : Integrable (fun ξ => (dR u D y ξ - wR G Hs D y ξ) ^ 2) (gInf J) := j1.mono' (mq.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact b2 ξ)
  refine ⟨j2, ?_, ?_⟩
  · refine (integral_mono j2 j1 b2).trans ?_
    rw [integral_add (i4.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left m4 (show 0 ≤ 2 * L ^ 2 by positivity)
    linarith
  · -- the second order term has mean `hC`
    have q2 : ∀ ξ, 1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ)) = 1 / 2 * ∑ a, ∑ b, Hs y a b * (lc ξ (D a) * lc ξ (D b)) := fun ξ => by
      congr 1
      unfold dotProduct mulVec dotProduct
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by simp only [dl']; ring
    have iab : ∀ a b, Integrable (fun ξ => Hs y a b * (lc ξ (D a) * lc ξ (D b))) (gInf J) := fun a b => (lc_cov (D a) (D b)).1.const_mul _
    have iq : Integrable (fun ξ => 1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ))) (gInf J) := by
      simp only [q2]; exact (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => iab a b).const_mul _
    have mq2 : ∫ ξ, 1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ)) ∂gInf J = hC Hs D y := by
      simp only [q2]
      rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => iab a b]
      unfold hC; congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => iab a b]
      exact Finset.sum_congr rfl fun b _ => by rw [integral_const_mul, (lc_cov (D a) (D b)).2]
    have ie : ∀ ξ, dR u D y ξ - wR G Hs D y ξ = (u (y + dl' D ξ) - u y - G y ⬝ᵥ dl' D ξ - 1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ))) +
        (1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ)) - hC Hs D y) := fun ξ => by unfold dR wR; ring
    have hse : 0 < √e := Real.sqrt_pos.2 he
    have hse2 : √e * √e = e := Real.mul_self_sqrt he.le
    have b3 : ∀ ξ, |u (y + dl' D ξ) - u y - G y ⬝ᵥ dl' D ξ - 1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ))| ≤ L / 2 * (√e * ‖dl' D ξ‖ ^ 2 + (√e)⁻¹ * ‖dl' D ξ‖ ^ 4) := fun ξ => by
      refine (hu.t3 _ _).trans ?_
      have h3 : ‖dl' D ξ‖ ^ 3 ≤ 1 / 2 * (√e * ‖dl' D ξ‖ ^ 2 + (√e)⁻¹ * ‖dl' D ξ‖ ^ 4) := by
        have : 1 / 2 * (√e * ‖dl' D ξ‖ ^ 2 + (√e)⁻¹ * ‖dl' D ξ‖ ^ 4) - ‖dl' D ξ‖ ^ 3 = 1 / 2 * (√e)⁻¹ * ‖dl' D ξ‖ ^ 2 * (‖dl' D ξ‖ - √e) ^ 2 := by field_simp; ring
        have h4 : 0 ≤ 1 / 2 * (√e)⁻¹ * ‖dl' D ξ‖ ^ 2 * (‖dl' D ξ‖ - √e) ^ 2 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left h3 hL; linarith
    have j3 : Integrable (fun ξ => L / 2 * (√e * ‖dl' D ξ‖ ^ 2 + (√e)⁻¹ * ‖dl' D ξ‖ ^ 4)) (gInf J) := ((i2.const_mul _).add (i4.const_mul _)).const_mul _
    have mt : Measurable fun ξ => u (y + dl' D ξ) - u y - G y ⬝ᵥ dl' D ξ - 1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ)) := by
      simp only [q2, G_lc]
      have a1 : Measurable fun ξ => u (y + dl' D ξ) - u y := meas_dR hu y
      exact (a1.sub (measurable_lc _)).sub ((Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ =>
        ((measurable_lc _).mul (measurable_lc _)).const_mul _).const_mul _)
    have j4 := j3.mono' mt.aestronglyMeasurable (Eventually.of_forall b3)
    simp only [ie]
    have iq' : Integrable (fun ξ => 1 / 2 * (dl' D ξ ⬝ᵥ (Hs y *ᵥ dl' D ξ)) - hC Hs D y) (gInf J) := iq.sub (integrable_const _)
    rw [integral_add j4 iq', integral_sub iq (integrable_const _), mq2]
    simp only [integral_const, probReal_univ, one_smul, sub_self, add_zero]
    refine (norm_integral_le_of_norm_le (G := ℝ) j3 (Eventually.of_forall b3)).trans ?_
    rw [integral_const_mul, integral_add (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul]
    have h5 : √e * ∫ ξ, ‖dl' D ξ‖ ^ 2 ∂gInf J ≤ k * (e * √e) := by
      refine (mul_le_mul_of_nonneg_left m2 hse.le).trans (le_of_eq ?_); ring
    have h6 : (√e)⁻¹ * ∫ ξ, ‖dl' D ξ‖ ^ 4 ∂gInf J ≤ 100 * k * (e * √e) := by
      refine (mul_le_mul_of_nonneg_left m4 (by positivity)).trans (le_of_eq ?_)
      field_simp; rw [Real.sq_sqrt he.le]; ring
    have h7 : 0 ≤ (k : ℝ) * (e * √e) := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add h5 h6) (show 0 ≤ L / 2 by positivity)
    refine this.trans ?_
    nlinarith [mul_nonneg hL h7]

omit hu in
lemma sum_mgf {x : ℕ → (J → ℝ) → ℝ} {s₀ M : ℝ} (h : ∀ i, ∀ s : ℝ, |s| ≤ s₀ → Integrable (fun ξ => exp (s * x i ξ)) (gInf J) ∧ ∫ ξ, exp (s * x i ξ) ∂gInf J ≤ exp M)
    (hx : ∀ i, Measurable (x i)) (hs₀ : 0 ≤ s₀) (n : ℕ) : Integrable (fun ζ : ℕ × J → ℝ => exp (s₀ * |∑ i ∈ range n, x i (rw' ζ i)|)) (gInf (ℕ × J)) ∧
      ∫ ζ : ℕ × J → ℝ, exp (s₀ * |∑ i ∈ range n, x i (rw' ζ i)|) ∂gInf (ℕ × J) ≤ 2 * exp (n * M) := by
  have h1 : ∀ s : ℝ, |s| ≤ s₀ → Integrable (fun ζ : ℕ × J → ℝ => exp (s * ∑ i ∈ range n, x i (rw' ζ i))) (gInf (ℕ × J)) ∧
      ∫ ζ : ℕ × J → ℝ, exp (s * ∑ i ∈ range n, x i (rw' ζ i)) ∂gInf (ℕ × J) ≤ exp (n * M) := fun s hs => by
    have e : ∀ ζ : ℕ × J → ℝ, exp (s * ∑ i ∈ range n, x i (rw' ζ i)) = ∏ i ∈ range n, exp (s * x i (rw' ζ i)) := fun ζ => by rw [Finset.mul_sum, exp_sum]
    obtain ⟨a, b⟩ := prod_rows (F := fun i ξ => exp (s * x i ξ)) (fun i => (h i s hs).1) n
    simp only [e]
    refine ⟨a, b.le.trans ?_⟩
    calc _ ≤ ∏ _i ∈ range n, exp M := Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le) fun i _ => (h i s hs).2
      _ = _ := by rw [Finset.prod_const, Finset.card_range, ← exp_nat_mul]
  obtain ⟨a1, b1⟩ := h1 s₀ (abs_of_nonneg hs₀).le
  obtain ⟨a2, b2⟩ := h1 (-s₀) (by rw [abs_neg, abs_of_nonneg hs₀])
  have hb : ∀ v : ℝ, exp (s₀ * |v|) ≤ exp (s₀ * v) + exp (-s₀ * v) := fun v => by
    rcases abs_cases v with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (exp_pos _).le
    · rw [mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
  have mS : Measurable fun ζ : ℕ × J → ℝ => ∑ i ∈ range n, x i (rw' ζ i) := Finset.measurable_fun_sum _ fun i _ => (hx i).comp (meas_rw i)
  have i := (a1.add a2).mono' (((mS.abs).const_mul s₀).exp).aestronglyMeasurable (Eventually.of_forall fun ζ => by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb _)
  refine ⟨i, (integral_mono i (a1.add a2) fun ζ => hb _).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add a1 a2]; linarith

/-- The sums over the rows. -/
def SE (u : (Fin k → ℝ) → ℝ) (D : Fin k → J →₀ ℝ) (y : ℕ → Fin k → ℝ) (n : ℕ) (ζ : ℕ × J → ℝ) : ℝ := ∑ i ∈ range n, dR u D (y i) (rw' ζ i)

/-- The approximate sums. -/
def SA (G : (Fin k → ℝ) → Fin k → ℝ) (Hs : (Fin k → ℝ) → KM k) (D : Fin k → J →₀ ℝ) (y : ℕ → Fin k → ℝ) (n : ℕ) (ζ : ℕ × J → ℝ) : ℝ :=
  ∑ i ∈ range n, wR G Hs D (y i) (rw' ζ i)

/-- **All rows.** -/
theorem rows_cmp (he : 0 < e) (he1 : e ≤ 1) (hD : ∀ a, lc (D a) (D a) ≤ e) (y : ℕ → Fin k → ℝ) (n : ℕ) :
    Integrable (fun ζ : ℕ × J → ℝ => (SE u D y n ζ - SA G Hs D y n ζ) ^ 2) (gInf (ℕ × J)) ∧
    ∫ ζ : ℕ × J → ℝ, (SE u D y n ζ - SA G Hs D y n ζ) ^ 2 ∂gInf (ℕ × J) ≤ n * ((200 * k + 2 * k ^ 4) * L ^ 2 * e ^ 2) + n ^ 2 * (51 * k * L) ^ 2 * e ^ 3 ∧
    ∀ s₀ : ℝ, 0 ≤ s₀ →
      (Integrable (fun ζ : ℕ × J → ℝ => exp (s₀ * |SE u D y n ζ|)) (gInf (ℕ × J)) ∧
        ∫ ζ : ℕ × J → ℝ, exp (s₀ * |SE u D y n ζ|) ∂gInf (ℕ × J) ≤ 2 * exp (n * (cR k (aR k L s₀) * e))) ∧
      (Integrable (fun ζ : ℕ × J → ℝ => exp (s₀ * |SA G Hs D y n ζ|)) (gInf (ℕ × J)) ∧
        ∫ ζ : ℕ × J → ℝ, exp (s₀ * |SA G Hs D y n ζ|) ∂gInf (ℕ × J) ≤ 2 * exp (n * (cR k (aR k L s₀) * e))) := by
  have hL := hu.L0
  have hr := fun i => row_rem (D := D) hu he he1 hD (y i)
  have h := sq_rows (q := fun i ξ => dR u D (y i) ξ - wR G Hs D (y i) ξ) (fun i => (meas_dR hu _).sub (meas_wR _)) (fun i => (hr i).1) (fun i => (hr i).2.1)
    (by positivity) (fun i => (hr i).2.2) n
  have e1 : ∀ ζ : ℕ × J → ℝ, SE u D y n ζ - SA G Hs D y n ζ = ∑ i ∈ range n, (dR u D (y i) (rw' ζ i) - wR G Hs D (y i) (rw' ζ i)) := fun ζ => by
    unfold SE SA; rw [Finset.sum_sub_distrib]
  simp only [e1]
  refine ⟨h.1, h.2.trans (le_of_eq ?_), fun s₀ hs₀ => ⟨?_, ?_⟩⟩
  · have : (e * √e) ^ 2 = e ^ 3 := by rw [mul_pow, Real.sq_sqrt he.le]; ring
    rw [mul_pow (51 * k * L), this]; ring
  · exact sum_mgf (x := fun i => dR u D (y i)) (fun i s hs => dR_mgf hu hs he he1 hD (y i)) (fun i => meas_dR hu _) hs₀ n
  · exact sum_mgf (x := fun i => wR G Hs D (y i)) (fun i s hs => wR_mgf hu hs he he1 hD (y i)) (fun i => meas_wR _) hs₀ n

end One

end GaussianComparison.Cascade.Cav
