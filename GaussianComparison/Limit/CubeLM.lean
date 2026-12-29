/-
Paper III, `thm:cubelm`: the local-minimum first moment for the hypercube.

The proof follows the paper.
* A minimiser `σ̂` of `|Xσ|²` over `{±1}^p` has no improving flip: `σ̂_j X_j·Xσ̂ ≤ |X_j|²` for every `j`.
* Off the event `{max_j |X_j|² ≥ (1+u)n/p}` (Chernoff, `chi2_upper_tail`), a union bound over `σ` and the sign
  symmetry of `X` reduce `{V₁ ≤ √s n}` to `2^p P(|X1|² ≤ sn, X_j·X1 ≤ (1+u)n/p ∀j)` (`cube_finite_bound`).
* With `G = √p X` standard and `G'` an independent copy, `G P + G' Q` (`P = 11ᵀ/p`, `Q = I − P`) has the law of `G`
  (`gaussV_map_lin`). Its row sums are those of `G`, and given `a = G1`, `(QG'ᵀa)/|a|` has the law of `g − ḡ1` for
  a standard `g ∈ ℝ^p`. This is the paper's conditioning on `v = X1`.
* `gauss_maxdev_le` bounds `P(max_j (g_j − ḡ) ≤ t)` by the rate `c(t + η)` up to two tails (exponential Chebyshev
  on cells of `ḡ`), and Cramér for `χ²_n` bounds the radial part (`chi2_lower_tail`).
* The buckets `(r_k, r_k + h]` use the rate at `r_k − h` (`bucket_bound`, `cube_step`), so continuity of `c` is not
  needed; the paper's proof was rewritten accordingly. Only `n/p → α` is used.

**Status: proved** (no `sorry`).
-/
import GaussianComparison.Limit.Cube
import GaussianComparison.Limit.SecMom

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Linear images of standard Gaussian vectors -/

/-- A linear map with orthonormal rows maps a standard Gaussian vector to a standard Gaussian vector. -/
lemma gaussV_map_lin {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (T : Matrix F E ℝ) (hT : T * Tᵀ = 1) :
    (gaussV (E := E) 1).map (fun g => T *ᵥ g) = gaussV (E := F) 1 := by
  have hcont : Continuous (fun g : E → ℝ => T *ᵥ g) := by
    refine continuous_pi fun f => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply, integral_map hcont.measurable.aemeasurable (by fun_prop)]
  let w : F → ℝ := fun f => L (Pi.single f 1)
  have hL_eq : ∀ x : F → ℝ, L x = ∑ f, w f * x f := fun x => by
    have hx : x = ∑ f, x f • Pi.single f (1 : ℝ) := by
      ext f; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let wT : E → ℝ := fun e => ∑ f, w f * T f e
  have hLT : ∀ g : E → ℝ, L (T *ᵥ g) = ∑ e, wT e * g e := fun g => by
    rw [hL_eq]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, wT, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  simp_rw [hLT, hL_eq]
  have hnorm : ∑ e, wT e ^ 2 = ∑ f, w f ^ 2 := by
    have h1 : ∀ e, wT e ^ 2 = ∑ f, ∑ f', w f * w f' * (T f e * T f' e) := fun e => by
      simp only [wT]
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ f', ∑ e, w f * w f' * (T f e * T f' e) = w f * w f' * (T * Tᵀ) f f' := fun f' => by
      rw [← Finset.mul_sum, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    simp_rw [h2, hT, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  have hcf1 := GaussianComparison.Static.integral_exp_lin_gaussV (E := E) 1 wT
  have hcf2 := GaussianComparison.Static.integral_exp_lin_gaussV (E := F) 1 w
  simp only [NNReal.coe_one, one_mul] at hcf1 hcf2
  rw [hcf1, hcf2, hnorm]

lemma measurePreserving_lin {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (T : Matrix F E ℝ) (hT : T * Tᵀ = 1) :
    MeasurePreserving (fun g => T *ᵥ g) (gaussV (E := E) 1) (gaussV (E := F) 1) := by
  refine ⟨?_, gaussV_map_lin T hT⟩
  refine measurable_pi_iff.2 fun f => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun e _ => measurable_const.mul (measurable_pi_apply e)

/-! ### One-dimensional Gaussian integrals -/

lemma integral_exp_Iic (lam b : ℝ) :
    ∫ x, (Set.Iic b).indicator (fun x => exp (lam * x)) x ∂ProbabilityTheory.gaussianReal 0 1 =
      exp (lam ^ 2 / 2) * PhiN (b - lam) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ x, ProbabilityTheory.gaussianPDFReal 0 1 x • (Set.Iic b).indicator (fun x => exp (lam * x)) x =
      exp (lam ^ 2 / 2) * (Set.Iic (b - lam)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (x - lam) := by
    intro x
    by_cases hx : x ≤ b
    · have hx' : x - lam ≤ b - lam := by linarith
      rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), Set.indicator_of_mem (Set.mem_Iic.2 hx')]
      simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
      rw [mul_comm (exp (lam ^ 2 / 2)), mul_assoc, mul_assoc, ← exp_add, ← exp_add]
      congr 2; ring
    · have hx' : ¬ x - lam ≤ b - lam := by intro h; exact hx (by linarith)
      rw [Set.indicator_of_notMem (by simpa using hx), Set.indicator_of_notMem (by simpa using hx')]
      simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => (Set.Iic (b - lam)).indicator
    (ProbabilityTheory.gaussianPDFReal 0 1) x) lam, integral_indicator measurableSet_Iic, ← PhiN_eq_integral]

lemma integral_exp_gauss (lam : ℝ) :
    ∫ x, exp (lam * x) ∂ProbabilityTheory.gaussianReal 0 1 = exp (lam ^ 2 / 2) := by
  have := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) lam
  simp only [ProbabilityTheory.mgf, id, NNReal.coe_one, zero_mul, zero_add, one_mul] at this
  rw [← this]

/-! ### Exponential Chebyshev for the empirical mean of a Gaussian vector -/

lemma gauss_markov_prod {p : ℕ} (S : Set ℝ) (hS : MeasurableSet S) (a lam : ℝ) (hlam : 0 ≤ lam) :
    (gaussV (E := Fin p) 1).real {g | p * a ≤ ∑ j, g j ∧ ∀ j, g j ∈ S} ≤
      (∫ x, S.indicator (fun x => exp (lam * (x - a))) x ∂ProbabilityTheory.gaussianReal 0 1) ^ p := by
  set φ : ℝ → ℝ := S.indicator (fun x => exp (lam * (x - a)))
  have hφ_int : Integrable φ (ProbabilityTheory.gaussianReal 0 1) := by
    have h1 : Integrable (fun x => exp (-lam * a) * exp (lam * x)) (ProbabilityTheory.gaussianReal 0 1) :=
      (ProbabilityTheory.integrable_exp_mul_gaussianReal lam).const_mul _
    have h2 : (fun x => exp (lam * (x - a))) = fun x => exp (-lam * a) * exp (lam * x) := by
      funext x; rw [← exp_add]; ring_nf
    rw [show φ = S.indicator (fun x => exp (lam * (x - a))) from rfl, h2]
    exact h1.indicator hS
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) x
  have hprod_int : Integrable (fun g : Fin p → ℝ => ∏ j, φ (g j)) (gaussV (E := Fin p) 1) :=
    Integrable.fintype_prod (f := fun _ => φ) fun _ => hφ_int
  have hA : MeasurableSet {g : Fin p → ℝ | p * a ≤ ∑ j, g j ∧ ∀ j, g j ∈ S} := by
    have h1 : MeasurableSet {g : Fin p → ℝ | (p : ℝ) * a ≤ ∑ j, g j} :=
      measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
    have h2 : {g : Fin p → ℝ | ∀ j, g j ∈ S} = ⋂ j, (fun g : Fin p → ℝ => g j) ⁻¹' S := by ext; simp
    have h3 : MeasurableSet {g : Fin p → ℝ | ∀ j, g j ∈ S} := by
      rw [h2]; exact MeasurableSet.iInter fun j => measurable_pi_apply j hS
    exact h1.inter h3
  calc (gaussV (E := Fin p) 1).real {g | p * a ≤ ∑ j, g j ∧ ∀ j, g j ∈ S}
      = ∫ g, {g : Fin p → ℝ | p * a ≤ ∑ j, g j ∧ ∀ j, g j ∈ S}.indicator 1 g ∂gaussV (E := Fin p) 1 := by
        rw [integral_indicator_one hA]
    _ ≤ ∫ g, ∏ j, φ (g j) ∂gaussV (E := Fin p) 1 := by
        refine integral_mono ((integrable_const 1).indicator hA) hprod_int fun g => ?_
        by_cases hg : g ∈ {g : Fin p → ℝ | p * a ≤ ∑ j, g j ∧ ∀ j, g j ∈ S}
        · rw [Set.indicator_of_mem hg]
          have hfac : ∀ j, φ (g j) = exp (lam * (g j - a)) := fun j =>
            Set.indicator_of_mem (hg.2 j) _
          simp_rw [hfac]
          rw [← Real.exp_sum]
          have : 0 ≤ ∑ j, lam * (g j - a) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_nonneg hlam (by linarith [hg.1])
          simpa using Real.one_le_exp this
        · rw [Set.indicator_of_notMem hg]
          exact Finset.prod_nonneg fun j _ => hφ_nn _
    _ = (∫ x, φ x ∂ProbabilityTheory.gaussianReal 0 1) ^ p := by
        rw [integral_fintype_prod_eq_pow (ι := Fin p) φ, Fintype.card_fin]

/-- `P(Σ g ≥ pM) ≤ e^{−pM²/2}`. -/
lemma gauss_mean_tail {p : ℕ} (M : ℝ) (hM : 0 ≤ M) :
    (gaussV (E := Fin p) 1).real {g | p * M ≤ ∑ j, g j} ≤ exp (-p * (M ^ 2 / 2)) := by
  have h := gauss_markov_prod (p := p) Set.univ MeasurableSet.univ M M hM
  simp only [Set.indicator_univ, Set.mem_univ, implies_true, and_true] at h
  refine h.trans (le_of_eq ?_)
  have h1 : (fun x => exp (M * (x - M))) = fun x => exp (-M * M) * exp (M * x) := by
    funext x; rw [← exp_add]; ring_nf
  rw [h1, integral_const_mul, integral_exp_gauss, ← exp_add, ← Real.exp_natCast_mul]
  congr 1; ring

/-- `P(g_j ≤ b ∀j) = Φ(b)^p`. -/
lemma gauss_box {p : ℕ} (b : ℝ) :
    (gaussV (E := Fin p) 1).real {g | ∀ j, g j ≤ b} = PhiN b ^ p := by
  have : {g : Fin p → ℝ | ∀ j, g j ≤ b} = Set.univ.pi fun _ => Set.Iic b := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
  rw [this, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, PhiN, measureReal_def]

/-- One cell: `P(Σg ≥ pa, g_j ≤ t + a ∀j) ≤ e^{−p c(t)}`. -/
lemma gauss_cell_cRate {p : ℕ} (hp : 0 < p) (a t : ℝ) :
    (gaussV (E := Fin p) 1).real {g | p * a ≤ ∑ j, g j ∧ ∀ j, g j ≤ t + a} ≤ exp (-p * cRate t) := by
  set Pr := (gaussV (E := Fin p) 1).real {g | p * a ≤ ∑ j, g j ∧ ∀ j, g j ≤ t + a}
  set G : ℝ → ℝ := fun l => l * a - l ^ 2 / 2 - log (PhiN (t + a - l))
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hbound : ∀ l ≥ 0, Pr ≤ exp (-p * G l) := by
    intro l hl
    have h := gauss_markov_prod (p := p) (Set.Iic (t + a)) measurableSet_Iic a l hl
    have h1 : (Set.Iic (t + a)).indicator (fun x => exp (l * (x - a))) =
        fun x => exp (-l * a) * (Set.Iic (t + a)).indicator (fun x => exp (l * x)) x := by
      funext x
      by_cases hx : x ≤ t + a
      · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), Set.indicator_of_mem (Set.mem_Iic.2 hx), ← exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (by simpa using hx), Set.indicator_of_notMem (by simpa using hx), mul_zero]
    rw [h1, integral_const_mul, integral_exp_Iic] at h
    refine h.trans (le_of_eq ?_)
    have hΦ := PhiN_pos (t + a - l)
    rw [show exp (-l * a) * (exp (l ^ 2 / 2) * PhiN (t + a - l)) =
      exp (-l * a + l ^ 2 / 2 + log (PhiN (t + a - l))) by
        rw [exp_add, exp_add, exp_log hΦ]; ring]
    rw [← Real.exp_natCast_mul]
    congr 1; simp only [G]; ring
  have hsup_ge : ∀ a', 0 ≤ sSup ((fun l => l * a' - l ^ 2 / 2 - log (PhiN (t + a' - l))) '' Set.Ici 0) := by
    intro a'
    by_cases hb : BddAbove ((fun l => l * a' - l ^ 2 / 2 - log (PhiN (t + a' - l))) '' Set.Ici 0)
    · refine le_csSup_of_le hb ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
      have := Real.log_nonpos (PhiN_pos _).le (PhiN_le_one (t + a'))
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
      linarith
    · rw [Real.sSup_of_not_bddAbove hb]
  have hc_le : cRate t ≤ sSup (G '' Set.Ici 0) := by
    refine csInf_le ⟨0, ?_⟩ ⟨a, rfl⟩
    rintro _ ⟨a', rfl⟩
    exact hsup_ge a'
  by_cases hPr : Pr ≤ 0
  · exact hPr.trans (exp_pos _).le
  push Not at hPr
  have hbdd : ∀ l ∈ Set.Ici (0 : ℝ), G l ≤ -log Pr / p := by
    intro l hl
    have h := hbound l hl
    have := Real.log_le_log hPr h
    rw [Real.log_exp] at this
    rw [le_div_iff₀ hp0]; linarith
  have hsup : sSup (G '' Set.Ici 0) ≤ -log Pr / p :=
    csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.2 le_rfl⟩) (by rintro _ ⟨l, hl, rfl⟩; exact hbdd l hl)
  have : log Pr ≤ -p * cRate t := by
    have h1 : cRate t ≤ -log Pr / p := hc_le.trans hsup
    rw [le_div_iff₀ hp0] at h1; linarith
  calc Pr = exp (log Pr) := (exp_log hPr).symm
    _ ≤ exp (-p * cRate t) := exp_le_exp.2 this

/-- **The rate of `max_j (g_j − ḡ) ≤ t`.** -/
lemma gauss_maxdev_le {p : ℕ} (hp : 0 < p) {t M η : ℝ} (hM : 0 < M) (hη : 0 < η) (K : ℕ)
    (hK : 2 * M ≤ K * η) :
    (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ i, g i) / p ≤ t} ≤
      exp (-p * (M ^ 2 / 2)) + PhiN (t - M) ^ p + K * exp (-p * cRate (t + η)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set A : Set (Fin p → ℝ) := {g | p * M ≤ ∑ j, g j}
  set B : Set (Fin p → ℝ) := {g | ∀ j, g j ≤ t - M}
  set C : ℕ → Set (Fin p → ℝ) := fun k =>
    {g | p * (-M + k * η) ≤ ∑ j, g j ∧ ∀ j, g j ≤ (t + η) + (-M + k * η)}
  have hsub : {g : Fin p → ℝ | ∀ j, g j - (∑ i, g i) / p ≤ t} ⊆ A ∪ B ∪ ⋃ k ∈ Finset.range K, C k := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    set m := (∑ i, g i) / p
    have hsum : ∑ i, g i = p * m := by simp only [m]; field_simp
    by_cases h1 : M ≤ m
    · left; left; simp only [A, Set.mem_ofPred_eq, hsum]; nlinarith
    by_cases h2 : m < -M
    · left; right; simp only [B, Set.mem_ofPred_eq]; intro j; linarith [hg j]
    push Not at h1 h2
    right
    set k := ⌊(m + M) / η⌋₊
    have hk0 : 0 ≤ (m + M) / η := div_nonneg (by linarith) hη.le
    have hk1 : (k : ℝ) ≤ (m + M) / η := Nat.floor_le hk0
    have hk2 : (m + M) / η < k + 1 := Nat.lt_floor_add_one _
    have hkK : k < K := by
      have : (m + M) / η < K := by
        rw [div_lt_iff₀ hη]; nlinarith
      exact_mod_cast (Nat.floor_lt hk0).2 this
    refine Set.mem_biUnion (Finset.mem_range.2 hkK) ?_
    have hlo : -M + k * η ≤ m := by
      have := (le_div_iff₀ hη).1 hk1; linarith
    have hhi : m < -M + k * η + η := by
      have := (div_lt_iff₀ hη).1 hk2; nlinarith
    refine ⟨by rw [hsum]; exact mul_le_mul_of_nonneg_left hlo hp0.le, fun j => ?_⟩
    linarith [hg j]
  calc (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ i, g i) / p ≤ t}
      ≤ (gaussV (E := Fin p) 1).real (A ∪ B ∪ ⋃ k ∈ Finset.range K, C k) := measureReal_mono hsub
    _ ≤ (gaussV (E := Fin p) 1).real A + (gaussV (E := Fin p) 1).real B +
          ∑ k ∈ Finset.range K, (gaussV (E := Fin p) 1).real (C k) := by
        refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) ?_)
        exact measureReal_biUnion_finset_le _ _
    _ ≤ exp (-p * (M ^ 2 / 2)) + PhiN (t - M) ^ p + K * exp (-p * cRate (t + η)) := by
        refine add_le_add (add_le_add (gauss_mean_tail M hM.le) (gauss_box _).le) ?_
        calc ∑ k ∈ Finset.range K, (gaussV (E := Fin p) 1).real (C k)
            ≤ ∑ k ∈ Finset.range K, exp (-p * cRate (t + η)) :=
              Finset.sum_le_sum fun k _ => gauss_cell_cRate hp _ _
          _ = K * exp (-p * cRate (t + η)) := by simp

/-! ### The two-copy decomposition of a Gaussian matrix -/

/-- Row sums `a_i = Σ_k G_{ik}`. -/
def rs {n p : ℕ} (G : Fin n × Fin p → ℝ) (i : Fin n) : ℝ := ∑ k, G (i, k)

/-- `|a|² = Σ_i a_i²`. -/
def sqa {n p : ℕ} (G : Fin n × Fin p → ℝ) : ℝ := ∑ i, rs G i ^ 2

lemma measurable_rs {n p : ℕ} (i : Fin n) : Measurable fun G : Fin n × Fin p → ℝ => rs G i :=
  Finset.measurable_sum _ fun k _ => measurable_pi_apply _

lemma measurable_sqa {n p : ℕ} : Measurable fun G : Fin n × Fin p → ℝ => sqa G :=
  Finset.measurable_sum _ fun i _ => (measurable_rs i).pow_const 2

lemma sum_ite_mul_ite {n p : ℕ} (x x' : Fin n) (A B : Fin p → ℝ) :
    ∑ y : Fin n × Fin p, (if x = y.1 then A y.2 else 0) * (if x' = y.1 then B y.2 else 0) =
      if x = x' then ∑ k, A k * B k else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : x = x'
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : x = i
    · subst hi
      have h' : ¬ x' = x := fun e => h e.symm
      simp [h']
    · simp [hi]

/-- The law of `a/√p`: `T₁ G = (rs G i/√p)_i`. -/
def T1 (n p : ℕ) : Matrix (Fin n) (Fin n × Fin p) ℝ := fun i y => if i = y.1 then (√(p : ℝ))⁻¹ else 0

lemma T1_orth {n p : ℕ} (hp : 0 < p) : T1 n p * (T1 n p)ᵀ = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, T1]
  rw [sum_ite_mul_ite i i' (fun _ => (√(p : ℝ))⁻¹) (fun _ => (√(p : ℝ))⁻¹)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply]
  split_ifs
  · rw [← mul_inv, mul_self_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ (Nat.cast_pos.2 hp).ne']
  · rfl

lemma T1_mulVec {n p : ℕ} (G : Fin n × Fin p → ℝ) (i : Fin n) : (T1 n p *ᵥ G) i = rs G i / √(p : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, T1, rs, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp [Finset.mul_sum, div_eq_inv_mul]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma gauss_sqa_le {n p : ℕ} (hp : 0 < p) (ρ : ℝ) :
    (gaussV (E := Fin n × Fin p) 1).real {G | sqa G ≤ ρ * p} =
      (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ ρ} := by
  have hmp := measurePreserving_lin (T1 n p) (T1_orth hp)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hset : {G : Fin n × Fin p → ℝ | sqa G ≤ ρ * p} =
      (fun G => T1 n p *ᵥ G) ⁻¹' {w | ∑ i, w i ^ 2 ≤ ρ} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, T1_mulVec, div_pow, sq_sqrt hp0.le, sqa]
    rw [← Finset.sum_div, div_le_iff₀ hp0]
  rw [hset, hmp.measureReal_preimage]
  exact (measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
    measurable_const).nullMeasurableSet

/-- The two-copy map `(G, G') ↦ GP + G'Q`. -/
def T2 (n p : ℕ) : Matrix (Fin n × Fin p) ((Fin n × Fin p) ⊕ (Fin n × Fin p)) ℝ := fun x z =>
  match z with
  | Sum.inl y => if x.1 = y.1 then (p : ℝ)⁻¹ else 0
  | Sum.inr y => if x.1 = y.1 then (if x.2 = y.2 then 1 else 0) - (p : ℝ)⁻¹ else 0

lemma T2_orth {n p : ℕ} (hp : 0 < p) : T2 n p * (T2 n p)ᵀ = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  ext x x'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, T2]
  rw [sum_ite_mul_ite x.1 x'.1 (fun _ => (p : ℝ)⁻¹) (fun _ => (p : ℝ)⁻¹),
    sum_ite_mul_ite x.1 x'.1 (fun k => (if x.2 = k then 1 else 0) - (p : ℝ)⁻¹)
      (fun k => (if x'.2 = k then 1 else 0) - (p : ℝ)⁻¹)]
  rw [Matrix.one_apply]
  by_cases h1 : x.1 = x'.1
  · rw [if_pos h1, if_pos h1]
    have hsum : ∑ k : Fin p, ((if x.2 = k then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
        ((if x'.2 = k then 1 else 0) - (p : ℝ)⁻¹) =
        (if x.2 = x'.2 then 1 else 0) - 2 * (p : ℝ)⁻¹ + (p : ℝ)⁻¹ := by
      have e : ∀ k : Fin p, ((if x.2 = k then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
          ((if x'.2 = k then 1 else 0) - (p : ℝ)⁻¹) =
          (if x.2 = k then (if x'.2 = k then 1 else 0) else 0) - (p : ℝ)⁻¹ * (if x.2 = k then 1 else 0) -
            (p : ℝ)⁻¹ * (if x'.2 = k then 1 else 0) + (p : ℝ)⁻¹ ^ 2 := fun k => by
        split_ifs <;> ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      by_cases h2 : x.2 = x'.2
      · simp only [h2, ite_true]; field_simp; ring
      · have h2' : ¬ x'.2 = x.2 := fun e => h2 e.symm
        simp only [h2, h2', ite_false]; field_simp; ring
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hx : (x = x') ↔ (x.2 = x'.2) := ⟨fun h => h ▸ rfl, fun h => Prod.ext h1 h⟩
    by_cases h2 : x.2 = x'.2
    · rw [if_pos h2, if_pos (hx.2 h2)]; field_simp; ring
    · rw [if_neg h2, if_neg (fun h => h2 (hx.1 h))]; field_simp; ring
  · rw [if_neg h1, if_neg h1, if_neg (fun h : x = x' => h1 (congrArg Prod.fst h))]; ring

lemma T2_apply {n p : ℕ} (G G' : Fin n × Fin p → ℝ) (x : Fin n × Fin p) :
    (T2 n p *ᵥ (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm
      (G, G')) x = rs G x.1 / p + G' x - rs G' x.1 / p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, T2]
  have h1 : ∀ y : Fin n × Fin p, (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm (G, G') (Sum.inl y) = G y := fun y => rfl
  have h2 : ∀ y : Fin n × Fin p, (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm (G, G') (Sum.inr y) = G' y := fun y => rfl
  simp only [h1, h2, Fintype.sum_prod_type, ite_mul, zero_mul, rs]
  rw [Finset.sum_eq_single x.1, Finset.sum_eq_single x.1]
  · simp only [ite_true, sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ]
    rw [Finset.sum_div, Finset.sum_div]
    simp only [div_eq_inv_mul]
    ring
  all_goals first
    | (intro b _ hb; simp [Ne.symm hb])
    | simp

lemma measurePreserving_two_copy {n p : ℕ} (hp : 0 < p) :
    MeasurePreserving (fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) =>
      T2 n p *ᵥ (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm z)
      ((gaussV (E := Fin n × Fin p) 1).prod (gaussV (E := Fin n × Fin p) 1)) (gaussV (E := Fin n × Fin p) 1) :=
  (measurePreserving_lin (T2 n p) (T2_orth hp)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) =>
      ProbabilityTheory.gaussianReal 0 1))

/-- `ξ_k = Σ_i a_i G'_{ik}/|a|`. -/
def T3 {n p : ℕ} (a : Fin n → ℝ) : Matrix (Fin p) (Fin n × Fin p) ℝ := fun j y =>
  if j = y.2 then a y.1 / √(∑ i, a i ^ 2) else 0

lemma T3_orth {n p : ℕ} (a : Fin n → ℝ) (ha : 0 < ∑ i, a i ^ 2) :
    T3 (p := p) a * (T3 (p := p) a)ᵀ = (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, T3, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]
  by_cases h : j = j'
  · subst h
    simp only [ite_true, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      have hS : √(∑ i, a i ^ 2) * √(∑ i, a i ^ 2) = ∑ i, a i ^ 2 := mul_self_sqrt ha.le
      simp_rw [div_mul_div_comm, hS, ← pow_two]
      rw [← Finset.sum_div, div_self ha.ne']
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases hk : j = k
    · subst hk
      have h' : ¬ j' = j := fun e => h e.symm
      simp [h']
    · simp [hk]

lemma T3_mulVec {n p : ℕ} (a : Fin n → ℝ) (G' : Fin n × Fin p → ℝ) (j : Fin p) :
    (T3 (p := p) a *ᵥ G') j = (∑ i, a i * G' (i, j)) / √(∑ i, a i ^ 2) := by
  simp only [Matrix.mulVec, dotProduct, T3, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma two_copy_rs {n p : ℕ} (hp : 0 < p) (G G' : Fin n × Fin p → ℝ) (i : Fin n) :
    rs (fun x : Fin n × Fin p => rs G x.1 / p + G' x - rs G' x.1 / p) i = rs G i := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  simp only [rs]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma two_copy_field {n p : ℕ} (hp : 0 < p) (G G' : Fin n × Fin p → ℝ) (hG : 0 < sqa G) (j : Fin p) :
    ∑ i, (rs G i / p + G' (i, j) - rs G' i / p) * rs G i =
      sqa G / p + √(sqa G) * ((T3 (p := p) (rs G) *ᵥ G') j - (∑ k, (T3 (p := p) (rs G) *ᵥ G') k) / p) := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  have hs : √(sqa G) ≠ 0 := (Real.sqrt_pos.2 hG).ne'
  simp only [T3_mulVec]
  rw [← Finset.sum_div]
  have hsw : ∑ k, ∑ i, rs G i * G' (i, k) = ∑ i, rs G i * rs G' i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; rfl
  rw [hsw]
  have hL : ∑ i, (rs G i / p + G' (i, j) - rs G' i / p) * rs G i =
      sqa G / p + ∑ i, rs G i * G' (i, j) - (∑ i, rs G i * rs G' i) / p := by
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, sqa, Finset.sum_div]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL]
  have hsq : √(∑ i, rs G i ^ 2) = √(sqa G) := rfl
  rw [hsq]
  field_simp
  ring

/-- **Key bound.** For `r(G) = |G1|²/(np)` in `(r_lo, r_hi]` and the no-improving-flip condition, the
probability factorises into a radial and an angular part. -/
lemma key_bound {n p : ℕ} (hp : 0 < p) {rlo rhi C : ℝ} (hrlo : 0 < rlo) (hn : 0 < n)
    (hC : n * rhi ≤ C * p) :
    (gaussV (E := Fin n × Fin p) 1).real {G | rlo * n * p < sqa G ∧ sqa G ≤ rhi * n * p ∧
        ∀ j, ∑ i, G (i, j) * rs G i ≤ C * p} ≤
      (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ rhi * n} *
      (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ k, g k) / p ≤ (C * p - n * rlo) / √(rlo * n * p)} := by
  set μ := gaussV (E := Fin n × Fin p) 1
  set τ := (C * p - n * rlo) / √(rlo * n * p)
  set D : Set (Fin p → ℝ) := {g | ∀ j, g j - (∑ k, g k) / p ≤ τ}
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hD : MeasurableSet D := by
    have : D = ⋂ j, {g : Fin p → ℝ | g j - (∑ k, g k) / p ≤ τ} := by
      ext; simp only [D, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    have h1 : Measurable fun g : Fin p → ℝ => ∑ k, g k := Finset.measurable_sum _ fun k _ => measurable_pi_apply k
    exact (measurable_pi_apply j).sub (h1.div_const _)
  set S : Set (Fin n × Fin p → ℝ) := {G | rlo * n * p < sqa G ∧ sqa G ≤ rhi * n * p ∧
    ∀ j, ∑ i, G (i, j) * rs G i ≤ C * p}
  have hS : MeasurableSet S := by
    have hS' : S = {G | rlo * n * p < sqa G} ∩ ({G | sqa G ≤ rhi * n * p} ∩
        ⋂ j, {G | ∑ i, G (i, j) * rs G i ≤ C * p}) := by
      ext; simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hS']
    refine (measurableSet_lt measurable_const measurable_sqa).inter
      ((measurableSet_le measurable_sqa measurable_const).inter ?_)
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).mul (measurable_rs i)
  have hmp := measurePreserving_two_copy (n := n) hp
  set Φ := fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) =>
    T2 n p *ᵥ (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin p) ⊕ (Fin n × Fin p) => ℝ)).symm z
  set U : Set ((Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ)) := {z | rlo * n * p < sqa z.1 ∧
    sqa z.1 ≤ rhi * n * p ∧ z.2 ∈ (fun G' => T3 (p := p) (rs z.1) *ᵥ G') ⁻¹' D}
  -- the preimage of `S` lies in `U`
  have hsub : Φ ⁻¹' S ⊆ U := by
    rintro ⟨G, G'⟩ ⟨h1, h2, h3⟩
    have hΦ : Φ (G, G') = fun x => rs G x.1 / p + G' x - rs G' x.1 / p := funext fun x => T2_apply G G' x
    have hrs : ∀ i, rs (Φ (G, G')) i = rs G i := fun i => by rw [hΦ]; exact two_copy_rs hp G G' i
    have hsqa : sqa (Φ (G, G')) = sqa G := by simp only [sqa, hrs]
    rw [hsqa] at h1 h2
    have hG : 0 < sqa G := lt_of_le_of_lt (by positivity) h1
    refine ⟨h1, h2, fun j => ?_⟩
    have h3j := h3 j
    simp only [hrs] at h3j
    rw [hΦ] at h3j
    simp only at h3j
    rw [two_copy_field hp G G' hG j] at h3j
    set ξ := T3 (p := p) (rs G) *ᵥ G'
    have hsq : 0 < √(sqa G) := Real.sqrt_pos.2 hG
    have hlo : 0 < √(rlo * n * p) := Real.sqrt_pos.2 (by positivity)
    have hnum : 0 ≤ C * p - sqa G / p := by
      rw [sub_nonneg, div_le_iff₀ hp0]; nlinarith
    have hstep : ξ j - (∑ k, ξ k) / p ≤ (C * p - sqa G / p) / √(sqa G) := by
      rw [le_div_iff₀ hsq]; linarith
    refine hstep.trans ?_
    have hnum' : C * p - sqa G / p ≤ C * p - n * rlo := by
      have : n * rlo ≤ sqa G / p := by rw [le_div_iff₀ hp0]; nlinarith
      linarith
    have hden : √(rlo * n * p) ≤ √(sqa G) := Real.sqrt_le_sqrt h1.le
    calc (C * p - sqa G / p) / √(sqa G) ≤ (C * p - n * rlo) / √(sqa G) :=
          div_le_div_of_nonneg_right hnum' hsq.le
      _ ≤ (C * p - n * rlo) / √(rlo * n * p) :=
          div_le_div_of_nonneg_left (hnum.trans hnum') hlo hden
  -- measurability of `U`
  have hU : MeasurableSet U := by
    have hξ : ∀ j, Measurable fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) =>
        (T3 (p := p) (rs z.1) *ᵥ z.2) j := fun j => by
      simp only [T3_mulVec]
      have hr : ∀ i, Measurable fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) => rs z.1 i :=
        fun i => (measurable_rs i).comp measurable_fst
      have hnum : Measurable fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) =>
          ∑ i, rs z.1 i * z.2 (i, j) :=
        Finset.measurable_sum _ fun i _ => (hr i).mul ((measurable_pi_apply _).comp measurable_snd)
      have hden : Measurable fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) => √(∑ i, rs z.1 i ^ 2) :=
        (Finset.measurable_sum _ fun i _ => (hr i).pow_const 2).sqrt
      exact hnum.div hden
    have hU' : U = {z | rlo * n * p < sqa z.1} ∩ ({z | sqa z.1 ≤ rhi * n * p} ∩
        ⋂ j, {z | (T3 (p := p) (rs z.1) *ᵥ z.2) j - (∑ k, (T3 (p := p) (rs z.1) *ᵥ z.2) k) / p ≤ τ}) := by
      ext; simp only [U, D, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hU']
    have hsq1 : Measurable fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) => sqa z.1 :=
      measurable_sqa.comp measurable_fst
    refine (measurableSet_lt measurable_const hsq1).inter ((measurableSet_le hsq1 measurable_const).inter ?_)
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    have hs : Measurable fun z : (Fin n × Fin p → ℝ) × (Fin n × Fin p → ℝ) =>
        ∑ k, (T3 (p := p) (rs z.1) *ᵥ z.2) k := Finset.measurable_sum _ fun k _ => hξ k
    exact (hξ j).sub (hs.div_const _)
  -- Fubini
  have hslice : ∀ G : Fin n × Fin p → ℝ, μ (Prod.mk G ⁻¹' U) ≤
      {G : Fin n × Fin p → ℝ | sqa G ≤ rhi * n * p}.indicator (fun _ => (gaussV (E := Fin p) 1) D) G := by
    intro G
    by_cases hG : rlo * n * p < sqa G ∧ sqa G ≤ rhi * n * p
    · rw [Set.indicator_of_mem (show G ∈ {G : Fin n × Fin p → ℝ | sqa G ≤ rhi * n * p} from hG.2)]
      have hpos : 0 < ∑ i, rs G i ^ 2 := lt_of_le_of_lt (by positivity) hG.1
      have hT3 := measurePreserving_lin (T3 (p := p) (rs G)) (T3_orth (rs G) hpos)
      have : Prod.mk G ⁻¹' U = (fun G' => T3 (p := p) (rs G) *ᵥ G') ⁻¹' D := by
        ext G'; simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, hG.1, hG.2, true_and]
      rw [this, hT3.measure_preimage hD.nullMeasurableSet]
    · have : Prod.mk G ⁻¹' U = ∅ := by
        ext G'; simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hG ⟨h.1, h.2.1⟩
      rw [this, measure_empty]; simp
  have hprod : (μ.prod μ) U ≤ (gaussV (E := Fin p) 1) D * μ {G | sqa G ≤ rhi * n * p} := by
    rw [Measure.prod_apply hU]
    calc ∫⁻ G, μ (Prod.mk G ⁻¹' U) ∂μ
        ≤ ∫⁻ G, {G : Fin n × Fin p → ℝ | sqa G ≤ rhi * n * p}.indicator
            (fun _ => (gaussV (E := Fin p) 1) D) G ∂μ := lintegral_mono hslice
      _ = (gaussV (E := Fin p) 1) D * μ {G | sqa G ≤ rhi * n * p} := by
          rw [lintegral_indicator_const (measurableSet_le measurable_sqa measurable_const)]
  have hS_eq : μ.real S = (μ.prod μ).real (Φ ⁻¹' S) := (hmp.measureReal_preimage hS.nullMeasurableSet).symm
  have hrad : μ.real {G | sqa G ≤ rhi * n * p} = (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ rhi * n} :=
    by simpa [mul_assoc] using gauss_sqa_le (n := n) hp (rhi * n)
  calc μ.real S = (μ.prod μ).real (Φ ⁻¹' S) := hS_eq
    _ ≤ (μ.prod μ).real U := measureReal_mono hsub
    _ ≤ ((gaussV (E := Fin p) 1) D * μ {G | sqa G ≤ rhi * n * p}).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hprod
    _ = (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ rhi * n} * (gaussV (E := Fin p) 1).real D := by
        rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def, hrad]

/-! ### From the noise to the Gaussian matrix -/

/-- The entries `G = √p X` of the Gaussian matrix. -/
def Gof {n p : ℕ} (ω : Noise n p 1 → ℝ) : Fin n × Fin p → ℝ := fun x => ω (Sum.inl x)

def T0 (n p : ℕ) : Matrix (Fin n × Fin p) (Noise n p 1) ℝ := fun x e => if e = Sum.inl x then 1 else 0

lemma T0_orth {n p : ℕ} : T0 n p * (T0 n p)ᵀ = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, T0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.one_apply, Sum.inl.injEq]

lemma measurePreserving_Gof {n p : ℕ} :
    MeasurePreserving (Gof (n := n) (p := p)) (gam n p 1) (gaussV (E := Fin n × Fin p) 1) := by
  have h : Gof (n := n) (p := p) = fun ω => T0 n p *ᵥ ω := by
    funext ω x
    simp only [Gof, Matrix.mulVec, dotProduct, T0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h]
  exact measurePreserving_lin (T0 n p) T0_orth

lemma Xc_apply_Gof {n p : ℕ} (ω : Noise n p 1 → ℝ) (i : Fin n) (j : Fin p) :
    Xc ω i j = Gof ω (i, j) / √(p : ℝ) := by
  simp only [Xc, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul, Gof]
  ring

/-! ### Chi-square upper tail -/

lemma integral_exp_sq_gauss {θ : ℝ} (hθ : 0 < 1 + 2 * θ) :
    ∫ x, exp (-θ * x ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 = (1 + 2 * θ) ^ (-(1 / 2 : ℝ)) := by
  set s := √(1 + 2 * θ)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hθ
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : ∀ x, ProbabilityTheory.gaussianPDFReal 0 1 x • exp (-θ * x ^ 2) =
      ProbabilityTheory.gaussianPDFReal 0 1 (s * x) := fun x => by
    simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one, mul_assoc,
      ← exp_add]
    congr 2
    rw [mul_pow, Real.sq_sqrt hθ.le]
    ring
  simp_rw [hpdf]
  rw [Measure.integral_comp_mul_left (fun u => ProbabilityTheory.gaussianPDFReal 0 1 u) s]
  rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := 1) one_ne_zero,
    smul_eq_mul, mul_one, abs_inv, abs_of_pos hs_pos]
  simp only [s]
  rw [Real.rpow_neg hθ.le, ← Real.sqrt_eq_rpow]

lemma chi2_upper_tail {n : ℕ} {u : ℝ} (hu : 0 < u) :
    (gaussV (E := Fin n) 1).real {h | n * (1 + u) ≤ ∑ i, h i ^ 2} ≤
      exp (-(n : ℝ) * (u - log (1 + u)) / 2) := by
  set θ := -(u / (2 * (1 + u)))
  have hu1 : 0 < 1 + u := by linarith
  have h12θ : 1 + 2 * θ = (1 + u)⁻¹ := by simp only [θ]; field_simp; ring
  have hθpos : 0 < 1 + 2 * θ := by rw [h12θ]; positivity
  have h1 : ∫ x, exp (-θ * x ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 = (1 + u) ^ (1 / 2 : ℝ) := by
    rw [integral_exp_sq_gauss hθpos, h12θ, Real.inv_rpow hu1.le, ← Real.rpow_neg hu1.le, neg_neg]
  have hint1 : Integrable (fun x => exp (-θ * x ^ 2)) (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact (Real.rpow_pos_of_pos hu1 _).ne')
  have hint : Integrable (fun h : Fin n → ℝ => ∏ i, exp (-θ * h i ^ 2)) (gaussV (E := Fin n) 1) :=
    Integrable.fintype_prod (f := fun _ x => exp (-θ * x ^ 2)) fun _ => hint1
  have hmgf : ∫ h : Fin n → ℝ, ∏ i, exp (-θ * h i ^ 2) ∂gaussV (E := Fin n) 1 = ((1 + u) ^ (1 / 2 : ℝ)) ^ n := by
    rw [integral_fintype_prod_eq_pow (ι := Fin n) (fun x => exp (-θ * x ^ 2)), h1, Fintype.card_fin]
  have hms : MeasurableSet {h : Fin n → ℝ | n * (1 + u) ≤ ∑ i, h i ^ 2} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
  have hmarkov : exp (-θ * (n * (1 + u))) * (gaussV (E := Fin n) 1).real {h | n * (1 + u) ≤ ∑ i, h i ^ 2} ≤
      ((1 + u) ^ (1 / 2 : ℝ)) ^ n := by
    rw [← hmgf]
    calc exp (-θ * (n * (1 + u))) * (gaussV (E := Fin n) 1).real {h | n * (1 + u) ≤ ∑ i, h i ^ 2}
        = ∫ _h in {h : Fin n → ℝ | n * (1 + u) ≤ ∑ i, h i ^ 2}, exp (-θ * (n * (1 + u))) ∂gaussV (E := Fin n) 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ h in {h : Fin n → ℝ | n * (1 + u) ≤ ∑ i, h i ^ 2}, ∏ i, exp (-θ * h i ^ 2) ∂gaussV (E := Fin n) 1 := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hms fun h hh => ?_
          rw [← Real.exp_sum, ← Finset.mul_sum]
          refine exp_le_exp.2 ?_
          have hθn : 0 ≤ -θ := by simp only [θ, neg_neg]; positivity
          have : (n : ℝ) * (1 + u) ≤ ∑ i, h i ^ 2 := hh
          nlinarith
      _ ≤ ∫ h, ∏ i, exp (-θ * h i ^ 2) ∂gaussV (E := Fin n) 1 :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (exp_pos _).le)
  have hdiv : (gaussV (E := Fin n) 1).real {h | n * (1 + u) ≤ ∑ i, h i ^ 2} ≤
      exp (θ * (n * (1 + u))) * ((1 + u) ^ (1 / 2 : ℝ)) ^ n := by
    have h2 := mul_le_mul_of_nonneg_left hmarkov (exp_pos (θ * (n * (1 + u)))).le
    rw [← mul_assoc, ← exp_add, show θ * (n * (1 + u)) + -θ * (n * (1 + u)) = 0 by ring, exp_zero,
      one_mul] at h2
    exact h2
  refine hdiv.trans (le_of_eq ?_)
  have hrpow : ((1 + u) ^ (1 / 2 : ℝ)) ^ n = exp ((n : ℝ) * log (1 + u) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu1.le, Real.rpow_def_of_pos hu1]
    congr 1; ring
  rw [hrpow, ← exp_add]
  congr 1
  simp only [θ]
  field_simp
  ring

/-- The columns of `G` are standard Gaussian vectors. -/
lemma gauss_col {n p : ℕ} (j : Fin p) (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    (gaussV (E := Fin n × Fin p) 1).real {G | (fun i => G (i, j)) ∈ S} = (gaussV (E := Fin n) 1).real S := by
  let Tc : Matrix (Fin n) (Fin n × Fin p) ℝ := fun i y => if y = (i, j) then 1 else 0
  have hT : Tc * Tcᵀ = 1 := by
    ext i i'
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    simp only [Tc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply,
      Prod.mk.injEq, and_true]
  have hmv : ∀ G : Fin n × Fin p → ℝ, Tc *ᵥ G = fun i => G (i, j) := fun G => by
    funext i
    simp only [Tc, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hmp := measurePreserving_lin Tc hT
  have : {G : Fin n × Fin p → ℝ | (fun i => G (i, j)) ∈ S} = (fun G => Tc *ᵥ G) ⁻¹' S := by
    ext G; simp only [Set.mem_preimage, hmv, Set.mem_ofPred_eq]
  rw [this, hmp.measureReal_preimage hS.nullMeasurableSet]

/-! ### Sign flips -/

lemma measurePreserving_flip {n p : ℕ} (σ : Fin p → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    MeasurePreserving (fun G : Fin n × Fin p → ℝ => fun x => σ x.2 * G x)
      (gaussV (E := Fin n × Fin p) 1) (gaussV (E := Fin n × Fin p) 1) := by
  let D : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ := Matrix.diagonal fun x => σ x.2
  have hD : D * Dᵀ = 1 := by
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext x
    rcases hσ x.2 with h | h <;> simp [h]
  have hmv : (fun G : Fin n × Fin p → ℝ => fun x => σ x.2 * G x) = fun G => D *ᵥ G := by
    funext G x; simp [D, Matrix.mulVec_diagonal]
  rw [hmv]
  exact measurePreserving_lin D hD

/-! ### The local-minimum property -/

/-- The cube `{±1}^p` as a finset. -/
def cubeSet (p : ℕ) : Finset (Fin p → ℝ) :=
  Finset.univ.image fun b : Fin p → Bool => fun j => if b j then 1 else -1

lemma mem_cubeSet {p : ℕ} {σ : Fin p → ℝ} : σ ∈ cubeSet p ↔ ∀ j, σ j = 1 ∨ σ j = -1 := by
  constructor
  · rintro hσ j
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hσ
    by_cases h : b j <;> simp [h]
  · intro h
    refine Finset.mem_image.2 ⟨fun j => decide (σ j = 1), Finset.mem_univ _, funext fun j => ?_⟩
    rcases h j with h1 | h1
    · simp [h1]
    · have : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [h1, this]

lemma card_cubeSet (p : ℕ) : ((cubeSet p).card : ℝ) ≤ 2 ^ p := by
  have := Finset.card_image_le (s := (Finset.univ : Finset (Fin p → Bool)))
    (f := fun b : Fin p → Bool => fun j => if b j then (1 : ℝ) else -1)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  have h2 : (cubeSet p).card ≤ 2 ^ p := this
  exact_mod_cast h2

/-- `f(σ) = |Gσ|²`. -/
def cubeF {n p : ℕ} (G : Fin n × Fin p → ℝ) (σ : Fin p → ℝ) : ℝ := ∑ i, (∑ j, G (i, j) * σ j) ^ 2

lemma cubeF_flip {n p : ℕ} (G : Fin n × Fin p → ℝ) (σ : Fin p → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (j : Fin p) :
    cubeF G (Function.update σ j (-σ j)) =
      cubeF G σ - 4 * (σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k)) + 4 * ∑ i, G (i, j) ^ 2 := by
  have hsq : σ j ^ 2 = 1 := by rcases hσ j with h | h <;> simp [h]
  have hrow : ∀ i, ∑ k, G (i, k) * Function.update σ j (-σ j) k = ∑ k, G (i, k) * σ k - 2 * G (i, j) * σ j :=
    fun i => by
      have e : ∀ k, G (i, k) * Function.update σ j (-σ j) k =
          G (i, k) * σ k - (if k = j then 2 * G (i, j) * σ j else 0) := fun k => by
        by_cases hk : k = j
        · subst hk; simp; ring
        · simp [hk]
      simp_rw [e]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
  simp only [cubeF, hrow]
  have e2 : ∀ i, (∑ k, G (i, k) * σ k - 2 * G (i, j) * σ j) ^ 2 =
      (∑ k, G (i, k) * σ k) ^ 2 - 4 * (σ j * (G (i, j) * ∑ k, G (i, k) * σ k)) + 4 * G (i, j) ^ 2 := fun i => by
    have : (2 * G (i, j) * σ j) ^ 2 = 4 * G (i, j) ^ 2 := by rw [mul_pow, mul_pow, hsq]; ring
    nlinarith [this]
  simp_rw [e2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **The local-minimum reduction.** If `V₁ ≤ xn`, then `x ≥ 0` and some `σ ∈ {±1}^p` has `|Gσ|² ≤ x²np` and
no improving flip. -/
lemma cube_localmin {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (ω : Noise n p 1 → ℝ) {x : ℝ}
    (hx : cubeV1 n p ω ≤ x * n) :
    0 ≤ x ∧ ∃ σ : Fin p → ℝ, (∀ j, σ j = 1 ∨ σ j = -1) ∧ cubeF (Gof ω) σ ≤ x ^ 2 * n * p ∧
      ∀ j, σ j * ∑ i, Gof ω (i, j) * (∑ k, Gof ω (i, k) * σ k) ≤ ∑ i, Gof ω (i, j) ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set G := Gof ω
  -- `V₁` is the minimum of `√(n |Xσ|²)` over the codewords
  have hne : Nonempty (Fin (Fintype.card (Fin p → Bool))) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hV : cubeV1 n p ω = sInf (Set.range fun i => √((n : ℝ) * sqn (Xc ω * cubeCode p i))) := by
    rw [cubeV1, V1_eq_sInf_range]
    congr 1
    exact congrArg Set.range (funext fun i => PhiR_shell_one1 hn _ _)
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ
    (fun i => √((n : ℝ) * sqn (Xc ω * cubeCode p i))) Finset.univ_nonempty
  have hVi0 : cubeV1 n p ω = √((n : ℝ) * sqn (Xc ω * cubeCode p i0)) := by
    rw [hV]
    refine le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨i0, rfl⟩)
      (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨i, rfl⟩; exact hi0 i (Finset.mem_univ _)
  set σ0 : Fin p → ℝ := fun j => cubeCode p i0 j 0
  have hσ0 : ∀ j, σ0 j = 1 ∨ σ0 j = -1 := fun j => by
    simp only [σ0, cubeCode, Matrix.of_apply]; split_ifs <;> simp
  have hsqn : sqn (Xc ω * cubeCode p i0) = cubeF G σ0 / p := by
    simp only [sqn, frob, Fin.sum_univ_one, cubeF, Matrix.mul_apply, Xc_apply_Gof, σ0]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, G (i, j) / √(p : ℝ) * cubeCode p i0 j 0 = (∑ j, G (i, j) * cubeCode p i0 j 0) / √(p : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← pow_two, div_pow, sq_sqrt hp0.le]
  -- `x ≥ 0` and the bound for `σ0`
  have hV0 : 0 ≤ cubeV1 n p ω := by rw [hVi0]; exact sqrt_nonneg _
  have hx0 : 0 ≤ x := by
    by_contra h; push Not at h; nlinarith
  have hF0 : cubeF G σ0 ≤ x ^ 2 * n * p := by
    have h1 : √((n : ℝ) * sqn (Xc ω * cubeCode p i0)) ≤ x * n := hVi0 ▸ hx
    have h2 : (n : ℝ) * sqn (Xc ω * cubeCode p i0) ≤ (x * n) ^ 2 := by
      have hnn : 0 ≤ (n : ℝ) * sqn (Xc ω * cubeCode p i0) := by
        rw [hsqn]; refine mul_nonneg hn0.le (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp0.le)
      calc (n : ℝ) * sqn (Xc ω * cubeCode p i0) = (√((n : ℝ) * sqn (Xc ω * cubeCode p i0))) ^ 2 :=
            (sq_sqrt hnn).symm
        _ ≤ (x * n) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
    rw [hsqn] at h2
    have : cubeF G σ0 / p ≤ x ^ 2 * n := by
      have := (mul_le_mul_iff_of_pos_left hn0).1 (by nlinarith : (n : ℝ) * (cubeF G σ0 / p) ≤ n * (x ^ 2 * n))
      exact this
    rwa [div_le_iff₀ hp0] at this
  -- the minimiser over the cube
  obtain ⟨σ, hσmem, hσmin⟩ := Finset.exists_min_image (cubeSet p) (cubeF G)
    ⟨σ0, mem_cubeSet.2 hσ0⟩
  have hσ := mem_cubeSet.1 hσmem
  refine ⟨hx0, σ, hσ, (hσmin σ0 (mem_cubeSet.2 hσ0)).trans hF0, fun j => ?_⟩
  have hflip : Function.update σ j (-σ j) ∈ cubeSet p := by
    refine mem_cubeSet.2 fun k => ?_
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self]; rcases hσ k with h | h <;> simp [h]
    · simp only [Function.update_of_ne hk]; exact hσ k
  have := hσmin _ hflip
  rw [cubeF_flip G σ hσ j] at this
  linarith

/-! ### The bound at fixed `p` -/

/-- The no-improving-flip event for `σ = 1`. -/
def E1set (n p : ℕ) (s c : ℝ) : Set (Fin n × Fin p → ℝ) :=
  {G | sqa G ≤ s * n * p ∧ ∀ j, ∑ i, G (i, j) * rs G i ≤ c}

lemma measurable_cubeF {n p : ℕ} (σ : Fin p → ℝ) : Measurable fun G : Fin n × Fin p → ℝ => cubeF G σ := by
  unfold cubeF; fun_prop

lemma measurable_flipsum {n p : ℕ} (σ : Fin p → ℝ) (j : Fin p) :
    Measurable fun G : Fin n × Fin p → ℝ => σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) := by
  fun_prop

/-- `P(E_σ) = P(E_1)`. -/
lemma gauss_Esigma {n p : ℕ} (σ : Fin p → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (s c : ℝ) :
    (gaussV (E := Fin n × Fin p) 1).real {G | cubeF G σ ≤ s * n * p ∧
      ∀ j, σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) ≤ c} = (gaussV (E := Fin n × Fin p) 1).real (E1set n p s c) := by
  have hmp := measurePreserving_flip (n := n) σ hσ
  have hset : {G : Fin n × Fin p → ℝ | cubeF G σ ≤ s * n * p ∧
      ∀ j, σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) ≤ c} =
      (fun G : Fin n × Fin p → ℝ => fun x => σ x.2 * G x) ⁻¹' E1set n p s c := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E1set, sqa, rs, cubeF]
    have e1 : ∀ i, ∑ k, σ k * G (i, k) = ∑ k, G (i, k) * σ k := fun i =>
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    have e2 : ∀ j, ∑ i, σ j * G (i, j) * (∑ k, G (i, k) * σ k) = σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) :=
      fun j => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1, e2]
  have hE1 : MeasurableSet (E1set n p s c) := by
    have : E1set n p s c = {G | sqa G ≤ s * n * p} ∩ ⋂ j, {G | ∑ i, G (i, j) * rs G i ≤ c} := by
      ext; simp only [E1set, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine (measurableSet_le measurable_sqa measurable_const).inter (MeasurableSet.iInter fun j => ?_)
    exact measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).mul (measurable_rs i))
      measurable_const
  rw [hset, hmp.measureReal_preimage hE1.nullMeasurableSet]

/-- The bucket decomposition of `P(E_1)`. -/
lemma gauss_E1_le {n p N : ℕ} (hn : 0 < n) (hp : 0 < p) {s u r0 h : ℝ} (hu : 0 < u) (hr0 : 0 < r0)
    (hh : 0 < h) (hsN : s ≤ r0 + N * h) (hN1 : r0 + N * h ≤ 1) :
    (gaussV (E := Fin n × Fin p) 1).real (E1set n p s (n * (1 + u))) ≤
      (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ r0 * n} +
        ∑ k ∈ Finset.range N, (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (r0 + (k + 1) * h) * n} *
          (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ k, g k) / p ≤
            (n * (1 + u) - n * (r0 + k * h)) / √((r0 + k * h) * n * p)} := by
  set μ := gaussV (E := Fin n × Fin p) 1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set C : ℝ := n * (1 + u) / p
  have hCp : C * p = n * (1 + u) := by simp only [C]; field_simp
  set B : ℕ → Set (Fin n × Fin p → ℝ) := fun k => {G | (r0 + k * h) * n * p < sqa G ∧
    sqa G ≤ (r0 + (k + 1) * h) * n * p ∧ ∀ j, ∑ i, G (i, j) * rs G i ≤ C * p}
  have hsub : E1set n p s (n * (1 + u)) ⊆ {G | sqa G ≤ r0 * n * p} ∪ ⋃ k ∈ Finset.range N, B k := by
    rintro G ⟨h1, h2⟩
    by_cases hlo : sqa G ≤ r0 * n * p
    · left; exact hlo
    right
    push Not at hlo
    set v := sqa G / (n * p)
    have hnp : (0 : ℝ) < n * p := mul_pos hn0 hp0
    have hv : sqa G = v * (n * p) := by simp only [v]; field_simp
    have hv0 : r0 < v := by rw [hv] at hlo; nlinarith
    have hv1 : v ≤ r0 + N * h := by
      have : sqa G ≤ (r0 + N * h) * n * p := h1.trans (by nlinarith)
      rw [hv] at this; nlinarith
    set k := ⌈(v - r0) / h⌉₊ - 1
    have hq0 : 0 < (v - r0) / h := div_pos (by linarith) hh
    have hceil_pos : 0 < ⌈(v - r0) / h⌉₊ := Nat.ceil_pos.2 hq0
    have hk1 : (k : ℝ) + 1 = ⌈(v - r0) / h⌉₊ := by
      simp only [k]; rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hceil_pos.ne'), Nat.cast_one]; ring
    have hup : (v - r0) / h ≤ k + 1 := by rw [hk1]; exact Nat.le_ceil _
    have hlow : (k : ℝ) < (v - r0) / h := by
      have := Nat.ceil_lt_add_one hq0.le
      rw [← hk1] at this; linarith
    have hkN : k < N := by
      have h3 : (v - r0) / h ≤ N := by rw [div_le_iff₀ hh]; linarith
      have : ⌈(v - r0) / h⌉₊ ≤ N := Nat.ceil_le.2 h3
      omega
    refine Set.mem_biUnion (Finset.mem_range.2 hkN) ⟨?_, ?_, fun j => hCp ▸ h2 j⟩
    · have : r0 + k * h < v := by have := (lt_div_iff₀ hh).1 hlow; linarith
      rw [hv]; nlinarith
    · have : v ≤ r0 + (k + 1) * h := by have := (div_le_iff₀ hh).1 hup; linarith
      rw [hv]; nlinarith
  calc μ.real (E1set n p s (n * (1 + u)))
      ≤ μ.real ({G | sqa G ≤ r0 * n * p} ∪ ⋃ k ∈ Finset.range N, B k) := measureReal_mono hsub
    _ ≤ μ.real {G | sqa G ≤ r0 * n * p} + ∑ k ∈ Finset.range N, μ.real (B k) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ ≤ _ := by
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun k hk => ?_)
        · have := gauss_sqa_le (n := n) hp (r0 * n)
          simpa [mul_assoc] using this
        · have hk : (k : ℝ) + 1 ≤ N := by
            have := Finset.mem_range.1 hk; exact_mod_cast this
          have hrhi : r0 + (k + 1) * h ≤ 1 := le_trans (by nlinarith) hN1
          have hkb := key_bound (n := n) hp (rlo := r0 + k * h) (rhi := r0 + (k + 1) * h) (C := C)
            (by positivity) hn (by rw [hCp]; nlinarith)
          rw [hCp] at hkb
          simp only [B, hCp]
          exact hkb

/-- **The finite-`p` bound.** -/
lemma cube_finite_bound {n p N : ℕ} (hn : 0 < n) (hp : 0 < p) {x u r0 h : ℝ} (hu : 0 < u) (hr0 : 0 < r0)
    (hh : 0 < h) (hsN : x ^ 2 ≤ r0 + N * h) (hN1 : r0 + N * h ≤ 1) :
    (gam n p 1).real {ω | cubeV1 n p ω ≤ x * n} ≤
      p * exp (-(n : ℝ) * (u - log (1 + u)) / 2) +
      2 ^ p * ((gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ r0 * n} +
        ∑ k ∈ Finset.range N, (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (r0 + (k + 1) * h) * n} *
          (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ k, g k) / p ≤
            (n * (1 + u) - n * (r0 + k * h)) / √((r0 + k * h) * n * p)}) := by
  set μ := gaussV (E := Fin n × Fin p) 1
  set Bad : Set (Fin n × Fin p → ℝ) := ⋃ j, {G | n * (1 + u) ≤ ∑ i, G (i, j) ^ 2}
  set Es : (Fin p → ℝ) → Set (Fin n × Fin p → ℝ) := fun σ => {G | cubeF G σ ≤ x ^ 2 * n * p ∧
    ∀ j, σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) ≤ n * (1 + u)}
  have hsub : {ω : Noise n p 1 → ℝ | cubeV1 n p ω ≤ x * n} ⊆
      Gof ⁻¹' Bad ∪ ⋃ σ ∈ cubeSet p, Gof ⁻¹' Es σ := by
    intro ω hω
    obtain ⟨_, σ, hσ, hF, hloc⟩ := cube_localmin hn hp ω hω
    by_cases hb : Gof ω ∈ Bad
    · left; exact hb
    right
    simp only [Bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hb
    exact Set.mem_biUnion (mem_cubeSet.2 hσ) ⟨hF, fun j => (hloc j).trans (hb j).le⟩
  have hmpG := measurePreserving_Gof (n := n) (p := p)
  have hBad_meas : ∀ j : Fin p, MeasurableSet {G : Fin n × Fin p → ℝ | n * (1 + u) ≤ ∑ i, G (i, j) ^ 2} :=
    fun j => measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply _).pow_const 2)
  have hEs_meas : ∀ σ, MeasurableSet (Es σ) := fun σ => by
    have : Es σ = {G | cubeF G σ ≤ x ^ 2 * n * p} ∩
        ⋂ j, {G | σ j * ∑ i, G (i, j) * (∑ k, G (i, k) * σ k) ≤ n * (1 + u)} := by
      ext; simp only [Es, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    exact (measurableSet_le (measurable_cubeF σ) measurable_const).inter
      (MeasurableSet.iInter fun j => measurableSet_le (measurable_flipsum σ j) measurable_const)
  have hBad : μ.real Bad ≤ p * exp (-(n : ℝ) * (u - log (1 + u)) / 2) := by
    calc μ.real Bad ≤ ∑ j : Fin p, μ.real {G | n * (1 + u) ≤ ∑ i, G (i, j) ^ 2} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ j : Fin p, exp (-(n : ℝ) * (u - log (1 + u)) / 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := gauss_col (n := n) j {h | n * (1 + u) ≤ ∑ i, h i ^ 2}
            (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2))
          simp only [Set.mem_ofPred_eq] at this
          rw [this]
          exact chi2_upper_tail hu
      _ = p * exp (-(n : ℝ) * (u - log (1 + u)) / 2) := by simp
  have hEs : ∀ σ ∈ cubeSet p, μ.real (Es σ) ≤
      (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ r0 * n} +
        ∑ k ∈ Finset.range N, (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (r0 + (k + 1) * h) * n} *
          (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ k, g k) / p ≤
            (n * (1 + u) - n * (r0 + k * h)) / √((r0 + k * h) * n * p)} := by
    intro σ hσ
    rw [show μ.real (Es σ) = μ.real (E1set n p (x ^ 2) (n * (1 + u))) from
      gauss_Esigma σ (mem_cubeSet.1 hσ) (x ^ 2) (n * (1 + u))]
    exact gauss_E1_le hn hp hu hr0 hh hsN hN1
  set RHS := (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ r0 * n} +
        ∑ k ∈ Finset.range N, (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (r0 + (k + 1) * h) * n} *
          (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ k, g k) / p ≤
            (n * (1 + u) - n * (r0 + k * h)) / √((r0 + k * h) * n * p)}
  have hRHS : 0 ≤ RHS := add_nonneg measureReal_nonneg
    (Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
  calc (gam n p 1).real {ω | cubeV1 n p ω ≤ x * n}
      ≤ (gam n p 1).real (Gof ⁻¹' Bad ∪ ⋃ σ ∈ cubeSet p, Gof ⁻¹' Es σ) := measureReal_mono hsub
    _ ≤ (gam n p 1).real (Gof ⁻¹' Bad) + ∑ σ ∈ cubeSet p, (gam n p 1).real (Gof ⁻¹' Es σ) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ = μ.real Bad + ∑ σ ∈ cubeSet p, μ.real (Es σ) := by
        rw [hmpG.measureReal_preimage (MeasurableSet.iUnion hBad_meas).nullMeasurableSet]
        congr 1
        exact Finset.sum_congr rfl fun σ _ => hmpG.measureReal_preimage (hEs_meas σ).nullMeasurableSet
    _ ≤ p * exp (-(n : ℝ) * (u - log (1 + u)) / 2) + (cubeSet p).card * RHS := by
        refine add_le_add hBad ?_
        calc ∑ σ ∈ cubeSet p, μ.real (Es σ) ≤ ∑ σ ∈ cubeSet p, RHS := Finset.sum_le_sum hEs
          _ = (cubeSet p).card * RHS := by simp
    _ ≤ p * exp (-(n : ℝ) * (u - log (1 + u)) / 2) + 2 ^ p * RHS :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (card_cubeSet p) hRHS)

/-! ### Analytic facts for the asymptotics -/

lemma cRate_nonneg (t : ℝ) : 0 ≤ cRate t := by
  unfold cRate
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨a', rfl⟩
  dsimp only
  by_cases hb : BddAbove ((fun l => l * a' - l ^ 2 / 2 - log (PhiN (t + a' - l))) '' Set.Ici 0)
  · refine le_csSup_of_le hb ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
    have := Real.log_nonpos (PhiN_pos _).le (PhiN_le_one (t + a'))
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    linarith
  · rw [Real.sSup_of_not_bddAbove hb]

lemma PhiN_le_exp {b : ℝ} (hb : b ≤ 0) : PhiN b ≤ exp (-(b ^ 2) / 2) := by
  have hint : Integrable (fun x => exp (-b ^ 2) * exp (b * x)) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.integrable_exp_mul_gaussianReal b).const_mul _
  calc PhiN b = ∫ x, (Set.Iic b).indicator 1 x ∂ProbabilityTheory.gaussianReal 0 1 := by
        rw [integral_indicator_one measurableSet_Iic]; rfl
    _ ≤ ∫ x, exp (-b ^ 2) * exp (b * x) ∂ProbabilityTheory.gaussianReal 0 1 := by
        refine integral_mono ((integrable_const 1).indicator measurableSet_Iic) hint fun x => ?_
        by_cases hx : x ≤ b
        · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), Pi.one_apply, ← exp_add]
          exact Real.one_le_exp (by nlinarith)
        · rw [Set.indicator_of_notMem (by simpa using hx)]; positivity
    _ = exp (-(b ^ 2) / 2) := by
        rw [integral_const_mul, integral_exp_gauss, ← exp_add]; congr 1; ring

lemma Irate_nonneg {α r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) : 0 ≤ Irate α r := by
  unfold Irate
  have := Real.log_le_sub_one_of_pos hr
  exact mul_nonneg (by linarith) (by linarith)

lemma Irate_sub_le {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 < a) (hab : a ≤ b) :
    Irate α a - Irate α b ≤ α / 2 * ((b - a) / a) := by
  unfold Irate
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : log b - log a ≤ b / a - 1 := by
    rw [← Real.log_div hb.ne' ha.ne']; exact Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h2 : b / a - 1 = (b - a) / a := by field_simp
  have : α / 2 * (a - 1 - log a) - α / 2 * (b - 1 - log b) = α / 2 * ((a - b) + (log b - log a)) := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have : (b - a) / a ≥ 0 := div_nonneg (by linarith) ha.le
  linarith

lemma Irate_anti {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Irate α b ≤ Irate α a := by
  unfold Irate
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have h1 : 1 - a / b ≤ log b - log a := by
    rw [← Real.log_div hb0.ne' ha.ne']
    have := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha)
    rwa [inv_div] at this
  have h2 : 0 ≤ (a - b) + (1 - a / b) := by
    have : (a - b) + (1 - a / b) = (b - a) * (1 - b) / b := by field_simp; ring
    rw [this]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hb0.le
  have : α / 2 * (a - 1 - log a) - α / 2 * (b - 1 - log b) = α / 2 * ((a - b) + (log b - log a)) := by ring
  nlinarith

lemma t0_eq {α r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) : t0 α r = √α * (1 - r) / √r := by
  unfold t0; rw [Real.sqrt_div hα]; ring

lemma t0_gap {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    √α * (b - a) ≤ t0 α a - t0 α b := by
  have hb0 : 0 < b := ha.trans hab
  rw [t0_eq hα.le ha, t0_eq hα.le hb0]
  set A := √a
  set B := √b
  have hA : 0 < A := Real.sqrt_pos.2 ha
  have hB : 0 < B := Real.sqrt_pos.2 hb0
  have hAa : A ^ 2 = a := Real.sq_sqrt ha.le
  have hBb : B ^ 2 = b := Real.sq_sqrt hb0.le
  have hAB : A < B := Real.sqrt_lt_sqrt ha.le hab
  have hB1 : B ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hb
  have hA1 : A ≤ 1 := hAB.le.trans hB1
  have hsa : 0 < √α := Real.sqrt_pos.2 hα
  rw [← hAa, ← hBb]
  have key : √α * (1 - A ^ 2) / A - √α * (1 - B ^ 2) / B = √α * ((B - A) * (1 + A * B) / (A * B)) := by
    field_simp; ring
  rw [key]
  refine mul_le_mul_of_nonneg_left ?_ hsa.le
  rw [le_div_iff₀ (mul_pos hA hB)]
  have h1 : A ^ 2 * B ≤ 1 := by
    have : A ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : (A + B) * (A * B) ≤ 1 + A * B := by
    nlinarith [h1, mul_nonneg (mul_pos hA hB).le (sub_nonneg.2 hB1)]
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hAB).le
  nlinarith

lemma t0_anti {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) : t0 α b ≤ t0 α a := by
  rcases hab.lt_or_eq with h | h
  · have := t0_gap hα ha h hb
    nlinarith [Real.sqrt_nonneg α]
  · rw [h]

lemma tendsto_lin_mul_exp {κ C : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ => (x + C) * exp (-κ * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (κ * x) ^ 1 * exp (-(κ * x))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hκ)
  have h2 : Tendsto (fun x : ℝ => exp (-κ * x)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => -κ * x) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
    exact Real.tendsto_exp_atBot.comp this
  have h3 := (h1.const_mul κ⁻¹).add (h2.const_mul C)
  simp only [mul_zero, add_zero] at h3
  refine h3.congr fun x => ?_
  simp only [pow_one, neg_mul]
  field_simp

/-! ### The theorem -/

lemma cubeV1_nonneg {n p : ℕ} (hn : 0 < n) (ω : Noise n p 1 → ℝ) : 0 ≤ cubeV1 n p ω := by
  have hne : Nonempty (Fin (Fintype.card (Fin p → Bool))) := ⟨⟨0, Fintype.card_pos⟩⟩
  rw [cubeV1, V1_eq_sInf_range]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  dsimp only
  exact le_of_le_of_eq (sqrt_nonneg _) (PhiR_shell_one1 hn (cubeCode p i) (Xc ω * cubeCode p i)).symm

/-- The bound `τ_k ≤ T_k` on the angular threshold. -/
lemma tau_le {α ρ u h r0 r : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hu : u = h * √r0 / 4) (hh : 0 < h) (hr0 : 0 < r0)
    (hr : r0 ≤ r) (hrh : 0 < r - h) (hr1 : r ≤ 1)
    (hρα : |√ρ - √α| * ((1 + u) / √r0) ≤ √α * h / 4) :
    √ρ * ((1 + u - r) / √r) ≤ t0 α (r - h) - √α * h / 4 := by
  have hr0' : 0 < r := hr0.trans_le hr
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0'
  have hsr0 : 0 < √r0 := Real.sqrt_pos.2 hr0
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hD0 : 0 ≤ (1 + u - r) / √r := div_nonneg (by linarith) hsr.le
  have hDle : (1 + u - r) / √r ≤ (1 + u) / √r0 :=
    div_le_div₀ (by linarith) (by linarith) hsr0 (Real.sqrt_le_sqrt hr)
  have h1 : √ρ * ((1 + u - r) / √r) ≤ √α * ((1 + u - r) / √r) + |√ρ - √α| * ((1 + u) / √r0) := by
    have : √ρ * ((1 + u - r) / √r) - √α * ((1 + u - r) / √r) ≤ |√ρ - √α| * ((1 + u) / √r0) := by
      rw [← sub_mul]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) hD0).trans
        (mul_le_mul_of_nonneg_left hDle (abs_nonneg _))
    linarith
  have h2 : √α * ((1 + u - r) / √r) ≤ t0 α r + √α * h / 4 := by
    rw [t0_eq hα.le hr0']
    have : √α * ((1 + u - r) / √r) = √α * (1 - r) / √r + √α * (u / √r) := by field_simp; ring
    rw [this]
    have hur : u / √r ≤ h / 4 := by
      rw [div_le_iff₀ hsr, hu]
      have : √r0 ≤ √r := Real.sqrt_le_sqrt hr
      nlinarith [Real.sqrt_nonneg α]
    nlinarith [Real.sqrt_nonneg α]
  have h3 := t0_gap hα hrh (by linarith : r - h < r) hr1
  have h4 : r - (r - h) = h := by ring
  rw [h4] at h3
  have : 0 ≤ √α * h := by positivity
  linarith


/-- One bucket of the finite-`p` bound, after the `2^p` factor. -/
lemma bucket_bound {n p K : ℕ} (hn : 0 < n) (hp : 0 < p) {α u h r0 rk s' δ M L κ I0 : ℝ}
    (hα0 : 0 < α) (hh : 0 < h) (hr0 : 0 < r0) (hu : u = h * √r0 / 4) (hh1 : h ≤ r0 / 2)
    (hh3 : h * (8 * α) ≤ δ * r0) (hrk0 : r0 ≤ rk) (hrk1 : rk + h ≤ 1) (hrks : rk - h ≤ s')
    (hm : ∀ r ∈ Set.Ioc 0 s', log 2 + δ ≤ Irate α r + cRate (t0 α r))
    (hM : 0 < M) (hK : 2 * M ≤ K * (√α * h / 4)) (hL0 : 0 ≤ L) (hL2 : L ^ 2 = 2 * (log 2 + 1))
    (hLM : L ≤ M) (hML : L ≤ M - (t0 α (rk - h) - √α * h / 4))
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hκ2 : κ ≤ δ / 2) (hI0 : I0 = Irate α (r0 / 2))
    (hj2 : |√((n : ℝ) / p) - √α| * ((1 + u) / √r0) ≤ √α * h / 4)
    (hj3 : |(n : ℝ) / p / α - 1| * I0 ≤ δ / 4) :
    (2 : ℝ) ^ p * ((gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (rk + h) * n} *
        (gaussV (E := Fin p) 1).real {g | ∀ i, g i - (∑ k, g k) / p ≤
          (n * (1 + u) - n * rk) / √(rk * n * p)}) ≤ (2 + K) * exp (-κ * p) := by
  have hP : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hnn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hρ0 : (0 : ℝ) < n / p := div_pos hnn hP
  have hnnP : (n : ℝ) = n / p * p := by field_simp
  have h2P : (2 : ℝ) ^ p = exp (p * log 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hηc : 0 < √α * h / 4 := by positivity
  have hrkh : 0 < rk - h := by linarith
  have hrk1pos : 0 < rk + h := by linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  -- the threshold
  have hτ : ((n : ℝ) * (1 + u) - n * rk) / √(rk * n * p) ≤ t0 α (rk - h) - √α * h / 4 := by
    have e : ((n : ℝ) * (1 + u) - n * rk) / √(rk * n * p) = √((n : ℝ) / p) * ((1 + u - rk) / √rk) := by
      have hrkp : 0 < rk := by linarith
      have hsq : √(rk * n * p) = √rk * √(n : ℝ) * √(p : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hrkp.le]
      have hρs : √((n : ℝ) / p) = √(n : ℝ) / √(p : ℝ) := Real.sqrt_div' _ hP.le
      have h2 : 0 < √(p : ℝ) := Real.sqrt_pos.2 hP
      have h4 : 0 < √rk := Real.sqrt_pos.2 hrkp
      have key : ∀ a : ℝ, 0 < a → (a ^ 2 * (1 + u) - a ^ 2 * rk) / (√rk * a * √(p : ℝ)) =
          a / √(p : ℝ) * ((1 + u - rk) / √rk) := fun a ha => by field_simp
      have := key (√(n : ℝ)) (Real.sqrt_pos.2 hnn)
      rw [Real.sq_sqrt hnn.le] at this
      rw [hsq, hρs, this]
    rw [e]
    exact tau_le hα0 hρ0 hu hh hr0 hrk0 hrkh (by linarith) hj2
  have hmono : (gaussV (E := Fin p) 1).real {g | ∀ i, g i - (∑ k, g k) / p ≤
      (n * (1 + u) - n * rk) / √(rk * n * p)} ≤
      (gaussV (E := Fin p) 1).real {g | ∀ i, g i - (∑ k, g k) / p ≤ t0 α (rk - h) - √α * h / 4} :=
    measureReal_mono fun g hg i => (hg i).trans hτ
  have hmax := gauss_maxdev_le (p := p) hp (t := t0 α (rk - h) - √α * h / 4) hM hηc K hK
  rw [sub_add_cancel] at hmax
  -- the rate of the bucket
  have hck := hm _ ⟨hrkh, hrks⟩
  have hIlip : Irate α (rk - h) - Irate α (rk + h) ≤ δ / 4 := by
    have h1 := Irate_sub_le hα0.le hrkh (by linarith : rk - h ≤ rk + h)
    have h2 : rk + h - (rk - h) = 2 * h := by ring
    rw [h2] at h1
    have hlo : r0 / 2 ≤ rk - h := by linarith
    have h5 : 2 * h / (rk - h) ≤ 2 * h / (r0 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hlo
    have h4 : α / 2 * (2 * h / (r0 / 2)) ≤ δ / 4 := by
      rw [show α / 2 * (2 * h / (r0 / 2)) = 2 * α * h / r0 by field_simp, div_le_iff₀ hr0]
      nlinarith
    have h6 : α / 2 * (2 * h / (rk - h)) ≤ α / 2 * (2 * h / (r0 / 2)) :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    linarith
  have hIρ : Irate α (rk + h) - δ / 4 ≤ n / p / α * Irate α (rk + h) := by
    have h1 : Irate α (rk + h) ≤ I0 := hI0 ▸ Irate_anti hα0.le (by linarith) (by linarith) hrk1
    have h2 : 0 ≤ Irate α (rk + h) := Irate_nonneg hα0.le hrk1pos
    have h3 : -(|(n : ℝ) / p / α - 1| * I0) ≤ ((n : ℝ) / p / α - 1) * Irate α (rk + h) := by
      have h4 := neg_abs_le ((n : ℝ) / p / α - 1)
      have h5 := abs_nonneg ((n : ℝ) / p / α - 1)
      have h6 : |(n : ℝ) / p / α - 1| * Irate α (rk + h) ≤ |(n : ℝ) / p / α - 1| * I0 :=
        mul_le_mul_of_nonneg_left h1 h5
      have h7 : -(|(n : ℝ) / p / α - 1| * Irate α (rk + h)) ≤ ((n : ℝ) / p / α - 1) * Irate α (rk + h) := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right h4 h2
      linarith
    nlinarith
  have hchi := chi2_lower_tail hn hrk1pos hrk1
  have hchi' : (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (rk + h) * n} ≤
      exp (-p * (n / p / α * Irate α (rk + h))) := by
    rw [show ((rk + h) * n : ℝ) = n * (rk + h) by ring]
    refine hchi.trans (exp_le_exp.2 (le_of_eq ?_))
    simp only [Irate]; field_simp
  have hγ0 : 0 ≤ (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (rk + h) * n} := measureReal_nonneg
  have hγ1 : (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (rk + h) * n} ≤ 1 := measureReal_le_one
  generalize (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ (rk + h) * n} = γ at hγ0 hγ1 hchi' ⊢
  have hκP : κ * p ≤ p := by nlinarith
  -- tails
  have htail1 : exp (p * log 2) * exp (-p * (M ^ 2 / 2)) ≤ exp (-κ * p) := by
    rw [← exp_add]; refine exp_le_exp.2 ?_
    have : L ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hL0 hLM 2
    have : p * L ^ 2 ≤ p * M ^ 2 := mul_le_mul_of_nonneg_left this hP.le
    rw [hL2] at this
    linarith
  have htail2 : exp (p * log 2) * PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p ≤ exp (-κ * p) := by
    have hneg : t0 α (rk - h) - √α * h / 4 - M ≤ 0 := by linarith
    have hΦ' : PhiN (t0 α (rk - h) - √α * h / 4 - M) ≤ exp (-(log 2 + 1)) := by
      refine (PhiN_le_exp hneg).trans (exp_le_exp.2 ?_)
      have : L ^ 2 ≤ (t0 α (rk - h) - √α * h / 4 - M) ^ 2 := by
        have := pow_le_pow_left₀ hL0 (show L ≤ -(t0 α (rk - h) - √α * h / 4 - M) by linarith) 2
        rwa [neg_sq] at this
      linarith
    calc exp (p * log 2) * PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p
        ≤ exp (p * log 2) * exp (-(log 2 + 1)) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (PhiN_pos _).le hΦ' _) (exp_pos _).le
      _ = exp (-p) := by rw [← Real.exp_natCast_mul, ← exp_add]; congr 1; ring
      _ ≤ exp (-κ * p) := exp_le_exp.2 (by linarith)
  have hmain : exp (p * log 2) * (γ * exp (-p * cRate (t0 α (rk - h)))) ≤ exp (-κ * p) := by
    calc exp (p * log 2) * (γ * exp (-p * cRate (t0 α (rk - h))))
        ≤ exp (p * log 2) * (exp (-p * (n / p / α * Irate α (rk + h))) * exp (-p * cRate (t0 α (rk - h)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchi' (exp_pos _).le) (exp_pos _).le
      _ = exp (-p * (n / p / α * Irate α (rk + h) + cRate (t0 α (rk - h)) - log 2)) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
      _ ≤ exp (-κ * p) := by
          refine exp_le_exp.2 ?_
          have h1 : δ / 2 ≤ n / p / α * Irate α (rk + h) + cRate (t0 α (rk - h)) - log 2 := by linarith
          have h2 : κ * p ≤ δ / 2 * p := mul_le_mul_of_nonneg_right hκ2 hP.le
          have h3 : δ / 2 * p ≤ (n / p / α * Irate α (rk + h) + cRate (t0 α (rk - h)) - log 2) * p :=
            mul_le_mul_of_nonneg_right h1 hP.le
          linarith
  rw [h2P]
  have hA : 0 ≤ exp (-p * (M ^ 2 / 2)) + PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p :=
    add_nonneg (exp_pos _).le (pow_nonneg (PhiN_pos _).le _)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hE := exp_pos (p * log 2)
  calc exp (p * log 2) * (γ * (gaussV (E := Fin p) 1).real {g | ∀ i, g i - (∑ k, g k) / p ≤
        (n * (1 + u) - n * rk) / √(rk * n * p)})
      ≤ exp (p * log 2) * (γ * (exp (-p * (M ^ 2 / 2)) + PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p +
          K * exp (-p * cRate (t0 α (rk - h))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono.trans hmax) hγ0) hE.le
    _ ≤ exp (p * log 2) * (exp (-p * (M ^ 2 / 2)) + PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p) +
          K * (exp (p * log 2) * (γ * exp (-p * cRate (t0 α (rk - h))))) := by
        have h1 : γ * (exp (-p * (M ^ 2 / 2)) + PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p) ≤
            exp (-p * (M ^ 2 / 2)) + PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p :=
          mul_le_of_le_one_left hA hγ1
        have h2 := mul_le_mul_of_nonneg_left h1 hE.le
        have e : exp (p * log 2) * (γ * (exp (-p * (M ^ 2 / 2)) + PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p +
            K * exp (-p * cRate (t0 α (rk - h))))) =
            exp (p * log 2) * (γ * (exp (-p * (M ^ 2 / 2)) + PhiN (t0 α (rk - h) - √α * h / 4 - M) ^ p)) +
            K * (exp (p * log 2) * (γ * exp (-p * cRate (t0 α (rk - h))))) := by ring
        rw [e]; linarith
    _ ≤ exp (-κ * p) + exp (-κ * p) + K * exp (-κ * p) := by
        rw [mul_add]
        linarith [mul_le_mul_of_nonneg_left hmain hK0]
    _ = (2 + K) * exp (-κ * p) := by ring

/-- The bound at a fixed size, with all parameters given. -/
lemma cube_step {n p N K : ℕ} (hn : 0 < n) (hp : 0 < p) {α x u h r0 s' δ M L κ I0 : ℝ}
    (hα0 : 0 < α) (hh : 0 < h) (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hu : u = h * √r0 / 4)
    (hh1 : h ≤ r0 / 2) (hh3 : h * (8 * α) ≤ δ * r0)
    (hsN : x ^ 2 ≤ r0 + N * h) (hN1 : r0 + N * h ≤ 1) (hks : ∀ k : ℕ, k < N → r0 + k * h ≤ s')
    (hr0log : 4 * (log 2 + 1) / α ≤ r0 - 1 - log r0)
    (hm : ∀ r ∈ Set.Ioc 0 s', log 2 + δ ≤ Irate α r + cRate (t0 α r))
    (hM : 0 < M) (hK : 2 * M ≤ K * (√α * h / 4)) (hL0 : 0 ≤ L) (hL2 : L ^ 2 = 2 * (log 2 + 1))
    (hLM : L ≤ M) (hML : ∀ k : ℕ, k < N → L ≤ M - (t0 α (r0 + k * h - h) - √α * h / 4))
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hκ2 : κ ≤ δ / 2) (hκ3 : κ ≤ α * (u - log (1 + u)) / 4)
    (hI0 : I0 = Irate α (r0 / 2))
    (hj1 : α / 2 ≤ (n : ℝ) / p)
    (hj2 : |√((n : ℝ) / p) - √α| * ((1 + u) / √r0) ≤ √α * h / 4)
    (hj3 : |(n : ℝ) / p / α - 1| * I0 ≤ δ / 4) :
    (gam n p 1).real {ω | cubeV1 n p ω ≤ x * n} ≤ ((p : ℝ) + (1 + N * (2 + K))) * exp (-κ * p) := by
  have hP : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hnn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnnP : (n : ℝ) = n / p * p := by field_simp
  have hu0 : 0 < u := by rw [hu]; positivity
  have h2P : (2 : ℝ) ^ p = exp (p * log 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hfin := cube_finite_bound (N := N) hn hp (x := x) hu0 hr0 hh hsN hN1
  have hκP : κ * p ≤ p := by nlinarith
  -- bad columns
  have hT1 : (p : ℝ) * exp (-(n : ℝ) * (u - log (1 + u)) / 2) ≤ p * exp (-κ * p) := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hP.le
    have hcu : 0 ≤ u - log (1 + u) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u); linarith
    have h1 : α / 2 * p * (u - log (1 + u)) ≤ n * (u - log (1 + u)) := by
      have : α / 2 * p ≤ n := by rw [hnnP]; exact mul_le_mul_of_nonneg_right hj1 hP.le
      exact mul_le_mul_of_nonneg_right this hcu
    have h2 : κ * p ≤ α * (u - log (1 + u)) / 4 * p := mul_le_mul_of_nonneg_right hκ3 hP.le
    nlinarith
  -- bucket zero
  have hT2 : (2 : ℝ) ^ p * (gaussV (E := Fin n) 1).real {w | ∑ i, w i ^ 2 ≤ r0 * n} ≤ exp (-κ * p) := by
    have hc := chi2_lower_tail hn hr0 hr01
    rw [show (r0 * n : ℝ) = n * r0 by ring, h2P]
    refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
    rw [← exp_add]; refine exp_le_exp.2 ?_
    have hpos : 0 ≤ r0 - 1 - log r0 := le_trans (by positivity) hr0log
    have h1 : α / 2 * p * (r0 - 1 - log r0) ≤ n * (r0 - 1 - log r0) := by
      have : α / 2 * p ≤ n := by rw [hnnP]; exact mul_le_mul_of_nonneg_right hj1 hP.le
      exact mul_le_mul_of_nonneg_right this hpos
    have h2 : α / 2 * p * (4 * (log 2 + 1) / α) ≤ α / 2 * p * (r0 - 1 - log r0) :=
      mul_le_mul_of_nonneg_left hr0log (by positivity)
    have e : α / 2 * p * (4 * (log 2 + 1) / α) = 2 * p * (log 2 + 1) := by field_simp; ring
    rw [e] at h2
    nlinarith
  -- the buckets
  have hT3 : ∀ k ∈ Finset.range N, (2 : ℝ) ^ p * ((gaussV (E := Fin n) 1).real
      {w | ∑ i, w i ^ 2 ≤ (r0 + (k + 1) * h) * n} *
      (gaussV (E := Fin p) 1).real {g | ∀ i, g i - (∑ k, g k) / p ≤
        (n * (1 + u) - n * (r0 + k * h)) / √((r0 + k * h) * n * p)}) ≤ (2 + K) * exp (-κ * p) := by
    intro k hk
    have hkN := Finset.mem_range.1 hk
    have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
    have e : r0 + (k + 1) * h = (r0 + k * h) + h := by ring
    rw [e]
    exact bucket_bound hn hp hα0 hh hr0 hu hh1 hh3 (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      (by nlinarith) (by linarith [hks k hkN]) hm hM hK hL0 hL2 hLM (hML k hkN) hκ hκ1 hκ2 hI0 hj2 hj3
  refine hfin.trans ?_
  rw [mul_add, Finset.mul_sum]
  have hsum := Finset.sum_le_sum hT3
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have e : ((p : ℝ) + (1 + N * (2 + K))) * exp (-κ * p) =
      p * exp (-κ * p) + exp (-κ * p) + N * ((2 + K) * exp (-κ * p)) := by ring
  rw [e]
  linarith

theorem thm_cubelm_prob {α : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (η : ℝ) (hη : 0 < η) :
    ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | cubeV1 (n j) (p j) ω ≤ (√(slm α) - η) * n j} := by
  have hα0 : 0 < α := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x, x = √(slm α) - η := ⟨_, rfl⟩
  rw [← hxdef]
  by_cases hx : x < 0
  · have hemp : ∀ j, (gam (n j) (p j) 1).real {ω | cubeV1 (n j) (p j) ω ≤ x * n j} = 0 := fun j => by
      have : {ω : Noise (n j) (p j) 1 → ℝ | cubeV1 (n j) (p j) ω ≤ x * n j} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h0 := cubeV1_nonneg (hs.pos j).1 ω
        have : x * (n j : ℝ) < 0 := mul_neg_of_neg_of_pos hx (Nat.cast_pos.2 (hs.pos j).1)
        linarith
      rw [this, measureReal_empty]
    unfold ProbTo0
    simp_rw [hemp]
    exact tendsto_const_nhds
  push Not at hx
  -- the rate gap
  have hslm0 : 0 ≤ slm α := Real.sSup_nonneg fun s hs => hs.1.1.le
  have hxs : x ^ 2 < slm α := by
    have h1 : x < √(slm α) := by linarith
    have := pow_lt_pow_left₀ h1 hx two_ne_zero
    rwa [sq_sqrt hslm0] at this
  have hne : {s ∈ Set.Ioo (0 : ℝ) 1 |
      log 2 < sInf ((fun r => Irate α r + cRate (t0 α r)) '' Set.Ioc 0 s)}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : slm α = 0 := by rw [slm, h, Real.sSup_empty]
    nlinarith [sq_nonneg x]
  obtain ⟨s', ⟨hs'01, hs'm⟩, hss'⟩ := exists_lt_of_lt_csSup hne hxs
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = sInf ((fun r => Irate α r + cRate (t0 α r)) '' Set.Ioc 0 s') - log 2 :=
    ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hm : ∀ r ∈ Set.Ioc 0 s', log 2 + δ ≤ Irate α r + cRate (t0 α r) := fun r hr => by
    rw [hδdef, add_sub_cancel]
    exact csInf_le ⟨0, by rintro _ ⟨r', hr', rfl⟩; exact add_nonneg (Irate_nonneg hα0.le hr'.1) (cRate_nonneg _)⟩
      ⟨r, hr, rfl⟩
  clear hδdef hs'm hne
  -- r0
  obtain ⟨r0, hr0def⟩ : ∃ r0, r0 = min (s' / 2) (exp (-(4 * (log 2 + 1) / α + 1))) := ⟨_, rfl⟩
  have hr0 : 0 < r0 := by rw [hr0def]; exact lt_min (by linarith [hs'01.1]) (exp_pos _)
  have hr0s' : r0 < s' := by rw [hr0def]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hs'01.1])
  have hr01 : r0 ≤ 1 := by linarith [hs'01.2]
  have hr0log : 4 * (log 2 + 1) / α ≤ r0 - 1 - log r0 := by
    have h1 : log r0 ≤ -(4 * (log 2 + 1) / α + 1) := by
      rw [← Real.log_exp (-(4 * (log 2 + 1) / α + 1))]
      exact Real.log_le_log hr0 (hr0def ▸ min_le_right _ _)
    linarith
  clear hr0def
  -- h
  obtain ⟨h, hhdef⟩ : ∃ h, h = min (r0 / 2) (min (1 - s') (δ * r0 / (8 * α))) := ⟨_, rfl⟩
  have hh : 0 < h := by
    rw [hhdef]; exact lt_min (by linarith) (lt_min (by linarith [hs'01.2]) (by positivity))
  have hh1 : h ≤ r0 / 2 := hhdef ▸ min_le_left _ _
  have hh2 : h ≤ 1 - s' := hhdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hh3 : h * (8 * α) ≤ δ * r0 := by
    have : h ≤ δ * r0 / (8 * α) := hhdef ▸ (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  clear hhdef
  -- N
  obtain ⟨N, hNdef⟩ : ∃ N, N = ⌈(x ^ 2 - r0) / h⌉₊ := ⟨_, rfl⟩
  have hsN : x ^ 2 ≤ r0 + N * h := by
    have := Nat.le_ceil ((x ^ 2 - r0) / h)
    rw [← hNdef, div_le_iff₀ hh] at this; linarith
  have hk_lt_s : ∀ k : ℕ, k < N → r0 + k * h < x ^ 2 := by
    intro k hk
    have h1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hpos : 0 < (x ^ 2 - r0) / h := Nat.ceil_pos.1 (by omega)
    have h2 : (N : ℝ) < (x ^ 2 - r0) / h + 1 := hNdef ▸ Nat.ceil_lt_add_one hpos.le
    have h3 : (k : ℝ) < (x ^ 2 - r0) / h := by linarith
    have := (lt_div_iff₀ hh).1 h3
    linarith
  have hN1 : r0 + N * h ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0]; simpa using hr01
    · have := hk_lt_s (N - 1) (by omega)
      have e : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [e] at this
      nlinarith
  have hks : ∀ k : ℕ, k < N → r0 + k * h ≤ s' := fun k hk => by linarith [hk_lt_s k hk]
  clear hNdef
  -- u, M, K
  obtain ⟨u, hu⟩ : ∃ u, u = h * √r0 / 4 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨L, hLdef⟩ : ∃ L, L = √(2 * (log 2 + 1)) := ⟨_, rfl⟩
  have hL2 : L ^ 2 = 2 * (log 2 + 1) := by rw [hLdef]; exact Real.sq_sqrt (by positivity)
  have hL0 : 0 ≤ L := by rw [hLdef]; exact Real.sqrt_nonneg _
  obtain ⟨M, hMdef⟩ : ∃ M, M = |t0 α (r0 / 2)| + L + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  have hLM : L ≤ M := by rw [hMdef]; linarith [abs_nonneg (t0 α (r0 / 2))]
  have hML : ∀ k : ℕ, k < N → L ≤ M - (t0 α (r0 + k * h - h) - √α * h / 4) := by
    intro k hk
    have hlo : r0 / 2 ≤ r0 + k * h - h := by
      have : (0 : ℝ) ≤ k * h := by positivity
      linarith
    have hhi : r0 + k * h - h ≤ 1 := by linarith [hks k hk, hs'01.2]
    have h1 := t0_anti hα0 (by linarith) hlo hhi
    have h2 := le_abs_self (t0 α (r0 / 2))
    have h3 : 0 ≤ √α * h / 4 := by positivity
    rw [hMdef]; linarith
  obtain ⟨K, hKdef⟩ : ∃ K, K = ⌈2 * M / (√α * h / 4)⌉₊ := ⟨_, rfl⟩
  have hK : 2 * M ≤ K * (√α * h / 4) := by
    have := Nat.le_ceil (2 * M / (√α * h / 4)); rwa [← hKdef, div_le_iff₀ (by positivity)] at this
  -- κ
  have hcu : 0 < u - log (1 + u) := by
    have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u) (by linarith)
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = min 1 (min (δ / 2) (α * (u - log (1 + u)) / 4)) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min one_pos (lt_min (by linarith) (by positivity))
  have hκ1 : κ ≤ 1 := hκdef ▸ min_le_left _ _
  have hκ2 : κ ≤ δ / 2 := hκdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ α * (u - log (1 + u)) / 4 := hκdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨I0, hI0⟩ : ∃ I0, I0 = Irate α (r0 / 2) := ⟨_, rfl⟩
  have hI0' : 0 ≤ I0 := hI0 ▸ Irate_nonneg hα0.le (by linarith)
  -- eventual conditions
  have hρ := hs.ratio
  have hE1 : ∀ᶠ j in atTop, α / 2 ≤ (n j : ℝ) / p j :=
    (hρ.eventually (le_mem_nhds (by linarith : α / 2 < α)))
  have hE2 : ∀ᶠ j in atTop, |√((n j : ℝ) / p j) - √α| * ((1 + u) / √r0) ≤ √α * h / 4 := by
    have hc : Tendsto (fun j => √((n j : ℝ) / p j)) atTop (𝓝 (√α)) :=
      (Real.continuous_sqrt.tendsto α).comp hρ
    have h1 : 0 < (1 + u) / √r0 := by positivity
    have hpos : 0 < (√α * h / 4) / ((1 + u) / √r0) := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hc _ hpos] with j hj
    rw [Real.dist_eq] at hj
    calc |√((n j : ℝ) / p j) - √α| * ((1 + u) / √r0) ≤ (√α * h / 4) / ((1 + u) / √r0) * ((1 + u) / √r0) :=
          mul_le_mul_of_nonneg_right hj.le h1.le
      _ = √α * h / 4 := by field_simp
  have hE3 : ∀ᶠ j in atTop, |(n j : ℝ) / p j / α - 1| * I0 ≤ δ / 4 := by
    have hc : Tendsto (fun j => (n j : ℝ) / p j / α) atTop (𝓝 1) := by
      have := hρ.div_const α; rwa [div_self hα0.ne'] at this
    have hpos : 0 < δ / 4 / (I0 + 1) := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hc _ hpos] with j hj
    rw [Real.dist_eq] at hj
    calc |(n j : ℝ) / p j / α - 1| * I0 ≤ δ / 4 / (I0 + 1) * I0 := mul_le_mul_of_nonneg_right hj.le hI0'
      _ ≤ δ / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have hbound : ∀ᶠ j in atTop, (gam (n j) (p j) 1).real {ω | cubeV1 (n j) (p j) ω ≤ x * n j} ≤
      ((p j : ℝ) + (1 + N * (2 + K))) * exp (-κ * p j) := by
    filter_upwards [hE1, hE2, hE3] with j hj1 hj2 hj3
    exact cube_step (hs.pos j).1 (hs.pos j).2 hα0 hh hr0 hr01 hu hh1 hh3 hsN hN1 hks hr0log hm hM hK hL0
      hL2 hLM hML hκ hκ1 hκ2 hκ3 hI0 hj1 hj2 hj3
  have hlim : Tendsto (fun j => ((p j : ℝ) + (1 + N * (2 + K))) * exp (-κ * p j)) atTop (𝓝 0) :=
    (tendsto_lin_mul_exp hκ).comp (tendsto_natCast_atTop_atTop.comp hs.tend)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) hbound

lemma cubeV1_cont_int {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    Continuous (cubeV1 n p) ∧ Integrable (cubeV1 n p) (gam n p 1) := by
  have hMcode : 0 < Fintype.card (Fin p → Bool) := Fintype.card_pos
  have hlip := V1_lipschitz (QL := one1) (QR := one1) (f := 0) hn hp hMcode (shell_one1_nonempty hn)
    Set.Subset.rfl (cubeCode_mem_shell p) ⟨0, fun _ _ _ => by simp⟩
  have h := GaussianComparison.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg _) hlip.2
  exact ⟨h.1, h.2.1⟩

/-- **`thm:cubelm`** (a local-minimum first moment). For the hypercube, `α > 1`:
`P(V₁ ≤ (√s_lm − η)n) → 0` for every `η > 0`, and `liminf E V₁/n ≥ √s_lm`. -/
theorem thm_cubelm {α : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) :
    (∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | cubeV1 (n j) (p j) ω ≤ (√(slm α) - η) * n j}) ∧
    LiminfGe (fun j => (∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1) / n j) (√(slm α)) := by
  refine ⟨fun η hη => thm_cubelm_prob hα hs η hη, fun ε hε => ?_⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = √(slm α) - ε / 2 := ⟨_, rfl⟩
  have hP := thm_cubelm_prob hα hs (ε / 2) (by positivity)
  rw [← hcdef] at hP
  have hev : ∀ᶠ j in atTop, |c| * (gam (n j) (p j) 1).real
      {ω | cubeV1 (n j) (p j) ω ≤ c * n j} ≤ ε / 2 := by
    have := (hP.const_mul |c|)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev] with j hj
  obtain ⟨hn, hp⟩ := hs.pos j
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  obtain ⟨hcont, hint⟩ := cubeV1_cont_int hn hp
  have hnonneg : 0 ≤ ∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1 :=
    integral_nonneg fun ω => cubeV1_nonneg hn ω
  by_cases hc : c < 0
  · have : 0 ≤ (∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1) / n j := div_nonneg hnonneg hn0.le
    rw [hcdef] at hc
    linarith
  push Not at hc
  obtain ⟨S, hSdef⟩ : ∃ S : Set (Noise (n j) (p j) 1 → ℝ), S = {ω | cubeV1 (n j) (p j) ω ≤ c * n j} :=
    ⟨_, rfl⟩
  rw [← hSdef] at hj
  have hS : MeasurableSet S := hSdef ▸ measurableSet_le hcont.measurable measurable_const
  have hpt : ∀ ω, c * n j - S.indicator (fun _ => c * n j) ω ≤ cubeV1 (n j) (p j) ω := fun ω => by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, sub_self]; exact cubeV1_nonneg hn ω
    · rw [Set.indicator_of_notMem hω, sub_zero]
      rw [hSdef] at hω; simp only [Set.mem_ofPred_eq, not_le] at hω; exact hω.le
  have hI := integral_sub (μ := gam (n j) (p j) 1) (integrable_const (c * n j))
    ((integrable_const (c * n j)).indicator hS)
  have hmono : ∫ ω, (c * n j - S.indicator (fun _ => c * n j) ω) ∂gam (n j) (p j) 1 ≤
      ∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1 :=
    integral_mono ((integrable_const (c * n j)).sub ((integrable_const (c * n j)).indicator hS)) hint hpt
  rw [hI, integral_indicator_const _ hS, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ,
    one_mul] at hmono
  rw [le_div_iff₀ hn0]
  have habs : |c| = c := abs_of_nonneg hc
  rw [habs] at hj
  have : c * n j * (gam (n j) (p j) 1).real S ≤ ε / 2 * n j := by
    have := mul_le_mul_of_nonneg_right hj hn0.le; linarith
  have e : c * n j = √(slm α) * n j - ε / 2 * n j := by rw [hcdef]; ring
  have e2 : (√(slm α) - ε) * n j = √(slm α) * n j - ε * n j := by ring
  rw [e2]
  linarith

end GaussianComparison.Limit
