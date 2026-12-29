/-
Paper V, `thm:matrix_hj_slice` (a): rounding the size to a multiple of a denominator.

For `p = p₀ + e`, fixing the last `e` rows compares the free energy of a type class at size `p` with that of a type
class at size `p₀` (Step 4 of the paper's proof): the energy changes by at most `λc√n‖X‖_op β` with
`β = O(√(e/p))`, one block of the sum gives one inequality, and Gaussian concentration over the at most `m^e` patterns
of the last rows the other.
-/
import GaussianComparison.Cascade.HJSliceA

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section Round

variable {k m n p₀ e : ℕ} {V : Fin m → Fin k → ℝ}

/-- The noise of size `p₀` inside the noise of size `p₀ + e` (the first `p₀` columns). -/
def selR (n p₀ e k : ℕ) : Noise n p₀ k → Noise n (p₀ + e) k
  | Sum.inl (i, j) => Sum.inl (i, Fin.castAdd e j)
  | Sum.inr (Sum.inl (j, a)) => Sum.inr (Sum.inl (Fin.castAdd e j, a))
  | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)

lemma selR_inj : Function.Injective (selR n p₀ e k) := by
  rintro ((⟨i, j⟩) | (⟨j, a⟩ | x)) ((⟨i', j'⟩) | (⟨j', a'⟩ | x')) h <;> simp_all [selR, Fin.castAdd_inj]

/-- The difference of the two row matrices. -/
def Mrnd (V : Fin m → Fin k → ℝ) (d₁ d₂ : ℝ) (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m) : Mat (p₀ + e) k :=
  Matrix.of fun j a => Fin.addCases (fun j₀ => d₁ * V (c₀ j₀) a) (fun j₁ => d₂ * V (c₁ j₁) a) j

lemma frob_Mrnd (d₁ d₂ : ℝ) (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m) :
    √(frob (Mrnd V d₁ d₂ c₀ c₁) (Mrnd V d₁ d₂ c₀ c₁)) ≤ |d₁| * √(s2V V * p₀) + |d₂| * √(s2V V * e) := by
  have hs := s2V_nonneg V
  have h : frob (Mrnd V d₁ d₂ c₀ c₁) (Mrnd V d₁ d₂ c₀ c₁) ≤ d₁ ^ 2 * (s2V V * p₀) + d₂ ^ 2 * (s2V V * e) := by
    simp only [frob, Mrnd, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    have h1 : ∀ (d : ℝ) (x : Fin m), ∑ a, d * V x a * (d * V x a) ≤ d ^ 2 * s2V V := fun d x => by
      have := norm_le_s2V V x
      have e : ∑ a, d * V x a * (d * V x a) = d ^ 2 * ∑ a, V x a ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [e]; exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have s1 : ∑ j₀ : Fin p₀, ∑ a, d₁ * V (c₀ j₀) a * (d₁ * V (c₀ j₀) a) ≤ d₁ ^ 2 * (s2V V * p₀) :=
      (Finset.sum_le_sum fun j₀ _ => h1 d₁ (c₀ j₀)).trans (by simp; nlinarith [sq_nonneg d₁])
    have s2 : ∑ j₁ : Fin e, ∑ a, d₂ * V (c₁ j₁) a * (d₂ * V (c₁ j₁) a) ≤ d₂ ^ 2 * (s2V V * e) :=
      (Finset.sum_le_sum fun j₁ _ => h1 d₂ (c₁ j₁)).trans (by simp; nlinarith [sq_nonneg d₂])
    linarith
  calc _ ≤ √(d₁ ^ 2 * (s2V V * p₀) + d₂ ^ 2 * (s2V V * e)) := Real.sqrt_le_sqrt h
    _ ≤ √(d₁ ^ 2 * (s2V V * p₀)) + √(d₂ ^ 2 * (s2V V * e)) := sqrt_add_le' (by positivity) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]

/-- The row matrices at the two sizes differ by `X M`. -/
lemma Xc_append (ω : Noise n (p₀ + e) k → ℝ) (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m) :
    Xc ω * rowsV V (Fin.append c₀ c₁) - Xc (fun z => ω (selR n p₀ e k z)) * rowsV V c₀ =
      (Xof fun z => ω (Sum.inl z)) *
        Mrnd V ((√((p₀ + e : ℕ) : ℝ))⁻¹ - (√(p₀ : ℝ))⁻¹) (√((p₀ + e : ℕ) : ℝ))⁻¹ c₀ c₁ := by
  ext i a
  simp only [Xc, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Xof, Matrix.of_apply,
    rowsV, Mrnd, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right, selR,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- The rounding factor `β`. -/
def betaR (V : Fin m → Fin k → ℝ) (p₀ e : ℕ) : ℝ :=
  ((√(p₀ : ℝ))⁻¹ - (√((p₀ + e : ℕ) : ℝ))⁻¹) * √(s2V V * p₀) + (√((p₀ + e : ℕ) : ℝ))⁻¹ * √(s2V V * e)

lemma inv_sqrt_anti (hp₀ : 0 < p₀) : (√((p₀ + e : ℕ) : ℝ))⁻¹ ≤ (√(p₀ : ℝ))⁻¹ := by
  have : (0 : ℝ) < p₀ := by exact_mod_cast hp₀
  exact inv_anti₀ (Real.sqrt_pos.2 this) (Real.sqrt_le_sqrt (by push_cast; linarith [(e.cast_nonneg : (0 : ℝ) ≤ e)]))

/-- **The energy at size `p₀ + e` against size `p₀`.** -/
lemma Eng_append (hp₀ : 0 < p₀) {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) {lam : ℝ} (hlam : 0 ≤ lam)
    (ω : Noise n (p₀ + e) k → ℝ) (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m) :
    |Eng n lam u V ω (Fin.append c₀ c₁) - Eng n lam u V (fun z => ω (selR n p₀ e k z)) c₀| ≤
      lam * c * √(n : ℝ) * Wop ω * betaR V p₀ e := by
  unfold Eng
  have h := sepPhi_lip hc (Xc ω * rowsV V (Fin.append c₀ c₁)) (Xc (fun z => ω (selR n p₀ e k z)) * rowsV V c₀)
  rw [Xc_append] at h
  have h2 := frob_mul_opn (Xof fun z => ω (Sum.inl z))
    (Mrnd V ((√((p₀ + e : ℕ) : ℝ))⁻¹ - (√(p₀ : ℝ))⁻¹) (√((p₀ + e : ℕ) : ℝ))⁻¹ c₀ c₁)
  have hW : 0 ≤ Wop ω := norm_nonneg _
  have h3 : √(frob ((Xof fun z => ω (Sum.inl z)) *
      Mrnd V ((√((p₀ + e : ℕ) : ℝ))⁻¹ - (√(p₀ : ℝ))⁻¹) (√((p₀ + e : ℕ) : ℝ))⁻¹ c₀ c₁)
      ((Xof fun z => ω (Sum.inl z)) *
      Mrnd V ((√((p₀ + e : ℕ) : ℝ))⁻¹ - (√(p₀ : ℝ))⁻¹) (√((p₀ + e : ℕ) : ℝ))⁻¹ c₀ c₁)) ≤ Wop ω * betaR V p₀ e := by
    refine (Real.sqrt_le_sqrt h2).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hW]
    refine mul_le_mul_of_nonneg_left ((frob_Mrnd _ _ c₀ c₁).trans (le_of_eq ?_)) hW
    unfold betaR
    rw [abs_of_nonpos (sub_nonpos.2 (inv_sqrt_anti hp₀)), abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    ring
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hlam]
  have := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hlam
  calc _ ≤ _ := this
    _ = _ := by ring

lemma typ_append' {p p' : ℕ} (c₁ : Fin p → Fin m) (c₂ : Fin p' → Fin m) (x : Fin m) :
    ((p + p' : ℕ) : ℝ) * typ (Fin.append c₁ c₂) x = p * typ c₁ x + p' * typ c₂ x := by
  have hcard : ∀ {q : ℕ} (c : Fin q → Fin m), ((univ.filter fun i => c i = x).card : ℝ) =
      ∑ i, if c i = x then (1 : ℝ) else 0 := fun c => by
    rw [Finset.card_filter]; push_cast; rfl
  have hq : ∀ {q : ℕ} (c : Fin q → Fin m), (q : ℝ) * typ c x = ∑ i, if c i = x then (1 : ℝ) else 0 :=
    fun {q} c => by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp
      · rw [typ, ← hcard]; field_simp
  rw [hq, hq, hq, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The type of the first `p₀` rows, given the last ones. -/
def nuRd (p₀ e : ℕ) (ν : Fin m → ℝ) (c₁ : Fin e → Fin m) : Fin m → ℝ :=
  fun x => (((p₀ + e : ℕ) : ℝ) * ν x - e * typ c₁ x) / p₀

lemma typ_append_iff (hp₀ : 0 < p₀) (ν : Fin m → ℝ) (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m) :
    typ (Fin.append c₀ c₁) = ν ↔ typ c₀ = nuRd p₀ e ν c₁ := by
  have hp : (0 : ℝ) < p₀ := by exact_mod_cast hp₀
  have hpe : (0 : ℝ) < ((p₀ + e : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p₀ + e)
  constructor
  · rintro rfl; funext x
    rw [nuRd, typ_append', eq_div_iff hp.ne']; ring
  · intro h; funext x
    have := typ_append' c₀ c₁ x
    rw [h, nuRd, mul_div_cancel₀ _ hp.ne'] at this
    have : ((p₀ + e : ℕ) : ℝ) * typ (Fin.append c₀ c₁) x = ((p₀ + e : ℕ) : ℝ) * ν x := by linarith
    exact mul_left_cancel₀ hpe.ne' this

open Classical in
/-- **Splitting a type class by its last rows.** -/
lemma Zty_split (hp₀ : 0 < p₀) (μ : Fin m → ℝ) (E : (Fin (p₀ + e) → Fin m) → ℝ) (ν : Fin m → ℝ) :
    Zty μ E ν = ∑ c₁ : Fin e → Fin m, (∏ i, μ (c₁ i)) *
      ∑ c₀ ∈ univ.filter (fun c₀ : Fin p₀ → Fin m => typ c₀ = nuRd p₀ e ν c₁),
        (∏ i, μ (c₀ i)) * exp (E (Fin.append c₀ c₁)) := by
  unfold Zty
  rw [Finset.sum_filter]
  rw [← (Fin.appendEquiv p₀ e).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk]
  by_cases h : typ c₀ = nuRd p₀ e ν c₁
  · have h' := (typ_append_iff hp₀ ν c₀ c₁).2 h
    simp only [h', h, if_true, Fin.prod_univ_add, Fin.append_left, Fin.append_right]; ring
  · have h' : ¬ typ (Fin.append c₀ c₁) = ν := fun h' => h ((typ_append_iff hp₀ ν c₀ c₁).1 h')
    simp only [h', h, if_false, mul_zero]

section LogZ

variable {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {c : NNReal} {lam : ℝ}

/-- The energy shift `Δ = λc√n‖X‖_op β`. -/
def DelR (n : ℕ) (lam : ℝ) (c : NNReal) (V : Fin m → Fin k → ℝ) (p₀ e : ℕ) (ω : Noise n (p₀ + e) k → ℝ) : ℝ :=
  lam * c * √(n : ℝ) * Wop ω * betaR V p₀ e

open Classical in
lemma Zin_bounds (hp₀ : 0 < p₀) (hpos : ∀ x, 0 < μ x) (hc : LipschitzWith c u) (hlam : 0 ≤ lam)
    (ω : Noise n (p₀ + e) k → ℝ) (ν : Fin m → ℝ) (c₁ : Fin e → Fin m) :
    exp (-DelR n lam c V p₀ e ω) * Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (nuRd p₀ e ν c₁) ≤
      ∑ c₀ ∈ univ.filter (fun c₀ : Fin p₀ → Fin m => typ c₀ = nuRd p₀ e ν c₁),
        (∏ i, μ (c₀ i)) * exp (Eng n lam u V ω (Fin.append c₀ c₁)) ∧
    ∑ c₀ ∈ univ.filter (fun c₀ : Fin p₀ → Fin m => typ c₀ = nuRd p₀ e ν c₁),
        (∏ i, μ (c₀ i)) * exp (Eng n lam u V ω (Fin.append c₀ c₁)) ≤
      exp (DelR n lam c V p₀ e ω) * Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (nuRd p₀ e ν c₁) := by
  unfold Zty
  rw [Finset.mul_sum, Finset.mul_sum]
  have hw : ∀ c₀ : Fin p₀ → Fin m, 0 ≤ ∏ i, μ (c₀ i) := fun c₀ => Finset.prod_nonneg fun i _ => (hpos _).le
  constructor
  · refine Finset.sum_le_sum fun c₀ _ => ?_
    have h := abs_le.1 (Eng_append (V := V) hp₀ hc hlam ω c₀ c₁)
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by unfold DelR; linarith [h.1])) (hw c₀)
  · refine Finset.sum_le_sum fun c₀ _ => ?_
    have h := abs_le.1 (Eng_append (V := V) hp₀ hc hlam ω c₀ c₁)
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by unfold DelR; linarith [h.2])) (hw c₀)

/-- **One block of the sum.** -/
lemma logZ_round_lower (hp₀ : 0 < p₀) (hV : FinSet V μ) (hc : LipschitzWith c u) (hlam : 0 ≤ lam)
    (ω : Noise n (p₀ + e) k → ℝ) {ν : Fin m → ℝ} (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m)
    (hν : typ (Fin.append c₀ c₁) = ν) :
    e * log (∏ y, μ y) - DelR n lam c V p₀ e ω + log (Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (typ c₀)) ≤
      log (Zty μ (Eng n lam u V ω) ν) := by
  classical
  have hpos := hV.pos
  have hle : ∀ x, μ x ≤ 1 := fun x => by
    rw [← hV.sum]; exact Finset.single_le_sum (f := μ) (fun y _ => (hpos y).le) (mem_univ x)
  have hP : 0 < ∏ y, μ y := Finset.prod_pos fun y _ => hpos y
  have ht : typ c₀ = nuRd p₀ e ν c₁ := (typ_append_iff hp₀ ν c₀ c₁).1 hν
  have hZ0 := Zty_pos hpos (Eng n lam u V fun z => ω (selR n p₀ e k z)) ⟨c₀, rfl⟩
  have hb := (Zin_bounds (V := V) (u := u) hp₀ hpos hc hlam ω ν c₁).1
  have hZe : Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (typ c₀) =
      Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (nuRd p₀ e ν c₁) := by rw [ht]
  rw [← hZe] at hb
  have hw1 : (∏ y, μ y) ^ e ≤ ∏ i, μ (c₁ i) := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => hP.le) fun i _ => prod_le_self hpos hle (c₁ i)
  have hsplit := Zty_split hp₀ μ (Eng n lam u V ω) ν
  have hterm : (∏ i, μ (c₁ i)) * ∑ c₀ ∈ univ.filter (fun c₀ : Fin p₀ → Fin m => typ c₀ = nuRd p₀ e ν c₁),
      (∏ i, μ (c₀ i)) * exp (Eng n lam u V ω (Fin.append c₀ c₁)) ≤ Zty μ (Eng n lam u V ω) ν := by
    rw [hsplit]
    refine Finset.single_le_sum (f := fun c₁ : Fin e → Fin m => (∏ i, μ (c₁ i)) *
      ∑ c₀ ∈ univ.filter (fun c₀ : Fin p₀ → Fin m => typ c₀ = nuRd p₀ e ν c₁),
        (∏ i, μ (c₀ i)) * exp (Eng n lam u V ω (Fin.append c₀ c₁))) (fun c₁ _ => mul_nonneg
          (Finset.prod_nonneg fun i _ => (hpos _).le) (Finset.sum_nonneg fun c₀ _ =>
            mul_nonneg (Finset.prod_nonneg fun i _ => (hpos _).le) (exp_pos _).le)) (mem_univ c₁)
  have hchain : (∏ y, μ y) ^ e * (exp (-DelR n lam c V p₀ e ω) *
      Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (typ c₀)) ≤ Zty μ (Eng n lam u V ω) ν :=
    (mul_le_mul hw1 hb (by positivity) (Finset.prod_nonneg fun i _ => (hpos _).le)).trans hterm
  have := Real.log_le_log (by positivity) hchain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (exp_pos _).ne' hZ0.ne', Real.log_exp,
    Real.log_pow] at this
  linarith

open Classical in
/-- The admissible patterns of the last rows. -/
def NfR (p₀ e : ℕ) (ν : Fin m → ℝ) : Finset (Fin e → Fin m) := univ.filter fun c₁ => IsType p₀ (nuRd p₀ e ν c₁)

lemma NfR_nonempty (hp₀ : 0 < p₀) {ν : Fin m → ℝ} (hν : IsType (p₀ + e) ν) : (NfR p₀ e ν).Nonempty := by
  classical
  obtain ⟨c, rfl⟩ := hν
  refine ⟨fun i => c (Fin.natAdd p₀ i), ?_⟩
  simp only [NfR, mem_filter, mem_univ, true_and]
  refine ⟨fun i => c (Fin.castAdd e i), ?_⟩
  refine (typ_append_iff hp₀ _ _ _).1 ?_
  congr 1; exact Fin.append_castAdd_natAdd

/-- **The other inequality, before averaging.** -/
lemma logZ_round_upper (hp₀ : 0 < p₀) (hV : FinSet V μ) (hc : LipschitzWith c u) (hlam : 0 ≤ lam)
    (ω : Noise n (p₀ + e) k → ℝ) {ν : Fin m → ℝ} :
    log (Zty μ (Eng n lam u V ω) ν) ≤ DelR n lam c V p₀ e ω +
      log (∑ c₁ ∈ NfR p₀ e ν, exp (log (Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (nuRd p₀ e ν c₁)))) := by
  classical
  have hpos := hV.pos
  have hle : ∀ x, μ x ≤ 1 := fun x => by
    rw [← hV.sum]; exact Finset.single_le_sum (f := μ) (fun y _ => (hpos y).le) (mem_univ x)
  set Z₀ : (Fin e → Fin m) → ℝ := fun c₁ => Zty μ (Eng n lam u V fun z => ω (selR n p₀ e k z)) (nuRd p₀ e ν c₁)
  have hZ₀ : ∀ c₁, 0 ≤ Z₀ c₁ := fun c₁ => Finset.sum_nonneg fun c₀ _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => (hpos _).le) (exp_pos _).le
  have hout : ∀ c₁ ∉ NfR p₀ e ν, Z₀ c₁ = 0 := fun c₁ hc₁ => by
    simp only [Z₀, Zty]
    refine Finset.sum_eq_zero fun c₀ hc₀ => absurd ?_ hc₁
    simp only [NfR, mem_filter, mem_univ, true_and]
    exact ⟨c₀, (mem_filter.1 hc₀).2⟩
  have hup : Zty μ (Eng n lam u V ω) ν ≤ exp (DelR n lam c V p₀ e ω) * ∑ c₁ ∈ NfR p₀ e ν, Z₀ c₁ := by
    have houtI : ∀ c₁ ∈ (univ : Finset (Fin e → Fin m)), c₁ ∉ NfR p₀ e ν → (∏ i, μ (c₁ i)) *
        ∑ c₀ ∈ univ.filter (fun c₀ : Fin p₀ → Fin m => typ c₀ = nuRd p₀ e ν c₁),
          (∏ i, μ (c₀ i)) * exp (Eng n lam u V ω (Fin.append c₀ c₁)) = 0 := fun c₁ _ hc₁ => by
      rw [Finset.sum_eq_zero fun c₀ hc₀ => absurd (by
        simp only [NfR, mem_filter, mem_univ, true_and]; exact ⟨c₀, (mem_filter.1 hc₀).2⟩) hc₁, mul_zero]
    rw [Zty_split hp₀, ← Finset.sum_subset (subset_univ (NfR p₀ e ν)) houtI, Finset.mul_sum]
    refine Finset.sum_le_sum fun c₁ _ => ?_
    have hb := (Zin_bounds (V := V) (u := u) hp₀ hpos hc hlam ω ν c₁).2
    have hs0 : 0 ≤ ∑ c₀ ∈ univ.filter (fun c₀ : Fin p₀ → Fin m => typ c₀ = nuRd p₀ e ν c₁),
        (∏ i, μ (c₀ i)) * exp (Eng n lam u V ω (Fin.append c₀ c₁)) := Finset.sum_nonneg fun c₀ _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => (hpos _).le) (exp_pos _).le
    have hw : ∏ i, μ (c₁ i) ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hpos _).le) fun i _ => hle _
    calc (∏ i, μ (c₁ i)) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw hs0
      _ ≤ _ := by rw [one_mul]; exact hb
  by_cases hZ : Zty μ (Eng n lam u V ω) ν = 0
  · rw [hZ, Real.log_zero]
    have hD : 0 ≤ DelR n lam c V p₀ e ω := by
      unfold DelR betaR
      have := inv_sqrt_anti (e := e) hp₀
      have : 0 ≤ Wop ω := norm_nonneg _
      have := s2V_nonneg V
      have : (0 : ℝ) ≤ (√(p₀ : ℝ))⁻¹ - (√((p₀ + e : ℕ) : ℝ))⁻¹ := by linarith
      positivity
    by_cases hN : (NfR p₀ e ν).Nonempty
    · exfalso
      obtain ⟨c₁, hc₁⟩ := hN
      obtain ⟨c₀, hc₀⟩ : IsType p₀ (nuRd p₀ e ν c₁) := by simpa [NfR] using hc₁
      have : 0 < Zty μ (Eng n lam u V ω) ν := Zty_pos hpos _ ⟨_, (typ_append_iff hp₀ ν c₀ c₁).2 hc₀⟩
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 hN, Finset.sum_empty, Real.log_zero]; linarith
  · have hZp : 0 < Zty μ (Eng n lam u V ω) ν := lt_of_le_of_ne (Finset.sum_nonneg fun c₀ _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => (hpos _).le) (exp_pos _).le) (Ne.symm hZ)
    have h1 : ∀ c₁ ∈ NfR p₀ e ν, exp (log (Z₀ c₁)) = Z₀ c₁ := fun c₁ hc₁ =>
      Real.exp_log (Zty_pos hpos _ (by simpa [NfR] using hc₁))
    rw [Finset.sum_congr rfl h1]
    have hS : 0 < ∑ c₁ ∈ NfR p₀ e ν, Z₀ c₁ := by
      by_contra hS; push Not at hS
      have : exp (DelR n lam c V p₀ e ω) * ∑ c₁ ∈ NfR p₀ e ν, Z₀ c₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hS
      linarith
    have := Real.log_le_log hZp hup
    rw [Real.log_mul (exp_pos _).ne' hS.ne', Real.log_exp] at this
    exact this

end LogZ

section Avg

variable {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {c : NNReal} {lam : ℝ}

lemma map_selR : (gam n (p₀ + e) k).map (fun ω z => ω (selR n p₀ e k z)) = gam n p₀ k :=
  gaussV_map_sel selR_inj

lemma measurable_selR : Measurable fun (ω : Noise n (p₀ + e) k → ℝ) (z : Noise n p₀ k) => ω (selR n p₀ e k z) :=
  measurable_pi_iff.2 fun z => measurable_pi_apply (selR n p₀ e k z)

lemma integral_selR {f : (Noise n p₀ k → ℝ) → ℝ} (hf : AEStronglyMeasurable f (gam n p₀ k)) :
    ∫ ω, f (fun z => ω (selR n p₀ e k z)) ∂gam n (p₀ + e) k = ∫ ω, f ω ∂gam n p₀ k := by
  have h := map_selR (n := n) (p₀ := p₀) (e := e) (k := k)
  rw [← h] at hf
  conv_rhs => rw [← h]
  rw [integral_map measurable_selR.aemeasurable hf]

lemma integrable_selR {f : (Noise n p₀ k → ℝ) → ℝ} (hf : Integrable f (gam n p₀ k)) :
    Integrable (fun ω => f (fun z => ω (selR n p₀ e k z))) (gam n (p₀ + e) k) := by
  rw [← map_selR (n := n) (p₀ := p₀) (e := e) (k := k)] at hf
  exact (integrable_map_measure hf.1 measurable_selR.aemeasurable).1 hf

lemma DelR_integral (hn : 0 < n) (hp₀ : 0 < p₀) (hlam : 0 ≤ lam) :
    Integrable (DelR n lam c V p₀ e) (gam n (p₀ + e) k) ∧
    ∫ ω, DelR n lam c V p₀ e ω ∂gam n (p₀ + e) k ≤
      lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) := by
  obtain ⟨⟨i1, b1⟩, -, -⟩ := noise_expect (k := k) hn (by omega : 0 < p₀ + e)
  have hβ : 0 ≤ betaR V p₀ e := by
    unfold betaR
    have := inv_sqrt_anti (e := e) hp₀
    have := s2V_nonneg V
    have : (0 : ℝ) ≤ (√(p₀ : ℝ))⁻¹ - (√((p₀ + e : ℕ) : ℝ))⁻¹ := by linarith
    positivity
  have e1 : DelR n lam c V p₀ e = fun ω => (lam * c * √(n : ℝ) * betaR V p₀ e) * Wop ω := by
    funext ω; unfold DelR; ring
  rw [e1]
  refine ⟨i1.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b1 (by positivity)

/-- **Rounding, first half**: `F_{n,ν}` at size `p₀ + e` is at most `F_{n,ν₀}` at size `p₀` plus a small error,
for the type `ν₀` of the first `p₀` rows of any configuration of type `ν`. -/
lemma round_upper (hn : 0 < n) (hp₀ : 0 < p₀) (hV : FinSet V μ) (hc : LipschitzWith c u) (hlam : 0 < lam)
    {ν : Fin m → ℝ} (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m) (hν : typ (Fin.append c₀ c₁) = ν) :
    Fnu n (p₀ + e) lam V μ u ν ≤ Fnu n p₀ lam V μ u (typ c₀) +
      (lam * n)⁻¹ * (-(e * log (∏ y, μ y)) + lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ)))) := by
  have hpos := hV.pos
  obtain ⟨a, b, ha, hb, hcont, hab⟩ := loss_bound (u := u) (Or.inl ⟨c, hc⟩)
  have hI := logZ_integrable hn (by omega : 0 < p₀ + e) hcont ha hb (hab n) hlam V hpos (ν := ν) ⟨_, hν⟩
  have hI0 := logZ_integrable hn hp₀ hcont ha hb (hab n) hlam V hpos (ν := typ c₀) ⟨c₀, rfl⟩
  obtain ⟨hD, hDb⟩ := DelR_integral (V := V) (c := c) (e := e) hn hp₀ hlam.le
  have hpt := fun ω : Noise n (p₀ + e) k → ℝ => logZ_round_lower (u := u) hp₀ hV hc hlam.le ω c₀ c₁ hν
  have hf : Integrable (fun ω : Noise n (p₀ + e) k → ℝ => e * log (∏ y, μ y) - DelR n lam c V p₀ e ω)
      (gam n (p₀ + e) k) := (integrable_const _).sub hD
  have hg := integrable_selR (e := e) hI0
  have hm := integral_mono (hf.add hg) hI hpt
  simp only [Pi.add_apply] at hm
  have h1 := integral_add hf hg
  have h2 := integral_sub (integrable_const (e * log (∏ y, μ y))) hD
  try simp only at h1 h2
  rw [h1, h2, integral_const, integral_selR hI0.1] at hm
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm
  rw [Fnu_eq (fun x => (hpos x).le), Fnu_eq (fun x => (hpos x).le)]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 < lam * n := mul_pos hlam hnr
  have hi : 0 < (lam * n)⁻¹ := inv_pos.2 hc0
  have := mul_le_mul_of_nonneg_left hm hi.le
  nlinarith

/-- **Rounding, second half**, by Gaussian concentration over the patterns of the last rows. -/
lemma round_lower (hn : 0 < n) (hp₀ : 0 < p₀) (hV : FinSet V μ) (hc : LipschitzWith c u) (hlam : 0 < lam)
    {ν : Fin m → ℝ} (hν : IsType (p₀ + e) ν) {s : ℝ} (hs : 0 < s) :
    ∃ c₀ : Fin p₀ → Fin m, ∃ c₁ : Fin e → Fin m, typ (Fin.append c₀ c₁) = ν ∧
      Fnu n p₀ lam V μ u (typ c₀) - (lam * n)⁻¹ * (lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) +
        (1 + 1 / s) * (e * log m) + s * (lam * c * √(n : ℝ) * √(s2V V)) ^ 2 / 2) ≤ Fnu n (p₀ + e) lam V μ u ν := by
  classical
  have hpos := hV.pos
  obtain ⟨a, b, ha, hb, hcont, hab⟩ := loss_bound (u := u) (Or.inl ⟨c, hc⟩)
  have hI := logZ_integrable hn (by omega : 0 < p₀ + e) hcont ha hb (hab n) hlam V hpos hν
  obtain ⟨hD, hDb⟩ := DelR_integral (V := V) (c := c) (e := e) hn hp₀ hlam.le
  set N := NfR p₀ e ν
  have hN : N.Nonempty := NfR_nonempty hp₀ hν
  set L := lam * c * √(n : ℝ) * √(s2V V)
  have hL : 0 ≤ L := by positivity
  set Y : (Fin e → Fin m) → (Noise n p₀ k → ℝ) → ℝ := fun c₁ ω => log (Zty μ (Eng n lam u V ω) (nuRd p₀ e ν c₁))
  have hNt : ∀ c₁ ∈ N, IsType p₀ (nuRd p₀ e ν c₁) := fun c₁ h => by simpa [N, NfR] using h
  have hY : ∀ c₁ ∈ N, ∀ x y, |Y c₁ x - Y c₁ y| ≤ L * √(∑ i, (x i - y i) ^ 2) := fun c₁ h x y =>
    logZty_lip hp₀ hc hlam hpos (hNt c₁ h) x y
  obtain ⟨hlI, hlb⟩ := integral_log_sum_exp_le N hN Y hL hY hs
  have hpt := fun ω : Noise n (p₀ + e) k → ℝ => logZ_round_upper (u := u) hp₀ hV hc hlam.le ω (ν := ν)
  have hg := integrable_selR (e := e) hlI
  have hm := integral_mono hI (hD.add hg) hpt
  simp only [Pi.add_apply] at hm
  have h1 := integral_add hD hg
  try simp only at h1
  rw [h1, integral_selR hlI.1] at hm
  obtain ⟨c₁, hc₁N, hmax⟩ := Finset.exists_mem_eq_sup' hN (fun c₁ => ∫ x, Y c₁ x ∂(gaussV 1))
  obtain ⟨c₀, hc₀⟩ := hNt c₁ hc₁N
  refine ⟨c₀, c₁, (typ_append_iff hp₀ ν c₀ c₁).2 hc₀, ?_⟩
  have hcard : (N.card : ℝ) ≤ (m : ℝ) ^ e := by
    have : N.card ≤ m ^ e := (Finset.card_le_univ N).trans (by simp)
    exact_mod_cast this
  have hcpos : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
  have hlog : log (N.card : ℝ) ≤ e * log m := by
    rw [← Real.log_pow]; exact Real.log_le_log hcpos hcard
  have hY1 : ∫ x, Y c₁ x ∂(gaussV 1) = -(lam * n) * Fnu n p₀ lam V μ u (typ c₀) := by
    rw [Fnu_eq (fun x => (hpos x).le), hc₀]
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    rfl
  rw [Fnu_eq (n := n) (p := p₀ + e) (fun x => (hpos x).le)]
  rw [hmax, hY1] at hlb
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 < lam * n := mul_pos hlam hnr
  have hi : 0 < (lam * n)⁻¹ := inv_pos.2 hc0
  have h1 : (1 + 1 / s) * log (N.card : ℝ) ≤ (1 + 1 / s) * (e * log m) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have htot : ∫ ω, log (Zty μ (Eng n lam u V ω) ν) ∂gam n (p₀ + e) k ≤
      lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) + (-(lam * n) * Fnu n p₀ lam V μ u (typ c₀)) +
        (1 + 1 / s) * (e * log m) + s * L ^ 2 / 2 := by linarith
  have := mul_le_mul_of_nonneg_left htot hi.le
  have e2 : (lam * n)⁻¹ * (-(lam * n) * Fnu n p₀ lam V μ u (typ c₀)) = -Fnu n p₀ lam V μ u (typ c₀) := by
    field_simp
  rw [mul_add, mul_add, mul_add, e2] at this
  have e3 : (lam * n)⁻¹ * (lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) +
      (1 + 1 / s) * (e * log m) + s * L ^ 2 / 2) = (lam * n)⁻¹ * (lam * c * √(n : ℝ) * betaR V p₀ e *
      √(cW1 * (n + (p₀ + e : ℕ)))) + (lam * n)⁻¹ * ((1 + 1 / s) * (e * log m)) + (lam * n)⁻¹ * (s * L ^ 2 / 2) := by
    ring
  rw [e3]
  linarith

end Avg

section Comb

variable {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {c : NNReal} {lam : ℝ}

lemma mod_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : √θ + θ * log (exp 1 / θ) ≤ 4 * √θ := by
  rcases h0.eq_or_lt with rfl | hθ
  · simp
  set t := √θ with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hθ
  have hθt : θ = t ^ 2 := by rw [ht, Real.sq_sqrt h0]
  have hl : log (exp 1 / θ) = 1 - 2 * log t := by
    rw [Real.log_div (exp_pos _).ne' hθ.ne', Real.log_exp, hθt, Real.log_pow]; push_cast; ring
  have hlt : -log t ≤ t⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.2 ht0)
  have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  rw [hl, hθt]
  nlinarith [sq_nonneg t]

lemma sum_typ_le (c₁ : Fin e → Fin m) : ∑ x, typ c₁ x ≤ 1 := by
  simp only [typ_eq_cnt, ← Finset.sum_div]
  have : (∑ x, (cnt c₁ x : ℝ)) = e := by exact_mod_cast sum_cnt c₁
  rw [this]
  rcases Nat.eq_zero_or_pos e with h | h
  · simp [h]
  · rw [div_self (by exact_mod_cast h.ne')]

lemma theta_append (hp₀ : 0 < p₀) {c₀ c₀' : Fin p₀ → Fin m} {c₁ c₁' : Fin e → Fin m}
    (h : typ (Fin.append c₀ c₁) = typ (Fin.append c₀' c₁')) :
    1 / 2 * ∑ x, |typ c₀ x - typ c₀' x| ≤ e / p₀ := by
  have hp : (0 : ℝ) < p₀ := by exact_mod_cast hp₀
  have hx : ∀ x, typ c₀ x - typ c₀' x = e / p₀ * (typ c₁' x - typ c₁ x) := fun x => by
    have h1 := typ_append' c₀ c₁ x
    have h2 := typ_append' c₀' c₁' x
    rw [h] at h1
    field_simp
    linarith
  simp_rw [hx, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ e / p₀), ← Finset.mul_sum]
  have : ∑ x, |typ c₁' x - typ c₁ x| ≤ 2 := by
    have hn : ∀ {q : ℕ} (c : Fin q → Fin m) x, 0 ≤ typ c x := fun c x => by unfold typ; positivity
    calc _ ≤ ∑ x, (typ c₁' x + typ c₁ x) := Finset.sum_le_sum fun x _ => by
          rw [abs_le]; constructor <;> linarith [hn c₁' x, hn c₁ x]
      _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith [sum_typ_le c₁', sum_typ_le c₁]
  have he : (0 : ℝ) ≤ e / p₀ := by positivity
  nlinarith

/-- The error of the rounding. -/
def errRd (G : ℝ → ℝ) (lam : ℝ) (c : NNReal) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (n p₀ e : ℕ) (s : ℝ) : ℝ :=
  4 * G ((p₀ : ℝ) / n) * √((e : ℝ) / p₀) + (lam * n)⁻¹ * (e * |log (∏ y, μ y)| +
    lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) + (1 + 1 / s) * (e * log m) +
      s * (lam * c * √(n : ℝ) * √(s2V V)) ^ 2 / 2)

/-- **Rounding**: `F_{n,ν}` at size `p₀ + e` is within `errRd` of `F_{n,ν₀}` at size `p₀`, for the type `ν₀` of the
first `p₀` rows of any configuration of type `ν`. -/
theorem round_full (hn : 0 < n) (hp₀ : 0 < p₀) (hV : FinSet V μ) (hc : LipschitzWith c u) (hlam : 0 < lam)
    {G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hG : ∀ ν ν' : Fin m → ℝ, IsType p₀ ν → IsType p₀ ν' → ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
      |Fnu n p₀ lam V μ u ν - Fnu n p₀ lam V μ u ν'| ≤ G ((p₀ : ℝ) / n) * (√θ + θ * log (exp 1 / θ)))
    {ν : Fin m → ℝ} (c₀ : Fin p₀ → Fin m) (c₁ : Fin e → Fin m) (hν : typ (Fin.append c₀ c₁) = ν) {s : ℝ}
    (hs : 0 < s) :
    |Fnu n (p₀ + e) lam V μ u ν - Fnu n p₀ lam V μ u (typ c₀)| ≤ errRd G lam c V μ n p₀ e s := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : 0 ≤ (lam * n)⁻¹ := (inv_pos.2 (mul_pos hlam hnr)).le
  have hup := round_upper (u := u) hn hp₀ hV hc hlam c₀ c₁ hν
  obtain ⟨c₀', c₁', hν', hlo⟩ := round_lower (u := u) hn hp₀ hV hc hlam ⟨_, hν⟩ hs
  have hθ := theta_append hp₀ (hν.trans hν'.symm)
  set θ := 1 / 2 * ∑ x, |typ c₀ x - typ c₀' x|
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := theta_le_one ⟨c₀, rfl⟩ ⟨c₀', rfl⟩ hp₀
  have hTM := hG _ _ ⟨c₀, rfl⟩ ⟨c₀', rfl⟩ θ rfl
  have hGp : 0 ≤ G ((p₀ : ℝ) / n) := hG0 _ (by positivity)
  have hmod : G ((p₀ : ℝ) / n) * (√θ + θ * log (exp 1 / θ)) ≤ 4 * G ((p₀ : ℝ) / n) * √((e : ℝ) / p₀) := by
    have := mul_le_mul_of_nonneg_left ((mod_le hθ0 hθ1).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθ) (by norm_num : (0 : ℝ) ≤ 4))) hGp
    linarith
  have hm : 0 ≤ log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hV.ne)
  have hA : 0 ≤ lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) := by
    have : 0 ≤ betaR V p₀ e := by
      unfold betaR
      have := inv_sqrt_anti (e := e) hp₀
      have := s2V_nonneg V
      have : (0 : ℝ) ≤ (√(p₀ : ℝ))⁻¹ - (√((p₀ + e : ℕ) : ℝ))⁻¹ := by linarith
      positivity
    positivity
  have hB : 0 ≤ (1 + 1 / s) * (e * log m) := by positivity
  have hC : 0 ≤ s * (lam * c * √(n : ℝ) * √(s2V V)) ^ 2 / 2 := by positivity
  have hD : -(e * log (∏ y, μ y)) ≤ e * |log (∏ y, μ y)| := by
    have := neg_abs_le (log (∏ y, μ y)); have : (0 : ℝ) ≤ e := Nat.cast_nonneg _; nlinarith
  have hD0 : 0 ≤ e * |log (∏ y, μ y)| := by positivity
  unfold errRd
  rw [abs_le]
  constructor
  · have h1 := abs_le.1 hTM
    have : (lam * n)⁻¹ * (lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) +
        (1 + 1 / s) * (e * log m) + s * (lam * c * √(n : ℝ) * √(s2V V)) ^ 2 / 2) ≤
        (lam * n)⁻¹ * (e * |log (∏ y, μ y)| + lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) +
          (1 + 1 / s) * (e * log m) + s * (lam * c * √(n : ℝ) * √(s2V V)) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hi
    linarith
  · have : (lam * n)⁻¹ * (-(e * log (∏ y, μ y)) + lam * c * √(n : ℝ) * betaR V p₀ e *
        √(cW1 * (n + (p₀ + e : ℕ)))) ≤
        (lam * n)⁻¹ * (e * |log (∏ y, μ y)| + lam * c * √(n : ℝ) * betaR V p₀ e * √(cW1 * (n + (p₀ + e : ℕ))) +
          (1 + 1 / s) * (e * log m) + s * (lam * c * √(n : ℝ) * √(s2V V)) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hi
    have : 0 ≤ 4 * G ((p₀ : ℝ) / n) * √((e : ℝ) / p₀) := by positivity
    linarith

end Comb

section ErrLim

variable {μ : Fin m → ℝ} {c : NNReal} {lam : ℝ}

lemma betaR_le (hp₀ : 0 < p₀) : betaR V p₀ e ≤ 2 * √(s2V V) * √((e : ℝ) / (p₀ + e : ℕ)) := by
  have hp : (0 : ℝ) < p₀ := by exact_mod_cast hp₀
  have hP : (0 : ℝ) < ((p₀ + e : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p₀ + e)
  have hs := s2V_nonneg V
  set q : ℝ := (e : ℝ) / (p₀ + e : ℕ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [div_le_one hP]; push_cast; linarith [(Nat.cast_nonneg p₀ : (0 : ℝ) ≤ p₀)]
  have hsq : q ≤ √q := by
    rw [Real.le_sqrt hq0 hq0]; nlinarith
  have hrat : (p₀ : ℝ) / (p₀ + e : ℕ) = 1 - q := by
    simp only [q]; field_simp; push_cast; ring
  -- first term
  have h1 : ((√(p₀ : ℝ))⁻¹ - (√((p₀ + e : ℕ) : ℝ))⁻¹) * √(s2V V * p₀) ≤ √(s2V V) * q := by
    rw [Real.sqrt_mul hs, sub_mul]
    have e1 : (√(p₀ : ℝ))⁻¹ * (√(s2V V) * √(p₀ : ℝ)) = √(s2V V) := by
      field_simp
    have e2 : (√((p₀ + e : ℕ) : ℝ))⁻¹ * (√(s2V V) * √(p₀ : ℝ)) = √(s2V V) * √(1 - q) := by
      rw [← hrat, Real.sqrt_div hp.le]; field_simp
    rw [e1, e2]
    have : 1 - q ≤ √(1 - q) := by
      rw [Real.le_sqrt (by linarith) (by linarith)]; nlinarith
    have hs0 := Real.sqrt_nonneg (s2V V)
    nlinarith
  have h2 : (√((p₀ + e : ℕ) : ℝ))⁻¹ * √(s2V V * e) = √(s2V V) * √q := by
    rw [Real.sqrt_mul hs, Real.sqrt_div (Nat.cast_nonneg _)]; field_simp
  unfold betaR
  rw [h2]
  have := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (s2V V))
  linarith

/-- **The rounding error vanishes** along any sizes, when at most `D` rows are rounded. -/
lemma errRd_tendsto {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {D : ℕ} {G : ℝ → ℝ}
    (hGc : Continuous G) (hlam : 0 < lam) {p₀ e : ℕ → ℕ} (hpe : ∀ j, p j = p₀ j + e j) (he : ∀ j, e j ≤ D) :
    Tendsto (fun j => errRd G lam c V μ (n j) (p₀ j) (e j) (1 / √(n j : ℝ))) atTop (𝓝 0) := by
  have hn := tendsto_n_atTop hα hs
  have hpR : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hp₀R : Tendsto (fun j => (p₀ j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (tendsto_atTop_add_const_right _ (-(D : ℝ)) hpR)
    have h1 : (p j : ℝ) = p₀ j + e j := by exact_mod_cast hpe j
    have h2 : (e j : ℝ) ≤ D := by exact_mod_cast he j
    linarith
  have hDr : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hev0 : ∀ᶠ j in atTop, 0 < p₀ j ∧ 0 < n j := by
    filter_upwards [(tendsto_natCast_atTop_iff.1 hp₀R).eventually_gt_atTop 0] with j hj
    exact ⟨hj, (hs.pos j).1⟩
  have hinvN : Tendsto (fun j => ((n j : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hinvS : Tendsto (fun j => (√(n j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
  -- `e/p₀ → 0`, `e/p → 0`, `e/n → 0`
  have hEP0 : Tendsto (fun j => (e j : ℝ) / p₀ j) atTop (𝓝 0) :=
    squeeze_zero (fun j => by positivity) (fun j => div_le_div_of_nonneg_right (show (e j : ℝ) ≤ D by exact_mod_cast he j)
      (Nat.cast_nonneg _)) ((tendsto_const_nhds (x := (D : ℝ))).div_atTop hp₀R)
  have hEP : Tendsto (fun j => (e j : ℝ) / ((p₀ j + e j : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => by positivity) (fun j => div_le_div_of_nonneg_right
      (show (e j : ℝ) ≤ D by exact_mod_cast he j) (Nat.cast_nonneg _)) ?_
    refine ((tendsto_const_nhds (x := (D : ℝ))).div_atTop hpR).congr fun j => ?_
    rw [hpe j]
  have hEN : Tendsto (fun j => (e j : ℝ) / n j) atTop (𝓝 0) :=
    squeeze_zero (fun j => by positivity) (fun j => div_le_div_of_nonneg_right (show (e j : ℝ) ≤ D by exact_mod_cast he j)
      (Nat.cast_nonneg _)) ((tendsto_const_nhds (x := (D : ℝ))).div_atTop hn)
  -- T1
  have hPN : Tendsto (fun j => (p₀ j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    have := (tendsto_p_div_n hα hs).sub hEN
    rw [sub_zero] at this
    refine this.congr fun j => ?_
    have h1 : (p j : ℝ) = p₀ j + e j := by exact_mod_cast hpe j
    rw [h1, add_div]; ring
  have hT1 : Tendsto (fun j => 4 * G ((p₀ j : ℝ) / n j) * √((e j : ℝ) / p₀ j)) atTop (𝓝 0) := by
    have h1 := ((hGc.tendsto _).comp hPN).const_mul 4
    have h2 : Tendsto (fun j => √((e j : ℝ) / p₀ j)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hEP0
      rw [Real.sqrt_zero] at this
      exact this
    simpa using h1.mul h2
  -- the four terms of the bracket
  have ha : Tendsto (fun j => (lam * n j)⁻¹ * (e j * |log (∏ y, μ y)|)) atTop (𝓝 0) := by
    have hl := hinvN.const_mul (lam⁻¹ * (D * |log (∏ y, μ y)|))
    rw [mul_zero] at hl
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) hl
    · show (lam * n j)⁻¹ * (e j * |log (∏ y, μ y)|) ≤ lam⁻¹ * (D * |log (∏ y, μ y)|) * ((n j : ℝ))⁻¹
      rw [mul_inv, show lam⁻¹ * (D * |log (∏ y, μ y)|) * ((n j : ℝ))⁻¹ = lam⁻¹ * ((n j : ℝ))⁻¹ *
        (D * |log (∏ y, μ y)|) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast he j) (abs_nonneg _))
        (by positivity)
  have hβ : Tendsto (fun j => betaR V (p₀ j) (e j)) atTop (𝓝 0) := by
    have hb := ((Real.continuous_sqrt.tendsto 0).comp hEP).const_mul (2 * √(s2V V))
    simp only [Real.sqrt_zero, mul_zero] at hb
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [hev0] with j hj
      unfold betaR
      have := inv_sqrt_anti (e := e j) hj.1
      have := s2V_nonneg V
      have : (0 : ℝ) ≤ (√(p₀ j : ℝ))⁻¹ - (√((p₀ j + e j : ℕ) : ℝ))⁻¹ := by linarith
      positivity
    · filter_upwards [hev0] with j hj
      exact betaR_le hj.1
  have hb : Tendsto (fun j => (lam * n j)⁻¹ * (lam * c * √(n j : ℝ) * betaR V (p₀ j) (e j) *
      √(cW1 * (n j + (p₀ j + e j : ℕ))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (c : ℝ) * betaR V (p₀ j) (e j) * √(cW1 * (1 + (p j : ℝ) / n j))) atTop
        (𝓝 ((c : ℝ) * 0 * √(cW1 * (1 + α⁻¹)))) :=
      (hβ.const_mul _).mul ((Real.continuous_sqrt.tendsto _).comp
        (((tendsto_p_div_n hα hs).const_add 1).const_mul cW1))
    rw [mul_zero, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hev0] with j hj
    have hnr : (0 : ℝ) < n j := by exact_mod_cast hj.2
    have hs0 : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hnr
    have hcw : (0 : ℝ) ≤ cW1 := by unfold cW1; have := GaussianComparison.Gauss.gm_nonneg 1; positivity
    rw [← hpe j]
    have e1 : cW1 * (n j + (p j : ℝ)) = (cW1 * (1 + (p j : ℝ) / n j)) * n j := by field_simp
    rw [e1, Real.sqrt_mul (by positivity) (n j : ℝ)]
    field_simp
    rw [Real.sq_sqrt hnr.le]
    ring
  have hc : Tendsto (fun j => (lam * n j)⁻¹ * ((1 + 1 / (1 / √(n j : ℝ))) * (e j * log m))) atTop (𝓝 0) := by
    have hm : 0 ≤ log (m : ℝ) := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast h)
    have hlim : Tendsto (fun j => lam⁻¹ * (D * log m) * (((n j : ℝ))⁻¹ + (√(n j : ℝ))⁻¹)) atTop (𝓝 0) := by
      simpa using (hinvN.add hinvS).const_mul (lam⁻¹ * (D * log m))
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hev0] with j hj
      have : 0 < √(n j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hj.2)
      positivity
    · filter_upwards [hev0] with j hj
      have hnr : (0 : ℝ) < n j := by exact_mod_cast hj.2
      have hs0 : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hnr
      have e1 : (lam * n j)⁻¹ * ((1 + 1 / (1 / √(n j : ℝ))) * (e j * log m)) =
          lam⁻¹ * (e j * log m) * (((n j : ℝ))⁻¹ + (√(n j : ℝ))⁻¹) := by
        have ht : √(n j : ℝ) * ((n j : ℝ))⁻¹ = (√(n j : ℝ))⁻¹ := by
          have h2 : (n j : ℝ) = √(n j : ℝ) * √(n j : ℝ) := (Real.mul_self_sqrt hnr.le).symm
          calc √(n j : ℝ) * ((n j : ℝ))⁻¹ = √(n j : ℝ) * (√(n j : ℝ) * √(n j : ℝ))⁻¹ := by rw [← h2]
            _ = (√(n j : ℝ))⁻¹ := by field_simp
        rw [one_div_one_div, ← ht, mul_inv]
        ring
      rw [e1]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast he j) hm) (by positivity)) (by positivity)
  have hd : Tendsto (fun j => (lam * n j)⁻¹ * (1 / √(n j : ℝ) * (lam * c * √(n j : ℝ) * √(s2V V)) ^ 2 / 2)) atTop
      (𝓝 0) := by
    have h1 := hinvS.const_mul (lam * c ^ 2 * s2V V / 2)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev0] with j hj
    have hnr : (0 : ℝ) < n j := by exact_mod_cast hj.2
    have hs0 : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hnr
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hnr.le, Real.sq_sqrt (s2V_nonneg V)]
    field_simp
  have htot := hT1.add (((ha.add hb).add hc).add hd)
  simp only [add_zero] at htot
  refine htot.congr fun j => ?_
  unfold errRd
  ring

end ErrLim

section At

variable {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {c : NNReal} {lam : ℝ}

lemma typ_nonneg' {q : ℕ} (c : Fin q → Fin m) (x : Fin m) : 0 ≤ typ c x := by unfold typ; positivity

lemma typ_le_one' {q : ℕ} (c : Fin q → Fin m) (x : Fin m) : typ c x ≤ 1 := by
  have := sum_typ_le c
  exact (Finset.single_le_sum (fun y _ => typ_nonneg' c y) (mem_univ x)).trans this

/-- **Rounding at a given size**: every type at size `p = p₀ + e` has a type at size `p₀` entrywise within `e/p₀`
whose free energy is within `errRd`. -/
theorem round_at (hn : 0 < n) (hp₀ : 0 < p₀) {p : ℕ} (hp : p = p₀ + e) (hV : FinSet V μ) (hc : LipschitzWith c u)
    (hlam : 0 < lam) {G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hG : ∀ ν ν' : Fin m → ℝ, IsType p₀ ν → IsType p₀ ν' → ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
      |Fnu n p₀ lam V μ u ν - Fnu n p₀ lam V μ u ν'| ≤ G ((p₀ : ℝ) / n) * (√θ + θ * log (exp 1 / θ)))
    {ν : Fin m → ℝ} (hν : IsType p ν) {s : ℝ} (hs : 0 < s) :
    ∃ ν₁, IsType p₀ ν₁ ∧ (∀ x, |ν x - ν₁ x| ≤ e / p₀) ∧
      |Fnu n p lam V μ u ν - Fnu n p₀ lam V μ u ν₁| ≤ errRd G lam c V μ n p₀ e s := by
  subst hp
  obtain ⟨c', rfl⟩ := hν
  set c₀ : Fin p₀ → Fin m := fun i => c' (Fin.castAdd e i)
  set c₁ : Fin e → Fin m := fun i => c' (Fin.natAdd p₀ i)
  have happ : Fin.append c₀ c₁ = c' := Fin.append_castAdd_natAdd
  refine ⟨typ c₀, ⟨c₀, rfl⟩, fun x => ?_, ?_⟩
  · have h := typ_append' c₀ c₁ x
    rw [happ] at h
    have hp : (0 : ℝ) < p₀ := by exact_mod_cast hp₀
    have hP : (0 : ℝ) < ((p₀ + e : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p₀ + e)
    have hx : typ c' x - typ c₀ x = e * (typ c₁ x - typ c₀ x) / ((p₀ + e : ℕ) : ℝ) := by
      field_simp; push_cast at h ⊢; linarith
    rw [hx, abs_div, abs_of_pos hP, abs_mul, Nat.abs_cast]
    have h1 : |typ c₁ x - typ c₀ x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [typ_nonneg' c₁ x, typ_nonneg' c₀ x, typ_le_one' c₁ x, typ_le_one' c₀ x]
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    calc (e : ℝ) * |typ c₁ x - typ c₀ x| / ((p₀ + e : ℕ) : ℝ) ≤ e / ((p₀ + e : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) hP.le
      _ ≤ e / p₀ := div_le_div_of_nonneg_left he hp (by push_cast; linarith)
  · exact round_full hn hp₀ hV hc hlam hG0 hG c₀ c₁ (congrArg typ happ) hs

/-- Rounding the sizes down to multiples of `D` (and up to `D`). -/
lemma sizes_round {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {D : ℕ} (hD : 0 < D) :
    Sizes α n (fun j => max 1 (p j / D) * D) := by
  have hpR : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hev : ∀ᶠ j in atTop, max 1 (p j / D) * D = p j / D * D := by
    filter_upwards [hs.tend.eventually_ge_atTop D] with j hj
    rw [max_eq_right (Nat.one_le_div_iff hD |>.2 hj)]
  refine ⟨fun j => ⟨(hs.pos j).1, Nat.mul_pos (lt_max_of_lt_left one_pos) hD⟩, ?_, ?_⟩
  · refine Filter.tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hs.tend (b + D)
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN j hj
    have h2 : p j / D * D + p j % D = p j := Nat.div_add_mod' _ _
    have h3 : p j % D < D := Nat.mod_lt _ hD
    have h4 : p j / D * D ≤ max 1 (p j / D) * D := Nat.mul_le_mul_right _ (le_max_right _ _)
    omega
  · -- `p / P₀ → 1`
    have hq : Tendsto (fun j => (p j : ℝ) / (max 1 (p j / D) * D : ℕ)) atTop (𝓝 1) := by
      set P : ℕ → ℝ := fun j => ((max 1 (p j / D) * D : ℕ) : ℝ)
      have hPt : Tendsto P atTop atTop := by
        refine tendsto_atTop_mono (fun j => ?_) (tendsto_atTop_add_const_right _ (-(D : ℝ)) hpR)
        have h2 : p j / D * D + p j % D = p j := Nat.div_add_mod' _ _
        have h3 : p j % D < D := Nat.mod_lt _ hD
        have h4 : p j / D * D ≤ max 1 (p j / D) * D := Nat.mul_le_mul_right _ (le_max_right _ _)
        have : p j ≤ max 1 (p j / D) * D + D := by omega
        have : (p j : ℝ) ≤ P j + D := by simp only [P]; exact_mod_cast this
        linarith
      have hr : Tendsto (fun j => ((p j % D : ℕ) : ℝ) / P j) atTop (𝓝 0) :=
        squeeze_zero (fun j => by positivity) (fun j => div_le_div_of_nonneg_right
          (show ((p j % D : ℕ) : ℝ) ≤ D by exact_mod_cast (Nat.mod_lt _ hD).le) (Nat.cast_nonneg _))
          ((tendsto_const_nhds (x := (D : ℝ))).div_atTop hPt)
      have := hr.const_add 1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [hs.tend.eventually_ge_atTop D] with j hj
      have hmx : max 1 (p j / D) = p j / D := max_eq_right ((Nat.one_le_div_iff hD).2 hj)
      have hpos : 0 < p j / D * D := Nat.mul_pos ((Nat.one_le_div_iff hD).2 hj) hD
      have hPp : (0 : ℝ) < P j := by simp only [P, hmx]; exact_mod_cast hpos
      have h2 : ((p j / D * D : ℕ) : ℝ) + ((p j % D : ℕ) : ℝ) = p j := by exact_mod_cast Nat.div_add_mod' _ _
      simp only [P, hmx] at hPp ⊢
      rw [← h2]; field_simp
    have := hs.ratio.mul hq
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [Filter.Eventually.of_forall fun j => (hs.pos j).2] with j hj
    have : (0 : ℝ) < p j := by exact_mod_cast hj
    have : (0 : ℝ) < ((max 1 (p j / D) * D : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (lt_max_of_lt_left one_pos) hD
    field_simp

end At

end Round

end GaussianComparison.Cascade
