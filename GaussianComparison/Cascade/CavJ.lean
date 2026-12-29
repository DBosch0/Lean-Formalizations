/-
Paper V, `app:cavity`: the consistency equations and the increment of the free energy.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavI

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- The test functions: the coordinates, the indicators, and one. -/
abbrev Fam (k m : ℕ) := (Fin k × Fin k) ⊕ (Fin m ⊕ Unit)

/-- The first function. -/
def fm1 (B : CavB k m) : Fam k m → Fin m → ℝ
  | .inl i, x => B.V x i.1
  | .inr (.inl a), x => ind a x
  | .inr (.inr _), _ => 1

/-- The second function. -/
def fm2 (B : CavB k m) : Fam k m → Fin m → ℝ
  | .inl i, x => B.V x i.2
  | .inr _, _ => 1

lemma ind_abs (a x : Fin m) : |ind a x| ≤ 1 := by unfold ind; split_ifs <;> simp

lemma fm_abs (hB : B.OK) (i : Fam k m) (x : Fin m) : |fm1 B i x| ≤ 1 ∧ |fm2 B i x| ≤ 1 := by
  rcases i with i | a | u
  · exact ⟨V_abs hB _ _, V_abs hB _ _⟩
  · exact ⟨ind_abs _ _, by simp [fm2]⟩
  · simp [fm1, fm2]

/-- The conclusions of `transfer` for the test functions, with error `E`. -/
def TrOK (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (ℓ : ℕ → KM k) (Sb Hb' : KM k) (νb : Fin m → ℝ) (E : ℝ) : Prop :=
  ∀ (i : Fam k m) (A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ), (∀ l c c', |A l c c'| ≤ 1) →
      |∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m A (fm1 B i) (fm2 B i)) ∂PM k (p + 1) T (B.α * p).toNNReal -
        ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2 * FLc B r ℓ Sb Hb' νb (fm1 B i) (fm2 B i) (meet c.1 c'.1)) ∂PO B T p| ≤ E

section Main

variable [hB : Fact B.OK] {ℓ : ℕ → KM k} {Sb Hb' : KM k} {νb : Fin m → ℝ} {E : ℝ}

/-- The transfer with the constant test function. -/
lemma TrOK.one (h : TrOK B r T z s p ℓ Sb Hb' νb E) (hR : RowLim B r ℓ Sb Hb') (A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ) (hA : ∀ l c c', |A l c c'| ≤ 1) :
      |∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m A (fun _ => 1) (fun _ => 1)) ∂PM k (p + 1) T (B.α * p).toNNReal -
        ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2) ∂PO B T p| ≤ E := by
  have h1 := h (.inr (.inr ())) A hA
  have e : ∀ c c' : Cf r p m, FLc B r ℓ Sb Hb' νb (fm1 B (.inr (.inr ()))) (fm2 B (.inr (.inr ()))) (meet c.1 c'.1) = 1 := fun c c' => FLc_one hB.out hR νb (meet_le _ _)
  simp only [e, mul_one] at h1
  exact h1

/-- A sign. -/
def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
lemma sgn_abs (x : ℝ) : |sgn x| ≤ 1 := by unfold sgn; split_ifs <;> simp
lemma sgn_mul (x : ℝ) : sgn x * x = |x| := by
  unfold sgn; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.1 h)]

/-- The average of a function of the depth times the overlap. -/
lemma avg_rho (hr : 1 ≤ r) (hp : 0 < p) {ρ : ℕ → KM k} {Qd : KM k} (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {a : ℕ → ℝ} (ha : ∀ l, |a l| ≤ 1) (i j : Fin k) :
    |∫ ω, av2 (Gs B r T z s p ω) (fun c c' => a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) ∂PO B T p - dl r * ∑ l ∈ range (r + 1), a l * ρ l i j| ≤ epsO B r T z s p ρ Qd := by
  have b1 : ∀ c c' : Cf r p m, |a (meet c.1 c'.1) * Gam B c.2 c'.2 i j| ≤ 1 := fun c c' => by
    rw [abs_mul]; exact mul_le_one₀ (ha _) (abs_nonneg _) (Gam_abs hp _ _ _ _)
  have b2 : ∀ c c' : Cf r p m, |a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j| ≤ 1 := fun c c' => by
    rw [abs_mul]; exact mul_le_one₀ (ha _) (abs_nonneg _) (hL.b _ (meet_le _ _) _ _)
  have h1 := tree_avg (B := B) (T := T) (z := z) (s := s) (p := p) hr fun l => a l * ρ l i j
  have i1 : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) (fun c c' => a (meet c.1 c'.1) * Gam B c.2 c'.2 i j)) (PO B T p) := av2_int hr _ zero_le_one b1
  have i2 : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) (fun c c' => a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)) (PO B T p) := av2_int hr _ zero_le_one b2
  rw [← h1, ← integral_sub i1 i2]
  have i3 := epsI_int (B := B) (r := r) (T := T) (z := z) (s := s) hp hL.b hL.bd
  refine norm_integral_le_of_norm_le (G := ℝ) i3 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have b3 : ∀ c c' : Cf r p m, |n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))| ≤ k ^ 2 * 2 := fun c c' => by
    rw [abs_of_nonneg (n1_nonneg _)]
    refine n1_le fun a b => ?_
    rw [Matrix.sub_apply]; refine (abs_sub _ _).trans ?_
    have := Gam_abs (B := B) hp c.2 c'.2 a b; have := hL.b _ (meet_le c.1 c'.1) a b; linarith
  have h2 := av2_lin (G := Gs B r T z s p ω) zero_le_one zero_le_one b1 b2 1 (-1)
  have h3 : av2 (Gs B r T z s p ω) (fun c c' => a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) - av2 (Gs B r T z s p ω) (fun c c' => a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j) =
      av2 (Gs B r T z s p ω) (fun c c' => 1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)) := by rw [h2]; ring
  have h4 : ∀ c c' : Cf r p m, |1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)| ≤ n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1)) := fun c c' => by
    have e : 1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j) = a (meet c.1 c'.1) * (Gam B c.2 c'.2 - ρ (meet c.1 c'.1)) i j := by
      rw [Matrix.sub_apply]; ring
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)).trans ?_
    rw [one_mul]
    unfold n1
    exact (Finset.single_le_sum (f := fun b => |(Gam B c.2 c'.2 - ρ (meet c.1 c'.1)) i b|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |(Gam B c.2 c'.2 - ρ (meet c.1 c'.1)) a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  rw [h3]
  have k0 : (0 : ℝ) ≤ k ^ 2 * 2 := by positivity
  have h5 : av2 (Gs B r T z s p ω) (fun c c' => 1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)) ≤ av2 (Gs B r T z s p ω) (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) :=
    av2_le k0 (fun c c' => (h4 c c').trans ((le_abs_self _).trans (b3 c c'))) b3 fun c c' => (le_abs_self _).trans (h4 c c')
  have h6 : -av2 (Gs B r T z s p ω) (fun c c' => 1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)) ≤ av2 (Gs B r T z s p ω) (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) := by
    have e := av2_lin (G := Gs B r T z s p ω) k0 zero_le_one (F := fun c c' : Cf r p m => 1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)) (F' := fun _ _ => 0)
      (fun c c' => (h4 c c').trans ((le_abs_self _).trans (b3 c c'))) (fun _ _ => by simp) (-1) 0
    have e' : -av2 (Gs B r T z s p ω) (fun c c' => 1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)) =
        av2 (Gs B r T z s p ω) (fun c c' => -1 * (1 * (a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) + -1 * (a (meet c.1 c'.1) * ρ (meet c.1 c'.1) i j)) + 0 * 0) := by rw [e]; ring
    rw [e']
    refine av2_le k0 (fun c c' => ?_) b3 fun c c' => ?_
    · rw [mul_zero, add_zero, neg_one_mul, abs_neg]; exact (h4 c c').trans ((le_abs_self _).trans (b3 c c'))
    · rw [mul_zero, add_zero, neg_one_mul]; exact (neg_le_abs _).trans (h4 c c')
  have h7 : 0 ≤ ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω := integral_nonneg fun c => n1_nonneg _
  exact (abs_le'.2 ⟨h5, h6⟩).trans (le_add_of_nonneg_right h7)

/-- **Consistency of the overlaps.** -/
theorem cons_rho (h : TrOK B r T z s p ℓ Sb Hb' νb E) (hR : RowLim B r ℓ Sb Hb') (hr : 1 ≤ r) (hp : 0 < p) {ρ : ℕ → KM k} {Qd : KM k}
    (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ} (hO : epsO B r T z s p ρ Qd ≤ Dt) (i j : Fin k) :
    dl r * ∑ l ∈ range (r + 1), |ρ l i j - dpsiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) l i j| ≤ 2 * E + 2 / ((p : ℝ) + 1) + Dt := by
  set d : ℕ → ℝ := fun l => dpsiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) l i j
  set a : ℕ → ℝ := fun l => sgn (ρ l i j - d l)
  have ha : ∀ l, |a l| ≤ 1 := fun l => sgn_abs _
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  -- the new column
  have h1 := h (.inl (i, j)) (fun l _ _ => a l) fun l _ _ => ha l
  have e1 : ∀ l, FLc B r ℓ Sb Hb' νb (fm1 B (.inl (i, j))) (fm2 B (.inl (i, j))) l = d l := fun l => FL_new_dpsi hB.out hR νb i j l
  simp only [e1] at h1
  rw [tree_avg hr fun l => a l * d l] at h1
  -- exchangeability
  have h2 := exch_last (B := B) (T := T) (z := z) (s := s) (p := p) hr (B.α * p).toNNReal a ha (Ψ₁ := fun x => B.V x i) (Ψ₂ := fun x => B.V x j) (fun x => V_abs hB.out x i) (fun x => V_abs hB.out x j)
  have e2 : ∀ c c' : Cf r (p + 1) m, a (meet c.1 c'.1) * (((p : ℝ) + 1)⁻¹ * ∑ q, B.V (c.2 q) i * B.V (c'.2 q) j) = a (meet c.1 c'.1) * Gam B c.2 c'.2 i j := fun c c' => by
    simp only [Gam, Matrix.of_apply]; push_cast; rfl
  simp only [e2] at h2
  have e3 : ∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m (fun l _ _ => a l) (fm1 B (.inl (i, j))) (fm2 B (.inl (i, j)))) ∂PM k (p + 1) T (B.α * p).toNNReal =
      ∫ x, av2 (Gs B r T z s (p + 1) x) (fun c c' => a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) ∂PM k (p + 1) T (B.α * p).toNNReal := h2
  rw [e3] at h1
  -- the old columns
  have h3 := (avg_succ (F := fun c c' => a (meet c.1 c'.1) * Gam B c.2 c'.2 i j) (A := fun l c c' => a l * Gam B c c' i j) (e := 2 / ((p : ℝ) + 1)) hr hp (h.one hR)
    (fun l c c' => by rw [abs_mul]; exact mul_le_one₀ (ha _) (abs_nonneg _) (Gam_abs hp _ _ _ _))
    (fun c c' => by rw [abs_mul]; exact mul_le_one₀ (ha _) (abs_nonneg _) (Gam_abs (Nat.succ_pos p) _ _ _ _)) (by positivity) fun c c' => by
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (ha _) (Gam_init hp c.2 c'.2 i j) (abs_nonneg _) zero_le_one).trans (one_mul _).le).1
  have h4 := (avg_rho (B := B) (T := T) (z := z) (s := s) hr hp hL ha i j).trans hO
  have e5 : dl r * ∑ l ∈ range (r + 1), |ρ l i j - d l| = dl r * ∑ l ∈ range (r + 1), a l * ρ l i j - dl r * ∑ l ∈ range (r + 1), a l * d l := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [← mul_sub, sgn_mul]
  rw [e5]
  have := abs_le.1 h1; have := abs_le.1 h3; have := abs_le.1 h4
  linarith [this.1, this.2]

/-- **Consistency of the type.** -/
theorem cons_nu (h : TrOK B r T z s p ℓ Sb Hb' νb E) (hR : RowLim B r ℓ Sb Hb') (hr : 1 ≤ r) (hp : 0 < p) (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) {Dt : ℝ} (hO : ∫ ω, eTI B r T z s p νb ω ∂PO B T p ≤ Dt) (x₀ : Fin m) :
    |νb x₀ - nuR B.V B.μ r (qN B r ℓ) (fE B r Sb Hb' νb) (ind x₀)| ≤ 2 * E + 1 / ((p : ℝ) + 1) + Dt := by
  set d : ℝ := nuR B.V B.μ r (qN B r ℓ) (fE B r Sb Hb' νb) (ind x₀)
  have h1 := h (.inr (.inl x₀)) (fun _ _ _ => 1) fun _ _ _ => by simp
  have e1 : ∀ c c' : Cf r p m, FLc B r ℓ Sb Hb' νb (fm1 B (.inr (.inl x₀))) (fm2 B (.inr (.inl x₀))) (meet c.1 c'.1) = d := fun c c' => FL_new_nu hB.out hR νb x₀ (meet_le _ _)
  simp only [e1, one_mul] at h1
  have e0 : ∫ ω, av2 (Gs B r T z s p ω) (fun _ _ => d) ∂PO B T p = d := by
    have h9 : ∀ᵐ ω ∂PO B T p, av2 (Gs B r T z s p ω) (fun _ _ => d) = d := by
      filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
      exact av2_const d
    rw [integral_congr_ae h9, integral_const, probReal_univ, one_smul]
  rw [e0] at h1
  have h2 := exch_last (B := B) (T := T) (z := z) (s := s) (p := p) hr (B.α * p).toNNReal (fun _ => 1) (fun _ => by simp) (Ψ₁ := ind x₀) (Ψ₂ := fun _ => 1) (ind_abs x₀) (fun x => by simp)
  have e2 : ∀ c c' : Cf r (p + 1) m, 1 * (((p : ℝ) + 1)⁻¹ * ∑ q, ind x₀ (c.2 q) * 1) = typ c.2 x₀ := fun c c' => by
    unfold typ ind
    simp only [mul_one, one_mul, Finset.sum_boole]; push_cast
    rw [div_eq_inv_mul]
  have e3 : ∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m (fun _ _ _ => 1) (fm1 B (.inr (.inl x₀))) (fm2 B (.inr (.inl x₀)))) ∂PM k (p + 1) T (B.α * p).toNNReal =
      ∫ x, av2 (Gs B r T z s (p + 1) x) (fun c c' => typ c.2 x₀) ∂PM k (p + 1) T (B.α * p).toNNReal := by
    refine Eq.trans h2 ?_
    simp only [e2 _ (fun _ => 0, Classical.choice (nonempty_of_isProbabilityMeasure (muP (p + 1) B.μ)))]
  rw [e3] at h1
  have tA : ∀ {q : ℕ} (c : Fin q → Fin m), |typ c x₀| ≤ 1 := fun c => abs_le.2 ⟨by linarith [(typ_mem c x₀).1], (typ_mem c x₀).2⟩
  have h3 := (avg_succ (F := fun c c' => typ c.2 x₀) (A := fun l c c' => typ c x₀) (e := 1 / ((p : ℝ) + 1)) hr hp (h.one hR)
    (fun l c c' => tA c) (fun c c' => tA c.2) (by positivity) fun c c' => typ_init hp c.2 x₀).1
  have h4 : |∫ ω, av2 (Gs B r T z s p ω) (fun c c' => typ c.2 x₀) ∂PO B T p - νb x₀| ≤ Dt := by
    have i1 : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) (fun c c' => typ c.2 x₀)) (PO B T p) := av2_int hr _ zero_le_one fun c c' => tA c.2
    have e4 : ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => typ c.2 x₀) ∂PO B T p - νb x₀ = ∫ ω, (av2 (Gs B r T z s p ω) (fun c c' => typ c.2 x₀) - νb x₀) ∂PO B T p := by
      rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e4]
    refine (norm_integral_le_of_norm_le (G := ℝ) (eTI_int (B := B) (r := r) (T := T) (z := z) (s := s) hν) ?_).trans hO
    filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    rw [Real.norm_eq_abs]
    have j1 := av1_int (G := Gs B r T z s p ω) (A := 1) fun c : Cf r p m => tA c.2
    have j2 := av1_int (G := Gs B r T z s p ω) (A := m) fun c : Cf r p m => eTI_bd hν c.2
    have e5 : av2 (Gs B r T z s p ω) (fun c c' => typ c.2 x₀) - νb x₀ = ∫ c, (typ c.2 x₀ - νb x₀) ∂Gs B r T z s p ω := by
      unfold av2
      simp only [integral_const, probReal_univ, one_smul]
      rw [integral_sub j1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e5]
    refine norm_integral_le_of_norm_le (G := ℝ) j2 (Eventually.of_forall fun c => ?_)
    exact Finset.single_le_sum (f := fun x => |typ c.2 x - νb x|) (fun _ _ => abs_nonneg _) (mem_univ x₀)
  have a1 := abs_le.1 h1; have a2 := abs_le.1 h3; have a3 := abs_le.1 h4
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end Main

/-! ### The increment of the free energy -/

section Inc

variable [hB : Fact B.OK] {ℓ : ℕ → KM k} {Sb Hb' : KM k} {νb : Fin m → ℝ} {E : ℝ}

lemma n1_near {M M' : KM k} {e : ℝ} (h : ∀ a b, |M a b - M' a b| ≤ e) : |n1 M - n1 M'| ≤ k ^ 2 * e := by
  unfold n1
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, e := Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => (abs_abs_sub_abs_le_abs_sub _ _).trans (h a b))
    _ = _ := by simp; ring

/-- **The distance of the overlaps from the tree in the next system.** -/
lemma epsO_succ (h : TrOK B r T z s p ℓ Sb Hb' νb E) (hR : RowLim B r ℓ Sb Hb') (hr : 1 ≤ r) (hp : 0 < p) {ρ : ℕ → KM k} {Qd : KM k}
    (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) :
    epsO B r T z s (p + 1) ρ Qd ≤ epsO B r T z s p ρ Qd + 2 * (2 * k ^ 2 + 1) * (E + 2 / ((p : ℝ) + 1) + B.α * (1 / √(B.α * p))) := by
  set K : ℝ := 2 * k ^ 2 + 1
  have hK : 0 < K := by positivity
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  -- the two test functions
  set A1 : ∀ q : ℕ, ℕ → (Fin q → Fin m) → (Fin q → Fin m) → ℝ := fun q l c c' => if l ≤ r then n1 (Gam B c c' - ρ l) / K else 0
  set A2 : ∀ q : ℕ, ℕ → (Fin q → Fin m) → (Fin q → Fin m) → ℝ := fun q l c c' => n1 (Gam B c c - Qd) / K
  have bG : ∀ {q : ℕ} (hq : 0 < q) (c c' : Fin q → Fin m) {M : KM k} (hM : ∀ a b, |M a b| ≤ 1), |n1 (Gam B c c' - M) / K| ≤ 1 := fun {q} hq c c' {M} hM => by
    rw [abs_div, abs_of_pos hK, div_le_one hK, abs_of_nonneg (n1_nonneg _)]
    have : n1 (Gam B c c' - M) ≤ k ^ 2 * 2 := n1_le fun a b => by
      rw [Matrix.sub_apply]; refine (abs_sub _ _).trans ?_
      have := Gam_abs (B := B) hq c c' a b; have := hM a b; linarith
    simp only [K]; linarith
  have b1 : ∀ {q : ℕ} (hq : 0 < q) l (c c' : Fin q → Fin m), |A1 q l c c'| ≤ 1 := fun {q} hq l c c' => by
    simp only [A1]; split_ifs with hl
    · exact bG hq c c' (hL.b l hl)
    · simp
  have b2 : ∀ {q : ℕ} (hq : 0 < q) l (c c' : Fin q → Fin m), |A2 q l c c'| ≤ 1 := fun {q} hq l c c' => bG hq c c hL.bd
  have nr : ∀ (c c' : Fin (p + 1) → Fin m) (M : KM k), |n1 (Gam B c c' - M) / K - n1 (Gam B (Fin.init c : Fin p → Fin m) (Fin.init c' : Fin p → Fin m) - M) / K| ≤ 2 / ((p : ℝ) + 1) := fun c c' M => by
    rw [← sub_div, abs_div, abs_of_pos hK, div_le_iff₀ hK]
    have h0 : (0 : ℝ) ≤ 2 / ((p : ℝ) + 1) := by positivity
    have := n1_near (M := Gam B c c' - M) (M' := Gam B (Fin.init c : Fin p → Fin m) (Fin.init c' : Fin p → Fin m) - M) (e := 2 / ((p : ℝ) + 1)) fun a b => by
      rw [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_cancel_right]; exact Gam_init hp c c' a b
    refine this.trans ?_
    have hk : (0 : ℝ) ≤ k ^ 2 := by positivity
    simp only [K]; nlinarith
  -- `epsO` in terms of the test functions
  have eO : ∀ {q : ℕ} (hq : 0 < q), epsO B r T z s q ρ Qd = K * ∫ ω, av2 (Gs B r T z s q ω) (fun c c' => A1 q (meet c.1 c'.1) c.2 c'.2) ∂PO B T q +
      K * ∫ ω, av2 (Gs B r T z s q ω) (fun c c' => A2 q (meet c.1 c'.1) c.2 c'.2) ∂PO B T q := fun {q} hq => by
    have i1 : Integrable (fun ω : OX k q T => av2 (Gs B r T z s q ω) (fun c c' => A1 q (meet c.1 c'.1) c.2 c'.2)) (PO B T q) := av2_int hr _ zero_le_one fun c c' => b1 hq (meet c.1 c'.1) c.2 c'.2
    have i2 : Integrable (fun ω : OX k q T => av2 (Gs B r T z s q ω) (fun c c' => A2 q (meet c.1 c'.1) c.2 c'.2)) (PO B T q) := av2_int hr _ zero_le_one fun c c' => b2 hq (meet c.1 c'.1) c.2 c'.2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := q) hr] with ω hω
    congr 1
    · have e := av2_lin (G := Gs B r T z s q ω) zero_le_one zero_le_one (fun c c' => b1 hq (meet c.1 c'.1) c.2 c'.2) (fun c c' => b1 hq (meet c.1 c'.1) c.2 c'.2) K 0
      rw [zero_mul, add_zero] at e
      rw [← e]
      congr 1; funext c c'
      simp only [A1, if_pos (meet_le c.1 c'.1)]; field_simp; ring
    · unfold av2
      simp only [A2, integral_const, probReal_univ, one_smul]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun c => by dsimp only; field_simp)
  have h1 := (avg_succ (F := fun c c' => A1 (p + 1) (meet c.1 c'.1) c.2 c'.2) (A := A1 p) (e := 2 / ((p : ℝ) + 1)) hr hp (h.one hR) (b1 hp) (fun c c' => b1 (Nat.succ_pos p) (meet c.1 c'.1) c.2 c'.2) (by positivity) fun c c' => by
    simp only [A1, if_pos (meet_le c.1 c'.1)]; exact nr _ _ _).2
  have h2 := (avg_succ (F := fun c c' => A2 (p + 1) (meet c.1 c'.1) c.2 c'.2) (A := A2 p) (e := 2 / ((p : ℝ) + 1)) hr hp (h.one hR) (b2 hp) (fun c c' => b2 (Nat.succ_pos p) (meet c.1 c'.1) c.2 c'.2) (by positivity) fun c c' => nr _ _ _).2
  rw [eO (Nat.succ_pos p), eO hp]
  have h1' := mul_le_mul_of_nonneg_left (abs_le.1 h1).2 hK.le
  have h2' := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hK.le
  linarith

/-- The change of the mean number of rows in the free energy. -/
lemma Fe_shift (hr : 1 ≤ r) (hp : 0 < p) (hz : Z3 z) (hs : SOK s (p + 1)) (hi : Integrable (Fx B r T z s (p + 1)) (B.Q p))
    (d2 : Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => Fx B r T z s (p + 1) (x.1 + 1, x.2)) (B.Q (p + 1))) :
    |Fe B r T z s (p + 1) - ∫ x, Fx B r T z s (p + 1) x ∂B.Q p - B.α * ∫ x, (Fx B r T z s (p + 1) (x.1 + 1, x.2) - Fx B r T z s (p + 1) x) ∂B.Q (p + 1)| ≤
      (B.α * (B.α + 1) + B.α ^ 2) * (Crow B / √(B.α * p)) := by
  have hα := hB.out.hα
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e : (B.α * (p + 1 : ℕ)).toNNReal = (B.α * p).toNNReal + B.α.toNNReal := by
    rw [← Real.toNNReal_add (by positivity) hα.le]; congr 1; push_cast; ring
  have hN : 0 < (B.α * p).toNNReal := Real.toNNReal_pos.2 (by positivity)
  set f := Mn B r T z s (p + 1)
  have hf : ∀ n, |f (n + 1) - f n| ≤ Crow B := Mn_succ (T := T) (z := z) hr hs
  obtain ⟨Cd, -, hd⟩ := H_dev B hr T
  obtain ⟨d1, -, -⟩ := hd (Nat.succ_pos p) hs hz
  have j1 : Fe B r T z s (p + 1) = ∫ n, f n ∂poissonMeasure ((B.α * p).toNNReal + B.α.toNNReal) := by
    rw [← e]; exact integral_prod _ d1
  have j2 : ∫ x, Fx B r T z s (p + 1) x ∂B.Q p = ∫ n, f n ∂poissonMeasure (B.α * p).toNNReal := integral_prod _ hi
  have ig : ∀ n, Integrable (fun g => Fx B r T z s (p + 1) (n, g)) (gInf (ℕ × ℕ)) := Fx_int (T := T) (z := z) hr hs
  have hf' : Integrable (fun n => f (n + 1) - f n) (poissonMeasure ((B.α * p).toNNReal + B.α.toNNReal)) :=
    (integrable_const (Crow B)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hf)
  -- the row increment
  have mF := meas_Fx (B := B) (r := r) (T := T) (z := z) (s := s) (p := p + 1) hr
  have j3 : ∫ x, (Fx B r T z s (p + 1) (x.1 + 1, x.2) - Fx B r T z s (p + 1) x) ∂B.Q (p + 1) = ∫ n, (f (n + 1) - f n) ∂poissonMeasure ((B.α * p).toNNReal + B.α.toNNReal) := by
    rw [← e]
    refine (integral_prod _ (d2.sub d1)).trans (integral_congr_ae (Eventually.of_forall fun n => ?_))
    exact integral_sub (ig (n + 1)) (ig n)
  rw [j1, j2, j3]
  have k1 := pois_inc (a := B.α.toNNReal) hN hf
  have k2 := pois_tv (a := B.α.toNNReal) hN hf
  rw [Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ (by positivity)] at k1 k2
  set X := ∫ n, f n ∂poissonMeasure ((B.α * p).toNNReal + B.α.toNNReal)
  set Y := ∫ n, f n ∂poissonMeasure (B.α * p).toNNReal
  set R := ∫ n, (f (n + 1) - f n) ∂poissonMeasure (B.α * p).toNNReal
  set R' := ∫ n, (f (n + 1) - f n) ∂poissonMeasure ((B.α * p).toNNReal + B.α.toNNReal)
  have e9 : X - Y - B.α * R' = (X - Y - B.α * R) - B.α * (R' - R) := by ring
  rw [e9]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hα]
  have := mul_le_mul_of_nonneg_left k2 hα.le
  nlinarith

/-- The increment of the free energy in the limit. -/
def vInc (B : CavB k m) (r : ℕ) (ℓ : ℕ → KM k) (Sb Hb' : KM k) (νb : Fin m → ℝ) (ρ : ℕ → KM k) (Qd : KM k) : ℝ :=
  -psiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) - vOld B r ℓ Sb Hb' ρ Qd - B.α * (B.lam * TinStep B.lam B.u Qd r ρ)

lemma scP_facts (hp : 0 < p) : (scP (p + 1)) ^ 2 * ((p : ℝ) + 1) = 1 ∧ scP p ^ 2 * p = 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h : ∀ x : ℝ, 0 < x → (√x)⁻¹ ^ 2 * x = 1 := fun x hx => by rw [inv_pow, Real.sq_sqrt hx.le]; field_simp
  exact ⟨by have := h ((p : ℝ) + 1) (by positivity); unfold scP; push_cast; exact this, h p hp'⟩

/-- The error terms that vanish as `p → ∞`, for given fields. -/
lemma err_small (B : CavB k m) [hB : Fact B.OK] {t : ℕ} (T : Fin t → DIdx) (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ P₀ : ℕ, ∀ p ≥ P₀,
    |C| * ((1 + 4 * CTen k T) * √(τp p) + CTen k T * τp p + 1 / ((p : ℝ) + 1) + 1 / √(B.α * p)) ≤ η := by
  have hα := hB.out.hα
  have h0 : Tendsto (fun p : ℕ => τp p) atTop (𝓝 0) := by
    unfold τp
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact this
  have h1 : Tendsto (fun p : ℕ => √(τp p)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h0; rwa [Real.sqrt_zero] at this
  have h2 : Tendsto (fun p : ℕ => 1 / ((p : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 : Tendsto (fun p : ℕ => 1 / √(B.α * p)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα))
  have h4 := ((((h1.const_mul (1 + 4 * CTen k T)).add (h0.const_mul (CTen k T))).add h2).add h3).const_mul |C|
  simp only [mul_zero, add_zero] at h4
  exact eventually_atTop.1 ((h4.eventually_lt_const hη).mono fun p hp => hp.le)

lemma inc_tri {FP FQ F0 F1 L P vO aX aY e1 e2 e3 e4 e5 : ℝ} (h1 : |L - -P| ≤ e1) (h2 : |FQ - F0 - L| ≤ e2) (h3 : |F1 - F0 - vO| ≤ e3) (h4 : |aX - aY| ≤ e4)
    (h5 : |FP - FQ - aX| ≤ e5) : |FP - F1 - (-P - vO + aY)| ≤ e1 + e2 + e3 + e4 + e5 := by
  have y1 := abs_le.1 h1; have y2 := abs_le.1 h2; have y3 := abs_le.1 h3; have y4 := abs_le.1 h4; have y5 := abs_le.1 h5
  rw [abs_le]
  constructor
  · linarith [y1.1, y2.1, y3.2, y4.1, y5.1]
  · linarith [y1.2, y2.2, y3.1, y4.2, y5.2]

lemma inc_err {ε ε2 C1 K1 K2 K3 Dt a c w1 w2 w3 w4 CC E : ℝ} (hC1 : 0 ≤ C1) (hε : 0 < ε) (hE : ε2 = ε / (8 * (1 + C1))) (hEE : E = ε2 + K2 * Dt + w1) (hDt : 0 ≤ Dt)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (pw1 : 0 ≤ w1) (pw2 : 0 ≤ w2) (pw3 : 0 ≤ w3) (pw4 : 0 ≤ w4) (hCC : 8 * (1 + C1) + 4 + C1 * (2 + a) + c = CC) (hw : CC * (w1 + w2 + w3 + w4) ≤ ε / 8) (hK2 : 0 ≤ K2) :
    (ε2 + K2 * Dt) + 2 * w2 + (ε / 8 + K3 * (2 * Dt)) + (ε / 8 + a * K1 * Dt + C1 * (E + 2 * w3 + a * w4)) + c * w4 ≤ ε + (3 + 2 * K2 + (1 + C1) * K2 + 2 * K3 + a * K1) * Dt := by
  have g1 : C1 * ε2 + ε2 = ε / 8 := by
    have h1 : (1 + C1) ≠ 0 := by positivity
    rw [hE]; field_simp; ring
  have hCa : 0 ≤ C1 * a := by positivity
  have a1 : (1 + C1) * w1 ≤ CC * w1 := mul_le_mul_of_nonneg_right (by nlinarith) pw1
  have a2 : 2 * w2 ≤ CC * w2 := mul_le_mul_of_nonneg_right (by nlinarith) pw2
  have a3 : (C1 * 2) * w3 ≤ CC * w3 := mul_le_mul_of_nonneg_right (by nlinarith) pw3
  have a4 : (C1 * a + c) * w4 ≤ CC * w4 := mul_le_mul_of_nonneg_right (by nlinarith) pw4
  have a5 : 0 ≤ (3 + 2 * K2) * Dt := by positivity
  rw [hEE]
  linarith

/-- **The increment of the free energy and the consistency equations.** The constant `K₀` does not depend on the depth of the cascade or on the
perturbation. -/
theorem main_inc (B : CavB k m) [hB : Fact B.OK] {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx), ∃ P₀ : ℕ, ∀ (z : ZPar k m t) {p : ℕ}
    (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1)
    {ρ : ℕ → KM k} {Qd : KM k} (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ} (hDt : 0 ≤ Dt)
    (hD : ∫ ω, (eCI B r T z (scP (p + 1)) p ℓ Sb Hb' ω + eTI B r T z (scP (p + 1)) p νb ω) ∂PO B T p ≤ Dt) (hO : epsO B r T z (scP (p + 1)) p ρ Qd ≤ Dt),
    |Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p - vInc B r ℓ Sb Hb' νb ρ Qd| ≤ ε + K₀ * Dt ∧
    (∀ i j, dl r * ∑ l ∈ range (r + 1), |ρ l i j - dpsiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) l i j| ≤ ε + K₀ * Dt) ∧
    ∀ x₀, |νb x₀ - nuR B.V B.μ r (qN B r ℓ) (fE B r Sb Hb' νb) (ind x₀)| ≤ ε + K₀ * Dt := by
  have hα := hB.out.hα
  have hlam := hB.out.hlam
  -- the row step
  obtain ⟨K1, hK1, h1⟩ := row_step B (Ψ₁ := fun _ => 0) (Ψ₂ := fun _ => 0) continuous_const continuous_const (by simp) (by simp) (ε := ε / (8 * B.α)) (by positivity)
  set C1 : ℝ := B.α * K1 * (2 * (2 * k ^ 2 + 1))
  have hC1 : 0 ≤ C1 := by positivity
  -- the new column
  set ε2 : ℝ := ε / (8 * (1 + C1))
  have hε2 : 0 < ε2 := by positivity
  obtain ⟨K2, hK2, P2, h2⟩ := transfer B (fm1 B) (fm2 B) (fun i x => (fm_abs hB.out i x).1) (fun i x => (fm_abs hB.out i x).2) hε2
  -- the rescaling
  obtain ⟨K3, hK3, P3, h3⟩ := old_col B (ε := ε / 8) (by positivity)
  refine ⟨3 + 2 * K2 + (1 + C1) * K2 + 2 * K3 + B.α * K1, by positivity, fun {t r} hr T => ?_⟩
  set CC : ℝ := 8 * (1 + C1) + 4 + C1 * (2 + B.α) + (B.α * (B.α + 1) + B.α ^ 2) * Crow B
  obtain ⟨P4, h4⟩ := err_small B T CC (η := ε / 8) (by positivity)
  refine ⟨max P2 (max P3 P4), fun z {p} hz hp hP {ℓ Sb Hb'} hR {νb} hν {ρ Qd} hL {Dt} hDt hD hO => ?_⟩
  have pP2 : P2 ≤ p := (le_max_left _ _).trans hP
  have pP3 : P3 ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hP
  have pP4 : P4 ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hP
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨s1, s2⟩ := scP_facts hp
  set s := scP (p + 1)
  obtain ⟨hs2, hs0, hs1, hsi⟩ := scale_facts s1
  have hs3 : SOK s (p + 1) := by unfold SOK; push_cast; exact s1.le
  have hCr : 0 ≤ Crow B := by unfold Crow; positivity
  -- the integrals of the distances
  have iC := eCI_int (B := B) (T := T) (z := z) hR hs2 hs1
  have iT := eTI_int (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hν
  have iE := epsI_int (B := B) (r := r) (T := T) (z := z) (s := s) hp hL.b hL.bd
  have pC : 0 ≤ ∫ ω, eCI B r T z s p ℓ Sb Hb' ω ∂PO B T p := integral_nonneg fun ω => by
    obtain ⟨a, b, c⟩ := eI_nonneg (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) (ℓ := ℓ) (Sb := Sb) (Hb' := Hb') ω
    unfold eCI; simp only [Pi.zero_apply]; positivity
  have pT : 0 ≤ ∫ ω, eTI B r T z s p νb ω ∂PO B T p := integral_nonneg fun ω => integral_nonneg fun c => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD' := hD
  rw [integral_add iC iT] at hD'
  -- the errors
  set E : ℝ := ε2 + K2 * Dt + (1 + 4 * CTen k T) * √(τp p)
  set w1 := (1 + 4 * CTen k T) * √(τp p)
  set w2 := CTen k T * τp p
  set w3 := 1 / ((p : ℝ) + 1)
  set w4 := 1 / √(B.α * p)
  have pw1 : 0 ≤ w1 := mul_nonneg (by have := CTen_nonneg (k := k) (T := T); linarith) (Real.sqrt_nonneg _)
  have pw2 : 0 ≤ w2 := mul_nonneg CTen_nonneg (τp_pos p).le
  have pw3 : 0 ≤ w3 := by positivity
  have pw4 : 0 ≤ w4 := by positivity
  have hw : CC * (w1 + w2 + w3 + w4) ≤ ε / 8 := (mul_le_mul_of_nonneg_right (le_abs_self CC) (by positivity)).trans (h4 p pP4)
  have hCC1 : 8 * (1 + C1) + 4 + C1 * (2 + B.α) + (B.α * (B.α + 1) + B.α ^ 2) * Crow B = CC := rfl
  have q1 : 0 ≤ C1 * (2 + B.α) := by positivity
  have q2 : 0 ≤ (B.α * (B.α + 1) + B.α ^ 2) * Crow B := by positivity
  have hw' : ∀ c w : ℝ, 0 ≤ w → c ≤ CC → c * w ≤ CC * w := fun c w hw hc => mul_le_mul_of_nonneg_right hc hw
  obtain ⟨t1, t2⟩ := h2 hr T z hz hp pP2 s1 hR hν hDt hD
  have hTr : TrOK B r T z s p ℓ Sb Hb' νb E := t2
  have hε2' : ε2 ≤ ε / 8 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hKD : ∀ c : ℝ, c ≤ 3 + 2 * K2 + (1 + C1) * K2 + 2 * K3 + B.α * K1 → c * Dt ≤ (3 + 2 * K2 + (1 + C1) * K2 + 2 * K3 + B.α * K1) * Dt := fun c hc => mul_le_mul_of_nonneg_right hc hDt
  have p1 : 0 ≤ (1 + C1) * K2 := by positivity
  have p2 : 0 ≤ B.α * K1 := by positivity
  have small : 2 * w1 + 2 * w3 ≤ ε / 8 := by
    have a1 := hw' 2 w1 pw1 (by linarith); have a2 := hw' 0 w2 pw2 (by linarith); have a3 := hw' 2 w3 pw3 (by linarith); have a4 := hw' 0 w4 pw4 (by linarith)
    linarith
  refine ⟨?_, fun i j => ?_, fun x₀ => ?_⟩
  · -- the increment
    obtain ⟨n1, n2⟩ := t1 (.inr (.inr ()))
    obtain ⟨b1, b2⟩ := bridge_log (T := T) (z := z) (s := s) (B := B) hr hz hp hs2 n1
    -- the rescaling
    set η' : ℝ := s * (√(p : ℝ))⁻¹
    have hη : η' ^ 2 * p = s ^ 2 := by simp only [η']; rw [mul_pow, inv_pow, Real.sq_sqrt hp'.le]; field_simp
    have o1 := (h3 hr T z (s := s) (η := η') hz hp pP3 s1 hη hR hL (Dt := 2 * Dt) (by rw [integral_add iC iE]; unfold epsO at hO; unfold epsI at iE ⊢; linarith)).2
    have hsp : 0 < scP p := by unfold scP; positivity
    have o2 := old_law (B := B) (T := T) (s' := scP p) (a := s * √p) (b := s) (η := η') hr hz hp hs2 s2.le
      (by unfold scP; have : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
          field_simp) (by simp only [η', scP]; ring) (by rw [mul_pow, Real.sq_sqrt hp'.le]; linarith)
    have o3 : |Fe B r T z (scP p) p - Fe B r T z s p - vOld B r ℓ Sb Hb' ρ Qd| ≤ ε / 8 + K3 * (2 * Dt) := by rw [← o2]; exact o1
    -- the rows
    have e1 := epsO_succ hTr hR hr hp hL
    set D1 : ℝ := Dt + 2 * (2 * k ^ 2 + 1) * (E + 2 / ((p : ℝ) + 1) + B.α * (1 / √(B.α * p)))
    have r0 : epsO B r T z s (p + 1) ρ Qd + 2 * k ^ 2 * (1 - s ^ 2 * (p + 1 : ℕ)) ≤ D1 := by
      have : s ^ 2 * ((p + 1 : ℕ) : ℝ) = 1 := by push_cast; exact s1
      rw [this]; simp only [D1]; linarith
    obtain ⟨r1, r2, -⟩ := h1 hr T z hz (Nat.succ_pos p) hs3 hL r0
    have f1 := Fe_shift (T := T) (z := z) (s := s) (B := B) hr hp hz hs3 b1 r1
    -- putting everything together
    set X := ∫ x, (Fx B r T z s (p + 1) (x.1 + 1, x.2) - Fx B r T z s (p + 1) x) ∂B.Q (p + 1)
    have r3 : |B.α * X - B.α * (-B.lam * TinStep B.lam B.u Qd r ρ)| ≤ B.α * (ε / (8 * B.α) + K1 * D1) := by
      rw [← mul_sub, abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left r2 hα.le
    have r4 : B.α * (ε / (8 * B.α) + K1 * D1) = ε / 8 + B.α * K1 * Dt + C1 * (E + 2 * w3 + B.α * w4) := by
      have e0 : B.α * (ε / (8 * B.α)) = ε / 8 := by field_simp
      rw [mul_add, e0]; simp only [D1, C1, w3, w4]; ring
    have r5 : (B.α * (B.α + 1) + B.α ^ 2) * (Crow B / √(B.α * p)) = (B.α * (B.α + 1) + B.α ^ 2) * Crow B * w4 := by simp only [w4]; ring
    have n2' := n2
    rw [FV_new hB.out hR] at n2'
    have fin := inc_tri n2' b2 o3 (r3.trans r4.le) (f1.trans r5.le)
    have err := inc_err (K1 := K1) (K3 := K3) (E := E) hC1 hε rfl rfl hDt q2 hα.le pw1 pw2 pw3 pw4 hCC1 hw hK2
    have e9 : vInc B r ℓ Sb Hb' νb ρ Qd = -psiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) - vOld B r ℓ Sb Hb' ρ Qd + B.α * (-B.lam * TinStep B.lam B.u Qd r ρ) := by
      unfold vInc; ring
    rw [e9]
    exact fin.trans err
  · have h5 := cons_rho hTr hR hr hp hL hO i j
    have : 2 / ((p : ℝ) + 1) = 2 * w3 := by simp only [w3]; ring
    rw [this] at h5
    have kk := hKD (2 * K2 + 1) (by linarith)
    have eE : E = ε2 + K2 * Dt + w1 := rfl
    rw [eE] at h5
    linarith
  · have h5 := cons_nu hTr hR hr hp hν (Dt := Dt) (by linarith) x₀
    have kk := hKD (2 * K2 + 1) (by linarith)
    have eE : E = ε2 + K2 * Dt + w1 := rfl
    rw [eE] at h5
    linarith

end Inc

end GaussianComparison.Cascade.Cav
