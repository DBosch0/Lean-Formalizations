/-
Paper V, `app:cavity`: moment bounds over the number of rows, and the hypotheses of `inc_step` for the cavity system.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavCmb

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ} [hB : Fact B.OK]

/-- Functions of the number of rows. -/
lemma Q_fst {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (B.α * p).toNNReal)) : Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => f x.1) (B.Q p) ∧
    ∫ x : ℕ × (ℕ × ℕ → ℝ), f x.1 ∂B.Q p = ∫ n, f n ∂poissonMeasure (B.α * p).toNNReal := by
  have mp : MeasurePreserving (Prod.fst : ℕ × (ℕ × ℕ → ℝ) → ℕ) (B.Q p) (poissonMeasure (B.α * p).toNNReal) := measurePreserving_fst
  exact ⟨(mp.integrable_comp hf.aestronglyMeasurable).2 hf, mp_int mp hf.aestronglyMeasurable⟩

/-- **Exponential moments of `n/p`.** -/
lemma pois_lin (hs : SOK s p) (hs1 : s ^ 2 ≤ 1) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => exp (b + a * (s ^ 2 * x.1))) (B.Q p) ∧
      ∫ x : ℕ × (ℕ × ℕ → ℝ), exp (b + a * (s ^ 2 * x.1)) ∂B.Q p ≤ exp (b + B.α * a * exp a) := by
  have e : ∀ n : ℕ, exp (b + a * (s ^ 2 * n)) = exp b * exp (a * s ^ 2) ^ n := fun n => by
    rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  obtain ⟨i, v⟩ := pois_pow (N := (B.α * p).toNNReal) (exp_pos (a * s ^ 2)).le
  have i2 : Integrable (fun n : ℕ => exp (b + a * (s ^ 2 * n))) (poissonMeasure (B.α * p).toNNReal) := by simp only [e]; exact i.const_mul _
  obtain ⟨j, w⟩ := Q_fst (B := B) (p := p) i2
  refine ⟨j, ?_⟩
  rw [w]; simp only [e]
  rw [integral_const_mul, v, N_eq hB.out, ← exp_add]
  refine exp_le_exp.2 (add_le_add_right ?_ b)
  have h1 : exp (a * s ^ 2) - 1 ≤ a * s ^ 2 * exp a := by
    have h2 := Real.add_one_le_exp (-(a * s ^ 2))
    have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (a * s ^ 2)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h3
    have h4 : exp (a * s ^ 2) ≤ exp a := exp_le_exp.2 (by nlinarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ a * s ^ 2 by positivity)
    linarith
  have hα := hB.out.hα
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hs' : s ^ 2 * p ≤ 1 := hs
  calc B.α * p * (exp (a * s ^ 2) - 1) ≤ B.α * p * (a * s ^ 2 * exp a) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B.α * a * exp a * (s ^ 2 * p) := by ring
    _ ≤ B.α * a * exp a * 1 := mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := mul_one _

/-- The first two moments of `s²n`. -/
lemma pois_two (hs : SOK s p) (hs1 : s ^ 2 ≤ 1) : Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => (x.1 : ℝ)) (B.Q p) ∧ s ^ 2 * ∫ x : ℕ × (ℕ × ℕ → ℝ), (x.1 : ℝ) ∂B.Q p ≤ B.α ∧
    Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => (x.1 : ℝ) ^ 2) (B.Q p) ∧ s ^ 4 * ∫ x : ℕ × (ℕ × ℕ → ℝ), (x.1 : ℝ) ^ 2 ∂B.Q p ≤ B.α * (B.α + 1) := by
  obtain ⟨i1, m1, i2, m2⟩ := pois_mom (N := (B.α * p).toNNReal)
  obtain ⟨j1, w1⟩ := Q_fst (B := B) (p := p) i1
  obtain ⟨j2, w2⟩ := Q_fst (B := B) (p := p) i2
  have hα := hB.out.hα
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hs' : s ^ 2 * p ≤ 1 := hs
  have h0 : 0 ≤ s ^ 2 * p := by positivity
  refine ⟨j1, ?_, j2, ?_⟩
  · rw [w1, m1, N_eq hB.out]
    calc s ^ 2 * (B.α * p) = B.α * (s ^ 2 * p) := by ring
      _ ≤ B.α * 1 := mul_le_mul_of_nonneg_left hs' hα.le
      _ = _ := mul_one _
  · rw [w2, m2, N_eq hB.out]
    have a1 : (s ^ 2 * p) * (s ^ 2 * p) ≤ 1 := mul_le_one₀ hs' h0 hs'
    have a2 : (s ^ 2 * p) * s ^ 2 ≤ 1 := mul_le_one₀ hs' (sq_nonneg _) hs1
    have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ B.α ^ 2 by positivity)
    have b2 := mul_le_mul_of_nonneg_left a2 hα.le
    nlinarith

/-- The constant of `incOK_gen`. -/
def cI (B : CavB k m) (CX V₀ : ℝ) : ℝ := 4 * exp (8 * V₀) * exp (4 * CX + B.α * cR k (aR k B.L (4 * B.lam)) * exp (cR k (aR k B.L (4 * B.lam))))

/-- The constant of `incOK_gen`. -/
def cJ (B : CavB k m) : ℝ := B.lam ^ 2 * ((200 * k + 2 * k ^ 4) * B.L ^ 2 * B.α + (51 * k * B.L) ^ 2 * (B.α * (B.α + 1)))

lemma cJ_nonneg : 0 ≤ cJ B := by
  have := hB.out.hα; have := hB.out.hlam; have := hB.out.hu.L0
  unfold cJ; positivity

lemma cI_nonneg (CX V₀ : ℝ) : 0 ≤ cI B CX V₀ := by unfold cI; positivity

/-- **The hypotheses of the comparison**, for perturbations of size `s²`. -/
lemma incOK_gen {X J₁ J₂ : Type} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable J₁] [Countable J₂] (hs : SOK s p) (hs0 : s ≠ 0) (hs1 : s ^ 2 ≤ 1)
    {D : (Fin p → Fin m) × X → Fin k → J₁ →₀ ℝ} (hD : ∀ x a, lc (D x a) (D x a) ≤ s ^ 2) {X₀ : ℕ × (ℕ × ℕ → ℝ) → (Fin p → Fin m) × X → ℝ}
    (mX : ∀ x, Measurable fun ω => X₀ ω x) {CX : ℝ} (bX : ∀ ω x, |X₀ ω x| ≤ CX) {χ : (Leaf r × (Fin p → Fin m)) × X → J₂ →₀ ℝ} {V₀ : ℝ}
    (bχ : ∀ x, lc (χ x) (χ x) ≤ V₀) :
    IncOK B.lam (s ^ 2) B.u B.G B.Hs B.L (B.Q p) (fun ω => ω.1) (fun ω c i => B.y s ω.2 c i) D X₀ χ (fun _ => CX) V₀ (cI B CX V₀) (cJ B * s ^ 2) := by
  have hL := hB.out.hu.L0
  have hl := hB.out.hlam
  have hs2 : 0 < s ^ 2 := by positivity
  set a := cR k (aR k B.L (4 * B.lam))
  have ha : 0 ≤ a := cR_nonneg (by unfold aR; positivity)
  obtain ⟨i1, w1⟩ := pois_lin (B := B) hs hs1 ha (4 * CX)
  obtain ⟨j1, v1, j2, v2⟩ := pois_two (B := B) hs hs1
  have e1 : ∀ ω : ℕ × (ℕ × ℕ → ℝ), exp ((ω.1 : ℝ) * (a * s ^ 2) + 4 * CX) = exp (4 * CX + a * (s ^ 2 * ω.1)) := fun ω => by congr 1; ring
  refine ⟨hl, hs2, hs1, hB.out.hu, measurable_fst, fun c i => (measurable_y B s c i).comp measurable_snd, mX, measurable_const, hD, bX, bχ, ?_, ?_, ?_, ?_⟩
  · exact i1.congr (Eventually.of_forall fun ω => (e1 ω).symm)
  · rw [integral_congr_ae (Eventually.of_forall e1)]
    exact mul_le_mul_of_nonneg_left w1 (by positivity)
  · exact (j1.mul_const _).add ((j2.mul_const _).mul_const _)
  · rw [integral_add (j1.mul_const _) ((j2.mul_const _).mul_const _), integral_mul_const, integral_mul_const, integral_mul_const]
    set M1 := ∫ x : ℕ × (ℕ × ℕ → ℝ), (x.1 : ℝ) ∂B.Q p
    set M2 := ∫ x : ℕ × (ℕ × ℕ → ℝ), (x.1 : ℝ) ^ 2 ∂B.Q p
    have q1 := mul_le_mul_of_nonneg_left v1 (show 0 ≤ (200 * k + 2 * k ^ 4) * B.L ^ 2 * s ^ 2 by positivity)
    have q2 := mul_le_mul_of_nonneg_left v2 (show 0 ≤ (51 * k * B.L) ^ 2 * s ^ 2 by positivity)
    have q3 := mul_le_mul_of_nonneg_left (add_le_add q1 q2) (sq_nonneg B.lam)
    refine le_trans (le_of_eq ?_) (q3.trans (le_of_eq ?_))
    · ring
    · unfold cJ; ring

/-- The constant of `trueOK_gen`. -/
def cT (B : CavB k m) (K : ℕ) (cL V0 a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  exp (4 * (a₀ + V0) + B.α * (4 * a₁) * exp (4 * a₁)) +
    2 * K * exp (4 * (a₀ + V0) + (4 * cL) ^ 2 * b₀ / 2 + B.α * (4 * a₁ + (4 * cL) ^ 2 * b₁ / 2) * exp (4 * a₁ + (4 * cL) ^ 2 * b₁ / 2))

/-- Integrability of the bounds of the limit step. -/
lemma cE_gen (hs : SOK s p) (hs1 : s ^ 2 ≤ 1) {I : Type} [Fintype I] {K : ℕ} (cL V0 : ℝ) {a₀ a₁ b₀ b₁ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) :
    Integrable (fun ω : (ℕ × (ℕ × ℕ → ℝ)) × TX I => cE K cL V0 (a₀ + a₁ * (s ^ 2 * ω.1.1)) (b₀ + b₁ * (s ^ 2 * ω.1.1))) ((B.Q p).prod (treeLaw (Pg I))) ∧
    ∫ ω : (ℕ × (ℕ × ℕ → ℝ)) × TX I, cE K cL V0 (a₀ + a₁ * (s ^ 2 * ω.1.1)) (b₀ + b₁ * (s ^ 2 * ω.1.1)) ∂(B.Q p).prod (treeLaw (Pg I)) ≤ cT B K cL V0 a₀ a₁ b₀ b₁ ∧
    Integrable (fun ω : (ℕ × (ℕ × ℕ → ℝ)) × TX I => a₀ + a₁ * (s ^ 2 * ω.1.1)) ((B.Q p).prod (treeLaw (Pg I))) ∧
    Integrable (fun ω : (ℕ × (ℕ × ℕ → ℝ)) × TX I => b₀ + b₁ * (s ^ 2 * ω.1.1)) ((B.Q p).prod (treeLaw (Pg I))) := by
  obtain ⟨i1, w1⟩ := pois_lin (B := B) hs hs1 (show 0 ≤ 4 * a₁ by positivity) (4 * (a₀ + V0))
  obtain ⟨i2, w2⟩ := pois_lin (B := B) hs hs1 (show 0 ≤ 4 * a₁ + (4 * cL) ^ 2 * b₁ / 2 by positivity) (4 * (a₀ + V0) + (4 * cL) ^ 2 * b₀ / 2)
  obtain ⟨j1, -, -, -⟩ := pois_two (B := B) hs hs1
  have e : ∀ x : ℕ × (ℕ × ℕ → ℝ), cE K cL V0 (a₀ + a₁ * (s ^ 2 * x.1)) (b₀ + b₁ * (s ^ 2 * x.1)) = exp (4 * (a₀ + V0) + 4 * a₁ * (s ^ 2 * x.1)) +
      2 * K * exp (4 * (a₀ + V0) + (4 * cL) ^ 2 * b₀ / 2 + (4 * a₁ + (4 * cL) ^ 2 * b₁ / 2) * (s ^ 2 * x.1)) := fun x => by
    unfold cE
    rw [mul_add, mul_one, show exp (4 * (a₀ + a₁ * (s ^ 2 * ↑x.1) + V0)) * (↑K * (2 * exp ((4 * cL) ^ 2 * (b₀ + b₁ * (s ^ 2 * ↑x.1)) / 2))) =
      2 * ↑K * (exp (4 * (a₀ + a₁ * (s ^ 2 * ↑x.1) + V0)) * exp ((4 * cL) ^ 2 * (b₀ + b₁ * (s ^ 2 * ↑x.1)) / 2)) by ring, ← exp_add]
    congr 2
    · ring
    · congr 1; ring
  have mp : MeasurePreserving (Prod.fst : (ℕ × (ℕ × ℕ → ℝ)) × TX I → ℕ × (ℕ × ℕ → ℝ)) ((B.Q p).prod (treeLaw (Pg I))) (B.Q p) := measurePreserving_fst
  have i3 : Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => cE K cL V0 (a₀ + a₁ * (s ^ 2 * x.1)) (b₀ + b₁ * (s ^ 2 * x.1))) (B.Q p) := by
    simp only [e]; exact i1.add (i2.const_mul _)
  have l1 : ∀ a b : ℝ, Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => a + b * (s ^ 2 * x.1)) (B.Q p) := fun a b => (integrable_const _).add ((j1.const_mul _).const_mul _)
  refine ⟨(mp.integrable_comp i3.aestronglyMeasurable).2 i3, ?_, (mp.integrable_comp (l1 _ _).aestronglyMeasurable).2 (l1 a₀ a₁),
    (mp.integrable_comp (l1 _ _).aestronglyMeasurable).2 (l1 b₀ b₁)⟩
  refine (mp_int mp i3.aestronglyMeasurable).le.trans ?_
  simp only [e]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul]
  exact add_le_add w1 (mul_le_mul_of_nonneg_left w2 (by positivity))

end GaussianComparison.Cascade.Cav
