import GaussianComparison.Attention.ShortcutInnovation

/-! Paper VII, Theorem 6.2. Gram-Schmidt for random scores and independent extension. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {x y z : Ω → FieldPair} {j : ℕ}

def ScoreBasis (μ : Measure Ω) (Q : Fin j → Ω → FieldPair) :=
  ∀ i k, starDot μ (Q i) (Q k) = if i = k then 1 else 0

def scoreResidual (μ : Measure Ω) (Q : Fin j → Ω → FieldPair) (b : Ω → FieldPair) :=
  b - ∑ i, starDot μ b (Q i) • Q i

def unitScore (μ : Measure Ω) (b : Ω → FieldPair) := (starLength μ b)⁻¹ • b

theorem starDot_comm (μ : Measure Ω) (x y : Ω → FieldPair) :
    starDot μ x y = starDot μ y x := by
  unfold starDot
  congr 1
  funext w
  unfold pairDot
  ring

theorem starDot_scale (μ : Measure Ω) (x y : Ω → FieldPair) (c : ℝ) :
    starDot μ (c • x) y = c * starDot μ x y := by
  unfold starDot
  rw [← integral_const_mul]
  congr 1
  funext w
  simp [pairDot]
  ring

theorem unitScore_self (hp : 0 < starLength μ x) :
    starDot μ (unitScore μ x) (unitScore μ x) = 1 := by
  unfold unitScore
  rw [starDot_scale,starDot_comm,starDot_scale]
  have he : starLength μ x ^ 2 = starDot μ x x :=
    sq_sqrt (integral_nonneg fun _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  rw [← he]
  field_simp

theorem starDot_lift [IsProbabilityMeasure μ] (x y : Ω → FieldPair) :
    starDot (μ.prod (pairLaw (1/4))) (fun w => x w.1) (fun w => y w.1) = starDot μ x y := by
  unfold starDot
  rw [integral_fun_fst (fun w => pairDot (x w) (y w)),probReal_univ,one_smul]

variable [TopologicalSpace Ω] [IsProbabilityMeasure μ]
  {Q : Fin j → Ω → FieldPair}

theorem starDot_sum (hQ : ∀ i, PairMom μ (Q i)) (hy : PairMom μ y) (a : Fin j → ℝ) :
    starDot μ (∑ i, a i • Q i) y = ∑ i, a i * starDot μ (Q i) y := by
  simp_rw [← starDot_scale]
  unfold starDot
  rw [← integral_finsetSum _ (fun i _ => ((hQ i).scale (a i)).dot hy)]
  congr 1
  funext w
  simp [pairDot,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,Finset.sum_add_distrib]

theorem scoreResidual_mom (hQ : ∀ i, PairMom μ (Q i)) (hx : PairMom μ x) :
    PairMom μ (scoreResidual μ Q x) := hx.minus (pairMom_sum _ hQ _)

theorem ScoreBasis.perp (ho : ScoreBasis μ Q) (hQ : ∀ i, PairMom μ (Q i))
    (hx : PairMom μ x) (k : Fin j) : starDot μ (scoreResidual μ Q x) (Q k) = 0 := by
  let a := fun i => starDot μ x (Q i)
  let s := ∑ i, a i • Q i
  have he : starDot μ (x-s) (Q k) = starDot μ x (Q k) - starDot μ s (Q k) := by
    unfold starDot
    rw [← integral_sub (hx.dot (hQ k)) ((pairMom_sum _ hQ a).dot (hQ k))]
    congr 1
    funext w
    simp [pairDot,s]
    ring
  change starDot μ (x-s) (Q k) = 0
  rw [he,show starDot μ s (Q k) = _ from starDot_sum hQ (hQ k) a]
  simp [ho _,a]


def extendScores (μ : Measure Ω) (Q : Fin j → Ω → FieldPair) (b : Ω → FieldPair) :
    Fin (j+1) → Ω → FieldPair :=
  Fin.cons (unitScore μ (scoreResidual μ Q b)) Q

theorem ScoreBasis.extend (ho : ScoreBasis μ Q) (hQ : ∀ i, PairMom μ (Q i))
    (hx : PairMom μ x) (hp : 0 < starLength μ (scoreResidual μ Q x)) :
    ScoreBasis μ (extendScores μ Q x) := by
  have he (k : Fin j) : starDot μ (unitScore μ (scoreResidual μ Q x)) (Q k) = 0 := by
    rw [unitScore,starDot_scale,ho.perp hQ hx,mul_zero]
  intro i k
  cases i using Fin.cases <;> cases k using Fin.cases
  · simp [extendScores,unitScore_self hp]
  · simp [extendScores,he,Ne.symm (Fin.succ_ne_zero _)]
  · rw [starDot_comm]
    simp [extendScores,he]
  · simp [extendScores,ho _]

theorem extendScores_mom (hQ : ∀ i, PairMom μ (Q i)) (hx : PairMom μ x)
    (i : Fin (j+1)) : PairMom μ (extendScores μ Q x i) := by
  cases i using Fin.cases with
  | zero =>
    rw [extendScores,Fin.cons_zero]
    exact (scoreResidual_mom hQ hx).scale _
  | succ k => simpa [extendScores] using hQ k

def liftScores (Q : Fin j → Ω → FieldPair) (i : Fin j) (z : Ω × FieldPair) := Q i z.1

omit [TopologicalSpace Ω] in
theorem ScoreBasis.lift (ho : ScoreBasis μ Q) :
    ScoreBasis (μ.prod (pairLaw (1/4))) (liftScores Q) :=
  fun i k => (starDot_lift (Q i) (Q k)).trans (ho i k)

theorem scoreResidual_positive [OpensMeasurableSpace Ω] (r : ℝ) {c : ℝ} (hc : c ≠ 0)
    {q base : Ω → FieldPair} (hq : Continuous q) (hb : PairMom μ base)
    (hQ : ∀ i, PairMom μ (Q i)) :
    0 < starLength (μ.prod (pairLaw (1/4))) (scoreResidual (μ.prod (pairLaw (1/4)))
      (liftScores Q) (newScore r c q base)) := by
  let a := fun i => starDot (μ.prod (pairLaw (1/4))) (newScore r c q base) (liftScores Q i)
  have he : (fun z : Ω × FieldPair => (∑ i, a i • Q i) z.1) = ∑ i, a i • liftScores Q i := by
    funext z
    simp [Finset.sum_apply,liftScores]
  have h := innovation_positive r hc hq hb Q hQ a
  rw [he] at h
  exact h

end
end GaussianComparison.Attention.Shortcut
