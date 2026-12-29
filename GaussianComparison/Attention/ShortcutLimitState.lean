import GaussianComparison.Attention.ShortcutScoreBasis

/-! Theorem 6.2. Population state of the proportional fixed-step recursion.
Columns are stored newest first, before sampling the newest independent pair. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory
noncomputable section

structure LimitState {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (μ : Measure Ω) (t : ℕ) where
  p : Fin (t+3) → ℝ
  pos : Fin (t+3)
  sem : Fin (t+3)
  teacher : Ω → FieldPair
  offset : Ω → FieldPair
  past : Fin (t+2) → Ω → FieldPair
  Q : Fin t → Ω → FieldPair
  fresh : p 0 ≠ 0
  teacherCont : Continuous teacher
  offsetMom : PairMom μ offset
  pastMom : ∀ i, PairMom μ (past i)
  scoreMom : ∀ i, PairMom μ (Q i)
  orth : ScoreBasis μ Q

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω}
  {t : ℕ} (S : LimitState μ t)

def LimitState.base (g : ℝ) : Ω → FieldPair :=
  S.p 0 • S.offset + (∑ i : Fin (t+2), S.p i.succ • S.past i) +
    (fun _ => (g*S.p S.pos,-(g*S.p S.pos)))

def LimitState.columns : Fin (t+3) → Ω × FieldPair → FieldPair :=
  Fin.cons (fun z => S.offset z.1 + z.2) (liftScores S.past)

def LimitState.query (r g : ℝ) := newScore r (S.p 0) S.teacher (S.base g)

def LimitState.resid (r g : ℝ) :=
  scoreResidual (μ.prod (pairLaw (1/4))) (liftScores S.Q) (S.query r g)

def LimitState.coeff (r g ρ : ℝ) (i : Fin (t+3)) :=
  ρ * S.p i - starDot (μ.prod (pairLaw (1/4))) (S.columns i) (S.query r g)
  - if i = S.pos then g * starDot (μ.prod (pairLaw (1/4))) (fun _ => (1,-1)) (S.query r g) else 0

theorem LimitState.field (g : ℝ) (z : Ω × FieldPair) :
    S.base g z.1 + S.p 0 • z.2 =
      (∑ i, S.p i • S.columns i z) + (g*S.p S.pos,-(g*S.p S.pos)) := by
  rw [Fin.sum_univ_succ]
  simp [LimitState.base,LimitState.columns,Finset.sum_apply,liftScores,smul_add]
  abel

variable [IsProbabilityMeasure μ]

theorem LimitState.base_mom (g : ℝ) : PairMom μ (S.base g) :=
  ((S.offsetMom.scale _).plus (pairMom_sum _ S.pastMom _)).plus
    ⟨constantMom _ _,constantMom _ _⟩

theorem LimitState.column_mom (i : Fin (t+3)) :
    PairMom (μ.prod (pairLaw (1/4))) (S.columns i) := by
  cases i using Fin.cases with
  | zero =>
    rw [LimitState.columns,Fin.cons_zero]
    exact S.offsetMom.lift.plus (fresh_mom μ)
  | succ k =>
    rw [LimitState.columns,Fin.cons_succ]
    exact (S.pastMom k).lift

variable [OpensMeasurableSpace Ω]

theorem LimitState.query_mom (r g : ℝ) :
    PairMom (μ.prod (pairLaw (1/4))) (S.query r g) :=
  newScore_mom _ _ S.teacherCont (S.base_mom g)

theorem LimitState.positive (r g : ℝ) :
    0 < starLength (μ.prod (pairLaw (1/4))) (S.resid r g) :=
  scoreResidual_positive r S.fresh S.teacherCont (S.base_mom g) S.scoreMom


def LimitState.advance (r g ρ a : ℝ) (ha : 0 < a) :
    LimitState (μ.prod (pairLaw (1/4))) (t+1) where
  p := Fin.cons (-a * starLength (μ.prod (pairLaw (1/4))) (S.resid r g)) (S.coeff r g ρ)
  pos := S.pos.succ
  sem := S.sem.succ
  teacher := S.teacher ∘ Prod.fst
  offset := a • unitScore (μ.prod (pairLaw (1/4))) (S.resid r g)
  past := S.columns
  Q := extendScores (μ.prod (pairLaw (1/4))) (liftScores S.Q) (S.query r g)
  fresh := by
    rw [Fin.cons_zero]
    exact mul_ne_zero (neg_ne_zero.mpr ha.ne') (S.positive r g).ne'
  teacherCont := S.teacherCont.comp continuous_fst
  offsetMom := by
    have h : PairMom (μ.prod (pairLaw (1/4))) (S.resid r g) :=
      scoreResidual_mom (Q := liftScores S.Q) (fun i => (S.scoreMom i).lift) (S.query_mom r g)
    exact (h.scale _).scale a
  pastMom := S.column_mom
  scoreMom := extendScores_mom (Q := liftScores S.Q) (fun i => (S.scoreMom i).lift) (S.query_mom r g)
  orth := S.orth.lift.extend (fun i => (S.scoreMom i).lift) (S.query_mom r g) (S.positive r g)

def startLimit (m c l : ℝ) (hm : m ≠ 0) : LimitState fourLaw 0 where
  p := ![m,c,l]
  pos := 0
  sem := 1
  teacher := Prod.fst
  offset := fun _ => 0
  past := ![Prod.fst,Prod.snd]
  Q := Fin.elim0
  fresh := hm
  teacherCont := continuous_fst
  offsetMom := ⟨constantMom _ 0,constantMom _ 0⟩
  pastMom := by
    obtain ⟨x,y,z,w⟩ := coord_regular
    intro i
    fin_cases i
    · exact ⟨x,y⟩
    · exact ⟨z,w⟩
  scoreMom := fun i => Fin.elim0 i
  orth := fun i => Fin.elim0 i

structure LimitRun (n : ℕ) where
  space : Type
  measurable : MeasurableSpace space
  topology : TopologicalSpace space
  opens : @OpensMeasurableSpace space topology measurable
  second : @SecondCountableTopology space topology
  law : @Measure space measurable
  prob : @IsProbabilityMeasure space measurable law
  state : @LimitState space measurable topology law n

def LimitRun.next (R : LimitRun t) (r g ρ a : ℝ) (ha : 0 < a) : LimitRun (t+1) :=
  letI := R.measurable
  letI := R.topology
  letI := R.opens
  letI := R.second
  letI := R.prob
  ⟨R.space × FieldPair,inferInstance,inferInstance,inferInstance,inferInstance,
    R.law.prod (pairLaw (1/4)),inferInstance,R.state.advance r g ρ a ha⟩

def limitRun (m c l r ρ α : ℝ) (hm : m ≠ 0) (hα : 0 < α) (g : ℕ → ℝ) :
    (n : ℕ) → LimitRun n
  | 0 => ⟨Quad,inferInstance,inferInstance,inferInstance,inferInstance,fourLaw,inferInstance,
      startLimit m c l hm⟩
  | n+1 => (limitRun m c l r ρ α hm hα g n).next r (g n) ρ (1/2/√α) (by positivity)


def LimitState.overlaps : ℝ × ℝ × ℝ :=
  (S.p S.pos,S.p S.sem,√(∑ i, S.p i ^ 2))

def LimitRun.values (R : LimitRun t) : ℝ × ℝ × ℝ :=
  letI := R.measurable
  letI := R.topology
  R.state.overlaps

theorem limit_initial (m c l r ρ α : ℝ) (hm : m ≠ 0) (hα : 0 < α) (g : ℕ → ℝ) :
    (limitRun m c l r ρ α hm hα g 0).values = (m,c,√(m^2+c^2+l^2)) := by
  simp [LimitRun.values,LimitState.overlaps,limitRun,startLimit,Fin.sum_univ_succ,add_assoc]

theorem limit_nondegenerate (m c l r ρ α : ℝ) (hm : m ≠ 0) (hα : 0 < α) (g : ℕ → ℝ)
    (n : ℕ) :
    let R := limitRun m c l r ρ α hm hα g n
    letI := R.measurable
    letI := R.topology
    ScoreBasis R.law R.state.Q ∧ R.state.p 0 ≠ 0 ∧
      0 < starLength (R.law.prod (pairLaw (1/4))) (R.state.resid r (g n)) := by
  let R := limitRun m c l r ρ α hm hα g n
  let := R.measurable
  let := R.topology
  let := R.opens
  let := R.prob
  exact ⟨R.state.orth,R.state.fresh,R.state.positive _ _⟩

omit [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem LimitState.zero_query (g : ℝ) (z : Ω × FieldPair) :
    S.query 0 g z = -blockMul (S.teacher z.1)
      ((∑ i, S.p i • S.columns i z) + (g*S.p S.pos,-(g*S.p S.pos))) := by
  rw [LimitState.query,newScore,normalizedScore_zero,S.field]

end
end GaussianComparison.Attention.Shortcut
