import GaussianComparison.Attention.ShortcutResponseStep

/-! Paper VII, Theorem 6.3. Cancellation of the projection on the first score. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  {t : ℕ} (S : LimitState μ t)

def LimitState.noiseMoment (k : ℕ) :=
  blockMoment (addPair μ) (oldPair S.teacher) Prod.snd Prod.snd k

variable [IsProbabilityMeasure μ] [OpensMeasurableSpace Ω]

theorem LimitState.fresh_test (h : ℝ) (k : ℕ) :
    S.test Prod.snd h k = S.p 0 * S.noiseMoment k := by
  have he : S.input h = oldPair (S.base h) + S.p 0 • (Prod.snd : Ω × FieldPair → FieldPair) :=
    funext (S.input_eq h)
  have hm : PairMom (addPair μ) (oldPair (S.base h)) := (S.base_mom h).lift
  rw [LimitState.test,he,moment_add S.teacher_old (fresh_mom μ) hm ((fresh_mom μ).scale _),
    blockMoment_swap _ _ Prod.snd (oldPair _),fresh_probe (S.base_mom h) S.teacherCont,
    moment_scale,zero_add]
  rfl

omit [IsProbabilityMeasure μ] [OpensMeasurableSpace Ω] in
theorem LimitState.score_test {x : Ω × FieldPair → FieldPair} (h : ℝ) (k : ℕ) :
    blockMoment (addPair μ) (oldPair S.teacher) x (S.query 0 h) k = -S.test x h (k+1) := by
  rw [S.linear_query,← neg_one_smul ℝ,moment_scale,moment_step,neg_one_mul]
  rfl

variable (T : LimitState μ 1) {a : ℝ}

def projectionOnFirst (h : ℝ) :=
  starDot (addPair μ) (T.query 0 h) (oldPair (T.Q 0))

theorem coeff_first (hp : (0 : Fin (1+3)) ≠ T.pos) (ho : T.offset = a • T.Q 0) (h ρ : ℝ) :
    T.coeff 0 h ρ 0 = (ρ+T.noiseMoment 1)*T.p 0 - a*projectionOnFirst T h := by
  have he : T.columns 0 = a • oldPair (T.Q 0) + Prod.snd := by
    rw [LimitState.columns,Fin.cons_zero,ho]
    rfl
  have hq : PairMom (addPair μ) (oldPair (T.Q 0)) := (T.scoreMom 0).lift
  have hf : starDot (addPair μ) (T.query 0 h) Prod.snd = -(T.p 0 * T.noiseMoment 1) := by
    rw [starDot_comm,← T.fresh_test h]
    exact T.score_test h 0
  rw [LimitState.coeff,he,ite_eq_right hp,sub_zero,starDot_comm,
    starDot_add (T.query_mom _ _) (hq.scale _) (fresh_mom μ),starDot_right]
  unfold addPair at hf
  rw [hf]
  unfold projectionOnFirst addPair
  ring

theorem residual_first {x : Ω × FieldPair → FieldPair} (hx : PairMom (addPair μ) x)
    (h : ℝ) (k : ℕ) :
    blockMoment (addPair μ) (oldPair T.teacher) x (T.resid 0 h) k =
      -T.test x h (k+1) - projectionOnFirst T h *
        blockMoment (addPair μ) (oldPair T.teacher) x (oldPair (T.Q 0)) k := by
  have he : T.resid 0 h = T.query 0 h - projectionOnFirst T h • oldPair (T.Q 0) := by
    simp only [LimitState.resid,scoreResidual,Fin.sum_univ_one]
    rfl
  have hq : PairMom (addPair μ) (oldPair (T.Q 0)) := (T.scoreMom 0).lift
  rw [he,moment_sub T.teacher_old hx (T.query_mom 0 h) (hq.scale _),T.score_test,
    moment_scale]


theorem first_column_moment [SecondCountableTopology Ω] (hp : (0 : Fin (1+3)) ≠ T.pos) (ho : T.offset = a • T.Q 0)
    {x : Ω → FieldPair} (hx : PairMom μ x) (g : ℝ) (k : ℕ) :
    blockMoment (addPair μ) (oldPair T.teacher) (oldPair x) (T.axis g 0) k =
      a * blockMoment μ T.teacher x (T.Q 0) k := by
  have he : T.axis g 0 = oldPair (a • T.Q 0) + (1:ℝ) • Prod.snd := by
    rw [LimitState.axis,ite_eq_right hp,zero_smul,add_zero,LimitState.columns,Fin.cons_zero,
      ho,one_smul]
    rfl
  rw [he,moment_fresh T.teacherCont hx ((T.scoreMom 0).scale _),moment_scale]

variable [SecondCountableTopology Ω]

theorem cancellation (hp : (0 : Fin (1+3)) ≠ T.pos) (ho : T.offset = a • T.Q 0)
    {x : Ω → FieldPair} (hx : PairMom μ x) (h ρ g : ℝ) (k : ℕ) :
    T.coeff 0 h ρ 0 *
      blockMoment (addPair μ) (oldPair T.teacher) (oldPair x) (T.axis g 0) k
      - a^2 * blockMoment (addPair μ) (oldPair T.teacher) (oldPair x) (T.resid 0 h) k =
    (ρ+T.noiseMoment 1) * (T.p 0 * blockMoment μ T.teacher x T.offset k) +
      a^2 * T.test (oldPair x) h (k+1) := by
  rw [coeff_first T hp ho,first_column_moment T hp ho hx,
    residual_first T (x := oldPair x) hx.lift,moment_old,ho,moment_scale]
  ring

theorem returned_test (hp : (0 : Fin (1+3)) ≠ T.pos) (ho : T.offset = a • T.Q 0)
    (ha : 0 < a) {x : Ω → FieldPair} (hx : PairMom μ x) (h ρ g : ℝ) (k : ℕ) :
    (T.advance 0 h ρ a ha).test (oldPair (oldPair x)) g k =
    (∑ i : Fin 3, T.coeff 0 h ρ i.succ *
      blockMoment (addPair μ) (oldPair T.teacher) (oldPair x) (T.axis g i.succ) k) +
    (ρ+T.noiseMoment 1) * (T.p 0 * blockMoment μ T.teacher x T.offset k) +
      a^2 * T.test (oldPair x) h (k+1) := by
  rw [T.test_advance ha (x := oldPair x) hx.lift,Fin.sum_univ_succ]
  linarith only [cancellation T hp ho hx h ρ g k]


omit [SecondCountableTopology Ω] in
theorem LimitState.offset_test (ha : 0 < a) {x : Ω × FieldPair → FieldPair}
    (g ρ : ℝ) (k : ℕ) :
    (S.advance 0 g ρ a ha).p 0 *
        blockMoment (addPair μ) (oldPair S.teacher) x (S.advance 0 g ρ a ha).offset k =
    -a^2 * blockMoment (addPair μ) (oldPair S.teacher) x (S.resid 0 g) k := by
  let L := starLength (addPair μ) (S.resid 0 g)
  have hp : 0 < L := S.positive 0 g
  change -a*L * blockMoment _ _ _ (a • L⁻¹ • S.resid 0 g) k = _
  rw [moment_scale,moment_scale]
  field_simp

theorem test_second (U : LimitState μ 0) (ha : 0 < a)
    {x : Ω × FieldPair → FieldPair} (hx : PairMom (addPair μ) x) (f h g ρ : ℝ) (k : ℕ) :
    let T := U.advance 0 f ρ a ha
    (T.advance 0 h ρ a ha).test (oldPair (oldPair x)) g k =
    (∑ i : Fin 3, T.coeff 0 h ρ i.succ *
      blockMoment (addPair μ) (oldPair U.teacher) x (U.axis g i) k) +
    (ρ+T.noiseMoment 1) * (a^2 * U.test x f (k+1)) +
      a^2 * T.test (oldPair x) h (k+1) := by
  intro T
  have hp : (0 : Fin 4) ≠ T.pos := Ne.symm (Fin.succ_ne_zero _)
  have ho : T.offset = a • T.Q 0 := by
    change _ = a • extendScores _ _ _ 0
    rw [extendScores,Fin.cons_zero]
    rfl
  rw [returned_test T hp ho ha hx]
  have he : T.p 0 * blockMoment (addPair μ) T.teacher x T.offset k =
      a^2 * U.test x f (k+1) := by
    change T.p 0 * blockMoment (addPair μ) (oldPair U.teacher) x T.offset k = _
    rw [U.offset_test ha,U.resid_empty,← U.linear_query,U.score_test]
    ring
  have hv (i : Fin 3) : blockMoment (addPair (addPair μ)) (oldPair T.teacher)
      (oldPair x) (T.axis g i.succ) k =
      blockMoment (addPair μ) (oldPair U.teacher) x (U.axis g i) k := by
    rw [U.axis_old ha]
    exact moment_old _ _ _ _ _
  simp only [he,hv]

end
end GaussianComparison.Attention.Shortcut
