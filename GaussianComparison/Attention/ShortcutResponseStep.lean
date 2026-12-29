import GaussianComparison.Attention.ShortcutBlockProbe

/-! Paper VII, Theorem 6.3. Projected linear responses under one exposure. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  {t : ℕ} (S : LimitState μ t)

def LimitState.axis (g : ℝ) (i : Fin (t+3)) : Ω × FieldPair → FieldPair :=
  S.columns i + (if i = S.pos then g else 0) • (fun _ => (1,-1))

def LimitState.input (g : ℝ) := ∑ i, S.p i • S.axis g i

def LimitState.test (x : Ω × FieldPair → FieldPair) (g : ℝ) (k : ℕ) :=
  blockMoment (addPair μ) (oldPair S.teacher) x (S.input g) k

theorem LimitState.input_eq (g : ℝ) (z : Ω × FieldPair) :
    S.input g z = S.base g z.1 + S.p 0 • z.2 := by
  rw [S.field]
  simp [LimitState.input,LimitState.axis,Finset.sum_apply,smul_add,Finset.sum_add_distrib,
    ite_smul,smul_ite,smul_smul,ite_apply,mul_comm g]

theorem LimitState.linear_query (g : ℝ) :
    S.query 0 g = -probe (oldPair S.teacher) (S.input g) := by
  funext z
  rw [LimitState.query,newScore,normalizedScore_zero,← S.input_eq]
  rfl

variable [IsProbabilityMeasure μ]

theorem LimitState.axis_mom (g : ℝ) (i : Fin (t+3)) :
    PairMom (addPair μ) (S.axis g i) :=
  (S.column_mom i).plus ((pair_constant _ _).scale _)

theorem LimitState.input_mom (g : ℝ) : PairMom (addPair μ) (S.input g) :=
  pairMom_sum _ (S.axis_mom g) _

omit [IsProbabilityMeasure μ] in
theorem LimitState.teacher_old : Continuous (oldPair S.teacher) :=
  S.teacherCont.comp continuous_fst

variable [OpensMeasurableSpace Ω]

theorem LimitState.test_sum {x : Ω × FieldPair → FieldPair} (hx : PairMom (addPair μ) x)
    (g : ℝ) (k : ℕ) :
    S.test x g k = ∑ i, S.p i *
      blockMoment (addPair μ) (oldPair S.teacher) x (S.axis g i) k :=
  moment_mix S.teacher_old hx (S.axis_mom g) S.p k

theorem LimitState.coeff_test (g ρ : ℝ) (i : Fin (t+3)) :
    S.coeff 0 g ρ i = ρ*S.p i + S.test (S.axis g i) g 1 := by
  have he : S.test (S.axis g i) g 1 = -starDot (addPair μ) (S.axis g i) (S.query 0 g) := by
    unfold LimitState.test
    have hh := probe_score (addPair μ) (oldPair S.teacher) (S.axis g i) (S.input g)
    have hq : S.query 0 g = fun z =>
        normalizedScore 0 (oldPair S.teacher z) (S.input g z) := by
      funext z
      rw [S.input_eq]; rfl
    rw [hq,hh,neg_neg]
    rfl
  rw [he,starDot_comm,LimitState.axis,starDot_add (S.query_mom 0 g) (S.column_mom i)
    ((pair_constant _ _).scale _),starDot_right,starDot_comm _ _ (S.columns i),
    starDot_comm _ _ (fun _ => (1,-1))]
  unfold LimitState.coeff
  split <;> ring

variable {a : ℝ} (ha : 0 < a)

theorem LimitState.axis_old (g ρ h : ℝ) (i : Fin (t+3)) :
    (S.advance 0 g ρ a ha).axis h i.succ = oldPair (S.axis h i) := by
  funext z
  simp [LimitState.axis,LimitState.advance,LimitState.columns,oldPair,liftScores,ite_apply]

theorem LimitState.axis_new (g ρ h : ℝ) :
    (S.advance 0 g ρ a ha).axis h 0 =
      oldPair (a • unitScore (addPair μ) (S.resid 0 g)) + Prod.snd := by
  funext z
  simp [LimitState.axis,LimitState.advance,LimitState.columns,oldPair,addPair,Ne.symm (Fin.succ_ne_zero _)]


theorem LimitState.resid_mom (g : ℝ) : PairMom (addPair μ) (S.resid 0 g) :=
  scoreResidual_mom (Q := liftScores S.Q) (fun i => (S.scoreMom i).lift) (S.query_mom 0 g)

variable [SecondCountableTopology Ω]
theorem LimitState.test_advance {x : Ω × FieldPair → FieldPair}
    (hx : PairMom (addPair μ) x) (g ρ h : ℝ) (k : ℕ) :
    (S.advance 0 g ρ a ha).test (oldPair x) h k =
      (∑ i, S.coeff 0 g ρ i * blockMoment (addPair μ) (oldPair S.teacher) x (S.axis h i) k)
        - a^2 * blockMoment (addPair μ) (oldPair S.teacher) x (S.resid 0 g) k := by
  have hm : PairMom (addPair μ) (a • unitScore (addPair μ) (S.resid 0 g)) :=
    ((S.resid_mom g).scale _).scale _
  have hf := moment_fresh S.teacher_old hx hm 1 k
  rw [one_smul,unitScore,moment_scale,moment_scale] at hf
  rw [LimitState.test_sum _ (x := oldPair x) hx.lift,Fin.sum_univ_succ,S.axis_new ha]
  simp only [S.axis_old ha]
  let L := starLength (addPair μ) (S.resid 0 g)
  change -a * L * blockMoment (addPair (addPair μ)) (oldPair (oldPair S.teacher))
    (oldPair x) (oldPair (a • unitScore (addPair μ) (S.resid 0 g)) + Prod.snd) k +
    (∑ i, S.coeff 0 g ρ i * blockMoment (addPair (addPair μ)) (oldPair (oldPair S.teacher))
      (oldPair x) (oldPair (S.axis h i)) k) = _
  simp only [moment_old]
  unfold unitScore
  rw [hf]
  have hp : 0 < L := S.positive 0 g
  change -a * L * (a * (L⁻¹ * _)) + _ = _
  field_simp
  ring

omit [IsProbabilityMeasure μ] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] in
theorem LimitState.resid_empty (T : LimitState μ 0) (g : ℝ) :
    T.resid 0 g = -probe (oldPair T.teacher) (T.input g) := by
  simp [LimitState.resid,scoreResidual,T.linear_query]

theorem test_first (T : LimitState μ 0) {x : Ω × FieldPair → FieldPair}
    (hx : PairMom (addPair μ) x) (g ρ h : ℝ) (k : ℕ) :
    (T.advance 0 g ρ a ha).test (oldPair x) h k =
      (∑ i, T.coeff 0 g ρ i * blockMoment (addPair μ) (oldPair T.teacher) x (T.axis h i) k)
        + a^2 * T.test x g (k+1) := by
  rw [T.test_advance ha hx,T.resid_empty,← neg_one_smul ℝ,moment_scale,moment_step,LimitState.test]
  ring

end
end GaussianComparison.Attention.Shortcut
