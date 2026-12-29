import GaussianComparison.Attention.ShortcutDelayTrial
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap Real MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (v : E) (w : Ω → ℕ → E) (hw : ∀ i, Measurable (fun x => w x i))
include hw

theorem history_measurable (t : ℕ) (y : Ω → E) (hy : Measurable y) :
    Measurable fun x => (historySpace v (w x) t)ᗮ.starProjection (y x) := by
  induction t generalizing y with
  | zero =>
    simp [historySpace]
    fun_prop
  | succ t ih =>
    simp only [history_next,unseen_enlarge,freshAxis]
    have hz := ih _ (hw t)
    have hy' := ih _ hy
    fun_prop

theorem novelty_measurable (t : ℕ) : Measurable fun x => novelty v (w x) t := by
  simp only [novelty,← unseen_distance]
  exact (history_measurable v w hw t _ (hw t)).norm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radius_measurable (t : ℕ) : Measurable fun x => runRadius (w x) t := by
  apply measurable_of_Iic
  intro b
  rw [show b = 1+(b-1) by ring]
  simp only [Set.preimage,Set.mem_Iic,radius_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (hw j).norm measurable_const

omit hw

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gate_continuous (h : E) (r d : ℝ) (U : ℕ → E) (t : ℕ) :
    Continuous fun X : TrainingPairs E n => gatePath v d X h r U t := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    have hg := (analytic_design_grad (n := n) v (U t) d r).continuous
    exact ih.sub (continuous_const.smul (hg.comp (continuous_id.prodMk ih)))

theorem scoreD_measurable (g : Bool) {k t s x y : Ω → ℝ}
    (hk : Measurable k) (ht : Measurable t) (hs : Measurable s)
    (hy : Measurable y) (hx : Measurable x) :
    Measurable fun z => sumScoreD g (k z) (t z) (s z) (y z) (x z) := by
  unfold sumScoreD scoreTermD logisticFactor logisticSlope
  simp only [sigmoid_def]
  fun_prop

set_option maxHeartbeats 400000 in
theorem responsive_measurable (u : E) (d C : ℝ) {R : Ω → ℝ} {a : Ω → E} {p : Ω → E × E}
    (hr : Measurable R) (ha : Measurable a) (hp : Measurable p) :
    MeasurableSet {x | responsiveRow d C (R x) v u (a x) (p x)} := by
  have hm : Measurable (fun x => sumField (a x) (p x)) := by
    simp only [sumField,sumRead,readPair,field,innerSL_apply_apply]
    fun_prop
  have hn : Measurable (fun x => diffField u (a x) (p x)) := by
    simp only [diffField,diffRead,readPair,field,innerSL_apply_apply]
    fun_prop
  have ht : Measurable (fun x => teacherDiag (readPair v (p x))) := by
    simp only [teacherDiag,teacherField,teacherLogit,deviationAt,readPair,sigmoid_def]
    fun_prop
  have hs : Measurable (fun x => teacherDiag (readPair v (p x)).swap) := by
    simp only [teacherDiag,teacherField,teacherLogit,deviationAt,readPair,Prod.swap,sigmoid_def]
    fun_prop
  have hk : Measurable (fun x => gramWeight d (p x)) := by unfold gramWeight; fun_prop
  simp only [responsiveRow,Set.ofPred_and,Set.ofPred_exists]
  apply MeasurableSet.inter (measurableSet_le (by fun_prop) (by fun_prop))
  apply MeasurableSet.iUnion
  intro g
  apply measurableSet_le (by fun_prop)
  exact (scoreD_measurable g hk ht hs hn hm).abs

theorem trial_measurable (h : E) (r d C β ζ : ℝ) (U : ℕ → E) (t : ℕ) :
    MeasurableSet {X : TrainingPairs E n | delayTrial v d C β ζ h r U t X} := by
  let z := fun X : TrainingPairs E n => gatePath v d X h r U
  have hm (i) : Measurable (fun X => z X i) := (gate_continuous v h r d U i).measurable
  have hr := radius_measurable z hm t
  simp only [delayTrial,Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [ManyIn,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall,Set.mem_ofPred_eq]
    apply MeasurableSet.iUnion
    intro I
    apply MeasurableSet.inter (measurableSet_le measurable_const measurable_const)
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    exact responsive_measurable v (U t) d C hr (hm t) (measurable_pi_apply j)
  · exact measurableSet_lt (novelty_measurable v z hm (t+1))
      ((novelty_measurable v z hm t).mul (measurable_const.mul (hr.pow_const 2)).exp)
end
end GaussianComparison.Attention.Shortcut
