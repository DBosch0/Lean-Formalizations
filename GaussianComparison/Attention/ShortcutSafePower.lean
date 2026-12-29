import GaussianComparison.Attention.ShortcutMixedRotation

namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u w : E}

variable {n : ℕ} {d r : ℝ}

def offBound (v : E) (d r : ℝ) (X : TrainingPairs E n) :=
  ∀ a, ‖offOperator v d r X a‖ ≤ 1.07*‖a‖

open Classical in
def safePower (v : E) (d r : ℝ) (i : ℕ) (X : TrainingPairs E n) :=
  if offBound v d r X then offOperator v d r X ^ i else 0

omit [FiniteDimensional ℝ E] in
theorem safePower_eq {X : TrainingPairs E n} (h : offBound v d r X) (i : ℕ) :
    safePower v d r i X = offOperator v d r X ^ i := by simp [safePower,h]

omit [FiniteDimensional ℝ E] in
theorem safePower_norm (v : E) (d r : ℝ) (i : ℕ) (X : TrainingPairs E n) (a : E) :
    ‖safePower v d r i X a‖ ≤ 1.07^i*‖a‖ := by
  unfold safePower
  split
  · rename_i h
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  · simp; positivity

omit [FiniteDimensional ℝ E] in
theorem safePower_symm (v : E) (d r : ℝ) (i : ℕ) (X : TrainingPairs E n) :
    (safePower v d r i X).IsSymmetric := by
  unfold safePower
  split
  · exact (off_symmetric v d r X).pow i
  · intro x y; simp

omit [FiniteDimensional ℝ E] in
theorem off_power_cont (v : E) (d r : ℝ) (i : ℕ) (a : E) :
    Continuous (fun X : TrainingPairs E n => (offOperator v d r X ^ i) a) := by
  induction i with
  | zero => simp; fun_prop
  | succ i ih =>
    simp only [pow_succ',mul_apply_eq_comp,off_apply,offRow,Example.p,Example.weighted,
      gaussianExample,targetField,teacherField,deviationAt,teacherLogit]
    fun_prop

variable [MeasurableSpace E] [BorelSpace E]

theorem safePower_measurable (v : E) (d r : ℝ) (i : ℕ) (a : E) :
    Measurable (fun X : TrainingPairs E n => safePower v d r i X a) := by
  have hc : IsClosed {X : TrainingPairs E n | offBound v d r X} := by
    unfold offBound
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    have h := off_power_cont (n := n) v d r 1 y
    simp only [pow_one] at h
    exact isClosed_le h.norm continuous_const
  classical
  convert (Measurable.ite hc.measurableSet (off_power_cont v d r i a).measurable
    (measurable_const (a := (0:E)))) using 1
  ext X
  by_cases h : offBound v d r X <;> simp [safePower,h]
  exact fun _ => Classical.propDecidable _

theorem safePower_law (v : E) (d r : ℝ) (i : ℕ) (n : ℕ) :
    OperatorLaw (sampleLaw (tokenLaw E) n) v (safePower v d r i) := by
  intro R hR
  obtain ⟨T,hT,ht⟩ := off_law v d r n R hR
  refine ⟨T,hT,fun X a => ?_⟩
  have he : offBound v d r (T X) ↔ offBound v d r X := by
    constructor
    · intro h y
      simpa only [ht,R.norm_map] using h (R y)
    · intro h y
      obtain ⟨z,rfl⟩ := R.surjective y
      rw [ht,R.norm_map,R.norm_map]
      exact h z
  unfold safePower
  by_cases hx : offBound v d r X
  · rw [ite_eq_left (he.mpr hx),ite_eq_left hx]
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,ht]
  · simp [hx,mt he.mp hx]

end
end GaussianComparison.Attention.Shortcut
