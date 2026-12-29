/- The annealed overlap measure restricted to distinct indices. -/
import GaussianComparison.Limit.ReplicaSigned
import Mathlib.MeasureTheory.Measure.Portmanteau
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
attribute [local instance] code_prob
variable {n p m : ℕ}

abbrev Draw (n p m : ℕ) := (Fin m × Fin m) × Code p m × Mat n p

def readPair (z : Draw n p m) :=
  (gL0 z.2.1 z.2.2 z.1.1 z.1.2,gR0 z.2.1 z.1.1 z.1.2)

def offWeight (β : ℝ) (z : Draw n p m) :=
  omitDiag z.1.1 z.1.2 (prob β z.2.2 z.2.1 z.1.1 * prob β z.2.2 z.2.1 z.1.2)

theorem readPair_meas : Measurable (readPair (n := n) (p := p) (m := m)) := by
  apply measurable_from_prod_countable_right
  intro i
  simp only [readPair,gL0,gR0,sqn,frob,Matrix.mul_apply]
  fun_prop

theorem offWeight_meas (β : ℝ) :
    Measurable (offWeight (n := n) (p := p) (m := m) β) := by
  apply measurable_from_prod_countable_right
  intro i
  by_cases h : i.1 = i.2
  · simp [offWeight,omitDiag,h]
  simp only [offWeight,omitDiag,ite_eq_right h,prob,part,boltz,sqn,frob,Matrix.mul_apply]
  fun_prop

theorem offWeight_box (β : ℝ) (z : Draw n p m) : offWeight β z ∈ Icc (0:ℝ) 1 := by
  unfold offWeight omitDiag
  split
  · simp
  exact ⟨mul_nonneg (prob_unit ..).1 (prob_unit ..).1,
    (mul_le_of_le_one_left (prob_unit ..).1 (prob_unit ..).2).trans (prob_unit ..).2⟩

def offMeasure (β : ℝ) (n p m : ℕ) : Measure (ℝ × ℝ) :=
  let μ : Measure (Draw n p m) := Measure.count.prod ((codeMeas p m).prod (Xlaw n p))
  (μ.withDensity (fun z => ENNReal.ofReal (offWeight β z))).map readPair

theorem off_integral (T : Test) (γ β : ℝ) (n p : ℕ) :
    (∫ z, T.F z.1 z.2 ∂offMeasure β n p (Mcode γ p)) = joint T γ β n p := by
  let M := Mcode γ p
  let μ : Measure (Draw n p M) := Measure.count.prod ((codeMeas p M).prod (Xlaw n p))
  let F := fun z : Draw n p M => offWeight β z * T.F (readPair z).1 (readPair z).2
  have hi : Integrable F μ := by
    refine (integrable_const (1:ℝ)).mono'
      ((offWeight_meas β).mul (T.meas.comp readPair_meas)).aestronglyMeasurable ?_
    filter_upwards with z
    unfold F
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (offWeight_box ..).1]
    exact (mul_le_of_le_one_right (offWeight_box ..).1 (T.unit ..)).trans (offWeight_box ..).2
  have he : (∫ z, T.F z.1 z.2 ∂offMeasure β n p M) = ∫ z, F z ∂μ := by
    unfold offMeasure
    dsimp only
    rw [integral_map (f := fun z : ℝ × ℝ => T.F z.1 z.2) readPair_meas.aemeasurable T.meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (offWeight_meas β).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (offWeight_box ..).1,smul_eq_mul]
  refine he.trans ?_
  unfold μ at hi ⊢
  rw [integral_prod_symm _ hi,integral_prod _ hi.integral_prod_right]
  unfold joint orig0
  apply integral_congr_ae
  filter_upwards with C
  apply integral_congr_ae
  filter_upwards with X
  rw [integral_count,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [F,readPair,offWeight,omitDiag,h,prob,part,boltz]
  exact Or.inl rfl

def oneTest : Test where
  F _ _ := 1
  unit := by simp
  lip := by intros; simp; positivity

theorem off_mass (γ β : ℝ) (n p : ℕ) :
    (offMeasure β n p (Mcode γ p)).real Set.univ =
      1 - orig0 γ β n p (fun _ _ i j => if i = j then 1 else 0) := by
  let M := Mcode γ p
  have : NeZero M := ⟨(Mcode_pos ..).ne'⟩
  let D := fun (C : Code p M) (X : Mat n p) => ∑ i, prob β X C i ^ 2
  have hD (C X) : D C X ∈ Icc (0:ℝ) 1 := by
    refine ⟨sum_nonneg fun _ _ => sq_nonneg _,le_trans (sum_le_sum fun i _ => ?_) (prob_sum β X C).le⟩
    rw [pow_two]; exact mul_le_of_le_one_left (prob_unit ..).1 (prob_unit ..).2
  have hm : Measurable (Function.uncurry D) := by
    simp only [D,prob,part,boltz,sqn,frob,Matrix.mul_apply]; fun_prop
  have hi (C) : Integrable (D C) (Xlaw n p) := by
    refine (integrable_const (1:ℝ)).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards with X
    rw [norm_eq_abs,abs_of_nonneg (hD ..).1]; exact (hD ..).2
  have hi' : Integrable (fun C => ∫ X, D C X ∂Xlaw n p) (codeMeas p M) := by
    refine (integrable_const (1:ℝ)).mono' hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards with C
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
    filter_upwards with X
    rw [norm_eq_abs,abs_of_nonneg (hD ..).1]; exact (hD ..).2
  have hsum (C : Code p M) (X : Mat n p) :
      ∑ i, ∑ j, prob β X C i * prob β X C j * omitDiag i j (1:ℝ) = 1 - D C X := by
    have e (i j) : prob β X C i * prob β X C j * omitDiag i j (1:ℝ) =
        prob β X C i * prob β X C j - if i = j then prob β X C i ^ 2 else 0 := by
      by_cases h : i = j <;> simp [h,omitDiag,pow_two]
    simp only [e,sum_sub_distrib,← mul_sum,prob_sum,mul_one,sum_ite_eq,Finset.mem_univ,ite_true,D]
  have h := off_integral oneTest γ β n p
  simp only [oneTest,integral_const,smul_eq_mul,mul_one] at h
  rw [h]
  change (∫ C, ∫ X, ∑ i, ∑ j, prob β X C i * prob β X C j * omitDiag i j (1:ℝ)
    ∂Xlaw n p ∂codeMeas p M) = 1 - ∫ C, ∫ X, ∑ i, ∑ j,
    prob β X C i * prob β X C j * (if i = j then 1 else 0) ∂Xlaw n p ∂codeMeas p M
  simp only [hsum,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,ite_true,← pow_two]
  simp_rw [fun C => integral_sub (integrable_const 1) (hi C),integral_const,probReal_univ,one_smul]
  rw [integral_sub (integrable_const _) hi',integral_const,probReal_univ,one_smul]
end GaussianComparison.Limit.Replica
