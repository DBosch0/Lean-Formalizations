import GaussianComparison.Limit.ReplicaLoss
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
attribute [local instance] code_prob
variable {n p m : ℕ}

def omitDiag (i j : Fin m) (x : ℝ) := if i = j then 0 else x

def off (T : Test) (β : ℝ) (X : Mat n p) (C : Code p m) :=
  ∑ i, ∑ j, omitDiag i j (kernel T β X C i j)

def reflected (T : Test) (β : ℝ) (X : Mat n p) (C : Code p m) :=
  ∑ i, ∑ j, omitDiag i j (meanK T β X i j C)

theorem off_unit [NeZero m] (T : Test) (β : ℝ) (X : Mat n p) (C : Code p m) :
    |off T β X C| ≤ 1 := by
  have hs := prob_sum β X C
  have ht : ∑ i, ∑ j, prob β X C i * prob β X C j = 1 := by
    simp only [← mul_sum,hs,mul_one]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans ht.le)
  intro i _
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  have hn := mul_nonneg (prob_unit β X C i).1 (prob_unit β X C j).1
  unfold omitDiag kernel
  split
  · simpa using hn
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (T.unit ..)

theorem off_meas (T : Test) (β : ℝ) :
    Measurable (fun z : Mat n p × Code p m => off T β z.1 z.2) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases h : i = j
  · simp [omitDiag,h]
  simp only [omitDiag,ite_eq_right h]
  exact kernel_meas T β i j

private theorem sum_law {E : Type} [MeasurableSpace E] {μ : Measure E}
    {f g : Fin m → Fin m → E → ℝ}
    (hi : ∀ i j, Integrable (f i j) μ) (hj : ∀ i j, Integrable (g i j) μ)
    (he : ∀ i j, ∫ x, f i j x ∂μ = ∫ x, g i j x ∂μ) :
    Integrable (fun x => ∑ i, ∑ j, omitDiag i j (f i j x)) μ ∧
    (∫ x, ∑ i, ∑ j, omitDiag i j (f i j x) ∂μ) =
      ∫ x, ∑ i, ∑ j, omitDiag i j (g i j x) ∂μ := by
  have aux (k : Fin m → Fin m → E → ℝ) (h : ∀ i j, Integrable (k i j) μ) :
      ∀ i j, Integrable (fun x => omitDiag i j (k i j x)) μ := by
    intro i j
    by_cases h' : i = j
    · simp [omitDiag,h']
    simpa only [omitDiag,ite_eq_right h'] using h i j
  have h1 := aux f hi
  have h2 := aux g hj
  have hh (i) := integrable_finsetSum univ (fun j _ => h1 i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hh i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hh i),integral_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => h2 i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h1 i j),integral_finsetSum _ (fun j _ => h2 i j)]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [omitDiag,h]
  simp only [omitDiag,ite_eq_right h,he]

private theorem measurable_slice {E D : Type} [MeasurableSpace E] [MeasurableSpace D]
    (f : E → D → ℝ) (h : Measurable (fun z : E × D => f z.1 z.2)) (x : E) :
    Measurable (fun y => f x y) := h.comp (show Measurable (fun y : D => (x,y)) from measurable_const.prodMk measurable_id)

theorem off_law (T : Test) (β : ℝ) (X : Mat n p) :
    Integrable (reflected T β X) (codeMeas p m) ∧
    (∫ C, reflected T β X C ∂codeMeas p m) = ∫ C, off T β X C ∂codeMeas p m := by
  apply sum_law (f := meanK T β X) (g := fun i j C => kernel T β X C i j)
    (fun i j => (meanK_law T β X i j).1) _ (fun i j => (meanK_law T β X i j).2)
  intro i j
  have hm : Measurable (fun C => kernel T β X C i j) :=
    measurable_slice (fun (X : Mat n p) (C : Code p m) => kernel T β X C i j) (kernel_meas T β i j) X
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun C => by rw [Real.norm_eq_abs]; exact kernel_bound ..)

private theorem finite_bound {w e : Fin m → ℝ} {D : Fin m → Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (he : ∀ i, 0 ≤ e i)
    {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ i j, i ≠ j → |D i j| ≤ w i*w j*(ε+(e i+e j)/ε)) :
    |∑ i, ∑ j, omitDiag i j (D i j)| ≤ ε + 2 * (∑ i, w i*e i) / ε := by
  let f := fun i j => w i*w j*(ε+(e i+e j)/ε)
  have heq : ∑ i, ∑ j, f i j = ε + 2 * (∑ i, w i*e i) / ε := by
    have h (i j) : f i j = w i * w j * ε + (w i*e i*w j + w i*(w j*e j))/ε := by
      unfold f; ring
    simp only [h,sum_add_distrib,← sum_div,← sum_mul,← mul_sum,hs,mul_one,one_mul]
    ring
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans heq.le)
  intro i _
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  unfold omitDiag
  split
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (hw _) (hw _)) (add_nonneg hε.le (div_nonneg (add_nonneg
      (he _) (he _)) hε.le))
  exact hd i j ‹_›

set_option maxHeartbeats 600000 in
theorem reflected_bound [NeZero m] {α : ℝ} (ha : 0 < α) (hsize : α * (↑(p+1:ℕ):ℝ) = n)
    (X : Mat n (p+1)) (β : ℝ) (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ)
    (hd : dfull o l d = dW α X)
    {A B L U : ℝ} (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1)
    (hL : 0 < L) (hb : ∀ i, dW α X i ∈ Icc L U)
    (T : Test) (ht : target T.F A B = 0) {ε : ℝ} (he : 0 < ε)
    (C : Code (p+1) m) (hc : ∀ i, sqn (C i) = (↑(p+1:ℕ):ℝ)) :
    |reflected T β X C| ≤ ε + 2 * (∑ i, prob β (X * Oev X) C i *
      wordError A B U (shellRec o l d (C i))) / ε := by
  have hp := Nat.succ_pos p
  apply finite_bound (D := fun i j => meanK T β X i j C)
    (fun i => (prob_unit ..).1) (prob_sum ..) (fun _ => (loss_range ..).1) he
  intro i j hij
  rw [meanK_orbit ha hp hsize X (fun k => (hL.trans_le (hb k).1).le) T β C hij,
    abs_mul,abs_of_nonneg (mul_nonneg (prob_unit ..).1 (prob_unit ..).1)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prob_unit ..).1 (prob_unit ..).1)
  have h := orbit_test o _ (orient_sq (C i) (C j)) T.F T.lip A B
    (leftSq (dW α X) (C i)) (leftSq (dW α X) (C j)) (rightSq (C i)) (rightSq (C j)) he
  rw [ht,sub_zero] at h
  have h' := pair_loss o l d hA hB hL (U := U) (by rw [hd]; exact hb) _ _ (hc i) (hc j)
  rw [hd] at h'
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h' he.le))

private theorem single_int (β : ℝ) (Y : Mat n p) (g : Mat p 1 → ℝ)
    (hg : Measurable g) (hk : ∀ R, |g R| ≤ 4) :
    Integrable (fun C => ∑ i, prob β Y C i * g (C i)) (codeMeas p m) := by
  apply integrable_finsetSum
  intro i _
  have hb (j : Fin m) : Measurable (fun C : Code p m => boltz β Y (C j)) := by
    simp only [boltz,sqn,frob,Matrix.mul_apply]; fun_prop
  have hm : Measurable (fun C : Code p m => prob β Y C i) := (hb i).div (part_meas β Y)
  refine (integrable_const (4:ℝ)).mono' (hm.mul (hg.comp (measurable_pi_apply i))).aestronglyMeasurable ?_
  filter_upwards with C
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (prob_unit ..).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (prob_unit ..).2).trans (hk _)

theorem off_bound (m : ℕ) {α β : ℝ} (hβ : 0 ≤ β) (ha : 0 < α) (hn : 0 < n)
    (hsize : α * (↑(p+1:ℕ):ℝ) = n) (X : Mat n (p+1))
    (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ) (hd : dfull o l d = dW α X)
    {A B L U : ℝ} (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1)
    (hL : 0 < L) (hb : ∀ i, dW α X i ∈ Icc L U)
    (T : Test) (ht : target T.F A B = 0) {ε : ℝ} (he : 0 < ε) :
    |∫ C, off T β X C ∂codeMeas (p+1) (m+1)| ≤ ε + 2 *
      (∫ z, wordError A B U z ∂selected o l d ((m:ℝ)+1) (mix m β X 1)) / ε := by
  have hk (z) : |wordError A B U z| ≤ 4 := by
    rw [abs_of_nonneg (loss_range ..).1]; exact (loss_range ..).2
  have hi := single_int (m := m+1) β (X * Oev X) (fun R => wordError A B U (shellRec o l d R))
    ((loss_meas ..).comp ((record_meas ..).comp axis_meas)) (fun _ => hk _)
  have hl := off_law (m := m+1) T β X
  rw [← hl.2,← code_record m hβ ha hn hsize X o l d hd (loss_meas ..) hk]
  refine (abs_integral_le_integral_abs ..).trans ((integral_mono_ae hl.1.abs
    ((integrable_const ε).add ((hi.const_mul 2).div_const ε)) ?_).trans_eq ?_)
  · filter_upwards [ae_code_shell (Nat.succ_pos p)] with C hC
    exact reflected_bound ha hsize X β o l d hd hA hB hL hb T ht he C hC
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((hi.const_mul 2).div_const ε),
        integral_const,probReal_univ,one_smul,integral_div,integral_const_mul]
end GaussianComparison.Limit.Replica
