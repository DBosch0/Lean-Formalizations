/- Off-diagonal Gibbs tests, before and after averaging over reflections. -/
import GaussianComparison.Limit.ReplicaAxes
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
attribute [local instance] code_prob
variable {n p m : ℕ}

abbrev Code (p m : ℕ) := Fin m → Mat p 1

structure Test where
  F : ℝ → ℝ → ℝ
  lip : ∀ x y z w, |F x y - F z w| ≤ |x-z| + |y-w|
  unit : ∀ x y, |F x y| ≤ 1

theorem Test.meas (T : Test) : Measurable (Function.uncurry T.F) := by
  apply Continuous.measurable
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε/2,by positivity,fun y hy => ?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hy
  rw [Real.dist_eq]
  exact (T.lip ..).trans_lt (by linarith [hy.1,hy.2])

def kernel (T : Test) (β : ℝ) (X : Mat n p) (C : Code p m) (i j : Fin m) :=
  prob β X C i * prob β X C j * T.F (gL0 C X i j) (gR0 C i j)

theorem kernel_bound (T : Test) (β : ℝ) (X : Mat n p) (C : Code p m) (i j : Fin m) :
    |kernel T β X C i j| ≤ 1 := by
  rw [kernel,abs_mul,abs_mul,abs_of_nonneg (prob_unit ..).1,abs_of_nonneg (prob_unit ..).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (prob_unit ..).1
    (prob_unit ..).2).trans (prob_unit ..).2)).trans (T.unit ..)

theorem kernel_meas (T : Test) (β : ℝ) (i j : Fin m) :
    Measurable (fun z : Mat n p × Code p m => kernel T β z.1 z.2 i j) := by
  have hm (i : Fin m) : Measurable (fun z : Mat n p × Code p m => prob β z.1 z.2 i) := by
    have hh (k : Fin m) := (boltz_meas (n := n) (p := p) β).comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd) :
        Measurable (fun z : Mat n p × Code p m => (z.1,z.2 k)))
    exact (hh i).div (Finset.measurable_sum _ fun k _ => hh k)
  have hl : Measurable (fun z : Mat n p × Code p m => gL0 z.2 z.1 i j) := by
    simp only [gL0,sqn,frob,Matrix.mul_apply]; fun_prop
  have hr : Measurable (fun z : Mat n p × Code p m => gR0 z.2 i j) := by
    simp only [gR0,frob]; fun_prop
  exact ((hm i).mul (hm j)).mul (T.meas.comp (hl.prodMk hr))

def turn (X : Mat n p) (i : Fin m) (σ : Fin p → Bool) (C : Code p m) : Code p m :=
  fun k => Oev X * (if k = i then refl σ (C k) else C k)

theorem turn_mp (X : Mat n p) (i : Fin m) (σ : Fin p → Bool) :
    MeasurePreserving (turn X i σ) (codeMeas p m) (codeMeas p m) := by
  let D := Matrix.diagonal (spin σ)
  have hd : Dᵀ * D = 1 := by
    unfold D
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    have h : (fun k => spin σ k * spin σ k) = fun _ => (1:ℝ) := by
      funext k; unfold spin; split <;> norm_num
    rw [h,Matrix.diagonal_one]
  let V := fun k : Fin m => if k = i then Oev X * D else Oev X
  have hv (k) : (V k)ᵀ * V k = 1 := by
    unfold V
    split
    · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Oev X)ᵀ,Oev_orth,Matrix.one_mul,hd]
    exact Oev_orth X
  have h : turn X i σ = fun C k => V k * C k := by
    funext C k
    unfold turn V
    split <;> simp [refl,Matrix.mul_assoc,D]
  rw [h]
  have hm (k) : Measurable (fun R : Mat p 1 => V k * R) := measurable_mul_mat _
  refine ⟨measurable_pi_iff.mpr fun k => (hm k).comp (measurable_pi_apply k),?_⟩
  have := isProbabilityMeasure_shellUnif p
  unfold codeMeas
  rw [Measure.pi_map_pi (fun k => (hm k).aemeasurable)]
  congr 1
  funext k
  exact shellUnif_map_orth (hv k)

theorem turn_prob {α : ℝ} (ha : 0 < α) (hp : 0 < p) (hsize : α * (p:ℝ) = n)
    (X : Mat n p) (i : Fin m) (σ : Fin p → Bool) (C : Code p m) (β : ℝ) (k : Fin m) :
    prob β X (turn X i σ C) k = prob β (X * Oev X) C k := by
  have h (j : Fin m) : boltz β X (turn X i σ C j) = boltz β (X * Oev X) (C j) := by
    unfold turn boltz
    rw [Matrix.mul_assoc X]
    split
    · rw [sqn_axes ha hp hsize,sqn_axes ha hp hsize,refl_Q]
    rfl
  simp only [prob,part,h]

def meanK (T : Test) (β : ℝ) (X : Mat n p) (i j : Fin m) (C : Code p m) :=
  (∑ σ : Fin p → Bool, kernel T β X (turn X i σ C) i j) / Fintype.card (Fin p → Bool)

private theorem measurable_slice {E D : Type} [MeasurableSpace E] [MeasurableSpace D]
    (f : E → D → ℝ) (h : Measurable (fun z : E × D => f z.1 z.2)) (x : E) :
    Measurable (fun y => f x y) := h.comp (show Measurable (fun y : D => (x,y)) from measurable_const.prodMk measurable_id)

private theorem avg_law {E I : Type} [MeasurableSpace E] [Fintype I] [Nonempty I]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ)
    (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) (g : I → E → E)
    (hg : ∀ i, MeasurePreserving (g i) μ μ) :
    Integrable (fun x => (∑ i, f (g i x)) / Fintype.card I) μ ∧
    (∫ x, (∑ i, f (g i x)) / Fintype.card I ∂μ) = ∫ x, f x ∂μ := by
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hs (i) : Integrable (fun x => f (g i x)) μ := (hg i).integrable_comp_of_integrable hi
  refine ⟨(integrable_finsetSum _ (fun σ _ => hs σ)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun σ _ => hs σ)]
  have he (i) : (∫ x, f (g i x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map (hg i).measurable.aemeasurable hm.aestronglyMeasurable,(hg i).map_eq]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity :
    (Fintype.card I:ℝ) ≠ 0)]

theorem meanK_law (T : Test) (β : ℝ) (X : Mat n p) (i j : Fin m) :
    Integrable (meanK T β X i j) (codeMeas p m) ∧
    (∫ C, meanK T β X i j C ∂codeMeas p m) =
    ∫ C, kernel T β X C i j ∂codeMeas p m := by
  have hm : Measurable (fun C => kernel T β X C i j) :=
    measurable_slice (fun (X : Mat n p) (C : Code p m) => kernel T β X C i j) (kernel_meas T β i j) X
  exact avg_law (codeMeas p m) (fun C => kernel T β X C i j) hm
    (fun C => kernel_bound T β X C i j) (turn X i) (turn_mp X i)

theorem meanK_orbit {α : ℝ} (ha : 0 < α) (hp : 0 < p) (hsize : α * (p:ℝ) = n)
    (X : Mat n p) (hd : ∀ i, 0 ≤ dW α X i) (T : Test) (β : ℝ) (C : Code p m)
    {i j : Fin m} (hij : i ≠ j) :
    meanK T β X i j C = prob β (X * Oev X) C i * prob β (X * Oev X) C j *
      orbit (orient (C i) (C j)) T.F
        (amp (leftSq (dW α X) (C i)) (leftSq (dW α X) (C j)))
        (amp (rightSq (C i)) (rightSq (C j))) := by
  unfold meanK orbit
  rw [← mul_div_assoc,mul_sum]
  refine congrArg (fun r : ℝ => r / (Fintype.card (Fin p → Bool) : ℝ)) ?_
  apply sum_congr rfl
  intro σ _
  rw [kernel,turn_prob ha hp hsize,turn_prob ha hp hsize]
  simp only [gL0,gR0,turn,ite_true,ite_eq_right hij.symm,
    reflected_left ha hp hsize X hd,reflected_right]
end GaussianComparison.Limit.Replica
