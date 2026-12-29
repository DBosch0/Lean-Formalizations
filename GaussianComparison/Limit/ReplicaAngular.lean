/- Under the tilted Gaussian law, the transverse covariance is isotropic. -/
import GaussianComparison.Limit.ReplicaTilt
import GaussianComparison.Limit.RankTwo
import GaussianComparison.Limit.HierCoupUp
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {n : ℕ}

theorem ed_bound (hn : 0 < n) (y : Fin n → ℝ) : ∑ i, ed hn y i ^ 2 ≤ 1 := by
  rcases (pn2_nonneg hn y).eq_or_lt with h|h
  · simp [ed,← h]
  exact (ed_sq hn h).le

private theorem ed_one (hn : 0 < n) (i : Fin n) (y : Fin n → ℝ) : |ed hn y i| ≤ 1 := by
  have h := (single_le_sum (f := fun k => ed hn y k ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (ed_bound hn y)
  simpa using Real.abs_le_sqrt h

private theorem ed_meas (hn : 0 < n) (i : Fin n) : Measurable (fun y => ed hn y i) := by
  unfold ed pn2
  split <;> fun_prop

private theorem rot (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ)
    (f : (Fin n → ℝ) → Fin n → ℝ) (hf : MeasurePreserving f (gaussPi n) (gaussPi n))
    (hf0 : ∀ y, f y ⟨0,hn⟩ = y ⟨0,hn⟩) (hs : ∀ y, pn2 hn (f y) = pn2 hn y)
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    (∫ y, g (f y) ∂innerLaw hn κ B r) = ∫ y, g y ∂innerLaw hn κ B r := by
  have hw (y) : innerWeight hn κ B r (f y) = innerWeight hn κ B r y := by
    rw [weight_cost,weight_cost,stR,stR,hf0,hs]
  rw [inner_int (f := fun y => g (f y)) _ hk _ _ (hg.comp hf.measurable),inner_int _ hk _ _ hg]
  have hm : Measurable (fun y => innerWeight hn κ B r y*g y) := by
    have := measurable_hsq B (rootVec hn r)
    unfold innerWeight; fun_prop
  have h := integral_map (μ := gaussPi n) hf.measurable.aemeasurable hm.aestronglyMeasurable
  simp only [hf.map_eq,hw] at h
  rw [h]

private theorem cross_zero (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    ∫ y, ed hn y i * ed hn y j ∂innerLaw hn κ B r = 0 := by
  by_cases hi : i = ⟨0,hn⟩
  · simp [hi,ed]
  let s := fun k : Fin n => if k = i then (-1:ℝ) else 1
  let f := fun y : Fin n → ℝ => fun k => s k * y k
  have mp : MeasurePreserving f (gaussPi n) (gaussPi n) := by
    have he : f = fun y => Matrix.diagonal s *ᵥ y := by
      funext y k; simp [f,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
    rw [he]
    refine ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable,
      gaussPi_map_orth ?_⟩
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,
      show (fun k => s k * s k) = fun _ => (1:ℝ) by funext k; unfold s; split <;> norm_num,
      Matrix.diagonal_one]
  have h0 (y) : f y ⟨0,hn⟩ = y ⟨0,hn⟩ := by simp [f,s,Ne.symm hi]
  have hs (y) : pn2 hn (f y) = pn2 hn y := by
    rw [pn2,pn2,h0]
    congr 1
    apply sum_congr rfl
    intro k _
    unfold f s
    split <;> ring
  have h := rot hn hk B r f mp h0 hs (fun y => ed hn y i * ed hn y j) ((ed_meas hn i).mul (ed_meas hn j))
  have he (y) : ed hn (f y) i * ed hn (f y) j = -(ed hn y i * ed hn y j) := by
    unfold ed
    rw [hs]
    simp [f,s,hi,hij.symm]; ring
  simp only [he,integral_neg] at h
  linarith

private theorem same_square (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ)
    (i j : Fin n) (hi : i ≠ ⟨0,hn⟩) (hj : j ≠ ⟨0,hn⟩) :
    (∫ y, ed hn y i ^ 2 ∂innerLaw hn κ B r) = ∫ y, ed hn y j ^ 2 ∂innerLaw hn κ B r := by
  let e := Equiv.swap i j
  let f := fun y : Fin n → ℝ => fun k => y (e k)
  have mp : MeasurePreserving f (gaussPi n) (gaussPi n) := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal (0:ℝ) 1) e.symm
    have he : f = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm) := by
      funext y k
      simpa only [Equiv.symm_apply_apply] using (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) y (e k)).symm
    rw [he]; exact h
  have h0 (y) : f y ⟨0,hn⟩ = y ⟨0,hn⟩ := by simp [f,e,Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
  have hs (y) : pn2 hn (f y) = pn2 hn y := by
    rw [pn2,pn2,h0]
    exact congrArg (fun x => x - y ⟨0,hn⟩ ^ 2) (Equiv.sum_comp e (fun k => y k ^ 2))
  have h := rot hn hk B r f mp h0 hs _ ((ed_meas hn j).pow_const 2)
  have he (y) : ed hn (f y) j = ed hn y i := by
    unfold ed; rw [hs]; simp [hi,hj,f,e]
  simpa only [he] using h

private theorem sq_int (hn : 0 < n) {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (i : Fin n) :
    Integrable (fun y => ed hn y i ^ 2) μ := by
  refine (integrable_const (1:ℝ)).mono' ((ed_meas hn i).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (single_le_sum (f := fun k => ed hn y k ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (ed_bound hn y)

theorem transverse_variance (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ) (i : Fin n) :
    (n-1:ℕ) * (∫ y, ed hn y i ^ 2 ∂innerLaw hn κ B r) ≤ (1:ℝ) := by
  let μ := innerLaw hn κ B r
  have : IsProbabilityMeasure μ := inner_prob hn hk B r
  by_cases hi : i = ⟨0,hn⟩
  · simp [hi,ed]
  let S := Finset.univ.erase (⟨0,hn⟩ : Fin n)
  have he : (∑ j ∈ S, ∫ y, ed hn y j ^ 2 ∂μ) = (n-1:ℕ) * (∫ y, ed hn y i ^ 2 ∂μ) := by
    refine (sum_congr rfl fun j hj => same_square hn hk B r j i (mem_erase.mp hj).1 hi).trans ?_
    rw [sum_const,nsmul_eq_mul,show S.card = n-1 by simp [S]]
  change (↑(n-1:ℕ):ℝ) * (∫ y, ed hn y i ^ 2 ∂μ) ≤ 1
  rw [← he,← integral_finsetSum S (fun j _ => sq_int hn j)]
  refine (integral_mono (integrable_finsetSum S (fun j _ => sq_int hn j))
    (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
  intro y
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => sq_nonneg _)).trans (ed_bound hn y)

theorem transverse_second (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ)
    (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1) :
    (n-1:ℕ) * (∫ y, (∑ i, u i * ed hn y i)^2 ∂innerLaw hn κ B r) ≤ (1:ℝ) := by
  let μ := innerLaw hn κ B r
  have : IsProbabilityMeasure μ := inner_prob hn hk B r
  let G := fun i j (y : Fin n → ℝ) => u i * ed hn y i * (u j * ed hn y j)
  have h (i j) : Integrable (G i j) μ := by
    refine (integrable_const (|u i| * |u j|)).mono'
      ((((ed_meas hn i).const_mul _).mul ((ed_meas hn j).const_mul _)).aestronglyMeasurable) ?_
    filter_upwards with y
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (ed_one ..))
      (mul_le_of_le_one_right (abs_nonneg _) (ed_one ..)) (by positivity) (abs_nonneg _)
  have he (i j) : (∫ y, G i j y ∂μ) = u i * u j * ∫ y, ed hn y i * ed hn y j ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => mul_mul_mul_comm ..)
  simp only [pow_two,sum_mul_sum]
  change (↑(n-1:ℕ):ℝ) * (∫ y, ∑ i, ∑ j, G i j y ∂μ) ≤ 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j)),mul_sum]
  refine (sum_le_sum ?_).trans hu
  intro i _
  rw [integral_finsetSum _ (fun j _ => h i j),sum_eq_single i,he,← pow_two]
  · have hs := transverse_variance hn hk B r i
    simp only [pow_two] at hs
    unfold μ
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (u i))]
  · intro j _ hj
    rw [he,cross_zero hn hk B r i j hj.symm,mul_zero]
  simp

def transverseDot (hn : 0 < n) (z : (Fin n → ℝ) × (Fin n → ℝ)) :=
  ∑ i, ed hn z.1 i * ed hn z.2 i

theorem transverse_int (hn : 0 < n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    Integrable (fun z => transverseDot hn z ^ 2) (μ.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · have h : Measurable (transverseDot hn) := Finset.measurable_sum _ fun i _ =>
        ((ed_meas hn i).comp measurable_fst).mul ((ed_meas hn i).comp measurable_snd)
      exact (h.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sum_mul_sq_le_sq_mul_sq univ (ed hn z.1) (ed hn z.2)).trans
      ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (ed_bound hn z.1)).trans (ed_bound hn z.2))

theorem transverse_pair (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ) :
    let μ := innerLaw hn κ B r
    (n-1:ℕ) * (∫ z, transverseDot hn z ^ 2 ∂μ.prod μ) ≤ (1:ℝ) := by
  intro μ
  have : IsProbabilityMeasure μ := inner_prob hn hk B r
  have hi := transverse_int hn μ
  rw [integral_prod _ hi,← integral_const_mul]
  refine (integral_mono (hi.integral_prod_left.const_mul _) (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
  intro x
  exact transverse_second hn hk B r (ed hn x) (ed_bound hn x)
end GaussianComparison.Limit.Replica
