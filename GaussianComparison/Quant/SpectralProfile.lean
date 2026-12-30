import GaussianComparison.Quant.ProfileLimit

namespace GaussianComparison.Quant.SpectralProfile
open MeasureTheory Profile ProfileSpace BlockData Filter Topology
noncomputable section
variable {a h v : ℝ}
abbrev Law (a h : ℝ) := ProbabilityMeasure (Set.Icc a h)

def eigen (A : Data a h v) (i : A.P) : Set.Icc a h := ⟨A.l i,A.low i,A.high i⟩

def empirical (A : Data a h v) : Law a h :=
  ⟨(Fintype.card A.P : ENNReal)⁻¹ • ∑ i, Measure.dirac (eigen A i), by
    constructor
    have hn : (Fintype.card A.P : ENNReal) ≠ 0 := by positivity
    simp [ENNReal.inv_mul_cancel hn]⟩

def moment (j : ℕ) (μ : Law a h) := ∫ x, (x:ℝ)^j ∂(μ : Measure (Set.Icc a h))

theorem empirical_moment (A : Data a h v) (j : ℕ) :
    moment j (empirical A) = spec A.l (fun y => y^j) := by
  unfold moment empirical
  simp only [ProbabilityMeasure.coe_mk,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul]
  rw [integral_finsetSum_measure (μ:=fun i => Measure.dirac (eigen A i)) (f:=fun x : Set.Icc a h => (x:ℝ)^j) (fun i _ => integrable_dirac (by simp)),spec,avg,div_eq_inv_mul]
  simp [eigen]

theorem continuous_moment (j : ℕ) : Continuous (moment (a:=a) (h:=h) j) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun x => (x:ℝ)^j,by fun_prop⟩ : C(Set.Icc a h,ℝ))

theorem polynomial (p : Polynomial ℝ) (μ : Law a h) :
    (∫ x, p.eval (x:ℝ) ∂(μ : Measure (Set.Icc a h))) =
      ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * moment i μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum]
  · simp only [moment,integral_const_mul]
  intro i _
  exact (show Continuous (fun x : Set.Icc a h => p.coeff i*(x:ℝ)^i) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem weak {μ : Law a h} {M : ℕ → Law a h}
    (hm : ∀ i, Tendsto (fun n => moment i (M n)) atTop (𝓝 (moment i μ))) :
    Tendsto M atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap a h f.toContinuousMap (ε/3) (by positivity)
  let I := fun (ν : Law a h) => ∫ x, f x ∂(ν : Measure (Set.Icc a h))
  let P := fun (ν : Law a h) => ∫ x, p.eval (x:ℝ) ∂(ν : Measure (Set.Icc a h))
  have hb (ν : Law a h) : dist (P ν) (I ν) ≤ ε/3 := by
    have hi : Integrable (fun x : Set.Icc a h => p.eval (x:ℝ)) (ν : Measure _) :=
      (by fun_prop : Continuous (fun x : Set.Icc a h => p.eval (x:ℝ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hj : Integrable f (ν : Measure _) := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    unfold P I
    rw [dist_eq_norm,← integral_sub hi hj]
    apply (norm_integral_le_of_norm_le (integrable_const (ε/3)) ?_).trans
    · simp
    filter_upwards with x
    exact ((ContinuousMap.norm_lt_iff _ (by positivity)).mp hp x).le
  have ht : Tendsto (fun n => P (M n)) atTop (𝓝 (P μ)) := by
    unfold P
    simp_rw [polynomial]
    exact tendsto_finsetSum _ fun i _ => (hm i).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with n hn
  change dist (I (M n)) (I μ) < ε
  linarith [hb (M n),hb μ,dist_triangle (I (M n)) (P (M n)) (P μ),
    dist_triangle (I (M n)) (P μ) (I μ),dist_comm (I (M n)) (P (M n))]
theorem limit {A : ℕ → Data a h v} {x : space a h v}
    (ht : Tendsto (point ∘ A) atTop (𝓝 x)) :
    ∃ μ : Law a h, Tendsto (empirical ∘ A) atTop (𝓝 μ) ∧
      (∀ j, moment j μ = x.val (.inl j)) ∧ v ≤ moment 2 μ - (moment 1 μ)^2 := by
  have hm (j : ℕ) : Tendsto (fun n => moment j (empirical (A n))) atTop (𝓝 (x.val (.inl j))) := by
    simp_rw [empirical_moment]
    exact ProfileLimit.at_index ht (.inl j)
  obtain ⟨μ,u,hu,hμ⟩ := CompactSpace.tendsto_subseq (empirical ∘ A)
  have he (j) : moment j μ = x.val (.inl j) :=
    tendsto_nhds_unique ((continuous_moment j).continuousAt.tendsto.comp hμ)
      ((hm j).comp hu.tendsto_atTop)
  refine ⟨μ,weak (fun j => by rw [he]; exact hm j),he,?_⟩
  rw [he,he]
  apply ge_of_tendsto ((hm 2).sub ((hm 1).pow 2))
  filter_upwards with n
  simp only [empirical_moment,pow_one]
  exact (A n).var

end
end GaussianComparison.Quant.SpectralProfile
