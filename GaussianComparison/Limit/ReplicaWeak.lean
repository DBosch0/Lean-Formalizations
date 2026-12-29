/- Weak convergence of the actual annealed conditional overlap measures. -/
import GaussianComparison.Limit.ReplicaOriginal
import GaussianComparison.Limit.ReplicaLaw
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica

private def rescaled (μ : Measure (ℝ × ℝ)) (h : μ.real Set.univ ≠ 0) :
    ProbabilityMeasure (ℝ × ℝ) :=
    ⟨(μ Set.univ)⁻¹ • μ,⟨by
      rw [smul_apply,smul_eq_mul]
      exact ENNReal.inv_mul_cancel (fun e => h (by simp [measureReal_def,e]))
        (fun e => h (by simp [measureReal_def,e]))⟩⟩

/-- A total convention for conditioning. The zero-mass branch is eventually
excluded by the collision theorem. -/
def normalizedPair (μ : Measure (ℝ × ℝ)) : ProbabilityMeasure (ℝ × ℝ) :=
  if h : μ.real Set.univ ≠ 0 then
    rescaled μ h
  else (Measure.dirac 0).toProbabilityMeasure

theorem normalized_integral (μ : Measure (ℝ × ℝ)) (h : μ.real Set.univ ≠ 0)
    (f : ℝ × ℝ → ℝ) :
    (∫ z, f z ∂(normalizedPair μ)) = (∫ z, f z ∂μ) / μ.real Set.univ := by
  rw [normalizedPair,dite_eq_left h]
  change (∫ z, f z ∂(μ Set.univ)⁻¹ • μ) = _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,measureReal_def,div_eq_mul_inv,mul_comm]

def conditionalLaw (γ β : ℝ) (n p : ℕ) :=
  normalizedPair (offMeasure β n p (Mcode γ p))

def twoAtoms (A B : ℝ) :=
  normalizedPair (Measure.dirac (A,B) + Measure.dirac (-A,-B))

theorem atoms_integral (A B : ℝ) (T : Test) :
    (∫ z, T.F z.1 z.2 ∂(twoAtoms A B : Measure (ℝ × ℝ))) = target T.F A B := by
  let μ := Measure.dirac (A,B) + Measure.dirac (-A,-B)
  have he : μ.real Set.univ = 2 := by
    unfold μ
    simp [measureReal_def,ENNReal.toReal_add]; norm_num
  rw [twoAtoms,normalized_integral μ (by rw [he]; norm_num),he]
  unfold μ
  rw [integral_add_measure (integrable_dirac _) (integrable_dirac _),
    integral_dirac,integral_dirac]
  all_goals simp
  rfl

theorem tests_weak {μ : ℕ → ProbabilityMeasure (ℝ × ℝ)} {ν : ProbabilityMeasure (ℝ × ℝ)}
    (h : ∀ T : Test, Tendsto (fun j => ∫ z, T.F z.1 z.2 ∂(μ j : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ z, T.F z.1 z.2 ∂(ν : Measure (ℝ × ℝ))))) : Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have hc : 0 ≤ C := (dist_nonneg.trans (hC 0 0))
  let D := C + |f 0| + (L:ℝ) + 1
  have hd : 0 < D := by unfold D; positivity
  have hu (x y : ℝ) : |f (x,y) / D| ≤ 1 := by
    rw [abs_div,abs_of_pos hd,div_le_one hd]
    have h' := hC (x,y) 0
    rw [Real.dist_eq] at h'
    unfold D
    linarith [abs_sub_abs_le_abs_sub (f (x,y)) (f 0),NNReal.coe_nonneg L]
  have hl (x y z w : ℝ) :
      |f (x,y)/D - f (z,w)/D| ≤ |x-z| + |y-w| := by
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have h' := hL.dist_le_mul (x,y) (z,w)
    simp only [Prod.dist_eq,Real.dist_eq] at h'
    rw [mul_comm]
    exact h'.trans (mul_le_mul (by unfold D; linarith [abs_nonneg (f 0)])
      (max_le (by linarith [abs_nonneg (y-w)]) (by linarith [abs_nonneg (x-z)]))
      (by positivity) hd.le)
  have ht := (h ⟨fun x y => f (x,y)/D,hl,hu⟩).mul_const D
  simpa only [Prod.mk.eta,integral_div,div_mul_cancel₀ _ hd.ne'] using ht

/-- Proposition 10.15 in Mathlib's topology of weak convergence. -/
theorem original_weak {α γ β : ℝ} {n p : ℕ → ℕ}
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p) (hg : EdgeGap α n p) (hi : EdgeStieltjes α n p) :
    Tendsto (fun j => conditionalLaw γ β (n j) (p j)) atTop
      (𝓝 (twoAtoms (A0star α γ) (B0star α γ))) := by
  apply tests_weak
  intro T
  rw [atoms_integral]
  obtain ⟨hd,h⟩ := original_pair T hα hγ hb hbelow hs hg hi
  have hk := (hier_opt hα hγ).2.2.2.1
  have ht := hd.const_sub 1
  rw [sub_sub_cancel] at ht
  apply h.congr'
  filter_upwards [ht.eventually (lt_mem_nhds (div_pos hk (hk.trans hb)))] with j hj
  have hm : (offMeasure β (n j) (p j) (Mcode γ (p j))).real Set.univ ≠ 0 := by
    rw [off_mass]; exact hj.ne'
  rw [conditionalLaw,normalized_integral _ hm,off_integral,off_mass]
end GaussianComparison.Limit.Replica
