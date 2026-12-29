import GaussianComparison.Attention.ShortcutDelayStrip
namespace GaussianComparison.Attention.Shortcut
open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
variable {v : ℝ≥0} {σ r : ℝ}

theorem normal_interval (m x : ℝ) (hs : 0 < σ) (hv : σ^2 ≤ (v:ℝ)) (hr : 0 ≤ r) :
    (gaussianReal m v).real (Icc (x-r) (x+r)) ≤ 2*r*σ⁻¹ := by
  have hp : 0 < (v:ℝ) := lt_of_lt_of_le (by positivity) hv
  have hv' : v ≠ 0 := by exact_mod_cast hp.ne'
  rw [Measure.real,gaussianReal_apply_eq_integral _ hv',ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  apply le_trans (setIntegral_mono_on (g := fun _ => σ⁻¹)
    (integrable_gaussianPDFReal m v).integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc ?_)
  · rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,show x+r-(x-r) = 2*r by ring,
      max_eq_left (by positivity)]
  intro z _
  rw [gaussianPDFReal_def]
  have he : exp (-(z-m)^2/(2*(v:ℝ))) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  apply (mul_le_of_le_one_right (by positivity : 0 ≤ (√(2*π*(v:ℝ)))⁻¹) he).trans
  exact inv_anti₀ hs (Real.le_sqrt_of_sq_le (hv.trans
    (le_mul_of_one_le_left hp.le (by linarith [Real.pi_gt_three]))))

theorem normal_square (m l : ℝ) (hs : 0 < σ) (hv : σ^2 ≤ (v:ℝ)) :
    SquareBound ((gaussianReal m v).prod (gaussianReal l v)) (4*σ⁻¹^2) := by
  intro S r hr hd
  rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,measureReal_empty]; positivity
  have hi : S ⊆ Icc (a.1-r) (a.1+r) ×ˢ Icc (a.2-r) (a.2+r) := by
    intro x hx
    have hh := hd x hx a ha
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le] at hh
    exact ⟨⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩,
      ⟨by linarith [hh.2.1],by linarith [hh.2.2]⟩⟩
  apply (measureReal_mono hi).trans
  rw [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  apply (mul_le_mul (normal_interval m a.1 hs hv hr) (normal_interval l a.2 hs hv hr)
    measureReal_nonneg (by positivity)).trans
  exact le_of_eq (by ring)


def flatCost (σ M : ℝ) := 40000*stripCost (4*σ⁻¹^2) M

theorem normal_flat (m l : ℝ) (hs : 0 < σ) (hv : σ^2 ≤ (v:ℝ))
    {x y B M h : ℝ} (hm : 1 ≤ M) (hh : 0 < h) (hb : 1 ≤ B)
    (hx : |x| ≤ B) (hy : |y| ≤ B) :
    ((gaussianReal m v).prod (gaussianReal l v)).real {z | teacherBox M z ∧ flatScores x y h z}
      ≤ flatCost σ M*exp (5*B^2)*h := by
  apply ((normal_square m l hs hv).flat (by positivity) hm hh hb hx hy).trans
  have he : B^2 ≤ exp (B^2) := by linarith [add_one_le_exp (B^2)]
  have hp : 0 < B := by linarith

  unfold flatCost
  rw [show -4*B^2 = -(4*B^2) by ring,exp_neg,
    show 5*B^2 = 4*B^2+B^2 by ring,exp_add]
  field_simp
  exact mul_le_mul_of_nonneg_left he (by unfold stripCost; positivity)

end
end GaussianComparison.Attention.Shortcut
