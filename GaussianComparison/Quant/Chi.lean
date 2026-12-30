import GaussianComparison.Gaussian.GedgeLimit
import GaussianComparison.Quant.GaussianTail

/-! Chi-square facts used by the finite calibration and selection results. -/
namespace GaussianComparison.Quant.Chi
open MeasureTheory Real Set GaussianComparison.Gauss
noncomputable section

def stat {m : ℕ} (z : Fin m → ℝ) := ∑ i, z i^2

private theorem transform {v : ℝ} (hv : 0 ≤ v) :
    ∫ t : ℝ in Ioi 1, exp ((1-t)/2*v) = 2*v⁻¹ := by
  rcases hv.eq_or_lt with h|h
  · simp [← h, measureReal_def,Real.volume_Ioi]
  have he (t : ℝ) : exp ((1-t)/2*v) = exp (v/2) * exp ((-v/2)*t) := by
    rw [← exp_add]; congr 1; ring
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith),mul_one,show -v/2 = -(v/2) by ring,
    Real.exp_neg]
  field_simp

theorem reciprocal (m : ℕ) (hm : 2 < m) :
    Integrable (fun z => (stat z)⁻¹) (gaussPi m) ∧
      (∫ z, (stat z)⁻¹ ∂gaussPi m) = 1/((m:ℝ)-2) := by
  have h : 2 < (m : ℝ) := by exact_mod_cast hm
  let F := fun z : ℝ × (Fin m → ℝ) => exp ((1-z.1)/2*stat z.2)
  let μ := volume.restrict (Ioi (1 : ℝ))
  have eq : (fun t => ∫ z, F (t,z) ∂gaussPi m) =ᵐ[μ] fun t => t ^ (-(m : ℝ)/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    have ht' : 0 < t := by linarith
    simp only [F,stat]
    rw [integral_exp_sum_sq_gaussPi m (by linarith : (1-t)/2 < 1/2),show 1-2*((1-t)/2) = t by ring]
    rw [Real.sqrt_eq_rpow,inv_pow,← Real.rpow_mul_natCast ht'.le,← Real.rpow_neg ht'.le]
    congr 1
    ring
  have hF : Integrable F (μ.prod (gaussPi m)) := by
    have meas : AEStronglyMeasurable F (μ.prod (gaussPi m)) := by unfold F stat; fun_prop
    rw [integrable_prod_iff meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 1 < t at ht
      exact integrable_exp_sum_sq_gaussPi m (by linarith : (1-t)/2 < 1/2)
    · have hpow : Integrable (fun t : ℝ => t ^ (-(m:ℝ)/2)) μ := (integrableOn_Ioi_rpow_of_lt (show -(m:ℝ)/2 < -1 by linarith)
        (show (0:ℝ) < 1 by norm_num))
      refine hpow.congr ?_
      filter_upwards [eq] with t ht
      simpa [F,Real.norm_eq_abs] using ht.symm
  have ht (z : Fin m → ℝ) : ∫ t, F (t,z) ∂μ = 2*(stat z)⁻¹ :=
    transform (v := stat z) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hi := hF.integral_prod_right
  simp_rw [ht] at hi
  have hi' : Integrable (fun z => (stat z)⁻¹) (gaussPi m) := by
    simpa only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul] using hi.const_mul (2:ℝ)⁻¹
  refine ⟨hi',?_⟩
  have he := integral_prod_symm F hF
  rw [integral_prod _ hF, integral_congr_ae eq] at he
  simp_rw [ht] at he
  unfold μ at he
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(m:ℝ)/2 < -1) zero_lt_one,one_rpow] at he
  have hd : (m:ℝ)-2 ≠ 0 := by linarith
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← he, show -(m:ℝ)/2+1 = -((m:ℝ)-2)/2 by ring]
  field_simp

theorem mean (m : ℕ) :
    Integrable stat (gaussPi m) ∧ (∫ z, stat z ∂gaussPi m) = m := by
  have hi (i : Fin m) : Integrable (fun z => z i ^ 2) (gaussPi m) :=
    .of_integral_ne_zero (by rw [integral_coord_sq]; norm_num)
  unfold stat
  exact ⟨integrable_finsetSum _ (fun i _ => hi i), by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp [integral_coord_sq]⟩

theorem tail {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (gaussPi m).real {z | m*u < |stat z - m|} ≤ 2*exp (-(m*u^2/8)) := by
  let t : ℝ := m*u^2/8
  have ht : 0 < t := by unfold t; positivity
  have a (s : ℝ) (hs : |s| = 1) :=
    Tail.weighted (fun _ : Fin m => s) ht (sqrt_nonneg (m:ℝ))
      (by rw [sq_sqrt (by positivity)]; simp [← sq_abs s,hs]) zero_le_one (fun _ => hs.le)
  have h : 2*√(m:ℝ)*√t + 2*1*t ≤ m*u := by
    have h1 : 2*√(m:ℝ)*√t ≤ 3/4*m*u := by
      rw [mul_assoc, ← sqrt_mul (by positivity)]
      have e := sq_sqrt (show 0 ≤ (m:ℝ)*t by positivity)
      unfold t at *
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [sq_nonneg ((m:ℝ)*u), show 0 ≤ (m:ℝ)*u by positivity]
    unfold t at *
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)*u by positivity) (sub_nonneg.mpr hu'.le)]
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (a 1 (by simp)) (a (-1) (by simp))))
  intro z hz
  change (m:ℝ)*u < |stat z - m| at hz
  simp only [mem_union, mem_ofPred_eq, Tail.centred, one_mul, neg_one_mul,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_one] at h
  exact lt_abs.mp (h.trans_lt hz)

end
end GaussianComparison.Quant.Chi
