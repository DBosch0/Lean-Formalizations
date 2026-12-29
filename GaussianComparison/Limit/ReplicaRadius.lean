/- Paper III. Radial integration for bounded functions of a direction. -/
import GaussianComparison.Limit.ReplicaEnsemble

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica

variable {p : ℕ}

def rad (z : Fin p → ℝ) := ∑ i, z i ^ 2
theorem rad_nn (z : Fin p → ℝ) : 0 ≤ rad z := sum_nonneg fun _ _ => sq_nonneg _
theorem rad_int (p : ℕ) : Integrable rad (gaussPi p) := by
  unfold rad
  exact integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval (fun _ : Fin p => gaussianReal (0:ℝ) 1) i).integrable_comp_of_integrable
      integrable_sq_gauss

private theorem radial_tilt {F : (Fin p → ℝ) → ℝ} (hf : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hs : ∀ c : ℝ, 0 < c → ∀ z, F (fun i => c * z i) = F z) {t : ℝ} (ht : 0 < t) :
    (∫ z, F z * exp (-(t * rad z)) ∂gaussPi p) =
      ((1+2*t)^(-(1/2:ℝ)))^p * ∫ z, F z ∂gaussPi p := by
  have hk : ∀ _ : Fin p, 0 < 1+2*t := fun _ => by positivity
  have h := tilt_lintegral hk hf.ennreal_ofReal
  rw [tiltPi_eq_map hk,lintegral_map hf.ennreal_ofReal (by fun_prop)] at h
  have he (z : Fin p → ℝ) : -(∑ j, (1+2*t-1)*z j^2)/2 = -(t*rad z) := by
    rw [← mul_sum,rad]; ring
  simp only [he,hs _ (by positivity : 0 < (√(1+2*t))⁻¹),prod_const,card_univ,Fintype.card_fin] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => mul_nonneg (hn z) (exp_pos _).le)
    (by unfold rad; fun_prop), integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_mul (hn _)]
  rw [h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

/-- The polar identity, proved by differentiating a common-precision tilt.
It is valid even when the directional test depends on all competitors. -/
theorem radial_mean {F : (Fin p → ℝ) → ℝ} (hf : Measurable F) (hb : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (hs : ∀ c : ℝ, 0 < c → ∀ z, F (fun i => c * z i) = F z) :
    (∫ z, rad z * F z ∂gaussPi p) = (p:ℝ) * ∫ z, F z ∂gaussPi p := by
  let G := fun (t : ℝ) (z : Fin p → ℝ) => t⁻¹ * (F z * exp (-(t * rad z)) - F z)
  have hr : Measurable (rad (p := p)) := by unfold rad; fun_prop
  have hh : Tendsto (fun t => ∫ z, G t z ∂gaussPi p) (𝓝[>] 0)
      (𝓝 (∫ z, -(rad z * F z) ∂gaussPi p)) := by
    refine tendsto_integral_filter_of_dominated_convergence rad
      (Eventually.of_forall fun t => by unfold G; fun_prop) ?_ (rad_int p) ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards with z
      have hz := rad_nn z
      have h1 := (hb z).1
      have h2 := (hb z).2
      have h3 : exp (-(t*rad z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      unfold G
      rw [norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < t⁻¹),
        ← div_eq_inv_mul, div_le_iff₀ ht,abs_le]
      have h4 := Real.add_one_le_exp (-(t*rad z))
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h4 h1,
          mul_le_of_le_one_left (mul_nonneg ht.le hz) h2]
      · nlinarith
    · filter_upwards with z
      have hx := (((hasDerivAt_id' (0:ℝ)).mul_const (rad z)).neg.exp).const_mul (F z)
      have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hx).mono_left (nhdsGT_le_nhdsNE 0)
      simpa [G,smul_eq_mul,mul_comm] using hd
  let H := fun t : ℝ => ((1+2*t)^(-(1/2:ℝ)))^p
  have hd : HasDerivAt H (-(p:ℝ)) 0 := by
    have d := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add 1).rpow_const
      (p := -(1/2:ℝ)) (Or.inl (by norm_num))).pow p
    convert d using 1
    norm_num
  have h' := (((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).mul_const
    (∫ z, F z ∂gaussPi p))
  have he : Tendsto (fun t => ∫ z, G t z ∂gaussPi p) (𝓝[>] 0)
      (𝓝 (-(p:ℝ) * ∫ z, F z ∂gaussPi p)) := by
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hi : Integrable F (gaussPi p) := (integrable_const (1:ℝ)).mono'
      hf.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [norm_eq_abs,abs_of_nonneg (hb z).1]; exact (hb z).2)
    have hj : Integrable (fun z => F z * exp (-(t*rad z))) (gaussPi p) :=
      hi.mul_bdd (by fun_prop) (c := 1) (ae_of_all _ fun z => by
        rw [norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]; nlinarith [rad_nn z])
    unfold G
    rw [integral_const_mul, integral_sub hj hi,radial_tilt hf (fun z => (hb z).1) hs ht]
    simp only [H,smul_eq_mul,zero_add,mul_zero,add_zero,one_rpow,one_pow]
    ring
  have h := tendsto_nhds_unique hh he
  rwa [integral_neg,neg_mul,neg_inj] at h

end GaussianComparison.Limit.Replica
