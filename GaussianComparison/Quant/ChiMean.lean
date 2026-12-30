import GaussianComparison.Limit.QRadial
import GaussianComparison.Quant.Chi

/-! Mean norm of a standard Gaussian vector. -/
namespace GaussianComparison.Quant.ChiMean
open MeasureTheory Real Set ProbabilityTheory GaussianComparison.Gauss
noncomputable section

private theorem radial (m : ℕ) (hm : 0 < m) :
    ∃ c : ℝ, ∀ f : ℝ → ℝ, (∫ z, f (Real.sqrt (Chi.stat z)) ∂gaussPi m) =
      c * ∫ t in Ioi (0:ℝ), t^(m-1) * (Real.exp (-(1/2)*t^2) * f t) := by
  let E := EuclideanSpace ℝ (Fin m)
  have : Nontrivial E := by
    have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    unfold E; infer_instance
  let C := (Real.sqrt (2*π))⁻¹ ^ m
  let μ : Measure E := volume
  refine ⟨C * (m * μ.real (Metric.ball 0 1)),?_⟩
  intro f
  have hpdf : gaussPi m = (volume : Measure (Fin m → ℝ)).withDensity
      (fun x => ∏ i, gaussianPDF 0 1 (x i)) :=
    GaussianComparison.Limit.gaussPi_var_withDensity _ (fun _ => one_ne_zero)
  rw [hpdf,integral_withDensity_eq_integral_toReal_smul]
  · have h (z : Fin m → ℝ) : (∏ i, gaussianPDF 0 1 (z i)).toReal =
        C * Real.exp (-(1/2)*Chi.stat z) := by
      simp only [ENNReal.toReal_prod,toReal_gaussianPDF,gaussianPDFReal,NNReal.coe_one,
        mul_one,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,← Real.exp_sum,C,Chi.stat,Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h,smul_eq_mul,mul_assoc C]
    rw [integral_const_mul,← (PiLp.volume_preserving_ofLp (Fin m)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding]
    have he (z : E) : Chi.stat z.ofLp = ‖z‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Chi.stat]
    simp_rw [he,Real.sqrt_sq (norm_nonneg _)]
    have e := integral_fun_norm_addHaar μ (fun t => Real.exp (-(1/2)*t^2) * f t)
    simp only [E,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,nsmul_eq_mul] at e
    rw [e]; ring
  · fun_prop
  · exact ae_of_all _ fun z => ENNReal.prod_lt_top fun i _ => gaussianPDF_lt_top

def mean (m : ℕ) := ∫ z, Real.sqrt (Chi.stat z) ∂gaussPi m

private def radialMoment (m : ℕ) :=
  ∫ t in Ioi (0:ℝ), t^m * Real.exp (-(1/2)*t^2)

private theorem moment (m : ℕ) : radialMoment m =
    (1/2:ℝ)^(-((m:ℝ)+1)/(2:ℝ)) * (1/2) * Real.Gamma (((m:ℝ)+1)/2) := by
  simpa [radialMoment,Real.rpow_natCast] using
    (integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
      (by have : 0 ≤ (m:ℝ) := (by positivity); linarith : (-1:ℝ) < m)
      (by norm_num : (0:ℝ) < 1/2))

theorem formula {m : ℕ} (hm : 0 < m) :
    mean m = Real.sqrt 2 * Real.Gamma (((m:ℝ)+1)/2) / Real.Gamma ((m:ℝ)/2) := by
  obtain ⟨c,h⟩ := radial m hm
  have h0 : 1 = c * radialMoment (m-1) := by
    simpa [radialMoment] using h (fun _ => 1)
  have h1 : mean m = c * radialMoment m := by
    rw [mean,h (fun t => t)]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change x^(m-1)*(Real.exp (-(1/2)*x^2)*x) = x^m * Real.exp _
    rw [mul_comm (Real.exp _) x,← mul_assoc,← pow_succ,Nat.sub_add_cancel hm]
  rw [moment,Nat.cast_sub hm,Nat.cast_one,sub_add_cancel] at h0
  have hg := Real.Gamma_pos_of_pos (show 0 < (m:ℝ)/2 by positivity)
  rw [h1,moment,show -((m:ℝ)+1)/2 = -(m:ℝ)/2 + (-(1:ℝ)/2) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<1/2)]
  have he : (1/2:ℝ)^(-(1:ℝ)/2) = Real.sqrt 2 := by
    rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_eq_rpow]
    congr 1; ring
  rw [he,eq_div_iff hg.ne']
  linear_combination -Real.sqrt 2 * Real.Gamma (((m:ℝ)+1)/2) * h0

theorem product {m : ℕ} (hm : 0 < m) : mean m * mean (m+1) = m := by
  have h := Real.Gamma_pos_of_pos (show 0 < (m:ℝ)/2 by positivity)
  have g := Real.Gamma_pos_of_pos (show 0 < ((m:ℝ)+1)/2 by positivity)
  rw [formula hm,formula (Nat.succ_pos m),Nat.cast_succ,
    show ((m:ℝ)+1+1)/2 = m/2+1 by ring,Real.Gamma_add_one (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonneg (m : ℕ) : 0 ≤ mean m := integral_nonneg fun _ => Real.sqrt_nonneg _

theorem square (m : ℕ) : mean m ^ 2 ≤ m := by
  let f := fun z : Fin m → ℝ => Real.sqrt (Chi.stat z)
  by_cases h : mean m = 0
  · rw [h]; simp
  have hi : Integrable f (gaussPi m) := .of_integral_ne_zero h
  have e := integral_mono ((hi.const_mul (2*mean m))) ((Chi.mean m).1.add
    (integrable_const (mean m ^ 2))) (show (fun x => 2*mean m*f x) ≤
      (fun x => Chi.stat x) + (fun _ => mean m ^ 2) from fun x => by
        have hs : (f x)^2 = Chi.stat x := Real.sq_sqrt
          (Finset.sum_nonneg fun i _ => sq_nonneg _)
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (f x - mean m)])
  simp only [Pi.add_apply] at e
  rw [integral_const_mul,integral_add (Chi.mean m).1 (integrable_const _),
    (Chi.mean m).2,integral_const,probReal_univ,one_smul] at e
  change 2*mean m * mean m ≤ (m:ℝ) + mean m ^ 2 at e
  linarith

private theorem descend {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c)
    (h : mean m ^ 2 ≤ c * (m-1/2:ℝ)) :
    mean (m+2) ^ 2 ≤ c * ((m+2:ℕ)-1/2:ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (m:ℝ) * mean (m+2) = ((m:ℝ)+1) * mean m := by
    have h1 := product hm
    have h2 := product (Nat.succ_pos m)
    rw [Nat.cast_succ] at h2
    linear_combination mean m * h2 - mean (m+2) * h1
  rw [Nat.cast_add,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← mul_pow,he,mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg ((m:ℝ)+1))).trans (by nlinarith)

theorem lower {m : ℕ} (hm : 0 < m) : (m:ℝ)-1/2 ≤ mean m ^ 2 := by
  by_contra! h
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let c := mean m ^ 2 / ((m:ℝ)-1/2)
  have hd : 0 < (m:ℝ)-1/2 := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c < 1 := (div_lt_one hd).mpr h
  have step (i : ℕ) : mean (m+2*i)^2 ≤ c * ((m+2*i:ℕ)-1/2:ℝ) := by
    induction i with
    | zero => simpa [c] using (div_mul_cancel₀ (mean m^2) hd.ne').symm.le
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact descend (by omega) hc ih
  obtain ⟨i,hi⟩ := exists_nat_gt (1/(1-c))
  let k := m+2*i
  have hk : 0 < k := by unfold k; omega
  have hk' : 1 < k * (1-c) := by
    apply ((div_lt_iff₀ (by linarith : 0 < 1-c)).mp hi).trans_le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ k by unfold k; omega)) (by linarith)
  have hu : mean k ^ 2 ≤ c * k := (step i).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by norm_num)) hc)
  have hx := mul_le_mul hu (square (k+1)) (sq_nonneg _) (by positivity)
  rw [← mul_pow,product hk,Nat.cast_add k 1,Nat.cast_one] at hx
  nlinarith [mul_lt_mul_of_pos_right hc' (by positivity : 0 < (k:ℝ)),mul_lt_mul_of_pos_left hk' (by positivity : 0 < (k:ℝ))]

theorem upper (p : ℕ) : mean p ≤ Real.sqrt p :=
  (Real.le_sqrt (nonneg p) (Nat.cast_nonneg p)).mpr (square p)

/-- In the nontrivial lower-tail regime the two dimensions differ by at least two. -/
theorem gap {n p : ℕ} (hp : 0 < p) (hn : p+2 ≤ n) :
    Real.sqrt n - Real.sqrt p ≤ mean n - mean p := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h2 : (p:ℝ)+2 ≤ n := by exact_mod_cast hn
  have h3 := Real.sq_sqrt (Nat.cast_nonneg p)
  have h4 := Real.sq_sqrt (Nat.cast_nonneg n)
  have h5 := lower (show 0 < n by omega)
  have h6 : (p:ℝ)+1/2 ≤ mean (p+1)^2 := by
    have hh := lower (Nat.succ_pos p)
    rw [Nat.cast_succ] at hh
    linarith
  have h7 : mean p ^ 2 * ((p:ℝ)+1/2) ≤ (p:ℝ)^2 := by
    simpa only [← mul_pow,product hp] using mul_le_mul_of_nonneg_left h6 (sq_nonneg (mean p))
  have b : (p:ℝ)+1/2 ≤ Real.sqrt p * mean n := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (nonneg _))
    rw [mul_pow,h3]
    nlinarith [mul_le_mul_of_nonneg_left (show (p:ℝ)+3/2 ≤ mean n ^ 2 by linarith)
      (Nat.cast_nonneg p)]
  have e : Real.sqrt p ≤ 4*((p:ℝ)+1/2)*(Real.sqrt p - mean p) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (show 0 < (p:ℝ) by positivity))
    have h := mul_nonneg (by positivity : 0 ≤ (p:ℝ)+1/2) (sq_nonneg (Real.sqrt p - mean p))
    rw [← pow_two,h3]
    nlinarith [congrArg (fun x => x*((p:ℝ)+1/2)) h3]
  have a : 1 ≤ 4 * mean n * (Real.sqrt p - mean p) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (show 0 < (p:ℝ) by positivity))
    nlinarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (upper p))]
  have hpos : 0 < mean n := by nlinarith [nonneg n]
  have e' : 4 * mean n * (Real.sqrt n - mean n) ≤ 1 := by
    nlinarith [sq_nonneg (Real.sqrt n - mean n)]
  have := le_of_mul_le_mul_left (e'.trans a) (by positivity : 0 < 4 * mean n)
  linarith

end
end GaussianComparison.Quant.ChiMean
