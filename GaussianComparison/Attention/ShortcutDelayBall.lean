import GaussianComparison.Attention.ShortcutResidualNorm
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module GaussianComparison.Gauss Metric
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A N : ℝ}

theorem gaussian_quad_tail (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {l : ℝ} (hl : l < 1/2) (z : ℝ) :
    (stdGaussian E).real {x | z ≤ l*‖x‖^2} ≤ (√(1-2*l))⁻¹ ^ (finrank ℝ E) / exp z := by
  let d := finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hp : MeasurePreserving (fun x : Fin d → ℝ => ∑ i, x i • b i) (gaussPi d)
      (stdGaussian E) := ⟨by fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hs : MeasurableSet {x : E | z ≤ l*‖x‖^2} := measurableSet_le measurable_const (by fun_prop)
  rw [Measure.real,← hp.measure_preimage hs.nullMeasurableSet]
  have hn (x : Fin d → ℝ) : ‖∑ j, x j • b j‖^2 = ∑ j, x j^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    simp [inner_sum,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal,sq]
  simp only [Set.preimage,Set.mem_ofPred_eq,hn]
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => (exp_pos _).le))
    (integrable_exp_sum_sq_gaussPi d hl) (exp z)
  rw [integral_exp_sum_sq_gaussPi d hl] at h
  rw [le_div_iff₀ (exp_pos _),mul_comm]
  simpa only [exp_le_exp,Measure.real] using h

theorem gaussian_small_norm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 0 ≤ N) (A : ℝ) :
    (stdGaussian E).real {x | ‖x‖ ≤ exp (-A)*√N} ≤ exp (N-A*finrank ℝ E) := by
  have he : 0 < exp A := exp_pos _
  apply le_trans (b := (√(1-2*(-(exp A)^2)))⁻¹ ^ (finrank ℝ E) / exp (-N))
  · apply le_trans _ (gaussian_quad_tail E (by nlinarith : -(exp A)^2 < 1/2) (-N))
    refine measureReal_mono ?_
    intro x hx
    change ‖x‖ ≤ exp (-A)*√N at hx
    have hi : exp A*‖x‖ ≤ √N := by
      simpa [← mul_assoc,← exp_add] using mul_le_mul_of_nonneg_left hx he.le
    have hh := pow_le_pow_left₀ (by positivity) hi 2
    rw [sq_sqrt hn] at hh
    change -N ≤ _
    linarith
  · have hi : exp A ≤ √(1-2*(-(exp A)^2)) := Real.le_sqrt_of_sq_le (by nlinarith)
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ he hi) _) (exp_pos _).le)
    rw [← exp_neg,← Real.exp_natCast_mul,← exp_sub]
    exact le_of_eq (by congr 1; ring)


theorem project_normal (S : Submodule ℝ E) :
    MeasurePreserving S.orthogonalProjectionOnto (stdGaussian E) (stdGaussian S) := by
  refine ⟨by fun_prop,Measure.ext_of_charFun ?_⟩
  funext w
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← charFun_apply,charFun_stdGaussian,charFun_stdGaussian]
  rfl


theorem gaussian_diameter {S : Set E} (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ exp (-A)*√N) :
    (stdGaussian E).real S ≤ exp (N-A*((finrank ℝ E:ℝ)-1)) := by
  rcases S.eq_empty_or_nonempty with he|⟨a,ha'⟩
  · simp [he]; positivity
  let K := (Submodule.span ℝ ({a} : Set E))ᗮ
  have hk : (finrank ℝ E:ℝ)-1 ≤ finrank ℝ K := by
    have hh := (Submodule.span ℝ ({a} : Set E)).finrank_add_finrank_orthogonal
    have hi := finrank_span_le_card (R := ℝ) ({a} : Set E)
    simp at hi
    rw [sub_le_iff_le_add]
    change _ ≤ (finrank ℝ (Submodule.span ℝ ({a} : Set E))ᗮ:ℝ)+1
    exact_mod_cast (show finrank ℝ E ≤ finrank ℝ (Submodule.span ℝ ({a} : Set E))ᗮ+1 by omega)
  have ht := gaussian_small_norm K hn A
  rw [Measure.real,← (project_normal K).measure_preimage
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet] at ht
  refine le_trans (measureReal_mono ?_) (ht.trans (exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hk ha) N)))
  intro x hx
  change ‖K.orthogonalProjectionOnto x‖ ≤ _
  have hi := K.orthogonalProjectionOnto.le_opNorm (x-a)
  rw [map_sub,show K.orthogonalProjectionOnto a = 0 from
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero a,sub_zero] at hi
  exact hi.trans ((mul_le_of_le_one_left (norm_nonneg _) K.orthogonalProjectionOnto_norm_le).trans
    (hs x hx a ha'))


theorem gaussian_large_norm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : (finrank ℝ E:ℝ) ≤ N) :
    (stdGaussian E).real {x | 8*√N < ‖x‖} ≤ exp (-15*N) := by
  have hn' : 0 ≤ N := (Nat.cast_nonneg _).trans hn
  refine le_trans ?_ ((gaussian_quad_tail E (by norm_num : (1:ℝ)/4 < 1/2) (16*N)).trans
    (le_trans (b := exp 1 ^ (finrank ℝ E) / exp (16*N)) ?_ ?_))
  · refine measureReal_mono ?_
    intro x hx
    change 8*√N < ‖x‖ at hx
    have hi := pow_le_pow_left₀ (by positivity) hx.le 2
    rw [mul_pow,sq_sqrt hn'] at hi
    change 16*N ≤ _
    linarith
  · apply div_le_div_of_nonneg_right _ (exp_pos _).le
    apply pow_le_pow_left₀ (by positivity)
    have hi : 1/2 ≤ √(1-2*(1/4:ℝ)) := Real.le_sqrt_of_sq_le (by norm_num)
    exact (inv_anti₀ (by norm_num) hi).trans (by linarith [add_one_le_exp (1:ℝ)])
  · rw [← exp_natCast_mul,← exp_sub,exp_le_exp]
    linarith

end
end GaussianComparison.Attention.Shortcut
