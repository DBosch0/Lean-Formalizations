/-
Paper IV, `prop:linub`: the Marchenko–Pastur integrals in closed form.

**Status: proved.** With `u = 𝗆₁(c)` (`γ = N`-ratio): `0 < u < 1`, `u² < γ`, `κ_Q(c) = 1/(γ − u²)` and
`κ_s(c) = (1 − u)²/(γ − u²)`. The only input is the Marchenko–Pastur equation for the Stieltjes transform.
-/
import GaussianComparison.Attention.Upper
import GaussianComparison.Ridge.MPDensity

open Finset Real MeasureTheory Filter Topology
open scoped NNReal

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Ridge GaussianComparison.Stieltjes

lemma mpRatio_dens {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    (if (1 - √γ) ^ 2 < x ∧ x < (1 + √γ) ^ 2 then √(((1 + √γ) ^ 2 - x) * (x - (1 - √γ) ^ 2)) / (2 * π * γ * x) else 0) =
      γ⁻¹ * mpDensity (1 / γ) (γ⁻¹ * x) := by
  have hs : 0 < √γ := Real.sqrt_pos.2 hγ
  have hss : √γ * √γ = γ := Real.mul_self_sqrt hγ.le
  have h1 : √(1 / γ) = (√γ)⁻¹ := by rw [one_div, Real.sqrt_inv]
  have hm : lamMinus (1 / γ) = γ⁻¹ * (1 - √γ) ^ 2 := by
    unfold lamMinus; rw [h1]; nth_rw 2 [← hss]; field_simp
  have hp : lamPlus (1 / γ) = γ⁻¹ * (1 + √γ) ^ 2 := by
    unfold lamPlus; rw [h1]; nth_rw 2 [← hss]; field_simp
  have hi : 0 < γ⁻¹ := inv_pos.2 hγ
  unfold mpDensity
  rw [hm, hp]
  have hiff : (1 - √γ) ^ 2 < x ∧ x < (1 + √γ) ^ 2 ↔ γ⁻¹ * x ∈ Set.Ioo (γ⁻¹ * (1 - √γ) ^ 2) (γ⁻¹ * (1 + √γ) ^ 2) := by
    rw [Set.mem_Ioo, mul_lt_mul_iff_right₀ hi, mul_lt_mul_iff_right₀ hi]
  by_cases h : (1 - √γ) ^ 2 < x ∧ x < (1 + √γ) ^ 2
  · rw [if_pos h, if_pos (hiff.1 h)]
    have e : (γ⁻¹ * (1 + √γ) ^ 2 - γ⁻¹ * x) * (γ⁻¹ * x - γ⁻¹ * (1 - √γ) ^ 2) = (γ⁻¹) ^ 2 * (((1 + √γ) ^ 2 - x) * (x - (1 - √γ) ^ 2)) := by ring
    rw [e, Real.sqrt_mul (sq_nonneg γ⁻¹), Real.sqrt_sq hi.le]
    have hx : 0 < x := lt_of_le_of_lt (sq_nonneg _) h.1
    field_simp
  · rw [if_neg h, if_neg fun h' => h (hiff.2 h'), mul_zero]

/-- `μ_γ` is the image under `t ↦ γt` of the Marchenko–Pastur law of `prop:mp` with parameter `1/γ`. -/
lemma mpRatio_eq {γ : ℝ} (hγ : 0 < γ) : mpRatio γ = (mpMeasure (1 / γ)).map fun l : ℝ≥0 => γ * (l : ℝ) := by
  have hi : 0 < γ⁻¹ := inv_pos.2 hγ
  have hf : Measurable fun l : ℝ≥0 => γ * (l : ℝ) := by fun_prop
  have hg : Measurable fun t : ℝ => γ * t := by fun_prop
  unfold mpRatio mpMeasure
  rw [Measure.map_add _ _ hf, Measure.map_smul, Measure.map_dirac' hf, Measure.map_map hf (by fun_prop), add_comm, NNReal.coe_zero, mul_zero, max_comm]
  case hf => exact hf.aemeasurable
  congr 1
  have h0 : ∀ᵐ t ∂mpBulkReal (1 / γ), 0 ≤ t := by
    unfold mpBulkReal
    rw [ae_withDensity_iff (measurable_mpDensity _).ennreal_ofReal]
    refine ae_of_all _ fun t ht => ?_
    by_contra h
    refine ht ?_
    have : t ∉ Set.Ioo (lamMinus (1 / γ)) (lamPlus (1 / γ)) := fun h' => h ((lamMinus_nonneg _).trans h'.1.le)
    rw [mpDensity, if_neg this, ENNReal.ofReal_zero]
  have h2 : (mpBulkReal (1 / γ)).map ((fun l : ℝ≥0 => γ * (l : ℝ)) ∘ Real.toNNReal) = (mpBulkReal (1 / γ)).map fun t => γ * t :=
    Measure.map_congr (by filter_upwards [h0] with t ht; simp [Real.coe_toNNReal t ht])
  rw [h2]
  ext S hS
  rw [Measure.map_apply hg hS, mpBulkReal, withDensity_apply _ hS, withDensity_apply _ (hg hS), ← lintegral_indicator hS, ← lintegral_indicator (hg hS)]
  have hv := Real.map_volume_mul_left hi.ne'
  have h3 : ∀ x, S.indicator (fun x => ENNReal.ofReal (if (1 - √γ) ^ 2 < x ∧ x < (1 + √γ) ^ 2 then √(((1 + √γ) ^ 2 - x) * (x - (1 - √γ) ^ 2)) / (2 * π * γ * x) else 0)) x =
      ENNReal.ofReal γ⁻¹ * ((fun t => γ * t) ⁻¹' S).indicator (fun t => ENNReal.ofReal (mpDensity (1 / γ) t)) (γ⁻¹ * x) := fun x => by
    have e : γ * (γ⁻¹ * x) = x := by field_simp
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by rw [Set.mem_preimage, e]; exact hx), mpRatio_dens hγ, ENNReal.ofReal_mul hi.le]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by rw [Set.mem_preimage, e]; exact hx), mul_zero]
  simp_rw [h3]
  have hF : Measurable (((fun t => γ * t) ⁻¹' S).indicator (fun t => ENNReal.ofReal (mpDensity (1 / γ) t))) :=
    (measurable_mpDensity _).ennreal_ofReal.indicator (hg hS)
  have hmu : Measurable fun x : ℝ => γ⁻¹ * x := by fun_prop
  rw [lintegral_const_mul (ENNReal.ofReal γ⁻¹) (f := fun a => ((fun t => γ * t) ⁻¹' S).indicator (fun t => ENNReal.ofReal (mpDensity (1 / γ) t)) (γ⁻¹ * a)) (hF.comp hmu),
    ← lintegral_map (μ := volume) (g := fun x : ℝ => γ⁻¹ * x) hF (by fun_prop), hv, lintegral_smul_measure,
    inv_inv, abs_of_pos hγ, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hi.le, inv_mul_cancel₀ hγ.ne', ENNReal.ofReal_one, one_mul]

lemma integral_mpRatio {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ} (hf : Measurable f) : ∫ ν, f ν ∂mpRatio γ = ∫ l : ℝ≥0, f (γ * l) ∂mpMeasure (1 / γ) := by
  rw [mpRatio_eq hγ, integral_map (by fun_prop) hf.aestronglyMeasurable]

variable {γ : ℝ}

lemma mp_int (hγ : 0 < γ) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, 0 ≤ x → |f x| ≤ B) :
    Integrable (fun l : ℝ≥0 => f (γ * l)) (mpMeasure (1 / γ)) := by
  haveI := mpMeasure_isProbability (α := 1 / γ) (by positivity)
  exact Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B (ae_of_all _ fun l => hB _ (by positivity))

lemma frac_bd {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : 0 ≤ x / (x + c) ∧ x / (x + c) ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

lemma frac_bd2 {c c' x : ℝ} (hc : 0 < c) (hc' : 0 < c') (hx : 0 ≤ x) : 0 ≤ x / ((x + c) * (x + c')) ∧ x / ((x + c) * (x + c')) ≤ c'⁻¹ := by
  refine ⟨by positivity, ?_⟩
  rw [← div_div, div_le_iff₀ (by positivity)]
  have h1 := (frac_bd hc hx).2
  have h2 : 1 ≤ c'⁻¹ * (x + c') := by rw [mul_add, inv_mul_cancel₀ hc'.ne']; nlinarith [mul_nonneg (inv_pos.2 hc').le hx]
  linarith

/-- `𝗆₁` through the Stieltjes transform. -/
lemma mp1_eq (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) :
    let S := Stieltjes.S (mpMeasure (1 / γ)) (c / γ)
    0 < S ∧ mp1 γ c = S / (1 + S) ∧ mp1 γ c = γ - c * S := by
  haveI := mpMeasure_isProbability (α := 1 / γ) (by positivity)
  intro s
  have hx : 0 < c / γ := by positivity
  have h1 : s = (c / γ + 1 / γ / (1 + s))⁻¹ := isMP_mpMeasure (α := 1 / γ) (by positivity) _ hx
  have h0 : 0 ≤ s := S_nonneg _ hx
  have hs : 0 < s := by rw [h1]; positivity
  have h2 : mp1 γ c = γ - c * s := by
    unfold mp1
    rw [integral_mpRatio hγ (by fun_prop)]
    have e : ∀ l : ℝ≥0, γ * (l : ℝ) / (γ * l + c) = 1 - c / γ * res (c / γ) l := fun l => by
      have : (0 : ℝ) < γ * l + c := by positivity
      have h3 : (0 : ℝ) < l + c / γ := by positivity
      unfold res; field_simp; ring
    simp_rw [e]
    have hi : Integrable (fun l => res (c / γ) l) (mpMeasure (1 / γ)) :=
      Integrable.of_bound (continuous_res hx).aestronglyMeasurable (c / γ)⁻¹ (ae_of_all _ fun l => by
        rw [Real.norm_eq_abs, abs_of_pos (res_pos hx l)]; exact res_le hx l)
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    change γ * (1 - c / γ * s) = _
    field_simp
  refine ⟨hs, ?_, h2⟩
  have h3 : s * (c / γ + 1 / γ / (1 + s)) = 1 := by
    nth_rw 1 [h1]; exact inv_mul_cancel₀ (by positivity)
  rw [h2]
  have : (0 : ℝ) < 1 + s := by positivity
  field_simp at h3 ⊢
  linarith

lemma mp1_bounds (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) : 0 < mp1 γ c ∧ mp1 γ c < 1 ∧ c = (γ - mp1 γ c) * (1 - mp1 γ c) / mp1 γ c := by
  obtain ⟨hs, h1, h2⟩ := mp1_eq hγ hc
  set s := Stieltjes.S (mpMeasure (1 / γ)) (c / γ)
  have hp : (0 : ℝ) < 1 + s := by positivity
  refine ⟨by rw [h1]; positivity, by rw [h1, div_lt_one hp]; linarith, ?_⟩
  have h3 : γ - mp1 γ c = c * s := by rw [h2]; ring
  rw [h3, h1]; field_simp; ring

/-- The divided difference of `𝗆₁`. -/
lemma mp1_diff (hγ : 0 < γ) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hne : c' ≠ c) :
    (γ * ∫ l : ℝ≥0, (γ * l) / ((γ * l + c) * (γ * l + c')) ∂mpMeasure (1 / γ)) * (γ - mp1 γ c * mp1 γ c') = mp1 γ c * mp1 γ c' := by
  obtain ⟨u0, u1, u2⟩ := mp1_bounds hγ hc
  obtain ⟨v0, v1, v2⟩ := mp1_bounds hγ hc'
  have h1 : (c' - c) * (γ * ∫ l : ℝ≥0, (γ * l) / ((γ * l + c) * (γ * l + c')) ∂mpMeasure (1 / γ)) = mp1 γ c - mp1 γ c' := by
    unfold mp1
    rw [integral_mpRatio hγ (by fun_prop), integral_mpRatio hγ (by fun_prop), ← mul_sub,
      ← integral_sub (mp_int hγ (f := fun ν => ν / (ν + c)) (by fun_prop) (B := 1) fun x hx => by rw [abs_of_nonneg (frac_bd hc hx).1]; exact (frac_bd hc hx).2)
        (mp_int hγ (f := fun ν => ν / (ν + c')) (by fun_prop) (B := 1) fun x hx => by rw [abs_of_nonneg (frac_bd hc' hx).1]; exact (frac_bd hc' hx).2),
      mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    have a1 : (0 : ℝ) < γ * l + c := by positivity
    have a2 : (0 : ℝ) < γ * l + c' := by positivity
    simp only; field_simp; ring
  set F := γ * ∫ l : ℝ≥0, (γ * l) / ((γ * l + c) * (γ * l + c')) ∂mpMeasure (1 / γ)
  set u := mp1 γ c
  set v := mp1 γ c'
  have h2 : (c' - c) * (u * v) = (u - v) * (γ - u * v) := by rw [u2, v2]; field_simp; ring
  have h3 : (c' - c) * (F * (γ - u * v) - u * v) = 0 := by rw [mul_sub, h2, ← mul_assoc, h1]; ring
  have := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
  linarith

lemma mpk_eq (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) : mpk γ c * (γ - mp1 γ c ^ 2) = mp1 γ c ^ 2 := by
  haveI := mpMeasure_isProbability (α := 1 / γ) (by positivity)
  let cs : ℕ → ℝ := fun n => c + 1 / ((n : ℝ) + 1)
  have hcs : Tendsto cs atTop (𝓝 c) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c
    rw [add_zero] at this; exact this
  have hcs0 : ∀ n, c < cs n := fun n => by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                           simp only [cs]; linarith
  have hu : Tendsto (fun n => mp1 γ (cs n)) atTop (𝓝 (mp1 γ c)) := by
    have e : ∀ c, mp1 γ c = γ * ∫ l : ℝ≥0, (γ * l) / (γ * l + c) ∂mpMeasure (1 / γ) := fun c => by
      unfold mp1; rw [integral_mpRatio hγ (by fun_prop)]
    simp_rw [e]
    refine Tendsto.const_mul γ (tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun l => ?_) (ae_of_all _ fun l => ?_))
    · exact (by fun_prop : Measurable fun l : ℝ≥0 => γ * (l : ℝ) / (γ * l + cs n)).aestronglyMeasurable
    · have := frac_bd (hc.trans (hcs0 n)) (show (0 : ℝ) ≤ γ * l by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
    · have : (0 : ℝ) < γ * l + c := by positivity
      exact tendsto_const_nhds.div (tendsto_const_nhds.add hcs) this.ne'
  have hF : Tendsto (fun n => γ * ∫ l : ℝ≥0, (γ * l) / ((γ * l + c) * (γ * l + cs n)) ∂mpMeasure (1 / γ)) atTop (𝓝 (mpk γ c)) := by
    unfold mpk
    rw [integral_mpRatio hγ (by fun_prop)]
    refine Tendsto.const_mul γ (tendsto_integral_of_dominated_convergence (fun _ => c⁻¹) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun l => ?_) (ae_of_all _ fun l => ?_))
    · exact (by fun_prop : Measurable fun l : ℝ≥0 => γ * (l : ℝ) / ((γ * l + c) * (γ * l + cs n))).aestronglyMeasurable
    · have := frac_bd2 hc (hc.trans (hcs0 n)) (show (0 : ℝ) ≤ γ * l by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2.trans (inv_anti₀ hc (hcs0 n).le)
    · have : (0 : ℝ) < γ * l + c := by positivity
      rw [pow_two]
      exact tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hcs)) (by positivity)
  have h1 := hF.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hu)) (a := mpk γ c) (b := γ - mp1 γ c * mp1 γ c)
  have h2 := h1.congr fun n => mp1_diff hγ hc (hc.trans (hcs0 n)) (hcs0 n).ne'
  have h3 := tendsto_nhds_unique h2 (tendsto_const_nhds.mul hu)
  rw [pow_two]; exact h3

lemma mp2_eq (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) : mp2 γ c = mp1 γ c - c * mpk γ c := by
  unfold mp2 mp1 mpk
  rw [integral_mpRatio hγ (by fun_prop), integral_mpRatio hγ (by fun_prop), integral_mpRatio hγ (by fun_prop), mul_left_comm c, ← mul_sub, ← integral_const_mul c,
    ← integral_sub (mp_int hγ (f := fun ν => ν / (ν + c)) (by fun_prop) (B := 1) fun x hx => by rw [abs_of_nonneg (frac_bd hc hx).1]; exact (frac_bd hc hx).2)
      (mp_int hγ (f := fun ν => c * (ν / (ν + c) ^ 2)) (by fun_prop) (B := c * c⁻¹) fun x hx => by
        have := frac_bd2 hc hc hx
        rw [← pow_two] at this
        rw [abs_of_nonneg (mul_nonneg hc.le this.1)]; exact mul_le_mul_of_nonneg_left this.2 hc.le)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  have a1 : (0 : ℝ) < γ * l + c := by positivity
  simp only; field_simp; ring

/-- **The ridge constants in closed form.** -/
theorem kap_eq (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) :
    0 < mp1 γ c ∧ mp1 γ c < 1 ∧ mp1 γ c ^ 2 < γ ∧ kapQ γ c = (γ - mp1 γ c ^ 2)⁻¹ ∧ kapS γ c = (1 - mp1 γ c) ^ 2 * (γ - mp1 γ c ^ 2)⁻¹ := by
  obtain ⟨u0, u1, u2⟩ := mp1_bounds hγ hc
  have hk := mpk_eq hγ hc
  have h2 := mp2_eq hγ hc
  have hk0 : 0 ≤ mpk γ c := by
    unfold mpk; rw [integral_mpRatio hγ (by fun_prop)]
    exact mul_nonneg hγ.le (integral_nonneg fun l => by positivity)
  set u := mp1 γ c
  have hd : 0 < γ - u ^ 2 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hk0 (not_lt.1 h)
    nlinarith [pow_pos u0 2]
  have hk' : mpk γ c = u ^ 2 * (γ - u ^ 2)⁻¹ := by field_simp; exact hk
  refine ⟨u0, u1, by linarith, ?_, ?_⟩
  · unfold kapQ; rw [hk']; change u ^ 2 * (γ - u ^ 2)⁻¹ / u ^ 2 = _; field_simp
  · unfold kapS; rw [h2, hk']; change (u - c * (u ^ 2 * (γ - u ^ 2)⁻¹) - u ^ 2) / u ^ 2 = _
    rw [u2]; field_simp; ring

end GaussianComparison.Attention
