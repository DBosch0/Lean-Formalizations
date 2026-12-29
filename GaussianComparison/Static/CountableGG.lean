import GaussianComparison.Static.GGPert

/-! Paper II, countable GG perturbations. Split off coordinate θ before applying
the one-field theorem. The remaining fields can have arbitrary dependence among
themselves, with an integrable geometric majorant in expectation. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option linter.unusedSectionVars false
variable {S Ω : Type} [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}

def otherField (θ : ℕ) (u : ℕ → ℝ) (Y : ℕ → Ω → S → ℝ) (R : S) (i : ℕ) (ω : Ω) :=
  if i = θ then 0 else (2:ℝ)⁻¹^(i+1) * u i * Y i ω R

def otherEnergy (θ : ℕ) (τ : ℝ) (H : Ω → S → ℝ) (Y : ℕ → Ω → S → ℝ) (u : ℕ → ℝ) (ω : Ω) (R : S) :=
  H ω R + τ * ∑' i, otherField θ u Y R i ω

variable (θ : ℕ) {Y : ℕ → Ω → S → ℝ}
    (hy : ∀ i R, Measurable fun ω => Y i ω R)
    (hi : ∀ i R, Integrable (fun ω => Y i ω R) P)
    (hb : ∀ i R, (∫ ω, |Y i ω R| ∂P) ≤ 1)

include hy hi hb
theorem otherField_sum {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (1:ℝ) 2) (R : S) :
    (∀ᵐ ω ∂P, Summable (fun i => ‖otherField θ u Y R i ω‖)) ∧
    Integrable (fun ω => ∑' i, otherField θ u Y R i ω) P := by
  let G := otherField θ u Y R
  have hm : ∀ i, Measurable (G i) := by
    intro i
    change Measurable fun ω => otherField θ u Y R i ω
    by_cases h : i = θ
    · simp [otherField,h]
    · simpa [G,otherField,h] using (hy i R).const_mul ((2:ℝ)⁻¹^(i+1) * u i)
  have he : (∫⁻ ω, ∑' i, ‖G i ω‖ₑ ∂P) < ⊤ := by
    rw [lintegral_tsum (fun i => (hm i).eNorm.aemeasurable)]
    have hs := summable_geometric_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
    refine lt_of_le_of_lt (b := ∑' i : ℕ, ENNReal.ofReal ((2:ℝ)⁻¹^i)) (tsum_le_tsum (fun i => ?_)) ?_
    · by_cases h : i = θ
      · simp [G, otherField, h]
      have hni := (hi i R).const_mul ((2:ℝ)⁻¹^(i+1) * u i)
      simp only [G, otherField, ite_eq_right h]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hni]
      apply ENNReal.ofReal_le_ofReal
      have h0 := (show (0:ℝ) ≤ 1 by norm_num).trans (hu i).1
      simp only [Real.norm_eq_abs,abs_mul, abs_of_nonneg h0,
        abs_of_nonneg (show 0 ≤ (2:ℝ)⁻¹^(i+1) by positivity), integral_const_mul]
      calc
        _ ≤ (2:ℝ)⁻¹^(i+1) * 2 * 1 := by gcongr; exact (hu i).2; exact hb i R
        _ = _ := by rw [pow_succ]; ring
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
      exact ENNReal.ofReal_lt_top
  refine ⟨?_, (Measurable.tsum hm).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm) he⟩
  filter_upwards [ae_lt_top (Measurable.tsum fun i => (hm i).eNorm) he.ne] with ω hw
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hw.ne

local notation "γ" => gaussPi (N+1)

omit hi hb in
set_option maxHeartbeats 800000 in
lemma countable_defect_measurable (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Ω → S → ℝ} (hH : Measurable H) (B : Matrix S (Fin (N+1)) ℝ)
    (K : S → S → ℝ) (τ : ℝ) (s : ℕ) (Φ : (Fin s → S) → ℝ) :
    Measurable fun u => ∫ r, |ggDefect P (fun z => gibbsU (fun _ => B) (τ * (2:ℝ)⁻¹^θ)
      (otherEnergy θ τ H Y u z.1) r z.2) s Φ K| ∂unifU 1 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (1:ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let W := (ℕ → ℝ) × (Fin 1 → ℝ)
  let Z := Ω × (Fin (N+1) → ℝ)
  let w := fun q : W => fun z : Z => gibbsU (fun _ => B) (τ * (2:ℝ)⁻¹^θ)
    (otherEnergy θ τ H Y q.1 z.1) q.2 z.2
  have hw : ∀ R, Measurable fun a : W × Z => w a.1 a.2 R := by
    have hh : ∀ R, Measurable (fun a : W × Z => otherEnergy θ τ H Y a.1.1 a.2.1 R) := by
      intro R
      refine ((measurable_pi_apply R).comp (hH.comp measurable_snd.fst)).add
        (measurable_const.mul (Measurable.tsum fun i => ?_))
      change Measurable fun a : W × Z => otherField θ a.1.1 Y R i a.2.1
      unfold otherField
      split_ifs
      · exact measurable_const
      exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst.fst)).mul
        ((hy i R).comp measurable_snd.fst)
    have hL : ∀ R, Measurable (fun a : W × Z => otherEnergy θ τ H Y a.1.1 a.2.1 R +
        τ * (2:ℝ)⁻¹^θ * Yu (fun _ => B) a.1.2 a.2.2 R) := by
      intro R
      refine (hh R).add (measurable_const.mul ?_)
      change Measurable fun a : W × Z => Yu (fun _ => B) a.1.2 a.2.2 R
      unfold Yu Matrix.mulVec dotProduct
      dsimp only [W,Z]
      fun_prop
    exact fun R => ((hL R).sub (Measurable.log (Finset.measurable_fun_sum _ fun R _ => (hL R).exp))).exp
  have hm : ∀ d (F : (Fin d → S) → ℝ), Measurable fun q => ∫ z, repAvg (w q z) d F ∂(P.prod γ) := by
    intro d F
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    simp only [repAvg]
    exact Finset.measurable_fun_sum _ fun σ _ =>
      (Finset.measurable_fun_prod _ fun l _ => hw (σ l)).mul measurable_const
  have hg : Measurable fun q => ggDefect P (w q) s Φ K := by
    unfold ggDefect
    refine Measurable.sub (Measurable.sub ?_ (Measurable.mul (Measurable.mul measurable_const ?_) ?_)) (Measurable.mul measurable_const ?_)
    · exact hm _ _
    · exact hm _ _
    · exact hm _ _
    · exact Finset.measurable_fun_sum (univ.filter (fun ℓ : Fin (s+1) => 1 ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) < s))
        fun ℓ _ => hm (s+1) (fun σ => Φ (fun l => σ l.castSucc) * K (σ 0) (σ ℓ))
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact hg.abs.stronglyMeasurable

/-- The selected amplitude is uniform and independent of the remaining amplitudes.
The dummy coordinate θ of the outer product is ignored. -/
theorem countable_gg {H : Ω → S → ℝ} (hH : Measurable H) (hI : ∀ R, Integrable (fun ω => H ω R) P)
    {B : Matrix S (Fin (N+1)) ℝ} {K : S → S → ℝ}
    (hB : B * Bᵀ = Matrix.of K) (hK : ∀ R R', |K R R'| ≤ 1) (hd : ∃ c, ∀ R, K R R = c)
    {τ v : ℝ} (hτ : 0 < τ) (hv0 : 0 ≤ v)
    (hv : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Set.Icc (1:ℝ) 2) →
      ∀ r : Fin 1 → ℝ, (∀ j, r j ∈ Set.Icc (1/2:ℝ) 3) →
        let L := fun z : Ω × (Fin (N+1) → ℝ) =>
          Fpert (fun _ => B) (τ * (2:ℝ)⁻¹^θ) (otherEnergy θ τ H Y u z.1) r z.2
        (∫ z, |L z - ∫ w, L w ∂(P.prod γ)| ∂(P.prod γ)) ≤ v)
    {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → S) → ℝ) (hΦ : ∀ σ, |Φ σ| ≤ 1)
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, ∀ i, u i ∈ Set.Icc (1:ℝ) 2) :
    (∫ u, ∫ r, |ggDefect P (fun z => gibbsU (fun _ => B) (τ * (2:ℝ)⁻¹^θ)
      (otherEnergy θ τ H Y u z.1) r z.2) s Φ K| ∂unifU 1 ∂ν) ≤ 22 * 2^(θ+1) * (1+√v) / τ := by
  have hc : PertCov (fun _ : Fin 1 => B) (fun _ => K) :=
    ⟨fun i j h => (h (Subsingleton.elim i j)).elim,fun _ => hB, fun _ => hK, fun _ => hd⟩
  let F := fun u => ∫ r, |ggDefect P (fun z => gibbsU (fun _ => B) (τ * (2:ℝ)⁻¹^θ)
      (otherEnergy θ τ H Y u z.1) r z.2) s Φ K| ∂unifU 1
  let C := 22 * 2^(θ+1) * (1+√v) / τ
  have he : ∀ᵐ u ∂ν, F u ≤ C := by
    unfold F C
    filter_upwards [hν] with u hu
    have hm : Measurable (otherEnergy θ τ H Y u) := by
      refine measurable_pi_iff.mpr fun R => ((measurable_pi_apply R).comp hH).add
        (measurable_const.mul (Measurable.tsum fun i => ?_))
      change Measurable fun ω => otherField θ u Y R i ω
      by_cases e : i = θ
      · simp [otherField,e]
      · simpa [otherField,e] using (hy i R).const_mul ((2:ℝ)⁻¹^(i+1) * u i)
    have hint : ∀ R, Integrable (fun ω => otherEnergy θ τ H Y u ω R) P := fun R =>
      (hI R).add ((otherField_sum θ hy hi hb hu R).2.const_mul _)
    refine (lem_gg P hc hm hint (by positivity) hv0 (hv u hu) 0 hs Φ hΦ).trans_eq ?_
    simp only [Fin.val_zero, zero_add, inv_pow, pow_succ]
    field_simp
  have hint : Integrable F ν :=
    Integrable.of_bound (countable_defect_measurable θ hy P hH B K τ s Φ).aestronglyMeasurable C
      (he.mono fun u hu => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F u from integral_nonneg fun _ => abs_nonneg _)]
        exact hu)
  exact (integral_mono_ae hint (integrable_const C) he).trans (by simp [C])

omit hy hi hb in
theorem uniform_amplitudes :
    letI : IsProbabilityMeasure (volume.restrict (Set.Icc (1:ℝ) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => volume.restrict (Set.Icc (1:ℝ) 2)),
      ∀ i, u i ∈ Set.Icc (1:ℝ) 2 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (1:ℝ) 2)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  refine ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
  rw [Measure.infinitePi_map_eval]
  exact ae_restrict_mem measurableSet_Icc

omit hy hi hb in
theorem countable_gg_rate {τ v : ℕ → ℝ} (ht : Tendsto τ atTop atTop)
    (hv : Tendsto (fun n => v n / τ n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => 22 * (2:ℝ)^(θ+1) * (1+√(v n)) / τ n) atTop (𝓝 0) := by
  have he := (ht.inv_tendsto_atTop.add (Real.continuous_sqrt.continuousAt.tendsto.comp hv)).const_mul
    (22 * (2:ℝ)^(θ+1))
  simp only [Function.comp_def, Real.sqrt_zero, add_zero, mul_zero] at he
  refine he.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Pi.inv_apply]
  rw [Real.sqrt_div' _ (sq_nonneg (τ n)), Real.sqrt_sq hn.le]
  field_simp

omit hy hi hb in
lemma field_moment {X : Ω → ℝ} (hx : Measurable X) (h2 : Integrable (fun ω => X ω ^ 2) P)
    (hv : (∫ ω, X ω ^ 2 ∂P) ≤ 1) : Integrable X P ∧ (∫ ω, |X ω| ∂P) ≤ 1 := by
  have hb : ∀ ω, |X ω| ≤ (1 + X ω ^ 2) / 2 := by
    intro ω
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (X ω - 1),sq_nonneg (X ω + 1)]
  have hi := ((integrable_const (1:ℝ)).add h2).div_const 2
  have hu : Integrable X P := hi.mono' hx.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  refine ⟨hu,(integral_mono hu.abs hi hb).trans ?_⟩
  simp only [Pi.add_apply,integral_div,integral_add (integrable_const _) h2,integral_const,probReal_univ,one_smul]
  linarith
end GaussianComparison.Static
