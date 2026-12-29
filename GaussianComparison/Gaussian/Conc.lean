/-
**Sharp Gaussian concentration for Lipschitz functions** (via the Gaussian log-Sobolev inequality and Herbst's argument).

Main results:
* `gaussian_log_sobolev`: for `f ∈ C¹(EI, ℝ)` bounded with `0 < ε ≤ f` and bounded `‖fderiv f‖`,
  `∫ f log f - (∫ f) log (∫ f) ≤ (1/2) ∫ ‖fderiv f‖² / f` under `stdGaussian EI`.
  Proved without second derivatives via the angular Ornstein–Uhlenbeck interpolation
  `ou f θ x = ∫ y, f (cos θ • x + sin θ • y)` for `θ ∈ [0, π/2]`, Gaussian IBP, and Cauchy–Schwarz.
* `lintegral_exp_lip_sharp`: for any `K`-Lipschitz `φ : EI → ℝ`,
  `∫⁻ x, ENNReal.ofReal (exp (l * (φ x - ∫ φ))) ≤ ENNReal.ofReal (exp (l² K² / 2))`.
* `gaussian_conc_tail_std`: for `u ≥ 0`,
  `P(φ - E φ ≥ u) ≤ exp(-u² / (2 K²))` and `P(φ - E φ ≤ -u) ≤ exp(-u² / (2 K²))`.
* `gaussian_conc_tail_gaussV`: the same for `Measure.pi (fun _ : ι => gaussianReal 0 1)` on `ι → ℝ`.
-/
import GaussianComparison.Static.MaureyPisier

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Gauss

open GaussianComparison.Annealed GaussianComparison.Static

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "EI" => EuclideanSpace ℝ ι

/-! ### Elementary Cauchy–Schwarz for integrals -/

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha2 : Integrable (fun x => a x ^ 2) μ) (hb2 : Integrable (fun x => b x ^ 2) μ)
    (hab : Integrable (fun x => a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, a x ^ 2 ∂μ) - 2 * t * (∫ x, a x * b x ∂μ) + (∫ x, b x ^ 2 ∂μ) := fun t => by
    have h1 : ∀ x, 0 ≤ (t * a x - b x) ^ 2 := fun x => sq_nonneg _
    have hnn : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ := integral_nonneg h1
    have heq : ∫ x, (t * a x - b x) ^ 2 ∂μ =
        t ^ 2 * (∫ x, a x ^ 2 ∂μ) - 2 * t * (∫ x, a x * b x ∂μ) + (∫ x, b x ^ 2 ∂μ) := by
      have hfun : (fun x => (t * a x - b x) ^ 2) =
          fun x => (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) + b x ^ 2 := by ext x; ring
      rw [hfun,
        integral_add (f := fun x => t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) (g := fun x => b x ^ 2)
          ((ha2.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))) hb2,
        integral_sub (f := fun x => t ^ 2 * a x ^ 2) (g := fun x => 2 * t * (a x * b x))
          (ha2.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  set A := ∫ x, a x ^ 2 ∂μ
  set B := ∫ x, a x * b x ∂μ
  set C := ∫ x, b x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  rcases hA.lt_or_eq with hAp | hA0
  · have h := hq (B / A)
    have heq : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp; ring
    rw [heq] at h
    have h1 : B ^ 2 / A ≤ C := by linarith
    exact (div_le_iff₀ hAp).1 h1 |>.trans (by rw [mul_comm])
  · rw [← hA0, zero_mul]
    by_contra hlt
    push Not at hlt
    have hBne : B ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hlt; exact lt_irrefl _ hlt
    have h := hq ((C + 1) / (2 * B))
    rw [← hA0, mul_zero, zero_sub] at h
    have heq : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
    linarith

/-! ### Gaussian IBP on `stdGaussian (EuclideanSpace ℝ ι)` -/

private lemma map_pi_equiv_eq_stdGaussian (e : ι ≃ Fin (Fintype.card ι)) :
    (gaussPi (Fintype.card ι)).map (fun y : Fin (Fintype.card ι) → ℝ =>
      WithLp.toLp 2 (fun i : ι => y (e i))) = stdGaussian EI := by
  set L0 : EuclideanSpace ℝ (Fin (Fintype.card ι)) ≃ₗ[ℝ] EI :=
    ((EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).toLinearEquiv.trans
      (LinearEquiv.funCongrLeft ℝ ℝ e)).trans
      (EuclideanSpace.equiv ι ℝ).toLinearEquiv.symm
  set L : EuclideanSpace ℝ (Fin (Fintype.card ι)) ≃ₗᵢ[ℝ] EI :=
    { toLinearEquiv := L0
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv e _ _ fun i => rfl }
  have hcomp : (fun y : Fin (Fintype.card ι) → ℝ => WithLp.toLp 2 (fun i : ι => y (e i))) =
      (L : EuclideanSpace ℝ (Fin (Fintype.card ι)) → EI) ∘ (WithLp.toLp 2) := by
    ext y i; rfl
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin (Fintype.card ι) → ℝ) →
      EuclideanSpace ℝ (Fin (Fintype.card ι))) :=
    (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).symm.continuous.measurable
  rw [hcomp, ← Measure.map_map L.continuous.measurable htoLp_meas, map_pi_eq_stdGaussian]
  set Lc : EuclideanSpace ℝ (Fin (Fintype.card ι)) →L[ℝ] EI := L.toContinuousLinearMap
  change (stdGaussian (EuclideanSpace ℝ (Fin (Fintype.card ι)))).map Lc = stdGaussian EI
  refine Measure.ext_of_charFunDual (funext fun w => ?_)
  rw [charFunDual_map Lc, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have hnorm : ‖w.comp Lc‖ = ‖w‖ := by
    refine le_antisymm ?_ ?_
    · calc ‖w.comp Lc‖ ≤ ‖w‖ * ‖Lc‖ := ContinuousLinearMap.opNorm_comp_le w Lc
        _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
            simp [Lc, L.norm_map]) (norm_nonneg w)
        _ = ‖w‖ := mul_one _
    · have hw : w = (w.comp Lc).comp L.symm.toContinuousLinearMap := by
        ext x; simp [Lc]
      conv_lhs => rw [hw]
      calc ‖(w.comp Lc).comp L.symm.toContinuousLinearMap‖
          ≤ ‖w.comp Lc‖ * ‖L.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖w.comp Lc‖ * 1 := mul_le_mul_of_nonneg_left (by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
            simp [L.symm.norm_map]) (norm_nonneg _)
        _ = ‖w.comp Lc‖ := mul_one _
  simp only [hnorm]

/-- Gaussian IBP on `stdGaussian EI` for bounded `C¹` functions with bounded derivative. -/
private lemma gaussian_ibp_std {h : EI → ℝ} (hh : ContDiff ℝ 1 h)
    {M M' : ℝ} (hM : ∀ x, |h x| ≤ M) (hM' : ∀ x, ‖fderiv ℝ h x‖ ≤ M') (v : EI) :
    ∫ z, h z * inner ℝ v z ∂(stdGaussian EI) = ∫ z, fderiv ℝ h z v ∂(stdGaussian EI) := by
  by_cases hne : Nonempty ι
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
    set e : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hm)
    set Φ : (Fin (m + 1) → ℝ) →L[ℝ] EI :=
      { toFun := fun y => WithLp.toLp 2 (fun i => y (e i))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
          (continuous_pi fun i => continuous_apply (e i)) }
    have hΦ_apply : ∀ (y : Fin (m + 1) → ℝ) (i : ι), (Φ y).ofLp i = y (e i) := fun _ _ => rfl
    have hmap : (gaussPi (m + 1)).map Φ = stdGaussian EI := by
      have h1 := map_pi_equiv_eq_stdGaussian (Fintype.equivFin ι)
      have h2 : (gaussPi (m + 1)).map (fun y : Fin (m + 1) → ℝ => fun j : Fin (Fintype.card ι) => y (finCongr hm j)) =
          gaussPi (Fintype.card ι) := by
        have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => gaussianReal 0 1)
          (finCongr hm).symm
        change (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map _ =
            Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 1
        rw [← hmp.map_eq]
        congr 1
      have hm1 : Measurable (fun y : Fin (Fintype.card ι) → ℝ =>
          WithLp.toLp 2 (fun i : ι => y (Fintype.equivFin ι i))) :=
        (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
          (continuous_pi fun i => continuous_apply (Fintype.equivFin ι i)).measurable
      have hm2 : Measurable (fun y : Fin (m + 1) → ℝ =>
          fun j : Fin (Fintype.card ι) => y (finCongr hm j)) :=
        (continuous_pi fun j => continuous_apply (finCongr hm j)).measurable
      rw [← h1, ← h2, Measure.map_map hm1 hm2]
      rfl
    have hc1 : Continuous fun z : EI => h z * inner ℝ v z :=
      hh.continuous.mul (continuous_const.inner continuous_id)
    have hc2 : Continuous fun z : EI => fderiv ℝ h z v :=
      (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [← hmap, integral_map Φ.continuous.measurable.aemeasurable hc1.aestronglyMeasurable,
      integral_map Φ.continuous.measurable.aemeasurable hc2.aestronglyMeasurable]
    set F : (Fin (m + 1) → ℝ) → ℝ := fun y => h (Φ y)
    have hF : ContDiff ℝ 1 F := hh.comp Φ.contDiff
    have hF_pg : PolyGrowth F := ⟨|M|, 0, fun y => by
      simp only [pow_zero, mul_one]; exact (hM (Φ y)).trans (le_abs_self M)⟩
    have hpd : ∀ j : Fin (m + 1), ∀ y, pd F j y = fderiv ℝ h (Φ y) (Φ (Pi.single j 1)) := fun j y => by
      unfold pd
      have hcomp : HasFDerivAt F ((fderiv ℝ h (Φ y)).comp Φ) y :=
        (hh.differentiable one_ne_zero (Φ y)).hasFDerivAt.comp y Φ.hasFDerivAt
      rw [hcomp.fderiv]
      rfl
    have hpd_pg : ∀ j : Fin (m + 1), PolyGrowth (pd F j) := fun j =>
      ⟨|M'| * ‖Φ (Pi.single j 1)‖, 0, fun y => by
        simp only [pow_zero, mul_one, hpd]
        calc |fderiv ℝ h (Φ y) (Φ (Pi.single j 1))|
            = ‖fderiv ℝ h (Φ y) (Φ (Pi.single j 1))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ h (Φ y)‖ * ‖Φ (Pi.single j 1)‖ := (fderiv ℝ h (Φ y)).le_opNorm _
          _ ≤ |M'| * ‖Φ (Pi.single j 1)‖ :=
              mul_le_mul_of_nonneg_right ((hM' _).trans (le_abs_self _)) (norm_nonneg _)⟩
    have hinner : ∀ y : Fin (m + 1) → ℝ, h (Φ y) * inner ℝ v (Φ y) = ∑ j : Fin (m + 1), v (e.symm j) * (y j * F y) := fun y => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, hΦ_apply]
      have hsum : ∑ i : ι, y (e i) * v.ofLp i = ∑ j : Fin (m + 1), y j * v.ofLp (e.symm j) :=
        Fintype.sum_equiv e _ _ fun i => by simp
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F]; ring
    have hderiv : ∀ y : Fin (m + 1) → ℝ, fderiv ℝ h (Φ y) v = ∑ j : Fin (m + 1), v (e.symm j) * pd F j y := fun y => by
      have hv : v = ∑ j : Fin (m + 1), v (e.symm j) • Φ (Pi.single j 1) := by
        ext i
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hΦ_apply]
        rw [Finset.sum_eq_single (e i)]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, hpd]
    simp_rw [hinner, hderiv]
    rw [integral_finsetSum _ fun j _ => ((hF_pg.mul_coord j).integrable
        ((continuous_apply j).mul hF.continuous).aestronglyMeasurable).const_mul _,
      integral_finsetSum _ fun j _ => ((hpd_pg j).integrable
        (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact gaussian_ibp j hF hF_pg (hpd_pg j)
  · have hv0 : v = 0 := by ext i; exact (hne ⟨i⟩).elim
    simp [hv0]

/-! ### The angular Ornstein–Uhlenbeck semigroup and Gaussian Log-Sobolev Inequality -/

/-- The angular Ornstein–Uhlenbeck semigroup `P_θ f(x) = E_y f(cos θ · x + sin θ · y)`. -/
private def ou (f : EI → ℝ) (θ : ℝ) (x : EI) : ℝ :=
  ∫ y, f (cos θ • x + sin θ • y) ∂(stdGaussian EI)

/-- The Riesz gradient of `f` at `x`. -/
private def gradR (f : EI → ℝ) (x : EI) : EI :=
  (InnerProductSpace.toDual ℝ EI).symm (fderiv ℝ f x)

private lemma inner_gradR (f : EI → ℝ) (x w : EI) : inner ℝ (gradR f x) w = fderiv ℝ f x w := by
  unfold gradR
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma norm_gradR (f : EI → ℝ) (x : EI) : ‖gradR f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradR; exact LinearIsometryEquiv.norm_map _ _

private lemma continuous_gradR {f : EI → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradR f) :=
  (InnerProductSpace.toDual ℝ EI).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma continuous_rot_y (θ : ℝ) (x : EI) : Continuous fun y : EI => cos θ • x + sin θ • y :=
  continuous_const.add (continuous_id.const_smul (sin θ))

private lemma continuous_rot_x (θ : ℝ) (y : EI) : Continuous fun x : EI => cos θ • x + sin θ • y :=
  (continuous_id.const_smul (cos θ)).add continuous_const

private lemma continuous_rot_xy (θ : ℝ) : Continuous fun p : EI × EI => cos θ • p.1 + sin θ • p.2 :=
  (continuous_fst.const_smul (cos θ)).add (continuous_snd.const_smul (sin θ))

private lemma ou_bounds {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M : ℝ}
    (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (θ : ℝ) (x : EI) :
    ε ≤ ou f θ x ∧ ou f θ x ≤ M := by
  set μ := stdGaussian EI
  have hint : Integrable (fun y : EI => f (cos θ • x + sin θ • y)) μ :=
    Integrable.of_bound (hf.continuous.comp (continuous_rot_y θ x)).aestronglyMeasurable (max |ε| |M|)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [hε (cos θ • x + sin θ • y), neg_abs_le ε, le_max_left |ε| |M|],
          by linarith [hM (cos θ • x + sin θ • y), le_abs_self M, le_max_right |ε| |M|]⟩)
  constructor
  · calc ε = ∫ _y, ε ∂μ := by simp
      _ ≤ ou f θ x := integral_mono (integrable_const _) hint fun y => hε _
  · calc ou f θ x ≤ ∫ _y, M ∂μ := integral_mono hint (integrable_const _) fun y => hM _
      _ = M := by simp

private lemma hasFDerivAt_ou {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ}
    (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (θ : ℝ) (x : EI) :
    HasFDerivAt (ou f θ) (cos θ • ∫ y, fderiv ℝ f (cos θ • x + sin θ • y) ∂(stdGaussian EI)) x := by
  set μ := stdGaussian EI
  have hder : ∀ (x' y : EI),
      HasFDerivAt (fun z => f (cos θ • z + sin θ • y))
        (cos θ • fderiv ℝ f (cos θ • x' + sin θ • y)) x' := fun x' y => by
    have h1 : HasFDerivAt (fun z : EI => cos θ • z + sin θ • y)
        (cos θ • ContinuousLinearMap.id ℝ EI) x' :=
      ((hasFDerivAt_id x').const_smul (cos θ)).add_const _
    have h2 := (hf.differentiable one_ne_zero _).hasFDerivAt.comp x' h1
    have heq : (fderiv ℝ f (cos θ • x' + sin θ • y)).comp (cos θ • ContinuousLinearMap.id ℝ EI) =
        cos θ • fderiv ℝ f (cos θ • x' + sin θ • y) := by
      ext v; simp
    rwa [heq] at h2
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := Set.univ)
    (F := fun z y => f (cos θ • z + sin θ • y))
    (F' := fun z y => cos θ • fderiv ℝ f (cos θ • z + sin θ • y))
    (bound := fun _ => L)
    (hs := Filter.univ_mem)
    (hF_meas := Filter.Eventually.of_forall fun z =>
      (hf.continuous.comp (continuous_rot_y θ z)).aestronglyMeasurable)
    (hF_int := Integrable.of_bound (hf.continuous.comp (continuous_rot_y θ x)).aestronglyMeasurable (max |ε| |M|)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [hε (cos θ • x + sin θ • y), neg_abs_le ε, le_max_left |ε| |M|],
          by linarith [hM (cos θ • x + sin θ • y), le_abs_self M, le_max_right |ε| |M|]⟩))
    (hF'_meas := (((hf.continuous_fderiv one_ne_zero).comp (continuous_rot_y θ x)).const_smul (cos θ)).aestronglyMeasurable)
    (h_bound := Filter.Eventually.of_forall fun y z _ => by
      rw [norm_smul, Real.norm_eq_abs]
      calc |cos θ| * ‖fderiv ℝ f (cos θ • z + sin θ • y)‖ ≤ 1 * L :=
            mul_le_mul (abs_cos_le_one θ) (hL _) (norm_nonneg _) zero_le_one
        _ = L := one_mul L)
    (bound_integrable := integrable_const L)
    (h_diff := Filter.Eventually.of_forall fun y z _ => hder z y)
  have hsmul : ∫ y, cos θ • fderiv ℝ f (cos θ • x + sin θ • y) ∂μ =
      cos θ • ∫ y, fderiv ℝ f (cos θ • x + sin θ • y) ∂μ := integral_smul _ _
  rw [hsmul] at hmain
  exact hmain

private lemma contDiff_ou {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ}
    (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (θ : ℝ) :
    ContDiff ℝ 1 (ou f θ) := by
  set μ := stdGaussian EI
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_ou hf hε hM hL θ x).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (ou f θ) = fun x => cos θ • ∫ y, fderiv ℝ f (cos θ • x + sin θ • y) ∂μ :=
    funext fun x => (hasFDerivAt_ou hf hε hM hL θ x).fderiv
  rw [hfeq]
  refine Continuous.const_smul ?_ (cos θ)
  refine continuous_of_dominated
    (F := fun x y => fderiv ℝ f (cos θ • x + sin θ • y))
    (bound := fun _ => L)
    (fun x => ((hf.continuous_fderiv one_ne_zero).comp (continuous_rot_y θ x)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hL _)
    (integrable_const L)
    (Filter.Eventually.of_forall fun y => (hf.continuous_fderiv one_ne_zero).comp (continuous_rot_x θ y))

private lemma hasDerivAt_ou_theta {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ}
    (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (θ : ℝ) (x : EI) :
    HasDerivAt (fun t => ou f t x) (∫ y, dirD f (rotP θ (x, y)) ∂(stdGaussian EI)) θ := by
  set μ := stdGaussian EI
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hbd_int : Integrable (fun y : EI => L * (‖x‖ + ‖y‖)) μ :=
    ((integrable_const ‖x‖).add IsGaussian.integrable_id.norm).const_mul L
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Set.univ)
    (F := fun t y => f (rotP t (x, y)).1)
    (F' := fun t y => dirD f (rotP t (x, y)))
    (bound := fun y => L * (‖x‖ + ‖y‖))
    (hs := Filter.univ_mem)
    (hF_meas := Filter.Eventually.of_forall fun t =>
      (hf.continuous.comp (continuous_rot_y t x)).aestronglyMeasurable)
    (hF_int := Integrable.of_bound (hf.continuous.comp (continuous_rot_y θ x)).aestronglyMeasurable
      (max |ε| |M|)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [hε (rotP θ (x, y)).1, neg_abs_le ε, le_max_left |ε| |M|],
          by linarith [hM (rotP θ (x, y)).1, le_abs_self M, le_max_right |ε| |M|]⟩))
    (hF'_meas := ((continuous_dirD hf).comp (continuous_rotP.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    (h_bound := Filter.Eventually.of_forall fun y t _ => by
      simp only [dirD, rotP]
      calc ‖fderiv ℝ f (cos t • x + sin t • y) (-sin t • x + cos t • y)‖
          ≤ ‖fderiv ℝ f (cos t • x + sin t • y)‖ * ‖-sin t • x + cos t • y‖ :=
            (fderiv ℝ f _).le_opNorm _
        _ ≤ L * (‖-sin t • x‖ + ‖cos t • y‖) :=
            mul_le_mul (hL _) (norm_add_le _ _) (norm_nonneg _) hL0
        _ ≤ L * (‖x‖ + ‖y‖) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL0
            · rw [norm_smul, Real.norm_eq_abs, abs_neg]
              exact mul_le_of_le_one_left (norm_nonneg x) (abs_sin_le_one t)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg y) (abs_cos_le_one t))
    (bound_integrable := hbd_int)
    (h_diff := Filter.Eventually.of_forall fun y t _ => hasDerivAt_rotP hf (x, y) t)).2

private lemma norm_fderiv_ou_le {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ}
    (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (θ : ℝ) (x : EI) :
    ‖fderiv ℝ (ou f θ) x‖ ≤ L := by
  set μ := stdGaussian EI
  rw [(hasFDerivAt_ou hf hε hM hL θ x).fderiv, norm_smul, Real.norm_eq_abs]
  calc |cos θ| * ‖∫ y, fderiv ℝ f (cos θ • x + sin θ • y) ∂μ‖
      ≤ 1 * ∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ∂μ :=
        mul_le_mul (abs_cos_le_one θ) (norm_integral_le_integral_norm _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ∫ _y, L ∂μ := mul_le_mul_of_nonneg_left (by
        refine integral_mono ?_ (integrable_const (μ := μ) L) (fun y => hL _)
        exact Integrable.of_bound ((hf.continuous_fderiv one_ne_zero).comp (continuous_rot_y θ x)).norm.aestronglyMeasurable
          L (Filter.Eventually.of_forall fun y => by rw [norm_norm]; exact hL _)) zero_le_one
    _ = L := by rw [integral_const (μ := μ), probReal_univ (μ := μ), one_smul, one_mul]

private lemma integral_rotP_eq {g : EI × EI → ℝ} (hg : Integrable g ((stdGaussian EI).prod (stdGaussian EI)))
    (θ : ℝ) :
    ∫ p, g (rotP θ p) ∂((stdGaussian EI).prod (stdGaussian EI)) =
      ∫ p, g p ∂((stdGaussian EI).prod (stdGaussian EI)) := by
  set μ := stdGaussian EI
  have hμ : μ[id] = 0 := integral_id_stdGaussian (E := EI)
  have e : ∀ p : EI × EI, rotP θ p = ContinuousLinearMap.rotation θ p := fun p => by
    simp [rotP, ContinuousLinearMap.rotation_apply]
  simp_rw [e]
  have hmeas : Measurable (ContinuousLinearMap.rotation θ : EI × EI → EI × EI) :=
    (ContinuousLinearMap.rotation θ).continuous.measurable
  conv_rhs => rw [← IsGaussian.map_rotation_eq_self hμ θ]
  exact (integral_map hmeas.aemeasurable (by rw [IsGaussian.map_rotation_eq_self hμ θ]; exact hg.aestronglyMeasurable)).symm

private lemma rotP_neg_cancel (θ : ℝ) (p : EI × EI) : rotP θ (rotP (-θ) p) = p := by
  apply Prod.ext
  · simp only [rotP, cos_neg, sin_neg, neg_neg, smul_add, smul_smul, smul_neg, neg_smul]
    have h1 : (cos θ * cos θ) • p.1 + -((cos θ * sin θ) • p.2) +
        ((sin θ * sin θ) • p.1 + (sin θ * cos θ) • p.2) =
        (cos θ ^ 2 + sin θ ^ 2) • p.1 + (sin θ * cos θ - cos θ * sin θ) • p.2 := by
      rw [sq, sq, add_smul, sub_smul]; abel
    rw [h1, cos_sq_add_sin_sq, one_smul, mul_comm (sin θ), sub_self, zero_smul, add_zero]
  · simp only [rotP, cos_neg, sin_neg, neg_neg, smul_add, smul_smul, smul_neg, neg_smul, neg_mul]
    have h2 : -((sin θ * cos θ) • p.1) + (sin θ * sin θ) • p.2 +
        ((cos θ * sin θ) • p.1 + (cos θ * cos θ) • p.2) =
        (cos θ * sin θ - sin θ * cos θ) • p.1 + (sin θ ^ 2 + cos θ ^ 2) • p.2 := by
      rw [sq, sq, add_smul, sub_smul]; abel
    rw [h2, sin_sq_add_cos_sq, one_smul, mul_comm (cos θ), sub_self, zero_smul, zero_add]

private lemma norm_dirD_rotP_le {f : EI → ℝ} {L : ℝ} (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (θ : ℝ) (p : EI × EI) :
    ‖dirD f (rotP θ p)‖ ≤ L * (‖p.1‖ + ‖p.2‖) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  simp only [dirD, rotP]
  calc ‖fderiv ℝ f (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2)‖
      ≤ ‖fderiv ℝ f (cos θ • p.1 + sin θ • p.2)‖ * ‖-sin θ • p.1 + cos θ • p.2‖ :=
        (fderiv ℝ f _).le_opNorm _
    _ ≤ L * (‖-sin θ • p.1‖ + ‖cos θ • p.2‖) :=
        mul_le_mul (hL _) (norm_add_le _ _) (norm_nonneg _) hL0
    _ ≤ L * (‖p.1‖ + ‖p.2‖) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL0
        · rw [norm_smul, Real.norm_eq_abs, abs_neg]
          exact mul_le_of_le_one_left (norm_nonneg p.1) (abs_sin_le_one θ)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg p.2) (abs_cos_le_one θ)

/-- Step 1 of Gaussian Log-Sobolev: derivative of `θ ↦ E[ou f θ · log(ou f θ)]`. -/
private lemma hasDerivAt_ou_ent {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ}
    (hε_pos : 0 < ε) (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (θ : ℝ) :
    HasDerivAt (fun t => ∫ x, ou f t x * log (ou f t x) ∂(stdGaussian EI))
      (∫ x, (1 + log (ou f θ x)) * (∫ y, dirD f (rotP θ (x, y)) ∂(stdGaussian EI)) ∂(stdGaussian EI)) θ := by
  set μ := stdGaussian EI
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hεM : ε ≤ M := (hε 0).trans (hM 0)
  set Clog := 1 + max |log ε| |log M|
  have hClog0 : 0 ≤ Clog := by positivity
  have hlog_bd : ∀ u, ε ≤ u → u ≤ M → |1 + log u| ≤ Clog := fun u hu1 hu2 => by
    have hlu : |log u| ≤ max |log ε| |log M| := abs_le.2
      ⟨by linarith [log_le_log hε_pos hu1, neg_abs_le (log ε), le_max_left |log ε| |log M|],
       by linarith [log_le_log (hε_pos.trans_le hu1) hu2, le_abs_self (log M), le_max_right |log ε| |log M|]⟩
    calc |1 + log u| ≤ |1| + |log u| := abs_add_le _ _
      _ = 1 + |log u| := by rw [abs_one]
      _ ≤ Clog := by linarith
  have hmul_bd : ∀ u, ε ≤ u → u ≤ M → |u * log u| ≤ M * max |log ε| |log M| := fun u hu1 hu2 => by
    have hu0 : 0 ≤ u := hε_pos.le.trans hu1
    have hlu : |log u| ≤ max |log ε| |log M| := abs_le.2
      ⟨by linarith [log_le_log hε_pos hu1, neg_abs_le (log ε), le_max_left |log ε| |log M|],
       by linarith [log_le_log (hε_pos.trans_le hu1) hu2, le_abs_self (log M), le_max_right |log ε| |log M|]⟩
    rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_mul hu2 hlu (abs_nonneg _) (hε_pos.le.trans hεM)
  have hNy_int : Integrable (fun y : EI => ‖y‖) μ := IsGaussian.integrable_id.norm
  have hbd_y : ∀ t (x : EI), |∫ y, dirD f (rotP t (x, y)) ∂μ| ≤ L * (‖x‖ + ∫ y, ‖y‖ ∂μ) := fun t x => by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint1 : Integrable (fun y : EI => |dirD f (rotP t (x, y))|) μ := by
      refine Integrable.mono' (((integrable_const ‖x‖).add hNy_int).const_mul L)
        ((continuous_dirD hf).comp (continuous_rotP.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).abs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_abs]; exact norm_dirD_rotP_le hL t (x, y))
    calc ∫ y, |dirD f (rotP t (x, y))| ∂μ
        ≤ ∫ y, L * (‖x‖ + ‖y‖) ∂μ := integral_mono hint1 (((integrable_const ‖x‖).add hNy_int).const_mul L)
          fun y => norm_dirD_rotP_le hL t (x, y)
      _ = L * (‖x‖ + ∫ y, ‖y‖ ∂μ) := by
          rw [integral_const_mul, integral_add (integrable_const _) hNy_int, integral_const]; simp
  have hcont_ou : ∀ t, Continuous (ou f t) := fun t => (contDiff_ou hf hε hM hL t).continuous
  have hcont_d : Continuous fun x => ∫ y, dirD f (rotP θ (x, y)) ∂μ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated (bound := fun y : EI => L * (‖x₀‖ + 1 + ‖y‖))
      (Filter.Eventually.of_forall fun x =>
        ((continuous_dirD hf).comp (continuous_rotP.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx =>
        Filter.Eventually.of_forall fun y => by
          have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
            have h1 : ‖x - x₀‖ < 1 := Metric.mem_ball.1 hx
            linarith [norm_sub_norm_le x x₀]
          calc ‖dirD f (rotP θ (x, y))‖ ≤ L * (‖x‖ + ‖y‖) := norm_dirD_rotP_le hL θ (x, y)
            _ ≤ L * (‖x₀‖ + 1 + ‖y‖) := mul_le_mul_of_nonneg_left (by linarith) hL0)
      (((integrable_const (‖x₀‖ + 1)).add hNy_int).const_mul L)
      (Filter.Eventually.of_forall fun y =>
        ((continuous_dirD hf).comp (continuous_rotP.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).continuousAt)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Set.univ)
    (F := fun t x => ou f t x * log (ou f t x))
    (F' := fun t x => (1 + log (ou f t x)) * (∫ y, dirD f (rotP t (x, y)) ∂μ))
    (bound := fun x => Clog * (L * (‖x‖ + ∫ y, ‖y‖ ∂μ)))
    (hs := Filter.univ_mem)
    (hF_meas := Filter.Eventually.of_forall fun t =>
      ((hcont_ou t).mul ((hcont_ou t).log fun x =>
        (hε_pos.trans_le (ou_bounds hf hε hM t x).1).ne')).aestronglyMeasurable)
    (hF_int := Integrable.of_bound
      (((hcont_ou θ).mul ((hcont_ou θ).log fun x =>
        (hε_pos.trans_le (ou_bounds hf hε hM θ x).1).ne')).aestronglyMeasurable)
      (M * max |log ε| |log M|)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hmul_bd _ (ou_bounds hf hε hM θ x).1 (ou_bounds hf hε hM θ x).2))
    (hF'_meas := ((continuous_const.add ((hcont_ou θ).log fun x =>
      (hε_pos.trans_le (ou_bounds hf hε hM θ x).1).ne')).mul hcont_d).aestronglyMeasurable)
    (h_bound := Filter.Eventually.of_forall fun x t _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hlog_bd _ (ou_bounds hf hε hM t x).1 (ou_bounds hf hε hM t x).2)
        (hbd_y t x) (abs_nonneg _) hClog0)
    (bound_integrable := ((hNy_int.add (integrable_const _)).const_mul L).const_mul Clog)
    (h_diff := Filter.Eventually.of_forall fun x t _ => by
      have hpos : 0 < ou f t x := hε_pos.trans_le (ou_bounds hf hε hM t x).1
      have hd1 := hasDerivAt_ou_theta hf hε hM hL t x
      have hd2 : HasDerivAt (fun u : ℝ => u * log u) (1 + log (ou f t x)) (ou f t x) := by
        have := (hasDerivAt_id (ou f t x)).mul (hasDerivAt_log hpos.ne')
        change HasDerivAt (fun u : ℝ => u * log u) (1 * log (ou f t x) + ou f t x * (ou f t x)⁻¹) (ou f t x) at this
        rwa [one_mul, mul_inv_cancel₀ hpos.ne', add_comm] at this
      simpa [Function.comp_def, mul_comm] using hd2.comp t hd1)).2

/-- Step 2 of Gaussian Log-Sobolev: IBP + Cauchy–Schwarz bound on `-φ'(θ)`. -/
private lemma ou_ent_deriv_bound {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ}
    (hε_pos : 0 < ε) (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (π / 2)) :
    -(∫ x, (1 + log (ou f θ x)) * (∫ y, dirD f (rotP θ (x, y)) ∂(stdGaussian EI)) ∂(stdGaussian EI)) ≤
      sin θ * cos θ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 / f z ∂(stdGaussian EI) := by
  set μ := stdGaussian EI
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hsin0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [pi_pos]))
  have hcos0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hou1 : ContDiff ℝ 1 (ou f θ) := contDiff_ou hf hε hM hL θ
  set Clog := 1 + max |log ε| |log M|
  have hClog0 : 0 ≤ Clog := by positivity
  have hlog_bd : ∀ u, ε ≤ u → u ≤ M → |1 + log u| ≤ Clog := fun u hu1 hu2 => by
    have hlu : |log u| ≤ max |log ε| |log M| := abs_le.2
      ⟨by linarith [log_le_log hε_pos hu1, neg_abs_le (log ε), le_max_left |log ε| |log M|],
       by linarith [log_le_log (hε_pos.trans_le hu1) hu2, le_abs_self (log M), le_max_right |log ε| |log M|]⟩
    calc |1 + log u| ≤ |1| + |log u| := abs_add_le _ _
      _ = 1 + |log u| := by rw [abs_one]
      _ ≤ Clog := by linarith
  have hNy_int : Integrable (fun y : EI => ‖y‖) μ := IsGaussian.integrable_id.norm
  have hnorm_prod : Integrable (fun p : EI × EI => ‖p.1‖ + ‖p.2‖) (μ.prod μ) :=
    (hNy_int.comp_fst (ν := μ)).add (hNy_int.comp_snd (μ := μ))
  have hI_int : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2 / f z) μ := by
    have hc : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 / f z :=
      ((hf.continuous_fderiv one_ne_zero).norm.pow 2).div hf.continuous fun z => (hε_pos.trans_le (hε z)).ne'
    refine Integrable.of_bound hc.aestronglyMeasurable (L ^ 2 / ε) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hε_pos.le.trans (hε z)))]
    exact div_le_div₀ (sq_nonneg L) (pow_le_pow_left₀ (norm_nonneg _) (hL z) 2) hε_pos (hε z)
  have hrot_cont : ∀ t : ℝ, Continuous (rotP (E := EI) t) := fun t => by
    have heq : rotP (E := EI) t = ContinuousLinearMap.rotation t := by
      ext p : 1; simp [rotP, ContinuousLinearMap.rotation_apply]
    rw [heq]; exact (ContinuousLinearMap.rotation t).continuous
  have hint_prod1 : Integrable (fun p : EI × EI => (1 + log (ou f θ p.1)) * dirD f (rotP θ p)) (μ.prod μ) := by
    have hc : Continuous fun p : EI × EI => (1 + log (ou f θ p.1)) * dirD f (rotP θ p) :=
      (continuous_const.add ((hou1.continuous.comp continuous_fst).log fun p =>
        (hε_pos.trans_le (ou_bounds hf hε hM θ p.1).1).ne')).mul
        ((continuous_dirD hf).comp (hrot_cont θ))
    refine Integrable.mono' (hnorm_prod.const_mul (Clog * L)) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul (hlog_bd _ (ou_bounds hf hε hM θ p.1).1 (ou_bounds hf hε hM θ p.1).2)
          (norm_dirD_rotP_le hL θ p) (abs_nonneg _) hClog0)
  have hstep1 : ∫ x, (1 + log (ou f θ x)) * (∫ y, dirD f (rotP θ (x, y)) ∂μ) ∂μ =
      ∫ p, (1 + log (ou f θ p.1)) * dirD f (rotP θ p) ∂(μ.prod μ) := by
    rw [integral_prod _ hint_prod1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul]
  have hstep2 : ∫ p, (1 + log (ou f θ p.1)) * dirD f (rotP θ p) ∂(μ.prod μ) =
      ∫ p, (1 + log (ou f θ (rotP (-θ) p).1)) * dirD f p ∂(μ.prod μ) := by
    rw [← integral_rotP_eq hint_prod1 (-θ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [rotP_neg_cancel]
  have hint_prod2 : Integrable (fun p : EI × EI => (1 + log (ou f θ (rotP (-θ) p).1)) * dirD f p) (μ.prod μ) := by
    have hc : Continuous fun p : EI × EI => (1 + log (ou f θ (rotP (-θ) p).1)) * dirD f p :=
      (continuous_const.add ((hou1.continuous.comp (continuous_fst.comp (hrot_cont (-θ)))).log fun p =>
        (hε_pos.trans_le (ou_bounds hf hε hM θ (rotP (-θ) p).1).1).ne')).mul (continuous_dirD hf)
    refine Integrable.mono' ((hNy_int.comp_snd (μ := μ)).const_mul (Clog * L)) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul (hlog_bd _ (ou_bounds hf hε hM θ _).1 (ou_bounds hf hε hM θ _).2)
          (by calc |dirD f p| = ‖fderiv ℝ f p.1 p.2‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ f p.1‖ * ‖p.2‖ := (fderiv ℝ f p.1).le_opNorm _
                _ ≤ L * ‖p.2‖ := mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))
          (abs_nonneg _) hClog0)
  have hibp : ∀ z : EI,
      ∫ w, (1 + log (ou f θ (rotP (-θ) (z, w)).1)) * dirD f (z, w) ∂μ =
        -sin θ * ∫ w, fderiv ℝ (ou f θ) (rotP (-θ) (z, w)).1 (gradR f z) /
          ou f θ (rotP (-θ) (z, w)).1 ∂μ := fun z => by
    set g : EI → ℝ := fun w => 1 + log (ou f θ (cos θ • z - sin θ • w))
    have harg : ∀ w, (rotP (-θ) (z, w)).1 = cos θ • z - sin θ • w := fun w => by
      simp only [rotP, cos_neg, sin_neg, neg_smul, sub_eq_add_neg]
    have hg_eq : ∀ w, (1 + log (ou f θ (rotP (-θ) (z, w)).1)) * dirD f (z, w) =
        g w * inner ℝ (gradR f z) w := fun w => by
      simp only [g, harg, dirD, inner_gradR]
    simp_rw [hg_eq]
    have haff : ContDiff ℝ 1 (fun w : EI => cos θ • z - sin θ • w) := by
      set Lsin : EI →L[ℝ] EI := sin θ • ContinuousLinearMap.id ℝ EI
      exact contDiff_const.sub Lsin.contDiff
    have hg_c1 : ContDiff ℝ 1 g :=
      contDiff_const.add ((hou1.comp haff).log fun w => (hε_pos.trans_le (ou_bounds hf hε hM θ _).1).ne')
    have hg_fderiv : ∀ w v, fderiv ℝ g w v =
        -sin θ * (fderiv ℝ (ou f θ) (cos θ • z - sin θ • w) v / ou f θ (cos θ • z - sin θ • w)) := fun w v => by
      have h1 : HasFDerivAt (fun w' : EI => cos θ • z - sin θ • w')
          (-sin θ • ContinuousLinearMap.id ℝ EI) w := by
        have := (hasFDerivAt_const (𝕜 := ℝ) (cos θ • z) w).sub ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul (sin θ))
        have heq : (0 : EI →L[ℝ] EI) - sin θ • ContinuousLinearMap.id ℝ EI =
            -sin θ • ContinuousLinearMap.id ℝ EI := by ext u; simp [neg_smul]
        rwa [heq] at this
      have h2 : HasFDerivAt (fun w' => ou f θ (cos θ • z - sin θ • w'))
          ((fderiv ℝ (ou f θ) (cos θ • z - sin θ • w)).comp (-sin θ • ContinuousLinearMap.id ℝ EI)) w :=
        (hou1.differentiable one_ne_zero _).hasFDerivAt.comp w h1
      have h3 : HasFDerivAt (fun w' => log (ou f θ (cos θ • z - sin θ • w')))
          ((ou f θ (cos θ • z - sin θ • w))⁻¹ •
            ((fderiv ℝ (ou f θ) (cos θ • z - sin θ • w)).comp (-sin θ • ContinuousLinearMap.id ℝ EI))) w :=
        h2.log (hε_pos.trans_le (ou_bounds hf hε hM θ _).1).ne'
      have h4 : HasFDerivAt g _ w := h3.const_add 1
      rw [h4.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, neg_smul, map_neg]
      ring
    have hg_bd : ∀ w, |g w| ≤ Clog := fun w =>
      hlog_bd _ (ou_bounds hf hε hM θ _).1 (ou_bounds hf hε hM θ _).2
    have hg_fbd : ∀ w, ‖fderiv ℝ g w‖ ≤ L / ε := fun w => by
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hL0 hε_pos.le) fun v => ?_
      rw [Real.norm_eq_abs, hg_fderiv, abs_mul, abs_neg, abs_div,
        abs_of_pos (hε_pos.trans_le (ou_bounds hf hε hM θ _).1)]
      calc |sin θ| * (|fderiv ℝ (ou f θ) (cos θ • z - sin θ • w) v| / ou f θ (cos θ • z - sin θ • w))
          ≤ 1 * ((L * ‖v‖) / ε) := by
            refine mul_le_mul (abs_sin_le_one θ) ?_
              (div_nonneg (abs_nonneg _) (hε_pos.le.trans (ou_bounds hf hε hM θ _).1)) zero_le_one
            refine div_le_div₀ (mul_nonneg hL0 (norm_nonneg v)) ?_ hε_pos (ou_bounds hf hε hM θ _).1
            calc |fderiv ℝ (ou f θ) (cos θ • z - sin θ • w) v|
                = ‖fderiv ℝ (ou f θ) (cos θ • z - sin θ • w) v‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ (ou f θ) (cos θ • z - sin θ • w)‖ * ‖v‖ := (fderiv ℝ (ou f θ) _).le_opNorm _
              _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (norm_fderiv_ou_le hf hε hM hL θ _) (norm_nonneg v)
        _ = L / ε * ‖v‖ := by ring
    rw [gaussian_ibp_std hg_c1 hg_bd hg_fbd (gradR f z)]
    simp_rw [hg_fderiv, harg]
    rw [integral_const_mul]
  have hint_prod3 : Integrable (fun p : EI × EI =>
      fderiv ℝ (ou f θ) p.1 (gradR f (rotP θ p).1) / ou f θ p.1) (μ.prod μ) := by
    have hc : Continuous fun p : EI × EI =>
        fderiv ℝ (ou f θ) p.1 (gradR f (rotP θ p).1) / ou f θ p.1 :=
      (((hou1.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
        ((continuous_gradR hf).comp (continuous_rot_xy θ))).div
        (hou1.continuous.comp continuous_fst) fun p => (hε_pos.trans_le (ou_bounds hf hε hM θ p.1).1).ne'
    refine Integrable.of_bound hc.aestronglyMeasurable (L ^ 2 / ε) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε_pos.trans_le (ou_bounds hf hε hM θ p.1).1)]
    refine div_le_div₀ (sq_nonneg L) ?_ hε_pos (ou_bounds hf hε hM θ p.1).1
    calc |fderiv ℝ (ou f θ) p.1 (gradR f (rotP θ p).1)|
        = ‖fderiv ℝ (ou f θ) p.1 (gradR f (rotP θ p).1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (ou f θ) p.1‖ * ‖gradR f (rotP θ p).1‖ := (fderiv ℝ (ou f θ) p.1).le_opNorm _
      _ ≤ L * L := mul_le_mul (norm_fderiv_ou_le hf hε hM hL θ p.1)
          (by rw [norm_gradR]; exact hL _) (norm_nonneg _) hL0
      _ = L ^ 2 := (sq L).symm
  have hint_prod3_rot : Integrable (fun p : EI × EI =>
      fderiv ℝ (ou f θ) (rotP (-θ) p).1 (gradR f p.1) / ou f θ (rotP (-θ) p).1) (μ.prod μ) := by
    have hc : Continuous fun p : EI × EI =>
        fderiv ℝ (ou f θ) (rotP (-θ) p).1 (gradR f p.1) / ou f θ (rotP (-θ) p).1 :=
      (((hou1.continuous_fderiv one_ne_zero).comp (continuous_fst.comp (hrot_cont (-θ)))).clm_apply
        ((continuous_gradR hf).comp continuous_fst)).div
        (hou1.continuous.comp (continuous_fst.comp (hrot_cont (-θ))))
        fun p => (hε_pos.trans_le (ou_bounds hf hε hM θ _).1).ne'
    refine Integrable.of_bound hc.aestronglyMeasurable (L ^ 2 / ε) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε_pos.trans_le (ou_bounds hf hε hM θ _).1)]
    refine div_le_div₀ (sq_nonneg L) ?_ hε_pos (ou_bounds hf hε hM θ _).1
    calc |fderiv ℝ (ou f θ) (rotP (-θ) p).1 (gradR f p.1)|
        = ‖fderiv ℝ (ou f θ) (rotP (-θ) p).1 (gradR f p.1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (ou f θ) (rotP (-θ) p).1‖ * ‖gradR f p.1‖ := (fderiv ℝ (ou f θ) _).le_opNorm _
      _ ≤ L * L := mul_le_mul (norm_fderiv_ou_le hf hε hM hL θ _)
          (by rw [norm_gradR]; exact hL _) (norm_nonneg _) hL0
      _ = L ^ 2 := (sq L).symm
  have hstep3 : -(∫ x, (1 + log (ou f θ x)) * (∫ y, dirD f (rotP θ (x, y)) ∂μ) ∂μ) =
      sin θ * ∫ x, (∫ y, fderiv ℝ (ou f θ) x (gradR f (cos θ • x + sin θ • y)) ∂μ) / ou f θ x ∂μ := by
    rw [hstep1, hstep2, integral_prod _ hint_prod2]
    simp_rw [hibp]
    rw [integral_const_mul, ← integral_prod _ hint_prod3_rot, neg_mul, neg_neg]
    congr 1
    have hrot : ∫ p, fderiv ℝ (ou f θ) (rotP (-θ) p).1 (gradR f p.1) / ou f θ (rotP (-θ) p).1 ∂(μ.prod μ) =
        ∫ p, fderiv ℝ (ou f θ) p.1 (gradR f (rotP θ p).1) / ou f θ p.1 ∂(μ.prod μ) := by
      rw [← integral_rotP_eq hint_prod3 (-θ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [rotP_neg_cancel]
    rw [hrot, integral_prod _ hint_prod3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [rotP, integral_div]
  have hinner_cs : ∀ x : EI,
      (∫ y, fderiv ℝ (ou f θ) x (gradR f (cos θ • x + sin θ • y)) ∂μ) / ou f θ x ≤
        cos θ * ∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 / f (cos θ • x + sin θ • y) ∂μ := fun x => by
    set W : EI := ∫ y, gradR f (cos θ • x + sin θ • y) ∂μ
    have hgrad_int : Integrable (fun y => gradR f (cos θ • x + sin θ • y)) μ :=
      Integrable.of_bound ((continuous_gradR hf).comp (continuous_rot_y θ x)).aestronglyMeasurable L
        (Filter.Eventually.of_forall fun y => by rw [norm_gradR]; exact hL _)
    have hW_eq : fderiv ℝ (ou f θ) x = cos θ • (InnerProductSpace.toDual ℝ EI W) := by
      rw [(hasFDerivAt_ou hf hε hM hL θ x).fderiv]
      congr 1
      have hcomp := (InnerProductSpace.toDual ℝ EI).toContinuousLinearMap.integral_comp_comm hgrad_int
      change ∫ y, fderiv ℝ f (cos θ • x + sin θ • y) ∂μ = (InnerProductSpace.toDual ℝ EI).toContinuousLinearMap W
      rw [← hcomp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp [gradR]
    have hnum : ∫ y, fderiv ℝ (ou f θ) x (gradR f (cos θ • x + sin θ • y)) ∂μ = cos θ * ‖W‖ ^ 2 := by
      rw [hW_eq]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      rw [integral_const_mul]
      congr 1
      have := (innerSL ℝ W).integral_comp_comm hgrad_int
      simpa [W, real_inner_self_eq_norm_sq] using this
    rw [hnum]
    have ha_int : Integrable (fun y => ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 /
        f (cos θ • x + sin θ • y)) μ := by
      have hc : Continuous fun y => ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 /
          f (cos θ • x + sin θ • y) :=
        (((hf.continuous_fderiv one_ne_zero).comp (continuous_rot_y θ x)).norm.pow 2).div
          (hf.continuous.comp (continuous_rot_y θ x)) fun y => (hε_pos.trans_le (hε _)).ne'
      refine Integrable.of_bound hc.aestronglyMeasurable (L ^ 2 / ε) (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hε_pos.le.trans (hε _)))]
      exact div_le_div₀ (sq_nonneg L) (pow_le_pow_left₀ (norm_nonneg _) (hL _) 2) hε_pos (hε _)
    have hb_int : Integrable (fun y => f (cos θ • x + sin θ • y)) μ :=
      Integrable.of_bound (hf.continuous.comp (continuous_rot_y θ x)).aestronglyMeasurable (max |ε| |M|)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hε (cos θ • x + sin θ • y), neg_abs_le ε, le_max_left |ε| |M|],
            by linarith [hM (cos θ • x + sin θ • y), le_abs_self M, le_max_right |ε| |M|]⟩)
    have hab_int : Integrable (fun y => ‖fderiv ℝ f (cos θ • x + sin θ • y)‖) μ :=
      Integrable.of_bound ((hf.continuous_fderiv one_ne_zero).comp (continuous_rot_y θ x)).norm.aestronglyMeasurable
        L (Filter.Eventually.of_forall fun y => by rw [norm_norm]; exact hL _)
    have hcs : ‖W‖ ^ 2 ≤ (∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 / f (cos θ • x + sin θ • y) ∂μ) *
        ou f θ x := by
      have hW_le : ‖W‖ ≤ ∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ∂μ := by
        calc ‖W‖ ≤ ∫ y, ‖gradR f (cos θ • x + sin θ • y)‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ∂μ := by simp_rw [norm_gradR]
      have hsq : ‖W‖ ^ 2 ≤ (∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ∂μ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hW_le 2
      refine hsq.trans ?_
      set a : EI → ℝ := fun y => ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ / √(f (cos θ • x + sin θ • y))
      set b : EI → ℝ := fun y => √(f (cos θ • x + sin θ • y))
      have ha2 : (fun y => a y ^ 2) = fun y => ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 /
          f (cos θ • x + sin θ • y) := by
        ext y; simp only [a, div_pow, sq_sqrt (hε_pos.le.trans (hε _))]
      have hb2 : (fun y => b y ^ 2) = fun y => f (cos θ • x + sin θ • y) := by
        ext y; simp only [b, sq_sqrt (hε_pos.le.trans (hε _))]
      have hab : (fun y => a y * b y) = fun y => ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ := by
        ext y; simp only [a, b]
        exact div_mul_cancel₀ _ (sqrt_pos.2 (hε_pos.trans_le (hε _))).ne'
      have := sq_integral_mul_le (μ := μ) (a := a) (b := b)
        (by rw [ha2]; exact ha_int) (by rw [hb2]; exact hb_int) (by rw [hab]; exact hab_int)
      rw [ha2, hb2, hab] at this
      exact this
    have hou_pos : 0 < ou f θ x := hε_pos.trans_le (ou_bounds hf hε hM θ x).1
    rw [div_le_iff₀ hou_pos]
    calc cos θ * ‖W‖ ^ 2
        ≤ cos θ * ((∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 / f (cos θ • x + sin θ • y) ∂μ) *
            ou f θ x) := mul_le_mul_of_nonneg_left hcs hcos0
      _ = cos θ * (∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 / f (cos θ • x + sin θ • y) ∂μ) *
            ou f θ x := by ring
  have hint_rhs_prod : Integrable (fun p : EI × EI =>
      ‖fderiv ℝ f (rotP θ p).1‖ ^ 2 / f (rotP θ p).1) (μ.prod μ) := by
    have hc : Continuous fun p : EI × EI => ‖fderiv ℝ f (rotP θ p).1‖ ^ 2 / f (rotP θ p).1 :=
      (((hf.continuous_fderiv one_ne_zero).comp (continuous_rot_xy θ)).norm.pow 2).div
        (hf.continuous.comp (continuous_rot_xy θ)) fun p => (hε_pos.trans_le (hε _)).ne'
    refine Integrable.of_bound hc.aestronglyMeasurable (L ^ 2 / ε) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hε_pos.le.trans (hε _)))]
    exact div_le_div₀ (sq_nonneg L) (pow_le_pow_left₀ (norm_nonneg _) (hL _) 2) hε_pos (hε _)
  rw [hstep3]
  calc sin θ * ∫ x, (∫ y, fderiv ℝ (ou f θ) x (gradR f (cos θ • x + sin θ • y)) ∂μ) / ou f θ x ∂μ
      ≤ sin θ * ∫ x, cos θ * (∫ y, ‖fderiv ℝ f (cos θ • x + sin θ • y)‖ ^ 2 /
          f (cos θ • x + sin θ • y) ∂μ) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ hinner_cs) hsin0
        · have h1 := hint_prod3.integral_prod_left
          exact h1.congr (Filter.Eventually.of_forall fun x => by simp only [rotP, integral_div])
        · exact (hint_rhs_prod.integral_prod_left).const_mul (cos θ)
    _ = sin θ * cos θ * ∫ p, ‖fderiv ℝ f (rotP θ p).1‖ ^ 2 / f (rotP θ p).1 ∂(μ.prod μ) := by
        rw [integral_const_mul, ← mul_assoc]
        congr 1
        rw [integral_prod _ hint_rhs_prod]
        rfl
    _ = sin θ * cos θ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 / f z ∂μ := by
        congr 1
        have h1 : Integrable (fun p : EI × EI => ‖fderiv ℝ f p.1‖ ^ 2 / f p.1) (μ.prod μ) :=
          hI_int.comp_fst μ
        rw [integral_rotP_eq h1 θ]
        change ∫ p : EI × EI, ‖fderiv ℝ f p.1‖ ^ 2 / f p.1 ∂(μ.prod μ) = ∫ z, ‖fderiv ℝ f z‖ ^ 2 / f z ∂μ
        rw [integral_prod _ h1]
        simp [integral_const]

/-- **Gaussian Log-Sobolev Inequality** for bounded `C¹` functions bounded below by `ε > 0`. -/
theorem gaussian_log_sobolev {f : EI → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ}
    (hε_pos : 0 < ε) (hε : ∀ x, ε ≤ f x) (hM : ∀ x, f x ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) :
    ∫ x, f x * log (f x) ∂(stdGaussian EI) -
        (∫ x, f x ∂(stdGaussian EI)) * log (∫ x, f x ∂(stdGaussian EI)) ≤
      (1 / 2 : ℝ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 / f x ∂(stdGaussian EI) := by
  set μ := stdGaussian EI
  set I : ℝ := ∫ z, ‖fderiv ℝ f z‖ ^ 2 / f z ∂μ
  set ψ : ℝ → ℝ := fun θ => (∫ x, ou f θ x * log (ou f θ x) ∂μ) + (1 / 2 : ℝ) * sin θ ^ 2 * I
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ
      ((∫ x, (1 + log (ou f θ x)) * (∫ y, dirD f (rotP θ (x, y)) ∂μ) ∂μ) + sin θ * cos θ * I) θ := fun θ => by
    have hd1 := hasDerivAt_ou_ent hf hε_pos hε hM hL θ
    have hd2 : HasDerivAt (fun t => (1 / 2 : ℝ) * sin t ^ 2 * I) (sin θ * cos θ * I) θ := by
      have h := (((Real.hasDerivAt_sin θ).pow 2).const_mul (1 / 2 : ℝ)).mul_const I
      have heq : (2 : ℝ)⁻¹ * (2 * sin θ * cos θ) * I = sin θ * cos θ * I := by ring
      simpa [heq] using h
    exact hd1.add hd2
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
      (fun θ _ => (hψ_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hψ_deriv θ).differentiableAt.differentiableWithinAt) ?_
    intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hψ_deriv θ).deriv]
    linarith [ou_ent_deriv_bound hf hε_pos hε hM hL ⟨hθ.1.le, hθ.2.le⟩]
  have h0_le : ψ 0 ≤ ψ (π / 2) :=
    hψ_mono ⟨le_refl 0, by positivity⟩ ⟨by positivity, le_refl _⟩ (by positivity)
  have hψ0 : ψ 0 = ∫ x, f x * log (f x) ∂μ := by
    simp only [ψ, ou, cos_zero, sin_zero, one_smul, zero_smul, add_zero, integral_const,
      probReal_univ, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
  have hψpi : ψ (π / 2) = (∫ x, f x ∂μ) * log (∫ x, f x ∂μ) + (1 / 2 : ℝ) * I := by
    simp only [ψ, ou, cos_pi_div_two, sin_pi_div_two, zero_smul, one_smul, zero_add,
      integral_const, probReal_univ, one_pow, mul_one]; rfl
  linarith

/-! ### Herbst's argument for bounded `C¹` functions -/

/-- **Herbst's argument**: for bounded `C¹` `F` with `‖fderiv F‖ ≤ K` and any `l : ℝ`,
`E exp(l (F - E F)) ≤ exp(l² K² / 2)`. -/
private lemma integral_exp_herbst {F : EI → ℝ} (hF : ContDiff ℝ 1 F) {B K : ℝ}
    (hB : ∀ x, |F x| ≤ B) (hK : ∀ x, ‖fderiv ℝ F x‖ ≤ K) (l : ℝ) :
    ∫ x, exp (l * (F x - ∫ y, F y ∂(stdGaussian EI))) ∂(stdGaussian EI) ≤
      exp (l ^ 2 * K ^ 2 / 2) := by
  set μ := stdGaussian EI
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hpos : ∀ {G : EI → ℝ}, ContDiff ℝ 1 G → (∀ x, |G x| ≤ B) → (∀ x, ‖fderiv ℝ G x‖ ≤ K) →
      ∀ t > 0, ∫ x, exp (t * (G x - ∫ y, G y ∂μ)) ∂μ ≤ exp (t ^ 2 * K ^ 2 / 2) := by
    intro G hG hGB hGK t ht
    set Z : ℝ → ℝ := fun s => ∫ x, exp (s * G x) ∂μ
    have hZ_pos : ∀ s, 0 < Z s := fun s => by
      have hbd : ∀ x, exp (-|s| * B) ≤ exp (s * G x) := fun x =>
        exp_le_exp.2 (by
          have := (abs_le.1 (hGB x)).1
          have := (abs_le.1 (hGB x)).2
          rcases le_total 0 s with hs | hs
          · rw [abs_of_nonneg hs]; nlinarith
          · rw [abs_of_nonpos hs]; nlinarith)
      have hint : Integrable (fun x => exp (s * G x)) μ :=
        Integrable.of_bound (continuous_exp.comp (continuous_const.mul hG.continuous)).aestronglyMeasurable
          (exp (|s| * B)) (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (exp_pos _).le]
            exact exp_le_exp.2 (by
              calc s * G x ≤ |s * G x| := le_abs_self _
                _ = |s| * |G x| := abs_mul _ _
                _ ≤ |s| * B := mul_le_mul_of_nonneg_left (hGB x) (abs_nonneg _)))
      have h1 : exp (-|s| * B) ≤ Z s := by
        calc exp (-|s| * B) = ∫ _x, exp (-|s| * B) ∂μ := by simp
          _ ≤ Z s := integral_mono (integrable_const _) hint hbd
      exact lt_of_lt_of_le (exp_pos _) h1
    have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (∫ x, G x * exp (s * G x) ∂μ) s := fun s =>
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Metric.ball s 1)
        (F := fun u x => exp (u * G x))
        (F' := fun u x => G x * exp (u * G x))
        (bound := fun _ => B * exp ((|s| + 1) * B))
        (hs := Metric.ball_mem_nhds s one_pos)
        (hF_meas := Filter.Eventually.of_forall fun u =>
          (continuous_exp.comp (continuous_const.mul hG.continuous)).aestronglyMeasurable)
        (hF_int := Integrable.of_bound
          (continuous_exp.comp (continuous_const.mul hG.continuous)).aestronglyMeasurable
          (exp (|s| * B)) (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (exp_pos _).le]
            exact exp_le_exp.2 (by
              calc s * G x ≤ |s * G x| := le_abs_self _
                _ = |s| * |G x| := abs_mul _ _
                _ ≤ |s| * B := mul_le_mul_of_nonneg_left (hGB x) (abs_nonneg _))))
        (hF'_meas := (hG.continuous.mul
          (continuous_exp.comp (continuous_const.mul hG.continuous))).aestronglyMeasurable)
        (h_bound := Filter.Eventually.of_forall fun x u hu => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          have hu_le : |u| ≤ |s| + 1 := by
            have : |u - s| < 1 := Real.dist_eq u s ▸ Metric.mem_ball.1 hu
            linarith [abs_sub_abs_le_abs_sub u s]
          exact mul_le_mul (hGB x) (exp_le_exp.2 (by
            calc u * G x ≤ |u * G x| := le_abs_self _
              _ = |u| * |G x| := abs_mul _ _
              _ ≤ (|s| + 1) * B := mul_le_mul hu_le (hGB x) (abs_nonneg _) (by positivity)))
            (exp_pos _).le hB0)
        (bound_integrable := integrable_const _)
        (h_diff := Filter.Eventually.of_forall fun x u _ => by
          have := ((hasDerivAt_id u).mul_const (G x)).exp
          change HasDerivAt (fun y => exp (y * G x)) (exp (u * G x) * (1 * G x)) u at this
          rwa [one_mul, mul_comm] at this)).2
    have hlsi : ∀ s > 0, s * (∫ x, G x * exp (s * G x) ∂μ) - Z s * log (Z s) ≤
        (1 / 2 : ℝ) * s ^ 2 * K ^ 2 * Z s := fun s hs => by
      set g : EI → ℝ := fun x => exp (s * G x)
      have hg_c1 : ContDiff ℝ 1 g := (contDiff_const.mul hG).exp
      have hg_lo : ∀ x, exp (-s * B) ≤ g x := fun x =>
        exp_le_exp.2 (by nlinarith [(abs_le.1 (hGB x)).1])
      have hg_hi : ∀ x, g x ≤ exp (s * B) := fun x =>
        exp_le_exp.2 (by nlinarith [(abs_le.1 (hGB x)).2])
      have hg_fderiv : ∀ x, fderiv ℝ g x = (s * g x) • fderiv ℝ G x := fun x => by
        have h1 := ((hG.differentiable one_ne_zero x).hasFDerivAt.const_mul s).exp
        rw [h1.fderiv]
        ext v; simp [g]; ring
      have hg_lip : ∀ x, ‖fderiv ℝ g x‖ ≤ s * exp (s * B) * K := fun x => by
        rw [hg_fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs (exp_pos _))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hg_hi x) hs.le) (hGK x) (norm_nonneg _) (by positivity)
      have hLSI := gaussian_log_sobolev hg_c1 (exp_pos (-s * B)) hg_lo hg_hi hg_lip
      have hlhs : ∫ x, g x * log (g x) ∂μ = s * ∫ x, G x * exp (s * G x) ∂μ := by
        have heq : (fun x => g x * log (g x)) = fun x => s * (G x * exp (s * G x)) := by
          ext x; simp only [g, log_exp]; ring
        rw [heq, integral_const_mul]
      have hrhs : ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ ≤ s ^ 2 * K ^ 2 * Z s := by
        have hpt : ∀ x, ‖fderiv ℝ g x‖ ^ 2 / g x ≤ s ^ 2 * K ^ 2 * g x := fun x => by
          rw [hg_fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs (exp_pos _)), mul_pow, mul_pow]
          have hgx : 0 < g x := exp_pos _
          rw [div_le_iff₀ hgx]
          have h1 : ‖fderiv ℝ G x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hGK x) 2
          calc s ^ 2 * (g x) ^ 2 * ‖fderiv ℝ G x‖ ^ 2
              ≤ s ^ 2 * (g x) ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = s ^ 2 * K ^ 2 * g x * g x := by ring
        have hint1 : Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2 / g x) μ := by
          have hc : Continuous fun x => ‖fderiv ℝ g x‖ ^ 2 / g x :=
            ((hg_c1.continuous_fderiv one_ne_zero).norm.pow 2).div hg_c1.continuous fun x => (exp_pos _).ne'
          refine Integrable.of_bound hc.aestronglyMeasurable ((s * exp (s * B) * K) ^ 2 / exp (-s * B))
            (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (exp_pos _).le)]
          exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hg_lip x) 2) (exp_pos _) (hg_lo x)
        have hint2 : Integrable (fun x => s ^ 2 * K ^ 2 * g x) μ :=
          (Integrable.of_bound hg_c1.continuous.aestronglyMeasurable (exp (s * B))
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (exp_pos _).le]; exact hg_hi x)).const_mul _
        calc ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ
            ≤ ∫ x, s ^ 2 * K ^ 2 * g x ∂μ := integral_mono hint1 hint2 hpt
          _ = s ^ 2 * K ^ 2 * Z s := integral_const_mul _ _
      rw [hlhs] at hLSI
      change s * ∫ x, G x * exp (s * G x) ∂μ - Z s * log (Z s) ≤ (1 / 2 : ℝ) * s ^ 2 * K ^ 2 * Z s
      linarith
    set H : ℝ → ℝ := fun s => log (Z s) / s - (1 / 2 : ℝ) * s * K ^ 2
    have hH_deriv : ∀ s > 0, HasDerivAt H
        (((s * (∫ x, G x * exp (s * G x) ∂μ) - Z s * log (Z s)) / (s ^ 2 * Z s)) -
          (1 / 2 : ℝ) * K ^ 2) s := fun s hs => by
      have hd1 : HasDerivAt (fun u => log (Z u)) ((∫ x, G x * exp (s * G x) ∂μ) / Z s) s :=
        (hZ_deriv s).log (hZ_pos s).ne'
      have hd2 : HasDerivAt (fun u => log (Z u) / u)
          (((∫ x, G x * exp (s * G x) ∂μ) / Z s * s - log (Z s) * 1) / s ^ 2) s :=
        hd1.div (hasDerivAt_id s) hs.ne'
      have hd3 : HasDerivAt (fun u => (1 / 2 : ℝ) * u * K ^ 2) ((1 / 2 : ℝ) * K ^ 2) s := by
        have := ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).mul_const (K ^ 2)
        change HasDerivAt (fun u => (1 / 2 : ℝ) * u * K ^ 2) ((1 / 2 : ℝ) * 1 * K ^ 2) s at this
        rwa [mul_one] at this
      have hsub := hd2.sub hd3
      have hZp : Z s ≠ 0 := (hZ_pos s).ne'
      have heq : ((∫ x, G x * exp (s * G x) ∂μ) / Z s * s - log (Z s) * 1) / s ^ 2 - (1 / 2 : ℝ) * K ^ 2 =
          (s * (∫ x, G x * exp (s * G x) ∂μ) - Z s * log (Z s)) / (s ^ 2 * Z s) - (1 / 2 : ℝ) * K ^ 2 := by
        set A := ∫ x, G x * exp (s * G x) ∂μ
        field_simp
      rwa [heq] at hsub
    have hH_anti : AntitoneOn H (Set.Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun s hs => (hH_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hH_deriv s (by rwa [interior_Ioi] at hs)).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Ioi] at hs
      rw [(hH_deriv s hs).deriv]
      have h1 := hlsi s hs
      have hden : 0 < s ^ 2 * Z s := mul_pos (sq_pos_of_pos hs) (hZ_pos s)
      rw [sub_nonpos, div_le_iff₀ hden]
      linarith
    have hH_lim : Tendsto H (𝓝[>] 0) (𝓝 (∫ x, G x ∂μ)) := by
      have hZ0 : Z 0 = 1 := by simp [Z]
      have hd0 : HasDerivAt (fun u => log (Z u)) (∫ x, G x ∂μ) 0 := by
        have h := (hZ_deriv 0).log (by rw [hZ0]; norm_num)
        simpa [hZ0] using h
      have hslope : Tendsto (fun s => log (Z s) / s) (𝓝[>] 0) (𝓝 (∫ x, G x ∂μ)) := by
        have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun s (hs : 0 < s) => hs.ne'
        have h := (hasDerivAt_iff_tendsto_slope.1 hd0).mono_left (nhdsWithin_mono 0 hsub)
        refine h.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
        simp [slope_def_field, hZ0]
      have hlin : Tendsto (fun s : ℝ => (1 / 2 : ℝ) * s * K ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun s : ℝ => (1 / 2 : ℝ) * s * K ^ 2 :=
          (continuous_const.mul continuous_id).mul continuous_const
        have := hc.tendsto 0
        simp only [mul_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa [H] using hslope.sub hlin
    have hHt_le : H t ≤ ∫ x, G x ∂μ := by
      refine ge_of_tendsto hH_lim ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact hH_anti hs.1 ht hs.2.le
    have hlog_le : log (Z t) ≤ t * (∫ x, G x ∂μ) + t ^ 2 * K ^ 2 / 2 := by
      simp only [H] at hHt_le
      have h1 : log (Z t) / t ≤ ∫ x, G x ∂μ + (1 / 2 : ℝ) * t * K ^ 2 := by linarith
      have h2 := (div_le_iff₀ ht).1 h1
      linarith
    have hZt_le : Z t ≤ exp (t * (∫ x, G x ∂μ) + t ^ 2 * K ^ 2 / 2) := by
      rw [← exp_log (hZ_pos t)]
      exact exp_le_exp.2 hlog_le
    have hfac : ∫ x, exp (t * (G x - ∫ y, G y ∂μ)) ∂μ = exp (-(t * ∫ y, G y ∂μ)) * Z t := by
      have heq : (fun x => exp (t * (G x - ∫ y, G y ∂μ))) =
          fun x => exp (-(t * ∫ y, G y ∂μ)) * exp (t * G x) := by
        ext x; rw [← exp_add]; congr 1; ring
      rw [heq, integral_const_mul]
    rw [hfac]
    calc exp (-(t * ∫ y, G y ∂μ)) * Z t
        ≤ exp (-(t * ∫ y, G y ∂μ)) * exp (t * ∫ y, G y ∂μ + t ^ 2 * K ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hZt_le (exp_pos _).le
      _ = exp (t ^ 2 * K ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · have h := hpos (G := -F) hF.neg (fun x => by simp [hB x])
      (fun x => by rw [fderiv_neg, norm_neg]; exact hK x) (-l) (neg_pos.2 hl)
    have heq : (fun x => exp (-l * ((-F) x - ∫ y, (-F) y ∂μ))) =
        fun x => exp (l * (F x - ∫ y, F y ∂μ)) := by
      ext x; simp only [Pi.neg_apply, integral_neg]; congr 1; ring
    rw [heq] at h
    simpa [neg_sq] using h
  · simp
  · exact hpos hF hB hK l hl

/-! ### Sharp MGF bound and tail inequality for arbitrary Lipschitz functions -/

/-- **Sharp Gaussian MGF bound** for any `K`-Lipschitz `φ : EI → ℝ`:
`E exp(l (φ - E φ)) ≤ exp(l² K² / 2)`. -/
theorem lintegral_exp_lip_sharp {φ : EI → ℝ} {K : ℝ} (hK : 0 ≤ K) (hφ : GaussianComparison.Bridge.IsLip φ K) (l : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (l * (φ y - ∫ x, φ x ∂(stdGaussian EI)))) ∂(stdGaussian EI) ≤
      ENNReal.ofReal (exp (l ^ 2 * K ^ 2 / 2)) := by
  set μ := stdGaussian EI
  set a := l ^ 2 * K ^ 2 / 2
  have hφi := integrable_isLip hK hφ
  have htrunc : ∀ R : ℝ, 0 < R →
      ∫⁻ y, ENNReal.ofReal (exp (l * (max (-R) (min R (φ y)) -
        ∫ x, max (-R) (min R (φ x)) ∂μ))) ∂μ ≤ ENNReal.ofReal (exp a) := fun R hR => by
    set φR : EI → ℝ := fun x => max (-R) (min R (φ x))
    have hφR_bd : ∀ x, |φR x| ≤ R := fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hφR_lip : GaussianComparison.Bridge.IsLip φR K := fun x y => by
      have hmin : |min R (φ x) - min R (φ y)| ≤ |φ x - φ y| := by
        rcases le_total R (φ x) with h1 | h1 <;> rcases le_total R (φ y) with h2 | h2
        · simp [min_eq_left h1, min_eq_left h2]
        · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · simp [min_eq_right h1, min_eq_right h2]
      have hmax : |max (-R) (min R (φ x)) - max (-R) (min R (φ y))| ≤ |min R (φ x) - min R (φ y)| := by
        rcases le_total (-R) (min R (φ x)) with h1 | h1 <;> rcases le_total (-R) (min R (φ y)) with h2 | h2
        · simp [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · simp [max_eq_left h1, max_eq_left h2]
      exact (hmax.trans hmin).trans (hφ x y)
    have hφRi := integrable_isLip hK hφR_lip
    have hδ_bd : ∀ δ > 0, ∫⁻ y, ENNReal.ofReal (exp (l * (φR y - ∫ x, φR x ∂μ))) ∂μ ≤
        ENNReal.ofReal (exp (a + 2 * |l| * K * δ)) := fun δ hδ => by
      set ψ := GaussianComparison.Bridge.molF φR δ
      have hψ1 : ContDiff ℝ 1 ψ := GaussianComparison.Bridge.contDiff_molF hδ hK hφR_lip
      have hψlip := GaussianComparison.Bridge.molF_lip hδ hK hφR_lip
      have hψK : ∀ x, ‖fderiv ℝ ψ x‖ ≤ K := fun x =>
        norm_fderiv_le_of_lip' ℝ hK (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact hψlip y x)
      have happ : ∀ x, |ψ x - φR x| ≤ K * δ := GaussianComparison.Bridge.molF_approx hδ hK hφR_lip
      have hψB : ∀ x, |ψ x| ≤ R + K * δ := fun x => by
        have := abs_sub_abs_le_abs_sub (ψ x) (φR x)
        linarith [hφR_bd x, happ x]
      have hψi := integrable_isLip hK hψlip
      have hmean : |∫ x, ψ x ∂μ - ∫ x, φR x ∂μ| ≤ K * δ := by
        rw [← integral_sub hψi hφRi]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ x, |ψ x - φR x| ∂μ ≤ ∫ _x, K * δ ∂μ := integral_mono (hψi.sub hφRi).abs (integrable_const _) happ
          _ = K * δ := by simp
      have hpt : ∀ y, ENNReal.ofReal (exp (l * (φR y - ∫ x, φR x ∂μ))) ≤
          ENNReal.ofReal (exp (2 * |l| * K * δ)) * ENNReal.ofReal (exp (l * (ψ y - ∫ x, ψ x ∂μ))) := fun y => by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        have h1 : |l * (φR y - ∫ x, φR x ∂μ) - l * (ψ y - ∫ x, ψ x ∂μ)| ≤ |l| * (2 * (K * δ)) := by
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)
          have e : φR y - ∫ x, φR x ∂μ - (ψ y - ∫ x, ψ x ∂μ) = -(ψ y - φR y) + (∫ x, ψ x ∂μ - ∫ x, φR x ∂μ) := by ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]; linarith [happ y]
        linarith [(abs_le.1 h1).2]
      have hψ_exp_int : Integrable (fun y => exp (l * (ψ y - ∫ x, ψ x ∂μ))) μ :=
        Integrable.of_bound
          (continuous_exp.comp (continuous_const.mul (hψ1.continuous.sub continuous_const))).aestronglyMeasurable
          (exp (|l| * (R + K * δ + |∫ x, ψ x ∂μ|)))
          (Filter.Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (exp_pos _).le]
            exact exp_le_exp.2 (by
              calc l * (ψ y - ∫ x, ψ x ∂μ) ≤ |l * (ψ y - ∫ x, ψ x ∂μ)| := le_abs_self _
                _ = |l| * |ψ y - ∫ x, ψ x ∂μ| := abs_mul _ _
                _ ≤ |l| * (|ψ y| + |∫ x, ψ x ∂μ|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
                _ ≤ |l| * (R + K * δ + |∫ x, ψ x ∂μ|) := mul_le_mul_of_nonneg_left (by linarith [hψB y]) (abs_nonneg _)))
      have hherbst : ∫⁻ y, ENNReal.ofReal (exp (l * (ψ y - ∫ x, ψ x ∂μ))) ∂μ ≤ ENNReal.ofReal (exp a) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hψ_exp_int (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (integral_exp_herbst hψ1 hψB hψK l)
      calc ∫⁻ y, ENNReal.ofReal (exp (l * (φR y - ∫ x, φR x ∂μ))) ∂μ
          ≤ ∫⁻ y, ENNReal.ofReal (exp (2 * |l| * K * δ)) * ENNReal.ofReal (exp (l * (ψ y - ∫ x, ψ x ∂μ))) ∂μ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (exp (2 * |l| * K * δ)) * ∫⁻ y, ENNReal.ofReal (exp (l * (ψ y - ∫ x, ψ x ∂μ))) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (exp (2 * |l| * K * δ)) * ENNReal.ofReal (exp a) := by gcongr
        _ = ENNReal.ofReal (exp (a + 2 * |l| * K * δ)) := by
            rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_comm]
    have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (exp (a + 2 * |l| * K * δ))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (exp a))) := by
      have hc : Continuous fun δ : ℝ => ENNReal.ofReal (exp (a + 2 * |l| * K * δ)) :=
        ENNReal.continuous_ofReal.comp (continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id)))
      have := hc.tendsto 0
      simp only [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hδ_bd δ hδ)
  set φn : ℕ → EI → ℝ := fun m x => max (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (φ x))
  have hφn_pt : ∀ x, Tendsto (fun m => φn m x) atTop (𝓝 (φ x)) := fun x => by
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈|φ x|⌉₊) fun m hm => ?_
    have h1 : |φ x| ≤ (m : ℝ) + 1 := by
      have : |φ x| ≤ (⌈|φ x|⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈|φ x|⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    simp only [φn, min_eq_right (abs_le.1 h1).2, max_eq_right (abs_le.1 h1).1]
  have hφn_dom : ∀ m x, ‖φn m x‖ ≤ |φ x| := fun m x => by
    rw [Real.norm_eq_abs]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [φn]
    exact abs_le.2 ⟨by
        rcases le_total (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (φ x)) with h | h
        · rw [max_eq_right h]
          exact le_min (by linarith [abs_nonneg (φ x)]) (neg_abs_le (φ x))
        · rw [max_eq_left h]
          have hmin : min ((m : ℝ) + 1) (φ x) ≤ -((m : ℝ) + 1) := h
          have : φ x ≤ -((m : ℝ) + 1) := by
            rcases le_total ((m : ℝ) + 1) (φ x) with h' | h'
            · rw [min_eq_left h'] at hmin; linarith
            · rwa [min_eq_right h'] at hmin
          linarith [neg_abs_le (φ x)],
      max_le (by linarith [abs_nonneg (φ x)]) ((min_le_right _ _).trans (le_abs_self _))⟩
  have hφn_mean : Tendsto (fun m => ∫ x, φn m x ∂μ) atTop (𝓝 (∫ x, φ x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => |φ x|)
      (fun m => ((continuous_const.max (continuous_const.min (hφ.cont hK))).aestronglyMeasurable))
      hφi.abs (fun m => Filter.Eventually.of_forall (hφn_dom m))
      (Filter.Eventually.of_forall hφn_pt)
  have hpt_lim : ∀ y, Tendsto (fun m => ENNReal.ofReal (exp (l * (φn m y - ∫ x, φn m x ∂μ)))) atTop
      (𝓝 (ENNReal.ofReal (exp (l * (φ y - ∫ x, φ x ∂μ))))) := fun y =>
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul ((hφn_pt y).sub hφn_mean))))
  have hmeas_n : ∀ m, Measurable fun y => ENNReal.ofReal (exp (l * (φn m y - ∫ x, φn m x ∂μ))) := fun m =>
    ENNReal.measurable_ofReal.comp (continuous_exp.comp (continuous_const.mul
      ((continuous_const.max (continuous_const.min (hφ.cont hK))).sub continuous_const))).measurable
  have hfreq : ∀ m : ℕ, ∫⁻ y, ENNReal.ofReal (exp (l * (φn m y - ∫ x, φn m x ∂μ))) ∂μ ≤ ENNReal.ofReal (exp a) :=
    fun m => htrunc ((m : ℝ) + 1) (by positivity)
  calc ∫⁻ y, ENNReal.ofReal (exp (l * (φ y - ∫ x, φ x ∂μ))) ∂μ
      = ∫⁻ y, liminf (fun m => ENNReal.ofReal (exp (l * (φn m y - ∫ x, φn m x ∂μ)))) atTop ∂μ := by
        refine lintegral_congr fun y => (hpt_lim y).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ y, ENNReal.ofReal (exp (l * (φn m y - ∫ x, φn m x ∂μ))) ∂μ) atTop :=
        lintegral_liminf_le hmeas_n
    _ ≤ ENNReal.ofReal (exp a) :=
        liminf_le_of_frequently_le' (Filter.Eventually.of_forall hfreq).frequently

/-- **Sharp Gaussian concentration tail** on `stdGaussian EI`: for `K`-Lipschitz `φ` and `u ≥ 0`,
`P(φ - E φ ≥ u) ≤ exp(-u² / (2 K²))` and `P(φ - E φ ≤ -u) ≤ exp(-u² / (2 K²))`. -/
theorem gaussian_conc_tail_std {φ : EI → ℝ} {K : ℝ} (hK : 0 ≤ K) (hφ : GaussianComparison.Bridge.IsLip φ K)
    {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussian EI).real {x | u ≤ φ x - ∫ y, φ y ∂(stdGaussian EI)} ≤ exp (-u ^ 2 / (2 * K ^ 2)) ∧
    (stdGaussian EI).real {x | φ x - ∫ y, φ y ∂(stdGaussian EI) ≤ -u} ≤ exp (-u ^ 2 / (2 * K ^ 2)) := by
  set μ := stdGaussian EI
  have hupper : ∀ {ψ : EI → ℝ}, GaussianComparison.Bridge.IsLip ψ K →
      μ.real {x | u ≤ ψ x - ∫ y, ψ y ∂μ} ≤ exp (-u ^ 2 / (2 * K ^ 2)) := by
    intro ψ hψ
    rcases hK.lt_or_eq with hKp | rfl
    · set l := u / K ^ 2
      have hl : 0 ≤ l := div_nonneg hu (sq_nonneg K)
      set S := {x : EI | u ≤ ψ x - ∫ y, ψ y ∂μ}
      have hSm : MeasurableSet S :=
        measurableSet_le measurable_const ((hψ.cont hKp.le).measurable.sub measurable_const)
      have hmarkov : ENNReal.ofReal (exp (l * u)) * μ S ≤
          ∫⁻ x, ENNReal.ofReal (exp (l * (ψ x - ∫ y, ψ y ∂μ))) ∂μ := by
        calc ENNReal.ofReal (exp (l * u)) * μ S
            = ∫⁻ _x in S, ENNReal.ofReal (exp (l * u)) ∂μ := by rw [setLIntegral_const]
          _ ≤ ∫⁻ x in S, ENNReal.ofReal (exp (l * (ψ x - ∫ y, ψ y ∂μ))) ∂μ :=
              setLIntegral_mono' hSm fun x hx => ENNReal.ofReal_le_ofReal (exp_le_exp.2
                (mul_le_mul_of_nonneg_left hx hl))
          _ ≤ ∫⁻ x, ENNReal.ofReal (exp (l * (ψ x - ∫ y, ψ y ∂μ))) ∂μ :=
              setLIntegral_le_lintegral _ _
      have hmgf := hmarkov.trans (lintegral_exp_lip_sharp hKp.le hψ l)
      have hreal : exp (l * u) * μ.real S ≤ exp (l ^ 2 * K ^ 2 / 2) := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (exp_pos (l * u)).le, ← ENNReal.toReal_mul]
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmgf
        rwa [ENNReal.toReal_ofReal (exp_pos _).le] at hle
      have hdiv : μ.real S ≤ exp (l ^ 2 * K ^ 2 / 2) / exp (l * u) :=
        (le_div_iff₀' (exp_pos _)).2 hreal
      refine hdiv.trans (le_of_eq ?_)
      rw [← exp_sub]
      congr 1
      simp only [l]
      field_simp [hKp.ne']
      ring
    · have hconst : ∀ x, ψ x = ψ 0 := fun x => by
        have := hψ x 0; simp only [zero_mul] at this
        linarith [abs_nonpos_iff.1 this]
      have hmean : ∫ y, ψ y ∂μ = ψ 0 := by simp_rw [hconst]; simp
      rcases hu.lt_or_eq with hup | rfl
      · have hempty : {x : EI | u ≤ ψ x - ∫ y, ψ y ∂μ} = ∅ := by
          ext x; simp [hconst x, hmean]; linarith
        rw [hempty, measureReal_empty]
        exact (exp_pos _).le
      · simp only [zero_pow two_ne_zero, neg_zero, zero_div, exp_zero]
        exact measureReal_le_one
  refine ⟨hupper hφ, ?_⟩
  have hneg_lip : GaussianComparison.Bridge.IsLip (fun x => -φ x) K := fun x y => by
    rw [neg_sub_neg, abs_sub_comm]; exact hφ x y
  have heq : {x : EI | φ x - ∫ y, φ y ∂μ ≤ -u} = {x : EI | u ≤ -φ x - ∫ y, -φ y ∂μ} := by
    ext x; simp only [Set.mem_ofPred_eq, integral_neg]; constructor <;> intro h <;> linarith
  rw [heq]
  exact hupper hneg_lip

/-- **Sharp Gaussian concentration tail** on `Measure.pi (fun _ : ι => gaussianReal 0 1)` (`gaussV 1`). -/
theorem gaussian_conc_tail_gaussV {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i : ι, (x i - y i) ^ 2)) :
    Continuous F ∧ Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
    ∀ u ≥ 0,
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
          {x | u ≤ F x - ∫ y, F y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)} ≤
        exp (-u ^ 2 / (2 * K ^ 2)) ∧
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
          {x | F x - ∫ y, F y ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ -u} ≤
        exp (-u ^ 2 / (2 * K ^ 2)) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set φ : EI → ℝ := fun x => F (WithLp.ofLp x)
  have hφ : GaussianComparison.Bridge.IsLip φ K := fun a b => by
    refine (hF _ _).trans (le_of_eq ?_)
    rw [EuclideanSpace.norm_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have htoLp_cont : Continuous (WithLp.toLp 2 : (ι → ℝ) → EI) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous
  have hmap : γ.map (WithLp.toLp 2 : (ι → ℝ) → EI) = stdGaussian EI := by
    have hpi : (gaussPi (Fintype.card ι)).map (fun y : Fin (Fintype.card ι) → ℝ => fun i : ι => y (e i)) = γ := by
      have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e.symm
      convert hmp.map_eq using 1
      congr 1; ext y i
      have h1 := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm y (e i)
      simpa [MeasurableEquiv.piCongrLeft] using h1.symm
    rw [← hpi, Measure.map_map htoLp_cont.measurable (continuous_pi fun i => continuous_apply (e i)).measurable]
    exact map_pi_equiv_eq_stdGaussian e
  have hφc : Continuous φ := hφ.cont hK
  have hφi : Integrable φ (stdGaussian EI) := integrable_isLip hK hφ
  rw [← hmap] at hφi
  have hFi : Integrable F γ :=
    (integrable_map_measure hφc.aestronglyMeasurable htoLp_cont.measurable.aemeasurable).1 hφi
  have hmean : ∫ y, F y ∂γ = ∫ y, φ y ∂(stdGaussian EI) := by
    rw [← hmap, integral_map htoLp_cont.measurable.aemeasurable hφc.aestronglyMeasurable]
  refine ⟨hφc.comp htoLp_cont, hFi, fun u hu => ?_⟩
  have htail := gaussian_conc_tail_std hK hφ hu
  have hS1 : MeasurableSet {z : EI | u ≤ φ z - ∫ y, φ y ∂(stdGaussian EI)} :=
    measurableSet_le measurable_const (hφc.measurable.sub measurable_const)
  have hS2 : MeasurableSet {z : EI | φ z - ∫ y, φ y ∂(stdGaussian EI) ≤ -u} :=
    measurableSet_le (hφc.measurable.sub measurable_const) measurable_const
  constructor
  · have heq : γ.real {x | u ≤ F x - ∫ y, F y ∂γ} =
        (stdGaussian EI).real {z | u ≤ φ z - ∫ y, φ y ∂(stdGaussian EI)} := by
      rw [hmean, Measure.real, Measure.real]
      congr 1
      have h1 := Measure.map_apply htoLp_cont.measurable hS1 (μ := γ)
      rw [hmap] at h1
      exact h1.symm
    rw [heq]; exact htail.1
  · have heq : γ.real {x | F x - ∫ y, F y ∂γ ≤ -u} =
        (stdGaussian EI).real {z | φ z - ∫ y, φ y ∂(stdGaussian EI) ≤ -u} := by
      rw [hmean, Measure.real, Measure.real]
      congr 1
      have h1 := Measure.map_apply htoLp_cont.measurable hS2 (μ := γ)
      rw [hmap] at h1
      exact h1.symm
    rw [heq]; exact htail.2

/-- **Gaussian MGF bound** on `Measure.pi (fun _ : ι => gaussianReal 0 1)`: for `K`-Lipschitz `F` and any `l`,
`exp(l F)` is integrable and `E exp(l(F − E F)) ≤ exp(l² K²/2)`. -/
theorem gaussian_mgf_gaussV {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i : ι, (x i - y i) ^ 2)) (l : ℝ) :
    Integrable (fun x => exp (l * F x)) (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
    ∫ x, exp (l * (F x - ∫ y, F y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ exp (l ^ 2 * K ^ 2 / 2) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set φ : EI → ℝ := fun x => F (WithLp.ofLp x)
  have hφ : GaussianComparison.Bridge.IsLip φ K := fun a b => by
    refine (hF _ _).trans (le_of_eq ?_)
    rw [EuclideanSpace.norm_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have htoLp_cont : Continuous (WithLp.toLp 2 : (ι → ℝ) → EI) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous
  have hmap : γ.map (WithLp.toLp 2 : (ι → ℝ) → EI) = stdGaussian EI := by
    have hpi : (gaussPi (Fintype.card ι)).map (fun y : Fin (Fintype.card ι) → ℝ => fun i : ι => y (e i)) = γ := by
      have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e.symm
      convert hmp.map_eq using 1
      congr 1; ext y i
      have h1 := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm y (e i)
      simpa [MeasurableEquiv.piCongrLeft] using h1.symm
    rw [← hpi, Measure.map_map htoLp_cont.measurable (continuous_pi fun i => continuous_apply (e i)).measurable]
    exact map_pi_equiv_eq_stdGaussian e
  have hφc : Continuous φ := hφ.cont hK
  have hmean : ∫ y, F y ∂γ = ∫ y, φ y ∂(stdGaussian EI) := by
    rw [← hmap, integral_map htoLp_cont.measurable.aemeasurable hφc.aestronglyMeasurable]
  set c := ∫ y, φ y ∂(stdGaussian EI)
  have hl := lintegral_exp_lip_sharp hK hφ l
  have hgc : Continuous fun z : EI => exp (l * (φ z - c)) := (continuous_const.mul (hφc.sub continuous_const)).rexp
  -- transfer the lintegral to `γ`
  have hlin : ∫⁻ x, ENNReal.ofReal (exp (l * (F x - c))) ∂γ =
      ∫⁻ z, ENNReal.ofReal (exp (l * (φ z - c))) ∂(stdGaussian EI) := by
    rw [← hmap, lintegral_map (f := fun z : EI => ENNReal.ofReal (exp (l * (φ z - c))))
      (ENNReal.measurable_ofReal.comp hgc.measurable) htoLp_cont.measurable]
  have hFc : Continuous F := by
    have : F = φ ∘ (WithLp.toLp 2 : (ι → ℝ) → EI) := by funext x; rfl
    rw [this]; exact hφc.comp htoLp_cont
  have hmeas : Continuous fun x => exp (l * (F x - c)) := (continuous_const.mul (hFc.sub continuous_const)).rexp
  have hint : Integrable (fun x => exp (l * (F x - c))) γ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : (fun x => ‖exp (l * (F x - c))‖ₑ) = fun x => ENNReal.ofReal (exp (l * (F x - c))) := by
      funext x; rw [Real.eNorm_eq_ofReal (exp_pos _).le]
    rw [this, hlin]
    exact lt_of_le_of_lt hl ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · have e1 : (fun x => exp (l * F x)) = fun x => exp (l * c) * exp (l * (F x - c)) := by
      funext x; rw [← exp_add]; ring_nf
    rw [e1]; exact hint.const_mul _
  · rw [hmean]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (exp_pos _).le)
      hmeas.aestronglyMeasurable, hlin]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
    rwa [ENNReal.toReal_ofReal (exp_pos _).le] at this

/-- **Variance bound** for `K`-Lipschitz `F : (ι → ℝ) → ℝ` under `Measure.pi (fun _ : ι => gaussianReal 0 1)`:
`E[(F - E F)²] ≤ 4 K² exp(1/2)` (and `(F - E F)²` is integrable). -/
theorem gaussian_var_le_gaussV {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i : ι, (x i - y i) ^ 2)) :
    Integrable (fun x => (F x - ∫ y, F y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) ^ 2)
      (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
    ∫ x, (F x - ∫ y, F y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) ^ 2
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ 4 * K ^ 2 * exp (1 / 2) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set φ : EI → ℝ := fun x => F (WithLp.ofLp x)
  have hφ : GaussianComparison.Bridge.IsLip φ K := fun a b => by
    refine (hF _ _).trans (le_of_eq ?_)
    rw [EuclideanSpace.norm_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have htoLp_cont : Continuous (WithLp.toLp 2 : (ι → ℝ) → EI) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous
  have hmap : γ.map (WithLp.toLp 2 : (ι → ℝ) → EI) = stdGaussian EI := by
    have hpi : (gaussPi (Fintype.card ι)).map (fun y : Fin (Fintype.card ι) → ℝ => fun i : ι => y (e i)) = γ := by
      have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e.symm
      convert hmp.map_eq using 1
      congr 1; ext y i
      have h1 := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm y (e i)
      simpa [MeasurableEquiv.piCongrLeft] using h1.symm
    rw [← hpi, Measure.map_map htoLp_cont.measurable (continuous_pi fun i => continuous_apply (e i)).measurable]
    exact map_pi_equiv_eq_stdGaussian e
  have hφc : Continuous φ := hφ.cont hK
  have hmean : ∫ y, F y ∂γ = ∫ y, φ y ∂(stdGaussian EI) := by
    rw [← hmap, integral_map htoLp_cont.measurable.aemeasurable hφc.aestronglyMeasurable]
  set m := ∫ y, φ y ∂(stdGaussian EI)
  have hsq_std : Integrable (fun z => (φ z - m) ^ 2) (stdGaussian EI) ∧
      ∫ z, (φ z - m) ^ 2 ∂(stdGaussian EI) ≤ 4 * K ^ 2 * exp (1 / 2) := by
    rcases hK.lt_or_eq with hKp | rfl
    · have hpt : ∀ z : EI, ENNReal.ofReal ((φ z - m) ^ 2) ≤
          ENNReal.ofReal (2 * K ^ 2) *
            (ENNReal.ofReal (exp ((1 / K) * (φ z - m))) + ENNReal.ofReal (exp (-(1 / K) * (φ z - m)))) := fun z => by
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set u := (1 / K) * (φ z - m)
        have hu : u ^ 2 ≤ 2 * (exp u + exp (-u)) := by
          rcases le_total 0 u with hu0 | hu0
          · have h1 := Real.sum_le_exp_of_nonneg hu0 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1
            linarith [exp_pos (-u)]
          · have h1 := Real.sum_le_exp_of_nonneg (neg_nonneg.2 hu0) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h1
            linarith [exp_pos u]
        have hsq : (φ z - m) ^ 2 = K ^ 2 * u ^ 2 := by simp only [u]; field_simp [hKp.ne']
        rw [hsq]
        have hneg : -(1 / K) * (φ z - m) = -u := by simp only [u]; ring
        rw [hneg]
        nlinarith [sq_nonneg K]
      have hmgf1 := lintegral_exp_lip_sharp hKp.le hφ (1 / K)
      have hmgf2 := lintegral_exp_lip_sharp hKp.le hφ (-(1 / K))
      have hlin : ∫⁻ z, ENNReal.ofReal ((φ z - m) ^ 2) ∂(stdGaussian EI) ≤
          ENNReal.ofReal (4 * K ^ 2 * exp (1 / 2)) := by
        have hm1 : Measurable fun z : EI => ENNReal.ofReal (exp ((1 / K) * (φ z - m))) :=
          ENNReal.measurable_ofReal.comp (continuous_exp.comp (continuous_const.mul (hφc.sub continuous_const))).measurable
        have hm2 : Measurable fun z : EI => ENNReal.ofReal (exp (-(1 / K) * (φ z - m))) :=
          ENNReal.measurable_ofReal.comp (continuous_exp.comp (continuous_const.mul (hφc.sub continuous_const))).measurable
        calc ∫⁻ z, ENNReal.ofReal ((φ z - m) ^ 2) ∂(stdGaussian EI)
            ≤ ∫⁻ z, ENNReal.ofReal (2 * K ^ 2) *
                (ENNReal.ofReal (exp ((1 / K) * (φ z - m))) + ENNReal.ofReal (exp (-(1 / K) * (φ z - m)))) ∂(stdGaussian EI) :=
              lintegral_mono hpt
          _ = ENNReal.ofReal (2 * K ^ 2) *
                ((∫⁻ z, ENNReal.ofReal (exp ((1 / K) * (φ z - m))) ∂(stdGaussian EI)) +
                 (∫⁻ z, ENNReal.ofReal (exp (-(1 / K) * (φ z - m))) ∂(stdGaussian EI))) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
          _ ≤ ENNReal.ofReal (2 * K ^ 2) *
                (ENNReal.ofReal (exp ((1 / K) ^ 2 * K ^ 2 / 2)) + ENNReal.ofReal (exp ((-(1 / K)) ^ 2 * K ^ 2 / 2))) := by
              gcongr
          _ = ENNReal.ofReal (4 * K ^ 2 * exp (1 / 2)) := by
              have h1 : (1 / K) ^ 2 * K ^ 2 / 2 = 1 / 2 := by field_simp [hKp.ne']
              have h2 : (-(1 / K)) ^ 2 * K ^ 2 / 2 = 1 / 2 := by field_simp [hKp.ne']
              rw [h1, h2, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      have hint : Integrable (fun z => (φ z - m) ^ 2) (stdGaussian EI) := by
        refine ⟨((hφc.sub continuous_const).pow 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
      refine ⟨hint, ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hlin
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlin
    · have hconst : ∀ z, φ z = φ 0 := fun z => by
        have := hφ z 0; simp only [zero_mul] at this
        linarith [abs_nonpos_iff.1 this]
      have hm0 : m = φ 0 := by simp [m, hconst]
      have hzero : (fun z => (φ z - m) ^ 2) = fun _ => (0 : ℝ) := by ext z; simp [hconst z, hm0]
      rw [hzero]
      exact ⟨integrable_const 0, by simp⟩
  have hcont_sq : Continuous fun z : EI => (φ z - m) ^ 2 := (hφc.sub continuous_const).pow 2
  have hint_γ : Integrable (fun x => (F x - ∫ y, F y ∂γ) ^ 2) γ := by
    rw [hmean]
    have h1 := hsq_std.1
    rw [← hmap] at h1
    exact (integrable_map_measure hcont_sq.aestronglyMeasurable htoLp_cont.measurable.aemeasurable).1 h1
  refine ⟨hint_γ, ?_⟩
  have heq : ∫ x, (F x - ∫ y, F y ∂γ) ^ 2 ∂γ = ∫ z, (φ z - m) ^ 2 ∂(stdGaussian EI) := by
    rw [hmean, ← hmap, integral_map htoLp_cont.measurable.aemeasurable hcont_sq.aestronglyMeasurable]
  rw [heq]
  exact hsq_std.2

end GaussianComparison.Gauss
