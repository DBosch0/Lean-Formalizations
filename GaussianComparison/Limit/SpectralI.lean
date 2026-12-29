/-
Paper III, `sec:spectral`: `thm:spectral` (i), concentration of `V₁` given `𝔖 = σ(Δ, det U, det V)`.

**Status: proved, no sorry** (`thm_spectral_i`, with `c₀ = 1/96`).

**Correction to the paper.** The paper states the bound `exp(−c₀t²/(c n s_max²))` for all `n`, `p`. Its proof
applies the logarithmic Sobolev inequality of the *smaller* of `SO(n)`, `SO(p)` and takes it to be `SO(p)`, i.e. it
assumes `p ≤ n`. For `n ≪ p` the bound is false: with `n = 3`, a single `L = √3 e₁` and a dense code `R`
(an `δ`-net of the `√p`-sphere), `V₁ ≈ −√(3p) |Δᵀu|` with `u = Uᵀe₁` uniform on `S²`. On the positive-probability
event that the singular values of `Δ` are near `(s, s/10, s/10)`, `V₁` fluctuates by order `s√p` with probability of
order one, while the bound forces `P(|V₁ − E_𝔖V₁| ≥ δ s √p) ≤ 2 exp(−c₀δ²p/3)`. The statement below has
`n + p` in place of `n`; for `p ≤ n` this is the paper's bound with `c₀` halved.

Route: the joint law of `(𝔖, (U, V))` is the law of `𝔖` composed with the kernel `svdKer`: given `𝔖`, `U` and `V`
are independent and Haar on the cosets `{det = det U}`, `{det = det V}` (`joint_law`, `lintegral_kU`,
`cosetHaar_restrict`), so `condP_tail_eq` reduces the conditional tail to a tail under `svdKer`. `V₁` is
`s√(cnp)`-Lipschitz in each of `U`, `V` (`V1X_lip_left`, `V1X_lip_right`); concentration on each coset
(`cosetHaar_mgf`, `Limit/HaarConc.lean`) tensorises (`prod_mgf`) to `E_𝔖 e^{λ(V₁−E_𝔖V₁)} ≤ e^{24λ²s²c(n+p)}`,
and Chernoff (`chernoff_prod`, `tail_coset`) gives the bound with `c₀ = 1/96`.
-/
import GaussianComparison.Limit.HaarConc

open MeasureTheory Matrix Set Real ProbabilityTheory Filter Topology
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

/-! ### Haar measure on `O(n)` given the determinant -/

/-- Given `det = d`, a Haar law on `O(n)` is a Haar law on the coset `{det = d}` of `SO(n)`. -/
lemma cosetHaar_restrict {n : ℕ} {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) {d : ℝ}
    (hd : η {O | O.det = d} ≠ 0) :
    ∃ O₀, CosetHaar n ((η {O | O.det = d})⁻¹ • η.restrict {O | O.det = d}) O₀ := by
  have := hη.prob
  set S : Set (Matrix (Fin n) (Fin n) ℝ) := {O | O.det = d}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_det_mat measurable_const
  have hnull : η {O | O ∉ orthogonalGroup (Fin n) ℝ} = 0 := ae_iff.1 hη.supp
  obtain ⟨O₀, hO₀S, hO₀o⟩ : ∃ O₀ ∈ S, O₀ ∈ orthogonalGroup (Fin n) ℝ := by
    by_contra hc
    push_neg at hc
    exact hd (measure_mono_null (fun O hO => hc O hO) hnull)
  have hO₀ : O₀ᵀ * O₀ = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hO₀o)
  have hd2 : d * d = 1 := by
    have := congrArg det hO₀
    rw [det_mul, det_transpose, det_one] at this
    rw [← hO₀S]; exact this
  refine ⟨O₀, ⟨?_⟩, hO₀, ?_, fun Q hQ => ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hd (measure_ne_top _ _)
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_restrict_iff' hS]
    refine hη.supp.mono fun O hO hOS => ⟨O * O₀ᵀ, ?_, ?_⟩
    · have hOo : Oᵀ * O = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hO)
      refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
      · change O * O₀ᵀ * (O * O₀ᵀ)ᵀ = 1
        rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc O₀ᵀ, hO₀, Matrix.one_mul]
        exact (mem_orthogonalGroup_iff _ _).1 hO
      · rw [det_mul, det_transpose, show O.det = d from hOS, show O₀.det = d from hO₀S]; exact hd2
    · rw [Matrix.mul_assoc, hO₀, Matrix.mul_one]
  · have hQm : Measurable fun O : Matrix (Fin n) (Fin n) ℝ => Q * O := measurable_mul_left_mat Q
    have hpre : (fun O : Matrix (Fin n) (Fin n) ℝ => Q * O) ⁻¹' S = S := by
      ext O
      simp only [S, Set.mem_preimage, Set.mem_setOf_eq, det_mul, (mem_specialOrthogonalGroup_iff.1 hQ).2, one_mul]
    rw [Measure.map_smul, ← hpre, ← Measure.restrict_map hQm hS, hpre,
      hη.inv Q (mem_specialOrthogonalGroup_iff.1 hQ).1]
    exact hQm.aemeasurable

/-! ### Tensorisation -/

/-- `cosetHaar_mgf` without continuity: extend `f` from the coset by McShane. -/
lemma cosetHaar_mgf' {n : ℕ} {μ : Measure (Matrix (Fin n) (Fin n) ℝ)} {O₀ : Matrix (Fin n) (Fin n) ℝ}
    (hμ : CosetHaar n μ O₀) (hn : 1 ≤ n) {f : Matrix (Fin n) (Fin n) ℝ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |f x - f y| ≤ L * ‖x - y‖) (l : ℝ) :
    ∫ O, Real.exp (l * (f O - ∫ x, f x ∂μ)) ∂μ ≤ Real.exp (24 * l ^ 2 * L ^ 2 / n) := by
  have hlo : LipschitzOnWith L.toNNReal f (coset O₀) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0]; exact hL x hx y hy
  obtain ⟨g, hg, hfg⟩ := hlo.extend_real
  have hgL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |g x - g y| ≤ L * ‖x - y‖ := fun x hx y hy => by
    rw [← hfg hx, ← hfg hy]; exact hL x hx y hy
  have hm : ∫ x, g x ∂μ = ∫ x, f x ∂μ := integral_eq_of_coset hμ fun x hx => (hfg hx).symm
  have h := cosetHaar_mgf hμ hn hL0 hg.continuous hgL l
  rw [hm] at h
  refine le_of_eq_of_le (integral_eq_of_coset hμ fun x hx => ?_) h
  rw [hfg hx]

lemma coset_dist_le {n : ℕ} {O₀ x : Matrix (Fin n) (Fin n) ℝ} (hO₀ : O₀ᵀ * O₀ = 1) (hx : x ∈ coset O₀) :
    ‖x - O₀‖ ≤ 2 * √n := by
  have hO₀c : O₀ ∈ coset O₀ := ⟨1, Submonoid.one_mem _, (Matrix.one_mul _).symm⟩
  have h1 : ‖x‖ = √n := by rw [← norm_coset hO₀ hx, Real.sqrt_sq (norm_nonneg _)]
  have h2 : ‖O₀‖ = √n := by rw [← norm_coset hO₀ hO₀c, Real.sqrt_sq (norm_nonneg _)]
  have := norm_sub_le x O₀
  linarith

/-- **Tensorisation** of the coset bounds over two independent factors. -/
lemma prod_mgf {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {μ : Measure (Matrix (Fin n) (Fin n) ℝ)}
    {ν : Measure (Matrix (Fin p) (Fin p) ℝ)} {O₀ : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin p) (Fin p) ℝ}
    (hμ : CosetHaar n μ O₀) (hν : CosetHaar p ν W₀) {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℝ → ℝ}
    (hF : Continuous fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ => F z.1 z.2) {L₁ L₂ : ℝ}
    (hL₁0 : 0 ≤ L₁) (hL₂0 : 0 ≤ L₂)
    (hL₁ : ∀ W ∈ coset W₀, ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |F x W - F y W| ≤ L₁ * ‖x - y‖)
    (hL₂ : ∀ O ∈ coset O₀, ∀ x ∈ coset W₀, ∀ y ∈ coset W₀, |F O x - F O y| ≤ L₂ * ‖x - y‖) (l : ℝ) :
    ∫ O, ∫ W, Real.exp (l * (F O W - ∫ O', ∫ W', F O' W' ∂ν ∂μ)) ∂ν ∂μ ≤
      Real.exp (24 * l ^ 2 * (L₁ ^ 2 / n + L₂ ^ 2 / p)) := by
  have := hμ.prob
  have := hν.prob
  have hO₀c : O₀ ∈ coset O₀ := ⟨1, Submonoid.one_mem _, (Matrix.one_mul _).symm⟩
  have hW₀c : W₀ ∈ coset W₀ := ⟨1, Submonoid.one_mem _, (Matrix.one_mul _).symm⟩
  set B := |F O₀ W₀| + L₁ * (2 * √n) + L₂ * (2 * √p)
  have hB : ∀ O ∈ coset O₀, ∀ W ∈ coset W₀, |F O W| ≤ B := fun O hO W hW => by
    have h1 := hL₁ W hW O hO O₀ hO₀c
    have h2 := hL₂ O₀ hO₀c W hW W₀ hW₀c
    have h3 := mul_le_mul_of_nonneg_left (coset_dist_le hμ.orth hO) hL₁0
    have h4 := mul_le_mul_of_nonneg_left (coset_dist_le hν.orth hW) hL₂0
    have := abs_sub_abs_le_abs_sub (F O W) (F O₀ W₀)
    have : |F O W - F O₀ W₀| ≤ |F O W - F O₀ W| + |F O₀ W - F O₀ W₀| := abs_sub_le _ _ _
    linarith
  set g : Matrix (Fin n) (Fin n) ℝ → ℝ := fun O => ∫ W, F O W ∂ν with hg
  have hgm : StronglyMeasurable g :=
    StronglyMeasurable.integral_prod_right' (f := fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      F z.1 z.2) hF.stronglyMeasurable
  have hgB : ∀ O ∈ coset O₀, |g O| ≤ B := fun O hO => by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun W => F O W) (C := B)
      (hν.supp.mono fun W hW => by rw [Real.norm_eq_abs]; exact hB O hO W hW)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hFc : ∀ O, Continuous fun W => F O W := fun O => hF.comp (continuous_const.prodMk continuous_id)
  have hFi : ∀ O ∈ coset O₀, Integrable (fun W => F O W) ν := fun O hO =>
    Integrable.of_bound (C := B) (hFc O).aestronglyMeasurable
      (hν.supp.mono fun W hW => by rw [Real.norm_eq_abs]; exact hB O hO W hW)
  have hgL : ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |g x - g y| ≤ L₁ * ‖x - y‖ := fun x hx y hy => by
    simp only [hg]
    rw [← integral_sub (hFi x hx) (hFi y hy)]
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun W => F x W - F y W) (C := L₁ * ‖x - y‖)
      (hν.supp.mono fun W hW => by rw [Real.norm_eq_abs]; exact hL₁ W hW x hx y hy)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  set M := ∫ O', ∫ W', F O' W' ∂ν ∂μ
  have hM : M = ∫ O, g O ∂μ := rfl
  have houter := cosetHaar_mgf' hμ hn hL₁0 hgL l
  rw [← hM] at houter
  set C₂ := Real.exp (24 * l ^ 2 * L₂ ^ 2 / p)
  have hpt : ∀ᵐ O ∂μ, ∫ W, Real.exp (l * (F O W - M)) ∂ν ≤ Real.exp (l * (g O - M)) * C₂ := by
    refine hμ.supp.mono fun O hO => ?_
    have hin := cosetHaar_mgf hν hp hL₂0 (hFc O) (hL₂ O hO) l
    have e : ∀ W, Real.exp (l * (F O W - M)) = Real.exp (l * (g O - M)) * Real.exp (l * (F O W - g O)) :=
      fun W => by rw [← Real.exp_add]; ring_nf
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
  have hexpi : Integrable (fun O => Real.exp (l * (g O - M))) μ := by
    refine Integrable.of_bound (C := Real.exp (|l| * (B + |M|)))
      ((Real.continuous_exp.comp_stronglyMeasurable ((hgm.sub stronglyMeasurable_const).const_mul l))).aestronglyMeasurable
      (hμ.supp.mono fun O hO => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    linarith [hgB O hO]
  calc ∫ O, ∫ W, Real.exp (l * (F O W - M)) ∂ν ∂μ ≤ ∫ O, Real.exp (l * (g O - M)) * C₂ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun O => integral_nonneg fun W => (Real.exp_pos _).le)
          (hexpi.mul_const _) hpt
    _ = (∫ O, Real.exp (l * (g O - M)) ∂μ) * C₂ := integral_mul_const _ _
    _ ≤ Real.exp (24 * l ^ 2 * L₁ ^ 2 / n) * C₂ := mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma ae_coset_prod {n p : ℕ} {μ : Measure (Matrix (Fin n) (Fin n) ℝ)} {ν : Measure (Matrix (Fin p) (Fin p) ℝ)}
    {O₀ : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin p) (Fin p) ℝ} (hμ : CosetHaar n μ O₀) (hν : CosetHaar p ν W₀) :
    ∀ᵐ y ∂(μ.prod ν), y.1 ∈ coset O₀ ∧ y.2 ∈ coset W₀ := by
  have := hμ.prob
  have := hν.prob
  have h1 : ∀ᵐ y ∂(μ.prod ν), y.1 ∈ coset O₀ :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact hμ.supp)
  have h2 : ∀ᵐ y ∂(μ.prod ν), y.2 ∈ coset W₀ :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hν.supp)
  filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, hy2⟩

/-- **Chernoff** on a product of cosets: `ρ(F − E F ≥ t) ≤ exp(−t²/(96 K² (1/n + 1/p)))`. -/
lemma chernoff_prod {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {μ : Measure (Matrix (Fin n) (Fin n) ℝ)}
    {ν : Measure (Matrix (Fin p) (Fin p) ℝ)} {O₀ : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin p) (Fin p) ℝ}
    (hμ : CosetHaar n μ O₀) (hν : CosetHaar p ν W₀) {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℝ → ℝ}
    (hF : Continuous fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ => F z.1 z.2) {K : ℝ}
    (hK0 : 0 ≤ K)
    (hL₁ : ∀ W ∈ coset W₀, ∀ x ∈ coset O₀, ∀ y ∈ coset O₀, |F x W - F y W| ≤ K * ‖x - y‖)
    (hL₂ : ∀ O ∈ coset O₀, ∀ x ∈ coset W₀, ∀ y ∈ coset W₀, |F O x - F O y| ≤ K * ‖x - y‖) {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod ν).real {y | t ≤ F y.1 y.2 - ∫ y', F y'.1 y'.2 ∂(μ.prod ν)} ≤
      Real.exp (-t ^ 2 / (96 * K ^ 2 * (1 / n + 1 / p))) := by
  have := hμ.prob
  have := hν.prob
  have hO₀c : O₀ ∈ coset O₀ := ⟨1, Submonoid.one_mem _, (Matrix.one_mul _).symm⟩
  have hW₀c : W₀ ∈ coset W₀ := ⟨1, Submonoid.one_mem _, (Matrix.one_mul _).symm⟩
  set B := |F O₀ W₀| + K * (2 * √n) + K * (2 * √p)
  have hB : ∀ O ∈ coset O₀, ∀ W ∈ coset W₀, |F O W| ≤ B := fun O hO W hW => by
    have h1 := hL₁ W hW O hO O₀ hO₀c
    have h2 := hL₂ O₀ hO₀c W hW W₀ hW₀c
    have h3 := mul_le_mul_of_nonneg_left (coset_dist_le hμ.orth hO) hK0
    have h4 := mul_le_mul_of_nonneg_left (coset_dist_le hν.orth hW) hK0
    have := abs_sub_abs_le_abs_sub (F O W) (F O₀ W₀)
    have : |F O W - F O₀ W₀| ≤ |F O W - F O₀ W| + |F O₀ W - F O₀ W₀| := abs_sub_le _ _ _
    linarith
  have hae := ae_coset_prod hμ hν
  have hFi : Integrable (fun y : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ => F y.1 y.2) (μ.prod ν) :=
    Integrable.of_bound (C := B) hF.aestronglyMeasurable
      (hae.mono fun y hy => by rw [Real.norm_eq_abs]; exact hB _ hy.1 _ hy.2)
  have hm : ∫ y', F y'.1 y'.2 ∂(μ.prod ν) = ∫ O', ∫ W', F O' W' ∂ν ∂μ := integral_prod _ hFi
  obtain ⟨m, hmd⟩ : ∃ m, m = ∫ y', F y'.1 y'.2 ∂(μ.prod ν) := ⟨_, rfl⟩
  rw [← hmd]
  rw [← hmd] at hm
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = 24 * K ^ 2 * (1 / n + 1 / p) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAd]; positivity
  rcases hA0.eq_or_lt with hA | hA
  · rw [show 96 * K ^ 2 * (1 / (n : ℝ) + 1 / p) = 4 * A by rw [hAd]; ring, ← hA, mul_zero, div_zero,
      Real.exp_zero]
    exact measureReal_le_one
  obtain ⟨l, hld⟩ : ∃ l : ℝ, l = t / (2 * A) := ⟨_, rfl⟩
  have hl : 0 ≤ l := by rw [hld]; positivity
  have hexpi : Integrable (fun y : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      Real.exp (l * (F y.1 y.2 - m))) (μ.prod ν) := by
    refine Integrable.of_bound (C := Real.exp (l * (B + |m|)))
      (Real.continuous_exp.comp (continuous_const.mul (hF.sub continuous_const))).aestronglyMeasurable
      (hae.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl)
    have := hB _ hy.1 _ hy.2
    have := neg_abs_le m
    linarith [le_abs_self (F y.1 y.2)]
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ.prod ν)
    (X := fun y : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ => F y.1 y.2 - m) t hl hexpi
  refine le_trans (le_of_eq ?_) (hch.trans ?_)
  · rfl
  have hmgf : ProbabilityTheory.mgf (fun y : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      F y.1 y.2 - m) (μ.prod ν) l ≤ Real.exp (l ^ 2 * A) := by
    rw [ProbabilityTheory.mgf, integral_prod _ hexpi]
    have := prod_mgf hn hp hμ hν hF hK0 hK0 hL₁ hL₂ l
    rw [← hm] at this
    refine this.trans (le_of_eq ?_)
    congr 1; rw [hAd]; ring
  calc Real.exp (-l * t) * ProbabilityTheory.mgf _ (μ.prod ν) l ≤ Real.exp (-l * t) * Real.exp (l ^ 2 * A) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2 / (96 * K ^ 2 * (1 / n + 1 / p))) := by
        rw [← Real.exp_add]; congr 1
        rw [show 96 * K ^ 2 * (1 / (n : ℝ) + 1 / p) = 4 * A by rw [hAd]; ring, hld]
        field_simp; ring

/-! ### Lipschitz bounds for `V₁` -/

section Lip

variable {m l : ℕ}

lemma norm_sq_eq_frob (A : Matrix (Fin m) (Fin l) ℝ) : ‖A‖ ^ 2 = frob A A := by
  have hS : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num
  simp only [frob]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma frob_mul_le {q : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) (B : Matrix (Fin l) (Fin q) ℝ) :
    frob (A * B) (A * B) ≤ frob A A * frob B B := by
  rw [← norm_sq_eq_frob, ← norm_sq_eq_frob, ← norm_sq_eq_frob, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul A B) 2

lemma frob_opn_mul {q : ℕ} (D : Matrix (Fin m) (Fin l) ℝ) (Y : Matrix (Fin l) (Fin q) ℝ) :
    frob (D * Y) (D * Y) ≤ opn D ^ 2 * frob Y Y := by
  have hcol : ∀ j : Fin q, ∑ i, (D * Y) i j * (D * Y) i j ≤ opn D ^ 2 * ∑ i, Y i j * Y i j := by
    intro j
    have h := norm_mulVec_le_opn D (fun i => Y i j)
    rw [← Real.sqrt_sq (opn_nonneg D), ← Real.sqrt_mul (sq_nonneg _)] at h
    have h2 := (Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _))).1 h
    simpa [dotProduct, mulVec, Matrix.mul_apply] using h2
  rw [frob_eq_sum_prod, frob_eq_sum_prod, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hcol j

lemma frob_orth_mul {q : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO : Oᵀ * O = 1) (Y : Matrix (Fin m) (Fin q) ℝ) :
    frob (O * Y) (O * Y) = frob Y Y := by
  rw [frob_eq_trace, frob_eq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]

end Lip

/-- `V₁` is `K`-Lipschitz once every bilinear term moves by at most `K`. -/
lemma V1X_lip_of {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    {X X' : Matrix (Fin n) (Fin p) ℝ} {K : ℝ}
    (hK : ∀ L ∈ SL, ∀ i, |trace (Lᵀ * X * Rf i) - trace (Lᵀ * X' * Rf i)| ≤ K) :
    |V1X SL (range Rf) f X - V1X SL (range Rf) f X'| ≤ K := by
  obtain ⟨C, hC⟩ := h.bdd
  have : Nonempty (Fin M) := ⟨⟨0, h.hM⟩⟩
  have heq : ∀ Y : Matrix (Fin n) (Fin p) ℝ,
      V1X SL (range Rf) f Y = sInf (range fun i : Fin M => PhiR SL f (Rf i) (Y * Rf i)) := fun Y => by
    simp only [V1X, mmSet]
    congr 1
    rw [← Set.range_comp]
    congr 1; funext i
    simp only [Function.comp_apply, supSet, PhiR, Matrix.mul_assoc]
  have hPhi : ∀ i, ∀ Y Y' : Matrix (Fin n) (Fin p) ℝ,
      (∀ L ∈ SL, trace (Lᵀ * Y * Rf i) ≤ trace (Lᵀ * Y' * Rf i) + K) →
      PhiR SL f (Rf i) (Y * Rf i) ≤ PhiR SL f (Rf i) (Y' * Rf i) + K := by
    intro i Y Y' hY
    refine csSup_le (h.ne.image _) ?_
    rintro _ ⟨L, hL, rfl⟩
    have h2 : trace (Lᵀ * (Y' * Rf i)) + f L (Rf i) ≤ PhiR SL f (Rf i) (Y' * Rf i) :=
      le_csSup (bddAbove_inner_shell h.sub (fun L hL => hC L hL i) _) ⟨L, hL, rfl⟩
    have h1 := hY L hL
    simp only [Matrix.mul_assoc] at h1 h2 ⊢
    linarith
  have hside : ∀ Y Y' : Matrix (Fin n) (Fin p) ℝ,
      (∀ L ∈ SL, ∀ i, trace (Lᵀ * Y * Rf i) ≤ trace (Lᵀ * Y' * Rf i) + K) →
      V1X SL (range Rf) f Y ≤ V1X SL (range Rf) f Y' + K := by
    intro Y Y' hY
    rw [heq, heq]
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin M => PhiR SL f (Rf i) (Y' * Rf i)) Finset.univ_nonempty
    have hinf : sInf (range fun i : Fin M => PhiR SL f (Rf i) (Y' * Rf i)) = PhiR SL f (Rf i) (Y' * Rf i) :=
      le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩)
        (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j)))
    rw [hinf]
    exact (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩).trans (hPhi i Y Y' fun L hL => hY L hL i)
  refine abs_le.2 ⟨?_, ?_⟩
  · have := hside X' X fun L hL i => by have := (abs_le.1 (hK L hL i)).1; linarith
    linarith
  · have := hside X X' fun L hL i => by have := (abs_le.1 (hK L hL i)).2; linarith
    linarith

lemma trace_bound_of {n p k : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {L : Mat n k} {R : Mat p k}
    (hL : L ∈ shell n QL) (hR : R ∈ shell p QR) (Z : Matrix (Fin n) (Fin p) ℝ) :
    |trace (Lᵀ * Z * R)| ≤ √(frob L L) * √(frob (Z * R) (Z * R)) := by
  have := GaussianComparison.Static.abs_frob_le L (Z * R)
  rwa [frob_eq_trace, ← Matrix.mul_assoc] at this

lemma V1X_lip_left {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    (D : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin p) (Fin p) ℝ) (hW : Wᵀ * W = 1)
    (O O' : Matrix (Fin n) (Fin n) ℝ) :
    |V1X SL (range Rf) f (O * D * Wᵀ) - V1X SL (range Rf) f (O' * D * Wᵀ)| ≤
      opn D * √(trace QL * trace QR * n * p) * ‖O - O'‖ := by
  refine V1X_lip_of h fun L hL i => ?_
  have hW' : W * Wᵀ = 1 := mul_eq_one_comm.1 hW
  rw [← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.sub_mul]
  refine (trace_bound_of (h.sub hL) (h.hR i) _).trans ?_
  have hLL := frob_eq_trace_of_shell (h.sub hL)
  have hRR := frob_eq_trace_of_shell (h.hR i)
  have hZ : frob ((O - O') * D * Wᵀ * Rf i) ((O - O') * D * Wᵀ * Rf i) ≤
      ‖O - O'‖ ^ 2 * (opn D ^ 2 * frob (Rf i) (Rf i)) := by
    have e : (O - O') * D * Wᵀ * Rf i = (O - O') * (D * (Wᵀ * Rf i)) := by simp only [Matrix.mul_assoc]
    rw [e, norm_sq_eq_frob]
    refine (frob_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (frob_self_nonneg _))
    refine (frob_opn_mul _ _).trans (le_of_eq ?_)
    rw [frob_orth_mul (by rw [transpose_transpose]; exact hW')]
  have hQR : 0 ≤ trace QR := by
    have := frob_self_nonneg (Rf i); rw [hRR] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.2 h.hp)
  have hQL : 0 ≤ trace QL := by
    have := frob_self_nonneg L; rw [hLL] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.2 h.hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hop := opn_nonneg D
  calc √(frob L L) * √(frob ((O - O') * D * Wᵀ * Rf i) ((O - O') * D * Wᵀ * Rf i))
      ≤ √(frob L L) * √(‖O - O'‖ ^ 2 * (opn D ^ 2 * frob (Rf i) (Rf i))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ) (Real.sqrt_nonneg _)
    _ = opn D * √(trace QL * trace QR * n * p) * ‖O - O'‖ := by
        have hpq : 0 ≤ (p : ℝ) * trace QR := by positivity
        rw [hLL, hRR, show ‖O - O'‖ ^ 2 * (opn D ^ 2 * (p * trace QR)) = (‖O - O'‖ * opn D) ^ 2 * (p * trace QR)
          by ring, Real.sqrt_mul' _ hpq, Real.sqrt_sq (by positivity),
          show trace QL * trace QR * n * p = (n * trace QL) * (p * trace QR) by ring, Real.sqrt_mul' _ hpq]
        ring

lemma V1X_lip_right {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    (D : Matrix (Fin n) (Fin p) ℝ) (O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1)
    (W W' : Matrix (Fin p) (Fin p) ℝ) :
    |V1X SL (range Rf) f (O * D * Wᵀ) - V1X SL (range Rf) f (O * D * W'ᵀ)| ≤
      opn D * √(trace QL * trace QR * n * p) * ‖W - W'‖ := by
  refine V1X_lip_of h fun L hL i => ?_
  rw [← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.mul_sub, ← transpose_sub]
  refine (trace_bound_of (h.sub hL) (h.hR i) _).trans ?_
  have hLL := frob_eq_trace_of_shell (h.sub hL)
  have hRR := frob_eq_trace_of_shell (h.hR i)
  have hZ : frob (O * D * (W - W')ᵀ * Rf i) (O * D * (W - W')ᵀ * Rf i) ≤
      opn D ^ 2 * (‖W - W'‖ ^ 2 * frob (Rf i) (Rf i)) := by
    have e : O * D * (W - W')ᵀ * Rf i = O * (D * ((W - W')ᵀ * Rf i)) := by simp only [Matrix.mul_assoc]
    rw [e, frob_orth_mul hO]
    refine (frob_opn_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (frob_mul_le _ _).trans (le_of_eq ?_)
    rw [← norm_sq_eq_frob, Matrix.frobenius_norm_transpose]
  have hQR : 0 ≤ trace QR := by
    have := frob_self_nonneg (Rf i); rw [hRR] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.2 h.hp)
  have hQL : 0 ≤ trace QL := by
    have := frob_self_nonneg L; rw [hLL] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.2 h.hn)
  calc √(frob L L) * √(frob (O * D * (W - W')ᵀ * Rf i) (O * D * (W - W')ᵀ * Rf i))
      ≤ √(frob L L) * √(opn D ^ 2 * (‖W - W'‖ ^ 2 * frob (Rf i) (Rf i))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ) (Real.sqrt_nonneg _)
    _ = opn D * √(trace QL * trace QR * n * p) * ‖W - W'‖ := by
        have hop := opn_nonneg D
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have hpq : 0 ≤ (p : ℝ) * trace QR := by positivity
        rw [hLL, hRR, show opn D ^ 2 * (‖W - W'‖ ^ 2 * (p * trace QR)) = (opn D * ‖W - W'‖) ^ 2 * (p * trace QR)
          by ring, Real.sqrt_mul' _ hpq, Real.sqrt_sq (by positivity),
          show trace QL * trace QR * n * p = (n * trace QL) * (p * trace QR) by ring, Real.sqrt_mul' _ hpq]
        ring

lemma measurable_mul_pair {n p q : ℕ} : Measurable fun z : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin p) (Fin q) ℝ =>
      z.1 * z.2 := (continuous_fst.matrix_mul continuous_snd).measurable

lemma measurable_svdX {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ} (hU : Measurable U) (hΔ : Measurable Δ)
    (hV : Measurable V) : Measurable fun ω => U ω * Δ ω * (V ω)ᵀ :=
  measurable_mul_pair.comp ((measurable_mul_pair.comp (hU.prodMk hΔ)).prodMk
    ((continuous_id.matrix_transpose.measurable).comp hV))

/-! ### The conditional law of `(U, V)` given `𝔖` -/

instance stdBorelMat (n m : ℕ) : StandardBorelSpace (Matrix (Fin n) (Fin m) ℝ) :=
  inferInstanceAs (StandardBorelSpace (Fin n → Fin m → ℝ))

section CondLaw

variable {n : ℕ}

/-- The normalised restriction of `η` to `{det = d}`. -/
def nuR (η : Measure (Matrix (Fin n) (Fin n) ℝ)) (d : ℝ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (η {O | O.det = d})⁻¹ • η.restrict {O | O.det = d}

lemma measurableSet_det (d : ℝ) : MeasurableSet {O : Matrix (Fin n) (Fin n) ℝ | O.det = d} :=
  measurableSet_eq_fun measurable_det_mat measurable_const

lemma nuR_eq (η : Measure (Matrix (Fin n) (Fin n) ℝ)) (d : ℝ) :
    nuR η d = (η.restrict {O | O.det = d} univ)⁻¹ • η.restrict {O | O.det = d} := by
  rw [nuR, Measure.restrict_apply_univ]

instance nuR_finite (η : Measure (Matrix (Fin n) (Fin n) ℝ)) [IsFiniteMeasure η] (d : ℝ) :
    IsFiniteMeasure (nuR η d) := by
  rw [nuR_eq]; infer_instance

/-- The two-valued kernel `d ↦ ν_d` (`d = 1` or not). -/
def kU (η : Measure (Matrix (Fin n) (Fin n) ℝ)) : Kernel ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Kernel.piecewise (measurableSet_singleton (1 : ℝ)) (Kernel.const ℝ (nuR η 1)) (Kernel.const ℝ (nuR η (-1)))

lemma kU_apply (η : Measure (Matrix (Fin n) (Fin n) ℝ)) (d : ℝ) :
    kU η d = if d = 1 then nuR η 1 else nuR η (-1) := by
  rw [kU, Kernel.piecewise_apply]; simp [Set.mem_singleton_iff]

instance (η : Measure (Matrix (Fin n) (Fin n) ℝ)) [IsFiniteMeasure η] : IsFiniteKernel (kU η) := by
  rw [kU]; infer_instance

lemma kU_one (η : Measure (Matrix (Fin n) (Fin n) ℝ)) : kU η 1 = nuR η 1 := by simp [kU_apply]

lemma kU_neg (η : Measure (Matrix (Fin n) (Fin n) ℝ)) : kU η (-1) = nuR η (-1) := by
  rw [kU_apply, if_neg (by norm_num)]

lemma det_pm {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) :
    ∀ᵐ O ∂η, O.det = 1 ∨ O.det = -1 := by
  refine hη.supp.mono fun O hO => ?_
  have h := congrArg det (mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hO) : Oᵀ * O = 1)
  rw [det_mul, det_transpose, det_one] at h
  have : (O.det - 1) * (O.det + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

/-- Splitting along the determinant. -/
lemma lintegral_det_pm {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η)
    {g : ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ O, g (O.det, O) ∂η = ∫⁻ O in {O | O.det = 1}, g (1, O) ∂η + ∫⁻ O in {O | O.det = -1}, g (-1, O) ∂η := by
  have hm1 : Measurable fun O : Matrix (Fin n) (Fin n) ℝ => g (1, O) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator (measurableSet_det 1), ← lintegral_indicator (measurableSet_det (-1)),
    ← lintegral_add_left (hm1.indicator (measurableSet_det 1))]
  refine lintegral_congr_ae ((det_pm hη).mono fun O hO => ?_)
  simp only
  rcases hO with h | h
  · rw [Set.indicator_of_mem (show O ∈ {O : Matrix (Fin n) (Fin n) ℝ | O.det = 1} from h),
      Set.indicator_of_notMem (show O ∉ {O : Matrix (Fin n) (Fin n) ℝ | O.det = -1} by
        simp only [Set.mem_setOf_eq, h]; norm_num), add_zero, h]
  · rw [Set.indicator_of_notMem (show O ∉ {O : Matrix (Fin n) (Fin n) ℝ | O.det = 1} by
        simp only [Set.mem_setOf_eq, h]; norm_num),
      Set.indicator_of_mem (show O ∈ {O : Matrix (Fin n) (Fin n) ℝ | O.det = -1} from h), zero_add, h]

lemma nuR_mul (η : Measure (Matrix (Fin n) (Fin n) ℝ)) [IsFiniteMeasure η] (d : ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞) :
    ∫⁻ O in {O | O.det = d}, (∫⁻ O', g O' ∂(nuR η d)) ∂η = ∫⁻ O in {O | O.det = d}, g O ∂η := by
  rw [setLIntegral_const, nuR, lintegral_smul_measure]
  by_cases h0 : η {O | O.det = d} = 0
  · rw [h0, mul_zero, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
  · rw [smul_eq_mul, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- **Disintegration along the determinant.** -/
lemma lintegral_kU {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η)
    {h : ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ O, h (O.det, O) ∂η = ∫⁻ O, ∫⁻ O', h (O.det, O') ∂(kU η O.det) ∂η := by
  have := hη.prob
  have hm : Measurable fun z : ℝ × Matrix (Fin n) (Fin n) ℝ => ∫⁻ O', h (z.1, O') ∂(kU η z.1) :=
    (hh.lintegral_kernel_prod_right' (κ := kU η)).comp measurable_fst
  rw [lintegral_det_pm hη hh, lintegral_det_pm hη hm]
  simp only [kU_one, kU_neg, nuR_mul]

end CondLaw

section Joint

variable {n p : ℕ}

/-- The conditional law of `(U, V)` given `𝔖 = (Δ, det U, det V)`. -/
def svdKer (ηU : Measure (Matrix (Fin n) (Fin n) ℝ)) (ηV : Measure (Matrix (Fin p) (Fin p) ℝ))
    [IsFiniteMeasure ηU] [IsFiniteMeasure ηV] :
    Kernel (Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ) (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ) :=
  ((kU ηU).comap (fun z => z.2.1) measurable_snd.fst) ×ₖ ((kU ηV).comap (fun z => z.2.2) measurable_snd.snd)

instance (ηU : Measure (Matrix (Fin n) (Fin n) ℝ)) (ηV : Measure (Matrix (Fin p) (Fin p) ℝ))
    [IsFiniteMeasure ηU] [IsFiniteMeasure ηV] : IsFiniteKernel (svdKer ηU ηV) := by
  rw [svdKer]; infer_instance

lemma svdKer_apply (ηU : Measure (Matrix (Fin n) (Fin n) ℝ)) (ηV : Measure (Matrix (Fin p) (Fin p) ℝ))
    [IsFiniteMeasure ηU] [IsFiniteMeasure ηV] (z : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ) :
    svdKer ηU ηV z = (kU ηU z.2.1).prod (kU ηV z.2.2) := by
  rw [svdKer, Kernel.prod_apply]; rfl

/-- **The joint law of `(𝔖, (U, V))`** is the law of `𝔖` composed with `svdKer`. -/
lemma joint_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ} (hsvd : SVDModel n p P U Δ V) :
    haveI := hsvd.haarU.prob
    haveI := hsvd.haarV.prob
    P.map (fun ω => (svdGen U Δ V ω, (U ω, V ω))) = (P.map (svdGen U Δ V)) ⊗ₘ svdKer (P.map U) (P.map V) := by
  haveI := hsvd.prob
  haveI := hsvd.haarU.prob
  haveI := hsvd.haarV.prob
  have hU := hsvd.measU
  have hV := hsvd.measV
  have hΔ := hsvd.measΔ
  have hG : Measurable (svdGen U Δ V) :=
    hΔ.prodMk ((measurable_det_mat.comp hU).prodMk (measurable_det_mat.comp hV))
  have hGY : Measurable fun ω => (svdGen U Δ V ω, (U ω, V ω)) := hG.prodMk (hU.prodMk hV)
  set ηU := P.map U
  set ηV := P.map V
  set κ := svdKer ηU ηV
  ext s hs
  rw [Measure.map_apply hGY hs, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hG, ← lintegral_indicator_one (hGY hs)]
  -- both sides through `svd_lintegral`
  set I : (Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ) → ℝ≥0∞ :=
    s.indicator 1 with hI
  have hIm : Measurable I := measurable_one.indicator hs
  have hE : ∀ ω, Set.indicator ((fun ω => (svdGen U Δ V ω, (U ω, V ω))) ⁻¹' s) (1 : Ω → ℝ≥0∞) ω =
      I ((Δ ω, (U ω).det, (V ω).det), (U ω, V ω)) := fun ω => by
    by_cases h : (svdGen U Δ V ω, (U ω, V ω)) ∈ s
    · rw [Set.indicator_of_mem (show ω ∈ _ from h), hI, Set.indicator_of_mem (show ((Δ ω, (U ω).det, (V ω).det), U ω, V ω) ∈ s from h)]; rfl
    · rw [Set.indicator_of_notMem (show ω ∉ _ from h), hI, Set.indicator_of_notMem (show ((Δ ω, (U ω).det, (V ω).det), U ω, V ω) ∉ s from h)]
  simp_rw [hE]
  have hH₁ : Measurable fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ =>
      I ((z.2.2, z.1.det, z.2.1.det), (z.1, z.2.1)) :=
    hIm.comp ((measurable_snd.snd.prodMk ((measurable_det_mat.comp measurable_fst).prodMk
      (measurable_det_mat.comp measurable_snd.fst))).prodMk (measurable_fst.prodMk measurable_snd.fst))
  have hκm : Measurable fun z : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ => κ z (Prod.mk z ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left hs
  have hH₂ : Measurable fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ =>
      κ (z.2.2, z.1.det, z.2.1.det) (Prod.mk (z.2.2, z.1.det, z.2.1.det) ⁻¹' s) :=
    hκm.comp (measurable_snd.snd.prodMk ((measurable_det_mat.comp measurable_fst).prodMk
      (measurable_det_mat.comp measurable_snd.fst)))
  have e1 := svd_lintegral hsvd hH₁
  have e2 := svd_lintegral hsvd hH₂
  simp only at e1 e2
  change ∫⁻ ω, I ((Δ ω, (U ω).det, (V ω).det), (U ω, V ω)) ∂P =
    ∫⁻ ω, κ (Δ ω, (U ω).det, (V ω).det) (Prod.mk (Δ ω, (U ω).det, (V ω).det) ⁻¹' s) ∂P
  rw [e1, e2]
  refine lintegral_congr fun D => ?_
  have hηU := hsvd.haarU
  have hηV := hsvd.haarV
  -- the integrand
  have hF : Measurable fun x : ((ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ)) =>
      I ((D, x.1.1, x.1.2), x.2) :=
    hIm.comp ((measurable_const.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)).prodMk measurable_snd)
  -- right-hand side as an iterated integral
  have hR : ∀ (O : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin p) (Fin p) ℝ), κ (D, O.det, W.det) (Prod.mk (D, O.det, W.det) ⁻¹' s) =
      ∫⁻ O', ∫⁻ W', I ((D, O.det, W.det), (O', W')) ∂(kU ηV W.det) ∂(kU ηU O.det) := fun O W => by
    rw [svdKer_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    refine lintegral_congr fun O' => ?_
    rw [← lintegral_indicator_one (measurable_prodMk_left (measurable_prodMk_left hs))]
    refine lintegral_congr fun W' => ?_
    by_cases h : ((D, O.det, W.det), O', W') ∈ s
    · rw [Set.indicator_of_mem (show W' ∈ Prod.mk O' ⁻¹' (Prod.mk (D, O.det, W.det) ⁻¹' s) from h), hI,
        Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show W' ∉ Prod.mk O' ⁻¹' (Prod.mk (D, O.det, W.det) ⁻¹' s) from h), hI,
        Set.indicator_of_notMem h]
  simp_rw [hR]
  -- left-hand side: disintegrate `O`, then `W`
  have hL1 : ∀ W : Matrix (Fin p) (Fin p) ℝ, ∫⁻ O, I ((D, O.det, W.det), (O, W)) ∂ηU =
      ∫⁻ O, ∫⁻ O', I ((D, O.det, W.det), (O', W)) ∂(kU ηU O.det) ∂ηU := fun W =>
    lintegral_kU hηU (h := fun y : ℝ × Matrix (Fin n) (Fin n) ℝ => I ((D, y.1, W.det), (y.2, W)))
      (hIm.comp ((measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk
        (measurable_snd.prodMk measurable_const)))
  rw [show P.map U = ηU from rfl, show P.map V = ηV from rfl]
  simp_rw [hL1]
  -- measurability of the inner kernel integral
  have hG : Measurable fun a : (ℝ × Matrix (Fin p) (Fin p) ℝ) × Matrix (Fin n) (Fin n) ℝ =>
      ∫⁻ O', I ((D, a.2.det, a.1.1), (O', a.1.2)) ∂(kU ηU a.2.det) := by
    have := Measurable.lintegral_kernel_prod_right' (κ := (kU ηU).comap (fun a : (ℝ × Matrix (Fin p) (Fin p) ℝ) ×
        Matrix (Fin n) (Fin n) ℝ => a.2.det) (measurable_det_mat.comp measurable_snd))
      (f := fun x : ((ℝ × Matrix (Fin p) (Fin p) ℝ) × Matrix (Fin n) (Fin n) ℝ) × Matrix (Fin n) (Fin n) ℝ =>
        I ((D, x.1.2.det, x.1.1.1), (x.2, x.1.1.2)))
      (hIm.comp ((measurable_const.prodMk ((measurable_det_mat.comp measurable_fst.snd).prodMk
        measurable_fst.fst.fst)).prodMk (measurable_snd.prodMk measurable_fst.fst.snd)))
    exact this
  have hL2 := lintegral_kU hηV (h := fun y : ℝ × Matrix (Fin p) (Fin p) ℝ =>
      ∫⁻ O, ∫⁻ O', I ((D, O.det, y.1), (O', y.2)) ∂(kU ηU O.det) ∂ηU)
    (hG.lintegral_prod_right' (ν := ηU))
  simp only at hL2
  rw [hL2]
  refine lintegral_congr fun W => ?_
  -- swap `W'` inside
  have hsw1 := lintegral_lintegral_swap (μ := kU ηV W.det) (ν := ηU)
    (f := fun W' O => ∫⁻ O', I ((D, O.det, W.det), (O', W')) ∂(kU ηU O.det))
    ((hG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)
  rw [hsw1]
  refine lintegral_congr fun O => ?_
  exact lintegral_lintegral_swap ((hIm.comp ((measurable_const.prodMk (measurable_snd.prodMk
    measurable_fst)))).aemeasurable)

end Joint

/-! ### Assembly -/

lemma opn_orth {n p : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} {W : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (hW : W * Wᵀ = 1) (D : Matrix (Fin n) (Fin p) ℝ) : opn (O * D * Wᵀ) = opn D := by
  have hW' : Wᵀᵀ * Wᵀ = 1 := by rw [transpose_transpose]; exact hW
  have hWt : Wᵀ * W = 1 := mul_eq_one_comm.1 hW
  unfold opn
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Wᵀ *ᵥ v, by rw [orth_dot hW', hv], ?_⟩
    simp only [← mulVec_mulVec]; rw [orth_dot hO]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨W *ᵥ u, by rw [orth_dot hWt, hu], ?_⟩
    simp only [← mulVec_mulVec]; rw [orth_dot hO, mulVec_mulVec u Wᵀ W, hWt, one_mulVec]

lemma norm_le_sum_abs {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ‖X‖ ≤ ∑ i, ∑ j, |X i j| := by
  have h0 : 0 ≤ ∑ i, ∑ j, |X i j| := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [norm_sq_eq_frob, frob_eq_sum_prod, ← Fintype.sum_prod_type' (f := fun i j => |X i j|)]
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => abs_nonneg (X x.1 x.2))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq_abs, pow_two]

lemma trace_nonneg_of_setting {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) :
    0 ≤ trace QL * trace QR := by
  have : Nonempty (Fin M) := ⟨⟨0, h.hM⟩⟩
  obtain ⟨L, hL⟩ := h.ne
  have hLL := frob_eq_trace_of_shell (h.sub hL)
  have hRR := frob_eq_trace_of_shell (h.hR ⟨0, h.hM⟩)
  have hQR : 0 ≤ trace QR := by
    have := frob_self_nonneg (Rf ⟨0, h.hM⟩); rw [hRR] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.2 h.hp)
  have hQL : 0 ≤ trace QL := by
    have := frob_self_nonneg L; rw [hLL] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.2 h.hn)
  positivity

lemma V1X_lip_X {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    (X X' : Matrix (Fin n) (Fin p) ℝ) :
    |V1X SL (range Rf) f X - V1X SL (range Rf) f X'| ≤ √(trace QL * trace QR * n * p) * ‖X - X'‖ := by
  refine V1X_lip_of h fun L hL i => ?_
  rw [← trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (trace_bound_of (h.sub hL) (h.hR i) _).trans ?_
  have hLL := frob_eq_trace_of_shell (h.sub hL)
  have hRR := frob_eq_trace_of_shell (h.hR i)
  have hZ : frob ((X - X') * Rf i) ((X - X') * Rf i) ≤ ‖X - X'‖ ^ 2 * frob (Rf i) (Rf i) := by
    rw [norm_sq_eq_frob]; exact frob_mul_le _ _
  have hQR : 0 ≤ trace QR := by
    have := frob_self_nonneg (Rf i); rw [hRR] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.2 h.hp)
  have hpq : 0 ≤ (p : ℝ) * trace QR := by positivity
  calc √(frob L L) * √(frob ((X - X') * Rf i) ((X - X') * Rf i))
      ≤ √(frob L L) * √(‖X - X'‖ ^ 2 * frob (Rf i) (Rf i)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ) (Real.sqrt_nonneg _)
    _ = √(trace QL * trace QR * n * p) * ‖X - X'‖ := by
        rw [hLL, hRR, Real.sqrt_mul' _ hpq, Real.sqrt_sq (norm_nonneg _),
          show trace QL * trace QR * n * p = (n * trace QL) * (p * trace QR) by ring, Real.sqrt_mul' _ hpq]
        ring

lemma V1X_continuous {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) :
    Continuous (V1X SL (range Rf) f) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, Real.sqrt_nonneg (trace QL * trace QR * n * p)⟩)
    fun X X' => by rw [Real.dist_eq, dist_eq_norm]; exact V1X_lip_X h X X').continuous

lemma V1X_integrable {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) :
    Integrable (V1X SL (range Rf) f) (Xlaw n p) := by
  refine integrable_Xlaw_of_le (V1X_continuous h) (C := √(trace QL * trace QR * n * p))
    (D := |V1X SL (range Rf) f 0|) fun X => ?_
  have h1 := V1X_lip_X h X 0
  rw [sub_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left (norm_le_sum_abs X) (Real.sqrt_nonneg (trace QL * trace QR * n * p))
  have := abs_sub_abs_le_abs_sub (V1X SL (range Rf) f X) (V1X SL (range Rf) f 0)
  linarith

/-- **The conditional tail, given the joint law.** -/
lemma condP_tail_eq {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → β} {Y : Ω → γ}
    (hG : Measurable G) (hY : Measurable Y) {κ : Kernel β γ} [IsFiniteKernel κ]
    (hκ : P.map (fun ω => (G ω, Y ω)) = P.map G ⊗ₘ κ) {F : β × γ → ℝ} (hF : StronglyMeasurable F)
    (hFi : Integrable F (P.map fun ω => (G ω, Y ω))) (σ t : ℝ) :
    ∀ᵐ ω ∂P, condP G P {ω' | t ≤ σ * (F (G ω', Y ω') - condE G P (fun ω => F (G ω, Y ω)) ω')} ω =
      (κ (G ω)).real {y | t ≤ σ * (F (G ω, y) - ∫ y', F (G ω, y') ∂(κ (G ω)))} := by
  have hGY : Measurable fun ω => (G ω, Y ω) := hG.prodMk hY
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd hG.aemeasurable hY.aemeasurable hκ
  have hcd' : ∀ᵐ ω ∂P, condDistrib Y G P (G ω) = κ (G ω) := ae_of_ae_map hG.aemeasurable hcd
  set m : β → ℝ := fun z => ∫ y, F (z, y) ∂(κ z)
  have hm : StronglyMeasurable m := hF.integral_kernel_prod_right'
  have hE : condE G P (fun ω => F (G ω, Y ω)) =ᵐ[P] fun ω => m (G ω) := by
    filter_upwards [condExp_prod_ae_eq_integral_condDistrib' hG hY.aemeasurable hFi, hcd'] with ω h1 h2
    rw [condE, h1, h2]
  set S : Set (β × γ) := {x | t ≤ σ * (F x - m x.1)}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_const.mul (hF.measurable.sub (hm.measurable.comp measurable_fst)))
  have hA : ({ω' | t ≤ σ * (F (G ω', Y ω') - condE G P (fun ω => F (G ω, Y ω)) ω')}).indicator
      (fun _ => (1 : ℝ)) =ᵐ[P] fun ω => S.indicator (fun _ => (1 : ℝ)) (G ω, Y ω) := by
    filter_upwards [hE] with ω hω
    simp only [Set.indicator, Set.mem_setOf_eq, S, hω]
  have hSi : Integrable (S.indicator fun _ => (1 : ℝ)) (P.map fun ω => (G ω, Y ω)) :=
    (integrable_const (1 : ℝ)).indicator hS
  filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap G inferInstance) hA,
    condExp_prod_ae_eq_integral_condDistrib' hG hY.aemeasurable hSi, hcd'] with ω h1 h2 h3
  rw [condP, h1, h2, h3]
  have hsl : MeasurableSet (Prod.mk (G ω) ⁻¹' S) := measurable_prodMk_left hS
  change _ = (κ (G ω)).real (Prod.mk (G ω) ⁻¹' S)
  rw [← integral_indicator_one hsl]
  rfl

/-- The tail bound on a product of cosets, for `V₁` with `σ = ±1`. -/
lemma tail_coset {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    (D : Matrix (Fin n) (Fin p) ℝ) {μ : Measure (Matrix (Fin n) (Fin n) ℝ)}
    {ν : Measure (Matrix (Fin p) (Fin p) ℝ)} {O₀ : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin p) (Fin p) ℝ}
    (hμ : CosetHaar n μ O₀) (hν : CosetHaar p ν W₀) {σ : ℝ} (hσ : |σ| = 1) {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod ν).real {y | t ≤ σ * (V1X SL (range Rf) f (y.1 * D * y.2ᵀ) -
        ∫ y', V1X SL (range Rf) f (y'.1 * D * y'.2ᵀ) ∂(μ.prod ν))} ≤
      Real.exp (-t ^ 2 / (96 * (trace QL * trace QR * (n + p) * opn D ^ 2))) := by
  set K := opn D * √(trace QL * trace QR * n * p)
  have hK0 : 0 ≤ K := mul_nonneg (opn_nonneg D) (Real.sqrt_nonneg _)
  have hc := trace_nonneg_of_setting h
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.hp
  have hcont : Continuous fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      σ * V1X SL (range Rf) f (z.1 * D * z.2ᵀ) :=
    continuous_const.mul ((V1X_continuous h).comp
      (((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd.matrix_transpose)))
  have hcb := chernoff_prod h.hn h.hp hμ hν (F := fun O W => σ * V1X SL (range Rf) f (O * D * Wᵀ)) hcont hK0
    (fun W hW x _ y _ => by
      rw [← mul_sub, abs_mul, hσ, one_mul]
      exact V1X_lip_left h D W (coset_orth hν.orth hW).1 x y)
    (fun O hO x _ y _ => by
      rw [← mul_sub, abs_mul, hσ, one_mul]
      exact V1X_lip_right h D O (coset_orth hμ.orth hO).1 x y) ht
  have hset : {y : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ | t ≤ σ * (V1X SL (range Rf) f
      (y.1 * D * y.2ᵀ) - ∫ y', V1X SL (range Rf) f (y'.1 * D * y'.2ᵀ) ∂(μ.prod ν))} =
      {y | t ≤ σ * V1X SL (range Rf) f (y.1 * D * y.2ᵀ) -
        ∫ y', σ * V1X SL (range Rf) f (y'.1 * D * y'.2ᵀ) ∂(μ.prod ν)} := by
    ext y; rw [Set.mem_setOf_eq, Set.mem_setOf_eq, integral_const_mul, mul_sub]
  rw [hset]
  refine hcb.trans (le_of_eq ?_)
  congr 1
  have hK2 : K ^ 2 = opn D ^ 2 * (trace QL * trace QR * n * p) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hK2]
  field_simp
  ring

/-- `tail_coset` with any bounds `C ≥ ‖D‖` and `c̄ ≥ c`. -/
lemma tail_coset_le {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    (D : Matrix (Fin n) (Fin p) ℝ) {μ : Measure (Matrix (Fin n) (Fin n) ℝ)}
    {ν : Measure (Matrix (Fin p) (Fin p) ℝ)} {O₀ : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin p) (Fin p) ℝ}
    (hμ : CosetHaar n μ O₀) (hν : CosetHaar p ν W₀) {σ : ℝ} (hσ : |σ| = 1) {t : ℝ} (ht : 0 ≤ t)
    {C cb : ℝ} (hC : opn D ≤ C) (hcb : trace QL * trace QR ≤ cb) :
    (μ.prod ν).real {y | t ≤ σ * (V1X SL (range Rf) f (y.1 * D * y.2ᵀ) -
        ∫ y', V1X SL (range Rf) f (y'.1 * D * y'.2ᵀ) ∂(μ.prod ν))} ≤
      Real.exp (-t ^ 2 / (96 * (cb * (n + p) * C ^ 2))) := by
  have hc := trace_nonneg_of_setting h
  have hC0 : 0 ≤ C := (opn_nonneg D).trans hC
  have hcb0 : 0 ≤ cb := hc.trans hcb
  set K := C * √(cb * n * p)
  have hK0 : 0 ≤ K := mul_nonneg hC0 (Real.sqrt_nonneg _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.hp
  have hKle : opn D * √(trace QL * trace QR * n * p) ≤ K :=
    mul_le_mul hC (Real.sqrt_le_sqrt (by gcongr)) (Real.sqrt_nonneg _) hC0
  have hcont : Continuous fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      σ * V1X SL (range Rf) f (z.1 * D * z.2ᵀ) :=
    continuous_const.mul ((V1X_continuous h).comp
      (((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd.matrix_transpose)))
  have hcb' := chernoff_prod h.hn h.hp hμ hν (F := fun O W => σ * V1X SL (range Rf) f (O * D * Wᵀ)) hcont hK0
    (fun W hW x _ y _ => by
      rw [← mul_sub, abs_mul, hσ, one_mul]
      exact (V1X_lip_left h D W (coset_orth hν.orth hW).1 x y).trans
        (mul_le_mul_of_nonneg_right hKle (norm_nonneg _)))
    (fun O hO x _ y _ => by
      rw [← mul_sub, abs_mul, hσ, one_mul]
      exact (V1X_lip_right h D O (coset_orth hμ.orth hO).1 x y).trans
        (mul_le_mul_of_nonneg_right hKle (norm_nonneg _))) ht
  have hset : {y : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ | t ≤ σ * (V1X SL (range Rf) f
      (y.1 * D * y.2ᵀ) - ∫ y', V1X SL (range Rf) f (y'.1 * D * y'.2ᵀ) ∂(μ.prod ν))} =
      {y | t ≤ σ * V1X SL (range Rf) f (y.1 * D * y.2ᵀ) -
        ∫ y', σ * V1X SL (range Rf) f (y'.1 * D * y'.2ᵀ) ∂(μ.prod ν)} := by
    ext y; rw [Set.mem_setOf_eq, Set.mem_setOf_eq, integral_const_mul, mul_sub]
  rw [hset]
  refine hcb'.trans (le_of_eq ?_)
  congr 1
  have hK2 : K ^ 2 = C ^ 2 * (cb * n * p) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hK2]
  field_simp
  ring

lemma ae_det_good {n : ℕ} {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) :
    ∀ᵐ O ∂η, η {O' | O'.det = O.det} ≠ 0 ∧ (O.det = 1 ∨ O.det = -1) := by
  have n1 : ∀ᵐ O ∂η, η {O' : Matrix (Fin n) (Fin n) ℝ | O'.det = 1} = 0 → O.det ≠ 1 := by
    by_cases h1 : η {O' : Matrix (Fin n) (Fin n) ℝ | O'.det = 1} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with O hO _ using hO
    · exact Eventually.of_forall fun O h => absurd h h1
  have n2 : ∀ᵐ O ∂η, η {O' : Matrix (Fin n) (Fin n) ℝ | O'.det = -1} = 0 → O.det ≠ -1 := by
    by_cases h1 : η {O' : Matrix (Fin n) (Fin n) ℝ | O'.det = -1} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with O hO _ using hO
    · exact Eventually.of_forall fun O h => absurd h h1
  filter_upwards [det_pm hη, n1, n2] with O hO h1 h2
  refine ⟨?_, hO⟩
  rcases hO with e | e
  · rw [e]; exact fun h0 => h1 h0 e
  · rw [e]; exact fun h0 => h2 h0 e

lemma kU_cosetHaar {n : ℕ} {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) {d : ℝ}
    (hd : η {O | O.det = d} ≠ 0) (hd1 : d = 1 ∨ d = -1) : ∃ O₀, CosetHaar n (kU η d) O₀ := by
  have hk : kU η d = nuR η d := by
    rcases hd1 with rfl | rfl
    · exact kU_one η
    · exact kU_neg η
  rw [hk]
  exact cosetHaar_restrict hη hd

lemma integrable_V1_svd {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ} (hsvd : SVDModel n p P U Δ V) :
    Integrable (fun ω => V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ)) P := by
  have hXm := measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV
  have h1 : Integrable (V1X SL (range Rf) f) (P.map fun ω => U ω * Δ ω * (V ω)ᵀ) := by
    rw [hsvd.law]; exact V1X_integrable h
  exact (integrable_map_measure (V1X_continuous h).aestronglyMeasurable hXm.aemeasurable).1 h1

/-! ### `thm:spectral` (i) -/

/-- **`thm:spectral` (i)** (corrected: `n + p` in place of `n`). There is an absolute `c₀ > 0` such that a.s.
`P_𝔖(V₁ − E_𝔖V₁ ≥ t)` and `P_𝔖(V₁ − E_𝔖V₁ ≤ −t)` are at most `exp(−c₀t²/(c (n+p) s_max²))`. -/
theorem thm_spectral_i : ∃ c₀ > 0, ∀ {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ}, SecMomSetting QL QR SL Rf f →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Matrix (Fin n) (Fin n) ℝ)
      (Δ : Ω → Matrix (Fin n) (Fin p) ℝ) (V : Ω → Matrix (Fin p) (Fin p) ℝ), SVDModel n p P U Δ V →
    let X := fun ω => U ω * Δ ω * (V ω)ᵀ
    let c := trace QL * trace QR
    let V₁ := fun ω => V1X SL (range Rf) f (X ω)
    ∀ t ≥ 0, ∀ᵐ ω ∂P,
      condP (svdGen U Δ V) P {ω' | t ≤ V₁ ω' - condE (svdGen U Δ V) P V₁ ω'} ω ≤
          exp (-c₀ * t ^ 2 / (c * (n + p) * opn (X ω) ^ 2)) ∧
      condP (svdGen U Δ V) P {ω' | V₁ ω' - condE (svdGen U Δ V) P V₁ ω' ≤ -t} ω ≤
          exp (-c₀ * t ^ 2 / (c * (n + p) * opn (X ω) ^ 2)) := by
  refine ⟨1 / 96, by norm_num, ?_⟩
  intro n p k M QL QR SL Rf f h Ω _ P U Δ V hsvd X c V₁ t ht
  have := hsvd.prob
  have := hsvd.haarU.prob
  have := hsvd.haarV.prob
  have hU := hsvd.measU
  have hV := hsvd.measV
  have hΔ := hsvd.measΔ
  set G := svdGen U Δ V with hGdef
  have hG : Measurable G := hΔ.prodMk ((measurable_det_mat.comp hU).prodMk (measurable_det_mat.comp hV))
  have hY : Measurable fun ω => (U ω, V ω) := hU.prodMk hV
  set F : (Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun x => V1X SL (range Rf) f (x.2.1 * x.1.1 * x.2.2ᵀ) with hFdef
  have hFc : Continuous F := (V1X_continuous h).comp
    ((continuous_snd.fst.matrix_mul continuous_fst.fst).matrix_mul continuous_snd.snd.matrix_transpose)
  have hFi : Integrable F (P.map fun ω => (G ω, (U ω, V ω))) :=
    (integrable_map_measure hFc.aestronglyMeasurable (hG.prodMk hY).aemeasurable).2 (integrable_V1_svd h hsvd)
  have hκ := joint_law hsvd
  have T := fun σ => condP_tail_eq hG hY hκ hFc.stronglyMeasurable hFi σ t
  have hUg := ae_of_ae_map hU.aemeasurable (ae_det_good hsvd.haarU)
  have hVg := ae_of_ae_map hV.aemeasurable (ae_det_good hsvd.haarV)
  have hUo := ae_of_ae_map hU.aemeasurable hsvd.haarU.supp
  have hVo := ae_of_ae_map hV.aemeasurable hsvd.haarV.supp
  filter_upwards [T 1, T (-1), hUg, hVg, hUo, hVo] with ω h1 h2 hu hv huo hvo
  obtain ⟨O₀, hO₀⟩ := kU_cosetHaar hsvd.haarU hu.1 hu.2
  obtain ⟨W₀, hW₀⟩ := kU_cosetHaar hsvd.haarV hv.1 hv.2
  have hUo' : (U ω)ᵀ * U ω = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 huo)
  have hVo' : V ω * (V ω)ᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hvo
  have hop : opn (X ω) = opn (Δ ω) := opn_orth hUo' hVo' (Δ ω)
  have hK : svdKer (P.map U) (P.map V) (G ω) = (kU (P.map U) (U ω).det).prod (kU (P.map V) (V ω).det) :=
    svdKer_apply _ _ _
  have hGω : G ω = (Δ ω, (U ω).det, (V ω).det) := rfl
  have hR : exp (-(1 / 96) * t ^ 2 / (c * (n + p) * opn (X ω) ^ 2)) =
      Real.exp (-t ^ 2 / (96 * (trace QL * trace QR * (n + p) * opn (Δ ω) ^ 2))) := by
    rw [hop]; simp only [c]
    generalize trace QL * trace QR * (↑n + ↑p) * opn (Δ ω) ^ 2 = A
    congr 1; ring
  rw [hR]
  constructor
  · have e : {ω' | t ≤ V₁ ω' - condE G P V₁ ω'} =
        {ω' | t ≤ 1 * (F (G ω', (U ω', V ω')) - condE G P (fun ω => F (G ω, (U ω, V ω))) ω')} := by
      ext ω'; simp only [Set.mem_setOf_eq, one_mul]; rfl
    rw [e, h1, hK, hGω]
    exact tail_coset h (Δ ω) hO₀ hW₀ (by norm_num) ht
  · have e : {ω' | V₁ ω' - condE G P V₁ ω' ≤ -t} =
        {ω' | t ≤ -1 * (F (G ω', (U ω', V ω')) - condE G P (fun ω => F (G ω, (U ω, V ω))) ω')} := by
      ext ω'; simp only [Set.mem_setOf_eq]
      change _ ↔ t ≤ -1 * (V₁ ω' - condE G P V₁ ω')
      constructor <;> intro hh <;> linarith
    rw [e, h2, hK, hGω]
    exact tail_coset h (Δ ω) hO₀ hW₀ (by norm_num) ht

/-- `thm_spectral_i` with any bounds `C ≥ ‖Δ‖` (on the event `‖Δ‖ ≤ C`) and `c̄ ≥ c`. -/
theorem spectral_i_le {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ} (hsvd : SVDModel n p P U Δ V)
    {C cb : ℝ} (hcb : trace QL * trace QR ≤ cb) {t : ℝ} (ht : 0 ≤ t) :
    let V₁ := fun ω => V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ)
    ∀ᵐ ω ∂P, opn (Δ ω) ≤ C →
      condP (svdGen U Δ V) P {ω' | t ≤ V₁ ω' - condE (svdGen U Δ V) P V₁ ω'} ω ≤
          exp (-t ^ 2 / (96 * (cb * (n + p) * C ^ 2))) ∧
      condP (svdGen U Δ V) P {ω' | V₁ ω' - condE (svdGen U Δ V) P V₁ ω' ≤ -t} ω ≤
          exp (-t ^ 2 / (96 * (cb * (n + p) * C ^ 2))) := by
  intro V₁
  have := hsvd.prob
  have := hsvd.haarU.prob
  have := hsvd.haarV.prob
  have hU := hsvd.measU
  have hV := hsvd.measV
  have hΔ := hsvd.measΔ
  set G := svdGen U Δ V with hGdef
  have hG : Measurable G := hΔ.prodMk ((measurable_det_mat.comp hU).prodMk (measurable_det_mat.comp hV))
  have hY : Measurable fun ω => (U ω, V ω) := hU.prodMk hV
  set F : (Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun x => V1X SL (range Rf) f (x.2.1 * x.1.1 * x.2.2ᵀ) with hFdef
  have hFc : Continuous F := (V1X_continuous h).comp
    ((continuous_snd.fst.matrix_mul continuous_fst.fst).matrix_mul continuous_snd.snd.matrix_transpose)
  have hFi : Integrable F (P.map fun ω => (G ω, (U ω, V ω))) :=
    (integrable_map_measure hFc.aestronglyMeasurable (hG.prodMk hY).aemeasurable).2 (integrable_V1_svd h hsvd)
  have hκ := joint_law hsvd
  have T := fun σ => condP_tail_eq hG hY hκ hFc.stronglyMeasurable hFi σ t
  have hUg := ae_of_ae_map hU.aemeasurable (ae_det_good hsvd.haarU)
  have hVg := ae_of_ae_map hV.aemeasurable (ae_det_good hsvd.haarV)
  filter_upwards [T 1, T (-1), hUg, hVg] with ω h1 h2 hu hv
  obtain ⟨O₀, hO₀⟩ := kU_cosetHaar hsvd.haarU hu.1 hu.2
  obtain ⟨W₀, hW₀⟩ := kU_cosetHaar hsvd.haarV hv.1 hv.2
  have hK : svdKer (P.map U) (P.map V) (G ω) = (kU (P.map U) (U ω).det).prod (kU (P.map V) (V ω).det) :=
    svdKer_apply _ _ _
  have hGω : G ω = (Δ ω, (U ω).det, (V ω).det) := rfl
  intro hCω
  constructor
  · have e : {ω' | t ≤ V₁ ω' - condE G P V₁ ω'} =
        {ω' | t ≤ 1 * (F (G ω', (U ω', V ω')) - condE G P (fun ω => F (G ω, (U ω, V ω))) ω')} := by
      ext ω'; simp only [Set.mem_setOf_eq, one_mul]; rfl
    rw [e, h1, hK, hGω]
    exact tail_coset_le h (Δ ω) hO₀ hW₀ (by norm_num) ht hCω hcb
  · have e : {ω' | V₁ ω' - condE G P V₁ ω' ≤ -t} =
        {ω' | t ≤ -1 * (F (G ω', (U ω', V ω')) - condE G P (fun ω => F (G ω, (U ω, V ω))) ω')} := by
      ext ω'; simp only [Set.mem_setOf_eq]
      change _ ↔ t ≤ -1 * (V₁ ω' - condE G P V₁ ω')
      constructor <;> intro hh <;> linarith
    rw [e, h2, hK, hGω]
    exact tail_coset_le h (Δ ω) hO₀ hW₀ (by norm_num) ht hCω hcb

end GaussianComparison.Limit
