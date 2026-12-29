import GaussianComparison.Static.OffShell
import GaussianComparison.Static.RandomLandscape
import GaussianComparison.Static.RsbCases

/-! Off-shell differentiation and comparison with envelopes after averaging. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option linter.unusedSectionVars false
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nonempty IR] {N : ℕ}
local notation "γ" => gaussPi (N + 1)
variable {A B : Matrix (IL × IR) (Fin (N+1)) ℝ}
variable {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ] (hf : Integrable id μ)
variable {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
include hf in
theorem random_interp_signed (hβ : 0 < β) (hm : m ≠ 0) (hAB : A * Bᵀ = 0) :
    ContinuousOn (fun t => ∫ f, ∫ g, Fnest β m (Ht A B f t g) ∂γ ∂μ) (Set.Icc (0:ℝ) 1) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (∫ f, 1/2 * ∑ x, ∑ y, (A*Aᵀ-B*Bᵀ) x y * ∫ g, dw β m (Ht A B f t g) x y ∂γ ∂μ) t := by
  have hi : ∀ s, Integrable (fun f => ∫ g, Fnest β m (Ht A B f s g) ∂γ) μ := by
    intro s
    simp_rw [Ht_eq]
    let C := √s • A + √(1-s) • B
    have hg : Integrable (fun g : Fin (N+1) → ℝ => 1 + ‖g‖) γ := by
      simpa using integrable_one_add_norm_pow (N+1) 1
    have h : Integrable (fun z : (IL × IR → ℝ) × (Fin (N+1) → ℝ) =>
        Fnest β m (C *ᵥ z.2 + z.1)) (μ.prod γ) := by
      refine (((integrable_const |Fnest β m (0 : IL × IR → ℝ)|).add (hf.norm.comp_fst γ)).add
        ((hg.const_mul (cA C)).comp_snd μ)).mono'
        ((continuous_Fnest hβ.ne' hm).comp (((contMV C).comp continuous_snd).add continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      simp only [Pi.add_apply, id_eq, Real.norm_eq_abs]
      have he := Fnest_lipschitz hβ.ne' hm 0 (C *ᵥ z.2 + z.1)
      rw [sub_zero] at he
      linarith [(abs_sub_abs_le_abs_sub _ _).trans he, norm_add_le (C *ᵥ z.2) z.1,
        (show ‖C *ᵥ z.2‖ ≤ cA C * ‖z.2‖ from norm_mulVec_le C z.2), cA_nonneg C]
    exact h.integral_prod_left
  constructor
  · have hh : Integrable (fun g : Fin (N+1) → ℝ => 1 + ‖g‖) γ := by
      simpa using integrable_one_add_norm_pow (N+1) 1
    let C := ∫ g, (cA A + cA B) * (1 + ‖g‖) ∂γ
    refine continuousOn_of_dominated (bound := fun f => |Fnest β m 0 (IL := IL) (IR := IR)| + ‖f‖ + C)
      (fun t _ => (hi t).1) (fun t ht => ae_of_all _ fun f => ?_)
      (((integrable_const _).add hf.norm).add (integrable_const C))
      (ae_of_all _ fun f => (prop_rsb A B f hβ.ne' hm hAB).1)
    have h := Fnest_lipschitz hβ.ne' hm 0 f
    rw [sub_zero] at h
    have hhf := (abs_sub_abs_le_abs_sub _ _).trans h
    refine (norm_integral_le_integral_norm _).trans ?_
    have he := integral_mono_of_nonneg (μ := γ) (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_const |Fnest β m f|).add (hh.const_mul (cA A+cA B)))
      (ae_of_all _ (norm_Fnest_Ht_le A B f hβ.ne' hm t ht))
    simp only [Pi.add_apply] at he
    rw [integral_add (integrable_const _) (hh.const_mul _)] at he
    simp only [integral_const,probReal_univ,one_smul] at he
    exact he.trans (add_le_add_left (by linarith) _)
  intro t ht
  let D := A*Aᵀ-B*Bᵀ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s f => ∫ g, Fnest β m (Ht A B f s g) ∂γ)
    (F' := fun s f => 1/2 * ∑ x, ∑ y, D x y * ∫ g, dw β m (Ht A B f s g) x y ∂γ)
    (isOpen_Ioo.mem_nhds ht) (Eventually.of_forall fun s => (hi s).1) (hi t)
    ?_ (ae_of_all _ fun f s _ => ?_)
    (integrable_const (‖(1:ℝ)/2‖ * ∑ x, ∑ y, ‖D x y‖ * (|β| * (1+|m|))))
    (ae_of_all _ fun f => (prop_rsb A B f hβ.ne' hm hAB).2)).2
  · apply Measurable.aestronglyMeasurable
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun x _ =>
      Finset.measurable_fun_sum _ fun y _ => measurable_const.mul ?_)
    have hd : Continuous fun H : IL × IR → ℝ => dw β m H x y := by
      have hh := (contDiff_wt β m x).continuous_fderiv (by norm_num)
      simp_rw [← fderiv_wt_single]
      exact hh.clm_apply continuous_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    simp only [Ht_eq]
    exact (hd.comp (((contMV _).comp continuous_snd).add continuous_fst)).stronglyMeasurable
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))) (norm_nonneg _)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_integral_le_of_norm_le_const (C := |β| *(1+|m|)) (ae_of_all _ fun g => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact abs_dw_le _ _ _ _ _

include hf hβ hm in
theorem random_interp (hAB : A * Bᵀ = 0) :
    ContinuousOn (fun t => ∫ f, ∫ g, Fnest β m (Ht A B f t g) ∂γ ∂μ) (Set.Icc (0:ℝ) 1) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (∫ f, 1/2 * ∑ x, ∑ y, (A*Aᵀ-B*Bᵀ) x y * ∫ g, dw β m (Ht A B f t g) x y ∂γ ∂μ) t := by
  exact random_interp_signed hf hβ hm.ne' hAB
/- The derivative formula extends to both endpoints, including negative outer parameters. -/
include hf in
theorem random_interp_closed (hβ : 0 < β) (hm : m ≠ 0) (hAB : A * Bᵀ = 0) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (∫ f, 1/2 * ∑ x, ∑ y, (A*Aᵀ-B*Bᵀ) x y * ∫ g, dw β m (Ht A B f t g) x y ∂γ ∂μ)
      (Set.Icc 0 1) t := by
  let F := fun t => ∫ f, ∫ g, Fnest β m (Ht A B f t g) ∂γ ∂μ
  let D := A*Aᵀ-B*Bᵀ
  let d := fun t f => 1/2 * ∑ x, ∑ y, D x y * ∫ g, dw β m (Ht A B f t g) x y ∂γ
  let G := fun t => ∫ f, d t f ∂μ
  have hd (x y : IL × IR) : Continuous fun H => dw β m H x y := by
    have hh := (contDiff_wt β m x).continuous_fderiv (by norm_num)
    simp_rw [← fderiv_wt_single]
    exact hh.clm_apply continuous_const
  have hc : Continuous G := by
    apply continuous_of_dominated (bound := fun _ => ‖(1:ℝ)/2‖ * ∑ x, ∑ y, ‖D x y‖ * (|β| * (1+|m|)))
    · intro t
      apply Measurable.aestronglyMeasurable
      refine measurable_const.mul (Finset.measurable_fun_sum _ fun x _ =>
        Finset.measurable_fun_sum _ fun y _ => measurable_const.mul ?_)
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      simp only [Ht_eq]
      exact ((hd x y).comp (((contMV _).comp continuous_snd).add continuous_fst)).stronglyMeasurable
    · intro t
      refine ae_of_all _ fun f => ?_
      unfold d
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))) (norm_nonneg _)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_integral_le_of_norm_le_const (C := |β| *(1+|m|)) (ae_of_all _ fun g => ?_)).trans (by simp)
      rw [Real.norm_eq_abs]
      exact abs_dw_le _ _ _ _ _
    · exact integrable_const _
    · refine ae_of_all _ fun f => continuous_const.mul (continuous_finsetSum _ fun x _ =>
        continuous_finsetSum _ fun y _ => continuous_const.mul ?_)
      exact continuous_of_dominated (bound := fun _ => |β| * (1+|m|))
        (fun t => ((hd x y).comp (continuous_Ht_g A B f t)).aestronglyMeasurable)
        (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_dw_le _ _ _ _ _)
        (integrable_const _) (ae_of_all _ fun g => (hd x y).comp (continuous_Ht_t A B f g))
  obtain ⟨hF,hder⟩ := random_interp_signed hf hβ hm hAB
  have diff : DifferentiableOn ℝ F (Set.Ioo 0 1) :=
    fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  have cont (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ContinuousWithinAt F (Set.Ioo 0 1) t :=
    (hF t ht).mono Set.Ioo_subset_Icc_self
  intro t ht
  rcases ht.1.eq_or_lt with e | l
  · subst t
    refine (hasDerivWithinAt_Ici_of_tendsto_deriv diff (cont 0 ht)
      (Ioo_mem_nhdsGT zero_lt_one) ?_).mono Set.Icc_subset_Ici_self
    exact (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx => (hder x hx).deriv.symm)
  rcases ht.2.eq_or_lt with e | r
  · subst t
    refine (hasDerivWithinAt_Iic_of_tendsto_deriv diff (cont 1 ht)
      (Ioo_mem_nhdsLT zero_lt_one) ?_).mono Set.Icc_subset_Iic_self
    exact (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto.congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun x hx => (hder x hx).deriv.symm)
  exact (hder t ⟨l,r⟩).hasDerivWithinAt


def meanPair (μ : Measure (IL × IR → ℝ)) (A B : Matrix (IL × IR) (Fin (N+1)) ℝ)
    (β m : ℝ) (P : IL × IR → IL × IR → ℝ) (t : ℝ) :=
  ∫ f, landscapePair A B P β m f t ∂μ

private lemma pair_int (P : IL × IR → IL × IR → ℝ) (t : ℝ) :
    Integrable (fun f => landscapePair A B P β m f t) μ :=
  Integrable.of_bound ((landscapePair_sm A B P).comp_measurable
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable _ (ae_of_all _ fun f =>
      landscapePair_bound A B P f t)

private lemma mean_mono {P Q : IL × IR → IL × IR → ℝ} (hle : ∀ x y, P x y ≤ Q x y) (t : ℝ) :
    meanPair μ A B β m P t ≤ meanPair μ A B β m Q t :=
  integral_mono (pair_int _ _) (pair_int _ _) fun f =>
    integral_mono (integrable_avgPair_Ht f _ _) (integrable_avgPair_Ht f _ _) fun _ => avgPair_mono β m _ hle

private lemma mean_sup (Q : IL × IR → IL × IR → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    meanPair μ A B β m Q t ≤ ⨆ s : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q s := by
  refine le_ciSup (f := fun s : Set.Icc (0:ℝ) 1 => meanPair μ A B β m Q s) ?_ ⟨t,ht⟩
  refine ⟨∑ x, ∑ y, |Q x y|,?_⟩
  rintro _ ⟨u,rfl⟩
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun f => landscapePair_bound A B Q f u)).trans (by simp))

variable {n c : ℝ} (hn : 0 < n) (hAB : A * Bᵀ = 0) (P : IL × IR → IL × IR → ℝ)
    (hD : ∀ x y, (A * Aᵀ - B * Bᵀ) x y = n * P x y - c)
    (hP : ∀ x y, x.2 = y.2 → P x y = 0)
include hf hβ hm hn hAB hD hP
theorem random_gap (Q : IL × IR → IL × IR → ℝ) (hq : ∀ x y, |P x y| ≤ Q x y) :
    |(∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ)/n - (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ)/n| ≤
      β*m/2 * (⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q t) + epsBM IL IR β m / n := by
  have hi : |∫ t in (0:ℝ)..1, meanPair μ A B β m P t| ≤
      ⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q t := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := meanPair μ A B β m P) (C := ⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q t) fun t ht => by
        rw [Real.norm_eq_abs]
        rw [Set.uIoc_of_le zero_le_one] at ht
        refine le_trans (b := meanPair μ A B β m Q t) ?_ (mean_sup Q ⟨ht.1.le,ht.2⟩)
        rw [abs_le]
        refine ⟨neg_le.mp ?_, mean_mono (fun x y => (le_abs_self _).trans (hq x y)) t⟩
        have h := mean_mono (μ := μ) (A := A) (B := B) (β := β) (m := m)
          (fun x y => (neg_le_abs _).trans (hq x y)) t
        simpa [meanPair,landscapePair,avgPair,mul_neg,sum_neg_distrib,integral_neg] using h
    simpa using he
  have e := (random_rsb A B hf P hβ hm hAB n c hD hP).2
  rw [← sub_div,abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ β*n*m/2 by positivity)
  unfold meanPair at *
  rw [← abs_of_nonneg (show 0 ≤ β*n*m/2 by positivity), ← abs_mul] at h
  have step : ∀ a b r u : ℝ, |a-b| ≤ r → |b| ≤ u → |a| ≤ u + r := by
    intro a b r u hab hb
    linarith [abs_sub_abs_le_abs_sub a b]
  exact (step _ _ _ _ e h).trans_eq (by rw [abs_of_pos (show 0 < β*n*m/2 by positivity)]; ring)

omit hf hβ hm hn hAB hD hP in
lemma meanPair_cont : Continuous (meanPair μ A B β m P) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    tendsto_integral_filter_of_dominated_convergence (fun _ => ∑ x, ∑ y, |P x y|)
      (Eventually.of_forall fun s => (pair_int P s).1)
      (Eventually.of_forall fun s => ae_of_all _ fun f => landscapePair_bound A B P f s)
      (integrable_const _) (ae_of_all _ fun f => (continuous_EavgPair A B f P).continuousAt)

theorem random_lower (Q : IL × IR → IL × IR → ℝ) (hq : ∀ x y, -Q x y ≤ P x y) :
    (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ) - β*n*m/2 * (∫ t in (0:ℝ)..1, meanPair μ A B β m Q t) -
      epsBM IL IR β m ≤ (∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ) := by
  have hi : -(∫ t in (0:ℝ)..1, meanPair μ A B β m Q t) ≤ ∫ t in (0:ℝ)..1, meanPair μ A B β m P t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((meanPair_cont Q).neg.intervalIntegrable _ _) ((meanPair_cont P).intervalIntegrable _ _) fun t _ => ?_
    have h := mean_mono (μ := μ) (A := A) (B := B) (β := β) (m := m) hq t
    simpa [meanPair,landscapePair,avgPair,mul_neg,sum_neg_distrib,integral_neg] using h
  have e := (abs_le.mp (random_rsb A B hf P hβ hm hAB n c hD hP).2).1
  unfold meanPair at *
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ β*n*m/2 by positivity)]

theorem random_lower_sup (Q : IL × IR → IL × IR → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hq : ∀ x y, -(d*Q x y) ≤ P x y) :
    (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ) - β*n*m/2 * (d * ⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q t) -
      epsBM IL IR β m ≤ (∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ) := by
  refine le_trans ?_ (random_lower hf hβ hm hn hAB P hD hP (fun x y => d*Q x y) hq)
  gcongr
  have he : ∀ H : IL × IR → ℝ, avgPair β m H (fun x y => d*Q x y) = d*avgPair β m H Q := by
    intro H
    simp only [avgPair,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hi := intervalIntegral.integral_mono_on zero_le_one
    ((meanPair_cont (μ := μ) (A := A) (B := B) (β := β) (m := m) Q).intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume)) (fun _ ht => mean_sup Q ht)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hi
  simp only [meanPair,landscapePair,he,integral_const_mul,intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hi hd

omit hβ hm hn hAB hD hP in
theorem random_comparison (h : ∀ f, (∫ g, Vmm (B *ᵥ g + f) ∂γ) ≤ ∫ g, Vmm (A *ᵥ g + f) ∂γ) :
    (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ) ≤ ∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ :=
  integral_mono (random_value_int B hf).integral_prod_left (random_value_int A hf).integral_prod_left h

omit hβ hm hn hAB hD hP
variable {k ι κ : Type} [Fintype k] [Fintype ι] [Fintype κ]

theorem random_shell_bounds {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {n p : ℝ} (hn : 0 < n) (hp : 0 < p)
    {QL QR : Matrix k k ℝ} (hQL : QLᵀ = QL) (hQR : QRᵀ = QR) {lL lR : ℝ} (hlL : 0 ≤ lL) (hlR : 0 ≤ lR)
    (hQLl : ∀ w : k → ℝ, w ⬝ᵥ (QL *ᵥ w) ≤ lL * (w ⬝ᵥ w)) (hQRl : ∀ w : k → ℝ, w ⬝ᵥ (QR *ᵥ w) ≤ lR * (w ⬝ᵥ w))
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) :
    let V := fun C : Matrix (IL × IR) (Fin (N+1)) ℝ => ∫ f, ∫ g, Vmm (C *ᵥ g + f) ∂γ ∂μ
    let d := √lL * √lR
    let Q := fun x y : IL × IR => (1/4) * (frob (Lc x.1-Lc y.1) (Lc x.1-Lc y.1) / n) *
        (frob (Rc x.2-Rc y.2) (Rc x.2-Rc y.2) / p) + d*dLdR n p Lc Rc x y
    V B - β*n*m/2 * (∫ t in (0:ℝ)..1, meanPair μ A B β m (skewNeg n p Lc Rc) t) - epsBM IL IR β m ≤ V A ∧
    V B - β*n*m/2 * (d * ⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m (dLdR n p Lc Rc) t) - epsBM IL IR β m ≤ V A ∧
    |V A / n - V B / n| ≤ β*m/2 * (⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q t) + epsBM IL IR β m / n := by
  let R := Pi2 n p QL QR Lc Rc
  have he := shell_D hn.ne' hp.ne' h
  have hs := Pi2_shared (n := n) (QL := QL) (Lc := Lc) hp.ne' hR
  have hlo : ∀ x y, -skewNeg n p Lc Rc x y ≤ R x y := by
    intro x y
    unfold R
    rw [Pi2, bracket_split n p hQL hQR,skewNeg]
    linarith [piSym_nonneg hn hp (hL x.1) (hL y.1) (hR x.2) (hR y.2),
      le_max_right 0 (-piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2))]
  have hsk : ∀ x y : IL × IR, |piSkew n p (Lc x.1) (Lc y.1) (Rc x.2) (Rc y.2)| ≤ √lL * √lR * dLdR n p Lc Rc x y := by
    intro x y
    exact (abs_piSkew_le hn hp hlL hlR hQLl hQRl (L2 := Lc y.1) (R2 := Rc y.2) (hL x.1) (hR x.2)).trans_eq
      (by unfold dLdR; ring)
  refine ⟨random_lower hf hβ hm hn h.indep R he hs _ hlo,
    random_lower_sup hf hβ hm hn h.indep R he hs _ (by positivity) ?_,
    random_gap hf hβ hm hn h.indep R he hs _ ?_⟩
  · intro x y
    exact le_trans (neg_le_neg ((max_le (abs_nonneg _) (neg_le_abs _)).trans (hsk x y))) (hlo x y)
  · intro x y
    unfold R Pi2
    rw [bracket_split n p hQL hQR]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hsk x y))
    rw [abs_of_nonneg (piSym_nonneg hn hp (hL _) (hL _) (hR _) (hR _))]
    exact piSym_le hn hp (hL _) (hL _) (hR _) (hR _)


theorem random_offshell {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0)
    {Mf : Matrix ι k ℝ → Matrix k k ℝ} {Nf : Matrix κ k ℝ → Matrix k k ℝ}
    (hN : ∀ R, Nf R * (Nf R)ᵀ = cg p R R)
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (h : GaussRepOff (A := A) (B := B) n p Mf Nf Lc Rc) :
    (∫ f, ∫ g, Fnest β m (A *ᵥ g + f) ∂γ ∂μ) - (∫ f, ∫ g, Fnest β m (B *ᵥ g + f) ∂γ ∂μ) =
      β*n*m/2 * ∫ t in (0:ℝ)..1, meanPair μ A B β m (bracketOff n p Mf Nf Lc Rc) t := by
  refine (random_rsb A B hf (bracketOff n p Mf Nf Lc Rc) hβ hm h.indep n 0
    (fun x y => ?_) (fun x y hxy => ?_)).1
  · rw [sub_zero, Matrix.sub_apply, h.covZ, h.covPsi, bracketOff, ← offshell_D_eq]
    simp only [cg, frob_smul_left, frob_smul_right]
    rw [frob_comm (Mf (Lc x.1) * (Mf (Lc y.1))ᵀ) ((Rc x.2)ᵀ * Rc y.2),
      frob_comm (Nf (Rc x.2) * (Nf (Rc y.2))ᵀ) ((Lc x.1)ᵀ * Lc y.1)]
    field_simp
  · rw [bracketOff, hxy, hN, sub_self]
    simp [frob]

omit hf in
theorem random_intra {K d : ℝ} (hd : 0 ≤ d)
    (h : ∀ᵐ f ∂μ, ∀ t g, d * |avgPair β m (Ht A B f t g) P| ≤ K) :
    d * (∫ t in (0:ℝ)..1, |meanPair μ A B β m P t|) ≤ K := by
  rw [← intervalIntegral.integral_const_mul]
  have hi := intervalIntegral.integral_mono_on zero_le_one
    (((meanPair_cont (μ := μ) (A := A) (B := B) (β := β) (m := m) P).abs.const_mul d).intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume) (c := K)) (fun t _ => by
      unfold meanPair
      refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hd).trans ?_
      rw [← integral_const_mul]
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg hd (abs_nonneg _)) (integrable_const K) ?_).trans (by simp)
      filter_upwards [h] with f hf
      unfold landscapePair
      refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hd).trans ?_
      rw [← integral_const_mul]
      exact (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg hd (abs_nonneg _)) (integrable_const K)
        (ae_of_all _ (hf t))).trans (by simp))
  simpa using hi

theorem random_scalar [Unique k] {β m n p : ℝ} (hβ : 0 < β) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    {QL QR : Matrix k k ℝ} {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hL : ∀ L, OnShell n QL (Lc L)) (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) :
    let V := fun C : Matrix (IL × IR) (Fin (N+1)) ℝ => ∫ f, ∫ g, Vmm (C *ᵥ g + f) ∂γ ∂μ
    let Q := fun x y : IL × IR => (frob (Lc x.1-Lc y.1) (Lc x.1-Lc y.1) / n) *
        (frob (Rc x.2-Rc y.2) (Rc x.2-Rc y.2) / p)
    0 ≤ V A / n - V B / n ∧ V A / n - V B / n ≤
      β*m/8 * (⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q t) + epsBM IL IR β m / n := by
  intro V Q
  have he := random_comparison hf (fun f => thm_rsb_k1 f hm hn hp hL hR h)
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right he hn.le),?_⟩
  have hq : ∀ x y, |Pi2 n p QL QR Lc Rc x y| ≤ (1/4)*Q x y := by
    intro x y
    rw [Pi2,bracket_unique hn.ne' hp.ne' (hL _) (hL _) (hR _) (hR _)]
    have := frob_self_nonneg (Lc x.1-Lc y.1)
    have := frob_self_nonneg (Rc x.2-Rc y.2)
    unfold Q
    rw [abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  have eg := random_gap hf hβ hm hn h.indep _ (shell_D hn.ne' hp.ne' h) (Pi2_shared hp.ne' hR) _ hq
  refine (le_abs_self _).trans (eg.trans ?_)
  have eq : ∀ H : IL × IR → ℝ, avgPair β m H (fun x y => (1/4)*Q x y) = (1/4)*avgPair β m H Q := by
    intro H
    simp only [avgPair,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hsup : (⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m (fun x y => (1/4)*Q x y) t) ≤
      1/4 * ⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β m Q t := by
    have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
    refine ciSup_le fun t => ?_
    have ht := mul_le_mul_of_nonneg_left (mean_sup (μ := μ) (A := A) (B := B) (β := β) (m := m) Q t.2)
      (by norm_num : (0:ℝ) ≤ 1/4)
    simpa only [meanPair,landscapePair,eq,integral_const_mul] using ht
  exact add_le_add_left ((mul_le_mul_of_nonneg_left hsup (show 0 ≤ β*m/2 by positivity)).trans_eq (by ring)) _

/-- Thermal concentration on the left, at the actual choice m = 1 / √β.
Both entropy terms are retained. -/
theorem thermal_gap [Unique k] {β n p C : ℝ} (hb : 0 < β) (hn : 0 < n) (hp : 0 < p)
    {QL QR : Matrix k k ℝ} {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hL : ∀ L, OnShell n QL (Lc L)) (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc)
    (hth : ∀ t ∈ Set.Icc (0:ℝ) 1, meanPair μ A B β (1/√β)
      (fun x y => frob (Lc x.1-Lc y.1) (Lc x.1-Lc y.1) / n) t ≤ C/β) :
    let V := fun M : Matrix (IL × IR) (Fin (N+1)) ℝ => ∫ f, ∫ g, Vmm (M *ᵥ g + f) ∂γ ∂μ
    V A / n - V B / n ≤ C * trace QR / (2*√β) +
      log (Fintype.card IL) / (n*β) + log (Fintype.card IR) / (n*√β) := by
  intro V
  let L := fun x y : IL × IR => frob (Lc x.1-Lc y.1) (Lc x.1-Lc y.1) / n
  let R := fun x y : IL × IR => frob (Rc x.2-Rc y.2) (Rc x.2-Rc y.2) / p
  have hr (x y) : R x y ≤ 4 * trace QR :=
    (div_le_iff₀ hp).mpr ((frob_sub_le_shell (hR x.2) (hR y.2)).trans_eq (by ring))
  obtain ⟨i⟩ := ‹Nonempty IL›
  obtain ⟨j⟩ := ‹Nonempty IR›
  have ht : 0 ≤ 4 * trace QR := le_trans (div_nonneg (frob_self_nonneg _) hp.le) (hr (i,j) (i,j))
  have hs : (⨆ t : Set.Icc (0:ℝ) 1, meanPair μ A B β (1/√β) (fun x y => L x y * R x y) t) ≤
      (4 * trace QR) * (C/β) := by
    have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
    refine ciSup_le fun t => ?_
    have eq (H : IL × IR → ℝ) : avgPair β (1/√β) H (fun x y => 4 * trace QR * L x y) =
        4 * trace QR * avgPair β (1/√β) H L := by
      simp only [avgPair, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    refine le_trans (mean_mono (Q := fun x y => 4 * trace QR * L x y) (fun x y => ?_) t) ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hr x y) (div_nonneg (frob_self_nonneg _) hn.le)
    · simp_rw [meanPair, landscapePair, eq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hth t t.2) ht
  refine (random_scalar hf hb (by positivity : 0 < 1/√β) hn hp hL hR h).2.trans ?_
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ β*(1/√β)/8)) _).trans_eq ?_
  unfold epsBM
  have hsqrt : β * (1 / √β) = √β := by field_simp; rw [Real.sq_sqrt hb.le]
  rw [hsqrt]
  field_simp
  ring_nf
  simp [Real.sq_sqrt hb.le]
  ring

end GaussianComparison.Static
