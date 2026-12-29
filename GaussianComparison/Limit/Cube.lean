/-
Paper III, `sec:cube`: the hypercube (`thm:cubelm`, `lem:lifted1`, `prop:cubelift`, `prop:cube1rsb`,
`prop:cubesm`).

**Status: proved.** `lem:lifted1` (`lem_lifted1`), `prop:cubelift` (`prop_cubelift`), and `prop:cube1rsb`
(`prop_cube1rsb`) are proved; `thm:cubelm` is proved in `Limit/CubeLM.lean` and
`prop:cubesm` in `Limit/CubeSM.lean`.

Formulation.
* The hypercube code is `cubeCode p` (`Spectral.lean`), `I_L = 𝕊_L`, `Q_L = Q_R = 1`, `f = 0`; `V₁` is the concrete
  value `V1` of `Setting.lean`.
* `Φ` is the standard Gaussian distribution function, as the measure of `(−∞, x]` under `gaussianReal 0 1`.
* The rates `c`, `K`, `F₁`, `F₂` are `sInf`/`sSup` of explicit sets. Where the paper writes `c(t) = +∞` for `t ≤ 0`
  (in `F₁`), `F1` takes the infimum only over `r` with a positive argument (an infimum over the empty set is not
  used: for `t ≤ 0` the term is excluded, which is the same as `+∞`).
* `thm:cubelm`, `prop:cubelift` and `prop:cubesm` hold as stated; the comparisons with `√s_q` and between the
  bounds are numerical and are not stated.
-/
import GaussianComparison.Limit.Edge
import GaussianComparison.Limit.HierRec

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-- The standard Gaussian distribution function. -/
def PhiN (x : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)

lemma PhiN_eq_integral (x : ℝ) :
    PhiN x = ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
  rw [PhiN, Measure.real, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Iic]
  have hint : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) (Set.Iic x) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Iic x)), 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 t :=
    Eventually.of_forall fun t => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t
  have hpdf : ∀ t, ProbabilityTheory.gaussianPDF 0 1 t =
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t) := fun t => rfl
  simp_rw [hpdf]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

lemma PhiN_pos (x : ℝ) : 0 < PhiN x := by
  rw [PhiN_eq_integral]
  have hpdf_pos : ∀ t, 0 < ProbabilityTheory.gaussianPDFReal 0 1 t := fun t =>
    ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero
  have hsub : Set.Ioo (x - 1) x ⊆ Set.Iic x := fun t ht => ht.2.le
  have h1 : ∫ t in Set.Ioo (x - 1) x, ProbabilityTheory.gaussianPDFReal 0 1 t ≤
      ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t :=
    setIntegral_mono_set (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (Eventually.of_forall fun t => (hpdf_pos t).le) (Eventually.of_forall hsub)
  have h2 : 0 < ∫ t in Set.Ioo (x - 1) x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => (hpdf_pos t).le)
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
    have hsup : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ :=
      Function.support_eq_univ fun t => (hpdf_pos t).ne'
    rw [hsup, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  exact lt_of_lt_of_le h2 h1

lemma PhiN_le_one (x : ℝ) : PhiN x ≤ 1 := by
  rw [PhiN, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma PhiN_lt_one (x : ℝ) : PhiN x < 1 := by
  have hcompl : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) +
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) = 1 := by
    have hdisj : Disjoint (Set.Iic x) (Set.Ioi x) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 (Set.mem_Iic.1 h1) (Set.mem_Ioi.1 h2)
    have h1 := measureReal_union (μ := ProbabilityTheory.gaussianReal 0 1) hdisj measurableSet_Ioi
    rw [Set.Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one] at h1
    exact h1.symm
  have hpos : 0 < (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) := by
    rw [Measure.real, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Ioi]
    have hpdf_pos : ∀ t, 0 < ProbabilityTheory.gaussianPDFReal 0 1 t := fun t =>
      ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero
    have hint : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) (Set.Ioi x) volume :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
    have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioi x)), 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 t :=
      Eventually.of_forall fun t => (hpdf_pos t).le
    have hpdf : ∀ t, ProbabilityTheory.gaussianPDF 0 1 t =
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t) := fun t => rfl
    simp_rw [hpdf]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
      setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsup : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ :=
      Function.support_eq_univ fun t => (hpdf_pos t).ne'
    rw [hsup, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [PhiN]; linarith

lemma hasDerivAt_PhiN (x : ℝ) : HasDerivAt PhiN (ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  have hcont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    unfold ProbabilityTheory.gaussianPDFReal; fun_prop
  have hdiff : ∀ y : ℝ, PhiN y = PhiN 0 + ∫ t in (0 : ℝ)..y, ProbabilityTheory.gaussianPDFReal 0 1 t := by
    intro y
    rw [PhiN_eq_integral, PhiN_eq_integral]
    rcases le_total 0 y with h0y | hy0
    · have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 y) :=
        Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 (Set.mem_Iic.1 h1) (Set.mem_Ioc.1 h2).1
      rw [intervalIntegral.integral_of_le h0y, ← setIntegral_union hdisj measurableSet_Ioc
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn,
        Set.Iic_union_Ioc_eq_Iic h0y]
    · have hdisj : Disjoint (Set.Iic y) (Set.Ioc y 0) :=
        Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 (Set.mem_Iic.1 h1) (Set.mem_Ioc.1 h2).1
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy0]
      have hu := setIntegral_union (μ := volume) (f := ProbabilityTheory.gaussianPDFReal 0 1)
        hdisj measurableSet_Ioc
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      rw [Set.Iic_union_Ioc_eq_Iic hy0] at hu
      linarith
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x) (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt).const_add (PhiN 0)
  have heq : PhiN = fun y => PhiN 0 + ∫ t in (0 : ℝ)..y, ProbabilityTheory.gaussianPDFReal 0 1 t :=
    funext hdiff
  rw [heq]; exact hd

lemma tendsto_PhiN_atTop : Tendsto PhiN atTop (𝓝 1) := by
  have h1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := 1) one_ne_zero
  have hlim : Tendsto (fun x : ℝ => ∫ t, (Set.Iic x).indicator (ProbabilityTheory.gaussianPDFReal 0 1) t)
      atTop (𝓝 (∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (ProbabilityTheory.gaussianPDFReal 0 1)
      (Eventually.of_forall fun x =>
        ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Set.Iic x <;>
          simp [ht, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t),
            ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t])
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
      (Eventually.of_forall fun t => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop t] with x hx
        exact (Set.indicator_of_mem hx _).symm)
  rw [h1] at hlim
  refine hlim.congr fun x => ?_
  rw [MeasureTheory.integral_indicator measurableSet_Iic, ← PhiN_eq_integral]

/-- `c(t) = inf_a sup_{λ≥0} [λa − λ²/2 − log Φ(t + a − λ)]`. -/
def cRate (t : ℝ) : ℝ :=
  sInf (Set.range fun a : ℝ => sSup ((fun l => l * a - l ^ 2 / 2 - log (PhiN (t + a - l))) '' Set.Ici 0))

/-- `t₀(r) = √(α/r)(1 − r)`. -/
def t0 (α r : ℝ) : ℝ := √(α / r) * (1 - r)

/-- `s_lm = sup {s ∈ (0,1) : inf_{0<r≤s} [I(r) + c(t₀(r))] > log 2}`. -/
def slm (α : ℝ) : ℝ :=
  sSup {s ∈ Set.Ioo (0 : ℝ) 1 | log 2 < sInf ((fun r => Irate α r + cRate (t0 α r)) '' Set.Ioc 0 s)}

/-- `V₁` for the hypercube. -/
def cubeV1 (n p : ℕ) (ω : Noise n p 1 → ℝ) : ℝ := V1 (shell n one1) (Set.range (cubeCode p)) 0 ω

/- `thm:cubelm` is stated and proved in `Limit/CubeLM.lean`. -/

/-! ### Proof of `lem:lifted1` -/

private abbrev LNoise (n p : ℕ) := Noise n p 1 ⊕ Unit

private def lGam (n p : ℕ) : Measure (LNoise n p → ℝ) := gaussV (E := LNoise n p) 1

private def l1Norm {ι : Type*} [Fintype ι] (ξ : ι → ℝ) : ℝ := ∑ e, |ξ e|

private lemma l1Norm_nonneg {ι : Type*} [Fintype ι] (ξ : ι → ℝ) : 0 ≤ l1Norm ξ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma continuous_Vmm {IL IR : Type*} [Fintype IL] [Fintype IR] [Nonempty IL] [Nonempty IR] :
    Continuous (Vmm (IL := IL) (IR := IR)) := by
  have hlip : LipschitzWith 1 (Vmm (IL := IL) (IR := IR)) := by
    refine LipschitzWith.of_dist_le_mul fun H H' => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hpt : ∀ x, |H x - H' x| ≤ ‖H - H'‖ := fun x => by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (H - H') x
    have hone : ∀ A B : IL × IR → ℝ, (∀ x, A x ≤ B x + ‖H - H'‖) → Vmm A ≤ Vmm B + ‖H - H'‖ := fun A B hAB => by
      unfold Vmm
      obtain ⟨R, -, hR⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun R : IR => Finset.univ.sup' Finset.univ_nonempty fun L : IL => B (L, R))
      rw [hR]
      refine le_trans (Finset.inf'_le (fun R : IR => Finset.univ.sup' Finset.univ_nonempty fun L : IL => A (L, R))
        (Finset.mem_univ R)) ?_
      rw [Finset.sup'_le_iff]
      intro L _
      exact le_trans (hAB (L, R)) (by gcongr; exact Finset.le_sup' (fun L' : IL => B (L', R)) (Finset.mem_univ L))
    rw [abs_le]
    constructor
    · have h := hone H' H fun x => by linarith [(abs_le.1 (hpt x)).1]
      linarith
    · have h := hone H H' fun x => by linarith [(abs_le.1 (hpt x)).2]
      linarith
  exact hlip.continuous

private lemma integrable_exp_l1Norm {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun ξ : ι → ℝ => exp (c * l1Norm ξ)) (gaussV (E := ι) 1) := by
  have heq : (fun ξ : ι → ℝ => exp (c * l1Norm ξ)) = fun ξ => ∏ e : ι, exp (c * |ξ e|) := by
    funext ξ; simp only [l1Norm, Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod (f := fun (_ : ι) (x : ℝ) => exp (c * |x|)) fun _ =>
    integrable_exp_abs_N01 c

private lemma integrable_l1Norm_exp_l1Norm {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun ξ : ι → ℝ => l1Norm ξ * exp (c * l1Norm ξ)) (gaussV (E := ι) 1) := by
  refine (integrable_exp_l1Norm (ι := ι) (c + 1)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · have hc : Continuous (fun ξ : ι → ℝ => l1Norm ξ * exp (c * l1Norm ξ)) := by
      have hl : Continuous (l1Norm (ι := ι)) :=
        continuous_finsetSum Finset.univ fun e _ => (continuous_apply e).abs
      exact hl.mul (Real.continuous_exp.comp (continuous_const.mul hl))
    exact hc.aestronglyMeasurable
  · have hnn : 0 ≤ l1Norm ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (exp_pos _)]
    calc l1Norm ξ * exp (c * l1Norm ξ)
        ≤ exp (l1Norm ξ) * exp (c * l1Norm ξ) :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (Real.add_one_le_exp (l1Norm ξ))) (exp_pos _).le
      _ = exp ((c + 1) * l1Norm ξ) := by rw [← exp_add]; congr 1; ring

private lemma Vmm_eq_mmSet_range {a M : ℕ} (ha : 0 < a) (hM : 0 < M) {E F : Type*}
    (Lf : Fin a → E) (Rf : Fin M → F) (h : E → F → ℝ) :
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    Vmm (fun x : Fin a × Fin M => h (Lf x.1) (Rf x.2)) = mmSet (Set.range Lf) (Set.range Rf) h := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hsup : ∀ j : Fin M,
      (univ.sup' univ_nonempty fun i : Fin a => h (Lf i) (Rf j)) = supSet (Set.range Lf) h (Rf j) := by
    intro j
    rw [supSet, ← Set.range_comp]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro i _
      exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      exact Finset.le_sup' (fun i : Fin a => h (Lf i) (Rf j)) (Finset.mem_univ i)
  unfold Vmm
  rw [mmSet, ← Set.range_comp]
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    dsimp only [Function.comp_def]
    rw [← hsup j]
    exact Finset.inf'_le (fun j : Fin M => univ.sup' univ_nonempty fun i : Fin a => h (Lf i) (Rf j))
      (Finset.mem_univ j)
  · rw [Finset.le_inf'_iff]
    intro j _
    dsimp only
    rw [hsup j]
    exact csInf_le (Set.finite_range _).bddBelow ⟨j, rfl⟩

private def lGamSplitEquiv (n p : ℕ) : (LNoise n p → ℝ) ≃ᵐ (Noise n p 1 → ℝ) × ℝ where
  toFun ξ := (fun e => ξ (Sum.inl e), ξ (Sum.inr ()))
  invFun p' := Sum.elim p'.1 (fun _ => p'.2)
  left_inv ξ := by funext e; cases e <;> rfl
  right_inv p' := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.2 fun e => measurable_pi_apply (Sum.inl e)).prodMk (measurable_pi_apply (Sum.inr ()))
  measurable_invFun :=
    measurable_pi_iff.2 fun e => match e with
      | Sum.inl e' => (measurable_pi_apply e').comp measurable_fst
      | Sum.inr () => measurable_snd

private lemma measurePreserving_lGam_split (n p : ℕ) :
    MeasurePreserving (lGamSplitEquiv n p) (lGam n p) ((gam n p 1).prod (ProbabilityTheory.gaussianReal 0 1)) := by
  refine ⟨(lGamSplitEquiv n p).measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (lGamSplitEquiv n p).measurable (hs.prod ht)]
  have hpre : (lGamSplitEquiv n p) ⁻¹' (s ×ˢ t) =
      (fun ξ : LNoise n p → ℝ => fun e => ξ (Sum.inl e)) ⁻¹' s ∩
      (fun ξ : LNoise n p → ℝ => ξ (Sum.inr ())) ⁻¹' t := rfl
  rw [hpre]
  have hmeas_inl : Measurable (fun ξ : LNoise n p → ℝ => fun e => ξ (Sum.inl e)) :=
    measurable_pi_iff.2 fun e => measurable_pi_apply (Sum.inl e)
  let c : ENNReal := (ProbabilityTheory.gaussianReal 0 1) t
  by_cases hc0 : c = 0
  · have hmp_inr : MeasurePreserving (fun ξ : LNoise n p → ℝ => ξ (Sum.inr ()))
        (lGam n p) (ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : LNoise n p => ProbabilityTheory.gaussianReal 0 1) (Sum.inr ())
    have hzero : (lGam n p) ((fun ξ : LNoise n p → ℝ => ξ (Sum.inr ())) ⁻¹' t) = 0 := by
      rw [hmp_inr.measure_preimage ht.nullMeasurableSet]; exact hc0
    have hle : (lGam n p) ((fun ξ : LNoise n p → ℝ => fun e => ξ (Sum.inl e)) ⁻¹' s ∩
        (fun ξ : LNoise n p → ℝ => ξ (Sum.inr ())) ⁻¹' t) ≤ 0 :=
      (measure_mono Set.inter_subset_right).trans hzero.le
    rw [le_antisymm hle bot_le, show (ProbabilityTheory.gaussianReal 0 1) t = 0 from hc0, mul_zero]
  · have hctop : c ≠ ⊤ := measure_ne_top _ _
    let μ1 : Measure (Noise n p 1 → ℝ) :=
      c⁻¹ • ((lGam n p).restrict ((fun ξ : LNoise n p → ℝ => ξ (Sum.inr ())) ⁻¹' t)).map
        (fun ξ => fun e => ξ (Sum.inl e))
    have hμ_eq : gam n p 1 = μ1 := by
      refine Measure.pi_eq (fun s_rect hs_rect => ?_)
      simp only [μ1, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Measure.map_apply hmeas_inl (MeasurableSet.univ_pi hs_rect),
        Measure.restrict_apply (hmeas_inl (MeasurableSet.univ_pi hs_rect))]
      let rect : LNoise n p → Set ℝ := fun e => match e with | Sum.inl e' => s_rect e' | Sum.inr () => t
      have hrect_eq : (fun ξ : LNoise n p → ℝ => fun e => ξ (Sum.inl e)) ⁻¹' (Set.univ.pi s_rect) ∩
          (fun ξ : LNoise n p → ℝ => ξ (Sum.inr ())) ⁻¹' t = Set.univ.pi rect := by
        ext ξ
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · rintro ⟨h1, h2⟩ (e' | ⟨⟩)
          · exact h1 e'
          · exact h2
        · intro h
          exact ⟨fun e' => h (Sum.inl e'), h (Sum.inr ())⟩
      rw [hrect_eq, lGam, gaussV, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
      simp only [rect]
      rw [mul_comm (∏ x, _), ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    have h := congrArg (fun m : Measure (Noise n p 1 → ℝ) => c * m s) hμ_eq
    simp only [μ1, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hmeas_inl hs, Measure.restrict_apply (hmeas_inl hs)] at h
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] at h
    rw [← h, mul_comm]

private def liftCA {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL : ℝ) :
    Fin a × Fin M → LNoise n p → ℝ := fun x e =>
  match e with
  | Sum.inl (Sum.inl (r, c)) => (√(p : ℝ))⁻¹ * Lf x.1 r 0 * Rf x.2 c 0
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr () => √((n : ℝ) * qL)

private def liftCB {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL : ℝ) :
    Fin a × Fin M → LNoise n p → ℝ := fun x e =>
  match e with
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr (Sum.inl (c, _))) => √((n : ℝ) / p) * √qL * Rf x.2 c 0
  | Sum.inl (Sum.inr (Sum.inr (r, _))) => Lf x.1 r 0
  | Sum.inr () => 0

private def liftU {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Mat p 1 → ℝ)
    (qL θ : ℝ) (ξ : LNoise n p → ℝ) : Fin a × Fin M → ℝ := fun x =>
  (∑ e : LNoise n p, (sin θ * liftCA Lf Rf qL x e + cos θ * liftCB Lf Rf qL x e) * ξ e) + f (Lf x.1) (Rf x.2)

private def liftdU {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL θ : ℝ)
    (ξ : LNoise n p → ℝ) : Fin a × Fin M → ℝ := fun x =>
  ∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) * ξ e

private def liftP {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL : ℝ) :
    Fin a × Fin M → Fin a × Fin M → ℝ := fun x y =>
  (qL - frob (Lf x.1) (Lf y.1) / n) * (1 - frob (Rf x.2) (Rf y.2) / p)

private lemma lift_cov {n p a M : ℕ} (hn : 0 < n) (hp : 0 < p) {qL : ℝ} (hqL : 0 < qL)
    (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (θ : ℝ) (x y : Fin a × Fin M) :
    ∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
        (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) =
      sin θ * cos θ * ((n : ℝ) * liftP Lf Rf qL x y) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hAB : ∀ u v : Fin a × Fin M, ∑ e : LNoise n p, liftCA Lf Rf qL u e * liftCB Lf Rf qL v e = 0 := fun u v => by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [liftCA, liftCB]
  have hAA : ∑ e : LNoise n p, liftCA Lf Rf qL x e * liftCA Lf Rf qL y e =
      (p : ℝ)⁻¹ * frob (Lf x.1) (Lf y.1) * frob (Rf x.2) (Rf y.2) + n * qL := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [liftCA, mul_zero, Finset.sum_const_zero, add_zero, Finset.univ_unique, Finset.sum_singleton]
    have h1 : ∑ q : Fin n × Fin p, ((√(p : ℝ))⁻¹ * Lf x.1 q.1 0 * Rf x.2 q.2 0) *
        ((√(p : ℝ))⁻¹ * Lf y.1 q.1 0 * Rf y.2 q.2 0) =
        (p : ℝ)⁻¹ * frob (Lf x.1) (Lf y.1) * frob (Rf x.2) (Rf y.2) := by
      rw [Fintype.sum_prod_type]
      simp only [frob, Fin.sum_univ_one]
      have hsq : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hp0.le]
      rw [Finset.mul_sum (a := (p : ℝ)⁻¹), Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      calc (√(p : ℝ))⁻¹ * Lf x.1 r 0 * Rf x.2 c 0 * ((√(p : ℝ))⁻¹ * Lf y.1 r 0 * Rf y.2 c 0)
          = ((√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹) * (Lf x.1 r 0 * Lf y.1 r 0) * (Rf x.2 c 0 * Rf y.2 c 0) := by ring
        _ = (p : ℝ)⁻¹ * (Lf x.1 r 0 * Lf y.1 r 0) * (Rf x.2 c 0 * Rf y.2 c 0) := by rw [hsq]
    rw [h1, Real.mul_self_sqrt (by positivity)]
  have hBB : ∑ e : LNoise n p, liftCB Lf Rf qL x e * liftCB Lf Rf qL y e =
      ((n : ℝ) / p) * qL * frob (Rf x.2) (Rf y.2) + frob (Lf x.1) (Lf y.1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [liftCB, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    have h1 : ∑ q : Fin p × Fin 1, (√((n : ℝ) / p) * √qL * Rf x.2 q.1 0) * (√((n : ℝ) / p) * √qL * Rf y.2 q.1 0) =
        ((n : ℝ) / p) * qL * frob (Rf x.2) (Rf y.2) := by
      rw [Fintype.sum_prod_type]
      simp only [frob, Fin.sum_univ_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      calc √((n : ℝ) / p) * √qL * Rf x.2 c 0 * (√((n : ℝ) / p) * √qL * Rf y.2 c 0)
          = (√((n : ℝ) / p) * √((n : ℝ) / p)) * (√qL * √qL) * (Rf x.2 c 0 * Rf y.2 c 0) := by ring
        _ = ((n : ℝ) / p) * qL * (Rf x.2 c 0 * Rf y.2 c 0) := by
            rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt hqL.le]
    have h2 : ∑ q : Fin n × Fin 1, Lf x.1 q.1 0 * Lf y.1 q.1 0 = frob (Lf x.1) (Lf y.1) := by
      rw [Fintype.sum_prod_type]; simp [frob]
    rw [h1, h2]
  have h1 : ∀ e, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
      (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) =
      (sin θ * cos θ) * (liftCA Lf Rf qL x e * liftCA Lf Rf qL y e) -
      (sin θ * cos θ) * (liftCB Lf Rf qL x e * liftCB Lf Rf qL y e) +
      (cos θ ^ 2) * (liftCA Lf Rf qL x e * liftCB Lf Rf qL y e) -
      (sin θ ^ 2) * (liftCA Lf Rf qL y e * liftCB Lf Rf qL x e) := fun e => by ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hAB x y, hAB y x, hAA, hBB]
  simp only [liftP]
  field_simp [hn0.ne', hp0.ne']
  ring

private lemma liftU_zero {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1)
    (f : Mat n 1 → Mat p 1 → ℝ) (qL : ℝ) (ξ : LNoise n p → ℝ) (x : Fin a × Fin M) :
    liftU Lf Rf f qL 0 ξ x = Hc (√qL • one1) one1 f 0 (fun e => ξ (Sum.inl e)) (Lf x.1) (Rf x.2) := by
  simp only [liftU, sin_zero, zero_mul, cos_zero, one_mul, zero_add, Hc, sqrt_zero, sub_zero, sqrt_one, PsiC, PsiQ]
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [liftCB, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have h1 : ∑ q : Fin p × Fin 1, √((n : ℝ) / p) * √qL * Rf x.2 q.1 0 * ξ (Sum.inl (Sum.inr (Sum.inl q))) =
      √((n : ℝ) / p) * ∑ q : Fin p × Fin 1,
        ξ (Sum.inl (Sum.inr (Sum.inl q))) * (Rf x.2 * (√qL • one1)) q.1 q.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq2 : q.2 = 0 := Subsingleton.elim _ _
    rw [hq2]
    simp only [Matrix.mul_apply, Matrix.smul_apply, one1, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_one,
      ite_true, mul_one]
    ring
  have h2 : ∑ q : Fin n × Fin 1, Lf x.1 q.1 0 * ξ (Sum.inl (Sum.inr (Sum.inr q))) =
      ∑ q : Fin n × Fin 1, ξ (Sum.inl (Sum.inr (Sum.inr q))) * (Lf x.1 * one1) q.1 q.2 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq2 : q.2 = 0 := Subsingleton.elim _ _
    rw [hq2]
    simp only [Matrix.mul_apply, one1, Matrix.one_apply, Fin.sum_univ_one, ite_true, mul_one]
    ring
  rw [h1, h2]

private lemma liftU_pi_div_two {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1)
    (f : Mat n 1 → Mat p 1 → ℝ) (qL : ℝ) (ξ : LNoise n p → ℝ) (x : Fin a × Fin M) :
    liftU Lf Rf f qL (π / 2) ξ x =
      Hc 0 0 f 1 (fun e => ξ (Sum.inl e)) (Lf x.1) (Rf x.2) + √((n : ℝ) * qL) * ξ (Sum.inr ()) := by
  simp only [liftU, sin_pi_div_two, one_mul, cos_pi_div_two, zero_mul, add_zero, Hc, sqrt_one, sub_self, sqrt_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [liftCA, zero_mul, Finset.sum_const_zero, add_zero, Finset.univ_unique, Finset.sum_singleton]
  have h1 : ∑ q : Fin n × Fin p, (√(p : ℝ))⁻¹ * Lf x.1 q.1 0 * Rf x.2 q.2 0 * ξ (Sum.inl (Sum.inl q)) =
      Zc (Lf x.1) (Rf x.2) (fun e => ξ (Sum.inl e)) := by
    rw [Fintype.sum_prod_type]
    simp only [Zc, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Xof, Matrix.of_apply, Fin.sum_univ_one]
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1]; ring

private def liftK {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL : ℝ) : ℝ :=
  ∑ x : Fin a × Fin M, ∑ e : LNoise n p, (|liftCA Lf Rf qL x e| + |liftCB Lf Rf qL x e|)

private lemma liftK_nonneg {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL : ℝ) :
    0 ≤ liftK Lf Rf qL :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma lift_coeff_le_K {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL : ℝ)
    (x : Fin a × Fin M) (e : LNoise n p) :
    |liftCA Lf Rf qL x e| + |liftCB Lf Rf qL x e| ≤ liftK Lf Rf qL :=
  le_trans (Finset.single_le_sum (f := fun e' => |liftCA Lf Rf qL x e'| + |liftCB Lf Rf qL x e'|)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ e))
    (Finset.single_le_sum (f := fun x' => ∑ e' : LNoise n p, (|liftCA Lf Rf qL x' e'| + |liftCB Lf Rf qL x' e'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ x))

private lemma lift_trig_le_K {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (qL θ : ℝ)
    (x : Fin a × Fin M) (e : LNoise n p) :
    |sin θ * liftCA Lf Rf qL x e + cos θ * liftCB Lf Rf qL x e| ≤ liftK Lf Rf qL ∧
    |cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e| ≤ liftK Lf Rf qL := by
  have hK := lift_coeff_le_K Lf Rf qL x e
  constructor
  · calc |sin θ * liftCA Lf Rf qL x e + cos θ * liftCB Lf Rf qL x e|
        ≤ |sin θ * liftCA Lf Rf qL x e| + |cos θ * liftCB Lf Rf qL x e| := abs_add_le _ _
      _ = |sin θ| * |liftCA Lf Rf qL x e| + |cos θ| * |liftCB Lf Rf qL x e| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |liftCA Lf Rf qL x e| + 1 * |liftCB Lf Rf qL x e| :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_sin_le_one θ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_cos_le_one θ) (abs_nonneg _))
      _ ≤ liftK Lf Rf qL := by linarith
  · calc |cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e|
        ≤ |cos θ * liftCA Lf Rf qL x e| + |sin θ * liftCB Lf Rf qL x e| := abs_sub _ _
      _ = |cos θ| * |liftCA Lf Rf qL x e| + |sin θ| * |liftCB Lf Rf qL x e| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |liftCA Lf Rf qL x e| + 1 * |liftCB Lf Rf qL x e| :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_cos_le_one θ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_sin_le_one θ) (abs_nonneg _))
      _ ≤ liftK Lf Rf qL := by linarith

private lemma liftU_sub_le {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1)
    (f : Mat n 1 → Mat p 1 → ℝ) (qL θ : ℝ) (ξ : LNoise n p → ℝ) (x : Fin a × Fin M) :
    |liftU Lf Rf f qL θ ξ x - f (Lf x.1) (Rf x.2)| ≤ liftK Lf Rf qL * l1Norm ξ := by
  simp only [liftU, add_sub_cancel_right]
  calc |∑ e : LNoise n p, (sin θ * liftCA Lf Rf qL x e + cos θ * liftCB Lf Rf qL x e) * ξ e|
      ≤ ∑ e : LNoise n p, |(sin θ * liftCA Lf Rf qL x e + cos θ * liftCB Lf Rf qL x e) * ξ e| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : LNoise n p, liftK Lf Rf qL * |ξ e| := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (lift_trig_le_K Lf Rf qL θ x e).1 (abs_nonneg _)
    _ = liftK Lf Rf qL * l1Norm ξ := by rw [← Finset.mul_sum]; rfl

private lemma liftdU_le {n p a M : ℕ} (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1)
    (qL θ : ℝ) (ξ : LNoise n p → ℝ) (x : Fin a × Fin M) :
    |liftdU Lf Rf qL θ ξ x| ≤ liftK Lf Rf qL * l1Norm ξ := by
  simp only [liftdU]
  calc |∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) * ξ e|
      ≤ ∑ e : LNoise n p, |(cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) * ξ e| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : LNoise n p, liftK Lf Rf qL * |ξ e| := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (lift_trig_le_K Lf Rf qL θ x e).2 (abs_nonneg _)
    _ = liftK Lf Rf qL * l1Norm ξ := by rw [← Finset.mul_sum]; rfl

private lemma lift_mono {n p a M : ℕ} (hn : 0 < n) (hp : 0 < p) {qL : ℝ} (hqL : 0 < qL)
    (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (ha : 0 < a) (hM : 0 < M)
    (hL : ∀ i, Lf i ∈ shell n (sc qL)) (hR : ∀ i, Rf i ∈ shell p one1)
    (f : Mat n 1 → Mat p 1 → ℝ) {κ β lam : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hlam : κ < lam) :
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (∫ ξ, exp (-κ * Fnest β (lam / β) (liftU Lf Rf f qL (π / 2) ξ)) ∂lGam n p) ≤
      ∫ ξ, exp (-κ * Fnest β (lam / β) (liftU Lf Rf f qL 0 ξ)) ∂lGam n p := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hlam0 : 0 < lam := lt_trans hκ hlam
  set m := lam / β
  have hm0 : 0 < m := div_pos hlam0 hβ
  have hbm : β * m = lam := mul_div_cancel₀ lam hβ.ne'
  set K := liftK Lf Rf qL
  have hK0 : 0 ≤ K := liftK_nonneg Lf Rf qL
  set f0 : Fin a × Fin M → ℝ := fun x => f (Lf x.1) (Rf x.2)
  set C0 : ℝ := exp (κ * |Fnest β m f0|)
  have hF_bd : ∀ θ ξ, |Fnest β m (liftU Lf Rf f qL θ ξ) - Fnest β m f0| ≤ K * l1Norm ξ := fun θ ξ => by
    refine (Fnest_lipschitz hβ.ne' hm0.ne' f0 (liftU Lf Rf f qL θ ξ)).trans ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (l1Norm_nonneg ξ))]
    intro x
    simpa [Pi.sub_apply, Real.norm_eq_abs, f0] using liftU_sub_le Lf Rf f qL θ ξ x
  have hexp_bd : ∀ θ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) ≤ C0 * exp (κ * K * l1Norm ξ) := fun θ ξ => by
    have h1 : -κ * Fnest β m (liftU Lf Rf f qL θ ξ) ≤ κ * |Fnest β m f0| + κ * K * l1Norm ξ := by
      have := (abs_le.1 (hF_bd θ ξ)).1
      have := neg_abs_le (Fnest β m f0)
      nlinarith
    calc exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) ≤ exp (κ * |Fnest β m f0| + κ * K * l1Norm ξ) := exp_le_exp.2 h1
      _ = C0 * exp (κ * K * l1Norm ξ) := exp_add _ _
  have hU_cont : ∀ θ, Continuous (liftU Lf Rf f qL θ) := fun θ =>
    continuous_pi fun x =>
      (continuous_finsetSum Finset.univ fun e _ => continuous_const.mul (continuous_apply e)).add continuous_const
  have hF_cont : Continuous (fun H : Fin a × Fin M → ℝ => Fnest β m H) :=
    continuous_iff_continuousAt.2 fun H => (hasFDerivAt_Fnest β m H hβ.ne' hm0.ne').continuousAt
  have hP_same : ∀ x y, x.2 = y.2 → liftP Lf Rf qL x y = 0 := fun x y hxy => by
    have hRf_norm : frob (Rf y.2) (Rf y.2) = (p : ℝ) := by
      simpa [one1, Matrix.trace] using frob_eq_trace_of_shell (hR y.2)
    simp only [liftP, hxy, hRf_norm, div_self hp0.ne', sub_self, mul_zero]
  have hP_nonneg : ∀ x y, 0 ≤ liftP Lf Rf qL x y := fun x y => by
    have hLf_norm : ∀ i, frob (Lf i) (Lf i) = (n : ℝ) * qL := fun i => by
      simpa [sc, Matrix.trace] using frob_eq_trace_of_shell (hL i)
    have hRf_norm : ∀ j, frob (Rf j) (Rf j) = (p : ℝ) := fun j => by
      simpa [one1, Matrix.trace] using frob_eq_trace_of_shell (hR j)
    have h1 : |frob (Lf x.1) (Lf y.1)| ≤ (n : ℝ) * qL := by
      calc |frob (Lf x.1) (Lf y.1)| ≤ √(frob (Lf x.1) (Lf x.1)) * √(frob (Lf y.1) (Lf y.1)) := abs_frob_le _ _
        _ = (n : ℝ) * qL := by rw [hLf_norm, hLf_norm, Real.mul_self_sqrt (by positivity)]
    have h2 : |frob (Rf x.2) (Rf y.2)| ≤ (p : ℝ) := by
      calc |frob (Rf x.2) (Rf y.2)| ≤ √(frob (Rf x.2) (Rf x.2)) * √(frob (Rf y.2) (Rf y.2)) := abs_frob_le _ _
        _ = (p : ℝ) := by rw [hRf_norm, hRf_norm, Real.mul_self_sqrt hp0.le]
    have hL' : frob (Lf x.1) (Lf y.1) / n ≤ qL := (div_le_iff₀ hn0).2 (by linarith [(abs_le.1 h1).2])
    have hR' : frob (Rf x.2) (Rf y.2) / p ≤ 1 := (div_le_iff₀ hp0).2 (by linarith [(abs_le.1 h2).2])
    exact mul_nonneg (sub_nonneg.2 hL') (sub_nonneg.2 hR')
  let Ψ : ℝ → ℝ := fun θ => ∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) ∂lGam n p
  have hΨ_deriv : ∀ θ : ℝ, HasDerivAt Ψ
      (∫ ξ, -κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
        ∑ x, wt β m (liftU Lf Rf f qL θ ξ) x * liftdU Lf Rf qL θ ξ x ∂lGam n p) θ := by
    intro θ
    have hpt : ∀ ξ θ', HasDerivAt (fun t => exp (-κ * Fnest β m (liftU Lf Rf f qL t ξ)))
        (-κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ' ξ)) *
          ∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x) θ' := fun ξ θ' => by
      have hdU' : HasDerivAt (fun t => liftU Lf Rf f qL t ξ) (liftdU Lf Rf qL θ' ξ) θ' := by
        rw [hasDerivAt_pi]
        intro x
        have hsum : HasDerivAt (fun t => ∑ e : LNoise n p,
              (sin t * liftCA Lf Rf qL x e + cos t * liftCB Lf Rf qL x e) * ξ e)
            (∑ e : LNoise n p, (cos θ' * liftCA Lf Rf qL x e - sin θ' * liftCB Lf Rf qL x e) * ξ e) θ' := by
          refine HasDerivAt.fun_sum fun e _ => ?_
          have h1 := ((hasDerivAt_sin θ').mul_const (liftCA Lf Rf qL x e)).add
            ((hasDerivAt_cos θ').mul_const (liftCB Lf Rf qL x e))
          have h2 := h1.mul_const (ξ e)
          convert h2 using 1; ring
        simpa [liftU, liftdU] using hsum.add_const (f (Lf x.1) (Rf x.2))
      have hdF : HasDerivAt (fun t => Fnest β m (liftU Lf Rf f qL t ξ))
          (∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x) θ' := by
        have h1 := (hasFDerivAt_Fnest β m (liftU Lf Rf f qL θ' ξ) hβ.ne' hm0.ne').comp_hasDerivAt θ' hdU'
        have hval : (∑ y : Fin a × Fin M, wt β m (liftU Lf Rf f qL θ' ξ) y •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a × Fin M => ℝ) y) (liftdU Lf Rf qL θ' ξ) =
            ∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x := by
          simp [ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [hval] at h1
        exact h1
      have hde := (hdF.const_mul (-κ)).exp
      convert hde using 1; ring
    let bound : (LNoise n p → ℝ) → ℝ := fun ξ => κ * C0 * K * (l1Norm ξ * exp (κ * K * l1Norm ξ))
    have hbound_int : Integrable bound (lGam n p) :=
      (integrable_l1Norm_exp_l1Norm (ι := LNoise n p) (κ * K)).const_mul (κ * C0 * K)
    have hmeas : ∀ θ', AEStronglyMeasurable (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL θ' ξ))) (lGam n p) :=
      fun θ' => (Real.continuous_exp.comp (continuous_const.mul (hF_cont.comp (hU_cont θ')))).aestronglyMeasurable
    have hint0 : Integrable (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ))) (lGam n p) :=
      ((integrable_exp_l1Norm (ι := LNoise n p) (κ * K)).const_mul C0).mono' (hmeas θ)
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hexp_bd θ ξ)
    have hd_meas : AEStronglyMeasurable
        (fun ξ => -κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
          ∑ x, wt β m (liftU Lf Rf f qL θ ξ) x * liftdU Lf Rf qL θ ξ x) (lGam n p) := by
      have hwt_c : ∀ x, Continuous (fun ξ => wt β m (liftU Lf Rf f qL θ ξ) x) := fun x =>
        ((contDiff_wt β m x).continuous).comp (hU_cont θ)
      have hdU_c : ∀ x, Continuous (fun ξ => liftdU Lf Rf qL θ ξ x) := fun x =>
        continuous_finsetSum Finset.univ fun e _ => continuous_const.mul (continuous_apply e)
      exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hF_cont.comp (hU_cont θ))))).mul
        (continuous_finsetSum Finset.univ fun x _ => (hwt_c x).mul (hdU_c x))).aestronglyMeasurable
    have hdom : ∀ᵐ ξ ∂lGam n p, ∀ θ' ∈ Metric.ball θ 1,
        ‖-κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ' ξ)) *
          ∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x‖ ≤ bound ξ := by
      refine Eventually.of_forall fun ξ θ' _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hκ, abs_of_pos (exp_pos _)]
      have hsum_le : |∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x| ≤ K * l1Norm ξ := by
        calc |∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x|
            ≤ ∑ x, |wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * (K * l1Norm ξ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [abs_mul, abs_of_nonneg (wt_nonneg β m (liftU Lf Rf f qL θ' ξ) x)]
              exact mul_le_mul_of_nonneg_left (liftdU_le Lf Rf qL θ' ξ x) (wt_nonneg β m (liftU Lf Rf f qL θ' ξ) x)
          _ = K * l1Norm ξ := by rw [← Finset.sum_mul, wt_sum, one_mul]
      calc κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ' ξ)) *
            |∑ x, wt β m (liftU Lf Rf f qL θ' ξ) x * liftdU Lf Rf qL θ' ξ x|
          ≤ κ * (C0 * exp (κ * K * l1Norm ξ)) * (K * l1Norm ξ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hexp_bd θ' ξ) hκ.le) hsum_le (abs_nonneg _) (by positivity)
        _ = bound ξ := by simp only [bound]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL t ξ)))
      (F' := fun t ξ => -κ * exp (-κ * Fnest β m (liftU Lf Rf f qL t ξ)) *
        ∑ x, wt β m (liftU Lf Rf f qL t ξ) x * liftdU Lf Rf qL t ξ x)
      (bound := bound) (s := Metric.ball θ 1) (Metric.ball_mem_nhds θ zero_lt_one)
      (Eventually.of_forall hmeas) hint0 hd_meas hdom hbound_int
      (Eventually.of_forall fun ξ θ' _ => hpt ξ θ')).2
  have hΨ_deriv_nonpos : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2),
      (∫ ξ, -κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
        ∑ x, wt β m (liftU Lf Rf f qL θ ξ) x * liftdU Lf Rf qL θ ξ x ∂lGam n p) ≤ 0 := by
    intro θ hθ
    have hsc : 0 ≤ sin θ * cos θ := mul_nonneg (sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [pi_pos])⟩)
      (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
    have hdw_c : ∀ x y, Continuous (fun ξ => dw β m (liftU Lf Rf f qL θ ξ) x y) := fun x y => by
      have hc : Continuous (fun H : Fin a × Fin M → ℝ => dw β m H x y) := by
        have heq : (fun H : Fin a × Fin M → ℝ => dw β m H x y) =
            fun H => Dwt β m H x (Pi.single y 1) := funext fun H => (Dwt_single β m H x y).symm
        rw [heq]
        have hfderiv : Continuous (fun H => fderiv ℝ (fun H' => wt β m H' x) H) :=
          (contDiff_wt β m x).continuous_fderiv one_ne_zero
        have hfeq : ∀ H, Dwt β m H x = fderiv ℝ (fun H' => wt β m H' x) H := fun H =>
          (hasFDerivAt_wt β m H x).fderiv.symm
        simp_rw [hfeq]
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single y 1)).continuous.comp hfderiv
      exact hc.comp (hU_cont θ)
    have hG_int : ∀ x, Integrable (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
        wt β m (liftU Lf Rf f qL θ ξ) x) (lGam n p) := fun x => by
      have hG_cont : Continuous (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
          wt β m (liftU Lf Rf f qL θ ξ) x) :=
        (Real.continuous_exp.comp (continuous_const.mul (hF_cont.comp (hU_cont θ)))).mul
          (((contDiff_wt β m x).continuous).comp (hU_cont θ))
      refine ((integrable_exp_l1Norm (ι := LNoise n p) (κ * K)).const_mul C0).mono' hG_cont.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (wt_nonneg β m (liftU Lf Rf f qL θ ξ) x)]
      calc exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * wt β m (liftU Lf Rf f qL θ ξ) x
          ≤ exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * 1 :=
            mul_le_mul_of_nonneg_left (GaussianComparison.Static.wt_le_one β m (liftU Lf Rf f qL θ ξ) x) (exp_pos _).le
        _ ≤ C0 * exp (κ * K * l1Norm ξ) := by rw [mul_one]; exact hexp_bd θ ξ
    have hxG_int : ∀ x e, Integrable (fun ξ => ξ e * (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
        wt β m (liftU Lf Rf f qL θ ξ) x)) (lGam n p) := fun x e => by
      have hG_cont : Continuous (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
          wt β m (liftU Lf Rf f qL θ ξ) x) :=
        (Real.continuous_exp.comp (continuous_const.mul (hF_cont.comp (hU_cont θ)))).mul
          (((contDiff_wt β m x).continuous).comp (hU_cont θ))
      refine ((integrable_l1Norm_exp_l1Norm (ι := LNoise n p) (κ * K)).const_mul C0).mono'
        ((continuous_apply e).mul hG_cont).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
        abs_of_nonneg (wt_nonneg β m (liftU Lf Rf f qL θ ξ) x)]
      have hxe : |ξ e| ≤ l1Norm ξ := by
        unfold l1Norm; exact Finset.single_le_sum (f := fun e' => |ξ e'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
      have h1 : exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * wt β m (liftU Lf Rf f qL θ ξ) x ≤
          C0 * exp (κ * K * l1Norm ξ) := by
        calc exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * wt β m (liftU Lf Rf f qL θ ξ) x
            ≤ exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * 1 :=
              mul_le_mul_of_nonneg_left (GaussianComparison.Static.wt_le_one β m (liftU Lf Rf f qL θ ξ) x) (exp_pos _).le
          _ ≤ C0 * exp (κ * K * l1Norm ξ) := by rw [mul_one]; exact hexp_bd θ ξ
      calc |ξ e| * (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * wt β m (liftU Lf Rf f qL θ ξ) x)
          ≤ l1Norm ξ * (C0 * exp (κ * K * l1Norm ξ)) :=
            mul_le_mul hxe h1 (mul_nonneg (exp_pos _).le (wt_nonneg β m (liftU Lf Rf f qL θ ξ) x)) (l1Norm_nonneg ξ)
        _ = C0 * (l1Norm ξ * exp (κ * K * l1Norm ξ)) := by ring
    have hG'_int : ∀ x e, Integrable (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
        ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
          (dw β m (liftU Lf Rf f qL θ ξ) x y -
            κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)) (lGam n p) := fun x e => by
      have hcont : Continuous (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
          ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
            (dw β m (liftU Lf Rf f qL θ ξ) x y -
              κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)) :=
        (Real.continuous_exp.comp (continuous_const.mul (hF_cont.comp (hU_cont θ)))).mul
          (continuous_finsetSum Finset.univ fun y _ => continuous_const.mul
            ((hdw_c x y).sub ((continuous_const.mul (((contDiff_wt β m x).continuous).comp (hU_cont θ))).mul
              (((contDiff_wt β m y).continuous).comp (hU_cont θ)))))
      let B : ℝ := (Fintype.card (Fin a × Fin M) : ℝ) * K * (|β| * (1 + |m|) + κ)
      refine ((integrable_exp_l1Norm (ι := LNoise n p) (κ * K)).const_mul (C0 * B)).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hsum_le : |∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
          (dw β m (liftU Lf Rf f qL θ ξ) x y -
            κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)| ≤ B := by
        calc |∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
              (dw β m (liftU Lf Rf f qL θ ξ) x y -
                κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)|
            ≤ ∑ y : Fin a × Fin M, |(sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
              (dw β m (liftU Lf Rf f qL θ ξ) x y -
                κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : Fin a × Fin M, K * (|β| * (1 + |m|) + κ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul]
              have h2 : |dw β m (liftU Lf Rf f qL θ ξ) x y -
                  κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y| ≤
                  |β| * (1 + |m|) + κ := by
                calc _ ≤ |dw β m (liftU Lf Rf f qL θ ξ) x y| +
                      |κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y| := abs_sub _ _
                  _ ≤ |β| * (1 + |m|) + κ := by
                      refine add_le_add (GaussianComparison.Static.abs_dw_le β m (liftU Lf Rf f qL θ ξ) x y) ?_
                      rw [abs_mul, abs_mul, abs_of_pos hκ,
                        abs_of_nonneg (wt_nonneg β m (liftU Lf Rf f qL θ ξ) x),
                        abs_of_nonneg (wt_nonneg β m (liftU Lf Rf f qL θ ξ) y)]
                      have hx1 := GaussianComparison.Static.wt_le_one β m (liftU Lf Rf f qL θ ξ) x
                      have hy1 := GaussianComparison.Static.wt_le_one β m (liftU Lf Rf f qL θ ξ) y
                      have hx0 := wt_nonneg β m (liftU Lf Rf f qL θ ξ) x
                      have hy0 := wt_nonneg β m (liftU Lf Rf f qL θ ξ) y
                      have hxy1 : wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y ≤ 1 := by nlinarith
                      nlinarith
              exact mul_le_mul (lift_trig_le_K Lf Rf qL θ y e).1 h2 (abs_nonneg _) hK0
          _ = B := by simp [B, mul_assoc]
      calc exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
            |∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
              (dw β m (liftU Lf Rf f qL θ ξ) x y -
                κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)|
          ≤ (C0 * exp (κ * K * l1Norm ξ)) * B :=
            mul_le_mul (hexp_bd θ ξ) hsum_le (abs_nonneg _) (by positivity)
        _ = C0 * B * exp (κ * K * l1Norm ξ) := by ring
    have hibp : ∀ (x : Fin a × Fin M) (e : LNoise n p),
        ∫ ξ, ξ e * (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * wt β m (liftU Lf Rf f qL θ ξ) x) ∂lGam n p =
          ∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
            ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
              (dw β m (liftU Lf Rf f qL θ ξ) x y -
                κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y) ∂lGam n p := by
      intro x e
      refine pi_update_ibp e ?_ (hxG_int x e) (hG'_int x e) (hG_int x)
      intro ξ s
      set ξs := Function.update ξ e s
      have hdU_s : HasDerivAt (fun t => liftU Lf Rf f qL θ (Function.update ξ e t))
          (fun y => sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) s := by
        rw [hasDerivAt_pi]
        intro y
        have heq : ∀ t, liftU Lf Rf f qL θ (Function.update ξ e t) y =
            (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) * t +
            ((∑ e' ∈ Finset.univ.erase e,
              (sin θ * liftCA Lf Rf qL y e' + cos θ * liftCB Lf Rf qL y e') * ξ e') + f (Lf y.1) (Rf y.2)) := fun t => by
          simp only [liftU]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
          have hrest : ∑ e' ∈ Finset.univ.erase e,
              (sin θ * liftCA Lf Rf qL y e' + cos θ * liftCB Lf Rf qL y e') * Function.update ξ e t e' =
              ∑ e' ∈ Finset.univ.erase e,
                (sin θ * liftCA Lf Rf qL y e' + cos θ * liftCB Lf Rf qL y e') * ξ e' :=
            Finset.sum_congr rfl fun e' he' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
          rw [hrest]; ring
        simp_rw [heq]
        simpa using ((hasDerivAt_id s).const_mul (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e)).add_const
          ((∑ e' ∈ Finset.univ.erase e,
            (sin θ * liftCA Lf Rf qL y e' + cos θ * liftCB Lf Rf qL y e') * ξ e') + f (Lf y.1) (Rf y.2))
      have hdF_s : HasDerivAt (fun t => Fnest β m (liftU Lf Rf f qL θ (Function.update ξ e t)))
          (∑ y, wt β m (liftU Lf Rf f qL θ ξs) y * (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e)) s := by
        have h1 := (hasFDerivAt_Fnest β m (liftU Lf Rf f qL θ ξs) hβ.ne' hm0.ne').comp_hasDerivAt s hdU_s
        have hval : (∑ y : Fin a × Fin M, wt β m (liftU Lf Rf f qL θ ξs) y •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a × Fin M => ℝ) y)
            (fun y => sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) =
            ∑ y, wt β m (liftU Lf Rf f qL θ ξs) y * (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) := by
          simp [ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [hval] at h1
        exact h1
      have hdw_s : HasDerivAt (fun t => wt β m (liftU Lf Rf f qL θ (Function.update ξ e t)) x)
          (∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
            dw β m (liftU Lf Rf f qL θ ξs) x y) s := by
        have h1 := (hasFDerivAt_wt β m (liftU Lf Rf f qL θ ξs) x).comp_hasDerivAt s hdU_s
        have hv : (fun y => sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) =
            ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) • Pi.single y (1 : ℝ) := by
          ext y; simp [Finset.sum_apply, Pi.single_apply]
        have hval : Dwt β m (liftU Lf Rf f qL θ ξs) x
            (fun y => sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) =
            ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
              dw β m (liftU Lf Rf f qL θ ξs) x y := by
          conv_lhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul, Dwt_single]
        rw [← hval]; exact h1
      have hmul := ((hdF_s.const_mul (-κ)).exp).mul hdw_s
      convert hmul using 1
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hlhs_eq : (∫ ξ, -κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
          ∑ x, wt β m (liftU Lf Rf f qL θ ξ) x * liftdU Lf Rf qL θ ξ x ∂lGam n p) =
        -κ * ∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
          (sin θ * cos θ * ((lam - κ) * (n : ℝ) * avgPair β m (liftU Lf Rf f qL θ ξ) (liftP Lf Rf qL))) ∂lGam n p := by
      have hre1 : (fun ξ => -κ * exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
            ∑ x, wt β m (liftU Lf Rf f qL θ ξ) x * liftdU Lf Rf qL θ ξ x) =
          fun ξ => -κ * ∑ x : Fin a × Fin M, ∑ e : LNoise n p,
            (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
              (ξ e * (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * wt β m (liftU Lf Rf f qL θ ξ) x)) := by
        funext ξ
        simp only [liftdU, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hre1, MeasureTheory.integral_const_mul]
      congr 1
      rw [integral_finsetSum Finset.univ (fun x _ => integrable_finsetSum Finset.univ fun e _ => (hxG_int x e).const_mul _)]
      have hstep : ∀ x : Fin a × Fin M,
          (∫ ξ, ∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
            (ξ e * (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * wt β m (liftU Lf Rf f qL θ ξ) x)) ∂lGam n p) =
          ∫ ξ, ∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
            (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
              ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
                (dw β m (liftU Lf Rf f qL θ ξ) x y -
                  κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)) ∂lGam n p := fun x => by
        rw [integral_finsetSum Finset.univ (fun e _ => (hxG_int x e).const_mul _),
          integral_finsetSum Finset.univ (fun e _ => (hG'_int x e).const_mul _)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hibp x e]
      simp_rw [hstep]
      rw [← integral_finsetSum Finset.univ (fun x _ => integrable_finsetSum Finset.univ fun e _ => (hG'_int x e).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have halg : (∑ x : Fin a × Fin M, ∑ e : LNoise n p,
            (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
              (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
                ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
                  (dw β m (liftU Lf Rf f qL θ ξ) x y -
                    κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y))) =
          exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * (sin θ * cos θ *
            ∑ x : Fin a × Fin M, ∑ y : Fin a × Fin M, ((n : ℝ) * liftP Lf Rf qL x y) *
              (dw β m (liftU Lf Rf f qL θ ξ) x y -
                κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)) := by
        have h1 : ∀ x : Fin a × Fin M,
            (∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
              (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
                ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
                  (dw β m (liftU Lf Rf f qL θ ξ) x y -
                    κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y))) =
            exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) * (sin θ * cos θ *
              ∑ y : Fin a × Fin M, ((n : ℝ) * liftP Lf Rf qL x y) *
                (dw β m (liftU Lf Rf f qL θ ξ) x y -
                  κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)) := fun x => by
          have hswap : (∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
                (exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
                  ∑ y, (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e) *
                    (dw β m (liftU Lf Rf f qL θ ξ) x y -
                      κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y))) =
              ∑ e : LNoise n p, ∑ y : Fin a × Fin M, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
                ((cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
                  (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e)) *
                (dw β m (liftU Lf Rf f qL θ ξ) x y -
                  κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [hswap, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hpull : (∑ e : LNoise n p, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
                ((cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
                  (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e)) *
                (dw β m (liftU Lf Rf f qL θ ξ) x y -
                  κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)) =
              exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
                (∑ e : LNoise n p, (cos θ * liftCA Lf Rf qL x e - sin θ * liftCB Lf Rf qL x e) *
                  (sin θ * liftCA Lf Rf qL y e + cos θ * liftCB Lf Rf qL y e)) *
                (dw β m (liftU Lf Rf f qL θ ξ) x y -
                  κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hpull, lift_cov hn hp hqL Lf Rf θ x y]; ring
        simp_rw [h1, ← Finset.mul_sum]
      dsimp only
      rw [halg]
      congr 2
      have hcs := collect_shell β m (liftU Lf Rf f qL θ ξ) (n : ℝ) 0 (liftP Lf Rf qL) hP_same
      simp only [sub_zero] at hcs
      have hdw_sum : ∑ x : Fin a × Fin M, ∑ y : Fin a × Fin M,
          ((n : ℝ) * liftP Lf Rf qL x y) * dw β m (liftU Lf Rf f qL θ ξ) x y =
          lam * (n : ℝ) * avgPair β m (liftU Lf Rf f qL θ ξ) (liftP Lf Rf qL) := by
        have : β * (n : ℝ) * m = lam * (n : ℝ) := by rw [← hbm]; ring
        rw [this] at hcs
        linarith
      have hwt_sum : ∑ x : Fin a × Fin M, ∑ y : Fin a × Fin M,
          ((n : ℝ) * liftP Lf Rf qL x y) * (κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y) =
          κ * (n : ℝ) * avgPair β m (liftU Lf Rf f qL θ ξ) (liftP Lf Rf qL) := by
        rw [avgPair, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      have hdiff : ∑ x : Fin a × Fin M, ∑ y : Fin a × Fin M, ((n : ℝ) * liftP Lf Rf qL x y) *
            (dw β m (liftU Lf Rf f qL θ ξ) x y -
              κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y) =
          (∑ x : Fin a × Fin M, ∑ y : Fin a × Fin M,
            ((n : ℝ) * liftP Lf Rf qL x y) * dw β m (liftU Lf Rf f qL θ ξ) x y) -
          (∑ x : Fin a × Fin M, ∑ y : Fin a × Fin M,
            ((n : ℝ) * liftP Lf Rf qL x y) * (κ * wt β m (liftU Lf Rf f qL θ ξ) x * wt β m (liftU Lf Rf f qL θ ξ) y)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hdiff, hdw_sum, hwt_sum]; ring
    rw [hlhs_eq]
    have hint_nn : 0 ≤ ∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) *
        (sin θ * cos θ * ((lam - κ) * (n : ℝ) * avgPair β m (liftU Lf Rf f qL θ ξ) (liftP Lf Rf qL))) ∂lGam n p := by
      refine integral_nonneg fun ξ => ?_
      have havg_nn : 0 ≤ avgPair β m (liftU Lf Rf f qL θ ξ) (liftP Lf Rf qL) :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (wt_nonneg β m (liftU Lf Rf f qL θ ξ) x) (wt_nonneg β m (liftU Lf Rf f qL θ ξ) y))
            (hP_nonneg x y)
      exact mul_nonneg (exp_pos _).le (mul_nonneg hsc (mul_nonneg (mul_nonneg (by linarith) hn0.le) havg_nn))
    nlinarith
  have hanti : AntitoneOn Ψ (Set.Icc 0 (π / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
      (fun θ _ => (hΨ_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hΨ_deriv θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ => by
        rw [(hΨ_deriv θ).deriv]
        exact hΨ_deriv_nonpos θ (interior_subset hθ))
  exact hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)

private lemma lem_lifted1_eps {n p a M : ℕ} (hn : 0 < n) (hp : 0 < p) {qL : ℝ} (hqL : 0 < qL)
    (Lf : Fin a → Mat n 1) (Rf : Fin M → Mat p 1) (ha : 0 < a) (hM : 0 < M)
    (hL : ∀ i, Lf i ∈ shell n (sc qL)) (hR : ∀ i, Rf i ∈ shell p one1) (f : Mat n 1 → Mat p 1 → ℝ)
    {κ β lam : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hlam : κ < lam) :
    -κ⁻¹ * log (∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1) +
        n * κ * qL / 2 - ∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1 ≤
      log a / β + log M / lam := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hmp_split := measurePreserving_lGam_split n p
  have hmp_inl : MeasurePreserving (fun ξ : LNoise n p → ℝ => fun e => ξ (Sum.inl e)) (lGam n p) (gam n p 1) :=
    MeasureTheory.measurePreserving_fst.comp hmp_split
  set K := liftK Lf Rf qL
  have hK0 : 0 ≤ K := liftK_nonneg Lf Rf qL
  set f0 : Fin a × Fin M → ℝ := fun x => f (Lf x.1) (Rf x.2)
  have hU_cont : ∀ θ, Continuous (liftU Lf Rf f qL θ) := fun θ =>
    continuous_pi fun x =>
      (continuous_finsetSum Finset.univ fun e _ => continuous_const.mul (continuous_apply e)).add continuous_const
  have hlam0 : 0 < lam := lt_trans hκ hlam
  set m := lam / β
  have hm0 : 0 < m := div_pos hlam0 hβ
  have hbm : β * m = lam := mul_div_cancel₀ lam hβ.ne'
  set C0 : ℝ := exp (κ * |Fnest β m f0|)
  have hF_cont : Continuous (fun H : Fin a × Fin M → ℝ => Fnest β m H) :=
    continuous_iff_continuousAt.2 fun H => (hasFDerivAt_Fnest β m H hβ.ne' hm0.ne').continuousAt
  have hF_bd : ∀ θ ξ, |Fnest β m (liftU Lf Rf f qL θ ξ) - Fnest β m f0| ≤ K * l1Norm ξ := fun θ ξ => by
    refine (Fnest_lipschitz hβ.ne' hm0.ne' f0 (liftU Lf Rf f qL θ ξ)).trans ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (l1Norm_nonneg ξ))]
    intro x; simpa [Pi.sub_apply, Real.norm_eq_abs, f0] using liftU_sub_le Lf Rf f qL θ ξ x
  have hexp_bd : ∀ θ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) ≤ C0 * exp (κ * K * l1Norm ξ) := fun θ ξ => by
    have h1 : -κ * Fnest β m (liftU Lf Rf f qL θ ξ) ≤ κ * |Fnest β m f0| + κ * K * l1Norm ξ := by
      have := (abs_le.1 (hF_bd θ ξ)).1
      have := neg_abs_le (Fnest β m f0)
      nlinarith
    calc exp (-κ * Fnest β m (liftU Lf Rf f qL θ ξ)) ≤ exp (κ * |Fnest β m f0| + κ * K * l1Norm ξ) := exp_le_exp.2 h1
      _ = C0 * exp (κ * K * l1Norm ξ) := exp_add _ _
  have hmono := lift_mono hn hp hqL Lf Rf ha hM hL hR f hκ hβ hlam
  -- Upper bound on Ψ(0)
  have hV0_int : Integrable (fun ω => exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω)) (gam n p 1) := by
    have hcont : Continuous (fun ω => exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω)) := by
      have heq : ∀ ω, V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω =
          Vmm (liftU Lf Rf f qL 0 (Sum.elim ω (fun _ => 0))) := fun ω => by
        have h1 : liftU Lf Rf f qL 0 (Sum.elim ω (fun _ => 0)) =
            fun x => Hc (√qL • one1) one1 f 0 ω (Lf x.1) (Rf x.2) :=
          funext (liftU_zero Lf Rf f qL (Sum.elim ω (fun _ => 0)))
        rw [h1, Vmm_eq_mmSet_range ha hM Lf Rf _]; rfl
      simp_rw [heq]
      have hsub_c : Continuous (fun ω : Noise n p 1 → ℝ => liftU Lf Rf f qL 0 (Sum.elim ω (fun _ => 0))) :=
        (hU_cont 0).comp (continuous_pi fun e => match e with
          | Sum.inl e' => continuous_apply e'
          | Sum.inr () => continuous_const)
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_Vmm.comp hsub_c))
    have hbd : ∀ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ≤
        (exp (κ * log a / β) * C0) * exp (κ * K * l1Norm ω) := fun ω => by
      let ξ0 : LNoise n p → ℝ := Sum.elim ω (fun _ => 0)
      have hl1 : l1Norm ξ0 = l1Norm ω := by simp [l1Norm, Fintype.sum_sum_type, ξ0]
      have hFb := (Fnest_bounds hβ hm0 (liftU Lf Rf f qL 0 ξ0)).2
      have hVeq : Vmm (liftU Lf Rf f qL 0 ξ0) = V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω := by
        have h1 : liftU Lf Rf f qL 0 ξ0 = fun x => Hc (√qL • one1) one1 f 0 ω (Lf x.1) (Rf x.2) :=
          funext (liftU_zero Lf Rf f qL ξ0)
        rw [h1, Vmm_eq_mmSet_range ha hM Lf Rf _]; rfl
      rw [hVeq, Fintype.card_fin] at hFb
      have hle : -κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω ≤
          κ * log a / β + (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ0)) := by
        have : κ * (Fnest β m (liftU Lf Rf f qL 0 ξ0) - V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ≤
            κ * (log a / β) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        linarith [show κ * (log a / β) = κ * log a / β by ring]
      calc exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω)
          ≤ exp (κ * log a / β + (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ0))) := exp_le_exp.2 hle
        _ = exp (κ * log a / β) * exp (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ0)) := exp_add _ _
        _ ≤ exp (κ * log a / β) * (C0 * exp (κ * K * l1Norm ξ0)) :=
            mul_le_mul_of_nonneg_left (hexp_bd 0 ξ0) (exp_pos _).le
        _ = (exp (κ * log a / β) * C0) * exp (κ * K * l1Norm ω) := by rw [hl1]; ring
    exact ((integrable_exp_l1Norm (ι := Noise n p 1) (κ * K)).const_mul (exp (κ * log a / β) * C0)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hbd ω)
  have hΨ0_le : (∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ)) ∂lGam n p) ≤ exp (κ * log M / lam) *
      ∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1 := by
    have hpt : ∀ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ)) ≤
        exp (κ * log M / lam) * exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f (fun e => ξ (Sum.inl e))) := by
      intro ξ
      have hFb := (Fnest_bounds hβ hm0 (liftU Lf Rf f qL 0 ξ)).1
      have hVeq : Vmm (liftU Lf Rf f qL 0 ξ) = V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f (fun e => ξ (Sum.inl e)) := by
        have h1 : liftU Lf Rf f qL 0 ξ = fun x => Hc (√qL • one1) one1 f 0 (fun e => ξ (Sum.inl e)) (Lf x.1) (Rf x.2) :=
          funext (liftU_zero Lf Rf f qL ξ)
        rw [h1, Vmm_eq_mmSet_range ha hM Lf Rf _]; rfl
      rw [hVeq, hbm, Fintype.card_fin] at hFb
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hFb hκ.le
      linarith [show κ * (log M / lam) = κ * log M / lam by ring]
    have hint_lhs : Integrable (fun ξ => exp (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ))) (lGam n p) :=
      ((integrable_exp_l1Norm (ι := LNoise n p) (κ * K)).const_mul C0).mono'
        (Real.continuous_exp.comp (continuous_const.mul (hF_cont.comp (hU_cont 0)))).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hexp_bd 0 ξ)
    have hint_rhs : Integrable (fun ξ : LNoise n p → ℝ =>
        exp (κ * log M / lam) * exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f (fun e => ξ (Sum.inl e))))
        (lGam n p) := by
      have hprod : Integrable (fun p' : (Noise n p 1 → ℝ) × ℝ =>
          exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f p'.1))
          ((gam n p 1).prod (ProbabilityTheory.gaussianReal 0 1)) :=
        hV0_int.comp_fst _
      exact ((hmp_split.integrable_comp_emb (lGamSplitEquiv n p).measurableEmbedding).2 hprod).const_mul _
    calc (∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ)) ∂lGam n p)
        ≤ ∫ ξ, exp (κ * log M / lam) *
          exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f (fun e => ξ (Sum.inl e))) ∂lGam n p :=
        integral_mono hint_lhs hint_rhs hpt
      _ = exp (κ * log M / lam) *
          ∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1 := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        change ∫ ξ, (fun p' : (Noise n p 1 → ℝ) × ℝ =>
            exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f p'.1)) (lGamSplitEquiv n p ξ) ∂lGam n p = _
        rw [hmp_split.integral_comp' (g := fun p' : (Noise n p 1 → ℝ) × ℝ =>
            exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f p'.1))]
        rw [MeasureTheory.integral_fun_fst (μ := gam n p 1) (ν := ProbabilityTheory.gaussianReal 0 1)
          (f := fun ω => exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω))]
        simp [Measure.real]
  -- Lower bound on Ψ(π/2)
  let H1 : (Noise n p 1 → ℝ) → Fin a × Fin M → ℝ := fun ω => liftU Lf Rf f qL (π / 2) (Sum.elim ω (fun _ => 0))
  have hH1_eq' : ∀ ω x, H1 ω x = Hc 0 0 f 1 ω (Lf x.1) (Rf x.2) := fun ω x => by
    simp [H1, liftU_pi_div_two]
  have hH1_cont : Continuous H1 :=
    (hU_cont (π / 2)).comp (continuous_pi fun e => match e with
      | Sum.inl e' => continuous_apply e'
      | Sum.inr () => continuous_const)
  have hF1_int : Integrable (fun ω => Fnest β m (H1 ω)) (gam n p 1) := by
    refine ((integrable_const |Fnest β m f0|).add
      ((integrable_l1Norm_exp_l1Norm (ι := Noise n p 1) 0).const_mul K)).mono'
      (hF_cont.comp hH1_cont).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have hl1 : l1Norm (Sum.elim ω (fun _ : Unit => (0 : ℝ))) = l1Norm ω := by
      simp [l1Norm, Fintype.sum_sum_type]
    rw [Real.norm_eq_abs]
    have h1 := hF_bd (π / 2) (Sum.elim ω (fun _ => 0))
    rw [hl1] at h1
    have h2 : |Fnest β m (H1 ω)| ≤ |Fnest β m f0| + K * l1Norm ω := by
      linarith [abs_sub_abs_le_abs_sub (Fnest β m (H1 ω)) (Fnest β m f0)]
    simpa using h2
  have hexpF1_int : Integrable (fun ω => exp (-κ * Fnest β m (H1 ω))) (gam n p 1) := by
    refine ((integrable_exp_l1Norm (ι := Noise n p 1) (κ * K)).const_mul C0).mono'
      (Real.continuous_exp.comp (continuous_const.mul (hF_cont.comp hH1_cont))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hl1 : l1Norm (Sum.elim ω (fun _ : Unit => (0 : ℝ))) = l1Norm ω := by
      simp [l1Norm, Fintype.sum_sum_type]
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← hl1]
    exact hexp_bd (π / 2) (Sum.elim ω (fun _ => 0))
  have hV1_eq : ∀ ω, V1 (Set.range Lf) (Set.range Rf) f ω = Vmm (H1 ω) := fun ω => by
    have h1 : H1 ω = fun x => Hc 0 0 f 1 ω (Lf x.1) (Rf x.2) := funext (hH1_eq' ω)
    rw [h1, Vmm_eq_mmSet_range ha hM Lf Rf _]; rfl
  have hV1_int : Integrable (fun ω => V1 (Set.range Lf) (Set.range Rf) f ω) (gam n p 1) := by
    have hV1_fun : (fun ω => V1 (Set.range Lf) (Set.range Rf) f ω) = fun ω => Vmm (H1 ω) := funext hV1_eq
    rw [hV1_fun]
    refine (hF1_int.abs.add (integrable_const (log M / lam + log a / β))).mono'
      (continuous_Vmm.comp hH1_cont).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have ⟨h1, h2⟩ := Fnest_bounds hβ hm0 (H1 ω)
    rw [hbm, Fintype.card_fin] at h1
    rw [Fintype.card_fin] at h2
    rw [Real.norm_eq_abs]
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hloga : 0 ≤ log a / β := div_nonneg (Real.log_nonneg ha1) hβ.le
    have hlogM : 0 ≤ log M / lam := div_nonneg (Real.log_nonneg hM1) hlam0.le
    dsimp only [Pi.add_apply]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Fnest β m (H1 ω)), le_abs_self (Fnest β m (H1 ω))]
  have hΨ1_eq : (∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL (π / 2) ξ)) ∂lGam n p) =
      (∫ ω, exp (-κ * Fnest β m (H1 ω)) ∂gam n p 1) * exp (n * κ ^ 2 * qL / 2) := by
    have hfact : ∀ ξ : LNoise n p → ℝ,
        exp (-κ * Fnest β m (liftU Lf Rf f qL (π / 2) ξ)) =
          exp (-κ * Fnest β m (H1 (fun e => ξ (Sum.inl e)))) *
          exp ((-κ * √((n : ℝ) * qL)) * ξ (Sum.inr ())) := fun ξ => by
      have h1 : liftU Lf Rf f qL (π / 2) ξ =
          fun x => H1 (fun e => ξ (Sum.inl e)) x + √((n : ℝ) * qL) * ξ (Sum.inr ()) :=
        funext fun x => by rw [liftU_pi_div_two, hH1_eq']
      rw [h1, Fnest_add_const hβ.ne' hm0.ne', ← exp_add]
      congr 1; ring
    simp_rw [hfact]
    change ∫ ξ, (fun p' : (Noise n p 1 → ℝ) × ℝ =>
        exp (-κ * Fnest β m (H1 p'.1)) * exp ((-κ * √((n : ℝ) * qL)) * p'.2)) (lGamSplitEquiv n p ξ) ∂lGam n p = _
    rw [hmp_split.integral_comp' (g := fun p' : (Noise n p 1 → ℝ) × ℝ =>
        exp (-κ * Fnest β m (H1 p'.1)) * exp ((-κ * √((n : ℝ) * qL)) * p'.2)),
      MeasureTheory.integral_prod_mul (f := fun ω => exp (-κ * Fnest β m (H1 ω)))
        (g := fun z => exp ((-κ * √((n : ℝ) * qL)) * z))]
    congr 1
    have hmgf := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1))
      (-κ * √((n : ℝ) * qL))
    simp only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
    rw [hmgf]
    congr 1
    rw [mul_pow, neg_sq, Real.sq_sqrt (by positivity)]
    ring
  have hjensen : exp (-κ * ∫ ω, Fnest β m (H1 ω) ∂gam n p 1) ≤
      ∫ ω, exp (-κ * Fnest β m (H1 ω)) ∂gam n p 1 := by
    have h := convexOn_exp.map_integral_le continuousOn_exp isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _) (hF1_int.const_mul (-κ)) hexpF1_int
    simpa [MeasureTheory.integral_const_mul, integral_neg] using h
  have hEF1_le : ∫ ω, Fnest β m (H1 ω) ∂gam n p 1 ≤
      (∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1) + log a / β := by
    have hpt : ∀ ω, Fnest β m (H1 ω) ≤ V1 (Set.range Lf) (Set.range Rf) f ω + log a / β := fun ω => by
      have h := (Fnest_bounds hβ hm0 (H1 ω)).2
      rw [Fintype.card_fin, ← hV1_eq ω] at h
      exact h
    calc ∫ ω, Fnest β m (H1 ω) ∂gam n p 1
        ≤ ∫ ω, (V1 (Set.range Lf) (Set.range Rf) f ω + log a / β) ∂gam n p 1 :=
          integral_mono hF1_int (hV1_int.add (integrable_const _)) hpt
      _ = (∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1) + log a / β := by
          rw [integral_add hV1_int (integrable_const _), integral_const, smul_eq_mul, Measure.real,
            measure_univ, ENNReal.toReal_one, one_mul]
  have hV0_pos : 0 < ∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1 := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => (exp_pos _).le) hV0_int]
    have hsup : Function.support (fun ω => exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω)) =
        Set.univ := Function.support_eq_univ fun ω => (exp_pos _).ne'
    rw [hsup, measure_univ]; exact zero_lt_one
  have hcomb : exp (-κ * ((∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1) + log a / β) +
        n * κ ^ 2 * qL / 2) ≤
      exp (κ * log M / lam) *
        ∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1 := by
    rw [exp_add]
    calc exp (-κ * ((∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1) + log a / β)) *
          exp (n * κ ^ 2 * qL / 2)
        ≤ exp (-κ * ∫ ω, Fnest β m (H1 ω) ∂gam n p 1) * exp (n * κ ^ 2 * qL / 2) :=
          mul_le_mul_of_nonneg_right (exp_le_exp.2 (by nlinarith)) (exp_pos _).le
      _ ≤ (∫ ω, exp (-κ * Fnest β m (H1 ω)) ∂gam n p 1) * exp (n * κ ^ 2 * qL / 2) :=
          mul_le_mul_of_nonneg_right hjensen (exp_pos _).le
      _ = ∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL (π / 2) ξ)) ∂lGam n p := hΨ1_eq.symm
      _ ≤ ∫ ξ, exp (-κ * Fnest β m (liftU Lf Rf f qL 0 ξ)) ∂lGam n p := hmono
      _ ≤ _ := hΨ0_le
  have hlog := log_le_log (exp_pos _) hcomb
  rw [log_exp, log_mul (exp_pos _).ne' hV0_pos.ne', log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hκ.le
  have h1 : (-κ * ((∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1) + log a / β) +
        n * κ ^ 2 * qL / 2) / κ =
      -(∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1) - log a / β + n * κ * qL / 2 := by
    field_simp [hκ.ne']; ring
  have h2 : (κ * log M / lam +
        log (∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1)) / κ =
      log M / lam + κ⁻¹ * log (∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1) := by
    field_simp [hκ.ne', hlam0.ne']
  rw [h1, h2] at hdiv
  linarith

/-- **`lem:lifted1`** (one-level lifted Gordon inequality). `k = 1`, `Q_R = 1`, `Q_L > 0`, finite `I_L ⊆ 𝕊_L`,
`I_R ⊆ 𝕊_R`, any `f`; for every `κ > 0`: `E V₁ ≥ −κ⁻¹ log E exp(−κV₀^{Q_L}) + nκQ_L/2`. -/
theorem lem_lifted1 {n p a M : ℕ} (hn : 0 < n) (hp : 0 < p) {qL : ℝ} (hqL : 0 < qL) (Lf : Fin a → Mat n 1)
    (Rf : Fin M → Mat p 1) (ha : 0 < a) (hM : 0 < M) (hL : ∀ i, Lf i ∈ shell n (sc qL))
    (hR : ∀ i, Rf i ∈ shell p one1) (f : Mat n 1 → Mat p 1 → ℝ) {κ : ℝ} (hκ : 0 < κ) :
    -κ⁻¹ * log (∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1) +
        n * κ * qL / 2 ≤
      ∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1 := by
  set LHS := -κ⁻¹ * log (∫ ω, exp (-κ * V0 (√qL • one1) one1 (Set.range Lf) (Set.range Rf) f ω) ∂gam n p 1) +
    n * κ * qL / 2
  set RHS := ∫ ω, V1 (Set.range Lf) (Set.range Rf) f ω ∂gam n p 1
  by_contra hlt
  push Not at hlt
  set ε := LHS - RHS
  have hε : 0 < ε := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set β := 4 * (log a + 1) / ε
  set lam := κ + 4 * (log M + 1) / ε
  have hβ : 0 < β := div_pos (by linarith [Real.log_nonneg ha1]) hε
  have hlam : κ < lam := by linarith [div_pos (by linarith [Real.log_nonneg hM1] : 0 < 4 * (log M + 1)) hε]
  have h1 : LHS - RHS ≤ log a / β + log M / lam :=
    lem_lifted1_eps hn hp hqL Lf Rf ha hM hL hR f hκ hβ hlam
  have h2 : log a / β ≤ ε / 4 := by
    rw [div_le_iff₀ hβ]
    have : ε / 4 * β = log a + 1 := by simp only [β]; field_simp [hε.ne']
    linarith
  have h3 : log M / lam ≤ ε / 4 := by
    have hlam0 : 0 < lam := lt_trans hκ hlam
    rw [div_le_iff₀ hlam0]
    have : 4 * (log M + 1) / ε ≤ lam := by linarith
    have h4 : ε / 4 * (4 * (log M + 1) / ε) = log M + 1 := by field_simp [hε.ne']
    nlinarith
  linarith

/-- `x_κ = ½(√(κ² + 4) − κ)`. -/
def xk (κ : ℝ) : ℝ := (√(κ ^ 2 + 4) - κ) / 2

/-- `ℓ(κ) = x_κ + (x_κ² − 1 − 2 log x_κ)/(2κ) − (log 2 + log Φ(κ√α))/(ακ)`. -/
def ellK (α κ : ℝ) : ℝ :=
  xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / (2 * κ) - (log 2 + log (PhiN (κ * √α))) / (α * κ)

/-- `x_lift = sup_{κ>0} ℓ(κ)`. -/
def xlift (α : ℝ) : ℝ := sSup ((ellK α) '' Set.Ioi 0)

private lemma xk_pos {κ : ℝ} (hκ : 0 < κ) : 0 < xk κ := by
  rw [xk]
  have : κ < √(κ ^ 2 + 4) := by
    calc κ = √(κ ^ 2) := (sqrt_sq hκ.le).symm
      _ < √(κ ^ 2 + 4) := sqrt_lt_sqrt (sq_nonneg κ) (by linarith)
  linarith

private lemma xk_quad (κ : ℝ) : xk κ ^ 2 + κ * xk κ = 1 := by
  rw [xk]; ring_nf; rw [sq_sqrt (by positivity : (0 : ℝ) ≤ 4 + κ ^ 2)]; ring

/-! ### Proof of `prop:cubelift` -/

lemma cubeCode_mem_shell (p : ℕ) (i : Fin (Fintype.card (Fin p → Bool))) :
    cubeCode p i ∈ shell p one1 := by
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, one1, Matrix.one_apply, ite_true,
    smul_eq_mul, mul_one, cubeCode, Matrix.of_apply]
  have h1 : ∀ r : Fin p,
      (if (Fintype.equivFin (Fin p → Bool)).symm i r = true then (1 : ℝ) else -1) *
      (if (Fintype.equivFin (Fin p → Bool)).symm i r = true then (1 : ℝ) else -1) = 1 := fun r => by
    split_ifs <;> norm_num
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma exists_sphere_net {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : ℕ) (Lf : Fin a → Mat n 1), 0 < a ∧ (∀ i, Lf i ∈ shell n one1) ∧
      ∀ y : Mat n 1, ∃ i, (1 - δ) * √(n : ℝ) * √(sqn y) ≤ frob (Lf i) y := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let toMat : (Fin n → ℝ) → Mat n 1 := fun v => Matrix.of fun r _ => v r
  let S : Set (Fin n → ℝ) := {v | ∑ r : Fin n, v r ^ 2 = (n : ℝ)}
  have hS_ne : S.Nonempty := by
    refine ⟨fun r => if r = ⟨0, hn⟩ then √(n : ℝ) else 0, ?_⟩
    simp [S, Real.sq_sqrt hn0.le]
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S :=
      isClosed_eq (continuous_finsetSum Finset.univ fun r _ => (continuous_apply r).pow 2) continuous_const
    have hbdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨√(n : ℝ), fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
      intro r
      have hle : v r ^ 2 ≤ (n : ℝ) := by
        have h1 : v r ^ 2 ≤ ∑ i : Fin n, v i ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin n => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
        linarith [show ∑ i : Fin n, v i ^ 2 = (n : ℝ) from hv]
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle
    exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed, hbdd⟩
  obtain ⟨s, hs_sub, hs_cov⟩ := hS_compact.elim_nhds_subcover
    (fun v : Fin n → ℝ => Metric.ball v δ) (fun v _ => Metric.ball_mem_nhds v hδ)
  have hs_ne : s.Nonempty := by
    obtain ⟨v0, hv0⟩ := hS_ne
    have hmem := hs_cov hv0
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨v', hv's, _⟩ := hmem
    exact ⟨v', hv's⟩
  let eqv := s.equivFin
  refine ⟨s.card, fun i => toMat (eqv.symm i).1, hs_ne.card_pos, fun i => ?_, fun y => ?_⟩
  · have hv : (eqv.symm i).1 ∈ S := hs_sub (eqv.symm i).1 (eqv.symm i).2
    change (toMat (eqv.symm i).1)ᵀ * toMat (eqv.symm i).1 = (n : ℝ) • one1
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    simp only [toMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      one1, Matrix.one_apply, ite_true, smul_eq_mul, mul_one]
    have hsq : ∑ r : Fin n, (eqv.symm i).1 r * (eqv.symm i).1 r = ∑ r : Fin n, (eqv.symm i).1 r ^ 2 :=
      Finset.sum_congr rfl fun r _ => (pow_two _).symm
    rw [hsq]; exact hv
  · by_cases hy : sqn y = 0
    · obtain ⟨v0, hv0⟩ := hs_ne
      refine ⟨eqv ⟨v0, hv0⟩, ?_⟩
      have hy0 : y = 0 := by
        ext r c
        have hterm : y r c * y r c ≤ sqn y := by
          rw [sqn, frob]
          refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin 1, y i j * y i j)
            (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ r))
          exact Finset.single_le_sum (f := fun j : Fin 1 => y r j * y r j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ c)
        have hle0 : y r c * y r c ≤ 0 := by linarith
        exact mul_self_eq_zero.1 (le_antisymm hle0 (mul_self_nonneg _))
      simp [hy0, sqn, frob]
    · have hy_pos : 0 < sqn y := lt_of_le_of_ne (frob_self_nonneg y) (Ne.symm hy)
      let v : Fin n → ℝ := fun r => (√(n : ℝ) / √(sqn y)) * y r 0
      have hv_mem : v ∈ S := by
        show ∑ r : Fin n, ((√(n : ℝ) / √(sqn y)) * y r 0) ^ 2 = (n : ℝ)
        have hsum : (∑ r : Fin n, ((√(n : ℝ) / √(sqn y)) * y r 0) ^ 2) = (√(n : ℝ) / √(sqn y)) ^ 2 * sqn y := by
          simp only [sqn, frob, Fin.sum_univ_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum, div_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hy_pos.le, div_mul_cancel₀ _ hy_pos.ne']
      have hcov := hs_cov hv_mem
      simp only [Set.mem_iUnion] at hcov
      obtain ⟨v', hv's, hball⟩ := hcov
      refine ⟨eqv ⟨v', hv's⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      have hdist : ‖v - v'‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hball
      have hsq_diff : sqn (toMat v - toMat v') ≤ (n : ℝ) * δ ^ 2 := by
        rw [sqn, frob]
        have h1 : ∀ r : Fin n, (v r - v' r) * (v r - v' r) ≤ δ ^ 2 := fun r => by
          have hnr : |v r - v' r| ≤ δ := by
            have h2 := norm_le_pi_norm (v - v') r
            rw [Pi.sub_apply, Real.norm_eq_abs] at h2; exact h2.trans hdist.le
          nlinarith [sq_abs (v r - v' r), abs_nonneg (v r - v' r)]
        calc ∑ r : Fin n, ∑ j : Fin 1, (toMat v - toMat v') r j * (toMat v - toMat v') r j
            = ∑ r : Fin n, (v r - v' r) * (v r - v' r) := by simp [toMat]
          _ ≤ ∑ _r : Fin n, δ ^ 2 := Finset.sum_le_sum fun r _ => h1 r
          _ = (n : ℝ) * δ ^ 2 := by simp
      have hLy : frob (toMat v) y = √(n : ℝ) * √(sqn y) := by
        have h1 : frob (toMat v) y = (√(n : ℝ) / √(sqn y)) * sqn y := by
          simp only [toMat, v, sqn, frob, Matrix.of_apply, Fin.sum_univ_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [h1, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 hy_pos).ne', mul_assoc, Real.mul_self_sqrt hy_pos.le]
      have hdiff : |frob (toMat v) y - frob (toMat v') y| ≤ δ * √(n : ℝ) * √(sqn y) := by
        have hsub : frob (toMat v) y - frob (toMat v') y = frob (toMat v - toMat v') y := by
          simp only [frob, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]
        calc |frob (toMat v - toMat v') y| ≤ √(sqn (toMat v - toMat v')) * √(sqn y) := abs_frob_le _ y
          _ ≤ √((n : ℝ) * δ ^ 2) * √(sqn y) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq_diff) (sqrt_nonneg _)
          _ = δ * √(n : ℝ) * √(sqn y) := by
              rw [Real.sqrt_mul hn0.le, Real.sqrt_sq hδ.le]; ring
      linarith [(abs_le.1 hdiff).2]

private lemma integral_exp_abs_gaussianReal (c : ℝ) :
    ∫ x, exp (c * |x|) ∂ProbabilityTheory.gaussianReal 0 1 = 2 * exp (c ^ 2 / 2) * PhiN c := by
  have hpdf : ∀ x, ProbabilityTheory.gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := fun x => by
    simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv]
  have hint_pos : IntegrableOn (fun x => exp (c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x) (Set.Ici 0) volume := by
    have h1 : Integrable (fun x => exp (c * |x|) * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
      have h := integrable_exp_abs_N01 c
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul, mul_comm]
    refine h1.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ici
    simp [abs_of_nonneg (Set.mem_Ici.1 hx)]
  have hint_neg : IntegrableOn (fun x => exp (-c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x) (Set.Iio 0) volume := by
    have h1 : Integrable (fun x => exp (c * |x|) * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
      have h := integrable_exp_abs_N01 c
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul, mul_comm]
    refine h1.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Iio
    have hx' : x < 0 := Set.mem_Iio.1 hx
    dsimp only
    rw [abs_of_neg hx']; ring_nf
  have hhalf : ∫ x in Set.Ici (0 : ℝ), exp (c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x =
      exp (c ^ 2 / 2) * PhiN c := by
    have hshift : ∀ x : ℝ, exp (c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x =
        exp (c ^ 2 / 2) * ProbabilityTheory.gaussianPDFReal 0 1 (c - x) := fun x => by
      rw [hpdf, hpdf]
      rw [← mul_assoc, mul_comm (exp (c * x)), mul_assoc, ← exp_add, ← mul_assoc, mul_comm (exp (c ^ 2 / 2)),
        mul_assoc, ← exp_add]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ici (fun x _ => hshift x), MeasureTheory.integral_const_mul]
    congr 1
    rw [PhiN_eq_integral, ← MeasureTheory.integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_indicator measurableSet_Ici]
    have hpre : (fun x : ℝ => (Set.Iic c).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (c - x)) =
        (Set.Ici 0).indicator (fun x => ProbabilityTheory.gaussianPDFReal 0 1 (c - x)) := by
      funext x
      by_cases hx : 0 ≤ x
      · have hc : c - x ≤ c := by linarith
        simp [Set.indicator_of_mem (Set.mem_Ici.2 hx), Set.indicator_of_mem (Set.mem_Iic.2 hc)]
      · have hc : ¬ c - x ≤ c := by linarith
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx), Set.indicator_of_notMem (show c - x ∉ Set.Iic c from hc)]
    rw [← hpre]
    exact MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => (Set.Iic c).indicator (ProbabilityTheory.gaussianPDFReal 0 1) u) volume c
  have hsym : ∫ x in Set.Iio (0 : ℝ), exp (-c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x =
      ∫ x in Set.Ici (0 : ℝ), exp (c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun x => exp (c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x) u) volume
    have hpre : (fun x : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun y => exp (c * y) * ProbabilityTheory.gaussianPDFReal 0 1 y) (-x)) =
        (Set.Iio 0).indicator (fun x => exp (-c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
      funext x
      by_cases hx : x < 0
      · have hnx : 0 < -x := by linarith
        simp [Set.indicator_of_mem (Set.mem_Iio.2 hx), Set.indicator_of_mem (Set.mem_Ioi.2 hnx), hpdf, mul_neg, neg_mul]
      · have hnx : ¬ 0 < -x := by linarith
        simp [Set.indicator_of_notMem (show x ∉ Set.Iio 0 from hx), Set.indicator_of_notMem (show -x ∉ Set.Ioi 0 from hnx)]
    rw [hpre, MeasureTheory.integral_indicator measurableSet_Iio, MeasureTheory.integral_indicator measurableSet_Ioi] at hneg
    rw [hneg, setIntegral_congr_set Ioi_ae_eq_Ici]
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : Integrable (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x • exp (c * |x|)) volume := by
    have h := integrable_exp_abs_N01 c
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    exact h.congr (Eventually.of_forall fun x => by simp [ProbabilityTheory.toReal_gaussianPDF])
  rw [← integral_add_compl measurableSet_Ici h1, Set.compl_Ici]
  have ha : ∫ x in Set.Ici (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x • exp (c * |x|) =
      ∫ x in Set.Ici (0 : ℝ), exp (c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x :=
    setIntegral_congr_fun measurableSet_Ici fun x hx => by
      simp [smul_eq_mul, abs_of_nonneg (Set.mem_Ici.1 hx), mul_comm]
  have hb : ∫ x in Set.Iio (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x • exp (c * |x|) =
      ∫ x in Set.Iio (0 : ℝ), exp (-c * x) * ProbabilityTheory.gaussianPDFReal 0 1 x :=
    setIntegral_congr_fun measurableSet_Iio fun x hx => by
      simp [smul_eq_mul, abs_of_neg (Set.mem_Iio.1 hx), mul_neg, mul_comm]
  rw [ha, hb, hsym, hhalf]; ring

lemma integral_exp_neg_sq_gaussianReal {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x, exp (-θ * x ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 = (1 + 2 * θ) ^ (-(1 / 2 : ℝ)) := by
  have ha_pos : 0 < 1 + 2 * θ := by linarith
  set s := √(1 + 2 * θ)
  have hs_pos : 0 < s := Real.sqrt_pos.2 ha_pos
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : ∀ x, ProbabilityTheory.gaussianPDFReal 0 1 x • exp (-θ * x ^ 2) =
      ProbabilityTheory.gaussianPDFReal 0 1 (s * x) := fun x => by
    simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one, mul_assoc, ← exp_add]
    congr 2
    rw [mul_pow, Real.sq_sqrt ha_pos.le]
    ring
  simp_rw [hpdf]
  rw [Measure.integral_comp_mul_left (fun u => ProbabilityTheory.gaussianPDFReal 0 1 u) s]
  rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := 1) one_ne_zero,
    smul_eq_mul, mul_one, abs_inv, abs_of_pos hs_pos]
  simp only [s]
  rw [Real.rpow_neg ha_pos.le, ← Real.sqrt_eq_rpow]

lemma chi2_lower_tail {n : ℕ} (hn : 0 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (gaussV (E := Fin n) 1).real {h | ∑ i : Fin n, h i ^ 2 ≤ n * r} ≤
      exp (-(n : ℝ) * (r - 1 - log r) / 2) := by
  set θ := (r⁻¹ - 1) / 2
  have hθ : 0 ≤ θ := by
    have : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
    dsimp only [θ]; linarith
  have h12θ : 1 + 2 * θ = r⁻¹ := by simp only [θ]; ring
  have hmgf : ∫ h : Fin n → ℝ, exp (-θ * ∑ i : Fin n, h i ^ 2) ∂gaussV (E := Fin n) 1 =
      (r ^ (1 / 2 : ℝ)) ^ n := by
    have hprod : (fun h : Fin n → ℝ => exp (-θ * ∑ i : Fin n, h i ^ 2)) =
        fun h => ∏ i : Fin n, exp (-θ * h i ^ 2) := by
      funext h; rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod, gaussV, integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : ℝ) => exp (-θ * x ^ 2))]
    simp only [integral_exp_neg_sq_gaussianReal hθ, h12θ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Real.inv_rpow hr0.le, Real.rpow_neg hr0.le, inv_inv]
  have hint : Integrable (fun h : Fin n → ℝ => exp (-θ * ∑ i : Fin n, h i ^ 2)) (gaussV (E := Fin n) 1) := by
    have hcont : Continuous (fun h : Fin n → ℝ => exp (-θ * ∑ i : Fin n, h i ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2))
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hmarkov : exp (-θ * (n * r)) * (gaussV (E := Fin n) 1).real {h | ∑ i : Fin n, h i ^ 2 ≤ n * r} ≤
      ∫ h : Fin n → ℝ, exp (-θ * ∑ i : Fin n, h i ^ 2) ∂gaussV (E := Fin n) 1 := by
    have hms : MeasurableSet {h : Fin n → ℝ | ∑ i : Fin n, h i ^ 2 ≤ n * r} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2) measurable_const
    calc exp (-θ * (n * r)) * (gaussV (E := Fin n) 1).real {h | ∑ i : Fin n, h i ^ 2 ≤ n * r}
        = ∫ _h in {h : Fin n → ℝ | ∑ i : Fin n, h i ^ 2 ≤ n * r}, exp (-θ * (n * r)) ∂gaussV (E := Fin n) 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ h in {h : Fin n → ℝ | ∑ i : Fin n, h i ^ 2 ≤ n * r},
            exp (-θ * ∑ i : Fin n, h i ^ 2) ∂gaussV (E := Fin n) 1 := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hms fun h hh => ?_
          exact exp_le_exp.2 (by nlinarith [show ∑ i : Fin n, h i ^ 2 ≤ n * r from hh])
      _ ≤ ∫ h, exp (-θ * ∑ i : Fin n, h i ^ 2) ∂gaussV (E := Fin n) 1 :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ => (exp_pos _).le)
  have hdiv : (gaussV (E := Fin n) 1).real {h | ∑ i : Fin n, h i ^ 2 ≤ n * r} ≤
      exp (θ * (n * r)) * (r ^ (1 / 2 : ℝ)) ^ n := by
    rw [hmgf] at hmarkov
    have h1 := mul_le_mul_of_nonneg_left hmarkov (exp_pos (θ * (n * r))).le
    rw [← mul_assoc, ← exp_add, show θ * (n * r) + -θ * (n * r) = 0 by ring, exp_zero, one_mul] at h1
    exact h1
  refine hdiv.trans (le_of_eq ?_)
  have hrpow : (r ^ (1 / 2 : ℝ)) ^ n = exp ((n : ℝ) * log r / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, Real.rpow_def_of_pos hr0]
    congr 1; ring
  rw [hrpow, ← exp_add]
  congr 1
  simp only [θ]
  field_simp [hr0.ne']
  ring

private lemma xk_minimizes {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2 ≤ κ * x + (x ^ 2 - 1 - 2 * log x) / 2 := by
  set x0 := xk κ
  have hx0 : 0 < x0 := xk_pos hκ
  have hq : x0 ^ 2 + κ * x0 = 1 := xk_quad κ
  -- Rewrite difference as (x - x0)² / 2 + (x / x0 - 1 - log (x / x0)) ≥ 0
  have hlog : log (x / x0) ≤ x / x0 - 1 := Real.log_le_sub_one_of_pos (div_pos hx hx0)
  rw [Real.log_div hx.ne' hx0.ne'] at hlog
  have hκ_eq : κ = 1 / x0 - x0 := by
    field_simp [hx0.ne']; linarith [hq]
  have halg : (κ * x + (x ^ 2 - 1 - 2 * log x) / 2) - (κ * x0 + (x0 ^ 2 - 1 - 2 * log x0) / 2) =
      (x - x0) ^ 2 / 2 + (x / x0 - 1 - (log x - log x0)) := by
    rw [hκ_eq]; field_simp [hx0.ne']; ring
  linarith [sq_nonneg (x - x0)]

private lemma chi2_laplace_bin {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {κ δ : ℝ} (hκ : 0 < κ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (k : Fin M) :
    let c := κ * (1 - δ)
    let m0 := (1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2)
    ∫ h in {h : Fin n → ℝ | (k : ℝ) / M * n ≤ ∑ i : Fin n, h i ^ 2 ∧ ∑ i : Fin n, h i ^ 2 ≤ ((k : ℝ) + 1) / M * n},
      exp (-c * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1 ≤
      exp (-(n : ℝ) * (m0 - c / √(M : ℝ))) := by
  intro c m0
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc0 : 0 < c := mul_pos hκ (by linarith)
  set Sk : Set (Fin n → ℝ) :=
    {h | (k : ℝ) / M * n ≤ ∑ i : Fin n, h i ^ 2 ∧ ∑ i : Fin n, h i ^ 2 ≤ ((k : ℝ) + 1) / M * n}
  have hms : MeasurableSet Sk :=
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)).inter
      (measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2) measurable_const)
  have hF_int : Integrable (fun h : Fin n → ℝ => exp (-c * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)))
      (gaussV (E := Fin n) 1) := by
    have hcont : Continuous (fun h : Fin n → ℝ => exp (-c * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) :=
      Real.continuous_exp.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)))
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)) (sqrt_nonneg _))
  set rk : ℝ := ((k : ℝ) + 1) / M
  have hrk0 : 0 < rk := div_pos (by positivity) hM0
  have hrk1 : rk ≤ 1 := by
    have hk1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast k.isLt
    exact (div_le_one hM0).2 hk1
  have hF_bin : ∀ h ∈ Sk, exp (-c * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ≤ exp (-c * (n : ℝ) * √((k : ℝ) / M)) := by
    intro h hh
    refine exp_le_exp.2 ?_
    have hsq : √((k : ℝ) / M) * √(n : ℝ) ≤ √(∑ i : Fin n, h i ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hh.1
    have h1 : √(n : ℝ) * (√((k : ℝ) / M) * √(n : ℝ)) = (n : ℝ) * √((k : ℝ) / M) := by
      rw [mul_left_comm, Real.mul_self_sqrt hn0.le]; ring
    have h2 : (n : ℝ) * √((k : ℝ) / M) ≤ √(n : ℝ) * √(∑ i : Fin n, h i ^ 2) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hsq (sqrt_nonneg _)
    nlinarith
  have hmeas_le : (gaussV (E := Fin n) 1).real Sk ≤ exp (-(n : ℝ) * (rk - 1 - log rk) / 2) := by
    have hsub : Sk ⊆ {h | ∑ i : Fin n, h i ^ 2 ≤ (n : ℝ) * rk} := fun h hh => by
      simpa [Set.mem_ofPred_eq, mul_comm] using hh.2
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (chi2_lower_tail hn hrk0 hrk1)
  have hsqrt_diff : √rk - √((k : ℝ) / M) ≤ 1 / √(M : ℝ) := by
    have h1 : √rk ^ 2 - √((k : ℝ) / M) ^ 2 = 1 / M := by
      rw [Real.sq_sqrt hrk0.le, Real.sq_sqrt (by positivity)]; simp only [rk]; field_simp [hM0.ne']; ring
    have hdiff_nn : 0 ≤ √rk - √((k : ℝ) / M) :=
      sub_nonneg.2 (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hM0.le))
    have hdiff_le : √rk - √((k : ℝ) / M) ≤ √rk + √((k : ℝ) / M) := by linarith [sqrt_nonneg ((k : ℝ) / M)]
    have hsq : (√rk - √((k : ℝ) / M)) ^ 2 ≤ 1 / M := by
      have : (√rk - √((k : ℝ) / M)) ^ 2 ≤ (√rk - √((k : ℝ) / M)) * (√rk + √((k : ℝ) / M)) := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left hdiff_le hdiff_nn
      linarith
    calc √rk - √((k : ℝ) / M) = √((√rk - √((k : ℝ) / M)) ^ 2) := (Real.sqrt_sq hdiff_nn).symm
      _ ≤ √(1 / M) := Real.sqrt_le_sqrt hsq
      _ = 1 / √(M : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hrate_nn : 0 ≤ (rk - 1 - log rk) / 2 := by linarith [Real.log_le_sub_one_of_pos hrk0]
  have hmin_le : m0 ≤ c * √rk + (rk - 1 - log rk) / 2 := by
    have hlog : 2 * log (√rk) = log rk := by rw [Real.log_sqrt hrk0.le]; ring
    have h1 := xk_minimizes hκ (Real.sqrt_pos.2 hrk0)
    rw [Real.sq_sqrt hrk0.le, hlog] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - δ by linarith)
    simp only [m0, c]; nlinarith
  calc ∫ h in Sk, exp (-c * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1
      ≤ ∫ _h in Sk, exp (-c * (n : ℝ) * √((k : ℝ) / M)) ∂gaussV (E := Fin n) 1 :=
        setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn hms hF_bin
    _ = (gaussV (E := Fin n) 1).real Sk * exp (-c * (n : ℝ) * √((k : ℝ) / M)) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ exp (-(n : ℝ) * (rk - 1 - log rk) / 2) * exp (-c * (n : ℝ) * √((k : ℝ) / M)) :=
        mul_le_mul_of_nonneg_right hmeas_le (exp_pos _).le
    _ = exp (-(n : ℝ) * (c * √((k : ℝ) / M) + (rk - 1 - log rk) / 2)) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp (-(n : ℝ) * (m0 - c / √(M : ℝ))) := by
        refine exp_le_exp.2 ?_
        have hcd : c * √rk - c * √((k : ℝ) / M) ≤ c / √(M : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsqrt_diff hc0.le
          linarith [show c * (1 / √(M : ℝ)) = c / √(M : ℝ) by ring]
        have hinner : m0 - c / √(M : ℝ) ≤ c * √((k : ℝ) / M) + (rk - 1 - log rk) / 2 := by linarith
        nlinarith

private lemma chi2_laplace_top {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {κ δ : ℝ} (hκ : 0 < κ) (hδ1 : δ < 1) :
    ∫ h in {h : Fin n → ℝ | (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2},
      exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1 ≤
      exp (-(n : ℝ) * ((1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) -
        κ * (1 - δ) / √(M : ℝ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc0 : 0 < κ * (1 - δ) := mul_pos hκ (by linarith)
  have hms_top : MeasurableSet {h : Fin n → ℝ | (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
  have hF_int : Integrable (fun h : Fin n → ℝ => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)))
      (gaussV (E := Fin n) 1) := by
    have hcont : Continuous (fun h : Fin n → ℝ => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) :=
      Real.continuous_exp.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)))
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sqrt_nonneg _)) (sqrt_nonneg _))
  have hF_top : ∀ h ∈ {h : Fin n → ℝ | (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2},
      exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ≤ exp (-(κ * (1 - δ)) * (n : ℝ)) := fun h hh => by
    refine exp_le_exp.2 ?_
    have h1 : √(n : ℝ) ≤ √(∑ i : Fin n, h i ^ 2) := Real.sqrt_le_sqrt hh
    have h2 : (n : ℝ) ≤ √(n : ℝ) * √(∑ i : Fin n, h i ^ 2) := by
      calc (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn0.le).symm
        _ ≤ √(n : ℝ) * √(∑ i : Fin n, h i ^ 2) := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)
    nlinarith
  have hm0_le : (1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) ≤ κ * (1 - δ) := by
    have h1 := xk_minimizes hκ zero_lt_one
    simp only [one_pow, sub_self, Real.log_one, mul_zero, zero_div, add_zero, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - δ by linarith)
    linarith
  calc ∫ h in {h : Fin n → ℝ | (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2},
        exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1
      ≤ ∫ _h in {h : Fin n → ℝ | (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2},
          exp (-(κ * (1 - δ)) * (n : ℝ)) ∂gaussV (E := Fin n) 1 :=
        setIntegral_mono_on hF_int.integrableOn (integrable_const _).integrableOn hms_top hF_top
    _ = (gaussV (E := Fin n) 1).real {h : Fin n → ℝ | (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2} *
          exp (-(κ * (1 - δ)) * (n : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * exp (-(κ * (1 - δ)) * (n : ℝ)) := mul_le_mul_of_nonneg_right measureReal_le_one (exp_pos _).le
    _ = exp (-(κ * (1 - δ)) * (n : ℝ)) := one_mul _
    _ ≤ exp (-(n : ℝ) * ((1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) -
          κ * (1 - δ) / √(M : ℝ))) := by
        refine exp_le_exp.2 ?_
        have : 0 ≤ κ * (1 - δ) / √(M : ℝ) := by positivity
        nlinarith

private lemma chi2_laplace_ub {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {κ δ : ℝ} (hκ : 0 < κ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∫ h : Fin n → ℝ, exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1 ≤
      ((M : ℝ) + 1) * exp (-(n : ℝ) * ((1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) -
        κ * (1 - δ) / √(M : ℝ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc0 : 0 < κ * (1 - δ) := mul_pos hκ (by linarith)
  have hF_int : Integrable (fun h : Fin n → ℝ => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)))
      (gaussV (E := Fin n) 1) := by
    have hcont : Continuous (fun h : Fin n → ℝ => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) :=
      Real.continuous_exp.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)))
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sqrt_nonneg _)) (sqrt_nonneg _))
  let S : Fin M → Set (Fin n → ℝ) := fun k =>
    {h | (k : ℝ) / M * n ≤ ∑ i : Fin n, h i ^ 2 ∧ ∑ i : Fin n, h i ^ 2 ≤ ((k : ℝ) + 1) / M * n}
  let Stop : Set (Fin n → ℝ) := {h | (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2}
  have hms_S : ∀ k : Fin M, MeasurableSet (S k) := fun k =>
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)).inter
      (measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2) measurable_const)
  have hms_top : MeasurableSet Stop :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
  have hcov : ∀ h : Fin n → ℝ, h ∈ Stop ∨ ∃ k : Fin M, h ∈ S k := by
    intro h
    by_cases htop : (n : ℝ) ≤ ∑ i : Fin n, h i ^ 2
    · exact Or.inl htop
    · push Not at htop
      right
      have hr0 : 0 ≤ (∑ i : Fin n, h i ^ 2) / n := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn0.le
      have hr1 : (∑ i : Fin n, h i ^ 2) / n < 1 := (div_lt_one hn0).2 htop
      let k := ⌊(∑ i : Fin n, h i ^ 2) / n * M⌋₊
      have hk_lt : k < M := by
        rw [Nat.floor_lt (by positivity)]
        nlinarith
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · have h1 : (k : ℝ) ≤ (∑ i : Fin n, h i ^ 2) / n * M := Nat.floor_le (by positivity)
        have h2 : (k : ℝ) / M ≤ (∑ i : Fin n, h i ^ 2) / n := (div_le_iff₀ hM0).2 h1
        exact (le_div_iff₀ hn0).1 h2
      · have h1 : (∑ i : Fin n, h i ^ 2) / n * M < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (∑ i : Fin n, h i ^ 2) / n ≤ ((k : ℝ) + 1) / M := (le_div_iff₀ hM0).2 h1.le
        exact (div_le_iff₀ hn0).1 h2
  have hpt_le : ∀ h : Fin n → ℝ,
      exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ≤
        Stop.indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h +
        ∑ k : Fin M, (S k).indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h := fun h => by
    rcases hcov h with htop | ⟨k, hk⟩
    · rw [Set.indicator_of_mem htop]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) h)
    · have h1 : exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) =
          (S k).indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h :=
        (Set.indicator_of_mem hk (fun h : Fin n → ℝ => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)))).symm
      have h2 : (S k).indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h ≤
          ∑ k' : Fin M, (S k').indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h :=
        Finset.single_le_sum (f := fun k' : Fin M =>
            (S k').indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h)
          (fun k' _ => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) h) (Finset.mem_univ k)
      have h3 : 0 ≤ Stop.indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h :=
        Set.indicator_nonneg (fun _ _ => (exp_pos _).le) h
      linarith
  have hrhs_int : Integrable (fun h : Fin n → ℝ =>
      Stop.indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h +
      ∑ k : Fin M, (S k).indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h)
      (gaussV (E := Fin n) 1) :=
    (hF_int.indicator hms_top).add (integrable_finsetSum Finset.univ fun k _ => hF_int.indicator (hms_S k))
  set B := exp (-(n : ℝ) * ((1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) - κ * (1 - δ) / √(M : ℝ)))
  calc ∫ h, exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1
      ≤ ∫ h, (Stop.indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h +
          ∑ k : Fin M, (S k).indicator (fun h => exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2))) h)
          ∂gaussV (E := Fin n) 1 :=
        integral_mono hF_int hrhs_int hpt_le
    _ = (∫ h in Stop, exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1) +
        ∑ k : Fin M, ∫ h in S k, exp (-κ * (1 - δ) * √(n : ℝ) * √(∑ i : Fin n, h i ^ 2)) ∂gaussV (E := Fin n) 1 := by
        rw [integral_add (hF_int.indicator hms_top) (integrable_finsetSum Finset.univ fun k _ => hF_int.indicator (hms_S k)),
          integral_finsetSum Finset.univ (fun k _ => hF_int.indicator (hms_S k)),
          MeasureTheory.integral_indicator hms_top]
        congr 1
        exact Finset.sum_congr rfl fun k _ => MeasureTheory.integral_indicator (hms_S k)
    _ ≤ B + ∑ _k : Fin M, B :=
        add_le_add (chi2_laplace_top hn hM hκ hδ1)
          (Finset.sum_le_sum fun k _ => by
            have h := chi2_laplace_bin hn hM hκ hδ0 hδ1 k
            simpa only [S, B, neg_mul] using h)
    _ = ((M : ℝ) + 1) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma measurePreserving_gam_gh (n p : ℕ) :
    MeasurePreserving (fun ω : Noise n p 1 → ℝ => (fun c : Fin p => ω (Sum.inr (Sum.inl (c, 0))),
        fun r : Fin n => ω (Sum.inr (Sum.inr (r, 0)))))
      (gam n p 1) ((gaussV (E := Fin p) 1).prod (gaussV (E := Fin n) 1)) := by
  let e1 : Fin p × Fin 1 ≃ Fin p := Equiv.prodUnique (Fin p) (Fin 1)
  let e2 : Fin n × Fin 1 ≃ Fin n := Equiv.prodUnique (Fin n) (Fin 1)
  let φ : (Noise n p 1 → ℝ) → (Fin p → ℝ) × (Fin n → ℝ) :=
    fun ω => (fun c => ω (Sum.inr (Sum.inl (c, 0))), fun r => ω (Sum.inr (Sum.inr (r, 0))))
  have hφ_meas : Measurable φ :=
    (measurable_pi_iff.2 fun c => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun r => measurable_pi_apply _)
  refine ⟨hφ_meas, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hφ_meas (hs.prod ht)]
  -- Show both sides agree on rectangles s = univ.pi s_r, t = univ.pi t_r via Measure.pi_eq twice
  let π1 : (Noise n p 1 → ℝ) → (Fin p → ℝ) := fun ω c => ω (Sum.inr (Sum.inl (c, 0)))
  let π2 : (Noise n p 1 → ℝ) → (Fin n → ℝ) := fun ω r => ω (Sum.inr (Sum.inr (r, 0)))
  have hπ1 : Measurable π1 := measurable_pi_iff.2 fun c => measurable_pi_apply _
  have hπ2 : Measurable π2 := measurable_pi_iff.2 fun r => measurable_pi_apply _
  have hrect : ∀ (sr : Fin p → Set ℝ) (tr : Fin n → Set ℝ),
      (∀ c, MeasurableSet (sr c)) → (∀ r, MeasurableSet (tr r)) →
      (gam n p 1) (π1 ⁻¹' Set.univ.pi sr ∩ π2 ⁻¹' Set.univ.pi tr) =
        (gaussV (E := Fin p) 1) (Set.univ.pi sr) * (gaussV (E := Fin n) 1) (Set.univ.pi tr) := by
    intro sr tr hsr htr
    let rect : Noise n p 1 → Set ℝ := fun e => match e with
      | Sum.inl _ => Set.univ
      | Sum.inr (Sum.inl (c, _)) => sr c
      | Sum.inr (Sum.inr (r, _)) => tr r
    have heq : π1 ⁻¹' Set.univ.pi sr ∩ π2 ⁻¹' Set.univ.pi tr = Set.univ.pi rect := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, π1, π2]
      constructor
      · rintro ⟨h1, h2⟩ (e | (⟨c, a⟩ | ⟨r, a⟩))
        · trivial
        · have ha : a = 0 := Subsingleton.elim _ _; subst ha; exact h1 c
        · have ha : a = 0 := Subsingleton.elim _ _; subst ha; exact h2 r
      · intro h
        exact ⟨fun c => h (Sum.inr (Sum.inl (c, 0))), fun r => h (Sum.inr (Sum.inr (r, 0)))⟩
    rw [heq, gam, gaussV, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hX : ∏ x : Fin n × Fin p, ProbabilityTheory.gaussianReal (0 : ℝ) 1 (rect (Sum.inl x)) = 1 := by
      simp [rect]
    have hg : ∏ x : Fin p × Fin 1, ProbabilityTheory.gaussianReal (0 : ℝ) 1 (rect (Sum.inr (Sum.inl x))) =
        ∏ c : Fin p, ProbabilityTheory.gaussianReal (0 : ℝ) 1 (sr c) := by
      rw [Fintype.prod_prod_type]; simp [rect]
    have hh : ∏ x : Fin n × Fin 1, ProbabilityTheory.gaussianReal (0 : ℝ) 1 (rect (Sum.inr (Sum.inr x))) =
        ∏ r : Fin n, ProbabilityTheory.gaussianReal (0 : ℝ) 1 (tr r) := by
      rw [Fintype.prod_prod_type]; simp [rect]
    rw [hX, one_mul, hg, hh, gaussV, gaussV, Measure.pi_pi, Measure.pi_pi]
  -- Upgrade from rectangles to arbitrary measurable t (for fixed rectangle s), then to arbitrary measurable s
  have hstep1 : ∀ (sr : Fin p → Set ℝ), (∀ c, MeasurableSet (sr c)) →
      (gam n p 1) (π1 ⁻¹' Set.univ.pi sr ∩ π2 ⁻¹' t) =
        (gaussV (E := Fin p) 1) (Set.univ.pi sr) * (gaussV (E := Fin n) 1) t := by
    intro sr hsr
    let c := (gaussV (E := Fin p) 1) (Set.univ.pi sr)
    by_cases hc0 : c = 0
    · have hzero : (gam n p 1) (π1 ⁻¹' Set.univ.pi sr) = 0 := by
        have := hrect sr (fun _ => Set.univ) hsr (fun _ => MeasurableSet.univ)
        simp only [Set.pi_univ, Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at this
        rw [this]; exact hc0
      have hle : (gam n p 1) (π1 ⁻¹' Set.univ.pi sr ∩ π2 ⁻¹' t) ≤ 0 :=
        (measure_mono Set.inter_subset_left).trans hzero.le
      rw [le_antisymm hle bot_le, show (gaussV (E := Fin p) 1) (Set.univ.pi sr) = 0 from hc0, zero_mul]
    · have hctop : c ≠ ⊤ := measure_ne_top _ _
      let μ2 : Measure (Fin n → ℝ) := c⁻¹ • ((gam n p 1).restrict (π1 ⁻¹' Set.univ.pi sr)).map π2
      have hμ2 : gaussV (E := Fin n) 1 = μ2 := by
        refine Measure.pi_eq fun tr htr => ?_
        simp only [μ2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Measure.map_apply hπ2 (MeasurableSet.univ_pi htr),
          Measure.restrict_apply (hπ2 (MeasurableSet.univ_pi htr)), Set.inter_comm, hrect sr tr hsr htr]
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul, gaussV, Measure.pi_pi]
      have h := congrArg (fun m : Measure (Fin n → ℝ) => c * m t) hμ2
      simp only [μ2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply hπ2 ht, Measure.restrict_apply (hπ2 ht)] at h
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul, Set.inter_comm] at h
      exact h.symm
  let d := (gaussV (E := Fin n) 1) t
  by_cases hd0 : d = 0
  · have hzero : (gam n p 1) (π2 ⁻¹' t) = 0 := by
      have := hstep1 (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
      simp only [Set.pi_univ, Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] at this
      rw [this]; exact hd0
    have hle : (gam n p 1) (π1 ⁻¹' s ∩ π2 ⁻¹' t) ≤ 0 :=
      (measure_mono Set.inter_subset_right).trans hzero.le
    change (gam n p 1) (π1 ⁻¹' s ∩ π2 ⁻¹' t) = _
    rw [le_antisymm hle bot_le, show (gaussV (E := Fin n) 1) t = 0 from hd0, mul_zero]
  · have hdtop : d ≠ ⊤ := measure_ne_top _ _
    let μ1 : Measure (Fin p → ℝ) := d⁻¹ • ((gam n p 1).restrict (π2 ⁻¹' t)).map π1
    have hμ1 : gaussV (E := Fin p) 1 = μ1 := by
      refine Measure.pi_eq fun sr hsr => ?_
      simp only [μ1, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Measure.map_apply hπ1 (MeasurableSet.univ_pi hsr),
        Measure.restrict_apply (hπ1 (MeasurableSet.univ_pi hsr)), hstep1 sr hsr]
      rw [mul_comm _ d, ← mul_assoc, ENNReal.inv_mul_cancel hd0 hdtop, one_mul, gaussV, Measure.pi_pi]
    have h := congrArg (fun m : Measure (Fin p → ℝ) => d * m s) hμ1
    simp only [μ1, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hπ1 hs, Measure.restrict_apply (hπ1 hs)] at h
    rw [← mul_assoc, ENNReal.mul_inv_cancel hd0 hdtop, one_mul] at h
    change (gam n p 1) (π1 ⁻¹' s ∩ π2 ⁻¹' t) = _
    rw [mul_comm, ← h]

private lemma cubeV1_liminf_kappa {α κ : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hκ : 0 < κ) (hs : Sizes α n p) :
    LiminfGe (fun j => (∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1) / n j) (ellK α κ) := by
  intro ε hε
  set m1 := xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / (2 * κ)
  have hm1_nn : 0 ≤ m1 := by
    have h1 : 0 ≤ xk κ := (xk_pos hκ).le
    have h2 : 0 ≤ xk κ ^ 2 - 1 - 2 * log (xk κ) := by
      have := Real.log_le_sub_one_of_pos (pow_pos (xk_pos hκ) 2)
      rw [Real.log_pow] at this; push_cast at this; linarith
    exact add_nonneg h1 (div_nonneg h2 (by positivity))
  -- Choose δ ∈ (0, 1) small enough that δ * m1 ≤ ε / 4
  set δ := min (1 / 2) (ε / (4 * (m1 + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδm1 : δ * m1 ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (m1 + 1)) := min_le_right _ _
    have h2 : δ * (4 * (m1 + 1)) ≤ ε := (le_div_iff₀ (by linarith)).1 h1
    nlinarith
  -- Choose M large enough that (1 - δ) / √M ≤ ε / 4
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((4 / ε) ^ 2)
  have hM : 0 < M := by
    by_contra h0; push Not at h0
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero h0
    subst hM0; simp at hM_gt; nlinarith [sq_nonneg (4 / ε)]
  have hM_bd : (1 - δ) / √(M : ℝ) ≤ ε / 4 := by
    have h1 : 4 / ε < √(M : ℝ) := by
      calc 4 / ε = √((4 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < √(M : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hM_gt
    have h2 : 1 / √(M : ℝ) ≤ ε / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hM)) (by norm_num)]
      have := (div_lt_iff₀ hε).1 h1
      linarith
    have : 1 - δ ≤ 1 := by linarith
    calc (1 - δ) / √(M : ℝ) ≤ 1 / √(M : ℝ) := div_le_div_of_nonneg_right this (sqrt_nonneg _)
      _ ≤ ε / 4 := h2
  -- Convergence of the g-term and log(M+1)/(n_j * κ)
  have hn_tend : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
    have hprod : Tendsto (fun j => ((n j : ℝ) / p j) * (p j : ℝ)) atTop atTop :=
      Tendsto.pos_mul_atTop hα hs.ratio (tendsto_natCast_atTop_atTop.comp hs.tend)
    refine hprod.congr fun j => ?_
    exact div_mul_cancel₀ _ (Nat.cast_pos.2 (hs.pos j).2).ne'
  have hlogM_tend : Tendsto (fun j => log ((M : ℝ) + 1) / ((n j : ℝ) * κ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (n j : ℝ) * κ) atTop atTop := hn_tend.atTop_mul_const hκ
    exact tendsto_const_nhds.div_atTop h1
  have hg_tend : Tendsto (fun j => (p j : ℝ) / n j * (log 2 + log (PhiN (κ * √((n j : ℝ) / p j)))) / κ)
      atTop (𝓝 ((log 2 + log (PhiN (κ * √α))) / (α * κ))) := by
    have hinv : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
      have := hs.ratio.inv₀ hα.ne'
      exact this.congr fun j => by rw [inv_div]
    have hPhi_c : ContinuousAt PhiN (κ * √α) := (hasDerivAt_PhiN (κ * √α)).continuousAt
    have hPhi_t : Tendsto (fun j => PhiN (κ * √((n j : ℝ) / p j))) atTop (𝓝 (PhiN (κ * √α))) :=
      hPhi_c.tendsto.comp ((tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hs.ratio)))
    have hlog_t : Tendsto (fun j => log 2 + log (PhiN (κ * √((n j : ℝ) / p j)))) atTop
        (𝓝 (log 2 + log (PhiN (κ * √α)))) :=
      tendsto_const_nhds.add ((Real.continuousAt_log (PhiN_pos _).ne').tendsto.comp hPhi_t)
    have htot := (hinv.mul hlog_t).div_const κ
    convert htot using 1
    field_simp [hα.ne', hκ.ne']
  have hev1 : ∀ᶠ j in atTop, log ((M : ℝ) + 1) / ((n j : ℝ) * κ) ≤ ε / 4 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlogM_tend) (ε / 4) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN j hj
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans h1.le
  have hev2 : ∀ᶠ j in atTop,
      (p j : ℝ) / n j * (log 2 + log (PhiN (κ * √((n j : ℝ) / p j)))) / κ ≤
        (log 2 + log (PhiN (κ * √α))) / (α * κ) + ε / 4 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hg_tend) (ε / 4) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN j hj
    rw [Real.dist_eq] at h1
    linarith [(abs_le.1 h1.le).2]
  filter_upwards [hev1, hev2] with j hj1 hj2
  have hn : 0 < n j := (hs.pos j).1
  have hp : 0 < p j := (hs.pos j).2
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  obtain ⟨a, Lf, ha, hL, hnet⟩ := exists_sphere_net hn hδ0
  have hMcode : 0 < Fintype.card (Fin (p j) → Bool) := Fintype.card_pos
  -- Step 1: V1 on net ≤ cubeV1
  have hV1_le : ∫ ω, V1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω ∂gam (n j) (p j) 1 ≤
      ∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1 := by
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    have hSL_ne : (shell (n j) one1 : Set (Mat (n j) 1)).Nonempty := ⟨Lf ⟨0, ha⟩, hL ⟨0, ha⟩⟩
    have hV1_net_int : Integrable (V1 (Set.range Lf) (Set.range (cubeCode (p j))) 0) (gam (n j) (p j) 1) := by
      have hlip := V1_lipschitz (QL := one1) (QR := one1) (f := 0) hn hp hMcode (Set.range_nonempty Lf)
        (by rintro _ ⟨i, rfl⟩; exact hL i) (cubeCode_mem_shell (p j)) ⟨0, fun _ _ _ => by simp⟩
      exact (GaussianComparison.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg _) hlip.2).2.1
    have hcube_int : Integrable (cubeV1 (n j) (p j)) (gam (n j) (p j) 1) := by
      have hlip := V1_lipschitz (QL := one1) (QR := one1) (f := 0) hn hp hMcode hSL_ne Set.Subset.rfl
        (cubeCode_mem_shell (p j)) ⟨0, fun _ _ _ => by simp⟩
      exact (GaussianComparison.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg _) hlip.2).2.1
    refine integral_mono hV1_net_int hcube_int fun ω => ?_
    simp only [cubeV1, V1, Vt, mmSet]
    refine le_csInf ((Set.range_nonempty _).image _) ?_
    rintro _ ⟨R, hR, rfl⟩
    have hbdd_inf : BddBelow (supSet (Set.range Lf) (Hc 0 0 0 1 ω) '' Set.range (cubeCode (p j))) :=
      ((Set.finite_range _).image _).bddBelow
    refine (csInf_le hbdd_inf ⟨R, hR, rfl⟩).trans ?_
    simp only [supSet]
    refine csSup_le ((Set.range_nonempty Lf).image _) ?_
    rintro _ ⟨L, ⟨i, rfl⟩, rfl⟩
    have hbdd_sup : BddAbove ((fun L => Hc 0 0 0 1 ω L R) '' shell (n j) one1) := by
      have hb := bddAbove_inner_shell (QL := one1) (SL := shell (n j) one1) Set.Subset.rfl
        (f := fun _ _ => (0 : ℝ)) (R := R) (C := 0) (fun _ _ => by simp) (Xc ω * R)
      refine hb.imp fun B hB y hy => ?_
      rcases hy with ⟨L', hL', rfl⟩
      have heq : Hc 0 0 0 1 ω L' R = trace (L'ᵀ * (Xc ω * R)) + 0 := by
        simp [Hc, Zc, Xc, Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_assoc]
      dsimp only
      rw [heq]; exact hB ⟨L', hL', rfl⟩
    exact le_csSup hbdd_sup ⟨Lf i, hL i, rfl⟩
  -- Step 2: Apply lem_lifted1 with qL = 1
  have hsc1 : sc (1 : ℝ) = one1 := by ext i j'; simp [sc, one1]
  have hL' : ∀ i, Lf i ∈ shell (n j) (sc 1) := fun i => by rw [hsc1]; exact hL i
  have hlift := lem_lifted1 hn hp zero_lt_one Lf (cubeCode (p j)) ha hMcode hL' (cubeCode_mem_shell (p j)) 0 hκ
  simp only [Real.sqrt_one, one_smul, mul_one] at hlift
  -- Step 3: Upper bound on E[exp(-κ V0)]
  have hV0_lb : ∀ ω : Noise (n j) (p j) 1 → ℝ,
      -√((n j : ℝ) / p j) * (∑ c : Fin (p j), |ω (Sum.inr (Sum.inl (c, 0)))|) +
        (1 - δ) * √(n j : ℝ) * √(∑ r : Fin (n j), ω (Sum.inr (Sum.inr (r, 0))) ^ 2) ≤
      V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω := by
    intro ω
    simp only [V0, Vt, mmSet]
    refine le_csInf ((Set.range_nonempty _).image _) ?_
    rintro _ ⟨R, ⟨k, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := hnet (hc ω)
    have hbdd_sup : BddAbove ((fun L => Hc one1 one1 0 0 ω L (cubeCode (p j) k)) '' Set.range Lf) :=
      ((Set.finite_range Lf).image _).bddAbove
    refine le_trans ?_ (le_csSup hbdd_sup ⟨Lf i, ⟨i, rfl⟩, rfl⟩)
    have hHc : Hc one1 one1 0 0 ω (Lf i) (cubeCode (p j) k) =
        √((n j : ℝ) / p j) * (∑ c : Fin (p j), ω (Sum.inr (Sum.inl (c, 0))) * cubeCode (p j) k c 0) +
          frob (Lf i) (hc ω) := by
      simp only [Hc, sqrt_zero, zero_mul, sub_zero, sqrt_one, one_mul, zero_add, PsiC, PsiQ,
        Pi.zero_apply, add_zero, frob, hc, Xof, Matrix.of_apply, Matrix.mul_one, Fintype.sum_prod_type,
        Fin.sum_univ_one]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    dsimp only
    rw [hHc]
    have hg_lb : -∑ c : Fin (p j), |ω (Sum.inr (Sum.inl (c, 0)))| ≤
        ∑ c : Fin (p j), ω (Sum.inr (Sum.inl (c, 0))) * cubeCode (p j) k c 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      simp only [cubeCode, Matrix.of_apply]
      split_ifs <;> linarith [neg_abs_le (ω (Sum.inr (Sum.inl (c, 0)))), le_abs_self (ω (Sum.inr (Sum.inl (c, 0))))]
    have hsqn_hc : sqn (hc ω) = ∑ r : Fin (n j), ω (Sum.inr (Sum.inr (r, 0))) ^ 2 := by
      simp only [sqn, frob, hc, Xof, Matrix.of_apply, Fin.sum_univ_one]
      exact Finset.sum_congr rfl fun r _ => (pow_two _).symm
    rw [hsqn_hc] at hi
    have hmul := mul_le_mul_of_nonneg_left hg_lb (sqrt_nonneg ((n j : ℝ) / p j))
    linarith
  have hEexp_ub : ∫ ω, exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω) ∂gam (n j) (p j) 1 ≤
      (2 * exp ((κ * √((n j : ℝ) / p j)) ^ 2 / 2) * PhiN (κ * √((n j : ℝ) / p j))) ^ (p j) *
      (((M : ℝ) + 1) * exp (-(n j : ℝ) * ((1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) -
        κ * (1 - δ) / √(M : ℝ)))) := by
    let g_fn : (Fin (p j) → ℝ) → ℝ := fun g => ∏ c : Fin (p j), exp (κ * √((n j : ℝ) / p j) * |g c|)
    let h_fn : (Fin (n j) → ℝ) → ℝ := fun h => exp (-κ * (1 - δ) * √(n j : ℝ) * √(∑ r : Fin (n j), h r ^ 2))
    let φ := fun ω : Noise (n j) (p j) 1 → ℝ =>
      (fun c : Fin (p j) => ω (Sum.inr (Sum.inl (c, 0))), fun r : Fin (n j) => ω (Sum.inr (Sum.inr (r, 0))))
    have hmp := measurePreserving_gam_gh (n j) (p j)
    have hpt : ∀ ω, exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω) ≤
        g_fn (φ ω).1 * h_fn (φ ω).2 := fun ω => by
      simp only [g_fn, h_fn, φ, ← Real.exp_sum, ← Finset.mul_sum, ← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hV0_lb ω) hκ.le
      linarith
    have hg_int : Integrable g_fn (gaussV (E := Fin (p j)) 1) :=
      Integrable.fintype_prod (f := fun (_ : Fin (p j)) (x : ℝ) => exp (κ * √((n j : ℝ) / p j) * |x|))
        fun _ => integrable_exp_abs_N01 _
    have hh_int : Integrable h_fn (gaussV (E := Fin (n j)) 1) := by
      have hcont : Continuous h_fn :=
        Real.continuous_exp.comp (continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)))
      refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sqrt_nonneg _)) (sqrt_nonneg _))
    have hprod_int : Integrable (fun z : (Fin (p j) → ℝ) × (Fin (n j) → ℝ) => g_fn z.1 * h_fn z.2)
        ((gaussV (E := Fin (p j)) 1).prod (gaussV (E := Fin (n j)) 1)) := hg_int.mul_prod hh_int
    have hrhs_int : Integrable (fun ω => g_fn (φ ω).1 * h_fn (φ ω).2) (gam (n j) (p j) 1) := by
      change Integrable ((fun z : (Fin (p j) → ℝ) × (Fin (n j) → ℝ) => g_fn z.1 * h_fn z.2) ∘ φ) (gam (n j) (p j) 1)
      exact (integrable_map_measure (by rw [hmp.map_eq]; exact hprod_int.aestronglyMeasurable)
        hmp.measurable.aemeasurable).1 (by rw [hmp.map_eq]; exact hprod_int)
    have hlhs_int : Integrable (fun ω => exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω))
        (gam (n j) (p j) 1) := by
      have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
      have : Nonempty (Fin (Fintype.card (Fin (p j) → Bool))) := ⟨⟨0, hMcode⟩⟩
      have hcont : Continuous (fun ω => exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω)) := by
        have heq : ∀ ω, V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω =
            Vmm (liftU Lf (cubeCode (p j)) 0 1 0 (Sum.elim ω (fun _ => 0))) := fun ω => by
          have h1 : liftU Lf (cubeCode (p j)) 0 1 0 (Sum.elim ω (fun _ => 0)) =
              fun x => Hc one1 one1 0 0 ω (Lf x.1) (cubeCode (p j) x.2) := by
            funext x; simpa using liftU_zero Lf (cubeCode (p j)) 0 1 (Sum.elim ω (fun _ => 0)) x
          rw [h1, Vmm_eq_mmSet_range ha hMcode Lf (cubeCode (p j)) _]; rfl
        simp_rw [heq]
        have hU0_c : Continuous (fun ω : Noise (n j) (p j) 1 → ℝ =>
            liftU Lf (cubeCode (p j)) 0 1 0 (Sum.elim ω (fun _ => 0))) :=
          (continuous_pi fun x =>
            (continuous_finsetSum Finset.univ fun e _ => continuous_const.mul (continuous_apply e)).add continuous_const).comp
            (continuous_pi fun e => match e with | Sum.inl e' => continuous_apply e' | Sum.inr () => continuous_const)
        exact Real.continuous_exp.comp (continuous_const.mul (continuous_Vmm.comp hU0_c))
      exact hrhs_int.mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hpt ω)
    have hrhs_eq : ∫ ω, g_fn (φ ω).1 * h_fn (φ ω).2 ∂gam (n j) (p j) 1 =
        (∫ g, g_fn g ∂gaussV (E := Fin (p j)) 1) * (∫ h, h_fn h ∂gaussV (E := Fin (n j)) 1) := by
      have hmap : ∫ z : (Fin (p j) → ℝ) × (Fin (n j) → ℝ), g_fn z.1 * h_fn z.2
            ∂((gam (n j) (p j) 1).map φ) =
          ∫ ω, g_fn (φ ω).1 * h_fn (φ ω).2 ∂gam (n j) (p j) 1 :=
        integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hprod_int.aestronglyMeasurable)
      rw [← hmap, hmp.map_eq, MeasureTheory.integral_prod_mul (f := g_fn) (g := h_fn)]
    have hg_val : ∫ g, g_fn g ∂gaussV (E := Fin (p j)) 1 =
        (2 * exp ((κ * √((n j : ℝ) / p j)) ^ 2 / 2) * PhiN (κ * √((n j : ℝ) / p j))) ^ (p j) := by
      dsimp only [g_fn, gaussV]
      rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin (p j)) (x : ℝ) => exp (κ * √((n j : ℝ) / p j) * |x|))]
      simp only [integral_exp_abs_gaussianReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hh_ub := chi2_laplace_ub hn hM hκ hδ0.le hδ1
    have hPhi_nn : 0 ≤ (2 * exp ((κ * √((n j : ℝ) / p j)) ^ 2 / 2) * PhiN (κ * √((n j : ℝ) / p j))) ^ (p j) :=
      pow_nonneg (mul_nonneg (by positivity) (PhiN_pos _).le) _
    calc ∫ ω, exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω) ∂gam (n j) (p j) 1
        ≤ ∫ ω, g_fn (φ ω).1 * h_fn (φ ω).2 ∂gam (n j) (p j) 1 := integral_mono hlhs_int hrhs_int hpt
      _ = (∫ g, g_fn g ∂gaussV (E := Fin (p j)) 1) * (∫ h, h_fn h ∂gaussV (E := Fin (n j)) 1) := hrhs_eq
      _ ≤ _ := by rw [hg_val]; exact mul_le_mul_of_nonneg_left hh_ub hPhi_nn
  -- Step 4: Take logs and divide by n j
  have hV0_pos : 0 < ∫ ω, exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω) ∂gam (n j) (p j) 1 := by
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    have : Nonempty (Fin (Fintype.card (Fin (p j) → Bool))) := ⟨⟨0, hMcode⟩⟩
    have hcont : Continuous (fun ω => exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω)) := by
      have heq : ∀ ω, V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω =
          Vmm (liftU Lf (cubeCode (p j)) 0 1 0 (Sum.elim ω (fun _ => 0))) := fun ω => by
        have h1 : liftU Lf (cubeCode (p j)) 0 1 0 (Sum.elim ω (fun _ => 0)) =
            fun x => Hc one1 one1 0 0 ω (Lf x.1) (cubeCode (p j) x.2) := by
          funext x; simpa using liftU_zero Lf (cubeCode (p j)) 0 1 (Sum.elim ω (fun _ => 0)) x
        rw [h1, Vmm_eq_mmSet_range ha hMcode Lf (cubeCode (p j)) _]; rfl
      simp_rw [heq]
      have hU0_c : Continuous (fun ω : Noise (n j) (p j) 1 → ℝ =>
          liftU Lf (cubeCode (p j)) 0 1 0 (Sum.elim ω (fun _ => 0))) :=
        (continuous_pi fun x =>
          (continuous_finsetSum Finset.univ fun e _ => continuous_const.mul (continuous_apply e)).add continuous_const).comp
          (continuous_pi fun e => match e with | Sum.inl e' => continuous_apply e' | Sum.inr () => continuous_const)
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_Vmm.comp hU0_c))
    have hint : Integrable (fun ω => exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω))
        (gam (n j) (p j) 1) := by
      have hmp := measurePreserving_gam_gh (n j) (p j)
      let g_fn : (Fin (p j) → ℝ) → ℝ := fun g => ∏ c : Fin (p j), exp (κ * √((n j : ℝ) / p j) * |g c|)
      let h_fn : (Fin (n j) → ℝ) → ℝ := fun h => exp (-κ * (1 - δ) * √(n j : ℝ) * √(∑ r : Fin (n j), h r ^ 2))
      have hg_int : Integrable g_fn (gaussV (E := Fin (p j)) 1) :=
        Integrable.fintype_prod (f := fun (_ : Fin (p j)) (x : ℝ) => exp (κ * √((n j : ℝ) / p j) * |x|))
          fun _ => integrable_exp_abs_N01 _
      have hh_int : Integrable h_fn (gaussV (E := Fin (n j)) 1) := by
        have hc : Continuous h_fn :=
          Real.continuous_exp.comp (continuous_const.mul
            (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)))
        refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun h => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sqrt_nonneg _)) (sqrt_nonneg _))
      refine ((integrable_map_measure (by rw [hmp.map_eq]; exact (hg_int.mul_prod hh_int).aestronglyMeasurable)
        hmp.measurable.aemeasurable).1 (by rw [hmp.map_eq]; exact hg_int.mul_prod hh_int)).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      simp only [g_fn, h_fn, ← Real.exp_sum, ← Finset.mul_sum, ← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hV0_lb ω) hκ.le
      linarith
    rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hint]
    have hsup : Function.support (fun ω => exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω)) =
        Set.univ := Function.support_eq_univ fun _ => (exp_pos _).ne'
    rw [hsup, measure_univ]; exact zero_lt_one
  have hlog := Real.log_le_log hV0_pos hEexp_ub
  have hPhi_pos : 0 < PhiN (κ * √((n j : ℝ) / p j)) := PhiN_pos _
  have hpow_ne : (2 * exp ((κ * √((n j : ℝ) / p j)) ^ 2 / 2) * PhiN (κ * √((n j : ℝ) / p j))) ^ (p j) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (exp_pos _).ne') hPhi_pos.ne')
  rw [Real.log_mul hpow_ne (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hPhi_pos.ne', Real.log_mul (by norm_num) (exp_pos _).ne',
    Real.log_exp, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp] at hlog
  have hsq_np : (κ * √((n j : ℝ) / p j)) ^ 2 / 2 = κ ^ 2 * (n j : ℝ) / (2 * p j) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq_np] at hlog
  -- Combine hlift, hV1_le, and hlog
  have hstep : (1 - δ) * m1 - (1 - δ) / √(M : ℝ) - log ((M : ℝ) + 1) / ((n j : ℝ) * κ) -
      (p j : ℝ) / n j * (log 2 + log (PhiN (κ * √((n j : ℝ) / p j)))) / κ ≤
      (∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1) / n j := by
    have hcomb1 : -κ⁻¹ * log (∫ ω, exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω)
          ∂gam (n j) (p j) 1) + (n j : ℝ) * κ / 2 ≤
        ∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1 := hlift.trans hV1_le
    have hdiv_n := div_le_div_of_nonneg_right hcomb1 hn0.le
    have hlog_div := div_le_div_of_nonneg_right hlog (mul_pos hn0 hκ).le
    have halg_rhs : ((p j : ℝ) * (log 2 + κ ^ 2 * (n j : ℝ) / (2 * p j) + log (PhiN (κ * √((n j : ℝ) / p j)))) +
          (log ((M : ℝ) + 1) + -(n j : ℝ) * ((1 - δ) * (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) -
            κ * (1 - δ) / √(M : ℝ)))) / ((n j : ℝ) * κ) =
        (p j : ℝ) / n j * (log 2 + log (PhiN (κ * √((n j : ℝ) / p j)))) / κ + κ / 2 +
          log ((M : ℝ) + 1) / ((n j : ℝ) * κ) - (1 - δ) * m1 + (1 - δ) / √(M : ℝ) := by
      simp only [m1]; field_simp [hn0.ne', hp0.ne', hκ.ne']; ring
    rw [halg_rhs] at hlog_div
    have halg_lhs : (-κ⁻¹ * log (∫ ω, exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω)
          ∂gam (n j) (p j) 1) + (n j : ℝ) * κ / 2) / n j =
        -(log (∫ ω, exp (-κ * V0 one1 one1 (Set.range Lf) (Set.range (cubeCode (p j))) 0 ω)
          ∂gam (n j) (p j) 1) / ((n j : ℝ) * κ)) + κ / 2 := by
      field_simp [hn0.ne', hκ.ne']
    rw [halg_lhs] at hdiv_n
    linarith
  have hell_eq : ellK α κ = m1 - (log 2 + log (PhiN (κ * √α))) / (α * κ) := rfl
  rw [hell_eq]
  linarith

private lemma ellK_bddAbove {α : ℝ} (hα : 0 < α) : BddAbove ((ellK α) '' Set.Ioi 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  have hκ0 : 0 < κ := Set.mem_Ioi.1 hκ
  have h1 := xk_minimizes hκ0 zero_lt_one
  simp only [one_pow, sub_self, Real.log_one, mul_zero, zero_div, add_zero, mul_one] at h1
  have h2 : xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / (2 * κ) ≤ 1 := by
    have hdiv := div_le_div_of_nonneg_right h1 hκ0.le
    have heq : (κ * xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / 2) / κ =
        xk κ + (xk κ ^ 2 - 1 - 2 * log (xk κ)) / (2 * κ) := by field_simp [hκ0.ne']
    rw [heq, div_self hκ0.ne'] at hdiv
    exact hdiv
  have hPhi0 : (1 / 2 : ℝ) ≤ PhiN (κ * √α) := by
    have hmono : PhiN 0 ≤ PhiN (κ * √α) := by
      rw [PhiN, PhiN]
      exact measureReal_mono (Set.Iic_subset_Iic.2 (by positivity)) (measure_ne_top _ _)
    have h0 : PhiN 0 = 1 / 2 := by
      rw [PhiN_eq_integral]
      have hneg := MeasureTheory.integral_neg_eq_self
        (fun u : ℝ => (Set.Iic (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) u) volume
      have hpre : (fun x : ℝ => (Set.Iic (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (-x)) =
          (Set.Ici 0).indicator (ProbabilityTheory.gaussianPDFReal 0 1) := by
        funext x
        by_cases hx : 0 ≤ x
        · simp [Set.indicator_of_mem (Set.mem_Ici.2 hx), Set.indicator_of_mem (Set.mem_Iic.2 (by linarith : -x ≤ 0)),
            ProbabilityTheory.gaussianPDFReal]
        · have hx' : x < 0 := not_le.1 hx
          simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx),
            Set.indicator_of_notMem (show -x ∉ Set.Iic 0 from by simp only [Set.mem_Iic]; linarith)]
      rw [hpre, MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_indicator measurableSet_Iic] at hneg
      have htot := ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := 1) one_ne_zero
      rw [← integral_add_compl measurableSet_Iic (ProbabilityTheory.integrable_gaussianPDFReal 0 1),
        Set.compl_Iic, setIntegral_congr_set Ioi_ae_eq_Ici, ← hneg] at htot
      linarith
    linarith
  have hlog2 : 0 ≤ log 2 + log (PhiN (κ * √α)) := by
    rw [← Real.log_mul (by norm_num) (PhiN_pos _).ne']
    exact Real.log_nonneg (by linarith)
  have hterm_nn : 0 ≤ (log 2 + log (PhiN (κ * √α))) / (α * κ) := div_nonneg hlog2 (by positivity)
  rw [ellK]
  linarith

/-- **`prop:cubelift`** (a lifted lower bound for the hypercube). For `α > 0` and `n/p → α`:
`liminf E V₁/n ≥ x_lift`, and `P(V₁ ≤ (x_lift − η)n) → 0` for every `η > 0`. -/
theorem prop_cubelift {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) :
    LiminfGe (fun j => (∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1) / n j) (xlift α) ∧
    ∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | cubeV1 (n j) (p j) ω ≤ (xlift α - η) * n j} := by
  have hliminf : LiminfGe (fun j => (∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1) / n j) (xlift α) := by
    intro ε hε
    have hne : ((ellK α) '' Set.Ioi 0).Nonempty := ⟨ellK α 1, 1, Set.mem_Ioi.2 zero_lt_one, rfl⟩
    obtain ⟨_, ⟨κ, hκ, rfl⟩, hgt⟩ := (lt_csSup_iff (ellK_bddAbove hα) hne).1 (show xlift α - ε / 2 < xlift α by linarith)
    filter_upwards [cubeV1_liminf_kappa hα (Set.mem_Ioi.1 hκ) hs (ε / 2) (by positivity)] with j hj
    linarith
  refine ⟨hliminf, fun η hη => ?_⟩
  have hn_tend : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
    have hprod : Tendsto (fun j => ((n j : ℝ) / p j) * (p j : ℝ)) atTop atTop :=
      Tendsto.pos_mul_atTop hα hs.ratio (tendsto_natCast_atTop_atTop.comp hs.tend)
    refine hprod.congr fun j => ?_
    exact div_mul_cancel₀ _ (Nat.cast_pos.2 (hs.pos j).2).ne'
  have hexp_tend : Tendsto (fun j => exp (-(η / 2) ^ 2 * (n j : ℝ) / 2)) atTop (𝓝 0) := by
    have hpos : Tendsto (fun j => ((η / 2) ^ 2 / 2) * (n j : ℝ)) atTop atTop :=
      hn_tend.const_mul_atTop (by positivity)
    have hneg : Tendsto (fun j => -(((η / 2) ^ 2 / 2) * (n j : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hpos
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun j => by dsimp only [Function.comp_def]; congr 1; ring
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hexp_tend
  filter_upwards [hliminf (η / 2) (by positivity)] with j hj
  have hn : 0 < n j := (hs.pos j).1
  have hp : 0 < p j := (hs.pos j).2
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have hMcode : 0 < Fintype.card (Fin (p j) → Bool) := Fintype.card_pos
  have hSL_ne : (shell (n j) one1 : Set (Mat (n j) 1)).Nonempty := by
    obtain ⟨_, Lf, ha, hL, _⟩ := exists_sphere_net hn zero_lt_one
    exact ⟨Lf ⟨0, ha⟩, hL ⟨0, ha⟩⟩
  have hlip0 := (V1_lipschitz (QL := one1) (QR := one1) (f := 0) hn hp hMcode hSL_ne Set.Subset.rfl
    (cubeCode_mem_shell (p j)) ⟨0, fun _ _ _ => by simp⟩).2
  have htr : trace (one1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [one1]
  simp only [htr, one_mul] at hlip0
  have hlip : ∀ ω₁ ω₂, |cubeV1 (n j) (p j) ω₁ / n j - cubeV1 (n j) (p j) ω₂ / n j| ≤
      (√(n j : ℝ))⁻¹ * √(∑ e : Noise (n j) (p j) 1, (ω₁ e - ω₂ e) ^ 2) := fun ω₁ ω₂ => by
    rw [← sub_div, abs_div, abs_of_pos hn0]
    have h1 := div_le_div_of_nonneg_right (hlip0 ω₁ ω₂) hn0.le
    refine h1.trans (le_of_eq ?_)
    have hsn : √(n j : ℝ) / n j = (√(n j : ℝ))⁻¹ := by
      rw [inv_eq_one_div, div_eq_div_iff hn0.ne' (Real.sqrt_pos.2 hn0).ne', Real.mul_self_sqrt hn0.le, one_mul]
    rw [mul_div_right_comm, hsn]
  have hconc := (GaussianComparison.Gauss.gaussian_conc_tail_gaussV (inv_nonneg.2 (sqrt_nonneg _)) hlip).2.2 (η / 2) (by positivity)
  have hsub : {ω | cubeV1 (n j) (p j) ω ≤ (xlift α - η) * n j} ⊆
      {ω | cubeV1 (n j) (p j) ω / n j - ∫ y, cubeV1 (n j) (p j) y / n j ∂gam (n j) (p j) 1 ≤ -(η / 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [integral_div]
    have h1 : cubeV1 (n j) (p j) ω / n j ≤ xlift α - η := (div_le_iff₀ hn0).2 hω
    linarith
  have htail := (measureReal_mono hsub (measure_ne_top _ _)).trans hconc.2
  refine htail.trans (le_of_eq ?_)
  congr 1
  rw [inv_pow, Real.sq_sqrt hn0.le]
  field_simp [hn0.ne']

/-- The 1RSB functional `𝓕(Q̂,χ,μ) = −Q̂χ/2 + (log 2 + log Φ(μ√Q̂))/μ − (α/(2μ)) log(1 + 2μ/(1 + 2χ))`. -/
def F1rsb (α Qh χ μ : ℝ) : ℝ :=
  -(Qh * χ) / 2 + (log 2 + log (PhiN (μ * √Qh))) / μ - α / (2 * μ) * log (1 + 2 * μ / (1 + 2 * χ))

private lemma hasDerivAt_xk {κ : ℝ} : HasDerivAt xk (-xk κ / √(κ ^ 2 + 4)) κ := by
  have hs_pos : 0 < √(κ ^ 2 + 4) := sqrt_pos.2 (by positivity)
  have hd1 : HasDerivAt (fun k : ℝ => k ^ 2 + 4) (2 * κ) κ := by
    simpa using ((hasDerivAt_pow 2 κ).add_const 4)
  have hd2 : HasDerivAt (fun k : ℝ => √(k ^ 2 + 4)) (κ / √(κ ^ 2 + 4)) κ := by
    have := hd1.sqrt (by positivity)
    rw [show 2 * κ / (2 * √(κ ^ 2 + 4)) = κ / √(κ ^ 2 + 4) by field_simp [hs_pos.ne']] at this
    exact this
  have hd3 := (hd2.fun_sub (hasDerivAt_id κ)).div_const 2
  rw [show -xk κ / √(κ ^ 2 + 4) = (κ / √(κ ^ 2 + 4) - 1) / 2 by rw [xk]; field_simp [hs_pos.ne']; ring]
  exact hd3

private lemma ellK_eq_simplified {α κ : ℝ} (hκ : 0 < κ) :
    ellK α κ = xk κ / 2 - log (xk κ) / κ - (log 2 + log (PhiN (κ * √α))) / (α * κ) := by
  have hxq : xk κ ^ 2 - 1 = -κ * xk κ := by linarith [xk_quad κ]
  rw [ellK, hxq]; field_simp [hκ.ne']; ring

private lemma hasDerivAt_ellK {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    HasDerivAt (ellK α)
      (xk κ / (2 * κ) + log (xk κ) / κ ^ 2 -
        (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / (√α * κ) -
          (log 2 + log (PhiN (κ * √α))) / (α * κ) / κ)) κ := by
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα.le
  have hs_pos : 0 < √(κ ^ 2 + 4) := sqrt_pos.2 (by positivity)
  have hx_pos : 0 < xk κ := xk_pos hκ
  have hell_ev : ellK α =ᶠ[𝓝 κ] fun k =>
      xk k / 2 - log (xk k) / k - (log 2 + log (PhiN (k * √α))) / (α * k) := by
    filter_upwards [Ioi_mem_nhds hκ] with k hk
    exact ellK_eq_simplified (Set.mem_Ioi.1 hk)
  have hd_part1 : HasDerivAt (fun k => xk k / 2 - log (xk k) / k)
      (xk κ / (2 * κ) + log (xk κ) / κ ^ 2) κ := by
    have ha := (hasDerivAt_xk (κ := κ)).div_const 2
    have hb := ((hasDerivAt_xk (κ := κ)).log hx_pos.ne').fun_div (hasDerivAt_id κ) hκ.ne'
    have hsub := ha.fun_sub hb
    have hval : xk κ / (2 * κ) + log (xk κ) / κ ^ 2 =
        -xk κ / √(κ ^ 2 + 4) / 2 - (-xk κ / √(κ ^ 2 + 4) / xk κ * κ - log (xk κ) * 1) / κ ^ 2 := by
      have hsx : √(κ ^ 2 + 4) = 2 * xk κ + κ := by rw [xk]; ring
      have h1 : xk κ / (2 * κ) + xk κ / √(κ ^ 2 + 4) / 2 = 1 / (√(κ ^ 2 + 4) * κ) := by
        field_simp [hκ.ne', hs_pos.ne']
        rw [hsx]; linear_combination 2 * xk_quad κ
      have h2 : -xk κ / √(κ ^ 2 + 4) / xk κ * κ / κ ^ 2 = -(1 / (√(κ ^ 2 + 4) * κ)) := by
        field_simp [hκ.ne', hs_pos.ne', hx_pos.ne']
      have h3 : (-xk κ / √(κ ^ 2 + 4) / xk κ * κ - log (xk κ) * 1) / κ ^ 2 =
          -xk κ / √(κ ^ 2 + 4) / xk κ * κ / κ ^ 2 - log (xk κ) / κ ^ 2 := by ring
      rw [h3]; linear_combination h1 + h2
    rw [hval]; exact hsub
  have hd_part2 : HasDerivAt (fun k => (log 2 + log (PhiN (k * √α))) / (α * k))
      (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / (√α * κ) -
        (log 2 + log (PhiN (κ * √α))) / (α * κ) / κ) κ := by
    have hPhi_comp : HasDerivAt (fun k => PhiN (k * √α))
        (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) * √α) κ := by
      have := (hasDerivAt_PhiN (κ * √α)).comp κ ((hasDerivAt_id κ).mul_const √α)
      simpa [Function.comp_def] using this
    have hnum := (hPhi_comp.log (PhiN_pos (κ * √α)).ne').const_add (log 2)
    have hden : HasDerivAt (fun k => α * k) α κ := by
      simpa using (hasDerivAt_id κ).const_mul α
    have hdiv := hnum.fun_div hden (by positivity)
    have hval : ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / (√α * κ) -
        (log 2 + log (PhiN (κ * √α))) / (α * κ) / κ =
        (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) * √α / PhiN (κ * √α) * (α * κ) -
          (log 2 + log (PhiN (κ * √α))) * α) / (α * κ) ^ 2 := by
      field_simp [hα.ne', hsα.ne', hκ.ne', (PhiN_pos (κ * √α)).ne']
      ring_nf; rw [hsqα]; ring
    rw [hval]; exact hdiv
  exact (hd_part1.fun_sub hd_part2).congr_of_eventuallyEq hell_ev

private lemma hasDerivAt_F1rsb_Q {α Qh χ μ : ℝ} (hQh : 0 < Qh) (hμ : 0 < μ) :
    HasDerivAt (fun Q => F1rsb α Q χ μ)
      (-χ / 2 + ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) / (2 * √Qh)) Qh := by
  have h1 : HasDerivAt (fun Q : ℝ => -(Q * χ) / 2) (-χ / 2) Qh := by
    have := (((hasDerivAt_id Qh).mul_const χ).neg).div_const 2
    simpa [neg_div] using this
  have h2 : HasDerivAt (fun Q : ℝ => (log 2 + log (PhiN (μ * √Q))) / μ)
      (ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) / (2 * √Qh)) Qh := by
    have hsq : HasDerivAt (fun Q : ℝ => μ * √Q) (μ / (2 * √Qh)) Qh := by
      have := (hasDerivAt_sqrt hQh.ne').const_mul μ
      rw [show μ * (1 / (2 * √Qh)) = μ / (2 * √Qh) by ring] at this
      exact this
    have hPhi0 : HasDerivAt (fun Q : ℝ => PhiN (μ * √Q))
        (ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) * (μ / (2 * √Qh))) Qh := by
      simpa [Function.comp_def] using (hasDerivAt_PhiN (μ * √Qh)).comp Qh hsq
    have hPhi := hPhi0.log (PhiN_pos _).ne'
    have hdiv := (hPhi.const_add (log 2)).div_const μ
    have hval : ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) / (2 * √Qh) =
        ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) * (μ / (2 * √Qh)) / PhiN (μ * √Qh) / μ := by
      field_simp [hμ.ne', (sqrt_pos.2 hQh).ne', (PhiN_pos _).ne']
    rw [hval]; exact hdiv
  have h3 : HasDerivAt (fun _ : ℝ => α / (2 * μ) * log (1 + 2 * μ / (1 + 2 * χ))) 0 Qh :=
    hasDerivAt_const Qh _
  have htot := (h1.fun_add h2).fun_sub h3
  rw [sub_zero] at htot
  exact htot

private lemma hasDerivAt_F1rsb_chi {α Qh χ μ : ℝ} (hμ : 0 < μ) (h12χ : 0 < 1 + 2 * χ)
    (h12χμ : 0 < 1 + 2 * χ + 2 * μ) :
    HasDerivAt (fun c => F1rsb α Qh c μ)
      (-Qh / 2 + 2 * α / ((1 + 2 * χ) * (1 + 2 * χ + 2 * μ))) χ := by
  have hratio : 0 < 1 + 2 * μ / (1 + 2 * χ) := by
    rw [show 1 + 2 * μ / (1 + 2 * χ) = (1 + 2 * χ + 2 * μ) / (1 + 2 * χ) by field_simp [h12χ.ne']]
    positivity
  have h1 : HasDerivAt (fun c : ℝ => -(Qh * c) / 2) (-Qh / 2) χ := by
    have := (((hasDerivAt_id χ).const_mul Qh).neg).div_const 2
    simpa [neg_div] using this
  have h2 : HasDerivAt (fun _ : ℝ => (log 2 + log (PhiN (μ * √Qh))) / μ) 0 χ :=
    hasDerivAt_const χ _
  have h3 : HasDerivAt (fun c : ℝ => α / (2 * μ) * log (1 + 2 * μ / (1 + 2 * c)))
      (-2 * α / ((1 + 2 * χ) * (1 + 2 * χ + 2 * μ))) χ := by
    have ha : HasDerivAt (fun c : ℝ => 1 + 2 * c) 2 χ := by
      simpa using ((hasDerivAt_id χ).const_mul 2).const_add 1
    have hb : HasDerivAt (fun c : ℝ => 1 + 2 * μ / (1 + 2 * c)) (-4 * μ / (1 + 2 * χ) ^ 2) χ := by
      have := ((hasDerivAt_const χ (2 * μ)).fun_div ha h12χ.ne').const_add 1
      rw [show (0 * (1 + 2 * χ) - 2 * μ * 2) / (1 + 2 * χ) ^ 2 = -4 * μ / (1 + 2 * χ) ^ 2 by ring] at this
      exact this
    have hc := (hb.log hratio.ne').const_mul (α / (2 * μ))
    have hval : -2 * α / ((1 + 2 * χ) * (1 + 2 * χ + 2 * μ)) =
        α / (2 * μ) * (-4 * μ / (1 + 2 * χ) ^ 2 / (1 + 2 * μ / (1 + 2 * χ))) := by
      field_simp [hμ.ne', h12χ.ne', h12χμ.ne', hratio.ne']; ring
    rw [hval]; exact hc
  have htot := (h1.fun_add h2).fun_sub h3
  rw [show -Qh / 2 + 0 - -2 * α / ((1 + 2 * χ) * (1 + 2 * χ + 2 * μ)) =
      -Qh / 2 + 2 * α / ((1 + 2 * χ) * (1 + 2 * χ + 2 * μ)) by ring] at htot
  exact htot

private lemma hasDerivAt_F1rsb_mu {α Qh χ μ : ℝ} (hμ : 0 < μ) (h12χ : 0 < 1 + 2 * χ)
    (h12χμ : 0 < 1 + 2 * χ + 2 * μ) :
    HasDerivAt (fun m => F1rsb α Qh χ m)
      ((ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) * √Qh * μ -
          (log 2 + log (PhiN (μ * √Qh)))) / μ ^ 2 -
        (-(α / (2 * μ ^ 2)) * log (1 + 2 * μ / (1 + 2 * χ)) + α / (μ * (1 + 2 * χ + 2 * μ)))) μ := by
  have hratio : 0 < 1 + 2 * μ / (1 + 2 * χ) := by
    rw [show 1 + 2 * μ / (1 + 2 * χ) = (1 + 2 * χ + 2 * μ) / (1 + 2 * χ) by field_simp [h12χ.ne']]
    positivity
  have h1 : HasDerivAt (fun _ : ℝ => -(Qh * χ) / 2) 0 μ := hasDerivAt_const μ _
  have h2 : HasDerivAt (fun m : ℝ => (log 2 + log (PhiN (m * √Qh))) / m)
      ((ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) * √Qh * μ -
          (log 2 + log (PhiN (μ * √Qh)))) / μ ^ 2) μ := by
    have hPhi0 : HasDerivAt (fun m : ℝ => PhiN (m * √Qh))
        (ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) * (1 * √Qh)) μ := by
      simpa [Function.comp_def] using (hasDerivAt_PhiN (μ * √Qh)).comp μ ((hasDerivAt_id μ).mul_const √Qh)
    have hPhi := hPhi0.log (PhiN_pos _).ne'
    have hdiv := (hPhi.const_add (log 2)).fun_div (hasDerivAt_id μ) hμ.ne'
    have hval : (ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) * √Qh * μ -
          (log 2 + log (PhiN (μ * √Qh)))) / μ ^ 2 =
        (ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) * (1 * √Qh) / PhiN (μ * √Qh) * μ -
          (log 2 + log (PhiN (μ * √Qh))) * 1) / μ ^ 2 := by
      field_simp [(PhiN_pos _).ne', hμ.ne']
    rw [hval]; exact hdiv
  have h3 : HasDerivAt (fun m : ℝ => α / (2 * m) * log (1 + 2 * m / (1 + 2 * χ)))
      (-(α / (2 * μ ^ 2)) * log (1 + 2 * μ / (1 + 2 * χ)) + α / (μ * (1 + 2 * χ + 2 * μ))) μ := by
    have ha : HasDerivAt (fun m : ℝ => α / (2 * m)) (-(α / (2 * μ ^ 2))) μ := by
      have hd2 : HasDerivAt (fun m : ℝ => 2 * m) 2 μ := by
        simpa using (hasDerivAt_id μ).const_mul 2
      have := (hasDerivAt_const μ α).fun_div hd2 (by linarith)
      rw [show (0 * (2 * μ) - α * 2) / (2 * μ) ^ 2 = -(α / (2 * μ ^ 2)) by field_simp [hμ.ne']; ring] at this
      exact this
    have hb : HasDerivAt (fun m : ℝ => log (1 + 2 * m / (1 + 2 * χ))) (2 / (1 + 2 * χ + 2 * μ)) μ := by
      have hlin : HasDerivAt (fun m : ℝ => 1 + 2 * m / (1 + 2 * χ)) (2 / (1 + 2 * χ)) μ := by
        simpa using (((hasDerivAt_id μ).const_mul 2).div_const (1 + 2 * χ)).const_add 1
      have hlg := hlin.log hratio.ne'
      rw [show 2 / (1 + 2 * χ) / (1 + 2 * μ / (1 + 2 * χ)) = 2 / (1 + 2 * χ + 2 * μ) by
        field_simp [h12χ.ne', h12χμ.ne']] at hlg
      exact hlg
    have hmul := ha.fun_mul hb
    rw [show -(α / (2 * μ ^ 2)) * log (1 + 2 * μ / (1 + 2 * χ)) + α / (2 * μ) * (2 / (1 + 2 * χ + 2 * μ)) =
        -(α / (2 * μ ^ 2)) * log (1 + 2 * μ / (1 + 2 * χ)) + α / (μ * (1 + 2 * χ + 2 * μ)) by
      field_simp [hμ.ne', h12χμ.ne']] at hmul
    exact hmul
  have htot := (h1.fun_add h2).fun_sub h3
  rw [zero_add] at htot
  exact htot

private lemma prop_cube1rsb_aux {α κ l μ Qh χ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hcrit : HasDerivAt (ellK α) 0 κ) (hl : 0 < l) (hl_def : l = ellK α κ)
    (hμ_def : μ = κ / (2 * l)) (hQh_def : Qh = 4 * α * l ^ 2) (hχ_def : χ = (xk κ - l) / (2 * l)) :
    0 < χ ∧ HasDerivAt (fun Q => F1rsb α Q χ μ) 0 Qh ∧ HasDerivAt (fun c => F1rsb α Qh c μ) 0 χ ∧
      HasDerivAt (fun m => F1rsb α Qh χ m) 0 μ ∧ -F1rsb α Qh χ μ / α = l ^ 2 := by
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα.le
  have hμ : 0 < μ := by rw [hμ_def]; exact div_pos hκ (by linarith)
  have hQh : 0 < Qh := by rw [hQh_def]; positivity
  have hx_pos : 0 < xk κ := xk_pos hκ
  have hx_quad : xk κ ^ 2 + κ * xk κ = 1 := xk_quad κ
  have hcrit_eq : xk κ / (2 * κ) + log (xk κ) / κ ^ 2 -
      (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / (√α * κ) -
        (log 2 + log (PhiN (κ * √α))) / (α * κ) / κ) = 0 :=
    (hasDerivAt_ellK hα hκ).unique hcrit
  have hl_eq : l = xk κ / 2 - log (xk κ) / κ - (log 2 + log (PhiN (κ * √α))) / (α * κ) := by
    rw [hl_def, ellK_eq_simplified hκ]
  have hS_eq : (log 2 + log (PhiN (κ * √α))) / (α * κ) =
      ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / √α - xk κ / 2 - log (xk κ) / κ := by
    have hmul : κ * (xk κ / (2 * κ) + log (xk κ) / κ ^ 2 -
        (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / (√α * κ) -
          (log 2 + log (PhiN (κ * √α))) / (α * κ) / κ)) = 0 := by
      rw [hcrit_eq, mul_zero]
    have h1 : κ * (xk κ / (2 * κ) + log (xk κ) / κ ^ 2 -
        (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / (√α * κ) -
          (log 2 + log (PhiN (κ * √α))) / (α * κ) / κ)) =
        xk κ / 2 + log (xk κ) / κ -
          ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / √α +
          (log 2 + log (PhiN (κ * √α))) / (α * κ) := by
      field_simp [hκ.ne', hsα.ne']; ring
    linarith
  have hl_r : l = xk κ - ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / √α := by
    linarith
  have hr_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) :=
    div_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero) (PhiN_pos _)
  have hχ_eq : χ = ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / (2 * √α * l) := by
    have hdiff : xk κ - l = ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / √α := by linarith
    rw [hχ_def, hdiff]; field_simp [hsα.ne', hl.ne']
  have hχ_pos : 0 < χ := by rw [hχ_eq]; positivity
  have hsqrtQh : √Qh = 2 * √α * l := by
    rw [hQh_def, show 4 * α * l ^ 2 = (2 * √α * l) ^ 2 by ring_nf; rw [hsqα]; ring]
    exact sqrt_sq (by positivity)
  have hμQh : μ * √Qh = κ * √α := by rw [hsqrtQh, hμ_def]; field_simp [hl.ne']
  have h12χ : 1 + 2 * χ = xk κ / l := by rw [hχ_def]; field_simp [hl.ne']; ring
  have h12χ_pos : 0 < 1 + 2 * χ := by rw [h12χ]; positivity
  have h12χμ : 1 + 2 * χ + 2 * μ = (xk κ + κ) / l := by rw [h12χ, hμ_def]; field_simp [hl.ne']
  have h12χμ_pos : 0 < 1 + 2 * χ + 2 * μ := by rw [h12χμ]; positivity
  have hratio : 1 + 2 * μ / (1 + 2 * χ) = 1 / xk κ ^ 2 := by
    rw [h12χ, hμ_def]; field_simp [hl.ne', hx_pos.ne']; linarith [hx_quad]
  have hd_Q : HasDerivAt (fun Q => F1rsb α Q χ μ) 0 Qh := by
    have hd := hasDerivAt_F1rsb_Q (α := α) (χ := χ) hQh hμ
    have h0 : -χ / 2 + ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) / (2 * √Qh) = 0 := by
      rw [hμQh, hχ_eq, hsqrtQh]; field_simp [hsα.ne', hl.ne']; ring
    rwa [h0] at hd
  have hd_χ : HasDerivAt (fun c => F1rsb α Qh c μ) 0 χ := by
    have hd := hasDerivAt_F1rsb_chi (α := α) (Qh := Qh) hμ h12χ_pos h12χμ_pos
    have hprod : (1 + 2 * χ) * (1 + 2 * χ + 2 * μ) = 1 / l ^ 2 := by
      rw [h12χμ, h12χ]; field_simp [hl.ne']; linarith [hx_quad]
    have h0 : -Qh / 2 + 2 * α / ((1 + 2 * χ) * (1 + 2 * χ + 2 * μ)) = 0 := by
      rw [hprod, hQh_def]; field_simp [hl.ne']; ring
    rwa [h0] at hd
  have hd_μ : HasDerivAt (fun m => F1rsb α Qh χ m) 0 μ := by
    have hd := hasDerivAt_F1rsb_mu (α := α) (Qh := Qh) hμ h12χ_pos h12χμ_pos
    have hlog : log (1 + 2 * μ / (1 + 2 * χ)) = -2 * log (xk κ) := by
      rw [hratio, one_div, log_inv, log_pow]; ring
    have hlogPhi : log 2 + log (PhiN (κ * √α)) =
        α * κ * (ProbabilityTheory.gaussianPDFReal 0 1 (κ * √α) / PhiN (κ * √α) / √α -
          xk κ / 2 - log (xk κ) / κ) := by
      rw [← hS_eq]; field_simp [hα.ne', hκ.ne']
    have hterm : α / (μ * (1 + 2 * χ + 2 * μ)) = 2 * α * l ^ 2 * xk κ / κ := by
      have hxκ : xk κ + κ ≠ 0 := by linarith
      rw [h12χμ, hμ_def]; field_simp [hκ.ne', hl.ne', hxκ]; linarith [hx_quad]
    have h0 : (ProbabilityTheory.gaussianPDFReal 0 1 (μ * √Qh) / PhiN (μ * √Qh) * √Qh * μ -
          (log 2 + log (PhiN (μ * √Qh)))) / μ ^ 2 -
        (-(α / (2 * μ ^ 2)) * log (1 + 2 * μ / (1 + 2 * χ)) + α / (μ * (1 + 2 * χ + 2 * μ))) = 0 := by
      rw [hμQh, hlog, hterm, hlogPhi, hsqrtQh, hμ_def]
      field_simp [hκ.ne', hl.ne', hsα.ne']; ring_nf; rw [hsqα]; ring
    rwa [h0] at hd
  have hval : -F1rsb α Qh χ μ / α = l ^ 2 := by
    have hlog : log (1 / xk κ ^ 2) = -2 * log (xk κ) := by rw [one_div, log_inv, log_pow]; ring
    have hlogPhi : log 2 + log (PhiN (κ * √α)) =
        α * κ * ((log 2 + log (PhiN (κ * √α))) / (α * κ)) := by field_simp [hα.ne', hκ.ne']
    have hS2 : 2 * ((log 2 + log (PhiN (κ * √α))) / (α * κ)) + 2 * log (xk κ) / κ = xk κ - 2 * l := by
      linear_combination 2 * hl_eq
    have hF : F1rsb α Qh χ μ =
        α * l * (-(xk κ - l) + (2 * ((log 2 + log (PhiN (κ * √α))) / (α * κ)) + 2 * log (xk κ) / κ)) := by
      rw [F1rsb, hμQh, hratio, hlog, hlogPhi, hQh_def, hχ_def, hμ_def]
      field_simp [hα.ne', hκ.ne', hl.ne']; ring
    rw [hF, hS2]; field_simp [hα.ne']; ring
  exact ⟨hχ_pos, hd_Q, hd_χ, hd_μ, hval⟩

/-- **`prop:cube1rsb`** (the lifted bound is a 1RSB critical point). For a critical point `κ > 0` of `ℓ` with
`ℓ(κ) > 0`, put `x = x_κ`, `μ = κ/(2ℓ)`, `Q̂ = 4αℓ²`, `χ = (x − ℓ)/(2ℓ)`. Then `χ > 0`, `(Q̂,χ,μ)` is a critical
point of `𝓕` in each variable, and `−𝓕(Q̂,χ,μ)/α = ℓ²`. -/
theorem prop_cube1rsb {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hcrit : HasDerivAt (ellK α) 0 κ)
    (hpos : 0 < ellK α κ) :
    let l := ellK α κ
    let μ := κ / (2 * l)
    let Qh := 4 * α * l ^ 2
    let χ := (xk κ - l) / (2 * l)
    0 < χ ∧ HasDerivAt (fun Q => F1rsb α Q χ μ) 0 Qh ∧ HasDerivAt (fun c => F1rsb α Qh c μ) 0 χ ∧
      HasDerivAt (fun m => F1rsb α Qh χ m) 0 μ ∧ -F1rsb α Qh χ μ / α = l ^ 2 :=
  prop_cube1rsb_aux hα hκ hcrit hpos rfl rfl rfl rfl

private lemma PhiN_half : PhiN 0 = 1 / 2 := by
      rw [PhiN_eq_integral]
      have hneg := MeasureTheory.integral_neg_eq_self
        (fun u : ℝ => (Set.Iic (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) u) volume
      have hpre : (fun x : ℝ => (Set.Iic (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (-x)) =
          (Set.Ici 0).indicator (ProbabilityTheory.gaussianPDFReal 0 1) := by
        funext x
        by_cases hx : 0 ≤ x
        · simp [Set.indicator_of_mem (Set.mem_Ici.2 hx), Set.indicator_of_mem (Set.mem_Iic.2 (by linarith : -x ≤ 0)),
            ProbabilityTheory.gaussianPDFReal]
        · have hx' : x < 0 := not_le.1 hx
          simp [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx),
            Set.indicator_of_notMem (show -x ∉ Set.Iic 0 from by simp only [Set.mem_Iic]; linarith)]
      rw [hpre, MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_indicator measurableSet_Iic] at hneg
      have htot := ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := 1) one_ne_zero
      rw [← integral_add_compl measurableSet_Iic (ProbabilityTheory.integrable_gaussianPDFReal 0 1),
        Set.compl_Iic, setIntegral_congr_set Ioi_ae_eq_Ici, ← hneg] at htot
      linarith

private def liftSpeed (α k : ℝ) :=
  xk k - ProbabilityTheory.gaussianPDFReal 0 1 (k * √α) / PhiN (k * √α) / √α

set_option maxHeartbeats 800000 in
private lemma speed_rises {α : ℝ} (ha : 0 < α) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), liftSpeed α 0 < liftSpeed α k := by
  have hp : HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1) 0 0 := by
    have hh := (((((hasDerivAt_id' (0:ℝ)).pow 2).neg).div_const 2).exp).const_mul ((√(2 * π))⁻¹)
    convert hh using 1
    · funext x
      simp [ProbabilityTheory.gaussianPDFReal]
    · norm_num
  have h := (hp.div (hasDerivAt_PhiN 0) (PhiN_pos _).ne')
  have hh := (show HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1 / PhiN) _ ((0:ℝ) * √α) from by
    rw [zero_mul]; exact h).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const (√α))
  have hs := (hasDerivAt_xk (κ := 0)).sub (hh.div_const (√α))
  have hs' : HasDerivAt (liftSpeed α) (-1/2 + 2/π) 0 := by
    convert hs using 1
    · rfl
    rw [PhiN_half]
    norm_num [ProbabilityTheory.gaussianPDFReal, xk, show √(4:ℝ) = 2 by norm_num]
    field_simp
    simp only [Real.sq_sqrt (by positivity : 0 ≤ π), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hpos : 0 < -1/2 + 2/π := by
    field_simp
    linarith [Real.pi_lt_four]
  have hev := (hs'.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds hpos)
  filter_upwards [hev, self_mem_nhdsWithin] with k hk hk0
  simp only [zero_add, smul_eq_mul] at hk
  exact sub_pos.mp (pos_of_mul_pos_right hk (inv_nonneg.mpr (le_of_lt (show 0 < k from hk0))))

private lemma lift_mvt {α k : ℝ} (ha : 0 < α) (hk : 0 < k) :
    ∃ c ∈ Set.Ioo 0 k, liftSpeed α c = ellK α k := by
  let F := fun t => t * xk t / 2 - log (xk t) - (log 2 + log (PhiN (t * √α))) / α
  have eq (t : ℝ) (ht : 0 < t) : F t = t * ellK α t := by
    rw [ellK_eq_simplified ht]; dsimp [F]; field_simp
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (liftSpeed α t) t := by
    have h := (hasDerivAt_id' t).mul (hasDerivAt_ellK ha ht)
    refine HasDerivAt.congr_of_eventuallyEq ?_ (show F =ᶠ[𝓝 t] fun u => u * ellK α u from
      (eventually_mem_set.mpr (Ioi_mem_nhds ht)).mono fun u hu => eq u hu)
    convert h using 1
    rw [ellK_eq_simplified ht]
    unfold liftSpeed
    have : 0 < √α := by positivity
    field_simp
    ring
  have hx : xk 0 = 1 := by norm_num [xk, show √(4:ℝ) = 2 by norm_num]
  have h0 : F 0 = 0 := by
    simp [F, hx, PhiN_half]
  have hc : ContinuousOn F (Set.Icc 0 k) := by
    intro x h
    rcases h.1.eq_or_lt with rfl | ht
    · have h1 := (hasDerivAt_xk (κ := 0)).continuousAt
      have h2 : ContinuousAt (fun x => PhiN (x * √α)) 0 :=
        (hasDerivAt_PhiN (0 * √α)).continuousAt.comp (f := fun x => x * √α) (by fun_prop)
      exact (((continuousAt_id.mul h1).div_const 2 |>.sub (h1.log (by rw [hx]; norm_num))).sub
        ((continuousAt_const.add (h2.log (PhiN_pos _).ne')).div_const α)).continuousWithinAt
    · exact (hd x ht).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F (liftSpeed α) hk hc (fun t ht => hd t ht.1)
  exact ⟨c,hc,by rw [he, eq k hk,h0,sub_zero,sub_zero]; field_simp⟩

private lemma xlift_pos {α : ℝ} (hα : 0 < α) : 0 < xlift α := by
  have hb (t : ℝ) (ht : 0 < t) : ellK α t ≤ xlift α :=
    le_csSup (ellK_bddAbove hα) ⟨t, ht, rfl⟩
  let t := exp (log 2 / α)
  have ht : 0 < t := exp_pos _
  have hx := xk_pos ht
  have hx1 : t * xk t < 1 := by nlinarith [xk_quad t, sq_pos_of_pos hx]
  have hl := Real.log_neg (mul_pos ht hx) hx1
  rw [Real.log_mul ht.ne' hx.ne', show log t = log 2 / α from Real.log_exp _] at hl
  have hp := Real.log_nonpos (PhiN_pos (t * √α)).le (PhiN_le_one _)
  have hl' : log 2 + log (PhiN (t * √α)) < -(α * log (xk t)) := by
    have := (div_lt_iff₀ hα).mp (show log 2 / α < -log (xk t) by linarith)
    linarith
  have hpos : 0 < xlift α := by
    refine lt_of_lt_of_le ?_ (hb t ht)
    rw [ellK_eq_simplified ht]
    have h : (log 2 + log (PhiN (t * √α))) / (α * t) < -log (xk t) / t := by
      field_simp
      linarith
    rw [neg_div] at h
    linarith
  exact hpos

theorem xlift_attained {α : ℝ} (ha : 0 < α) : ∃ k > 0, ellK α k = xlift α := by
  have hb (t : ℝ) (ht : 0 < t) : ellK α t ≤ xlift α :=
    le_csSup (ellK_bddAbove ha) ⟨t, ht, rfl⟩
  have h0 : liftSpeed α 0 < xlift α := by
    obtain ⟨d,hd,h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp (speed_rises ha)
    obtain ⟨c,hc,he⟩ := lift_mvt ha hd
    exact (h hc).trans_le (he.trans_le (hb d hd))
  obtain ⟨_,⟨b,hb0,rfl⟩,hbig⟩ := (lt_csSup_iff (ellK_bddAbove ha)
    (Set.Nonempty.image _ ⟨1, Set.mem_Ioi.mpr one_pos⟩)).mp (max_lt (xlift_pos ha) h0)
  obtain ⟨hpos,hs⟩ := max_lt_iff.mp hbig
  have hc : ContinuousAt (liftSpeed α) 0 := by
    have hc1 : ContinuousAt (fun t : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 (t * √α)) 0 := by
      unfold ProbabilityTheory.gaussianPDFReal
      fun_prop
    have hc2 : ContinuousAt (fun t : ℝ => PhiN (t * √α)) 0 :=
      (hasDerivAt_PhiN (0 * √α)).continuousAt.comp (f := fun x => x * √α) (by fun_prop)
    exact hasDerivAt_xk.continuousAt.sub ((hc1.div hc2 (PhiN_pos _).ne').div_const _)
  obtain ⟨d,hd,hsmall⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    ((hc.continuousWithinAt (s := Set.Ioi 0)).eventually (gt_mem_nhds hs))
  let x := ellK α b / 2
  have hx : 0 < x := half_pos hpos
  let M := (x ^ 2 - 1 - 2 * log x) / 2 / x
  have hb' : 0 < b := hb0
  obtain ⟨k,hk,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (min d b) (max M b)).Nonempty from ⟨b,min_le_right _ _,le_max_right _ _⟩)
    (f := ellK α) (fun u hu => (hasDerivAt_ellK ha (lt_of_lt_of_le (lt_min hd hb') hu.1)).continuousAt.continuousWithinAt)
  have hk0 := lt_of_lt_of_le (lt_min hd hb') hk.1
  refine ⟨k,hk0,le_antisymm (hb k hk0) (csSup_le ⟨_,k,hk0,rfl⟩ ?_)⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht0 : 0 < t := ht
  have hbk : ellK α b ≤ ellK α k := hmax ⟨min_le_right _ _,le_max_right _ _⟩
  by_cases h : t < min d b
  · obtain ⟨c,hh,he⟩ := lift_mvt ha ht0
    rw [← he]
    exact (hsmall (show c ∈ Set.Ioo 0 d from ⟨hh.1, hh.2.trans (lt_min_iff.mp h).1⟩)).le.trans hbk
  by_cases h' : max M b < t
  · have hm := (div_lt_iff₀ hx).mp (show M < t from (max_lt_iff.mp h').1)
    have h1 := xk_minimizes ht0 hx
    have h2 : 1 / 2 ≤ PhiN (t * √α) := by
      rw [← PhiN_half, PhiN, PhiN]
      exact measureReal_mono (Set.Iic_subset_Iic.2 (by positivity)) (measure_ne_top _ _)
    have h3 : 0 ≤ log 2 + log (PhiN (t * √α)) := by
      rw [← Real.log_mul (by norm_num) (PhiN_pos _).ne']
      exact Real.log_nonneg (by linarith)
    refine le_trans ?_ hbk
    rw [ellK]
    refine le_trans (sub_le_self _ (div_nonneg h3 (by positivity))) ?_
    have he : ellK α b = x + x := by unfold x; ring
    rw [he]
    field_simp
    linarith
  exact hmax ⟨le_of_not_gt h, le_of_not_gt h'⟩

/-- An attained supremum automatically has positive lift and zero derivative. -/
theorem cube1rsb_attained {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hatt : ellK α κ = xlift α) :
    0 < xlift α ∧
    let l := xlift α
    let μ := κ / (2 * l)
    let Qh := 4 * α * l ^ 2
    let χ := (xk κ - l) / (2 * l)
    0 < χ ∧ HasDerivAt (fun Q => F1rsb α Q χ μ) 0 Qh ∧ HasDerivAt (fun c => F1rsb α Qh c μ) 0 χ ∧
      HasDerivAt (fun m => F1rsb α Qh χ m) 0 μ ∧ -F1rsb α Qh χ μ / α = l ^ 2 := by
  have hb (t : ℝ) (ht : 0 < t) : ellK α t ≤ xlift α :=
    le_csSup (ellK_bddAbove hα) ⟨t, ht, rfl⟩
  have hm : IsLocalMax (ellK α) κ := by
    filter_upwards [Ioi_mem_nhds hκ] with t ht
    exact (hb t ht).trans_eq hatt.symm
  have hd := hasDerivAt_ellK hα hκ
  have he := hm.hasDerivAt_eq_zero hd
  rw [he] at hd
  have hpos := xlift_pos hα
  rw [← hatt] at hpos ⊢
  exact ⟨hpos, prop_cube1rsb hα hκ hd hpos⟩


theorem cube1rsb_optimum {α : ℝ} (hα : 0 < α) :
    ∃ κ > 0, ellK α κ = xlift α ∧
    0 < xlift α ∧
    let l := xlift α
    let μ := κ / (2 * l)
    let Qh := 4 * α * l ^ 2
    let χ := (xk κ - l) / (2 * l)
    0 < χ ∧ HasDerivAt (fun Q => F1rsb α Q χ μ) 0 Qh ∧ HasDerivAt (fun c => F1rsb α Qh c μ) 0 χ ∧
      HasDerivAt (fun m => F1rsb α Qh χ m) 0 μ ∧ -F1rsb α Qh χ μ / α = l ^ 2 := by
  obtain ⟨k,hk,he⟩ := xlift_attained hα
  exact ⟨k,hk,he,cube1rsb_attained hα hk he⟩

/-- `F₁(s,θ) = inf_{0<r≤s} [I(r) + c((θ − rα)/√(rα))]`, over `r` with `θ > rα` (`c = +∞` otherwise). -/
def F1cube (α s θ : ℝ) : ℝ :=
  sInf ((fun r => Irate α r + cRate ((θ - r * α) / √(r * α))) '' {r | 0 < r ∧ r ≤ s ∧ r * α < θ})

/-- `K(Σ,τ) = sup_{λ∈ℝ²} [−½λᵀΣλ − log P_{g∼N(0,Σ)}(g ≤ τ − Σλ)]`. -/
def Kcube (Sg : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → ℝ) : ℝ :=
  sSup (Set.range fun l : Fin 2 → ℝ =>
    -(1 / 2) * (l ⬝ᵥ (Sg *ᵥ l)) - log ((gaussCov Sg).real {g | ∀ i, g i ≤ τ i - (Sg *ᵥ l) i}))

/-- `M_A = [[S₊, P], [P, S₋]]`. -/
def MA (U W C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![U + W + 2 * C, U - W; U - W, U + W - 2 * C]

/-- `M_D = [[S₊, −P], [−P, S₋]]`. -/
def MD (U W C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![U + W + 2 * C, -(U - W); -(U - W), U + W - 2 * C]

/-- `J = ½[U/a + W/d − 2 − log((UW − C²)/(ad))]`. -/
def Jcube (a d U W C : ℝ) : ℝ := (1 / 2) * (U / a + W / d - 2 - log ((U * W - C ^ 2) / (a * d)))

/-- `F₂(q;s,θ)`: the infimum over `U, W > 0`, `C² < UW`, `S₊, S₋ ≤ s` of
`αJ + aK(αM_A, θ1 − (α/a)(U+C, U−C)) + dK(αM_D, θ1 − (α/d)(C+W, W−C))`, `a = (1+q)/2`, `d = (1−q)/2`.
Points where a threshold is `≤ 0` are left out: there `K = +∞` (and the real supremum in `Kcube` would be `0`). -/
def F2cube (α q s θ : ℝ) : ℝ :=
  let a := (1 + q) / 2
  let d := (1 - q) / 2
  sInf {v | ∃ U W C : ℝ, 0 < U ∧ 0 < W ∧ C ^ 2 < U * W ∧ U + W + 2 * C ≤ s ∧ U + W - 2 * C ≤ s ∧
    (∀ i, 0 < θ - α / a * ![U + C, U - C] i) ∧ (∀ i, 0 < θ - α / d * ![C + W, W - C] i) ∧
    v = α * Jcube a d U W C + a * Kcube (α • MA U W C) (fun i => θ - α / a * ![U + C, U - C] i) +
      d * Kcube (α • MD U W C) (fun i => θ - α / d * ![C + W, W - C] i)}

/-- `I_bin(q) = ((1+q)/2) log(1+q) + ((1−q)/2) log(1−q)`. -/
def Ibin (q : ℝ) : ℝ := (1 + q) / 2 * log (1 + q) + (1 - q) / 2 * log (1 - q)

/-- `E₂(q) = I_bin(q) + F₂(q;s,θ) − 2F₁(s,θ)`. -/
def E2cube (α q s θ : ℝ) : ℝ := Ibin q + F2cube α q s θ - 2 * F1cube α s θ

/- `prop:cubesm` is stated and proved in `Limit/CubeSM.lean`. -/

end GaussianComparison.Limit
