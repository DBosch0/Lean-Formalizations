/-
Paper III, `prop:remclassq` (random codes with invariant landscapes, all regimes).

Route (as in the paper): repeat `prop:remclass` conditionally on `X`, with the quenched tails of `lem:qradial`.
* Properties of `I_q` (`IqProps`): monotone on `(w'₋, 1]` and on `(1, w'₊)`, `→ ∞` at both edges, and
  strictly decreasing on `(w'₋, 1)` where it is positive.
-/
import GaussianComparison.Limit.QRadial
import GaussianComparison.Limit.RemClass
import GaussianComparison.Limit.CubeLM
import GaussianComparison.Limit.HierSupInf

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Properties of `I_q` -/

section IqProps

variable {α : ℝ}

lemma integrable_log_tilt (hα : 1 < α) {r t : ℝ} (hpos : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r)) :
    Integrable (fun w => log (1 + 2 * t * (w - r))) (mpLaw' α) :=
  integrable_mpLaw'_of_continuousOn (by linarith) (ContinuousOn.log (by fun_prop) fun w hw => (hpos w hw).ne')

lemma Tset_low_subset (hα : 1 < α) {r r' : ℝ} (hr' : wm α < r') (hrr : r' ≤ r) (hr1 : r ≤ 1) :
    Tset α r ⊆ Tset α r' := by
  rw [Tset, Tset, if_pos hr1, if_pos (hrr.trans hr1)]
  refine Ico_subset_Ico le_rfl ?_
  have h1 : 0 < r' - wm α := by linarith
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma Tset_high_subset (hα : 1 < α) {r r' : ℝ} (hr1 : 1 < r) (hrr : r ≤ r') (hr' : r' < wp α) :
    Tset α r ⊆ Tset α r' := by
  rw [Tset, Tset, if_neg (not_le.2 hr1), if_neg (not_le.2 (hr1.trans_le hrr))]
  refine Ioc_subset_Ioc ?_ le_rfl
  have h1 : 0 < wp α - r' := by linarith
  exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma Tset_nonempty {r : ℝ} (hr : r ∈ Ioo (wm α) (wp α)) : (Tset α r).Nonempty := by
  unfold Tset
  split_ifs
  · exact ⟨0, le_rfl, by have : 0 < r - wm α := by linarith [hr.1]
                         positivity⟩
  · exact ⟨0, by have : 0 < wp α - r := by linarith [hr.2]
                 have : 0 < 1 / (2 * (wp α - r)) := by positivity
                 linarith, le_rfl⟩

/-- `I_q` is non-increasing on `(w'₋, 1]`. -/
lemma Iq_anti_low (hα : 1 < α) {r r' : ℝ} (hr' : wm α < r') (hrr : r' ≤ r) (hr1 : r ≤ 1) :
    Iq α r ≤ Iq α r' := by
  have hα0 : 0 < α := by linarith
  have hwp := one_lt_wp hα
  have hrI : r ∈ Ioo (wm α) (wp α) := ⟨by linarith, by linarith⟩
  have hr'I : r' ∈ Ioo (wm α) (wp α) := ⟨hr', by linarith⟩
  refine csSup_le ((Tset_nonempty hrI).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht' := Tset_low_subset hα hr' hrr hr1 ht
  refine le_trans ?_ (Lt_le_Iq hα hr'I ht')
  have ht0 : 0 ≤ t := by rw [Tset, if_pos hr1] at ht; exact ht.1
  unfold Lt
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_log_tilt hα (Tset_pos hrI ht))
    (integrable_log_tilt hα (Tset_pos hr'I ht')) ?_) (by norm_num)
  filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
  exact Real.log_le_log (Tset_pos hrI ht w ⟨hw.1.le, hw.2.le⟩) (by nlinarith)

/-- `I_q` is non-decreasing on `(1, w'₊)`. -/
lemma Iq_mono_high (hα : 1 < α) {r r' : ℝ} (hr1 : 1 < r) (hrr : r ≤ r') (hr' : r' < wp α) :
    Iq α r ≤ Iq α r' := by
  have hα0 : 0 < α := by linarith
  have hwm := wm_lt_one hα
  have hrI : r ∈ Ioo (wm α) (wp α) := ⟨by linarith, by linarith⟩
  have hr'I : r' ∈ Ioo (wm α) (wp α) := ⟨by linarith, hr'⟩
  refine csSup_le ((Tset_nonempty hrI).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht' := Tset_high_subset hα hr1 hrr hr' ht
  refine le_trans ?_ (Lt_le_Iq hα hr'I ht')
  have ht0 : t ≤ 0 := by rw [Tset, if_neg (not_le.2 hr1)] at ht; exact ht.2
  unfold Lt
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_log_tilt hα (Tset_pos hrI ht))
    (integrable_log_tilt hα (Tset_pos hr'I ht')) ?_) (by norm_num)
  filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
  exact Real.log_le_log (Tset_pos hrI ht w ⟨hw.1.le, hw.2.le⟩) (by nlinarith)

/-- A lower bound for `L_r(t)` from a lower bound `1/2` of the tilt everywhere and `B` on a set `A`. -/
lemma Lt_ge_of_split (hα : 1 < α) {r t B : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (hB : 1 / 2 ≤ B)
    (h1 : ∀ w ∈ Icc (wm α) (wp α), 1 / 2 ≤ 1 + 2 * t * (w - r))
    (h2 : ∀ w ∈ Icc (wm α) (wp α), w ∈ A → B ≤ 1 + 2 * t * (w - r)) :
    (1 / 2) * (log (1 / 2) + (mpLaw' α).real A * (log B - log (1 / 2))) ≤ Lt α r t := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  have hpos : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r) := fun w hw => by linarith [h1 w hw]
  have hlB : log (1 / 2) ≤ log B := Real.log_le_log (by norm_num) hB
  have hint : Integrable (fun w => log (1 / 2) + A.indicator (fun _ => log B - log (1 / 2)) w) (mpLaw' α) :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have hle := integral_mono_ae hint (integrable_log_tilt hα hpos) (by
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
    have hw' : w ∈ Icc (wm α) (wp α) := ⟨hw.1.le, hw.2.le⟩
    by_cases hwA : w ∈ A
    · rw [Set.indicator_of_mem hwA]
      have := Real.log_le_log (by linarith) (h2 w hw' hwA)
      linarith
    · rw [Set.indicator_of_notMem hwA, add_zero]
      exact Real.log_le_log (by norm_num) (h1 w hw'))
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_const,
    integral_indicator_const _ hA, probReal_univ, one_smul, smul_eq_mul] at hle
  unfold Lt
  have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- `I_q → ∞` at the lower edge. -/
lemma Iq_edge_low (hα : 1 < α) (L : ℝ) : ∃ r0 ∈ Ioo (wm α) 1, L ≤ Iq α r0 := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  have hwm := wm_lt_one hα
  have hwp := one_lt_wp hα
  set c := (1 - wm α) / 2
  have hc : 0 < c := by simp only [c]; linarith
  set A := Ioo (wm α + c) (wp α)
  have hmA : 0 < (mpLaw' α).real A :=
    ENNReal.toReal_pos (mpLaw'_Ioo_pos hα (by simp only [c]; linarith) (by linarith) le_rfl).ne'
      (measure_ne_top _ _)
  set m := (mpLaw' α).real A
  set K := max 0 ((2 * L - log (1 / 2)) / m)
  set d := c / 2 * exp (-K)
  have hd : 0 < d := by positivity
  have hdc : d ≤ c / 2 := by
    have : exp (-K) ≤ 1 := exp_le_one_iff.2 (by simp only [K]; linarith [le_max_left 0 ((2 * L - log (1 / 2)) / m)])
    simp only [d]; nlinarith
  set r := wm α + d
  have hrI : r ∈ Ioo (wm α) 1 := ⟨by simp only [r]; linarith, by simp only [r, c] at hdc ⊢; linarith⟩
  have hrW : r ∈ Ioo (wm α) (wp α) := ⟨hrI.1, by linarith [hrI.2]⟩
  set t := 1 / (4 * d)
  have htT : t ∈ Tset α r := by
    rw [Tset, if_pos hrI.2.le]
    refine ⟨by positivity, ?_⟩
    show 1 / (4 * d) < 1 / (2 * (wm α + d - wm α))
    rw [show wm α + d - wm α = d by ring]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2td : ∀ w, 2 * t * (w - r) = (w - r) / (2 * d) := fun w => by simp only [t]; field_simp; ring
  have hsplit := Lt_ge_of_split hα (r := r) (t := t) (A := A) (B := c / (4 * d)) measurableSet_Ioo
    (by rw [le_div_iff₀ (by positivity)]; linarith)
    (fun w hw => by
      rw [h2td]
      have : -(1 / 2 : ℝ) ≤ (w - r) / (2 * d) := by
        rw [le_div_iff₀ (by positivity)]; simp only [r]; linarith [hw.1]
      linarith)
    (fun w hw hwA => by
      rw [h2td]
      have h1 : c / (4 * d) ≤ (w - r) / (2 * d) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : c / 2 ≤ w - r := by simp only [r]; linarith [hwA.1]
        nlinarith
      have h2 : 0 ≤ (w - r) / (2 * d) := le_trans (by positivity) h1
      linarith)
  refine ⟨r, hrI, le_trans ?_ (hsplit.trans (Lt_le_Iq hα hrW htT))⟩
  -- the constant
  have hB : log (c / (4 * d)) - log (1 / 2) = K := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    have : c / (4 * d) / (1 / 2) = exp K := by
      simp only [d]; rw [Real.exp_neg]; field_simp; ring
    rw [this, Real.log_exp]
  rw [hB]
  have hK : (2 * L - log (1 / 2)) / m ≤ K := le_max_right _ _
  rw [div_le_iff₀ hmA] at hK
  nlinarith

/-- `I_q → ∞` at the upper edge. -/
lemma Iq_edge_high (hα : 1 < α) (L : ℝ) : ∃ r1 ∈ Ioo 1 (wp α), L ≤ Iq α r1 := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  have hwm := wm_lt_one hα
  have hwp := one_lt_wp hα
  set c := (wp α - 1) / 2
  have hc : 0 < c := by simp only [c]; linarith
  set A := Ioo (wm α) (wp α - c)
  have hmA : 0 < (mpLaw' α).real A :=
    ENNReal.toReal_pos (mpLaw'_Ioo_pos hα (by simp only [c]; linarith) le_rfl (by linarith)).ne'
      (measure_ne_top _ _)
  set m := (mpLaw' α).real A
  set K := max 0 ((2 * L - log (1 / 2)) / m)
  set d := c / 2 * exp (-K)
  have hd : 0 < d := by positivity
  have hdc : d ≤ c / 2 := by
    have : exp (-K) ≤ 1 := exp_le_one_iff.2 (by simp only [K]; linarith [le_max_left 0 ((2 * L - log (1 / 2)) / m)])
    simp only [d]; nlinarith
  set r := wp α - d
  have hrI : r ∈ Ioo 1 (wp α) := ⟨by simp only [r, c] at hdc ⊢; linarith, by simp only [r]; linarith⟩
  have hrW : r ∈ Ioo (wm α) (wp α) := ⟨by linarith [hrI.1], hrI.2⟩
  set t := -(1 / (4 * d))
  have htT : t ∈ Tset α r := by
    rw [Tset, if_neg (not_le.2 hrI.1)]
    have h4 : 0 < 1 / (4 * d) := by positivity
    refine ⟨?_, by simp only [t]; linarith⟩
    show -(1 / (2 * (wp α - (wp α - d)))) < -(1 / (4 * d))
    rw [show wp α - (wp α - d) = d by ring]
    exact neg_lt_neg (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have h2td : ∀ w, 2 * t * (w - r) = (r - w) / (2 * d) := fun w => by simp only [t]; field_simp; ring
  have hsplit := Lt_ge_of_split hα (r := r) (t := t) (A := A) (B := c / (4 * d)) measurableSet_Ioo
    (by rw [le_div_iff₀ (by positivity)]; linarith)
    (fun w hw => by
      rw [h2td]
      have : -(1 / 2 : ℝ) ≤ (r - w) / (2 * d) := by
        rw [le_div_iff₀ (by positivity)]; simp only [r]; linarith [hw.2]
      linarith)
    (fun w hw hwA => by
      rw [h2td]
      have h1 : c / (4 * d) ≤ (r - w) / (2 * d) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : c / 2 ≤ r - w := by simp only [r]; linarith [hwA.2]
        nlinarith
      have h2 : 0 ≤ (r - w) / (2 * d) := le_trans (by positivity) h1
      linarith)
  refine ⟨r, hrI, le_trans ?_ (hsplit.trans (Lt_le_Iq hα hrW htT))⟩
  have hB : log (c / (4 * d)) - log (1 / 2) = K := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    have : c / (4 * d) / (1 / 2) = exp K := by
      simp only [d]; rw [Real.exp_neg]; field_simp; ring
    rw [this, Real.log_exp]
  rw [hB]
  have hK : (2 * L - log (1 / 2)) / m ≤ K := le_max_right _ _
  rw [div_le_iff₀ hmA] at hK
  nlinarith

/-- `I_q` is strictly decreasing on `(w'₋, 1)` where it is positive. -/
lemma Iq_strict_low (hα : 1 < α) {r r' : ℝ} (hr' : wm α < r') (hrr : r' < r) (hr1 : r < 1) (hI : 0 < Iq α r) :
    Iq α r < Iq α r' := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  have hwp := one_lt_wp hα
  have hrI : r ∈ Ioo (wm α) (wp α) := ⟨by linarith, by linarith⟩
  have hr'I : r' ∈ Ioo (wm α) (wp α) := ⟨hr', by linarith⟩
  set I := Iq α r
  set b := wp α - r
  have hb : 0 < b := by simp only [b]; linarith
  set t0 := I / (2 * (1 - r))
  have h1r : 0 < 1 - r := by linarith
  have ht0 : 0 < t0 := by simp only [t0]; positivity
  set d := 2 * t0 * (r - r') / (1 + 2 * t0 * b)
  have hrr' : 0 < r - r' := by linarith
  have hd : 0 < d := by simp only [d]; positivity
  set η := min (I / 2) (log (1 + d) / 4)
  have hlogd : 0 < log (1 + d) := Real.log_pos (by linarith)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨t, ht, hLt⟩ := exists_t_near_Iq α r (ε := η) hη (Tset_nonempty hrI)
  have hpos := Tset_pos hrI ht
  have ht' := Tset_low_subset hα hr' hrr.le hr1.le ht
  have hpos' := Tset_pos hr'I ht'
  -- `t ≥ t0`
  have hup := half_integral_log_le (a := wm α) (b := wp α) (t := t) hα le_rfl le_rfl hpos
  have htt0 : t0 ≤ t := by
    have h1 : I - η < t * (1 - r) := lt_of_lt_of_le hLt hup
    have h2 : η ≤ I / 2 := min_le_left _ _
    simp only [t0]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have ht0' : 0 ≤ t := le_trans ht0.le htt0
  -- the pointwise gain
  have hdle : d * (1 + 2 * t * b) ≤ 2 * t * (r - r') := by
    simp only [d]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ r - r' := by linarith
    nlinarith
  have hgain : (1 / 2) * (∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α) + log (1 + d)) ≤ Lt α r' t := by
    unfold Lt
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hc : ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α) + log (1 + d) =
        ∫ w, (log (1 + 2 * t * (w - r)) + log (1 + d)) ∂(mpLaw' α) := by
      rw [integral_add (integrable_log_tilt hα hpos) (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [hc]
    refine integral_mono_ae ((integrable_log_tilt hα hpos).add (integrable_const _))
      (integrable_log_tilt hα hpos') ?_
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
    have hw' : w ∈ Icc (wm α) (wp α) := ⟨hw.1.le, hw.2.le⟩
    have hk := hpos w hw'
    rw [← Real.log_mul hk.ne' (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    have hkb : 1 + 2 * t * (w - r) ≤ 1 + 2 * t * b := by simp only [b]; nlinarith [hw.2]
    have : (1 + 2 * t * (w - r)) * d ≤ (1 + 2 * t * b) * d := mul_le_mul_of_nonneg_right hkb hd.le
    nlinarith
  have hfin := Lt_le_Iq hα hr'I ht'
  have hη4 : η ≤ log (1 + d) / 4 := min_le_right _ _
  have : Lt α r t = (1 / 2) * ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α) := rfl
  linarith

end IqProps

/-! ### Transfer between `Xlaw` and the noise model -/

section Transfer

variable {n p k : ℕ}

/-- The law of `Xc ω` under `gam` is `Xlaw`. -/
lemma map_Xc_gam : (gam n p k).map (Xc (n := n) (p := p) (k := k)) = Xlaw n p := by
  classical
  set T : Matrix (Fin n × Fin p) (Noise n p k) ℝ := Matrix.of fun f e => if e = Sum.inl f then 1 else 0
  have hT : T * Tᵀ = 1 := by
    ext f f'
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases h : f = f'
    · subst h
      rw [Finset.sum_eq_single (Sum.inl f)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : e = Sum.inl f
      · subst h1
        have : (Sum.inl f : Noise n p k) ≠ Sum.inl f' := fun h' => h (Sum.inl_injective h')
        simp [this]
      · simp [h1]
  have hTv : ∀ ω : Noise n p k → ℝ, T *ᵥ ω = fun f => ω (Sum.inl f) := fun ω => by
    funext f
    simp only [T, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp
  have hcont : Continuous (fun g : Noise n p k → ℝ => T *ᵥ g) := by
    refine continuous_pi fun f => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  have hmeas2 : Measurable (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    exact measurable_const.mul (measurable_pi_apply _)
  have hcomp : (Xc (n := n) (p := p) (k := k)) = (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) ∘
      (fun g : Noise n p k → ℝ => T *ᵥ g) := by
    funext ω; simp only [Function.comp, hTv, Xc]
  rw [hcomp, ← Measure.map_map hmeas2 hcont.measurable, gaussV_map_lin T hT, Xlaw]

lemma gam_real_Xc {E : Set (Matrix (Fin n) (Fin p) ℝ)} (hE : MeasurableSet E) :
    (gam n p k).real {ω | Xc ω ∈ E} = (Xlaw n p).real E := by
  have hm : Measurable (Xc (n := n) (p := p) (k := k)) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Xc, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    exact measurable_const.mul (measurable_pi_apply _)
  rw [← map_Xc_gam (k := k), measureReal_def, measureReal_def, Measure.map_apply hm hE]
  rfl

lemma probTo1_Xc {n p : ℕ → ℕ} {E : ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ)} (hE : ∀ j, MeasurableSet (E j))
    (h : ProbTo1 (fun j => Xlaw (n j) (p j)) E) :
    ProbTo1 (fun j => gam (n j) (p j) k) fun j => {ω | Xc ω ∈ E j} := by
  unfold ProbTo1 at *
  simp_rw [gam_real_Xc (hE _)]
  exact h

/-- The joint continuity of `(X, u) ↦ uᵀW'u`. -/
lemma continuous_quadF_joint (α : ℝ) :
    Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × Mat p 1 => quadF (Wprime α q.1) q.2) := by
  simp only [quadF, Wprime, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  fun_prop

lemma measurable_qprob (α : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ => (unitUnif p).real {u | quadF (Wprime α X) u ∈ S}) := by
  haveI := isProbabilityMeasure_unitUnif p
  have hj : MeasurableSet {q : Matrix (Fin n) (Fin p) ℝ × Mat p 1 | quadF (Wprime α q.1) q.2 ∈ S} :=
    (continuous_quadF_joint α).measurable hS
  exact (measurable_measure_prodMk_left (ν := unitUnif p) hj).ennreal_toReal

lemma measurableSet_qle (α c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ | (unitUnif p).real {u | quadF (Wprime α X) u ∈ S} ≤ c} :=
  measurableSet_le (measurable_qprob α hS) measurable_const

lemma measurableSet_qge (α c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ | c ≤ (unitUnif p).real {u | quadF (Wprime α X) u ∈ S}} :=
  measurableSet_le measurable_const (measurable_qprob α hS)

/-- `|XR|² = αp · uᵀW'u` with `u = R/√p`. -/
lemma sqn_mul_eq_quadF {α : ℝ} (hα : α ≠ 0) (hp : 0 < p) (X : Matrix (Fin n) (Fin p) ℝ) (R : Mat p 1) :
    sqn (X * R) = α * p * quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have key : ∀ u : Mat p 1, quadF (Wprime α X) u = α⁻¹ * sqn (X * u) := fun u => by
    have e : uᵀ * (α⁻¹ • (Xᵀ * X)) * u = α⁻¹ • ((X * u)ᵀ * (X * u)) := by
      rw [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    unfold quadF Wprime
    rw [e]
    simp only [Matrix.smul_apply, smul_eq_mul, sqn, frob, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one]
  rw [key, Matrix.mul_smul]
  have hsm : sqn ((√(p : ℝ))⁻¹ • (X * R)) = (p : ℝ)⁻¹ * sqn (X * R) := by
    simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hp0.le]
    rw [← hs]; ring
  rw [hsm]; field_simp

end Transfer

/-! ### The conditional union bound -/

section CondBound

variable {n p M : ℕ} {Cf : ℝ} {ν : Measure (Mat n 1 → ℝ)}

/-- **Lower tail of `V₁` given `X`.** If `a(X) = P(Φ(XR) ≤ xn | X) ≤ A` on `G`, then `P(V₁ ≤ xn) ≤ MA + P(Gᶜ)`. -/
lemma v1_le_good (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (hν : InvLaw n 1 one1 Cf ν) (x A : ℝ) (hA : 0 ≤ A)
    (G : Set (Noise n p 1 → ℝ)) (hG : ∀ ω ∈ G, ∫ R, rotPsi ν (x * n) (Xc ω * R) ∂shellUnif p ≤ A) :
    (RotModel.μ (M := M) (shellUnif p) ν).real {y | RotModel.v1 hM y ≤ x * n} ≤
      M * A + (gam n p 1).real Gᶜ := by
  have := isProbabilityMeasure_shellUnif p
  have := hν.prob
  have : IsProbabilityMeasure (RotModel.μ (M := M) (shellUnif p) ν) := by unfold RotModel.μ; infer_instance
  obtain ⟨htail, hg_int, ha01⟩ := tail_v1_eq (p := p) hn hM hν (x * n)
  set a : (Noise n p 1 → ℝ) → ℝ := fun ω => ∫ R, rotPsi ν (x * n) (Xc ω * R) ∂shellUnif p with ha_def
  have ha_int : Integrable a (gam n p 1) := hg_int.integral_prod_left
  have hpow_int : Integrable (fun ω => (1 - a ω) ^ M) (gam n p 1) := by
    refine Integrable.of_bound ((continuous_pow M).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub ha_int.1)) 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [(ha01 ω).2]) _)]
    exact pow_le_one₀ (by linarith [(ha01 ω).2]) (by linarith [(ha01 ω).1])
  rw [prob_le_eq_one_sub (v1_integrable hn hp hM hν).aemeasurable, htail]
  have e : 1 - ∫ ω, (1 - a ω) ^ M ∂(gam n p 1) = ∫ ω, (1 - (1 - a ω) ^ M) ∂(gam n p 1) := by
    rw [integral_sub (integrable_const 1) hpow_int, integral_const, probReal_univ, one_smul]
  rw [e]
  refine integral_le_of_good (by positivity) (fun ω => ?_) (fun ω => ?_) fun ω hω => ?_
  · have := pow_le_one₀ (n := M) (by linarith [(ha01 ω).2]) (by linarith [(ha01 ω).1] : 1 - a ω ≤ 1)
    linarith
  · have := pow_nonneg (n := M) (by linarith [(ha01 ω).2] : 0 ≤ 1 - a ω)
    linarith
  · refine (one_sub_pow_le_mul (ha01 ω).1 (ha01 ω).2 M).trans ?_
    exact mul_le_mul_of_nonneg_left (hG ω hω) (Nat.cast_nonneg _)

/-- Pass from `R` on the shell to `u = R/√p` on the sphere. -/
lemma integral_rotPsi_le (hn : 0 < n) (hp : 0 < p) (hν : InvLaw n 1 one1 Cf ν) (α x : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {F : ℝ → ℝ} (hFm : Measurable F) (hFb : ∃ C, ∀ s, |F s| ≤ C)
    (hF : ∀ R : Mat p 1, psiN ν x (sqn (X * R) / n) ≤ F (quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R))) :
    ∫ R, rotPsi ν (x * n) (X * R) ∂shellUnif p ≤ ∫ u, F (quadF (Wprime α X) u) ∂unitUnif p := by
  have := isProbabilityMeasure_shellUnif p
  have := hν.prob
  obtain ⟨C, hC⟩ := hFb
  have hq : Measurable (quadF (Wprime α X)) := (continuous_quadF _).measurable
  have hY : Measurable (fun R : Mat p 1 => X * R) := (continuous_const.matrix_mul continuous_id).measurable
  have hFq : Measurable (fun u => F (quadF (Wprime α X) u)) := hFm.comp hq
  have hmap : ∫ u, F (quadF (Wprime α X) u) ∂unitUnif p =
      ∫ R, F (quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R)) ∂shellUnif p := by
    unfold unitUnif
    exact integral_map (measurable_smul_mat _).aemeasurable hFq.aestronglyMeasurable
  rw [hmap]
  have hi1 : Integrable (fun R => rotPsi ν (x * n) (X * R)) (shellUnif p) := by
    refine Integrable.of_bound (rotPsi_aemeasurable hn hν hY _).aestronglyMeasurable 1 (ae_of_all _ fun R => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rotPsi_nonneg _ _)]; exact rotPsi_le_one _ _
  have hi2 : Integrable (fun R : Mat p 1 => F (quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R))) (shellUnif p) := by
    refine Integrable.of_bound (hFq.comp (measurable_smul_mat _)).aestronglyMeasurable C
      (ae_of_all _ fun R => ?_)
    rw [Real.norm_eq_abs]; exact hC _
  refine integral_mono hi1 hi2 fun R => ?_
  rw [rotPsi_eq_psiN hn hν]; exact hF R

/-- The integral of a covering function of the quadratic form. -/
lemma integral_cover_q {μ : Measure (Mat p 1)} [IsProbabilityMeasure μ] {q : Mat p 1 → ℝ} (hq : Measurable q)
    {K : ℕ} (a b c : Fin K → ℝ) (r0 r1 : ℝ) :
    ∫ u, ((∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) (q u)) + (Iic r0).indicator (fun _ => (1 : ℝ)) (q u) +
        (Ici r1).indicator (fun _ => (1 : ℝ)) (q u)) ∂μ =
      (∑ k, c k * μ.real {u | q u ∈ Icc (a k) (b k)}) + μ.real {u | q u ∈ Iic r0} + μ.real {u | q u ∈ Ici r1} := by
  have hind : ∀ (S : Set ℝ) (hS : MeasurableSet S) (c : ℝ),
      Integrable (fun u => S.indicator (fun _ => c) (q u)) μ ∧
      ∫ u, S.indicator (fun _ => c) (q u) ∂μ = c * μ.real {u | q u ∈ S} := by
    intro S hS c
    have heq : (fun u => S.indicator (fun _ => c) (q u)) = (q ⁻¹' S).indicator (fun _ => c) := by funext u; rfl
    have hm : MeasurableSet (q ⁻¹' S) := hq hS
    rw [heq]
    refine ⟨(integrable_const c).indicator hm, ?_⟩
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]; rfl
  set F1 : Mat p 1 → ℝ := fun u => ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) (q u)
  set F2 : Mat p 1 → ℝ := fun u => (Iic r0).indicator (fun _ => (1 : ℝ)) (q u)
  set F3 : Mat p 1 → ℝ := fun u => (Ici r1).indicator (fun _ => (1 : ℝ)) (q u)
  have hF1 : Integrable F1 μ := integrable_finsetSum _ fun k _ => (hind _ measurableSet_Icc _).1
  have hF2 : Integrable F2 μ := (hind _ measurableSet_Iic _).1
  have hF3 : Integrable F3 μ := (hind _ measurableSet_Ici _).1
  change ∫ u, (F1 u + F2 u + F3 u) ∂μ = _
  rw [integral_add (f := fun u => F1 u + F2 u) (hF1.add hF2) hF3, integral_add hF1 hF2]
  simp only [F1, F2, F3]
  rw [integral_finsetSum _ fun k _ => (hind _ measurableSet_Icc _).1, (hind _ measurableSet_Iic _).2,
    (hind _ measurableSet_Ici _).2, one_mul, one_mul]
  congr 2
  exact Finset.sum_congr rfl fun k _ => (hind _ measurableSet_Icc _).2

/-- The grid point `g_k = ρ₀ + k h`, `h = (ρ_K − ρ₀)/K`. -/
def gpt (ρ0 ρK : ℝ) (K : ℕ) (k : ℝ) : ℝ := ρ0 + k * ((ρK - ρ0) / K)

/-- The witness of cell `k`: `1` clamped to `[g_k, g_{k+1}]`. -/
def gwit (ρ0 ρK : ℝ) (K : ℕ) (k : ℝ) : ℝ := min (gpt ρ0 ρK K (k + 1)) (max (gpt ρ0 ρK K k) 1)

/-- **The conditional probability given `X`, on a grid.** -/
lemma cond_a_le (hn : 0 < n) (hp : 0 < p) (hν : InvLaw n 1 one1 Cf ν) {α x x' ρ0 ρK : ℝ} (hα : 0 < α)
    (hρ0 : 0 ≤ ρ0) (hρ : ρ0 < ρK) {K : ℕ} (hK : 0 < K) (X : Matrix (Fin n) (Fin p) ℝ)
    (hgeo : ∀ k : Fin K, ∀ q ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1)),
      |√(α * p / n * q) - √(gwit ρ0 ρK K k)| ≤ x' - x) :
    ∫ R, rotPsi ν (x * n) (X * R) ∂shellUnif p ≤
      (∑ k : Fin K, psiN ν x' (gwit ρ0 ρK K k) *
        (unitUnif p).real {u | quadF (Wprime α X) u ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1))}) +
      (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic ρ0} +
      (unitUnif p).real {u | quadF (Wprime α X) u ∈ Ici ρK} := by
  have := hν.prob
  haveI := isProbabilityMeasure_unitUnif p
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set a : Fin K → ℝ := fun k => gpt ρ0 ρK K k
  set b : Fin K → ℝ := fun k => gpt ρ0 ρK K (k + 1)
  set c : Fin K → ℝ := fun k => psiN ν x' (gwit ρ0 ρK K k)
  set F : ℝ → ℝ := fun q => (∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) q) +
    (Iic ρ0).indicator (fun _ => (1 : ℝ)) q + (Ici ρK).indicator (fun _ => (1 : ℝ)) q
  have hFm : Measurable F := by
    have h1 : Measurable fun q : ℝ => ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) q :=
      Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Icc
    have h2 : Measurable fun q : ℝ => (Iic ρ0).indicator (fun _ => (1 : ℝ)) q :=
      measurable_const.indicator measurableSet_Iic
    have h3 : Measurable fun q : ℝ => (Ici ρK).indicator (fun _ => (1 : ℝ)) q :=
      measurable_const.indicator measurableSet_Ici
    exact (h1.add h2).add h3
  have hc01 : ∀ k, 0 ≤ c k ∧ c k ≤ 1 := fun k => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hind01 : ∀ (S : Set ℝ) (d q : ℝ), 0 ≤ d → d ≤ 1 → 0 ≤ S.indicator (fun _ => d) q ∧
      S.indicator (fun _ => d) q ≤ 1 := by
    intro S d q h0 h1
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq]; exact ⟨h0, h1⟩
    · rw [Set.indicator_of_notMem hq]; exact ⟨le_rfl, zero_le_one⟩
  have hFb : ∃ C, ∀ q, |F q| ≤ C := by
    refine ⟨K + 2, fun q => ?_⟩
    have h1 : 0 ≤ ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) q :=
      Finset.sum_nonneg fun k _ => (hind01 _ _ q (hc01 k).1 (hc01 k).2).1
    have h2 : ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) q ≤ K := by
      calc _ ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hind01 _ _ q (hc01 k).1 (hc01 k).2).2
        _ = K := by simp
    have h3 := hind01 (Iic ρ0) 1 q zero_le_one le_rfl
    have h4 := hind01 (Ici ρK) 1 q zero_le_one le_rfl
    rw [abs_of_nonneg (by simp only [F]; linarith [h3.1, h4.1])]
    simp only [F]; linarith [h3.2, h4.2]
  have hF : ∀ R : Mat p 1, psiN ν x (sqn (X * R) / n) ≤ F (quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R)) := by
    intro R
    set q := quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R)
    have hs : sqn (X * R) / n = α * p / n * q := by
      rw [sqn_mul_eq_quadF hα.ne' hp]; ring
    have hS0 : 0 ≤ ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) q :=
      Finset.sum_nonneg fun k _ => (hind01 _ _ q (hc01 k).1 (hc01 k).2).1
    have h3 := hind01 (Iic ρ0) 1 q zero_le_one le_rfl
    have h4 := hind01 (Ici ρK) 1 q zero_le_one le_rfl
    have hψ1 : psiN ν x (sqn (X * R) / n) ≤ 1 := measureReal_le_one
    by_cases hlo : q ≤ ρ0
    · have : (Iic ρ0).indicator (fun _ => (1 : ℝ)) q = 1 := Set.indicator_of_mem hlo _
      simp only [F]; linarith
    by_cases hhi : ρK ≤ q
    · have : (Ici ρK).indicator (fun _ => (1 : ℝ)) q = 1 := Set.indicator_of_mem hhi _
      simp only [F]; linarith
    push Not at hlo hhi
    obtain ⟨k, hk1, hk2⟩ := grid_cover hρ hK hlo.le hhi.le
    have hqk : q ∈ Icc (a k) (b k) := by
      simp only [a, b, gpt]; push_cast; exact ⟨hk1, by linarith⟩
    have hterm : c k ≤ ∑ k, (Icc (a k) (b k)).indicator (fun _ => c k) q := by
      have := Finset.single_le_sum (f := fun k => (Icc (a k) (b k)).indicator (fun _ => c k) q)
        (fun k _ => (hind01 _ _ q (hc01 k).1 (hc01 k).2).1) (Finset.mem_univ k)
      simp only [Set.indicator_of_mem hqk] at this
      exact this
    have hq0 : 0 ≤ q := by linarith
    have hs0 : 0 ≤ α * p / n * q := by positivity
    have hw0 : 0 ≤ gwit ρ0 ρK K k := by
      simp only [gwit]
      refine le_min ?_ (le_trans zero_le_one (le_max_right _ _))
      have := hqk.2; simp only [b] at this; linarith
    have hgk := hgeo k q hqk
    have hlip := psiN_lip hn hν x' hs0 hw0 (ν := ν)
    have hmono := psiN_mono (ν := ν) x (x' - |√(α * p / n * q) - √(gwit ρ0 ρK K k)|) (α * p / n * q)
      (by linarith) hn0.le
    rw [hs]
    have : psiN ν x (α * p / n * q) ≤ c k := hmono.trans hlip
    simp only [F]; linarith [h3.1, h4.1]
  refine (integral_rotPsi_le hn hp hν α x X hFm hFb hF).trans (le_of_eq ?_)
  exact integral_cover_q (continuous_quadF _).measurable a b c ρ0 ρK

end CondBound

/-! ### `prop:remclassq`: the lower tail of `V₁` -/

section LowerQ

lemma probTo0_compl {n p : ℕ → ℕ} {E : ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ)}
    (hE : ∀ j, MeasurableSet (E j)) (h : ProbTo1 (fun j => Xlaw (n j) (p j)) E) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => (E j)ᶜ := by
  unfold ProbTo0 ProbTo1 at *
  have : ∀ j, (Xlaw (n j) (p j)).real (E j)ᶜ = 1 - (Xlaw (n j) (p j)).real (E j) := fun j => by
    rw [measureReal_compl (hE j), probReal_univ]
  simp_rw [this]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- The tail bound for one cell `[a, b]` of the grid, at the witness `min b (max a 1)`. -/
lemma qcell_event {α a b ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hab : a ≤ b)
    (ha : wm α < a) (hb : b < wp α) (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Icc a b} ≤
        exp (-(p j) * (Iq α (min b (max a 1)) - ε))} := by
  by_cases hb1 : b ≤ 1
  · have hw : min b (max a 1) = b := min_eq_left (le_trans hb1 (le_max_right _ _))
    rw [hw]
    refine probTo1_mono' (fun j X hX => ?_) (qradial_a_low hα hs ⟨by linarith, hb⟩ hb1 hε)
    haveI := isProbabilityMeasure_unitUnif (p j)
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hX
    intro u hu; exact hu.2
  by_cases ha1 : 1 ≤ a
  · have hw : min b (max a 1) = a := by rw [max_eq_left ha1]; exact min_eq_right hab
    rw [hw]
    refine probTo1_mono' (fun j X hX => ?_) (qradial_a_high hα hs ⟨ha, by linarith⟩ ha1 hε)
    haveI := isProbabilityMeasure_unitUnif (p j)
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hX
    intro u hu; exact hu.1
  push Not at hb1 ha1
  have hw : min b (max a 1) = 1 := by rw [max_eq_right ha1.le]; exact min_eq_right hb1.le
  rw [hw]
  unfold ProbTo1
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
  haveI := isProbabilityMeasure_unitUnif (p j)
  have hall : {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Icc a b} ≤
      exp (-(p j) * (Iq α 1 - ε))} = Set.univ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine le_trans measureReal_le_one (one_le_exp ?_)
    have := Iq_one_le hα
    have hp : (0 : ℝ) ≤ p j := by positivity
    nlinarith
  beta_reduce
  rw [hall, probReal_univ]

lemma gpt_succ (ρ0 ρK : ℝ) (K : ℕ) (k : ℝ) : gpt ρ0 ρK K (k + 1) = gpt ρ0 ρK K k + (ρK - ρ0) / K := by
  simp only [gpt]; ring

lemma gwit_mem (ρ0 ρK : ℝ) (K : ℕ) (k : ℝ) (hK : 0 < K) (hρ : ρ0 ≤ ρK) :
    gwit ρ0 ρK K k ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1)) := by
  have hh : 0 ≤ (ρK - ρ0) / K := div_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [gpt_succ]
  simp only [gwit, gpt_succ]
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

lemma gpt_range (ρ0 ρK : ℝ) {K : ℕ} (hK : 0 < K) (hρ : ρ0 ≤ ρK) {k : ℝ} (hk0 : 0 ≤ k) (hkK : k ≤ K) :
    ρ0 ≤ gpt ρ0 ρK K k ∧ gpt ρ0 ρK K k ≤ ρK := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hh : 0 ≤ (ρK - ρ0) / K := div_nonneg (by linarith) hK0.le
  simp only [gpt]
  refine ⟨by nlinarith, ?_⟩
  have : k * ((ρK - ρ0) / K) ≤ K * ((ρK - ρ0) / K) := mul_le_mul_of_nonneg_right hkK hh
  have e : (K : ℝ) * ((ρK - ρ0) / K) = ρK - ρ0 := by field_simp
  linarith

/-- The geometric condition of `cond_a_le`. -/
lemma grid_geo {ρ0 ρK δ c : ℝ} {K : ℕ} (hK : 0 < K) (hρ0 : 0 < ρ0) (hρ : ρ0 ≤ ρK) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hh : (ρK - ρ0) / K ≤ δ ^ 2) (hcK : |c - 1| * ρK ≤ δ ^ 2) :
    ∀ k : Fin K, ∀ q ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1)), |√(c * q) - √(gwit ρ0 ρK K k)| ≤ 2 * δ := by
  intro k q hq
  have hk1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
  have r1 := gpt_range ρ0 ρK hK hρ (k := (k : ℕ)) (Nat.cast_nonneg _) (by linarith)
  have r2 := gpt_range ρ0 ρK hK hρ (k := (k : ℕ) + 1) (by positivity) hk1
  have hw := gwit_mem ρ0 ρK K (k : ℕ) hK hρ
  have hq0 : 0 ≤ q := by linarith [hq.1, r1.1]
  have hw0 : 0 ≤ gwit ρ0 ρK K k := by linarith [hw.1, r1.1]
  have hqK : q ≤ ρK := le_trans hq.2 r2.2
  have hsucc := gpt_succ ρ0 ρK K (k : ℕ)
  have h1 : |√(c * q) - √q| ≤ δ := by
    refine (abs_sqrt_sub_sqrt_le (by positivity) hq0).trans ?_
    rw [show c * q - q = (c - 1) * q by ring, abs_mul, abs_of_nonneg hq0]
    calc √(|c - 1| * q) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_left hqK (abs_nonneg _)) hcK)
      _ = δ := Real.sqrt_sq hδ
  have h2 : |√q - √(gwit ρ0 ρK K k)| ≤ δ := by
    refine (abs_sqrt_sub_sqrt_le hq0 hw0).trans ?_
    have : |q - gwit ρ0 ρK K k| ≤ (ρK - ρ0) / K := by
      rw [abs_le]; constructor <;> linarith [hq.1, hq.2, hw.1, hw.2]
    calc √|q - gwit ρ0 ρK K k| ≤ √(δ ^ 2) := Real.sqrt_le_sqrt (this.trans hh)
      _ = δ := Real.sqrt_sq hδ
  calc |√(c * q) - √(gwit ρ0 ρK K k)| = |(√(c * q) - √q) + (√q - √(gwit ρ0 ρK K k))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * δ := by linarith

/-- On the good event, `a(X) ≤ (K + 2) e^{−p(m − ε)}`. -/
lemma a_bound_good {n p : ℕ} {Cf : ℝ} {ν : Measure (Mat n 1 → ℝ)} (hn : 0 < n) (hp : 0 < p)
    (hν : InvLaw n 1 one1 Cf ν) {α x x' ρ0 ρK L m ε : ℝ} (hα : 0 < α) (hρ0 : 0 < ρ0) (hρ : ρ0 < ρK) {K : ℕ}
    (hK : 0 < K) (hmL : m ≤ L) (hm0 : m ≤ Iq α ρ0) (hmK : m ≤ Iq α ρK)
    (hh : (ρK - ρ0) / K ≤ ((x' - x) / 2) ^ 2) (hxx : x ≤ x')
    (hcK : |α * p / n - 1| * ρK ≤ ((x' - x) / 2) ^ 2)
    (hψ : ∀ k : Fin K, psiN ν x' (gwit ρ0 ρK K k) ≤ exp (-(p : ℝ) * (L - Iq α (gwit ρ0 ρK K k))))
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hcell : ∀ k : Fin K, (unitUnif p).real {u | quadF (Wprime α X) u ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1))} ≤
      exp (-(p : ℝ) * (Iq α (gwit ρ0 ρK K k) - ε)))
    (hlo : (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic ρ0} ≤ exp (-(p : ℝ) * (Iq α ρ0 - ε)))
    (hhi : (unitUnif p).real {u | quadF (Wprime α X) u ∈ Ici ρK} ≤ exp (-(p : ℝ) * (Iq α ρK - ε))) :
    ∫ R, rotPsi ν (x * n) (X * R) ∂shellUnif p ≤ (K + 2) * exp (-(p : ℝ) * (m - ε)) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hδ : 0 ≤ (x' - x) / 2 := by linarith
  have hgeo := grid_geo hK hρ0 hρ.le hδ (by positivity) hh hcK
  have hgeo' : ∀ k : Fin K, ∀ q ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1)),
      |√(α * p / n * q) - √(gwit ρ0 ρK K k)| ≤ x' - x := fun k q hq => by
    have := hgeo k q hq; linarith
  refine (cond_a_le hn hp hν hα hρ0.le hρ hK X hgeo').trans ?_
  have hE : exp (-(p : ℝ) * (L - ε)) ≤ exp (-(p : ℝ) * (m - ε)) := exp_le_exp.2 (by nlinarith)
  have hterm : ∀ k : Fin K, psiN ν x' (gwit ρ0 ρK K k) *
      (unitUnif p).real {u | quadF (Wprime α X) u ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1))} ≤
      exp (-(p : ℝ) * (m - ε)) := fun k => by
    calc _ ≤ exp (-(p : ℝ) * (L - Iq α (gwit ρ0 ρK K k))) * exp (-(p : ℝ) * (Iq α (gwit ρ0 ρK K k) - ε)) :=
          mul_le_mul (hψ k) (hcell k) measureReal_nonneg (exp_pos _).le
      _ = exp (-(p : ℝ) * (L - ε)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := hE
  have hsum : ∑ k : Fin K, psiN ν x' (gwit ρ0 ρK K k) *
      (unitUnif p).real {u | quadF (Wprime α X) u ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1))} ≤
      K * exp (-(p : ℝ) * (m - ε)) := by
    calc _ ≤ ∑ _k : Fin K, exp (-(p : ℝ) * (m - ε)) := Finset.sum_le_sum fun k _ => hterm k
      _ = _ := by simp
  have h1 : exp (-(p : ℝ) * (Iq α ρ0 - ε)) ≤ exp (-(p : ℝ) * (m - ε)) := exp_le_exp.2 (by nlinarith)
  have h2 : exp (-(p : ℝ) * (Iq α ρK - ε)) ≤ exp (-(p : ℝ) * (m - ε)) := exp_le_exp.2 (by nlinarith)
  linarith

lemma scale_tendsto {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) :
    Tendsto (fun j => α * p j / n j) atTop (𝓝 1) := by
  have h := hs.ratio
  have : Tendsto (fun j => α / ((n j : ℝ) / p j)) atTop (𝓝 (α / α)) := tendsto_const_nhds.div h hα.ne'
  rw [div_self hα.ne'] at this
  refine this.congr fun j => ?_
  have := (hs.pos j).2
  have hp0 : (p j : ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 1000000 in
/-- **`prop:remclassq`, lower tail of `V₁`**, given a level `L > γ` below `Λ_q⁻(x')` with `x' > x`. -/
lemma remclassq_lower {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}
    (h : RemClass α γ Cf n p ν) {x x' L : ℝ} (hxx : x < x') (hγL : γ < L)
    (hL : (L : EReal) < LamQm α p ν x') :
    ProbTo0 (remμ γ n p ν) fun j => {y | RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ) ≤ x} := by
  have hα1 := h.hα
  have hα0 : 0 < α := by linarith
  have hs := h.sizes
  have hγ := h.hγ
  set m := min L (γ + 1)
  have hmγ : γ < m := lt_min hγL (by linarith)
  set ε := (m - γ) / 3
  have hε : 0 < ε := by simp only [ε]; linarith
  set δ := (x' - x) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨ρ0, hρ0, hI0⟩ := Iq_edge_low hα1 (γ + 1)
  obtain ⟨ρK, hρK, hIK⟩ := Iq_edge_high hα1 (γ + 1)
  have hwm0 := wm_pos hα1
  have hρ : ρ0 < ρK := by linarith [hρ0.2, hρK.1]
  have hρ00 : 0 < ρ0 := lt_trans hwm0 hρ0.1
  set K : ℕ := ⌈(ρK - ρ0) / δ ^ 2⌉₊ + 1
  have hK : 0 < K := Nat.succ_pos _
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hh : (ρK - ρ0) / K ≤ δ ^ 2 := by
    have h1 : (ρK - ρ0) / δ ^ 2 ≤ K := by
      have := Nat.le_ceil ((ρK - ρ0) / δ ^ 2)
      simp only [K]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hK0]; linarith
  have hm0 : m ≤ Iq α ρ0 := le_trans (min_le_right _ _) hI0
  have hmK : m ≤ Iq α ρK := le_trans (min_le_right _ _) hIK
  -- the witnesses lie in the bulk
  have hwI : ∀ k : Fin K, gwit ρ0 ρK K k ∈ Ioo (wm α) (wp α) := fun k => by
    have hk1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
    have r1 := gpt_range ρ0 ρK hK hρ.le (k := (k : ℕ)) (Nat.cast_nonneg _) (by linarith)
    have r2 := gpt_range ρ0 ρK hK hρ.le (k := (k : ℕ) + 1) (by positivity) hk1
    have hw := gwit_mem ρ0 ρK K (k : ℕ) hK hρ.le
    exact ⟨by linarith [hρ0.1, hw.1, r1.1], by linarith [hρK.2, hw.2, r2.2]⟩
  -- the angular bounds
  have hJ : ∀ k : Fin K, ∀ᶠ j in atTop,
      psiN (ν j) x' (gwit ρ0 ρK K k) ≤ exp (-(p j : ℝ) * (L - Iq α (gwit ρ0 ρK K k))) := fun k => by
    have h1 : LamQm α p ν x' ≤ ((Iq α (gwit ρ0 ρK K k) : ℝ) : EReal) + Jm p ν x' (gwit ρ0 ρK K k) :=
      iInf₂_le (gwit ρ0 ρK K k) (hwI k)
    exact psi_le_of_lt_Jm hs.tend (ereal_sub_lt_of_coe_add (lt_of_lt_of_le hL h1))
  have hJall := Filter.eventually_all.2 hJ
  -- the scale
  have hc : ∀ᶠ j in atTop, |α * p j / n j - 1| * ρK ≤ δ ^ 2 := by
    have hlim := scale_tendsto hα0 hs
    have hρK0 : 0 < ρK := by linarith
    have hpos : 0 < δ ^ 2 / ρK := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hlim _ hpos] with j hj
    rw [Real.dist_eq] at hj
    rw [lt_div_iff₀ hρK0] at hj; linarith
  -- the events
  set Ec : Fin K → ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ) := fun k j => {X |
    (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Icc (gpt ρ0 ρK K k) (gpt ρ0 ρK K (k + 1))} ≤
      exp (-(p j : ℝ) * (Iq α (gwit ρ0 ρK K k) - ε))}
  set Elo : ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ) := fun j => {X |
    (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Iic ρ0} ≤ exp (-(p j : ℝ) * (Iq α ρ0 - ε))}
  set Ehi : ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ) := fun j => {X |
    (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Ici ρK} ≤ exp (-(p j : ℝ) * (Iq α ρK - ε))}
  have hEcm : ∀ k j, MeasurableSet (Ec k j) := fun k j => measurableSet_qle α _ measurableSet_Icc
  have hElom : ∀ j, MeasurableSet (Elo j) := fun j => measurableSet_qle α _ measurableSet_Iic
  have hEhim : ∀ j, MeasurableSet (Ehi j) := fun j => measurableSet_qle α _ measurableSet_Ici
  have hEc : ∀ k, ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => (Ec k j)ᶜ := fun k => by
    have hk1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
    have r1 := gpt_range ρ0 ρK hK hρ.le (k := (k : ℕ)) (Nat.cast_nonneg _) (by linarith)
    have r2 := gpt_range ρ0 ρK hK hρ.le (k := (k : ℕ) + 1) (by positivity) hk1
    have hab : gpt ρ0 ρK K k ≤ gpt ρ0 ρK K (k + 1) := by
      rw [gpt_succ]; have : 0 ≤ (ρK - ρ0) / K := by positivity
      linarith
    refine probTo0_compl (hEcm k) ?_
    exact qcell_event hα1 hs hab (by linarith [hρ0.1, r1.1]) (by linarith [hρK.2, r2.2]) hε
  have hElo : ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => (Elo j)ᶜ :=
    probTo0_compl hElom (qradial_a_low hα1 hs ⟨hρ0.1, by linarith [hρ0.2, one_lt_wp hα1]⟩ hρ0.2.le hε)
  have hEhi : ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => (Ehi j)ᶜ :=
    probTo0_compl hEhim (qradial_a_high hα1 hs ⟨by linarith [hρK.1, wm_lt_one hα1], hρK.2⟩ hρK.1.le hε)
  set Bad : ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ) := fun j =>
    (Elo j)ᶜ ∪ (Ehi j)ᶜ ∪ ⋃ k ∈ (Finset.univ : Finset (Fin K)), (Ec k j)ᶜ
  have hBad : ProbTo0 (fun j => Xlaw (n j) (p j)) Bad :=
    probTo0_union (probTo0_union hElo hEhi) (probTo0_finset Finset.univ fun k _ => hEc k)
  have hBadm : ∀ j, MeasurableSet (Bad j) := fun j =>
    ((hElom j).compl.union (hEhim j).compl).union
      (Finset.measurableSet_biUnion _ fun k _ => (hEcm k j).compl)
  set G : ∀ j, Set (Noise (n j) (p j) 1 → ℝ) := fun j => {ω | Xc ω ∈ (Bad j)ᶜ}
  have hGc : Tendsto (fun j => (gam (n j) (p j) 1).real (G j)ᶜ) atTop (𝓝 0) := by
    have e : ∀ j, (G j)ᶜ = {ω | Xc ω ∈ Bad j} := fun j => by ext ω; simp [G]
    simp_rw [e, gam_real_Xc (hBadm _)]
    exact hBad
  -- the bound
  set A : ℕ → ℝ := fun j => (K + 2) * exp (-(p j : ℝ) * (m - ε))
  have hbound : ∀ᶠ j in atTop, (remμ γ n p ν j).real
      {y | RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ) ≤ x} ≤
        (Mcode γ (p j) : ℝ) * A j + (gam (n j) (p j) 1).real (G j)ᶜ := by
    filter_upwards [hJall, hc] with j hψj hcj
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have hset : {y : RotModel.Ω (n j) (p j) 1 (Mcode γ (p j)) | RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ) ≤ x} =
        {y | RotModel.v1 (Mcode_pos γ (p j)) y ≤ x * n j} := by
      ext y; simp only [Set.mem_ofPred_eq, div_le_iff₀ hn0]
    rw [hset]
    refine v1_le_good hnj hpj (Mcode_pos γ (p j)) (h.inv j) x (A j) (by positivity) (G j) fun ω hω => ?_
    have hω' : Xc ω ∉ Bad j := hω
    simp only [Bad, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_or, not_exists, not_not] at hω'
    obtain ⟨⟨hlo, hhi⟩, hcell⟩ := hω'
    exact a_bound_good hnj hpj (h.inv j) hα0 hρ00 hρ hK (min_le_left _ _) hm0 hmK hh hxx.le hcj hψj (Xc ω)
      (fun k => hcell k (Finset.mem_univ _)) hlo hhi
  -- the limit
  have hMA : Tendsto (fun j => (Mcode γ (p j) : ℝ) * A j) atTop (𝓝 0) := by
    have hc0 : 0 < m - ε - γ := by simp only [ε]; linarith
    have hlim0 : Tendsto (fun j => exp (-((p j : ℝ) * (m - ε - γ)))) atTop (𝓝 0) :=
      exp_neg_tendsto_zero hs.tend hc0
    have hlim := hlim0.const_mul (2 * ((K : ℝ) + 2))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun j => by simp only [A]; positivity) fun j => ?_
    have hM := Mcode_le γ hγ.le (p j)
    simp only [A]
    calc (Mcode γ (p j) : ℝ) * ((K + 2) * exp (-(p j : ℝ) * (m - ε)))
        ≤ 2 * exp (γ * p j) * ((K + 2) * exp (-(p j : ℝ) * (m - ε))) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (K + 2) * exp (-((p j : ℝ) * (m - ε - γ))) := by
          rw [show 2 * exp (γ * p j) * ((K + 2) * exp (-(p j : ℝ) * (m - ε))) =
            2 * (K + 2) * (exp (γ * p j) * exp (-(p j : ℝ) * (m - ε))) by ring, ← Real.exp_add]
          ring_nf
  have hlim := hMA.add hGc
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) hbound

end LowerQ

/-! ### `prop:remclassq`: the upper tail of `V₁` -/

section UpperQ

/-- **Upper tail of `V₁` from any radial rate `I₀`**: given `x' < x`, `r > 0` with `I₀ + J⁺(x', r) < γ`, and the
conditional radial lower bound at rate `I₀` with probability tending to one. -/
lemma upper_v1_of_rate {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}
    (h : RemClass α γ Cf n p ν) {x x' r I0 : ℝ} (hxx : x' < x) (hr0 : 0 < r)
    (hJ : ((I0 : ℝ) : EReal) + Jp p ν x' r < (γ : EReal))
    (hrad : ∀ ε' > 0, Tendsto (fun j => (gam (n j) (p j) 1).real {ω | exp (-(p j) * (I0 + ε')) ≤
      (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε'}}ᶜ) atTop (𝓝 0)) :
    ProbTo0 (remμ γ n p ν) fun j => {y | x < RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)} := by
  have hα1 := h.hα
  have hα0 : 0 < α := by linarith
  have hs := h.sizes
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 (ereal_lt_sub_of_coe_add_lt hJ)
  have hb2' : b < γ - I0 := EReal.coe_lt_coe_iff.1 hb2
  set ε := (γ - I0 - b) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set ε' := min ε (√r * (x - x')) with hε'
  have hε'0 : 0 < ε' := lt_min hε0 (mul_pos (Real.sqrt_pos.2 hr0) (by linarith))
  set G : ∀ j, Set (Noise (n j) (p j) 1 → ℝ) := fun j =>
    {ω | exp (-(p j) * (I0 + ε')) ≤ (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε'}}
  have hGc : Tendsto (fun j => (gam (n j) (p j) 1).real (G j)ᶜ) atTop (𝓝 0) := hrad ε' hε'0
  have hψ := psi_ge_of_Jp_lt hs.tend hb1
  have hbound : ∀ᶠ j in atTop, (remμ γ n p ν j).real
      {y | x < RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)} ≤
        exp (-((Mcode γ (p j) : ℝ) * exp (-(p j : ℝ) * (γ - ε)))) + (gam (n j) (p j) 1).real (G j)ᶜ := by
    filter_upwards [hψ] with j hψj
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have := (h.inv j).prob
    have := isProbabilityMeasure_shellUnif (p j)
    have hset : {y : RotModel.Ω (n j) (p j) 1 (Mcode γ (p j)) | x < RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)} =
        {y | x * n j < RotModel.v1 (Mcode_pos γ (p j)) y} := by
      ext y; simp only [Set.mem_ofPred_eq, lt_div_iff₀ hn0]
    rw [hset]
    refine (v1_gt_bound hnj (Mcode_pos γ (p j)) (h.inv j) x
      (exp (-(p j : ℝ) * b) * exp (-(p j) * (I0 + ε'))) (G j) fun ω hω => ?_).trans
      (add_le_add (exp_le_exp.2 ?_) le_rfl)
    · -- the conditional probability on the good event
      set S := {R : Mat (p j) 1 | |sqn (Xc ω * R) / n j - r| ≤ ε'}
      have hSm : MeasurableSet S :=
        measurableSet_le ((((measurable_sqn'.comp measurable_Xc_mul_joint').comp
          (measurable_const.prodMk measurable_id)).div_const _).sub_const _).abs measurable_const
      have hY : Measurable (fun R : Mat (p j) 1 => Xc ω * R) :=
        measurable_Xc_mul_joint'.comp (measurable_const.prodMk measurable_id)
      have hint : Integrable (fun R => rotPsi (ν j) (x * n j) (Xc ω * R)) (shellUnif (p j)) := by
        refine Integrable.of_bound (rotPsi_aemeasurable hnj (h.inv j) hY _).aestronglyMeasurable 1
          (ae_of_all _ fun R => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (rotPsi_nonneg _ _)]; exact rotPsi_le_one _ _
      have hpt : ∀ R, S.indicator (fun _ => psiN (ν j) x' r) R ≤ rotPsi (ν j) (x * n j) (Xc ω * R) := by
        intro R
        by_cases hR : R ∈ S
        · rw [Set.indicator_of_mem hR, rotPsi_eq_psiN hnj (h.inv j)]
          have hs0 : 0 ≤ sqn (Xc ω * R) / n j := div_nonneg (frob_self_nonneg _) hn0.le
          have hsq : |√r - √(sqn (Xc ω * R) / n j)| ≤ x - x' := by
            rw [abs_sub_comm]
            refine (sqrt_sub_le_of_abs_le hs0 hr0 hR).trans ?_
            rw [div_le_iff₀ (Real.sqrt_pos.2 hr0)]
            calc ε' ≤ √r * (x - x') := min_le_right _ _
              _ = (x - x') * √r := mul_comm _ _
          calc psiN (ν j) x' r ≤ psiN (ν j) (x - |√r - √(sqn (Xc ω * R) / n j)|) r :=
                psiN_mono _ _ _ (by linarith) (Nat.cast_nonneg _)
            _ ≤ _ := psiN_lip hnj (h.inv j) x hr0.le hs0
        · rw [Set.indicator_of_notMem hR]; exact rotPsi_nonneg _ _
      calc exp (-(p j : ℝ) * b) * exp (-(p j) * (I0 + ε'))
          ≤ psiN (ν j) x' r * (shellUnif (p j)).real S := mul_le_mul hψj hω (exp_pos _).le (psiN_nonneg _ _)
        _ = ∫ R, S.indicator (fun _ => psiN (ν j) x' r) R ∂shellUnif (p j) := by
            rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
        _ ≤ _ := integral_mono ((integrable_const _).indicator hSm) hint hpt
    · have hM0 : (0 : ℝ) ≤ Mcode γ (p j) := Nat.cast_nonneg _
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hM0)
      rw [← Real.exp_add]
      refine exp_le_exp.2 ?_
      have hp0 : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
      have : ε' ≤ ε := min_le_left _ _
      have : (p j : ℝ) * ε' ≤ p j * ε := mul_le_mul_of_nonneg_left this hp0
      have e : -(p j : ℝ) * b + -(p j) * (I0 + ε') = -(p j) * (b + I0) - p j * ε' := by ring
      rw [e]
      have : b + I0 = γ - 3 * ε := by rw [hε]; ring
      rw [this]; nlinarith
  have hlim := (exp_neg_M_tendsto hs.tend (show γ - ε < γ by linarith)).add hGc
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => measureReal_nonneg) hbound

/-- The radial lower bound of `qradial_b`, in the noise model. -/
lemma qrad_gam_event {α r : ℝ} {n p : ℕ → ℕ} (hα1 : 1 < α) (hs : Sizes α n p) (hr : r ∈ Ioo (wm α) (wp α))
    (ε' : ℝ) (hε' : 0 < ε') :
    Tendsto (fun j => (gam (n j) (p j) 1).real {ω | exp (-(p j) * (Iq α r + ε')) ≤
      (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε'}}ᶜ) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  set e2 := ε' / 2
  have he2 : 0 < e2 := by simp only [e2]; linarith
  set E : ∀ j, Set (Matrix (Fin (n j)) (Fin (p j)) ℝ) := fun j =>
    {X | exp (-(p j) * (Iq α r + e2)) ≤ (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Icc (r - e2) (r + e2)}}
  have hEm : ∀ j, MeasurableSet (E j) := fun j => measurableSet_qge α _ measurableSet_Icc
  have hE := probTo0_compl hEm (qradial_b hα1 hs hr he2)
  have hc : ∀ᶠ j in atTop, |α * p j / n j - 1| * (r + e2) ≤ e2 := by
    have hlim := scale_tendsto hα0 hs
    have hr0 : 0 < r + e2 := by linarith [wm_pos hα1, hr.1]
    filter_upwards [Metric.tendsto_nhds.1 hlim _ (div_pos he2 hr0)] with j hj
    rw [Real.dist_eq, lt_div_iff₀ hr0] at hj; linarith
  refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ (by
    have : Tendsto (fun j => (gam (n j) (p j) 1).real {ω | Xc ω ∈ (E j)ᶜ}) atTop (𝓝 0) := by
      simp_rw [gam_real_Xc (hEm _).compl]; exact hE
    exact this)
  filter_upwards [hc] with j hcj
  obtain ⟨hnj, hpj⟩ := hs.pos j
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
  haveI := isProbabilityMeasure_shellUnif (p j)
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
  intro hXE
  apply hω
  have hS : MeasurableSet {u : Mat (p j) 1 | quadF (Wprime α (Xc ω)) u ∈ Icc (r - e2) (r + e2)} :=
    (continuous_quadF _).measurable measurableSet_Icc
  have hmap : (unitUnif (p j)).real {u | quadF (Wprime α (Xc ω)) u ∈ Icc (r - e2) (r + e2)} =
      (shellUnif (p j)).real ((fun R : Mat (p j) 1 => (√(p j : ℝ))⁻¹ • R) ⁻¹'
        {u | quadF (Wprime α (Xc ω)) u ∈ Icc (r - e2) (r + e2)}) := by
    unfold unitUnif
    rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_smul_mat _) hS]
  have hsub : (fun R : Mat (p j) 1 => (√(p j : ℝ))⁻¹ • R) ⁻¹'
      {u | quadF (Wprime α (Xc ω)) u ∈ Icc (r - e2) (r + e2)} ⊆
      {R | |sqn (Xc ω * R) / n j - r| ≤ ε'} := by
    intro R hR
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc] at hR ⊢
    set q := quadF (Wprime α (Xc ω)) ((√(p j : ℝ))⁻¹ • R)
    have hs' : sqn (Xc ω * R) / n j = α * p j / n j * q := by
      rw [sqn_mul_eq_quadF hα0.ne' hpj]; ring
    have hq0 : 0 ≤ q := by
      have h1 := sqn_mul_eq_quadF (n := n j) hα0.ne' hpj (Xc ω) R
      have h2 : 0 ≤ sqn (Xc ω * R) := frob_self_nonneg _
      have h3 : (0 : ℝ) < α * p j := by have : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
                                        positivity
      by_contra hneg; push Not at hneg
      have : α * p j * q < 0 := mul_neg_of_pos_of_neg h3 hneg
      linarith
    rw [hs']
    have h1 : |α * p j / n j * q - q| ≤ e2 := by
      rw [show α * p j / n j * q - q = (α * p j / n j - 1) * q by ring, abs_mul, abs_of_nonneg hq0]
      exact le_trans (mul_le_mul_of_nonneg_left hR.2 (abs_nonneg _)) hcj
    have h2 : |q - r| ≤ e2 := abs_le.2 ⟨by linarith [hR.1], by linarith [hR.2]⟩
    calc |α * p j / n j * q - r| = |(α * p j / n j * q - q) + (q - r)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε' := by simp only [e2] at h1 h2; linarith
  have hp0 : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
  calc exp (-(p j) * (Iq α r + ε')) ≤ exp (-(p j) * (Iq α r + e2)) :=
        exp_le_exp.2 (by have : e2 ≤ ε' := by simp only [e2]; linarith
                         nlinarith)
    _ ≤ _ := hXE
    _ = _ := hmap
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)

end UpperQ

/-! ### `prop:remclassq` -/

section MainQ

variable {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma SQm_nonempty (h : RemClass α γ Cf n p ν) : {x | (γ : EReal) < LamQm α p ν x}.Nonempty := by
  refine ⟨-√(wp α) - Cf - 1, ?_⟩
  show (γ : EReal) < LamQm α p ν (-√(wp α) - Cf - 1)
  have hle : (⊤ : EReal) ≤ LamQm α p ν (-√(wp α) - Cf - 1) := by
    refine le_iInf₂ fun r hr => ?_
    have hr0 : 0 ≤ r := le_trans (wm_pos h.hα).le hr.1.le
    have : √r ≤ √(wp α) := Real.sqrt_le_sqrt hr.2.le
    rw [Jm_eq_top h.sizes h.inv hr0 (by linarith), EReal.coe_add_top]
  exact lt_of_lt_of_le (EReal.coe_lt_top _) hle

lemma SQp_nonempty (h : RemClass α γ Cf n p ν) : {x | LamQp α p ν x < (γ : EReal)}.Nonempty := by
  refine ⟨1 + Cf, ?_⟩
  show LamQp α p ν (1 + Cf) < (γ : EReal)
  have h1mem : (1 : ℝ) ∈ Ioo (wm α) (wp α) := ⟨wm_lt_one h.hα, one_lt_wp h.hα⟩
  have h1 : LamQp α p ν (1 + Cf) ≤ ((Iq α 1 : ℝ) : EReal) + Jp p ν (1 + Cf) 1 :=
    iInf₂_le (f := fun r (_ : r ∈ Ioo (wm α) (wp α)) => ((Iq α r : ℝ) : EReal) + Jp p ν (1 + Cf) r) 1 h1mem
  rw [Jp_eq_zero h.sizes h.inv zero_le_one (by simp), add_zero] at h1
  exact h1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_of_le_of_lt (Iq_one_le h.hα) h.hγ))

/-- **`prop:remclassq`**, the general part (without the pure-code clause). -/
theorem prop_remclassq_gen (h : RemClass α γ Cf n p ν) :
    let V1j := fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)
    (∀ x < xqm α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V1j j y ≤ x}) ∧
    (∀ x > xqp α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V1j j y}) ∧
    (xqm α γ p ν = xqp α γ p ν →
      ConvProb (remμ γ n p ν) V1j (xqm α γ p ν) ∧ ConvL1 (remμ γ n p ν) V1j (xqm α γ p ν)) := by
  intro V1j
  have hs := h.sizes
  have hα0 : 0 < α := by linarith [h.hα]
  have hCf := Cf_nonneg hs h.inv
  have hprob : ∀ j, IsProbabilityMeasure (remμ γ n p ν j) := fun j => by
    have := isProbabilityMeasure_shellUnif (p j)
    have := (h.inv j).prob
    unfold remμ RotModel.μ; infer_instance
  have h1 : ∀ x < xqm α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V1j j y ≤ x} := by
    intro x hx
    obtain ⟨x', hx'S, hxx'⟩ := exists_mem_gt_of_lt_sSup (SQm_nonempty h) hx
    obtain ⟨L, hL1, hL2⟩ := EReal.lt_iff_exists_real_btwn.1 (show (γ : EReal) < LamQm α p ν x' from hx'S)
    exact remclassq_lower h hxx' (EReal.coe_lt_coe_iff.1 hL1) hL2
  have h2 : ∀ x > xqp α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V1j j y} := by
    intro x hx
    obtain ⟨x', hx'S, hx'x⟩ := exists_mem_lt_of_sInf_lt (SQp_nonempty h) hx
    have hlt : LamQp α p ν x' < (γ : EReal) := hx'S
    unfold LamQp at hlt
    obtain ⟨r, hr⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hrI, hr'⟩ := iInf_lt_iff.1 hr
    exact upper_v1_of_rate h hx'x (lt_trans (wm_pos h.hα) hrI.1) hr'
      fun ε' hε' => qrad_gam_event h.hα hs hrI ε' hε'
  refine ⟨h1, h2, fun heq => ?_⟩
  have hP : ConvProb (remμ γ n p ν) V1j (xqm α γ p ν) :=
    convProb_of_tails h1 fun x hx => h2 x (by rw [← heq]; exact hx)
  refine ⟨hP, ?_⟩
  choose U hU hU2 hdom hbd using fun j => v1_dom (M := Mcode γ (p j)) (hs.pos j).1 (hs.pos j).2
    (Mcode_pos γ (p j)) (h.inv j) hCf
  set C2 := 3 * (2 * (1 + Cf ^ 2) + (6 + 8 * γ / α) + Cf ^ 2)
  have hev : ∀ᶠ j in atTop, (p j : ℝ) / n j ≤ 2 / α := by
    have := hs.ratio.eventually (lt_mem_nhds (show α / 2 < α by linarith))
    filter_upwards [this] with j hj
    obtain ⟨hnj, hpj⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
    rw [lt_div_iff₀ hp0] at hj
    rw [div_le_div_iff₀ hn0 hα0]; linarith
  refine convL1_of_dom (U := U) (C2 := C2) hP (fun j => (v1_integrable (hs.pos j).1 (hs.pos j).2
    (Mcode_pos γ (p j)) (h.inv j)).div_const _) hU hU2 hdom ?_
  filter_upwards [hev] with j hj
  refine (hbd j).trans ?_
  obtain ⟨hnj, hpj⟩ := hs.pos j
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
  have hn1 : (1 : ℝ) ≤ n j := by exact_mod_cast hnj
  have hl2 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hM1 : (1 : ℝ) ≤ Mcode γ (p j) := by exact_mod_cast Mcode_pos γ (p j)
  have hlogM : log (Mcode γ (p j)) ≤ log 2 + γ * p j := by
    calc log (Mcode γ (p j)) ≤ log (2 * exp (γ * p j)) :=
          Real.log_le_log (by linarith) (Mcode_le γ h.hγ.le _)
      _ = log 2 + γ * p j := by rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp]
  have hkey : 4 * (log (Mcode γ (p j)) + n j / 2 * log 2) / n j ≤ 6 + 8 * γ / α := by
    rw [div_le_iff₀ hn0]
    have e1 : γ * p j ≤ (2 * γ / α) * n j := by
      rw [div_le_iff₀ hn0] at hj
      have := mul_le_mul_of_nonneg_left hj h.hγ.le
      calc γ * p j ≤ γ * (2 / α * n j) := this
        _ = (2 * γ / α) * n j := by ring
    have h5 : (n j : ℝ) * log 2 ≤ n j := by nlinarith
    have e2 : (6 + 8 * γ / α) * n j = 6 * n j + 4 * ((2 * γ / α) * n j) := by ring
    rw [e2]
    linarith
  have : 4 * (log (Mcode γ (p j)) + n j / 2 * log 2) / n j ≤ 6 + 8 * γ / α := hkey
  simp only [C2]; linarith

end MainQ

/-! ### The pure code -/

section Pure

lemma pure_psi {N : ℕ} (hN : 0 < N) {x r : ℝ} (hr : 0 ≤ r) :
    psiN (Measure.dirac (pureLand N)) x r = if √r ≤ x then 1 else 0 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hm : MeasurableSet {Φ : Mat N 1 → ℝ | Φ (√(r * N) • theta0 N) ≤ x * N} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have hval : pureLand N (√(r * N) • theta0 N) = N * √r := by
    simp only [pureLand]
    rw [sqn_smul_theta0 hN, Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_mul hr]
    rw [mul_comm √r, ← mul_assoc, Real.mul_self_sqrt hN0.le]
  simp only [psiN, measureReal_def, Measure.dirac_apply' _ hm, Set.indicator, Set.mem_ofPred_eq, hval]
  by_cases h : √r ≤ x
  · have : (N : ℝ) * √r ≤ x * N := by nlinarith
    simp [this, h]
  · have : ¬ ((N : ℝ) * √r ≤ x * N) := by
      push Not at h ⊢; nlinarith
    simp [this, h]

variable {α γ : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma pure_J (hs : Sizes α n p) (hpure : ∀ j, ν j = Measure.dirac (pureLand (n j))) {x r : ℝ} (hr : 0 ≤ r) :
    Jm p ν x r = (if √r ≤ x then 0 else ⊤) ∧ Jp p ν x r = (if √r ≤ x then 0 else ⊤) := by
  have : (fun j => negLogRate (psiN (ν j) x r) (p j)) = fun _ => if √r ≤ x then (0 : EReal) else ⊤ := by
    funext j
    rw [hpure j, pure_psi (hs.pos j).1 hr]
    by_cases h : √r ≤ x
    · simp [h, negLogRate]
    · simp [h, negLogRate]
  simp only [Jm, Jp, this, liminf_const, limsup_const, and_self]

lemma Iq_gt_of_lt_sq (hα : 1 < α) (hγ : 0 < γ) {r : ℝ} (hr : r ∈ Ioo (wm α) 1) (hrs : r < sq α γ) :
    γ < Iq α r := by
  by_contra hle; push Not at hle
  have : sq α γ ≤ r := csInf_le ⟨wm α, fun s hs => hs.1.1.le⟩ ⟨hr, hle⟩
  linarith

lemma Iq_lt_of_gt_sq (hα : 1 < α) (hγ : 0 < γ) {r : ℝ} (hr1 : r < 1) (hrs : sq α γ < r) : Iq α r < γ := by
  obtain ⟨hsI, hsγ, -⟩ := sq_spec hα hγ
  by_cases h0 : Iq α r ≤ 0
  · linarith
  push Not at h0
  have := Iq_strict_low hα hsI.1 hrs hr1 h0
  linarith

/-- Below `√s_q` both thresholds see a rate above `γ`. -/
lemma pure_lam_gt (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) (hpure : ∀ j, ν j = Measure.dirac (pureLand (n j)))
    {x : ℝ} (hx : x < √(sq α γ)) : (γ : EReal) < LamQm α p ν x ∧ (γ : EReal) < LamQp α p ν x := by
  obtain ⟨hsI, hsγ, -⟩ := sq_spec hα hγ
  have hwm0 := wm_pos hα
  -- a real lower bound `c > γ` for every term
  obtain ⟨c, hcγ, hc⟩ : ∃ c : ℝ, γ < c ∧ ∀ r ∈ Ioo (wm α) (wp α), √r ≤ x → c ≤ Iq α r := by
    by_cases hx2 : 0 ≤ x ∧ wm α < x ^ 2
    · have hxs : x ^ 2 < sq α γ := by
        have h1 := Real.sq_sqrt (le_trans hwm0.le hsI.1.le)
        nlinarith [Real.sqrt_nonneg (sq α γ)]
      refine ⟨Iq α (x ^ 2), Iq_gt_of_lt_sq hα hγ ⟨hx2.2, by linarith [hsI.2]⟩ hxs, fun r hr hrx => ?_⟩
      have hr0 : 0 ≤ r := le_trans hwm0.le hr.1.le
      have hrx2 : r ≤ x ^ 2 := by
        have := Real.sq_sqrt hr0
        nlinarith [Real.sqrt_nonneg r]
      exact Iq_anti_low hα hr.1 hrx2 (by linarith [hsI.2])
    · refine ⟨γ + 1, by linarith, fun r hr hrx => ?_⟩
      exfalso
      have hr0 : 0 ≤ r := le_trans hwm0.le hr.1.le
      have hx0 : 0 ≤ x := le_trans (Real.sqrt_nonneg r) hrx
      have : r ≤ x ^ 2 := by
        have := Real.sq_sqrt hr0
        nlinarith [Real.sqrt_nonneg r]
      exact hx2 ⟨hx0, lt_of_lt_of_le hr.1 this⟩
  have hterm : ∀ r ∈ Ioo (wm α) (wp α), ∀ J : EReal, J = (if √r ≤ x then 0 else ⊤) →
      (c : EReal) ≤ ((Iq α r : ℝ) : EReal) + J := by
    intro r hr J hJ
    rw [hJ]
    by_cases hrx : √r ≤ x
    · rw [if_pos hrx, add_zero]; exact EReal.coe_le_coe_iff.2 (hc r hr hrx)
    · rw [if_neg hrx, EReal.coe_add_top]; exact le_top
  have hcR : (γ : EReal) < c := EReal.coe_lt_coe_iff.2 hcγ
  refine ⟨lt_of_lt_of_le hcR (le_iInf₂ fun r hr => ?_), lt_of_lt_of_le hcR (le_iInf₂ fun r hr => ?_)⟩
  · exact hterm r hr _ (pure_J hs hpure (le_trans hwm0.le hr.1.le)).1
  · exact hterm r hr _ (pure_J hs hpure (le_trans hwm0.le hr.1.le)).2

/-- Above `√s_q` both thresholds see a rate below `γ`. -/
lemma pure_lam_lt (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) (hpure : ∀ j, ν j = Measure.dirac (pureLand (n j)))
    {x : ℝ} (hx : √(sq α γ) < x) : LamQm α p ν x < (γ : EReal) ∧ LamQp α p ν x < (γ : EReal) := by
  obtain ⟨hsI, hsγ, -⟩ := sq_spec hα hγ
  have hwm0 := wm_pos hα
  have hs0 : 0 ≤ sq α γ := le_trans hwm0.le hsI.1.le
  have hx0 : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hx
  have hsx : sq α γ < x ^ 2 := by
    have := Real.sq_sqrt hs0
    nlinarith [Real.sqrt_nonneg (sq α γ)]
  set r := (sq α γ + min (x ^ 2) 1) / 2
  have hmin : sq α γ < min (x ^ 2) 1 := lt_min hsx hsI.2
  have hr1 : sq α γ < r := by simp only [r]; linarith
  have hr2 : r < min (x ^ 2) 1 := by simp only [r]; linarith
  have hrI : r ∈ Ioo (wm α) (wp α) :=
    ⟨by linarith [hsI.1], by linarith [min_le_right (x ^ 2) 1, one_lt_wp hα]⟩
  have hrx : √r ≤ x := by
    rw [show x = √(x ^ 2) by rw [Real.sqrt_sq hx0.le]]
    exact Real.sqrt_le_sqrt (by linarith [min_le_left (x ^ 2) 1])
  have hIq := Iq_lt_of_gt_sq hα hγ (by linarith [min_le_right (x ^ 2) 1]) hr1
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨hJm, hJp⟩ := pure_J hs hpure (x := x) hr0
  rw [if_pos hrx] at hJm hJp
  have hlt : ((Iq α r : ℝ) : EReal) + 0 < (γ : EReal) := by rw [add_zero]; exact EReal.coe_lt_coe_iff.2 hIq
  refine ⟨lt_of_le_of_lt ?_ hlt, lt_of_le_of_lt ?_ hlt⟩
  · rw [← hJm]; exact iInf₂_le (f := fun r (_ : r ∈ Ioo (wm α) (wp α)) => ((Iq α r : ℝ) : EReal) + Jm p ν x r) r hrI
  · rw [← hJp]; exact iInf₂_le (f := fun r (_ : r ∈ Ioo (wm α) (wp α)) => ((Iq α r : ℝ) : EReal) + Jp p ν x r) r hrI

lemma pure_thresholds (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hpure : ∀ j, ν j = Measure.dirac (pureLand (n j))) :
    xqm α γ p ν = √(sq α γ) ∧ xqp α γ p ν = √(sq α γ) := by
  set b := √(sq α γ)
  constructor
  · unfold xqm
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨b - 1, (pure_lam_gt hα hγ hs hpure (by linarith)).1⟩
      (fun a ha => ?_) fun w hw => ⟨(w + b) / 2, (pure_lam_gt hα hγ hs hpure (by linarith)).1, by linarith⟩
    by_contra hab; push Not at hab
    have h1 : (γ : EReal) < LamQm α p ν a := ha
    exact absurd ((pure_lam_lt hα hγ hs hpure hab).1) (not_lt.2 h1.le)
  · unfold xqp
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨b + 1, (pure_lam_lt hα hγ hs hpure (by linarith)).2⟩
      (fun a ha => ?_) fun w hw => ⟨(w + b) / 2, (pure_lam_lt hα hγ hs hpure (by linarith)).2, by linarith⟩
    by_contra hab; push Not at hab
    have h1 : LamQp α p ν a < (γ : EReal) := ha
    exact absurd ((pure_lam_gt hα hγ hs hpure hab).2) (not_lt.2 h1.le)

end Pure

/-- **`prop:remclassq`** (random codes with invariant landscapes, all regimes). `P(V₁ ≤ xn) → 0` for
`x < x_q⁻` and `P(V₁ > xn) → 0` for `x > x_q⁺`; if `x_q⁻ = x_q⁺ = x_q`, then `V₁/n → x_q` in probability and in
`L¹`. For the pure code (`ν = δ_{√n|·|}`), `x_q⁻ = x_q⁺ = √s_q` for every `γ > 0`. -/
theorem prop_remclassq {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}
    (h : RemClass α γ Cf n p ν) :
    let V1j := fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)
    (∀ x < xqm α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V1j j y ≤ x}) ∧
    (∀ x > xqp α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V1j j y}) ∧
    (xqm α γ p ν = xqp α γ p ν →
      ConvProb (remμ γ n p ν) V1j (xqm α γ p ν) ∧ ConvL1 (remμ γ n p ν) V1j (xqm α γ p ν)) ∧
    ((∀ j, ν j = Measure.dirac (pureLand (n j))) →
      xqm α γ p ν = √(sq α γ) ∧ xqp α γ p ν = √(sq α γ)) := by
  intro V1j
  obtain ⟨h1, h2, h3⟩ := prop_remclassq_gen h
  exact ⟨h1, h2, h3, pure_thresholds h.hα h.hγ h.sizes⟩

end GaussianComparison.Limit
