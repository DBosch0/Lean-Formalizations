/-
Paper V, `app:conc`: a Prékopa–Leindler inequality for Gaussian product measures.

`PLd μ q`: if `f(x) g(y) ≤ e^{q(x−y)} h((x+y)/2)²` for all `x, y`, then `∫f ∫g ≤ (∫h)²`. It holds for Lebesgue measure on
`ℝ` with `q = 0` (`pl_real`), for `N(0,1)` with `q(z) = z²/4` (`pl_gauss`), and it tensorises (`PLd.prod`, `PLd.pi`).
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

noncomputable section

namespace GaussianComparison.Cascade

/-- The midpoint Prékopa–Leindler property with a Gaussian defect `q`. -/
def PLd {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] (μ : Measure E) (q : E → ℝ) : Prop :=
  ∀ f g h : E → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x * g y ≤ ENNReal.ofReal (Real.exp (q (x - y))) * h ((2⁻¹ : ℝ) • (x + y)) ^ 2) →
    (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ ≤ (∫⁻ x, h x ∂μ) ^ 2

/-! ### One dimension -/

/-- One-dimensional Brunn–Minkowski for compact sets. -/
lemma bm_compact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a, haA, ha⟩ := hA.exists_isGreatest hAn
  obtain ⟨b, hbB, hb⟩ := hB.exists_isLeast hBn
  have h1 : (fun x => b + x) '' A ⊆ A + B := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, b, hbB, add_comm _ _⟩
  have h2 : (fun x => a + x) '' B ⊆ A + B := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨a, haA, x, hx, rfl⟩
  have m1 : volume ((fun x => b + x) '' A) = volume A := by
    rw [Set.image_add_left]; exact measure_preimage_add _ _ _
  have m2 : volume ((fun x => a + x) '' B) = volume B := by
    rw [Set.image_add_left]; exact measure_preimage_add _ _ _
  have hint : ((fun x => b + x) '' A) ∩ ((fun x => a + x) '' B) ⊆ {a + b} := by
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have := ha hx; have := hb hy
    simp only at hxy
    simp only [mem_singleton_iff]; linarith
  have hd : AEDisjoint volume ((fun x => b + x) '' A) ((fun x => a + x) '' B) :=
    measure_mono_null hint (by simp)
  rw [← m1, ← m2, ← measure_union₀ (hB.image (show Continuous fun x : ℝ => a + x by fun_prop)).measurableSet.nullMeasurableSet hd]
  exact measure_mono (union_subset h1 h2)

/-- One-dimensional Brunn–Minkowski for midpoints, in the form used by Prékopa–Leindler. -/
lemma bm_mid {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hC : ∀ x ∈ A, ∀ y ∈ B, (2⁻¹ : ℝ) • (x + y) ∈ C) : volume A + volume B ≤ 2 * volume C := by
  have key : ∀ K ⊆ A, IsCompact K → ∀ L ⊆ B, IsCompact L → volume K + volume L ≤ 2 * volume C := by
    intro K hK hKc L hL hLc
    obtain ⟨a, ha⟩ := hAn
    obtain ⟨b, hb⟩ := hBn
    have h1 := bm_compact (hKc.insert a) (hLc.insert b) (insert_nonempty _ _) (insert_nonempty _ _)
    have h2 : insert a K + insert b L ⊆ (2 : ℝ) • C := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hx' : x ∈ A := insert_subset ha hK hx
      have hy' : y ∈ B := insert_subset hb hL hy
      exact ⟨_, hC x hx' y hy', by simp⟩
    have h3 : volume ((2 : ℝ) • C) = 2 * volume C := by
      rw [Measure.addHaar_smul]; simp
    calc volume K + volume L ≤ volume (insert a K) + volume (insert b L) :=
          add_le_add (measure_mono (subset_insert _ _)) (measure_mono (subset_insert _ _))
      _ ≤ _ := h1.trans ((measure_mono h2).trans h3.le)
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp only [iSup_and']
  exact ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩ ⟨∅, empty_subset _, isCompact_empty⟩
    fun K hK L hL => key K hK.1 hK.2 L hL.1 hL.2

/-- Layer cake for functions with values in `[0, 1]`. -/
lemma layer_unit {F : ℝ → ℝ≥0∞} (hF : Measurable F) (h1 : ∀ x, F x ≤ 1) :
    ∫⁻ x, F x = ∫⁻ t in Ioo (0 : ℝ) 1, volume {x | ENNReal.ofReal t < F x} := by
  have e : ∀ x, F x = ENNReal.ofReal (F x).toReal := fun x =>
    (ENNReal.ofReal_toReal ((h1 x).trans_lt ENNReal.one_lt_top).ne).symm
  have h2 := lintegral_eq_lintegral_meas_lt (volume : Measure ℝ) (f := fun x => (F x).toReal)
    (Eventually.of_forall fun x => ENNReal.toReal_nonneg) hF.ennreal_toReal.aemeasurable
  rw [lintegral_congr e, h2]
  have h3 : ∀ t ∈ Ioi (0 : ℝ), volume {a : ℝ | t < (F a).toReal} =
      (Ioo (0 : ℝ) 1).indicator (fun t => volume {x | ENNReal.ofReal t < F x}) t := fun t ht => by
    by_cases ht1 : t < 1
    · rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, ht1⟩)]
      congr 1; ext x
      exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) ((h1 x).trans_lt ENNReal.one_lt_top).ne).symm
    · rw [indicator_of_notMem (fun h' : t ∈ Ioo (0 : ℝ) 1 => ht1 h'.2)]
      have : {a : ℝ | t < (F a).toReal} = ∅ := by
        ext x
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        have := ENNReal.toReal_mono ENNReal.one_ne_top (h1 x)
        rw [ENNReal.toReal_one] at this
        exact this.trans (not_lt.1 ht1)
      rw [this, measure_empty]
  rw [setLIntegral_congr_fun measurableSet_Ioi h3, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 fun x (hx : x ∈ Ioo (0 : ℝ) 1) => (hx.1 : x ∈ Ioi (0 : ℝ))]

lemma ennreal_amgm {a b c : ℝ≥0∞} (h : a + b ≤ 2 * c) : a * b ≤ c ^ 2 := by
  by_cases hc : c = ∞
  · rw [hc]; simp
  have hab : a + b ≠ ∞ := (h.trans_lt (ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.2 hc))).ne
  have ha : a ≠ ∞ := fun e => hab (by simp [e])
  have hb : b ≠ ∞ := fun e => hab (by simp [e])
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  norm_cast at h ⊢
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast at h ⊢
  nlinarith [sq_nonneg ((a : ℝ) - b), a.coe_nonneg, b.coe_nonneg, c.coe_nonneg]

/-- Prékopa–Leindler on the line, for bounded functions. -/
lemma pl_real_bdd {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ⨆ x, f x ≠ ∞) (hgb : ⨆ x, g x ≠ ∞)
    (H : ∀ x y, f x * g y ≤ h ((2⁻¹ : ℝ) • (x + y)) ^ 2) :
    (∫⁻ x, f x) * ∫⁻ x, g x ≤ (∫⁻ x, h x) ^ 2 := by
  set a := ⨆ x, f x
  set b := ⨆ x, g x
  have hfa : ∀ x, f x ≤ a := le_iSup f
  have hgb' : ∀ x, g x ≤ b := le_iSup g
  by_cases ha0 : a = 0
  · have : ∀ x, f x = 0 := fun x => le_antisymm ((hfa x).trans ha0.le) (zero_le)
    simp [this]
  by_cases hb0 : b = 0
  · have : ∀ x, g x = 0 := fun x => le_antisymm ((hgb' x).trans hb0.le) (zero_le)
    simp [this]
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c ^ 2 = a * b := ⟨(a * b) ^ (2⁻¹ : ℝ), by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num⟩
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have habt : a * b ≠ ∞ := ENNReal.mul_ne_top hfb hgb
  have hc0 : c ≠ 0 := fun e => hab0 (by rw [← hc, e]; simp)
  have hct : c ≠ ∞ := fun e => habt (by rw [← hc, e]; simp)
  have hFm : Measurable fun x => f x / a := hf.div_const _
  have hGm : Measurable fun x => g x / b := hg.div_const _
  have hHm : Measurable fun x => min (h x / c) 1 := (hh.div_const _).min measurable_const
  have key : (∫⁻ x, f x / a) + ∫⁻ x, g x / b ≤ 2 * ∫⁻ x, min (h x / c) 1 := by
    rw [layer_unit hFm fun x => ENNReal.div_le_of_le_mul (by simpa using hfa x),
      layer_unit hGm fun x => ENNReal.div_le_of_le_mul (by simpa using hgb' x),
      layer_unit hHm fun x => min_le_right _ _, ← lintegral_const_mul' _ _ (by simp)]
    have hanti : ∀ F : ℝ → ℝ≥0∞, Measurable fun t : ℝ => volume {x | ENNReal.ofReal t < F x} := fun F =>
      Antitone.measurable fun s t hst => measure_mono fun x hx => (ENNReal.ofReal_le_ofReal hst).trans_lt hx
    rw [← lintegral_add_left (hanti _)]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have ht1 : ENNReal.ofReal t < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ht.2
    refine bm_mid (measurableSet_lt measurable_const hFm) (measurableSet_lt measurable_const hGm) ?_ ?_ ?_
    · have : ENNReal.ofReal t * a < a := by
        have := (ENNReal.mul_lt_mul_iff_left ha0 hfb).2 ht1
        rwa [one_mul] at this
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 this
      exact ⟨x, (ENNReal.lt_div_iff_mul_lt (Or.inl ha0) (Or.inl hfb)).2 hx⟩
    · have : ENNReal.ofReal t * b < b := by
        have := (ENNReal.mul_lt_mul_iff_left hb0 hgb).2 ht1
        rwa [one_mul] at this
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 this
      exact ⟨x, (ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hgb)).2 hx⟩
    · intro x hx y hy
      simp only [mem_setOf_eq] at hx hy ⊢
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl ha0) (Or.inl hfb)] at hx
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hgb)] at hy
      refine lt_min ?_ ht1
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct)]
      have h1 : (ENNReal.ofReal t * c) ^ 2 < h ((2⁻¹ : ℝ) • (x + y)) ^ 2 := by
        refine lt_of_lt_of_le ?_ (H x y)
        rw [mul_pow, hc, sq, show ENNReal.ofReal t * ENNReal.ofReal t * (a * b) =
          (ENNReal.ofReal t * a) * (ENNReal.ofReal t * b) by ring]
        exact ENNReal.mul_lt_mul hx hy
      exact lt_of_not_ge fun hle => absurd h1 (not_lt.2 (pow_le_pow_left' hle 2))
  have k2 := ennreal_amgm (key.trans (mul_le_mul_right (lintegral_mono fun x => min_le_left _ _) 2))
  simp only [div_eq_mul_inv] at k2
  rw [lintegral_mul_const _ hf, lintegral_mul_const _ hg, lintegral_mul_const _ hh] at k2
  have k3 := mul_le_mul_left k2 (c ^ 2)
  have hcc : c⁻¹ ^ 2 * c ^ 2 = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel hc0 hct, one_pow]
  calc (∫⁻ x, f x) * ∫⁻ x, g x = ((∫⁻ x, f x) * ∫⁻ x, g x) * ((a⁻¹ * a) * (b⁻¹ * b)) := by
        rw [ENNReal.inv_mul_cancel ha0 hfb, ENNReal.inv_mul_cancel hb0 hgb]; simp
    _ = (∫⁻ x, f x) * a⁻¹ * ((∫⁻ x, g x) * b⁻¹) * c ^ 2 := by rw [hc]; ring
    _ ≤ _ := k3
    _ = (∫⁻ x, h x) ^ 2 * (c⁻¹ ^ 2 * c ^ 2) := by ring
    _ = _ := by rw [hcc, mul_one]

/-- **Prékopa–Leindler on the line** (midpoint form). -/
theorem pl_real : PLd (volume : Measure ℝ) fun _ => 0 := by
  intro f g h hf hg hh H
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul] at H
  have tr : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ x, f x = ⨆ n : ℕ, ∫⁻ x, min (f x) n := fun f hf => by
    rw [← lintegral_iSup (fun n => hf.min measurable_const) fun m n hmn x => min_le_min le_rfl (by exact_mod_cast hmn)]
    refine lintegral_congr fun x => ?_
    rw [← inf_iSup_eq, ENNReal.iSup_natCast]; simp
  rw [tr f hf, tr g hg, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  refine pl_real_bdd (hf.min measurable_const) (hg.min measurable_const) hh ?_ ?_ fun x y =>
    (mul_le_mul' (min_le_left _ _) (min_le_left _ _)).trans (H x y)
  · exact ((iSup_le fun x => min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
  · exact ((iSup_le fun x => min_le_right _ _).trans_lt (ENNReal.natCast_lt_top m)).ne

/-! ### The Gaussian measure and products -/

lemma sq_exp (a : ℝ) : ENNReal.ofReal (Real.exp a) ^ 2 = ENNReal.ofReal (Real.exp (2 * a)) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; norm_num

lemma ofexp_mul (a b : ℝ) : ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) =
    ENNReal.ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]

/-- The Gaussian form on the line: the defect is `z²/4`. -/
theorem pl_gauss : PLd (ProbabilityTheory.gaussianReal 0 1) fun z => z ^ 2 / 4 := by
  intro f g h hf hg hh H
  have hm := ProbabilityTheory.measurable_gaussianPDF 0 1
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ hm hf,
    lintegral_withDensity_eq_lintegral_mul _ hm hg, lintegral_withDensity_eq_lintegral_mul _ hm hh]
  refine pl_real _ _ _ (hm.mul hf) (hm.mul hg) (hm.mul hh) fun x y => ?_
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, Pi.mul_apply, ProbabilityTheory.gaussianPDF,
    ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  set c := (√(2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [ENNReal.ofReal_mul hc]
  calc _ = ENNReal.ofReal c ^ 2 * (ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) * ENNReal.ofReal (Real.exp (-y ^ 2 / 2))) *
        (f x * g y) := by ring
    _ ≤ ENNReal.ofReal c ^ 2 * (ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) * ENNReal.ofReal (Real.exp (-y ^ 2 / 2))) *
        (ENNReal.ofReal (Real.exp ((x - y) ^ 2 / 4)) * h ((2⁻¹ : ℝ) • (x + y)) ^ 2) := mul_le_mul_right (H x y) _
    _ = ENNReal.ofReal c ^ 2 * (ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) * ENNReal.ofReal (Real.exp (-y ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp ((x - y) ^ 2 / 4))) * h ((2⁻¹ : ℝ) • (x + y)) ^ 2 := by ring
    _ = _ := by
      rw [mul_pow, mul_pow, sq_exp, ofexp_mul, ofexp_mul]
      congr 4
      simp only [smul_eq_mul]; ring

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [AddCommGroup F] [Module ℝ F]
  [MeasurableSpace F]

theorem PLd.prod {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν] {q : E → ℝ} {q' : F → ℝ} (hμ : PLd μ q)
    (hν : PLd ν q') : PLd (μ.prod ν) fun z => q z.1 + q' z.2 := by
  intro f g h hf hg hh H
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable, lintegral_prod _ hh.aemeasurable]
  refine hμ _ _ _ hf.lintegral_prod_right' hg.lintegral_prod_right' hh.lintegral_prod_right' fun x y => ?_
  set e := ENNReal.ofReal (Real.exp (q (x - y) / 2))
  have he : e ^ 2 = ENNReal.ofReal (Real.exp (q (x - y))) := by rw [sq_exp]; congr 2; ring
  have h1 := hν (fun z => f (x, z)) (fun z => g (y, z)) (fun z => e * h ((2⁻¹ : ℝ) • (x + y), z))
    (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
    ((hh.comp measurable_prodMk_left).const_mul _) fun z z' => by
      refine (H (x, z) (y, z')).trans (le_of_eq ?_)
      rw [mul_pow, he, ← mul_assoc, ofexp_mul]
      simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.smul_mk]
      rw [add_comm (q _)]
  have h2 : ∫⁻ z, e * h ((2⁻¹ : ℝ) • (x + y), z) ∂ν = e * ∫⁻ z, h ((2⁻¹ : ℝ) • (x + y), z) ∂ν :=
    lintegral_const_mul _ (hh.comp measurable_prodMk_left)
  rw [h2, mul_pow, he] at h1
  exact h1

/-- Transport along a linear measure-preserving bijection. -/
theorem PLd.of_equiv {μ : Measure E} {ν : Measure F} {q : E → ℝ} {q' : F → ℝ} (hμ : PLd μ q) (e : E ≃ᵐ F)
    (he : MeasurePreserving e μ ν) (hadd : ∀ x y, e (x + y) = e x + e y) (hsm : ∀ (c : ℝ) x, e (c • x) = c • e x)
    (hq : ∀ x, q x = q' (e x)) : PLd ν q' := by
  intro f g h hf hg hh H
  rw [← he.lintegral_comp hf, ← he.lintegral_comp hg, ← he.lintegral_comp hh]
  refine hμ _ _ _ (hf.comp e.measurable) (hg.comp e.measurable) (hh.comp e.measurable) fun x y => ?_
  have := H (e x) (e y)
  have es : e (x - y) = e x - e y := by
    have := hadd (x - y) y
    rw [sub_add_cancel] at this; rw [this]; simp
  rwa [hq, es, hsm, hadd]

theorem PLd.pi_fin {μ : Measure E} [SigmaFinite μ] {q : E → ℝ} (hμ : PLd μ q) :
    ∀ n : ℕ, PLd (Measure.pi fun _ : Fin n => μ) fun z => ∑ i, q (z i)
  | 0 => by
    intro f g h hf hg hh H
    have := H default default
    rw [Measure.pi_of_empty (μ := fun _ : Fin 0 => μ) default, lintegral_dirac' _ hf, lintegral_dirac' _ hg,
      lintegral_dirac' _ hh]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
    rwa [Subsingleton.elim ((2⁻¹ : ℝ) • (default + default : Fin 0 → E)) default] at this
  | n + 1 => by
    have h1 := hμ.prod (PLd.pi_fin hμ n)
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    refine h1.of_equiv (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm h2 ?_ ?_ ?_
    · intro x y; ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
    · intro c x; ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
    · intro x
      simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove]

theorem PLd.pi {ι : Type*} [Fintype ι] {μ : Measure E} [SigmaFinite μ] {q : E → ℝ} (hμ : PLd μ q) :
    PLd (Measure.pi fun _ : ι => μ) fun z => ∑ i, q (z i) := by
  have e := (Fintype.equivFin ι).symm
  have h := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  refine (hμ.pi_fin (Fintype.card ι)).of_equiv (MeasurableEquiv.piCongrLeft (fun _ : ι => E) e) h ?_ ?_ ?_
  · intro x y; ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · intro c x; ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · intro x
    rw [← e.sum_comp]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

end GaussianComparison.Cascade
