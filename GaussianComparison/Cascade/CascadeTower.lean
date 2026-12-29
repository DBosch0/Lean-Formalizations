/-
Paper V, `lem:cascade` (i)–(ii): tilted weights, tower property, Rademacher marks, and integrability of two-replica
averages under `RecFin` alone (arbitrary measurable mark and replica spaces).
-/
import GaussianComparison.Cascade.CascadeDer

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open Poisson

/-! ### Tilted weights and tower property under `RecFin` -/

section Tower

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

/-- Product of tilted weights `∏_{i ∈ (a, b]} W_i`. -/
def Wprod (P : ℕ → Measure M) (L : Branch M r → ℝ) (a b : ℕ) (ω : Branch M r) : ℝ :=
  ∏ i ∈ Finset.Ioc a b, Wt P L i ω

lemma Wt_pos (P : ℕ → Measure M) (L : Branch M r → ℝ) (i : ℕ) (ω : Branch M r) : 0 < Wt P L i ω :=
  exp_pos _

lemma Wprod_nonneg (P : ℕ → Measure M) (L : Branch M r → ℝ) (a b : ℕ) (ω : Branch M r) : 0 ≤ Wprod P L a b ω :=
  Finset.prod_nonneg fun i _ => (Wt_pos P L i ω).le

lemma Wprod_zero_r (P : ℕ → Measure M) (L : Branch M r → ℝ) (ω : Branch M r) :
    Wprod P L 0 r ω = ∏ i ∈ Finset.Icc 1 r, Wt P L i ω := by
  unfold Wprod
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

lemma measurable_Wt (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {L : Branch M r → ℝ}
    (hL : Measurable L) (i : ℕ) : Measurable (Wt P L i) :=
  (measurable_const.mul ((measurable_Xrec P hL (r - i)).sub (measurable_Xrec P hL (r - i + 1)))).exp

lemma measurable_Wprod (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {L : Branch M r → ℝ}
    (hL : Measurable L) (a b : ℕ) : Measurable (Wprod P L a b) :=
  Finset.measurable_prod _ fun i _ => measurable_Wt P hL i

lemma Wt_congr_depth (P : ℕ → Measure M) (L : Branch M r → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    {ω ω' : Branch M r} (h : ∀ j : Fin (r + 1), (j : ℕ) ≤ i → ω j = ω' j) :
    Wt P L i ω = Wt P L i ω' := by
  unfold Wt
  have h1 : Xrec P L (r - i) ω = Xrec P L (r - i) ω' :=
    xrec_congr_depth P L (r - i) (Nat.sub_le r i) ω ω' fun j hj => h j (by omega)
  have h2 : Xrec P L (r - i + 1) ω = Xrec P L (r - i + 1) ω' :=
    xrec_congr_depth P L (r - i + 1) (by omega) ω ω' fun j hj => h j (by omega)
  rw [h1, h2]

lemma Wprod_congr_depth (P : ℕ → Measure M) (L : Branch M r → ℝ) {a b : ℕ} (hbr : b ≤ r)
    {ω ω' : Branch M r} (h : ∀ j : Fin (r + 1), (j : ℕ) ≤ b → ω j = ω' j) :
    Wprod P L a b ω = Wprod P L a b ω' := by
  unfold Wprod
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_Ioc] at hi
  exact Wt_congr_depth P L (by omega) (by omega) fun j hj => h j (by omega)

lemma Wt_eq_ratio (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    {ω : Branch M r}
    (hstep : Integrable (fun z => exp (gridZ r i * Xrec P (lfE π₀ H) (r - i)
      (Function.update ω ⟨i, Nat.lt_succ_of_le hir⟩ z))) (P i)) [IsProbabilityMeasure (P i)] (z : M) :
    Wt P (lfE π₀ H) i (Function.update ω ⟨i, Nat.lt_succ_of_le hir⟩ z) =
      (∫ z', exp (gridZ r i * Xrec P (lfE π₀ H) (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hir⟩ z')) ∂P i)⁻¹ *
      exp (gridZ r i * Xrec P (lfE π₀ H) (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hir⟩ z)) := by
  set k : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hir⟩
  set ζ := gridZ r i
  have hζ : 0 < ζ := zt_pos' hi1
  have hrm : r - (r - i) = i := by omega
  have hx1 : Xrec P (lfE π₀ H) (r - i + 1) (Function.update ω k z) = Xrec P (lfE π₀ H) (r - i + 1) ω := by
    refine xrec_congr_depth P (lfE π₀ H) (r - i + 1) (by omega) _ _ fun j hj => ?_
    have hne : j ≠ k := fun hc => by rw [hc] at hj; simp only [k] at hj; omega
    exact Function.update_of_ne hne z ω
  have hx2 : Xrec P (lfE π₀ H) (r - i + 1) ω =
      ζ⁻¹ * log (∫ z', exp (ζ * Xrec P (lfE π₀ H) (r - i) (Function.update ω k z')) ∂P i) := by
    simp only [Xrec, hrm, ζ, k]
  have hZpos : 0 < ∫ z', exp (ζ * Xrec P (lfE π₀ H) (r - i) (Function.update ω k z')) ∂P i :=
    integral_exp_pos hstep
  rw [Wt, hx1, hx2, mul_sub, ← mul_assoc, mul_inv_cancel₀ hζ.ne', one_mul, exp_sub, exp_log hZpos, div_eq_inv_mul]

/-- Measurability of the leaf Gibbs average `ω ↦ ∫ s, g (ω, s) ∂π₀.tilted (H ω)`. -/
lemma measurable_leaf_avg (π₀ : Measure S) [SFinite π₀] {H : Branch M r → S → ℝ} {g : Branch M r × S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hg : Measurable g) :
    Measurable fun ω : Branch M r => ∫ s, g (ω, s) ∂π₀.tilted (H ω) := by
  have heq : ∀ ω, ∫ s, g (ω, s) ∂π₀.tilted (H ω) = (∫ s, exp (H ω s) ∂π₀)⁻¹ * ∫ s, exp (H ω s) * g (ω, s) ∂π₀ :=
    fun ω => integral_tilted_eq π₀ (H ω) (fun s => g (ω, s))
  simp_rw [heq]
  exact (hH.exp.stronglyMeasurable.integral_prod_right').measurable.inv.mul
    ((hH.exp.mul hg).stronglyMeasurable.integral_prod_right').measurable

/-- Uniform bound on a leaf Gibbs average `|∫ s, g s ∂π₀.tilted h| ≤ C`. -/
lemma abs_leaf_avg_le (π₀ : Measure S) {h g : S → ℝ} {C : ℝ}
    (hh : Measurable h) (hg : Measurable g) (hC : 0 ≤ C) (hgb : ∀ s, |g s| ≤ C) :
    |∫ s, g s ∂π₀.tilted h| ≤ C := by
  by_cases hZ : ∫ s, exp (h s) ∂π₀ = 0
  · rw [integral_tilted_eq, hZ, inv_zero, zero_mul, abs_zero]; exact hC
  · rw [integral_tilted_eq]
    have hZpos : 0 < ∫ s, exp (h s) ∂π₀ := lt_of_le_of_ne (integral_nonneg fun _ => (exp_pos _).le) (Ne.symm hZ)
    have hInt : Integrable (fun s => exp (h s)) π₀ := by by_contra hc; exact hZ (integral_undef hc)
    have hInt1 : Integrable (fun s => exp (h s) * g s) π₀ :=
      (hInt.const_mul C).mono' (hh.exp.mul hg).aestronglyMeasurable (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hgb s) (exp_pos _).le)
    rw [abs_mul, abs_of_pos (inv_pos.2 hZpos)]
    have hb : |∫ s, exp (h s) * g s ∂π₀| ≤ C * ∫ s, exp (h s) ∂π₀ := by
      calc |∫ s, exp (h s) * g s ∂π₀| ≤ ∫ s, |exp (h s) * g s| ∂π₀ := abs_integral_le_integral_abs
        _ ≤ ∫ s, C * exp (h s) ∂π₀ := integral_mono hInt1.abs (hInt.const_mul C) fun s => by
            dsimp only; rw [abs_mul, abs_of_pos (exp_pos _), mul_comm C]
            exact mul_le_mul_of_nonneg_left (hgb s) (exp_pos _).le
        _ = C * ∫ s, exp (h s) ∂π₀ := integral_const_mul C _
    calc (∫ s, exp (h s) ∂π₀)⁻¹ * |∫ s, exp (h s) * g s ∂π₀|
        ≤ (∫ s, exp (h s) ∂π₀)⁻¹ * (C * ∫ s, exp (h s) ∂π₀) := mul_le_mul_of_nonneg_left hb (inv_pos.2 hZpos).le
      _ = C := by field_simp [hZpos.ne']

/-- Updating one coordinate in `lintegral` over `brLaw P r`. -/
lemma lintegral_brLaw_update (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (k : Fin (r + 1))
    {f : Branch M r → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂brLaw P r = ∫⁻ ω, ∫⁻ z, f (Function.update ω k z) ∂P k ∂brLaw P r := by
  have hupd := brLaw_update P k
  have hm := measurable_update_prod (M := M) (r := r) k
  conv_lhs => rw [← hupd]
  rw [lintegral_map hf hm, lintegral_prod (fun q => f (Function.update q.1 k q.2)) (hf.comp hm).aemeasurable]

/-- Gluing two independent branches at depth `l` preserves `brLaw P r` (arbitrary measurable space `M`). -/
lemma spl_mp_gen (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (l : ℕ) :
    MeasurePreserving (fun x : Branch M r × Branch M r => spl x.1 x.2 l)
      ((brLaw P r).prod (brLaw P r)) (brLaw P r) := by
  have hm : Measurable fun x : Branch M r × Branch M r => spl x.1 x.2 l := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : (i : ℕ) ≤ l
    · simp only [spl, h, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
    · simp only [spl, h, ite_false]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩
  symm
  unfold brLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun x : Branch M r × Branch M r => spl x.1 x.2 l) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin (r + 1) => if (i : ℕ) ≤ l then s i else Set.univ) ×ˢ
      (Set.univ.pi fun i : Fin (r + 1) => if (i : ℕ) ≤ l then Set.univ else s i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, spl]
    constructor
    · intro h; refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hi : (i : ℕ) ≤ l
        · simpa [hi] using h i
        · simp [hi]
      · by_cases hi : (i : ℕ) ≤ l
        · simp [hi]
        · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : (i : ℕ) ≤ l
      · simpa [hi] using h1 i
      · simpa [hi] using h2 i
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) ≤ l <;> simp only [hi, ite_true, ite_false, measure_univ, one_mul, mul_one]

/-- `∫⁻ Wprod a b * g = ∫⁻ g` when `g` depends only on coordinates `≤ a`. -/
lemma lintegral_Wprod_mul (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [IsFiniteMeasure π₀]
    {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) (a : ℕ) :
    ∀ d, ∀ b, b - a = d → a ≤ b → b ≤ r → ∀ {g : Branch M r → ℝ≥0∞}, Measurable g →
      (∀ ω ω', (∀ j : Fin (r + 1), (j : ℕ) ≤ a → ω j = ω' j) → g ω = g ω') →
      ∫⁻ ω, ENNReal.ofReal (Wprod P (lfE π₀ H) a b ω) * g ω ∂brLaw P r = ∫⁻ ω, g ω ∂brLaw P r
  | 0, b, hba, hab, _, g, _, _ => by
      have hEq : b = a := by omega
      subst hEq; simp [Wprod]
  | d + 1, b, hba, hab, hbr, g, hg, hgd => by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hab' : a ≤ b' := by omega
      have hb'r : b' < r := by omega
      set k : Fin (r + 1) := ⟨b' + 1, Nat.lt_succ_of_le hbr⟩
      have hL := measurable_lfE π₀ hH
      have hWsplit : ∀ ω, Wprod P (lfE π₀ H) a (b' + 1) ω =
          Wprod P (lfE π₀ H) a b' ω * Wt P (lfE π₀ H) (b' + 1) ω := fun ω => by
        unfold Wprod
        rw [show Finset.Ioc a (b' + 1) = insert (b' + 1) (Finset.Ioc a b') by
          ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), mul_comm]
      have hstep : ∀ᵐ ω ∂brLaw P r,
          ∫⁻ z, ENNReal.ofReal (Wt P (lfE π₀ H) (b' + 1) (Function.update ω k z)) ∂P (b' + 1) = 1 := by
        have hst := hfin.step (r - (b' + 1)) (by omega)
        have hrm : r - (r - (b' + 1)) = b' + 1 := by omega
        filter_upwards [hst] with ω hω
        have hω' : Integrable (fun z => exp (gridZ r (b' + 1) * Xrec P (lfE π₀ H) (r - (b' + 1))
            (Function.update ω k z))) (P (b' + 1)) := by
          simpa only [hrm] using hω
        have hZpos : 0 < ∫ z, exp (gridZ r (b' + 1) * Xrec P (lfE π₀ H) (r - (b' + 1))
            (Function.update ω k z)) ∂P (b' + 1) := integral_exp_pos hω'
        have hrw : ∀ z, ENNReal.ofReal (Wt P (lfE π₀ H) (b' + 1) (Function.update ω k z)) =
            ENNReal.ofReal ((∫ z', exp (gridZ r (b' + 1) * Xrec P (lfE π₀ H) (r - (b' + 1))
              (Function.update ω k z')) ∂P (b' + 1))⁻¹) *
            ENNReal.ofReal (exp (gridZ r (b' + 1) * Xrec P (lfE π₀ H) (r - (b' + 1)) (Function.update ω k z))) := fun z => by
          rw [Wt_eq_ratio P π₀ H (by omega) hbr hω' z,
            ENNReal.ofReal_mul (inv_pos.2 hZpos).le]
        simp_rw [hrw]
        have hm1 : Measurable fun z => ENNReal.ofReal (exp (gridZ r (b' + 1) *
            Xrec P (lfE π₀ H) (r - (b' + 1)) (Function.update ω k z))) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.mul ((measurable_Xrec P hL _).comp
              ((measurable_update_prod k).comp (measurable_const.prodMk measurable_id)))).exp
        rw [lintegral_const_mul _ hm1,
          ← ofReal_integral_eq_lintegral_ofReal hω' (Eventually.of_forall fun _ => (exp_pos _).le),
          ← ENNReal.ofReal_mul (inv_pos.2 hZpos).le, inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]
      have hfm : Measurable fun ω => ENNReal.ofReal (Wprod P (lfE π₀ H) a (b' + 1) ω) * g ω :=
        (ENNReal.measurable_ofReal.comp (measurable_Wprod P hL a (b' + 1))).mul hg
      rw [lintegral_brLaw_update P k hfm]
      have hcongr : ∀ᵐ ω ∂brLaw P r,
          ∫⁻ z, ENNReal.ofReal (Wprod P (lfE π₀ H) a (b' + 1) (Function.update ω k z)) * g (Function.update ω k z) ∂P (b' + 1) =
          ENNReal.ofReal (Wprod P (lfE π₀ H) a b' ω) * g ω := by
        filter_upwards [hstep] with ω hω
        have h1 : ∀ z, ENNReal.ofReal (Wprod P (lfE π₀ H) a (b' + 1) (Function.update ω k z)) * g (Function.update ω k z) =
            (ENNReal.ofReal (Wprod P (lfE π₀ H) a b' ω) * g ω) *
              ENNReal.ofReal (Wt P (lfE π₀ H) (b' + 1) (Function.update ω k z)) := fun z => by
          rw [hWsplit, ENNReal.ofReal_mul (Wprod_nonneg _ _ _ _ _)]
          have hw : Wprod P (lfE π₀ H) a b' (Function.update ω k z) = Wprod P (lfE π₀ H) a b' ω :=
            Wprod_congr_depth P (lfE π₀ H) hb'r.le fun j hj =>
              Function.update_of_ne (fun hc => by rw [hc] at hj; simp only [k] at hj; omega) z ω
          have hg' : g (Function.update ω k z) = g ω :=
            hgd _ _ fun j hj => Function.update_of_ne (fun hc => by rw [hc] at hj; simp only [k] at hj; omega) z ω
          rw [hw, hg']; ring
        simp_rw [h1]
        have hm2 : Measurable fun z => ENNReal.ofReal (Wt P (lfE π₀ H) (b' + 1) (Function.update ω k z)) :=
          ENNReal.measurable_ofReal.comp ((measurable_Wt P hL (b' + 1)).comp
            ((measurable_update_prod k).comp (measurable_const.prodMk measurable_id)))
        rw [lintegral_const_mul _ hm2, hω, mul_one]
      rw [lintegral_congr_ae hcongr]
      exact lintegral_Wprod_mul P π₀ hH hfin a d b' (by omega) hab' hb'r.le hg hgd

/-- `Wprod a b` is integrable on `brLaw P r` with integral `1`. -/
lemma integrable_Wprod (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [IsFiniteMeasure π₀]
    {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {a b : ℕ} (hab : a ≤ b) (hbr : b ≤ r) :
    Integrable (Wprod P (lfE π₀ H) a b) (brLaw P r) ∧ ∫ ω, Wprod P (lfE π₀ H) a b ω ∂brLaw P r = 1 := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hm := measurable_Wprod P (measurable_lfE π₀ hH) a b
  have hl := lintegral_Wprod_mul P π₀ hH hfin a (b - a) b rfl hab hbr (g := fun _ => 1) measurable_const (fun _ _ _ => rfl)
  simp only [mul_one, lintegral_const, measure_univ] at hl
  have hi : Integrable (Wprod P (lfE π₀ H) a b) (brLaw P r) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => Wprod_nonneg _ _ _ _ ω), hl]
    exact ENNReal.one_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => Wprod_nonneg _ _ _ _ ω) hm.aestronglyMeasurable,
    hl, ENNReal.toReal_one]

/-- Integrability of `Wprod a b * φ` for bounded measurable `φ`. -/
lemma integrable_Wprod_mul (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [IsFiniteMeasure π₀]
    {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {a b : ℕ} (hab : a ≤ b) (hbr : b ≤ r) {φ : Branch M r → ℝ} {C : ℝ}
    (hφ : Measurable φ) (hφb : ∀ ω, |φ ω| ≤ C) :
    Integrable (fun ω => Wprod P (lfE π₀ H) a b ω * φ ω) (brLaw P r) :=
  ((integrable_Wprod P π₀ hH hfin hab hbr).1.const_mul C).mono'
    ((measurable_Wprod P (measurable_lfE π₀ hH) a b).mul hφ).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ ω), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hφb ω) (Wprod_nonneg _ _ _ _ ω))

/-- One-step tower property under `RecFin`. -/
lemma integral_Wprod_step (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [IsFiniteMeasure π₀]
    {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) {φ : Branch M r → ℝ} {C : ℝ}
    (hφ : Measurable φ) (hφb : ∀ ω, |φ ω| ≤ C) :
    ∫ ω, Wprod P (lfE π₀ H) 0 (j - 1) ω *
        (∫ z, Wt P (lfE π₀ H) j (Function.update ω ⟨j, Nat.lt_succ_of_le hjr⟩ z) *
          φ (Function.update ω ⟨j, Nat.lt_succ_of_le hjr⟩ z) ∂P j) ∂brLaw P r =
      ∫ ω, Wprod P (lfE π₀ H) 0 j ω * φ ω ∂brLaw P r := by
  set k : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hjr⟩
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hL := measurable_lfE π₀ hH
  have hWsplit : ∀ ω, Wprod P (lfE π₀ H) 0 j ω = Wprod P (lfE π₀ H) 0 (j - 1) ω * Wt P (lfE π₀ H) j ω := fun ω => by
    unfold Wprod
    rw [show Finset.Ioc 0 j = insert j (Finset.Ioc 0 (j - 1)) by ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), mul_comm]
  have hi : Integrable (fun ω => Wprod P (lfE π₀ H) 0 j ω * φ ω) (brLaw P r) :=
    integrable_Wprod_mul P π₀ hH hfin (Nat.zero_le j) hjr hφ hφb
  have hupd := brLaw_update P k
  have hm := measurable_update_prod (M := M) (r := r) k
  have hmf : Measurable fun ω => Wprod P (lfE π₀ H) 0 j ω * φ ω := (measurable_Wprod P hL 0 j).mul hφ
  have hi2 : Integrable (fun q : Branch M r × M => Wprod P (lfE π₀ H) 0 j (Function.update q.1 k q.2) *
      φ (Function.update q.1 k q.2)) ((brLaw P r).prod (P j)) := by
    have : Integrable (fun ω => Wprod P (lfE π₀ H) 0 j ω * φ ω) (((brLaw P r).prod (P k)).map fun q => Function.update q.1 k q.2) := by
      rwa [hupd]
    exact (integrable_map_measure hmf.aestronglyMeasurable hm.aemeasurable).1 this
  symm
  conv_lhs => rw [← hupd]
  rw [integral_map hm.aemeasurable hmf.aestronglyMeasurable, integral_prod _ hi2]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  have hw : Wprod P (lfE π₀ H) 0 (j - 1) (Function.update ω k z) = Wprod P (lfE π₀ H) 0 (j - 1) ω :=
    Wprod_congr_depth P (lfE π₀ H) (by omega) fun i hi' =>
      Function.update_of_ne (fun hc => by rw [hc] at hi'; simp only [k] at hi'; omega) z ω
  rw [hWsplit, hw, mul_assoc]

/-- Conditional mass `∫⁻ ω', Wprod l r (spl ω ω' l) = 1` for a.e. `ω`. -/
lemma lintegral_Wprod_spl_ae (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [IsFiniteMeasure π₀]
    {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) :
    ∀ d, ∀ l, l ≤ r → r - l = d →
      ∀ᵐ ω ∂brLaw P r, ∫⁻ ω', ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl ω ω' l)) ∂brLaw P r = 1
  | 0, l, hl, hrl => by
      have hlr : l = r := by omega
      have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
      filter_upwards with ω
      have h1 : ∀ ω', Wprod P (lfE π₀ H) l r (spl ω ω' l) = 1 := fun _ => by rw [hlr]; simp [Wprod]
      simp_rw [h1]; simp
  | d + 1, l, hl, hrl => by
      have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
      have hl1 : l + 1 ≤ r := by omega
      have hih := lintegral_Wprod_spl_ae P π₀ hH hfin d (l + 1) hl1 (by omega)
      set k : Fin (r + 1) := ⟨l + 1, Nat.lt_succ_of_le hl1⟩
      have hL := measurable_lfE π₀ hH
      have hstep : ∀ᵐ ω ∂brLaw P r,
          ∫⁻ z, ENNReal.ofReal (Wt P (lfE π₀ H) (l + 1) (Function.update ω k z)) ∂P (l + 1) = 1 := by
        have hst := hfin.step (r - (l + 1)) (by omega)
        have hrm : r - (r - (l + 1)) = l + 1 := by omega
        filter_upwards [hst] with ω hω
        have hω' : Integrable (fun z => exp (gridZ r (l + 1) * Xrec P (lfE π₀ H) (r - (l + 1))
            (Function.update ω k z))) (P (l + 1)) := by simpa only [hrm] using hω
        have hZpos := integral_exp_pos hω'
        have hrw : ∀ z, ENNReal.ofReal (Wt P (lfE π₀ H) (l + 1) (Function.update ω k z)) =
            ENNReal.ofReal ((∫ z', exp (gridZ r (l + 1) * Xrec P (lfE π₀ H) (r - (l + 1))
              (Function.update ω k z')) ∂P (l + 1))⁻¹) *
            ENNReal.ofReal (exp (gridZ r (l + 1) * Xrec P (lfE π₀ H) (r - (l + 1)) (Function.update ω k z))) := fun z => by
          rw [Wt_eq_ratio P π₀ H (by omega) hl1 hω' z, ENNReal.ofReal_mul (inv_pos.2 hZpos).le]
        simp_rw [hrw]
        have hm1 : Measurable fun z => ENNReal.ofReal (exp (gridZ r (l + 1) *
            Xrec P (lfE π₀ H) (r - (l + 1)) (Function.update ω k z))) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.mul ((measurable_Xrec P hL _).comp
              ((measurable_update_prod k).comp (measurable_const.prodMk measurable_id)))).exp
        rw [lintegral_const_mul _ hm1,
          ← ofReal_integral_eq_lintegral_ofReal hω' (Eventually.of_forall fun _ => (exp_pos _).le),
          ← ENNReal.ofReal_mul (inv_pos.2 hZpos).le, inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]
      have hmp := spl_mp_gen P (r := r) l
      have hmp1 := spl_mp_gen P (r := r) (l + 1)
      filter_upwards [ae_update P hih k, hstep] with ω hω1 hω2
      have hfm' : Measurable fun ω' => ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl ω ω' l)) :=
        ENNReal.measurable_ofReal.comp ((measurable_Wprod P hL l r).comp
          (hmp.measurable.comp (measurable_const.prodMk measurable_id)))
      rw [lintegral_brLaw_update P k hfm']
      have hsw : (∫⁻ ω', ∫⁻ z, ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl ω (Function.update ω' k z) l)) ∂P (l + 1) ∂brLaw P r) =
          ∫⁻ z, ∫⁻ ω', ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl ω (Function.update ω' k z) l)) ∂brLaw P r ∂P (l + 1) :=
        lintegral_lintegral_swap (f := fun ω' z => ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl ω (Function.update ω' k z) l)))
          (hfm'.comp (measurable_update_prod k)).aemeasurable
      rw [hsw]
      have hinner : ∀ᵐ z ∂P (l + 1),
          ∫⁻ ω', ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl ω (Function.update ω' k z) l)) ∂brLaw P r =
          ENNReal.ofReal (Wt P (lfE π₀ H) (l + 1) (Function.update ω k z)) := by
        filter_upwards [hω1] with z hz
        have hspl : ∀ ω', spl ω (Function.update ω' k z) l = spl (Function.update ω k z) ω' (l + 1) := fun ω' => by
          funext i; simp only [spl]
          by_cases hi1 : (i : ℕ) ≤ l
          · have hne : i ≠ k := fun hc => by rw [hc] at hi1; simp only [k] at hi1; omega
            have hi1' : (i : ℕ) ≤ l + 1 := by omega
            simp only [hi1, hi1', ite_true]; rw [Function.update_of_ne hne]
          · by_cases hi2 : (i : ℕ) = l + 1
            · have hik : i = k := Fin.ext hi2
              have hi2' : (i : ℕ) ≤ l + 1 := by omega
              simp only [hi1, hi2', ite_false, ite_true]
              rw [hik, Function.update_self, Function.update_self]
            · have hne : i ≠ k := fun hc => hi2 (congrArg Fin.val hc)
              have hi2' : ¬ (i : ℕ) ≤ l + 1 := by omega
              simp only [hi1, hi2', ite_false]; rw [Function.update_of_ne hne]
        have hW : ∀ ω', ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl (Function.update ω k z) ω' (l + 1))) =
            ENNReal.ofReal (Wt P (lfE π₀ H) (l + 1) (Function.update ω k z)) *
            ENNReal.ofReal (Wprod P (lfE π₀ H) (l + 1) r (spl (Function.update ω k z) ω' (l + 1))) := fun ω' => by
          have hsp : Wprod P (lfE π₀ H) l r (spl (Function.update ω k z) ω' (l + 1)) =
              Wt P (lfE π₀ H) (l + 1) (spl (Function.update ω k z) ω' (l + 1)) *
              Wprod P (lfE π₀ H) (l + 1) r (spl (Function.update ω k z) ω' (l + 1)) := by
            unfold Wprod
            rw [show Finset.Ioc l r = insert (l + 1) (Finset.Ioc (l + 1) r) by
              ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
              Finset.prod_insert (by simp)]
          have hwt : Wt P (lfE π₀ H) (l + 1) (spl (Function.update ω k z) ω' (l + 1)) =
              Wt P (lfE π₀ H) (l + 1) (Function.update ω k z) :=
            Wt_congr_depth P (lfE π₀ H) (by omega) hl1 fun i hi => by simp [spl, hi]
          rw [hsp, hwt, ENNReal.ofReal_mul (Wt_pos _ _ _ _).le]
        simp_rw [hspl, hW]
        have hm2 : Measurable fun ω' => ENNReal.ofReal (Wprod P (lfE π₀ H) (l + 1) r
            (spl (Function.update ω k z) ω' (l + 1))) :=
          ENNReal.measurable_ofReal.comp ((measurable_Wprod P hL (l + 1) r).comp
            (hmp1.measurable.comp (measurable_const.prodMk measurable_id)))
        rw [lintegral_const_mul _ hm2, hz, mul_one]
      rw [lintegral_congr_ae hinner, hω2]

lemma lintegral_Wprod_spl_ae' (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [IsFiniteMeasure π₀]
    {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) {l : ℕ} (hl : l ≤ r) :
    ∀ᵐ ω ∂brLaw P r, ∫⁻ ω', ENNReal.ofReal (Wprod P (lfE π₀ H) l r (spl ω ω' l)) ∂brLaw P r = 1 :=
  lintegral_Wprod_spl_ae P π₀ hH hfin (r - l) l hl rfl

/-- `D1rec` at `t = 0` equals `condB` almost everywhere. -/
lemma D1rec_zero_eq_condB (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H) :
    ∀ m ≤ r, ∀ᵐ ω ∂brLaw P r, D1rec P π₀ H G 0 m ω = condB P π₀ H (r - m) (Function.uncurry G) ω := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hL := measurable_lfE π₀ hH
  intro m hm
  induction m with
  | zero =>
    filter_upwards with ω
    simp only [Nat.sub_zero, condB]
    have hspl : ∀ ω', spl ω ω' r = ω := fun ω' => funext fun i => by simp [spl, Nat.lt_succ_iff.1 i.2]
    simp_rw [hspl]
    simp only [Finset.Ioc_self]
    rw [integral_const, probReal_univ, one_smul, integral_tilted_eq]
    simp [D1rec, Hpert]
  | succ m ih =>
    have hm' : m < r := hm
    set j := r - m
    have hj1 : 1 ≤ j := by omega
    have hjr : j ≤ r := Nat.sub_le r m
    set k : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hjr⟩
    have hrm : r - (m + 1) = j - 1 := by omega
    have hih := ae_update P (ih hm'.le) k
    have hst := hfin.step m hm'
    have hleaf_m := measurable_leaf_avg π₀ hH hG
    have hleaf_b : ∀ ω, |∫ s, G ω s ∂π₀.tilted (H ω)| ≤ C := fun ω =>
      abs_leaf_avg_le π₀ (hH.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id))
        (hG.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id)) hC (hGb ω)
    filter_upwards [hih, hst, lintegral_Wprod_spl_ae' P π₀ hH hfin (by omega : j - 1 ≤ r)] with ω h1 hω hspl0
    rw [hrm]
    have hH0 : Hpert H G 0 = H := by funext ω' s; simp [Hpert]
    have hD1 : D1rec P π₀ H G 0 (m + 1) ω =
        ∫ z, Wt P (lfE π₀ H) j (Function.update ω k z) * condB P π₀ H j (Function.uncurry G) (Function.update ω k z) ∂P j := by
      simp only [D1rec, hH0]
      rw [← integral_const_mul]
      refine integral_congr_ae (h1.mono fun z hz => ?_)
      have hrm' : r - j = m := by omega
      have hst' : Integrable (fun z' => exp (gridZ r j * Xrec P (lfE π₀ H) (r - j) (Function.update ω k z'))) (P j) := by
        simpa only [hrm'] using hω
      have hwt := Wt_eq_ratio P π₀ H hj1 hjr hst' z
      simp only [hrm'] at hwt
      dsimp only [k]
      rw [hwt, hz, mul_assoc]
    rw [hD1]
    have hfm : Measurable fun ω' => Wprod P (lfE π₀ H) (j - 1) r (spl ω ω' (j - 1)) *
        ∫ s, G (spl ω ω' (j - 1)) s ∂π₀.tilted (H (spl ω ω' (j - 1))) :=
      ((measurable_Wprod P hL (j - 1) r).comp ((spl_mp_gen P (j - 1)).measurable.comp (measurable_const.prodMk measurable_id))).mul
        (hleaf_m.comp ((spl_mp_gen P (j - 1)).measurable.comp (measurable_const.prodMk measurable_id)))
    have hWint : Integrable (fun ω' => Wprod P (lfE π₀ H) (j - 1) r (spl ω ω' (j - 1))) (brLaw P r) := by
      refine ⟨((measurable_Wprod P hL (j - 1) r).comp ((spl_mp_gen P (j - 1)).measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Wprod_nonneg _ _ _ _ _), hspl0]
      exact ENNReal.one_lt_top
    have hint0 : Integrable (fun ω' => Wprod P (lfE π₀ H) (j - 1) r (spl ω ω' (j - 1)) *
        ∫ s, G (spl ω ω' (j - 1)) s ∂π₀.tilted (H (spl ω ω' (j - 1)))) (brLaw P r) :=
      (hWint.const_mul C).mono' hfm.aestronglyMeasurable (Eventually.of_forall fun ω' => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hleaf_b _) (Wprod_nonneg _ _ _ _ _))
    have hupd := brLaw_update P k
    have hupdm := measurable_update_prod (M := M) (r := r) k
    have hint2 : Integrable (fun q : Branch M r × M =>
        Wprod P (lfE π₀ H) (j - 1) r (spl ω (Function.update q.1 k q.2) (j - 1)) *
        ∫ s, G (spl ω (Function.update q.1 k q.2) (j - 1)) s ∂π₀.tilted (H (spl ω (Function.update q.1 k q.2) (j - 1))))
        ((brLaw P r).prod (P j)) := by
      have hi0 := hint0
      rw [← hupd] at hi0
      exact (integrable_map_measure hfm.aestronglyMeasurable hupdm.aemeasurable).1 hi0
    show _ = ∫ ω', Wprod P (lfE π₀ H) (j - 1) r (spl ω ω' (j - 1)) *
        ∫ s, G (spl ω ω' (j - 1)) s ∂π₀.tilted (H (spl ω ω' (j - 1))) ∂brLaw P r
    symm
    conv_lhs => rw [← hupd]
    rw [integral_map hupdm.aemeasurable hfm.aestronglyMeasurable, integral_prod_symm _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hspl : ∀ ω', spl ω (Function.update ω' k z) (j - 1) = spl (Function.update ω k z) ω' j := fun ω' => by
      funext i; simp only [spl]
      by_cases hi1 : (i : ℕ) ≤ j - 1
      · have hne : i ≠ k := fun hc => by rw [hc] at hi1; simp only [k] at hi1; omega
        have hi1' : (i : ℕ) ≤ j := by omega
        simp only [hi1, hi1', ite_true]; rw [Function.update_of_ne hne]
      · by_cases hi2 : (i : ℕ) = j
        · have hik : i = k := Fin.ext hi2
          have hi2' : (i : ℕ) ≤ j := by omega
          simp only [hi1, hi2', ite_false, ite_true]
          rw [hik, Function.update_self, Function.update_self]
        · have hne : i ≠ k := fun hc => hi2 (congrArg Fin.val hc)
          have hi2' : ¬ (i : ℕ) ≤ j := by omega
          simp only [hi1, hi2', ite_false]; rw [Function.update_of_ne hne]
    have hW : ∀ ω', Wprod P (lfE π₀ H) (j - 1) r (spl (Function.update ω k z) ω' j) =
        Wt P (lfE π₀ H) j (Function.update ω k z) * Wprod P (lfE π₀ H) j r (spl (Function.update ω k z) ω' j) := fun ω' => by
      have hsp : Wprod P (lfE π₀ H) (j - 1) r (spl (Function.update ω k z) ω' j) =
          Wt P (lfE π₀ H) j (spl (Function.update ω k z) ω' j) *
          Wprod P (lfE π₀ H) j r (spl (Function.update ω k z) ω' j) := by
        unfold Wprod
        rw [show Finset.Ioc (j - 1) r = insert j (Finset.Ioc j r) by
          ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
      have hwt : Wt P (lfE π₀ H) j (spl (Function.update ω k z) ω' j) = Wt P (lfE π₀ H) j (Function.update ω k z) :=
        Wt_congr_depth P (lfE π₀ H) hj1 hjr fun i hi => by simp [spl, hi]
      rw [hsp, hwt]
    simp_rw [hspl, hW, mul_assoc]
    rw [integral_const_mul]
    rfl

/-- **1-replica identity**: `E⟨G⟩ = oneB G` for every bounded measurable `G`. -/
theorem oneB_eq_repE (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H G : Branch M r → S → ℝ} {C : ℝ}
    (hH : Measurable (Function.uncurry H)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hGb : ∀ ω s, |G ω s| ≤ C) (hfin : RecFin P π₀ H) :
    ∫ x, ∫ c, G (br x.2 c.1) c.2 ∂gibbsT π₀ H x ∂treeLaw P = oneB P π₀ H (Function.uncurry G) := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have h1 := (deriv12_eq hr P π₀ hπ₀ hH hG hC hGb hfin).1
  have hL : ∫ x, G1gen π₀ H G 0 x ∂treeLaw P = ∫ x, ∫ c, G (br x.2 c.1) c.2 ∂gibbsT π₀ H x ∂treeLaw P := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : Hpert H G 0 = H := by funext ω s; simp [Hpert]
    simp [G1gen, this]
  rw [hL] at h1
  rw [h1]
  have hD := D1rec_zero_eq_condB P π₀ hπ₀ hH hG hC hGb hfin r le_rfl
  rw [integral_congr_ae hD, Nat.sub_self]
  have hmp := spl_mp_gen P (r := r) 0
  have hleaf_m := measurable_leaf_avg π₀ hH hG
  have hleaf_b : ∀ ω, |∫ s, G ω s ∂π₀.tilted (H ω)| ≤ C := fun ω =>
    abs_leaf_avg_le π₀ (hH.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id))
      (hG.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id)) hC (hGb ω)
  have hint := integrable_Wprod_mul P π₀ hH hfin (Nat.zero_le r) le_rfl hleaf_m hleaf_b
  have hint2 := hmp.integrable_comp_of_integrable hint
  have h1' : ∫ ω, condB P π₀ H 0 (Function.uncurry G) ω ∂brLaw P r =
      ∫ q : Branch M r × Branch M r, Wprod P (lfE π₀ H) 0 r (spl q.1 q.2 0) *
        ∫ s, G (spl q.1 q.2 0) s ∂π₀.tilted (H (spl q.1 q.2 0)) ∂(brLaw P r).prod (brLaw P r) :=
    (integral_prod _ hint2).symm
  rw [h1']
  have hmf : Measurable fun ω => Wprod P (lfE π₀ H) 0 r ω * ∫ s, G ω s ∂π₀.tilted (H ω) :=
    (measurable_Wprod P (measurable_lfE π₀ hH) 0 r).mul hleaf_m
  have h2' : ∫ q : Branch M r × Branch M r, Wprod P (lfE π₀ H) 0 r (spl q.1 q.2 0) *
      ∫ s, G (spl q.1 q.2 0) s ∂π₀.tilted (H (spl q.1 q.2 0)) ∂(brLaw P r).prod (brLaw P r) =
      ∫ ω, Wprod P (lfE π₀ H) 0 r ω * ∫ s, G ω s ∂π₀.tilted (H ω) ∂brLaw P r := by
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hmf.aestronglyMeasurable]
  rw [h2']
  unfold oneB
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Wprod_zero_r]; rfl

end Tower

/-! ### Rademacher marks and two-replica helpers -/

section Rad

/-- Rademacher probability measure on `Bool`. -/
def radM : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instRadM : IsProbabilityMeasure radM := by
  refine ⟨?_⟩
  simp only [radM, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- `±1` value of a Rademacher bit. -/
def radV (b : Bool) : ℝ := if b then 1 else -1

lemma integral_radM (f : Bool → ℝ) : ∫ b, f b ∂radM = (f true + f false) / 2 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [radM, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp only [smul_eq_mul]; ring

lemma integral_radV : ∫ b, radV b ∂radM = 0 := by rw [integral_radM]; norm_num [radV]

lemma radV_sq (b : Bool) : radV b ^ 2 = 1 := by cases b <;> norm_num [radV]

lemma abs_radV (b : Bool) : |radV b| = 1 := by cases b <;> norm_num [radV]

lemma integral_markLaw_rad (u v : List ℕ) :
    ∫ b : List ℕ → Bool, radV (b u) * radV (b v) ∂markLaw (fun _ => radM) = if u = v then 1 else 0 := by
  have : IsProbabilityMeasure (markLaw (fun _ => radM)) := by unfold markLaw; infer_instance
  by_cases h : u = v
  · subst h
    simp only [ite_true]
    have : (fun b : List ℕ → Bool => radV (b u) * radV (b u)) = fun _ => 1 := funext fun b => by
      rw [← sq, radV_sq]
    rw [this, integral_const, probReal_univ, one_smul]
  · simp only [h, ite_false]
    have hmap : (markLaw (fun _ => radM)).map (fun b : List ℕ → Bool => (b u, b v)) = radM.prod radM := by
      classical
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply ((measurable_pi_apply u).prodMk (measurable_pi_apply v)) (hs.prod ht)]
      set I : Finset (List ℕ) := {u, v}
      set T : List ℕ → Set Bool := fun w => if w = u then s else if w = v then t else Set.univ
      have hpre : (fun b : List ℕ → Bool => (b u, b v)) ⁻¹' (s ×ˢ t) = (I : Set (List ℕ)).pi T := by
        ext b
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, I, Finset.mem_insert,
          Finset.mem_singleton, T]
        constructor
        · rintro ⟨hu, hv⟩ w (rfl | rfl)
          · simpa using hu
          · simpa [Ne.symm h] using hv
        · intro hw
          exact ⟨by simpa using hw u (Or.inl rfl), by simpa [Ne.symm h] using hw v (Or.inr rfl)⟩
      rw [hpre, markLaw, Measure.infinitePi_pi _ (fun w _ => by simp only [T]; split_ifs <;> simp_all),
        Finset.prod_pair h]
      simp [T, Ne.symm h]
    have hf : Measurable fun p : Bool × Bool => radV p.1 * radV p.2 := by fun_prop
    have hproj : Measurable fun b : List ℕ → Bool => (b u, b v) :=
      (measurable_pi_apply u).prodMk (measurable_pi_apply v)
    have heq : ∫ b : List ℕ → Bool, radV (b u) * radV (b v) ∂markLaw (fun _ => radM) =
        ∫ p : Bool × Bool, radV p.1 * radV p.2 ∂(markLaw (fun _ => radM)).map (fun b => (b u, b v)) :=
      (integral_map (f := fun p : Bool × Bool => radV p.1 * radV p.2)
        hproj.aemeasurable hf.aestronglyMeasurable).symm
    rw [heq, hmap, integral_prod_mul, integral_radV, mul_zero]

lemma le_meet_iff {r l : ℕ} (hl : l ≤ r) (γ γ' : Leaf r) :
    l ≤ meet γ γ' ↔ anc γ l = anc γ' l := by
  constructor
  · intro h
    have hspec : anc γ (meet γ γ') = anc γ' (meet γ γ') :=
      Nat.findGreatest_spec (P := fun k => anc γ k = anc γ' k) (Nat.zero_le r) (by simp [anc])
    have := congrArg (List.take l) hspec
    simpa only [anc, List.take_take, min_eq_left h] using this
  · intro h
    exact Nat.le_findGreatest hl h

lemma meet_le {r : ℕ} (γ γ' : Leaf r) : meet γ γ' ≤ r :=
  Nat.findGreatest_le r

end Rad

section TwoHelpers

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

lemma condPair_prod_fn (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ)
    (f g : Branch M r × S → ℝ) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => f x * g y) ω = condB P π₀ H l f ω * condB P π₀ H l g ω := by
  unfold condPair condB
  have h1 : ∀ x : Branch M r × S,
      (∫ ω', (∏ i ∈ Finset.Ioc l r, Wt P (lfE π₀ H) i (spl ω ω' l)) *
        ∫ s, f x * g (spl ω ω' l, s) ∂π₀.tilted (H (spl ω ω' l)) ∂brLaw P r) =
      f x * ∫ ω', (∏ i ∈ Finset.Ioc l r, Wt P (lfE π₀ H) i (spl ω ω' l)) *
        ∫ s, g (spl ω ω' l, s) ∂π₀.tilted (H (spl ω ω' l)) ∂brLaw P r := fun x => by
    simp_rw [integral_const_mul, ← mul_assoc, mul_comm _ (f x), mul_assoc, integral_const_mul]
  simp_rw [h1, integral_mul_const, ← mul_assoc, integral_mul_const]

/-- Projection of a `M × Bool` branch to `M`. -/
def brFst (ω' : Branch (M × Bool) r) : Branch M r := fun i => (ω' i).1

lemma measurable_brFst : Measurable (brFst (M := M) (r := r)) :=
  measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)

lemma brLaw_prod_map_fst (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] :
    (brLaw (fun l => (P l).prod radM) r).map brFst = brLaw P r := by
  symm
  unfold brLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_brFst (MeasurableSet.univ_pi hs)]
  have hpre : brFst ⁻¹' Set.univ.pi s = Set.univ.pi fun i : Fin (r + 1) => s i ×ˢ Set.univ := by
    ext ω'; simp [brFst]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => by rw [Measure.prod_prod, measure_univ, mul_one]

lemma xrec_prod_fst (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (L : Branch M r → ℝ) :
    ∀ m ≤ r, ∀ ω' : Branch (M × Bool) r,
      Xrec (fun l => (P l).prod radM) (fun ω => L (brFst ω)) m ω' = Xrec P L m (brFst ω')
  | 0, _, _ => rfl
  | m + 1, hm, ω' => by
      simp only [Xrec]
      have h1 : ∀ z : M × Bool,
          Xrec (fun l => (P l).prod radM) (fun ω => L (brFst ω)) m
            (Function.update ω' ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) =
          Xrec P L m (Function.update (brFst ω') ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z.1) := fun z => by
        rw [xrec_prod_fst P L m (by omega)]
        congr 1; funext i; by_cases h : i = ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ <;> simp [brFst, h]
      simp_rw [h1]
      rw [MeasureTheory.integral_fun_fst (f := fun z => exp (gridZ r (r - m) * Xrec P L m
        (Function.update (brFst ω') ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z))),
        probReal_univ, one_smul]

lemma Wt_prod_fst (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (L : Branch M r → ℝ)
    {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) (ω' : Branch (M × Bool) r) :
    Wt (fun l => (P l).prod radM) (fun ω => L (brFst ω)) i ω' = Wt P L i (brFst ω') := by
  simp only [Wt, xrec_prod_fst P L (r - i) (Nat.sub_le r i), xrec_prod_fst P L (r - i + 1) (by omega)]

lemma Wprod_prod_fst (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (L : Branch M r → ℝ)
    {a b : ℕ} (hbr : b ≤ r) (ω' : Branch (M × Bool) r) :
    Wprod (fun l => (P l).prod radM) (fun ω => L (brFst ω)) a b ω' = Wprod P L a b (brFst ω') := by
  unfold Wprod
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_Ioc] at hi
  exact Wt_prod_fst P L (by omega) (by omega) ω'

lemma recFin_prod_fst (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) [IsFiniteMeasure π₀]
    {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) :
    RecFin (fun l => (P l).prod radM) π₀ (fun ω' s => H (brFst ω') s) := by
  have hmap := brLaw_prod_map_fst (r := r) P
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · have h1 := hfin.leaf
    rw [← hmap] at h1
    exact ae_of_ae_map measurable_brFst.aemeasurable h1
  · have h1 := hfin.step m hm
    rw [← hmap] at h1
    filter_upwards [ae_of_ae_map measurable_brFst.aemeasurable h1] with ω' hω'
    have heq : (fun z : M × Bool => exp (gridZ r (r - m) * Xrec (fun l => (P l).prod radM)
          (lfE π₀ fun ω' s => H (brFst ω') s) m (Function.update ω' ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z))) =
        fun z => exp (gridZ r (r - m) * Xrec P (lfE π₀ H) m
          (Function.update (brFst ω') ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z.1)) := by
      funext z; congr 2
      have hlf : lfE π₀ (fun ω s => H (brFst ω) s) = fun ω => lfE π₀ H (brFst ω) := rfl
      rw [hlf, xrec_prod_fst P (lfE π₀ H) m hm.le]
      congr 1; funext i; by_cases h : i = ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ <;> simp [brFst, h]
    rw [heq]
    exact hω'.comp_fst radM
  · have hlf : lfE π₀ (fun ω s => H (brFst ω) s) = fun ω => lfE π₀ H (brFst ω) := rfl
    have heq : Xrec (fun l => (P l).prod radM) (lfE π₀ fun ω s => H (brFst ω) s) r =
        fun ω' => Xrec P (lfE π₀ H) r (brFst ω') := funext fun ω' => by
      rw [hlf, xrec_prod_fst P (lfE π₀ H) r le_rfl]
    rw [heq]
    have h1 := hfin.root
    rw [← hmap] at h1
    exact (integrable_map_measure (measurable_Xrec P (measurable_lfE π₀ hH) r).aestronglyMeasurable
      measurable_brFst.aemeasurable).1 h1

/-- Integral over `Measure.pi (fun _ : Fin 2 => μ)` as an iterated integral. -/
lemma integral_pi_fin2 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → α → ℝ} (hF : Measurable (Function.uncurry F)) {C : ℝ} (hFb : ∀ x y, |F x y| ≤ C) :
    ∫ c : Fin 2 → α, F (c 0) (c 1) ∂(Measure.pi fun _ : Fin 2 => μ) = ∫ x, ∫ y, F x y ∂μ ∂μ := by
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have heq : (Measure.pi fun _ : Fin 2 => μ) = (μ.prod μ).map (MeasurableEquiv.piFinTwo (fun _ => α)).symm :=
    hmp.symm.map_eq.symm
  have hpair : Measurable fun c : Fin 2 → α => (c 0, c 1) :=
    (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
  have hFm : Measurable fun c : Fin 2 → α => F (c 0) (c 1) := hF.comp hpair
  rw [heq, integral_map (MeasurableEquiv.piFinTwo (fun _ => α)).symm.measurable.aemeasurable
    hFm.aestronglyMeasurable]
  have hi : Integrable (fun p : α × α => F p.1 p.2) (μ.prod μ) :=
    (integrable_const C).mono' hF.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hFb p.1 p.2)
  simpa [MeasurableEquiv.piFinTwo] using integral_prod (fun p : α × α => F p.1 p.2) hi

/-- Measurability of the double `lintegral` over `treeMeas × treeMeas`. -/
lemma measurable_lintegral_treeMeas2 {X : Type*} [MeasurableSpace X] (π₀ : Measure S) [SFinite π₀]
    {E : X → List ℕ → ℝ} (hE : Measurable E) {F : X → (Leaf r × S) → (Leaf r × S) → ℝ≥0∞}
    (hF : ∀ γ₁ γ₂, Measurable fun p : (X × S) × S => F p.1.1 (γ₁, p.1.2) (γ₂, p.2)) :
    Measurable fun x => ∫⁻ c₁, ∫⁻ c₂, F x c₁ c₂ ∂treeMeas r (E x) π₀ ∂treeMeas r (E x) π₀ := by
  refine measurable_lintegral_treeMeas π₀ hE fun γ₁ => ?_
  exact measurable_lintegral_treeMeas π₀ (hE.comp measurable_fst) fun γ₂ => hF γ₁ γ₂

/-- Probability measure helper for `gibbsT π₀ H ω` from `treeMeas_good_ae`. -/
lemma gibbsT_prob_of_good {e : List ℕ → ℝ} {m : List ℕ → M} {π₀ : Measure S} {H : Branch M r → S → ℝ}
    (hInt : Integrable (fun c : Leaf r × S => exp (H (br m c.1) c.2)) (treeMeas r e π₀))
    (hZ0 : 0 < ∫ c : Leaf r × S, exp (H (br m c.1) c.2) ∂treeMeas r e π₀) :
    IsProbabilityMeasure (gibbsT π₀ H (e, m)) := by
  have hne : treeMeas r e π₀ ≠ 0 := by
    intro h0; rw [h0, integral_zero_measure] at hZ0; exact lt_irrefl 0 hZ0
  have : NeZero (treeMeas r e π₀) := ⟨hne⟩
  exact isProbabilityMeasure_tilted hInt

/-- Integrability of the 2-replica inner Gibbs average over `treeLaw P` for any bounded measurable `Φ`. -/
lemma integrable_repE2_inner (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {Φ : Leaf r → Leaf r → (Branch M r × S) → (Branch M r × S) → ℝ} {C : ℝ}
    (hΦ : ∀ γ₁ γ₂, Measurable (Function.uncurry (Φ γ₁ γ₂))) (hC : 0 ≤ C)
    (hΦb : ∀ γ₁ γ₂ x y, |Φ γ₁ γ₂ x y| ≤ C) :
    Integrable (fun ω => ∫ c : Fin 2 → Leaf r × S,
      Φ (c 0).1 (c 1).1 (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2)
      ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) (treeLaw P) := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have : IsProbabilityMeasure (treeLaw P) := by unfold treeLaw; infer_instance
  set fZ : (List ℕ → ℝ) × (List ℕ → M) → ℝ := fun x =>
    (∫⁻ c, ENNReal.ofReal (exp (H (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀).toReal
  set fPos : (List ℕ → ℝ) × (List ℕ → M) → ℝ := fun x =>
    (∫⁻ c₁, ∫⁻ c₂, ENNReal.ofReal (exp (H (br x.2 c₁.1) c₁.2) * exp (H (br x.2 c₂.1) c₂.2) *
      Φ c₁.1 c₂.1 (br x.2 c₁.1, c₁.2) (br x.2 c₂.1, c₂.2)) ∂treeMeas r x.1 π₀ ∂treeMeas r x.1 π₀).toReal
  set fNeg : (List ℕ → ℝ) × (List ℕ → M) → ℝ := fun x =>
    (∫⁻ c₁, ∫⁻ c₂, ENNReal.ofReal (-(exp (H (br x.2 c₁.1) c₁.2) * exp (H (br x.2 c₂.1) c₂.2) *
      Φ c₁.1 c₂.1 (br x.2 c₁.1, c₁.2) (br x.2 c₂.1, c₂.2))) ∂treeMeas r x.1 π₀ ∂treeMeas r x.1 π₀).toReal
  have hfZ : Measurable fZ := ENNReal.measurable_toReal.comp <|
    measurable_lintegral_treeMeas π₀ measurable_fst fun γ =>
      (hH.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).exp.ennreal_ofReal
  have hterm_m : ∀ γ₁ γ₂, Measurable fun p : (((List ℕ → ℝ) × (List ℕ → M)) × S) × S =>
      exp (H (br p.1.1.2 γ₁) p.1.2) * exp (H (br p.1.1.2 γ₂) p.2) *
        Φ γ₁ γ₂ (br p.1.1.2 γ₁, p.1.2) (br p.1.1.2 γ₂, p.2) := fun γ₁ γ₂ => by
    have hb1 : Measurable fun p : (((List ℕ → ℝ) × (List ℕ → M)) × S) × S => (br p.1.1.2 γ₁, p.1.2) :=
      ((measurable_br γ₁).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)
    have hb2 : Measurable fun p : (((List ℕ → ℝ) × (List ℕ → M)) × S) × S => (br p.1.1.2 γ₂, p.2) :=
      ((measurable_br γ₂).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd
    exact ((hH.comp hb1).exp.mul (hH.comp hb2).exp).mul ((hΦ γ₁ γ₂).comp (hb1.prodMk hb2))
  have hfPos : Measurable fPos := ENNReal.measurable_toReal.comp <|
    measurable_lintegral_treeMeas2 π₀ measurable_fst fun γ₁ γ₂ => (hterm_m γ₁ γ₂).ennreal_ofReal
  have hfNeg : Measurable fNeg := ENNReal.measurable_toReal.comp <|
    measurable_lintegral_treeMeas2 π₀ measurable_fst fun γ₁ γ₂ => (hterm_m γ₁ γ₂).neg.ennreal_ofReal
  have hae : ∀ᵐ ω ∂treeLaw P,
      (∫ c : Fin 2 → Leaf r × S, Φ (c 0).1 (c 1).1 (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2)
        ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) = (fZ ω)⁻¹ ^ 2 * (fPos ω - fNeg ω) ∧
      |∫ c : Fin 2 → Leaf r × S, Φ (c 0).1 (c 1).1 (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2)
        ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)| ≤ C := by
    filter_upwards [(treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2] with ω ⟨hInt, hZ0, hfinM⟩
    have : IsFiniteMeasure (treeMeas r ω.1 π₀) := hfinM
    have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hInt hZ0
    have hFm : Measurable fun p : (Leaf r × S) × (Leaf r × S) =>
        Φ p.1.1 p.2.1 (br ω.2 p.1.1, p.1.2) (br ω.2 p.2.1, p.2.2) := by
      have h1 : Measurable fun p : (Leaf r × Leaf r) × (S × S) =>
          Φ p.1.1 p.1.2 (br ω.2 p.1.1, p.2.1) (br ω.2 p.1.2, p.2.2) :=
        measurable_from_prod_countable_right fun q => by
          have hp : Measurable fun y : S × S => ((br ω.2 q.1, y.1), (br ω.2 q.2, y.2)) :=
            (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
          exact (hΦ q.1 q.2).comp hp
      exact h1.comp (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    have hpi := integral_pi_fin2 (gibbsT π₀ H ω) (F := fun c₁ c₂ => Φ c₁.1 c₂.1 (br ω.2 c₁.1, c₁.2) (br ω.2 c₂.1, c₂.2))
      hFm (fun c₁ c₂ => hΦb _ _ _ _)
    have hZeq : ∫ c, exp (H (br ω.2 c.1) c.2) ∂treeMeas r ω.1 π₀ = fZ ω :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le) hInt.aestronglyMeasurable
    have hInt2 : Integrable (fun p : (Leaf r × S) × (Leaf r × S) =>
        exp (H (br ω.2 p.1.1) p.1.2) * exp (H (br ω.2 p.2.1) p.2.2) *
          Φ p.1.1 p.2.1 (br ω.2 p.1.1, p.1.2) (br ω.2 p.2.1, p.2.2))
        ((treeMeas r ω.1 π₀).prod (treeMeas r ω.1 π₀)) :=
      ((hInt.mul_prod hInt).const_mul C).mono'
        (((hInt.aestronglyMeasurable.comp_fst).mul (hInt.aestronglyMeasurable.comp_snd)).mul hFm.aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (exp_pos _) (exp_pos _)), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hΦb _ _ _ _) (mul_pos (exp_pos _) (exp_pos _)).le)
    have hPNeq : ∫ p : (Leaf r × S) × (Leaf r × S),
        exp (H (br ω.2 p.1.1) p.1.2) * exp (H (br ω.2 p.2.1) p.2.2) *
          Φ p.1.1 p.2.1 (br ω.2 p.1.1, p.1.2) (br ω.2 p.2.1, p.2.2)
        ∂(treeMeas r ω.1 π₀).prod (treeMeas r ω.1 π₀) = fPos ω - fNeg ω := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt2]
      have hHe : Measurable fun c : Leaf r × S => exp (H (br ω.2 c.1) c.2) :=
        measurable_leafProd (F := fun c => exp (H (br ω.2 c.1) c.2)) fun γ =>
          (hH.comp (f := fun s : S => (br ω.2 γ, s)) (measurable_const.prodMk measurable_id)).exp
      have hm1 : Measurable fun p : (Leaf r × S) × (Leaf r × S) =>
          ENNReal.ofReal (exp (H (br ω.2 p.1.1) p.1.2) * exp (H (br ω.2 p.2.1) p.2.2) *
            Φ p.1.1 p.2.1 (br ω.2 p.1.1, p.1.2) (br ω.2 p.2.1, p.2.2)) :=
        ENNReal.measurable_ofReal.comp (((hHe.comp measurable_fst).mul (hHe.comp measurable_snd)).mul hFm)
      have hm2 : Measurable fun p : (Leaf r × S) × (Leaf r × S) =>
          ENNReal.ofReal (-(exp (H (br ω.2 p.1.1) p.1.2) * exp (H (br ω.2 p.2.1) p.2.2) *
            Φ p.1.1 p.2.1 (br ω.2 p.1.1, p.1.2) (br ω.2 p.2.1, p.2.2))) :=
        ENNReal.measurable_ofReal.comp (((hHe.comp measurable_fst).mul (hHe.comp measurable_snd)).mul hFm).neg
      rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
    have heq : (∫ c : Fin 2 → Leaf r × S, Φ (c 0).1 (c 1).1 (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2)
        ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) = (fZ ω)⁻¹ ^ 2 * (fPos ω - fNeg ω) := by
      rw [hpi, ← hPNeq, integral_prod _ hInt2]
      simp_rw [gibbsT, integral_tilted_eq, hZeq]
      rw [sq, mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun c₁ => ?_)
      dsimp only
      rw [← mul_assoc, mul_comm (exp _) (fZ ω)⁻¹, mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun c₂ => by ring)
    refine ⟨heq, ?_⟩
    calc |∫ c : Fin 2 → Leaf r × S, Φ (c 0).1 (c 1).1 (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2)
            ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)|
        ≤ ∫ c : Fin 2 → Leaf r × S, |Φ (c 0).1 (c 1).1 (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2)|
            ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin 2 → Leaf r × S, C ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
            (Eventually.of_forall fun c => hΦb _ _ _ _)
      _ = C := by simp
  exact (integrable_const C).mono'
    (((hfZ.inv.pow_const 2).mul (hfPos.sub hfNeg)).aestronglyMeasurable.congr (hae.mono fun _ h => h.1.symm))
    (hae.mono fun _ h => by rw [Real.norm_eq_abs]; exact h.2)

end TwoHelpers

end GaussianComparison.Cascade
