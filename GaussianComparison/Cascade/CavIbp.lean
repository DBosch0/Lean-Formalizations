/-
Paper V, tools for `app:cavity`: Gaussian integration by parts for a Gibbs measure on a countable set whose exponent is a
linear function of independent standard Gaussians, tested against *another* linear function (`cross_ibp`).

`lc ξ a = Σ_j a_j ξ_j` for a finitely supported `a`. For the Gibbs measure `G_ξ ∝ e^{h(c) + ⟨a(c),ξ⟩} m(dc)`,
`E⟨⟨a'(c),ξ⟩⟩ = E⟨a'(c¹)·a(c¹) − a'(c¹)·a(c²)⟩`, and `E⟨|⟨a'(c),ξ⟩|⟩` is finite, with a bound that depends only on
`sup|a|` and `sup|a'|`.

Everything here is proved.
-/
import GaussianComparison.Cascade.GGIbpMain
import GaussianComparison.Cascade.GibbsInterpRand

open MeasureTheory ProbabilityTheory Finset Real
open GaussianComparison.Cascade.GGIbp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Finite linear combinations -/

section Lc

variable {J : Type*}

/-- `⟨a, ξ⟩ = Σ_j a_j ξ_j`. -/
def lc (ξ : J → ℝ) : (J →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ ξ

lemma lc_def (ξ : J → ℝ) (a : J →₀ ℝ) : lc ξ a = a.sum fun j x => x * ξ j := by
  simp [lc, Finsupp.linearCombination_apply]

lemma lc_eq (ξ : J → ℝ) (a : J →₀ ℝ) {s : Finset J} (hs : a.support ⊆ s) : lc ξ a = ∑ j ∈ s, a j * ξ j := by
  rw [lc_def]; exact Finsupp.sum_of_support_subset _ hs _ fun _ _ => zero_mul _

@[simp] lemma lc_single (ξ : J → ℝ) (j : J) (x : ℝ) : lc ξ (Finsupp.single j x) = x * ξ j := by
  simp [lc]

lemma lc_add_left (ξ η : J → ℝ) (a : J →₀ ℝ) : lc (fun j => ξ j + η j) a = lc ξ a + lc η a := by
  simp only [lc_def, Finsupp.sum, mul_add, Finset.sum_add_distrib]

lemma lc_smul_left (t : ℝ) (ξ : J → ℝ) (a : J →₀ ℝ) : lc (fun j => t * ξ j) a = t * lc ξ a := by
  simp only [lc_def, Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma lc_comm (a b : J →₀ ℝ) : lc a b = lc b a := by
  classical
  rw [lc_eq a b (s := a.support ∪ b.support) Finset.subset_union_right,
    lc_eq b a (s := a.support ∪ b.support) Finset.subset_union_left]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma lc_self_nonneg (a : J →₀ ℝ) : 0 ≤ lc a a := by
  rw [lc_def]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma lc_self_eq_zero {a : J →₀ ℝ} (h : lc a a = 0) : a = 0 := by
  rw [lc_def, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _] at h
  ext j
  by_cases hj : j ∈ a.support
  · exact mul_self_eq_zero.1 (h j hj)
  · simpa using hj

/-- Cauchy–Schwarz. -/
lemma lc_sq_le (a b : J →₀ ℝ) : lc a b ^ 2 ≤ lc a a * lc b b := by
  classical
  rw [lc_eq a b (s := a.support ∪ b.support) Finset.subset_union_right,
    lc_eq a a (s := a.support ∪ b.support) Finset.subset_union_left,
    lc_eq b b (s := a.support ∪ b.support) Finset.subset_union_right]
  have := Finset.sum_mul_sq_le_sq_mul_sq (a.support ∪ b.support) (fun j => a j) (fun j => b j)
  simp only [← pow_two]
  convert this using 2
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma lc_abs_le {a b : J →₀ ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : lc a a ≤ A ^ 2) (hb : lc b b ≤ B ^ 2) :
    |lc a b| ≤ A * B := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (lc_sq_le a b).trans (mul_le_mul ha hb (lc_self_nonneg _) (sq_nonneg _))

@[fun_prop] lemma measurable_lc (a : J →₀ ℝ) : Measurable fun ξ : J → ℝ => lc ξ a := by
  simp only [lc_def, Finsupp.sum]; fun_prop

/-- A change of the index set. -/
lemma lc_mapDomain {I : Type*} {f : J → I} (ξ : I → ℝ) (a : J →₀ ℝ) :
    lc ξ (a.mapDomain f) = lc (fun j => ξ (f j)) a := by
  simp only [lc, Finsupp.linearCombination_mapDomain]; rfl

end Lc

/-! ### The Gibbs measure -/

section Gibbs

variable {C J : Type*} [MeasurableSpace C] (m : Measure C) (h : C → ℝ) (a : C → J →₀ ℝ)

/-- The exponent. -/
def HL (ξ : J → ℝ) (c : C) : ℝ := h c + lc ξ (a c)

/-- The partition function. -/
def ZL (ξ : J → ℝ) : ℝ := ∫ c, exp (HL h a ξ c) ∂m

/-- The density of the Gibbs measure at `c`. -/
def Ps (c : C) (ξ : J → ℝ) : ℝ := exp (HL h a ξ c) / ZL m h a ξ

/-- `∫ (u·a(c)) e^{H} dm`. -/
def KL (u : J → ℝ) (ξ : J → ℝ) : ℝ := ∫ c, lc u (a c) * exp (HL h a ξ c) ∂m

lemma ZL_nonneg (ξ : J → ℝ) : 0 ≤ ZL m h a ξ := integral_nonneg fun _ => (exp_pos _).le

lemma Ps_nonneg (c : C) (ξ : J → ℝ) : 0 ≤ Ps m h a c ξ := div_nonneg (exp_pos _).le (ZL_nonneg _ _ _ _)

end Gibbs

section Line

variable {C : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C] (m : Measure C) [IsProbabilityMeasure m]
  (h : C → ℝ) (a : C → ℕ →₀ ℝ)

lemma measurable_HL2 {J : Type*} (a : C → J →₀ ℝ) : Measurable fun q : (J → ℝ) × C => HL h a q.1 q.2 := by
  refine measurable_from_prod_countable_left fun c => ?_
  exact (measurable_lc (a c)).const_add (h c)

lemma measurable_ZL {J : Type*} (a : C → J →₀ ℝ) : Measurable (ZL m h a) :=
  ((measurable_HL2 h a).exp.stronglyMeasurable.integral_prod_right).measurable

lemma measurable_KL {J : Type*} (a : C → J →₀ ℝ) (u : J → ℝ) : Measurable (KL m h a u) := by
  have : Measurable fun q : (J → ℝ) × C => lc u (a q.2) * exp (HL h a q.1 q.2) :=
    ((measurable_of_countable fun c => lc u (a c)).comp measurable_snd).mul (measurable_HL2 h a).exp
  exact (this.stronglyMeasurable.integral_prod_right).measurable

lemma measurable_Ps {J : Type*} (a : C → J →₀ ℝ) (c : C) : Measurable (Ps m h a c) := by
  have : Measurable fun ξ => HL h a ξ c := (measurable_HL2 h a).comp (measurable_id.prodMk measurable_const)
  exact this.exp.div (measurable_ZL m h a)

variable {m h a}

lemma HL_line (u : ℕ →₀ ℝ) (t : ℝ) (y : ℕ → ℝ) (c : C) :
    HL h a (fun j => t * u j + y j) c = HL h a y c + t * lc u (a c) := by
  unfold HL; rw [lc_add_left, lc_smul_left]; ring

lemma lin_eq_lc (u : ℕ →₀ ℝ) {N : ℕ} (hN : u.support ⊆ range N) (ξ : ℕ → ℝ) : lin u N ξ = lc ξ u :=
  (lc_eq ξ u hN).symm

/-- **Integration by parts in a direction `u`**, at a fixed point `c₀`. -/
theorem cross_x (u : ℕ →₀ ℝ) (hu1 : lc u u = 1) {A : ℝ} (hA0 : 0 < A) (hk : ∀ c, |lc u (a c)| ≤ A) (c₀ : C)
    (hΨ : Integrable (Ps m h a c₀) Γ) :
    Integrable (fun ξ => lc ξ u * Ps m h a c₀ ξ) Γ ∧
    ∫ ξ, |lc ξ u| * Ps m h a c₀ ξ ∂Γ ≤ Mc (2 * A) * ∫ ξ, Ps m h a c₀ ξ ∂Γ ∧
    ∫ ξ, lc ξ u * Ps m h a c₀ ξ ∂Γ = ∫ ξ, (lc u (a c₀) - KL m h a u ξ / ZL m h a ξ) * Ps m h a c₀ ξ ∂Γ := by
  obtain ⟨N, hN⟩ : ∃ N, u.support ⊆ range N := ⟨u.support.sup id + 1, fun j hj => Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  have hN' : ∀ j, N ≤ j → u j = 0 := fun j hj => by
    by_contra h0; exact absurd (Finset.mem_range.1 (hN (Finsupp.mem_support_iff.2 h0))) (by omega)
  have hu : ∑ j ∈ range N, u j ^ 2 = 1 := by
    rw [← hu1, lc_eq u u hN]; exact Finset.sum_congr rfl fun j _ => pow_two _
  set ν := Γ.map (perp u N) with hν
  set μ2 := (gaussianReal 0 1).prod ν with hμ2
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.map_apply (measurable_perp u N) MeasurableSet.univ]; simp⟩
  set k : C → ℝ := fun c => lc u (a c) / A with hk_def
  have hkm : Measurable k := measurable_of_countable _
  have hk1 : ∀ c, |k c| ≤ 1 := fun c => by
    simp only [hk_def]; rw [abs_div, abs_of_pos hA0]; exact (div_le_one hA0).2 (hk c)
  have hAk : ∀ c, A * k c = lc u (a c) := fun c => by simp only [hk_def]; field_simp
  set c := 2 * A with hc_def
  have hc : 0 ≤ c := by positivity
  set D := ∫ t', exp (-(2 * c) * |t'|) ∂(gaussianReal 0 1) with hD_def
  have hD := Dc_pos c
  set w : (ℕ → ℝ) → C → ℝ := fun y c => exp (HL h a y c)
  have hwp : ∀ y c, 0 < w y c := fun _ _ => exp_pos _
  have eH : ∀ t y c, exp (HL h a (fun j => t * u j + y j) c) = w y c * exp (A * t * k c) := fun t y c => by
    rw [HL_line, exp_add, ← hAk]; congr 2; ring
  have eZ : ∀ t y, ZL m h a (fun j => t * u j + y j) = Zt m (w y) k A t := fun t y => by
    unfold ZL Zt; exact integral_congr_ae (Filter.Eventually.of_forall fun c => eH t y c)
  have eK : ∀ t y, KL m h a u (fun j => t * u j + y j) = A * Kt m (w y) k A t := fun t y => by
    unfold KL Kt; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => by
      dsimp only; rw [eH t y c, ← hAk]; ring)
  have hL : |k c₀| ≤ ((1 : ℕ) : ℝ) := by simpa using hk1 c₀
  have eΨ : ∀ t y, Ps m h a c₀ (fun j => t * u j + y j) = ft m (w y) k A (w y c₀) (k c₀) 1 t := fun t y => by
    unfold Ps ft; rw [eH, eZ, pow_one]
  have hΨm := measurable_Ps m h a c₀
  have hΨ0 := Ps_nonneg m h a c₀
  set G : ℝ × (ℕ → ℝ) → ℝ := fun p => Ps m h a c₀ (lift u p) with hG_def
  have hGm : Measurable G := hΨm.comp (measurable_lift u)
  have hG0 : ∀ p, 0 ≤ G p := fun p => hΨ0 _
  have hGl : ∀ t y, G (t, y) = ft m (w y) k A (w y c₀) (k c₀) 1 t := fun t y => eΨ t y
  have hGi : Integrable G μ2 := (transfer u N hu hN' hΨm).1.1 hΨ
  set g : (ℕ → ℝ) → ℝ := fun y => ∫ t, G (t, y) ∂(gaussianReal 0 1) with hg_def
  have hgi : Integrable g ν := hGi.integral_prod_right
  have hcs : c = 2 * ((1 : ℕ) : ℝ) * |A| := by rw [abs_of_pos hA0, hc_def]; simp
  have hzero : ∀ y, ¬ Integrable (w y) m → ∀ t, G (t, y) = 0 := fun y hy t => by
    rw [hGl]; unfold ft
    have : Zt m (w y) k A t = 0 := by
      unfold Zt
      refine integral_undef fun hi => hy ?_
      refine (hi.const_mul (exp (A * |t|))).mono' (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun c => ?_)
      rw [Real.norm_of_nonneg (hwp y c).le]
      have h1 : 1 ≤ exp (A * |t|) * exp (A * t * k c) := by
        rw [← exp_add]
        refine one_le_exp ?_
        have : |A * t * k c| ≤ A * |t| := by
          rw [abs_mul, abs_mul, abs_of_pos hA0]
          exact mul_le_of_le_one_right (by positivity) (hk1 c)
        linarith [neg_abs_le (A * t * k c)]
      nlinarith [hwp y c]
    rw [this]; simp
  have hpt : ∀ t y, |t| * G (t, y) ≤ |t| * exp (c * |t|) / D * g y := fun t y => by
    by_cases hy : Integrable (w y) m
    · have hA : 0 ≤ w y c₀ := (hwp y c₀).le
      have hfi := integrable_ft (b := A) hy (hwp y) hkm hk1 hA hL
      have hfi' : Integrable (ft m (w y) k A (w y c₀) (k c₀) 1) (gaussianReal 0 1) :=
        hfi.mono' (continuous_ft (b := A) hy (hwp y) hkm hk1 _ (k c₀) 1).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_of_nonneg (ft_nonneg (b := A) (L := k c₀) hy (hwp y) hkm hk1 hA 1 t)]
            exact le_mul_of_one_le_left (ft_nonneg (b := A) (L := k c₀) hy (hwp y) hkm hk1 hA 1 t)
              (by linarith [abs_nonneg t]))
      have hb := pt_bound (fun t => ft_nonneg (b := A) (L := k c₀) hy (hwp y) hkm hk1 hA 1 t) hfi' hc
        (fun t t' => by rw [hcs]; exact ft_le (b := A) hy (hwp y) hkm hk1 hA hL t t') t
      have hgy : g y = ∫ t, ft m (w y) k A (w y c₀) (k c₀) 1 t ∂(gaussianReal 0 1) := by
        simp only [hg_def, hGl]
      rw [hgy, hGl, mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      rw [div_mul_eq_mul_div, le_div_iff₀ hD]
      exact hb
    · have h0 := hzero y hy
      have : g y = 0 := by simp only [hg_def, h0, integral_zero]
      rw [h0, this]; simp
  have hB : Integrable (fun p : ℝ × (ℕ → ℝ) => |p.1| * exp (c * |p.1|) / D * g p.2) μ2 :=
    ((integrable_abs_mul_exp_abs c).div_const D).mul_prod hgi
  have htG : Integrable (fun p : ℝ × (ℕ → ℝ) => p.1 * G p) μ2 :=
    hB.mono' (measurable_fst.mul hGm).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hG0 p)]; exact hpt p.1 p.2)
  have hlin0 : ∀ᵐ p ∂μ2, lin u N p.2 = 0 := by
    have h1 : ∀ᵐ y ∂ν, lin u N y = 0 := by
      rw [hν, ae_map_iff (measurable_perp u N).aemeasurable (measurableSet_eq_fun (measurable_lin u N)
        measurable_const)]
      exact Filter.Eventually.of_forall fun ξ => lin_perp u N hu ξ
    have h2 : (μ2.map Prod.snd) = ν := by rw [hμ2, Measure.map_snd_prod]; simp
    exact ae_of_ae_map measurable_snd.aemeasurable (h2 ▸ h1)
  have hYl : ∀ p : ℝ × (ℕ → ℝ), lc (lift u p) u = p.1 + lin u N p.2 := fun p => by
    rw [show lift u p = fun j => p.1 * u j + p.2 j from rfl, lc_add_left, lc_smul_left, hu1, lin_eq_lc u hN]; ring
  have hFm : Measurable fun ξ : ℕ → ℝ => lc ξ u * Ps m h a c₀ ξ := (measurable_lc u).mul hΨm
  have hFl : (fun p => (fun ξ : ℕ → ℝ => lc ξ u * Ps m h a c₀ ξ) (lift u p)) =ᵐ[μ2] fun p => p.1 * G p := by
    filter_upwards [hlin0] with p hp
    simp only [hYl, hp, add_zero, hG_def]
  have hFi : Integrable (fun ξ : ℕ → ℝ => lc ξ u * Ps m h a c₀ ξ) Γ :=
    (transfer u N hu hN' hFm).1.2 (htG.congr hFl.symm)
  refine ⟨hFi, ?_, ?_⟩
  · have hAm : Measurable fun ξ : ℕ → ℝ => |lc ξ u| * Ps m h a c₀ ξ := (measurable_lc u).abs.mul hΨm
    rw [(transfer u N hu hN' hAm).2, (transfer u N hu hN' hΨm).2]
    have hAl : (fun p => |lc (lift u p) u| * Ps m h a c₀ (lift u p)) =ᵐ[μ2] fun p => |p.1| * G p := by
      filter_upwards [hlin0] with p hp
      simp only [hYl, hp, add_zero, hG_def]
    rw [integral_congr_ae hAl]
    calc ∫ p, |p.1| * G p ∂μ2 ≤ ∫ p, |p.1| * exp (c * |p.1|) / D * g p.2 ∂μ2 :=
          integral_mono (htG.norm.congr (Filter.Eventually.of_forall fun p => by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hG0 p)])) hB fun p => hpt p.1 p.2
      _ = (∫ t, |t| * exp (c * |t|) / D ∂(gaussianReal 0 1)) * ∫ y, g y ∂ν :=
          integral_prod_mul (fun t : ℝ => |t| * exp (c * |t|) / D) g
      _ = Mc c * ∫ p, G p ∂μ2 := by
          rw [integral_div, ← integral_prod_symm _ hGi]; rfl
  · have hRm : Measurable fun ξ => (lc u (a c₀) - KL m h a u ξ / ZL m h a ξ) * Ps m h a c₀ ξ :=
      (measurable_const.sub ((measurable_KL m h a u).div (measurable_ZL m h a))).mul hΨm
    have hKZ : ∀ ξ, |KL m h a u ξ / ZL m h a ξ| ≤ A := fun ξ => by
      by_cases hi : Integrable (fun c => exp (HL h a ξ c)) m
      · rw [abs_div, abs_of_nonneg (ZL_nonneg m h a ξ)]
        refine div_le_of_le_mul₀ (ZL_nonneg m h a ξ) hA0.le ?_
        unfold KL ZL; rw [← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hi.const_mul A) (Filter.Eventually.of_forall fun c => ?_))
        dsimp only
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hk c) (exp_pos _).le
      · have : ZL m h a ξ = 0 := integral_undef hi
        rw [this, div_zero, abs_zero]; exact hA0.le
    have hRi : Integrable (fun ξ => (lc u (a c₀) - KL m h a u ξ / ZL m h a ξ) * Ps m h a c₀ ξ) Γ := by
      refine (hΨ.const_mul (2 * A)).mono' hRm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hΨ0 ξ)]
      refine mul_le_mul_of_nonneg_right ?_ (hΨ0 ξ)
      have := abs_sub (lc u (a c₀)) (KL m h a u ξ / ZL m h a ξ)
      linarith [hk c₀, hKZ ξ]
    have hRl := (transfer u N hu hN' hRm).1.1 hRi
    simp only [Function.comp_def] at hRl
    rw [(transfer u N hu hN' hFm).2, (transfer u N hu hN' hRm).2, integral_congr_ae hFl,
      integral_prod_symm _ htG, integral_prod_symm _ hRl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp]
    by_cases hy : Integrable (w y) m
    · have := stein_ft (b := A) hy (hwp y) hkm hk1 (hwp y c₀).le hL
      simp only [hG_def]
      simp_rw [show ∀ t, lift u (t, y) = fun j => t * u j + y j from fun t => rfl, eΨ, eK, eZ]
      refine this.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
      dsimp only
      rw [← hAk]; push_cast; ring
    · have h0 := hzero y hy
      have e1 : ∀ t, Ps m h a c₀ (lift u (t, y)) = 0 := h0
      simp only [h0, e1, mul_zero]

end Line

/-! ### The identity for the Gibbs average -/

section Main

variable {C : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C] {m : Measure C} [IsProbabilityMeasure m]
  {h : C → ℝ}

lemma measurable_prodC {X : Type*} [MeasurableSpace X] {f : X → C → ℝ} (hf : ∀ c, Measurable fun x => f x c) :
    Measurable fun q : X × C => f q.1 q.2 := measurable_from_prod_countable_left hf

lemma int_Ps_le {J : Type*} (a : C → J →₀ ℝ) (ξ : J → ℝ) : ∫ c, Ps m h a c ξ ∂m ≤ 1 := by
  unfold Ps; rw [integral_div]; exact div_self_le_one _

lemma integrable_Ps_c {J : Type*} (a : C → J →₀ ℝ) (ξ : J → ℝ) : Integrable (fun c => Ps m h a c ξ) m := by
  by_cases hi : Integrable (fun c => exp (HL h a ξ c)) m
  · exact hi.div_const _
  · have : ZL m h a ξ = 0 := integral_undef hi
    unfold Ps; simp [this]

lemma integrable_Ps2 {J : Type*} (a : C → J →₀ ℝ) (P : Measure (J → ℝ)) [IsProbabilityMeasure P] :
    Integrable (fun q : (J → ℝ) × C => Ps m h a q.2 q.1) (P.prod m) := by
  have hm : Measurable fun q : (J → ℝ) × C => Ps m h a q.2 q.1 := measurable_prodC fun c => measurable_Ps m h a c
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun ξ => integrable_Ps_c a ξ, ?_⟩
  refine (integrable_const (1 : ℝ)).mono' hm.norm.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (Ps_nonneg m h a _ ξ)]
  exact int_Ps_le a ξ

/-- The Gibbs average as an integral against the density. -/
lemma tilt_int {J : Type*} (a : C → J →₀ ℝ) (ξ : J → ℝ) (f : C → ℝ) :
    ∫ c, f c ∂m.tilted (HL h a ξ) = ∫ c, f c * Ps m h a c ξ ∂m := by
  rw [integral_tilted]
  exact integral_congr_ae (Filter.Eventually.of_forall fun c => by simp only [smul_eq_mul, Ps, ZL]; ring)

/-- `cross_x` for a direction of any length. -/
lemma cross_y (a : C → ℕ →₀ ℝ) {A A' : ℝ} (hA0 : 0 < A) (hA' : 0 ≤ A') (ha : ∀ c, lc (a c) (a c) ≤ A ^ 2) (u : ℕ →₀ ℝ)
    (hu : lc u u ≤ A' ^ 2) (c₀ : C) (hΨ : Integrable (Ps m h a c₀) Γ) :
    Integrable (fun ξ => lc ξ u * Ps m h a c₀ ξ) Γ ∧
    ∫ ξ, |lc ξ u| * Ps m h a c₀ ξ ∂Γ ≤ A' * Mc (2 * A) * ∫ ξ, Ps m h a c₀ ξ ∂Γ ∧
    ∫ ξ, lc ξ u * Ps m h a c₀ ξ ∂Γ = ∫ ξ, (lc u (a c₀) - KL m h a u ξ / ZL m h a ξ) * Ps m h a c₀ ξ ∂Γ := by
  have hMc : 0 ≤ Mc (2 * A) := div_nonneg (integral_nonneg fun _ => by positivity) (Dc_pos _).le
  have hI0 : 0 ≤ ∫ ξ, Ps m h a c₀ ξ ∂Γ := integral_nonneg fun ξ => Ps_nonneg _ _ _ _ _
  by_cases h0 : lc u u = 0
  · have : u = 0 := lc_self_eq_zero h0
    subst this
    have e : ∀ c, lc (⇑(0 : ℕ →₀ ℝ)) (a c) = 0 := fun c => by rw [lc_comm]; simp
    refine ⟨by simp, by simp only [map_zero, abs_zero, zero_mul, integral_zero]; positivity, ?_⟩
    simp only [map_zero, zero_mul, integral_zero, KL, e, zero_div, sub_zero]
  · have hp : 0 < lc u u := lt_of_le_of_ne (lc_self_nonneg u) (Ne.symm h0)
    set l := √(lc u u)
    have hl : 0 < l := Real.sqrt_pos.2 hp
    have hl2 : l * l = lc u u := Real.mul_self_sqrt hp.le
    have hlA : l ≤ A' := Real.sqrt_le_iff.2 ⟨hA', hu⟩
    set v : ℕ →₀ ℝ := l⁻¹ • u
    have ev : ∀ ξ : ℕ → ℝ, lc ξ u = l * lc ξ v := fun ξ => by
      simp only [v, map_smul, smul_eq_mul]; field_simp
    have ev' : ∀ b : ℕ →₀ ℝ, lc u b = l * lc v b := fun b => by rw [lc_comm u, lc_comm v, ev]
    have hv : lc v v = 1 := by
      have : lc u u = l * (l * lc v v) := by rw [ev' u, lc_comm v u, ev' v]
      rw [← hl2] at this
      have := mul_left_cancel₀ hl.ne' this
      exact (mul_left_cancel₀ hl.ne' (by linarith)).symm
    have hk : ∀ c, |lc v (a c)| ≤ A := fun c => by
      have := lc_abs_le zero_le_one hA0.le (by rw [hv]; norm_num) (ha c)
      linarith
    obtain ⟨h1, h2, h3⟩ := cross_x v hv hA0 hk c₀ hΨ
    refine ⟨?_, ?_, ?_⟩
    · refine (h1.const_mul l).congr (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [ev]; ring
    · have : ∀ ξ : ℕ → ℝ, |lc ξ u| * Ps m h a c₀ ξ = l * (|lc ξ v| * Ps m h a c₀ ξ) := fun ξ => by
        rw [ev, abs_mul, abs_of_pos hl]; ring
      simp only [this]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul hlA h2 (integral_nonneg fun ξ => mul_nonneg (abs_nonneg _) (Ps_nonneg _ _ _ _ _)) hA'
    · have e1 : ∀ ξ : ℕ → ℝ, lc ξ u * Ps m h a c₀ ξ = l * (lc ξ v * Ps m h a c₀ ξ) := fun ξ => by rw [ev]; ring
      have e2 : ∀ ξ, KL m h a u ξ = l * KL m h a v ξ := fun ξ => by
        unfold KL; rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun c => by dsimp only; rw [ev']; ring)
      simp only [e1]
      rw [integral_const_mul, h3, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [e2, ev']; ring

/-- The conclusion of the cross integration by parts for the law `P` of the Gaussians. -/
def CrossC {J : Type*} (P : Measure (J → ℝ)) (m : Measure C) (h : C → ℝ) (a a' : C → J →₀ ℝ) (B : ℝ) : Prop :=
  Integrable (fun q : (J → ℝ) × C => lc q.1 (a' q.2) * Ps m h a q.2 q.1) (P.prod m) ∧
  ∫ ξ, ∫ c, |lc ξ (a' c)| ∂m.tilted (HL h a ξ) ∂P ≤ B ∧
  ∫ ξ, ∫ c, lc ξ (a' c) ∂m.tilted (HL h a ξ) ∂P =
    ∫ ξ, ∫ c, (lc (a c) (a' c) - ∫ c', lc (a c') (a' c) ∂m.tilted (HL h a ξ)) ∂m.tilted (HL h a ξ) ∂P

lemma cross_nat (a a' : C → ℕ →₀ ℝ) {A A' : ℝ} (hA0 : 0 < A) (hA' : 0 ≤ A') (ha : ∀ c, lc (a c) (a c) ≤ A ^ 2)
    (ha' : ∀ c, lc (a' c) (a' c) ≤ A' ^ 2) : CrossC Γ m h a a' (A' * Mc (2 * A)) := by
  have hMc : 0 ≤ Mc (2 * A) := div_nonneg (integral_nonneg fun _ => by positivity) (Dc_pos _).le
  have hP2 := integrable_Ps2 (m := m) (h := h) a Γ
  have hc : ∀ᵐ c ∂m, Integrable (Ps m h a c) Γ := hP2.prod_left_ae
  have hI := hP2.integral_prod_right
  have hm2 : Measurable fun q : (ℕ → ℝ) × C => lc q.1 (a' q.2) * Ps m h a q.2 q.1 :=
    (measurable_prodC (f := fun ξ c => lc ξ (a' c)) fun c => measurable_lc _).mul (measurable_prodC fun c => measurable_Ps m h a c)
  have hint : Integrable (fun q : (ℕ → ℝ) × C => lc q.1 (a' q.2) * Ps m h a q.2 q.1) (Γ.prod m) := by
    refine (integrable_prod_iff' hm2.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hc] with c h0 using (cross_y a hA0 hA' ha (a' c) (ha' c) c h0).1
    · refine (hI.const_mul (A' * Mc (2 * A))).mono' hm2.norm.aestronglyMeasurable.prod_swap.integral_prod_right' ?_
      filter_upwards [hc] with c h0
      have := (cross_y a hA0 hA' ha (a' c) (ha' c) c h0).2.1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Ps_nonneg m h a _ _)] using this
  refine ⟨hint, ?_, ?_⟩
  · simp only [tilt_int]
    have hn : Integrable (fun q : (ℕ → ℝ) × C => |lc q.1 (a' q.2)| * Ps m h a q.2 q.1) (Γ.prod m) :=
      hint.norm.congr (Filter.Eventually.of_forall fun q => by
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Ps_nonneg m h a _ _)])
    rw [integral_integral_swap hn]
    calc _ ≤ ∫ c, A' * Mc (2 * A) * ∫ ξ, Ps m h a c ξ ∂Γ ∂m := by
          refine integral_mono_ae hn.integral_prod_right (hI.const_mul _) ?_
          filter_upwards [hc] with c h0 using (cross_y a hA0 hA' ha (a' c) (ha' c) c h0).2.1
      _ = A' * Mc (2 * A) * ∫ ξ, ∫ c, Ps m h a c ξ ∂m ∂Γ := by
          rw [integral_const_mul, integral_integral_swap (f := fun ξ c => Ps m h a c ξ) hP2]
      _ ≤ A' * Mc (2 * A) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (integral_mono hP2.integral_prod_left (integrable_const 1) fun ξ => int_Ps_le a ξ).trans (by simp)
      _ = _ := mul_one _
  · have e : ∀ ξ c, ∫ c', lc (a c') (a' c) ∂m.tilted (HL h a ξ) = KL m h a (a' c) ξ / ZL m h a ξ := fun ξ c => by
      rw [tilt_int]; unfold KL Ps; rw [← integral_div]
      exact integral_congr_ae (Filter.Eventually.of_forall fun c' => by dsimp only; rw [lc_comm]; ring)
    simp only [e, tilt_int]
    rw [integral_integral_swap hint]
    have hbd : ∀ ξ c, |lc (a c) (a' c) - KL m h a (a' c) ξ / ZL m h a ξ| ≤ 2 * (A * A') := fun ξ c => by
      have h1 := lc_abs_le hA0.le hA' (ha c) (ha' c)
      have h2 : |KL m h a (a' c) ξ / ZL m h a ξ| ≤ A * A' := by
        by_cases hi : Integrable (fun c => exp (HL h a ξ c)) m
        · rw [abs_div, abs_of_nonneg (ZL_nonneg m h a ξ)]
          refine div_le_of_le_mul₀ (ZL_nonneg m h a ξ) (by positivity) ?_
          unfold KL ZL; rw [← integral_const_mul]
          refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hi.const_mul _) (Filter.Eventually.of_forall fun c₁ => ?_))
          dsimp only
          rw [abs_mul, abs_of_pos (exp_pos _), lc_comm]
          exact mul_le_mul_of_nonneg_right (lc_abs_le hA0.le hA' (ha c₁) (ha' c)) (exp_pos _).le
        · have : ZL m h a ξ = 0 := integral_undef hi
          rw [this, div_zero, abs_zero]; positivity
      have := abs_sub (lc (a c) (a' c)) (KL m h a (a' c) ξ / ZL m h a ξ)
      linarith
    have hm3 : Measurable fun q : (ℕ → ℝ) × C =>
        (lc (a q.2) (a' q.2) - KL m h a (a' q.2) q.1 / ZL m h a q.1) * Ps m h a q.2 q.1 :=
      (measurable_prodC (f := fun ξ c => lc (a c) (a' c) - KL m h a (a' c) ξ / ZL m h a ξ) fun c =>
        measurable_const.sub ((measurable_KL m h a _).div (measurable_ZL m h a))).mul (measurable_prodC fun c => measurable_Ps m h a c)
    have hi3 : Integrable (fun q : (ℕ → ℝ) × C =>
        (lc (a q.2) (a' q.2) - KL m h a (a' q.2) q.1 / ZL m h a q.1) * Ps m h a q.2 q.1) (Γ.prod m) :=
      (hP2.const_mul (2 * (A * A'))).mono' hm3.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Ps_nonneg m h a _ _)]
        exact mul_le_mul_of_nonneg_right (hbd _ _) (Ps_nonneg m h a _ _))
    rw [integral_integral_swap (f := fun ξ c => (lc (a c) (a' c) - KL m h a (a' c) ξ / ZL m h a ξ) * Ps m h a c ξ) hi3]
    refine integral_congr_ae ?_
    filter_upwards [hc] with c h0
    rw [(cross_y a hA0 hA' ha (a' c) (ha' c) c h0).2.2, lc_comm]

/-- **Cross integration by parts**: `E⟨⟨a'(c),ξ⟩⟩ = E⟨a'(c¹)·a(c¹) − a'(c¹)·a(c²)⟩`, and `E⟨|⟨a'(c),ξ⟩|⟩ ≤ A' M(2A)`. -/
theorem cross_ibp {J : Type} [Countable J] (a a' : C → J →₀ ℝ) {A A' : ℝ} (hA0 : 0 < A) (hA' : 0 ≤ A')
    (ha : ∀ c, lc (a c) (a c) ≤ A ^ 2) (ha' : ∀ c, lc (a' c) (a' c) ≤ A' ^ 2) :
    CrossC (gInf J) m h a a' (A' * Mc (2 * A)) := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat J
  have hmp : Γ.map (fun (ξ : ℕ → ℝ) (j : J) => ξ (enc j)) = gInf J :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1) (f := enc) henc
  have hφ : MeasurePreserving (fun (ξ : ℕ → ℝ) (j : J) => ξ (enc j)) Γ (gInf J) := ⟨by fun_prop, hmp⟩
  have hdot : ∀ b b' : J →₀ ℝ, lc (b.mapDomain enc) (b'.mapDomain enc) = lc b b' := fun b b' => by
    rw [lc_mapDomain]; congr 1
    refine congrArg _ (funext fun j => ?_)
    exact Finsupp.mapDomain_apply_of_injective henc _ _
  have key := cross_nat (m := m) (h := h) (fun c => (a c).mapDomain enc) (fun c => (a' c).mapDomain enc) hA0 hA'
    (fun c => by rw [hdot]; exact ha c) (fun c => by rw [hdot]; exact ha' c)
  have eH : ∀ ξ : ℕ → ℝ, HL h (fun c => (a c).mapDomain enc) ξ = HL h a fun j => ξ (enc j) := fun ξ => by
    funext c; unfold HL; rw [lc_mapDomain]
  have eP : ∀ (ξ : ℕ → ℝ) c, Ps m h (fun c => (a c).mapDomain enc) c ξ = Ps m h a c fun j => ξ (enc j) := fun ξ c => by
    unfold Ps ZL; rw [eH]
  obtain ⟨k1, k2, k3⟩ := key
  simp only [hdot, lc_mapDomain, eH, eP] at k1 k2 k3
  have hsm : ∀ {f : C → J →₀ ℝ} (F : (J → ℝ) → C → ℝ), (∀ c, Measurable fun ξ => F ξ c) →
      AEStronglyMeasurable (fun ξ => ∫ c, F ξ c ∂m.tilted (HL h a ξ)) (gInf J) := fun F hF => by
    simp only [tilt_int]
    exact ((measurable_prodC (f := fun ξ c => F ξ c * Ps m h a c ξ) fun c => (hF c).mul
      (measurable_Ps m h a c)).stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · have hp2 : MeasurePreserving (Prod.map (fun (ξ : ℕ → ℝ) (j : J) => ξ (enc j)) (id : C → C)) (Γ.prod m) ((gInf J).prod m) :=
      hφ.prod (MeasurePreserving.id m)
    have hm2 : Measurable fun q : (J → ℝ) × C => lc q.1 (a' q.2) * Ps m h a q.2 q.1 :=
      (measurable_prodC (f := fun ξ c => lc ξ (a' c)) fun c => measurable_lc _).mul (measurable_prodC fun c => measurable_Ps m h a c)
    exact (hp2.integrable_comp hm2.aestronglyMeasurable).1 k1
  · rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable]
    · exact k2
    · rw [hφ.map_eq]; exact hsm (f := a) (fun ξ c => |lc ξ (a' c)|) fun c => (measurable_lc _).abs
  · rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable, integral_map hφ.measurable.aemeasurable]
    · exact k3
    · rw [hφ.map_eq]
      refine hsm (f := a) (fun ξ c => lc (a c) (a' c) - ∫ c', lc (a c') (a' c) ∂m.tilted (HL h a ξ)) fun c => ?_
      simp only [tilt_int]
      exact measurable_const.sub ((measurable_prodC (f := fun ξ c' => lc (a c') (a' c) * Ps m h a c' ξ) fun c' =>
        measurable_const.mul (measurable_Ps m h a c')).stronglyMeasurable.integral_prod_right).measurable
    · rw [hφ.map_eq]; exact hsm (f := a) (fun ξ c => lc ξ (a' c)) fun c => measurable_lc _

end Main

end GaussianComparison.Cascade.Cav
