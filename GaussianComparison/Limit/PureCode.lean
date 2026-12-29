/-
Paper III, `sec:example`: the pure random spherical code (`prop:code`).

**Status: complete.** `prop_code` is proved (no `sorry`).

Formulation and proof route.
* The model is `PureCode` of `Limit/Codes.lean`: `(ω, code)` with law `gam ⊗ codeMeas`.
* (i) and (ii) are reduced to fixed codes by Fubini: the bound of (i) holds for every code on the shell, and (ii)
  follows from `prop_fixedcode_a` (for almost every code sequence, by `prop_fixedcode_b`) and dominated convergence
  in the code.
* (iv)–(vi) are statements about `s_γ`, `c_γ` and `a_eff` only.
-/
import GaussianComparison.Limit.SecMom

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Deterministic facts about `s_γ`, `c_γ`, `a_eff` -/

section Det

/-- `−log(1 − y) ≥ y + y²/2 + y³/3` on `[0, 1)`. -/
lemma neg_log_one_sub_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : y + y ^ 2 / 2 + y ^ 3 / 3 ≤ -log (1 - y) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1)
  have := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity) hs
  simp [Finset.sum_range_succ] at this
  norm_num at this ⊢
  linarith

/-- `−log(1 − y) ≤ y + y²/2 + 2y³` on `[0, 1/2]`. -/
lemma neg_log_one_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : -log (1 - y) ≤ y + y ^ 2 / 2 + 2 * y ^ 3 := by
  have hy : |y| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hy 2
  simp [Finset.sum_range_succ, abs_of_nonneg h0] at h
  have h2 : y ^ 3 / (1 - y) ≤ 2 * y ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg h0 3]
  have := (abs_le.1 h).1
  norm_num at this
  linarith

/-- `I((1 − y)²) = α(−y + y²/2 − log(1 − y))`. -/
lemma Irate_one_sub_sq (α : ℝ) {y : ℝ} (hy : y < 1) :
    Irate α ((1 - y) ^ 2) = α * (-y + y ^ 2 / 2 - log (1 - y)) := by
  simp only [Irate]
  rw [Real.log_pow]; push_cast; ring

lemma sgam_eq (α : ℝ) {γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    let x := 1 - √(sgam α γ)
    0 < x ∧ x < 1 ∧ sgam α γ = (1 - x) ^ 2 ∧ α * (-x + x ^ 2 / 2 - log (1 - x)) = γ := by
  obtain ⟨⟨h0, h1⟩, hI, -, -⟩ := sgam_props hα hγ
  have hs1 : √(sgam α γ) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have hs0 : 0 < √(sgam α γ) := Real.sqrt_pos.2 h0
  have hsq : sgam α γ = (1 - (1 - √(sgam α γ))) ^ 2 := by simp [Real.sq_sqrt h0.le]
  refine ⟨by linarith, by linarith, hsq, ?_⟩
  rw [← Irate_one_sub_sq α (by linarith), ← hsq, hI]

lemma cgam_pos {γ : ℝ} (hγ : 0 < γ) : 0 < cgam γ := by
  have := Real.exp_lt_exp.2 (by linarith : -2 * γ < 0)
  rw [Real.exp_zero] at this
  simp only [cgam]; linarith

/-- **`prop:code`** (iv). If `γ ≤ c_γ`, then `√s_γ > 1 − √(c_γ/α)`. -/
theorem code_gap {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) (h : γ ≤ cgam γ) :
    1 - √(cgam γ / α) < √(sgam α γ) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨⟨hs0, hs1⟩, -, hlt, hgt⟩ := sgam_props hα0 hγ
  have hc0 : 0 < cgam γ := cgam_pos hγ
  have hc1 : cgam γ < 1 := by simp only [cgam]; linarith [Real.exp_pos (-2 * γ)]
  set y := √(cgam γ / α)
  have hy0 : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hy2 : y ^ 2 = cgam γ / α := Real.sq_sqrt (by positivity)
  have hy1 : y < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hα0]; linarith
  set r := (1 - y) ^ 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by simp only [r]; nlinarith
  have hIr : γ < Irate α r := by
    rw [Irate_one_sub_sq α hy1]
    have := neg_log_one_sub_ge hy0.le hy1
    have h3 : 0 < y ^ 3 := by positivity
    have h4 : α * y ^ 2 < α * (-y + y ^ 2 / 2 - log (1 - y)) := mul_lt_mul_of_pos_left (by linarith) hα0
    have h5 : α * y ^ 2 = cgam γ := by rw [hy2]; field_simp
    linarith
  have hrs : r < sgam α γ := by
    by_contra hc; push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · linarith [hgt r ⟨hc, hr1⟩]
    · rw [← hc] at hIr; linarith [(sgam_props hα0 hγ).2.1]
  have := Real.sqrt_lt_sqrt hr0.le hrs
  rwa [Real.sqrt_sq (by linarith)] at this

/-- `a_eff ∈ (0, 1)` when `γ ≤ c_γ`. -/
theorem aeff_mem {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) (h : γ ≤ cgam γ) : aeff α γ ∈ Ioo (0 : ℝ) 1 := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hx0, hx1, -, -⟩ := sgam_eq α hα0 hγ
  have hc0 : 0 < cgam γ := cgam_pos hγ
  have hg := code_gap hα hγ h
  have hy : 1 - √(sgam α γ) < √(cgam γ / α) := by linarith
  have hy2 : (1 - √(sgam α γ)) ^ 2 < cgam γ / α := by
    have := pow_lt_pow_left₀ hy hx0.le two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  refine ⟨by unfold aeff; positivity, ?_⟩
  unfold aeff
  rw [div_lt_one hc0]
  rw [lt_div_iff₀ hα0] at hy2
  linarith

/-- **`prop:code`** (vi): `a_eff → ½` as `γ → 0`. -/
theorem aeff_tendsto_half {α : ℝ} (hα : 1 < α) : Tendsto (fun γ' => aeff α γ') (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hα0 : 0 < α := by linarith
  -- `x(γ) = 1 − √s_γ → 0`
  have hx : Tendsto (fun γ => 1 - √(sgam α γ)) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun γ : ℝ => √(γ / α)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun γ : ℝ => √(γ / α)) (𝓝 0) (𝓝 (√(0 / α))) :=
        (Real.continuous_sqrt.comp (continuous_id.div_const α)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact (sgam_eq α hα0 hγ).1.le
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      obtain ⟨hx0, hx1, -, hI⟩ := sgam_eq α hα0 hγ
      set x := 1 - √(sgam α γ)
      have := neg_log_one_sub_ge hx0.le hx1
      have hx2 : x ^ 2 ≤ γ / α := by
        rw [le_div_iff₀ hα0]; nlinarith [pow_nonneg hx0.le 3]
      exact Real.le_sqrt_of_sq_le hx2 |>.trans_eq' rfl
  -- bounds
  have hlo : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 1 / (2 * (1 + 2 * (1 - √(sgam α γ)))) ≤ aeff α γ := by
    filter_upwards [self_mem_nhdsWithin, hx.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with γ hγ hxs
    obtain ⟨hx0, hx1, -, hI⟩ := sgam_eq α hα0 hγ
    set x := 1 - √(sgam α γ)
    have hγ' : (γ : ℝ) ∈ Set.Ioi 0 := hγ
    have hγ0 : 0 < γ := hγ'
    have hup := neg_log_one_sub_le hx0.le hxs
    have hgx : γ ≤ α * (x ^ 2 + 2 * x ^ 3) := by rw [← hI]; nlinarith
    have hc : cgam γ ≤ 2 * γ := by
      simp only [cgam]; linarith [Real.add_one_le_exp (-2 * γ)]
    have hc0 : 0 < cgam γ := cgam_pos hγ
    unfold aeff
    rw [div_le_div_iff₀ (by positivity) hc0]
    nlinarith [pow_pos hx0 2, pow_pos hx0 3]
  have hhi : ∀ᶠ γ in 𝓝[>] (0 : ℝ), aeff α γ ≤ 1 / (2 * (1 - 2 * γ)) := by
    have hsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ < 1 / 4 :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with γ hγ hγs
    have hγ0 : 0 < γ := hγ
    obtain ⟨hx0, hx1, -, hI⟩ := sgam_eq α hα0 hγ
    set x := 1 - √(sgam α γ)
    have := neg_log_one_sub_ge hx0.le hx1
    have hx2 : α * x ^ 2 ≤ γ := by rw [← hI]; nlinarith [pow_nonneg hx0.le 3]
    have hb := Real.abs_exp_sub_one_sub_id_le (x := -2 * γ) (by rw [abs_le]; constructor <;> linarith)
    have hc : 2 * γ - 4 * γ ^ 2 ≤ cgam γ := by
      simp only [cgam]; have := (abs_le.1 hb).2; nlinarith
    have hc0 : 0 < 2 * γ - 4 * γ ^ 2 := by nlinarith
    unfold aeff
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo hhi
  · have := ((hx.const_mul 2).const_add 1).const_mul 2
    have h2 := this.inv₀ (by norm_num)
    simp only [mul_zero, add_zero] at h2
    norm_num at h2 ⊢
    convert h2 using 2 <;> ring
  · have h1 : Tendsto (fun γ : ℝ => 2 * (1 - 2 * γ)) (𝓝[>] 0) (𝓝 (2 * (1 - 2 * 0))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (((continuous_const.sub (continuous_const.mul continuous_id)).const_mul
        2 |>.tendsto 0)))
    have h2 := h1.inv₀ (by norm_num)
    norm_num at h2 ⊢
    convert h2 using 2 <;> ring

end Det


/-! ### Convergence lemmas -/

section Conv

/-- Convergence in probability and of the means of non-negative variables gives `L¹` convergence. -/
lemma convL1_of_nonneg {Ω' : ℕ → Type*} [∀ j, MeasurableSpace (Ω' j)] (P : ∀ j, Measure (Ω' j))
    [∀ j, IsProbabilityMeasure (P j)] (Y : ∀ j, Ω' j → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hY : ∀ j ω, 0 ≤ Y j ω) (hm : ∀ j, Measurable (Y j)) (hint : ∀ j, Integrable (Y j) (P j))
    (hP : ConvProb P Y c) (hE : Tendsto (fun j => ∫ ω, Y j ω ∂P j) atTop (𝓝 c)) : ConvL1 P Y c := by
  -- `|Y − c| = (Y − c) + 2 (c − Y)⁺` and `(c − Y)⁺ ≤ η + c 1{|Y − c| > η}`
  have key : ∀ η > 0, ∀ j, ∫ ω, |Y j ω - c| ∂P j ≤
      ((∫ ω, Y j ω ∂P j) - c) + 2 * (η + c * (P j).real {ω | η < |Y j ω - c|}) := by
    intro η hη j
    set E := {ω | η < |Y j ω - c|}
    have hE : MeasurableSet E := measurableSet_lt measurable_const (((hm j).sub measurable_const).abs)
    have hpt : ∀ ω, |Y j ω - c| ≤ (Y j ω - c) + 2 * (η + E.indicator (fun _ => c) ω) := fun ω => by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        rcases le_total c (Y j ω) with h | h
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith [hY j ω]
      · rw [Set.indicator_of_notMem hω]
        simp only [E, mem_ofPred_eq, not_lt] at hω
        rcases le_total c (Y j ω) with h | h
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)] at hω ⊢; linarith
    have hi2 : Integrable (fun ω => (Y j ω - c) + 2 * (η + E.indicator (fun _ => c) ω)) (P j) :=
      ((hint j).sub (integrable_const c)).add (((integrable_const η).add
        ((integrable_const c).indicator hE)).const_mul 2)
    refine (integral_mono (((hint j).sub (integrable_const c)).abs) hi2 hpt).trans (le_of_eq ?_)
    rw [integral_add (f := fun ω => Y j ω - c) (g := fun ω => 2 * (η + E.indicator (fun _ => c) ω))
        ((hint j).sub (integrable_const c)) (((integrable_const η).add
        ((integrable_const c).indicator hE)).const_mul 2),
      integral_sub (f := Y j) (g := fun _ => c) (hint j) (integrable_const c),
      integral_const_mul, integral_add (f := fun _ => η) (g := E.indicator (fun _ => c))
        (integrable_const η) ((integrable_const c).indicator hE),
      integral_indicator_const _ hE]
    simp [mul_comm]
  rw [ConvL1, Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / 8 := by positivity
  have h1 := (Metric.tendsto_atTop.1 hE) (ε / 4) (by positivity)
  have h2 := (Metric.tendsto_atTop.1 (hP (ε / 8) hη)) (ε / (8 * (c + 1))) (by positivity)
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2, fun j hj => ?_⟩
  have a1 := hN1 j (le_of_max_le_left hj)
  have a2 := hN2 j (le_of_max_le_right hj)
  rw [Real.dist_eq] at a1 a2 ⊢
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at a2
  have hk := key (ε / 8) hη j
  have hnn : 0 ≤ ∫ ω, |Y j ω - c| ∂P j := integral_nonneg fun _ => abs_nonneg _
  rw [sub_zero, abs_of_nonneg hnn]
  have hcP : c * (P j).real {ω | ε / 8 < |Y j ω - c|} ≤ ε / 8 := by
    have h3 : (c + 1) * (P j).real {ω | ε / 8 < |Y j ω - c|} < ε / 8 := by
      rw [lt_div_iff₀ (by positivity)] at a2; nlinarith
    nlinarith [measureReal_nonneg (μ := P j) (s := {ω | ε / 8 < |Y j ω - c|})]
  have := (abs_lt.1 a1).2
  linarith

end Conv

/-! ### Norms of Gaussian vectors -/

section Chi

open ProbabilityTheory

/-- `C₄ = E(Z² − 1)² = 2` for `Z ~ N(0,1)` (only finiteness is used). -/
def C4 : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)

lemma integrable_sq_gauss : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) ((2 : ℕ) : ENNReal)
    (by simp)).integrable_norm_pow (by norm_num)
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma integrable_sq_sub_one_sq_gauss : Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) ((4 : ℕ) : ENNReal)
      (by simp)).integrable_norm_pow (by norm_num)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
  rw [hexp]
  exact (h4.sub (integrable_sq_gauss.const_mul 2)).add (integrable_const 1)

lemma integral_sq_gauss : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E(Σ_r (y_{e(r)}² − 1))² = m C₄` for distinct coordinates `e(r)` of a standard Gaussian vector. -/
lemma pi_sumsq_dev {m : ℕ} (e : Fin m → ι) (he : Function.Injective e) :
    Integrable (fun y : ι → ℝ => (∑ r, (y (e r) ^ 2 - 1)) ^ 2) (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ y, (∑ r, (y (e r) ^ 2 - 1)) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = m * C4 := by
  set μ1 := Measure.pi fun _ : ι => gaussianReal (0 : ℝ) 1
  have hmean0 : ∫ x : ℝ, (x ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
    rw [integral_sub integrable_sq_gauss (integrable_const 1), integral_sq_gauss, integral_const, probReal_univ,
      one_smul, sub_self]
  -- the product representation of each term
  let f : Fin m → Fin m → ι → ℝ → ℝ := fun r₁ r₂ i x =>
    if r₁ = r₂ then (if i = e r₁ then (x ^ 2 - 1) ^ 2 else 1)
    else (if i = e r₁ then x ^ 2 - 1 else if i = e r₂ then x ^ 2 - 1 else 1)
  have hprod : ∀ r₁ r₂ (y : ι → ℝ), (y (e r₁) ^ 2 - 1) * (y (e r₂) ^ 2 - 1) = ∏ i, f r₁ r₂ i (y i) := by
    intro r₁ r₂ y
    by_cases hrr : r₁ = r₂
    · subst hrr
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (e r₁))]
      have hrest : ∏ i ∈ Finset.univ.erase (e r₁), f r₁ r₁ i (y i) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [f, (Finset.mem_erase.1 hi).1]
      rw [hrest, mul_one]; simp [f, pow_two]
    · have hne : e r₁ ≠ e r₂ := fun h => hrr (he h)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (e r₁)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ (e r₂)⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase (e r₁)).erase (e r₂), f r₁ r₂ i (y i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have h2 := (Finset.mem_erase.1 hi).1
          have h1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          simp [f, h1, h2, hrr]
      rw [hrest, mul_one]; simp [f, hrr, Ne.symm hne]
  have hfi : ∀ r₁ r₂ i, Integrable (f r₁ r₂ i) (gaussianReal 0 1) := fun r₁ r₂ i => by
    dsimp only [f]; split_ifs
    · exact integrable_sq_sub_one_sq_gauss
    · exact integrable_const 1
    · exact integrable_sq_gauss.sub (integrable_const 1)
    · exact integrable_sq_gauss.sub (integrable_const 1)
    · exact integrable_const 1
  have hterm : ∀ r₁ r₂, Integrable (fun y : ι → ℝ => (y (e r₁) ^ 2 - 1) * (y (e r₂) ^ 2 - 1)) μ1 :=
    fun r₁ r₂ => (Integrable.fintype_prod (μ := fun _ : ι => gaussianReal (0 : ℝ) 1) (hfi r₁ r₂)).congr
      (ae_of_all _ fun y => (hprod r₁ r₂ y).symm)
  have hval : ∀ r₁ r₂, ∫ y, (y (e r₁) ^ 2 - 1) * (y (e r₂) ^ 2 - 1) ∂μ1 = if r₁ = r₂ then C4 else 0 := by
    intro r₁ r₂
    simp_rw [hprod r₁ r₂]
    rw [integral_fintype_prod_eq_prod]
    by_cases hrr : r₁ = r₂
    · subst hrr
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (e r₁))]
      have hrest : ∏ i ∈ Finset.univ.erase (e r₁), ∫ x, f r₁ r₁ i x ∂(gaussianReal 0 1) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [f, (Finset.mem_erase.1 hi).1]
      rw [hrest, mul_one]; simp [f, C4]
    · rw [if_neg hrr]
      refine Finset.prod_eq_zero (i := e r₁) (Finset.mem_univ (e r₁)) ?_
      simp [f, hrr, hmean0]
  have hexp : ∀ y : ι → ℝ, (∑ r, (y (e r) ^ 2 - 1)) ^ 2 =
      ∑ r₁, ∑ r₂, (y (e r₁) ^ 2 - 1) * (y (e r₂) ^ 2 - 1) := fun y => by
    rw [pow_two, Finset.sum_mul_sum]
  simp_rw [hexp]
  refine ⟨integrable_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ => hterm r₁ r₂, ?_⟩
  rw [integral_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ => hterm r₁ r₂]
  simp_rw [integral_finsetSum _ fun r₂ _ => hterm _ r₂, hval]
  simp

/-- `|E|y_e|/√m − 1| ≤ √(C₄/m)` for `m` distinct coordinates of a standard Gaussian vector. -/
lemma pi_norm_mean {m : ℕ} (hm : 0 < m) (e : Fin m → ι) (he : Function.Injective e) :
    Integrable (fun y : ι → ℝ => √(∑ r, y (e r) ^ 2)) (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      |(∫ y, √(∑ r, y (e r) ^ 2) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) / √m - 1| ≤ √(C4 / m) := by
  set μ1 := Measure.pi fun _ : ι => gaussianReal (0 : ℝ) 1
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨hi, hv⟩ := pi_sumsq_dev e he
  have hmeasS : Measurable (fun y : ι → ℝ => ∑ r, y (e r) ^ 2) := by fun_prop
  have hS : Integrable (fun y : ι → ℝ => ∑ r, y (e r) ^ 2) μ1 :=
    integrable_finsetSum _ fun r _ =>
      (measurePreserving_eval (fun _ : ι => gaussianReal (0 : ℝ) 1) (e r)).integrable_comp_of_integrable
        integrable_sq_gauss
  -- `Z = S/m − 1`, `|√(S/m) − 1| ≤ |Z|`, `(E|Z|)² ≤ E Z² = C₄/m`
  set Z : (ι → ℝ) → ℝ := fun y => (∑ r, y (e r) ^ 2) / m - 1
  have hZ2 : Integrable (fun y => Z y ^ 2) μ1 := by
    refine (hi.div_const ((m : ℝ) ^ 2)).congr (ae_of_all _ fun y => ?_)
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp
  have hZ2v : ∫ y, Z y ^ 2 ∂μ1 = C4 / m := by
    have : (fun y => Z y ^ 2) = fun y => (∑ r, (y (e r) ^ 2 - 1)) ^ 2 / (m : ℝ) ^ 2 := by
      ext y
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      field_simp
    rw [this, integral_div, hv]; field_simp
  have hZ : Integrable Z μ1 := (hS.div_const _).sub (integrable_const _)
  have hsq : Integrable (fun y : ι → ℝ => √(∑ r, y (e r) ^ 2)) μ1 := by
    have hI : Integrable (fun y : ι → ℝ => ((∑ r, y (e r) ^ 2) + 1) / 2) μ1 :=
      (hS.add (integrable_const 1)).div_const 2
    refine hI.mono' hmeasS.sqrt.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have h0 : 0 ≤ ∑ r, y (e r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt h0, sq_nonneg (√(∑ r, y (e r) ^ 2) - 1)]
  refine ⟨hsq, ?_⟩
  have hsm : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
  have hdiff : (∫ y, √(∑ r, y (e r) ^ 2) ∂μ1) / √m - 1 = ∫ y, (√((∑ r, y (e r) ^ 2) / m) - 1) ∂μ1 := by
    rw [integral_sub ((hsq.div_const _).congr (ae_of_all _ fun y => by
      simp only; rw [Real.sqrt_div' _ hm0.le])) (integrable_const 1)]
    rw [integral_const, probReal_univ, one_smul, ← integral_div]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only; rw [Real.sqrt_div' _ hm0.le]
  rw [hdiff]
  have hpt : ∀ y, |√((∑ r, y (e r) ^ 2) / m) - 1| ≤ |Z y| := fun y => by
    have h0 : 0 ≤ (∑ r, y (e r) ^ 2) / m := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm0.le
    set x := (∑ r, y (e r) ^ 2) / m
    have hx : √x * √x = x := Real.mul_self_sqrt h0
    have hs0 := Real.sqrt_nonneg x
    simp only [Z]
    rw [abs_le]
    constructor
    · rcases le_total (√x) 1 with h | h
      · have : (√x - 1) * (√x + 1) = x - 1 := by nlinarith
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rcases le_total (√x) 1 with h | h
      · nlinarith [abs_nonneg (x - 1)]
      · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  refine (abs_integral_le_integral_abs).trans ((integral_mono (by
    exact (((hsq.div_const _).congr (ae_of_all _ fun y => by simp only; rw [Real.sqrt_div' _ hm0.le])).sub
      (integrable_const 1)).abs) hZ.abs hpt).trans ?_)
  -- `(E|Z|)² ≤ E Z²`
  have hEZ := integral_nonneg (μ := μ1) fun y => abs_nonneg (Z y)
  set t := ∫ y, |Z y| ∂μ1
  have hvar : 0 ≤ ∫ y, (|Z y| - t) ^ 2 ∂μ1 := integral_nonneg fun _ => sq_nonneg _
  have hexp : ∫ y, (|Z y| - t) ^ 2 ∂μ1 = ∫ y, Z y ^ 2 ∂μ1 - t ^ 2 := by
    have : (fun y => (|Z y| - t) ^ 2) = fun y => Z y ^ 2 - 2 * t * |Z y| + t ^ 2 := by
      ext y; rw [sub_sq, sq_abs]; ring
    rw [this, integral_add (f := fun y => Z y ^ 2 - 2 * t * |Z y|) (g := fun _ => t ^ 2)
        (hZ2.sub (hZ.abs.const_mul _)) (integrable_const _),
      integral_sub (f := fun y => Z y ^ 2) (g := fun y => 2 * t * |Z y|) hZ2 (hZ.abs.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  rw [hexp, hZ2v] at hvar
  exact Real.le_sqrt_of_sq_le (by linarith)

end Chi

/-! ### Spherical caps -/

instance isProbabilityMeasure_codeMeas (p M : ℕ) : IsProbabilityMeasure (codeMeas p M) := by
  have := isProbabilityMeasure_shellUnif p
  unfold codeMeas; infer_instance



section Cap

/-- The normalised first coordinate `q(R) = R₁/√p ∈ [−1, 1]`. -/
def qf (p : ℕ) (R : Mat p 1) (h : 0 < p) : ℝ := R ⟨0, h⟩ 0 / √(p : ℝ)

lemma measure_cap_eq {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    shellUnif (m + 1) {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ≤ -y} =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * (Iic (-y)).indicator 1 (cos θ)) / Bsin m := by
  have hF : Measurable ((Iic (-y)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iic
  rw [← lintegral_coord_law hm _ hF, ← lintegral_shell_first _ hF]
  have hms : MeasurableSet {R : Mat (m + 1) 1 | R 0 0 / √((m + 1 : ℕ) : ℝ) ≤ -y} :=
    measurableSet_le ((measurable_mat_entry 0 0).div_const _) measurable_const
  rw [← lintegral_indicator_one hms]
  refine lintegral_congr fun R => ?_
  simp only [Set.indicator, Set.mem_Iic, mem_ofPred_eq, Pi.one_apply]

/-- Upper cap bound: `P(q ≤ −y) ≤ π √p (1 − y²)^{(p−2)/2}`. -/
lemma cap_le {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (shellUnif (m + 1)).real {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ≤ -y} ≤
      π * √(1 - y ^ 2) ^ (m - 1) * √((m + 1 : ℕ) : ℝ) := by
  have h := angular_le hm ((Iic (-y)).indicator 1) (b := √(1 - y ^ 2) ^ (m - 1)) (by positivity)
    (fun θ hθ => ?_)
  · rw [← measure_cap_eq hm] at h
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  · by_cases hc : cos θ ≤ -y
    · rw [Set.indicator_of_mem (show cos θ ∈ Iic (-y) from hc), Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) ?_ _)
      have hs : sin θ ^ 2 ≤ 1 - y ^ 2 := by
        have := sin_sq_add_cos_sq θ
        nlinarith
      rw [← Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)]
      exact Real.sqrt_le_sqrt hs
    · rw [Set.indicator_of_notMem (show cos θ ∉ Iic (-y) from hc), mul_zero]; exact bot_le

lemma Bsin_le_pi (m : ℕ) : Bsin m ≤ ENNReal.ofReal π := by
  calc Bsin m ≤ ∫⁻ _ in Ioo 0 π, 1 := setLIntegral_mono (by fun_prop) fun θ hθ => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le) (sin_le_one θ))
    _ = ENNReal.ofReal π := by simp [Real.volume_Ioo]

/-- Lower cap bound: for `0 ≤ y < y' < 1`, `P(q ≤ −y) ≥ ℓ (1 − y'²)^{(p−2)/2}/π` with
`ℓ = arccos(−y') − arccos(−y) > 0`. -/
lemma cap_ge {m : ℕ} (hm : 1 ≤ m) {y y' : ℝ} (hy0 : 0 ≤ y) (hyy : y < y') (hy1 : y' < 1) :
    (arccos (-y') - arccos (-y)) * √(1 - y' ^ 2) ^ (m - 1) / π ≤
      (shellUnif (m + 1)).real {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ≤ -y} := by
  set a := arccos (-y)
  set b := arccos (-y')
  have hab : a < b := arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have ha0 : 0 < a := arccos_pos.2 (by linarith)
  have hbπ : b < π := arccos_lt_pi.2 (by linarith)
  have hsub : Icc a b ⊆ Ioo 0 π := fun θ hθ => ⟨ha0.trans_le hθ.1, hθ.2.trans_lt hbπ⟩
  set c := √(1 - y' ^ 2) ^ (m - 1)
  have hpt : ∀ θ ∈ Icc a b, ENNReal.ofReal c ≤ ENNReal.ofReal (sin θ ^ (m - 1)) * (Iic (-y)).indicator 1 (cos θ) := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := ha0.le.trans hθ.1
    have hθπ : θ ≤ π := hθ.2.trans hbπ.le
    have hc1 : cos θ ≤ -y := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi ha0.le hθπ hθ.1
      rwa [cos_arccos (by linarith) (by linarith)] at this
    have hc2 : -y' ≤ cos θ := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hbπ.le hθ.2
      rwa [cos_arccos (by linarith) (by linarith)] at this
    rw [Set.indicator_of_mem (show cos θ ∈ Iic (-y) from hc1), Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)
    have hsn := sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
    rw [← Real.sqrt_sq hsn]
    refine Real.sqrt_le_sqrt ?_
    have := sin_sq_add_cos_sq θ
    nlinarith
  have hint : ENNReal.ofReal ((b - a) * c) ≤
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * (Iic (-y)).indicator 1 (cos θ) := by
    calc ENNReal.ofReal ((b - a) * c) = ∫⁻ _ in Icc a b, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c), mul_comm]
      _ ≤ ∫⁻ θ in Icc a b, ENNReal.ofReal (sin θ ^ (m - 1)) * (Iic (-y)).indicator 1 (cos θ) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ _ := lintegral_mono_set hsub
  have hπ := Bsin_le_pi m
  have hB0 : Bsin m ≠ 0 := by
    have := Bsin_ge hm; intro h; rw [h] at this
    exact absurd (le_antisymm this bot_le) (by
      rw [ENNReal.ofReal_eq_zero, not_le]; positivity)
  have hmeas := measure_cap_eq hm y
  have hge : ENNReal.ofReal ((b - a) * c / π) ≤ shellUnif (m + 1) {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ≤ -y} := by
    rw [hmeas, ENNReal.ofReal_div_of_pos pi_pos]
    exact ENNReal.div_le_div hint hπ
  have hne : shellUnif (m + 1) {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ≤ -y} ≠ ⊤ := by
    have := isProbabilityMeasure_shellUnif (m + 1); exact measure_ne_top _ _
  rw [Measure.real]
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hge

lemma cap_le' {p : ℕ} (hp : 2 ≤ p) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (shellUnif p).real {R | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y} ≤ π * √(1 - y ^ 2) ^ (p - 2) * √(p : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h := cap_le (m := m) (by omega) hy0 hy1
  have e : m + 1 - 2 = m - 1 := by omega
  rw [e]; exact h

lemma cap_ge' {p : ℕ} (hp : 2 ≤ p) {y y' : ℝ} (hy0 : 0 ≤ y) (hyy : y < y') (hy1 : y' < 1) :
    (arccos (-y') - arccos (-y)) * √(1 - y' ^ 2) ^ (p - 2) / π ≤
      (shellUnif p).real {R | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y} := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h := cap_ge (m := m) (by omega) hy0 hyy hy1
  have e : m + 1 - 2 = m - 1 := by omega
  rw [e]; exact h

/-- The minimum over the code of the normalised first coordinates. -/
def qmin {p M : ℕ} (hp : 0 < p) (c : Fin M → Mat p 1) : ℝ := ⨅ i, c i ⟨0, hp⟩ 0 / √(p : ℝ)

lemma measurable_qmin {p M : ℕ} (hp : 0 < p) : Measurable (qmin (M := M) hp) :=
  Measurable.iInf fun i => ((measurable_mat_entry _ 0).comp (measurable_pi_apply i)).div_const _

lemma qmin_le_tail {p M : ℕ} (hp : 2 ≤ p) (hM : 0 < M) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (codeMeas p M).real {c | qmin (by omega) c ≤ -y} ≤ M * (π * √(1 - y ^ 2) ^ (p - 2) * √(p : ℝ)) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have := isProbabilityMeasure_shellUnif p
  have hsub : {c : Fin M → Mat p 1 | qmin (by omega) c ≤ -y} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin M)), (fun c => c i) ⁻¹' {R : Mat p 1 | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y} := by
    intro c hc
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => c i ⟨0, by omega⟩ 0 / √(p : ℝ))
    simp only [mem_ofPred_eq, qmin] at hc
    exact Set.mem_biUnion (Finset.mem_univ i) (hi.le.trans hc)
  have hms : MeasurableSet {R : Mat p 1 | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y} :=
    measurableSet_le ((measurable_mat_entry _ 0).div_const _) measurable_const
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hi : ∀ i : Fin M, (codeMeas p M).real ((fun c => c i) ⁻¹' {R : Mat p 1 | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y}) =
      (shellUnif p).real {R | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y} := fun i => by
    have h := Measure.map_apply (μ := codeMeas p M) (measurable_pi_apply i) hms
    rw [codeMeas, (measurePreserving_eval (fun _ : Fin M => shellUnif p) i).map_eq] at h
    rw [Measure.real, Measure.real, codeMeas, ← h]
  simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (cap_le' hp hy0 hy1) (Nat.cast_nonneg _)

lemma qmin_gt_tail {p M : ℕ} (hp : 2 ≤ p) (hM : 0 < M) {y y' : ℝ} (hy0 : 0 ≤ y) (hyy : y < y') (hy1 : y' < 1) :
    (codeMeas p M).real {c | -y < qmin (by omega) c} ≤
      exp (-(M * ((arccos (-y') - arccos (-y)) * √(1 - y' ^ 2) ^ (p - 2) / π))) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have := isProbabilityMeasure_shellUnif p
  set A := {R : Mat p 1 | -y < R ⟨0, by omega⟩ 0 / √(p : ℝ)}
  have hset : {c : Fin M → Mat p 1 | -y < qmin (by omega) c} = Set.univ.pi fun _ => A := by
    ext c
    simp only [mem_ofPred_eq, qmin, Set.mem_pi, mem_univ, true_implies, A]
    exact (Finite.lt_ciInf_iff).trans Iff.rfl
  have hms : MeasurableSet {R : Mat p 1 | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y} :=
    measurableSet_le ((measurable_mat_entry _ 0).div_const _) measurable_const
  have hA : (shellUnif p).real A = 1 - (shellUnif p).real {R | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y} := by
    have hc : A = {R : Mat p 1 | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y}ᶜ := by ext R; simp [A]
    rw [hc, probReal_compl_eq_one_sub hms]
  rw [hset, Measure.real, codeMeas, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  have hA' : ((shellUnif p) A).toReal = (shellUnif p).real A := rfl
  rw [hA', hA]
  set P := (shellUnif p).real {R | R ⟨0, by omega⟩ 0 / √(p : ℝ) ≤ -y}
  have hP1 : P ≤ 1 := measureReal_le_one
  have hL := cap_ge' hp hy0 hyy hy1
  calc (1 - P) ^ M ≤ exp (-P) ^ M := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-P)]) M
    _ = exp (-(M * P)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg M); linarith)

end Cap

/-! #### The minimum concentrates at `−√c_γ` -/

section QminLim

variable {γ : ℝ} {p : ℕ → ℕ}

lemma exp_mul_sqrt_pow (γ x : ℝ) (k : ℕ) : exp (γ * k) * √x ^ k = (exp γ * √x) ^ k := by
  rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (k : ℝ) γ]

lemma sqrt_cgam_lt_one {γ : ℝ} (hγ : 0 < γ) : √(cgam γ) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]; simp only [cgam]; linarith [exp_pos (-2 * γ)]

lemma tail_up_tendsto (hγ : 0 < γ) (hp : Tendsto p atTop atTop) {y : ℝ} (hy : √(cgam γ) < y) (hy1 : y < 1) :
    Tendsto (fun j => (Mcode γ (p j) : ℝ) * (π * √(1 - y ^ 2) ^ (p j - 2) * √(p j : ℝ))) atTop (𝓝 0) := by
  have hc0 : 0 ≤ cgam γ := (cgam_pos hγ).le
  have hy0 : 0 < y := (Real.sqrt_nonneg _).trans_lt hy
  have h1y : 0 < 1 - y ^ 2 := by nlinarith
  set ρ := exp γ * √(1 - y ^ 2)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have hc : cgam γ < y ^ 2 := by
      have := pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hc0] at this
    have h2 : 1 - y ^ 2 < exp (-2 * γ) := by simp only [cgam] at hc; linarith
    have h3 : ρ ^ 2 < 1 := by
      simp only [ρ]; rw [mul_pow, Real.sq_sqrt h1y.le, ← Real.exp_natCast_mul]
      have : exp ((2 : ℕ) * γ) * exp (-2 * γ) = 1 := by rw [← Real.exp_add]; push_cast; simp
      nlinarith [exp_pos ((2 : ℕ) * γ)]
    nlinarith
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ0 hρ1).comp hp
  have hlim2 := hlim.const_mul (2 * π / (1 - y ^ 2))
  rw [mul_zero] at hlim2
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ hlim2
  filter_upwards [hp.eventually_ge_atTop 2] with j hj
  have hpj : (0 : ℝ) < p j := by exact_mod_cast (by omega : 0 < p j)
  have hM : (Mcode γ (p j) : ℝ) ≤ 2 * exp (γ * p j) := by
    have h1 := Nat.ceil_lt_add_one (exp_pos (γ * p j)).le
    have h2 : 1 ≤ exp (γ * p j) := Real.one_le_exp (by positivity)
    simp only [Mcode]; linarith
  have hsq : √(p j : ℝ) ≤ p j := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [(by exact_mod_cast (by omega : 1 ≤ p j) : (1 : ℝ) ≤ p j)]
  have hpow : √(1 - y ^ 2) ^ (p j - 2) * (1 - y ^ 2) = √(1 - y ^ 2) ^ p j := by
    conv_rhs => rw [show p j = (p j - 2) + 2 by omega, pow_add, Real.sq_sqrt h1y.le]
  have hkey : exp (γ * p j) * √(1 - y ^ 2) ^ p j = ρ ^ p j := exp_mul_sqrt_pow γ _ _
  simp only [Function.comp_def, pow_one]
  have hs0 : 0 ≤ √(1 - y ^ 2) ^ (p j - 2) := by positivity
  calc (Mcode γ (p j) : ℝ) * (π * √(1 - y ^ 2) ^ (p j - 2) * √(p j : ℝ))
      ≤ 2 * exp (γ * p j) * (π * √(1 - y ^ 2) ^ (p j - 2) * p j) := by
        gcongr
    _ = 2 * π / (1 - y ^ 2) * (p j * (exp (γ * p j) * (√(1 - y ^ 2) ^ (p j - 2) * (1 - y ^ 2)))) := by
        field_simp
    _ = 2 * π / (1 - y ^ 2) * (p j * ρ ^ p j) := by rw [hpow, hkey]

lemma tail_low_tendsto (hγ : 0 < γ) (hp : Tendsto p atTop atTop) {y' ℓ : ℝ} (hy0 : 0 ≤ y')
    (hy : y' < √(cgam γ)) (hℓ : 0 < ℓ) :
    Tendsto (fun j => exp (-((Mcode γ (p j) : ℝ) * (ℓ * √(1 - y' ^ 2) ^ (p j - 2) / π)))) atTop (𝓝 0) := by
  have h1 := sqrt_cgam_lt_one hγ
  have h1y : 0 < 1 - y' ^ 2 := by nlinarith
  set ρ := exp γ * √(1 - y' ^ 2)
  have hρ1 : 1 < ρ := by
    have hc0 : 0 ≤ cgam γ := (cgam_pos hγ).le
    have hc : y' ^ 2 < cgam γ := by
      have := pow_lt_pow_left₀ hy hy0 two_ne_zero
      rwa [Real.sq_sqrt hc0] at this
    have h2 : exp (-2 * γ) < 1 - y' ^ 2 := by simp only [cgam] at hc; linarith
    have h3 : 1 < ρ ^ 2 := by
      simp only [ρ]; rw [mul_pow, Real.sq_sqrt h1y.le, ← Real.exp_natCast_mul]
      have : exp ((2 : ℕ) * γ) * exp (-2 * γ) = 1 := by rw [← Real.exp_add]; push_cast; simp
      nlinarith [exp_pos ((2 : ℕ) * γ)]
    nlinarith [show 0 ≤ ρ by positivity]
  set K := ℓ / (π * (1 - y' ^ 2))
  have hK : 0 < K := by positivity
  have hinf : Tendsto (fun j => K * ρ ^ p j) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hρ1).comp hp).const_mul_atTop hK
  have hg : Tendsto (fun j => (Mcode γ (p j) : ℝ) * (ℓ * √(1 - y' ^ 2) ^ (p j - 2) / π)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hinf
    filter_upwards [hp.eventually_ge_atTop 2] with j hj
    have hM : exp (γ * p j) ≤ (Mcode γ (p j) : ℝ) := Nat.le_ceil _
    have hpow : √(1 - y' ^ 2) ^ (p j - 2) * (1 - y' ^ 2) = √(1 - y' ^ 2) ^ p j := by
      conv_rhs => rw [show p j = (p j - 2) + 2 by omega, pow_add, Real.sq_sqrt h1y.le]
    have hkey : exp (γ * p j) * √(1 - y' ^ 2) ^ p j = ρ ^ p j := exp_mul_sqrt_pow γ _ _
    have e : K * ρ ^ p j = exp (γ * p j) * (ℓ * √(1 - y' ^ 2) ^ (p j - 2) / π) := by
      rw [← hkey, ← hpow]; simp only [K]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)

lemma abs_qmin_le {p M : ℕ} (hp : 0 < p) (hM : 0 < M) {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) :
    |qmin hp c| ≤ 1 := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq : ∀ i, |c i ⟨0, hp⟩ 0 / √(p : ℝ)| ≤ 1 := fun i => by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hp0), div_le_one (Real.sqrt_pos.2 hp0)]
    rw [← Real.sqrt_sq_eq_abs, ← hc i]
    refine Real.sqrt_le_sqrt ?_
    simp only [sqn, frob]
    have h1 : c i ⟨0, hp⟩ 0 ^ 2 ≤ ∑ b : Fin 1, c i ⟨0, hp⟩ b * c i ⟨0, hp⟩ b := by
      simp [pow_two]
    exact h1.trans (Finset.single_le_sum (f := fun r => ∑ b : Fin 1, c i r b * c i r b)
      (fun r _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _) (Finset.mem_univ _))
  have hbdd : BddBelow (Set.range fun i => c i ⟨0, hp⟩ 0 / √(p : ℝ)) :=
    ⟨-1, by rintro _ ⟨i, rfl⟩; exact (abs_le.1 (hq i)).1⟩
  rw [abs_le]; constructor
  · exact le_ciInf fun i => (abs_le.1 (hq i)).1
  · exact (ciInf_le hbdd ⟨0, hM⟩).trans (abs_le.1 (hq _)).2

/-- `E min_i q_i → −√c_γ` for the pure code. -/
lemma qmin_mean (hγ : 0 < γ) (hp : Tendsto p atTop atTop) (hpos : ∀ j, 0 < p j) :
    Tendsto (fun j => ∫ c, qmin (hpos j) c ∂codeMeas (p j) (Mcode γ (p j))) atTop (𝓝 (-√(cgam γ))) := by
  have hc1 := sqrt_cgam_lt_one hγ
  have hc0 : 0 < √(cgam γ) := Real.sqrt_pos.2 (cgam_pos hγ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set sc := √(cgam γ)
  set e := min (ε / 4) (min (sc / 2) ((1 - sc) / 2))
  have he0 : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ sc / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ (1 - sc) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set yp := sc + e
  set ym := sc - e
  set y' := sc - e / 2
  have hℓ : 0 < arccos (-y') - arccos (-ym) := by
    have := arccos_lt_arccos (x := -y') (y := -ym) (by simp only [y']; linarith)
      (by simp only [y', ym]; linarith) (by simp only [ym]; linarith)
    linarith
  have T1 := tail_up_tendsto hγ hp (y := yp) (by simp only [yp]; linarith) (by simp only [yp]; linarith)
  have T2 := tail_low_tendsto hγ hp (y' := y') (by simp only [y']; linarith) (by simp only [y']; linarith) hℓ
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 T1) (ε / 8) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 T2) (ε / 8) (by positivity)
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 ((tendsto_atTop.1 hp) 2)
  refine ⟨max N1 (max N2 N3), fun j hj => ?_⟩
  have a1 := hN1 j (le_of_max_le_left hj)
  have a2 := hN2 j (le_of_max_le_left (le_of_max_le_right hj))
  have hp2 : 2 ≤ p j := hN3 j (le_of_max_le_right (le_of_max_le_right hj))
  rw [Real.dist_eq, sub_zero] at a1 a2
  set μc := codeMeas (p j) (Mcode γ (p j))
  have hM := Mcode_pos γ (p j)
  set E1 := {c : Fin (Mcode γ (p j)) → Mat (p j) 1 | qmin (hpos j) c ≤ -yp}
  set E2 := {c : Fin (Mcode γ (p j)) → Mat (p j) 1 | -ym < qmin (hpos j) c}
  have hE1 : MeasurableSet E1 := measurableSet_le (measurable_qmin _) measurable_const
  have hE2 : MeasurableSet E2 := measurableSet_lt measurable_const (measurable_qmin _)
  have P1 : μc.real E1 ≤ ε / 8 := by
    have := qmin_le_tail (p := p (j)) (M := Mcode γ (p j)) hp2 hM (y := yp) (by simp only [yp]; linarith)
      (by simp only [yp]; linarith)
    exact this.trans (le_of_abs_le a1.le)
  have P2 : μc.real E2 ≤ ε / 8 := by
    have := qmin_gt_tail (p := p j) (M := Mcode γ (p j)) hp2 hM (y := ym) (y' := y')
      (by simp only [ym]; linarith) (by simp only [ym, y']; linarith) (by simp only [y']; linarith)
    exact this.trans (le_of_abs_le a2.le)
  have hae := (ae_code_shell (M := Mcode γ (p j)) (hpos j))
  have hint : Integrable (qmin (hpos j)) μc :=
    (integrable_const (1 : ℝ)).mono' (measurable_qmin _).aestronglyMeasurable
      (hae.mono fun c hc => by rw [Real.norm_eq_abs]; exact abs_qmin_le (hpos j) hM hc)
  have hpt : ∀ᵐ c ∂μc, |qmin (hpos j) c + sc| ≤ e + (E1.indicator (fun _ => 2) c + E2.indicator (fun _ => 2) c) := by
    filter_upwards [hae] with c hc
    have hb := abs_le.1 (abs_qmin_le (hpos j) hM hc)
    by_cases h1 : c ∈ E1
    · rw [Set.indicator_of_mem h1]
      have : 0 ≤ E2.indicator (fun _ => (2 : ℝ)) c := Set.indicator_nonneg (fun _ _ => by norm_num) _
      rw [abs_le]; constructor <;> linarith
    · by_cases h2 : c ∈ E2
      · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
        rw [abs_le]; constructor <;> linarith
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        simp only [E1, E2, mem_ofPred_eq, not_le, not_lt] at h1 h2
        simp only [yp, ym] at h1 h2
        rw [abs_le]; constructor <;> linarith
  have hI2 : Integrable (fun c => e + (E1.indicator (fun _ => (2 : ℝ)) c + E2.indicator (fun _ => (2 : ℝ)) c)) μc :=
    (integrable_const e).add (((integrable_const _).indicator hE1).add ((integrable_const _).indicator hE2))
  have hmain : ∫ c, |qmin (hpos j) c + sc| ∂μc ≤
      ∫ c, (e + (E1.indicator (fun _ => (2 : ℝ)) c + E2.indicator (fun _ => (2 : ℝ)) c)) ∂μc :=
    integral_mono_ae (hint.add (integrable_const sc)).abs hI2 hpt
  rw [integral_add (f := fun _ => e) (g := fun c => E1.indicator (fun _ => (2 : ℝ)) c +
      E2.indicator (fun _ => (2 : ℝ)) c) (integrable_const e) (((integrable_const _).indicator hE1).add
      ((integrable_const _).indicator hE2)),
    integral_add (f := fun c => E1.indicator (fun _ => (2 : ℝ)) c) (g := fun c => E2.indicator (fun _ => (2 : ℝ)) c)
      ((integrable_const _).indicator hE1) ((integrable_const _).indicator hE2),
    integral_indicator_const _ hE1, integral_indicator_const _ hE2] at hmain
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmain
  rw [Real.dist_eq, sub_neg_eq_add]
  have h3 : |(∫ c, qmin (hpos j) c ∂μc) + sc| ≤ ∫ c, |qmin (hpos j) c + sc| ∂μc := by
    have : ∫ c, (qmin (hpos j) c + sc) ∂μc = (∫ c, qmin (hpos j) c ∂μc) + sc := by
      rw [integral_add hint (integrable_const sc)]; simp
    rw [← this]; exact abs_integral_le_integral_abs
  linarith

/-! #### Rotation invariance of the code -/

lemma codeMeas_map_orth {p M : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (codeMeas p M).map (fun c i => O * c i) = codeMeas p M := by
  have := isProbabilityMeasure_shellUnif p
  have hmeas : Measurable (fun R : Mat p 1 => O * R) := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_mat_entry k b)
  have : ∀ i : Fin M, SigmaFinite ((shellUnif p).map (fun R : Mat p 1 => O * R)) := fun _ => by
    rw [shellUnif_map_orth hO]; infer_instance
  unfold codeMeas
  rw [Measure.pi_map_pi (fun _ => hmeas.aemeasurable)]
  simp_rw [shellUnif_map_orth hO]

lemma iInf_add_const {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) (C : ℝ) : ⨅ i, (f i + C) = (⨅ i, f i) + C := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact (Monotone.map_ciInf_of_continuousAt (f := fun x => x + C) (continuous_id.add continuous_const).continuousAt
    (fun _ _ h => by simp only; linarith) (Set.finite_range f).bddBelow).symm

/-- `E_code min_i ⟨g, R_i⟩ = |g| √p E min_i q_i`. -/
lemma integral_iInf_frob {p M : ℕ} (hp : 0 < p) (hM : 0 < M) (g : Mat p 1) :
    ∫ c, (⨅ i, frob g (c i)) ∂codeMeas p M = √(sqn g) * √(p : ℝ) * ∫ c, qmin hp c ∂codeMeas p M := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  by_cases hg : sqn g = 0
  · have hg0 : g = 0 := by
      ext r a
      simp only [sqn, frob] at hg
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun a _ =>
        mul_self_nonneg (g r a))).1 hg r (Finset.mem_univ r)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (g r a))).1 h a (Finset.mem_univ a)
      simpa using mul_self_eq_zero.1 this
    subst hg0
    simp [frob, hg]
  have hg0 : 0 < sqn g := lt_of_le_of_ne (frob_self_nonneg g) (Ne.symm hg)
  set E1 : Mat p 1 := Matrix.of fun i _ => if i = ⟨0, hp⟩ then 1 else 0
  set U : Mat p 1 := (√(sqn g))⁻¹ • g
  have hE1 : E1ᵀ * E1 = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp [E1, Matrix.mul_apply, Finset.sum_ite_eq']
  have hU : Uᵀ * U = 1 := by
    ext a b; fin_cases a; fin_cases b
    have h1 : (gᵀ * g) 0 0 = sqn g := by simp [sqn, frob, Matrix.mul_apply]
    have hs := Real.sqrt_pos.2 hg0
    simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq]
    rw [h1, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hg0.le, inv_mul_cancel₀ hg0.ne']
  obtain ⟨O, hOg, hOe⟩ := exists_orth_map_orthonormal_cols hp E1 U hE1 hU
  have hO : Oᵀ * O = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hOg
    simpa using this
  have hOtg : Oᵀ * g = √(sqn g) • E1 := by
    have hg' : g = √(sqn g) • U := by
      simp only [U, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hg0).ne', one_smul]
    conv_lhs => rw [hg']
    rw [Matrix.mul_smul, ← hOe, ← Matrix.mul_assoc, hO, Matrix.one_mul]
  have hmeasF : Measurable (fun c : Fin M → Mat p 1 => ⨅ i, frob g (c i)) :=
    Measurable.iInf fun i => by
      have : (fun c : Fin M → Mat p 1 => frob g (c i)) = fun c => ∑ r, ∑ a, g r a * c i r a := rfl
      rw [this]
      exact Finset.measurable_sum _ fun r _ => Finset.measurable_sum _ fun a _ =>
        measurable_const.mul ((measurable_mat_entry r a).comp (measurable_pi_apply i))
  have hmeasO : Measurable (fun c : Fin M → Mat p 1 => fun i => O * c i) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((measurable_mat_entry k b).comp (measurable_pi_apply i))
  rw [← codeMeas_map_orth (M := M) hO, integral_map hmeasO.aemeasurable hmeasF.aestronglyMeasurable,
    codeMeas_map_orth hO]
  have hpt : ∀ c : Fin M → Mat p 1, (⨅ i, frob g (O * c i)) = √(sqn g) * √(p : ℝ) * qmin hp c := fun c => by
    have e1 : ∀ i, frob g (O * c i) = √(sqn g) * √(p : ℝ) * (c i ⟨0, hp⟩ 0 / √(p : ℝ)) := fun i => by
      rw [frob_mul_left, hOtg]
      have : frob (√(sqn g) • E1) (c i) = √(sqn g) * c i ⟨0, hp⟩ 0 := by
        simp [frob, E1, Finset.sum_ite_eq']
      rw [this]; field_simp
    simp_rw [e1]
    rw [qmin, Real.mul_iInf_of_nonneg (by positivity)]
  simp_rw [hpt]
  rw [integral_const_mul]

end QminLim

/-! #### Part (iii): the auxiliary values -/

section Aux

variable {n p : ℕ}

lemma sqn_gc_eq (ω : Noise n p 1 → ℝ) :
    sqn (gc ω : Mat p 1) = ∑ r : Fin p, ω (Sum.inr (Sum.inl (r, 0))) ^ 2 := by
  simp [sqn, frob, gc, Xof, pow_two]

lemma sqn_hc_eq (ω : Noise n p 1 → ℝ) :
    sqn (hc ω : Mat n 1) = ∑ r : Fin n, ω (Sum.inr (Sum.inr (r, 0))) ^ 2 := by
  simp [sqn, frob, hc, Xof, pow_two]

lemma norm_gc (hp : 0 < p) :
    Integrable (fun ω : Noise n p 1 → ℝ => √(sqn (gc ω : Mat p 1))) (gam n p 1) ∧
      |(∫ ω, √(sqn (gc ω : Mat p 1)) ∂gam n p 1) / √(p : ℝ) - 1| ≤ √(C4 / p) := by
  have h := pi_norm_mean (ι := Noise n p 1) hp (fun r : Fin p => (Sum.inr (Sum.inl (r, 0)) : Noise n p 1))
    (fun a b h => by simpa using h)
  simp_rw [sqn_gc_eq]; exact h

lemma norm_hc (hn : 0 < n) :
    Integrable (fun ω : Noise n p 1 → ℝ => √(sqn (hc ω : Mat n 1))) (gam n p 1) ∧
      |(∫ ω, √(sqn (hc ω : Mat n 1)) ∂gam n p 1) / √(n : ℝ) - 1| ≤ √(C4 / n) := by
  have h := pi_norm_mean (ι := Noise n p 1) hn (fun r : Fin n => (Sum.inr (Sum.inr (r, 0)) : Noise n p 1))
    (fun a b h => by simpa using h)
  simp_rw [sqn_hc_eq]; exact h

lemma measurable_gc : Measurable (fun ω : Noise n p 1 → ℝ => (gc ω : Mat p 1)) :=
  measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun a => measurable_pi_apply _

lemma measurable_hc : Measurable (fun ω : Noise n p 1 → ℝ => (hc ω : Mat n 1)) :=
  measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun a => measurable_pi_apply _

lemma abs_frob_le_sqrt (A B : Mat p 1) : |frob A B| ≤ √(sqn A) * √(sqn B) := by
  have h := abs_frob_le A B
  simpa [sqn] using h

end Aux

/-! ### The pure code: basic facts -/

section Basic

variable {n p M : ℕ}

lemma mem_shell_one1_iff (R : Mat p 1) : R ∈ shell p one1 (m := p) ↔ sqn R = p := by
  change Rᵀ * R = (p : ℝ) • one1 ↔ _
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simpa [sqn, frob, Matrix.mul_apply] using h0
  · intro h
    ext i j; fin_cases i; fin_cases j
    simpa [sqn, frob, Matrix.mul_apply] using h

lemma ae_code_shell' (hp : 0 < p) : ∀ᵐ c ∂codeMeas p M, ∀ i, c i ∈ shell p one1 (m := p) :=
  (ae_code_shell hp).mono fun c hc i => (mem_shell_one1_iff _).2 (hc i)

/-- The law of `XR` for `R` on the shell is that of `h`. -/
lemma map_Xc_code (hp : 0 < p) {R : Mat p 1} (hR : R ∈ shell p one1 (m := p)) :
    (gam n p 1).map (fun ω => Xc ω * R) = (gam n p 1).map (fun ω => hc ω * one1ᵀ) :=
  (lem_process (n := n) (p := p) (k := 1) hp one1 one1 (by simp [one1])
    ({0} : Set (Mat n 1)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
    (fun _ hm => absurd hm (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
    ⟨(integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V1, Vt, mmSet]),
     (integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V0, Vt, mmSet])⟩
    (fun _ hm => absurd hm (Set.notMem_empty _))).2.2.2.1 R hR

lemma continuous_Xc_mul (R : Mat p 1) : Continuous (fun ω : Noise n p 1 → ℝ => Xc ω * R) := by
  refine continuous_pi fun r => continuous_pi fun a => ?_
  simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop

lemma continuous_sqn {m l : ℕ} : Continuous (fun A : Matrix (Fin m) (Fin l) ℝ => sqn A) := by
  simp only [sqn, frob]; fun_prop

/-- `E|XR|² = n` for `R` on the shell. -/
lemma sqn_Xc_code (hp : 0 < p) {R : Mat p 1} (hR : R ∈ shell p one1 (m := p)) :
    Integrable (fun ω => sqn (Xc ω * R)) (gam n p 1) ∧ ∫ ω, sqn (Xc ω * R) ∂(gam n p 1) = n := by
  have hl := map_Xc_code (n := n) hp hR
  obtain ⟨hi, he⟩ := gam_sqn_hc_Bh (n := n) (p := p) (QR := one1) (Bh := one1) (by simp [one1])
  have hm1 : AEMeasurable (fun ω : Noise n p 1 → ℝ => Xc ω * R) (gam n p 1) :=
    (continuous_Xc_mul R).measurable.aemeasurable
  have hm2 : AEMeasurable (fun ω : Noise n p 1 → ℝ => hc ω * one1ᵀ) (gam n p 1) := by
    refine Measurable.aemeasurable ?_
    refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
    simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
  have hs : AEStronglyMeasurable (fun A : Mat n 1 => sqn A) ((gam n p 1).map (fun ω => hc ω * one1ᵀ)) :=
    continuous_sqn.aestronglyMeasurable
  have hs' : AEStronglyMeasurable (fun A : Mat n 1 => sqn A) ((gam n p 1).map (fun ω => Xc ω * R)) :=
    continuous_sqn.aestronglyMeasurable
  constructor
  · have h1 := (integrable_map_measure hs' hm1).1 (by rw [hl]; exact (integrable_map_measure hs hm2).2 hi)
    exact h1
  · rw [← integral_map hm1 hs', hl, integral_map hm2 hs, he]; simp [one1, Matrix.trace]

end Basic

namespace PureCode

variable {γ : ℝ} {n p : ℕ → ℕ}

lemma v1_eq (j : ℕ) (hn : 0 < n j) (x : Ω γ n p j) :
    v1 γ n p j x = ⨅ i, √((n j : ℝ) * sqn (Xc x.1 * x.2 i)) := by
  simp only [v1]
  rw [V1_eq_sInf_range]
  have : ∀ i, PhiR (shell (n j) one1 (m := n j)) 0 (x.2 i) (Xc x.1 * x.2 i) = √((n j : ℝ) * sqn (Xc x.1 * x.2 i)) :=
    fun i => PhiR_shell_one1 hn _ _
  simp only [this]
  rfl

lemma v1_nonneg (j : ℕ) (hn : 0 < n j) (x : Ω γ n p j) : 0 ≤ v1 γ n p j x := by
  rw [v1_eq j hn]
  exact Real.iInf_nonneg fun i => Real.sqrt_nonneg _

lemma v1_le (j : ℕ) (hn : 0 < n j) (x : Ω γ n p j) (i : Fin (Mcode γ (p j))) :
    v1 γ n p j x ≤ √((n j : ℝ) * sqn (Xc x.1 * x.2 i)) := by
  rw [v1_eq j hn]
  exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact Real.sqrt_nonneg _⟩ i

lemma measurable_v1 (j : ℕ) (hn : 0 < n j) : Measurable (v1 γ n p j) := by
  have : v1 γ n p j = fun x : Ω γ n p j => ⨅ i, √((n j : ℝ) * sqn (Xc x.1 * x.2 i)) :=
    funext (v1_eq j hn)
  rw [this]
  refine Measurable.iInf fun i => ?_
  have h : Measurable (fun x : Ω γ n p j => Xc x.1 * x.2 i) := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
    refine Finset.measurable_sum _ fun q _ => ?_
    have h1 : Measurable (fun x : Ω γ n p j => x.1 (Sum.inl (r, q))) :=
      (measurable_pi_apply _).comp measurable_fst
    have h2 : Measurable (fun x : Ω γ n p j => x.2 i q a) :=
      (measurable_pi_apply a).comp ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_snd))
    exact (measurable_const.mul h1).mul h2
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul (continuous_sqn.measurable.comp h)))

instance (j : ℕ) : IsProbabilityMeasure (μ γ n p j) := by
  unfold μ; infer_instance

/-- Fubini for events: `P(E) = E_code P(E | code)`. -/
lemma measureReal_eq_integral (j : ℕ) {E : Set (Ω γ n p j)} (hE : MeasurableSet E) :
    (μ γ n p j).real E = ∫ c, (gam (n j) (p j) 1).real ((fun ω => (ω, c)) ⁻¹' E)
      ∂codeMeas (p j) (Mcode γ (p j)) := by
  rw [Measure.real, μ, Measure.prod_apply_symm hE, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => measureReal_nonneg)]
  · congr 1
    refine lintegral_congr fun c => ?_
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · exact (measurable_measure_prodMk_right hE).ennreal_toReal.aestronglyMeasurable

lemma measurable_Xc_code (j : ℕ) (i : Fin (Mcode γ (p j))) :
    Measurable (fun x : Ω γ n p j => Xc x.1 * x.2 i) := by
  refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
  simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
  refine Finset.measurable_sum _ fun q _ => ?_
  have h1 : Measurable (fun x : Ω γ n p j => x.1 (Sum.inl (r, q))) :=
    (measurable_pi_apply _).comp measurable_fst
  have h2 : Measurable (fun x : Ω γ n p j => x.2 i q a) :=
    (measurable_pi_apply a).comp ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_snd))
  exact (measurable_const.mul h1).mul h2

lemma integrable_sqn_code (j : ℕ) (hp : 0 < p j) (i : Fin (Mcode γ (p j))) :
    Integrable (fun x : Ω γ n p j => sqn (Xc x.1 * x.2 i)) (μ γ n p j) := by
  have hm : Measurable (fun x : Ω γ n p j => sqn (Xc x.1 * x.2 i)) :=
    continuous_sqn.measurable.comp (measurable_Xc_code j i)
  rw [μ, integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_code_shell' (M := Mcode γ (p j)) hp] with c hc
    exact (sqn_Xc_code hp (hc i)).1
  · refine (integrable_const ((n j : ℝ))).congr ?_
    filter_upwards [ae_code_shell' (M := Mcode γ (p j)) hp] with c hc
    simp only [Real.norm_eq_abs]
    rw [← (sqn_Xc_code (n := n j) hp (hc i)).2]
    exact integral_congr_ae (ae_of_all _ fun ω => (abs_of_nonneg (frob_self_nonneg _)).symm)

lemma integrable_v1 (j : ℕ) (hn : 0 < n j) (hp : 0 < p j) : Integrable (v1 γ n p j) (μ γ n p j) := by
  have i0 : Fin (Mcode γ (p j)) := ⟨0, Mcode_pos γ (p j)⟩
  refine Integrable.mono' (((integrable_const ((n j : ℝ))).add (integrable_sqn_code j hp i0)).div_const 2)
    (measurable_v1 j hn).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (v1_nonneg j hn x)]
  refine (v1_le j hn x i0).trans ?_
  have h0 : 0 ≤ sqn (Xc x.1 * x.2 i0) := frob_self_nonneg _
  have := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((n j : ℝ) - sqn (Xc x.1 * x.2 i0))] :
    (n j : ℝ) * sqn (Xc x.1 * x.2 i0) ≤ (((n j : ℝ) + sqn (Xc x.1 * x.2 i0)) / 2) ^ 2)
  rwa [Real.sqrt_sq (by positivity)] at this

/-- `M e^{−(n/2)(s − 1 − log s)} → 0` for `s ∈ (0, s_γ)`. -/
lemma code_rate_tendsto {α : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) {s : ℝ}
    (hs0 : 0 < s) (hss : s < sgam α γ) :
    Tendsto (fun j => (Mcode γ (p j) : ℝ) * exp (-((n j : ℝ) / 2) * (s - 1 - log s))) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨⟨hs0', hs1'⟩, -, hgt, -⟩ := sgam_props hα0 hγ
  have hI : γ < Irate α s := hgt s ⟨hs0, hss⟩
  set K := s - 1 - log s
  have hK : Irate α s = α / 2 * K := rfl
  set δ := (Irate α s - γ) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hev : ∀ᶠ j in atTop, γ + δ ≤ (n j : ℝ) / p j * (K / 2) := by
    have h := hs.ratio.mul_const (K / 2)
    have hlim : α * (K / 2) = Irate α s := by rw [hK]; ring
    rw [hlim] at h
    exact h.eventually (le_mem_nhds (by simp only [δ]; linarith))
  have hp : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hlim : Tendsto (fun j => 2 * exp (-δ * p j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => -δ * (p j : ℝ)) atTop atBot := hp.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ hlim
  filter_upwards [hev] with j hj
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
  have hM : (Mcode γ (p j) : ℝ) ≤ 2 * exp (γ * p j) := by
    have h1 := Nat.ceil_lt_add_one (exp_pos (γ * p j)).le
    have h2 : 1 ≤ exp (γ * p j) := Real.one_le_exp (by positivity)
    simp only [Mcode]; linarith
  have hexp : exp (γ * p j) * exp (-((n j : ℝ) / 2) * K) ≤ exp (-δ * p j) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : (n j : ℝ) / 2 * K = (n j : ℝ) / p j * (K / 2) * p j := by field_simp
    nlinarith
  calc (Mcode γ (p j) : ℝ) * exp (-((n j : ℝ) / 2) * K) ≤ 2 * exp (γ * p j) * exp (-((n j : ℝ) / 2) * K) :=
        mul_le_mul_of_nonneg_right hM (exp_pos _).le
    _ ≤ 2 * exp (-δ * p j) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by norm_num)

/-- `c ↦ P(E | c)` is integrable. -/
lemma integrable_slice (j : ℕ) {E : Set (Ω γ n p j)} (hE : MeasurableSet E) :
    Integrable (fun c => (gam (n j) (p j) 1).real ((fun ω => (ω, c)) ⁻¹' E)) (codeMeas (p j) (Mcode γ (p j))) :=
  (integrable_const (1 : ℝ)).mono' (measurable_measure_prodMk_right hE).ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun c => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- The bound of `prop:code` (i) for the random code. -/
lemma prob_v1_le (j : ℕ) (hn : 0 < n j) (hp : 0 < p j) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (μ γ n p j).real {x | v1 γ n p j x ≤ √s * n j} ≤
      (Mcode γ (p j) : ℝ) * exp (-((n j : ℝ) / 2) * (s - 1 - log s)) := by
  have hE : MeasurableSet {x | v1 γ n p j x ≤ √s * n j} :=
    measurableSet_le (measurable_v1 j hn) measurable_const
  rw [measureReal_eq_integral j hE]
  refine (integral_mono_ae (integrable_slice j hE)
    (integrable_const ((Mcode γ (p j) : ℝ) * exp (-((n j : ℝ) / 2) * (s - 1 - log s)))) ?_).trans ?_
  · filter_upwards [ae_code_shell' (M := Mcode γ (p j)) hp] with c hc
    exact prob_V1_code_le hn hp (Mcode_pos γ (p j)) c hc hs
  · simp

/-- **`prop:code`** (i), probability part. -/
theorem code_i_prob {α : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) :
    ∀ s < sgam α γ, ProbTo0 (μ γ n p) fun j => {x | v1 γ n p j x / n j ≤ √s} := by
  intro s hs'
  have hα0 : 0 < α := by linarith
  obtain ⟨⟨hg0, hg1⟩, -, -, -⟩ := sgam_props hα0 hγ
  set s' : ℝ := if 0 < s then s else sgam α γ / 2
  have hs'0 : 0 < s' := by simp only [s']; split_ifs <;> linarith
  have hs'1 : s' < sgam α γ := by simp only [s']; split_ifs <;> linarith
  have hsq : √s ≤ √s' := by
    simp only [s']; split_ifs with h
    · exact le_rfl
    · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 h)]; exact Real.sqrt_nonneg _
  refine squeeze_zero (fun j => measureReal_nonneg) (fun j => ?_) (code_rate_tendsto hα hγ hs hs'0 hs'1)
  have hn := (hs.pos j).1
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans
    (prob_v1_le j hn (hs.pos j).2 ⟨hs'0, hs'1.trans hg1⟩)
  simp only [mem_ofPred_eq] at hx ⊢
  rw [div_le_iff₀ hn0] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hsq hn0.le)

/-- **`prop:code`** (i), mean part. -/
theorem code_i_mean {α : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) :
    LiminfGe (fun j => (∫ x, v1 γ n p j x ∂μ γ n p j) / n j) (√(sgam α γ)) := by
  intro ε hε
  have hα0 : 0 < α := by linarith
  obtain ⟨⟨hg0, hg1⟩, -, -, -⟩ := sgam_props hα0 hγ
  set t := √(sgam α γ) - ε / 2 with htd
  by_cases ht : t ≤ 0
  · refine Eventually.of_forall fun j => ?_
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have : 0 ≤ (∫ x, v1 γ n p j x ∂μ γ n p j) / n j :=
      div_nonneg (integral_nonneg fun x => v1_nonneg j (hs.pos j).1 x) hn0.le
    show √(sgam α γ) - ε ≤ _
    linarith
  push Not at ht
  have ht1 : t < 1 := by
    have : √(sgam α γ) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hg1
    linarith
  have hts : t ^ 2 < sgam α γ := by
    have h1 : t < √(sgam α γ) := by linarith
    have := pow_lt_pow_left₀ h1 ht.le two_ne_zero
    rwa [Real.sq_sqrt hg0.le] at this
  have hP := code_i_prob hα hγ hs (t ^ 2) hts
  filter_upwards [hP.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 2))] with j hj
  have hn := (hs.pos j).1
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  show √(sgam α γ) - ε ≤ _
  rw [Real.sqrt_sq ht.le] at hj
  set E := {x | v1 γ n p j x / n j ≤ t}
  have hE : MeasurableSet E := measurableSet_le ((measurable_v1 j hn).div_const _) measurable_const
  have hpt : ∀ x, t * n j - E.indicator (fun _ => t * n j) x ≤ v1 γ n p j x := fun x => by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, sub_self]; exact v1_nonneg j hn x
    · rw [Set.indicator_of_notMem hx, sub_zero]
      simp only [E, mem_ofPred_eq, not_le, lt_div_iff₀ hn0] at hx
      exact hx.le
  have hint : ∫ x, (t * n j - E.indicator (fun _ => t * n j) x) ∂μ γ n p j ≤ ∫ x, v1 γ n p j x ∂μ γ n p j :=
    integral_mono (((integrable_const (t * n j)).sub
      ((integrable_const (t * n j)).indicator hE))) (integrable_v1 j hn (hs.pos j).2) hpt
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hE), integral_const,
    integral_indicator_const _ hE] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul] at hint
  rw [le_div_iff₀ hn0]
  have hPE : (μ γ n p j).real E ≤ ε / 2 := hj
  have h1 : (μ γ n p j).real E * (t * n j) ≤ ε / 2 * n j := by
    have hP0 : 0 ≤ (μ γ n p j).real E := measureReal_nonneg
    have h2 : (μ γ n p j).real E * (t * n j) ≤ (μ γ n p j).real E * n j := by
      rw [← mul_assoc, mul_comm _ t, mul_assoc]
      have := mul_le_mul_of_nonneg_right ht1.le (mul_nonneg hP0 hn0.le)
      linarith
    have h3 := mul_le_mul_of_nonneg_right hPE hn0.le
    linarith
  nlinarith

/-! #### From almost every fixed code sequence to the random code -/

lemma log_Mcode_rate (hγ : 0 < γ) (hp : Tendsto p atTop atTop) :
    Tendsto (fun j => log (Mcode γ (p j)) / p j) atTop (𝓝 γ) := by
  have hp' : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hup : Tendsto (fun j => γ + log 2 / p j) atTop (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := log 2)).div_atTop hp' |>.const_add γ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  all_goals filter_upwards [hp'.eventually_gt_atTop 0] with j hj
  · rw [le_div_iff₀ hj]
    have h1 : exp (γ * p j) ≤ (Mcode γ (p j) : ℝ) := Nat.le_ceil _
    have := Real.log_le_log (exp_pos _) h1
    rwa [Real.log_exp] at this
  · rw [div_le_iff₀ hj, add_mul, div_mul_cancel₀ _ hj.ne']
    have h1 := Nat.ceil_lt_add_one (exp_pos (γ * p j)).le
    have h2 : 1 ≤ exp (γ * p j) := Real.one_le_exp (by positivity)
    have h3 : (Mcode γ (p j) : ℝ) ≤ 2 * exp (γ * p j) := by simp only [Mcode]; linarith
    have hM0 : (0 : ℝ) < Mcode γ (p j) := Nat.cast_pos.2 (Mcode_pos γ (p j))
    have := Real.log_le_log hM0 h3
    rw [Real.log_mul two_ne_zero (exp_pos _).ne', Real.log_exp] at this
    linarith

/-- If, along every subsequence on which `p` is strictly increasing, `F_j(code_j) → 0` for almost every
independent sequence of codes, then `E F_j(code) → 0` (for `F` bounded). -/
lemma tendsto_integral_code {F : ∀ j, (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ} {B : ℝ}
    (hm : ∀ j, Measurable (F j)) (hB : ∀ j, ∀ᵐ c ∂codeMeas (p j) (Mcode γ (p j)), |F j c| ≤ B)
    (hp : Tendsto p atTop atTop)
    (hconv : ∀ J : ℕ → ℕ, Tendsto J atTop atTop → StrictMono (p ∘ J) →
      ∀ᵐ ω' ∂(Measure.infinitePi fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))),
        Tendsto (fun k => F (J k) (ω' k)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ c, F j c ∂codeMeas (p j) (Mcode γ (p j))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hφp⟩ := strictMono_subseq_of_tendsto_atTop (hp.comp hns)
  set J := ns ∘ φ
  have hJ : Tendsto J atTop atTop := hns.comp hφ.tendsto_atTop
  refine ⟨φ, ?_⟩
  set P := Measure.infinitePi fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))
  have heq : ∀ k, ∫ c, F (J k) c ∂codeMeas (p (J k)) (Mcode γ (p (J k))) = ∫ ω', F (J k) (ω' k) ∂P := fun k => by
    rw [← Measure.infinitePi_map_eval (fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))) k,
      integral_map (measurable_pi_apply k).aemeasurable (hm (J k)).aestronglyMeasurable]
  show Tendsto (fun k => ∫ c, F (J k) c ∂codeMeas (p (J k)) (Mcode γ (p (J k)))) atTop (𝓝 0)
  simp_rw [heq]
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun k ω' => F (J k) (ω' k))
    (f := fun _ => 0) (fun _ => B) (fun k => ((hm (J k)).comp (measurable_pi_apply k)).aestronglyMeasurable)
    (integrable_const B) (fun k => ?_) (hconv J hJ (by simpa [J, Function.comp_def] using hφp))
  · simpa using h
  · have h1 := hB (J k)
    rw [← Measure.infinitePi_map_eval (fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))) k] at h1
    simpa [Real.norm_eq_abs] using ae_of_ae_map (measurable_pi_apply k).aemeasurable h1

/-- Along a subsequence with `p` strictly increasing, almost every independent sequence of random codes satisfies
the hypotheses of `prop_fixedcode_a`. -/
lemma ae_fixedCodes {α : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hw : 1 - α ^ (-(1 / 2 : ℝ)) ≤ sgam α γ) {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hJp : StrictMono (p ∘ J)) :
    ∀ᵐ ω' ∂(Measure.infinitePi fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))),
      FixedCodes α γ (n ∘ J) (p ∘ J) (fun k => Mcode γ (p (J k))) (fun k => ω' k) ∧
      TpLimsupNonpos (n := n ∘ J) (M := fun k => Mcode γ (p (J k))) (fun k => ω' k) ((1 - sgam α γ) ^ 2) := by
  set P := Measure.infinitePi fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))
  have hsJ : Sizes α (n ∘ J) (p ∘ J) :=
    ⟨fun k => hs.pos (J k), hs.tend.comp hJ, hs.ratio.comp hJ⟩
  have hT := prop_fixedcode_b (n := n ∘ J) (p := p ∘ J) hα hγ hsJ hJp.injective hw P
    (fun k ω' => ω' k) (fun k => (measurable_pi_apply k).aemeasurable)
    (fun k => Measure.infinitePi_map_eval _ k)
  have hsh : ∀ᵐ ω' ∂P, ∀ k i, ω' k i ∈ shell (p (J k)) one1 (m := p (J k)) := by
    rw [ae_all_iff]; intro k
    have h1 := ae_code_shell' (M := Mcode γ (p (J k))) (hs.pos (J k)).2
    rw [← Measure.infinitePi_map_eval (fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))) k] at h1
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h1
  filter_upwards [hT, hsh] with ω' h1 h2
  exact ⟨⟨hα, hγ, hsJ, fun k => Mcode_pos γ _, h2, log_Mcode_rate hγ (hs.tend.comp hJ)⟩, h1⟩

/-- For a code on the shell, `V₁` is integrable with `E V₁ ≤ n`. -/
lemma slice_v1 (j : ℕ) (hn : 0 < n j) (hp : 0 < p j) {c : Fin (Mcode γ (p j)) → Mat (p j) 1}
    (hc : ∀ i, c i ∈ shell (p j) one1 (m := p j)) :
    Measurable (fun ω => v1 γ n p j (ω, c)) ∧ Integrable (fun ω => v1 γ n p j (ω, c)) (gam (n j) (p j) 1) ∧
      ∫ ω, v1 γ n p j (ω, c) ∂gam (n j) (p j) 1 ≤ n j := by
  have i0 : Fin (Mcode γ (p j)) := ⟨0, Mcode_pos γ (p j)⟩
  have hm : Measurable (fun ω => v1 γ n p j (ω, c)) := (measurable_v1 j hn).comp measurable_prodMk_right
  obtain ⟨hi, he⟩ := sqn_Xc_code (n := n j) hp (hc i0)
  have hb : ∀ ω, v1 γ n p j (ω, c) ≤ ((n j : ℝ) + sqn (Xc ω * c i0)) / 2 := fun ω => by
    refine (v1_le j hn (ω, c) i0).trans ?_
    have h0 : 0 ≤ sqn (Xc ω * c i0) := frob_self_nonneg _
    have := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((n j : ℝ) - sqn (Xc ω * c i0))] :
      (n j : ℝ) * sqn (Xc ω * c i0) ≤ (((n j : ℝ) + sqn (Xc ω * c i0)) / 2) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hI : Integrable (fun ω => ((n j : ℝ) + sqn (Xc ω * c i0)) / 2) (gam (n j) (p j) 1) :=
    ((integrable_const _).add hi).div_const 2
  have hint : Integrable (fun ω => v1 γ n p j (ω, c)) (gam (n j) (p j) 1) :=
    hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (v1_nonneg j hn _)]; exact hb ω)
  refine ⟨hm, hint, (integral_mono hint hI hb).trans (le_of_eq ?_)⟩
  rw [integral_div, integral_add (integrable_const _) hi, he]; simp

/-- **`prop:code`** (ii). -/
theorem code_ii {α : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hw : 1 - α ^ (-(1 / 2 : ℝ)) < sgam α γ) :
    ConvProb (μ γ n p) (fun j x => v1 γ n p j x / n j) (√(sgam α γ)) ∧
      ConvL1 (μ γ n p) (fun j x => v1 γ n p j x / n j) (√(sgam α γ)) := by
  set c0 := √(sgam α γ)
  constructor
  · intro η hη
    have hE : ∀ j, MeasurableSet {x : Ω γ n p j | η < |v1 γ n p j x / n j - c0|} := fun j =>
      measurableSet_lt measurable_const ((((measurable_v1 j (hs.pos j).1).div_const _).sub measurable_const).abs)
    simp_rw [measureReal_eq_integral _ (hE _)]
    refine tendsto_integral_code (B := 1) (fun j => (measurable_measure_prodMk_right (hE j)).ennreal_toReal)
      (fun j => ae_of_all _ fun c => by
        rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) hs.tend ?_
    intro J hJ hJp
    filter_upwards [ae_fixedCodes hα hγ hs hw.le hJ hJp] with ω' ⟨hF, hT⟩
    exact (prop_fixedcode_a hF hT).1 η hη
  · -- `L¹`: Fubini, then dominated convergence in the code
    have hint : ∀ j, Integrable (fun x => |v1 γ n p j x / n j - c0|) (μ γ n p j) := fun j =>
      (((integrable_v1 j (hs.pos j).1 (hs.pos j).2).div_const _).sub (integrable_const _)).abs
    have hfub : ∀ j, ∫ x, |v1 γ n p j x / n j - c0| ∂μ γ n p j =
        ∫ c, (∫ ω, |v1 γ n p j (ω, c) / n j - c0| ∂gam (n j) (p j) 1) ∂codeMeas (p j) (Mcode γ (p j)) :=
      fun j => integral_prod_symm _ (hint j)
    rw [ConvL1]
    simp_rw [hfub]
    have hmeas : ∀ j, Measurable (fun c : Fin (Mcode γ (p j)) → Mat (p j) 1 =>
        ∫ ω, |v1 γ n p j (ω, c) / n j - c0| ∂gam (n j) (p j) 1) := fun j =>
      (StronglyMeasurable.integral_prod_left' (f := fun x : Ω γ n p j => |v1 γ n p j x / n j - c0|)
        ((((measurable_v1 j (hs.pos j).1).div_const _).sub measurable_const).abs.stronglyMeasurable)).measurable
    refine tendsto_integral_code (B := 1 + c0) hmeas (fun j => ?_) hs.tend ?_
    · filter_upwards [ae_code_shell' (M := Mcode γ (p j)) (hs.pos j).2] with c hc
      obtain ⟨hm, hi, hle⟩ := slice_v1 j (hs.pos j).1 (hs.pos j).2 hc
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
      have hc0 : 0 ≤ c0 := Real.sqrt_nonneg _
      rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      have hb : ∀ ω, |v1 γ n p j (ω, c) / n j - c0| ≤ v1 γ n p j (ω, c) / n j + c0 := fun ω => by
        have := div_nonneg (v1_nonneg j (hs.pos j).1 (ω, c)) hn0.le
        rw [abs_le]; constructor <;> linarith
      have hI2 : Integrable (fun ω => v1 γ n p j (ω, c) / n j + c0) (gam (n j) (p j) 1) :=
        (hi.div_const _).add (integrable_const _)
      refine (integral_mono ((hi.div_const _).sub (integrable_const _)).abs hI2 hb).trans ?_
      rw [integral_add (f := fun ω => v1 γ n p j (ω, c) / n j) (g := fun _ => c0) (hi.div_const _)
        (integrable_const _), integral_div]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have : (∫ ω, v1 γ n p j (ω, c) ∂gam (n j) (p j) 1) / n j ≤ 1 := by rw [div_le_one hn0]; exact hle
      linarith
    · intro J hJ hJp
      have hsh : ∀ᵐ ω' ∂(Measure.infinitePi fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))),
          ∀ k i, ω' k i ∈ shell (p (J k)) one1 (m := p (J k)) := by
        rw [ae_all_iff]; intro k
        have h1 := ae_code_shell' (M := Mcode γ (p (J k))) (hs.pos (J k)).2
        rw [← Measure.infinitePi_map_eval (fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))) k] at h1
        exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h1
      filter_upwards [ae_fixedCodes hα hγ hs hw.le hJ hJp, hsh] with ω' ⟨hF, hT⟩ hsh'
      obtain ⟨hcp, hce, -⟩ := prop_fixedcode_a hF hT
      have := convL1_of_nonneg (fun k => gam (n (J k)) (p (J k)) 1)
        (fun k ω => v1 γ n p (J k) (ω, ω' k) / n (J k)) (Real.sqrt_nonneg _)
        (fun k ω => div_nonneg (v1_nonneg _ (hs.pos _).1 _) (Nat.cast_nonneg _))
        (fun k => (slice_v1 (J k) (hs.pos _).1 (hs.pos _).2 (hsh' k)).1.div_const _)
        (fun k => (slice_v1 (J k) (hs.pos _).1 (hs.pos _).2 (hsh' k)).2.1.div_const _) hcp
        (by simp only [integral_div]; exact hce)
      exact this

/-- `V₀^a = |h|√n + √(an/p) min_i ⟨g, R_i⟩`. -/
lemma v0_eq {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (hn : 0 < n j) (x : Ω γ n p j) :
    v0 γ n p a j x = √((n j : ℝ) * sqn (hc x.1 : Mat (n j) 1)) +
      √(a * n j / p j) * ⨅ i, frob (gc x.1 : Mat (p j) 1) (x.2 i) := by
  have hM := Mcode_pos γ (p j)
  have : Nonempty (Fin (Mcode γ (p j))) := ⟨⟨0, hM⟩⟩
  simp only [v0]
  rw [V0_eq_sInf _ _ _ _ _ (shell_one1_nonempty hn)
    (fun R _ y => bddAbove_inner_shell (QL := one1) (fun L hL => hL) (C := 0) (fun _ _ => by simp) y)]
  rw [← Set.range_comp, sInf_range]
  have e1 : ∀ i, (fun R => √((n j : ℝ) / p j) * trace ((gc x.1)ᵀ * R * (√a • one1)) +
      PhiR (shell (n j) one1 (m := n j)) 0 R (hc x.1 * one1ᵀ)) (x.2 i) =
      √(a * n j / p j) * frob (gc x.1 : Mat (p j) 1) (x.2 i) + √((n j : ℝ) * sqn (hc x.1 : Mat (n j) 1)) :=
    fun i => by
      simp only
      have hP : PhiR (shell (n j) one1 (m := n j)) 0 (x.2 i) (hc x.1 * one1ᵀ) =
          √((n j : ℝ) * sqn (hc x.1 : Mat (n j) 1)) := by
        have := PhiR_shell_one1 (p := p j) hn (x.2 i) (hc x.1 * one1ᵀ)
        simp only [one1, Matrix.transpose_one, Matrix.mul_one] at this ⊢
        exact this
      rw [hP, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, one1, Matrix.mul_one, ← frob_eq_trace]
      have hs : √(a * n j / p j) = √((n j : ℝ) / p j) * √a := by
        rw [show a * n j / p j = (n j / p j) * a by ring]; exact Real.sqrt_mul (by positivity) a
      rw [hs]; ring
  simp only [Function.comp_def, e1]
  rw [iInf_add_const hM, ← Real.mul_iInf_of_nonneg (Real.sqrt_nonneg _), add_comm]

lemma sqrt_div_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) (C : ℝ) :
    Tendsto (fun j => √(C / u j)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := C)).div_atTop hu
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h2
  exact h2

lemma tendsto_of_abs_sub_le {u b : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ j, |u j - c| ≤ b j) :
    Tendsto u atTop (𝓝 c) := by
  have : Tendsto (fun j => u j - c) atTop (𝓝 0) := squeeze_zero_norm (fun j => by simpa using h j) hb
  simpa using this.add_const c

/-- **`prop:code`** (iii). -/
theorem code_iii {α : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) :
    ∀ a ≥ 0, Tendsto (fun j => (∫ x, v0 γ n p a j x ∂μ γ n p j) / n j) atTop (𝓝 (1 - √(a * cgam γ / α))) := by
  intro a ha
  have hα0 : 0 < α := by linarith
  have hn_top := tendsto_n_atTop hα0 hs
  have hp_top : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  set m : ℕ → ℝ := fun j => ∫ c, qmin (hs.pos j).2 c ∂codeMeas (p j) (Mcode γ (p j))
  set H : ℕ → ℝ := fun j => (∫ ω, √(sqn (hc ω : Mat (n j) 1)) ∂gam (n j) (p j) 1) / √(n j : ℝ)
  set G : ℕ → ℝ := fun j => (∫ ω, √(sqn (gc ω : Mat (p j) 1)) ∂gam (n j) (p j) 1) / √(p j : ℝ)
  have hH : Tendsto H atTop (𝓝 1) :=
    tendsto_of_abs_sub_le (sqrt_div_tendsto_zero hn_top C4) fun j => (norm_hc (p := p j) (hs.pos j).1).2
  have hG : Tendsto G atTop (𝓝 1) :=
    tendsto_of_abs_sub_le (sqrt_div_tendsto_zero hp_top C4) fun j => (norm_gc (n := n j) (hs.pos j).2).2
  have hm : Tendsto m atTop (𝓝 (-√(cgam γ))) := qmin_mean hγ hs.tend fun j => (hs.pos j).2
  have hr : Tendsto (fun j => √((p j : ℝ) / n j)) atTop (𝓝 (√(1 / α))) := by
    have h1 : Tendsto (fun j => ((n j : ℝ) / p j)⁻¹) atTop (𝓝 α⁻¹) := hs.ratio.inv₀ hα0.ne'
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    simpa [Function.comp_def, inv_div, one_div] using h2
  -- the identity `E V₀^a/n = H + √a m G √(p/n)`
  have hid : ∀ j, (∫ x, v0 γ n p a j x ∂μ γ n p j) / n j = H j + √a * m j * G j * √((p j : ℝ) / n j) := by
    intro j
    have hn := (hs.pos j).1
    have hp := (hs.pos j).2
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
    have hM := Mcode_pos γ (p j)
    have : Nonempty (Fin (Mcode γ (p j))) := ⟨⟨0, hM⟩⟩
    set F : Ω γ n p j → ℝ := fun x => ⨅ i, frob (gc x.1 : Mat (p j) 1) (x.2 i)
    set A : Ω γ n p j → ℝ := fun x => √((n j : ℝ)) * √(sqn (hc x.1 : Mat (n j) 1))
    have hv : ∀ x, v0 γ n p a j x = A x + √(a * n j / p j) * F x := fun x => by
      rw [v0_eq ha j hn, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hAi : Integrable A (μ γ n p j) :=
      ((norm_hc (p := p j) hn).1.const_mul √(n j : ℝ)).comp_fst _
    have hFm : Measurable F := by
      refine Measurable.iInf fun i => ?_
      have : (fun x : Ω γ n p j => frob (gc x.1 : Mat (p j) 1) (x.2 i)) =
          fun x => ∑ r, ∑ b, x.1 (Sum.inr (Sum.inl (r, b))) * x.2 i r b := by
        ext x; simp [frob, gc, Xof]
      rw [this]
      refine Finset.measurable_sum _ fun r _ => Finset.measurable_sum _ fun b _ => ?_
      exact ((measurable_pi_apply _).comp measurable_fst).mul
        ((measurable_pi_apply b).comp ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp measurable_snd)))
    have hFb : ∀ᵐ x ∂(μ γ n p j), |F x| ≤ √(p j : ℝ) * √(sqn (gc x.1 : Mat (p j) 1)) := by
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := gam (n j) (p j) 1)
        (ν := codeMeas (p j) (Mcode γ (p j)))).ae (ae_code_shell (M := Mcode γ (p j)) hp)
      filter_upwards [h2] with x hx
      have hb : ∀ i, |frob (gc x.1 : Mat (p j) 1) (x.2 i)| ≤ √(p j : ℝ) * √(sqn (gc x.1 : Mat (p j) 1)) :=
        fun i => by
          have := abs_frob_le_sqrt (gc x.1 : Mat (p j) 1) (x.2 i)
          rw [hx i] at this; linarith
      have hbdd : BddBelow (Set.range fun i => frob (gc x.1 : Mat (p j) 1) (x.2 i)) :=
        (Set.finite_range _).bddBelow
      rw [abs_le]; constructor
      · exact le_ciInf fun i => (abs_le.1 (hb i)).1
      · exact (ciInf_le hbdd ⟨0, hM⟩).trans (abs_le.1 (hb _)).2
    have hFi : Integrable F (μ γ n p j) :=
      (((norm_gc (n := n j) hp).1.const_mul √(p j : ℝ)).comp_fst _).mono' hFm.aestronglyMeasurable
        (hFb.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
    have hint : ∫ x, v0 γ n p a j x ∂μ γ n p j = (∫ x, A x ∂μ γ n p j) + √(a * n j / p j) * ∫ x, F x ∂μ γ n p j := by
      simp_rw [hv]
      rw [integral_add (f := A) (g := fun x => √(a * n j / p j) * F x) hAi (hFi.const_mul _),
        integral_const_mul (√(a * n j / p j))]
    have hIA : ∫ x, A x ∂μ γ n p j = √(n j : ℝ) * ∫ ω, √(sqn (hc ω : Mat (n j) 1)) ∂gam (n j) (p j) 1 := by
      have := integral_fun_fst (μ := gam (n j) (p j) 1) (ν := codeMeas (p j) (Mcode γ (p j)))
        (fun ω => √((n j : ℝ)) * √(sqn (hc ω : Mat (n j) 1)))
      rw [probReal_univ, one_smul] at this
      rw [← integral_const_mul]
      exact this
    have hIF : ∫ x, F x ∂μ γ n p j = √(p j : ℝ) * m j * ∫ ω, √(sqn (gc ω : Mat (p j) 1)) ∂gam (n j) (p j) 1 := by
      rw [show μ γ n p j = (gam (n j) (p j) 1).prod (codeMeas (p j) (Mcode γ (p j))) from rfl,
        integral_prod _ hFi]
      simp only [F]
      simp_rw [integral_iInf_frob hp hM]
      rw [integral_mul_const, integral_mul_const]
      ring
    rw [hint, hIA, hIF]
    simp only [H, G]
    have hsn : √(n j : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
    have hsp : √(p j : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
    rw [show a * n j / p j = a * (n j / p j) by ring, Real.sqrt_mul ha, Real.sqrt_div' _ hp0.le,
      Real.sqrt_div' _ hn0.le]
    set sn := √(n j : ℝ) with hsn_def
    set sp := √(p j : ℝ) with hsp_def
    have hn2 : sn * sn = (n j : ℝ) := Real.mul_self_sqrt hn0.le
    rw [← hn2]
    field_simp
  have hlim : Tendsto (fun j => H j + √a * m j * G j * √((p j : ℝ) / n j)) atTop
      (𝓝 (1 + √a * (-√(cgam γ)) * 1 * √(1 / α))) :=
    hH.add (((hm.const_mul √a).mul hG).mul hr)
  have hval : 1 + √a * (-√(cgam γ)) * 1 * √(1 / α) = 1 - √(a * cgam γ / α) := by
    rw [mul_one, mul_neg, ← Real.sqrt_mul ha, neg_mul, ← Real.sqrt_mul (mul_nonneg ha (cgam_pos hγ).le),
      mul_one_div, ← sub_eq_add_neg]
  rw [hval] at hlim
  exact hlim.congr fun j => (hid j).symm

end PureCode

open PureCode in
/-- **`prop:code`** (random spherical codes; `α > 1`, `γ > 0`).
(i) `liminf E V₁/n ≥ √s_γ` and `P(V₁/n ≤ √s) → 0` for `s < s_γ`;
(ii) if `s_γ > 1 − α^{-1/2}`, `V₁/n → √s_γ` in probability and in `L¹`;
(iii) `E V₀^a/n → 1 − √(a c_γ/α)` for every `a ≥ 0`;
(iv) if `1 − e^{−2γ} ≥ γ`, then `√s_γ > 1 − √(c_γ/α)`;
(v) under the hypotheses of (ii) and (iv), `a_eff ∈ (0,1)` and `(E V₁ − E V₀^a)/n → 0` exactly for `a = a_eff`;
(vi) `a_eff → ½` as `γ → 0`. -/
theorem prop_code {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) :
    LiminfGe (fun j => (∫ x, v1 γ n p j x ∂μ γ n p j) / n j) (√(sgam α γ)) ∧
    (∀ s < sgam α γ, ProbTo0 (μ γ n p) fun j => {x | v1 γ n p j x / n j ≤ √s}) ∧
    (1 - α ^ (-(1 / 2 : ℝ)) < sgam α γ →
      ConvProb (μ γ n p) (fun j x => v1 γ n p j x / n j) (√(sgam α γ)) ∧
      ConvL1 (μ γ n p) (fun j x => v1 γ n p j x / n j) (√(sgam α γ))) ∧
    (∀ a ≥ 0, Tendsto (fun j => (∫ x, v0 γ n p a j x ∂μ γ n p j) / n j) atTop
      (𝓝 (1 - √(a * cgam γ / α)))) ∧
    (γ ≤ cgam γ → 1 - √(cgam γ / α) < √(sgam α γ)) ∧
    (1 - α ^ (-(1 / 2 : ℝ)) < sgam α γ → γ ≤ cgam γ →
      aeff α γ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ a ≥ 0, (Tendsto (fun j => ((∫ x, v1 γ n p j x ∂μ γ n p j) - ∫ x, v0 γ n p a j x ∂μ γ n p j) / n j)
        atTop (𝓝 0) ↔ a = aeff α γ)) ∧
    Tendsto (fun γ' => aeff α γ') (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hα0 : 0 < α := by linarith
  refine ⟨code_i_mean hα hγ hs, code_i_prob hα hγ hs, fun hw => code_ii hα hγ hs hw, code_iii hα hγ hs,
    code_gap hα hγ, fun hw hc => ⟨aeff_mem hα hγ hc, fun a ha => ?_⟩, aeff_tendsto_half hα⟩
  -- `E V₁/n → √s_γ` from the `L¹` convergence
  have hE1 : Tendsto (fun j => (∫ x, v1 γ n p j x ∂μ γ n p j) / n j) atTop (𝓝 (√(sgam α γ))) := by
    have hL := (code_ii hα hγ hs hw).2
    refine tendsto_of_abs_sub_le hL fun j => ?_
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hi := (integrable_v1 (γ := γ) j (hs.pos j).1 (hs.pos j).2).div_const (n j : ℝ)
    have e : (∫ x, v1 γ n p j x ∂μ γ n p j) / n j - √(sgam α γ) =
        ∫ x, (v1 γ n p j x / n j - √(sgam α γ)) ∂μ γ n p j := by
      rw [integral_sub hi (integrable_const _), integral_div]; simp
    rw [e]
    exact abs_integral_le_integral_abs
  have hE0 := code_iii hα hγ hs a ha
  have hdiff : Tendsto (fun j => ((∫ x, v1 γ n p j x ∂μ γ n p j) - ∫ x, v0 γ n p a j x ∂μ γ n p j) / n j) atTop
      (𝓝 (√(sgam α γ) - (1 - √(a * cgam γ / α)))) :=
    (hE1.sub hE0).congr fun j => by rw [sub_div]
  have hx0 := (sgam_eq α hα0 hγ).1
  have hc0 := cgam_pos hγ
  constructor
  · intro h
    have h0 := tendsto_nhds_unique hdiff h
    have h1 : √(a * cgam γ / α) = 1 - √(sgam α γ) := by linarith
    have h2 : a * cgam γ / α = (1 - √(sgam α γ)) ^ 2 := by
      rw [← h1, Real.sq_sqrt (by positivity)]
    unfold aeff
    field_simp at h2 ⊢
    linarith
  · intro h
    have h1 : a * cgam γ / α = (1 - √(sgam α γ)) ^ 2 := by
      rw [h]; unfold aeff; field_simp
    have h2 : √(a * cgam γ / α) = 1 - √(sgam α γ) := by
      rw [h1, Real.sqrt_sq hx0.le]
    have h3 : √(sgam α γ) - (1 - √(a * cgam γ / α)) = 0 := by rw [h2]; ring
    rw [h3] at hdiff; exact hdiff


end GaussianComparison.Limit
