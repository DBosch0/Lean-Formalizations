/-
Paper III, `lem:qradial` (quenched radial large deviations).

* `integral_id_mpLaw'`: the mean of `μ'` is `1` (semicircle integral).
* `integral_close_of_cdf`: integrals of a function continuous on `[a, b]` against measures on `[a, b]` are
  controlled by the distribution functions on a finite grid; `emp_conv`: hence `(1/p) Σ_j φ(λ_j) → ∫ φ dμ'` in
  probability, from the eigenvalue counts (`cnt_upper`, `cnt_lower`) and the spectral edges (`edge_low`, `edge_up`).
* `qprob_eq_gauss`: `P(uᵀW'u ∈ S | X)` is the Gaussian probability of `Σ d_k z_k² / Σ z_k² ∈ S`, `d` the spectrum.
* (a) `qradial_a_low`, `qradial_a_high`: exponential Chebyshev (`chernoff_low`, `chernoff_high`) at a fixed
  `t ∈ T(r)` close to the supremum defining `I_q(r)`, plus the law of large numbers for `(1/p)Σ log(1+2t(d_k−r))`.
* (b) `qradial_b`: tilt every coordinate by `κ_k = 1 + 2t(d_k − r)` (`tilt_lower`, `tiltPi_eq_map`), set one
  coordinate `k₀` apart (`pi_split`) and put `z_{k₀}²` in a window that cancels the tilted mean of the others
  (`gauss_sq_window`), and control the others by Chebyshev (`cheb_wsum`): `gauss_lower`, `qlower_finite`.
  `qradial_b_core` applies this with `k₀` an eigenvalue near a point `e` of the support (`exists_eig_near`)
  on the side opposite to the sign of `m_r(t) = ∫ (w−r)/(1+2t(w−r)) dμ'`; the cost is
  `L_r(t) + κ(e)|m_r(t)|/|e−r|`. `exists_good_tilt` picks `t`: a zero of `m_r` in `T(r)` (intermediate values;
  `m_r(0) = 1 − r`), or, if `m_r` keeps the sign of `1 − r` on all of `T(r)`, `t` near the open end of `T(r)`,
  where `κ` at the near edge tends to `0` while `|m_r|` stays bounded (the condensed case).
* `lem_qradial`: (a) and (b) together (moved here from `Spectral.lean`, which cannot import the spectral law).
-/
import GaussianComparison.Limit.SpecLaw
import GaussianComparison.Limit.PairAngle

open Real MeasureTheory Set Filter Topology Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit
lemma integral_semicircle {a b : ℝ} (hab : a < b) :
    ∫ w in a..b, √((b - w) * (w - a)) = π * (b - a) ^ 2 / 8 := by
  set h := (b - a) / 2 with hh
  set c := (a + b) / 2
  have hh0 : 0 < h := by simp only [hh]; linarith
  have hsub := intervalIntegral.integral_comp_mul_add (fun w => √((b - w) * (w - a))) hh0.ne' c
    (a := -1) (b := 1)
  have e1 : h * -1 + c = a := by simp only [hh, c]; ring
  have e2 : h * 1 + c = b := by simp only [hh, c]; ring
  rw [e1, e2] at hsub
  have e3 : ∀ x : ℝ, √((b - (h * x + c)) * (h * x + c - a)) = h * √(1 - x ^ 2) := fun x => by
    have : (b - (h * x + c)) * (h * x + c - a) = h ^ 2 * (1 - x ^ 2) := by simp only [hh, c]; ring
    rw [this, sqrt_mul (sq_nonneg _), sqrt_sq hh0.le]
  simp_rw [e3] at hsub
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul] at hsub
  have : ∫ w in a..b, √((b - w) * (w - a)) = h * (h * (π / 2)) := by
    rw [hsub]; field_simp
  rw [this]; simp only [hh]; ring

lemma integral_id_mpLaw' {α : ℝ} (hα : 1 < α) : ∫ w, w ∂(mpLaw' α) = 1 := by
  have hα0 : 0 < α := by linarith
  have hwl : wm α < wp α := lt_trans (wm_lt_one hα) (one_lt_wp hα)
  rw [mpLaw', integral_withDensity_eq_integral_toReal_smul (measurable_mpDens hα0).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : (fun w => (ENNReal.ofReal (mpDens α w)).toReal • w) =
      (Ioo (wm α) (wp α)).indicator (fun w => α / (2 * π) * √((wp α - w) * (w - wm α))) := by
    funext w
    rw [ENNReal.toReal_ofReal (mpDens_nonneg hα0 w), smul_eq_mul]
    by_cases hw : w ∈ Ioo (wm α) (wp α)
    · rw [indicator_of_mem hw, mpDens, if_pos (show wm α < w ∧ w < wp α from hw)]
      have hw0 : 0 < w := lt_trans (wm_pos hα) hw.1
      field_simp
    · rw [indicator_of_notMem hw, mpDens, if_neg (show ¬ (wm α < w ∧ w < wp α) from hw), zero_mul]
  rw [h1, integral_indicator measurableSet_Ioo, integral_Ioc_eq_integral_Ioo.symm,
    ← intervalIntegral.integral_of_le hwl.le, intervalIntegral.integral_const_mul,
    integral_semicircle hwl]
  have hd : wp α - wm α = 4 * α ^ (-(1 / 2 : ℝ)) := by rw [wp, wm]; ring
  rw [hd, rpow_neg_half hα0]
  have hs : (√α) ^ 2 = α := sq_sqrt hα0.le
  have hs0 : √α ≠ 0 := (sqrt_pos.2 hα0).ne'
  field_simp
  rw [hs]; ring

/-- The grid `x_k = a + (k − 1)h`. -/
def grid (a h : ℝ) (k : ℕ) : ℝ := a + ((k : ℝ) - 1) * h

lemma grid_mono {a h : ℝ} (hh : 0 ≤ h) : Monotone (grid a h) := fun k l hkl => by
  simp only [grid]; have : (k : ℝ) ≤ l := by exact_mod_cast hkl
  nlinarith

lemma iUnion_Ioc_grid {a h : ℝ} (hh : 0 ≤ h) (K : ℕ) :
    (⋃ k ∈ range K, Ioc (grid a h k) (grid a h (k + 1))) = Ioc (grid a h 0) (grid a h K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [range_add_one, Finset.set_biUnion_insert, ih, union_comm,
      Ioc_union_Ioc_eq_Ioc (grid_mono hh (Nat.zero_le K)) (grid_mono hh (Nat.le_succ K))]

lemma measureReal_Ioc_eq {ν : Measure ℝ} [IsFiniteMeasure ν] {x y : ℝ} (hxy : x ≤ y) :
    ν.real (Ioc x y) = ν.real (Iic y) - ν.real (Iic x) := by
  have hd : Disjoint (Iic x) (Ioc x y) := Set.disjoint_left.2 fun z hz1 hz2 => by
    have h1 : z ≤ x := hz1
    have h2 : x < z := hz2.1
    linarith
  have h := measureReal_union (μ := ν) hd measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic hxy] at h
  linarith

/-- **Riemann sums**: if `ν` lives on `[a, b]`, `φ` is within `ε` of `φ(x_{k+1})` on each cell, then
`∫ φ dν` is within `ε` of `Σ_k φ(x_{k+1}) (F_ν(x_{k+1}) − F_ν(x_k))`. -/
lemma integral_riemann {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b h ε : ℝ} {K : ℕ} (hh : 0 < h)
    (hK : grid a h (K + 1) = b) (hν : ∀ᵐ y ∂ν, y ∈ Icc a b) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφb : ∃ B, ∀ y ∈ Icc a b, |φ y| ≤ B)
    (hφ : ∀ k < K + 1, ∀ y ∈ Icc a b, y ∈ Ioc (grid a h k) (grid a h (k + 1)) →
      |φ y - φ (grid a h (k + 1))| ≤ ε) (hε : 0 ≤ ε) :
    |∫ y, φ y ∂ν - ∑ k ∈ range (K + 1), φ (grid a h (k + 1)) *
        (ν.real (Iic (grid a h (k + 1))) - ν.real (Iic (grid a h k)))| ≤ ε := by
  obtain ⟨B, hB⟩ := hφb
  have hint : Integrable φ ν := by
    refine Integrable.of_bound (C := B) hφm.aestronglyMeasurable ?_
    filter_upwards [hν] with y hy; rw [Real.norm_eq_abs]; exact hB y hy
  have hsupp : (Icc a b) ⊆ Ioc (grid a h 0) (grid a h (K + 1)) := by
    intro y hy; refine ⟨?_, hK ▸ hy.2⟩; simp only [grid]; push_cast; linarith [hy.1]
  have hfull : ∫ y, φ y ∂ν = ∑ k ∈ range (K + 1), ∫ y in Ioc (grid a h k) (grid a h (k + 1)), φ y ∂ν := by
    rw [← integral_biUnion_finset (range (K + 1)) (fun k _ => measurableSet_Ioc)
      (fun k _ l _ hkl => ?_) (fun k _ => hint.integrableOn), iUnion_Ioc_grid hh.le]
    · rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
      filter_upwards [hν] with y hy hy'
      exact absurd (hsupp hy) hy'
    · rcases lt_or_gt_of_ne hkl with hlt | hlt
      · exact Set.disjoint_left.2 fun y hy1 hy2 => by
          have := grid_mono (a := a) hh.le (Nat.succ_le_of_lt hlt); linarith [hy1.2, hy2.1]
      · exact Set.disjoint_left.2 fun y hy1 hy2 => by
          have := grid_mono (a := a) hh.le (Nat.succ_le_of_lt hlt); linarith [hy1.1, hy2.2]
  rw [hfull, ← Finset.sum_sub_distrib]
  have hcell : ∀ k ∈ range (K + 1), |∫ y in Ioc (grid a h k) (grid a h (k + 1)), φ y ∂ν -
      φ (grid a h (k + 1)) * (ν.real (Iic (grid a h (k + 1))) - ν.real (Iic (grid a h k)))| ≤
      ε * ν.real (Ioc (grid a h k) (grid a h (k + 1))) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [← measureReal_Ioc_eq (grid_mono hh.le (Nat.le_succ k)), mul_comm, ← smul_eq_mul,
      ← setIntegral_const, ← integral_sub hint.integrableOn (integrableOn_const (measure_ne_top _ _))]
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _)
      (by filter_upwards [hν] with y hy hyI; rw [Real.norm_eq_abs]; exact hφ k hk' y hy hyI)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  rw [← Finset.mul_sum]
  calc ε * ∑ k ∈ range (K + 1), ν.real (Ioc (grid a h k) (grid a h (k + 1)))
      = ε * ν.real (⋃ k ∈ range (K + 1), Ioc (grid a h k) (grid a h (k + 1))) := by
        rw [measureReal_biUnion_finset (fun k _ l _ hkl => ?_) (fun k _ => measurableSet_Ioc)]
        rcases lt_or_gt_of_ne hkl with hlt | hlt
        · exact Set.disjoint_left.2 fun y hy1 hy2 => by
            have := grid_mono (a := a) hh.le (Nat.succ_le_of_lt hlt); linarith [hy1.2, hy2.1]
        · exact Set.disjoint_left.2 fun y hy1 hy2 => by
            have := grid_mono (a := a) hh.le (Nat.succ_le_of_lt hlt); linarith [hy1.1, hy2.2]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hε
    _ = ε := mul_one ε

/-- **Integrals from distribution functions.** For `φ` measurable and continuous on `[a, b]` and `ε > 0` there
are a grid and `η > 0` such that any two probability measures on `[a, b]` whose distribution functions are
`η`-close on the grid have `ε`-close integrals of `φ`. -/
theorem integral_close_of_cdf {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφc : ContinuousOn φ (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > 0, ∃ K : ℕ, grid a h (K + 1) = b ∧ ∃ η > 0, ∀ (ν μ : Measure ℝ) [IsProbabilityMeasure ν]
      [IsProbabilityMeasure μ], (∀ᵐ y ∂ν, y ∈ Icc a b) → (∀ᵐ y ∂μ, y ∈ Icc a b) →
      (∀ k ≤ K + 1, |ν.real (Iic (grid a h k)) - μ.real (Iic (grid a h k))| ≤ η) →
      |∫ y, φ y ∂ν - ∫ y, φ y ∂μ| ≤ ε := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφc
  have hB' : ∀ y ∈ Icc a b, |φ y| ≤ B := fun y hy => by rw [← Real.norm_eq_abs]; exact hB y hy
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB' a ⟨le_rfl, hab.le⟩)
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφc) (ε / 3) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / δ)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (div_pos (by linarith) hδ) hK
    exact_mod_cast this
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  set h := (b - a) / K with hhdef
  have hh : 0 < h := div_pos (by linarith) hKR
  have hhδ : h < δ := by
    rw [hhdef, div_lt_iff₀ hKR]; rw [div_lt_iff₀ hδ] at hK; linarith
  have hgK : grid a h (K + 1) = b := by
    simp only [grid, hhdef]; push_cast; field_simp; ring
  refine ⟨h, hh, K, hgK, ε / (3 * (2 * (K + 1) * (B + 1))), by positivity, ?_⟩
  intro ν μ _ _ hν hμ hF
  have hcell : ∀ k < K + 1, ∀ y ∈ Icc a b, y ∈ Ioc (grid a h k) (grid a h (k + 1)) →
      |φ y - φ (grid a h (k + 1))| ≤ ε / 3 := by
    intro k hk y hy hyI
    have hg1 : grid a h (k + 1) ∈ Icc a b := by
      constructor
      · simp only [grid]; push_cast; have : (0 : ℝ) ≤ k := k.cast_nonneg; nlinarith
      · rw [← hgK]; exact grid_mono hh.le (by omega)
    have hd : dist y (grid a h (k + 1)) < δ := by
      rw [Real.dist_eq, abs_lt]
      have e : grid a h (k + 1) = grid a h k + h := by simp only [grid]; push_cast; ring
      constructor <;> linarith [hyI.1, hyI.2]
    exact (hU y hy _ hg1 hd).le.trans_eq' (by rw [Real.dist_eq]) |>.trans le_rfl
  have hν' := integral_riemann hh hgK hν hφm ⟨B, hB'⟩ hcell (by positivity)
  have hμ' := integral_riemann hh hgK hμ hφm ⟨B, hB'⟩ hcell (by positivity)
  set η := ε / (3 * (2 * (K + 1) * (B + 1)))
  have hsum : |∑ k ∈ range (K + 1), φ (grid a h (k + 1)) *
        (ν.real (Iic (grid a h (k + 1))) - ν.real (Iic (grid a h k))) -
      ∑ k ∈ range (K + 1), φ (grid a h (k + 1)) *
        (μ.real (Iic (grid a h (k + 1))) - μ.real (Iic (grid a h k)))| ≤ ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ range (K + 1), |φ (grid a h (k + 1)) *
        (ν.real (Iic (grid a h (k + 1))) - ν.real (Iic (grid a h k))) -
        φ (grid a h (k + 1)) * (μ.real (Iic (grid a h (k + 1))) - μ.real (Iic (grid a h k)))| ≤
        (B + 1) * (2 * η) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have hg1 : grid a h (k + 1) ∈ Icc a b := by
        constructor
        · simp only [grid]; push_cast; have : (0 : ℝ) ≤ k := k.cast_nonneg; nlinarith
        · rw [← hgK]; exact grid_mono hh.le (by omega)
      rw [← mul_sub, abs_mul]
      refine mul_le_mul (by linarith [hB' _ hg1]) ?_ (abs_nonneg _) (by linarith)
      have h1 := hF (k + 1) (by omega)
      have h2 := hF k (by omega)
      calc _ = |(ν.real (Iic (grid a h (k + 1))) - μ.real (Iic (grid a h (k + 1)))) -
            (ν.real (Iic (grid a h k)) - μ.real (Iic (grid a h k)))| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [η]; push_cast
    rw [show ((K : ℝ) + 1) * ((B + 1) * (2 * (ε / (3 * (2 * (K + 1) * (B + 1)))))) = ε / 3 by
      field_simp]
  have h3 := abs_sub_le (∑ k ∈ range (K + 1), φ (grid a h (k + 1)) *
        (ν.real (Iic (grid a h (k + 1))) - ν.real (Iic (grid a h k)))) (∑ k ∈ range (K + 1), φ (grid a h (k + 1)) *
        (μ.real (Iic (grid a h (k + 1))) - μ.real (Iic (grid a h k)))) (∫ y, φ y ∂μ)
  rw [abs_sub_comm] at hμ'
  have h4 := abs_sub_le (∫ y, φ y ∂ν) (∑ k ∈ range (K + 1), φ (grid a h (k + 1)) *
        (ν.real (Iic (grid a h (k + 1))) - ν.real (Iic (grid a h k)))) (∫ y, φ y ∂μ)
  linarith

/-! ### Finite unions of events of probability tending to zero -/

section ProbComb

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
  [∀ j, IsFiniteMeasure (μ j)]

lemma probTo0_union {E F : ∀ j, Set (Ω j)} (hE : ProbTo0 μ E) (hF : ProbTo0 μ F) :
    ProbTo0 μ fun j => E j ∪ F j := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_union_le _ _) ?_
  simpa using hE.add hF

lemma probTo0_finset {ι : Type*} (s : Finset ι) {E : ι → ∀ j, Set (Ω j)} (hE : ∀ i ∈ s, ProbTo0 μ (E i)) :
    ProbTo0 μ fun j => ⋃ i ∈ s, E i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]; unfold ProbTo0; simp
  | insert i s hi ih =>
    have h := probTo0_union (hE i (Finset.mem_insert_self _ _)) (ih fun i' hi' => hE i' (Finset.mem_insert_of_mem hi'))
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) h
    intro x hx
    simp only [Set.mem_union, Set.mem_iUnion] at hx ⊢
    obtain ⟨i', hi', hx⟩ := hx
    rcases Finset.mem_insert.1 hi' with rfl | h'
    · exact Or.inl hx
    · exact Or.inr ⟨i', h', hx⟩

end ProbComb

/-! ### Empirical spectral measures -/

section Emp

variable {p : ℕ}

attribute [local instance] Classical.propDecidable

/-- The empirical measure `(1/p) Σ_j δ_{d_j}`. -/
noncomputable def empM (d : Fin p → ℝ) : Measure ℝ := ((p : ℝ≥0∞)⁻¹) • ∑ j, Measure.dirac (d j)

lemma empM_apply (d : Fin p → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    empM d S = (p : ℝ≥0∞)⁻¹ * #(Finset.univ.filter fun j => d j ∈ S) := by
  classical
  rw [empM, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  simp_rw [Measure.dirac_apply' _ hS]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : d j ∈ S <;> simp [h]

lemma isProbabilityMeasure_empM (hp : 0 < p) (d : Fin p → ℝ) : IsProbabilityMeasure (empM d) := by
  constructor
  rw [empM_apply d MeasurableSet.univ]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top p)

lemma empM_real (d : Fin p → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (empM d).real S = #(Finset.univ.filter fun j => d j ∈ S) / p := by
  classical
  rw [measureReal_def, empM_apply d hS, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

lemma integral_empM (d : Fin p → ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ y, φ y ∂(empM d) = (p : ℝ)⁻¹ * ∑ j, φ (d j) := by
  rw [empM, integral_smul_measure, integral_finsetSum_measure (fun j _ => ?_)]
  · simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · exact integrable_dirac (by simp)

lemma ae_empM {d : Fin p → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (h : ∀ j, d j ∈ S) :
    ∀ᵐ y ∂(empM d), y ∈ S := by
  rw [ae_iff, show {a | ¬ a ∈ S} = Sᶜ from rfl, empM_apply d hS.compl]
  have : (Finset.univ.filter fun j => d j ∈ Sᶜ) = ∅ := Finset.filter_eq_empty_iff.2 fun j _ hj => hj (h j)
  simpa using h

end Emp

/-! ### Linear statistics of the spectrum -/

section EmpConv

lemma mpLaw'_Iic_eq_zero {α : ℝ} (hα : 1 < α) {x : ℝ} (hx : x < wm α) : (mpLaw' α).real (Iic x) = 0 := by
  have h := ae_mem_Ioo_mpLaw' (α := α) (by linarith)
  rw [ae_iff] at h
  haveI := isProbabilityMeasure_mpLaw' hα
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun y hy => ?_) h
  simp only [Set.mem_setOf_eq, Set.mem_Ioo, not_and, not_lt]
  intro hy'; have : y ≤ x := hy; linarith

lemma ae_mpLaw'_Icc {α a b : ℝ} (hα : 1 < α) (ha : a ≤ wm α) (hb : wp α ≤ b) :
    ∀ᵐ y ∂(mpLaw' α), y ∈ Icc a b := by
  filter_upwards [ae_mem_Ioo_mpLaw' (α := α) (by linarith)] with y hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma card_eig_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    #(Finset.univ.filter fun i => Ridge.eig X i / α ∈ Iic x) = cntX X (α * x) := by
  rw [cntX_eq]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic]
  rw [div_le_iff₀ hα, mul_comm]

/-- **Linear statistics of the spectrum of `W'`.** For `φ` measurable and continuous on `[a, b] ⊃ [w'₋, w'₊]`
(`0 < a < w'₋`, `w'₊ < b`), `(1/p) Σ_j φ(λ_j(W')) → ∫ φ dμ'` in probability. -/
theorem emp_conv {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {a b : ℝ} (ha : 0 < a)
    (haw : a < wm α) (hbw : wp α < b) {φ : ℝ → ℝ} (hφm : Measurable φ) (hφc : ContinuousOn φ (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
      {X | ε < |(p j : ℝ)⁻¹ * ∑ i, φ (Ridge.eig X i / α) - ∫ y, φ y ∂(mpLaw' α)|} := by
  have hα0 : 0 < α := by linarith
  have hab : a < b := by linarith [wm_lt_one hα, one_lt_wp hα]
  obtain ⟨h, hh, K, hgK, η, hη, hclose⟩ := integral_close_of_cdf hab hφm hφc hε
  set G := (Finset.range (K + 2)).filter fun k => a ≤ grid a h k
  have hB1 := edge_low hα hs (δ := wm α - a) (by linarith)
  have hB2 := edge_up hα hs (δ := b - wp α) (by linarith)
  have hU : ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
      ⋃ k ∈ G, {X : Matrix (Fin (n j)) (Fin (p j)) ℝ |
        PhiM α (grid a h k) + η ≤ (cntX X (α * grid a h k) : ℝ) / p j} :=
    probTo0_finset G fun k hk => cnt_upper hα hs (by linarith [(Finset.mem_filter.1 hk).2]) hη
  have hL : ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
      ⋃ k ∈ G, {X : Matrix (Fin (n j)) (Fin (p j)) ℝ |
        (cntX X (α * grid a h k) : ℝ) / p j + η ≤ PhiM α (grid a h k)} :=
    probTo0_finset G fun k hk => cnt_lower hα hs (by linarith [(Finset.mem_filter.1 hk).2]) hη
  have hall := probTo0_union (probTo0_union hB1 hB2) (probTo0_union hU hL)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) hall
  intro X hX
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨hlo0, hup0⟩, hUc0, hLc0⟩ := hnot
  have hlo : cntX X (α * (wm α - (wm α - a))) = 0 := by by_contra h'; exact hlo0 h'
  have hup : cntX X (α * (wp α + (b - wp α))) = p j := by by_contra h'; exact hup0 h'
  have hUc : ∀ k ∈ G, (cntX X (α * grid a h k) : ℝ) / p j < PhiM α (grid a h k) + η := fun k hk => by
    by_contra h'; push Not at h'; exact hUc0 (Set.mem_biUnion hk h')
  have hLc : ∀ k ∈ G, PhiM α (grid a h k) < (cntX X (α * grid a h k) : ℝ) / p j + η := fun k hk => by
    by_contra h'; push Not at h'; exact hLc0 (Set.mem_biUnion hk h')
  have hp0 : 0 < p j := (hs.pos j).2
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  rw [show wm α - (wm α - a) = a by ring] at hlo
  rw [show wp α + (b - wp α) = b by ring] at hup
  set d : Fin (p j) → ℝ := fun i => Ridge.eig X i / α
  have hdlo : ∀ i, a < d i := by
    intro i
    by_contra hi; push Not at hi
    have : 0 < cntX X (α * a) := by
      rw [cntX_eq]
      refine Finset.card_pos.2 ⟨i, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_comm]; exact (div_le_iff₀ hα0).1 hi
    omega
  have hdhi : ∀ i, d i ≤ b := by
    intro i
    have hfull : (Finset.univ.filter fun i => Ridge.eig X i ≤ α * b) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← cntX_eq, hup, Fintype.card_fin]
    have hi : i ∈ Finset.univ.filter fun i => Ridge.eig X i ≤ α * b := by rw [hfull]; exact Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    show Ridge.eig X i / α ≤ b
    rw [div_le_iff₀ hα0, mul_comm]; exact hi
  haveI := isProbabilityMeasure_empM hp0 d
  haveI := isProbabilityMeasure_mpLaw' hα
  have hcdf : ∀ k ≤ K + 1, |(empM d).real (Iic (grid a h k)) - (mpLaw' α).real (Iic (grid a h k))| ≤ η := by
    intro k hk
    rw [empM_real d measurableSet_Iic, card_eig_le X hα0]
    by_cases hka : a ≤ grid a h k
    · have hkG : k ∈ G := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hka⟩
      have h1 := hUc k hkG
      have h2 := hLc k hkG
      rw [PhiM] at h1 h2
      rw [abs_le]; constructor <;> linarith
    · push Not at hka
      have hc0 : cntX X (α * grid a h k) = 0 := by
        refine Nat.eq_zero_of_le_zero (le_trans (cntX_mono X ?_) (Nat.le_zero.2 hlo))
        exact mul_le_mul_of_nonneg_left hka.le hα0.le
      rw [hc0, mpLaw'_Iic_eq_zero hα (by linarith)]
      simp [hη.le]
  have := hclose (empM d) (mpLaw' α) (ae_empM measurableSet_Icc fun i => ⟨(hdlo i).le, hdhi i⟩)
    (ae_mpLaw'_Icc hα haw.le hbw.le) hcdf
  rw [integral_empM d hφm] at this
  exact absurd hX (not_lt.2 this)

end EmpConv

/-! ### Reduction to a Gaussian vector in the eigenbasis -/

section Reduce

open GaussianComparison.Static Matrix

variable {n p : ℕ}

/-- The eigenvalues of `W' = XᵀX/α`. -/
def dW (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : Fin p → ℝ := fun k => Ridge.eig X k / α

/-- The orthogonal matrix whose columns are the eigenvectors of `XᵀX`. -/
def Oev (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i k => evec (isHermitian_conjTranspose_mul_self X) k i

lemma Oev_orth (X : Matrix (Fin n) (Fin p) ℝ) : (Oev X)ᵀ * Oev X = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have := evec_dot (isHermitian_conjTranspose_mul_self X) k l
  simpa [Oev, dotProduct] using this

lemma quadF_eq_dot (Λ : Matrix (Fin p) (Fin p) ℝ) (u : Mat p 1) : quadF Λ u = cv u ⬝ᵥ (Λ *ᵥ cv u) := by
  simp only [quadF, cv, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul, Fin.sum_univ_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma quadF_Oev (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (u : Mat p 1) :
    quadF (Wprime α X) (Oev X * u) = ∑ k, dW α X k * u k 0 ^ 2 := by
  set hA := isHermitian_conjTranspose_mul_self X
  have hv : cv (Oev X * u) = ∑ k, u k 0 • evec hA k := by
    funext i
    simp [cv, Oev, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have hdot : ∀ k, evec hA k ⬝ᵥ cv (Oev X * u) = u k 0 := fun k => by
    rw [hv, dotProduct_sum]
    simp_rw [dotProduct_smul, evec_dot, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  rw [quadF_eq_dot, Wprime, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← conjTranspose_eq_transpose_of_trivial, quad_evec hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hdot, dW, Ridge.eig]
  ring

lemma continuous_quadF (Λ : Matrix (Fin p) (Fin p) ℝ) : Continuous (quadF Λ) := by
  unfold quadF; fun_prop

lemma unitUnif_real_eq_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) {F : Mat p 1 → ℝ}
    (hF : Measurable F) {S : Set ℝ} (hS : MeasurableSet S) :
    (unitUnif p).real {u | F u ∈ S} = (unitUnif p).real {u | F (O * u) ∈ S} := by
  conv_lhs => rw [← unitUnif_map_orth hO]
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (measurable_mul_mat O) (show MeasurableSet {u | F u ∈ S} from hF hS)]
  rfl

/-- The `(i, 0)` entries of a point of `ℝ^{p × 1}`. -/
def col0 (g : Fin p × Fin 1 → ℝ) : Fin p → ℝ := fun k => g (k, 0)

lemma mp_col0 : MeasurePreserving (col0 (p := p)) (gaussV (E := Fin p × Fin 1) 1) (GaussianComparison.Gauss.gaussPi p) := by
  have hm : Measurable (col0 (p := p)) := measurable_pi_iff.2 fun k => measurable_pi_apply (k, 0)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : col0 (p := p) ⁻¹' Set.univ.pi s = Set.univ.pi fun e : Fin p × Fin 1 => s e.1 := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, col0]
    constructor
    · intro h e
      have := h e.1
      rwa [show e = (e.1, 0) from Prod.ext rfl (Subsingleton.elim _ _)]
    · intro h k; exact h (k, 0)
  rw [hpre, gaussV, Measure.pi_pi, Fintype.prod_prod_type]
  simp

/-- **Rotation to the eigenbasis.** `P(uᵀW'u ∈ S | X)` for `u` uniform on the unit sphere equals
`P(Σ_k d_k z_k² / |z|² ∈ S)` for `z` standard Gaussian, `d_k` the eigenvalues of `W'`. -/
theorem qprob_eq_gauss (hp : 0 < p) (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (unitUnif p).real {u | quadF (Wprime α X) u ∈ S} =
      (GaussianComparison.Gauss.gaussPi p).real {z | (∑ k, dW α X k * z k ^ 2) / (∑ k, z k ^ 2) ∈ S} := by
  rw [unitUnif_real_eq_orth (Oev_orth X) (continuous_quadF _).measurable hS]
  simp_rw [quadF_Oev]
  have hG : Measurable fun u : Mat p 1 => ∑ k, dW α X k * u k 0 ^ 2 := by
    refine Finset.measurable_sum _ fun k _ => measurable_const.mul ((measurable_mat_entry k 0).pow_const 2)
  have hsqn : Measurable (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) := by
    have heq : (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) =
        fun g => ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) :=
      funext fun g => by simp [sqn, frob, Xof]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
  have hXof : Measurable (fun g : Fin p × Fin 1 → ℝ => Xof g) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
  have hnorm : Measurable (fun g : Fin p × Fin 1 → ℝ => (√(p : ℝ) / √(sqn (Xof g))) • Xof g) :=
    (measurable_const.div hsqn.sqrt).smul hXof
  have hGS : MeasurableSet {u : Mat p 1 | ∑ k, dW α X k * u k 0 ^ 2 ∈ S} := hG hS
  rw [unitUnif, shellUnif, measureReal_def, Measure.map_apply (measurable_smul_mat _) hGS,
    Measure.map_apply hnorm ((measurable_smul_mat _) hGS), ← (mp_col0 (p := p)).map_eq,
    measureReal_def, Measure.map_apply (mp_col0 (p := p)).measurable]
  · congr 2
    ext g
    simp only [Set.mem_preimage, Set.mem_setOf_eq, col0]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have hs : sqn (Xof g) = ∑ k, g (k, 0) ^ 2 := by simp [sqn, frob, Xof, pow_two]
    have e : ∑ k, dW α X k * ((√(p : ℝ))⁻¹ • (√(p : ℝ) / √(sqn (Xof g))) • Xof g) k 0 ^ 2 =
        (∑ k, dW α X k * g (k, 0) ^ 2) / (∑ k, g (k, 0) ^ 2) := by
      rw [← hs, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsp : (√(p : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
      have hs0 : 0 ≤ sqn (Xof g) := by rw [hs]; positivity
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hx : Xof g k 0 = g (k, 0) := rfl
      rw [hx, mul_pow, mul_pow, div_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hs0, inv_pow, Real.sq_sqrt hp0.le]
      field_simp
    rw [e]
  · have : Measurable fun z : Fin p → ℝ => (∑ k, dW α X k * z k ^ 2) / (∑ k, z k ^ 2) := by fun_prop
    exact this hS

end Reduce

/-! ### Chernoff bound for Gaussian quadratic forms -/

section Chernoff

open GaussianComparison.Gauss

variable {p : ℕ}

lemma integrable_exp_neg_mul_sq {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    Integrable (fun x : ℝ => exp (-a * x ^ 2)) (ProbabilityTheory.gaussianReal 0 1) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_mul_sq_N01' ha]
  exact (rpow_pos_of_pos (by linarith) _).ne'

/-- `E exp(−t Σ c_k z_k²) = exp(−½ Σ log(1 + 2tc_k))`. -/
lemma integral_exp_quad {c : Fin p → ℝ} {t : ℝ} (hκ : ∀ k, 0 < 1 + 2 * t * c k) :
    ∫ z, exp (-t * ∑ k, c k * z k ^ 2) ∂(gaussPi p) = exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) := by
  have e1 : ∀ z : Fin p → ℝ, exp (-t * ∑ k, c k * z k ^ 2) = ∏ k, exp (-(t * c k) * z k ^ 2) := fun z => by
    rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod (f := fun k x => exp (-(t * c k) * x ^ 2))]
  have e2 : ∀ k, ∫ x, exp (-(t * c k) * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      exp (-(1 / 2) * log (1 + 2 * t * c k)) := fun k => by
    rw [integral_exp_neg_mul_sq_N01' (by have := hκ k; linarith), rpow_def_of_pos (by have := hκ k; linarith)]
    congr 1; ring_nf
  simp_rw [e2]
  rw [← Real.exp_sum, Finset.mul_sum]

lemma integrable_exp_quad {c : Fin p → ℝ} {t : ℝ} (hκ : ∀ k, 0 < 1 + 2 * t * c k) :
    Integrable (fun z => exp (-t * ∑ k, c k * z k ^ 2)) (gaussPi p) := by
  have e1 : (fun z : Fin p → ℝ => exp (-t * ∑ k, c k * z k ^ 2)) = fun z => ∏ k, exp (-(t * c k) * z k ^ 2) := by
    funext z; rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e1]
  exact Integrable.fintype_prod (f := fun k x => exp (-(t * c k) * x ^ 2))
    fun k => integrable_exp_neg_mul_sq (by have := hκ k; linarith)

/-- **Chernoff.** If `1 + 2tc_k > 0` for all `k`, then `P(t Σ c_k z_k² ≤ 0) ≤ exp(−½ Σ log(1 + 2tc_k))`. -/
lemma chernoff_quad {c : Fin p → ℝ} {t : ℝ} (hκ : ∀ k, 0 < 1 + 2 * t * c k) :
    (gaussPi p).real {z | t * ∑ k, c k * z k ^ 2 ≤ 0} ≤ exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) := by
  rw [← integral_exp_quad hκ]
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi p) (ae_of_all _ fun z => (exp_pos _).le)
    (integrable_exp_quad hκ) 1
  rw [one_mul] at hm
  refine le_trans (measureReal_mono fun z hz => ?_) hm
  simp only [Set.mem_setOf_eq] at hz ⊢
  rw [← exp_zero]; exact exp_le_exp.2 (by linarith)

/-- The quotient event in terms of the quadratic form. -/
lemma ratio_le_sub {d : Fin p → ℝ} {r : ℝ} (z : Fin p → ℝ) (h : (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) ≤ r) :
    ∑ k, (d k - r) * z k ^ 2 ≤ 0 := by
  have hs : 0 ≤ ∑ k, z k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have e : ∑ k, (d k - r) * z k ^ 2 = ∑ k, d k * z k ^ 2 - r * ∑ k, z k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  rcases hs.lt_or_eq with hs | hs
  · rw [div_le_iff₀ hs] at h; linarith
  · have hz : ∀ k, z k = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (z k)).1 hs.symm k (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [hz]

lemma ratio_ge_sub {d : Fin p → ℝ} {r : ℝ} (z : Fin p → ℝ) (h : r ≤ (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2)) :
    0 ≤ ∑ k, (d k - r) * z k ^ 2 := by
  have hs : 0 ≤ ∑ k, z k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have e : ∑ k, (d k - r) * z k ^ 2 = ∑ k, d k * z k ^ 2 - r * ∑ k, z k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  rcases hs.lt_or_eq with hs | hs
  · rw [le_div_iff₀ hs] at h; linarith
  · have hz : ∀ k, z k = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (z k)).1 hs.symm k (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [hz]

/-- Chernoff for the lower tail (`t ≥ 0`). -/
lemma chernoff_low {d : Fin p → ℝ} {r t : ℝ} (ht : 0 ≤ t) (hκ : ∀ k, 0 < 1 + 2 * t * (d k - r)) :
    (gaussPi p).real {z | (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) ∈ Iic r} ≤
      exp (-(1 / 2) * ∑ k, log (1 + 2 * t * (d k - r))) :=
  le_trans (measureReal_mono fun z hz => mul_nonpos_of_nonneg_of_nonpos ht (ratio_le_sub z hz))
    (chernoff_quad hκ)

/-- Chernoff for the upper tail (`t ≤ 0`). -/
lemma chernoff_high {d : Fin p → ℝ} {r t : ℝ} (ht : t ≤ 0) (hκ : ∀ k, 0 < 1 + 2 * t * (d k - r)) :
    (gaussPi p).real {z | (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) ∈ Ici r} ≤
      exp (-(1 / 2) * ∑ k, log (1 + 2 * t * (d k - r))) :=
  le_trans (measureReal_mono fun z hz => mul_nonpos_of_nonpos_of_nonneg ht (ratio_ge_sub z hz))
    (chernoff_quad hκ)

end Chernoff

/-! ### `lem:qradial` (a): the upper bounds -/

section QUpper

open GaussianComparison.Gauss

/-- With probability `→ 1` all eigenvalues of `W'` lie in `[a, b]` and the log-statistic at `t` is within `ε` of
its limit, provided `1 + 2t(w − r) > 0` on `[a, b] ⊃ [w'₋, w'₊]`. -/
theorem logstat_conv {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {r t ε a b : ℝ} (hε : 0 < ε)
    (ha : 0 < a) (haw : a < wm α) (hbw : wp α < b) (hpos : ∀ w ∈ Icc a b, 0 < 1 + 2 * t * (w - r)) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | ¬ ((∀ k, dW α X k ∈ Icc a b) ∧
      |(p j : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (dW α X k - r)) -
        ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α)| ≤ ε)} := by
  have hα0 : 0 < α := by linarith
  have hB1 := edge_low hα hs (δ := wm α - a) (by linarith)
  have hB2 := edge_up hα hs (δ := b - wp α) (by linarith)
  have hφm : Measurable fun w : ℝ => log (1 + 2 * t * (w - r)) := by fun_prop
  have hφc : ContinuousOn (fun w : ℝ => log (1 + 2 * t * (w - r))) (Icc a b) :=
    ContinuousOn.log (by fun_prop) fun w hw => (hpos w hw).ne'
  have hE := emp_conv hα hs ha haw hbw hφm hφc hε
  have hall := probTo0_union (probTo0_union hB1 hB2) hE
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) hall
  intro X hX
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨hlo0, hup0⟩, hE0⟩ := hnot
  have hlo : cntX X (α * (wm α - (wm α - a))) = 0 := by by_contra h'; exact hlo0 h'
  have hup : cntX X (α * (wp α + (b - wp α))) = p j := by by_contra h'; exact hup0 h'
  rw [show wm α - (wm α - a) = a by ring] at hlo
  rw [show wp α + (b - wp α) = b by ring] at hup
  apply hX
  refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
  · by_contra hk; push Not at hk
    have : 0 < cntX X (α * a) := by
      rw [cntX_eq]
      refine Finset.card_pos.2 ⟨k, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := (div_lt_iff₀ hα0).1 hk
      rw [mul_comm]; exact this.le
    omega
  · have hfull : (Finset.univ.filter fun i => Ridge.eig X i ≤ α * b) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← cntX_eq, hup, Fintype.card_fin]
    have hi : k ∈ Finset.univ.filter fun i => Ridge.eig X i ≤ α * b := by rw [hfull]; exact Finset.mem_univ k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    show Ridge.eig X k / α ≤ b
    rw [div_le_iff₀ hα0, mul_comm]; exact hi
  · by_contra h'; push Not at h'; exact hE0 h'

/-- The quenched rate is approached from `T(r)`. -/
lemma exists_t_near_Iq (α r : ℝ) {ε : ℝ} (hε : 0 < ε) (hT : (Tset α r).Nonempty) :
    ∃ t ∈ Tset α r, Iq α r - ε < (1 / 2) * ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α) := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hT.image _) (show Iq α r - ε < Iq α r by linarith)
  exact ⟨t, ht, hlt⟩

/-- The integrand `log(1 + 2t(w − r))` is integrable and below `2t(w − r)`, so `½ ∫ ≤ t(1 − r)`. -/
lemma half_integral_log_le {α r t a b : ℝ} (hα : 1 < α) (ha : a ≤ wm α) (hb : wp α ≤ b)
    (hpos : ∀ w ∈ Icc a b, 0 < 1 + 2 * t * (w - r)) :
    (1 / 2) * ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α) ≤ t * (1 - r) := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  have hpos' : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r) := fun w hw =>
    hpos w ⟨le_trans ha hw.1, le_trans hw.2 hb⟩
  have hi1 : Integrable (fun w => log (1 + 2 * t * (w - r))) (mpLaw' α) :=
    integrable_mpLaw'_of_continuousOn hα0 (ContinuousOn.log (by fun_prop) fun w hw => (hpos' w hw).ne')
  have hi2 : Integrable (fun w : ℝ => 2 * t * (w - r)) (mpLaw' α) :=
    integrable_mpLaw'_of_continuousOn hα0 (by fun_prop)
  have hle : ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α) ≤ ∫ w, 2 * t * (w - r) ∂(mpLaw' α) := by
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
    have := Real.log_le_sub_one_of_pos (hpos' w ⟨hw.1.le, hw.2.le⟩)
    linarith
  have hid : ∫ w, 2 * t * (w - r) ∂(mpLaw' α) = 2 * t * (1 - r) := by
    have hs : ∫ w, (w - r) ∂(mpLaw' α) = ∫ w, w ∂(mpLaw' α) - ∫ _w, r ∂(mpLaw' α) :=
      integral_sub (integrable_mpLaw'_of_continuousOn hα0 continuousOn_id) (integrable_const r)
    rw [integral_const_mul, hs, integral_id_mpLaw' hα, integral_const, probReal_univ, one_smul]
  linarith

/-- `I_q(1) ≤ 0`. -/
lemma Iq_one_le {α : ℝ} (hα : 1 < α) : Iq α 1 ≤ 0 := by
  have hα0 : 0 < α := by linarith
  have hwm := wm_lt_one hα
  unfold Iq
  have hT : Tset α 1 = Ico 0 (1 / (2 * (1 - wm α))) := by rw [Tset, if_pos le_rfl]
  rw [hT]
  refine csSup_le ((Set.nonempty_Ico.2 (by positivity)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hpos : ∀ w ∈ Icc (wm α / 2 + 1 / 2 * wm α) (wp α), 0 < 1 + 2 * t * (w - 1) := by
    intro w hw
    have h1 : 2 * t * (1 - wm α) < 1 := by
      have := ht.2; rw [lt_div_iff₀ (by linarith)] at this; linarith
    have h2 : 0 ≤ t := ht.1
    nlinarith [hw.1]
  have := half_integral_log_le (r := 1) hα (by linarith) le_rfl hpos
  linarith

/-- **`lem:qradial` (a), lower tail.** -/
theorem qradial_a_low {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ Ioo (wm α) (wp α))
    (hr1 : r ≤ 1) (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Iic r} ≤ exp (-(p j) * (Iq α r - ε))} := by
  have hα0 : 0 < α := by linarith
  have hT : Tset α r = Ico 0 (1 / (2 * (r - wm α))) := by rw [Tset, if_pos hr1]
  have hrw : 0 < r - wm α := by linarith [hr.1]
  obtain ⟨t, ht, hLt⟩ := exists_t_near_Iq α r (ε := ε / 2) (by positivity)
    (by rw [hT]; exact Set.nonempty_Ico.2 (by positivity))
  rw [hT] at ht
  have ht0 : 0 ≤ t := ht.1
  have hte : 2 * t * (r - wm α) < 1 := by
    have := ht.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
  -- a margin below `w'₋`
  set a := max (wm α / 2) (wm α - (1 - 2 * t * (r - wm α)) / (2 * (2 * t + 1))) with ha_def
  have hwm0 := wm_pos hα
  have ha0 : 0 < a := lt_max_of_lt_left (by positivity)
  have haw : a < wm α := max_lt (by linarith) (by
    have : 0 < (1 - 2 * t * (r - wm α)) / (2 * (2 * t + 1)) := by
      apply div_pos <;> nlinarith
    linarith)
  have hpos : ∀ w ∈ Icc a (wp α + 1), 0 < 1 + 2 * t * (w - r) := by
    intro w hw
    have hwa : wm α - (1 - 2 * t * (r - wm α)) / (2 * (2 * t + 1)) ≤ w := le_trans (le_max_right _ _) hw.1
    have hden : 0 < 2 * (2 * t + 1) := by positivity
    have hq : 2 * t * ((1 - 2 * t * (r - wm α)) / (2 * (2 * t + 1))) < 1 - 2 * t * (r - wm α) := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ hden]
      nlinarith
    nlinarith
  have hconv := logstat_conv hα hs (ε := ε) hε ha0 haw (by linarith : wp α < wp α + 1) hpos
  refine probTo1_of_compl (Eventually.of_forall fun j X hX => ?_) hconv
  by_contra hX'
  have hgood : (∀ k, dW α X k ∈ Icc a (wp α + 1)) ∧ |(p j : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (dW α X k - r)) -
      ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α)| ≤ ε := by
    by_contra h'; exact hX' h'
  obtain ⟨hin, hclose⟩ := hgood
  apply hX
  have hp0 : 0 < p j := (hs.pos j).2
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  show (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Iic r} ≤ exp (-(p j) * (Iq α r - ε))
  rw [qprob_eq_gauss hp0 α X measurableSet_Iic]
  refine le_trans (chernoff_low ht0 fun k => hpos _ (hin k)) ?_
  refine exp_le_exp.2 ?_
  have h1 := (abs_le.1 hclose).1
  set Sl := ∑ k, log (1 + 2 * t * (dW α X k - r))
  have key : Iq α r - ε ≤ (1 / 2) * ((p j : ℝ)⁻¹ * Sl) := by linarith
  have hS : (p j : ℝ) * ((1 / 2) * ((p j : ℝ)⁻¹ * Sl)) = (1 / 2) * Sl := by field_simp
  have := mul_le_mul_of_nonneg_left key hpR.le
  rw [hS] at this
  linarith

/-- **`lem:qradial` (a), upper tail.** -/
theorem qradial_a_high {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ Ioo (wm α) (wp α))
    (hr1 : 1 ≤ r) (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Ici r} ≤ exp (-(p j) * (Iq α r - ε))} := by
  have hα0 : 0 < α := by linarith
  rcases hr1.eq_or_lt with h1 | h1
  · -- `r = 1`: the bound is trivial since `I_q(1) ≤ 0`
    subst h1
    unfold ProbTo1
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    haveI := isProbabilityMeasure_unitUnif (p j)
    have hall : {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Set.Ici (1 : ℝ)} ≤
        exp (-(p j) * (Iq α 1 - ε))} = Set.univ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      refine le_trans measureReal_le_one (one_le_exp ?_)
      have := Iq_one_le hα
      have hp : (0 : ℝ) ≤ p j := by positivity
      nlinarith
    beta_reduce
    rw [hall, probReal_univ]
  have hT : Tset α r = Ioc (-(1 / (2 * (wp α - r)))) 0 := by rw [Tset, if_neg (not_le.2 h1)]
  have hrw : 0 < wp α - r := by linarith [hr.2]
  obtain ⟨t, ht, hLt⟩ := exists_t_near_Iq α r (ε := ε / 2) (by positivity)
    (by
      rw [hT]
      have : 0 < 1 / (2 * (wp α - r)) := by positivity
      exact Set.nonempty_Ioc.2 (by linarith))
  rw [hT] at ht
  have ht0 : t ≤ 0 := ht.2
  set u := -t with hu
  have hu0 : 0 ≤ u := by linarith
  have hte : 2 * u * (wp α - r) < 1 := by
    have := ht.1; rw [neg_lt, lt_div_iff₀ (by positivity)] at this; simp only [hu]; linarith
  set b := min (wp α + 1) (wp α + (1 - 2 * u * (wp α - r)) / (2 * (2 * u + 1))) with hb_def
  have hwm0 := wm_pos hα
  have hbw : wp α < b := lt_min (by linarith) (by
    have : 0 < (1 - 2 * u * (wp α - r)) / (2 * (2 * u + 1)) := by
      apply div_pos <;> nlinarith
    linarith)
  have hpos : ∀ w ∈ Icc (wm α / 2) b, 0 < 1 + 2 * t * (w - r) := by
    intro w hw
    have hwb : w ≤ wp α + (1 - 2 * u * (wp α - r)) / (2 * (2 * u + 1)) := le_trans hw.2 (min_le_right _ _)
    have hden : 0 < 2 * (2 * u + 1) := by positivity
    have hq : 2 * u * ((1 - 2 * u * (wp α - r)) / (2 * (2 * u + 1))) < 1 - 2 * u * (wp α - r) := by
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    have ht' : t = -u := by simp only [hu]; ring
    rw [ht']
    nlinarith
  have hconv := logstat_conv hα hs (ε := ε) hε (by positivity) (by linarith) hbw hpos
  refine probTo1_of_compl (Eventually.of_forall fun j X hX => ?_) hconv
  by_contra hX'
  have hgood : (∀ k, dW α X k ∈ Icc (wm α / 2) b) ∧ |(p j : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (dW α X k - r)) -
      ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α)| ≤ ε := by
    by_contra h'; exact hX' h'
  obtain ⟨hin, hclose⟩ := hgood
  apply hX
  have hp0 : 0 < p j := (hs.pos j).2
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  show (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Ici r} ≤ exp (-(p j) * (Iq α r - ε))
  rw [qprob_eq_gauss hp0 α X measurableSet_Ici]
  refine le_trans (chernoff_high ht0 fun k => hpos _ (hin k)) ?_
  refine exp_le_exp.2 ?_
  have h1 := (abs_le.1 hclose).1
  set Sl := ∑ k, log (1 + 2 * t * (dW α X k - r))
  have key : Iq α r - ε ≤ (1 / 2) * ((p j : ℝ)⁻¹ * Sl) := by linarith
  have hS : (p j : ℝ) * ((1 / 2) * ((p j : ℝ)⁻¹ * Sl)) = (1 / 2) * Sl := by field_simp
  have := mul_le_mul_of_nonneg_left key hpR.le
  rw [hS] at this
  linarith

end QUpper

/-! ### Tilted Gaussian lower bound -/

section Tilt

open ProbabilityTheory GaussianComparison.Gauss

/-- `Var(z²)` for `z` standard Gaussian. -/
noncomputable def V4 : ℝ := variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1)

lemma memLp_sq_gauss : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) ((4 : ℕ) : ENNReal) (by simp))
  have := h.norm_rpow_div (q := 2)
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have h' := h.integrable_norm_pow (by norm_num)
    refine h'.congr (ae_of_all _ fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  refine h4.congr (ae_of_all _ fun x => by ring)

variable {p : ℕ}

/-- **Chebyshev for weighted chi-squares.** -/
lemma cheb_wsum (a : Fin p → ℝ) {w : ℝ} (hw : 0 < w) :
    (gaussPi p).real {y | w ≤ |∑ k, a k * y k ^ 2 - ∑ k, a k|} ≤ V4 * (∑ k, a k ^ 2) / w ^ 2 := by
  set X : Fin p → (Fin p → ℝ) → ℝ := fun k y => a k * y k ^ 2
  have hmp : ∀ k, MeasurePreserving (fun y : Fin p → ℝ => y k) (gaussPi p) (gaussianReal 0 1) := fun k =>
    measurePreserving_eval (fun _ : Fin p => gaussianReal (0 : ℝ) 1) k
  have hmem : ∀ k, MemLp (X k) 2 (gaussPi p) := fun k =>
    (memLp_sq_gauss.comp_measurePreserving (hmp k)).const_mul (a k)
  have hind : iIndepFun (fun k (y : Fin p → ℝ) => y k) (gaussPi p) :=
    iIndepFun_pi (μ := fun _ => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
  have hpair : Set.Pairwise ↑(Finset.univ : Finset (Fin p)) fun i j => X i ⟂ᵢ[gaussPi p] X j := by
    intro i _ j _ hij
    exact (hind.indepFun hij).comp (φ := fun x => a i * x ^ 2) (ψ := fun x => a j * x ^ 2)
      (by fun_prop) (by fun_prop)
  have hsum : (fun y => ∑ k, a k * y k ^ 2) = ∑ k, X k := by funext y; simp [X]
  have hvar : variance (∑ k, X k) (gaussPi p) = (∑ k, a k ^ 2) * V4 := by
    rw [IndepFun.variance_sum (fun k _ => hmem k) hpair, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [X]
    rw [variance_const_mul, (hmp k).variance_fun_comp (f := fun x => x ^ 2) (by fun_prop), V4]
  have hmean : ∫ y, (∑ k, X k) y ∂(gaussPi p) = ∑ k, a k := by
    rw [Finset.sum_fn, integral_finsetSum _ fun k _ => (hmem k).integrable one_le_two]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [X]
    rw [integral_const_mul]
    have h := integral_map (μ := gaussPi p) (hmp k).measurable.aemeasurable
      (f := fun x : ℝ => x ^ 2) (by rw [(hmp k).map_eq]; fun_prop)
    rw [(hmp k).map_eq, integral_sq_gauss] at h
    rw [show (fun y : Fin p → ℝ => y k ^ 2) = fun y => (fun x : ℝ => x ^ 2) (y k) from rfl, ← h, mul_one]
  have hmemS : MemLp (∑ k, X k) 2 (gaussPi p) := memLp_finsetSum' _ fun k _ => hmem k
  have hc := meas_ge_le_variance_div_sq hmemS hw
  rw [hmean, hvar] at hc
  rw [measureReal_def]
  have hset : {y : Fin p → ℝ | w ≤ |∑ k, a k * y k ^ 2 - ∑ k, a k|} =
      {ω | w ≤ |(∑ k, X k) ω - ∑ k, a k|} := by rw [← hsum]
  rw [hset]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal (by
    have : 0 ≤ V4 := variance_nonneg _ _
    positivity)] at this
  refine this.trans_eq ?_
  ring

/-- Product of centred Gaussians with variances `v_k`, as a density. -/
lemma gaussPi_var_withDensity {p : ℕ} (v : Fin p → NNReal) (hv : ∀ k, v k ≠ 0) :
    Measure.pi (fun k => gaussianReal (0 : ℝ) (v k)) =
      (volume : Measure (Fin p → ℝ)).withDensity (fun x => ∏ r, gaussianPDF 0 (v r) (x r)) := by
  refine Measure.pi_eq (μ := fun k => gaussianReal (0 : ℝ) (v k)) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod_ind : ∀ x : Fin p → ℝ,
      (Set.univ.pi s).indicator (fun x => ∏ r, gaussianPDF 0 (v r) (x r)) x =
        ∏ r, (s r).indicator (gaussianPDF 0 (v r)) (x r) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun r _ => (Set.indicator_of_mem (hx r trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨r, hr⟩ := hx
      symm; refine Finset.prod_eq_zero (Finset.mem_univ r) (Set.indicator_of_notMem hr _)
  have hvol : (volume : Measure (Fin p → ℝ)) = Measure.pi (fun _ : Fin p => (volume : Measure ℝ)) := rfl
  rw [← MeasureTheory.lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hprod_ind]
  have hfac : ∀ (m : ℕ) (g : Fin m → ℝ → ENNReal), (∀ r, Measurable (g r)) →
      ∫⁻ x : Fin m → ℝ, (∏ r : Fin m, g r (x r)) ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
        ∏ r : Fin m, ∫⁻ a, g r a ∂volume := by
    intro m
    induction m with
    | zero => intro g _; simp
    | succ m ih =>
      intro g hg
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have h1 := hmp.lintegral_comp_emb e.measurableEmbedding
        (fun q : ℝ × (Fin m → ℝ) => g 0 q.1 * ∏ j : Fin m, g j.succ (q.2 j))
      have heq : ∫⁻ x : Fin (m + 1) → ℝ, (∏ r : Fin (m + 1), g r (x r)) ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
          ∫⁻ q : ℝ × (Fin m → ℝ), (g 0 q.1 * ∏ j : Fin m, g j.succ (q.2 j)) ∂(volume.prod (Measure.pi fun _ => volume)) := by
        rw [← h1]
        refine lintegral_congr fun x => by simp [Fin.prod_univ_succ, Fin.tail_def]
      rw [heq]
      have hm1 : Measurable (fun q : ℝ × (Fin m → ℝ) => g 0 q.1) := (hg 0).comp measurable_fst
      have hm_tail : Measurable (fun y : Fin m → ℝ => ∏ j : Fin m, g j.succ (y j)) :=
        Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
      have hm2 : Measurable (fun q : ℝ × (Fin m → ℝ) => ∏ j : Fin m, g j.succ (q.2 j)) :=
        hm_tail.comp measurable_snd
      have hm12 : Measurable (fun q : ℝ × (Fin m → ℝ) => g 0 q.1 * ∏ j : Fin m, g j.succ (q.2 j)) := hm1.mul hm2
      rw [MeasureTheory.lintegral_prod _ hm12.aemeasurable]
      simp_rw [lintegral_const_mul _ hm_tail]
      rw [ih (fun j => g j.succ) (fun j => hg j.succ), lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]
  rw [hvol, hfac p (fun r a => (s r).indicator (gaussianPDF 0 (v r)) a)
    (fun r => (measurable_gaussianPDF 0 (v r)).indicator (hs r))]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [MeasureTheory.lintegral_indicator (hs r), ← withDensity_apply _ (hs r),
    ← gaussianReal_of_var_ne_zero 0 (hv r)]

/-- The tilted law: independent `N(0, 1/κ_k)`. -/
noncomputable def tiltPi {p : ℕ} (κ : Fin p → ℝ) : Measure (Fin p → ℝ) :=
  Measure.pi fun k => gaussianReal (0 : ℝ) (Real.toNNReal (κ k)⁻¹)

lemma gaussianPDF_ratio {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    gaussianPDF 0 1 x = ENNReal.ofReal (κ ^ (-(1 / 2 : ℝ)) * exp ((κ - 1) / 2 * x ^ 2)) *
      gaussianPDF 0 (Real.toNNReal κ⁻¹) x := by
  have hv : ((Real.toNNReal κ⁻¹ : NNReal) : ℝ) = κ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hκ.le)
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hv]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [rpow_neg hκ.le, ← sqrt_eq_rpow]
  have hs1 : √(2 * π * κ⁻¹) = √(2 * π) * (√κ)⁻¹ := by
    rw [sqrt_mul h2.le, sqrt_inv]
  rw [hs1]
  have hk : √κ ≠ 0 := (sqrt_pos.2 hκ).ne'
  have hp : √(2 * π) ≠ 0 := (sqrt_pos.2 h2).ne'
  have e : (κ - 1) / 2 * x ^ 2 + -x ^ 2 / (2 * κ⁻¹) = -x ^ 2 / 2 := by field_simp; ring
  rw [show (√κ)⁻¹ * exp ((κ - 1) / 2 * x ^ 2) * ((√(2 * π) * (√κ)⁻¹)⁻¹ * exp (-x ^ 2 / (2 * κ⁻¹))) =
      (√(2 * π))⁻¹ * (exp ((κ - 1) / 2 * x ^ 2) * exp (-x ^ 2 / (2 * κ⁻¹))) by field_simp, ← exp_add, e]

/-- **Change of measure.** If the likelihood ratio `Π κ_k^{-1/2} e^{(κ_k − 1) z_k²/2}` is `≥ L` on `E`, then
`P(E) ≥ L · Q_κ(E)`. -/
lemma tilt_lower {p : ℕ} {κ : Fin p → ℝ} (hκ : ∀ k, 0 < κ k) {E : Set (Fin p → ℝ)} (hE : MeasurableSet E)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ z ∈ E, L ≤ ∏ k, (κ k ^ (-(1 / 2 : ℝ)) * exp ((κ k - 1) / 2 * z k ^ 2))) :
    L * (tiltPi κ).real E ≤ (gaussPi p).real E := by
  have hv : ∀ k, Real.toNNReal (κ k)⁻¹ ≠ 0 := fun k => by
    simp [Real.toNNReal_eq_zero, not_le, hκ k]
  have h1 : gaussPi p = (volume : Measure (Fin p → ℝ)).withDensity (fun x => ∏ r, gaussianPDF 0 1 (x r)) := by
    have := gaussPi_var_withDensity (fun _ : Fin p => (1 : NNReal)) (fun _ => one_ne_zero)
    exact this
  have h2 := gaussPi_var_withDensity (fun k => Real.toNNReal (κ k)⁻¹) hv
  have hge : ENNReal.ofReal L * tiltPi κ E ≤ gaussPi p E := by
    rw [tiltPi, h2, h1, withDensity_apply _ hE, withDensity_apply _ hE,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hE (ae_of_all _ fun x hx => ?_)
    rw [show (∏ r, gaussianPDF 0 1 (x r)) = ∏ r, (ENNReal.ofReal ((κ r) ^ (-(1 / 2 : ℝ)) *
        exp ((κ r - 1) / 2 * x r ^ 2)) * gaussianPDF 0 (Real.toNNReal (κ r)⁻¹) (x r)) from
      Finset.prod_congr rfl fun r _ => gaussianPDF_ratio (hκ r) (x r)]
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun r _ =>
      mul_nonneg (rpow_nonneg (hκ r).le _) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hL x hx)) bot_le
  have := ENNReal.toReal_mono (measure_ne_top (gaussPi p) E) hge
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL0] at this

/-- The tilted law is the image of the standard one under `y ↦ (y_k/√κ_k)`. -/
lemma tiltPi_eq_map {p : ℕ} {κ : Fin p → ℝ} (hκ : ∀ k, 0 < κ k) :
    tiltPi κ = (gaussPi p).map fun y k => (√(κ k))⁻¹ * y k := by
  rw [tiltPi]
  refine Measure.pi_eq (μ := fun k => gaussianReal (0 : ℝ) (Real.toNNReal (κ k)⁻¹)) fun s hs => ?_
  have hm : Measurable (fun y : Fin p → ℝ => fun k => (√(κ k))⁻¹ * y k) :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun y : Fin p → ℝ => fun k => (√(κ k))⁻¹ * y k) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k => (fun a : ℝ => (√(κ k))⁻¹ * a) ⁻¹' s k) := by ext y; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1d : (gaussianReal (0 : ℝ) 1).map (fun a : ℝ => (√(κ k))⁻¹ * a) =
      gaussianReal (0 : ℝ) (Real.toNNReal (κ k)⁻¹) := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero]
    congr 1
    ext
    simp [inv_pow, Real.sq_sqrt (hκ k).le, Real.coe_toNNReal _ (inv_nonneg.2 (hκ k).le)]
  rw [← h1d, Measure.map_apply (measurable_const_mul _) (hs k)]

/-- **Splitting off one coordinate.** If `F` does not depend on the coordinate `i₀`, then
`P(y_{i₀} ∈ I, y ∈ F) = γ(I) P(F)`. -/
lemma pi_split {p : ℕ} (i0 : Fin p) {I : Set ℝ} (hI : MeasurableSet I) {F : Set (Fin p → ℝ)}
    (hF : MeasurableSet F) (hFind : ∀ y y' : Fin p → ℝ, (∀ k, k ≠ i0 → y k = y' k) → y ∈ F → y' ∈ F) :
    (gaussPi p).real ({y | y i0 ∈ I} ∩ F) = (gaussianReal 0 1).real I * (gaussPi p).real F := by
  classical
  set S : Finset (Fin p) := {i0}
  set T : Finset (Fin p) := Finset.univ.erase i0
  have hST : Disjoint S T := by simp [S, T]
  have hind : iIndepFun (fun k (y : Fin p → ℝ) => y k) (gaussPi p) :=
    iIndepFun_pi (μ := fun _ => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
  have h := hind.indepFun_finset S T hST fun k => measurable_pi_apply k
  -- `F` as a preimage under the restriction to `T`
  let ext : (T → ℝ) → (Fin p → ℝ) := fun v k => if hk : k = i0 then 0 else v ⟨k, by simp [T, hk]⟩
  have hext : Measurable ext := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k = i0
    · simp only [ext, hk, dite_true]; exact measurable_const
    · simp only [ext, hk, dite_false]; exact measurable_pi_apply _
  set F' : Set (T → ℝ) := ext ⁻¹' F
  have hF' : MeasurableSet F' := hext hF
  have hFeq : F = (fun y (i : T) => y i) ⁻¹' F' := by
    ext y
    simp only [Set.mem_preimage, F']
    constructor
    · intro hy
      refine hFind y _ (fun k hk => ?_) hy
      simp [ext, hk]
    · intro hy
      refine hFind _ y (fun k hk => ?_) hy
      simp [ext, hk]
  set I' : Set (S → ℝ) := {v | v ⟨i0, by simp [S]⟩ ∈ I}
  have hI' : MeasurableSet I' := measurable_pi_apply _ hI
  have hIeq : {y : Fin p → ℝ | y i0 ∈ I} = (fun y (i : S) => y i) ⁻¹' I' := by ext y; simp [I']
  have hmul := h.measure_inter_preimage_eq_mul I' F' hI' hF'
  rw [← hIeq, ← hFeq] at hmul
  rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  congr 1
  have hmp := measurePreserving_eval (fun _ : Fin p => gaussianReal (0 : ℝ) 1) i0
  rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hI.nullMeasurableSet]
  rfl

/-- A window for `z²`, `z` standard Gaussian: `P(z² ∈ [B₁, B₂]) ≥ φ(√B₁ + 1)` when `(√B₁ + 1)² ≤ B₂`. -/
lemma gauss_sq_window {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (h : (√B1 + 1) ^ 2 ≤ B2) :
    (√(2 * π))⁻¹ * exp (-(√B1 + 1) ^ 2 / 2) ≤ (gaussianReal 0 1).real {x | x ^ 2 ∈ Icc B1 B2} := by
  set y0 := √B1
  have hy0 : 0 ≤ y0 := sqrt_nonneg _
  have hsub : Icc y0 (y0 + 1) ⊆ {x : ℝ | x ^ 2 ∈ Icc B1 B2} := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hy0 hx.1
    refine ⟨?_, ?_⟩
    · have : y0 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0 hx.1 2
      rwa [Real.sq_sqrt hB1] at this
    · exact le_trans (pow_le_pow_left₀ hx0 hx.2 2) h
  have hmeas : MeasurableSet {x : ℝ | x ^ 2 ∈ Icc B1 B2} := (by fun_prop : Measurable fun x : ℝ => x ^ 2) measurableSet_Icc
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_def, gaussianReal_apply 0 one_ne_zero]
  have hlow : ∀ x ∈ Icc y0 (y0 + 1), ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(y0 + 1) ^ 2 / 2)) ≤
      gaussianPDF 0 1 x := by
    intro x hx
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    have hx0 : 0 ≤ x := le_trans hy0 hx.1
    have : x ^ 2 ≤ (y0 + 1) ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
    linarith
  have := setLIntegral_mono' (μ := volume) measurableSet_Icc hlow
  rw [setLIntegral_const, Real.volume_Icc, show y0 + 1 - y0 = 1 by ring, ENNReal.ofReal_one, mul_one] at this
  rw [← gaussianReal_apply 0 one_ne_zero] at this ⊢
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) this
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

/-- **Deterministic tilted lower bound.** Tilt every coordinate (`κ_k = 1 + 2tc_k`), fix the coordinate `i₀` in a
window `[A, A + ℓ]` for `z_{i₀}²` that brings the quadratic form back within `2w` of zero, and control the other
coordinates by Chebyshev. -/
lemma gauss_lower {p : ℕ} (c : Fin p → ℝ) (t : ℝ) (hκ : ∀ k, 0 < 1 + 2 * t * c k) (i0 : Fin p) {w A ℓ : ℝ}
    (hw : 0 < w) (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ)
    (hwin : ∀ x ∈ Icc A (A + ℓ), |c i0 * x + ∑ k, (if k = i0 then 0 else c k / (1 + 2 * t * c k))| ≤ 2 * w)
    (hy : (√((1 + 2 * t * c i0) * A) + 1) ^ 2 ≤ (1 + 2 * t * c i0) * (A + ℓ))
    (hcheb : V4 * (∑ k, (if k = i0 then 0 else c k / (1 + 2 * t * c k)) ^ 2) / w ^ 2 +
      V4 * (∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2) / w ^ 2 ≤ 1 / 2) :
    exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) * exp (-(3 * |t| * w)) *
        ((√(2 * π))⁻¹ * exp (-(√((1 + 2 * t * c i0) * A) + 1) ^ 2 / 2)) * (1 / 2) ≤
      (gaussPi p).real {z | |∑ k, c k * z k ^ 2| ≤ 3 * w ∧
        (∑ k, (if k = i0 then 0 else 1 / (1 + 2 * t * c k))) - w ≤ ∑ k, z k ^ 2} := by
  classical
  set κ : Fin p → ℝ := fun k => 1 + 2 * t * c k with hκdef
  set a : Fin p → ℝ := fun k => if k = i0 then 0 else c k / κ k
  set b : Fin p → ℝ := fun k => if k = i0 then 0 else 1 / κ k
  set a' : Fin p → ℝ := fun k => if k = i0 then 0 else c k
  set b' : Fin p → ℝ := fun k => if k = i0 then (0 : ℝ) else 1
  set M := ∑ k, a k
  set V := ∑ k, b k
  -- the event in the tilted coordinates
  set E : Set (Fin p → ℝ) := {z | z i0 ^ 2 ∈ Icc A (A + ℓ) ∧ |∑ k, a' k * z k ^ 2 - M| ≤ w ∧
    |∑ k, b' k * z k ^ 2 - V| ≤ w}
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {z : Fin p → ℝ | z i0 ^ 2 ∈ Icc A (A + ℓ)} :=
      (by fun_prop : Measurable fun z : Fin p → ℝ => z i0 ^ 2) measurableSet_Icc
    have h2 : MeasurableSet {z : Fin p → ℝ | |∑ k, a' k * z k ^ 2 - M| ≤ w} :=
      measurableSet_le (by fun_prop) measurable_const
    have h3 : MeasurableSet {z : Fin p → ℝ | |∑ k, b' k * z k ^ 2 - V| ≤ w} :=
      measurableSet_le (by fun_prop) measurable_const
    exact h1.inter (h2.inter h3)
  have hsplit_c : ∀ z : Fin p → ℝ, ∑ k, c k * z k ^ 2 = c i0 * z i0 ^ 2 + ∑ k, a' k * z k ^ 2 := fun z => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    congr 1
    rw [← Finset.add_sum_erase _ (fun k => a' k * z k ^ 2) (Finset.mem_univ i0)]
    simp only [a', if_pos rfl, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [(Finset.mem_erase.1 hk).1]
  have hsplit_b : ∀ z : Fin p → ℝ, ∑ k, b' k * z k ^ 2 ≤ ∑ k, z k ^ 2 := fun z =>
    Finset.sum_le_sum fun k _ => by
      simp only [b']; split_ifs
      · simp [sq_nonneg]
      · simp
  have hEsub : E ⊆ {z | |∑ k, c k * z k ^ 2| ≤ 3 * w ∧ V - w ≤ ∑ k, z k ^ 2} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hz
    refine ⟨?_, ?_⟩
    · rw [hsplit_c]
      have h4 := hwin _ h1
      have : c i0 * z i0 ^ 2 + ∑ k, a' k * z k ^ 2 = (c i0 * z i0 ^ 2 + M) + (∑ k, a' k * z k ^ 2 - M) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    · have := hsplit_b z
      linarith [(abs_le.1 h3).1]
  -- change of measure
  have hratio : ∀ z ∈ E, exp (-(1 / 2) * ∑ k, log (κ k)) * exp (-(3 * |t| * w)) ≤
      ∏ k, (κ k ^ (-(1 / 2 : ℝ)) * exp ((κ k - 1) / 2 * z k ^ 2)) := by
    intro z hz
    rw [Finset.prod_mul_distrib]
    have e1 : ∏ k, κ k ^ (-(1 / 2 : ℝ)) = exp (-(1 / 2) * ∑ k, log (κ k)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [rpow_def_of_pos (hκ k), mul_comm]
    have e2 : ∏ k, exp ((κ k - 1) / 2 * z k ^ 2) = exp (t * ∑ k, c k * z k ^ 2) := by
      rw [← Real.exp_sum]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp only [κ]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_pos _).le
    have hS := (hEsub hz).1
    have := abs_le.1 hS
    have h' : -(|t| * (3 * w)) ≤ t * ∑ k, c k * z k ^ 2 := by
      have := neg_abs_le (t * ∑ k, c k * z k ^ 2)
      rw [abs_mul] at this
      have h5 : |t| * |∑ k, c k * z k ^ 2| ≤ |t| * (3 * w) := mul_le_mul_of_nonneg_left hS (abs_nonneg t)
      linarith
    linarith
  have hT := tilt_lower hκ hEm (by positivity) hratio
  -- the tilted probability of `E`
  rw [tiltPi_eq_map hκ] at hT
  have hsc : Measurable (fun y : Fin p → ℝ => fun k => (√(κ k))⁻¹ * y k) :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  rw [measureReal_def, Measure.map_apply hsc hEm, ← measureReal_def] at hT
  set I : Set ℝ := {x | x ^ 2 ∈ Icc (κ i0 * A) (κ i0 * (A + ℓ))}
  set F : Set (Fin p → ℝ) := {y | |∑ k, a k * y k ^ 2 - M| ≤ w ∧ |∑ k, b k * y k ^ 2 - V| ≤ w}
  have hpre : (fun y : Fin p → ℝ => fun k => (√(κ k))⁻¹ * y k) ⁻¹' E = {y | y i0 ∈ I} ∩ F := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, E, I, F]
    have hsq : ∀ k, ((√(κ k))⁻¹ * y k) ^ 2 = y k ^ 2 / κ k := fun k => by
      rw [mul_pow, inv_pow, Real.sq_sqrt (hκ k).le]; ring
    have ha : ∑ k, a' k * ((√(κ k))⁻¹ * y k) ^ 2 = ∑ k, a k * y k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsq]; simp only [a', a]; split_ifs
      · simp
      · field_simp
    have hb : ∑ k, b' k * ((√(κ k))⁻¹ * y k) ^ 2 = ∑ k, b k * y k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsq]; simp only [b', b]; split_ifs
      · simp
      · field_simp
    rw [ha, hb, hsq, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ (hκ i0), div_le_iff₀ (hκ i0)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  rw [hpre] at hT
  have hIm : MeasurableSet I := (by fun_prop : Measurable fun x : ℝ => x ^ 2) measurableSet_Icc
  have hFm : MeasurableSet F := by
    have h2 : MeasurableSet {z : Fin p → ℝ | |∑ k, a k * z k ^ 2 - M| ≤ w} :=
      measurableSet_le (by fun_prop) measurable_const
    have h3 : MeasurableSet {z : Fin p → ℝ | |∑ k, b k * z k ^ 2 - V| ≤ w} :=
      measurableSet_le (by fun_prop) measurable_const
    exact h2.inter h3
  have hFind : ∀ y y' : Fin p → ℝ, (∀ k, k ≠ i0 → y k = y' k) → y ∈ F → y' ∈ F := by
    intro y y' hyy hy
    have ea : ∑ k, a k * y k ^ 2 = ∑ k, a k * y' k ^ 2 := Finset.sum_congr rfl fun k _ => by
      by_cases hk : k = i0
      · simp [a, hk]
      · rw [hyy k hk]
    have eb : ∑ k, b k * y k ^ 2 = ∑ k, b k * y' k ^ 2 := Finset.sum_congr rfl fun k _ => by
      by_cases hk : k = i0
      · simp [b, hk]
      · rw [hyy k hk]
    simp only [F, Set.mem_setOf_eq] at hy ⊢
    rw [← ea, ← eb]; exact hy
  rw [pi_split i0 hIm hFm hFind] at hT
  -- the window and Chebyshev
  have hwinP := gauss_sq_window (B1 := κ i0 * A) (B2 := κ i0 * (A + ℓ)) (mul_nonneg (hκ i0).le hA) hy
  have hFlow : 1 / 2 ≤ (gaussPi p).real F := by
    have hc1 := cheb_wsum a hw
    have hc2 := cheb_wsum b hw
    have hcomp : Fᶜ ⊆ {y | w ≤ |∑ k, a k * y k ^ 2 - ∑ k, a k|} ∪ {y | w ≤ |∑ k, b k * y k ^ 2 - ∑ k, b k|} := by
      intro y hy
      simp only [F, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le] at hy
      rcases hy with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    have h1 := measureReal_mono (μ := gaussPi p) hcomp
    have h2 := measureReal_union_le (μ := gaussPi p) {y | w ≤ |∑ k, a k * y k ^ 2 - ∑ k, a k|}
      {y | w ≤ |∑ k, b k * y k ^ 2 - ∑ k, b k|}
    have h3 := probReal_compl_eq_one_sub (μ := gaussPi p) hFm
    simp only [a, b, κ] at hc1 hc2 hcheb
    linarith
  calc exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) * exp (-(3 * |t| * w)) *
        ((√(2 * π))⁻¹ * exp (-(√((1 + 2 * t * c i0) * A) + 1) ^ 2 / 2)) * (1 / 2)
      ≤ exp (-(1 / 2) * ∑ k, log (κ k)) * exp (-(3 * |t| * w)) *
        ((gaussianReal 0 1).real I * (gaussPi p).real F) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul hwinP hFlow (by norm_num) measureReal_nonneg)
          (by positivity)
    _ ≤ (gaussPi p).real E := hT
    _ ≤ _ := measureReal_mono hEsub

/-- **Finite-`p` lower bound** (the deterministic part of `lem:qradial` (b)). -/
lemma qlower_finite {p : ℕ} (hp2 : 2 ≤ p) (d : Fin p → ℝ) {r t ε η κmin κmax C L G : ℝ} (k0 : Fin p)
    (hε : 0 < ε) (hη : 0 < η) (hκmin : 0 < κmin) (hC : 0 < C)
    (H1 : ∀ k, κmin ≤ 1 + 2 * t * (d k - r) ∧ 1 + 2 * t * (d k - r) ≤ κmax ∧ |d k - r| ≤ C)
    (H2 : (1 / 2) * ((p : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (d k - r))) ≤ L + ε / 4)
    (H3 : 3 * |t| * η ≤ ε / 4)
    (H4 : (d k0 - r < 0 ∧ -(η * p) ≤ ∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))) ∨
      (0 < d k0 - r ∧ ∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r))) ≤ η * p))
    (H5 : (1 + 2 * t * (d k0 - r)) * |∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))| /
      |d k0 - r| ≤ p * G)
    (hG : 0 ≤ G)
    (H6 : 2 * √(p * G) + 1 ≤ κmin * (η * p) / C)
    (H7 : V4 * (p * (C / κmin) ^ 2) / (η * p) ^ 2 + V4 * (p * (1 / κmin) ^ 2) / (η * p) ^ 2 ≤ 1 / 2)
    (H8 : 3 * (η * p) ≤ ε * ((p - 1) / κmax - η * p))
    (H8' : η * p < (p - 1) / κmax)
    (H9 : log (2 * √(2 * π)) + 1 ≤ p * ε / 4) :
    exp (-(p * (L + G + ε))) ≤ (gaussPi p).real {z | (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) ∈ Icc (r - ε) (r + ε)} := by
  classical
  set c : Fin p → ℝ := fun k => d k - r
  have hκ : ∀ k, 0 < 1 + 2 * t * c k := fun k => lt_of_lt_of_le hκmin (H1 k).1
  set c0 := c k0
  have hc0 : c0 ≠ 0 := by rcases H4 with h | h <;> [exact h.1.ne; exact h.1.ne']
  have hc0a : 0 < |c0| := abs_pos.2 hc0
  set M := ∑ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k))
  set κ0 := 1 + 2 * t * c0
  have hκ0 : 0 < κ0 := hκ k0
  set w := η * p
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hw : 0 < w := by positivity
  set A := max 0 (-M / c0)
  set ℓ := w / |c0|
  have hA : 0 ≤ A := le_max_left _ _
  have hℓ : 0 ≤ ℓ := by positivity
  -- the window: `|c₀ x + M| ≤ 2w` on `[A, A + ℓ]`
  have hwin : ∀ x ∈ Icc A (A + ℓ), |c0 * x + M| ≤ 2 * w := by
    intro x hx
    have hxs : |x - (-M / c0)| ≤ 2 * ℓ := by
      have h1 : |A - (-M / c0)| ≤ ℓ := by
        rcases H4 with ⟨hneg, hM⟩ | ⟨hpos, hM⟩
        · have habs : |c0| = -c0 := abs_of_neg hneg
          by_cases h0 : 0 ≤ -M / c0
          · simp [A, max_eq_right h0]; positivity
          · push Not at h0
            rw [show A = 0 from max_eq_left h0.le, zero_sub, abs_neg, abs_of_neg h0]
            simp only [ℓ, habs]
            have e : -(-M / c0) = (-M) / (-c0) := by field_simp
            rw [e, div_le_div_iff_of_pos_right (by linarith)]
            linarith
        · have habs : |c0| = c0 := abs_of_pos hpos
          by_cases h0 : 0 ≤ -M / c0
          · simp [A, max_eq_right h0]; positivity
          · push Not at h0
            rw [show A = 0 from max_eq_left h0.le, zero_sub, abs_neg, abs_of_neg h0]
            simp only [ℓ, habs]
            rw [neg_div, neg_neg, div_le_div_iff_of_pos_right hpos]
            linarith
      have h2 : |x - A| ≤ ℓ := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      calc |x - (-M / c0)| = |(x - A) + (A - (-M / c0))| := by ring_nf
        _ ≤ |x - A| + |A - (-M / c0)| := abs_add_le _ _
        _ ≤ 2 * ℓ := by linarith
    have : c0 * x + M = c0 * (x - (-M / c0)) := by field_simp; ring
    rw [this, abs_mul]
    calc |c0| * |x - (-M / c0)| ≤ |c0| * (2 * ℓ) := mul_le_mul_of_nonneg_left hxs (abs_nonneg _)
      _ = 2 * w := by simp only [ℓ]; field_simp
  -- `κ₀ A ≤ p G`
  have hκA : κ0 * A ≤ p * G := by
    by_cases h0 : 0 ≤ -M / c0
    · rw [show A = -M / c0 from max_eq_right h0]
      have : κ0 * (-M / c0) ≤ κ0 * |M| / |c0| := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hκ0.le
        calc -M / c0 ≤ |-M / c0| := le_abs_self _
          _ = |M| / |c0| := by rw [abs_div, abs_neg]
      exact this.trans H5
    · push Not at h0
      rw [show A = 0 from max_eq_left h0.le, mul_zero]; positivity
  -- the condition on `√(κ₀A)`
  have hy : (√(κ0 * A) + 1) ^ 2 ≤ κ0 * (A + ℓ) := by
    have hsq : √(κ0 * A) ≤ √(p * G) := Real.sqrt_le_sqrt hκA
    have hκℓ : κmin * w / C ≤ κ0 * ℓ := by
      simp only [ℓ]
      rw [mul_div_assoc']
      have hc0C : |c0| ≤ C := (H1 k0).2.2
      have h1 : κmin * w ≤ κ0 * w := mul_le_mul_of_nonneg_right (H1 k0).1 hw.le
      calc κmin * w / C ≤ κ0 * w / C := div_le_div_of_nonneg_right h1 hC.le
        _ ≤ κ0 * w / |c0| := div_le_div_of_nonneg_left (by positivity) hc0a hc0C
    have hs0 : 0 ≤ √(κ0 * A) := sqrt_nonneg _
    have e : (√(κ0 * A) + 1) ^ 2 = κ0 * A + (2 * √(κ0 * A) + 1) := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg hκ0.le hA)]; ring
    rw [e, mul_add]
    have : 2 * √(κ0 * A) + 1 ≤ κ0 * ℓ := by linarith
    linarith
  -- Chebyshev
  have hcheb : V4 * (∑ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k)) ^ 2) / w ^ 2 +
      V4 * (∑ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2) / w ^ 2 ≤ 1 / 2 := by
    have hV4 : 0 ≤ V4 := variance_nonneg _ _
    have hs1 : ∑ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k)) ^ 2 ≤ p * (C / κmin) ^ 2 := by
      have : ∀ k, (if k = k0 then 0 else c k / (1 + 2 * t * c k)) ^ 2 ≤ (C / κmin) ^ 2 := fun k => by
        split_ifs
        · simp; positivity
        · rw [div_pow]
          have h1 : c k ^ 2 ≤ C ^ 2 := by
            have := (H1 k).2.2; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          have h2 : κmin ^ 2 ≤ (1 + 2 * t * c k) ^ 2 := pow_le_pow_left₀ hκmin.le (H1 k).1 2
          rw [div_pow]
          exact div_le_div₀ (sq_nonneg _) h1 (by positivity) h2
      calc _ ≤ ∑ _k : Fin p, (C / κmin) ^ 2 := Finset.sum_le_sum fun k _ => this k
        _ = _ := by simp
    have hs2 : ∑ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2 ≤ p * (1 / κmin) ^ 2 := by
      have : ∀ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) ^ 2 ≤ (1 / κmin) ^ 2 := fun k => by
        split_ifs
        · simp; positivity
        · exact pow_le_pow_left₀ (by have := hκ k; positivity)
            (one_div_le_one_div_of_le hκmin (H1 k).1) 2
      calc _ ≤ ∑ _k : Fin p, (1 / κmin) ^ 2 := Finset.sum_le_sum fun k _ => this k
        _ = _ := by simp
    have e1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hV4) (sq_nonneg w)
    have e2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hV4) (sq_nonneg w)
    linarith
  have hL := gauss_lower c t hκ k0 hw hA hℓ hwin hy hcheb
  -- the target event contains the event of `gauss_lower`
  set V := ∑ k, (if k = k0 then 0 else 1 / (1 + 2 * t * c k))
  have hV : (p - 1) / κmax ≤ V := by
    have : ∀ k, (if k = k0 then (0 : ℝ) else 1 / κmax) ≤ (if k = k0 then 0 else 1 / (1 + 2 * t * c k)) :=
      fun k => by
        split_ifs
        · exact le_rfl
        · exact one_div_le_one_div_of_le (hκ k) (H1 k).2.1
    calc (p - 1) / κmax = ∑ k, (if k = k0 then (0 : ℝ) else 1 / κmax) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.cast_sub (by omega)]
          ring
      _ ≤ V := Finset.sum_le_sum fun k _ => this k
  have hsub : {z : Fin p → ℝ | |∑ k, c k * z k ^ 2| ≤ 3 * w ∧ V - w ≤ ∑ k, z k ^ 2} ⊆
      {z | (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) ∈ Icc (r - ε) (r + ε)} := by
    intro z ⟨h1, h2⟩
    have hpos : 0 < ∑ k, z k ^ 2 := by linarith
    have e : (∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) - r = (∑ k, c k * z k ^ 2) / (∑ k, z k ^ 2) := by
      field_simp
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp only [c]; ring
    have h3 : |∑ k, c k * z k ^ 2| ≤ ε * ∑ k, z k ^ 2 := by
      calc |∑ k, c k * z k ^ 2| ≤ 3 * w := h1
        _ ≤ ε * ((p - 1) / κmax - w) := H8
        _ ≤ ε * (V - w) := by have := hε.le; nlinarith
        _ ≤ ε * ∑ k, z k ^ 2 := by nlinarith
    have h4 : |(∑ k, d k * z k ^ 2) / (∑ k, z k ^ 2) - r| ≤ ε := by
      rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact h3
    rw [abs_le] at h4
    exact ⟨by linarith, by linarith⟩
  refine le_trans ?_ (hL.trans (measureReal_mono hsub))
  -- the exponent
  have hsumL : (1 / 2) * ∑ k, log (1 + 2 * t * c k) ≤ p * (L + ε / 4) := by
    have : (p : ℝ) * ((1 / 2) * ((p : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (d k - r)))) =
        (1 / 2) * ∑ k, log (1 + 2 * t * c k) := by
      simp only [c]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left H2 (by positivity)
  have hsq2 : (√(κ0 * A) + 1) ^ 2 / 2 ≤ p * G + 1 := by
    have hs0 : 0 ≤ √(κ0 * A) := sqrt_nonneg _
    have e : (√(κ0 * A)) ^ 2 = κ0 * A := Real.sq_sqrt (mul_nonneg hκ0.le hA)
    nlinarith [sq_nonneg (√(κ0 * A) - 1)]
  have hconst : (1 / 2) * (√(2 * π))⁻¹ = exp (-log (2 * √(2 * π))) := by
    rw [exp_neg, exp_log (by positivity)]; field_simp
  have h3w : 3 * |t| * w ≤ p * (ε / 4) := by
    simp only [w]; have := mul_le_mul_of_nonneg_right H3 (by positivity : (0 : ℝ) ≤ p); nlinarith
  calc exp (-(p * (L + G + ε)))
      ≤ exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k) + -(3 * |t| * w) + -((√(κ0 * A) + 1) ^ 2 / 2) +
          -log (2 * √(2 * π))) := by
        refine exp_le_exp.2 ?_
        nlinarith
    _ = exp (-(1 / 2) * ∑ k, log (1 + 2 * t * c k)) * exp (-(3 * |t| * w)) *
          ((√(2 * π))⁻¹ * exp (-(√(κ0 * A) + 1) ^ 2 / 2)) * (1 / 2) := by
        rw [exp_add, exp_add, exp_add, ← hconst, neg_div]; ring


end Tilt

/-! ### `lem:qradial` (b): the probabilistic core -/

section QLower

open GaussianComparison.Gauss

/-- `L_r(t) = ½ ∫ log(1 + 2t(w − r)) dμ'`. -/
def Lt (α r t : ℝ) : ℝ := (1 / 2) * ∫ w, log (1 + 2 * t * (w - r)) ∂(mpLaw' α)

/-- `m_r(t) = ∫ (w − r)/(1 + 2t(w − r)) dμ'`. -/
def mt (α r t : ℝ) : ℝ := ∫ w, (w - r) / (1 + 2 * t * (w - r)) ∂(mpLaw' α)

lemma mpLaw'_Ioo_pos {α x y : ℝ} (hα : 1 < α) (hxy : x < y) (hx : wm α ≤ x) (hy : y ≤ wp α) :
    0 < mpLaw' α (Ioo x y) := by
  have hα0 : 0 < α := by linarith
  rw [mpLaw', withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff (measurable_mpDens hα0).ennreal_ofReal]
  have hsub : Ioo x y ⊆ Function.support (fun w => ENNReal.ofReal (mpDens α w)) ∩ Ioo x y := by
    intro w hw
    refine ⟨?_, hw⟩
    have hw' : wm α < w ∧ w < wp α := ⟨lt_of_le_of_lt hx hw.1, lt_of_lt_of_le hw.2 hy⟩
    have hw0 : 0 < w := lt_trans (wm_pos hα) hw'.1
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, mpDens, if_pos hw']
    apply div_pos (mul_pos hα0 (Real.sqrt_pos.2 (mul_pos (by linarith [hw'.2]) (by linarith [hw'.1]))))
    positivity
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]; simp [hxy]

/-- The distribution function of `μ'` increases strictly across every point of `[w'₋, w'₊]`. -/
lemma PhiM_gap {α e δ : ℝ} (hα : 1 < α) (he : e ∈ Icc (wm α) (wp α)) (hδ : 0 < δ) :
    PhiM α (e - δ) < PhiM α (e + δ) := by
  haveI := isProbabilityMeasure_mpLaw' hα
  have hwl : wm α < wp α := lt_trans (wm_lt_one hα) (one_lt_wp hα)
  set x := max (e - δ) (wm α)
  set y := min (e + δ) (wp α)
  have hxy : x < y := by
    have h1 := he.1; have h2 := he.2
    simp only [x, y, max_lt_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, hwl⟩
  have hpos := mpLaw'_Ioo_pos hα hxy (le_max_right _ _) (min_le_right _ _)
  have hdisj : Disjoint (Iic (e - δ)) (Ioo x y) := Set.disjoint_left.2 fun w h1 h2 => by
    have : x < w := h2.1; have : e - δ ≤ x := le_max_left _ _; have : w ≤ e - δ := h1; linarith
  have hsub : Iic (e - δ) ∪ Ioo x y ⊆ Iic (e + δ) := by
    intro w hw
    rcases hw with hw | hw
    · exact le_trans (show w ≤ e - δ from hw) (by linarith)
    · exact le_trans hw.2.le (min_le_left _ _)
  have h1 := measureReal_union (μ := mpLaw' α) hdisj measurableSet_Ioo
  have h2 := measureReal_mono (μ := mpLaw' α) hsub
  have h3 : 0 < (mpLaw' α).real (Ioo x y) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [PhiM, PhiM]
  linarith

/-- **An eigenvalue near every point of the support**: with probability `→ 1` some eigenvalue of `W'` lies in
`(e − δ, e + δ]`. -/
theorem exists_eig_near {α : ℝ} (hα : 1 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {e δ : ℝ}
    (he : e ∈ Icc (wm α) (wp α)) (hδ : 0 < δ) (hδe : δ ≤ e) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | ¬ ∃ k, |dW α X k - e| ≤ δ} := by
  have hα0 : 0 < α := by linarith
  have hgap := PhiM_gap hα he hδ
  set η := (PhiM α (e + δ) - PhiM α (e - δ)) / 3
  have hη : 0 < η := by simp only [η]; linarith
  have hU := cnt_upper hα hs (lam := e - δ) (by linarith) hη
  have hL := cnt_lower hα hs (lam := e + δ) (by linarith [wm_pos hα, he.1]) hη
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono ?_) (probTo0_union hU hL)
  intro X hX
  by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_le] at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hp0 : 0 < p j := (hs.pos j).2
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  have hlt : cntX X (α * (e - δ)) < cntX X (α * (e + δ)) := by
    have : (cntX X (α * (e - δ)) : ℝ) / p j < cntX X (α * (e + δ)) / p j := by simp only [η] at h1 h2; linarith
    rw [div_lt_div_iff_of_pos_right hpR] at this
    exact_mod_cast this
  rw [cntX_eq, cntX_eq] at hlt
  obtain ⟨k, hk1, hk2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk1 hk2
  apply hX
  refine ⟨k, abs_le.2 ⟨?_, ?_⟩⟩
  · have : α * (e - δ) / α < Ridge.eig X k / α := div_lt_div_of_pos_right hk2 hα0
    rw [mul_div_cancel_left₀ _ hα0.ne'] at this
    simp only [dW]; linarith
  · have : Ridge.eig X k / α ≤ α * (e + δ) / α := div_le_div_of_nonneg_right hk1 hα0.le
    rw [mul_div_cancel_left₀ _ hα0.ne'] at this
    simp only [dW]; linarith

lemma ev_ge_of_tend {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (B : ℝ) : ∀ᶠ j in atTop, B ≤ (p j : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp hp).eventually_ge_atTop B

lemma sqrt_lin_le {P G K : ℝ} (hK : 0 < K) (hG : 0 ≤ G) (hP : ((2 * √G + 1) / K) ^ 2 + 1 ≤ P) :
    2 * √(P * G) + 1 ≤ K * P := by
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  have hs1 : 1 ≤ √P := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((2 * √G + 1) / K)])
  have hs2 : (2 * √G + 1) / K ≤ √P := by
    rw [show (2 * √G + 1) / K = √(((2 * √G + 1) / K) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsP : √P * √P = P := Real.mul_self_sqrt hP0
  rw [Real.sqrt_mul hP0]
  have h1 : 2 * √G + 1 ≤ K * √P := by have := (div_le_iff₀ hK).1 hs2; linarith
  have hsG : 0 ≤ √G := Real.sqrt_nonneg _
  nlinarith

lemma contAt_ratio (t r : ℝ) {e : ℝ} (her : e ≠ r) :
    ContinuousAt (fun d : ℝ => (1 + 2 * t * (d - r)) / |d - r|) e := by
  have h1 : Continuous fun d : ℝ => 1 + 2 * t * (d - r) := by fun_prop
  have h2 : Continuous fun d : ℝ => |d - r| := by fun_prop
  exact h1.continuousAt.div h2.continuousAt (abs_pos.2 (sub_ne_zero.2 her)).ne'

lemma meas_tiltφ (t r : ℝ) : Measurable fun w : ℝ => (w - r) / (1 + 2 * t * (w - r)) := by fun_prop

lemma contOn_tiltφ {t r : ℝ} {S : Set ℝ} (h : ∀ w ∈ S, 0 < 1 + 2 * t * (w - r)) :
    ContinuousOn (fun w : ℝ => (w - r) / (1 + 2 * t * (w - r))) S := by
  have h1 : Continuous fun w : ℝ => w - r := by fun_prop
  have h2 : Continuous fun w : ℝ => 1 + 2 * t * (w - r) := by fun_prop
  exact h1.continuousOn.div h2.continuousOn fun w hw => (h w hw).ne'

set_option maxHeartbeats 4000000 in
/-- **`lem:qradial` (b), the core.** Fix `t` with `1 + 2t(w − r) > 0` on `[w'₋, w'₊]`, and a point `e` of the
support, `e ≠ r`, on the side of `r` opposite to the sign of `m_r(t)`. Then with probability `→ 1`,
`P(|uᵀW'u − r| ≤ ε | X) ≥ exp(−p(L_r(t) + κ(e)|m_r(t)|/|e − r| + 2ε))`, `κ(e) = 1 + 2t(e − r)`. -/
theorem qradial_b_core {α r t e ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p)
    (hpos : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r)) (he : e ∈ Icc (wm α) (wp α)) (her : e ≠ r)
    (hsign : (e < r ∧ 0 ≤ mt α r t) ∨ (r < e ∧ mt α r t ≤ 0)) (hε : 0 < ε) (hr0 : 0 < r) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      exp (-(p j) * (Lt α r t + (1 + 2 * t * (e - r)) * |mt α r t| / |e - r| + 2 * ε)) ≤
        (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Icc (r - ε) (r + ε)}} := by
  have hα0 : 0 < α := by linarith
  have hwm0 := wm_pos hα
  have hwl : wm α < wp α := lt_trans (wm_lt_one hα) (one_lt_wp hα)
  set m := mt α r t
  set κe := 1 + 2 * t * (e - r)
  have hκe : 0 < κe := hpos e he
  have her' : 0 < |e - r| := abs_pos.2 (sub_ne_zero.2 her)
  set g0 := κe * |m| / |e - r|
  have hg0 : 0 ≤ g0 := by positivity
  -- constants
  set κs := min (1 + 2 * t * (wm α - r)) (1 + 2 * t * (wp α - r))
  have hκs : 0 < κs := lt_min (hpos _ ⟨le_rfl, hwl.le⟩) (hpos _ ⟨hwl.le, le_rfl⟩)
  set δ0 := min (wm α / 2) (κs / (4 * |t| + 1))
  have hδ0 : 0 < δ0 := lt_min (by positivity) (by positivity)
  have hδ0w : δ0 ≤ wm α / 2 := min_le_left _ _
  have hδ0κ : 2 * |t| * δ0 ≤ κs / 2 := by
    have h := min_le_right (wm α / 2) (κs / (4 * |t| + 1))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg t]
  set a := wm α - δ0
  set b := wp α + δ0
  have ha0 : 0 < a := by simp only [a]; linarith
  set κmin := κs / 2
  have hκmin : 0 < κmin := by positivity
  set C := b + r
  have hC : 0 < C := by simp only [C, b]; linarith
  set κmax := 1 + 2 * |t| * C
  have hab : ∀ w ∈ Icc a b, κmin ≤ 1 + 2 * t * (w - r) ∧ 1 + 2 * t * (w - r) ≤ κmax ∧ |w - r| ≤ C := by
    intro w hw
    have hw1 : wm α - δ0 ≤ w := hw.1
    have hw2 : w ≤ wp α + δ0 := hw.2
    have hk1 : κs ≤ 1 + 2 * t * (wm α - r) := min_le_left _ _
    have hk2 : κs ≤ 1 + 2 * t * (wp α - r) := min_le_right _ _
    have hwr : |w - r| ≤ C := by
      rw [abs_le]; constructor <;> simp only [C, b] <;> linarith
    refine ⟨?_, ?_, hwr⟩
    · rcases le_total 0 t with ht | ht
      · have : 1 + 2 * t * (w - r) ≥ 1 + 2 * t * (wm α - r) - 2 * t * δ0 := by nlinarith
        rw [abs_of_nonneg ht] at hδ0κ
        have e : κmin = κs / 2 := rfl
        linarith
      · have : 1 + 2 * t * (w - r) ≥ 1 + 2 * t * (wp α - r) + 2 * t * δ0 := by nlinarith
        rw [abs_of_nonpos ht] at hδ0κ
        have e : κmin = κs / 2 := rfl
        linarith
    · have := le_abs_self (2 * t * (w - r))
      rw [abs_mul, abs_mul, abs_two] at this
      have h2 : |t| * |w - r| ≤ |t| * C := mul_le_mul_of_nonneg_left hwr (abs_nonneg t)
      simp only [κmax]; nlinarith
  have hpab : ∀ w ∈ Icc a b, 0 < 1 + 2 * t * (w - r) := fun w hw => lt_of_lt_of_le hκmin (hab w hw).1
  have haw : a < wm α := by simp only [a]; linarith
  have hbw : wp α < b := by simp only [b]; linarith
  have hκmax : 1 ≤ κmax := by
    have := mul_nonneg (mul_nonneg zero_le_two (abs_nonneg t)) hC.le
    simp only [κmax]; linarith
  -- the window parameter `η`
  set η := min (ε / (12 * |t| + 1)) (ε / (2 * κmax * (3 + ε)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hH3 : 3 * |t| * η ≤ ε / 4 := by
    have h := min_le_left (ε / (12 * |t| + 1)) (ε / (2 * κmax * (3 + ε)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg t]
  have hηκ : η * (3 + ε) ≤ ε / (2 * κmax) := by
    have h := min_le_right (ε / (12 * |t| + 1)) (ε / (2 * κmax * (3 + ε)))
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]; linarith
  -- continuity of `κ(d)/|d − r|` at `e`
  set R := κe / |e - r|
  set τ' := min 1 (ε / (8 * (|m| + 1)))
  have hτ' : 0 < τ' := lt_min one_pos (by positivity)
  have hcont : ContinuousAt (fun d : ℝ => (1 + 2 * t * (d - r)) / |d - r|) e := contAt_ratio t r her
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.1 hcont τ' hτ'
  set δ := min (min (δ1 / 2) (|e - r| / 2)) (wm α / 2)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδe : δ ≤ e := le_trans (min_le_right _ _) (by linarith [he.1])
  have hnear : ∀ d, |d - e| ≤ δ → (1 + 2 * t * (d - r)) / |d - r| ≤ R + τ' ∧ (d - r) * (e - r) > 0 := by
    intro d hd
    have hd1 : |d - e| < δ1 := lt_of_le_of_lt hd (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      (by linarith))
    have hd2 : |d - e| < |e - r| := lt_of_le_of_lt hd (lt_of_le_of_lt (le_trans (min_le_left _ _)
      (min_le_right _ _)) (by linarith))
    refine ⟨?_, ?_⟩
    · have := hδ1' (x := d) (by rw [Real.dist_eq]; exact hd1)
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).2
      simp only [R, κe]; linarith
    · rcases lt_or_gt_of_ne her with h | h
      · rw [abs_of_neg (by linarith : e - r < 0)] at hd2
        have := (abs_lt.1 hd2).2
        nlinarith
      · rw [abs_of_pos (by linarith : 0 < e - r)] at hd2
        have := (abs_lt.1 hd2).1
        nlinarith
  -- empirical tilted mean
  set τ := min (min (η / 2) 1) (ε / (8 * (R + 1)))
  have hτ : 0 < τ := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hRpos : 0 ≤ R := by positivity
  have hφm : Measurable fun w : ℝ => (w - r) / (1 + 2 * t * (w - r)) := meas_tiltφ t r
  have hφc : ContinuousOn (fun w : ℝ => (w - r) / (1 + 2 * t * (w - r))) (Icc a b) := contOn_tiltφ hpab
  have hB1 := logstat_conv hα hs (ε := ε / 2) (by positivity) ha0 haw hbw hpab
  have hB2 := emp_conv hα hs ha0 haw hbw hφm hφc hτ
  have hB3 := exists_eig_near hα hs he hδ hδe
  have hB := probTo0_union (probTo0_union hB1 hB2) hB3
  -- deterministic size conditions
  have hpt := hs.tend
  set G := g0 + ε / 2
  have hG : 0 ≤ G := by positivity
  have hev : ∀ᶠ j in atTop, 2 ≤ (p j : ℝ) ∧ 2 * C / (κmin * η) ≤ (p j : ℝ) ∧
      ((2 * √G + 1) / (κmin * η / C)) ^ 2 + 1 ≤ (p j : ℝ) ∧
      (V4 * (C / κmin) ^ 2 + V4 * (1 / κmin) ^ 2) / η ^ 2 * 2 ≤ (p j : ℝ) ∧
      4 * (log (2 * √(2 * π)) + 1) / ε ≤ (p j : ℝ) ∧ 4 * ((R + 1) * (C / κmin)) / ε ≤ (p j : ℝ) := by
    filter_upwards [ev_ge_of_tend hpt 2, ev_ge_of_tend hpt _, ev_ge_of_tend hpt _, ev_ge_of_tend hpt _,
      ev_ge_of_tend hpt _, ev_ge_of_tend hpt _] with j h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  refine probTo1_of_compl (hev.mono fun j hj X hX => ?_) hB
  obtain ⟨hp2, hpC, hpS, hpV, hp9, hpR1⟩ := hj
  by_contra hX'
  simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_not, not_le] at hX'
  obtain ⟨⟨⟨hin, hlog⟩, hemp⟩, ⟨k0, hk0⟩⟩ := hX'
  apply hX
  have hp0 : 0 < p j := (hs.pos j).2
  have hp2' : 2 ≤ p j := by exact_mod_cast hp2
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp0
  show exp (-(p j) * (Lt α r t + κe * |m| / |e - r| + 2 * ε)) ≤
    (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Icc (r - ε) (r + ε)}
  rw [qprob_eq_gauss hp0 α X measurableSet_Icc]
  set d := dW α X
  have H1 : ∀ k, κmin ≤ 1 + 2 * t * (d k - r) ∧ 1 + 2 * t * (d k - r) ≤ κmax ∧ |d k - r| ≤ C :=
    fun k => hab _ (hin k)
  -- the sums
  set F := ∑ k, (d k - r) / (1 + 2 * t * (d k - r))
  set M := ∑ k, (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))
  have hMF : M = F - (d k0 - r) / (1 + 2 * t * (d k0 - r)) := by
    have h : F = ∑ k, ((if k = k0 then (d k - r) / (1 + 2 * t * (d k - r)) else 0) +
        (if k = k0 then 0 else (d k - r) / (1 + 2 * t * (d k - r)))) :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k0, if_pos (Finset.mem_univ _)] at h
    linarith
  have hk0b : |(d k0 - r) / (1 + 2 * t * (d k0 - r))| ≤ C / κmin := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hκmin (H1 k0).1)]
    exact div_le_div₀ hC.le (H1 k0).2.2 hκmin (H1 k0).1
  have hFm : |F - p j * m| ≤ p j * τ := by
    have h : |(p j : ℝ)⁻¹ * F - m| ≤ τ := not_lt.1 hemp
    have e1 : F - p j * m = p j * ((p j : ℝ)⁻¹ * F - m) := by field_simp
    rw [e1, abs_mul, abs_of_pos hpR]
    exact mul_le_mul_of_nonneg_left h hpR.le
  have hMm : |M - p j * m| ≤ p j * τ + C / κmin := by
    rw [hMF]
    calc |F - (d k0 - r) / (1 + 2 * t * (d k0 - r)) - p j * m|
        = |(F - p j * m) - (d k0 - r) / (1 + 2 * t * (d k0 - r))| := by ring_nf
      _ ≤ |F - p j * m| + |(d k0 - r) / (1 + 2 * t * (d k0 - r))| := abs_sub _ _
      _ ≤ _ := add_le_add hFm hk0b
  have hτη : τ ≤ η / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hτ1 : τ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτR : τ * (R + 1) ≤ ε / 8 := by
    have h := min_le_right (min (η / 2) 1) (ε / (8 * (R + 1)))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hCη : C / κmin ≤ p j * η / 2 := by
    rw [div_le_iff₀ (by positivity)] at hpC
    rw [div_le_iff₀ hκmin]; nlinarith
  obtain ⟨hnR, hnsgn⟩ := hnear (d k0) hk0
  have hdr : d k0 - r ≠ 0 := fun h => by rw [h, zero_mul] at hnsgn; exact lt_irrefl _ hnsgn
  -- H4
  have H4 : (d k0 - r < 0 ∧ -(η * p j) ≤ M) ∨ (0 < d k0 - r ∧ M ≤ η * p j) := by
    have := abs_le.1 hMm
    rcases hsign with ⟨her2, hm⟩ | ⟨her2, hm⟩
    · left
      refine ⟨by nlinarith, ?_⟩
      have : 0 ≤ p j * m := mul_nonneg hpR.le hm
      nlinarith
    · right
      refine ⟨by nlinarith, ?_⟩
      have : p j * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpR.le hm
      nlinarith
  -- H5
  have H5 : (1 + 2 * t * (d k0 - r)) * |M| / |d k0 - r| ≤ p j * G := by
    have hMb : |M| ≤ p j * (|m| + τ) + C / κmin := by
      have := abs_sub_abs_le_abs_sub M (p j * m)
      rw [abs_mul, abs_of_pos hpR] at this; nlinarith
    have hκd : 0 < 1 + 2 * t * (d k0 - r) := lt_of_lt_of_le hκmin (H1 k0).1
    have hRτ : 0 ≤ R + τ' := by positivity
    calc (1 + 2 * t * (d k0 - r)) * |M| / |d k0 - r| = (1 + 2 * t * (d k0 - r)) / |d k0 - r| * |M| := by ring
      _ ≤ (R + τ') * (p j * (|m| + τ) + C / κmin) :=
          mul_le_mul hnR hMb (abs_nonneg _) hRτ
      _ ≤ p j * G := by
          have hτ'1 : τ' ≤ 1 := min_le_left _ _
          have hτ'm : τ' * (|m| + 1) ≤ ε / 8 := by
            have h := min_le_right 1 (ε / (8 * (|m| + 1)))
            rw [le_div_iff₀ (by positivity)] at h; linarith
          have hg : R * |m| = g0 := by simp only [R, g0]; ring
          have e1 : (R + τ') * (p j * (|m| + τ) + C / κmin) = p j * (R * |m|) + p j * (R * τ + τ' * (|m| + τ)) +
              (R + τ') * (C / κmin) := by ring
          have e2 : R * τ + τ' * (|m| + τ) ≤ ε / 4 := by
            have : τ' * (|m| + τ) ≤ τ' * (|m| + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ'.le
            nlinarith
          have e3 : (R + τ') * (C / κmin) ≤ p j * (ε / 4) := by
            have : (R + τ') * (C / κmin) ≤ (R + 1) * (C / κmin) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            rw [div_le_iff₀ hε] at hpR1; nlinarith
          rw [e1, hg]; simp only [G]
          have := mul_le_mul_of_nonneg_left e2 hpR.le
          nlinarith
  -- H2
  have H2 : (1 / 2) * ((p j : ℝ)⁻¹ * ∑ k, log (1 + 2 * t * (d k - r))) ≤ Lt α r t + ε / 4 := by
    have := (abs_le.1 hlog).2
    simp only [Lt]; linarith
  -- H6, H7, H8, H8', H9
  have H6 : 2 * √(p j * G) + 1 ≤ κmin * (η * p j) / C := by
    have h := sqrt_lin_le (P := p j) (by positivity : 0 < κmin * η / C) hG hpS
    have e : κmin * η / C * p j = κmin * (η * p j) / C := by ring
    linarith
  have H7 : V4 * (p j * (C / κmin) ^ 2) / (η * p j) ^ 2 + V4 * (p j * (1 / κmin) ^ 2) / (η * p j) ^ 2 ≤ 1 / 2 := by
    have hV4 : 0 ≤ V4 := ProbabilityTheory.variance_nonneg _ _
    have e : V4 * (p j * (C / κmin) ^ 2) / (η * p j) ^ 2 + V4 * (p j * (1 / κmin) ^ 2) / (η * p j) ^ 2 =
        (V4 * (C / κmin) ^ 2 + V4 * (1 / κmin) ^ 2) / η ^ 2 / p j := by field_simp
    rw [e, div_le_iff₀ hpR]; linarith
  have H8 : 3 * (η * p j) ≤ ε * ((p j - 1) / κmax - η * p j) := by
    have h1 : (p j : ℝ) ≤ 2 * (p j - 1) := by linarith
    have h2 : ε * (p j / (2 * κmax)) ≤ ε * ((p j - 1) / κmax) := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ κmax)
      linarith
    have h3 : η * (3 + ε) * p j ≤ ε / (2 * κmax) * p j := mul_le_mul_of_nonneg_right hηκ hpR.le
    have e : ε * (p j / (2 * κmax)) = ε / (2 * κmax) * p j := by ring
    have e2 : η * (3 + ε) * p j = 3 * (η * p j) + ε * (η * p j) := by ring
    have e3 : ε * ((p j - 1) / κmax - η * p j) = ε * ((p j - 1) / κmax) - ε * (η * p j) := by ring
    linarith
  have H8' : η * p j < (p j - 1) / κmax := by
    have hk2 : 0 < 2 * κmax := by positivity
    have h0 : η * (3 + ε) * (2 * κmax) ≤ ε := (le_div_iff₀ hk2).1 hηκ
    have h1 : η * (2 * κmax) < 1 := by
      by_contra hc; push Not at hc
      have : 1 * (3 + ε) ≤ η * (2 * κmax) * (3 + ε) := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : η * (2 * κmax) * (3 + ε) = η * (3 + ε) * (2 * κmax) := by ring
      linarith
    rw [lt_div_iff₀ (by positivity)]
    have h2 : η * (2 * κmax) * p j < 1 * p j := mul_lt_mul_of_pos_right h1 hpR
    have e : η * p j * κmax = (η * (2 * κmax) * p j) / 2 := by ring
    linarith
  have H9 : log (2 * √(2 * π)) + 1 ≤ p j * ε / 4 := by
    rw [div_le_iff₀ hε] at hp9; linarith
  have hfin := qlower_finite hp2' d k0 hε hη hκmin hC H1 H2 hH3 H4 H5 hG H6 H7 H8 H8' H9
  refine le_trans (exp_le_exp.2 ?_) hfin
  have : Lt α r t + G + ε ≤ Lt α r t + κe * |m| / |e - r| + 2 * ε := by simp only [G, g0]; linarith
  have := mul_le_mul_of_nonneg_left this hpR.le
  linarith

end QLower

/-! ### `lem:qradial` (b): the choice of the tilt -/

section QChoice

lemma probTo1_mono' {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (μ j)] {E F : ∀ j, Set (Ω j)} (hEF : ∀ j, E j ⊆ F j) (hE : ProbTo1 μ E) :
    ProbTo1 μ F := by
  unfold ProbTo1 at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hE tendsto_const_nhds
    (fun j => measureReal_mono (hEF j)) fun j => measureReal_le_one

lemma aff_min_le {x0 x x1 c d : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) : min (c + d * x0) (c + d * x1) ≤ c + d * x := by
  rcases le_total 0 d with hd | hd
  · exact le_trans (min_le_left _ _) (by nlinarith)
  · exact le_trans (min_le_right _ _) (by nlinarith)

/-- A uniform lower bound for `1 + 2t(w − r)` on a rectangle, from its four corners. -/
lemma rect_pos {r t0 t1 : ℝ} {wl wu : ℝ} (h0 : ∀ w ∈ Icc wl wu, 0 < 1 + 2 * t0 * (w - r))
    (h1 : ∀ w ∈ Icc wl wu, 0 < 1 + 2 * t1 * (w - r)) (hw : wl ≤ wu) :
    ∃ κ > 0, ∀ t ∈ Icc t0 t1, ∀ w ∈ Icc wl wu, κ ≤ 1 + 2 * t * (w - r) := by
  refine ⟨min (min (1 + 2 * t0 * (wl - r)) (1 + 2 * t0 * (wu - r)))
    (min (1 + 2 * t1 * (wl - r)) (1 + 2 * t1 * (wu - r))),
    lt_min (lt_min (h0 _ ⟨le_rfl, hw⟩) (h0 _ ⟨hw, le_rfl⟩)) (lt_min (h1 _ ⟨le_rfl, hw⟩) (h1 _ ⟨hw, le_rfl⟩)), ?_⟩
  intro t ht w hw'
  have e : ∀ s : ℝ, 1 + 2 * s * (w - r) = 1 + (2 * (w - r)) * s := fun s => by ring
  have hA := aff_min_le (c := 1) (d := 2 * (w - r)) ht.1 ht.2
  rw [← e, ← e, ← e] at hA
  have e' : ∀ s v : ℝ, 1 + 2 * s * (v - r) = (1 - 2 * s * r) + (2 * s) * v := fun s v => by ring
  have hB0 := aff_min_le (c := 1 - 2 * t0 * r) (d := 2 * t0) hw'.1 hw'.2
  have hB1 := aff_min_le (c := 1 - 2 * t1 * r) (d := 2 * t1) hw'.1 hw'.2
  rw [← e', ← e', ← e'] at hB0 hB1
  refine le_trans ?_ hA
  exact le_min (le_trans (min_le_left _ _) hB0) (le_trans (min_le_right _ _) hB1)

lemma mt_contOn {α r t0 t1 : ℝ} (hα : 1 < α) (h0 : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t0 * (w - r))
    (h1 : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t1 * (w - r)) :
    ContinuousOn (mt α r) (Icc t0 t1) := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  have hwl : wm α ≤ wp α := (lt_trans (wm_lt_one hα) (one_lt_wp hα)).le
  obtain ⟨κ, hκ, hκle⟩ := rect_pos h0 h1 hwl
  unfold mt
  refine continuousOn_of_dominated (bound := fun _ => (|wp α| + |r| + |wm α|) / κ) ?_ ?_ (integrable_const _) ?_
  · intro t _; exact (meas_tiltφ t r).aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
    have hk := hκle t ht w ⟨hw.1.le, hw.2.le⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hκ hk)]
    have hn : |w - r| ≤ |wp α| + |r| + |wm α| := by
      rw [abs_le]; constructor
      · have := neg_abs_le (wm α); have := le_abs_self r; have := abs_nonneg (wp α); linarith [hw.1]
      · have := le_abs_self (wp α); have := neg_abs_le r; have := abs_nonneg (wm α); linarith [hw.2]
    exact div_le_div₀ (by positivity) hn hκ hk
  · filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
    have hc : ContinuousOn (fun t : ℝ => 1 + 2 * t * (w - r)) (Icc t0 t1) := by fun_prop
    exact continuousOn_const.div hc fun t ht => (lt_of_lt_of_le hκ (hκle t ht w ⟨hw.1.le, hw.2.le⟩)).ne'

lemma mt_zero {α r : ℝ} (hα : 1 < α) : mt α r 0 = 1 - r := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  unfold mt
  simp only [mul_zero, zero_mul, add_zero, div_one]
  have hs : ∫ w, (w - r) ∂(mpLaw' α) = ∫ w, w ∂(mpLaw' α) - ∫ _w, r ∂(mpLaw' α) :=
    integral_sub (integrable_mpLaw'_of_continuousOn hα0 continuousOn_id) (integrable_const r)
  rw [hs, integral_id_mpLaw' hα, integral_const, probReal_univ, one_smul]

lemma Tset_pos {α r t : ℝ} (hr : r ∈ Ioo (wm α) (wp α)) (ht : t ∈ Tset α r) :
    ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r) := by
  intro w hw
  unfold Tset at ht
  split_ifs at ht with h
  · have hrw : 0 < r - wm α := by linarith [hr.1]
    have h2 : 2 * t * (r - wm α) < 1 := by have := ht.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
    have := ht.1
    nlinarith [hw.1]
  · have hrw : 0 < wp α - r := by linarith [hr.2]
    have h2 : -(2 * t * (wp α - r)) < 1 := by
      have := ht.1; rw [neg_lt, lt_div_iff₀ (by positivity)] at this; linarith
    have := ht.2
    nlinarith [hw.2]

lemma Lt_le_Iq {α r t : ℝ} (hα : 1 < α) (hr : r ∈ Ioo (wm α) (wp α)) (ht : t ∈ Tset α r) :
    Lt α r t ≤ Iq α r := by
  have hrw : 0 < r - wm α := by linarith [hr.1]
  have hrw' : 0 < wp α - r := by linarith [hr.2]
  set B := |1 - r| * (1 / (2 * (r - wm α)) + 1 / (2 * (wp α - r)))
  have hbd : ∀ t' ∈ Tset α r, Lt α r t' ≤ B := by
    intro t' ht'
    have h1 := half_integral_log_le (a := wm α) (b := wp α) (t := t') hα le_rfl le_rfl (Tset_pos hr ht')
    refine le_trans h1 (le_trans (le_abs_self _) ?_)
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold Tset at ht'
    have p1 : 0 < 1 / (2 * (r - wm α)) := by positivity
    have p2 : 0 < 1 / (2 * (wp α - r)) := by positivity
    split_ifs at ht'
    · rw [abs_of_nonneg ht'.1]; linarith [ht'.2]
    · rw [abs_of_nonpos ht'.2]; linarith [ht'.1]
  unfold Iq
  exact le_csSup ⟨B, by rintro _ ⟨t', ht', rfl⟩; exact hbd t' ht'⟩ ⟨t, ht, rfl⟩

end QChoice

/-! ### `lem:qradial` (b) and the full lemma -/

section QFinal

lemma mt_le {α r t : ℝ} (hα : 1 < α) (ht : 0 ≤ t) (hrp : r < wp α)
    (hpos : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r)) : mt α r t ≤ wp α - r := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  unfold mt
  have hi := integrable_mpLaw'_of_continuousOn hα0 (contOn_tiltφ hpos)
  have h := integral_mono_ae hi (integrable_const (wp α - r)) (by
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
    have hk := hpos w ⟨hw.1.le, hw.2.le⟩
    rcases le_total (w - r) 0 with h | h
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg h hk.le) (by linarith)
    · have hk1 : 1 ≤ 1 + 2 * t * (w - r) := by nlinarith
      exact le_trans (div_le_self h hk1) (by linarith [hw.2]))
  rwa [integral_const, probReal_univ, one_smul] at h

lemma mt_ge {α r t : ℝ} (hα : 1 < α) (ht : t ≤ 0) (hrm : wm α < r)
    (hpos : ∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r)) : -(r - wm α) ≤ mt α r t := by
  have hα0 : 0 < α := by linarith
  haveI := isProbabilityMeasure_mpLaw' hα
  unfold mt
  have hi := integrable_mpLaw'_of_continuousOn hα0 (contOn_tiltφ hpos)
  have h := integral_mono_ae (integrable_const (-(r - wm α))) hi (by
    filter_upwards [ae_mem_Ioo_mpLaw' hα0] with w hw
    have hk := hpos w ⟨hw.1.le, hw.2.le⟩
    rcases le_total 0 (w - r) with h | h
    · exact le_trans (by linarith) (div_nonneg h hk.le)
    · have hk1 : 1 ≤ 1 + 2 * t * (w - r) := by nlinarith
      rw [le_div_iff₀ hk]
      nlinarith [hw.1])
  rwa [integral_const, probReal_univ, one_smul] at h

/-- **Choice of the tilt** for `lem:qradial` (b). -/
lemma exists_good_tilt {α r ε : ℝ} (hα : 1 < α) (hr : r ∈ Ioo (wm α) (wp α)) (hε : 0 < ε) :
    ∃ t e, (∀ w ∈ Icc (wm α) (wp α), 0 < 1 + 2 * t * (w - r)) ∧ e ∈ Icc (wm α) (wp α) ∧ e ≠ r ∧
      ((e < r ∧ 0 ≤ mt α r t) ∨ (r < e ∧ mt α r t ≤ 0)) ∧
      Lt α r t + (1 + 2 * t * (e - r)) * |mt α r t| / |e - r| ≤ Iq α r + ε := by
  have hwl : wm α < wp α := lt_trans hr.1 hr.2
  have hrw : 0 < r - wm α := by linarith [hr.1]
  have hrw' : 0 < wp α - r := by linarith [hr.2]
  have hwmI : wm α ∈ Icc (wm α) (wp α) := ⟨le_rfl, hwl.le⟩
  have hwpI : wp α ∈ Icc (wm α) (wp α) := ⟨hwl.le, le_rfl⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · have hT : Tset α r = Ico 0 (1 / (2 * (r - wm α))) := by rw [Tset, if_pos hr1]
    have hab : |wm α - r| = r - wm α := by rw [abs_sub_comm, abs_of_pos hrw]
    by_cases hB : ∀ t ∈ Tset α r, 0 < mt α r t
    · set s := min (1 / 2) (ε * (r - wm α) / (wp α - r))
      have hs : 0 < s := lt_min (by norm_num) (by positivity)
      have hs1 : s ≤ 1 / 2 := min_le_left _ _
      set t := 1 / (2 * (r - wm α)) * (1 - s)
      have htT : t ∈ Tset α r := by
        rw [hT]; refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
        have : 0 < 1 / (2 * (r - wm α)) := by positivity
        simp only [t]; nlinarith
      have hpos := Tset_pos hr htT
      have hm := hB t htT
      have hmle := mt_le hα (by rw [hT] at htT; exact htT.1) hr.2 hpos
      have hκ : 1 + 2 * t * (wm α - r) = s := by simp only [t]; field_simp; ring
      refine ⟨t, wm α, hpos, hwmI, hr.1.ne, Or.inl ⟨hr.1, hm.le⟩, ?_⟩
      rw [hκ, abs_of_pos hm, hab]
      have h1 := Lt_le_Iq hα hr htT
      have h2 : s * mt α r t / (r - wm α) ≤ ε := by
        rw [div_le_iff₀ hrw]
        have h3 : s * (wp α - r) ≤ ε * (r - wm α) := by
          have := min_le_right (1 / 2) (ε * (r - wm α) / (wp α - r))
          rwa [le_div_iff₀ hrw'] at this
        nlinarith
      linarith
    · push Not at hB
      obtain ⟨t1, ht1, hm1⟩ := hB
      have ht1' := ht1; rw [hT] at ht1'
      have h0T : (0 : ℝ) ∈ Tset α r := by rw [hT]; exact ⟨le_rfl, by positivity⟩
      have hc := mt_contOn hα (Tset_pos hr h0T) (Tset_pos hr ht1)
      have hm0 : 0 ≤ mt α r 0 := by rw [mt_zero hα]; linarith
      obtain ⟨θ, hθ, hθm⟩ := intermediate_value_Icc' ht1'.1 hc ⟨hm1, hm0⟩
      have hθT : θ ∈ Tset α r := by rw [hT]; exact ⟨hθ.1, lt_of_le_of_lt hθ.2 ht1'.2⟩
      refine ⟨θ, wm α, Tset_pos hr hθT, hwmI, hr.1.ne, Or.inl ⟨hr.1, hθm.ge⟩, ?_⟩
      rw [hθm, abs_zero, mul_zero, zero_div, add_zero]
      linarith [Lt_le_Iq hα hr hθT]
  · have hT : Tset α r = Ioc (-(1 / (2 * (wp α - r)))) 0 := by rw [Tset, if_neg (not_le.2 hr1)]
    have hab : |wp α - r| = wp α - r := abs_of_pos hrw'
    by_cases hB : ∀ t ∈ Tset α r, mt α r t < 0
    · set s := min (1 / 2) (ε * (wp α - r) / (r - wm α))
      have hs : 0 < s := lt_min (by norm_num) (by positivity)
      have hs1 : s ≤ 1 / 2 := min_le_left _ _
      set t := -(1 / (2 * (wp α - r)) * (1 - s))
      have htT : t ∈ Tset α r := by
        rw [hT]
        have : 0 < 1 / (2 * (wp α - r)) := by positivity
        refine ⟨?_, ?_⟩ <;> simp only [t] <;> nlinarith
      have hpos := Tset_pos hr htT
      have hm := hB t htT
      have hmge := mt_ge hα (by rw [hT] at htT; exact htT.2) hr.1 hpos
      have hκ : 1 + 2 * t * (wp α - r) = s := by simp only [t]; field_simp; ring
      refine ⟨t, wp α, hpos, hwpI, hr.2.ne', Or.inr ⟨hr.2, hm.le⟩, ?_⟩
      rw [hκ, abs_of_neg hm, hab]
      have h1 := Lt_le_Iq hα hr htT
      have h2 : s * (-mt α r t) / (wp α - r) ≤ ε := by
        rw [div_le_iff₀ hrw']
        have h3 : s * (r - wm α) ≤ ε * (wp α - r) := by
          have := min_le_right (1 / 2) (ε * (wp α - r) / (r - wm α))
          rwa [le_div_iff₀ hrw] at this
        nlinarith
      linarith
    · push Not at hB
      obtain ⟨t1, ht1, hm1⟩ := hB
      have ht1' := ht1; rw [hT] at ht1'
      have h0T : (0 : ℝ) ∈ Tset α r := by
        rw [hT]
        have : 0 < 1 / (2 * (wp α - r)) := by positivity
        exact ⟨by linarith, le_rfl⟩
      have hc := mt_contOn hα (Tset_pos hr ht1) (Tset_pos hr h0T)
      have hm0 : mt α r 0 ≤ 0 := by rw [mt_zero hα]; linarith
      obtain ⟨θ, hθ, hθm⟩ := intermediate_value_Icc' ht1'.2 hc ⟨hm0, hm1⟩
      have hθT : θ ∈ Tset α r := by rw [hT]; exact ⟨lt_of_lt_of_le ht1'.1 hθ.1, hθ.2⟩
      refine ⟨θ, wp α, Tset_pos hr hθT, hwpI, hr.2.ne', Or.inr ⟨hr.2, hθm.le⟩, ?_⟩
      rw [hθm, abs_zero, mul_zero, zero_div, add_zero]
      linarith [Lt_le_Iq hα hr hθT]

/-- **`lem:qradial` (b).** -/
theorem qradial_b {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ Ioo (wm α) (wp α))
    (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      exp (-(p j) * (Iq α r + ε)) ≤ (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Icc (r - ε) (r + ε)}} := by
  obtain ⟨t, e, hpos, he, her, hsign, hb⟩ := exists_good_tilt hα hr (ε := ε / 2) (by positivity)
  have hr0 : 0 < r := lt_trans (wm_pos hα) hr.1
  have hcore := qradial_b_core hα hs hpos he her hsign (ε := ε / 4) (by positivity) hr0
  refine probTo1_mono' (fun j X hX => ?_) hcore
  simp only [Set.mem_setOf_eq] at hX ⊢
  have hpR : (0 : ℝ) ≤ p j := by positivity
  haveI := isProbabilityMeasure_unitUnif (p j)
  refine le_trans (exp_le_exp.2 ?_) (le_trans hX (measureReal_mono (fun u hu => ?_) (measure_ne_top _ _)))
  · have := mul_le_mul_of_nonneg_left (show Lt α r t + (1 + 2 * t * (e - r)) * |mt α r t| / |e - r| + 2 * (ε / 4)
      ≤ Iq α r + ε by linarith) hpR
    linarith
  · simp only [Set.mem_setOf_eq, Set.mem_Icc] at hu ⊢
    constructor <;> linarith [hu.1, hu.2]


/-- **`lem:qradial`** (quenched radial large deviations, all regimes). For `u` uniform on the unit sphere,
independent of `X`, `r ∈ (w'₋, w'₊)` and `ε > 0`, with probability tending to one over `X`:
(a) `P(uᵀW'u ≤ r | X) ≤ e^{−p(I_q(r) − ε)}` if `r ≤ 1`, and `P(uᵀW'u ≥ r | X) ≤ e^{−p(I_q(r) − ε)}` if `r ≥ 1`;
(b) `P(|uᵀW'u − r| ≤ ε | X) ≥ e^{−p(I_q(r) + ε)}`. -/
theorem lem_qradial {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ Ioo (wm α) (wp α))
    (hε : 0 < ε) :
    let q := fun j (X : Matrix (Fin (n j)) (Fin (p j)) ℝ) (S : Set ℝ) =>
      (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ S}
    (r ≤ 1 → ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | q j X (Iic r) ≤ exp (-(p j) * (Iq α r - ε))}) ∧
    (1 ≤ r → ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | q j X (Ici r) ≤ exp (-(p j) * (Iq α r - ε))}) ∧
    ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | exp (-(p j) * (Iq α r + ε)) ≤ q j X (Icc (r - ε) (r + ε))} := by
  intro q
  exact ⟨fun h => qradial_a_low hα hs hr h hε, fun h => qradial_a_high hα hs hr h hε, qradial_b hα hs hr hε⟩

end QFinal

end GaussianComparison.Limit
