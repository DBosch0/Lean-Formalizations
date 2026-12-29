import GaussianComparison.Attention.ShortcutLogWindow

namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u w : E}

open Filter Topology
variable [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → E →ₗ[ℝ] E} {B : ℝ}

theorem trace_square_int (hm : ∀ a, Measurable fun ω => A ω a)
    (hb : ∀ ω a, ‖A ω a‖ ≤ B*‖a‖) (hn : ‖u‖ = 1) (hd : 0 < (finrank ℝ E : ℝ)) :
    Integrable (fun ω => (LinearMap.trace ℝ E (A ω)/finrank ℝ E - ⟪u,A ω u⟫_ℝ)^2) μ := by
  let b := stdOrthonormalBasis ℝ E
  apply (integrable_const ((B+B)^2)).mono'
  · apply Measurable.aestronglyMeasurable
    simp only [LinearMap.trace_eq_sum_inner _ b]
    fun_prop
  apply ae_of_all
  intro ω
  have hi (a : E) (ha : ‖a‖ = 1) : |⟪a,A ω a⟫_ℝ| ≤ B := by
    simpa only [ha,one_mul,mul_one] using (abs_real_inner_le_norm a (A ω a)).trans
      (mul_le_mul_of_nonneg_left (hb ω a) (norm_nonneg a))
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sub _ _).trans (add_le_add _ (hi u hn))
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,LinearMap.trace_eq_sum_inner _ b]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hi _ (b.orthonormal.1 i))).trans
  simp [mul_comm]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {C ε : ℝ}

theorem window_trace {u v : ∀ d, F d} (r : ℕ → ℝ) (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d)) :
    ∀ᶠ x in trainingFilter F N, offBound (v x.1) x.1 (r x.1) x.2 →
      ∀ i ≤ logWindow x.1,
      |tracePower (linearStep (sampleDesign (v x.1) x.1 x.2) (r x.1) 0) i -
      ⟪u x.1,(offOperator (v x.1) x.1 (r x.1) x.2 ^ i) (u x.1)⟫_ℝ| < ε := by
  let f := fun d i (X : TrainingPairs (F d) (N d)) =>
    LinearMap.trace ℝ (F d) (safePower (v d) d (r d) i X)/finrank ℝ (F d) -
      ⟪u d,safePower (v d) d (r d) i X (u d)⟫_ℝ
  suffices ∀ᶠ x in trainingFilter F N, ∀ i ≤ logWindow x.1, |f x.1 i x.2| < ε by
    filter_upwards [this] with x hx h i hi
    have hh := hx i hi
    simp only [f,safePower_eq h] at hh
    exact hh
  apply window_probable (by norm_num : (0:ℝ) ≤ 20) he
  filter_upwards [hd,hv,eventually_gt_atTop 2] with d hd' hv' hp
  intro i
  have ht : 2 < (finrank ℝ (F d) : ℝ) := by rw [hd']; exact_mod_cast hp
  have hm := safePower_measurable (n := N d) (v d) d (r d) i
  have hb := safePower_norm (n := N d) (v d) d (r d) i
  have ho : ⟪v d,u d⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv'.orth
  refine ⟨trace_square_int hm hb hv'.unitU (by linarith),?_⟩
  have h := diagonal_trace hm (safePower_law _ _ _ _ _) hb (safePower_symm _ _ _ _)
    ho hv'.unitU hv'.unitV ht
  rw [hd'] at h
  unfold f
  rw [hd']
  exact h

theorem window_mixed {u v w : ∀ d, F d} (r : ℕ → ℝ) (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, ⟪v d,u d⟫_ℝ = 0 ∧ ⟪w d,u d⟫_ℝ = 0 ∧ ‖u d‖ = 1 ∧ ‖w d‖ ≤ C) :
    ∀ᶠ x in trainingFilter F N, offBound (v x.1) x.1 (r x.1) x.2 →
      ∀ i ≤ logWindow x.1, |⟪u x.1,(offOperator (v x.1) x.1 (r x.1) x.2 ^ i) (w x.1)⟫_ℝ| < ε := by
  let f := fun d i (X : TrainingPairs (F d) (N d)) =>
      ⟪u d,safePower (v d) d (r d) i X (w d)⟫_ℝ
  suffices ∀ᶠ x in trainingFilter F N, ∀ i ≤ logWindow x.1, |f x.1 i x.2| < ε by
    filter_upwards [this] with x hx h i hi
    simpa only [f,safePower_eq h] using hx i hi
  apply window_probable (sq_nonneg C) he
  filter_upwards [hd,hv] with d hd' hh
  obtain ⟨h1,h2,h3,h4⟩ := hh
  intro i
  have hm := safePower_measurable (n := N d) (v d) d (r d) i
  have hb := safePower_norm (n := N d) (v d) d (r d) i
  refine ⟨overlap_square_int (hm (w d)) (fun ω => hb ω _) _,?_⟩
  have h := mixed_rotation hm (safePower_law _ _ _ _ _) hb h1 h2
  rw [hd',h3,one_pow,one_mul,mul_pow,mul_comm _ (‖w d‖^2)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h4 2) (sq_nonneg _))


theorem window_start {u v w : ∀ d, F d} (r : ℕ → ℝ) (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d))
    (hw : ∀ᶠ d in atTop, ⟪w d,u d⟫_ℝ = 0 ∧ ‖w d‖ ≤ C) (m : ℝ) :
    ∀ᶠ x in trainingFilter F N, offBound (v x.1) x.1 (r x.1) x.2 →
      ∀ i ≤ logWindow x.1,
      |⟪u x.1,(offOperator (v x.1) x.1 (r x.1) x.2 ^ i) (m • u x.1 + w x.1)⟫_ℝ -
      m*tracePower (linearStep (sampleDesign (v x.1) x.1 x.2) (r x.1) 0) i| < ε := by
  let t := ε/(|m|+1)
  have ht : 0 < t := by unfold t; positivity
  have hh : ∀ᶠ d in atTop, ⟪v d,u d⟫_ℝ = 0 ∧ ⟪w d,u d⟫_ℝ = 0 ∧ ‖u d‖ = 1 ∧ ‖w d‖ ≤ C := by
    filter_upwards [hv,hw] with d h h'
    exact ⟨(real_inner_comm _ _).trans h.orth,h'.1,h.unitU,h'.2⟩
  filter_upwards [window_trace (N := N) r ht hd hv,window_mixed (N := N) r ht hd hh]
    with x h1 h2 h i hi
  rw [map_add,map_smul,inner_add_right,real_inner_smul_right]
  have heq : (|m|+1)*t = ε := mul_div_cancel₀ _ (by positivity)
  have hc := mul_le_mul_of_nonneg_left (h1 h i hi).le (abs_nonneg m)
  rw [← abs_mul,abs_le] at hc
  rw [abs_lt]
  constructor <;> linarith only [hc.1,hc.2,(abs_lt.mp (h2 h i hi)).1,
    (abs_lt.mp (h2 h i hi)).2,heq]

end
end GaussianComparison.Attention.Shortcut
