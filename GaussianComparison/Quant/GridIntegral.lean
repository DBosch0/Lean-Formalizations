import GaussianComparison.Quant.GridClock

namespace GaussianComparison.Quant.GridIntegral
open MeasureTheory GridClock Real Set intervalIntegral FieldDiscs StepGeometry
noncomputable section
variable {p i : ℕ} {t u U C : ℝ} (g : ℕ → ℝ)

def primitive (p : ℕ) (t : ℝ) := ∫ x in (0:ℝ)..t, g (index p x)

theorem integrable (p : ℕ) (t u : ℝ) :
    IntervalIntegrable (fun x => g (index p x)) volume t u := by
  have hg : Measurable g := measurable_of_countable _
  obtain ⟨C,hC⟩ := ((Set.finite_Iic p).image (fun i => ‖g i‖)).bddAbove
  exact intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top
    (hg.comp (GridClock.mono p).measurable).aestronglyMeasurable C (Filter.Eventually.of_forall
      fun x => hC ⟨index p x,Nat.sub_le _ _,rfl⟩))

theorem split (p : ℕ) (t u : ℝ) :
    primitive g p u - primitive g p t = ∫ x in t..u, g (index p x) := by
  rw [sub_eq_iff_eq_add',primitive,primitive]
  exact (integral_add_adjacent_intervals (integrable g p 0 t) (integrable g p t u)).symm

theorem cellIntegral (hi : i+1 < p) :
    primitive g p (time p (i+1)) - primitive g p (time p i) =
      (time p (i+1)-time p i)*g i := by
  rw [split,← smul_eq_mul,← intervalIntegral.integral_const]
  apply intervalIntegral.integral_congr_ae
  have hh : ∀ᵐ x : ℝ ∂volume, x ≠ time p (i+1) := by
    simp [ae_iff]
  filter_upwards [hh] with x hx
  rw [uIoc_of_le (step hi)]
  intro h
  rw [cell hi ((nonneg (by omega : i < p)).trans h.1.le) ⟨h.1.le,h.2.lt_of_ne hx⟩]

theorem lip (p : ℕ) (hb : ∀ i ≤ index p U, |g i| ≤ C) (ht : t ≤ U) (hu : u ≤ U) :
    dist (primitive g p t) (primitive g p u) ≤ C*dist t u := by
  rw [dist_eq_norm_sub,split,Real.dist_eq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  exact hb _ (GridClock.mono p (hx.2.trans (max_le hu ht)))

theorem complete (j : Tag) (hc : 0 ≤ C) (hi : i < p) (hb : ∀ k < i, |g k| ≤ C) :
    |primitive g p (time p i) - ∑ k ∈ Finset.range i, g k/clock (p-k) j| ≤ C/((p-i:ℕ):ℝ) := by
  induction i with
  | zero =>
    rw [start hi]
    simp only [primitive,integral_same,Finset.range_zero,Finset.sum_empty,sub_self,abs_zero]
    positivity
  | succ i ih =>
    have ih' := ih (by omega) (fun k hk => hb k (by omega))
    have he := mul_le_mul (distance hi j) (hb i (by omega)) (abs_nonneg _)
      ((abs_nonneg _).trans (distance hi j))
    rw [← abs_mul,sub_mul,← cellIntegral g hi,one_div,inv_mul_eq_div] at he
    rw [Finset.sum_range_succ]
    have hh := abs_add_le
      (primitive g p (time p i) - ∑ k ∈ Finset.range i, g k/clock (p-k) j)
      (primitive g p (time p (i+1)) - primitive g p (time p i) - g i/clock (p-i) j)
    rw [show primitive g p (time p i) - (∑ k ∈ Finset.range i, g k/clock (p-k) j) +
      (primitive g p (time p (i+1)) - primitive g p (time p i) - g i/clock (p-i) j) =
      primitive g p (time p (i+1)) - ((∑ k ∈ Finset.range i, g k/clock (p-k) j) +
        g i/clock (p-i) j) by ring] at hh
    exact hh.trans ((add_le_add ih' he).trans_eq (by ring))


theorem remainder (j : Tag) (hc : 0 ≤ C) (hi : index p U + 1 < p)
    (hb : ∀ k ≤ index p U, |g k| ≤ C) (ht : 0 ≤ t) (hu : t ≤ U) :
    |primitive g p t - ∑ k ∈ Finset.range (index p t), g k/clock (p-k) j| ≤
      2*C/((p-(index p U+1):ℕ):ℝ) := by
  have h := GridClock.mono p hu
  have h1 : index p t + 1 < p := by omega
  have h2 := partialStep ht h1
  have h3 := lip g p hb hu ((sub_nonneg.mp h2.1).trans hu)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg h2.1] at h3
  have h4 := complete g j hc (by omega : index p t < p)
    (fun k hk => hb k (hk.le.trans h))
  have h5 : 0 < ((p-(index p U+1):ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  refine (abs_sub_le _ (primitive g p (time p (index p t))) _).trans ?_
  rw [two_mul,add_div]
  refine add_le_add (h3.trans ?_) (h4.trans ?_)
  · refine (mul_le_mul_of_nonneg_left h2.2 hc).trans ?_
    rw [← div_eq_mul_one_div]
    gcongr
  gcongr
  omega

end
end GaussianComparison.Quant.GridIntegral
