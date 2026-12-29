import GaussianComparison.Quant.Terminal

/-! Paper VI, Appendix C. The last free directions. -/
namespace GaussianComparison.Quant
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- e is the current residual. The change q - x lies in the free subspace. -/
theorem stationary_gap (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (e q x : E)
    {p h m M v : ℝ} (hp : 0 < p) (hh : 0 ≤ h)
    (sym : ∀ y z, B y z = B z y) (stat : B e (q - x) = 0)
    (bounds : ∀ z, 0 ≤ B z z ∧ B z z ≤ h * ‖z‖ ^ 2)
    (hq : ‖q‖ ^ 2 ≤ m * M ^ 2) (hx : ‖x‖ ^ 2 = m * v) :
    let gap := B (e + (q - x)) (e + (q - x)) / p - B e e / p
    gap = B (q - x) (q - x) / p ∧ 0 ≤ gap ∧ gap ≤ 2 * h * (m / p) * (v + M ^ 2) := by
  intro gap
  have eq : gap = B (q - x) (q - x) / p := by
    unfold gap
    simp only [map_add, LinearMap.add_apply, sym (q - x) e, stat]
    ring
  rw [eq]
  obtain ⟨hn, hb⟩ := bounds (q - x)
  refine ⟨rfl, div_nonneg hn hp.le, ?_⟩
  have hs : ‖q - x‖ ^ 2 ≤ 2 * m * (v + M ^ 2) := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le q x) 2
    nlinarith [sq_nonneg (‖q‖ - ‖x‖)]
  refine (div_le_div_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hs hh)) hp.le).trans_eq ?_
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Parseval and equality in law of the squared projections suffice. The
target may depend on the past. No independence between coordinates is needed. -/
theorem frame_moment {m : ℕ} (b : Ω → OrthonormalBasis (Fin m) ℝ E)
    (x : Ω → E) (i : Fin m)
    (hi : ∀ j, Integrable (fun w => ⟪b w j, x w⟫ ^ 2) μ)
    (law : ∀ j, IdentDistrib (fun w => ⟪b w j, x w⟫ ^ 2)
      (fun w => ⟪b w i, x w⟫ ^ 2) μ μ) :
    (∫ w, ⟪b w i, x w⟫ ^ 2 ∂μ) = (∫ w, ‖x w‖ ^ 2 ∂μ) / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; exact Nat.not_lt_zero i.val (h ▸ i.isLt))
  have eq (w : Ω) : ‖x w‖ ^ 2 = ∑ j, ⟪b w j, x w⟫ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using ((b w).sum_sq_norm_inner_right (x w)).symm
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [fun j => (law j).integral_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

variable [IsProbabilityMeasure μ]

/-- Pass a pathwise gap bound to the expected remaining loss. -/
theorem expected_gap (L R V : Ω → ℝ) {c M : ℝ}
    (hL : Integrable L μ) (hR : Integrable R μ) (hV : Integrable V μ)
    (gap : ∀ w, L w - R w ≤ c * (V w + M ^ 2)) :
    (∫ w, L w ∂μ) - (∫ w, R w ∂μ) ≤ c * ((∫ w, V w ∂μ) + M ^ 2) := by
  have h := integral_mono (hL.sub hR) ((hV.add (integrable_const (M ^ 2))).const_mul c) gap
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub hL hR, integral_const_mul, integral_add hV (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  exact h

/-- Expected increase from the rounded constraint, given its pathwise
cost and the second moment of the target. -/
theorem expected_step (Y q d L R : Ω → ℝ) {a p M v : ℝ}
    (ha : 0 < a) (hp : 0 < p)
    (hL : Integrable L μ) (hR : Integrable R μ)
    (hy : Integrable (fun w => Y w ^ 2) μ) (moment : (∫ w, Y w ^ 2 ∂μ) = v)
    (grid : ∀ w, q w ^ 2 ≤ M ^ 2) (pivot : ∀ w, a ≤ d w)
    (cost : ∀ w, L w - R w = d w / p * (q w - Y w) ^ 2) :
    a / p * (v / 2 - M ^ 2) ≤ (∫ w, L w ∂μ) - ∫ w, R w ∂μ := by
  have bound (w : Ω) : a / p * (Y w ^ 2 / 2 - M ^ 2) ≤ L w - R w := by
    rw [cost]
    exact (mul_le_mul_of_nonneg_left (round_residual _ _ _ (grid w)) (div_pos ha hp).le).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pivot w) hp.le) (sq_nonneg _))
  have h := integral_mono (((hy.div_const 2).sub (integrable_const (M ^ 2))).const_mul (a / p))
    (hL.sub hR) bound
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub (hy.div_const 2) (integrable_const _),
    integral_div, moment, integral_sub hL hR, integral_const, probReal_univ, one_smul] at h
  exact h

end GaussianComparison.Quant
