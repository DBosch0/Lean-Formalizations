import GaussianComparison.Attention.ShortcutSimplexScales

/-! Paper VII. Parameter intervals for matched exposure and cancellation. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {P H U p γ ξ : ℝ}

theorem RateTriple.first_positive (h : RateTriple P H U) (hp : 0 < p) :
    0 < firstScale P H U p := by
  have hh := h.slow
  have hg := sub_pos.mpr h.gap
  have hu : 0 < P-U := by linarith [h.decay]
  unfold firstScale
  positivity

theorem RateTriple.crossing (h : RateTriple P H U) (p : ℝ) :
    firstScale P H U p*(H-U) = (P-H)*(p/H-firstScale P H U p) := by
  apply mul_left_cancel₀ h.slow.ne'
  linarith [h.first_identity p,congrArg (fun x => (P-H)*x) (div_mul_cancel₀ p h.slow.ne')]

theorem RateTriple.second_below (h : RateTriple P H U)
    (hg : (P-H)*(p/H-firstScale P H U p) < γ) :
    secondScale P H p γ < firstScale P H U p := by
  rw [secondScale,sub_lt_comm,lt_div_iff₀ (sub_pos.mpr h.gap)]
  linarith

theorem RateTriple.reverse_interval (h : RateTriple P H U) (hp : 0 < p)
    (hg : (P-H)*(p/H-firstScale P H U p) < γ) :
    mainScale P H U p γ = firstScale P H U p ∧ p*(1-H/P) < γ ∧
    firstScale P H U p < γ/(H*(1-U/P)) := by
  have hh := h.slow
  have hu := h.decay
  have hs := h.first_positive hp
  have ht := hh.trans h.gap
  have hn := div_neg_of_neg_of_pos hu ht
  have he : firstScale P H U p*(H*(1-U/P)) = p*(1-H/P) := by
    unfold firstScale
    have hi : P-U ≠ 0 := by linarith
    field_simp
  have hi : H*(1-U/P) < H-U := by
    have hk := mul_lt_mul_of_neg_right h.gap hn
    linarith [div_mul_cancel₀ U ht.ne']
  have hk := (mul_lt_mul_of_pos_left hi hs).trans (by rw [h.crossing]; exact hg)
  exact ⟨max_eq_left (h.second_below hg).le,he.symm.trans_lt hk,
    (lt_div_iff₀ (mul_pos hh (by linarith))).mpr hk⟩

theorem RateTriple.cancel_interval (h : RateTriple P H U)
    (hx : 0 < ξ) (hu : ξ < firstScale P H U p) :
    0 < ξ*(H-U) ∧ firstScale P H U p < secondScale P H p (ξ*(H-U)) := by
  have hh : 0 < H-U := by linarith [h.slow,h.decay]
  refine ⟨mul_pos hx hh,?_⟩
  have he := mul_lt_mul_of_pos_right hu hh
  rw [h.crossing] at he
  rw [secondScale,lt_sub_comm,div_lt_iff₀ (sub_pos.mpr h.gap)]
  linarith

end
end GaussianComparison.Attention.Shortcut
