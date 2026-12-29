import GaussianComparison.Attention.ShortcutDelayCapSlope
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : TrainingPairs E n} {u v w : E} {p F σ : ℝ}

theorem FieldBound.trim (hf : FieldBound X 1.14) (hu : ‖u‖ ≤ 1)
    (hF : 0 < F) (hw : 20*‖w‖^2 ≤ p*F^2)
    {S T : Set (E × E)} (hm : ManyIn S p X)
    (ht : ∀ a ∈ S, FieldBox u w a F → a ∈ T) : ManyIn T (p/2) X := by
  classical
  obtain ⟨I,hI,hi⟩ := hm
  let J := I.filter fun i => ¬ FieldBox u w (X i) F
  have hj (i) (h : i ∈ J) : F^2 ≤ pairFieldsSq (sampleDesign 0 1 X i) u w := by
    have hh := (mem_filter.mp h).2
    change _ ≤ pairFieldsSq (gaussianExample 0 1 (X i)) u w
    rw [← read_energy]
    rcases not_and_or.mp hh with hx|hy
    · have he := pow_le_pow_left₀ hF.le (le_of_not_ge hx) 2
      rw [sq_abs] at he
      exact he.trans (le_add_of_nonneg_right (sq_nonneg _))
    · have he := pow_le_pow_left₀ hF.le (le_of_not_ge hy) 2
      rw [sq_abs] at he
      exact he.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hh := (sum_le_sum hj).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun i _ _ => by unfold pairFieldsSq; positivity)).trans (hf.shift_stack hu 0 1 w))
  rw [sum_const,nsmul_eq_mul] at hh
  refine ⟨I \ J,?_,?_⟩
  · have he : ((I \ J).card:ℝ)+J.card = I.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show J ⊆ I from filter_subset _ _)
    have hu' : (J.card:ℝ) ≤ p/2*n := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < F^2)
      linarith only [hh,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)]
    linarith
  · intro i h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    exact ht _ (hi _ ha) (by simpa [J,ha] using hb)

theorem cap_decomposition (hv : ‖v‖ = 1) (hw : 0 < ‖w‖)
    (hs : 0 < σ) (hs' : σ ≤ 0.25) (h : ¬SeparatedDir v w σ) :
    ‖w-⟪v,w⟫_ℝ • v‖ ≤ 2*σ*‖w‖ ∧ ‖w‖/2 ≤ |⟪v,w⟫_ℝ| := by
  let a := ⟪v,w⟫_ℝ
  let z := v-(a/‖w‖^2) • w
  have hz : ⟪z,w⟫_ℝ = 0 := by
    unfold z a
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity),sub_self]
  have hi : ⟪v,z⟫_ℝ = ‖z‖^2 := by
    conv_rhs => rw [← real_inner_self_eq_norm_sq]
    change _ = ⟪v-(a/‖w‖^2) • w,z⟫_ℝ
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm z w,hz,mul_zero,sub_zero]
  have hj : ‖z‖ ≤ 2*σ := by
    by_contra! he
    have hp : 0 < ‖z‖ := by linarith
    apply h
    refine ⟨‖z‖⁻¹ • z,?_,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖z‖⁻¹),inv_mul_cancel₀ hp.ne']
    · rw [real_inner_smul_right,hi,sq,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul,abs_norm]
      exact he.le
    · rw [real_inner_smul_left,hz,mul_zero]
  have hk : ‖w‖^2*‖z‖^2 = ‖w‖^2-a^2 := by
    rw [← hi]
    unfold z a
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    field_simp
  have hl : ‖w-⟪v,w⟫_ℝ • v‖^2 = ‖w‖^2-a^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs,real_inner_smul_right,
      real_inner_comm v w]
    unfold a
    ring
  have hm : ‖w-⟪v,w⟫_ℝ • v‖ ≤ 2*σ*‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hl,← hk,mul_comm (2*σ),mul_pow]
    gcongr
  constructor
  · exact hm
  have hh : ‖w-⟪v,w⟫_ℝ • v‖ ≤ 0.5*‖w‖ := hm.trans (by gcongr; linarith)
  have he := norm_sub_norm_le w (⟪v,w⟫_ℝ • v)
  rw [norm_smul,Real.norm_eq_abs,hv] at he
  linarith

end
end GaussianComparison.Attention.Shortcut
