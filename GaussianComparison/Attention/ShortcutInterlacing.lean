import GaussianComparison.Attention.ShortcutGaussianExit

namespace GaussianComparison.Attention.Shortcut
open Real Module Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M N : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem small_orthogonal (s : Finset E) (hs : s.card < finrank ℝ E) :
    ∃ x : E, x ≠ 0 ∧ ∀ a ∈ s, ⟪a,x⟫_ℝ = 0 := by
  classical
  let K := Submodule.span ℝ (s : Set E)
  have ht : finrank ℝ K ≤ s.card := by
    simpa [K] using finrank_span_le_card (R := ℝ) (s : Set E)
  have hh : Kᗮ ≠ ⊥ := by
    rw [Ne,Submodule.orthogonal_eq_bot_iff]
    intro h
    rw [h,finrank_top] at ht
    exact hs.not_ge ht
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  exact ⟨x,hn,fun a ha => hx a (Submodule.subset_span ha)⟩

theorem eigen_rayleigh (hm : M.IsSymmetric) (x : E) :
    ⟪M x,x⟫_ℝ = ∑ i, hm.eigenvalues rfl i * ⟪hm.eigenvectorBasis rfl i,x⟫_ℝ^2 := by
  nth_rw 1 [← (hm.eigenvectorBasis rfl).sum_repr x]
  rw [map_sum,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,hm.apply_eigenvectorBasis rfl i,real_inner_smul_left,real_inner_smul_left,
    OrthonormalBasis.repr_apply_apply]
  simp
  ring

omit [FiniteDimensional ℝ E] in
theorem energy_basis (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (x : E) :
    ‖x‖^2 = ∑ i, ⟪b i,x⟫_ℝ^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner x x]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (b i) x,sq]

theorem ordered_comparison (hm : M.IsSymmetric) (hn : N.IsSymmetric)
    (i j : Fin (finrank ℝ E)) (s : Finset E) (hs : i.val+s.card ≤ j.val)
    {δ : ℝ} (h : ∀ x, (∀ a ∈ s, ⟪a,x⟫_ℝ = 0) →
      ⟪M x,x⟫_ℝ ≤ ⟪N x,x⟫_ℝ + δ*‖x‖^2) :
    hm.eigenvalues rfl j ≤ hn.eigenvalues rfl i + δ := by
  classical
  let b := hm.eigenvectorBasis rfl
  let c := hn.eigenvectorBasis rfl
  let S := s ∪ ((Ioi j).image b ∪ (Iio i).image c)
  have ht : S.card < finrank ℝ E := by
    have hh := (card_union_le s ((Ioi j).image b ∪ (Iio i).image c)).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)
    rw [Fin.card_Ioi,Fin.card_Iio] at hh
    unfold S
    omega
  obtain ⟨x,hx,ho⟩ := small_orthogonal S ht
  have ha : hm.eigenvalues rfl j * ‖x‖^2 ≤ ⟪M x,x⟫_ℝ := by
    rw [eigen_rayleigh hm,energy_basis b,Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : k ≤ j
    · exact mul_le_mul_of_nonneg_right (hm.eigenvalues_antitone rfl hk) (sq_nonneg _)
    have hz := ho (b k) (mem_union_right _ (mem_union_left _
      (mem_image_of_mem b (mem_Ioi.mpr (not_le.mp hk)))))
    change _ * ⟪b k,x⟫_ℝ^2 ≤ _ * ⟪b k,x⟫_ℝ^2
    simp [hz]
  have hb : ⟪N x,x⟫_ℝ ≤ hn.eigenvalues rfl i * ‖x‖^2 := by
    rw [eigen_rayleigh hn,energy_basis c,Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hn.eigenvalues_antitone rfl hk) (sq_nonneg _)
    have hz := ho (c k) (mem_union_right _ (mem_union_right _
      (mem_image_of_mem c (mem_Iio.mpr (not_le.mp hk)))))
    change _ * ⟪c k,x⟫_ℝ^2 ≤ _ * ⟪c k,x⟫_ℝ^2
    simp [hz]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  rw [add_mul]
  exact ha.trans ((h x (fun a h' => ho a (mem_union_left _ h'))).trans (add_le_add hb le_rfl))


theorem ordered_lipschitz {A B : E →L[ℝ] E}
    (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric)
    (i : Fin (finrank ℝ E)) :
    |ha.eigenvalues rfl i-hb.eigenvalues rfl i| ≤ ‖A-B‖ := by
  have h (P Q : E →L[ℝ] E) (hp : P.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric) :
      hp.eigenvalues rfl i ≤ hq.eigenvalues rfl i + ‖P-Q‖ := by
    apply ordered_comparison hp hq i i ∅ (by simp)
    intro x _
    have ht := (abs_real_inner_le_norm ((P-Q) x) x).trans
      (mul_le_mul_of_nonneg_right ((P-Q).le_opNorm x) (norm_nonneg _))
    rw [sub_apply,inner_sub_left] at ht
    change ⟪P x,x⟫_ℝ ≤ ⟪Q x,x⟫_ℝ + _
    linarith only [le_of_abs_le ht]
  have ht := h B A hb ha
  rw [norm_sub_rev] at ht
  rw [abs_le]
  constructor <;> linarith only [ht,h A B ha hb]

theorem ordered_continuous {Ω : Type*} [TopologicalSpace Ω] {A : Ω → E →L[ℝ] E}
    (ha : ∀ ω, (A ω).toLinearMap.IsSymmetric) (hc : Continuous A)
    (i : Fin (finrank ℝ E)) : Continuous (fun ω => (ha ω).eigenvalues rfl i) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [((hc.sub (continuous_const (y := A x))).norm.tendsto x).eventually
    (gt_mem_nhds (show ‖A x-A x‖ < ε by simpa using he))] with y hy
  rw [Real.dist_eq]
  exact (ordered_lipschitz (ha y) (ha x) i).trans_lt hy

end
end GaussianComparison.Attention.Shortcut
