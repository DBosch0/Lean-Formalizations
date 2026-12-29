import GaussianComparison.Attention.ShortcutDepartureLimit

/-! Paper VII, Theorem 7.1. The leading projection and a finite test. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : E →L[ℝ] E} {L q : ℝ} {e x v : E}

def along (e x : E) := ⟪e,x⟫_ℝ • e

structure Leading (M : E →L[ℝ] E) (L q : ℝ) (e : E) : Prop where
  expands : 1 < L
  unit : ‖e‖ = 1
  eigen : M e = L • e
  bound : ∀ x, ‖M x‖ ≤ L*‖x‖
  lo : 0 ≤ q
  hi : q < 1
  gap : ∀ x n, ‖flight M L n x - along e x‖ ≤ q^n * ‖x‖

section Spectrum
variable [FiniteDimensional ℝ E] (h : M.toLinearMap.IsSymmetric)

private theorem coord_norm (x : E) :
    ‖x‖^2 = ∑ i, ((h.eigenvectorBasis rfl).repr x i)^2 := by
  rw [← real_inner_self_eq_norm_sq,← (h.eigenvectorBasis rfl).sum_inner_mul_inner x x]
  apply Finset.sum_congr rfl
  intro i _
  rw [OrthonormalBasis.repr_apply_apply,real_inner_comm x,pow_two]

private theorem coord_M (x : E) (i : Fin (finrank ℝ E)) :
    (h.eigenvectorBasis rfl).repr (M x) i =
      h.eigenvalues rfl i * (h.eigenvectorBasis rfl).repr x i := by
  simpa using h.eigenvectorBasis_apply_self_apply rfl x i

private theorem coord_power (x : E) (L : ℝ) (i : Fin (finrank ℝ E)) (n : ℕ) :
    (h.eigenvectorBasis rfl).repr (flight M L n x) i =
      (h.eigenvalues rfl i / L)^n * (h.eigenvectorBasis rfl).repr x i := by
  have he : (h.eigenvectorBasis rfl).repr (M^[n] x) i =
      (h.eigenvalues rfl i)^n * (h.eigenvectorBasis rfl).repr x i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',coord_M,ih,pow_succ',mul_assoc]
  rw [flight_linear,map_smul,PiLp.smul_apply,smul_eq_mul,he,div_pow]
  ring

theorem leading_basis (i : Fin (finrank ℝ E)) (hL : h.eigenvalues rfl i = L)
    (hl : 1 < L) (hq : 0 ≤ q) (hq' : q < 1)
    (hg : ∀ j, j ≠ i → |h.eigenvalues rfl j| ≤ q*L) :
    Leading M L q (h.eigenvectorBasis rfl i) := by
  have hp := zero_lt_one.trans hl
  let b := h.eigenvectorBasis rfl
  refine ⟨hl,b.orthonormal.norm_eq_one i,?_,?_,hq,hq',?_⟩
  · have he := h.apply_eigenvectorBasis rfl i
    rw [hL] at he
    exact he
  · intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,coord_norm h,coord_norm h x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [coord_M,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply sq_le_sq.mpr
    rw [abs_of_pos hp]
    by_cases he : j = i
    · rw [he,hL,abs_of_pos hp]
    exact (hg j he).trans (mul_le_of_le_one_left hp.le hq'.le)
  · intro x n
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,coord_norm h,coord_norm h x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [map_sub,PiLp.sub_apply,coord_power,along,map_smul,PiLp.smul_apply,smul_eq_mul]
    by_cases he : j = i
    · rw [he,hL,div_self hp.ne']
      simp [OrthonormalBasis.repr_apply_apply]
      positivity
    · have hz : b.repr (b i) j = 0 := by simp [he]
      change (_ - _ * b.repr (b i) j)^2 ≤ _
      rw [hz,mul_zero,sub_zero,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply sq_le_sq.mpr
      rw [abs_pow,abs_of_nonneg (pow_nonneg hq n),abs_div,abs_of_pos hp]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr (hg j he)) _

end Spectrum

theorem leading_strict [FiniteDimensional ℝ E] (h : M.toLinearMap.IsSymmetric)
    (i : Fin (finrank ℝ E)) (hL : h.eigenvalues rfl i = L) (hl : 1 < L)
    (hg : ∀ j, j ≠ i → |h.eigenvalues rfl j| < L) :
    ∃ q, Leading M L q (h.eigenvectorBasis rfl i) := by
  have ha : ∀ᶠ q : ℝ in 𝓝[<] 1, ∀ j, j ≠ i → |h.eigenvalues rfl j| ≤ q*L := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hne => (hne hj).elim
    have ht : Tendsto (fun q : ℝ => q*L) (𝓝[<] 1) (𝓝 L) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1)
        (tendsto_id (α := ℝ) (x := 𝓝 1))).mul_const L
    exact (ht.eventually (lt_mem_nhds (hg j hj))).mono fun _ h₁ _ => h₁.le
  obtain ⟨q,hq,h₁,h₂⟩ := (ha.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).and
    (show ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 from self_mem_nhdsWithin))).exists
  exact ⟨q,leading_basis h i hL hl h₁.le h₂ hq⟩

theorem Leading.linear (h : Leading M L q e) (x : E) :
    Tendsto (fun n => flight M L n x) atTop (𝓝 (along e x)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.lo h.hi).mul_const ‖x‖
  rw [zero_mul] at ht
  exact Metric.tendsto_nhds.mpr fun ε he => (ht.eventually (gt_mem_nhds he)).mono
    fun n hn => by rw [dist_eq_norm]; exact (h.gap x n).trans_lt hn

theorem Leading.projected (h : Leading M L q e) (x : E) : M (along e x) = L • along e x := by
  rw [along,map_smul,h.eigen,smul_comm]

theorem Leading.test_tail (h : Leading M L q e) (hv : ‖v‖ = 1) (x : E) (n : ℕ) :
    |⟪v,flight M L n x⟫_ℝ - ⟪e,x⟫_ℝ * ⟪v,e⟫_ℝ| ≤ q^n*‖x‖ := by
  have he := abs_real_inner_le_norm v (flight M L n x-along e x)
  rw [hv,one_mul,inner_sub_right,along,real_inner_smul_right] at he
  exact he.trans (h.gap x n)

theorem Leading.finite_test (h : Leading M L q e) (hv : ‖v‖ = 1) (x : E)
    (N : ℕ) (ht : q^N*‖x‖ < |⟪e,x⟫_ℝ * ⟪v,e⟫_ℝ|)
    (hi : ∀ n < N, ⟪v,M^[n] x⟫_ℝ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ |⟪v,flight M L n x⟫_ℝ| := by
  have hp := zero_lt_one.trans h.expands
  have aux (k : ℕ) (hk : k ≤ N) : ∃ c : ℝ, 0 < c ∧ ∀ n < k, c ≤ |⟪v,flight M L n x⟫_ℝ| := by
    induction k with
    | zero => exact ⟨1,zero_lt_one,by simp⟩
    | succ k ih =>
      obtain ⟨c,hc,hc'⟩ := ih (by omega)
      have he : 0 < |⟪v,flight M L k x⟫_ℝ| := by
        rw [flight_linear,real_inner_smul_right]
        exact abs_pos.mpr (mul_ne_zero (by positivity) (hi k hk))
      refine ⟨_,lt_min hc he,fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h₁|rfl
      · exact min_le_of_left_le (hc' n h₁)
      · exact min_le_right _ _
  obtain ⟨c,hc,hc'⟩ := aux N le_rfl
  refine ⟨_,lt_min hc (sub_pos.mpr ht),fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact min_le_of_left_le (hc' n hn)
  apply min_le_of_right_le
  have he := (h.test_tail hv x n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h.lo h.hi.le hn) (norm_nonneg _))
  have hu := abs_sub_abs_le_abs_sub (⟪e,x⟫_ℝ * ⟪v,e⟫_ℝ) ⟪v,flight M L n x⟫_ℝ
  rw [abs_sub_comm] at he
  linarith

theorem Leading.floor (h : Leading M L q e) (hv : ‖v‖ = 1)
    (hx : ⟪e,x⟫_ℝ ≠ 0) (he : ⟪v,e⟫_ℝ ≠ 0) (hi : ∀ n, ⟪v,M^[n] x⟫_ℝ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ |⟪v,flight M L n x⟫_ℝ| := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.lo h.hi).mul_const ‖x‖
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds (abs_pos.mpr (mul_ne_zero hx he)))).exists
  exact h.finite_test hv x N hN (fun n _ => hi n)
end
end GaussianComparison.Attention.Shortcut
