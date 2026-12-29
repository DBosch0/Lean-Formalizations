import GaussianComparison.Attention.ShortcutSimplexMap

/-! Paper VII, Section 7. Existence and second moment of the centred regular simplex. -/
namespace GaussianComparison.Attention.Shortcut
open Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ℕ} {u v : E}

structure SimplexFrame (u v : E) (Q : Fin m → E) : Prop extends CentredFrame u v Q where
  angle : ∀ i j, i ≠ j → ⟪Q i,Q j⟫_ℝ = -1/((m:ℝ)-1)
  tight : ∀ x, ⟪u,x⟫_ℝ = 0 → ⟪v,x⟫_ℝ = 0 →
    ∑ j, ⟪Q j,x⟫_ℝ • Q j = ((m:ℝ)/(m-1:ℝ)) • x

theorem basis_sum_inner (b : OrthonormalBasis (Fin m) ℝ E) (i : Fin m) :
    ⟪∑ j, b j,b i⟫_ℝ = 1 := by
  simp [sum_inner,b.inner_eq_ite]

theorem basis_sum_norm (b : OrthonormalBasis (Fin m) ℝ E) :
    ‖∑ j, b j‖ = √(m:ℝ) := by
  rw [← sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,inner_sum]
  simp only [basis_sum_inner,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem aligned_basis (b : OrthonormalBasis (Fin m) ℝ E) (hu : ‖u‖ = 1) :
    ∃ c : OrthonormalBasis (Fin m) ℝ E, ∑ j, c j = √(m:ℝ) • u := by
  let w := ∑ j, b j
  let y := √(m:ℝ) • u
  have he : ‖w‖ = ‖y‖ := by
    simp [w,y,basis_sum_norm,norm_smul,hu,abs_of_nonneg (sqrt_nonneg _)]
  let R := (Submodule.span ℝ ({w-y}:Set E))ᗮ.reflection
  refine ⟨b.map R,?_⟩
  change ∑ j, R (b j) = y
  rw [← map_sum]
  exact Submodule.reflection_sub he

variable [FiniteDimensional ℝ E]

theorem transverse_basis (h : Axes u v) (hd : finrank ℝ E = m+1) :
    ∃ b : Fin m → E, (∑ j, b j = √(m:ℝ) • u) ∧
      (∀ j, ⟪v,b j⟫_ℝ = 0) ∧ (∀ i j, ⟪b i,b j⟫_ℝ = if i = j then 1 else 0) ∧
      ∀ x, ⟪v,x⟫_ℝ = 0 → ∑ j, ⟪b j,x⟫_ℝ • b j = x := by
  let V := (Submodule.span ℝ ({v}:Set E))ᗮ
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unitV]; norm_num)
  have hu : u ∈ V := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by rw [real_inner_comm,h.orth])
  have : Fact (finrank ℝ E = m+1) := ⟨hd⟩
  have he : finrank ℝ V = m := Submodule.finrank_orthogonal_span_singleton hv
  let a := (stdOrthonormalBasis ℝ V).reindex (finCongr he)
  obtain ⟨b,hb⟩ := aligned_basis a (u := (⟨u,hu⟩ : V)) h.unitU
  refine ⟨fun i => V.subtype (b i),?_,fun j =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property,
    fun i j => b.inner_eq_ite i j,?_⟩
  · rw [← map_sum,hb,map_smul]
    rfl
  · intro x hx
    let y : V := ⟨x,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
    have ht := congrArg V.subtype (b.sum_repr y)
    rw [map_sum] at ht
    simp only [map_smul,OrthonormalBasis.repr_apply_apply] at ht
    exact ht


theorem simplex_frame (h : Axes u v) (hd : finrank ℝ E = m+1) (hm : 1 < m) :
    ∃ Q : Fin m → E, SimplexFrame u v Q := by
  obtain ⟨b,hb,hv,ho,ht⟩ := transverse_basis h hd
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have hr : 0 < (m:ℝ)-1 := by linarith
  let s := √(m:ℝ)
  let t := √((m:ℝ)/(m-1:ℝ))
  let Q := fun j => t • (b j - s⁻¹ • u)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = m := sq_sqrt (by positivity)
  have he' : t^2 = (m:ℝ)/(m-1:ℝ) := sq_sqrt (by positivity)
  have hs' : s⁻¹*s⁻¹ = (m:ℝ)⁻¹ := by rw [← mul_inv,← sq,he]
  have hu (j : Fin m) : ⟪u,b j⟫_ℝ = s⁻¹ := by
    have hx : ⟪∑ i, b i,b j⟫_ℝ = 1 := by simp [sum_inner,ho]
    rw [hb,real_inner_smul_left] at hx
    exact (mul_left_cancel₀ hs.ne' (hx.trans (mul_inv_cancel₀ hs.ne').symm))
  have hu' (j : Fin m) : ⟪b j,u⟫_ℝ = s⁻¹ := by rw [real_inner_comm,hu]
  have hg (i j : Fin m) : ⟪Q i,Q j⟫_ℝ =
      (m:ℝ)/(m-1:ℝ)*((if i=j then 1 else 0) - (m:ℝ)⁻¹) := by
    simp only [Q,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      ho,hu,hu',real_inner_self_eq_norm_sq,h.unitU,one_pow,mul_one,hs']
    rw [← he']
    ring
  refine ⟨Q,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · unfold Q
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,hb,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    have hm' : (m:ℝ)*s⁻¹ = s := by rw [← he]; field_simp
    rw [hm',show √(m:ℝ) = s from rfl,sub_self,smul_zero]
  · intro j
    have hx := hg j j
    rw [real_inner_self_eq_norm_sq,ite_eq_left (rfl : j = j)] at hx
    have hv' : (m:ℝ)/(m-1:ℝ)*(1-(m:ℝ)⁻¹) = 1 := by field_simp
    rw [hv'] at hx
    nlinarith [norm_nonneg (Q j)]
  · intro j
    simp [Q,real_inner_smul_right,inner_sub_right,hu,h.unitU]
  · intro j
    have hx : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
    simp [Q,real_inner_smul_right,inner_sub_right,hv,hx]
  · intro i j hij
    rw [hg,ite_eq_right hij]
    field_simp
    ring
  · intro x hx hx'
    have hz : ∑ j, ⟪b j,x⟫_ℝ = 0 := by rw [← sum_inner,hb,real_inner_smul_left,hx,mul_zero]
    have heq (j : Fin m) : ⟪Q j,x⟫_ℝ • Q j =
        t^2 • (⟪b j,x⟫_ℝ • b j - ⟪b j,x⟫_ℝ • (s⁻¹ • u)) := by
      simp only [Q,real_inner_smul_left,inner_sub_left,hx]
      module
    simp only [heq]
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,ht x hx',← Finset.sum_smul,hz,zero_smul,
      sub_zero,he']
end
end GaussianComparison.Attention.Shortcut
