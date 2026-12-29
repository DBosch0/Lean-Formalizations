import GaussianComparison.Attention.ShortcutLocalTrack

namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u w : E}

def doublePerp (v u : E) :=
  (Submodule.span ℝ ({v} : Set E))ᗮ ⊓ (Submodule.span ℝ ({u} : Set E))ᗮ

theorem doublePerp_dim (v u : E) :
    (finrank ℝ E : ℝ)-2 ≤ finrank ℝ (doublePerp v u) := by
  let K := fun a : E => (Submodule.span ℝ ({a} : Set E))ᗮ
  have hi (a : E) : finrank ℝ E ≤ 1+finrank ℝ (K a) := by
    have h := (Submodule.span ℝ ({a} : Set E)).finrank_add_finrank_orthogonal
    rw [← h]
    refine add_le_add ?_ le_rfl
    by_cases ha : a = 0
    · rw [ha,Submodule.span_zero_singleton,finrank_bot]; omega
    rw [finrank_span_singleton ha]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (K v) (K u)
  have hh := (K v ⊔ K u).finrank_le
  rw [sub_le_iff_le_add]
  exact_mod_cast (show finrank ℝ E ≤ finrank ℝ ↥(K v ⊓ K u)+2 by
    have := hi v
    have := hi u
    omega)

variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → E →ₗ[ℝ] E} {B : ℝ}

theorem mixed_rotation (hm : ∀ a, Measurable fun ω => A ω a)
    (hr : OperatorLaw μ v A) (hb : ∀ ω a, ‖A ω a‖ ≤ B*‖a‖)
    (hv : ⟪v,w⟫_ℝ = 0) (hu : ⟪u,w⟫_ℝ = 0) :
    ((finrank ℝ E : ℝ)-2)*(∫ ω, ⟪w,A ω u⟫_ℝ^2 ∂μ) ≤ ‖w‖^2*(B*‖u‖)^2 := by
  let K := doublePerp v u
  let b := stdOrthonormalBasis ℝ K
  let e := K.subtypeₗᵢ ∘ b
  have ho := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  let f := fun i ω => ⟪‖w‖ • e i,A ω u⟫_ℝ^2
  have ha (i) : (∫ ω, f i ω ∂μ) = ∫ ω, ⟪w,A ω u⟫_ℝ^2 ∂μ := by
    let z := ‖w‖ • e i
    let R := (Submodule.span ℝ ({w-z} : Set E))ᗮ.reflection
    have hz : ‖w‖ = ‖z‖ := by
      rw [show z = ‖w‖ • e i from rfl,norm_smul,Real.norm_of_nonneg (norm_nonneg _),ho.1 i,mul_one]
    have hR : R w = z := Submodule.reflection_sub hz
    have he : z ∈ K := K.smul_mem _ (b i).property
    have hf (a : E) (ha : ⟪a,w⟫_ℝ = 0) (hz : ⟪a,z⟫_ℝ = 0) : R a = a := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm,inner_sub_right,ha,hz,sub_zero]
    have hU := hf u hu (Submodule.mem_orthogonal_singleton_iff_inner_right.mp he.2)
    obtain ⟨T,hT,ht⟩ := hr R (hf v hv (Submodule.mem_orthogonal_singleton_iff_inner_right.mp he.1))
    have hme : Measurable (f i) := by unfold f; fun_prop
    have hi := integral_map hT.measurable.aemeasurable (hme.aestronglyMeasurable (μ := μ.map T))
    rw [hT.map_eq] at hi
    rw [hi]
    have hj (ω) : A (T ω) u = R (A ω u) := by simpa only [hU] using ht ω u
    change (∫ ω, ⟪z,A (T ω) u⟫_ℝ^2 ∂μ) = _
    simp only [hj,← hR,R.inner_map_map]
  have hi (i) : Integrable (f i) μ := overlap_square_int (hm u) (fun ω => hb ω u) _
  have hs (ω) : ∑ i, f i ω ≤ ‖w‖^2*(B*‖u‖)^2 := by
    have hh := ho.sum_inner_products_le (s := Finset.univ) (A ω u)
    change ∑ i, ‖⟪e i,A ω u⟫_ℝ‖^2 ≤ _ at hh
    simp only [Real.norm_eq_abs,sq_abs] at hh
    simp only [f,real_inner_smul_left,mul_pow,← Finset.mul_sum]
    rw [← mul_pow B]
    exact mul_le_mul_of_nonneg_left (hh.trans (pow_le_pow_left₀ (norm_nonneg _) (hb ω u) 2)) (sq_nonneg _)
  have h := integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _) hs
  rw [integral_finsetSum _ (fun i _ => hi i)] at h
  apply le_trans (mul_le_mul_of_nonneg_right (doublePerp_dim v u)
    (integral_nonneg fun _ => sq_nonneg _))
  simpa only [ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    integral_const,probReal_univ,one_smul] using h


theorem transverse_diagonal (hm : ∀ a, Measurable fun ω => A ω a)
    (hr : OperatorLaw μ v A) (hb : ∀ ω a, ‖A ω a‖ ≤ B*‖a‖)
    (hs : ∀ ω, (A ω).IsSymmetric) (hu : ⟪v,u⟫_ℝ = 0) (hw : ⟪v,w⟫_ℝ = 0)
    (hn : ‖u‖ = 1) (ht : ‖w‖ ≤ 1) :
    ((finrank ℝ E : ℝ)-2)*(∫ ω, (⟪w,A ω w⟫_ℝ-‖w‖^2*⟪u,A ω u⟫_ℝ)^2 ∂μ) ≤ 16*B^2 := by
  let z := ‖w‖ • u
  have hz : ‖z‖ = ‖w‖ := by simp [z,norm_smul,hn]
  have hh : ⟪v,w-z⟫_ℝ = 0 := by simp [z,inner_sub_right,real_inner_smul_right,hw,hu]
  have he : ⟪w+z,w-z⟫_ℝ = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hz,real_inner_comm z w]
    ring
  have hi := mixed_rotation hm hr hb hh he
  have hj (ω) : ⟪w-z,A ω (w+z)⟫_ℝ = ⟪w,A ω w⟫_ℝ-‖w‖^2*⟪u,A ω u⟫_ℝ := by
    have h : ⟪w,A ω z⟫_ℝ = ⟪z,A ω w⟫_ℝ := ((hs ω) w z).symm.trans (real_inner_comm _ _)
    rw [map_add,inner_sub_left,inner_add_right,inner_add_right,h]
    unfold z
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  simp only [hj,mul_pow] at hi
  apply hi.trans
  have h1 : ‖w-z‖ ≤ 2 := by linarith [norm_sub_le w z]
  have h2 : ‖w+z‖ ≤ 2 := by linarith [norm_add_le w z]
  calc
    _ ≤ 2^2*(B^2*2^2) := by gcongr
    _ = _ := by ring


theorem diagonal_trace (hm : ∀ a, Measurable fun ω => A ω a)
    (hr : OperatorLaw μ v A) (hb : ∀ ω a, ‖A ω a‖ ≤ B*‖a‖)
    (hs : ∀ ω, (A ω).IsSymmetric) (hu : ⟪v,u⟫_ℝ = 0)
    (hn : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : 2 < (finrank ℝ E : ℝ)) :
    ((finrank ℝ E : ℝ)-2)*(∫ ω, (LinearMap.trace ℝ E (A ω)/finrank ℝ E -
      ⟪u,A ω u⟫_ℝ)^2 ∂μ) ≤ 20*B^2 := by
  let d : ℝ := finrank ℝ E
  have hp : 0 < d := by unfold d; linarith
  let j : Fin (finrank ℝ E) := ⟨0,by exact_mod_cast (show (0:ℝ) < finrank ℝ E from hp)⟩
  let c := stdOrthonormalBasis ℝ E
  let R := (Submodule.span ℝ ({c j-v} : Set E))ᗮ.reflection
  let b := c.map R
  have hj : b j = v := Submodule.reflection_sub ((c.orthonormal.1 j).trans hv.symm)
  let f := fun i ω => ⟪b i,A ω (b i)⟫_ℝ-⟪u,A ω u⟫_ℝ
  have hi (ω) (a : E) (ha : ‖a‖ = 1) : |⟪a,A ω a⟫_ℝ| ≤ B := by
    simpa only [ha,one_mul,mul_one] using (abs_real_inner_le_norm a (A ω a)).trans
      (mul_le_mul_of_nonneg_left (hb ω a) (norm_nonneg a))
  have hf (i) (ω) : (f i ω)^2 ≤ 4*B^2 := by
    have h := (abs_sub _ _).trans (add_le_add (hi ω _ (b.orthonormal.1 i)) (hi ω u hn))
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    unfold f
    linarith only [h']
  have hint (i) : Integrable (fun ω => (f i ω)^2) μ := by
    apply (integrable_const (4*B^2)).mono'
    · unfold f; exact (show Measurable (fun ω => (⟪b i,A ω (b i)⟫_ℝ-⟪u,A ω u⟫_ℝ)^2)
        by fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf _ _
  have hw (i) : (d-2)*(∫ ω, (f i ω)^2 ∂μ) ≤ 16*B^2+(if i = j then d*(4*B^2) else 0) := by
    split
    · have hh := integral_mono (hint i) (integrable_const _) (hf i)
      rw [integral_const,probReal_univ,one_smul] at hh
      have hd' : 0 ≤ d-2 := sub_nonneg.mpr hd.le
      linarith only [mul_le_mul_of_nonneg_left hh hd',sq_nonneg B]
    · rename_i h
      have he : ⟪v,b i⟫_ℝ = 0 := by rw [← hj]; exact b.inner_eq_zero (Ne.symm h)
      simpa only [f,b.orthonormal.1 i,one_pow,one_mul,add_zero] using
        transverse_diagonal hm hr hb hs hu he hn (b.orthonormal.1 i).le
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hw i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at ht
  let q := fun ω => LinearMap.trace ℝ E (A ω)/d - ⟪u,A ω u⟫_ℝ
  have hq (ω) : d*q ω = ∑ i, f i ω := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,q,LinearMap.trace_eq_sum_inner _ b,mul_sub,mul_div_cancel₀ _ hp.ne']
    rfl
  have hme : Measurable q := by
    simp only [q,LinearMap.trace_eq_sum_inner _ b]
    fun_prop
  have hc (ω) : d*(q ω)^2 ≤ ∑ i, (f i ω)^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => f i ω)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,← hq] at hh
    apply le_of_mul_le_mul_left _ hp
    rw [mul_pow] at hh
    change d^2*_ ≤ d*_ at hh
    linarith only [hh]
  have ha := integrable_finsetSum Finset.univ (fun i _ => hint i)
  have hI : Integrable (fun ω => d*(q ω)^2) μ := by
    apply ha.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    exact ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hc _
  have h := integral_mono hI ha hc
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hint i)] at h
  apply le_of_mul_le_mul_left _ hp
  change d*((d-2)*(∫ ω, (q ω)^2 ∂μ)) ≤ _
  change _ ≤ d*_+_ at ht
  linarith only [ht,mul_le_mul_of_nonneg_left h (show 0 ≤ d-2 from sub_nonneg.mpr hd.le)]

end
end GaussianComparison.Attention.Shortcut
