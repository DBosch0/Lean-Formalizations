import GaussianComparison.Attention.ShortcutDelayHistory
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem subspace_split (K : Submodule ℝ E) :
    MeasurePreserving (fun p : ↥Kᗮ × K => (p.1:E)+(p.2:E))
      ((stdGaussian Kᗮ).prod (stdGaussian K)) (stdGaussian E) := by
  have hm : Measurable (fun p : ↥Kᗮ × K => (p.1:E)+(p.2:E)) := by fun_prop
  refine ⟨hm,Measure.ext_of_charFun ?_⟩
  funext w
  rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop),charFun_stdGaussian]
  have he (p : ↥Kᗮ × K) : ⟪(p.1:E)+(p.2:E),w⟫_ℝ =
      ⟪p.1,Kᗮ.orthogonalProjectionOnto w⟫_ℝ + ⟪p.2,K.orthogonalProjectionOnto w⟫_ℝ := by
    rw [inner_add_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp_rw [he,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x : Kᗮ => Complex.exp (↑⟪x,Kᗮ.orthogonalProjectionOnto w⟫_ℝ * Complex.I))
    (fun y : K => Complex.exp (↑⟪y,K.orthogonalProjectionOnto w⟫_ℝ * Complex.I)),
    ← charFun_apply,← charFun_apply,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
  congr 1
  have ht := congrArg (fun x : ℝ => (x : ℂ)) (Submodule.norm_sq_eq_add_norm_sq_projection w K)
  norm_num at ht ⊢
  linear_combination ht/2

theorem split_bound (K : Submodule ℝ E) {S : Set E} {r : ℝ}
    (hs : MeasurableSet S) (hr : 0 ≤ r)
    (h : ∀ x : E, (stdGaussian K).real {z | x+(z:E) ∈ S} ≤ r) :
    (stdGaussian E).real S ≤ r := by
  rw [Measure.real,← (subspace_split K).measure_preimage hs.nullMeasurableSet]
  exact slice_upper (hs.preimage (subspace_split K).measurable) hr (fun x => h x)

variable {n : ℕ} (Q : Submodule ℝ (Channel n)) (I : Finset (Fin n))

def cutMap : Channel n →ₗ[ℝ] EuclideanSpace ℝ (↥I) where
  toFun q := WithLp.toLp 2 fun i => q i.val
  map_add' := by intro x y; ext; rfl
  map_smul' := by intro a x; ext; rfl

def tangentSpace := Qᗮ ⊓ (cutMap Iᶜ).ker

theorem tangent_rank : I.card ≤ finrank ℝ (tangentSpace Q I) + finrank ℝ Q := by
  have hi := (cutMap Iᶜ).finrank_range_add_finrank_ker
  have hj := Qᗮ.finrank_sup_add_finrank_inf_eq (cutMap Iᶜ).ker
  have hk := (Qᗮ ⊔ (cutMap Iᶜ).ker).finrank_le
  have hh := Q.finrank_add_finrank_orthogonal
  have he := (cutMap Iᶜ).range.finrank_le
  have hc := card_le_univ I
  simp only [Channel,finrank_euclideanSpace,Fintype.card_fin,Fintype.card_coe,card_compl] at *
  unfold tangentSpace
  omega

theorem tangent_outside (z : tangentSpace Q I) {i : Fin n} (hi : i ∉ I) :
    (z.val) i = 0 := by
  have he : cutMap Iᶜ z.val = 0 := z.property.2
  exact congrArg (fun y : EuclideanSpace ℝ (↥(Iᶜ)) => y ⟨i,mem_compl.mpr hi⟩) he

theorem tangent_norm (z : tangentSpace Q I) : ‖cutMap I z.val‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change _ = ‖z.val‖^2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change ∑ i : ↥I, ‖z.val i.val‖^2 = _
  rw [← Finset.attach_eq_univ,sum_attach I (fun i => ‖z.val i‖^2)]
  exact sum_subset (subset_univ I) (fun i _ hi => by rw [tangent_outside Q I z hi]; simp)


theorem cut_contract (z : Channel n) : ‖cutMap I z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change ∑ i : ↥I, ‖z i.val‖^2 ≤ _
  rw [← Finset.attach_eq_univ,sum_attach I (fun i => ‖z i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => sq_nonneg _)
end
end GaussianComparison.Attention.Shortcut
