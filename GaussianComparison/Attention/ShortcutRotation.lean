import GaussianComparison.Attention.ShortcutMeasurable

/-! Paper VII, Theorem 6.4. Residual cancellation by rotations fixing the teacher. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u : E}

def transversePart (v x : E) := x - ⟪v,x⟫_ℝ • v

theorem high_transverse {M : E →ₗ[ℝ] E} (h : M.IsSymmetric) (s : ℝ) (hv : ‖v‖ = 1) :
    ‖transversePart v (highPart h s v)‖^2 ≤ 1/4 := by
  have he : ⟪v,highPart h s v⟫_ℝ = ‖highPart h s v‖^2 := by
    rw [← high_pair h s,real_inner_self_eq_norm_sq]
  rw [← real_inner_self_eq_norm_sq]
  simp only [transversePart,inner_sub_right,inner_sub_left,inner_smul_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hv,real_inner_comm v (highPart h s v),he]
  nlinarith [sq_nonneg (‖highPart h s v‖^2-1/2)]

variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E}

def FixingLaw (μ : Measure Ω) (v : E) (X : Ω → E) : Prop :=
  ∀ R : E ≃ₗᵢ[ℝ] E, R v = v →
    ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ ∀ ω, X (T ω) = R (X ω)

omit [IsProbabilityMeasure μ] in
theorem rotate_inner (hx : Measurable X) (hr : FixingLaw μ v X) {w : E}
    (hu : ⟪v,u⟫_ℝ = 0) (hw : ⟪v,w⟫_ℝ = 0) (he : ‖u‖ = ‖w‖) :
    (∫ ω, ⟪w,X ω⟫_ℝ^2 ∂μ) = ∫ ω, ⟪u,X ω⟫_ℝ^2 ∂μ := by
  let R := (Submodule.span ℝ ({u-w} : Set E))ᗮ.reflection
  have hR : R u = w := Submodule.reflection_sub he
  have hV : R v = v := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm,inner_sub_right,hu,hw,sub_zero]
  obtain ⟨T,hT,ht⟩ := hr R hV
  have hm : Measurable (fun ω => ⟪w,X ω⟫_ℝ^2) := by fun_prop
  have hi := integral_map hT.measurable.aemeasurable (hm.aestronglyMeasurable (μ := μ.map T))
  rw [hT.map_eq] at hi
  rw [hi]
  simp only [ht,← hR,R.inner_map_map]

theorem overlap_square_int (hx : Measurable X) {B : ℝ} (hb : ∀ ω, ‖X ω‖ ≤ B) (u : E) :
    Integrable (fun ω => ⟪u,X ω⟫_ℝ^2) μ := by
  apply (integrable_const ((‖u‖*B)^2)).mono'
  · exact (show Measurable (fun ω => ⟪u,X ω⟫_ℝ^2) by fun_prop).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _))) 2

theorem rotation_average (hx : Measurable X) (hr : FixingLaw μ v X)
    (hv : ‖v‖ = 1) (hu : ⟪v,u⟫_ℝ = 0) (hb : ∀ ω, ‖X ω‖ ≤ 1)
    {B : ℝ} (ht : ∀ ω, ‖transversePart v (X ω)‖^2 ≤ B) :
    ((finrank ℝ E : ℝ)-1)*(∫ ω, ⟪u,X ω⟫_ℝ^2 ∂μ) ≤ ‖u‖^2 * B := by
  let K := (Submodule.span ℝ ({v} : Set E))ᗮ
  let b := stdOrthonormalBasis ℝ K
  let e := K.subtypeₗᵢ ∘ b
  have ho := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hd : (finrank ℝ K : ℝ) = (finrank ℝ E : ℝ) - 1 := by
    have h := (Submodule.span ℝ ({v} : Set E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (show v ≠ 0 by intro h; simp [h] at hv)] at h
    have hh : 1 + (finrank ℝ K : ℝ) = finrank ℝ E := by exact_mod_cast h
    linarith
  have he (i) : ⟪v,e i⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
  let f := fun i ω => ⟪‖u‖ • e i,X ω⟫_ℝ^2
  have ha (i) : (∫ ω, f i ω ∂μ) = ∫ ω, ⟪u,X ω⟫_ℝ^2 ∂μ := by
    apply rotate_inner hx hr hu
    · rw [inner_smul_right,he,mul_zero]
    · rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),ho.1 i,mul_one]
  have hi (i) : Integrable (f i) μ := overlap_square_int hx hb _
  have hsum (ω) : ∑ i, f i ω ≤ ‖u‖^2 * B := by
    have hs := ho.sum_inner_products_le (s := Finset.univ) (transversePart v (X ω))
    change ∑ i, ‖⟪e i,transversePart v (X ω)⟫_ℝ‖^2 ≤ _ at hs
    have hj (i) : ⟪e i,v⟫_ℝ = 0 := (real_inner_comm _ _).trans (he i)
    simp only [transversePart,inner_sub_right,inner_smul_right,hj,mul_zero,sub_zero,
      Real.norm_eq_abs,sq_abs] at hs
    simp only [f,real_inner_smul_left,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.trans (ht ω)) (sq_nonneg _)
  have h := integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _) hsum
  rw [integral_finsetSum _ (fun i _ => hi i)] at h
  simpa only [ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    hd,integral_const,probReal_univ,one_smul] using h


def OperatorLaw (μ : Measure Ω) (v : E) (M : Ω → E →ₗ[ℝ] E) : Prop :=
  ∀ R : E ≃ₗᵢ[ℝ] E, R v = v →
    ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ ∀ ω x, M (T ω) (R x) = R (M ω x)

variable {L : Ω → E →ₗ[ℝ] E}

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem high_fixing (h : ∀ ω, (L ω).IsSymmetric) (hr : OperatorLaw μ v L) (s : ℝ) :
    FixingLaw μ v (fun ω => highPart (h ω) s v) := by
  intro R hR
  obtain ⟨T,hT,ht⟩ := hr R hR
  refine ⟨T,hT,fun ω => ?_⟩
  have he : highPart (h (T ω)) s (R v) = R (highPart (h ω) s v) :=
    spectral_intertwine (h ω) (h (T ω)) _ R.toLinearEquiv.toLinearMap (ht ω) v
  rwa [hR] at he

theorem high_overlap (h : ∀ ω, (L ω).IsSymmetric) (hl : ∀ x, Measurable (fun ω => L ω x))
    (hr : OperatorLaw μ v L) (s : ℝ) (hv : ‖v‖ = 1) (hu : ⟪v,u⟫_ℝ = 0) :
    ((finrank ℝ E : ℝ)-1)*(∫ ω, ⟪u,highPart (h ω) s v⟫_ℝ^2 ∂μ) ≤ ‖u‖^2/4 := by
  rw [div_eq_mul_one_div]
  exact rotation_average (measurable_high hl h s measurable_const) (high_fixing h hr s) hv hu
    (fun ω => (high_norm (h ω) s v).trans hv.le) (fun ω => high_transverse (h ω) s hv)

theorem initial_failure (h : ∀ ω, (L ω).IsSymmetric) (hl : ∀ x, Measurable (fun ω => L ω x))
    (hr : OperatorLaw μ v L) (s : ℝ) (hv : ‖v‖ = 1) (hu : ⟪v,u⟫_ℝ = 0)
    {c a ε : ℝ} (hc : 0 < c) (ha : 0 < a) (he : 0 ≤ ε)
    (hd : 1 < (finrank ℝ E : ℝ)) :
    μ.real {ω | a ≤ ‖highPart (h ω) s v‖ ∧
      ‖highPart (h ω) s (ε • (c • v + u))‖ < (c*a^2/2)*ε} ≤
      ‖u‖^2 / (((finrank ℝ E:ℝ)-1)*c^2*a^4) := by
  have hi := overlap_square_int (μ := μ)
    (measurable_high hl h s (v := fun _ => v) measurable_const)
    (fun ω => (high_norm (h ω) s v).trans hv.le) u
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hi ((c*a^2/2)^2)
  apply le_trans (b := μ.real {ω | (c*a^2/2)^2 ≤ ⟪u,highPart (h ω) s v⟫_ℝ^2})
  · refine measureReal_mono ?_
    intro ω hω
    obtain ⟨hv',hf⟩ := hω
    have hn := lt_of_not_ge fun hl' =>
      hf.not_ge (initial_observation (h ω) hv hc.le ha.le he hv' hl')
    change (c*a^2/2)^2 ≤ ⟪u,highPart (h ω) s v⟫_ℝ^2
    rw [← sq_abs ⟪u,highPart (h ω) s v⟫_ℝ]
    apply pow_le_pow_left₀ (by positivity)
    linarith [neg_le_abs ⟪u,highPart (h ω) s v⟫_ℝ]
  · have hd' := sub_pos.mpr hd
    rw [le_div_iff₀ (by positivity)]
    have hb := (mul_le_mul_of_nonneg_left hm hd'.le).trans (high_overlap h hl hr s hv hu)
    linarith only [hb]

end
end GaussianComparison.Attention.Shortcut
