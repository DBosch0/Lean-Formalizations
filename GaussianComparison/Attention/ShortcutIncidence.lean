import GaussianComparison.Attention.ShortcutDesignNull
/-! Paper VII, Section 10. Dimension bound for the projection of regular equations. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Set Module Filter Topology
noncomputable section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

theorem lipschitz_small_image (μ : Measure G) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → G} {K : NNReal} (hf : LipschitzOnWith K f s)
    (hd : finrank ℝ E < finrank ℝ G) : μ (f '' s) = 0 := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  let ν : Measure G := Measure.hausdorffMeasure (finrank ℝ G)
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ ν
  apply le_antisymm _ bot_le
  refine (hf.hausdorffMeasure_image_le (by positivity : (0:ℝ) ≤ finrank ℝ G)).trans ?_
  rw [Real.hausdorffMeasure_of_finrank_lt (E := E) (by exact_mod_cast hd),FunLike.coe_zero,
    Pi.zero_apply,mul_zero]
  exact le_rfl

theorem implicit_small_image (μ : Measure G) [μ.IsAddHaarMeasure] (π : E →L[ℝ] G)
    {f : E → F} {x : E} {A : E →L[ℝ] F} (hx : HasStrictFDerivAt f A x)
    (hr : A.range = ⊤) (hd : finrank ℝ E < finrank ℝ F + finrank ℝ G) :
    ∃ U ∈ 𝓝 x, μ (π '' (U ∩ {y | f y = f x})) = 0 := by
  have hk : finrank ℝ A.ker < finrank ℝ G := by
    have he := A.toLinearMap.finrank_range_add_finrank_ker
    rw [hr,finrank_top] at he
    omega
  let e := hx.implicitToOpenPartialHomeomorph f A hr
  let g := hx.implicitFunction f A hr (f x)
  have hg : HasStrictFDerivAt g A.ker.subtypeL 0 := hx.to_implicitFunction hr
  obtain ⟨K,s,hs,hL⟩ := (π.hasStrictFDerivAt.comp 0 hg).exists_lipschitzOnWith
  have ht : Tendsto e (𝓝 x) (𝓝 (f x,0)) := by
    have he : e x = (f x,0) := hx.implicitToOpenPartialHomeomorph_self hr
    rw [← he]
    exact e.continuousAt (hx.mem_implicitToOpenPartialHomeomorph_source hr)
  have hu : ∀ᶠ y in 𝓝 x, (e y).2 ∈ s := ((continuous_snd.tendsto _).comp ht) hs
  obtain ⟨U,hU,hu'⟩ := (hu.and (hx.eq_implicitFunction hr)).exists_mem
  refine ⟨U,hU,measure_mono_null ?_ (lipschitz_small_image μ hL hk)⟩
  rintro _ ⟨y,⟨hy,hf⟩,rfl⟩
  obtain ⟨hs',he⟩ := hu' y hy
  rw [show f y = f x from hf] at he
  exact ⟨(e y).2,hs',congrArg π he⟩

theorem local_small_projection (μ : Measure G) [μ.IsAddHaarMeasure] (π : E →L[ℝ] G)
    (S : Set E) (hd : finrank ℝ E < finrank ℝ F + finrank ℝ G)
    (h : ∀ x ∈ S, ∃ (f : E → F) (A : E →L[ℝ] F), HasStrictFDerivAt f A x ∧
      A.range = ⊤ ∧ ∀ᶠ y in 𝓝 x, y ∈ S → f y = f x) :
    μ (π '' S) = 0 := by
  have hu (x : E) : ∃ U ∈ 𝓝 x, x ∈ S → μ (π '' (U ∩ S)) = 0 := by
    by_cases hx : x ∈ S
    · obtain ⟨f,A,hf,hr,he⟩ := h x hx
      obtain ⟨U,hU,hh⟩ := implicit_small_image μ π hf hr hd
      refine ⟨U ∩ {y | y ∈ S → f y = f x},inter_mem hU he,fun _ => ?_⟩
      apply measure_mono_null _ hh
      apply image_mono
      intro y hy
      exact ⟨hy.1.1,hy.1.2 hy.2⟩
    · exact ⟨univ,univ_mem,fun h' => (hx h').elim⟩
  choose U hU hu' using hu
  obtain ⟨t,ht,hts,hc⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover
    U (fun x _ => hU x)
  let := ht.to_subtype
  refine measure_mono_null ?_ (measure_iUnion_null (fun i : t => hu' i.val (hts _ i.property)))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,x,⟨hi',hx⟩,rfl⟩

theorem regular_zero_projection (μ : Measure G) [μ.IsAddHaarMeasure] (π : E →L[ℝ] G)
    (f : E → F) (hd : finrank ℝ E < finrank ℝ F + finrank ℝ G) :
    μ (π '' {x | f x = 0 ∧ ∃ A : E →L[ℝ] F, HasStrictFDerivAt f A x ∧ A.range = ⊤}) = 0 := by
  apply local_small_projection μ π _ hd
  rintro x ⟨hx,A,ha,hr⟩
  refine ⟨f,A,ha,hr,Eventually.of_forall ?_⟩
  intro y hy
  exact hy.1.trans hx.symm

theorem countable_zero_projection {ι : Type*} [Countable ι]
    (μ : Measure G) [μ.IsAddHaarMeasure] (π : E →L[ℝ] G)
    (S : Set E) (f : ι → E → F) (hd : finrank ℝ E < finrank ℝ F + finrank ℝ G)
    (h : ∀ x ∈ S, ∃ i, f i x = 0 ∧ ∃ A : E →L[ℝ] F,
      HasStrictFDerivAt (f i) A x ∧ A.range = ⊤) :
    μ (π '' S) = 0 := by
  apply measure_mono_null _ (measure_iUnion_null fun i => regular_zero_projection μ π (f i) hd)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := h x hx
  exact mem_iUnion.mpr ⟨i,x,hi,rfl⟩

end
end GaussianComparison.Attention.Shortcut
