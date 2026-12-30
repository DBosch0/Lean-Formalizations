import Mathlib

namespace GaussianComparison.Quant.PathChoice
open Filter Topology MeasureTheory Set
noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] {J : Type*} [Countable J] [Nonempty J]
    (fail : ∀ n, J → ℝ → Set (Ω n))
    (support event : ∀ n, Set (Ω n))

theorem choose (hs : ∀ n, (μ n).real (support n)ᶜ = 0)
    (hf : ∀ j, ∀ δ > 0, Tendsto (fun n => (μ n).real (fail n j δ)) atTop (𝓝 0))
    (hm : ∀ n j, Antitone (fail n j))
    {ε : ℝ} (he : 0 < ε) (hb : ∃ᶠ n in atTop, ε ≤ (μ n).real (event n)) :
    ∃ (φ : ℕ → ℕ) (x : ∀ n, Ω (φ n)), Tendsto φ atTop atTop ∧
      (∀ n, x n ∈ support (φ n) ∩ event (φ n)) ∧
      ∀ j, ∀ δ > 0, ∀ᶠ n in atTop, x n ∉ fail (φ n) j δ := by
  obtain ⟨q,hq⟩ := exists_surjective_nat J
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have hδ (k) : 0 < δ k := by unfold δ; positivity
  have h (k : ℕ) : ∃ n, ∃ x : Ω n, k ≤ n ∧ x ∈ support n ∩ event n ∧
      ∀ i < k, x ∉ fail n (q i) (δ k) := by
    have ht : Tendsto (fun n => ∑ i ∈ Finset.range k, (μ n).real (fail n (q i) (δ k)))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range k) (fun i _ => hf (q i) _ (hδ k))
    obtain ⟨n,hn,hk,hv⟩ := (hb.and_eventually
      ((eventually_ge_atTop k).and (ht.eventually (gt_mem_nhds he)))).exists
    refine ⟨n,?_⟩
    by_contra! hx
    have hh : event n ⊆ (support n)ᶜ ∪ ⋃ i ∈ Finset.range k, fail n (q i) (δ k) := by
      intro x he'
      by_cases h' : x ∈ support n
      · obtain ⟨i,hi,hm⟩ := hx x hk ⟨h',he'⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hm⟩)
      exact Or.inl h'
    have hu := (measureReal_mono (μ:=μ n) hh).trans (measureReal_union_le _ _)
    rw [hs,zero_add] at hu
    exact hv.not_ge (hn.trans (hu.trans (measureReal_biUnion_finset_le _ _)))
  choose φ x hφ hx hh using h
  refine ⟨φ,x,tendsto_atTop_mono hφ tendsto_id,hx,?_⟩
  intro j u hu
  obtain ⟨i,rfl⟩ := hq j
  have ht : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop i,ht.eventually (gt_mem_nhds hu)] with n hn hd
  exact fun h' => hh n i hn (hm _ _ hd.le h')

end
end GaussianComparison.Quant.PathChoice
