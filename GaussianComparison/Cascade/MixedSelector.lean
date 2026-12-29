import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.Basic

open Set Filter Topology
namespace GaussianComparison.Cascade

/-- A continuous choice in the convex hull of lifted near-minimizers. -/
theorem mixed_selector {X A : Type*} [MetricSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (hk : IsCompact K) (hn : K.Nonempty)
    {D : Set X} (hd : IsCompact D) (T J : A → X → ℝ)
    (ht : ContinuousOn (fun p : A × X => T p.1 p.2) (K ×ˢ D))
    (hj : ContinuousOn (fun p : A × X => J p.1 p.2) (K ×ˢ D))
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : X → A × ℝ, ContinuousOn g D ∧ ∀ x ∈ D,
      g x ∈ convexHull ℝ ((fun a => (a,T a x)) '' {a ∈ K | ∀ b ∈ K, J a x ≤ J b x + ε}) := by
  classical
  have : CompactSpace D := isCompact_iff_compactSpace.mp hd
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let H := fun x : D => convexHull ℝ
    ((fun a => (a,T a x)) '' {a ∈ K | ∀ b ∈ K, J a x ≤ J b x + ε})
  have hs : ∃ g : C(D,A × ℝ), ∀ x, g x ∈ H x := by
    refine exists_continuous_forall_mem_convex_of_local (fun x => convex_convexHull _ _) ?_
    intro x
    have hc : ContinuousOn (fun a => J a x) K :=
      hj.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ha => ⟨ha,x.2⟩)
    obtain ⟨a,ha,hm⟩ := hk.exists_isMinOn hn hc
    have haJ : Continuous (fun y : D => J a y) :=
      hj.comp_continuous (continuous_const.prodMk continuous_subtypeVal) fun y => ⟨ha,y.2⟩
    have haT : Continuous (fun y : D => T a y) :=
      ht.comp_continuous (continuous_const.prodMk continuous_subtypeVal) fun y => ⟨ha,y.2⟩
    have hbJ : Continuous (fun z : D × K => J z.2 z.1) :=
      hj.comp_continuous ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst)) fun z => ⟨z.2.2,z.1.2⟩
    let B := {z : D × K | J z.2 z.1 + ε ≤ J a z.1}
    have hB : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace _
      (isClosed_le (hbJ.add continuous_const) (haJ.comp continuous_fst))
    refine ⟨_,hB.isOpen_compl.mem_nhds ?_,fun y => (a,T a y),
      (continuous_const.prodMk haT).continuousOn,?_⟩
    · rintro ⟨⟨y,b⟩,hy,hxy⟩
      change y = x at hxy
      subst y
      exact (lt_add_of_le_of_pos (hm b.2) he).not_ge hy
    · intro y hy
      refine subset_convexHull ℝ _ ⟨a,⟨ha,fun b hb => le_of_not_ge ?_⟩,rfl⟩
      intro h
      exact hy ⟨(y,⟨b,hb⟩),h,rfl⟩
  obtain ⟨g,hg⟩ := hs
  refine ⟨fun x => if h : x ∈ D then g ⟨x,h⟩ else 0,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · convert g.continuous using 1
    ext x <;> simp [x.2]
  · intro x hx
    simpa only [dite_eq_left hx] using hg ⟨x,hx⟩
end GaussianComparison.Cascade
