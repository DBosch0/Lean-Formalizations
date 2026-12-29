import GaussianComparison.Attention.ShortcutEdgeCover

namespace GaussianComparison.Attention.Shortcut
open Real Set MeasureTheory
noncomputable section

theorem edge_patch_compact (i r : ℕ) : IsCompact (edgePatch i r) := by
  have h (a b : ℝ) : IsCompact (edgePair a b) :=
    (IsCompact.prod isCompact_Icc isCompact_Icc).union (IsCompact.prod isCompact_Icc isCompact_Icc)
  simp only [edgePatch]
  split
  · exact h _ _
  · exact (h _ _).union (h _ _)

theorem edge_rect_area (a b : ℝ) : volume.real (edgeRect a b) = 1/768^2 := by
  change (volume.prod volume).real (edgeInterval a ×ˢ edgeInterval b) = _
  have hi (x : ℝ) : volume.real (edgeInterval x) = 1/768 := by
    rw [edgeInterval,volume_real_Icc,max_eq_left (by linarith)]
    ring
  rw [measureReal_prod_prod,hi,hi]
  norm_num

theorem edge_patch_area (i r : ℕ) :
    volume.real (edgePatch i r) ≤ 2/768^2 * (if edgeJ i r = i then 1 else 2 : ℕ) := by
  have hi (a b : ℝ) : volume.real (edgePair a b) ≤ 2/768^2 := by
    refine (measureReal_union_le _ _).trans ?_
    rw [edge_rect_area,edge_rect_area]
    norm_num
  simp only [edgePatch]
  split
  · simpa using hi (↑i) (↑r-i)
  · refine (measureReal_union_le _ _).trans ?_
    push_cast
    linarith [hi i (↑r-i),hi (↑r-i) i]

def edgeMajor (t : Bool) (i r : ℕ) : Fields → ℝ :=
  (edgePatch i r).indicator (fun _ => edgeScale t * edgeNode t i r)

theorem edge_major_nonneg (t : Bool) (i r : ℕ) (z : Fields) :
    0 ≤ edgeMajor t i r z :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (edge_scale_pos t).le (Nat.cast_nonneg _)) _

theorem edge_major_integrable (t : Bool) (i r : ℕ) : Integrable (edgeMajor t i r) := by
  have hc := edge_patch_compact i r
  exact (integrable_indicator_iff hc.measurableSet).mpr
    (continuous_const.continuousOn.integrableOn_compact hc)

theorem edge_major_integral (t : Bool) (i r : ℕ) :
    (∫ z, edgeMajor t i r z) ≤ (2/768^2 * edgeScale t) * (edgeWeight i * edgeCell t i r : ℕ) := by
  rw [edgeMajor,integral_indicator (edge_patch_compact i r).measurableSet,
    setIntegral_const,smul_eq_mul,edge_node_eq,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (edge_patch_area i r)
    (mul_nonneg (edge_scale_pos t).le (Nat.cast_nonneg _))).trans_eq ?_
  ring

theorem edge_loop_eq (t : Bool) (i n : ℕ) :
    edgeLoop t i n = ∑ r ∈ Finset.range n, edgeCell t i r := by
  induction n with
  | zero => simp [edgeLoop]
  | succ n ih => rw [Finset.sum_range_succ,← ih]; rfl


def edgeRowMajor (t : Bool) (i : ℕ) (z : Fields) :=
  ∑ r ∈ Finset.range (2*i+1), edgeMajor t i r z

theorem edge_row_nonneg (t : Bool) (i : ℕ) (z : Fields) : 0 ≤ edgeRowMajor t i z :=
  Finset.sum_nonneg (fun _ _ => edge_major_nonneg _ _ _ _)

theorem edge_row_integrable (t : Bool) (i : ℕ) : Integrable (edgeRowMajor t i) :=
  integrable_finsetSum _ (fun _ _ => edge_major_integrable _ _ _)

theorem edge_row_integral (t : Bool) (i : ℕ) :
    (∫ z, edgeRowMajor t i z) ≤ 2/768^2 * edgeScale t * edgeRow t i := by
  unfold edgeRowMajor
  rw [integral_finsetSum _ (fun _ _ => edge_major_integrable _ _ _)]
  refine (Finset.sum_le_sum (fun r _ => edge_major_integral t i r)).trans_eq ?_
  rw [← Finset.mul_sum,← Nat.cast_sum,← Finset.mul_sum,← edge_loop_eq]
  rfl

theorem edge_integral_sum (t : Bool) :
    (∫ z in box2 2.5, edgeIntegrand t z) ≤
      2/768^2 * edgeScale t * (∑ i ∈ Finset.range 1921, edgeRow t i : ℕ) := by
  rw [← integral_indicator (show MeasurableSet (box2 2.5) from
    measurableSet_Icc.prod measurableSet_Icc)]
  let f := fun z => ∑ i ∈ Finset.range 1921, edgeRowMajor t i z
  have hi : Integrable f := integrable_finsetSum _ (fun _ _ => edge_row_integrable _ _)
  have hn (z : Fields) : 0 ≤ f z := Finset.sum_nonneg (fun _ _ => edge_row_nonneg _ _ _)
  refine le_trans (integral_mono_of_nonneg ?_ hi ?_) ?_
  · exact ae_of_all _ (Set.indicator_nonneg (fun z _ =>
      mul_nonneg (by unfold density2; positivity) (edge_function_range t z).1))
  · refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ box2 2.5
    · rw [Set.indicator_of_mem hz]
      obtain ⟨i,hi',r,hr,hz'⟩ := edge_cover hz
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => edgeRowMajor t j z)
        (fun _ _ => edge_row_nonneg _ _ _) (Finset.mem_range.mpr (by omega : i < 1921)))
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => edgeMajor t i j z)
        (fun _ _ => edge_major_nonneg _ _ _ _) (Finset.mem_range.mpr (by omega : r < 2*i+1)))
      rw [edgeMajor,Set.indicator_of_mem hz']
      exact edge_patch_bound t hi' hr hz'
    · rw [Set.indicator_of_notMem hz]
      exact hn z
  · unfold f
    rw [integral_finsetSum _ (fun _ _ => edge_row_integrable _ _),Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun _ _ => edge_row_integral _ _)

end
end GaussianComparison.Attention.Shortcut
