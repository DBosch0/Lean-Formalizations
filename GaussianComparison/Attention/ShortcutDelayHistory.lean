import GaussianComparison.Attention.ShortcutDelaySlice
import GaussianComparison.Attention.ShortcutDelayDistance
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {P : Submodule ℝ E} {Q : Submodule ℝ (Channel n)}
  {A : ChannelMap E n} {t : ℕ} {v : E}

structure QueryRun (v : E) (n : ℕ) where
  path : ChannelMap E n → ℕ → E
  start : ∀ M M', path M 0 = path M' 0
  score : ChannelMap E n → ℕ → Channel n
  score_fixed : ∀ M M' i, M v = M' v → path M i = path M' i →
    M (path M i) = M' (path M' i) → score M i = score M' i
  step : ∀ M M' i, M v = M' v → path M i = path M' i →
    M (path M i) = M' (path M' i) →
    adjoint M (score M i) = adjoint M' (score M i) → path M (i+1) = path M' (i+1)

structure Past (L : QueryRun v n) (t : ℕ) (P : Submodule ℝ E)
    (Q : Submodule ℝ (Channel n)) (A : ChannelMap E n) : Prop where
  known : Revealed P Q A
  size : finrank ℝ Q ≤ t
  space : historySpace v (L.path A) t = P
  fixed : ∀ M i, i ≤ t → L.path (freeBlock P Q A M) i = L.path A i

omit [FiniteDimensional ℝ E] in
theorem history_next (v : E) (w : ℕ → E) (t : ℕ) :
    historySpace v w (t+1) = enlarge (historySpace v w t) (w t) := by
  have he : insert v (w '' Set.Iio (t+1)) =
      insert v (w '' Set.Iio t) ∪ {w t} := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_image,Set.mem_Iio,Set.mem_union,Set.mem_singleton_iff]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
      · exact Or.inr rfl
      exact Or.inl (Or.inr ⟨j,hl,rfl⟩)
    · rintro ((rfl|⟨j,hj,rfl⟩)|rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨j,by omega,rfl⟩
      · exact Or.inr ⟨t,by omega,rfl⟩
  unfold historySpace enlarge
  rw [he,Submodule.span_union]

omit [FiniteDimensional ℝ E] in
theorem history_same {w z : ℕ → E} (v : E) (h : ∀ i < t, w i = z i) :
    historySpace v w t = historySpace v z t := by
  unfold historySpace
  rw [Set.EqOn.image_eq (show Set.EqOn w z (Set.Iio t) from fun i hi => h i hi)]

variable {L : QueryRun v n}

theorem Past.teacher (h : Past L t P Q A) : v ∈ P := by
  rw [← h.space]
  exact Submodule.subset_span (Set.mem_insert _ _)

theorem Past.next (h : Past L t P Q A) (z : Channel n) (y : E) :
    let w := L.path A t
    let B := addColumn P Q A w z
    let a := L.score B t
    Past L (t+1) (enlarge P w) (enlarge Q a) (addRow (enlarge P w) Q B a y) := by
  intro w B a
  let P' := enlarge P w
  let Q' := enlarge Q a
  let C := addRow P' Q B a y
  have hc (M) (i) (hi : i ≤ t) : L.path (freeBlock P' Q B M) i = L.path A i := by
    have hh := h.fixed (replaceColumn (freshAxis P w) z M) i hi
    rw [block_column] at hh
    exact hh
  have hr (M) (i) (hi : i ≤ t) : L.path (freeBlock P' Q' C M) i = L.path A i := by
    have hh := hc (replaceRow (freshAxis Q a) y M) i hi
    rw [block_row] at hh
    exact hh
  have h₀ (S : Submodule ℝ E) (T : Submodule ℝ (Channel n)) (Z : ChannelMap E n) :
      freeBlock S T Z 0 = Z := by ext; simp [freeBlock]
  have hB : L.path B t = w := by simpa only [h₀] using hc 0 t le_rfl
  have hC (i) (hi : i ≤ t) : L.path C i = L.path A i := by simpa only [h₀] using hr 0 i hi
  refine ⟨revealed_row _ _ _ _ (revealed_column _ _ _ _ h.known _) _,
    (enlarge_rank _ _).trans (Nat.succ_le_succ h.size),?_,?_⟩
  · rw [history_same v (fun i hi => hC i (Nat.le_of_lt_succ hi)),history_next,h.space]
  · intro M i hi
    change L.path (freeBlock P' Q' C M) i = L.path C i
    rcases (Nat.le_succ_iff.mp hi) with he|rfl
    · exact (hr M i he).trans (hC i he).symm
    symm
    apply L.step
    · exact (block_weight _ _ _ _ _ ((show P ≤ P' from le_sup_left) h.teacher)).symm
    · exact (hC t le_rfl).trans (hr M t le_rfl).symm
    · rw [hC t le_rfl,hr M t le_rfl]
      exact (block_weight _ _ _ _ _ (enlarge_self P w)).symm
    · have heq : L.score C t = a := by
        apply L.score_fixed
        · have hv : v ∈ P' := (show P ≤ P' from le_sup_left) h.teacher
          unfold C addRow
          rw [add_apply,InnerProductSpace.rankOne_apply,P'ᗮ.inner_starProjection_left_eq_right,
            unseen_zero P' hv,inner_zero_right,zero_smul,add_zero]
        · exact (hC t le_rfl).trans hB.symm
        · rw [hC t le_rfl,hB]
          unfold C addRow
          rw [add_apply,InnerProductSpace.rankOne_apply,P'ᗮ.inner_starProjection_left_eq_right,
            unseen_zero P' (enlarge_self P w),inner_zero_right,zero_smul,add_zero]
      rw [heq]
      exact (block_score _ _ _ _ _ (enlarge_self Q a)).symm


theorem initial_past (L : QueryRun v n) (z : Channel n) :
    Past L 0 (enlarge ⊥ v) ⊥ (addColumn ⊥ ⊥ 0 v z) := by
  refine ⟨revealed_column _ _ _ _ (by intro x _; simp) _,by simp,?_,
    fun _ i hi => by rw [Nat.eq_zero_of_le_zero hi]; apply L.start⟩
  simp [historySpace,enlarge]

open MeasureTheory ProbabilityTheory
variable [MeasurableSpace E] [BorelSpace E]

theorem adaptive_bound (L : QueryRun v n) {r : ℝ} (hr : 0 ≤ r)
    {S : Set (ChannelMap E n)} (hs : MeasurableSet S)
    (h : ∀ P Q A, Past L t P Q A → blockRisk P Q A S ≤ r) :
    (channelNoise E n).real S ≤ r := by
  induction t with
  | zero =>
    have hi := block_column_risk (E := E) ⊥ ⊥ 0 hs v ∅ hr
      (fun z _ => h _ _ _ (initial_past L z))
    have he : freeBlock (⊥ : Submodule ℝ E) (⊥ : Submodule ℝ (Channel n)) 0 = id := by
      funext M
      apply ContinuousLinearMap.ext
      intro x
      simp [freeBlock]
      rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ E)),Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]
    simpa only [blockRisk,he,Set.preimage_id,measureReal_empty,zero_add] using hi
  | succ t ih =>
    apply ih
    intro P Q A hp
    have hi := block_column_risk P Q A hs (L.path A t) ∅ hr (fun z _ => by
      let B := addColumn P Q A (L.path A t) z
      simpa only [measureReal_empty,zero_add] using
        block_row_risk (enlarge P (L.path A t)) Q B hs (L.score B t) ∅ hr
          (fun y _ => h _ _ _ (hp.next z y)))
    simpa only [measureReal_empty,zero_add] using hi

end
end GaussianComparison.Attention.Shortcut
