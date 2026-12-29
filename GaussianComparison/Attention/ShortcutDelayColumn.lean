import GaussianComparison.Attention.ShortcutDelayInnovation
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap InnerProductSpace Real MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n)) (A M : ChannelMap E n)
  (Y : Fin n → E) (v u w : E) {d C R β ζ : ℝ}

theorem channel_selected (hc : 1 ≤ C) (hz : 2*β ≤ ζ)
    (h : ManyIn {p | responsiveRow d C R v u w p} ζ (channelPairs M Y)) :
    ∃ I : Finset (Fin n), 2*β*n ≤ I.card ∧ ∀ i ∈ I, ∃ g,
      selectedRow (axisWeight Y d) (fun j => teacherDiag (axisPair Y v (M v) j))
        (fun j => teacherDiag (axisPair Y v (M v) j).swap) (axisRead Y u w)
        g (C*R) ((1/2:ℝ) • M w) i := by
  obtain ⟨I,hi,hj⟩ := h
  refine ⟨I,(mul_le_mul_of_nonneg_right hz (by positivity)).trans hi,?_⟩
  intro i ii
  have hh := hj i ii
  simp only [Set.mem_ofPred_eq,responsiveRow,sum_read,diff_read,pair_weight,pair_read] at hh
  obtain ⟨hl,g,hg⟩ := hh
  have he : exp (-((C*R)^2)) ≤ exp (-(C*R^2)) := by
    rw [exp_le_exp,mul_pow]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C^2) (sq_nonneg _))
  have hs : ((1/2:ℝ) • M w) i = M w i/2 := by simp [div_eq_mul_inv,mul_comm]
  refine ⟨g,?_⟩
  unfold selectedRow
  rw [hs]
  exact ⟨le_trans (le_add_of_nonneg_left (abs_nonneg _)) hl,
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) hl,he.trans hg⟩

theorem column_fields (hv : v ∈ P) (z : Channel n) :
    let B := freeBlock (enlarge P w) Q (addColumn P Q A w z) M
    B v = A v ∧ (1/2:ℝ) • B w =
      exposedField Q ((1/2:ℝ) • A w) ‖Pᗮ.starProjection w‖ z := by
  dsimp only
  constructor
  · rw [← block_column,block_weight _ _ _ _ _ hv]
  · rw [column_answer,smul_add,smul_smul,exposedField,show
      (1/2:ℝ)*‖Pᗮ.starProjection w‖ = ‖Pᗮ.starProjection w‖/2 by ring]

theorem axis_bounded (h : SparseDesign (sampleDesign v d (channelPairs M Y)) 0)
    (i : Fin n) : |axisWeight Y d i| ≤ 1 := by
  rw [← pair_weight M]
  obtain ⟨_,_,hl,hu⟩ := h.bounded i
  exact abs_le.mpr ⟨le_trans (by norm_num) hl,hu⟩

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem fixed_risk (r : ℝ) (h : SparseDesign (sampleDesign v d (channelPairs M Y)) 0)
    (hv : v ∈ P) (ha : Revealed P Q A) (ht : 0 < ‖Pᗮ.starProjection w‖)
    (hd : 4 ≤ d) (he : (finrank ℝ E:ℝ) = d) (hu : (n:ℝ) ≤ 9*d)
    (hc : 1 ≤ C) (hr : 1 ≤ R) (hp : 0 < β) (hb : β ≤ 0.0000000001)
    (hz : 2*β ≤ ζ) (hn : 10 ≤ β*n)
    (hk : 10*(max (finrank ℝ Q) (finrank ℝ (knownSpan P Q A w u)):ℝ) ≤ β*n)
    (hw : (finrank ℝ (knownSpan P Q A w u):ℝ) ≤ d/2)
    {S : Set (ChannelMap E n)} (hs : MeasurableSet S)
    (hf : ∀ N, let L := freeBlock P Q A N
               L ∈ S → ManyIn {p | responsiveRow d C R v u w p} ζ (channelPairs L Y) ∧
               infDist (update (sampleDesign v d (channelPairs L Y)) r u w)
                 (enlarge P w : Set E) <
               exp (-40)*(‖Pᗮ.starProjection w‖*exp (-2*slabCost β (C*R))/20)) :
    blockRisk P Q A S ≤ exp (-5*n)+exp (-5*d) := by
  let W := knownSpan P Q A w u
  let b := (1/2:ℝ) • A w
  let τ := ‖Pᗮ.starProjection w‖
  let H := τ*exp (-2*slabCost β (C*R))
  let f := fun z => channelScores Y v u w d (A v) (exposedField Q b τ z)
  let B := fun z => addColumn P Q A w z
  let F := fun z N => freeBlock (enlarge P w) Q (B z) N
  let D := {z | (∃ N, F z N ∈ S) ∧ ∀ g, weakScore Q W (diffTranspose Y) g H (f z g)}
  have hf' (z N) (hh : F z N ∈ S) := by
    have ht' := hf (replaceColumn (freshAxis P w) z N)
    dsimp only at ht'
    rw [block_column] at ht'
    exact ht' hh
  have hD : (stdGaussian (Channel n)).real D ≤ exp (-5*n) := by
    refine score_union Q W (diffTranspose Y) b τ (axisWeight Y d)
      (fun j => teacherDiag (axisPair Y v (A v) j))
      (fun j => teacherDiag (axisPair Y v (A v) j).swap) (axisRead Y u w)
      h (diff_restrict M Y v d) (one_le_mul_of_one_le_of_one_le hc hr) ht
      (fun i => ⟨axis_bounded M Y v h i,diag_range _,diag_range _⟩) hp hb hn hk ?_ (fun z hz' => hz'.2)
    intro z hz'
    obtain ⟨N,hN⟩ := hz'.1
    have hj := channel_selected (F z N) Y v u w hc hz (hf' z N hN).1
    obtain ⟨hv',hw'⟩ := column_fields P Q A N v w hv z
    unfold F B at hj
    rw [hv',hw'] at hj
    exact hj
  refine le_trans (block_column_risk P Q A hs w D (exp_pos (-5*d)).le ?_) (add_le_add_left hD _)
  intro z hz'
  by_cases hx : ∃ N, F z N ∈ S
  · have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith [h.many])
    have hg : ¬ ∀ g : Bool, weakScore Q W (diffTranspose Y) g H
        (if g then f z true else f z false) := by
      intro hh
      exact hz' ⟨hx,fun g => by cases g <;> exact hh _⟩
    refine innovation_risk Q W (f z false) (f z true) (enlarge P w) (B z) Y v u w r
      hn' hu (by unfold H τ; positivity) hd he hw hg (known_includes P Q A w u)
      (known_includes P Q A w u (enlarge_self P w)) (enlarge_self _ _)
      (known_transpose P Q A w u _ ha z) hs ?_
    intro N
    dsimp only
    intro hN
    obtain ⟨hv',hw'⟩ := column_fields P Q A N v w hv z
    refine ⟨?_,?_,(hf' z N hN).2⟩ <;> unfold delayScore B <;> rw [hv',hw']
  · have hem : F z ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem fun N hh => hx ⟨N,hh⟩
    change (channelNoise E n).real (F z ⁻¹' S) ≤ _
    rw [hem,measureReal_empty]
    exact (exp_pos _).le
end
end GaussianComparison.Attention.Shortcut
