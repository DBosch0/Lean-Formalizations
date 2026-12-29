import GaussianComparison.Attention.ShortcutDelayKnown
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap InnerProductSpace Real MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (Q : Submodule ℝ (Channel n)) (W : Submodule ℝ E)
  (D : Channel n →ₗ[ℝ] E) (a c : Channel n) {d R : ℝ}

theorem innovation_size (hn : 0 < n) (hu : (n:ℝ) ≤ 9*d) (hr : 0 ≤ R)
    (h : ¬ ∀ g : Bool, weakScore Q W D g R (if g then c else a)) :
    R/20 ≤ ‖(2/(n:ℝ)) • Wᗮ.starProjection (D c)‖ + ‖Qᗮ.starProjection a‖/(n:ℝ)*√d := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hn' : 0 < (n:ℝ) := by positivity
  have hd : 0 < d := by linarith
  by_contra! he
  apply h
  intro g
  cases g
  · change ‖Qᗮ.starProjection a‖ ≤ R*√(n:ℝ)/2
    have hs : √(n:ℝ) ≤ 3*√d := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [sq_sqrt hn'.le,sq_sqrt hd.le]
    have ht : ‖Qᗮ.starProjection a‖/(n:ℝ)*√(n:ℝ) ≤ R/2 := by
      linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ‖Qᗮ.starProjection a‖/(n:ℝ)),
        show 0 ≤ 2/(n:ℝ)*‖Wᗮ.starProjection (D c)‖ by positivity]
    have hp := mul_le_mul_of_nonneg_right ht (sqrt_nonneg (n:ℝ))
    rw [mul_assoc,Real.mul_self_sqrt hn'.le,div_mul_cancel₀ _ hn'.ne'] at hp
    linarith
  · change ‖Wᗮ.starProjection (D c)‖ ≤ n/40*R
    have ht : 2/(n:ℝ)*‖Wᗮ.starProjection (D c)‖ < R/20 := by
      linarith [show 0 ≤ ‖Qᗮ.starProjection a‖/(n:ℝ)*√d by positivity]
    rw [div_mul_eq_mul_div,(div_lt_iff₀ hn')] at ht
    linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem innovation_tail (hn : 0 < n) (hu : (n:ℝ) ≤ 9*d) (hr : 0 ≤ R)
    (hd : 4 ≤ d) (he : (finrank ℝ E:ℝ) = d) (hw : (finrank ℝ W:ℝ) ≤ d/2)
    (h : ¬ ∀ g : Bool, weakScore Q W D g R (if g then c else a)) :
    (stdGaussian E).real {y |
      ‖(2/(n:ℝ)) • Wᗮ.starProjection (D c) +
        (‖Qᗮ.starProjection a‖/(n:ℝ)) • Wᗮ.starProjection y‖ < exp (-40)*(R/20)} ≤
      exp (-5*d) := by
  have hk : (finrank ℝ W:ℝ) + finrank ℝ Wᗮ = d := by
    rw [← Nat.cast_add,W.finrank_add_finrank_orthogonal,he]
  let b : Wᗮ := (2/(n:ℝ)) • Wᗮ.orthogonalProjectionOnto (D c)
  have hb : R/20 ≤ ‖b‖+‖Qᗮ.starProjection a‖/(n:ℝ)*√d := innovation_size Q W D a c hn hu hr h
  refine le_trans (measureReal_mono ?_) (projected_noise Wᗮ b
    (by positivity : 0 ≤ ‖Qᗮ.starProjection a‖/(n:ℝ)) hd (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ W)]))
  intro y hy
  exact lt_of_lt_of_le hy (mul_le_mul_of_nonneg_left hb (exp_pos _).le)

set_option synthInstance.maxHeartbeats 100000 in
theorem innovation_risk (P : Submodule ℝ E) (A : ChannelMap E n) (Y : Fin n → E)
    (v u w : E) (r : ℝ) (hn : 0 < n) (hu : (n:ℝ) ≤ 9*d) (hr : 0 ≤ R)
    (hd : 4 ≤ d) (he : (finrank ℝ E:ℝ) = d) (hw : (finrank ℝ W:ℝ) ≤ d/2)
    (h : ¬ ∀ g : Bool, weakScore Q W (diffTranspose Y) g R (if g then c else a))
    (hi : P ≤ W) (hx : w ∈ W) (hg : u ∈ W) (hk : adjoint A a ∈ W)
    {S : Set (ChannelMap E n)} (hs : MeasurableSet S)
    (hb : ∀ N, let M := freeBlock P Q A N
               M ∈ S → delayScore M Y v u w d false = a ∧ delayScore M Y v u w d true = c ∧
               infDist (update (sampleDesign v d (channelPairs M Y)) r u w) (P : Set E) <
                 exp (-40)*(R/20)) :
    blockRisk P Q A S ≤ exp (-5*d) := by
  have ht := innovation_tail Q W (diffTranspose Y) a c hn hu hr hd he hw h
  refine le_trans (block_row_risk P Q A hs a _ le_rfl ?_) (by rw [add_zero]; exact ht)
  intro y hy
  have hem : freeBlock P (enlarge Q a) (addRow P Q A a y) ⁻¹' S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro M hm
    change freeBlock P (enlarge Q a) (addRow P Q A a y) M ∈ S at hm
    have hf := hb (replaceRow (freshAxis Q a) y M)
    dsimp only at hf
    rw [block_row] at hf
    obtain ⟨ha,hc,hl⟩ := hf hm
    have hp := projected_update P Q A _ w u a W Y v d r c y hx hg hi hk ha hc
      (row_answer P Q A M a y)
    apply hy
    simp only [Set.mem_ofPred_eq,← hp,norm_neg]
    exact lt_of_le_of_lt (unseen_shorter P hi _) hl
  rw [blockRisk,hem,measureReal_empty]
end
end GaussianComparison.Attention.Shortcut
