import GaussianComparison.Attention.ShortcutDelayColumn
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap Real MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n t : ℕ} {v : E} {d C R β ζ : ℝ}

def delayRate (C β : ℝ) := 60+3200*C^2/β

theorem delayRate_bound (hp : 0 < β) (hr : 1 ≤ R) {τ : ℝ} (ht : 0 ≤ τ) :
    τ*exp (-delayRate C β*R^2) ≤ exp (-40)*(τ*exp (-2*slabCost β (C*R))/20) := by
  have he : exp (-delayRate C β*R^2)*20 ≤ exp (-40)*exp (-2*slabCost β (C*R)) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show (20:ℝ) ≤ exp 20 by linarith [add_one_le_exp (20:ℝ)]) (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp,delayRate,slabCost]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n := 2)) hp.le]
  linarith only [mul_le_mul_of_nonneg_left he ht]

theorem history_rank (v : E) (w : ℕ → E) (t : ℕ) :
    finrank ℝ (historySpace v w t) ≤ t+1 := by
  induction t with
  | zero =>
    have he : historySpace v w 0 = enlarge ⊥ v := by
      simp [historySpace,enlarge]
    rw [he]
    simpa using enlarge_rank ⊥ v
  | succ t ih =>
    rw [history_next]
    exact (enlarge_rank _ _).trans (Nat.add_le_add_right ih 1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radius_same {w z : ℕ → E} (h : ∀ i ≤ t, w i = z i) :
    runRadius w t = runRadius z t := by
  unfold runRadius
  apply congrArg (fun x : ℝ => 1+x)
  refine Finset.sup'_congr _ rfl ?_
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radius_one (w : ℕ → E) (t : ℕ) : 1 ≤ runRadius w t :=
  le_add_of_nonneg_right ((norm_nonneg (w t)).trans
    (le_sup' (fun i => ‖w i‖) (mem_range.mpr (Nat.lt_succ_self t))))

def delayTrial (v : E) (d C β ζ : ℝ) (h : E) (r : ℝ) (U : ℕ → E) (t : ℕ)
    (X : TrainingPairs E n) :=
  let w := gatePath v d X h r U
  ManyIn {p | responsiveRow d C (runRadius w t) v (U t) (w t) p} ζ X ∧
    novelty v w (t+1) < novelty v w t*exp (-delayRate C β*runRadius w t^2)

variable (Y : Fin n → E) (h : E) (r : ℝ) (U : ℕ → E)
    {P : Submodule ℝ E} {Q : Submodule ℝ (Channel n)} {A : ChannelMap E n}

theorem trial_at_history (hp : Past (logisticRun Y v d h r U) t P Q A)
    (N : ChannelMap E n) :
    let X := channelPairs (freeBlock P Q A N) Y
    let w := gatePath v d (channelPairs A Y) h r U
    delayTrial v d C β ζ h r U t X →
      ManyIn {p | responsiveRow d C (runRadius w t) v (U t) (w t) p} ζ X ∧
      infDist (update (sampleDesign v d X) r (U t) (w t)) (enlarge P (w t) : Set E) <
        ‖Pᗮ.starProjection (w t)‖*exp (-delayRate C β*runRadius w t^2) := by
  intro X w hh
  let z := gatePath v d X h r U
  have hf : ∀ i ≤ t, z i = w i := hp.fixed N
  have hs : historySpace v z t = P :=
    (history_same v (fun i hi => hf i hi.le)).trans hp.space
  change ManyIn {p | responsiveRow d C (runRadius z t) v (U t) (z t) p} ζ X ∧
    novelty v z (t+1) < novelty v z t*exp (-delayRate C β*runRadius z t^2) at hh
  have he : z (t+1) = update (sampleDesign v d X) r (U t) (z t) := rfl
  rw [novelty,novelty,history_next,hs,he,hf t le_rfl,radius_same hf,← unseen_distance P] at hh
  exact hh

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem trial_risk (M : ChannelMap E n)
    (hx : SparseDesign (sampleDesign v d (channelPairs M Y)) 0)
    (hd : 4 ≤ d) (he : (finrank ℝ E:ℝ) = d) (hl : d ≤ n) (hu : (n:ℝ) ≤ 9*d)
    (hc : 1 ≤ C) (hp : 0 < β) (hb : β ≤ 0.0000000001)
    (hz : 2*β ≤ ζ) (hn : 100 ≤ β*d) (ht : (t:ℝ) ≤ β/100*d)
    {S : Set (ChannelMap E n)} (hs : MeasurableSet S)
    (hf : ∀ N ∈ S, delayTrial v d C β ζ h r U t (channelPairs N Y)) :
    (channelNoise E n).real S ≤ exp (-5*n)+exp (-5*d) := by
  apply adaptive_bound (t := t) (logisticRun Y v d h r U) (by positivity) hs
  intro P Q A ha
  let z := gatePath v d (channelPairs A Y) h r U
  let w := z t
  have hr := radius_one z t
  have ht' : (finrank ℝ P:ℝ) ≤ (t:ℝ)+1 := by
    rw [← ha.space]
    exact_mod_cast history_rank v _ t
  have hq : (finrank ℝ Q:ℝ) ≤ t := by exact_mod_cast ha.size
  have hw : (finrank ℝ (knownSpan P Q A w (U t)):ℝ) ≤ (finrank ℝ P:ℝ)+finrank ℝ Q+2 := by
    exact_mod_cast known_rank P Q A w (U t)
  have hi := mul_le_mul_of_nonneg_left hl hp.le
  by_cases hh : 0 < ‖Pᗮ.starProjection w‖
  · refine fixed_risk P Q A M Y v (U t) w r hx ha.teacher ha.known hh hd he hu hc hr hp hb hz
      (by linarith) ?_ ?_ hs ?_
    · rcases le_total (finrank ℝ Q:ℝ) (finrank ℝ (knownSpan P Q A w (U t)):ℝ) with hq'|hq'
      · rw [max_eq_right hq']; linarith
      · rw [max_eq_left hq']; linarith
    · linarith [mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ d)]
    · intro N
      dsimp only
      intro hN
      obtain ⟨hm,hj⟩ := trial_at_history Y h r U ha N (hf _ hN)
      exact ⟨hm,hj.trans_le (delayRate_bound hp hr hh.le)⟩
  · have hem : freeBlock P Q A ⁻¹' S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro N hN
      have hj := (trial_at_history Y h r U ha N (hf _ hN)).2
      have heq : ‖Pᗮ.starProjection (z t)‖ = 0 := le_antisymm (le_of_not_gt hh) (norm_nonneg _)
      rw [show ‖Pᗮ.starProjection (gatePath v d (channelPairs A Y) h r U t)‖ = 0 from heq,zero_mul] at hj
      exact (not_lt_of_ge infDist_nonneg) hj
    rw [blockRisk,hem,measureReal_empty]
    positivity
end
end GaussianComparison.Attention.Shortcut
