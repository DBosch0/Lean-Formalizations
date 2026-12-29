import GaussianComparison.Attention.ShortcutModeMedian
namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory Filter Topology
noncomputable section

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {B α ε : ℝ} {u v : ∀ d, F d}

theorem median_radius (B : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, d ≤ n →
      log d*((log d+4)*variationSlope B n) < ε := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (10*√(changeFactor B))
  simp only [Function.comp_def,zero_mul,← Real.sqrt_eq_rpow,Real.rpow_two] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with d h hl hd
  change 1 ≤ log d at hl
  intro n hn
  refine lt_of_le_of_lt ?_ h
  change _ ≤ log d ^ 2 / √(d:ℝ) * (10*√(changeFactor B))
  unfold variationSlope
  have hp : 0 < log d := by linarith
  calc
    _ ≤ log d*((5*log d)*(2*√(changeFactor B)/√(d:ℝ))) := by
      gcongr
      linarith
    _ = _ := by ring

theorem mode_rate {r : ℕ → ℝ} (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, ‖u d‖ ≤ 1 ∧ ‖v d‖ = 1)
    (h : ∀ᶠ s in trainingFilter F N, s.2 ∉ irregular (v s.1) (u s.1) s.1 (r s.1) B (N s.1)) :
    ∀ᶠ s in trainingFilter F N, log s.1*|topStep (v s.1) (u s.1) s.1 (r s.1) s.2 -
      modeMedian (v s.1) (u s.1) s.1 (r s.1) (N s.1)| < ε := by
  let D := fun d => (sampleLaw (tokenLaw (F d)) (N d)).real (irregular (v d) (u d) d (r d) B (N d))
  rw [probable_event] at h ⊢
  have ht : Tendsto D atTop (𝓝 0) := by simpa only [D,irregular,Set.mem_ofPred_eq,not_not] using h
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hl).atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul 2
  have hh := ht.add hs
  rw [mul_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd,hv,eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 0),
    hN.eventually (lt_mem_nhds (by linarith : 1 < α)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),median_radius B he]
    with d hd' hu h1 hlog hn hD hr
  have hdp : (0:ℝ) < d := by exact_mod_cast h1
  have hnd : d ≤ N d := by exact_mod_cast (one_lt_div hdp).mp hn |>.le
  have hi := topStep_tail ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hd')) h1
    (h1.trans hnd) hu.1 hu.2 (show (sampleLaw (tokenLaw (F d)) (N d)).real
      (irregular (v d) (u d) d (r d) B (N d)) ≤ 1/4 from hD.le) hlog
  rw [neg_div] at hi
  refine (measureReal_mono ?_).trans hi
  intro x hx
  exact le_of_not_gt fun hh => hx ((mul_le_mul_of_nonneg_left hh.le hlog).trans_lt (hr _ hnd))


theorem gaussian_mode_rates (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d)) :
    ∀ᶠ s in trainingFilter F N, ∀ a : F s.1, a = 0 ∨ a = u s.1 →
      log s.1*|topStep (v s.1) a s.1 (0.01/((N s.1:ℝ)/s.1)) s.2 -
        modeMedian (v s.1) a s.1 (0.01/((N s.1:ℝ)/s.1)) (N s.1)| < ε := by
  let r := fun d => 0.01/((N d:ℝ)/d)
  have hp : 0 < α := by linarith
  have h : ∀ᶠ s in trainingFilter F N, ∀ a : F s.1, a = 0 ∨ a = u s.1 →
      s.2 ∉ irregular (v s.1) a s.1 (r s.1) (pathConstant 2) (N s.1) := by
    filter_upwards [gaussian_path_fields he hd ha hu hN hv (le_refl 2)
      (w := u) (hv.mono fun d h => h.unitU.le.trans (by norm_num)),gaussian_field_bound hd ha hN,
      training_gram hd hp hN (by norm_num : (0:ℝ) < 0.001) (by norm_num)] with s hf hg ht
    obtain ⟨l,L,x,y,hx,hy,_,_,_,_,_,fx,fy⟩ := hf
    have hm : FieldMoments (sampleDesign (v s.1) s.1 s.2) (v s.1) (pathConstant 2) := by
      simpa [flight] using fx.2.2.1 0
    intro a ha'
    apply not_not.mpr
    rcases ha' with rfl|rfl
    · rw [hx.leading.topStep_eq]
      exact ⟨⟨hg,ht⟩,hm,_,_,hx.leading,fx.1⟩
    · rw [hy.leading.topStep_eq]
      exact ⟨⟨hg,ht⟩,hm,_,_,hy.leading,fy.1⟩
  filter_upwards [mode_rate (r := r) (u := fun d => (0 : F d)) (v := v) (B := pathConstant 2)
    he hd ha hN (hv.mono fun d h => ⟨by simp,h.unitV⟩) (h.mono fun s hs => hs 0 (.inl rfl)),
    mode_rate (r := r) (u := u) (v := v) (B := pathConstant 2)
    he hd ha hN (hv.mono fun d h => ⟨h.unitU.le,h.unitV⟩) (h.mono fun s hs => hs _ (.inr rfl))]
    with s h₀ h₁
  rintro a (rfl|rfl)
  · exact h₀
  · exact h₁

end
end GaussianComparison.Attention.Shortcut
