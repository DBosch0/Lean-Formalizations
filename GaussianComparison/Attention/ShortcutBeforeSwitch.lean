import GaussianComparison.Attention.ShortcutGaussianExit
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module
open scoped InnerProductSpace
noncomputable section
variable {C m c p : ℝ}

def compareSwitch (d : ℕ) (p k : ℝ) := ⌊k*p*log d⌋₊

theorem comparison_window {k : ℝ} (hp : 0 < p) (hk : 19.3 < k) (D : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ l : ℝ, 1.05375 < l →
      scoreTime p d l+D ≤ compareSwitch d p k ∧
      1 ≤ (d:ℝ)^(-p)*l^(compareSwitch d p k-1) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(ht.const_mul_atTop (mul_pos (sub_pos.mpr hk) hp)).eventually
    (eventually_ge_atTop (2+|D|)),tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1:ℝ))] with d h1 h2
  change 2+|D| ≤ (k-19.3)*p*log (d:ℝ) at h1
  have hd : 1 < (d:ℝ) := h2
  have hf : k*p*log (d:ℝ) < (compareSwitch d p k:ℝ)+1 := Nat.lt_floor_add_one _
  intro l hl
  have he := teacher_time hl hd hp
  refine ⟨by linarith [le_abs_self D],?_⟩
  have h₀ : 0 < l := by linarith
  have ha := log_pos hd
  have hn : 1 ≤ compareSwitch d p k := by
    exact_mod_cast (show (1:ℝ) ≤ compareSwitch d p k by
      linarith [abs_nonneg D,mul_pos hp ha])
  have hb : 19.3*p*log (d:ℝ) ≤ ((compareSwitch d p k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hn,Nat.cast_one]
    linarith [abs_nonneg D]
  have hd' := zero_lt_one.trans hd
  rw [scoreTime,div_lt_iff₀ (log_pos (by linarith : 1 < l))] at he
  rw [← log_le_log_iff (by norm_num) (by positivity),log_one,log_mul (by positivity)
    (by positivity),log_rpow hd',log_pow]
  linarith only [he,mul_le_mul_of_nonneg_right hb (log_pos (by linarith : 1 < l)).le]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

theorem gaussian_before_switch {k : ℝ} (hk : 19.3 < k) {H : ∀ d, F d} (hm : 0 < m) (hc : 0 < c)
    (hp : 0 < p) (hp' : p < 6*log 1.05375) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hC : 2 ≤ C)
    (hh : ∀ᶠ d in atTop, ⟪U d,H d⟫_ℝ = m ∧ ⟪V d,H d⟫_ℝ = c ∧ ‖H d‖ ≤ C)  :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ s in trainingFilter F N, ∀ K : ℕ, compareSwitch s.1 p k ≤ K →
      let X := sampleDesign (V s.1) s.1 s.2
      let r := 0.01/((N s.1:ℝ)/s.1)
      let w := switchRun X r (U s.1) ((s.1:ℝ)^(-p) • H s.1) K
      ∃ t : ℕ, t < K ∧ ReachesRadius (fun i => ‖w i‖) b t ∧
        0.03*‖w t‖ ≤ |⟪V s.1,w t⟫_ℝ|-|⟪U s.1,w t⟫_ℝ| := by
  let B := exitBudget C
  let A := exitFactor B c
  let η := exitTolerance B c
  have hB := (budget_bounds hC).1
  obtain ⟨_,hA,hη,_,_⟩ := exit_constants hB hc
  have hpos : 0 < A := zero_lt_one.trans_le hA
  let G := 2+2*m
  have ht : Tendsto (fun b : ℝ => G^(0+1)*(A*b)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).const_mul A).const_mul
      G
  filter_upwards [ht.eventually (passage_small (C := C) hη),self_mem_nhdsWithin] with b hb hb'
  have hτ : 0 < b/A := div_pos hb' hpos
  obtain ⟨δ,hd1⟩ := decay_exists (C := C) hm hη hτ
  obtain ⟨δ₀,hd0⟩ := decay_exists (C := C) (show 0 < m+1 by linarith) hη hτ
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hα : 0 < α := by linarith
  have hn := positive_sample_limit hα hN
  have hlim := horizon_event hp hp' (lt_min hd0.1 (mul_pos hpos (show 0 < b from hb'))) 0
  filter_upwards [hi.eventually hlim,hi.eventually (comparison_window hp hk (scoreWidth m δ)),hi.eventually (hn.eventually (eventually_gt_atTop 0)),
    gaussian_exit_inputs hη hm hc hp ha hu hd hv hN hC hh,gaussian_field_bound hd ha hN,
    training_gram hd hα hN (by norm_num : (0:ℝ) < 0.001) (by norm_num)] with s hs he hn' hx hf hg
  obtain ⟨l,L,x,y,hx⟩ := hx
  obtain ⟨h1,h2,h3,_,h5⟩ := hs
  obtain ⟨κ,hκ,_,_⟩ := hx.root
  obtain ⟨hdur,hpow⟩ := he l hx.off.lower
  let T := min (passageHorizon s.1) (compareSwitch s.1 p k-1)
  have hT : T+0 ≤ logWindow s.1 := (Nat.add_le_add_right (min_le_left _ _) 0).trans h3
  have hpow' : 1 ≤ (s.1:ℝ)^(-p)*l^T := by
    unfold T
    rcases min_choice (passageHorizon s.1) (compareSwitch s.1 p k-1) with h|h <;> rw [h]
    · exact h5 l hx.off.lower
    · exact hpow
  have hd' := zero_lt_one.trans h1
  have sel := hx.select (by positivity : 0 < (s.1:ℝ)^(-p)) hm hC hc rfl rfl hn' ⟨hf,hg⟩
    (by rw [log_rpow hd',neg_mul]) hκ hT hpow' hd1 hd0
    (lt_min_iff.mp h2).1 (lt_min_iff.mp h2).2 hb
  intro K hK
  obtain ⟨t,ht,hr,hz⟩ := sel K
  have hi := hκ.interior
  have hw := (score_width_bounds m δ).1
  have hk' : κ + scoreWidth m δ ≤ (K:ℝ) := by
    linarith [hi.2, (Nat.cast_le.mpr hK : (compareSwitch s.1 p k:ℝ) ≤ K)]
  have hk₀ : 0 < compareSwitch s.1 p k := by
    exact_mod_cast (show (0:ℝ) < compareSwitch s.1 p k by linarith [hi.1,hi.2])
  have htt := ht.trans (min_le_right _ _)
  exact ⟨t,by omega,hr,(hz t le_rfl le_rfl).2 hk'⟩
end
end GaussianComparison.Attention.Shortcut
