import GaussianComparison.Attention.ShortcutGaussianExit
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module
open scoped InnerProductSpace
noncomputable section
variable {C m c p : ℝ}

def earlyHorizon (d : ℕ) (p : ℝ) := ⌊20*p*log d⌋₊

theorem early_horizon (hp : 0 < p) (hu : p ≤ 0.3) :
    ∀ᶠ d : ℕ in atTop, earlyHorizon d p + 0 ≤ logWindow d ∧
      (earlyHorizon d p:ℝ) ≤ 20*p*log d ∧
      ∀ l : ℝ, 1.05375 < l → 1 ≤ (d:ℝ)^(-p)*l^earlyHorizon d p := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(ht.const_mul_atTop (by positivity : 0 < 0.7*p)).eventually
    (eventually_ge_atTop 1),tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1:ℝ))] with d h1 h2
  change 1 ≤ 0.7*p*log (d:ℝ) at h1
  have hd : 1 < (d:ℝ) := h2
  have ha := log_pos hd
  have hf : (earlyHorizon d p:ℝ) ≤ 20*p*log d := Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor ?_,hf,?_⟩
  · simp only [Nat.add_zero]; linarith [mul_le_mul_of_nonneg_right hu ha.le]
  intro l hl
  have hl' : 1 < l := by linarith
  have hd' := zero_lt_one.trans hd
  have hi : 20*p*log (d:ℝ) < (earlyHorizon d p:ℝ)+1 := Nat.lt_floor_add_one _
  have he := teacher_time hl hd hp
  rw [scoreTime,div_lt_iff₀ (log_pos hl')] at he
  have hz : 0 < l := by linarith
  rw [← log_le_log_iff (by norm_num) (by positivity),log_one,log_mul (by positivity)
    (by positivity),log_rpow hd',log_pow]
  linarith only [he,mul_le_mul_of_nonneg_right
    (by linarith : 19.3*p*log (d:ℝ) ≤ (earlyHorizon d p:ℝ)) (log_pos hl').le]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

theorem gaussian_early_passage {H : ∀ d, F d} (hm : 0 < m) (hc : 0 < c)
    (hp : 0 < p) (hp' : p ≤ 0.3) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hC : 2 ≤ C)
    (hh : ∀ᶠ d in atTop, ⟪U d,H d⟫_ℝ = m ∧ ⟪V d,H d⟫_ℝ = c ∧ ‖H d‖ ≤ C)  :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ s in trainingFilter F N, ∀ K : ℕ,
      let X := sampleDesign (V s.1) s.1 s.2
      let r := 0.01/((N s.1:ℝ)/s.1)
      let w := switchRun X r (U s.1) ((s.1:ℝ)^(-p) • H s.1) K
      ∃ t : ℕ, (t:ℝ) ≤ 20*p*log s.1 ∧ ReachesRadius (fun i => ‖w i‖) b t := by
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
  have hlim := horizon_event hp (by linarith [teacher_log_bound]) (lt_min hd0.1 (mul_pos hpos (show 0 < b from hb'))) 0
  filter_upwards [hi.eventually hlim,hi.eventually (early_horizon hp hp'),hi.eventually (hn.eventually (eventually_gt_atTop 0)),
    gaussian_exit_inputs hη hm hc hp ha hu hd hv hN hC hh,gaussian_field_bound hd ha hN,
    training_gram hd hα hN (by norm_num : (0:ℝ) < 0.001) (by norm_num)] with s hs he hn' hx hf hg
  obtain ⟨l,L,x,y,hx⟩ := hx
  obtain ⟨h1,h2,_,_,_⟩ := hs
  obtain ⟨κ,hκ,_,_⟩ := hx.root
  obtain ⟨h3,h4,h5⟩ := he
  have hd' := zero_lt_one.trans h1
  have sel := hx.select (by positivity : 0 < (s.1:ℝ)^(-p)) hm hC hc rfl rfl hn' ⟨hf,hg⟩
    (by rw [log_rpow hd',neg_mul]) hκ h3 (h5 l hx.off.lower) hd1 hd0
    (lt_min_iff.mp h2).1 (lt_min_iff.mp h2).2 hb
  intro K
  obtain ⟨t,ht,hr,_⟩ := sel K
  exact ⟨t,(Nat.cast_le.mpr ht).trans h4,hr⟩
end
end GaussianComparison.Attention.Shortcut
