import GaussianComparison.Attention.ShortcutScaleRanking

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d K t : ℕ}
  {X : Fin n → Example E} {u v h x y : E} {r C m c ε p l L : ℝ}

open Module

def SampleSelection (X : Fin n → Example E) (u v h : E) (r p b D : ℝ) (d J : ℕ) :=
  let M := linearStep X r 0
  let N := linearStep X r u
  let Z := tracePower M
  ∃ l L x y κ, SeparatedMode M v 1.05375 1.070 1.0525 0.05 l x ∧
    SeparatedMode N u 1.1519 1.165 1.070 0.92 L y ∧
    Centre Z l L p d κ ∧ scoreRate p/(2*(log 1.165-log 0.4))*log d ≤ κ ∧
    scoreRate p/(2*(log 1.165-log 0.4))*log d ≤ scoreTime p d l-κ ∧
    scoreTime p d l < 19.3*p*log d ∧ (passageHorizon d:ℝ) ≤ 6*log d ∧
    Selected X u v ((d:ℝ)^(-p) • h) r b κ D (passageHorizon d) J

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

theorem gaussian_selection {H : ∀ d, F d} (hm : 0 < m) (hc : 0 < c)
    (hp : 0 < p) (hp' : p < 6*log 1.05375) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hC : 2 ≤ C)
    (hh : ∀ᶠ d in atTop, ⟪U d,H d⟫_ℝ = m ∧ ⟪V d,H d⟫_ℝ = c ∧ ‖H d‖ ≤ C) (J : ℕ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ D : ℝ, 0 < D ∧
      ∀ᶠ s in trainingFilter F N, SampleSelection (sampleDesign (V s.1) s.1 s.2)
        (U s.1) (V s.1) (H s.1) (0.01/((N s.1:ℝ)/s.1)) p b D s.1 J := by
  let B := exitBudget C
  let A := exitFactor B c
  let η := exitTolerance B c
  have hB := (budget_bounds hC).1
  obtain ⟨_,hA,hη,_,_⟩ := exit_constants hB hc
  have hpos : 0 < A := zero_lt_one.trans_le hA
  let G := 2+2*m
  have ht : Tendsto (fun b : ℝ => G^(J+1)*(A*b)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).const_mul A).const_mul
      (G^(J+1))
  filter_upwards [ht.eventually (passage_small (C := C) hη),self_mem_nhdsWithin] with b hb hb'
  have hτ : 0 < b/A := div_pos hb' hpos
  obtain ⟨δ,hd1⟩ := decay_exists (C := C) hm hη hτ
  obtain ⟨δ₀,hd0⟩ := decay_exists (C := C) (show 0 < m+1 by linarith) hη hτ
  refine ⟨scoreWidth m δ,(score_width_bounds m δ).1,?_⟩
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hα : 0 < α := by linarith
  have hn := positive_sample_limit hα hN
  have hlim := horizon_event hp hp' (lt_min hd0.1 (mul_pos hpos (show 0 < b from hb'))) J
  filter_upwards [hi.eventually hlim,hi.eventually (hn.eventually (eventually_gt_atTop 0)),
    gaussian_exit_inputs hη hm hc hp ha hu hd hv hN hC hh,gaussian_field_bound hd ha hN,
    training_gram hd hα hN (by norm_num : (0:ℝ) < 0.001) (by norm_num)] with s hs hn' hx hf hg
  obtain ⟨l,L,x,y,hx⟩ := hx
  obtain ⟨h1,h2,h3,h4,h5⟩ := hs
  obtain ⟨κ,hκ,h6,h7⟩ := hx.root
  refine ⟨l,L,x,y,κ,hx.off,hx.onMode,hκ,h6,h7,teacher_time hx.off.lower h1 hp,h4,?_⟩
  have hd' := zero_lt_one.trans h1
  apply hx.select (by positivity) hm hC hc rfl rfl hn' ⟨hf,hg⟩ _ hκ h3
    (h5 l hx.off.lower) hd1 hd0 (lt_min_iff.mp h2).1 (lt_min_iff.mp h2).2 hb
  rw [log_rpow hd',neg_mul]

end
end GaussianComparison.Attention.Shortcut
