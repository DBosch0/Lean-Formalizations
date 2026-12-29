import GaussianComparison.Attention.ShortcutStableRoot
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def fixedCentre (v u : E) (d r p : ℝ) (n : ℕ) :=
  scoreCentre (expectedCut v d r n) (modeMedian v 0 d r n) (modeMedian v u d r n) p d

def fixedRoot (v u : E) (d r p : ℝ) (n : ℕ) :=
  Centre (expectedCut v d r n) (modeMedian v 0 d r n) (modeMedian v u d r n)
    p d (fixedCentre v u d r p n)

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α p m c C ε : ℝ} {U V : ∀ d, F d}

theorem gaussian_centres (he : 0 < ε) (hp : 0 < p) (hp' : p < 6*log 1.05375)
    (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ s in trainingFilter F N,
      let r := 0.01/((N s.1:ℝ)/s.1)
      let v := V s.1
      let u := U s.1
      let Z := tracePower (linearStep (sampleDesign v s.1 s.2) r 0)
      fixedRoot v u s.1 r p (N s.1) ∧
      ∃ κ, Centre Z (topStep v 0 s.1 r s.2) (topStep v u s.1 r s.2) p s.1 κ ∧
        |κ-fixedCentre v u s.1 r p (N s.1)| < ε := by
  let δ := min 0.001 (ε/10000)
  have hδ : 0 < δ := by unfold δ; positivity
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [gaussian_score_root ha hu hd hv hN hδ hp,gaussian_log_trace hδ ha hu hd hv hN,
    gaussian_mode_rates hδ hd ha hu hN hv,hi.eventually hd,hi.eventually (root_room hp),
    hi.eventually (eventually_gt_atTop 0)] with s hs hz hm hdim hr hd'
  obtain ⟨l,L,x,y,hx,hy,_,_,_,_,κ,hk,h₁,h₂⟩ := hs
  have h₃ := hm 0 (.inl rfl)
  have h₄ := hm (U s.1) (.inr rfl)
  rw [hx.leading.topStep_eq] at h₃
  rw [hy.leading.topStep_eq] at h₄
  obtain ⟨hroot,hclose⟩ := centre_error hr.1 hδ (min_le_left _ _) hp hp'
    hx.lower hy.lower hy.upper h₃ h₄ hz (expected_law _ _ _ _ (hdim.symm ▸ hd')) hk
    (hr.2.trans h₁) (hr.2.trans h₂)
  intro r v u Z
  refine ⟨hroot,κ,?_,hclose.trans_lt ?_⟩
  · unfold v u r
    rw [hx.leading.topStep_eq,hy.leading.topStep_eq]
    exact hk
  · linarith [show δ ≤ ε/10000 from min_le_right _ _]

theorem gaussian_deterministic_selection {H : ∀ d, F d} (hm : 0 < m) (hc : 0 < c)
    (hp : 0 < p) (hp' : p < 6*log 1.05375) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hC : 2 ≤ C)
    (hh : ∀ᶠ d in atTop, ⟪U d,H d⟫_ℝ = m ∧ ⟪V d,H d⟫_ℝ = c ∧ ‖H d‖ ≤ C) (J : ℕ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ D : ℝ, 0 < D ∧
      ∀ᶠ s in trainingFilter F N,
        let r := 0.01/((N s.1:ℝ)/s.1)
        let X := sampleDesign (V s.1) s.1 s.2
        SampleSelection X (U s.1) (V s.1) (H s.1) r p b D s.1 J ∧
        fixedRoot (V s.1) (U s.1) s.1 r p (N s.1) ∧
        Selected X (U s.1) (V s.1) ((s.1:ℝ)^(-p) • H s.1) r b
          (fixedCentre (V s.1) (U s.1) s.1 r p (N s.1)) (D+1) (passageHorizon s.1) J := by
  filter_upwards [gaussian_selection hm hc hp hp' ha hu hd hv hN hC hh J] with b hb
  obtain ⟨D,hD,hs⟩ := hb
  refine ⟨D,hD,?_⟩
  filter_upwards [hs,gaussian_centres zero_lt_one hp hp' ha hu hd hv hN] with s hx hy
  obtain ⟨hr,k,hk,he⟩ := hy
  refine ⟨hx,hr,?_⟩
  obtain ⟨l,L,x,y,κ,h₁,h₂,hκ,h₃,h₄,h₅,h₆,h₇⟩ := hx
  rw [h₁.leading.topStep_eq,h₂.leading.topStep_eq] at hk
  have eq := hκ.unique k hk.interior.1.le hk.zero
  rw [eq] at he
  exact h₇.move he.le

end
end GaussianComparison.Attention.Shortcut
