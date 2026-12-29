import GaussianComparison.Attention.ShortcutEdgeCheck
import GaussianComparison.Attention.ShortcutScoreRoot

/-! Paper VII, Proposition 8.2 and the score conclusion of Theorem 8.1. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

theorem spectral_moments : rawU 2 + rawG 2 < 0.017796 ∧
    (∫ z, edgeFunction true z ∂axisLaw2) < 0.024649 :=
  edge_moments_of_sums edge_shell_check

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {V U : ∀ d, F d}

theorem gaussian_margins {α ε : ℝ} (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hε : 0 < ε) :
    ∀ᶠ x in trainingFilter F N,
      let r := 0.01/((N x.1:ℝ)/x.1)
      let A := linearStep (sampleDesign (V x.1) x.1 x.2) r
      RobustBulk (V x.1) x.1 r x.2 ∧ SpectralMargins (A 0) (A (U x.1)) (V x.1) (U x.1) ε :=
  gaussian_modes_of_edge ha hu hd hv hN hε spectral_moments

theorem gaussian_score_root {α ε p : ℝ} (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hε : 0 < ε) (hp : 0 < p) :
    ∀ᶠ x in trainingFilter F N,
      let u := U x.1
      let v := V x.1
      let A := linearStep (sampleDesign v x.1 x.2) (0.01/((N x.1:ℝ)/x.1))
      ∃ l L w y, SeparatedMode (A 0) v 1.05375 1.070 1.0525 0.05 l w ∧
        SeparatedMode (A u) u 1.1519 1.165 1.070 0.92 L y ∧
        0.05 < ⟪v,w⟫_ℝ ∧ 0.92 < ⟪u,y⟫_ℝ ∧ |⟪u,w⟫_ℝ| < ε ∧ |⟪v,y⟫_ℝ| < ε ∧
        RootBand (tracePower (A 0)) l L p x.1 := by
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [gaussian_margins ha hu hd hv hN hε,
    hi.eventually hd,hi.eventually (score_dimension hp)] with x hm hdim hh
  obtain ⟨_,h,l,L,w,y,hw,hy,_,h₁,h₂,h₃,h₄⟩ := hm
  have ht := h.trace_law hw (by rw [hdim]; exact_mod_cast
    (show (0:ℝ) < x.1 by linarith [hh.1]))
  rw [hdim] at ht
  exact ⟨l,L,w,y,hw,hy,h₁,h₂,h₃,h₄,
    ht.root_band hw.lower hw.upper hy.lower hy.upper hp hh.1 hh.2⟩

end
end GaussianComparison.Attention.Shortcut
