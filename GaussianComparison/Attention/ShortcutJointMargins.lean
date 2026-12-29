import GaussianComparison.Attention.ShortcutStackNorm
import GaussianComparison.Attention.ShortcutPositionTests
import GaussianComparison.Attention.ShortcutOpposite
import GaussianComparison.Attention.ShortcutPlanar

namespace GaussianComparison.Attention.Shortcut
open Module MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def UpperBulk (M : E →L[ℝ] E) (v : E) : Prop :=
  ∀ w, ⟪v,w⟫_ℝ = 0 → ⟪M w,w⟫_ℝ ≤ 1.0525*‖w‖^2

def JointMargins (M A : E →L[ℝ] E) (v u : E) (ε : ℝ) : Prop :=
  MarginInputs M A v u ∧
  ∃ l L x y, SeparatedMode M v 1.05375 1.070 1.0525 0.05 l x ∧
    SeparatedMode A u 1.1519 1.165 1.070 0.92 L y ∧
    L+0.005 < l^3 ∧ |⟪u,x⟫_ℝ| < ε ∧ |⟪v,y⟫_ℝ| < ε

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ}

theorem joint_margins_of_tests (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    {α ε : ℝ} (ha : 3.9 ≤ α) (hu : α ≤ 4) (hε : 0 < ε)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hm : MomentBox (tau teacherLaw) (beta teacherLaw))
    (hi : 0.0076 ≤ energyMean) (hi' : energyMean ≤ 0.008) (hj : 0.0015 ≤ thirdMean)
    (ht : rawU 2 + rawG 2 ≤ 0.0178) :
    ∀ᶠ x in trainingFilter F N,
      let u := e x.1 0
      let v := e x.1 1
      let A := linearStep (sampleDesign v x.1 x.2) (0.01/((N x.1:ℝ)/x.1))
      UpperBulk (A 0) v → JointMargins (A 0) (A u) v u ε := by
  have hα : 0 < α := by linarith
  have hn := positive_sample_limit hα hN
  have hp := (tendsto_const_nhds (x := (0.01:ℝ))).div hN hα.ne'
  have hv : ∀ᶠ d in atTop, ‖e d 1‖ = 1 := he.mono fun _ h => h.1 _
  have hx : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [hx.eventually he, teacher_margin_tests ha hu hd hv hN hm hi hi' hj,
    gaussian_position_tests hd e he hp ha hu hn hN hm ht,gaussian_bulk_lower hd ha hN hn,
    gaussian_opposite hd e he hp hα hn hN hε] with x ho ht' hp' hl hm'
  dsimp only
  intro hb
  have hax : Axes (e x.1 0) (e x.1 1) := ⟨ho.1 _,ho.1 _,ho.2 (by decide)⟩
  have h := AxisTests.margins (X := sampleDesign (e x.1 1) x.1 x.2)
    (r := 0.01/((N x.1:ℝ)/x.1)) hax ht' hp'.1
    (fun w => le_trans (mul_le_mul_of_nonneg_right (show (0.4:ℝ) ≤ 0.794 by norm_num) (sq_nonneg _)) (hl _ w)) hb
  obtain ⟨l,w,hw⟩ := h.off_mode
  obtain ⟨L,y,hy⟩ := h.on_mode
  exact ⟨h,l,L,w,y,hw,hy,hw.cubic hy,hm'.1 _ _ hw,hm'.2 _ _ hy⟩

end
end GaussianComparison.Attention.Shortcut
