import GaussianComparison.Attention.ShortcutUpperBulk
import GaussianComparison.Attention.ShortcutCertified
import GaussianComparison.Attention.ShortcutFixedTime

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M A : E →L[ℝ] E} {L c r a b ε : ℝ} {v u e : E}

theorem SeparatedMode.flip (h : SeparatedMode M v a b c r L e) :
    SeparatedMode M v a b c r L (-e) := by
  have g := h.leading
  refine ⟨h.lower,h.upper,⟨g.expands,by rw [norm_neg,g.unit],by rw [map_neg,g.eigen,smul_neg],
    g.bound,g.lo,g.hi,?_⟩,by simpa [inner_neg_right] using h.overlap,?_⟩
  · intro x k
    simpa [along,inner_neg_left] using g.gap x k
  · intro x hx
    exact h.bulk x (by simpa [inner_neg_left] using hx)

theorem SeparatedMode.orient (h : SeparatedMode M v a b c r L e) (u : E) :
    ∃ x, SeparatedMode M v a b c r L x ∧ r < ⟪v,x⟫_ℝ ∧ |⟪u,x⟫_ℝ| = |⟪u,e⟫_ℝ| := by
  rcases le_total 0 ⟪v,e⟫_ℝ with hp|hn
  · exact ⟨e,h,by simpa only [abs_of_nonneg hp] using h.overlap,rfl⟩
  · exact ⟨-e,h.flip,by rw [inner_neg_right]; simpa only [abs_of_nonpos hn] using h.overlap,
      by rw [inner_neg_right,abs_neg]⟩

theorem SeparatedMode.rest (h : SeparatedMode M v a b c r L e)
    (y : E) (hy : ⟪e,y⟫_ℝ = 0) : ‖M y‖ ≤ c*‖y‖ := by
  have hp := zero_lt_one.trans h.leading.expands
  have ht := h.leading.gap y 1
  simp only [flight,pow_one,Function.iterate_one,map_smul,along,hy,zero_smul,sub_zero,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_mul_eq_mul_div] at ht
  exact (div_le_div_iff_of_pos_right hp).mp ht

def SpectralMargins (M A : E →L[ℝ] E) (v u : E) (ε : ℝ) :=
  MarginInputs M A v u ∧ ∃ l L x y,
    SeparatedMode M v 1.05375 1.070 1.0525 0.05 l x ∧
    SeparatedMode A u 1.1519 1.165 1.070 0.92 L y ∧ L+0.005 < l^3 ∧
    0.05 < ⟪v,x⟫_ℝ ∧ 0.92 < ⟪u,y⟫_ℝ ∧ |⟪u,x⟫_ℝ| < ε ∧ |⟪v,y⟫_ℝ| < ε

theorem JointMargins.orient (h : JointMargins M A v u ε) : SpectralMargins M A v u ε := by
  obtain ⟨hi,l,m,x,y,hx,hy,hc,hu,hv⟩ := h
  obtain ⟨w,hw,hw',hw''⟩ := hx.orient u
  obtain ⟨z,hz,hz',hz''⟩ := hy.orient v
  exact ⟨hi,l,m,w,z,hw,hz,hc,hw',hz',hw''.trans_lt hu,hz''.trans_lt hv⟩


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {V U : ∀ d, F d}

theorem gaussian_modes_of_edge {α : ℝ} (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hε : 0 < ε)
    (hedge : rawU 2 + rawG 2 < 0.017796 ∧
      (∫ z, edgeFunction true z ∂axisLaw2) < 0.024649) :
    ∀ᶠ x in trainingFilter F N,
      let r := 0.01/((N x.1:ℝ)/x.1)
      let A := linearStep (sampleDesign (V x.1) x.1 x.2) r
      RobustBulk (V x.1) x.1 r x.2 ∧ SpectralMargins (A 0) (A (U x.1)) (V x.1) (U x.1) ε := by
  have aux (d : ℕ) : ∃ z : F d, (2 < finrank ℝ (F d) ∧ Axes (U d) (V d)) →
      Orthonormal ℝ ![U d,V d,z] := by
    by_cases h : 2 < finrank ℝ (F d) ∧ Axes (U d) (V d)
    · obtain ⟨w,hw,_⟩ := three_frame (w := 0) h.1 h.2 (by simp) (by simp)
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose z hz using aux
  have he : ∀ᶠ d in atTop, Orthonormal ℝ ![U d,V d,z d] := by
    filter_upwards [hd,hv,eventually_gt_atTop 2] with d hdim hax hi
    exact hz d ⟨hdim.symm ▸ hi,hax⟩
  obtain ⟨_,_,_,_,hi,hj,hk⟩ := strict_verified
  filter_upwards [joint_margins_of_tests hd (fun d => ![U d,V d,z d]) he ha hu hε hN
    certified_box hi.le hj.le hk.le (hedge.1.le.trans (by norm_num)),
    gaussian_robust_bulk ha hu hd (hv.mono fun _ h => h.unitV) hN hedge.2] with x hm hb
  exact ⟨hb,(hm hb.upper).orient⟩

end
end GaussianComparison.Attention.Shortcut
