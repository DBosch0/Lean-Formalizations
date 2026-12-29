import GaussianComparison.Attention.ShortcutGateInjection

namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : Fin n → Example E} {B C : ℝ} {u v w : E}

open Module Filter Topology

structure ExitInputs (X : Fin n → Example E) (u v h : E)
    (r C m c ε p : ℝ) (d : ℕ) (l L : ℝ) (x y : E) : Prop where
  axes : Axes u v
  seed : ‖h‖ ≤ C
  off : SeparatedMode (linearStep X r 0) v 1.05375 1.070 1.0525 0.05 l x
  onMode : SeparatedMode (linearStep X r u) u 1.1519 1.165 1.070 0.92 L y
  symm : (linearStep X r u).toLinearMap.IsSymmetric
  cubic : L+0.005 < l^3
  teacher : 0.05 < ⟪v,x⟫_ℝ
  position : 0.92 < ⟪u,y⟫_ℝ
  ux : |⟪u,x⟫_ℝ| < ε
  vy : |⟪v,y⟫_ℝ| < ε
  xy : |⟪x,y⟫_ℝ| < ε
  start : 0.04*c < ⟪x,h⟫_ℝ
  power : PowerFields X (linearStep X r 0) l h C
  trace : TraceLaw (tracePower (linearStep X r 0)) l d
  root : RootBand (tracePower (linearStep X r 0)) l L p d
  inject : InjectionBounds X (linearStep X r 0) (linearStep X r u) h y m C L
    (tracePower (linearStep X r 0)) (logWindow d)
  localBound : ∀ z, smallColumn (pathConstant C) ‖z‖ →
      ‖localStep X r 0 z‖ ≤ l + 440*(columnCost (pathConstant C)*√‖z‖) ∧
      ‖localStep X r u z‖ ≤ L + 440*(columnCost (pathConstant C)*√‖z‖)

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

theorem gaussian_exit_inputs {ε m c p : ℝ} {H : ∀ d, F d} (he : 0 < ε) (hm : 0 < m)
    (hc : 0 < c) (hp : 0 < p) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hC : 2 ≤ C)
    (hh : ∀ᶠ d in atTop, ⟪U d,H d⟫_ℝ = m ∧ ⟪V d,H d⟫_ℝ = c ∧ ‖H d‖ ≤ C) :
    ∀ᶠ s in trainingFilter F N, ∃ l L x y,
      ExitInputs (sampleDesign (V s.1) s.1 s.2) (U s.1) (V s.1) (H s.1)
        (0.01/((N s.1:ℝ)/s.1)) C m c ε p s.1 l L x y := by
  let W := fun d => H d-m • U d
  let R := fun d => H d-c • V d
  have hw : ∀ᶠ d in atTop, ⟪W d,U d⟫_ℝ = 0 ∧ ‖W d‖ ≤ C+m := by
    filter_upwards [hv,hh] with d h h'
    constructor
    · rw [real_inner_comm]
      simp [W,inner_sub_right,real_inner_smul_right,h.unitU,h'.1]
    · apply (norm_sub_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm,h.unitU,mul_one]
      exact add_le_add h'.2.2 le_rfl
  have hr : ∀ᶠ d in atTop, ⟪V d,R d⟫_ℝ = 0 ∧ ‖R d‖ ≤ C+c := by
    filter_upwards [hv,hh] with d h h'
    constructor
    · simp [R,inner_sub_right,real_inner_smul_right,h.unitV,h'.2.1]
    · apply (norm_sub_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,h.unitV,mul_one]
      exact add_le_add h'.2.2 le_rfl
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [hi.eventually hd,hi.eventually hv,hi.eventually hh,hi.eventually (score_dimension hp),
    gaussian_uniform_fields he hd ha hu hN hv hC (hh.mono fun _ h => h.2.2),
    gaussian_margins ha hu hd hv hN he,gaussian_trace_growth ha hu hd hv hN,
    gaussian_mode_tests (show 0 < min ε (0.01*c) by positivity) ha hd hv hr hN,
    window_projections m (show 0 < 0.01*m by positivity) hd ha hu hN hv hw]
    with s hd' ax h0 hdim hfields hmar ht htest hproj
  obtain ⟨l,L,x,y,hx,hy,hg,h1,h2,h3,h4,fx,fy,hn⟩ := hfields
  obtain ⟨hb,hu',hs,htest⟩ := htest
  obtain ⟨h5,h6⟩ := htest l x hx
  have hz := hmar.2.1.trace_law hx (by rw [hd']; exact_mod_cast
    (show (0:ℝ) < s.1 by linarith [hdim.1]))
  rw [hd'] at hz
  refine ⟨l,L,x,y,ax,h0.2.2,hx,hy,hmar.2.1.symm,hg,h1,h2,h3,h4,
    (h6 L y hy).trans_le (min_le_left _ _),?_,fx.2.2.2.1,hz,
    hz.root_band hx.lower hx.upper hy.lower hy.upper hp hdim.1 hdim.2,?_,hn⟩
  · have h := (abs_lt.mp (h5.trans_le (min_le_right _ _))).1
    unfold R at h
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm x (H s.1)] at h
    linarith only [h,mul_lt_mul_of_pos_left h1 hc]
  · apply injection_bounds hm (fun k => (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.012)).trans
      (ht k).2.1) _ hb hu' hs hy.leading.unit h2 ax.unitU
      (zero_lt_one.trans hy.leading.expands) hC fy.2.1 fy.2.2.2.2
    intro k hk
    have h := hproj k hk
    simp only [W,add_sub_cancel] at h
    exact h

end
end GaussianComparison.Attention.Shortcut
