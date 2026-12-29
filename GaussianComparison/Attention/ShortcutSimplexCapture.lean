import GaussianComparison.Attention.ShortcutSimplexClock
import GaussianComparison.Attention.ShortcutSimplexBranch

/-! Paper VII. A uniform criterion for selection of the two continued branches. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

structure SignedBranches (ρ M S : ℝ) (f s : ℝ → Plane) : Prop where
  fast : ActiveRoot ρ 1 M
  slow : ActiveRoot ρ (simplexA^2) S
  pos : Continues (signedFamily ρ 1) 0 (M,0) ((1+ρ)/2) f
  sem : Continues (signedFamily ρ 1) 0 (0,S/simplexA) ((1+ρ)/2) s

variable {ρ M S δ e x y : ℝ} {f s : ℝ → Plane} {z w : Plane}

theorem SimplexRates.branches (h : SimplexRates ρ) :
    ∃ M S f s, SignedBranches ρ M S f s := by
  obtain ⟨M,hm⟩ := active_root_exists h.low h.high (η := 1) (by norm_num [simplexA]) le_rfl
  obtain ⟨S,hs⟩ := active_root_exists h.low h.high le_rfl (by norm_num [simplexA])
  obtain ⟨f,hf⟩ := (positional_axis hm).branch
  obtain ⟨s,ht⟩ := (semantic_axis hs (by norm_num : (1:ℝ)^2 ≤ 1)).branch
  exact ⟨M,S,f,s,hm,hs,hf,ht⟩

theorem SignedBranches.rates (h : SignedBranches ρ M S f s) : SimplexRates ρ :=
  ⟨h.fast.decay,h.fast.strict⟩

structure BranchBasin (ρ M S δ e : ℝ) (f s : ℝ → Plane) : Prop where
  pair : SignedBranches ρ M S f s
  tol : 0 < e
  small : e ≤ 0.01
  mix : 64*|δ| ≤ e
  fast : ∀ z : Plane, 0.01 ≤ z.1 → z.1 ≤ M → |z.2| < e →
    reaches (signedPlane ρ δ 1) z (f δ)
  slow : ∀ z : Plane, 0.01 ≤ z.2 → simplexA*z.2 ≤ S → |z.1| < e →
    reaches (signedPlane ρ δ 1) z (s δ)

theorem SignedBranches.basins (h : SignedBranches ρ M S f s) :
    ∃ e > 0, ∀ᶠ δ in 𝓝 (0:ℝ), BranchBasin ρ M S δ e f s := by
  obtain ⟨u,hu,ht⟩ := (positional_axis h.fast).segment h.pos (by norm_num : (0:ℝ) < 0.01)
  obtain ⟨v,hv,hw⟩ := (semantic_axis h.slow (by norm_num : (1:ℝ)^2 ≤ 1)).segment
    h.sem (by norm_num [simplexA] : (0:ℝ) < simplexA*0.01)
  let e := min 0.01 (min u v)
  have he : 0 < e := by unfold e; positivity
  have hm : ∀ᶠ δ : ℝ in 𝓝 0, 64*|δ| < e :=
    (continuous_const.mul continuous_id.abs).continuousAt.eventually_lt continuousAt_const
      (by simpa using he)
  refine ⟨e,he,?_⟩
  filter_upwards [ht,hw,hm] with δ ha hb hc
  refine ⟨h,he,min_le_left _ _,hc.le,?_,?_⟩
  · intro z hz hz' hsmall
    apply ha z.1 ⟨hz,hz'⟩
    have hl : |z.2| < u := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    simpa [Prod.dist_eq,Real.dist_eq,hu] using (max_lt hu hl)
  · intro z hz hz' hsmall
    apply hb (simplexA*z.2) ⟨mul_le_mul_of_nonneg_left hz (by norm_num [simplexA]),hz'⟩
    have hl : |z.1| < v := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hp : simplexA ≠ 0 := by norm_num [simplexA]
    simpa [Prod.dist_eq,Real.dist_eq,mul_div_cancel_left₀ _ hp,hv] using (max_lt hl hv)

theorem BranchBasin.fast_capture (h : BranchBasin ρ M S δ e f s)
    (hl : 0.01 ≤ ‖w‖) (hu : ‖w‖ ≤ 0.013) (hp : 0 < w.1) (hs : |w.2| < e) :
    reaches (signedPlane ρ δ 1) w (f δ) := by
  change 0.01 ≤ max |w.1| |w.2| at hl
  have hm : |w.1| ≤ 0.013 := (norm_fst_le _).trans hu
  rw [abs_of_pos hp] at hl hm
  exact h.fast w ((le_max_iff.mp hl).resolve_right (hs.trans_le h.small).not_ge)
    (by linarith [h.pair.fast.lower]) hs

theorem BranchBasin.slow_capture (h : BranchBasin ρ M S δ e f s)
    (hl : 0.01 ≤ ‖w‖) (hu : ‖w‖ ≤ 0.013) (hp : 0 < w.2) (hs : |w.1| < e) :
    reaches (signedPlane ρ δ 1) w (s δ) := by
  change 0.01 ≤ max |w.1| |w.2| at hl
  have hm : |w.2| ≤ 0.013 := (norm_snd_le _).trans hu
  rw [abs_of_pos hp] at hl hm
  exact h.slow w ((le_max_iff.mp hl).resolve_left (hs.trans_le h.small).not_ge)
    (by unfold simplexA; linarith [h.pair.slow.lower]) hs


structure ShortStart (δ : ℝ) (z : Plane) : Prop where
  pos : 0 < ‖z‖
  small : ‖z‖ < 0.01
  time : (-log ‖z‖)*δ^2 ≤ 0.45*log 1.08

theorem BranchBasin.exit (h : BranchBasin ρ M S δ e f s) (hz : ShortStart δ z) :
    ∃ n : ℕ, 0 < n ∧ Compared ρ δ z n ∧ 0.01 ≤ ‖onOrbit ρ δ z n‖ ∧
      ‖onOrbit ρ δ z n‖ ≤ 0.013 ∧ (n:ℝ)*log 1.08 ≤ -log ‖z‖ := by
  obtain ⟨n,hn,hi,hl,hu,ht⟩ := h.pair.rates.exits
    (by linarith [h.mix,h.small] : |δ| ≤ 0.05) le_rfl hz.small hz.pos hz.time
  exact ⟨n,hn,hi,hl,by linarith,ht⟩

theorem BranchBasin.positive (h : BranchBasin ρ M S δ e f s) (hz : ShortStart δ z)
    (hd : 0 ≤ δ) (hm : 0 < z.1) (hc : 0 < z.2) :
    let R := signedClock ρ (z.1+δ*z.2) z.2
    (-fastRate ρ*log (e/4) < R → reaches (signedPlane ρ δ 1) z (f δ)) ∧
    (R < slowRate ρ*log (e/8) → reaches (signedPlane ρ δ 1) z (s δ)) := by
  obtain ⟨n,hn,hi,hl,hu,_⟩ := h.exit hz
  obtain ⟨hc',hm'⟩ := hi.positive_lower hd hm.le hc.le
  have hx : 0 < z.1+δ*z.2 := by positivity
  have hv : upperFast δ z ≤ 4*(z.1+δ*z.2) := by
    rw [upperFast,abs_of_pos hm,abs_of_pos hc,abs_of_nonneg hd]
    linarith
  constructor
  · intro hk
    obtain ⟨hp,hs⟩ := hi.fast_exit_bound h.pair.rates hx hc hv (abs_of_pos hc).le
      (hm' hn) hu h.tol h.mix hk
    exact (shift_reaches _ _ _ n).mp (h.fast_capture hl hu hp hs)
  · intro hk
    obtain ⟨hp,hs⟩ := hi.slow_exit_bound h.pair.rates hx hc hv hc' hu h.tol hk
    exact (shift_reaches _ _ _ n).mp (h.slow_capture hl hu hp hs)

theorem BranchBasin.signed (h : BranchBasin ρ M S δ e f s) (hz : ShortStart δ z)
    (hm : 0 < z.1) (hc : 0 < y) (hy : |z.2| ≤ y)
    (hd : 8*|δ| *|z.2| ≤ z.1) (hk : -fastRate ρ*log (e/4) < signedClock ρ z.1 y) :
    reaches (signedPlane ρ δ 1) z (f δ) := by
  obtain ⟨n,_,hi,hl,hu,_⟩ := h.exit hz
  have hv : upperFast δ z ≤ 4*z.1 := by rw [upperFast,abs_of_pos hm]; linarith
  have he : 0.5*z.1 ≤ lowerFast δ z := by unfold lowerFast; linarith
  have ht := hi.signed_lower (le_trans (by positivity) he)
  have hf : 0.05*(fastGain ρ^n*z.1) ≤ (onOrbit ρ δ z n).1 := by
    have hp := pow_nonneg h.pair.rates.fast_pos.le n
    linarith [mul_le_mul_of_nonneg_left he hp,mul_nonneg hp hm.le]
  obtain ⟨hp,hs⟩ := hi.fast_exit_bound h.pair.rates hm hc hv hy hf hu h.tol h.mix hk
  exact (shift_reaches _ _ _ n).mp (h.fast_capture hl hu hp hs)

end
end GaussianComparison.Attention.Shortcut
