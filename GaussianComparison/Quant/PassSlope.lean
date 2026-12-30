import GaussianComparison.Quant.RealRestriction

namespace GaussianComparison.Quant.PassSlope
open Filter Topology Metric Set DriftFields FieldDiscs DiagonalDrift DiscEstimate FieldPass
noncomputable section
variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {P : I → State} {X : State} {V M : ℝ} {s : I → ℂ} {a : ℂ}
    (h : Converges P l X V M)
include h

theorem second :
    Tendsto (fun i => deriv (deriv (P i).L) 0) l (𝓝 (deriv (deriv X.L) 0)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between h.pos
  have h0 : (0:ℂ) ∈ disc V := mem_closedBall_self h.pos.le
  have h1 := first h .L (mem_ball_self h.pos)
  have hf (i : I) (z) (hz : z ∈ disc V) : AnalyticAt ℂ (P i).L z :=
    (h.approx i).left .L 0 h0 z hz
  have hg (z) (hz : z ∈ disc V) : AnalyticAt ℂ X.L z := h.limit.left .L 0 h0 z hz
  have hs : disc r ⊆ disc V := closedBall_subset_closedBall hr'.le
  have hb (i : I) (z) (hz : z ∈ disc V) : ‖(P i).L z‖ ≤ M :=
    (h.approx i).cap (.L,z,0) ⟨hz,h0⟩
  exact (NormalDisc.lift (U:=fun i => deriv (P i).L) (f:=deriv X.L)
    (div_pos h.hm (sub_pos.mpr hr'))
    (fun i z hz => (hf i z (hs hz)).deriv.differentiableAt)
    (fun i z hz => DiscEstimate.derivative hr' (fun w hw =>
      (hf i w hw).differentiableAt) (hb i) hz)
    (fun z hz => (hg z (hs hz)).deriv.differentiableAt)
    (fun z hz hz' => h1.deriv _ (DiscIntegral.realBall hz (hz'.trans hr')))
    (mem_ball_self hr)).snd_nhds

theorem slope (hs : Tendsto s l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun i => deriv (G (P i) (s i)) 0) l (𝓝 (deriv (G X a) 0)) := by
  have aux (Y : State) (hy : Spatial Y V M) (u : ℂ) :
      deriv (G Y u) 0 = deriv (deriv Y.L) 0 / 2 * u⁻¹ := by
    have h0 : (0:ℂ) ∈ disc V := mem_closedBall_self h.pos.le
    have hf : AnalyticAt ℂ Y.L 0 := hy.left .L 0 h0 0 h0
    rw [twice hf,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    exact (((DriftAnalytic.divided hf 0).differentiableAt.hasDerivAt.sub_const Y.B).mul_const u⁻¹).deriv
  simp_rw [fun i => aux (P i) (h.approx i) (s i),aux X h.limit a]
  exact ((second h).div_const _).mul (hs.inv₀ ha)

theorem inverse (hn : X.R 0 ≠ 0) :
    Tendsto (fun i => deriv (D (P i)) 0) l (𝓝 (deriv (D X) 0)) := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self h.pos
  have h1 : Jet l (fun i => (P i).R) X.R V := first h .R h0
  have h2 := h1.value 0 h0
  have aux (Y : State) (hy : Spatial Y V M) (hu : Y.R 0 ≠ 0) :
      deriv (D Y) 0 = -deriv Y.R 0 / (Y.R 0)^2 := by
    have hd : AnalyticAt ℂ Y.R 0 :=
      hy.left .R 0 (ball_subset_closedBall h0) 0 (ball_subset_closedBall h0)
    exact (hd.differentiableAt.hasDerivAt.inv hu).deriv
  rw [aux X h.limit hn]
  exact (((h1.deriv 0 h0).neg).div (h2.pow 2) (pow_ne_zero _ hn)).congr'
    ((h2.eventually (isOpen_ne.mem_nhds hn)).mono fun i hi => (aux _ (h.approx i) hi).symm)

variable [l.NeBot]

theorem estimate {c : ℝ} (hs : Tendsto s l (𝓝 a)) (ha : a ≠ 0)
    (he : ∀ᶠ i in l, ‖deriv (G (P i) (s i)) 0‖ ≤ (variance (P i) (s i)).re/c) :
    ‖deriv (G X a) 0‖ ≤ (variance X a).re/c :=
  le_of_tendsto_of_tendsto (slope h hs ha).norm
    (((Complex.continuous_re.tendsto _).comp (covariance h hs ha
      (mem_ball_self h.pos) (mem_ball_self h.pos))).div_const c) he
end
end GaussianComparison.Quant.PassSlope
