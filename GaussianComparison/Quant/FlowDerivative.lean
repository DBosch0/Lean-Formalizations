import GaussianComparison.Quant.DiscIntegral

namespace GaussianComparison.Quant.FlowDerivative
open Set Filter Topology Metric MeasureTheory FieldDiscs DriftFields DiscEstimate DiscIntegral
noncomputable section

variable {T V M N t : ℝ}

theorem primitive {f g : ℝ → ℂ} (ht : t ∈ Icc 0 T) (hc : ContinuousOn g (Icc 0 T))
    (he : ∀ u ∈ Icc 0 T, f u - f 0 = ∫ w in (0:ℝ)..u, g w) :
    HasDerivWithinAt f (g t) (Icc 0 T) t := by
  have hp := ht.1.trans ht.2
  let r := projIcc 0 T hp
  let F := fun w => g (r w)
  have h1 : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  have h2 (w) (hw : w ∈ Icc 0 T) : g w = F w := by simp [F,r,projIcc_of_mem hp hw]
  have h3 (w) (hw : w ∈ Icc 0 T) : f w = f 0 + ∫ x in (0:ℝ)..w, F x := by
    rw [← sub_eq_iff_eq_add',he w hw]
    exact intervalIntegral.integral_congr (fun x hx => h2 x
      (by rw [uIcc_of_le hw.1] at hx; exact ⟨hx.1,hx.2.trans hw.2⟩))
  rw [h2 t ht]
  exact ((intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t)
    h1.stronglyMeasurable.stronglyMeasurableAtFilter h1.continuousAt).const_add
      (f 0)).hasDerivWithinAt.congr h3 (h3 t ht)

variable {P Q : ℝ → State}
    (hp : Regular P T V M) (hq : Regular Q T V N) (hn : 0 < N)
    (hv : 0 < V) (hc : RealTime Q T V)
    (he : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      ∀ u ∈ Icc 0 T, read (P u) (j,z,y) - read (P 0) (j,z,y) =
        ∫ w in (0:ℝ)..u, read (Q w) (j,z,y))
include hp hq hn hv hc he

theorem base (ht : t ∈ Icc 0 T) (j : Tag) :
    HasDerivWithinAt (fun u => read (P u) (j,0,0)) (read (Q t) (j,0,0)) (Icc 0 T) t := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self hv
  exact primitive ht (continuity hq hn hc j h0 h0) (fun u hu =>
    step hp hq hn hv hc ⟨le_rfl,hu.1.trans hu.2⟩ hu j
      (fun z hz hz' y hy hy' => he j z hz hz' y hy hy' u hu) h0 h0)

theorem shift (ht : t ∈ Icc 0 T) (j : Tag) :
    HasDerivWithinAt (fun u => deriv (fun z => read (P u) (j,z,0)) 0)
      (deriv (fun z => read (Q t) (j,z,0)) 0) (Icc 0 T) t := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self hv
  have h1 := ball_subset_closedBall h0
  let F := fun u z => read (Q u) (j,z,0)
  have hd (u) (hu : u ∈ Icc 0 T) (z) (hz : z ∈ disc V) : DifferentiableAt ℂ (F u) z :=
    (hq.left u hu j 0 h1 z hz).differentiableAt
  have hb (u) (hu : u ∈ Icc 0 T) (z) (hz : z ∈ disc V) : ‖F u z‖ ≤ N :=
    hq.cap u hu (j,z,0) ⟨hz,h1⟩
  have h2 (z) (hz : z ∈ ball 0 V) : ContinuousOn (fun u => F u z) (Icc 0 T) :=
    continuity hq hn hc j hz h0
  refine primitive (g:=fun u => deriv (F u) 0) ht
    (time hn hd hb (fun z hz hz' => h2 _ (realBall hz hz')) h0).2 ?_
  intro u hu
  have h3 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hu.1.trans hu.2⟩
  have h4 := integralDerivative hn hd hb h2 h3 hu h0
  have hg : (fun z => read (P u) (j,z,0) - read (P 0) (j,z,0)) =ᶠ[𝓝 (0:ℂ)]
      (fun z => ∫ w in (0:ℝ)..u, F w z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) hv] with z hz
    exact step hp hq hn hv hc h3 hu j (fun b hb hb' c hc hc' =>
      he j b hb hb' c hc hc' u hu) hz h0
  exact (((hp.left u hu j 0 h1 0 h1).differentiableAt.hasDerivAt.sub
    (hp.left 0 h3 j 0 h1 0 h1).differentiableAt.hasDerivAt).unique
      (h4.congr_of_eventuallyEq hg))
end
end GaussianComparison.Quant.FlowDerivative
