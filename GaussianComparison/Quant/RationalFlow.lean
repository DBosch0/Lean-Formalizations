import GaussianComparison.Quant.GridPass
import GaussianComparison.Quant.FlowDerivative
import GaussianComparison.Quant.ShiftUnique

namespace GaussianComparison.Quant.RationalFlow
open Filter Topology Set Metric DiscIntegral FieldDiscs DriftFields DiscEstimate
noncomputable section
variable {V T M N t : ℝ} {P Q : ℝ → State}

theorem dense {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 V))
    (hg : DifferentiableOn ℂ g (ball 0 V))
    (he : ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < V → f (q:ℝ) = g (q:ℝ))
    {x : ℝ} (hx : 0 < x) (hv : x < V) : f x = g x := by
  obtain ⟨u,hu,htend⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose q hq using hu
  have hq : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := htend.congr (fun n => (hq n).symm)
  have ht := (Complex.continuous_ofReal.tendsto x).comp hq
  have hb := realBall hx hv
  have h (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u (ball 0 V)) :=
    (hu.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt.tendsto.comp ht
  refine tendsto_nhds_unique ((h f hf).congr' ?_) (h g hg)
  filter_upwards [hq.eventually (lt_mem_nhds hx),hq.eventually (gt_mem_nhds hv)] with n hn hn'
  exact he _ hn hn'

def Rational (P Q : ℝ → State) (T V : ℝ) :=
  ∀ j, ∀ z : ℚ, 0 < (z:ℝ) → (z:ℝ) < V → ∀ y : ℚ, 0 < (y:ℝ) → (y:ℝ) < V →
    ∀ u ∈ Icc 0 T, read (P u) (j,(z:ℝ),(y:ℝ)) - read (P 0) (j,(z:ℝ),(y:ℝ)) =
      ∫ w in (0:ℝ)..u, read (Q w) (j,(z:ℝ),(y:ℝ))

def RealShifts (P Q : ℝ → State) (T V : ℝ) :=
  ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
    ∀ u ∈ Icc 0 T, read (P u) (j,z,y) - read (P 0) (j,z,y) =
      ∫ w in (0:ℝ)..u, read (Q w) (j,z,y)

theorem extend (hp : Regular P T V M) (hq : Regular Q T V N) (hn : 0 < N)
    (hc : RealTime Q T V) (he : Rational P Q T V) : RealShifts P Q T V := by
  intro j x hx hx' y hy hy' u hu
  have ht : 0 ∈ Icc (0:ℝ) T := ⟨le_rfl,hu.1.trans hu.2⟩
  have ha := ball_subset_closedBall (realBall hx hx')
  refine dense (f:=fun b => read (P u) (j,x,b) - read (P 0) (j,x,b))
    (g:=fun b => ∫ w in (0:ℝ)..u, read (Q w) (j,x,b))
    (((hp.right u hu j x ha).differentiableOn.sub
      (hp.right 0 ht j x ha).differentiableOn).mono ball_subset_closedBall)
    (DiscIntegral.integral (F:=fun w z => read (Q w) (j,x,z)) hn
      (fun w hw z hz => (hq.right w hw j x ha z hz).differentiableAt)
      (fun w hw z hz => hq.cap w hw (j,x,z) ⟨ha,hz⟩)
      (fun _ hz => continuity hq hn hc j (realBall hx hx') hz) ht hu) ?_ hy hy'
  intro b hb hb'
  have h := ball_subset_closedBall (realBall hb hb')
  exact dense (f:=fun a => read (P u) (j,a,(b:ℝ)) - read (P 0) (j,a,(b:ℝ)))
    (g:=fun a => ∫ w in (0:ℝ)..u, read (Q w) (j,a,(b:ℝ)))
    (((hp.left u hu j _ h).differentiableOn.sub
      (hp.left 0 ht j _ h).differentiableOn).mono ball_subset_closedBall)
    (DiscIntegral.integral (F:=fun w z => read (Q w) (j,z,(b:ℝ))) hn
      (fun w hw z hz => (hq.left w hw j _ h z hz).differentiableAt)
      (fun w hw z hz => hq.cap w hw (j,z,(b:ℝ)) ⟨hz,h⟩)
      (fun _ hz => continuity hq hn hc j hz (realBall hb hb')) ht hu)
    (fun q hq hq' => he j q hq hq' b hb hb' u hu) hx hx'

theorem equation {f : ℝ → ℝ} {s : ℝ → ℂ} {x : ℝ → NNReal}
    (hc : RealTime (DiscFlow.rhs f s x P) T V)
    (he : RealShifts P (DiscFlow.rhs f s x P) T V) : DriftTime.Equation f s x P T V := by
  intro j z hz hz' y hy hy' t ht
  exact (FlowDerivative.primitive (Ioo_subset_Icc_self ht) (hc j z hz hz' y hy hy')
    (he j z hz hz' y hy hy')).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end
end GaussianComparison.Quant.RationalFlow
