import GaussianComparison.Quant.NormalDisc
import GaussianComparison.Quant.DiscFlow

namespace GaussianComparison.Quant.DiscIntegral
open Filter Topology Set Metric MeasureTheory DiscEstimate FieldDiscs DriftFields
noncomputable section
variable {T M V r t u : ℝ} {F : ℝ → ℂ → ℂ}

theorem time (hm : 0 < M)
    (hd : ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, DifferentiableAt ℂ (F t) z)
    (hb : ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, ‖F t z‖ ≤ M)
    (ht : ∀ x : ℝ, 0 < x → x < V → ContinuousOn (fun w => F w x) (Icc 0 T))
    {z : ℂ} (hz : z ∈ ball 0 V) :
    ContinuousOn (fun w => F w z) (Icc 0 T) ∧
    ContinuousOn (fun w => deriv (F w) z) (Icc 0 T) := by
  have h (w) (hw : w ∈ Icc 0 T) :
      Tendsto (fun n : Icc 0 T => (F n z,deriv (F n) z)) (𝓝 ⟨w,hw⟩)
        (𝓝 (F w z,deriv (F w) z)) := by
    refine NormalDisc.lift (U:=fun n : Icc 0 T => F n) hm
      (fun n => hd _ n.property) (fun n => hb _ n.property) (hd w hw) ?_ hz
    intro x hx hv
    exact (continuousOn_iff_continuous_domRestrict.mp (ht x hx hv)).tendsto ⟨w,hw⟩
  constructor
  · exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun w => (h _ w.property).fst_nhds)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_continuousAt.mpr fun w => (h _ w.property).snd_nhds)

theorem integralDerivative (hm : 0 < M)
    (hd : ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, DifferentiableAt ℂ (F t) z)
    (hb : ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, ‖F t z‖ ≤ M)
    (hc : ∀ z ∈ ball 0 V, ContinuousOn (fun w => F w z) (Icc 0 T))
    (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) {z : ℂ} (hz : z ∈ ball 0 V) :
    HasDerivAt (fun y => ∫ w in t..u, F w y) (∫ w in t..u, deriv (F w) z) z := by
  obtain ⟨r,hz',hr⟩ := exists_between (mem_ball.mp hz)
  have hs : uIcc t u ⊆ Icc 0 T := Icc_subset_Icc (le_inf ht.1 hu.1) (sup_le ht.2 hu.2)
  have hi := uIoc_subset_uIcc.trans hs
  have hc' := (time hm hd hb (fun x hx hx' => hc x (by
    simpa [mem_ball,Real.norm_eq_abs,abs_of_pos hx] using hx')) hz).2
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z w => F w z) (F':=fun z w => deriv (F w) z)
    (bound:=fun _ => M/(V-r)) (isOpen_ball.mem_nhds (mem_ball.mpr hz'))
    ?_ ((hc z hz).mono hs |>.intervalIntegrable)
    ((hc'.mono hi).aestronglyMeasurable measurableSet_uIoc) ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact ((hc x hx).mono hi).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall (fun w hw x hx =>
      derivative hr (hd w (hi hw)) (hb w (hi hw)) (ball_subset_closedBall hx))
  exact Eventually.of_forall (fun w hw x hx =>
    (hd w (hi hw) x (closedBall_subset_closedBall hr.le (ball_subset_closedBall hx))).hasDerivAt)

theorem integral (hm : 0 < M)
    (hd : ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, DifferentiableAt ℂ (F t) z)
    (hb : ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, ‖F t z‖ ≤ M)
    (hc : ∀ z ∈ ball 0 V, ContinuousOn (fun w => F w z) (Icc 0 T))
    (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    DifferentiableOn ℂ (fun z => ∫ w in t..u, F w z) (ball 0 V) := by
  exact fun z hz => (integralDerivative hm hd hb hc ht hu hz).differentiableAt.differentiableWithinAt

variable {X Y : ℝ → State} {N : ℝ}

def RealTime (X : ℝ → State) (T V : ℝ) : Prop :=
  ∀ j, ∀ x : ℝ, 0 < x → x < V → ∀ y : ℝ, 0 < y → y < V →
    ContinuousOn (fun w => read (X w) (j,x,y)) (Icc 0 T)

theorem realBall {x : ℝ} (hx : 0 < x) (hv : x < V) : (x:ℂ) ∈ ball 0 V := by
  simpa [mem_ball,Real.norm_eq_abs,abs_of_pos hx] using hv

theorem continuity (h : Regular X T V M) (hm : 0 < M) (ht : RealTime X T V)
    (j : Tag) {x y : ℂ} (hx : x ∈ ball 0 V) (hy : y ∈ ball 0 V) :
    ContinuousOn (fun w => read (X w) (j,x,y)) (Icc 0 T) := by
  have hx' := ball_subset_closedBall hx
  refine (time (F:=fun w z => read (X w) (j,x,z)) hm
    (fun w hw z hz => (h.right w hw j x hx' z hz).differentiableAt)
    (fun w hw z hz => h.cap w hw (j,x,z) ⟨hx',hz⟩) ?_ hy).1
  intro v hv hv'
  have hv0 := ball_subset_closedBall (realBall hv hv')
  exact (time (F:=fun w z => read (X w) (j,z,v)) hm
    (fun w hw z hz => (h.left w hw j v hv0 z hz).differentiableAt)
    (fun w hw z hz => h.cap w hw (j,z,v) ⟨hz,hv0⟩)
    (fun a ha ha' => ht j a ha ha' v hv hv') hx).1

theorem pair (hv : 0 < V) {f g : ℂ → ℂ → ℂ}
    (hl : ∀ y ∈ ball 0 V, DifferentiableOn ℂ (fun x => f x y) (ball 0 V) ∧
      DifferentiableOn ℂ (fun x => g x y) (ball 0 V))
    (hr : ∀ x ∈ ball 0 V, DifferentiableOn ℂ (f x) (ball 0 V) ∧
      DifferentiableOn ℂ (g x) (ball 0 V))
    (he : ∀ x : ℝ, 0 < x → x < V → ∀ y : ℝ, 0 < y → y < V → f x y = g x y)
    {x y : ℂ} (hx : x ∈ ball 0 V) (hy : y ∈ ball 0 V) : f x y = g x y := by
  refine NormalDisc.identity hv (hr x hx).1 (hr x hx).2 ?_ hy
  intro b hb hb'
  have h := hl b (realBall hb hb')
  exact NormalDisc.identity hv h.1 h.2 (fun a ha ha' => he a ha ha' b hb hb') hx

theorem step (h : Regular X T V N) (d : Regular Y T V M) (hm : 0 < M)
    (hv : 0 < V) (hc : RealTime Y T V) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (j : Tag)
    (he : ∀ x : ℝ, 0 < x → x < V → ∀ y : ℝ, 0 < y → y < V →
      read (X u) (j,x,y) - read (X t) (j,x,y) = ∫ w in t..u, read (Y w) (j,x,y))
    {x y : ℂ} (hx : x ∈ ball 0 V) (hy : y ∈ ball 0 V) :
    read (X u) (j,x,y) - read (X t) (j,x,y) = ∫ w in t..u, read (Y w) (j,x,y) := by
  refine pair (f:=fun a b => read (X u) (j,a,b) - read (X t) (j,a,b))
    (g:=fun a b => ∫ w in t..u, read (Y w) (j,a,b)) hv ?_ ?_ he hx hy
  · intro b hb
    have hb' := ball_subset_closedBall hb
    exact ⟨((h.left u hu j b hb').differentiableOn.sub
      (h.left t ht j b hb').differentiableOn).mono ball_subset_closedBall,
      integral (F:=fun w z => read (Y w) (j,z,b)) hm
        (fun w hw z hz => (d.left w hw j b hb' z hz).differentiableAt)
        (fun w hw z hz => d.cap w hw (j,z,b) ⟨hz,hb'⟩)
        (fun _ hz => continuity d hm hc j hz hb) ht hu⟩
  intro a ha
  have ha' := ball_subset_closedBall ha
  exact ⟨((h.right u hu j a ha').differentiableOn.sub
    (h.right t ht j a ha').differentiableOn).mono ball_subset_closedBall,
    integral (F:=fun w z => read (Y w) (j,a,z)) hm
      (fun w hw z hz => (d.right w hw j a ha' z hz).differentiableAt)
      (fun w hw z hz => d.cap w hw (j,a,z) ⟨ha',hz⟩)
      (fun _ hz => continuity d hm hc j ha hz) ht hu⟩

end
end GaussianComparison.Quant.DiscIntegral
