import GaussianComparison.Quant.DriftTime

namespace GaussianComparison.Quant.ShiftUnique
open DiscEstimate DriftFields FieldDiscs DriftAnalytic DiscIntegral DiscFlow DriftTime
open MeasureTheory Filter Topology Metric Set
open scoped NNReal
noncomputable section
variable {f : ℝ → ℝ} {s : ℝ → ℂ} {x v : ℝ → ℝ≥0} {P Q : ℝ → State}
    {T V M a B r : ℝ} {k : ℝ≥0}

structure Path (f : ℝ → ℝ) (s : ℝ → ℂ) (x : ℝ → ℝ≥0) (P : ℝ → State)
    (T V M : ℝ) : Prop extends Regular P T V M where
  joint : Joint P T V
  cont : RealTime P T V
  eqn : Equation f s x P T V
  nz : ∀ t ∈ Icc 0 T, (P t).R 0 ≠ 0
  var : ∀ t ∈ Icc 0 T, variance (P t) (s t) = (x t : ℝ)
  pos : ∀ t ∈ Icc 0 T, 0 < x t

theorem lowerOf (hp : Regular P T V M) (cont : RealTime P T V)
    (nz : ∀ t ∈ Icc 0 T, (P t).R 0 ≠ 0)
    (var : ∀ t ∈ Icc 0 T, variance (P t) (s t) = (x t : ℝ))
    (pos : ∀ t ∈ Icc 0 T, 0 < x t)
    (ht : 0 ≤ T) (hv : 0 < V) (hm : 0 < M)
    (hs : ContinuousOn s (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, s t ≠ 0) :
    ∃ r a : ℝ, ∃ k : ℝ≥0, 0 < r ∧ r < V ∧ 0 < a ∧ 0 < k ∧
      Domain s x P T r M a k := by
  have hx := varianceTime hp hm cont hv hs hn var
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self hv
  have hc : ContinuousOn (fun t => (P t).R 0) (Icc 0 T) :=
    continuity hp hm cont .R h0 h0
  have hne : (Icc 0 T).Nonempty := ⟨0,le_rfl,ht⟩
  obtain ⟨u,hu,hk⟩ := isCompact_Icc.exists_isMinOn hne hx
  obtain ⟨w,hw,ha⟩ := isCompact_Icc.exists_isMinOn hne hc.norm
  let a := ‖(P w).R 0‖/2
  have ha' : 0 < a := half_pos (norm_pos_iff.mpr (nz w hw))
  obtain ⟨R,h1,h2⟩ := exists_between hv
  let D := M/(V-R)
  have hd : 0 < D := div_pos hm (sub_pos.mpr h2)
  let r := min R (a/D)
  have hr : 0 < r := lt_min h1 (div_pos ha' hd)
  have hr' : r < V := (min_le_left ..).trans_lt h2
  refine ⟨r,a,x u,hr,hr',ha',pos u hu,RealFlow.restrictRegular hp hr'.le,
    ?_,var,fun t h => hk h⟩
  intro t hh z hz
  have hz' : z ∈ disc R := closedBall_subset_closedBall (min_le_left ..) hz
  have hf (y) (hy : y ∈ disc V) : DifferentiableAt ℂ (P t).R y :=
    (hp.left t hh .R 0 (ball_subset_closedBall h0) y hy).differentiableAt
  have hb (y) (hy : y ∈ disc V) : ‖(P t).R y‖ ≤ M :=
    hp.cap t hh (.R,y,0) ⟨hy,ball_subset_closedBall h0⟩
  have he : ‖(P t).R z - (P t).R 0‖ ≤ D*‖z-0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y hy => hf y (closedBall_subset_closedBall h2.le hy))
      (fun _ hy => derivative h2 hf hb hy) (convex_closedBall _ _) (mem_closedBall_self h1.le) hz'
  have hz0 : ‖z-0‖ ≤ a/D := by
    rw [← dist_eq_norm_sub]
    exact (mem_closedBall.mp hz).trans (min_le_right ..)
  have h3 := (le_div_iff₀ hd).mp hz0
  have h4 : 2*a ≤ ‖(P t).R 0‖ := by
    rw [show 2*a = ‖(P w).R 0‖ by unfold a; ring]
    exact ha hh
  linarith [norm_sub_norm_le ((P t).R 0) ((P t).R z),norm_sub_rev ((P t).R z) ((P t).R 0)]

theorem lower (hp : Path f s x P T V M) (ht : 0 ≤ T) (hv : 0 < V) (hm : 0 < M)
    (hs : ContinuousOn s (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, s t ≠ 0) :
    ∃ r a : ℝ, ∃ k : ℝ≥0, 0 < r ∧ r < V ∧ 0 < a ∧ 0 < k ∧
      Domain s x P T r M a k :=
  lowerOf hp.toRegular hp.cont hp.nz hp.var hp.pos ht hv hm hs hn

theorem reduce {R a' : ℝ} {k' : ℝ≥0}
    (hp : Path f s x P T V M) (hd : Domain s x P T R M a' k')
    (hr : r ≤ R) (hv : r ≤ V) (ha' : a ≤ a') (hk' : k ≤ k')
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (hu : k ≤ 1) (hs : ContinuousOn s (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, s t ≠ 0) : RealFlow.Integrated f s x P T r M a k := by
  have d : Domain s x P T r M a k :=
    ⟨RealFlow.restrictRegular hp.toRegular hv,fun t ht z hz =>
      ha'.trans (hd.low t ht z (closedBall_subset_closedBall hr hz)),hp.var,
      fun t ht => hk'.trans (hd.cut t ht)⟩
  exact integrate d (fun j z hz hz' y hy hy' =>
    hp.cont j z hz (hz'.trans_le hv) y hy (hy'.trans_le hv))
    (fun t ht z hz y hy => hp.joint t ht z (closedBall_subset_closedBall hv hz)
      y (closedBall_subset_closedBall hv hy))
    (fun j z hz hz' y hy hy' => hp.eqn j z hz (hz'.trans_le hv) y hy (hy'.trans_le hv))
    hf hb ha hm hk hu hs hn

theorem unique (hp : Path f s x P T V M) (hq : Path f s v Q T V M)
    (hv : 0 < V) (hm : 0 < M) (hf : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (hs : ContinuousOn s (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, s t ≠ 0)
    (hm' : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hi : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      read (P 0) (j,z,y) = read (Q 0) (j,z,y))
    (t : ℝ) (ht : t ∈ Icc 0 T) (j : Tag) {z y : ℂ} (hz : z ∈ disc V) (hy : y ∈ disc V) :
    read (P t) (j,z,y) = read (Q t) (j,z,y) := by
  have ht' := ht.1.trans ht.2
  obtain ⟨r,u,k,hr,hr',hu,hk,hd⟩ := lower hp ht' hv hm hs hn
  obtain ⟨R,w,l,hR,hR',hw,hl,he⟩ := lower hq ht' hv hm hs hn
  obtain ⟨d,hD,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ hs.norm
  let a := min (min u w) ‖s d‖
  let b := min (min k l) 1
  have ha : 0 < a := lt_min (lt_min hu hw) (norm_pos_iff.mpr (hn d hD))
  have hb' : 0 < b := lt_min (lt_min hk hl) one_pos
  have h1 : min r R < V := (min_le_left ..).trans_lt hr'
  have h2 := lt_min hr hR
  have h3 : b ≤ 1 := min_le_right ..
  have h4 : a ≤ min u w := min_le_left ..
  have h5 : b ≤ min k l := min_le_left ..
  have h6 {c d : ℂ} := RealFlow.unique (z:=c) (y:=d)
    (reduce hp hd (min_le_left ..) h1.le (h4.trans (min_le_left ..)) (h5.trans (min_le_left ..))
      hf hb ha hm hb' h3 hs hn)
    (reduce hq he (min_le_right ..) h1.le (h4.trans (min_le_right ..)) (h5.trans (min_le_right ..))
      hf hb ha hm hb' h3 hs hn)
    hf hb ha hm hb' h3 (fun w h => ⟨(min_le_right ..).trans (hmin h),hm' w h⟩)
    (fun i p h h' q g g' => hi i p h (h'.trans h1) q g (g'.trans h1)) t ht j
  have h7 := half_pos h2
  have h8 := half_lt_self h2
  have sub : disc (min r R/2) ⊆ ball (0:ℂ) (min r R) := closedBall_subset_ball h8
  have h9 := (h8.trans h1).le
  refine FieldDiscs.extend (hp.right t ht j z hz) (hq.right t ht j z hz) h7 h9 ?_ hy
  intro c hc
  have hc' := closedBall_subset_closedBall h9 hc
  exact FieldDiscs.extend (hp.left t ht j c hc') (hq.left t ht j c hc') h7 h9
    (fun _ h => h6 (sub h) (sub hc)) hz


def ray := Complex.ofReal '' Ici (0:ℝ)

def Along (P : ℝ → State) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ j, ∀ y ∈ ray,
    AnalyticOnNhd ℂ (fun z => read (P t) (j,z,y)) ray ∧
    AnalyticOnNhd ℂ (fun z => read (P t) (j,y,z)) ray

theorem continuation {g h : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g ray)
    (hh : AnalyticOnNhd ℂ h ray) (hv : 0 < V)
    (he : ∀ z ∈ ray, z ∈ disc V → g z = h z) : EqOn g h ray := by
  have h0 : (0:ℂ) ∈ ray := ⟨0,mem_Ici.mpr le_rfl,Complex.ofReal_zero⟩
  have ht : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  refine hg.eqOn_of_preconnected_of_frequently_eq hh
    ((convex_Ici _).isPreconnected.image _ Complex.continuous_ofReal.continuousOn)
    h0 (ht.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)] with x hx hx'
  exact he _ ⟨x,mem_Ici.mpr (le_of_lt hx),rfl⟩ (ball_subset_closedBall (realBall hx hx'))

theorem globalUnique (hp : Path f s x P T V M) (hq : Path f s v Q T V M)
    (ap : Along P T) (aq : Along Q T)
    (hv : 0 < V) (hm : 0 < M) (hf : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (hs : ContinuousOn s (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, s t ≠ 0)
    (hm' : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hi : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      read (P 0) (j,z,y) = read (Q 0) (j,z,y))
    (t : ℝ) (ht : t ∈ Icc 0 T) (j : Tag) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    read (P t) (j,z,y) = read (Q t) (j,z,y) := by
  have h1 : (z:ℂ) ∈ ray := ⟨z,hz,rfl⟩
  have h2 : (y:ℂ) ∈ ray := ⟨y,hy,rfl⟩
  refine continuation (ap t ht j _ h1).2 (aq t ht j _ h1).2 hv ?_ h2
  intro b h h'
  exact continuation (ap t ht j _ h).1 (aq t ht j _ h).1 hv
    (fun _ _ ha => unique hp hq hv hm hf hb hs hn hm' hi t ht j ha h') h1

end
end GaussianComparison.Quant.ShiftUnique
