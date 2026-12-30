import GaussianComparison.Quant.DriftAnalytic

namespace GaussianComparison.Quant.RealFlow
open DiscEstimate DriftFields FieldDiscs DriftAnalytic DiscIntegral DiscFlow
open MeasureTheory Filter Topology Metric Set
open scoped NNReal
noncomputable section

variable {f : ℝ → ℝ} {s : ℝ → ℂ} {x : ℝ → ℝ≥0} {P : ℝ → State}
    {T V M a B r R : ℝ} {k : ℝ≥0}

theorem restrictRegular (h : Regular P T V M) (hr : r ≤ V) : Regular P T r M := by
  have hs : disc r ⊆ disc V := closedBall_subset_closedBall hr
  exact ⟨fun t ht i hi => h.cap t ht i ⟨hs hi.1,hs hi.2⟩,
    fun t ht j y hy => (h.left t ht j y (hs hy)).mono hs,
    fun t ht j z hz => (h.right t ht j z (hs hz)).mono hs⟩

theorem restrictDomain (hp : Domain s x P T V M a k) (hr : r ≤ V) :
    Domain s x P T r M a k :=
  ⟨restrictRegular hp.toRegular hr,
    fun t ht z hz => hp.low t ht z (closedBall_subset_closedBall hr hz),hp.var,hp.cut⟩

section
variable (hp : Domain s x P T V M a k) (hj : Joint P T V)
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (hk' : k ≤ 1) (hs : ∀ t ∈ Icc 0 T, a ≤ ‖s t‖ ∧ ‖s t‖ ≤ M)
include hp hj hf hb ha hm hk hk' hs

theorem regular (hr : 0 ≤ r) (hv : r < V) :
    ∃ C : ℝ, 0 < C ∧ Regular (rhs f s x P) T r C := by
  obtain ⟨R,h1,h2⟩ := exists_between hv
  obtain ⟨C,hc,hd⟩ := DiscFlow.compare hp hp hf hb ha hm hk hk' hs hr h2
  have hn (t) (ht : t ∈ Icc 0 T) (z) (hz : z ∈ disc V) : (P t).R z ≠ 0 :=
    norm_pos_iff.mp (ha.trans_le (hp.low t ht z hz))
  have hu : disc r ⊆ disc V := closedBall_subset_closedBall hv.le
  refine ⟨C,hc,?_,?_,?_⟩
  · intro t ht i hi
    exact (hd ⟨t,ht,r,⟨le_rfl,h1.le⟩,R,⟨h1.le,le_rfl⟩,h1,i,hi⟩).1
  · intro t ht j y hy z hz
    exact (analytic hp.toRegular hj ht (hn t ht) (hu hz) (hu hy)
      (s t) (CutoffMoments.A f (x t)) (CutoffMoments.slope f (x t)) j).1
  intro t ht j z hz y hy
  exact (analytic hp.toRegular hj ht (hn t ht) (hu hz) (hu hy)
    (s t) (CutoffMoments.A f (x t)) (CutoffMoments.slope f (x t)) j).2

theorem extend (hc : RealTime (rhs f s x P) T V)
    (he : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      read (P u) (j,z,y) - read (P t) (j,z,y) = ∫ w in t..u, read (rhs f s x P w) (j,z,y))
    (hr : 0 ≤ r) (hv : r < V) : Solution f s x P T r M a k := by
  obtain ⟨R,h1,h2⟩ := exists_between hv
  obtain ⟨C,hC,hd⟩ := regular hp hj hf hb ha hm hk hk' hs (hr.trans h1.le) h2
  have hR : RealTime (rhs f s x P) T R :=
    fun j z hz hz' y hy hy' => hc j z hz (hz'.trans h2) y hy (hy'.trans h2)
  have hu : disc r ⊆ ball (0:ℂ) R := closedBall_subset_ball h1
  refine ⟨restrictDomain hp hv.le,?_,?_⟩
  · rintro ⟨j,z,y⟩ hi t ht u ht'
    exact ((continuity hd hC hR j (hu hi.1) (hu hi.2)).mono
      (show uIcc t u ⊆ Icc 0 T from Icc_subset_Icc (le_inf ht.1 ht'.1)
        (sup_le ht.2 ht'.2))).intervalIntegrable
  rintro ⟨j,z,y⟩ hi t ht u ht'
  exact step (restrictRegular hp.toRegular h2.le) hd hC (hr.trans_lt h1) hR ht ht' j
    (fun b hb hb' d hd hd' => he j b hb (hb'.trans h2) d hd (hd'.trans h2) t ht u ht')
    (hu hi.1) (hu hi.2)
end

structure Integrated (f : ℝ → ℝ) (s : ℝ → ℂ) (x : ℝ → ℝ≥0) (P : ℝ → State)
    (T V M a : ℝ) (k : ℝ≥0) : Prop extends Domain s x P T V M a k where
  joint : Joint P T V
  cont : RealTime (rhs f s x P) T V
  evol : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      read (P u) (j,z,y) - read (P t) (j,z,y) = ∫ w in t..u, read (rhs f s x P w) (j,z,y)

theorem unique {Q : ℝ → State} {v : ℝ → ℝ≥0}
    (hp : Integrated f s x P T V M a k) (hq : Integrated f s v Q T V M a k)
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (hk' : k ≤ 1) (hs : ∀ t ∈ Icc 0 T, a ≤ ‖s t‖ ∧ ‖s t‖ ≤ M)
    (hi : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      read (P 0) (j,z,y) = read (Q 0) (j,z,y))
    (t : ℝ) (ht : t ∈ Icc 0 T) (j : Tag) {z y : ℂ}
    (hz : z ∈ ball 0 V) (hy : y ∈ ball 0 V) :
    read (P t) (j,z,y) = read (Q t) (j,z,y) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  obtain ⟨r,hr,hv⟩ := exists_between (max_lt (mem_ball.mp hz) (mem_ball.mp hy))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hr
  have h3 := dist_nonneg.trans_lt h1
  have h4 := h3.trans hv
  have hu : disc r ⊆ ball (0:ℂ) V := closedBall_subset_ball hv
  refine DiscFlow.unique
    (extend hp.toDomain hp.joint hf hb ha hm hk hk' hs hp.cont hp.evol h3.le hv)
    (extend hq.toDomain hq.joint hf hb ha hm hk hk' hs hq.cont hq.evol h3.le hv)
    hf hb ha hm hk hk' hs h3 ?_ t ht (j,z,y) ⟨h1.le,h2.le⟩
  rintro ⟨i,b,c⟩ hbc
  refine pair (f:=fun z y => read (P 0) (i,z,y)) (g:=fun z y => read (Q 0) (i,z,y))
    h4 ?_ ?_ (hi i) (hu hbc.1) (hu hbc.2)
  · intro w hw
    exact ⟨(hp.left 0 h0 i w (ball_subset_closedBall hw)).differentiableOn.mono ball_subset_closedBall,
      (hq.left 0 h0 i w (ball_subset_closedBall hw)).differentiableOn.mono ball_subset_closedBall⟩
  intro w hw
  exact ⟨(hp.right 0 h0 i w (ball_subset_closedBall hw)).differentiableOn.mono ball_subset_closedBall,
    (hq.right 0 h0 i w (ball_subset_closedBall hw)).differentiableOn.mono ball_subset_closedBall⟩

end
end GaussianComparison.Quant.RealFlow
