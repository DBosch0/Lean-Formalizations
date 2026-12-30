import GaussianComparison.Quant.PositiveVariance

namespace GaussianComparison.Quant.ActiveInterval
open Filter Topology Set Metric GridFlow DriftFields FieldDiscs DiscEstimate DriftAnalytic
open DiscIntegral DiscFlow DriftTime RationalFlow DiagonalDrift
open scoped NNReal
noncomputable section
variable {f : ℝ → ℝ} {x : ℝ → ℝ≥0} {P : ℝ → State} {T V M B U : ℝ}

theorem fracDeriv (t : ℝ) : HasDerivAt frac (-frac t) t := by
  unfold frac
  simpa [frac] using ((hasDerivAt_id' t).neg.exp.ofReal_comp)

theorem fracBound {t : ℝ} (h : t ∈ Icc (0:ℝ) T) :
    Real.exp (-T) ≤ ‖frac t‖ ∧ ‖frac t‖ ≤ 1 := by
  rw [frac,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact ⟨Real.exp_le_exp.mpr (neg_le_neg h.2),Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1)⟩

structure Base (P : ℝ → State) (x : ℝ → ℝ≥0) (T V M : ℝ) : Prop extends Regular P T V M where
  joint : Joint P T V
  cont : RealTime P T V
  nz : ∀ t ∈ Icc 0 T, (P t).R 0 ≠ 0
  var : ∀ t ∈ Icc 0 T, variance (P t) (frac t) = (x t : ℝ)
  radius : 0 < V
  size : 1 ≤ M

theorem restrict (h : Base P x U V M) (ht : T ≤ U) : Base P x T V M := by
  have hu : Icc (0:ℝ) T ⊆ Icc 0 U := Icc_subset_Icc_right ht
  exact ⟨⟨fun t h' => h.cap t (hu h'),fun t h' => h.left t (hu h'),
    fun t h' => h.right t (hu h')⟩,fun t h' => h.joint t (hu h'),
    fun j z hz hz' y hy hy' => (h.cont j z hz hz' y hy hy').mono hu,
    fun t h' => h.nz t (hu h'),fun t h' => h.var t (hu h'),h.radius,h.size⟩

def OnDiscs (P : ℝ → State) (x : ℝ → ℝ≥0) (f : ℝ → ℝ) (T V : ℝ) :=
  ∀ R, 0 < R → R ≤ V → (∀ t ∈ Icc 0 T, ∀ z ∈ disc R, (P t).R z ≠ 0) →
    Rational P (rhs f frac x P) T R

theorem active (h : Base P x T V M) (ht : 0 ≤ T) (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (hx : ∀ t ∈ Icc 0 T, 0 < x t) (he : OnDiscs P x f T V) :
    (∃ r > 0, r < V ∧ ShiftUnique.Path f frac x P T r M) ∧
    HasDerivWithinAt (fun t => (x t:ℝ))
      (change (P T) (frac T) (CutoffMoments.A f (x T)) (CutoffMoments.slope f (x T))).re
      (Icc 0 T) T := by
  have hs : ContinuousOn frac (Icc 0 T) := fun t _ => (fracDeriv t).continuousAt.continuousWithinAt
  have hn : ∀ t ∈ Icc 0 T, frac t ≠ 0 := fun t _ => GridFlow.nz t
  have hm := zero_lt_one.trans_le h.size
  obtain ⟨R,a,k,hR,hV,ha,hk,hd⟩ := ShiftUnique.lowerOf h.toRegular h.cont h.nz h.var hx
    ht h.radius hm hs hn
  let b := min a (Real.exp (-T))
  have hb' : 0 < b := lt_min ha (Real.exp_pos _)
  have hk' := lt_min hk one_pos
  have hd' : Domain frac x P T R M b (min k 1) :=
    ⟨hd.toRegular,fun t hu z hz => (min_le_left ..).trans (hd.low t hu z hz),hd.var,
      fun t hu => (min_le_left ..).trans (hd.cut t hu)⟩
  have hj : Joint P T R := fun t hu z hz y hy => h.joint t hu z
    (closedBall_subset_closedBall hV.le hz) y (closedBall_subset_closedBall hV.le hy)
  have hc : RealTime P T R := fun j z hz hz' y hy hy' =>
    h.cont j z hz (hz'.trans hV) y hy (hy'.trans hV)
  have hu := DriftTime.continuous hd' hc hf hb hb' hm hk' (min_le_right ..) hs hn
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  obtain ⟨N,hN,hq⟩ := RealFlow.regular hd' hj hf hb hb' hm hk' (min_le_right ..)
    (fun t hu => ⟨(min_le_right ..).trans (fracBound hu).1,(fracBound hu).2.trans h.size⟩)
    hr.le hr'
  have hc' : RealTime (rhs f frac x P) T r := fun j z hz hz' y hy hy' =>
    hu j z hz (hz'.trans hr') y hy (hy'.trans hr')
  have hp := RealFlow.restrictRegular hd.toRegular hr'.le
  have he' := RationalFlow.extend hp hq hN hc' (he r hr (hr'.trans hV).le
    (fun t hu z hz => norm_pos_iff.mp (ha.trans_le
      (hd.low t hu z (closedBall_subset_closedBall hr'.le hz)))))
  refine ⟨⟨r,hr,hr'.trans hV,hp,?_,?_,RationalFlow.equation hc' he',h.nz,h.var,hx⟩,?_⟩
  · exact fun t hu z hz y hy => hj t hu z (closedBall_subset_closedBall hr'.le hz)
      y (closedBall_subset_closedBall hr'.le hy)
  · exact fun j z hz hz' y hy hy' => hc j z hz (hz'.trans hr') y hy (hy'.trans hr')
  have ht' : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  have hv := endpoint (u:=frac) (A:=fun t => (CutoffMoments.A f (x t):ℂ))
    (b:=fun t => (CutoffMoments.slope f (x t):ℂ)) hp hq hN hr hc' he' ht' (h.nz _ ht')
      (GridFlow.nz _) (fracDeriv T).hasDerivWithinAt
  exact hv.congr (fun t hu => by rw [h.var t hu,Complex.ofReal_re])
    (by rw [h.var T ht',Complex.ofReal_re])


theorem solve {a H c d : ℝ} (h : Base P x U V M) (hu : 0 ≤ U)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ B) (hc : 0 < c) (hl : ∀ y, c ≤ f y^2)
    (ha : 0 < a) (hh : 0 < H) (hd : 0 < d) (hi : 0 < x 0)
    (hR : ∀ t ∈ Icc 0 U, 1/H ≤ ((P t).R 0).re)
    (hD : ∀ t ∈ Icc 0 U, d ≤ (deriv (D (P t)) 0).re-1)
    (hG : ∀ t ∈ Icc 0 U, ‖deriv (G (P t) (frac t)) 0‖ ≤ (x t:ℝ)/a)
    (he : ∀ T ∈ Icc 0 U, (∀ t ∈ Icc 0 T, 0 < x t) → OnDiscs P x f T V) :
    ∃ r > 0, r < V ∧ ShiftUnique.Path f frac x P U r M := by
  obtain ⟨η,hη,hs⟩ := PositiveVariance.small hf hb hc hl ha hh hd
  have hv := varianceTime h.toRegular (zero_lt_one.trans_le h.size) h.cont h.radius
    (fun t _ => (fracDeriv t).continuousAt.continuousWithinAt) (fun t _ => GridFlow.nz t) h.var
  have hx : ContinuousOn (fun t => (x t:ℝ)) (Icc 0 U) :=
    NNReal.continuous_coe.comp_continuousOn hv
  have hi' : (0:ℝ) < x 0 := hi
  have hp : ∀ t ∈ Icc 0 U, 0 < x t := by
    suffices hh : ∀ t ∈ Icc 0 U, min (x 0:ℝ) η / 2 < (x t:ℝ) from
      fun t ht => (half_pos (lt_min hi' hη)).trans (hh t ht)
    refine PositiveVariance.avoid hx hi' hη ?_
    intro t ht hxt ht'
    have ht0 : t ∈ Icc (0:ℝ) U := ⟨ht.1.le,ht.2⟩
    have hd' := (active (restrict h ht.2) ht.1.le hf hb hxt (he t ht0 hxt)).2
    exact ⟨_,hs _ _ _ (h.var t ht0) (hR t ht0) (hD t ht0) (hG t ht0) ht',hd'⟩
  exact (active h hu hf hb hp (he U ⟨hu,le_rfl⟩ hp)).1

end
end GaussianComparison.Quant.ActiveInterval
