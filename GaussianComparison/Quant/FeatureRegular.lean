import GaussianComparison.Quant.FeatureState
import GaussianComparison.Quant.ShiftUnique

namespace GaussianComparison.Quant.FeatureRegular
open ShiftFeature FeatureLimit FeatureState DiscEstimate DriftFields FieldDiscs ShiftUnique
open Filter Set Topology Metric
noncomputable section
variable {a A T r : ℝ} {L : Tag → FeatureLimit.Form a}

theorem regionZero (ha : 0 < a) : (0:ℂ) ∈ region a := by
  change -a/2 < (0:ℂ).re
  rw [Complex.zero_re]
  linarith

theorem realRegion (ha : 0 < a) : ray ⊆ region a := by
  rintro _ ⟨x,hx,rfl⟩
  change -a/2 < (x:ℂ).re
  rw [Complex.ofReal_re]
  exact lt_of_lt_of_le (by linarith) hx

theorem discRegion (hr : r < a/2) : disc r ⊆ region a := by
  intro x hx
  change -a/2 < x.re
  have h := mem_closedBall.mp hx
  rw [dist_zero_right] at h
  linarith [(abs_le.mp (Complex.abs_re_le_norm x)).1]

theorem both (ha : 0 < a) (hb : ∀ j, Bounded (L j) A) (j : Tag)
    {z y : ℂ} (hz : z ∈ region a) (hy : y ∈ region a) :
    AnalyticAt ℂ (fun w => read (FeatureState.extend L) (j,w,y)) z ∧
    AnalyticAt ℂ (fun w => read (FeatureState.extend L) (j,z,w)) y := by
  have h1 : xArg j z ∈ region a := by cases j <;> first | exact hz | exact regionZero ha
  have h2 : yArg j y ∈ region a := by cases j <;> first | exact hy | exact regionZero ha
  have h := FeatureLimit.analytic (hb j) ha h1 h2
  have h3 : AnalyticAt ℂ (xArg j) z := by cases j <;> first | exact analyticAt_const | exact analyticAt_id
  have h4 : AnalyticAt ℂ (yArg j) y := by cases j <;> first | exact analyticAt_const | exact analyticAt_id
  simp only [FeatureState.eval]
  exact ⟨h.comp (x:=z) (f:=fun w => (xArg j w,yArg j y)) (h3.prod analyticAt_const),
    h.comp (x:=y) (f:=fun w => (xArg j z,yArg j w)) (analyticAt_const.prod h4)⟩

theorem bound (ha : 0 < a) (hm : 0 ≤ A) (hb : ∀ j, Bounded (L j) A)
    (j : Tag) {z y : ℂ} (hz : z ∈ region a) (hy : y ∈ region a) :
    ‖read (FeatureState.extend L) (j,z,y)‖ ≤ A*(2*(1+‖z‖))*(2*(1+‖y‖)) := by
  have h1 : xArg j z ∈ region a := by cases j <;> first | exact hz | exact regionZero ha
  have h2 : yArg j y ∈ region a := by cases j <;> first | exact hy | exact regionZero ha
  have h3 : ‖xArg j z‖ ≤ ‖z‖ := by cases j <;> simp [xArg]
  have h4 : ‖yArg j y‖ ≤ ‖y‖ := by cases j <;> simp [yArg]
  rw [FeatureState.eval]
  exact (FeatureLimit.size (hb j) hm ha h1 h2).trans (by gcongr)

theorem regular {X : ℝ → Values} (ha : 0 < a) (hr : r < a/2) (hm : 0 ≤ A)
    (h : ∀ t, Represents a A (X t)) (hp : ∀ t, Proper (X t)) :
    ∃ P : ℝ → State, Regular P T r (A*(2*(1+r))*(2*(1+r))) ∧
      DriftAnalytic.Joint P T r ∧ Along P T ∧
      (∀ t j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), read (P t) (j,z,y) = X t j z y) ∧
      (∀ t j, ∀ z ∈ region a, ∀ y ∈ region a,
        ‖read (P t) (j,z,y)‖ ≤ A*(2*(1+‖z‖))*(2*(1+‖y‖))) := by
  choose G hb he using fun t => realise (h t) (hp t)
  refine ⟨fun t => FeatureState.extend (G t),⟨?_,?_,?_⟩,?_,?_,he,
    fun t j _ hz _ hy => bound ha hm (hb t) j hz hy⟩
  · rintro t _ ⟨j,z,y⟩ ⟨hz,hy⟩
    have h1 : ‖z‖ ≤ r := by simpa using mem_closedBall.mp hz
    have h2 : ‖y‖ ≤ r := by simpa using mem_closedBall.mp hy
    have h0 := (norm_nonneg _).trans h1
    exact (bound ha hm (hb t) j (discRegion hr hz) (discRegion hr hy)).trans (by gcongr)
  · exact fun t _ j y hy z hz => (both ha (hb t) j (discRegion hr hz) (discRegion hr hy)).1
  · exact fun t _ j z hz y hy => (both ha (hb t) j (discRegion hr hz) (discRegion hr hy)).2
  · exact fun t _ z hz y hy => FeatureLimit.analytic (hb t .K) ha (discRegion hr hz) (discRegion hr hy)
  exact fun t _ j y hy => ⟨fun z hz => (both ha (hb t) j (realRegion ha hz) (realRegion ha hy)).1,
    fun z hz => (both ha (hb t) j (realRegion ha hy) (realRegion ha hz)).2⟩
end
end GaussianComparison.Quant.FeatureRegular
