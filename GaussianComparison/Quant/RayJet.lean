import GaussianComparison.Quant.PathExtract

namespace GaussianComparison.Quant.RayJet
open Filter Topology Metric Set DiscEstimate FieldDiscs DriftFields ShiftFeature
noncomputable section
variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {F : I → ℂ → ℂ} {g : ℂ → ℂ} {a M : ℝ}

structure Jet (l : Filter I) (F : I → ℂ → ℂ) (g : ℂ → ℂ) : Prop where
  value : ∀ x : ℝ, 0 ≤ x → Tendsto (fun i => F i x) l (𝓝 (g x))
  deriv : ∀ x : ℝ, 0 ≤ x → Tendsto (fun i => _root_.deriv (F i) x) l (𝓝 (_root_.deriv g x))

omit [l.IsCountablyGenerated] in
theorem Jet.dd (h : Jet l F g) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    Tendsto (fun i => DiscEstimate.dd (F i) z y) l (𝓝 (DiscEstimate.dd g z y)) := by
  by_cases he : (z:ℂ) = y
  · simpa [DiscEstimate.dd,he] using h.deriv _ hy
  simp only [DiscEstimate.dd,he,↓reduceIte]
  exact ((h.value _ hz).sub (h.value _ hy)).div_const _

theorem build (ha : 0 < a) (hm : 0 < M)
    (hf : ∀ i, AnalyticOnNhd ℂ (F i) (region a))
    (hb : ∀ i z, z ∈ region a → ‖F i z‖ ≤ M*(1+‖z‖))
    (hg : AnalyticOnNhd ℂ g (region a))
    (ht : ∀ x : ℝ, 0 ≤ x → Tendsto (fun i => F i x) l (𝓝 (g x))) :
    Jet l F g := by
  refine ⟨ht,?_⟩
  intro x hx
  let d := fun z : ℂ => z+x
  have hd (z) : HasDerivAt d 1 z := (hasDerivAt_id' z).add_const _
  have h (z) (hz : z ∈ disc (a/4)) : d z ∈ region a := by
    have hh := FeatureRegular.discRegion (show a/4 < a/2 by linarith) hz
    change -a/2 < z.re at hh
    change -a/2 < (z+(x:ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]
    linarith
  have h0 : (0:ℂ) ∈ ball 0 (a/4) := mem_ball_self (by positivity)
  have hv := NormalDisc.lift (U:=fun i => F i ∘ d) (f:=g ∘ d)
    (show 0 < M*(1+(a/4+x)) by positivity)
    (fun i z hz => (hf i _ (h z hz)).differentiableAt.comp z (hd z).differentiableAt)
    (fun i z hz => (hb i _ (h z hz)).trans (by
      have hh : ‖z‖ ≤ a/4 := by simpa using mem_closedBall.mp hz
      have hl : ‖d z‖ ≤ a/4+x := (norm_add_le z (x:ℂ)).trans
        (add_le_add hh (by simp [abs_of_nonneg hx]))
      gcongr))
    (fun z hz => (hg _ (h z hz)).differentiableAt.comp z (hd z).differentiableAt)
    (fun u hu _ => by simpa [d] using ht (u+x) (by positivity)) h0
  have hd' (p : ℂ → ℂ) (hp : AnalyticOnNhd ℂ p (region a)) :
      deriv (p ∘ d) 0 = deriv p x := by
    rw [((hp _ (h 0 (ball_subset_closedBall h0))).differentiableAt.hasDerivAt.comp 0 (hd 0)).deriv]
    simp [d]
  simpa only [hd' g hg,hd' _ (hf _)] using hv.snd_nhds

variable {P : I → State} {X : State}
structure Converges (P : I → State) (l : Filter I) (X : State) : Prop where
  left : ∀ j, ∀ y : ℝ, 0 ≤ y → Jet l (fun i z => read (P i) (j,z,y)) (fun z => read X (j,z,y))
  right : ∀ j, ∀ z : ℝ, 0 ≤ z → Jet l (fun i y => read (P i) (j,z,y)) (fun y => read X (j,z,y))

omit [l.IsCountablyGenerated] in
theorem covariance (h : Converges P l X) {s : I → ℂ} {b : ℂ} {z y : ℝ}
    (hs : Tendsto s l (𝓝 b)) (ha : b ≠ 0) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    Tendsto (fun i => cov (P i) (s i) z y) l (𝓝 (cov X b z y)) :=
  (((h.left .L 0 le_rfl).dd hz hy).sub ((h.left .B 0 le_rfl).value _ le_rfl)).mul (hs.inv₀ ha)

omit [l.IsCountablyGenerated] in
set_option maxHeartbeats 600000 in
theorem pass (h : Converges P l X)
    {s A b : I → ℂ} {a c d : ℂ} {z y : ℝ} (hs : Tendsto s l (𝓝 a)) (ha : a ≠ 0)
    (hA : Tendsto A l (𝓝 c)) (hb : Tendsto b l (𝓝 d))
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hr : X.R z ≠ 0) (hr' : X.R y ≠ 0)
    (j : Tag) : Tendsto (fun i => read (drift (P i) (s i) (A i) (b i)) (j,z,y))
      l (𝓝 (read (drift X a c d) (j,z,y))) := by
  have h0 : (0:ℝ) ≤ 0 := le_rfl
  have hR : Jet l (fun i => (P i).R) X.R := h.left .R _ h0
  have hJ : Jet l (fun i => (P i).J) X.J := h.left .J _ h0
  have g (v : ℝ) (hv : 0 ≤ v) : Tendsto (fun i => gamma (P i) (s i) (A i) (b i) z v)
      l (𝓝 (gamma X a c d z v)) :=
    (hA.sub (hb.mul ((covariance h hs ha hz h0).add
      (covariance h hs ha hv h0)))).add (covariance h hs ha hz hv)
  have hu := (hR.value _ hz).inv₀ hr
  have hv := (hR.value _ hy).inv₀ hr'
  cases j
  · exact (hR.value _ hz).add (hu.mul (hR.deriv _ hz))
  · exact (hJ.value _ hz).add (hu.mul (hJ.deriv _ hz))
  · exact (hs.mul hu).mul (g _ hz)
  · exact hs.mul hA
  have u := h.left .K _ hy
  have w := h.right .K _ hz
  exact ((hu.mul ((u.deriv _ hz).sub (hb.mul (u.dd hz h0)))).add
    (hv.mul ((w.deriv _ hy).sub (hb.mul (w.dd hy h0))))).sub
    ((((hs.mul hu).mul hv).mul (hJ.dd hz hy)).mul (g _ hy))

theorem of_real {T : Type*} [MetricSpace T] {u : I → T} {t : T}
    {U : I → T → State} {V : T → State} {Y : I → T → FeatureState.Values}
    {Z : T → FeatureState.Values} (ha : 0 < a) (hm : 0 < M)
    (hU : ∀ i, PathExtract.Matches (U i) (Y i) a M)
    (hV : PathExtract.Matches V Z a M)
    (h : ∀ j, ∀ x ≥ (0:ℝ), ∀ y ≥ (0:ℝ),
      Tendsto (fun i => Y i (u i) j x y) l (𝓝 (Z t j x y))) :
    Converges (fun i => U i (u i)) l (V t) := by
  have hv (j) (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : 0 ≤ y) :
      Tendsto (fun i => read (U i (u i)) (j,x,y)) l (𝓝 (read (V t) (j,x,y))) := by
    simp only [(hV t).1 j x hx y hy,fun i => (hU i (u i)).1 j x hx y hy]
    exact (Complex.continuous_ofReal.tendsto _).comp (h j x hx y hy)
  constructor
  · intro j y hy
    have he := FeatureRegular.realRegion ha ⟨y,hy,rfl⟩
    refine build ha (show 0 < M*4*(1+‖(y:ℂ)‖) by positivity)
      (fun i z hz => ((hU i (u i)).2.2.1 j z hz _ he).1)
      (fun i z hz => ((hU i (u i)).2.1 j z hz _ he).trans_eq (by ring))
      (fun z hz => ((hV t).2.2.1 j z hz _ he).1) (fun x hx => hv j x hx y hy)
  intro j x hx
  have he := FeatureRegular.realRegion ha ⟨x,hx,rfl⟩
  exact build ha (show 0 < M*4*(1+‖(x:ℂ)‖) by positivity)
    (fun i z hz => ((hU i (u i)).2.2.1 j _ he z hz).2)
    (fun i z hz => ((hU i (u i)).2.1 j _ he z hz).trans_eq (by ring))
    (fun z hz => ((hV t).2.2.1 j _ he z hz).2) (hv j x hx)
end
end GaussianComparison.Quant.RayJet
