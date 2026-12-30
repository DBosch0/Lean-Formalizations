import GaussianComparison.Quant.FieldCompact

namespace GaussianComparison.Quant.FieldPass
open DiscEstimate FieldDiscs DriftFields Topology Filter Metric Set
open scoped NNReal
noncomputable section
variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {P : I → State} {X : State} {V M : ℝ}

structure Spatial (X : State) (V M : ℝ) : Prop where
  cap : ∀ i ∈ box V, ‖read X i‖ ≤ M
  left : ∀ j y, y ∈ disc V → AnalyticOnNhd ℂ (fun z => read X (j,z,y)) (disc V)
  right : ∀ j z, z ∈ disc V → AnalyticOnNhd ℂ (fun y => read X (j,z,y)) (disc V)

structure Converges (P : I → State) (l : Filter I) (X : State) (V M : ℝ) : Prop where
  approx : ∀ i, Spatial (P i) V M
  limit : Spatial X V M
  pos : 0 < V
  hm : 0 < M
  real : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
    Tendsto (fun i => read (P i) (j,z,y)) l (𝓝 (read X (j,z,y)))

structure Jet (l : Filter I) (F : I → ℂ → ℂ) (g : ℂ → ℂ) (V : ℝ) : Prop where
  value : ∀ z ∈ ball 0 V, Tendsto (fun i => F i z) l (𝓝 (g z))
  deriv : ∀ z ∈ ball 0 V, Tendsto (fun i => _root_.deriv (F i) z) l (𝓝 (_root_.deriv g z))

omit [l.IsCountablyGenerated] in
theorem Jet.dd {F : I → ℂ → ℂ} {g : ℂ → ℂ} (h : Jet l F g V)
    {z y : ℂ} (hz : z ∈ ball 0 V) (hy : y ∈ ball 0 V) :
    Tendsto (fun i => DiscEstimate.dd (F i) z y) l (𝓝 (DiscEstimate.dd g z y)) := by
  by_cases he : z = y
  · simpa [DiscEstimate.dd,he] using h.deriv _ hy
  simp only [DiscEstimate.dd,he,↓reduceIte]
  exact ((h.value _ hz).sub (h.value _ hy)).div_const _

section
variable (h : Converges P l X V M)
include h

theorem left (j : Tag) {y : ℝ} (hy : 0 < y) (hy' : y < V) :
    Jet l (fun i z => read (P i) (j,z,y)) (fun z => read X (j,z,y)) V := by
  have he := ball_subset_closedBall (DiscIntegral.realBall hy hy')
  have hh (z) (hz : z ∈ ball 0 V) :=
    NormalDisc.lift (U:=fun i z => read (P i) (j,z,y)) (f:=fun z => read X (j,z,y))
      h.hm (fun i u hu => ((h.approx i).left j y he u hu).differentiableAt)
      (fun i u hu => (h.approx i).cap (j,u,y) ⟨hu,he⟩)
      (fun u hu => (h.limit.left j y he u hu).differentiableAt)
      (fun u hu hu' => h.real j u hu hu' y hy hy') hz
  exact ⟨fun z hz => (hh z hz).fst_nhds,fun z hz => (hh z hz).snd_nhds⟩

theorem right (j : Tag) {z : ℂ} (hz : z ∈ ball 0 V) :
    Jet l (fun i y => read (P i) (j,z,y)) (fun y => read X (j,z,y)) V := by
  have he := ball_subset_closedBall hz
  have hh (y) (hy : y ∈ ball 0 V) :=
    NormalDisc.lift (U:=fun i w => read (P i) (j,z,w)) (f:=fun w => read X (j,z,w))
      h.hm (fun i u hu => ((h.approx i).right j z he u hu).differentiableAt)
      (fun i u hu => (h.approx i).cap (j,z,u) ⟨he,hu⟩)
      (fun u hu => (h.limit.right j z he u hu).differentiableAt)
      (fun u hu hu' => (left h j hu hu').value _ hz) hy
  exact ⟨fun y hy => (hh y hy).fst_nhds,fun y hy => (hh y hy).snd_nhds⟩

theorem first (j : Tag) {y : ℂ} (hy : y ∈ ball 0 V) :
    Jet l (fun i z => read (P i) (j,z,y)) (fun z => read X (j,z,y)) V := by
  have he := ball_subset_closedBall hy
  have hh (z) (hz : z ∈ ball 0 V) :=
    NormalDisc.lift (U:=fun i z => read (P i) (j,z,y)) (f:=fun z => read X (j,z,y))
      h.hm (fun i u hu => ((h.approx i).left j y he u hu).differentiableAt)
      (fun i u hu => (h.approx i).cap (j,u,y) ⟨hu,he⟩)
      (fun u hu => (h.limit.left j y he u hu).differentiableAt)
      (fun u hu hu' => (right h j (DiscIntegral.realBall hu hu')).value _ hy) hz
  exact ⟨fun z hz => (hh z hz).fst_nhds,fun z hz => (hh z hz).snd_nhds⟩

theorem covariance {s : I → ℂ} {a z y : ℂ} (hs : Tendsto s l (𝓝 a)) (ha : a ≠ 0)
    (hz : z ∈ ball 0 V) (hy : y ∈ ball 0 V) :
    Tendsto (fun i => cov (P i) (s i) z y) l (𝓝 (cov X a z y)) := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self h.pos
  exact (((first h .L h0).dd hz hy).sub ((first h .B h0).value _ h0)).mul (hs.inv₀ ha)
end

theorem pass (h : Converges P l X V M)
    {s A b : I → ℂ} {a c d z y : ℂ} (hs : Tendsto s l (𝓝 a)) (ha : a ≠ 0)
    (hA : Tendsto A l (𝓝 c)) (hb : Tendsto b l (𝓝 d))
    (hz : z ∈ ball 0 V) (hy : y ∈ ball 0 V) (hr : X.R z ≠ 0) (hr' : X.R y ≠ 0)
    (j : Tag) : Tendsto (fun i => read (drift (P i) (s i) (A i) (b i)) (j,z,y))
      l (𝓝 (read (drift X a c d) (j,z,y))) := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self h.pos
  have hR : Jet l (fun i => (P i).R) X.R V := first h .R h0
  have hJ : Jet l (fun i => (P i).J) X.J V := first h .J h0
  have g (v) (hv : v ∈ ball 0 V) : Tendsto (fun i => gamma (P i) (s i) (A i) (b i) z v)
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
  have u := first h .K hy
  have w := right h .K hz
  exact ((hu.mul ((u.deriv _ hz).sub (hb.mul (u.dd hz h0)))).add
    (hv.mul ((w.deriv _ hy).sub (hb.mul (w.dd hy h0))))).sub
    ((((hs.mul hu).mul hv).mul (hJ.dd hz hy)).mul (g _ hy))

omit [l.IsCountablyGenerated] in
theorem moments {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    {x : I → ℝ≥0} {v : ℝ≥0} (hx : Tendsto x l (𝓝 v)) (hv : 0 < v) :
    Tendsto (fun i => (CutoffMoments.A f (x i):ℂ)) l (𝓝 (CutoffMoments.A f v:ℂ)) ∧
    Tendsto (fun i => (CutoffMoments.slope f (x i):ℂ)) l (𝓝 (CutoffMoments.slope f v:ℂ)) := by
  obtain ⟨k,hk,h⟩ := exists_between (lt_min hv one_pos)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  have hw := hx.eventually (lt_mem_nhds h1)
  have aux (g : ℝ≥0 → ℝ) (C : ℝ)
      (he : ∀ w ≥ k, |g w-g v| ≤ C*|(w:ℝ)-v|) :
      Tendsto (fun i => (g (x i):ℂ)) l (𝓝 (g v:ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (g:=fun i => C*|(x i:ℝ)-v|) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_))
    · exact hw.mono fun i hi => (Real.dist_eq _ _).le.trans (he _ (le_of_lt hi))
    simpa [NNReal.dist_eq] using (tendsto_iff_dist_tendsto_zero.mp hx).const_mul C
  exact ⟨aux _ _ (fun _ hw => (CutoffMoments.regular hk h2.le h1.le hw hf hb).1),
    aux _ _ (fun _ hw => (CutoffMoments.regular hk h2.le h1.le hw hf hb).2.2)⟩
end
end GaussianComparison.Quant.FieldPass
