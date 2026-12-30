import GaussianComparison.Quant.Moving

namespace GaussianComparison.Quant.PathExtract
open Filter Metric Topology Set FieldPass DriftFields FieldDiscs FeatureState
open ShiftFeature FeatureLimit FeatureRegular FieldCompact DiscEstimate
noncomputable section
variable {T : Type*} [MetricSpace T] {a A V : ℝ}
    {P : T → State} {Y : T → Values}

def Matches (P : T → State) (Y : T → Values) (a M : ℝ) :=
  ∀ t, (∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), read (P t) (j,z,y) = Y t j z y) ∧
    (∀ j, ∀ z ∈ region a, ∀ y ∈ region a, ‖read (P t) (j,z,y)‖ ≤ M*(2*(1+‖z‖))*(2*(1+‖y‖))) ∧
    (∀ j, ∀ z ∈ region a, ∀ y ∈ region a,
      AnalyticAt ℂ (fun w => read (P t) (j,w,y)) z ∧
      AnalyticAt ℂ (fun w => read (P t) (j,z,w)) y) ∧
    ∀ z ∈ region a, ∀ y ∈ region a,
      AnalyticAt ℂ (fun w : ℂ × ℂ => (P t).K w.1 w.2) (z,y)

omit [MetricSpace T] in
theorem build (ha : 0 < a) (hm : 0 ≤ A)
    (h : ∀ t, Represents a A (Y t)) (hp : ∀ t, Proper (Y t)) :
    ∃ P, Matches P Y a A := by
  choose G hb he using fun t => realise (h t) (hp t)
  exact ⟨fun t => FeatureState.extend (G t),fun t => ⟨he t,
    fun j _ hz _ hy => FeatureRegular.bound ha hm (hb t) j hz hy,
    fun j _ hz _ hy => both ha (hb t) j hz hy,
    fun _ hz _ hy => FeatureLimit.analytic (hb t .K) ha hz hy⟩⟩

omit [MetricSpace T] in
theorem spatial (h : Matches P Y a A) (hm : 0 ≤ A) (hv : V < a/2) (t : T) :
    Spatial (P t) V (A*(2*(1+V))*(2*(1+V))) := by
  obtain ⟨_,hc,hd,_⟩ := h t
  refine ⟨?_,fun j y hy z hz => (hd j z (discRegion hv hz) y (discRegion hv hy)).1,
    fun j z hz y hy => (hd j z (discRegion hv hz) y (discRegion hv hy)).2⟩
  rintro ⟨j,z,y⟩ ⟨hz,hy⟩
  have h1 : ‖z‖ ≤ V := by simpa using mem_closedBall.mp hz
  have h2 : ‖y‖ ≤ V := by simpa using mem_closedBall.mp hy
  have h0 := (norm_nonneg _).trans h1
  exact (hc j z (discRegion hv hz) y (discRegion hv hy)).trans (by gcongr)

variable [CompactSpace T] [Nonempty T] {X : ℕ → T → Values}

structure Result (X : ℕ → T → Values) (φ : ℕ → ℕ) (Y : T → Values)
    (F : ℕ → T → State) (P : T → State) (a A V : ℝ) : Prop where
  mono : StrictMono φ
  lim : Matches P Y a A
  finite : ∀ n, Matches (F n) (X (φ n)) a A
  paths : Moving.Paths F P V (A*(2*(1+V))*(2*(1+V)))
  compact : ∀ j, Continuous (fun v : T × Pair => Y v.1 j v.2.1 v.2.2) ∧
    ∀ K, IsCompact K → TendstoUniformlyOn (fun n => seqField (X (φ n)) j)
      (fun v => Y v.1 j v.2.1 v.2.2) atTop K

theorem extract (ha : 0 < a) (hm : 0 < A) (hV : 0 < V) (hv : V < a/2)
    (h : ∀ n u, Represents a A (X n u)) (hp : ∀ n u, Proper (X n u)) (hc : Controlled X) :
    ∃ φ Y F P, Result X φ Y F P a A V := by
  obtain ⟨φ,Z,hφ,hZ,hg⟩ := FieldCompact.extract ha h hp hc
  obtain ⟨Q,hQ⟩ := build ha hm.le (fun t => (hZ t).1) (fun t => (hZ t).2)
  choose F hF using fun n => build ha hm.le (h (φ n)) (hp (φ n))
  refine ⟨φ,Z,F,Q,hφ,hQ,hF,⟨fun n => spatial (hF n) hm.le hv,spatial hQ hm.le hv,
    hV,by positivity,?_⟩,hg⟩
  intro j z hz _ y hy _
  have he (t) := (hQ t).1 j z hz.le y hy.le
  have hu (n t) := (hF n t).1 j z hz.le y hy.le
  simp_rw [he,hu]
  refine Moving.of_uniform (Metric.tendstoUniformly_iff.mpr fun ε he => ?_) ?_
  · have ht := (hg j).2 _ (isCompact_univ.prod (isCompact_singleton (x:=(z,y))))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε he] with n hn
    intro t
    simpa [seqField,atPair,abs_of_pos hz,abs_of_pos hy,dist_eq_norm_sub,← Complex.ofReal_sub]
      using hn (t,z,y) ⟨mem_univ _,mem_singleton _⟩
  exact Complex.continuous_ofReal.comp ((hg j).1.comp (show Continuous (fun t : T =>
    (t,z,y)) by fun_prop))
end
end GaussianComparison.Quant.PathExtract
