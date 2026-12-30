import GaussianComparison.Quant.RotationField

namespace GaussianComparison.Quant.TypicalPath
open Filter Topology Set Real Rotation FieldDiscs FeatureState FieldCompact GridFlow GridClock
open scoped NNReal
noncomputable section
variable {b : Params} {U W w : ℝ} {s : ℕ → Sample b}

def fields (s : ℕ → Sample b) (n : ℕ) (t : Times U) := obs (s n) (layer (s n) t)

structure Typical (s : ℕ → Sample b) (U W w : ℝ) : Prop where
  grows : Tendsto (width ∘ s) atTop atTop
  mass : Tendsto (fun n => Rotation.mass (s n).input) atTop (𝓝 w)
  spread : ∀ t : Times U, Tendsto (fun n => RotationField.spread (s n) t) atTop (𝓝 (exp (-t.val)*W))
  errors : ∀ j q, GridLimit.Errors (width ∘ s) U j
    (fun n i => atPair (obs (s n) i) j (test q))
    (fun n i => atPair (pred (s n) i) j (test q))

theorem subseq (h : Typical s U W w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Typical (s ∘ φ) U W w :=
  ⟨h.grows.comp hφ,h.mass.comp hφ,fun t => (h.spread t).comp hφ,
    fun j q ε he => hφ.eventually (h.errors j q ε he)⟩

theorem bounded (h : Typical s U W w) (hu : 0 ≤ U) (j : Tag) (q : Pair) :
    GridLimit.Bounded (width ∘ s) U (fun n i => atPair (pred (s n) i) j q) := by
  let z := |q.1|
  let y := |q.2|
  let c := PrefixError.cost b.a b.H b.W b.B (exp U) j z y
  obtain ⟨u,hh,hδ⟩ := StepCost.small c b.grid.card zero_lt_one
  have ht := (GridClock.grows U hu).comp h.grows
  obtain ⟨D,hD⟩ := eventually_atTop.1 hδ
  refine ⟨2+|c.second|,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (max D 2))] with n hn
  intro i hi
  let r := s n
  change max D 2 ≤ width r-index (width r) U at hn
  change i ≤ index (width r) U at hi
  have hp := GridClock.ratio r.input.pos hu
  have hk : index (width r) U + 2 ≤ width r := by omega
  have h1 := PrefixMaximal.bounded r.input.e j r.input.data
    (i:=i) (by change i < width r; omega) (by change 2 ≤ width r-i; omega) r.orth (PrefixMaximal.ratio hi hk hp)
    (z:=z) (t:=y) (abs_nonneg _) (abs_nonneg _) hh.1 hh.2
  rw [r.input.lower] at h1
  refine h1.trans ?_
  have h2 := hD (width r-i) (by omega)
  change 1+c.second+c.bias (StepCost.args (width r-i) b.grid.card u) ≤ _
  linarith [le_abs_self c.second]

theorem good (h : Typical s U W w) (hu : 0 ≤ U) :
    GridPass.Good (width ∘ s) (obs ∘ s) (pred ∘ s) U := by
  intro j q
  exact ⟨bounded h hu j (test q),h.errors j q⟩

variable {L V : ℝ} {F : ℕ → Times U → DriftFields.State} {P : Times U → DriftFields.State}
    {Y : Times U → Values}

theorem finiteMatch (h : ∀ n, PathExtract.Matches (F n) (fields s n) b.a L)
    (n : ℕ) (t : Times U) : RotationField.Match (s n) t (F n t) := by
  refine ⟨(h n t).1,?_⟩
  intro j z hz y hy
  exact (h n t).2.2.1 j _ (FeatureRegular.realRegion b.pos ⟨z,hz,rfl⟩)
    _ (FeatureRegular.realRegion b.pos ⟨y,hy,rfl⟩)

theorem solve (h : Typical s U W w) (hu : 0 ≤ U) (hw : 0 < w) (hW : 0 < W)
    (hv : V < b.a/2) (hM : 1 ≤ L)
    (hp : Moving.Paths F P V L) (hF : ∀ n, PathExtract.Matches (F n) (fields s n) b.a (cap b U))
    (hP : PathExtract.Matches P Y b.a (cap b U)) :
    ∃ v, GridSolution.Solves b.f U (P ∘ projIcc 0 U hu) v := by
  let x := fun n (t : Times U) => RotationField.var (s n) t
  have hh := finiteMatch hF
  have ht : Tracks (width ∘ s) U V L b.f (obs ∘ s) (pred ∘ s) F P x :=
    ⟨h.grows,good h hu,hp,fun n t => RotationField.variance_eq (hh n t),
      fun n t => (hh n t).real,fun n t => RotationField.prediction (hh n t)⟩
  have he : GridSolution.Estimates F (width ∘ s) (fun n t => RotationField.spread (s n) t)
      b.a b.H W :=
    ⟨h.spread,fun n t => (RotationField.spectral (hh n t)).1,
      fun n t => (RotationField.spectral (hh n t)).2,fun n t => RotationField.upper (hh n t)⟩
  obtain ⟨v,hv',hm⟩ := GridFlow.limit ht
  let t : Times U := projIcc 0 U hu 0
  have h0 : (t:ℝ) = 0 := by simp [t]
  have h1 := (NNReal.continuous_coe.tendsto _).comp
    (Moving.along hm tendsto_id (tendsto_const_nhds (x:=t)))
  have h2 : (v t:ℝ) = w := tendsto_nhds_unique h1 (h.mass.congr' (Eventually.of_forall
    fun n => by simp only [Function.comp_apply,id_eq,x,h0,RotationField.start]))
  exact ⟨_,GridSolution.solve ht he hu (zero_lt_one.trans_le b.large) hW b.pos hv hM
    b.mono.measurable b.bound b.gap b.low hm hv' (show (0:ℝ) < v t by rwa [h2]) hP⟩


structure Limit (b : Params) (U : ℝ) (hu : 0 ≤ U) where
  Y : Times U → Values
  P : Times U → DriftFields.State
  matchesFields : PathExtract.Matches P Y b.a (cap b U)
  solution : ∃ v, GridSolution.Solves b.f U (P ∘ projIcc 0 U hu) v
  continuous : ∀ j, Continuous (fun x : Times U × Pair => Y x.1 j x.2.1 x.2.2)

def Converges (s : ℕ → Sample b) (Y : Times U → Values) :=
  ∀ j, ∀ K, IsCompact K → TendstoUniformlyOn (fun n => seqField (fields s n) j)
    (fun x => Y x.1 j x.2.1 x.2.2) atTop K

theorem extract (h : Typical s U W w) (hu : 0 ≤ U) (hw : 0 < w) (hW : 0 < W) :
    ∃ (φ : ℕ → ℕ) (Q : Limit b U hu), StrictMono φ ∧ Converges (s ∘ φ) Q.Y := by
  have : Nonempty (Times U) := ⟨⟨0,le_rfl,hu⟩⟩
  have hm : 1 ≤ cap b U := le_max_left ..
  have ha := b.pos
  have hv : 0 < b.a/4 := by positivity
  have hv' : b.a/4 < b.a/2 := by linarith
  obtain ⟨φ,Z,F,Q,hq⟩ := PathExtract.extract (X:=fields (U:=U) s)
    ha (zero_lt_one.trans_le hm) hv hv'
    (fun n t => (represented (s n) t.property).1)
    (fun n t => (represented (s n) t.property).2)
    (GridPass.control h.grows hu (good h hu))
  have hM : 1 ≤ cap b U*(2*(1+b.a/4))*(2*(1+b.a/4)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm (by linarith)) (by linarith)
  have he := solve (subseq h hq.mono.tendsto_atTop) hu hw hW hv' hM hq.paths hq.finite hq.lim
  exact ⟨φ,⟨Z,Q,hq.lim,he,fun j => (hq.compact j).1⟩,hq.mono,fun j => (hq.compact j).2⟩

end
end GaussianComparison.Quant.TypicalPath
