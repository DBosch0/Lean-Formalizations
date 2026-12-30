import GaussianComparison.Quant.ProfileSeries

namespace GaussianComparison.Quant.HaarScore
open Profile ProfileSpace ProfileMetric ProfileSeries ProfileFlow PooledRisk
open MeasureTheory Filter Topology GridFlow Consistency Pooling
noncomputable section
variable {a h v : ℝ} {b : Rotation.Params} (c : Config b a h) (hv : 0 < v)

def Sol (b : Rotation.Params) (x : space a h v) (t : ℝ) :=
  ∃ g, Solves b.f frac x g ∧ Tendsto g atTop (𝓝 (t:ℂ))

theorem unique {x : space a h v} {t u : ℝ} (ht : Sol b x t) (hu : Sol b x u) : t = u := by
  obtain ⟨g,hg,hl⟩ := ht
  obtain ⟨k,hk,hr⟩ := hu
  apply Complex.ofReal_injective
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  have he := ProfileFlow.path b.mono.measurable b.bound
    (s:=frac) (fun y _ => (ActiveInterval.fracDeriv y).continuousAt.continuousWithinAt)
    (fun y _ => nz y) hg hg hk (fun _ => rfl) (fun _ => rfl) (fun _ => by ring) z hz
  simpa using he

include c hv in
theorem existsScore (x : space a h v) : ∃ t, Sol b x t := by
  obtain ⟨A,hd,hx⟩ := realise x
  obtain ⟨S,μ,hs⟩ := series c hv hd hx
  obtain ⟨t,_,hl⟩ := convergence hs
  exact ⟨t,_,solves hs,hl⟩

def score (c : Config b a h) (hv : 0 < v) (x : space a h v) :=
  (existsScore c hv x).choose

theorem affinity (x y z : space a h v)
    (hm : ∀ i, z.val i = (x.val i+y.val i)/2)
    (he : ∀ i, x.val (ProfileGroup.idx i) = y.val (ProfileGroup.idx i)) :
    (score c hv x+score c hv y)/2 = score c hv z :=
  ProfileFlow.affinity b.mono.measurable b.bound
    (s:=frac) (fun t _ => (ActiveInterval.fracDeriv t).continuousAt.continuousWithinAt)
    (fun t _ => nz t) (fun w => (existsScore c hv w).choose_spec) _ _ _ hm he

theorem column (A : ℕ → Data a h v) (x : space a h v) (hd : Tendsto (dim ∘ A) atTop atTop)
    (hx : Tendsto (point ∘ A) atTop (𝓝 x)) :
    Tendsto (fun n => risk (law (A n)) (loss c (A n)) (score c hv x)) atTop (𝓝 0) := by
  obtain ⟨S,μ,hs⟩ := series c hv hd hx
  obtain ⟨t,ht,hl⟩ := convergence hs
  rw [unique (show Sol b x (score c hv x) from (existsScore c hv x).choose_spec)
    (show Sol b x t from ⟨_,solves hs,hl⟩)]
  exact ht

theorem continuous : Continuous (score c hv) := by
  let : MetricSpace (space a h v) := TopologicalSpace.metrizableSpaceMetric _
  exact Consistency.continuous (Consistency.model (dense a h v) repeatable law (loss c)
    (integrable c) (column c hv))

def pooled (c : Config b a h) (hv : 0 < v) (B : Cloud (Batch a h v)) :=
  B.avg fun D => score c hv (pack D).b

theorem predict (B : ℕ → Cloud (Batch a h v))
    (hs : ∀ q : ℚ, 0 < q → Tendsto (fun n => (B n).avg (varL (q:ℝ))) atTop (𝓝 0))
    (hd : ∀ N, ∀ᶠ n in atTop, ∀ i, N ≤ dim ((B n).x i).base)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (Y : ∀ n i, Fin ((B n).x i).r → Ω n → ℝ)
    (hy : ∀ n i j, Integrable (Y n i j) (ν n))
    (hr : ∀ n i j t, risk (ν n) (Y n i j) t =
      risk (law (col ((B n).x i) j)) (loss c (col ((B n).x i) j)) t) :
    Tendsto (fun n => risk (ν n) (Consistency.mix (B n) fun i =>
      Consistency.mix (pack ((B n).x i)).c (Y n i)) (pooled c hv (B n))) atTop (𝓝 0) :=
  PooledRisk.predict _ (affinity c hv) law (loss c) (integrable c) (column c hv)
    B hs hd ν Y hy hr
end
end GaussianComparison.Quant.HaarScore
