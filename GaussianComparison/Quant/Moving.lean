import GaussianComparison.Quant.FieldPass

namespace GaussianComparison.Quant.Moving
open Filter Metric Topology Set FieldPass DriftFields FieldDiscs
open scoped NNReal
noncomputable section
variable {T Y : Type*} [MetricSpace T] [MetricSpace Y]
    {F : ℕ → T → Y} {g : T → Y}

def joint (t : T) := (atTop : Filter ℕ) ×ˢ 𝓝 t
def Moves (F : ℕ → T → Y) (g : T → Y) :=
  ∀ t, Tendsto (fun p : ℕ × T => F p.1 p.2) (joint t) (𝓝 (g t))

theorem of_uniform (h : TendstoUniformly F g atTop) (hc : Continuous g) : Moves F g := by
  intro t
  have ht : Tendsto (fun p : ℕ × T => g p.2) (joint t) (𝓝 (g t)) :=
    (hc.tendsto t).comp tendsto_snd
  refine ht.congr_dist (Metric.tendsto_nhds.mpr fun ε he => ?_)
  have hh := Metric.tendstoUniformly_iff.mp h ε he
  filter_upwards [(tendsto_fst (g:=𝓝 t)).eventually hh] with p hp
  simpa [Real.dist_eq] using hp p.2

theorem along (h : Moves F g) {t : T} {φ : ℕ → ℕ} {u : ℕ → T}
    (hφ : Tendsto φ atTop atTop) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => F (φ n) (u n)) atTop (𝓝 (g t)) :=
  (h t).comp (hφ.prodMk hu)

theorem continuity (h : Moves F g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨p,hp,q,hq,he'⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h t) (ε/2) (by positivity))
  filter_upwards [hq] with u hu
  have ht : Tendsto (fun n => F n u) atTop (𝓝 (g u)) :=
    along h tendsto_id tendsto_const_nhds
  exact lt_of_le_of_lt (le_of_tendsto (ht.dist tendsto_const_nhds)
    (hp.mono fun n hn => (he' hn hu).le)) (half_lt_self he)

theorem uniform [CompactSpace T] (h : Moves F g) : TendstoUniformly F g atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  have hh : ∀ᶠ p : ℕ × T in atTop ×ˢ 𝓝ˢ (univ : Set T), dist (g p.2) (F p.1 p.2) < ε := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun t _ => ?_
    have ht : Tendsto (fun p : ℕ × T => g p.2) (joint t) (𝓝 (g t)) :=
      ((continuity h).tendsto t).comp tendsto_snd
    exact (ht.dist (h t)).eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨p,hp,q,hq,he'⟩ := eventually_prod_iff.mp hh
  exact hp.mono fun n hn t => he' hn (mem_of_mem_nhds
    (nhds_le_nhdsSet (mem_univ t) hq))

variable {P : ℕ → T → State} {X : T → State} {V M : ℝ}

structure Paths (P : ℕ → T → State) (X : T → State) (V M : ℝ) : Prop where
  approx : ∀ n t, Spatial (P n t) V M
  limit : ∀ t, Spatial (X t) V M
  pos : 0 < V
  hm : 0 < M
  real : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
    Moves (fun n t => read (P n t) (j,z,y)) (fun t => read (X t) (j,z,y))

theorem converge (h : Paths P X V M) (t : T) :
    Converges (fun p : ℕ × T => P p.1 p.2) (joint t) (X t) V M :=
  ⟨fun p => h.approx p.1 p.2,h.limit t,h.pos,h.hm,fun j z hz hz' y hy hy' =>
    h.real j z hz hz' y hy hy' t⟩

variable {s : ℕ → T → ℂ} {b : T → ℂ} {x : ℕ → T → ℝ≥0} {v : T → ℝ≥0}
    (h : Paths P X V M) (hs : Moves s b) (hn : ∀ t, b t ≠ 0)
include h hs hn

theorem variances :
    Moves (fun n t => variance (P n t) (s n t)) (fun t => variance (X t) (b t)) := by
  intro t
  have : (joint t).IsCountablyGenerated := by unfold joint; infer_instance
  exact covariance (converge h t) (hs t) (hn t) (mem_ball_self h.pos) (mem_ball_self h.pos)

theorem scalar (hx : ∀ n t, variance (P n t) (s n t) = (x n t : ℝ))
    (hv : ∀ t, variance (X t) (b t) = (v t : ℝ)) : Moves x v := by
  intro t
  have ht := (continuous_real_toNNReal.comp Complex.continuous_re).tendsto
    (variance (X t) (b t))
  simpa [Function.comp_def,hx,hv] using ht.comp (variances h hs hn t)

theorem rhs {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ u, |f u| ≤ B)
    (hx : ∀ n t, variance (P n t) (s n t) = (x n t : ℝ))
    (hv : ∀ t, variance (X t) (b t) = (v t : ℝ)) (hp : ∀ t, 0 < v t)
    (j : Tag) {z y : ℂ} (hz : z ∈ ball 0 V) (hy : y ∈ ball 0 V)
    (hr : ∀ t, (X t).R z ≠ 0) (hr' : ∀ t, (X t).R y ≠ 0) :
    Moves (fun n t => read (drift (P n t) (s n t) (CutoffMoments.A f (x n t))
      (CutoffMoments.slope f (x n t))) (j,z,y))
      (fun t => read (drift (X t) (b t) (CutoffMoments.A f (v t))
      (CutoffMoments.slope f (v t))) (j,z,y)) := by
  intro t
  have : (joint t).IsCountablyGenerated := by unfold joint; infer_instance
  obtain ⟨h1,h2⟩ := moments hf hb (scalar h hs hn hx hv t) (hp t)
  exact pass (converge h t) (hs t) (hn t) h1 h2 hz hy (hr t) (hr' t) j
end
end GaussianComparison.Quant.Moving
