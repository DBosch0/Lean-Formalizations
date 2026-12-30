import GaussianComparison.Quant.Pooling

/-! Continuity and uniformity of single-column predictions on compact data. -/
namespace GaussianComparison.Quant.Consistency
open Filter Topology Metric
variable {X A : Type*} [MetricSpace X] {p : A → ℕ} {d : A → X}
  {F : X → ℝ} {err : A → ℝ → ℝ}

/-- For a finite problem a, err a t is the mean absolute error at prediction t. -/
structure Model (p : A → ℕ) (d : A → X) (F : X → ℝ) (err : A → ℝ → ℝ) : Prop where
  dense : DenseRange d
  repeatable : ∀ a n, ∃ b, n ≤ p b ∧ d b = d a
  triangle : ∀ a t u, |t-u| ≤ err a t + err a u
  change : ∀ a t u, err a t ≤ err a u + |t-u|
  consistent : ∀ (a : ℕ → A) (x : X), Tendsto (p ∘ a) atTop atTop →
    Tendsto (d ∘ a) atTop (𝓝 x) → Tendsto (fun n => err (a n) (F x)) atTop (𝓝 0)

theorem near (h : Model p d F err) (x : X) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∃ n, ∀ a, n ≤ p a → dist (d a) x < r → err a (F x) < ε := by
  by_contra! hc
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a ha hb hd using fun n => hc (r n) (hr n) n
  have hs := h.consistent a x (tendsto_atTop_mono ha tendsto_id)
    (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hb n).le) ht))
  obtain ⟨n,hn⟩ := (hs.eventually (gt_mem_nhds he)).exists
  exact (hd n).not_gt hn

theorem continuous (h : Model p d F err) : Continuous F := by
  refine Metric.continuous_iff.mpr fun x ε he => ?_
  obtain ⟨r,hr,n,hn⟩ := near h x (half_pos he)
  refine ⟨r,hr,fun y hy => ?_⟩
  obtain ⟨s,hs,m,hm⟩ := near h y (half_pos he)
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp h.dense y (min s (r-dist y x))
    (lt_min hs (sub_pos.mpr hy))
  obtain ⟨b,hb,heq⟩ := h.repeatable a (max n m)
  rw [dist_comm] at ha
  rw [Real.dist_eq]
  refine (h.triangle b _ _).trans_lt ?_
  have h1 := hm b (le_trans (le_max_right _ _) hb) (heq.symm ▸ (lt_min_iff.mp ha).1)
  have h2 := hn b (le_trans (le_max_left _ _) hb) (by
    rw [heq]
    linarith [dist_triangle (d a) y x,(lt_min_iff.mp ha).2])
  linarith

theorem uniform [CompactSpace X] (h : Model p d F err) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ a, n ≤ p a → err a (F (d a)) < ε := by
  by_contra! hc
  choose a ha hb using hc
  obtain ⟨x,u,hu,ht⟩ := CompactSpace.tendsto_subseq (d ∘ a)
  have hs := h.consistent (a ∘ u) x (tendsto_atTop_mono (fun n => ha (u n))
    hu.tendsto_atTop) ht
  have hf := ((continuous h).continuousAt (x:=x)).tendsto.comp ht
  obtain ⟨n,hn,hm⟩ := ((hs.eventually (gt_mem_nhds (half_pos he))).and
    (Metric.tendsto_nhds.mp hf _ (half_pos he))).exists
  rw [Real.dist_eq] at hm
  simp only [Function.comp_apply] at hm hn
  linarith [hb (u n), h.change (a (u n)) (F (d (a (u n)))) (F x)]

open MeasureTheory Finset Pooling
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def risk (μ : Measure Ω) (Y : Ω → ℝ) (t : ℝ) := ∫ ω, |Y ω - t| ∂μ

theorem model (h1 : DenseRange d) (h2 : ∀ a n, ∃ b, n ≤ p b ∧ d b = d a)
    {Ω : A → Type*} [∀ a, MeasurableSpace (Ω a)] (ν : ∀ a, Measure (Ω a))
    [∀ a, IsProbabilityMeasure (ν a)] (Y : ∀ a, Ω a → ℝ)
    (hy : ∀ a, Integrable (Y a) (ν a))
    (hs : ∀ (a : ℕ → A) (x : X), Tendsto (p ∘ a) atTop atTop →
    Tendsto (d ∘ a) atTop (𝓝 x) →
    Tendsto (fun n => risk (ν (a n)) (Y (a n)) (F x)) atTop (𝓝 0)) :
    Model p d F (fun a => risk (ν a) (Y a)) := by
  refine ⟨h1,h2,?_,?_,hs⟩
  · intro a t u
    unfold risk
    have h := integral_mono (integrable_const (μ:=ν a) |t-u|)
      (((hy a).sub (integrable_const t)).abs.add ((hy a).sub (integrable_const u)).abs)
      (fun ω => show |t-u| ≤ |Y a ω-t|+|Y a ω-u| by
        rw [abs_sub_comm (Y a ω) t]; exact abs_sub_le _ _ _)
    simp only [Pi.add_apply, integral_add ((hy a).sub (integrable_const t)).abs ((hy a).sub (integrable_const u)).abs] at h
    simpa using h
  · intro a t u
    have h := integral_mono ((hy a).sub (integrable_const t)).abs
      (((hy a).sub (integrable_const u)).abs.add (integrable_const |t-u|))
      (fun ω => show |Y a ω-t| ≤ |Y a ω-u|+|t-u| by
        rw [abs_sub_comm t u]; exact abs_sub_le _ _ _)
    simp only [Pi.add_apply, integral_add ((hy a).sub (integrable_const u)).abs (integrable_const |t-u|)] at h
    simpa [risk] using h

variable {I J : Type*} {D : I → X → ℝ} {L : J → X → ℝ}

def mix {Z : Type*} (c : Cloud Z) (Y : Fin c.size → Ω → ℝ) (ω : Ω) :=
  ∑ i, c.w i * Y i ω

omit [IsProbabilityMeasure μ] in
theorem integrable_mix {Z : Type*} (c : Cloud Z) (Y : Fin c.size → Ω → ℝ)
    (h : ∀ i, Integrable (Y i) μ) : Integrable (mix c Y) μ :=
  integrable_finsetSum _ fun i _ => (h i).const_mul _

theorem mix_bound {Z : Type*} (c : Cloud Z) (Y : Fin c.size → Ω → ℝ)
    (h : ∀ i, Integrable (Y i) μ) (f : Z → ℝ) (t : ℝ) :
    risk μ (mix c Y) t ≤ (∑ i, c.w i * risk μ (Y i) (f (c.x i))) + |c.avg f-t| := by
  let V := fun i ω => c.w i * |Y i ω - f (c.x i)|
  have hv : ∀ i, Integrable (V i) μ := fun i =>
    ((h i).sub (integrable_const _)).abs.const_mul _
  have hb : ∀ ω, |mix c Y ω-t| ≤ (∑ i, V i ω) + |c.avg f-t| := fun ω =>
    (abs_sub_le _ (c.avg f) _).trans (add_le_add_left
      (pooled_error c.w (fun i => Y i ω) (f ∘ c.x) c.pos) _)
  have hi : Integrable (fun ω => ∑ i, V i ω) μ := integrable_finsetSum _ fun i _ => hv i
  refine (integral_mono ((integrable_mix c Y h).sub (integrable_const t)).abs
    (hi.add (integrable_const _)) hb).trans_eq ?_
  simp only [Pi.add_apply,integral_add hi (integrable_const _),
    integral_finsetSum _ (fun i _ => hv i),integral_const,probReal_univ,one_smul]
  simp [V,integral_const_mul,risk]

omit [MetricSpace X] in
theorem grouped (G : Cloud (Group L D))
    (Y : ∀ i, Fin (G.x i).c.size → Ω → ℝ) (hy : ∀ i j, Integrable (Y i j) μ)
    (F : X → ℝ) {ε : ℝ} (he : ∀ i j, risk μ (Y i j) (F ((G.x i).c.x j)) ≤ ε) :
    risk μ (mix G fun i => mix (G.x i).c (Y i)) (G.avg fun g => F g.b) ≤
      ε + G.avg (fun g => |g.c.avg F - F g.b|) := by
  refine (mix_bound G _ (fun i => integrable_mix _ _ (hy i)) (fun g => F g.b) _).trans ?_
  rw [sub_self,abs_zero,add_zero]
  have hi (i : Fin G.size) :
      risk μ (mix (G.x i).c (Y i)) (F (G.x i).b) ≤ ε + |(G.x i).c.avg F - F (G.x i).b| := by
    refine (mix_bound _ _ (hy i) F _).trans (add_le_add_left ?_ _)
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he i j)
      ((G.x i).c.pos j)).trans_eq ?_
    rw [← sum_mul,(G.x i).c.mass,one_mul]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (G.pos i)).trans_eq ?_
  rw [Cloud.avg]
  simp only [mul_add,sum_add_distrib,← sum_mul,G.mass,one_mul]

theorem shared [CompactSpace X] (h : Model p d F err) (hs : Pooling.Score F L D)
    (G : ℕ → Cloud (Group L D))
    (hv : ∀ j, Tendsto (fun n => (G n).avg fun g =>
      g.c.avg fun x => (L j x - L j g.b)^2) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (Y : ∀ n i, Fin ((G n).x i).c.size → Ω n → ℝ)
    (hy : ∀ n i j, Integrable (Y n i j) (ν n))
    (ha : ∀ n i j, ∃ a, n ≤ p a ∧ d a = ((G n).x i).c.x j ∧
      ∀ t, risk (ν n) (Y n i j) t = err a t) :
    Tendsto (fun n => risk (ν n) (mix (G n) fun i => mix ((G n).x i).c (Y n i))
      ((G n).avg fun g => F g.b)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := uniform h (half_pos he)
  filter_upwards [eventually_ge_atTop N,
    (Pooling.limit hs G hv).eventually (gt_mem_nhds (half_pos he))] with n hn hg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg]
  swap
  · exact integral_nonneg fun _ => abs_nonneg _
  refine (grouped (G n) (Y n) (hy n) F (ε:=ε/2) ?_).trans_lt ?_
  · intro i j
    obtain ⟨a,hp,hd,hr⟩ := ha n i j
    rw [hr,← hd]
    exact (hN a (hn.trans hp)).le
  · exact (add_lt_add_right hg _).trans_eq (add_halves ε)

/-- A common bound for the maximum absolute score error and the regret. -/
theorem menu [Fintype I] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)] (Y : ∀ n, I → Ω n → ℝ) (s : ℕ → I → ℝ)
    (hy : ∀ n i, Integrable (Y n i) (ν n))
    (hs : ∀ i, Tendsto (fun n => risk (ν n) (Y n i) (s n i)) atTop (𝓝 0))
    (Z : ∀ n, Ω n → ℝ) (hz : ∀ n, Integrable (Z n) (ν n))
    (hb : ∀ n ω, 0 ≤ Z n ω ∧
      ((∃ i, Z n ω ≤ |Y n i ω-s n i|) ∨
       (∃ i j, s n i ≤ s n j ∧ Z n ω ≤ Y n i ω-Y n j ω))) :
    Tendsto (fun n => ∫ ω, Z n ω ∂ν n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 2*∑ i, risk (ν n) (Y n i) (s n i)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ (fun i _ => hs i)).const_mul (2:ℝ)
  refine squeeze_zero (fun n => integral_nonneg fun ω => (hb n ω).1) (fun n => ?_) ht
  let V := fun i ω => |Y n i ω-s n i|
  have hv : ∀ i, Integrable (V i) (ν n) := fun i =>
    ((hy n i).sub (integrable_const _)).abs
  have hi : Integrable (fun ω => ∑ i, V i ω) (ν n) :=
    integrable_finsetSum _ fun i _ => hv i
  refine (integral_mono (hz n) (hi.const_mul 2) ?_).trans_eq ?_
  · intro ω
    have hl (i : I) : |Y n i ω-s n i| ≤ ∑ j, V j ω :=
      single_le_sum (f:=fun j => V j ω) (fun _ _ => abs_nonneg _) (mem_univ i)
    change Z n ω ≤ 2*∑ j, V j ω
    rcases (hb n ω).2 with ⟨i,hi⟩ | ⟨i,j,hij,hz⟩
    · linarith [hl i,(hb n ω).1]
    · linarith [(abs_le.mp (hl i)).2,(abs_le.mp (hl j)).1]
  · rw [integral_const_mul,integral_finsetSum _ (fun i _ => hv i)]
    rfl

end GaussianComparison.Quant.Consistency
