import GaussianComparison.Quant.NormalDisc

/-! Locally uniform compactness of step functions. No interpolation is needed. -/
namespace GaussianComparison.Quant.PathCompact
open Metric Set Topology Filter
noncomputable section
variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y] {d : I → X}
    {F : ℕ → X → Y}

def Osc (F : ℕ → X → Y) (d : I → X) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ᶠ n in atTop, ∀ x, dist x (d i) < δ →
    dist (F n x) (F n (d i)) < ε

theorem propagate (hd : DenseRange d) (ho : Osc F d)
    (ht : ∀ i, CauchySeq (fun n => F n (d i))) (K : Set X) (hk : IsCompact K) :
    UniformCauchySeqOn F atTop K := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hh⟩ := ho _ hp
  obtain ⟨T,hT⟩ := hk.elim_finite_subcover (fun i => ball (d i) δ)
    (fun _ => isOpen_ball) (fun x _ => by
      obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd x δ hδ
      exact mem_iUnion.mpr ⟨i,hi⟩)
  choose N hN using fun i => Metric.cauchySeq_iff.mp (ht i) (ε/3) hp
  choose M hM using fun i => eventually_atTop.1 (hh i)
  refine ⟨max (T.sup N) (T.sup M),fun m hm n hn x hx => ?_⟩
  obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp (hT hx)
  have h1 := (Finset.le_sup (f:=N) hi).trans (le_max_left _ (T.sup M))
  have h2 := (Finset.le_sup (f:=M) hi).trans (le_max_right (T.sup N) _)
  have h3 := hN i m (h1.trans hm) n (h1.trans hn)
  linarith [hM i m (h2.trans hm) x hs,hM i n (h2.trans hn) x hs,
    dist_triangle (F m x) (F m (d i)) (F n (d i)),dist_triangle (F m x) (F n (d i)) (F n x),
    dist_comm (F n x) (F n (d i))]

theorem continuous {g : X → Y} (hd : DenseRange d) (ho : Osc F d)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) : UniformContinuous g := by
  refine Metric.uniformContinuous_iff.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hh⟩ := ho (ε/3) (by positivity)
  have h (i) (x) (hx : dist x (d i) < δ) : dist (g x) (g (d i)) ≤ ε/3 :=
    le_of_tendsto ((ht x).dist (ht (d i))) ((hh i).mono fun n hn => (hn _ hx).le)
  refine ⟨δ/2,by positivity,fun x y hxy => ?_⟩
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd x (δ/2) (by positivity)
  have hy : dist y (d i) < δ := by linarith [dist_triangle y x (d i),dist_comm y x]
  linarith [h i x (by linarith),h i y hy,dist_triangle (g x) (g (d i)) (g y),
    dist_comm (g y) (g (d i))]

theorem compact [Countable I] [ProperSpace Y] (hd : DenseRange d) (ho : Osc F d)
    (hb : ∀ i, ∃ y : Y, ∃ M : ℝ, ∀ n, dist (F n (d i)) y ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ UniformContinuous g ∧
      ∀ K, IsCompact K → TendstoUniformlyOn (F ∘ φ) g atTop K := by
  choose y M h using hb
  obtain ⟨L,_,φ,hφ,ht⟩ := (isCompact_univ_pi (fun i => isCompact_closedBall (y i) (M i))).tendsto_subseq
    (x:=fun n i => F n (d i)) (fun n i _ => mem_closedBall.mpr (h i n))
  have hu : Osc (F ∘ φ) d := by
    intro ε he
    obtain ⟨δ,hδ,hh⟩ := ho ε he
    exact ⟨δ,hδ,fun i => hφ.tendsto_atTop.eventually (hh i)⟩
  have hc := propagate hd hu (fun i => (tendsto_pi_nhds.mp ht i).cauchySeq)
  choose g hg using fun x => cauchySeq_tendsto_of_complete
    ((hc {x} isCompact_singleton).cauchySeq (mem_singleton x))
  exact ⟨φ,g,hφ,continuous hd hu hg,fun K hk =>
    (hc K hk).tendstoUniformlyOn_of_tendsto (fun x _ => hg x)⟩

theorem fromTests {S T J : Type*} [MetricSpace S] [MetricSpace T]
    {r : I → S} {t : J → T} {U : ℕ → T × S → Y} {C : ℝ} (hc : 0 < C)
    (hl : ∀ n a x y, dist (U n (a,x)) (U n (a,y)) ≤ C*dist x y)
    (hi : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a b,
      dist (U n (a,r i)) (U n (b,r i)) ≤ C*dist a b + ε) :
    Osc U (fun p : J × I => (t p.1,r p.2)) := by
  intro ε he
  refine ⟨ε/3/C,by positivity,fun p => ?_⟩
  filter_upwards [hi p.2 (ε/3) (by positivity)] with n hn
  rintro ⟨a,x⟩ hx
  rw [Prod.dist_eq,max_lt_iff] at hx
  have h1 := (lt_div_iff₀ hc).mp hx.1
  have h2 := (lt_div_iff₀ hc).mp hx.2
  change dist (U n (a,x)) (U n (t p.1,r p.2)) < ε
  dsimp only at h1 h2
  linarith [hl n a x (r p.2),hn a (t p.1),
    dist_triangle (U n (a,x)) (U n (a,r p.2)) (U n (t p.1,r p.2))]

theorem drift {T : Type*} [MetricSpace T] {U D : ℕ → T → ℝ} {C : ℝ}
    (hl : ∀ n a b, dist (D n a) (D n b) ≤ C*dist a b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a, dist (U n a) (D n a) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a b,
      dist (U n a) (U n b) ≤ C*dist a b + ε := by
  intro ε hε
  filter_upwards [he (ε/2) (by positivity)] with n hn
  intro a b
  linarith [dist_triangle (U n a) (D n a) (U n b),dist_triangle (D n a) (D n b) (U n b),
    dist_comm (U n b) (D n b),hn a,hn b,hl n a b]
end
end GaussianComparison.Quant.PathCompact
