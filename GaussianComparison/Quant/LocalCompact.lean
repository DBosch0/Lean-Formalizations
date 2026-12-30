import GaussianComparison.Quant.PathCompact

namespace GaussianComparison.Quant.LocalCompact
open Filter Metric Topology Set
noncomputable section

variable {X I J : Type*} [MetricSpace X] {F : ℕ → J → X → ℝ} {d : I → X}

def Near (F : ℕ → J → X → ℝ) (d : I → X) :=
  ∀ j x, ∀ ε : ℝ, 0 < ε → ∃ i δ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ y ∈ ball x δ,
    dist (F n j y) (F n j (d i)) < ε

theorem extract [Countable I] [Countable J] (hn : Near F d)
    (hb : ∀ j i, ∃ M : ℝ, ∀ n, |F n j (d i)| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : J → X → ℝ), StrictMono φ ∧ ∀ j, Continuous (g j) ∧
      ∀ K, IsCompact K → TendstoUniformlyOn (fun n => F (φ n) j) (g j) atTop K := by
  choose M h using hb
  obtain ⟨L,_,φ,hφ,ht⟩ := (isCompact_univ_pi (fun p : J × I =>
      isCompact_Icc (a:= -M p.1 p.2) (b:=M p.1 p.2))).tendsto_subseq
    (x:=fun n p => F n p.1 (d p.2)) (fun n p _ => abs_le.mp (h _ _ _))
  have hu (j : J) (K : Set X) (hk : IsCompact K) :
      UniformCauchySeqOn (fun n => F (φ n) j) atTop K := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
    choose i δ hδ he' using fun x => hn j x (ε/3) (by positivity)
    obtain ⟨T,hT⟩ := hk.elim_finite_subcover (fun x => ball x (δ x))
      (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hδ x)⟩)
    choose N hN using fun x => Metric.cauchySeq_iff.mp
      (tendsto_pi_nhds.mp ht (j,i x)).cauchySeq (ε/3) (by positivity)
    choose A hA using fun x => eventually_atTop.1 (hφ.tendsto_atTop.eventually (he' x))
    refine ⟨max (T.sup N) (T.sup A),fun m hm n hn y hy => ?_⟩
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hT hy)
    have h1 := (Finset.le_sup (f:=N) hx).trans (le_max_left _ (T.sup A))
    have h2 := (Finset.le_sup (f:=A) hx).trans (le_max_right (T.sup N) _)
    have h3 : dist (F (φ m) j (d (i x))) (F (φ n) j (d (i x))) < ε/3 :=
      hN x m (h1.trans hm) n (h1.trans hn)
    linarith [hA x m (h2.trans hm) y hxy,hA x n (h2.trans hn) y hxy,
      dist_triangle (F (φ m) j y) (F (φ m) j (d (i x))) (F (φ n) j (d (i x))),
      dist_triangle (F (φ m) j y) (F (φ n) j (d (i x))) (F (φ n) j y),
      dist_comm (F (φ n) j y) (F (φ n) j (d (i x)))]
  choose g hg using fun j x => cauchySeq_tendsto_of_complete
    ((hu j {x} isCompact_singleton).cauchySeq (mem_singleton x))
  refine ⟨φ,g,hφ,fun j => ⟨?_,fun K hk =>
    (hu j K hk).tendstoUniformlyOn_of_tendsto (fun x _ => hg j x)⟩⟩
  refine Metric.continuous_iff.mpr fun x ε he => ?_
  obtain ⟨i,δ,hδ,hc⟩ := hn j x (ε/3) (by positivity)
  have hh (y) (hy : y ∈ ball x δ) : dist (g j y) (g j (d i)) ≤ ε/3 :=
    le_of_tendsto ((hg j y).dist (hg j (d i)))
      (hφ.tendsto_atTop.eventually (hc.mono fun n h => (h y hy).le))
  exact ⟨δ,hδ,fun y hy => by linarith [hh y hy,hh x (mem_ball_self hδ),
                                dist_triangle (g j y) (g j (d i)) (g j x),dist_comm (g j x) (g j (d i))]⟩

theorem samples {S T U : Type*} [MetricSpace S] [MetricSpace T]
    {r : I → S} {t : U → T} {P : ℕ → J → T × S → ℝ}
    (hr : DenseRange r) (ht : DenseRange t)
    (hs : ∀ j x, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ n w, ∀ y ∈ ball x δ,
      dist (P n j (w,y)) (P n j (w,x)) < ε)
    (hc : ∀ j i, ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ᶠ n in atTop, ∀ u v, dist u v < δ →
      dist (P n j (u,r i)) (P n j (v,r i)) < ε) :
    Near P (fun p : U × I => (t p.1,r p.2)) := by
  rintro j ⟨w,x⟩ ε he
  obtain ⟨δ,hδ,h1⟩ := hs j x (ε/3) (by positivity)
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hr x δ hδ
  obtain ⟨η,hη,h2⟩ := hc j i (ε/3) (by positivity)
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp ht w (η/2) (by positivity)
  refine ⟨(k,i),min δ (η/2),by positivity,?_⟩
  filter_upwards [h2] with n hn
  rintro ⟨u,y⟩ hy
  have h3 : dist y x < δ := (le_max_right _ _).trans_lt
    ((mem_ball.mp hy).trans_le (min_le_left ..))
  have h4 : dist u w < η/2 := (le_max_left _ _).trans_lt
    ((mem_ball.mp hy).trans_le (min_le_right ..))
  have h5 := hn u (t k) (by linarith [dist_triangle u w (t k)])
  have h6 := h1 n u (r i) (mem_ball.mpr ((dist_comm _ _).trans_lt hi))
  change dist (P n j (u,y)) (P n j (t k,r i)) < ε
  linarith [h1 n u y h3,dist_comm (P n j (u,r i)) (P n j (u,x)),
    dist_triangle (P n j (u,y)) (P n j (u,x)) (P n j (u,r i)),
    dist_triangle (P n j (u,y)) (P n j (u,r i)) (P n j (t k,r i))]

theorem modulus {T : Type*} [MetricSpace T] {U D : ℕ → T → ℝ} {C : ℝ}
    (hc : 0 < C) (hl : ∀ n a b, dist (D n a) (D n b) ≤ C*dist a b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a, dist (U n a) (D n a) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ᶠ n in atTop, ∀ a b, dist a b < δ →
      dist (U n a) (U n b) < ε := by
  intro ε hε
  refine ⟨ε/2/C,by positivity,?_⟩
  filter_upwards [PathCompact.drift hl he (ε/2) (by positivity)] with n hn
  intro a b hab
  linarith [hn a b,(lt_div_iff₀ hc).mp hab]
end
end GaussianComparison.Quant.LocalCompact
