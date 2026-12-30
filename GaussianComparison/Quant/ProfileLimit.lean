import GaussianComparison.Quant.ProfileShift

/-! Convergence at the recorded rational shifts implies locally uniform
convergence at all shifts. Evaluate at absolute values to include zero. -/
namespace GaussianComparison.Quant.ProfileLimit
open Profile ProfileSpace BlockData Filter Topology Metric
noncomputable section

theorem extend {X I : Type*} [MetricSpace X] {d : I → X} (hd : DenseRange d)
    (F : ℕ → X → ℝ) {C : ℝ} (hc : 0 < C)
    (hl : ∀ n x y, dist (F n x) (F n y) ≤ C * dist x y)
    (ht : ∀ i, CauchySeq (fun n => F n (d i))) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ K, IsCompact K → TendstoUniformlyOn F f atTop K := by
  have hu (K : Set X) (hk : IsCompact K) : UniformCauchySeqOn F atTop K := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
    let U := fun i => Metric.ball (d i) (ε/3/C)
    obtain ⟨T,hT⟩ := hk.elim_finite_subcover U (fun _ => isOpen_ball) (fun x _ => by
      obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd x (ε/3/C) (by positivity)
      exact Set.mem_iUnion.mpr ⟨i,hi⟩)
    choose N hN using fun i => Metric.cauchySeq_iff.mp (ht i) (ε/3) (by positivity)
    refine ⟨T.sup N,fun m hm n hn x hx => ?_⟩
    obtain ⟨i,hi,hs⟩ := Set.mem_iUnion₂.mp (hT hx)
    have h1 := Finset.le_sup (f:=N) hi
    have h2 : C * dist x (d i) < ε/3 := by
      rw [mul_comm]; exact (lt_div_iff₀ hc).mp hs
    have h3 := hN i m (h1.trans hm) n (h1.trans hn)
    linarith [hl m x (d i),hl n x (d i),dist_triangle (F m x) (F m (d i)) (F n (d i)),
      dist_triangle (F m x) (F n (d i)) (F n x),dist_comm (F n x) (F n (d i))]
  choose f hf using fun x => cauchySeq_tendsto_of_complete
    ((hu {x} isCompact_singleton).cauchySeq (Set.mem_singleton x))
  refine ⟨f,?_,fun K hk => (hu K hk).tendstoUniformlyOn_of_tendsto (fun x _ => hf x)⟩
  have hlip : LipschitzWith ⟨C,hc.le⟩ f := lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    le_of_tendsto ((hf x).dist (hf y)) (Eventually.of_forall fun n => hl n x y)
  exact hlip.continuous

variable {a h v : ℝ} {A : ℕ → Data a h v} {x : space a h v}

theorem at_index (ht : Tendsto (point ∘ A) atTop (𝓝 x)) (j : Index) :
    Tendsto (fun n => coord (A n) j) atTop (𝓝 (x.val j)) :=
  ((continuous_apply j).comp continuous_subtypeVal).continuousAt.tendsto.comp ht

theorem fit (ht : Tendsto (point ∘ A) atTop (𝓝 x)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n z => L (A n).l (A n).w |z|) f atTop S := by
  refine extend Rat.denseRange_cast _ (C:=1) one_pos ?_
    (fun q => (at_index ht (.inr (.inr (.inl q)))).cauchySeq)
  intro n z y
  rw [Real.dist_eq,Real.dist_eq,one_mul]
  exact (ProfileShift.fit (A n) (abs_nonneg z) (abs_nonneg y)).trans (abs_abs_sub_abs_le _ _)

theorem trace (ht : Tendsto (point ∘ A) atTop (𝓝 x)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n z => J (A n).l (A n).T |z|) f atTop S := by
  have hp := positive (A 0)
  have ha := (A 0).pos
  refine extend Rat.denseRange_cast _ (C:=h/a^2) (by positivity) ?_
    (fun q => (at_index ht (.inr (.inl q))).cauchySeq)
  intro n z y
  rw [Real.dist_eq,Real.dist_eq]
  exact (ProfileShift.trace (A n) (abs_nonneg z) (abs_nonneg y)).trans
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by positivity))

theorem kernel (ht : Tendsto (point ∘ A) atTop (𝓝 x)) :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n z => K (A n).l (A n).T (A n).w |z.1| |z.2|) f atTop S := by
  have hp := positive (A 0)
  have ha := (A 0).pos
  refine extend (Rat.denseRange_cast.prodMap Rat.denseRange_cast) _ (C:=2*(h/a))
    (by positivity) ?_ (fun q => (at_index ht (.inr (.inr (.inr q)))).cauchySeq)
  intro n z y
  let F := K (A n).l (A n).T (A n).w
  refine (dist_triangle _ (F |y.1| |z.2|) _).trans ?_
  rw [Real.dist_eq,Real.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have hh : 0 ≤ h/a := by positivity
  have h1 := (ProfileShift.kernel (A n) (abs_nonneg z.1) (abs_nonneg y.1)
    (abs_nonneg z.2)).trans (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans
      (le_max_left _ |z.2-y.2|)) hh)
  have h2 := (ProfileShift.kernel (A n) (abs_nonneg z.2) (abs_nonneg y.2)
    (abs_nonneg y.1)).trans (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans
      (le_max_right |z.1-y.1| _)) hh)
  rw [ProfileShift.sym (A n) |z.2|,ProfileShift.sym (A n) |y.2|] at h2
  exact (add_le_add h1 h2).trans_eq (by ring)

end
end GaussianComparison.Quant.ProfileLimit
