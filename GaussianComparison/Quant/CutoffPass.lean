import GaussianComparison.Quant.PathExtract
import GaussianComparison.Quant.Barrier

namespace GaussianComparison.Quant.CutoffPass
open Filter Topology Metric Set Moving DriftFields
open scoped NNReal
noncomputable section
variable {T : Type*} [MetricSpace T] {V M : ℝ} {P : ℕ → T → State} {X : T → State}
    {s : ℕ → T → ℂ} {b : T → ℂ} {x : ℕ → T → ℝ≥0}

theorem limit (h : Paths P X V M) (hs : Moves s b) (hn : ∀ t, b t ≠ 0)
    (hx : ∀ n t, variance (P n t) (s n t) = (x n t : ℝ)) :
    ∃ v : T → ℝ≥0, (∀ t, variance (X t) (b t) = (v t : ℝ)) ∧ Moves x v := by
  let v := fun t => (variance (X t) (b t)).re.toNNReal
  have hm : Moves x v := by
    intro t
    have ht := (continuous_real_toNNReal.comp Complex.continuous_re).tendsto
      (variance (X t) (b t))
    simpa [Function.comp_def,hx,v] using ht.comp (variances h hs hn t)
  refine ⟨v,fun t => ?_,hm⟩
  have hv := along (variances h hs hn) tendsto_id (tendsto_const_nhds (x:=t))
  have hu := ((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp
    (along hm tendsto_id (tendsto_const_nhds (x:=t)))
  exact tendsto_nhds_unique (hv.congr' (Eventually.of_forall fun n => hx n t)) hu

variable {U τ κ : ℝ} {σ : ℕ → Icc (0:ℝ) U}
    {Y : ℕ → Icc (0:ℝ) U → ℝ} {v : Icc (0:ℝ) U → ℝ}

theorem pre (hU : 0 ≤ U) (hm : Moves Y v)
    (hs : Tendsto (fun n => (σ n).val) atTop (𝓝 τ))
    (hi : κ < v (projIcc 0 U hU 0))
    (hp : ∀ n (t : Icc (0:ℝ) U), t.val < (σ n).val → κ ≤ Y n t) :
    ∀ t ∈ Icc 0 τ, κ ≤ v (projIcc 0 U hU t) := by
  have hu := le_of_tendsto hs (Eventually.of_forall fun n => (σ n).property.2)
  let g := v ∘ projIcc 0 U hU
  have hb (t) (ht : t ∈ Ico 0 τ) : κ ≤ g t := by
    have h0 : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hu⟩
    have h1 := along hm tendsto_id (tendsto_const_nhds (x:=projIcc 0 U hU t))
    exact ge_of_tendsto h1 ((hs.eventually (lt_mem_nhds ht.2)).mono fun n hn =>
      hp n _ (by rw [projIcc_of_mem hU h0]; exact hn))
  intro t ht
  rcases ht.2.eq_or_lt with he|he
  · subst t
    rcases ht.1.eq_or_lt with h0|h0
    · rw [← h0]; exact hi.le
    have : NeBot (𝓝[Ico (0:ℝ) τ] τ) := by
      rw [nhdsWithin_Ico_eq_nhdsLT h0]
      infer_instance
    exact ge_of_tendsto (((continuity hm).comp continuous_projIcc).continuousWithinAt
      (s:=Ico 0 τ) (x:=τ)) (Eventually.mono self_mem_nhdsWithin hb)
  exact hb _ ⟨ht.1,he⟩

theorem hit (hU : 0 ≤ U) (hm : Moves Y v)
    (hs : Tendsto (fun n => (σ n).val) atTop (𝓝 τ))
    (hi : κ < v (projIcc 0 U hU 0))
    (hp : ∀ n (t : Icc (0:ℝ) U), t.val < (σ n).val → κ ≤ Y n t)
    (he : ∀ n, Y n (σ n) ≤ κ) :
    0 < τ ∧ v (projIcc 0 U hU τ) = κ ∧
    ∀ d, HasDerivWithinAt (v ∘ projIcc 0 U hU) d (Icc 0 τ) τ → d ≤ 0 := by
  have ht := ge_of_tendsto hs (Eventually.of_forall fun n => (σ n).property.1)
  have hσ : Tendsto σ atTop (𝓝 (projIcc 0 U hU τ)) := by
    refine ((continuous_projIcc.tendsto τ).comp hs).congr' ?_
    exact Eventually.of_forall fun n => by simp [projIcc_of_mem hU (σ n).property]
  have hh := pre hU hm hs hi hp
  have h1 := le_of_tendsto (along hm tendsto_id hσ) (Eventually.of_forall he)
  have h2 := le_antisymm h1 (hh _ ⟨ht,le_rfl⟩)
  have h3 : 0 < τ := ht.lt_of_ne (by rintro rfl; exact hi.ne h2.symm)
  exact ⟨h3,h2,fun _ hd => Barrier.no_hit h3 h2 (fun _ hx => hh _ ⟨hx.1,hx.2.le⟩) hd⟩
end
end GaussianComparison.Quant.CutoffPass
