import GaussianComparison.Attention.ShortcutFixedTime

/-! Paper VII, Theorem 6.3. Right continuity in the starting scale
from the all-sequences form of the fixed-time theorem. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
noncomputable section

theorem slow_diagonal {p : ℕ → ℕ → Prop} (hp : ∀ j, ∀ᶠ d in atTop, p j d) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ d in atTop, p (j d) d := by
  classical
  let j := fun d => Nat.findGreatest (fun i => p i d) d
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k,hp k] with d hd hh
    exact Nat.le_findGreatest hd hh
  refine ⟨j,hj,?_⟩
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with d hd
  exact Nat.findGreatest_of_ne_zero (P := fun i => p i d) (n := d) rfl hd.ne'

theorem scale_right {A : ℕ → Type} [∀ d, MeasurableSpace (A d)]
    (P : ∀ d, Measure (A d)) [∀ d, IsProbabilityMeasure (P d)]
    {X : Type} [PseudoMetricSpace X] (f : ∀ d, ℝ → A d → X) (V : ℝ → X)
    (hall : ∀ (a : ℕ → ℝ) (b : ℝ), Tendsto a atTop (𝓝 b) → (∀ d, 0 < a d) →
      Tendsto (fun w : Σ d, A d => f w.1 (a w.1) w.2) (probable P) (𝓝 (V b))) :
    Tendsto V (𝓝[>] 0) (𝓝 (V 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra hn
  have hbad : ∃ᶠ a in 𝓝[>] (0:ℝ), ε ≤ dist (V a) (V 0) := by
    intro hz
    exact hn (hz.mono fun _ hx => not_le.mp hx)
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have aux (i : ℕ) : ∃ a : ℝ, ε ≤ dist (V a) (V 0) ∧ 0 < a ∧ a < 1/(i+1:ℝ) :=
    (hbad.and_eventually (hp.and (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : (0:ℝ) < 1/(i+1:ℝ)))))).exists
  choose a ha hpos hb using aux
  have ht : Tendsto a atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun i => (hpos i).le) (fun i => (hb i).le)
  have small (i : ℕ) : ∀ᶠ d in atTop, (P d).real
      {x | ε/2 ≤ dist (f d (a i) x) (V (a i))} < 1/2 :=
    ((probable_iff P).mp (hall (fun _ => a i) _ tendsto_const_nhds (fun _ => hpos i))
      _ (half_pos he)).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨j,hj,hgood⟩ := slow_diagonal small
  have hlim := (probable_iff P).mp (hall (a ∘ j) 0 (ht.comp hj) (fun d => hpos _))
    _ (half_pos he)
  obtain ⟨d,hd,hd'⟩ := (hgood.and (hlim.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  apply (not_lt_of_ge (le_refl (1:ℝ)))
  have h := add_lt_add hd hd'
  rw [add_halves] at h
  refine lt_of_le_of_lt ?_ h
  rw [← probReal_univ (μ := P d)]
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro x _
  simp only [Set.mem_union,Set.mem_ofPred_eq,Function.comp_apply]
  by_contra! hx
  have hh := dist_triangle (V (a (j d))) (f d (a (j d)) x) (V 0)
  rw [dist_comm (V (a (j d))) (f d (a (j d)) x)] at hh
  linarith [ha (j d)]


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {ρ : ℝ} {g : ℕ → ℝ}

variable {α l : ℝ}

theorem fixed_time_right (h : FixedData N u v w α l) (a b : ℝ) (ha : a ≠ 0)
    (reg : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun s => (limitRun a b l s (1-2*(reg/α)) α ha h.positive g k).values)
      (𝓝[>] (0:ℝ)) (𝓝 (limitRun a b l 0 (1-2*(reg/α)) α ha h.positive g k).values) := by
  exact scale_right (fun d => sampleLaw (tokenLaw (F d)) (N d))
    (fun d s X => trainingValues (u d) (v d) (w d) a b s d (reg*d/N d) g k X)
    (fun s => (limitRun a b l s (1-2*(reg/α)) α ha h.positive g k).values)
    (fun r _ hr hp => fixed_time h a b ha hr (Eventually.of_forall hp) reg g k)

def overlapGap (x : ℝ × ℝ × ℝ) := |x.2.1|-|x.1|

theorem ranking_cont : Continuous overlapGap := by unfold overlapGap; fun_prop

theorem fixed_ranking (h : FixedData N u v w α l) (a b : ℝ) (ha : a ≠ 0)
    (reg : ℝ) (g : ℕ → ℝ) (k : ℕ) (sg : ℝ)
    (hgap : 0 < sg * overlapGap (limitRun a b l 0 (1-2*(reg/α)) α ha h.positive g k).values) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ x in trainingFilter F N,
      0 < sg * overlapGap (trainingValues (u x.1) (v x.1) (w x.1) a b s x.1
        (reg*x.1/N x.1) g k x.2) := by
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hl := (ranking_cont.continuousAt.tendsto.comp (fixed_time_right h a b ha reg g k)).const_mul sg
  filter_upwards [hp,hl.eventually (lt_mem_nhds hgap)] with s hs hh
  have ht := fixed_time h a b ha (r := fun _ => s) tendsto_const_nhds
    (Eventually.of_forall fun _ => hs) reg g k
  exact ((ranking_cont.continuousAt.tendsto.comp ht).const_mul sg).eventually (lt_mem_nhds hh)

end
end GaussianComparison.Attention.Shortcut
