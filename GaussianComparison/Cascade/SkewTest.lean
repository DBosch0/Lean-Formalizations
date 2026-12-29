/- Passage to limits in conditional one- and two-replica averages. -/
import GaussianComparison.Cascade.SkewPass

open MeasureTheory Real Filter Topology Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.SkPass

set_option linter.unusedSectionVars false
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}
  {P : ℕ → Measure M} [∀ i, IsProbabilityMeasure (P i)]
  {π₀ : Measure S} [IsFiniteMeasure π₀] [NeZero π₀]
  {H U : Branch M r → S → ℝ} {F : ℕ → Branch M r → S → ℝ}

variable {l : ℕ} {ω : Branch M r} {C : ℝ}
local notation "X" => Branch M r × S

lemma cBound (hm : Measurable (Function.uncurry H)) (ha : GoodAt P π₀ H l ω)
    {g : X → X → ℝ} (hg : PB C g) (hc : 0 ≤ C) :
    |condPair P π₀ H l g ω| ≤ C := by
  apply abs_condB_le P π₀ hm ha.1 ha.2 ((measurable_condB_param P π₀ hm l hg.meas).comp
    (measurable_id.prodMk measurable_const)) hc
  exact fun x => abs_condB_le P π₀ hm ha.1 ha.2 (hg.left x).meas hc (hg.bd x)

variable (h : Pass P π₀ H U F) (e : Local P π₀ H U F l ω)
include h e

lemma Pass.cb {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, OB C (f n)) (hc : 0 ≤ C)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => condB P π₀ (F n) l (f n) ω) atTop (𝓝 (condB P π₀ H l g ω)) := by
  have sm : Measurable fun z => spl ω z l :=
    (spl_mp_gen P l).measurable.comp (measurable_const.prodMk measurable_id)
  refine tests (w := fun n z => Wprod P (lfE π₀ (F n)) l r (spl ω z l))
    (v := fun z => Wprod P (lfE π₀ H) l r (spl ω z l))
    (f := fun n z => ∫ s, f n (spl ω z l,s) ∂π₀.tilted (F n (spl ω z l)))
    (g := fun z => ∫ s, g (spl ω z l,s) ∂π₀.tilted (H (spl ω z l))) (C := C)
    e.hn e.hg (fun _ _ => Wprod_nonneg _ _ _ _ _) (fun _ => Wprod_nonneg _ _ _ _ _) e.wt
    (fun n => (measurable_leaf_avg π₀ (h.fm n) (hf n).meas).comp sm) (fun n => ?_) ?_
  · exact Eventually.of_forall fun z => abs_leaf_avg_le π₀
      ((h.fm n).comp (measurable_prodMk_left (x := spl ω z l)))
      ((hf n).meas.comp (measurable_prodMk_left (x := spl ω z l))) hc (fun _ => (hf n).bd _)
  filter_upwards [e.leaf] with z hz
  let y := spl ω z l
  have m (n) : Measurable (F n y) := (h.fm n).comp (measurable_prodMk_left (x := y))
  have a := loglim hz.1 hz.2 m (fun n => Eventually.of_forall (h.le n y)) (Eventually.of_forall (h.lim y))
  simp only [integral_tilted_eq]
  refine (a.inv₀ (integral_exp_pos hz.2).ne').mul ?_
  refine tendsto_integral_of_dominated_convergence (fun s => exp (U y s) * C)
    (fun n => ((m n).exp.mul ((hf n).meas.comp (measurable_prodMk_left (x := y)))).aestronglyMeasurable)
    (hz.1.mul_const _) (fun n => Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
  · rw [norm_mul, Real.norm_eq_abs,abs_exp,Real.norm_eq_abs]
    exact mul_le_mul (exp_le_exp.mpr (h.le n y s)) ((hf n).bd _) (abs_nonneg _) (exp_pos _).le
  · exact (Real.continuous_exp.continuousAt.tendsto.comp (h.lim y s)).mul (ht (y,s))

lemma Pass.cp {f : ℕ → X → X → ℝ} {g : X → X → ℝ} (hf : ∀ n, PB C (f n)) (hc : 0 ≤ C)
    (ht : ∀ x y, Tendsto (fun n => f n x y) atTop (𝓝 (g x y))) :
    Tendsto (fun n => condPair P π₀ (F n) l (f n) ω) atTop (𝓝 (condPair P π₀ H l g ω)) := by
  refine h.cb e (C := C) (f := fun n x => condB P π₀ (F n) l (f n x) ω) (g := fun x => condB P π₀ H l (g x) ω)
    (fun n => ⟨(measurable_condB_param P π₀ (h.fm n) l (hf n).meas).comp
      (f := fun x => (x,ω)) (measurable_id.prodMk measurable_const), fun x => abs_condB_le P π₀ (h.fm n) (e.hn n).1 (e.hn n).2
        ((hf n).left x).meas hc ((hf n).bd x)⟩) hc (fun x => ?_)
  exact h.cb e (f := fun n => f n x) (g := g x) (fun n => (hf n).left x) hc (ht x)

omit e in
lemma Pass.av {f : ℕ → Branch M r → ℝ} {g : Branch M r → ℝ} (hl : l ≤ r)
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n, ∀ z, GoodAt P π₀ (F n) l z → |f n z| ≤ C)
    (ht : ∀ z, Local P π₀ H U F l z → Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => ∫ z, Wprod P (lfE π₀ (F n)) 0 r z * f n z ∂brLaw P r) atTop
      (𝓝 (∫ z, Wprod P (lfE π₀ H) 0 r z * g z ∂brLaw P r)) := by
  exact tests (fun n => integrable_Wprod P π₀ (h.fm n) (h.ff n) (Nat.zero_le r) le_rfl)
    (integrable_Wprod P π₀ h.hm h.hf (Nat.zero_le r) le_rfl)
    (fun _ _ => Wprod_nonneg _ _ _ _ _) (fun _ => Wprod_nonneg _ _ _ _ _) (h.wlim 0)
    hf (fun n => (h.loc hl).mono fun z hz => hb n z (hz.hn n)) ((h.loc hl).mono ht)

end GaussianComparison.Cascade.SkPass
