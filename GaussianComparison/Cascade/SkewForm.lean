/- The two thermal-overlap tests and their stability under changes of exponent. -/
import GaussianComparison.Cascade.SkewStat
import GaussianComparison.Cascade.SkewCode

open MeasureTheory Real Filter Topology Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.SkPass

set_option linter.unusedSectionVars false
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}
  {P : ℕ → Measure M} [∀ i, IsProbabilityMeasure (P i)]
  {π₀ : Measure S} [IsFiniteMeasure π₀] [NeZero π₀]
  {H U : Branch M r → S → ℝ} {F : ℕ → Branch M r → S → ℝ}

open scoped Matrix.Norms.Elementwise MatrixOrder
variable {k N : ℕ} {Sm : M → S → Mat N k} {Sg : ℕ → KM k} {CS μ : ℝ}

scoped instance skprob (P : ℕ → Measure M) [∀ i, IsProbabilityMeasure (P i)] (N k j : ℕ) :
    IsProbabilityMeasure (skLaw P N k j) := by unfold skLaw; infer_instance

def skewT (z : KM k × KM k) := frob (skewPart z.1) (skewPart z.1)
def thermT (z : KM k × KM k) := frob (z.1-z.2) (z.1-z.2)

lemma csk : Continuous (skewT (k := k)) := by
  unfold skewT
  simp only [frob,skewPart,Matrix.smul_apply,Matrix.sub_apply,Matrix.transpose_apply,smul_eq_mul]
  fun_prop
lemma cth : Continuous (thermT (k := k)) := by
  unfold thermT
  simp only [frob,Matrix.sub_apply]; fun_prop

def Bound (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ)
    (Sm : M → S → Mat N k) (Sg : ℕ → KM k) (CS μ : ℝ) :=
  avStat (skLaw P N k) π₀ (skH H Sm Sg) (skOv Sm) skewT ≤
    avStat (skLaw P N k) π₀ (skH H Sm Sg) (skOv Sm) thermT ∧
  avStat (skLaw P N k) π₀ (skH H Sm Sg) (skOv Sm) thermT ≤
    5 * √k * CS ^ 2 * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ))

lemma mh (hm : Measurable (Function.uncurry H)) (hs : Measurable (Function.uncurry Sm)) (Sg : ℕ → KM k) :
    Measurable (Function.uncurry (skH H Sm Sg)) := by
  have a : Measurable (fun x : Branch (SkMark M N k) r × S => ((x.1 0).1,x.2)) :=
    (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk measurable_snd
  unfold Function.uncurry skH
  simp only [trace_T_mul,skField,Matrix.sum_apply,Matrix.mul_apply,Xof,Matrix.of_apply]
  refine (hm.comp ((measurable_pi_iff.mpr fun i => measurable_fst.comp
    ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)).add ?_
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => Measurable.mul ?_
    (Matrix.measurable_apply.comp (hs.comp a))
  change Measurable (fun x : Branch (SkMark M N k) r × S => ∑ l : Fin (r+1), ∑ b : Fin k, (x.1 l).2 (i,b) * skT Sg l b j)
  refine Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun b _ => ?_
  exact (((measurable_pi_apply (i,b)).comp measurable_snd).comp ((measurable_pi_apply l).comp measurable_fst)).mul_const _

lemma bt (hs : Measurable (Function.uncurry Sm)) (hb : ∀ m s, frob (Sm m s) (Sm m s) ≤ N * CS)
    {χ : KM k × KM k → ℝ} (hc : Continuous χ) :
    ∃ B C, BTest (r := r) (skOv Sm) χ B C := by
  let L := √((N:ℝ)*CS)
  let b := Metric.closedBall (0 : Mat N k) L
  have hi (m s) : Sm m s ∈ b := by
    unfold b; rw [Metric.mem_closedBall,dist_zero_right]
    exact (Matrix.norm_le_iff (sqrt_nonneg _)).mpr fun i j => abs_entry_le (hb m s) i j
  have cgC : Continuous fun p : Mat N k × Mat N k => cg (N:ℝ) p.1 p.2 := by unfold cg; fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : Mat N k) L).prod
    (isCompact_closedBall (0 : Mat N k) L)).exists_bound_of_continuousOn cgC.continuousOn
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : KM k) |B|).prod
    (isCompact_closedBall (0 : KM k) |B|)).exists_bound_of_continuousOn hc.continuousOn
  have sm : Measurable fun x : Branch (SkMark M N k) r × S => Sm (x.1 0).1 x.2 :=
    hs.comp ((measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk measurable_snd)
  refine ⟨|B|,|C|,cgC.measurable.comp ((sm.comp measurable_fst).prodMk (sm.comp measurable_snd)),
    fun x y => (hB (_,_) ⟨hi _ _,hi _ _⟩).trans (le_abs_self _),abs_nonneg _,abs_nonneg _,hc,?_⟩
  exact fun a b ha hb => (hC (a,b) ⟨by simpa using ha,by simpa using hb⟩).trans (le_abs_self _)

lemma bound_pass (hs : Measurable (Function.uncurry Sm)) (hb : ∀ m s, frob (Sm m s) (Sm m s) ≤ N * CS)
    (h : Pass (skLaw P N k) π₀ (skH H Sm Sg) (skH U Sm Sg) (fun n => skH (F n) Sm Sg))
    (hf : ∀ n, Bound P π₀ (F n) Sm Sg CS μ) : Bound P π₀ H Sm Sg CS μ := by
  obtain ⟨_,_,a⟩ := bt (r := r) hs hb csk
  obtain ⟨_,_,b⟩ := bt (r := r) hs hb cth
  exact ⟨le_of_tendsto_of_tendsto (a.limit h) (b.limit h) (Eventually.of_forall fun n => (hf n).1),
    le_of_tendsto (b.limit h) (Eventually.of_forall fun n => (hf n).2)⟩
end GaussianComparison.Cascade.SkPass
