/- Continuous bounded tests of the overlap and its moving conditional center. -/
import GaussianComparison.Cascade.SkewTest

open MeasureTheory Real Filter Topology Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.SkPass

set_option linter.unusedSectionVars false
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}
  {P : ℕ → Measure M} [∀ i, IsProbabilityMeasure (P i)]
  {π₀ : Measure S} [IsFiniteMeasure π₀] [NeZero π₀]
  {H U : Branch M r → S → ℝ} {F : ℕ → Branch M r → S → ℝ}

open scoped Matrix.Norms.Elementwise
variable {k N : ℕ} {l : ℕ} {ω : Branch M r}
local notation "X" => Branch M r × S

def center (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ)
    (A : X → X → KM k) (l : ℕ) (ω : Branch M r) : KM k :=
  Matrix.of fun i j => condPair P π₀ H l (fun x y => A x y i j) ω

def stat (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ)
    (A : X → X → KM k) (χ : KM k × KM k → ℝ) (l : ℕ) (ω : Branch M r) :=
  condPair P π₀ H l (fun x y => χ (A x y,center P π₀ H A l ω)) ω

def avStat (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ)
    (A : X → X → KM k) (χ : KM k × KM k → ℝ) :=
  dl r * ∑ l ∈ range (r+1), ∫ z, Wprod P (lfE π₀ H) 0 r z * stat P π₀ H A χ l z ∂brLaw P r

lemma freeze (A : X → X → KM k) (χ : KM k × KM k → ℝ) :
    pairB P π₀ H (fun j x y => χ (A x y,center P π₀ H A j x.1)) = avStat P π₀ H A χ := by
  have sp (a b c : Branch M r) (j : ℕ) : spl (spl a b j) c j = spl a c j := by
    funext i; simp only [spl]; split_ifs <;> rfl
  have ce (a b : Branch M r) (j : ℕ) : center P π₀ H A j (spl a b j) = center P π₀ H A j a := by
    simp only [center,condPair,condB,sp]
  simp only [pairB,lev,avStat,Wprod_zero_r,stat,condPair,condB,ce]

structure BTest (A : X → X → KM k) (χ : KM k × KM k → ℝ) (B C : ℝ) : Prop where
  am : Measurable (Function.uncurry A)
  ab : ∀ x y, ‖A x y‖ ≤ B
  bp : 0 ≤ B
  cp : 0 ≤ C
  cont : Continuous χ
  bd : ∀ a b, ‖a‖ ≤ B → ‖b‖ ≤ B → |χ (a,b)| ≤ C

variable {A : Branch M r × S → Branch M r × S → KM k} {χ : KM k × KM k → ℝ} {B C : ℝ}
variable (t : BTest A χ B C)
include t
lemma BTest.ent (i j : Fin k) : PB B (fun x y => A x y i j) :=
  ⟨Matrix.measurable_apply.comp t.am,fun x y => (Matrix.norm_le_iff t.bp).mp (t.ab x y) i j⟩

lemma BTest.pb {b : KM k} (hb : ‖b‖ ≤ B) : PB C (fun x y => χ (A x y,b)) :=
  ⟨t.cont.measurable.comp (t.am.prodMk measurable_const), fun x y => t.bd _ _ (t.ab x y) hb⟩

set_option maxHeartbeats 1500000 in
lemma BTest.cn (hm : Measurable (Function.uncurry H)) (ha : GoodAt P π₀ H l ω) :
    ‖center P π₀ H A l ω‖ ≤ B :=
  (Matrix.norm_le_iff t.bp).mpr fun i j => by
    simp only [center,Matrix.of_apply,Real.norm_eq_abs]; exact cBound hm ha (t.ent i j) t.bp

lemma BTest.sb (hm : Measurable (Function.uncurry H)) (ha : GoodAt P π₀ H l ω) :
    |stat P π₀ H A χ l ω| ≤ C := cBound hm ha (t.pb (t.cn hm ha)) t.cp

lemma BTest.sm (hm : Measurable (Function.uncurry H)) (l : ℕ) :
    Measurable (stat P π₀ H A χ l) := by
  have cm : Measurable (center P π₀ H A l) :=
    (Matrix.measurable_of _ _ _).comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_condPair P π₀ hm l (t.ent i j).meas)
  have he : stat P π₀ H A χ l = condPair P π₀ H l (fun x y => χ (A x y, center P π₀ H A l x.1)) := by
    have sp (a b c : Branch M r) : spl (spl a b l) c l = spl a c l := by
      funext i; simp only [spl]; split_ifs <;> rfl
    have ce (a b : Branch M r) : center P π₀ H A l (spl a b l) = center P π₀ H A l a := by
      simp only [center,condPair,condB,sp]
    funext a
    simp only [stat,condPair,condB,ce]
  rw [he]
  exact measurable_condPair P π₀ hm l (t.cont.measurable.comp
    (t.am.prodMk (cm.comp (measurable_fst.comp measurable_fst))))

lemma BTest.limit (h : Pass P π₀ H U F) :
    Tendsto (fun n => avStat P π₀ (F n) A χ) atTop (𝓝 (avStat P π₀ H A χ)) := by
  unfold avStat
  apply Tendsto.const_mul
  refine tendsto_finsetSum _ fun j hj => ?_
  have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
  refine h.av (f := fun n => stat P π₀ (F n) A χ j) (g := stat P π₀ H A χ j) hjr
    (fun n => t.sm (h.fm n) j) (fun n _ => t.sb (h.fm n)) ?_
  intro z hz
  have ct : Tendsto (fun n => center P π₀ (F n) A j z) atTop (𝓝 (center P π₀ H A j z)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun a => ?_
    exact h.cp hz (f := fun _ x y => A x y i a) (g := fun x y => A x y i a)
      (fun _ => t.ent i a) t.bp (fun _ _ => tendsto_const_nhds)
  exact h.cp hz (f := fun n x y => χ (A x y,center P π₀ (F n) A j z))
    (g := fun x y => χ (A x y,center P π₀ H A j z))
    (fun n => t.pb (t.cn (h.fm n) (hz.hn n))) t.cp
    (fun x y => (t.cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ct))

end GaussianComparison.Cascade.SkPass
