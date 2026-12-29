/- Paper V, thermal and skew overlaps with arbitrary measurable marks and finite recursion. -/
import GaussianComparison.Cascade.SkewFixed
import GaussianComparison.Cascade.SkewRoot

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

lemma general (hN : 0 < N) (hm : Measurable (Function.uncurry H))
    (hf : RecFin (skLaw P N k) π₀ (skH H Sm Sg)) (hs : Measurable (Function.uncurry Sm))
    (hb : ∀ a y, frob (Sm a y) (Sm a y) ≤ N * CS) (hc : 0 < CS) (hu : 0 < μ)
    (hi : ∀ l < r, (Sg (l + 1) - Sg l - (μ * dl r) • (1 : KM k)).PosSemidef) :
    Bound P π₀ H Sm Sg CS μ := by
  let G (a : M) (w : Branch M r) := H (Function.update w 0 a)
  have he (a : M) : (fun w => skH H Sm Sg (fixRoot a w)) = skH (G a) (fun _ => Sm a) Sg := by
    funext w y
    have e : (fun i => (fixRoot a w i).1) = Function.update (fun i => (w i).1) 0 a := by
      funext i; by_cases h : i = 0 <;> simp [fixRoot,h]
    have b : skField Sg (fixRoot a w) = skField Sg w := by
      refine sum_congr rfl fun i _ => ?_
      have q : (fixRoot a w i).2 = (w i).2 := by by_cases h : i = 0 <;> simp [fixRoot,h]
      rw [q]
    unfold skH G
    rw [e,b]; simp [fixRoot]
  have ea (a : M) : rootA (r := r) a (skOv Sm) = skOv (fun _ : M => Sm a) := by
    funext x y; simp [rootA,rep,skOv,fixRoot]
  have eq : skLaw P N k 0 = (P 0).prod (gaussV (E := Fin N × Fin k) 1) := rfl
  have hav : ∀ᵐ a ∂P 0, Bound P π₀ (G a) (fun _ => Sm a) Sg CS μ := by
    filter_upwards [root_fin eq (mh hm hs Sg) hf] with a ha
    rw [he] at ha
    exact fixed hN (hs.comp (measurable_prodMk_left (x := a))) (hb a) hc hu hi
      (hm.comp (((measurable_update_prod 0).comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)) ha
  obtain ⟨_,_,a⟩ := bt (r := r) hs hb csk
  obtain ⟨_,_,b⟩ := bt (r := r) hs hb cth
  obtain ⟨ia,xa⟩ := root_av eq (mh hm hs Sg) hf a
  obtain ⟨ib,xb⟩ := root_av eq (mh hm hs Sg) hf b
  simp only [he,ea] at ia ib xa xb
  unfold Bound
  rw [← xa,← xb]
  refine ⟨integral_mono_ae ia ib (hav.mono fun _ hy => hy.1),?_⟩
  simpa using integral_mono_ae ib (integrable_const _) (hav.mono fun _ hy => hy.2)

end GaussianComparison.Cascade.SkPass

namespace GaussianComparison.Cascade
open SkPass
open scoped MatrixOrder
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r k N : ℕ}

/-- Thermal and skew overlaps for arbitrary measurable marks, finite recursion and
a bounded observable allowed to depend on the shared root mark. -/
theorem lem_skew_vanish_general (hN : 0 < N) {P : ℕ → Measure M} (hP : ∀ j, IsProbabilityMeasure (P j))
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hm : Measurable (Function.uncurry H))
    {Sm : M → S → Mat N k} (hs : Measurable (Function.uncurry Sm))
    {CS μ : ℝ} (hc : 0 ≤ CS) (hu : 0 < μ) (hb : ∀ a y, frob (Sm a y) (Sm a y) ≤ N * CS)
    {Sg : ℕ → KM k} (hi : ∀ l < r, (Sg (l + 1) - Sg l - (μ * dl r) • (1 : KM k)).PosSemidef)
    (hf : RecFin (skLaw P N k) π₀ (skH H Sm Sg)) :
    (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun _ x y => frob (skewPart (skOv Sm x y)) (skewPart (skOv Sm x y))) ≤
      (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun l x y =>
        frob (skOv Sm x y - skCond P π₀ H Sm Sg l x.1) (skOv Sm x y - skCond P π₀ H Sm Sg l x.1)) ∧
    (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun l x y =>
        frob (skOv Sm x y - skCond P π₀ H Sm Sg l x.1) (skOv Sm x y - skCond P π₀ H Sm Sg l x.1)) ≤
      5 * √k * CS ^ 2 * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ)) := by
  have : NeZero π₀ := ⟨hπ⟩
  rcases hc.eq_or_lt with h|h
  · subst CS
    have hz (a y) : Sm a y = 0 := by
      ext i j
      have hh := abs_entry_le (hb a y) i j
      simpa using hh
    have ce (j) (w) : skCond P π₀ H Sm Sg j w = 0 := by
      ext i b
      simp [skCond,skOv,cg,hz,condPair,condB]
    simp [pairB,lev,condPair,condB,ce,skOv,cg,hz,skewPart,frob]
  have b := general hN hm hf hs hb h hu hi
  unfold Bound at b
  rw [← freeze,← freeze] at b
  exact b
end GaussianComparison.Cascade
