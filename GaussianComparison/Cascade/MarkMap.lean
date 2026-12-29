/-
Paper V: change of variables in the marks and in the outer variable, for the two-replica averages of a cascade
(tools for `lem:contactgg` and `thm:lowerall_k`; no claim of the paper).

* `lev_map`: if the exponent and the observable see the marks through `φ`, the average is that of the image laws.
* `lev_outer`: the same for the outer variable.

Everything here is proved.
-/
import GaussianComparison.Cascade.HighT

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {M M' S S' : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [NormedAddCommGroup M'] [MeasurableSpace M'] [BorelSpace M'] [SecondCountableTopology M'] [MeasurableSpace S]
  [MeasurableSpace S'] {r : ℕ}

/-- `φ` applied to every mark. -/
def mapB (φ : M → M') (ω : Branch M r) : Branch M' r := fun i => φ (ω i)

/-- `φ` applied to the marks of a replica. -/
def mapR (φ : M → M') (x : Branch M r × S) : Branch M' r × S := (mapB φ x.1, x.2)

lemma measurable_mapB {φ : M → M'} (hφ : Measurable φ) : Measurable (mapB (r := r) φ) :=
  measurable_pi_iff.2 fun i => hφ.comp (measurable_pi_apply i)

lemma mapB_spl (φ : M → M') (ω ω' : Branch M r) (l : ℕ) : mapB φ (spl ω ω' l) = spl (mapB φ ω) (mapB φ ω') l := by
  funext i; simp only [mapB, spl]; split_ifs <;> rfl

lemma brLaw_mapB {P : ℕ → Measure M} {P' : ℕ → Measure M'} (hP : ExpMom P) (hP' : ExpMom P') {φ : M → M'}
    (hφ : Measurable φ) (hmap : ∀ l, (P l).map φ = P' l) : (brLaw P r).map (mapB φ) = brLaw P' r := by
  have : ∀ i : Fin (r + 1), SigmaFinite ((P i).map φ) := fun i => by
    rw [hmap]; have := hP'.prob i; infer_instance
  have := hP.prob
  unfold mapB brLaw
  rw [Measure.pi_map_pi (fun i => hφ.aemeasurable)]
  simp only [hmap]

section Marks

variable {P : ℕ → Measure M} {P' : ℕ → Measure M'} (hP : ExpMom P) (hP' : ExpMom P') {φ : M → M'} (hφ : Measurable φ)
  (hmap : ∀ l, (P l).map φ = P' l)
include hP hP' hφ hmap

lemma lgW_map {K : ℝ} (hK : 0 ≤ K) {L : Branch M' r → ℝ} (hL : LipB K L) {i : ℕ} (hi : i ∈ Icc 1 r) (ω : Branch M r) :
    Wt P (fun ω => L (mapB φ ω)) i ω = Wt P' L i (mapB φ ω) := by
  have h1 := Finset.mem_Icc.1 hi
  unfold Wt
  have a := xrec_map (P := P) hP' hφ hmap hK hL (r - i) (by omega) ω
  have b := xrec_map (P := P) hP' hφ hmap hK hL (r - i + 1) (by omega) ω
  unfold mapB
  rw [a, b]

variable {H : Branch M' r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀] (h : HOK H K C₀) (hπ₀ : π₀ ≠ 0)
include h hπ₀

lemma condB_map {l : ℕ} (hl : l ≤ r) {C : ℝ} {g : Branch M' r × S → ℝ} (hg : OB C g) (ω : Branch M r) :
    condB P π₀ (fun ω => H (mapB φ ω)) l (fun x => g (mapR φ x)) ω = condB P' π₀ H l g (mapB φ ω) := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have e1 : lfE π₀ (fun ω => H (mapB φ ω)) = fun ω : Branch M r => lfE π₀ H (mapB φ ω) := rfl
  have e2 : ∀ ω : Branch M r, ∏ i ∈ Ioc l r, Wt P (lfE π₀ fun ω => H (mapB φ ω)) i ω =
      ∏ i ∈ Ioc l r, Wt P' (lfE π₀ H) i (mapB φ ω) := fun ω =>
    Finset.prod_congr rfl fun i hi => lgW_map hP hP' hφ hmap h.hK hL (Ioc_sub l r hi) ω
  unfold condB
  simp only [e2, mapR, mapB_spl]
  rw [← brLaw_mapB hP hP' hφ hmap, integral_map (measurable_mapB hφ).aemeasurable]
  have m1 : Measurable fun η : Branch M' r => (∏ i ∈ Ioc l r, Wt P' (lfE π₀ H) i η) * av π₀ H g η := by
    have e3 : (fun η : Branch M' r => ∏ i ∈ Ioc l r, Wt P' (lfE π₀ H) i η) = fun η =>
        Real.exp (lgW P' (lfE π₀ H) (Ioc l r) η) := funext fun η => prod_Wt _ _ η
    have m2 : Measurable fun η : Branch M' r => ∏ i ∈ Ioc l r, Wt P' (lfE π₀ H) i η := by
      rw [e3]; exact (lgW_lip h.hK hP' hL (Ioc_sub l r)).continuous.measurable.exp
    exact m2.mul (hg.av h hπ₀).1
  exact (m1.comp (measurable_spl_left (mapB φ ω) l)).aestronglyMeasurable

lemma condPair_map {l : ℕ} (hl : l ≤ r) {C : ℝ} {F : Branch M' r × S → Branch M' r × S → ℝ} (hF : PB C F)
    (ω : Branch M r) : condPair P π₀ (fun ω => H (mapB φ ω)) l (fun x y => F (mapR φ x) (mapR φ y)) ω =
      condPair P' π₀ H l F (mapB φ ω) := by
  unfold condPair
  have e : (fun x : Branch M r × S => condB P π₀ (fun ω => H (mapB φ ω)) l (fun y => F (mapR φ x) (mapR φ y)) ω) =
      fun x => condB P' π₀ H l (F (mapR φ x)) (mapB φ ω) :=
    funext fun x => condB_map hP hP' hφ hmap h hπ₀ hl (hF.left _) ω
  rw [e]
  exact condB_map hP hP' hφ hmap h hπ₀ hl (g := fun x => condB P' π₀ H l (F x) (mapB φ ω))
    (h.condB_pair hP' hπ₀ hl _ hF) ω

/-- **Change of variables in the marks**, for two-replica averages. -/
lemma lev_map {l : ℕ} (hl : l ≤ r) {C : ℝ} {F : Branch M' r × S → Branch M' r × S → ℝ} (hF : PB C F) :
    lev P π₀ (fun ω => H (mapB φ ω)) l (fun x y => F (mapR φ x) (mapR φ y)) = lev P' π₀ H l F := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have e2 : ∀ ω : Branch M r, ∏ i ∈ Icc 1 r, Wt P (lfE π₀ fun ω => H (mapB φ ω)) i ω =
      ∏ i ∈ Icc 1 r, Wt P' (lfE π₀ H) i (mapB φ ω) := fun ω =>
    Finset.prod_congr rfl fun i hi => lgW_map hP hP' hφ hmap h.hK hL hi ω
  unfold lev
  simp only [e2, condPair_map hP hP' hφ hmap h hπ₀ hl hF]
  rw [← brLaw_mapB hP hP' hφ hmap, integral_map (measurable_mapB hφ).aemeasurable]
  have e3 : (fun η : Branch M' r => ∏ i ∈ Icc 1 r, Wt P' (lfE π₀ H) i η) = fun η =>
      Real.exp (lgW P' (lfE π₀ H) (Icc 1 r) η) := funext fun η => prod_Wt _ _ η
  have m2 : Measurable fun η : Branch M' r => ∏ i ∈ Icc 1 r, Wt P' (lfE π₀ H) i η := by
    rw [e3]; exact (lgW_lip h.hK hP' hL subset_rfl).continuous.measurable.exp
  exact (m2.mul (h.condPair_OB hP' hπ₀ hl hF).1).aestronglyMeasurable

end Marks

section Outer

variable {P : ℕ → Measure M} {H : Branch M r → S' → ℝ} (hH : Measurable (Function.uncurry H)) {u : S → S'}
  (hu : Measurable u) {π₀ : Measure S}
include hH hu

lemma lfE_outer : lfE (π₀.map u) H = lfE π₀ fun ω s => H ω (u s) := by
  funext ω
  have m1 : Measurable fun s => Real.exp (H ω s) :=
    Real.measurable_exp.comp (hH.comp (measurable_prodMk_left (x := ω)))
  simp only [lfE]
  rw [integral_map hu.aemeasurable m1.aestronglyMeasurable]

lemma av_outer {g : Branch M r × S' → ℝ} (hg : Measurable g) :
    av (π₀.map u) H g = av π₀ (fun ω s => H ω (u s)) fun x => g (x.1, u x.2) := by
  funext ω
  have m1 : Measurable fun s => H ω s := hH.comp measurable_prodMk_left
  have m2 : Measurable fun s => g (ω, s) := hg.comp measurable_prodMk_left
  simp only [av, integral_tilted]
  rw [integral_map hu.aemeasurable, integral_map hu.aemeasurable m1.exp.aestronglyMeasurable]
  exact ((m1.exp.div_const _).smul m2).aestronglyMeasurable

lemma condB_outer {g : Branch M r × S' → ℝ} (hg : Measurable g) (l : ℕ) :
    condB P (π₀.map u) H l g = condB P π₀ (fun ω s => H ω (u s)) l fun x => g (x.1, u x.2) := by
  funext ω
  rw [condB_eq, condB_eq, lfE_outer hH hu, av_outer hH hu hg]

/-- **Change of variables in the outer variable**, for two-replica averages. -/
lemma lev_outer {K C₀ : ℝ} (hP : ExpMom P) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) (h : HOK H K C₀) {l : ℕ} (hl : l ≤ r)
    {C : ℝ} {F : Branch M r × S' → Branch M r × S' → ℝ} (hF : PB C F) :
    lev P (π₀.map u) H l F =
      lev P π₀ (fun ω s => H ω (u s)) l fun x y => F (x.1, u x.2) (y.1, u y.2) := by
  have : IsFiniteMeasure (π₀.map u) := by infer_instance
  have hπ : π₀.map u ≠ 0 := fun h0 => hπ₀ ((Measure.map_eq_zero_iff hu.aemeasurable).1 h0)
  rw [lev_eq_tlt, lev_eq_tlt, lfE_outer hH hu]
  have e : condPair P (π₀.map u) H l F =
      condPair P π₀ (fun ω s => H ω (u s)) l fun x y => F (x.1, u x.2) (y.1, u y.2) := by
    funext ω
    have e1 := congrFun (condB_outer (P := P) (π₀ := π₀) hH hu (h.condB_pair hP hπ hl ω hF).1 l) ω
    have e2 : (fun x : Branch M r × S => condB P (π₀.map u) H l (F (x.1, u x.2)) ω) = fun x =>
        condB P π₀ (fun ω s => H ω (u s)) l (fun y => F (x.1, u x.2) (y.1, u y.2)) ω := funext fun x =>
      congrFun (condB_outer (P := P) (π₀ := π₀) hH hu (hF.left (x.1, u x.2)).1 l) ω
    unfold condPair
    rw [e1, e2]
  rw [e]

end Outer

end GaussianComparison.Cascade
