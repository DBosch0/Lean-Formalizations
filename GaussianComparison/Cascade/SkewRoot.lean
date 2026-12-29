/- Disintegration over the ordinary root mark while leaving the Gaussian field random. -/
import GaussianComparison.Cascade.SkewForm
import GaussianComparison.Cascade.SkewTransport

open MeasureTheory Real Filter Topology Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.SkPass

set_option linter.unusedSectionVars false
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}
  {P : ℕ → Measure M} [∀ i, IsProbabilityMeasure (P i)]
  {π₀ : Measure S} [IsFiniteMeasure π₀] [NeZero π₀]
  {H U : Branch M r → S → ℝ} {F : ℕ → Branch M r → S → ℝ}

variable {D : Type*} [MeasurableSpace D] {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {Q : ℕ → Measure (M × Y)} [∀ i, IsProbabilityMeasure (Q i)]
    {ρ : Measure M} [IsProbabilityMeasure ρ]

def fixRoot (a : M) (w : Branch (M × Y) r) := Function.update w 0 (a,(w 0).2)

lemma root_tr (a : M) : Transport Q Q id (fixRoot (r := r) a) := by
  refine ⟨fun _ => MeasurePreserving.id _,fun w i h z => ?_,fun w b j => ?_⟩
  · have hn : i ≠ 0 := by intro e; subst i; simp at h
    unfold fixRoot
    rw [Function.update_of_ne hn.symm,Function.update_comm hn.symm]; rfl
  · funext i
    by_cases h : i = 0
    · simp [fixRoot,spl,h]
    · simp [fixRoot,spl,h]

lemma root_mp (h : Q 0 = ρ.prod ν) :
    MeasurePreserving (fun p : M × Branch (M × Y) r => fixRoot p.1 p.2)
      (ρ.prod (brLaw Q r)) (brLaw Q r) := by
  let L := brLaw Q r
  have : IsProbabilityMeasure L := by unfold L brLaw; infer_instance
  let upd (p : Branch (M × Y) r × (M × Y)) := Function.update p.1 0 p.2
  have mp : MeasurePreserving upd (L.prod (ρ.prod ν)) L := by
    rw [← h]; exact ⟨measurable_update_prod _,brLaw_update Q _⟩
  let f (p : M × Branch (M × Y) r) := fixRoot p.1 p.2
  have mf : Measurable f := (measurable_update_prod 0).comp
    (measurable_snd.prodMk (measurable_fst.prodMk (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))))
  have m1 := (MeasurePreserving.id ρ).prod mp
  have m2 := (MeasurePreserving.id L).prod (measurePreserving_snd (μ := ρ) (ν := ν))
  have m3 := (MeasurePreserving.id ρ).prod m2
  have m4 := (measurePreserving_prodAssoc ρ L ν).symm _ |>.comp m3
  have sw : MeasurePreserving Prod.swap (ρ.prod L) (L.prod ρ) := Measure.measurePreserving_swap
  have m5 := (sw.prod (MeasurePreserving.id ν)).comp m4
  have m6 := mp.comp ((measurePreserving_prodAssoc L ρ ν).comp m5)
  have he : f ∘ Prod.map id upd = fun p : M × Branch (M × Y) r × M × Y => upd (p.2.1,(p.1,p.2.2.2)) := by
    funext p; simp [f,upd,fixRoot]
  refine ⟨mf,?_⟩
  change Measure.map f (ρ.prod L) = L
  rw [← m1.map_eq,Measure.map_map mf m1.measurable,he]
  exact m6.map_eq

variable {J : Branch (M × Y) r → S → ℝ} {k : ℕ}

lemma root_fin (h : Q 0 = ρ.prod ν) (hm : Measurable (Function.uncurry J)) (hf : RecFin Q π₀ J) :
    ∀ᵐ a ∂ρ, RecFin Q π₀ (fun w => J (fixRoot a w)) := by
  have : IsProbabilityMeasure (brLaw Q r) := by unfold brLaw; infer_instance
  have mp := root_mp (r := r) h
  have pull {q : Branch (M × Y) r → Prop} (hq : ∀ᵐ w ∂brLaw Q r, q w) :
      ∀ᵐ a ∂ρ, ∀ᵐ w ∂brLaw Q r, q (fixRoot a w) :=
    Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae hq)
  have hr := ((mp.integrable_comp hf.root.1).mpr hf.root).prod_right_ae
  filter_upwards [pull hf.leaf,ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun hj => pull (hf.step j hj))),hr]
    with a ha hb hc
  have t := root_tr (r := r) (Q := Q) a
  refine ⟨ha,fun j hj => ?_,?_⟩
  · let i : Fin (r+1) := ⟨r-j,by omega⟩
    filter_upwards [hb j hj] with w hw
    have e := t.up w i (by dsimp [i]; omega)
    simp only [t.xr hm j hj.le, show (⟨r-j,by omega⟩ : Fin (r+1)) = i from rfl,e,id_eq]
    exact hw
  · rw [funext (t.xr (π₀ := π₀) hm r le_rfl)]; exact hc

def rootA (a : M) (A : Branch (M × Y) r × S → Branch (M × Y) r × S → KM k)
    (x y : Branch (M × Y) r × S) := A (rep (fixRoot a) x) (rep (fixRoot a) y)

lemma root_av (h : Q 0 = ρ.prod ν) (hm : Measurable (Function.uncurry J)) (hf : RecFin Q π₀ J)
    {A : Branch (M × Y) r × S → Branch (M × Y) r × S → KM k} {χ : KM k × KM k → ℝ} {B C : ℝ}
    (b : BTest A χ B C) :
    Integrable (fun a => avStat Q π₀ (fun w => J (fixRoot a w)) (rootA a A) χ) ρ ∧
    ∫ a, avStat Q π₀ (fun w => J (fixRoot a w)) (rootA a A) χ ∂ρ = avStat Q π₀ J A χ := by
  have : IsProbabilityMeasure (brLaw Q r) := by unfold brLaw; infer_instance
  have mp := root_mp (r := r) h
  let f (l : ℕ) (z) := Wprod Q (lfE π₀ J) 0 r z * stat Q π₀ J A χ l z
  have m (l) : Measurable (f l) := (measurable_Wprod Q (measurable_lfE π₀ hm) 0 r).mul (b.sm hm l)
  have i (l) (hl : l ∈ range (r+1)) : Integrable (f l) (brLaw Q r) := by
    refine ((integrable_Wprod Q π₀ hm hf (Nat.zero_le r) le_rfl).1.mul_const C).mono' (m l).aestronglyMeasurable ?_
    filter_upwards [Wprod_spl_int_one Q π₀ hm hf (Nat.le_of_lt_succ (mem_range.mp hl))] with z hz
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Wprod_nonneg _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (b.sb hm hz) (Wprod_nonneg _ _ _ _ _)
  have eq (a : M) : avStat Q π₀ (fun w => J (fixRoot a w)) (rootA a A) χ =
      dl r * ∑ l ∈ range (r+1), ∫ z, f l (fixRoot a z) ∂brLaw Q r := by
    have t := root_tr (r := r) (Q := Q) a
    unfold rootA
    simp only [avStat,t.wp hm,t.stat (π₀ := π₀) hm _ _ b.am b.cont,f]
  have ix (l) hl := (mp.integrable_comp (m l).aestronglyMeasurable).mpr (i l hl)
  have iy (l) hl : Integrable (fun a => ∫ z, f l (fixRoot a z) ∂brLaw Q r) ρ := (ix l hl).integral_prod_left
  simp only [eq]
  refine ⟨(integrable_finsetSum _ iy).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ iy]
  unfold avStat
  congr 1
  refine sum_congr rfl fun l hl => ?_
  exact (integral_prod _ (ix l hl)).symm.trans (intmap mp (m l))
end GaussianComparison.Cascade.SkPass
