/- Changes of variables that respect the shared prefix and the independent continuation. -/
import GaussianComparison.Cascade.SkewStat

open MeasureTheory Real Filter Topology Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.SkPass

set_option linter.unusedSectionVars false
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}
  {P : ℕ → Measure M} [∀ i, IsProbabilityMeasure (P i)]
  {π₀ : Measure S} [IsFiniteMeasure π₀] [NeZero π₀]
  {H U : Branch M r → S → ℝ} {F : ℕ → Branch M r → S → ℝ}

variable {D : Type*} [MeasurableSpace D] {Q : ℕ → Measure D} [∀ i, IsProbabilityMeasure (Q i)]
  {T : Branch M r → Branch D r} {u : M → D} {G : Branch D r → S → ℝ} {k : ℕ}

structure Transport (P : ℕ → Measure M) (Q : ℕ → Measure D) (u : M → D)
    (T : Branch M r → Branch D r) : Prop where
  mp : ∀ j, MeasurePreserving u (P j) (Q j)
  up : ∀ ω (i : Fin (r+1)), 0 < i.val → ∀ z, T (Function.update ω i z) = Function.update (T ω) i (u z)
  sp : ∀ a b l, T (spl a b l) = spl (T a) (fun i => u (b i)) l

lemma intmap {μ : Measure M} {ν : Measure D} (h : MeasurePreserving u μ ν) {f : D → ℝ} (hf : Measurable f) :
    ∫ x, f (u x) ∂μ = ∫ y, f y ∂ν := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

variable (t : Transport P Q u T)
include t
lemma Transport.br : MeasurePreserving (fun w : Branch M r => fun i => u (w i)) (brLaw P r) (brLaw Q r) := by
  have : ∀ i : Fin (r+1), SigmaFinite ((P i).map u) := fun i => by rw [(t.mp i).map_eq]; infer_instance
  refine ⟨measurable_pi_iff.mpr fun i => (t.mp i).measurable.comp (measurable_pi_apply i),?_⟩
  unfold brLaw
  rw [Measure.pi_map_pi (fun i : Fin (r+1) => (t.mp i).measurable.aemeasurable)]
  simp only [fun j => (t.mp j).map_eq]

variable (hm : Measurable (Function.uncurry G))
include hm
lemma Transport.xr : ∀ j ≤ r, ∀ w, Xrec P (lfE π₀ (fun ω => G (T ω))) j w =
    Xrec Q (lfE π₀ G) j (T w)
  | 0,_,_ => rfl
  | j+1,hj,w => by
    let i : Fin (r+1) := ⟨r-j,by omega⟩
    have e := t.up w i (by dsimp [i]; omega)
    simp only [Xrec, Transport.xr j (by omega), show (⟨r-j,by omega⟩ : Fin (r+1)) = i from rfl, e]
    congr 2
    exact intmap (t.mp (r-j)) (f := fun z => exp (zt r (r-j) * Xrec Q (lfE π₀ G) j (Function.update (T w) i z)))
      (measurable_const.mul ((measurable_Xrec Q (measurable_lfE π₀ hm) j).comp
        ((measurable_update_prod i).comp (measurable_const.prodMk measurable_id)))).exp

lemma Transport.wp (l : ℕ) (w) : Wprod P (lfE π₀ (fun ω => G (T ω))) l r w =
    Wprod Q (lfE π₀ G) l r (T w) := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have := mem_Ioc.mp hj
  unfold Wt
  rw [t.xr hm _ (by omega),t.xr hm _ (by omega)]

def rep (T : Branch M r → Branch D r) (x : Branch M r × S) := (T x.1,x.2)

lemma Transport.cb (l : ℕ) (w) {f : Branch D r × S → ℝ} (hf : Measurable f) :
    condB P π₀ (fun ω => G (T ω)) l (fun x => f (rep T x)) w = condB Q π₀ G l f (T w) := by
  have a : Measurable fun z => spl (T w) z l :=
    (spl_mp_gen Q l).measurable.comp (measurable_const.prodMk measurable_id)
  have e := intmap t.br (((measurable_Wprod Q (measurable_lfE π₀ hm) l r).mul
    (measurable_leaf_avg π₀ hm hf)).comp a)
  change (∫ z, Wprod P (lfE π₀ (fun ω => G (T ω))) l r (spl w z l) *
    ∫ s, f (T (spl w z l),s) ∂π₀.tilted (G (T (spl w z l))) ∂brLaw P r) = _
  simp only [t.wp hm,t.sp]
  exact e

lemma Transport.cp (l : ℕ) (w) {f : Branch D r × S → Branch D r × S → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    condPair P π₀ (fun ω => G (T ω)) l (fun x y => f (rep T x) (rep T y)) w =
      condPair Q π₀ G l f (T w) := by
  unfold condPair
  have e (x : Branch M r × S) := t.cb (π₀ := π₀) hm l w (f := f (rep T x))
    (hf.comp (measurable_prodMk_left (x := rep T x)))
  simp only [e]
  exact t.cb hm l w (f := fun x => condB Q π₀ G l (f x) (T w))
    ((measurable_condB_param Q π₀ hm l hf).comp (f := fun x => (x,T w)) (measurable_id.prodMk measurable_const))

lemma Transport.stat (l : ℕ) (w) {A : Branch D r × S → Branch D r × S → KM k}
    (ha : Measurable (Function.uncurry A)) {χ : KM k × KM k → ℝ} (hc : Continuous χ) :
    SkPass.stat P π₀ (fun ω => G (T ω)) (fun x y => A (rep T x) (rep T y)) χ l w =
      SkPass.stat Q π₀ G A χ l (T w) := by
  have e : center P π₀ (fun ω => G (T ω)) (fun x y => A (rep T x) (rep T y)) l w =
      center Q π₀ G A l (T w) := by
    ext i j
    exact t.cp hm l w (f := fun x y => A x y i j) (Matrix.measurable_apply.comp ha)
  unfold SkPass.stat
  rw [e]
  exact t.cp hm l w (f := fun x y => χ (A x y,center Q π₀ G A l (T w)))
    (hc.measurable.comp (ha.prodMk measurable_const))

lemma Transport.fin (ht : MeasurePreserving T (brLaw P r) (brLaw Q r)) (hg : RecFin Q π₀ G) :
    RecFin P π₀ (fun w => G (T w)) := by
  have pull {q : Branch D r → Prop} (hq : ∀ᵐ w ∂brLaw Q r, q w) :
      ∀ᵐ w ∂brLaw P r, q (T w) := ht.quasiMeasurePreserving.ae hq
  refine ⟨pull hg.leaf,fun j hj => ?_,?_⟩
  · let i : Fin (r+1) := ⟨r-j,by omega⟩
    filter_upwards [pull (hg.step j hj)] with w hw
    have e := t.up w i (by dsimp [i]; omega)
    simp only [t.xr hm j hj.le, show (⟨r-j,by omega⟩ : Fin (r+1)) = i from rfl,e]
    exact ((t.mp (r-j)).integrable_comp hw.1).mpr hw
  · rw [funext (t.xr (π₀ := π₀) hm r le_rfl)]
    exact (ht.integrable_comp hg.root.1).mpr hg.root

set_option maxHeartbeats 800000 in
lemma Transport.av (ht : MeasurePreserving T (brLaw P r) (brLaw Q r))
    {A : Branch D r × S → Branch D r × S → KM k} {χ : KM k × KM k → ℝ} {B C : ℝ} (b : BTest A χ B C) :
    avStat P π₀ (fun ω => G (T ω)) (fun x y => A (rep T x) (rep T y)) χ =
      avStat Q π₀ G A χ := by
  unfold avStat
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [t.wp hm,t.stat (π₀ := π₀) hm j _ b.am b.cont]
  exact intmap ht (f := fun z => Wprod Q (lfE π₀ G) 0 r z * SkPass.stat Q π₀ G A χ j z) ((measurable_Wprod Q (measurable_lfE π₀ hm) 0 r).mul (b.sm hm j))

end GaussianComparison.Cascade.SkPass
