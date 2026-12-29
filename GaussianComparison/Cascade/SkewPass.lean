/- Stability of the finite recursion and its normalized weights under dominated pointwise limits. -/
import GaussianComparison.Cascade.CascadeLaw
import GaussianComparison.Cascade.SkewVanish

open MeasureTheory Real Filter Topology Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.SkPass

set_option linter.unusedSectionVars false
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}
  {P : ℕ → Measure M} [∀ i, IsProbabilityMeasure (P i)]
  {π₀ : Measure S} [IsFiniteMeasure π₀] [NeZero π₀]
  {H U : Branch M r → S → ℝ} {F : ℕ → Branch M r → S → ℝ}

/-- Convergence of bounded tests against varying probability densities (Scheffé). -/
lemma tests {μ : Measure M} {w : ℕ → M → ℝ} {v : M → ℝ}
    (hi : ∀ n, Integrable (w n) μ ∧ ∫ x, w n x ∂μ = 1)
    (hj : Integrable v μ ∧ ∫ x, v x ∂μ = 1)
    (hp : ∀ n x, 0 ≤ w n x) (hq : ∀ x, 0 ≤ v x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (v x)))
    {f : ℕ → M → ℝ} {g : M → ℝ} {C : ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, w n x * f n x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
  let a n x := min (w n x) (v x)
  have ha n : Integrable (a n) μ := (hi n).1.inf hj.1
  have ht' : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (v x)) := by
    filter_upwards [ht] with x hx
    simpa [a] using hx.min (tendsto_const_nhds (x := v x))
  have hz : Tendsto (fun n => ∫ x, a n x ∂μ) atTop (𝓝 1) := by
    rw [← hj.2]
    exact tendsto_integral_of_dominated_convergence v (fun n => (ha n).1) hj.1
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp n x) (hq x))]; exact min_le_right _ _) ht'
  have hy : Tendsto (fun n => ∫ x, v x * f n x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => v x * C)
      (fun n => hj.1.1.mul (hm n).aestronglyMeasurable) (hj.1.mul_const C) (fun n => ?_) ?_
    · filter_upwards [hb n] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hq x)]
      exact mul_le_mul_of_nonneg_left hx (hq x)
    · filter_upwards [hg] with x hx using hx.const_mul _
  refine hy.congr_dist ?_
  have hh : Tendsto (fun n => (1 + 1 - 2 * ∫ x, a n x ∂μ) * C) atTop (𝓝 0) := by
    simpa [show (1:ℝ)+1=2 by norm_num] using (((tendsto_const_nhds (x := (1:ℝ)+1)).sub (hz.const_mul 2)).mul_const C)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
  have hI {u : M → ℝ} (hu : Integrable u μ) : Integrable (fun x => u x * f n x) μ := by
    refine (hu.norm.mul_const C).mono' (hu.1.mul (hm n).aestronglyMeasurable) ?_
    filter_upwards [hb n] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rw [Real.dist_eq, ← integral_sub (hI hj.1) (hI (hi n).1)]
  refine abs_integral_le_integral_abs.trans ?_
  have ee : ∀ x, |v x - w n x| = w n x + v x - 2 * a n x := fun x => by
    unfold a; cases le_total (w n x) (v x) with
    | inl h => rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    | inr h => rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((hj.1.sub (hi n).1).abs.mul_const C) ?_).trans_eq ?_
  · filter_upwards [hb n] with x hx
    simp only [← sub_mul, abs_mul, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  · simp only [Pi.sub_apply, ee]
    rw [integral_mul_const, integral_sub (f := fun x => w n x + v x) (g := fun x => 2 * a n x) ((hi n).1.add hj.1 : Integrable (fun x => w n x + v x) μ) ((ha n).const_mul 2),
      integral_add (hi n).1 hj.1, integral_const_mul, (hi n).2, hj.2]

lemma resample {q : Branch M r → Prop} (hq : ∀ᵐ ω ∂brLaw P r, q ω) (j : Fin (r+1)) :
    ∀ᵐ ω ∂brLaw P r, ∀ᵐ z ∂P j, q (Function.update ω j z) := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  rw [← brLaw_update P j] at hq
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (measurable_update_prod j).aemeasurable hq)

lemma logstep {μ : Measure S} [NeZero μ] {a b : S → ℝ} (hb : Integrable (fun x => exp (b x)) μ)
    (ha : Measurable a) (hle : ∀ᵐ x ∂μ, a x ≤ b x) :
    Integrable (fun x => exp (a x)) μ ∧ log (∫ x, exp (a x) ∂μ) ≤ log (∫ x, exp (b x) ∂μ) := by
  have h := hle.mono fun _ h => exp_le_exp.mpr h
  have hi := hb.mono' ha.exp.aestronglyMeasurable (by simpa only [Real.norm_eq_abs,abs_exp] using h)
  exact ⟨hi, log_le_log (integral_exp_pos hi) (integral_mono_ae hi hb h)⟩

lemma xle (hm : Measurable (Function.uncurry H)) (hu : RecFin P π₀ U) (hle : ∀ ω s, H ω s ≤ U ω s) :
    ∀ j ≤ r, ∀ᵐ ω ∂brLaw P r, Xrec P (lfE π₀ H) j ω ≤ Xrec P (lfE π₀ U) j ω
  | 0, _ => by
    filter_upwards [hu.leaf] with ω h
    exact (logstep h (hm.comp (measurable_prodMk_left (x := ω))) (Eventually.of_forall (hle ω))).2
  | j+1,hj => by
    let i : Fin (r+1) := ⟨r-j,by omega⟩
    filter_upwards [hu.step j hj,resample (xle hm hu hle j (by omega)) i] with ω h e
    have hz := zt_nonneg r (r-j)
    have m := (measurable_Xrec P (measurable_lfE π₀ hm) j).comp
      ((measurable_update_prod i).comp (measurable_const (a := ω) |>.prodMk measurable_id))
    exact mul_le_mul_of_nonneg_left (logstep h (measurable_const.mul m)
      (e.mono fun _ he => mul_le_mul_of_nonneg_left he hz)).2 (inv_nonneg.mpr hz)

lemma maxstep {μ : Measure S} [NeZero μ] {a b d : S → ℝ} {c : ℝ}
    (hb : Integrable (fun x => exp (b x)) μ) (hd : Integrable (fun x => exp (d x)) μ)
    (ha : Measurable a) (hle : ∀ᵐ x ∂μ, a x ≤ max (b x) (d x) + c) :
    Integrable (fun x => exp (a x)) μ ∧ log (∫ x, exp (a x) ∂μ) ≤
      max (log (∫ x, exp (b x) ∂μ)) (log (∫ x, exp (d x) ∂μ)) + (log 2 + c) := by
  have h : ∀ᵐ x ∂μ, exp (a x) ≤ (exp (b x) + exp (d x)) * exp c := by
    filter_upwards [hle] with x hx
    refine (exp_le_exp.mpr hx).trans ?_
    rw [exp_add]; gcongr
    cases le_total (b x) (d x) with
    | inl he => rw [max_eq_right he]; linarith [exp_pos (b x)]
    | inr he => rw [max_eq_left he]; linarith [exp_pos (d x)]
  have he : Integrable (fun x => (exp (b x) + exp (d x)) * exp c) μ := (hb.add hd).mul_const _
  have hi := he.mono' ha.exp.aestronglyMeasurable (by simpa only [Real.norm_eq_abs,abs_exp] using h)
  refine ⟨hi,(Real.log_le_iff_le_exp (integral_exp_pos hi)).mpr ((integral_mono_ae hi he h).trans ?_)⟩
  rw [integral_mul_const,integral_add hb hd, exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2),← mul_assoc]
  gcongr
  linarith [exp_le_exp.mpr (le_max_left (log (∫ x, exp (b x) ∂μ)) (log (∫ x, exp (d x) ∂μ))),
    exp_le_exp.mpr (le_max_right (log (∫ x, exp (b x) ∂μ)) (log (∫ x, exp (d x) ∂μ))),
    exp_log (integral_exp_pos hb),exp_log (integral_exp_pos hd)]

lemma maxfin (hm : Measurable (Function.uncurry H)) (hu : RecFin P π₀ U) (hf : RecFin P π₀ H)
    (um : Measurable (Function.uncurry U)) : RecFin P π₀ (fun ω s => max (H ω s) (U ω s)) := by
  let D := fun ω s => max (H ω s) (U ω s)
  have dm : Measurable (Function.uncurry D) := hm.max um
  have hh (ω) : Measurable (D ω) := dm.comp (measurable_prodMk_left (x := ω))
  have base : ∀ᵐ ω ∂brLaw P r, Integrable (fun s => exp (D ω s)) π₀ ∧
      lfE π₀ H ω ≤ lfE π₀ D ω ∧ lfE π₀ D ω ≤ max (lfE π₀ H ω) (lfE π₀ U ω) + (log 2 + 0) := by
    filter_upwards [hf.leaf,hu.leaf] with ω a b
    obtain ⟨hi,e⟩ := maxstep (c := 0) a b (hh ω) (Eventually.of_forall fun _ => le_add_of_nonneg_right le_rfl)
    exact ⟨hi,(logstep hi (hm.comp (measurable_prodMk_left (x := ω)))
      (Eventually.of_forall fun _ => le_max_left _ _)).2,e⟩
  let R (A : Branch M r → S → ℝ) j := Xrec P (lfE π₀ A) j
  have step (j : ℕ) (hj : j < r) (c : ℝ) (e : ∀ᵐ ω ∂brLaw P r,
      R H j ω ≤ R D j ω ∧ R D j ω ≤ max (R H j ω) (R U j ω) + c) :
      ∀ᵐ ω ∂brLaw P r, Integrable (fun z => exp (zt r (r-j) * R D j (Function.update ω ⟨r-j,by omega⟩ z))) (P (r-j)) ∧
      R H (j+1) ω ≤ R D (j+1) ω ∧ R D (j+1) ω ≤ max (R H (j+1) ω) (R U (j+1) ω) +
        (zt r (r-j))⁻¹ * (log 2 + zt r (r-j) * c) := by
    let i : Fin (r+1) := ⟨r-j,by omega⟩
    filter_upwards [hf.step j hj, hu.step j hj,resample e i] with ω a b y
    have hz := zt_nonneg r (r-j)
    have m := (measurable_update_prod i).comp (measurable_const (a := ω) |>.prodMk measurable_id)
    obtain ⟨hi,he⟩ := maxstep (c := zt r (r-j) * c) a b (measurable_const (a := zt r (r-j)) |>.mul
      ((measurable_Xrec P (measurable_lfE π₀ dm) j).comp m)) (y.mono fun z yz => by
        have hx := mul_le_mul_of_nonneg_left yz.2 hz; rw [mul_add,mul_max_of_nonneg _ _ hz] at hx; exact hx)
    refine ⟨hi,mul_le_mul_of_nonneg_left (logstep hi (measurable_const.mul
      ((measurable_Xrec P (measurable_lfE π₀ hm) j).comp m))
      (y.mono fun _ hy => mul_le_mul_of_nonneg_left hy.1 hz)).2 (inv_nonneg.mpr hz),?_⟩
    have := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hz)
    rw [mul_add,mul_max_of_nonneg _ _ (inv_nonneg.mpr hz)] at this
    exact this
  have aux (j : ℕ) (hj : j ≤ r) : ∃ c, ∀ᵐ ω ∂brLaw P r,
      R H j ω ≤ R D j ω ∧ R D j ω ≤ max (R H j ω) (R U j ω) + c := by
    induction j with
    | zero => exact ⟨_,base.mono fun _ h => h.2⟩
    | succ j ih =>
      obtain ⟨c,e⟩ := ih (by omega)
      exact ⟨_,(step j hj c e).mono fun _ h => h.2⟩
  refine ⟨base.mono fun _ h => h.1,fun j hj => ?_,?_⟩
  · obtain ⟨c,e⟩ := aux j hj.le
    exact (step j hj c e).mono fun _ h => h.1
  · obtain ⟨c,e⟩ := aux r le_rfl
    have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
    exact integrable_of_le_of_le (measurable_Xrec P (measurable_lfE π₀ dm) r).aestronglyMeasurable
      (e.mono fun _ h => h.1) (e.mono fun _ h => h.2) hf.root ((hf.root.sup hu.root).add (integrable_const c))

lemma loglim {μ : Measure S} [NeZero μ] {a : ℕ → S → ℝ} {b u : S → ℝ}
    (hu : Integrable (fun x => exp (u x)) μ) (_hb : Integrable (fun x => exp (b x)) μ)
    (ha : ∀ n, Measurable (a n)) (hle : ∀ n, ∀ᵐ x ∂μ, a n x ≤ u x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => ∫ x, exp (a n x) ∂μ) atTop (𝓝 (∫ x, exp (b x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n => (ha n).exp.aestronglyMeasurable) hu
    (fun n => (hle n).mono fun x h => ?_) (ht.mono fun _ h => Real.continuous_exp.continuousAt.tendsto.comp h)
  simpa only [Real.norm_eq_abs,abs_exp] using exp_le_exp.mpr h

structure Pass (P : ℕ → Measure M) (π₀ : Measure S) (H U : Branch M r → S → ℝ)
    (F : ℕ → Branch M r → S → ℝ) : Prop where
  hm : Measurable (Function.uncurry H)
  hf : RecFin P π₀ H
  hu : RecFin P π₀ U
  fm : ∀ n, Measurable (Function.uncurry (F n))
  ff : ∀ n, RecFin P π₀ (F n)
  le : ∀ n ω s, F n ω s ≤ U ω s
  lim : ∀ ω s, Tendsto (fun n => F n ω s) atTop (𝓝 (H ω s))

variable (h : Pass P π₀ H U F)
include h
lemma Pass.xlim : ∀ j ≤ r, ∀ᵐ ω ∂brLaw P r, Tendsto (fun n => Xrec P (lfE π₀ (F n)) j ω)
    atTop (𝓝 (Xrec P (lfE π₀ H) j ω))
  | 0,_ => by
    filter_upwards [h.hu.leaf,h.hf.leaf] with ω a b
    exact (loglim a b (fun n => (h.fm n).comp (measurable_prodMk_left (x := ω)))
      (fun n => Eventually.of_forall (h.le n ω)) (Eventually.of_forall (h.lim ω))).log (integral_exp_pos b).ne'
  | j+1,hj => by
    let i : Fin (r+1) := ⟨r-j,by omega⟩
    filter_upwards [h.hu.step j hj,h.hf.step j hj,resample (Pass.xlim j (by omega)) i,
      ae_all_iff.mpr (fun n => resample (xle (h.fm n) h.hu (h.le n) j (by omega)) i)] with ω a b y e
    have m := (measurable_update_prod i).comp (measurable_const (a := ω) |>.prodMk measurable_id)
    exact ((loglim a b (a := fun n z => zt r (r-j) * Xrec P (lfE π₀ (F n)) j (Function.update ω i z))
      (fun n => measurable_const.mul ((measurable_Xrec P (measurable_lfE π₀ (h.fm n)) j).comp m))
      (fun n => (e n).mono fun _ he => mul_le_mul_of_nonneg_left he (zt_nonneg r (r-j)))
      (y.mono fun _ hy => hy.const_mul _)).log (integral_exp_pos b).ne').const_mul _

lemma Pass.wlim (l : ℕ) : ∀ᵐ ω ∂brLaw P r, Tendsto (fun n => Wprod P (lfE π₀ (F n)) l r ω)
    atTop (𝓝 (Wprod P (lfE π₀ H) l r ω)) := by
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (h.xlim j))] with ω e
  refine tendsto_finsetProd _ fun j hj => ?_
  have := mem_Ioc.mp hj
  exact Real.continuous_exp.continuousAt.tendsto.comp (((e (r-j) (by omega)).sub (e (r-j+1) (by omega))).const_mul (zt r j))

def GoodAt (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) (ω : Branch M r) :=
  Integrable (fun z => Wprod P (lfE π₀ H) l r (spl ω z l)) (brLaw P r) ∧
  ∫ z, Wprod P (lfE π₀ H) l r (spl ω z l) ∂brLaw P r = 1

structure Local (P : ℕ → Measure M) (π₀ : Measure S) (H U : Branch M r → S → ℝ)
    (F : ℕ → Branch M r → S → ℝ) (l : ℕ) (ω : Branch M r) : Prop where
  hn : ∀ n, GoodAt P π₀ (F n) l ω
  hg : GoodAt P π₀ H l ω
  wt : ∀ᵐ z ∂brLaw P r, Tendsto (fun n => Wprod P (lfE π₀ (F n)) l r (spl ω z l))
    atTop (𝓝 (Wprod P (lfE π₀ H) l r (spl ω z l)))
  leaf : ∀ᵐ z ∂brLaw P r, Integrable (fun s => exp (U (spl ω z l) s)) π₀ ∧ Integrable (fun s => exp (H (spl ω z l) s)) π₀

lemma Pass.loc {l : ℕ} (hl : l ≤ r) : ∀ᵐ ω ∂brLaw P r, Local P π₀ H U F l ω := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have mp := spl_mp_gen (r := r) P l
  have aux {q : Branch M r → Prop} (hq : ∀ᵐ ω ∂brLaw P r, q ω) :
      ∀ᵐ ω ∂brLaw P r, ∀ᵐ z ∂brLaw P r, q (spl ω z l) := by
    rw [← mp.map_eq] at hq
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map mp.measurable.aemeasurable hq)
  filter_upwards [ae_all_iff.mpr (fun n => Wprod_spl_int_one P π₀ (h.fm n) (h.ff n) hl),
    Wprod_spl_int_one P π₀ h.hm h.hf hl,aux (h.wlim l),aux (h.hu.leaf.and h.hf.leaf)]
    with ω a b c d using ⟨a,b,c,d⟩
end GaussianComparison.Cascade.SkPass
