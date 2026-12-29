import GaussianComparison.Limit.HierAd
import GaussianComparison.Cascade.CascadeLaw

/-! Paper III. Representation of the two-replica recursion on the Poisson tree. -/
noncomputable section
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Cascade
namespace GaussianComparison.Limit
set_option maxHeartbeats 350000

variable {n p r : ℕ} {A B κ : ℕ → ℝ} {β lam : ℝ}

@[instance_reducible] def hierGrid (hp : CascParams r A B κ) (hl : κ r < lam) : Grid r where
  level i := if i ≤ r+1 then zetaC r κ lam i else 1 + ((i : ℝ) - (r+1 : ℝ))
  zero := by simp [zetaC]
  last := by simp [zetaC]
  mono := by
    have hr := hp.hr
    have h := (hp.kappa_pos r hr le_rfl).trans hl
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [zetaC, hr] using div_pos hp.κ1 h
    rcases lt_trichotomy i r with h'|h'|h'
    · simpa [zetaC, hi, h'.le, show i+1 ≤ r by omega, show i ≤ r+1 by omega] using
        (div_lt_div_of_pos_right (hp.κmono i (by omega) h') h)
    · subst i
      simpa [zetaC, hi] using (div_lt_one h).mpr hl
    · split_ifs <;> simp [zetaC, hi, Nat.not_le.mpr h'] <;> omega
private lemma measApp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {g : Y → ℝ} {f : X → Y}
    (hg : Measurable g) (hf : Measurable f) : Measurable (fun x => g (f x)) := hg.comp hf

section
variable {D : Type*} [MeasurableSpace D] [Grid r] (P : ℕ → Measure D) [∀ i, IsProbabilityMeasure (P i)]
    (π₀ : Measure Unit) [IsFiniteMeasure π₀] {H : Branch D r → Unit → ℝ}
    (hH : Measurable (Function.uncurry H)) (hf : RecFin P π₀ H)
private lemma spliceIntegral (l : ℕ) {f : Branch D r → ℝ} (hi : Integrable f (brLaw P r)) :
    (∫ w, f w ∂brLaw P r) = ∫ w, ∫ v, f (spl w v l) ∂brLaw P r ∂brLaw P r := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have mp := spl_mp_gen (r := r) P l
  have h : Integrable f (((brLaw P r).prod (brLaw P r)).map fun x => spl x.1 x.2 l) := by
    rw [mp.map_eq]; exact hi
  have hi' := (integrable_map_measure h.1 mp.measurable.aemeasurable).1 h
  conv_lhs => rw [← mp.map_eq]
  rw [integral_map mp.measurable.aemeasurable h.1]
  exact integral_prod _ hi'
include hH hf

private lemma resample {l : ℕ} (hl : l ≤ r) {g : Branch D r → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ᵐ w ∂brLaw P r, |g w| ≤ C) :
    (∫ w, Wprod P (lfE π₀ H) 0 r w * g w ∂brLaw P r) =
    ∫ w, Wprod P (lfE π₀ H) 0 l w *
      (∫ v, Wprod P (lfE π₀ H) l r (spl w v l) * g (spl w v l) ∂brLaw P r) ∂brLaw P r := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  let L := lfE π₀ H
  have hm : Measurable (fun w => Wprod P (lfE π₀ H) 0 r w * g w) := (measurable_Wprod P (measurable_lfE π₀ hH) 0 r).mul hg
  have hi : Integrable (fun w => Wprod P L 0 r w * g w) (brLaw P r) := by
    refine ((integrable_Wprod P π₀ hH hf (Nat.zero_le r) le_rfl).1.mul_const C).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [hb] with w hw
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left hw (Wprod_nonneg _ _ _ _ _)
  rw [spliceIntegral P l hi]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have he : Wprod P L 0 r (spl w v l) = Wprod P L 0 l (spl w v l) * Wprod P L l r (spl w v l) := by
    unfold Wprod
    rw [← prod_union (by rw [Finset.disjoint_left]; intro i hi hi2; simp at hi hi2; omega : Disjoint (Ioc 0 l) (Ioc l r))]
    congr 1
    ext; simp; omega
  have hw : Wprod P L 0 l (spl w v l) = Wprod P L 0 l w :=
    Wprod_congr_depth P L hl fun i hi => ite_eq_left hi
  change Wprod P L 0 r (spl w v l) * g (spl w v l) = _
  rw [he, hw, mul_assoc]


private lemma split_lev (ht : ∀ w, IsProbabilityMeasure (π₀.tilted (H w)))
    {l : ℕ} (hl : l ≤ r) {F : Branch D r × Unit → Branch D r × Unit → ℝ}
    (hm : Measurable (Function.uncurry F)) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x y, |F x y| ≤ C) :
    GaussianComparison.Cascade.lev P π₀ H l F =
      ∫ w, ∫ v, Wprod P (lfE π₀ H) 0 r w * Wprod P (lfE π₀ H) l r (spl w v l) *
        F (w, ()) (spl w v l, ()) ∂brLaw P r ∂brLaw P r := by
  have iu (w : Branch D r) (f : Unit → ℝ) : ∫ s, f s ∂π₀.tilted (H w) = f () := by
    have := ht w
    change (∫ _ : Unit, f () ∂π₀.tilted (H w)) = _
    simp
  let G :=  fun w => condB P π₀ H l (F (w, ())) w
  have mg := measApp (measurable_condB_param P π₀ hH l hm)
    (show Measurable (fun w : Branch D r => ((w, ()),w)) from ((measurable_id.prodMk measurable_const).prodMk measurable_id))
  have hw := Wprod_spl_int_one P π₀ hH hf hl
  have bg : ∀ᵐ w ∂brLaw P r, |G w| ≤ C := by
    filter_upwards [hw] with w h
    exact abs_condB_le P π₀ hH h.1 h.2 (f := F (w, ())) (hm.comp (measurable_const.prodMk measurable_id)) hc (hb _)
  have hs : ∀ w v u : Branch D r, spl (spl w v l) u l = spl w u l := by
    intro w v u; ext i; unfold spl; split_ifs <;> rfl
  have step : ∀ w, condPair P π₀ H l F w =
      ∫ v, Wprod P (lfE π₀ H) l r (spl w v l) * G (spl w v l) ∂brLaw P r := by
    intro w
    unfold condPair condB G
    simp only [condB, hs, Wprod, iu]
  have inv : ∀ w v, condPair P π₀ H l F (spl w v l) = condPair P π₀ H l F w := by
    intro w v; simp only [step, hs]
  have bc : ∀ᵐ w ∂brLaw P r, |condPair P π₀ H l F w| ≤ C := by
    filter_upwards [hw] with w h
    have mm := measApp (measurable_condB_param P π₀ hH l hm) (show Measurable (fun x : Branch D r × Unit => (x,w)) from measurable_id.prodMk measurable_const)
    have tmp := abs_condB_le P π₀ hH h.1 h.2 mm hc
      (fun x => abs_condB_le P π₀ hH h.1 h.2 (f := F x) (hm.comp (measurable_const.prodMk measurable_id)) hc (hb x))
    exact tmp
  unfold GaussianComparison.Cascade.lev
  simp_rw [← Wprod_zero_r]
  rw [resample P π₀ hH hf hl (measurable_condPair P π₀ hH l hm) bc]
  trans (∫ w, Wprod P (lfE π₀ H) 0 r w * G w ∂brLaw P r)
  · rw [resample P π₀ hH hf hl mg bg]
    refine integral_congr_ae ?_
    filter_upwards [hw] with w h
    simp_rw [inv]
    rw [integral_mul_const, h.2, one_mul, step]
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [G, condB, Wprod, mul_assoc, integral_const_mul, iu]
end

abbrev marks (n p : ℕ) : ℕ → Measure (DNoise n p → ℝ) := fun _ => dGauss n p

def treeH (lam : ℝ) (leaf : HPath n p r → ℝ) (w : HPath n p r) (_ : Unit) := -lam * leaf w

private lemma treeLeaf (leaf : HPath n p r → ℝ) :
    lfE (Measure.dirac ()) (treeH lam leaf) = fun w => -lam * leaf w := by
  funext w
  simp [lfE, treeH]

section
variable [Grid r] (hz : ∀ i ≤ r+1, gridZ r i = zetaC r κ lam i)
  (hl : 0 < lam) (hk : ∀ i, 1 ≤ i → i ≤ r → 0 < κ i)
include hz hl hk

private lemma treeX (leaf : HPath n p r → ℝ) : ∀ m ≤ r, ∀ w,
    Xrec (marks n p) (lfE (Measure.dirac ()) (treeH lam leaf)) m w = -lam * Trec κ leaf m w := by
  intro m
  induction m with
  | zero => intro _ w; rw [treeLeaf]; rfl
  | succ m ih =>
    intro h w
    have hc := hk (r-m) (by omega) (by omega)
    simp only [Xrec, Trec, ih (by omega), hz _ (show r-m ≤ r+1 by omega), zetaC,
      ite_eq_right (show r-m ≠ 0 by omega), ite_eq_left (Nat.sub_le r m), ← mul_assoc,
      show κ (r-m) / lam * -lam = -κ (r-m) by field_simp, marks]
    field_simp

private lemma treeFin {K : ℝ} (hK : 0 ≤ K) {leaf : HPath n p r → ℝ} (hf : LipP K leaf) :
    RecFin (marks n p) (Measure.dirac ()) (treeH lam leaf) := by
  constructor
  · exact Eventually.of_forall fun _ => integrable_dirac (by simp)
  · intro m hm
    refine Eventually.of_forall fun w => ?_
    simp only [treeX hz hl hk leaf m hm.le, hz _ (show r-m ≤ r+1 by omega), zetaC,
      ite_eq_right (show r-m ≠ 0 by omega), ite_eq_left (Nat.sub_le r m), ← mul_assoc,
      show κ (r-m) / lam * -lam = -κ (r-m) by field_simp]
    exact lev_integrable (Trec_lip hK hk hf m hm.le) hK (hk _ (by omega) (by omega)) _ w
  · rw [funext (treeX hz hl hk leaf r le_rfl)]
    exact (LipP.integrable hK (Trec_lip hK hk hf r le_rfl)).const_mul _

private lemma treeWt (leaf : HPath n p r → ℝ) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) (w : HPath n p r) :
    Wt (marks n p) (lfE (Measure.dirac ()) (treeH lam leaf)) i w = Wl κ leaf i w := by
  rw [Wt, treeX hz hl hk _ _ (by omega), treeX hz hl hk _ _ (by omega), hz _ (by omega),
    zetaC, ite_eq_right (by omega), ite_eq_left hir, Wl, ← Real.exp_sub]
  congr 1
  field_simp
end

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]

theorem treeLeaf_weight (hb : 0 < β) (hl : 0 < lam) (U : I × J → ℝ) :
    exp (-lam * Fnest β (lam / β) U) =
      ∑ y, (∑ x, exp (β * U (x,y))) ^ (-(lam / β)) := by
  rw [Fnest, ← mul_assoc, show -lam * -(β * (lam / β))⁻¹ = 1 by field_simp, one_mul, lo,
    Real.exp_log (osum_pos _ _ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.rpow_def_of_pos (zsum_pos _ _ _), mul_comm, lz]

def treeObs (μ : HPath n p r → I × J → ℝ) (F : ℕ → I × J → I × J → ℝ)
    (j : ℕ) (x y : HPath n p r × Unit) :=
  ∑ a, ∑ b, μ x.1 a * μ y.1 b * F (min j r) a b

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
private lemma treeObs_bound (μ : HPath n p r → I × J → ℝ) (hμ : ∀ w a, |μ w a| ≤ 1)
    (F : ℕ → I × J → I × J → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x y, |treeObs μ F j x y| ≤ C := by
  refine ⟨∑ j ∈ range (r+1), ∑ a, ∑ b, |F j a b|, by positivity, fun j x y => ?_⟩
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ a, ∑ b, |F i a b|) (fun _ _ => by positivity)
    (show min j r ∈ range (r+1) by simp))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hμ _ _)).trans (hμ _ _))

def treePair [Grid r] (lam : ℝ) (leaf : HPath n p r → ℝ) (μ : HPath n p r → I × J → ℝ)
    (F : ℕ → I × J → I × J → ℝ) : ℝ :=
  repE (treeLaw (marks n p)) (gibbsT (Measure.dirac ()) (treeH lam leaf)) 2
    (fun ω c => treeObs μ F (meet (c 0).1 (c 1).1)
      (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2))

section
variable [Grid r] (hr : 1 ≤ r) (hz : ∀ i ≤ r+1, gridZ r i = zetaC r κ lam i)
  (hl : 0 < lam) (hk : ∀ i, 1 ≤ i → i ≤ r → 0 < κ i)
  {K : ℝ} (hK : 0 ≤ K) {leaf : HPath n p r → ℝ} (hf : LipP K leaf)
include hr hz hl hk hK hf

theorem treeLog_eq :
    (∫ x, logZT (Measure.dirac ()) (treeH lam leaf) x ∂treeLaw (marks n p)) =
      -lam * ∫ w, Trec κ leaf r w ∂pathGauss n p r := by
  have hm : Measurable (Function.uncurry (treeH lam leaf)) :=
    ((hf.continuous hK).measurable.comp measurable_fst).const_mul _
  rw [ruelle_log hr _ (fun _ => by unfold marks; infer_instance) _ (by simp) _ hm
    (treeFin hz hl hk hK hf), casc, funext (treeX hz hl hk leaf r le_rfl), integral_const_mul]
  rfl

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
theorem treePair_eq (μ : HPath n p r → I × J → ℝ)
    (hm : ∀ a, Measurable fun w => μ w a) (hb : ∀ w a, |μ w a| ≤ 1) (F : ℕ → I × J → I × J → ℝ) :
    treePair lam leaf μ F = cascPair κ lam leaf μ F := by
  have hH : Measurable (Function.uncurry (treeH lam leaf)) :=
    ((hf.continuous hK).measurable.comp measurable_fst).const_mul _
  have hF : ∀ j, Measurable (Function.uncurry (treeObs μ F j)) := by
    intro j
    unfold Function.uncurry treeObs
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (((hm a).comp measurable_fst.fst).mul ((hm b).comp measurable_snd.fst)).mul_const _
  obtain ⟨C,hc,hb'⟩ := treeObs_bound μ hb F
  have hfin := treeFin hz hl hk hK hf
  have hp : ∀ i, IsProbabilityMeasure (marks n p i) := fun _ => by unfold marks; infer_instance
  have ht : ∀ w, IsProbabilityMeasure ((Measure.dirac ()).tilted (treeH lam leaf w)) :=
    fun w => isProbabilityMeasure_tilted (integrable_dirac (by simp))
  rw [treePair, grid_cascade_ii hr _ hp _ (by simp) _ hH hfin _ hF ⟨C,hb'⟩, gridPair, cascPair]
  refine sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [splitMass, hz _ (by omega), hz _ (by omega),
    split_lev _ _ hH hfin ht hjr (hF j) hc (hb' j)]
  congr 1
  unfold cascTerm
  refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae (Eventually.of_forall fun v => ?_))
  simp only [treeObs, min_eq_left hjr]
  rw [Wprod_zero_r]
  congr 2
  · exact prod_congr rfl fun i hi => treeWt hz hl hk leaf (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 w
  · exact prod_congr rfl fun i hi => treeWt hz hl hk leaf (by have := mem_Ioc.mp hi; omega)
      (mem_Ioc.mp hi).2 (spl w v j)
end

variable {M : ℕ} [NeZero M] (Lf : I → Mat n 1) (Rf : Fin M → Mat p 1)

/-- The tree draw chooses branches with weights proportional to the cascade masses times
the nested leaf partition functions. The finite Gibbs draws are summed inside treeObs. -/
def hierTreePair (f : Mat n 1 → Fin M → ℝ) (hp : CascParams r A B κ)
    (β : ℝ) (hl : κ r < lam) (prof : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ))
    (t : ℝ) (F : ℕ → I × Fin M → I × Fin M → ℝ) : ℝ :=
  letI := hierGrid hp hl
  ∫ X, treePair (r := r) lam
    (fun ξ => Fnest β (lam / β) (Ufield Lf Rf f t (prof t).1 (prof t).2.1 (prof t).2.2 X ξ))
    (fun ξ => wt β (lam / β) (Ufield Lf Rf f t (prof t).1 (prof t).2.1 (prof t).2.2 X ξ)) F ∂Xlaw n p

theorem hierTreePair_eq (f : Mat n 1 → Fin M → ℝ) (hp : CascParams r A B κ)
    (hβ : 0 < β) (hl : κ r < lam) (prof : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ))
    (t : ℝ) (F : ℕ → I × Fin M → I × Fin M → ℝ) :
    hierTreePair Lf Rf f hp β hl prof t F = hierPair (r := r) Lf Rf f κ β lam prof t F := by
  letI := hierGrid hp hl
  have hz : ∀ i ≤ r+1, gridZ r i = zetaC r κ lam i := fun i hi => ite_eq_left hi
  have h := (hp.kappa_pos r hp.hr le_rfl).trans hl
  have hm := (div_pos h hβ).ne'
  unfold hierTreePair hierPair
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [Ufield_eqS]
  exact treePair_eq hp.hr hz h hp.kappa_pos (Kof_nonneg _) (Fnest_Lin_lip hβ.ne' hm _ _)
    _ (measurable_wt_Lin _ _) (fun w a => abs_wt_le _ a) F

end GaussianComparison.Limit
