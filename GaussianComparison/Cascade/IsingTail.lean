import GaussianComparison.Cascade.IsingDensity
/-! Tail derivatives and comparison at matching tail probabilities. -/
open MeasureTheory Real Filter Set Topology
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {c : ℝ} {P Q : Density c}



def Spread (P Q : Density c) : Prop :=
  ∀ s t e : ℝ, Q.m (s+e) < P.m s → P.m t < Q.m (t+e) → t < s

def Density.price (P : Density c) (k : ℝ) := ∫ s, call k (P.m s) * P.p s

lemma Density.price_int (P : Density c) (k : ℝ) : Integrable fun s => call k (P.m s) * P.p s := by
  have e (s) : call k (P.m s) * P.p s = max (P.m s*P.p s-k*P.p s) 0 := by
    rw [call,max_mul_of_nonneg _ _ (P.pos s).le,sub_mul,zero_mul]
  simp_rw [e]
  exact (P.mean_int.sub (P.mass.const_mul k)).sup (integrable_zero _ _ _)

lemma Density.price_tail (P : Density c) {k x : ℝ} (hx : P.m x = k) :
    P.price k = tail (fun s => P.m s*P.p s) x - k*tail P.p x := by
  unfold Density.price tail
  rw [← integral_const_mul,← integral_sub P.mean_int.integrableOn (P.mass.const_mul k).integrableOn,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  subst k
  by_cases h : x < s
  · simp [indicator,h,call,max_eq_left (sub_nonneg.mpr (P.strict h).le),sub_mul]
  simp [indicator,h,call,max_eq_right (sub_nonpos.mpr (P.strict.monotone (le_of_not_gt h)))]

private lemma price_d (P : Density c) (k : ℝ) :
    HasDerivAt P.price (∫ s, if k < P.m s then -P.p s else 0) k := by
  let F := fun t s => call t (P.m s) * P.p s
  let G := fun s => if k < P.m s then -P.p s else 0
  have hg : Measurable G := Measurable.ite (measurableSet_lt measurable_const P.cont.measurable)
    P.cont_p.measurable.neg measurable_const
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := G) (bound := P.p)
    (univ_mem (f := 𝓝 k)) (Eventually.of_forall fun t => (P.price_int t).aestronglyMeasurable)
    (P.price_int k) hg.aestronglyMeasurable (Eventually.of_forall fun s => ?_) P.mass ?_).2
  · refine lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ => ?_
    rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs,abs_of_pos (P.pos s)]
    unfold F
    rw [← sub_mul,abs_mul,abs_of_pos (P.pos s),mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (P.pos s).le
    unfold call
    rw [abs_le]
    have a := abs_le.mp (le_refl |x-y|)
    simp only [max_def]; split_ifs <;> constructor <;> linarith
  have H : ∀ᵐ s ∂volume, k ≠ P.m s := by
    rw [ae_iff]
    exact Set.Subsingleton.measure_zero (fun s hs t ht => P.strict.injective
      ((not_ne_iff.mp hs).symm.trans (not_ne_iff.mp ht))) _
  filter_upwards [H] with s hs
  rcases hs.lt_or_gt with h|h
  · simp only [G,ite_eq_left h]
    have d : HasDerivAt (fun t => (P.m s-t)*P.p s) (-P.p s) k := by
      simpa using ((hasDerivAt_id' k).const_sub (P.m s)).mul_const (P.p s)
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with t ht
    exact congrArg (· * P.p s) (max_eq_left (sub_nonneg.mpr (le_of_lt ht)))
  simp only [G,ite_eq_right h.not_gt]
  refine (hasDerivAt_const k (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with t ht
  simp [F,call,max_eq_right (sub_nonpos.mpr (le_of_lt ht))]

lemma Density.cont_price (P : Density c) : Continuous P.price :=
  continuous_iff_continuousAt.mpr fun k => (price_d P k).continuousAt

lemma Density.price_deriv (P : Density c) {k x : ℝ} (hx : P.m x = k) :
    HasDerivAt P.price (-tail P.p x) k := by
  subst k
  have H := price_d P (P.m x)
  unfold tail
  rw [← integral_indicator measurableSet_Ioi,← integral_neg]
  simpa only [P.strict.lt_iff_lt,indicator,mem_Ioi,ite_neg,neg_ite,neg_zero] using H

end GaussianComparison.Cascade.Ising
