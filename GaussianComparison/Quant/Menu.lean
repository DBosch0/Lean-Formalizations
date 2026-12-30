import GaussianComparison.Quant.Chi
import GaussianComparison.Quant.Calibration

/-! Simultaneous comparison on the calibration draw. -/
namespace GaussianComparison.Quant.Menu
open MeasureTheory ProbabilityTheory Real GaussianComparison.Gauss Set
noncomputable section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem bound {n r h u A B : ℝ} (hh : 1 < h) (hr : h ≤ r) (hn : r ≤ n)
    (hu : 0 < u) (hu' : u < 1)
    (hA : |A-(n+1)| ≤ (n+1)*u) (hB : |B-(r+1)| ≤ (r+1)*u) :
    A/B ≤ (1+u)/(1-u)*((n-1)/(r-1)) ∧
    (n-1)/(r-1) ≤ ((1+u)/(1-u)*((h+1)/(h-1)))*(A/B) := by
  have h1 : 0 < h-1 := by linarith
  have h2 : 0 < r-1 := by linarith
  have h3 : 0 < 1-u := by linarith
  have h4 : 0 < r+1 := by linarith
  have h5 : 0 < n+1 := by linarith
  have h6 : 0 < n-1 := by linarith
  have ha := abs_le.mp hA
  have hb := abs_le.mp hB
  have lo : (r+1)*(1-u) ≤ B := by linarith
  have hi : (n+1)*(1-u) ≤ A := by linarith
  have hp : 0 < B := lt_of_lt_of_le (by positivity) lo
  have hq : 0 < A := lt_of_lt_of_le (by positivity) hi
  constructor
  · calc
      _ ≤ ((n+1)*(1+u))/((r+1)*(1-u)) := by gcongr; linarith
      _ = (1+u)/(1-u)*((n+1)/(r+1)) := by field_simp
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (by positivity); rw [div_le_div_iff₀ h4 h2]; nlinarith
  · calc
      _ ≤ (n+1)/(r-1) := by gcongr; linarith
      _ = ((1+u)/(1-u)*((r+1)/(r-1)))*(((n+1)*(1-u))/((r+1)*(1+u))) := by
        field_simp
      _ ≤ _ := by
        have e : (r+1)/(r-1) ≤ (h+1)/(h-1) := by
          rw [div_le_div_iff₀ h2 h1]; nlinarith
        gcongr
        linarith

omit [IsProbabilityMeasure μ] in
private theorem bad {m h : ℕ} (hh : 1 < h) (hm : h ≤ m) {u : ℝ} (hu : 0 < u)
    (hu' : u < 1) {X : Ω → ℝ} (law : IdentDistrib X Chi.stat μ (gaussPi m)) :
    μ.real {w | m*u < |X w - m|} ≤ 2*exp (-(h*u^2/8)) := by
  have hs : MeasurableSet {x : ℝ | m*u < |x - m|} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine le_trans (le_of_eq (congrArg ENNReal.toReal (law.measure_mem_eq hs))) ?_
  refine (Chi.tail (by omega : 0 < m) hu hu').trans ?_
  gcongr

def good (n r h u x y : ℝ) : Prop :=
  |x-r| ≤ r*u ∧ y ≤ (1+u)/(1-u)*((n-1)/(r-1)) ∧
    (n-1)/(r-1) ≤ ((1+u)/(1-u)*((h+1)/(h-1)))*y

theorem fit {n r h : ℕ} (hh : 1 < h) (hr : h ≤ r) (hn : r ≤ n)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) {X Y : Ω → ℝ} {A B : Ξ → ℝ}
    (hx : IdentDistrib X Chi.stat μ (gaussPi r))
    (hy : IdentDistrib Y (fun z => A z / B z) μ ν)
    (ha : IdentDistrib A Chi.stat ν (gaussPi (n+1)))
    (hb : IdentDistrib B Chi.stat ν (gaussPi (r+1))) :
    μ.real {w | ¬good n r h u (X w) (Y w)} ≤ 6*exp (-(h*u^2/8)) := by
  let S := {y : ℝ | ¬ (y ≤ (1+u)/(1-u)*(((n:ℝ)-1)/(r-1)) ∧
    ((n:ℝ)-1)/(r-1) ≤ ((1+u)/(1-u)*(((h:ℝ)+1)/(h-1)))*y)}
  have hs : MeasurableSet S :=
    (MeasurableSet.inter (measurableSet_le measurable_id measurable_const)
      (measurableSet_le measurable_const (measurable_const.mul measurable_id))).compl
  have eq : μ.real (Y ⁻¹' S) = ν.real {z | A z / B z ∈ S} :=
    congrArg ENNReal.toReal (hy.measure_mem_eq hs)
  have e : ν.real {z | A z / B z ∈ S} ≤ 2*exp (-(h*u^2/8)) + 2*exp (-(h*u^2/8)) := by
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add (bad hh (by omega) hu hu' ha) (bad hh (by omega) hu hu' hb)))
    intro z hz
    simp only [mem_union,mem_ofPred_eq,Nat.cast_add,Nat.cast_one]
    by_contra! h'
    exact hz (bound (by exact_mod_cast hh) (by exact_mod_cast hr) (by exact_mod_cast hn)
      hu hu' h'.1 h'.2)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (bad hh hr hu hu' hx) (eq.trans_le e)).trans_eq (by ring)))
  intro w hw
  exact or_iff_not_imp_left.mpr fun he hy' => hw ⟨le_of_not_gt he,hy'⟩

variable {I : Type*} [Fintype I]

/-- The bad event counts fits even if the family of feasible designs is much larger. -/
theorem simultaneous {n h : ℕ} {r : I → ℕ} (hh : 1 < h)
    (hr : ∀ i, h ≤ r i) (hn : ∀ i, r i ≤ n) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    {X Y : I → Ω → ℝ} {A B : I → Ξ → ℝ}
    (hx : ∀ i, IdentDistrib (X i) Chi.stat μ (gaussPi (r i)))
    (hy : ∀ i, IdentDistrib (Y i) (fun z => A i z / B i z) μ ν)
    (ha : ∀ i, IdentDistrib (A i) Chi.stat ν (gaussPi (n+1)))
    (hb : ∀ i, IdentDistrib (B i) Chi.stat ν (gaussPi (r i+1))) :
    μ.real {w | ¬∀ i, good n (r i) h u (X i w) (Y i w)} ≤
      6*Fintype.card I*exp (-(h*u^2/8)) := by
  simp_rw [not_forall, ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun i _ => fit hh (hr i) (hn i) hu hu' (hx i) (hy i) (ha i) (hb i))).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  ring

omit [Fintype I] in
theorem choose {n h u : ℝ} {r d x y : I → ℝ} (hh : 1 < h)
    (hr : ∀ i, h ≤ r i) (hd : ∀ i, 0 ≤ d i) (hn : h ≤ n)
    (hu : 0 < u) (hu' : u < 1) (ok : ∀ i, good n (r i) h u (x i) (y i))
    (P Q : Finset I)
    (sel : (∑ i ∈ P, d i*((n-1)/(r i-1))*(x i/r i)) ≤
      ∑ i ∈ Q, d i*((n-1)/(r i-1))*(x i/r i)) :
    (∑ i ∈ P, d i*y i) ≤ ((1+u)/(1-u))^3*((h+1)/(h-1))*(∑ i ∈ Q, d i*y i) := by
  let c := (1+u)/(1-u)
  have h1 : 0 < 1-u := by linarith
  have h2 : 0 < n-1 := by linarith
  have h3 : 0 < h-1 := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have step (i : I) : 1-u ≤ x i/r i ∧ x i/r i ≤ 1+u := by
    have hp : 0 < r i := by linarith [hr i]
    rw [le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith [abs_le.mp (ok i).1]
  refine (selection (fun S : Finset I => ∑ i ∈ S, d i*y i)
    (fun S => ∑ i ∈ S, d i*((n-1)/(r i-1))*(x i/r i))
    (fun S => ∑ i ∈ S, d i*((n-1)/(r i-1))) (1-u) (1+u) c (c*((h+1)/(h-1)))
    h1 (by positivity) hc ?_ ?_ ?_ ?_ P Q sel).trans_eq (by unfold c; ring)
  all_goals
    intro S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hri : 0 < r i-1 := by linarith [hr i]
    have di := hd i
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (step i).1 (by positivity)
  · rw [mul_comm (1+u)]; exact mul_le_mul_of_nonneg_left (step i).2 (by positivity)
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ok i).2.1 di
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ok i).2.2 di

end
end GaussianComparison.Quant.Menu
