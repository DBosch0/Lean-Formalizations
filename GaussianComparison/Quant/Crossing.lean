import Mathlib

/-! A maximal probability bound for centred increments, using only the
second moment on paths which have yet to cross the threshold. -/
namespace GaussianComparison.Quant.Crossing
open scoped Classical
open MeasureTheory Finset Set
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def alive (S : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) := {ω | ∀ i ≤ j, |S i ω| ≤ a}

def change (S : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) :=
  (alive S a j).indicator (fun ω => S (j+1) ω ^ 2 - S j ω ^ 2)

omit [MeasurableSpace Ω] in
theorem telescope (S : ℕ → Ω → ℝ) (ω : Ω) (h0 : S 0 ω = 0)
    {a : ℝ} (ha : 0 < a) (p : ℕ) :
    (∑ j ∈ range p, change S a j ω) ≥
      if ω ∈ alive S a p then S p ω ^ 2 else a^2 := by
  classical
  induction p with
  | zero =>
    have h : ω ∈ alive S a 0 := by simp [alive,h0,ha.le]
    simp [h,h0]
  | succ p ih =>
    rw [sum_range_succ]
    by_cases hp : ω ∈ alive S a p
    · rw [ite_eq_left hp] at ih
      rw [change,indicator_of_mem hp]
      split
      · linarith
      · next hn =>
        have hx : a < |S (p+1) ω| := by
          by_contra! hc
          apply hn
          intro i hi
          rcases Nat.eq_or_lt_of_le hi with h|h
          · exact h.symm ▸ hc
          exact hp i (Nat.le_of_lt_succ h)
        nlinarith [sq_abs (S (p+1) ω)]
    · have hn : ω ∉ alive S a (p+1) := fun h =>
        hp fun i hi => h i (Nat.le_succ_of_le hi)
      rw [ite_eq_right hp] at ih
      rw [ite_eq_right hn,change,indicator_of_notMem hp,add_zero]
      exact ih

theorem measurable (S : ℕ → Ω → ℝ) (hs : ∀ i, Measurable (S i)) (a : ℝ) (j : ℕ) :
    MeasurableSet (alive S a j) := by
  simp only [alive,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (hs i).abs measurable_const

theorem maximal (S : ℕ → Ω → ℝ) (hs : ∀ i, Measurable (S i))
    (h0 : ∀ ω, S 0 ω = 0) {a : ℝ} (ha : 0 < a) {p : ℕ} {C : ℝ}
    (hi : ∀ j < p, Integrable (change S a j) μ)
    (hb : ∀ j < p, (∫ ω, change S a j ω ∂μ) ≤ C) :
    μ.real {ω | ∃ j ≤ p, a < |S j ω|} ≤ p*C/a^2 := by
  classical
  let E := (alive S a p)ᶜ
  have he : MeasurableSet E := (measurable S hs a p).compl
  have eq : {ω | ∃ j ≤ p, a < |S j ω|} = E := by ext; simp [E,alive]
  rw [eq,le_div_iff₀ (by positivity)]
  have hh : ∀ ω, E.indicator (fun _ => a^2) ω ≤ ∑ j ∈ range p, change S a j ω := by
    intro ω
    refine le_trans ?_ (telescope S ω (h0 ω) ha p)
    by_cases h : ω ∈ alive S a p
    · rw [ite_eq_left h,indicator_of_notMem (show ω ∉ E from fun he => he h)]
      exact sq_nonneg _
    rw [ite_eq_right h,indicator_of_mem (show ω ∈ E from h)]
  have ht := integral_mono ((integrable_const _).indicator he)
    (integrable_finsetSum (range p) (fun j hj => hi j (mem_range.mp hj))) hh
  rw [integral_indicator he,setIntegral_const,smul_eq_mul,
    integral_finsetSum _ (fun j hj => hi j (mem_range.mp hj))] at ht
  refine ht.trans ((sum_le_sum fun j hj => hb j (mem_range.mp hj)).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

omit [IsProbabilityMeasure μ] in
/-- Condition on the past x. The predictable multiplier b may vanish
after crossing or stopping. The fresh innovation is z. -/
theorem increment {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {ρ : Measure Z} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (b : X → ℝ) (ξ : X → Z → ℝ) {C : ℝ}
    (hm : ∀ x, ∫ z, ξ x z ∂ρ = 0)
    (hi : ∀ x, Integrable (ξ x) ρ)
    (hv : ∀ x, Integrable (fun z => ξ x z ^ 2) ρ)
    (hb : ∀ x, (∫ z, ξ x z ^ 2 ∂ρ) ≤ C)
    {Y : Ω → ℝ} (hy : Integrable Y μ)
    (hlaw : ProbabilityTheory.IdentDistrib Y
      (fun t : X × Z => 2*b t.1*ξ t.1 t.2 + ξ t.1 t.2 ^ 2) μ (ν.prod ρ)) :
    (∫ ω, Y ω ∂μ) ≤ C := by
  have ht := hlaw.integrable_iff.mp hy
  rw [hlaw.integral_eq,integral_prod _ ht]
  refine le_trans (integral_mono ht.integral_prod_left (integrable_const C) ?_) (by simp)
  intro x
  simp only
  rw [integral_add ((hi x).const_mul _) (hv x), integral_const_mul,hm,mul_zero,zero_add]
  exact hb x

theorem vanishing {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    (ν : ∀ p, Measure (Ω p)) [∀ p, IsProbabilityMeasure (ν p)]
    (S : ∀ p, ℕ → Ω p → ℝ) (hs : ∀ p i, Measurable (S p i))
    (h0 : ∀ p ω, S p 0 ω = 0) {ε : ℝ} (he : 0 < ε) {C : ℝ}
    (hi : ∀ p j, j < p → Integrable (change (S p) (p*ε) j) (ν p))
    (hb : ∀ p j, j < p → (∫ ω, change (S p) (p*ε) j ω ∂ν p) ≤ C) :
    Filter.Tendsto (fun p => (ν p).real {ω | ∃ j ≤ p, p*ε < |S p j ω|})
      Filter.atTop (nhds 0) := by
  open Filter in
    have h := tendsto_one_div_atTop_nhds_zero_nat.mul_const (C/ε^2)
    rw [zero_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
    refine (maximal (S p) (hs p) (h0 p) (by positivity : 0 < (p:ℝ)*ε)
      (hi p) (hb p)).trans_eq ?_
    field_simp
end
end GaussianComparison.Quant.Crossing
