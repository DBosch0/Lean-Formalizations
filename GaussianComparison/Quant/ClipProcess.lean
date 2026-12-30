import GaussianComparison.Quant.Innovation
import GaussianComparison.Quant.ScalarPath
import GaussianComparison.Quant.Diagonals

/-! Scalar trajectories and predictable truncation for the Wishart limit.
The sign of the fresh standard normal is reversed in the isotropic recursion. -/
namespace GaussianComparison.Quant.ClipProcess
open MeasureTheory Real ClipMoments ClipDrift ClipODE Innovation Finset
noncomputable section

def state (rd : ℝ → ℝ) : ℕ → Past → ℝ
  | 0, _ => 0
  | j+1, x => state rd j x + loss rd (state rd j x / x.1 j) 0 1 (x.2 j)

def scale (test : Bool) (n : ℕ) (D : ℝ) := if test then 1 else D/n

def offset (test : Bool) (v : ℝ) := if test then 0 else √v

def total (rd : ℝ → ℝ) (test : Bool) (n j : ℕ) (x : Past) :=
  ∑ i ∈ range j, let v := state rd i x / x.1 i
    loss rd v (offset test v) (scale test n (x.1 i)) (x.2 i)

theorem total_true (rd : ℝ → ℝ) (n j : ℕ) (x : Past) :
    total rd true n j x = state rd j x := by
  induction j with
  | zero => simp [total,state]
  | succ j ih =>
    unfold total at *
    rw [sum_range_succ,ih,state]
    rfl

theorem state_nonneg (rd : ℝ → ℝ) (j : ℕ) (x : Past) : 0 ≤ state rd j x := by
  induction j with
  | zero => simp [state]
  | succ j ih =>
    rw [state]
    exact add_nonneg ih (by unfold loss; positivity)

theorem state_meas {rd : ℝ → ℝ} (hr : Measurable rd) (j : ℕ) :
    Measurable (state rd j) := by
  induction j with
  | zero => simp [state]
  | succ j ih =>
    simp only [state,loss]
    fun_prop

theorem past_state (rd : ℝ → ℝ) {j i : ℕ} (hi : i ≤ j) (x : Past) :
    state rd i (before j x) = state rd i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,state,ih (by omega)]
    simp [before,show i < j by omega]

structure Limits where
  V : ℝ
  C : ℝ
  hv : 0 ≤ V
  hc : 1 ≤ C

def variance (l : Limits) (rd : ℝ → ℝ) (i : ℕ) (x : Past) :=
  min l.V (state rd i x / x.1 i)

def weight (l : Limits) (test : Bool) (n i : ℕ) (x : Past) :=
  min l.C (max 0 (scale test n (x.1 i)))

def deviation (l : Limits) (rd : ℝ → ℝ) (test : Bool) (n j : ℕ) (x : Past) :=
  ∑ i ∈ range j, let v := variance l rd i x
    noise rd v (offset test v) (weight l test n i x) (x.2 i)

variable {rd : ℝ → ℝ} {B : ℝ} (l : Limits) (test : Bool) (n : ℕ)

theorem past_deviation (rd : ℝ → ℝ) {j i : ℕ} (hi : i ≤ j) (x : Past) :
    deviation l rd test n i (before j x) = deviation l rd test n i x := by
  refine sum_congr rfl fun k hk => ?_
  have h := (mem_range.mp hk).trans_le hi
  simp only [variance,past_state rd h.le,weight]
  simp [before,h]

theorem concentration (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B)
    {μ : Measure Past} [IsProbabilityMeasure μ] {p : ℕ} (hμ : fresh μ p)
    {a : ℝ} (ha : 0 < a) :
    μ.real {x | ∃ j ≤ p, a < |deviation l rd test n j x|} ≤
      p*(∫ z, envelope B l.V l.C z ^ 2 ∂law)/a^2 := by
  have hv (j) : Measurable (variance l rd j) := by
    unfold variance
    have := state_meas hr j
    fun_prop
  have ht (j) : Measurable (fun x => offset test (variance l rd j x)) := by
    cases test <;> simp [offset]; fun_prop
  have hc (j) : Measurable (weight l test n j) := by
    unfold weight scale
    cases test <;> simp; fun_prop
  refine Innovation.maximal hr hb hμ _ _ _ hv ht hc ?_ ?_ _ ?_
    (fun _ _ h => past_deviation l test n rd h) (by simp [deviation]) ?_ ha
  · intro j x
    cases test
    · change √(variance l rd j x)^2 ≤ _
      rcases le_total 0 (variance l rd j x) with h|h
      · rw [sq_sqrt h]; exact min_le_left _ _
      · rw [Real.sqrt_eq_zero_of_nonpos h,zero_pow (by decide : 2 ≠ 0)]; exact l.hv
    · simpa [offset] using l.hv
  · intro j x
    unfold weight
    rw [abs_of_nonneg (le_min (zero_le_one.trans l.hc) (le_max_left _ _))]
    exact min_le_left _ _
  · intro j
    unfold deviation
    refine Finset.measurable_sum _ fun i _ => ?_
    have h := (noise_meas hr).comp (show Measurable (fun x : Past =>
      ((variance l rd i x,offset test (variance l rd i x),weight l test n i x),x.2 i))
      from ((hv i).prodMk ((ht i).prodMk (hc i))).prodMk (by fun_prop))
    exact h
  · intro j _ x
    unfold deviation
    rw [sum_range_succ]
    simp only [variance,past_state rd le_rfl,weight]
    rfl

def field (rd : ℝ → ℝ) (test : Bool) (n p : ℕ) (x : Past) (i : ℕ) (u : ℝ) :=
  scale test n (x.1 i) * mean rd test (u/(x.1 i/p))

theorem residual {p j : ℕ} (hp : 0 < p) (x : Past)
    (hv : ∀ i < j, state rd i x / x.1 i ≤ l.V)
    (hc : ∀ i < j, scale test n (x.1 i) ∈ Set.Icc 0 l.C) :
    total rd test n j x / p -
      ScalarPath.drift p j (field rd test n p x) (fun i => state rd i x / p) =
      deviation l rd test n j x / p := by
  unfold ScalarPath.drift total deviation
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := hc i (mem_range.mp hi)
  have ht (v c : ℝ) : (∫ z, loss rd v (offset test v) c z ∂law) = c*mean rd test v := by
    unfold mean loss offset
    simp only [one_mul,integral_const_mul]
  simp only [variance,min_eq_right (hv i (mem_range.mp hi)),weight,max_eq_right h.1,
    min_eq_right h.2,noise,centre,ht,field,div_div_div_cancel_right₀ (by positivity : (p:ℝ) ≠ 0)]

theorem path_bound (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B)
    {p : ℕ} (hp : 0 < p) (x : Past) {M δ : ℝ} (hm : 1+cap B+δ < M)
    (hv : ∀ i < p, state rd i x / p ≤ M → state rd i x / x.1 i ≤ l.V)
    (hd : ∀ j ≤ p, |deviation l rd true n j x| ≤ p*δ) :
    ∀ j ≤ p, state rd j x / p ≤ M := by
  refine ScalarPath.no_stop hp (field rd true n p x) _
    ((bounded hr hb 0).1.trans (bounded hr hb 0).2) hm (fun i _ _ => ?_) ?_
  · simp only [field,scale,ite_true,one_mul]
    exact (bounded hr hb _).2
  · intro j hj ha
    have he := residual (rd:=rd) l true n hp x (j:=j)
      (fun i hi => hv i (hi.trans_le hj) (ha i hi)) (fun _ _ => ⟨zero_le_one,l.hc⟩)
    rw [total_true] at he
    rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ)<p),div_le_iff₀ (by positivity),mul_comm]
    exact hd j hj
end
end GaussianComparison.Quant.ClipProcess
