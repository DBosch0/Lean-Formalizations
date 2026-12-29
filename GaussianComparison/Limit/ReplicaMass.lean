/- The first and second exceptional sums over the i.i.d. code. -/
import GaussianComparison.Limit.ReplicaFree
import GaussianComparison.Limit.ReplicaOff
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
attribute [local instance] code_prob
variable {p m : ℕ}

def boostedWeight (r γ η : ℝ) (d e : Fin p → ℝ) (R : Mat p 1) :=
  exp (-(p*(γ + peakRate r + 2*η))) * boosted r d e R

def totalOne (W : Mat p 1 → ℝ) (C : Code p m) := ∑ i, W (C i)
def totalTwo (V : Mat p 1 × Mat p 1 → ℝ) (C : Code p m) :=
  ∑ i, ∑ j, omitDiag i j (V (C i,C j))

private theorem pull_bound {E D : Type} [MeasurableSpace E] [MeasurableSpace D]
    {μ : Measure E} {ν : Measure D} {f : E → D} (h : MeasurePreserving f μ ν)
    {g : D → ℝ} (hi : Integrable g ν) {a : ℝ} (ha : ∫ x, g x ∂ν ≤ a) :
    Integrable (fun x => g (f x)) μ ∧ ∫ x, g (f x) ∂μ ≤ a := by
  refine ⟨h.integrable_comp_of_integrable hi,?_⟩
  rw [← h.map_eq] at hi ha
  rw [integral_map h.measurable.aemeasurable hi.aestronglyMeasurable] at ha
  exact ha

private theorem markov_one {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {f : E → ℝ} (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    μ.real {x | 1 < f x} ≤ ∫ x, f x ∂μ := by
  have h := hi.measure_le_integral (ae_of_all _ hn) (s := {x | 1 < f x})
    (fun x hx => le_of_lt hx)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg hn))

theorem code_one (m : ℕ) {W : Mat p 1 → ℝ} (hi : Integrable W (shellUnif p))
    (hn : ∀ R, 0 ≤ W R) {a : ℝ} (ha : ∫ R, W R ∂shellUnif p ≤ a) :
    (codeMeas p m).real {C | 1 < totalOne W C} ≤ m*a := by
  have := isProbabilityMeasure_shellUnif p
  have ht (i : Fin m) := pull_bound (measurePreserving_eval (fun _ : Fin m => shellUnif p) i) hi ha
  refine (markov_one _ (f := totalOne W) (integrable_finsetSum _ (fun i _ => (ht i).1))
    (fun C => sum_nonneg fun _ _ => hn _)).trans ?_
  unfold totalOne
  rw [integral_finsetSum _ (fun i _ => (ht i).1)]
  exact (sum_le_sum (fun i _ => (ht i).2)).trans_eq (by simp)

theorem code_two (m : ℕ) {V : Mat p 1 × Mat p 1 → ℝ}
    (hi : Integrable V ((shellUnif p).prod (shellUnif p))) (hn : ∀ x, 0 ≤ V x)
    {a : ℝ} (ha : ∫ x, V x ∂(shellUnif p).prod (shellUnif p) ≤ a) :
    (codeMeas p m).real {C | 1 < totalTwo V C} ≤ (m:ℝ)^2*a := by
  have := isProbabilityMeasure_shellUnif p
  have ht (i j : Fin m) :
      Integrable (fun C => omitDiag i j (V (C i,C j))) (codeMeas p m) ∧
      (∫ C, omitDiag i j (V (C i,C j)) ∂codeMeas p m) ≤ a := by
    by_cases h : i = j
    · simp [omitDiag,h,(integral_nonneg hn).trans ha]
    simp only [omitDiag,ite_eq_right h]
    exact pull_bound (f := fun C : Code p m => (C i,C j))
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),codeMeas_map_pair h⟩ hi ha
  have hh (i) := integrable_finsetSum univ (fun j _ => (ht i j).1)
  refine (markov_one _ (f := totalTwo V) (integrable_finsetSum _ (fun i _ => hh i))
    (fun C => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)).trans ?_
  · unfold omitDiag; split; exact le_rfl; exact hn _
  unfold totalTwo
  rw [integral_finsetSum _ (fun i _ => hh i)]
  refine (sum_le_sum (g := fun _ => (m:ℝ)*a) ?_).trans_eq (by simp [pow_two,mul_assoc])
  intro i _
  rw [integral_finsetSum _ (fun j _ => (ht i j).1)]
  exact (sum_le_sum (fun j _ => (ht i j).2)).trans_eq (by simp)

private theorem double_moment {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {W : E → ℝ} {Y : E × E → ℝ} (hi : Integrable W μ) (hn : ∀ x, 0 ≤ W x)
    (hy : Measurable Y) (hp : ∀ x, 0 ≤ Y x)
    {a : ℝ} (ha : ∫ x, W x ∂μ ≤ a)
    (h : ∀ x, Integrable (fun y => Y (x,y)) μ ∧ ∫ y, Y (x,y) ∂μ ≤ a) :
    Integrable (fun z => W z.1 * Y z) (μ.prod μ) ∧
    ∫ z, W z.1 * Y z ∂μ.prod μ ≤ a^2 := by
  have hh (x) : (∫ y, W x * Y (x,y) ∂μ) ≤ a * W x := by
    rw [integral_const_mul,mul_comm a]
    exact mul_le_mul_of_nonneg_left (h x).2 (hn x)
  have ht : Integrable (fun z => W z.1 * Y z) (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun z => W z.1 * Y z) (μ.prod μ) := (hi.comp_fst (ν := μ)).aestronglyMeasurable.mul hy.aestronglyMeasurable
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun x => (h x).1.const_mul (W x),?_⟩
    refine (hi.const_mul a).mono' hm.norm.integral_prod_right' ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (hp _))]
    rw [abs_of_nonneg (integral_nonneg (fun _ => mul_nonneg (hn _) (hp _)))]
    exact hh x
  refine ⟨ht,?_⟩
  rw [integral_prod _ ht,pow_two]
  exact (integral_mono ht.integral_prod_left (hi.const_mul a) hh).trans (by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ha ((integral_nonneg hn).trans ha))

private theorem weight_meas (r γ η : ℝ) (d : Fin p → ℝ) {u : Mat p 1 → Fin p → ℝ} (hu : Measurable u) :
    Measurable (fun z : Mat p 1 × Mat p 1 => boostedWeight r γ η d (u z.1) z.2) := by
  have h1 : Measurable (fun z : Mat p 1 × Mat p 1 => ip d z.2) := (measurable_ip d).comp (show Measurable (Prod.snd : Mat p 1 × Mat p 1 → Mat p 1) from measurable_snd)
  have h2 : Measurable (fun z : Mat p 1 × Mat p 1 => ip (u z.1) z.2) := measurable_ip2.comp ((hu.comp measurable_fst).prodMk measurable_snd)
  unfold boostedWeight boosted boost cosine
  fun_prop

private theorem weighted_pair (W : Mat p 1 → ℝ) (Y : Mat p 1 × Mat p 1 → ℝ)
    (a t : ℝ) (hi : Integrable W (shellUnif p)) (hn : ∀ R, 0 ≤ W R)
    (hy : Measurable Y) (hp : ∀ R, 0 ≤ Y R)
    (hw : ∫ R, W R ∂shellUnif p ≤ a)
    (h : ∀ R, Integrable (fun S => Y (R,S)) (shellUnif p) ∧ ∫ S, Y (R,S) ∂shellUnif p ≤ a)
    (ha : 0 ≤ a) (ht : (m:ℝ)*a ≤ t) :
    (codeMeas p m).real {C | 1 < totalOne W C} ≤ t ∧
    (codeMeas p m).real {C | 1 < totalTwo (fun z => W z.1 * Y z) C} ≤ t^2 := by
  have := isProbabilityMeasure_shellUnif p
  have hv := double_moment hi hn hy hp hw h
  refine ⟨(code_one m hi hn hw).trans ht,
    (code_two m hv.1 (fun z => mul_nonneg (hn _) (hp z)) hv.2).trans ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ha) ht 2

private theorem scale_moment {r γ η : ℝ} {d f : Fin p → ℝ}
    (hi : Integrable (boosted r d f) (shellUnif p))
    (hb : ∫ R, boosted r d f R ∂shellUnif p ≤ exp (p*(peakRate r+η))) :
    Integrable (boostedWeight r γ η d f) (shellUnif p) ∧
    (∫ R, boostedWeight r γ η d f R ∂shellUnif p) ≤ exp (-(p*(γ+η))) := by
  unfold boostedWeight
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring

set_option maxHeartbeats 600000 in
theorem boosted_totals {r γ η : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hg : 0 ≤ γ) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ (d e : Fin p → ℝ) (u : Mat p 1 → Fin p → ℝ),
      ∑ i, d i ^ 2 = 1 → ∑ i, e i ^ 2 = 1 → ∑ i, d i * e i = 0 →
      Measurable u → (∀ R, ∑ i, u R i ^ 2 = 1) → (∀ R, ∑ i, d i * u R i = 0) →
      let W := boostedWeight r γ η d e
      let V := fun z : Mat p 1 × Mat p 1 => W z.1 * boostedWeight r γ η d (u z.1) z.2
      (codeMeas p (Mcode γ p)).real {C | 1 < totalOne W C} ≤ 2 * exp (-(p*η)) ∧
      (codeMeas p (Mcode γ p)).real {C | 1 < totalTwo V C} ≤ (2 * exp (-(p*η)))^2 := by
  filter_upwards [cap_moment hr hr' hη] with p h d e u hd he hde hu hu1 hu0
  intro W V
  have := isProbabilityMeasure_shellUnif p
  let a := exp (-(p*(γ+η)))
  have ht (f : Fin p → ℝ) (hf : ∑ i, f i ^ 2 = 1) (hdf : ∑ i, d i * f i = 0) :
      Integrable (boostedWeight r γ η d f) (shellUnif p) ∧
      (∫ R, boostedWeight r γ η d f R ∂shellUnif p) ≤ a := by
    obtain ⟨hi,hb⟩ := h d f hd hf hdf
    exact scale_moment hi hb
  have hn (f R) : 0 ≤ boostedWeight r γ η d f R := by unfold boostedWeight boosted; positivity
  have hm := weight_meas r γ η d hu
  have hW := ht e he hde
  have hl : (Mcode γ p:ℝ)*a ≤ 2 * exp (-(p*η)) := by
    refine (mul_le_mul_of_nonneg_right (Mcode_le γ hg p) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← exp_add]; congr 2; ring
  exact weighted_pair W _ a _ hW.1 (hn e) hm (fun z => hn (u z.1) z.2)
    hW.2 (fun R => ht (u R) (hu1 R) (hu0 R)) (exp_pos _).le hl
end GaussianComparison.Limit.Replica
