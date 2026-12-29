/- Paper III, Proposition 10.15. Marking one of the actual i.i.d. codewords.
The number of competitors is m, so the total code size is m+1. -/
import GaussianComparison.Limit.ReplicaLimit
import GaussianComparison.Limit.HierId
import GaussianComparison.Limit.RemClassQ

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank

variable {n p m : ℕ}

def boltz (β : ℝ) (X : Mat n p) (R : Mat p 1) :=
  exp (-β * √(n:ℝ) * √(sqn (X * R)))

def part (β : ℝ) (X : Mat n p) (C : Fin m → Mat p 1) := ∑ i, boltz β X (C i)

def prob (β : ℝ) (X : Mat n p) (C : Fin m → Mat p 1) (i : Fin m) :=
  boltz β X (C i) / part β X C

def mix (m : ℕ) (β : ℝ) (X : Mat n p) (k : ℕ) (q : ℝ) :=
  ∫ C, weight (β*n) (part β X C) (√q) ^ k ∂codeMeas p m

local instance code_prob (p m : ℕ) : IsProbabilityMeasure (codeMeas p m) := by
  have := isProbabilityMeasure_shellUnif p
  unfold codeMeas; infer_instance

theorem boltz_meas (β : ℝ) : Measurable (fun x : Mat n p × Mat p 1 => boltz β x.1 x.2) := by
  simp only [boltz,sqn,frob,Matrix.mul_apply]
  fun_prop

theorem part_meas (β : ℝ) (X : Mat n p) :
    Measurable (part (m := m) β X) := by
  unfold part
  simp only [boltz,sqn,frob,Matrix.mul_apply]
  fun_prop

theorem part_nn (β : ℝ) (X : Mat n p) (C : Fin m → Mat p 1) : 0 ≤ part β X C :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem prob_sum (β : ℝ) (X : Mat n p) (C : Fin m → Mat p 1) [NeZero m] :
    ∑ i, prob β X C i = 1 := by
  unfold prob part
  rw [← sum_div]
  exact div_self (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne'

theorem prob_unit (β : ℝ) (X : Mat n p) (C : Fin m → Mat p 1) (i : Fin m) :
    prob β X C i ∈ Icc (0:ℝ) 1 := by
  have : NeZero m := ⟨by have := i.isLt; omega⟩
  have hp (j : Fin m) : 0 ≤ prob β X C j := div_nonneg (exp_pos _).le (part_nn ..)
  exact ⟨hp i,(single_le_sum (fun j _ => hp j) (mem_univ i)).trans (prob_sum β X C).le⟩

private theorem w_box (β : ℝ) (X : Mat n p) (C : Fin m → Mat p 1) (q : ℝ) (k : ℕ) :
    weight (β*n) (part β X C) (√q) ^ k ∈ Icc (0:ℝ) 1 := by
  have := part_nn β X C
  have h : 0 ≤ weight (β*n) (part β X C) (√q) := by unfold weight; positivity
  have hw : weight (β*n) (part β X C) (√q) ≤ 1 := by
    unfold weight; exact div_le_self zero_le_one (by simp; positivity)
  exact ⟨pow_nonneg h _,pow_le_one₀ h hw⟩

private theorem w_int (β : ℝ) (X : Mat n p) (k : ℕ) (q : ℝ) :
    Integrable (fun C => weight (β*n) (part β X C) (√q) ^ k) (codeMeas p m) := by
  have := part_meas (m := m) β X
  refine (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold weight; fun_prop) (ae_of_all _ fun C => ?_)
  rw [norm_eq_abs,abs_of_nonneg (w_box β X C q k).1]
  exact (w_box ..).2

theorem mix_properties (m : ℕ) {β : ℝ} (hb : 0 ≤ β) (X : Mat n p) (k : ℕ) :
    Continuous (mix m β X k) ∧ Antitone (mix m β X k) ∧
    ∀ q, mix m β X k q ∈ Icc (0:ℝ) 1 := by
  refine ⟨continuous_of_dominated (fun x => (w_int ..).aestronglyMeasurable) ?_
    (integrable_const (1:ℝ)) ?_,?_,?_⟩
  · intro x
    filter_upwards with C
    rw [norm_eq_abs,abs_of_nonneg (w_box β X C x k).1]; exact (w_box ..).2
  · filter_upwards with C
    have := part_nn β X C
    unfold weight
    have hz : ∀ x : ℝ, 1 + part β X C * exp (β*n*√x) ≠ 0 := fun x => by positivity
    exact (continuous_const.div (by fun_prop) hz).pow _
  · intro a b hab
    refine integral_mono (w_int ..) (w_int ..) fun C => ?_
    have := part_nn β X C
    apply pow_le_pow_left₀ (by unfold weight; positivity)
    unfold weight
    gcongr
  · intro q
    refine ⟨integral_nonneg (fun C => (w_box ..).1),?_⟩
    simpa [mix] using integral_mono (w_int (m := m) β X k q) (integrable_const (1:ℝ))
      (fun C => (w_box β X C q k).2)

def value (X : Mat n p) (R : Mat p 1) := sqn (X * R) / n

theorem value_meas (X : Mat n p) : Measurable (value X) := by
  unfold value; simp only [sqn,frob,Matrix.mul_apply]; fun_prop

private theorem prob_mark (hn : 0 < n) (β : ℝ) (X : Mat n p) (C : Fin (m+1) → Mat p 1)
    (i : Fin (m+1)) :
    prob β X C i = weight (β*n) (part β X (fun j => C (i.succAbove j))) (√(value X (C i))) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h0 : 0 ≤ sqn (X * C i) := by
    unfold sqn frob; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  have hx : β*n * √(value X (C i)) = -(-β * √(n:ℝ) * √(sqn (X * C i))) := by
    rw [value, Real.sqrt_div h0]
    have h := Real.sq_sqrt hn'.le
    field_simp
    ring_nf
    simp [h]; ring
  rw [prob,weight,hx,Real.exp_neg]
  unfold part
  rw [Fin.sum_univ_succAbove _ i]
  unfold boltz
  field_simp

set_option maxHeartbeats 850000 in
theorem marked_code (hn : 0 < n) (β : ℝ) (X : Mat n p) (m k : ℕ)
    {F : Mat p 1 → ℝ} (hf : Measurable F) {A : ℝ} (hA : ∀ R, |F R| ≤ A) :
    (∫ C, ∑ i, prob β X C i ^ k * F (C i) ∂codeMeas p (m+1)) =
      ((m:ℝ)+1) * ∫ R, mix m β X k (value X R) * F R ∂shellUnif p := by
  have := isProbabilityMeasure_shellUnif p
  let G := fun z : Mat p 1 × (Fin m → Mat p 1) =>
    weight (β*n) (part β X z.2) (√(value X z.1)) ^ k * F z.1
  have hm : Measurable G := by
    have h1 : Measurable (fun z : Mat p 1 × (Fin m → Mat p 1) => part β X z.2) := (part_meas β X).comp measurable_snd
    have h2 : Measurable (fun z : Mat p 1 × (Fin m → Mat p 1) => value X z.1) := (value_meas X).comp measurable_fst
    unfold G weight
    fun_prop
  have hi : Integrable G ((shellUnif p).prod (codeMeas p m)) := by
    refine (integrable_const A).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    unfold G
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (w_box ..).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w_box ..).2).trans (hA z.1)
  let e := fun i : Fin (m+1) => MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Mat p 1) i
  have mp (i : Fin (m+1)) : MeasurePreserving (e i) (codeMeas p (m+1))
      ((shellUnif p).prod (codeMeas p m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => shellUnif p) i
  have h : ∀ C i, prob β X C i ^ k * F (C i) = G (e i C) :=
    fun C i => by rw [prob_mark hn]; rfl
  simp_rw [h]
  have hgi (i : Fin (m+1)) : Integrable (fun C => G (e i C)) (codeMeas p (m+1)) := (mp i).integrable_comp_of_integrable hi
  rw [integral_finsetSum _ (fun i _ => hgi i)]
  simp_rw [fun i => (mp i).integral_comp' G]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,integral_prod G hi]
  push_cast
  congr 1
  exact integral_congr_ae (ae_of_all _ fun R => integral_mul_const (μ := codeMeas p m) (F R)
    (fun C => weight (β*n) (part β X C) (√(value X R)) ^ k))

theorem orig_collision {γ β : ℝ} (hn : 0 < n) (hM : Mcode γ p = m+1) :
    (orig0 γ β n p fun _ _ i j => if i = j then 1 else 0) =
    ∫ X, ((m:ℝ)+1) * ∫ R, mix m β X 2 (value X R) ∂shellUnif p ∂Xlaw n p := by
  unfold orig0
  rw [hM]
  change (∫ C, ∫ X, ∑ i, ∑ j, prob β X C i * prob β X C j *
    (if i = j then 1 else 0) ∂Xlaw n p ∂codeMeas p (m+1)) = _
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,↓reduceIte,← pow_two]
  let g := fun (C : Fin (m+1) → Mat p 1) (X : Mat n p) => ∑ i, prob β X C i ^ 2
  have hi : Integrable (Function.uncurry g) ((codeMeas p (m+1)).prod (Xlaw n p)) := by
    have hm (i : Fin (m+1)) : Measurable (fun z : (Fin (m+1) → Mat p 1) × Mat n p =>
        boltz β z.2 (z.1 i)) :=
      by simp only [boltz,sqn,frob,Matrix.mul_apply]; fun_prop
    unfold Function.uncurry g
    refine integrable_finsetSum _ fun i _ =>
      (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((hm i).div (Finset.measurable_sum _ fun j _ => hm j)).pow_const 2).aestronglyMeasurable
    · rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (prob_unit ..).1 (prob_unit ..).2
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simpa only [mul_one,g] using marked_code hn β X m 2 (F := fun _ => 1) measurable_const
    (A := 1) (fun _ => by simp)

theorem shell_to_ray (hn : 0 < n) (X : Mat n (p+1)) (i : Fin (p+1))
    {α : ℝ} (ha : 0 < α) (hsize : α * (↑(p+1 : ℕ):ℝ) = n)
    {F : ℝ → ℝ} (hf : Measurable F) :
    (∫ R, F (value X R) ∂shellUnif (p+1)) =
      ∫ y, F (ray i (dW α X i) (fun j => dW α X (i.succAbove j)) y) ∂gaussPi (p+1) := by
  have hp := Nat.succ_pos p
  have he (R : Mat (p+1) 1) : value X R = quadF (Wprime α X) ((√(↑(p+1 : ℕ):ℝ))⁻¹ • R) := by
    rw [value, sqn_mul_eq_quadF ha.ne' hp,hsize,mul_div_cancel_left₀ _ (by positivity)]
  have hQ := (continuous_quadF (Wprime α X)).measurable
  simp_rw [he]
  have hF : Measurable (fun u => F (quadF (Wprime α X) u)) := hf.comp hQ
  rw [← integral_map (measurable_smul_mat _).aemeasurable hF.aestronglyMeasurable]
  change (∫ u, F (quadF (Wprime α X) u) ∂unitUnif (p+1)) = _
  conv_lhs => rw [← unitUnif_map_orth (Oev_orth X)]
  rw [integral_map (measurable_mul_mat _).aemeasurable hF.aestronglyMeasurable]
  let V := fun u : Mat (p+1) 1 => fun k => u k 0
  have hv : Measurable V := measurable_pi_iff.mpr fun k => measurable_mat_entry _ _
  have := isProbabilityMeasure_shellUnif (p+1)
  have : IsProbabilityMeasure (unitUnif (p+1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_smul_mat _).aemeasurable).mpr inferInstance
  have hm : (unitUnif (p+1)).map V = (gaussPi (p+1)).map nrm := by
    ext A hA
    rw [Measure.map_apply hv hA, Measure.map_apply measurable_nrm hA]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (unitUnif_real_eq_gauss hp hA)
  let H := fun v : Fin (p+1) → ℝ => F (∑ k, dW α X k * v k ^ 2)
  have hh : Measurable H := hf.comp (by fun_prop)
  simp_rw [quadF_Oev]
  change (∫ u, H (V u) ∂unitUnif (p+1)) = _
  rw [← integral_map hv.aemeasurable hh.aestronglyMeasurable, hm,
    integral_map measurable_nrm.aemeasurable hh.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  simp only [H,nrm_sq,ray,dfull_dW,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem orig_spectral {γ β α : ℝ} (hb : 0 ≤ β) (hn : 0 < n) (ha : 0 < α)
    (hsize : α * (↑(p+1 : ℕ):ℝ) = n) (hM : Mcode γ (p+1) = m+1) (o : Mat n (p+1) → Fin (p+1)) :
    (orig0 γ β n (p+1) fun _ _ i j => if i = j then 1 else 0) =
    ∫ X, ((m:ℝ)+1) * ∫ y, mix m β X 2
      (ray (o X) (dW α X (o X)) (fun j => dW α X ((o X).succAbove j)) y)
        ∂gaussPi (p+1) ∂Xlaw n (p+1) := by
  rw [orig_collision hn hM]
  apply integral_congr_ae
  filter_upwards with X
  rw [shell_to_ray hn X (o X) ha hsize (mix_properties m hb X 2).1.measurable]

theorem mix_normalised (m : ℕ) {β α : ℝ} (hb : 0 ≤ β) (hn : 0 < n) (ha : 0 < α)
    (hsize : α * (↑(p+1 : ℕ):ℝ) = n) (X : Mat n (p+1)) (o : Fin (p+1)) :
    ((m:ℝ)+1) * (∫ y, mix m β X 1
      (ray o (dW α X o) (fun j => dW α X (o.succAbove j)) y) ∂gaussPi (p+1)) = 1 := by
  rw [← shell_to_ray hn X o ha hsize (mix_properties m hb X 1).1.measurable]
  have h := marked_code hn β X m 1 (F := fun _ => 1) measurable_const (A := 1) (fun _ => by simp)
  simpa only [pow_one,mul_one,prob_sum,integral_const,probReal_univ,one_smul] using h.symm

end GaussianComparison.Limit.Replica
