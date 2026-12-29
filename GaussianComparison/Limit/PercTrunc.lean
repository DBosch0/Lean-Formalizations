import GaussianComparison.Limit.Perceptron
import GaussianComparison.Limit.CubeLM

/-! Removing a cap on the squared positive part. Rows are independent standard
Gaussian vectors. The coefficients of each sign vector include the factor 1/√p. -/
open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
noncomputable section
namespace GaussianComparison.Limit.Perc

abbrev Sign (p : ℕ) := Fin p → Bool
abbrev Row (p : ℕ) := Fin p → ℝ
abbrev rows (n p : ℕ) := Measure.pi fun _ : Fin n => gaussV (E := Fin p) 1

variable {n p : ℕ}

def field (σ : Sign p) (x : Row p) : ℝ :=
  ∑ j, ((if σ j then 1 else -1 : ℝ) / √p) * x j

lemma normal (hp : 0 < p) (σ : Sign p) :
    MeasurePreserving (field σ) (gaussV 1) N01 := by
  let T : Matrix Unit (Fin p) ℝ := Matrix.of fun _ j =>
    (if σ j then 1 else -1 : ℝ) / √p
  have hT : T * Tᵀ = 1 := by
    ext i j
    have h : ∀ k, T i k * T j k = (1 : ℝ) / p := by
      intro k
      simp only [T, of_apply, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg p)]
      split <;> norm_num
    simp [Matrix.mul_apply, h, Subsingleton.elim i j, hp.ne']
  have hm : MeasurePreserving (fun x => T *ᵥ x) (gaussV 1) (gaussV 1) :=
    ⟨by apply Measurable.of_eval; intro i; simp only [mulVec, dotProduct]; fun_prop, gaussV_map_lin T hT⟩
  exact (measurePreserving_eval (fun _ : Unit => N01) ()).comp hm

def loss (z : ℝ) := (max z 0)^2
def tail (M : ℕ) := ∫ z, max (loss z - M) 0 ∂N01

lemma sqInt : Integrable (fun z : ℝ => z^2) N01 := by
  simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq

private lemma loss_le (z : ℝ) : loss z ≤ z^2 := by
  unfold loss
  rcases le_total z 0 with h|h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]

private lemma tail_le (M : ℕ) (z : ℝ) : ‖max (loss z - M) 0‖ ≤ z^2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ (Nat.cast_nonneg M)).trans (loss_le z)) (sq_nonneg z)

theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := N01)
    (F := fun (M : ℕ) z => max (loss z - M) 0) (f := fun _ => (0 : ℝ))
    (fun z => z ^ 2) (fun M => by unfold loss; fun_prop) sqInt
    (fun M => Eventually.of_forall (tail_le M)) (Eventually.of_forall fun z => by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (loss z))] with M hM
      exact (max_eq_right (sub_nonpos.mpr hM)).symm)
  change Tendsto (fun M => tail M) _ _
  simpa [tail] using h

def cost (M k : ℕ) (x : Fin n → Row p) (σ : Sign p) : ℝ :=
  ∑ i, if i.val < k then loss (field σ (x i)) else min (loss (field σ (x i))) M

def ground (M k : ℕ) (x : Fin n → Row p) : ℝ :=
  univ.inf' univ_nonempty (cost M k x)

lemma bounds (M k : ℕ) (x : Fin n → Row p) (σ : Sign p) :
    0 ≤ ground M k x ∧ ground M k x ≤ ∑ i, (field σ (x i))^2 := by
  constructor
  · apply le_inf'
    intro τ _
    apply sum_nonneg
    intro i _
    split
    · exact sq_nonneg _
    · exact le_min (sq_nonneg _) (Nat.cast_nonneg _)
  · refine (inf'_le _ (mem_univ σ)).trans (sum_le_sum fun i _ => ?_)
    split
    · exact loss_le _
    · exact (min_le_left _ _).trans (loss_le _)

set_option maxHeartbeats 800000 in
lemma gInt (hp : 0 < p) (M k : ℕ) :
    Integrable (ground M k) (rows n p) := by
  let σ : Sign p := fun _ => true
  have h : Integrable (fun x : Fin n → Row p => ∑ i, (field σ (x i))^2) (rows n p) :=
    integrable_finsetSum _ fun i _ => ((normal hp σ).comp
      (measurePreserving_eval (fun _ : Fin n => gaussV (E := Fin p) 1) i)).integrable_comp_of_integrable sqInt
  have hc : Continuous (ground M k : (Fin n → Row p) → ℝ) := by
    apply Continuous.finset_inf'_apply (f := fun τ x => cost M k x τ)
    intro τ _
    unfold cost
    apply continuous_finsetSum
    intro i _
    by_cases hi : i.val < k <;> simp only [hi, ite_false, ite_true] <;> unfold loss field <;> fun_prop
  refine h.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bounds M k x σ).1]
  exact (bounds M k x σ).2


private def ins (i : Fin (n+1)) (y : Fin n → Row p) (x : Row p) : Fin (n+1) → Row p :=
  i.insertNth (α := fun _ => Row p) x y

private lemma stepPoint (M : ℕ) (i : Fin (n+1)) (y : Fin n → Row p) :
    ∃ σ : Sign p, ∀ x, ground M (i.val+1) (ins i y x) - ground M i.val (ins i y x)
      ≤ max (loss (field σ x) - M) 0 := by
  let D := fun σ : Sign p => ∑ j : Fin n, if (i.succAbove j).val < i.val then
    loss (field σ (y j)) else min (loss (field σ (y j))) M
  obtain ⟨σ, _, hσ⟩ := exists_min_image univ D univ_nonempty
  refine ⟨σ, fun x => ?_⟩
  have hc (τ : Sign p) (k : ℕ) (hk : k = i.val ∨ k = i.val+1) :
      cost M k (ins i y x) τ =
      (if i.val < k then loss (field τ x) else min (loss (field τ x)) M) + D τ := by
    rw [cost, Fin.sum_univ_succAbove _ i]
    simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    congr 1
    apply sum_congr rfl
    intro j _
    have hn := Fin.succAbove_ne i j
    have he : (i.succAbove j).val < k ↔ (i.succAbove j).val < i.val := by omega
    simp only [he]
  obtain ⟨τ, _, ht⟩ := exists_mem_eq_inf' univ_nonempty (cost M i.val (ins i y x))
  have h (u : Sign p) := inf'_le (cost M (i.val+1) (ins i y x)) (mem_univ u)
  unfold ground
  rw [ht, hc τ _ (.inl rfl), ite_eq_right (lt_irrefl _)]
  by_cases hz : loss (field τ x) ≤ M
  · rw [min_eq_left hz]
    have hu := h τ
    rw [hc τ _ (.inr rfl), ite_eq_left (Nat.lt_succ_self _)] at hu
    exact (sub_nonpos.mpr hu).trans (le_max_right _ _)
  · rw [min_eq_right (le_of_not_ge hz)]
    have hu := h σ
    rw [hc σ _ (.inr rfl), ite_eq_left (Nat.lt_succ_self _)] at hu
    exact le_trans (by linarith [hσ τ (mem_univ τ)] :
      _ ≤ loss (field σ x) - M) (le_max_left _ _)

set_option maxHeartbeats 1500000 in
private lemma step (hp : 0 < p) (M : ℕ) (i : Fin (n+1)) :
    (∫ x, ground M (i.val+1) x ∂rows (n+1) p) - (∫ x, ground M i.val x ∂rows (n+1) p)
      ≤ tail M := by
  let F := fun x : Fin (n+1) → Row p => ground M (i.val+1) x - ground M i.val x
  have hf : Integrable F (rows (n+1) p) := (gInt hp _ _).sub (gInt hp _ _)
  let μ := gaussV (E := Fin p) 1
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm
  let H := fun w : Row p × (Fin n → Row p) => F (ins i w.2 w.1)
  have hh : Integrable H (μ.prod (rows n p)) := he.integrable_comp_of_integrable hf
  rw [← integral_sub (gInt hp _ _) (gInt hp _ _)]
  change (∫ x, F x ∂rows (n+1) p) ≤ _
  rw [← he.integral_comp' F]
  change (∫ w, H w ∂μ.prod (rows n p)) ≤ _
  rw [integral_prod_symm H hh]
  suffices (∫ y, ∫ x, H (x,y) ∂μ ∂rows n p) ≤ ∫ _y, tail M ∂rows n p by simpa using this
  apply integral_mono_ae hh.integral_prod_right (integrable_const _)
  filter_upwards [hh.prod_left_ae] with y hy
  obtain ⟨σ,hσ⟩ := stepPoint M i y
  let f := fun z => max (loss z - M) 0
  have hi : Integrable f N01 := sqInt.mono' (by unfold f loss; fun_prop)
    (Eventually.of_forall (tail_le M))
  have hmp := normal hp σ
  calc
    _ ≤ ∫ x, f (field σ x) ∂μ := integral_mono hy (hmp.integrable_comp_of_integrable hi) hσ
    _ = tail M := by
      change _ = ∫ z, f z ∂N01
      exact (integral_map hmp.measurable.aemeasurable
        (f := f) (by unfold f loss; fun_prop)).symm.trans (by rw [hmp.map_eq])


def energy (M : ℕ) (x : Fin n → Row p) := ground M 0 x / n
def full (x : Fin n → Row p) := ground 0 n x / n

private lemma full_eq (M : ℕ) (x : Fin n → Row p) : ground 0 n x = ground M n x := by
  unfold ground
  congr 1
  funext σ
  simp [cost]

private lemma diff (M : ℕ) (x : Fin n → Row p) : energy M x ≤ full x := by
  unfold energy full
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  obtain ⟨τ, _, ht⟩ := exists_mem_eq_inf' univ_nonempty (cost 0 n x)
  unfold ground
  rw [ht]
  refine (inf'_le _ (mem_univ τ)).trans (sum_le_sum fun i _ => ?_)
  simpa only [i.isLt, ite_true, Nat.not_lt_zero, ite_false] using
    (min_le_left (loss (field τ (x i))) (M : ℝ))

theorem truncation (hp : 0 < p) (hn : 0 < n) (M : ℕ) :
    (∫ x, |full x - energy M x| ∂rows n p) ≤ tail M := by
  cases n with
  | zero => omega
  | succ n =>
    let a := fun k => ∫ x, ground M k x ∂rows (n+1) p
    have h (k : ℕ) (hk : k ≤ n+1) : a k - a 0 ≤ k * tail M := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hs : a (k+1) - a k ≤ tail M := step hp M ⟨k,hk⟩
        push_cast
        linarith [ih (by omega)]
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (diff M _)), full, energy, full_eq M, ← sub_div]
    rw [integral_div, integral_sub (gInt hp _ _) (gInt hp _ _), div_le_iff₀ (by positivity)]
    simpa [a,mul_comm] using h (n+1) le_rfl

