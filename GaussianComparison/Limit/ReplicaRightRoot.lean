/- Averaging the sampled index law over the code and the outer Gaussian root. -/
import GaussianComparison.Limit.ReplicaRoots
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
attribute [local instance] code_prob
variable {p m : ℕ}

theorem index_meas {Ω : Type} [MeasurableSpace Ω] {b : Ω → Fin m → ℝ}
    {u : Ω → Fin m → Fin p → ℝ} (hb : Measurable b) (hu : Measurable u)
    (β k : ℝ) (i : Fin m) : Measurable (fun x => indexProb (b x) (u x) β k i) := by
  have hf (i) : Measurable (fun z : Ω × (Fin p → ℝ) => field (b z.1) (u z.1) i z.2) := by
    unfold field dotProduct; fun_prop
  have hz : Measurable (fun z : Ω × (Fin p → ℝ) => Z (b z.1) (u z.1) β z.2) :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_const.mul (hf j)).exp
  unfold indexProb N
  apply Measurable.div <;> apply StronglyMeasurable.measurable <;>
    apply StronglyMeasurable.integral_prod_right
  · exact (((measurable_const.mul (hf i)).exp).mul (hz.pow_const _)).stronglyMeasurable
  · exact (hz.pow_const _).stronglyMeasurable

theorem repeats_meas {Ω : Type} [MeasurableSpace Ω] {C : Ω → Code p m} {w : Ω → Fin m → ℝ}
    (hc : Measurable C) (hw : Measurable w) (r ε : ℝ) :
    Measurable (fun x => repeatsOrFar r ε (C x) (w x)) := by
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  apply Measurable.ite
  · by_cases h : i = j
    · simp [h]
    simp only [h,false_or,gR0,frob]
    exact measurableSet_lt measurable_const (by fun_prop)
  · fun_prop
  · exact measurable_const

theorem right_meas (hp : 0 < p) (τ k b r ε : ℝ) :
    Measurable (fun z : ℝ × Code p m => rightError hp z.1 τ k b r ε z.2) := by
  apply repeats_meas measurable_snd
  refine measurable_pi_iff.mpr fun i => index_meas ?_ ?_ b k i
  · unfold rootField; fun_prop
  · unfold bulkField; fun_prop

theorem right_box [Nonempty (Fin m)] (hp : 0 < p) {k b : ℝ} (hk : 0 < k) (hb : k < b)
    (a τ r ε : ℝ) (C : Code p m) : rightError hp a τ k b r ε C ∈ Icc (0:ℝ) 1 := by
  let w := indexProb (rootField hp a C) (bulkField τ C) b k
  obtain ⟨hw,hs,_⟩ := probabilities (rootField hp a C) (bulkField τ C) hb (hk.trans hb)
  change repeatsOrFar r ε C w ∈ _
  have hs' : ∑ i, w i = 1 := hs
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split; exact mul_nonneg (hw i) (hw j); exact le_rfl
  · refine le_trans (b := ∑ i, ∑ j, w i * w j) (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ?_
    · split; exact le_rfl; exact mul_nonneg (hw i) (hw j)
    simp_rw [← mul_sum,hs',mul_one]
    exact hs'.le

def codeError (γ A B τ k b ε : ℝ) (p : ℕ) (s : ℝ) :=
  if hp : 0 < p then ∫ C, rightError hp (√A*s) τ k b (√B) ε C ∂codeMeas p (Mcode γ p)
  else 0

theorem code_meas (γ A B τ k b ε : ℝ) (hp : 0 < p) : Measurable (codeError γ A B τ k b ε p) := by
  unfold codeError
  simp only [dite_eq_left hp]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((right_meas hp τ k b (√B) ε).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)).stronglyMeasurable

theorem code_box (γ A B τ ε : ℝ) {k b : ℝ} (hk : 0 < k) (hb : k < b)
    (hp : 0 < p) (s : ℝ) : codeError γ A B τ k b ε p s ∈ Icc (0:ℝ) 1 := by
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0,Mcode_pos ..⟩⟩
  rw [codeError,dite_eq_left hp]
  constructor
  · exact integral_nonneg fun C => (right_box hp hk hb _ _ _ _ C).1
  · apply le_trans (le_abs_self _)
    rw [← norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
    filter_upwards with C
    rw [norm_eq_abs,abs_of_nonneg (right_box hp hk hb _ _ _ _ C).1]
    exact (right_box hp hk hb _ _ _ _ C).2

def rightMean (γ A B τ k b ε : ℝ) (p : ℕ) :=
  ∫ g, codeError γ A B τ k b ε p (radiusRatio g) ∂gaussPi p

theorem right_root_limit {α γ τ2 β ε : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (hu : us α (sq α γ) = ue α) (hτ : tau2min α γ ≤ τ2) (hb : kstar α γ < β)
    (he : 0 < ε) :
    Tendsto (rightMean γ (A0star α γ) (B0star α γ) (√τ2) (kstar α γ * √α) (β*√α) ε)
      atTop (𝓝 0) := by
  have ha := sqrt_pos.mpr (by linarith : 0 < α)
  have hk := mul_pos (hier_opt hα hγ).2.2.2.1 ha
  have hb' := mul_lt_mul_of_pos_right hb ha
  refine gaussian_average _ (fun _ hp => code_meas _ _ _ _ _ _ _ hp)
    (fun _ hp => code_box _ _ _ _ _ hk hb' hp) ?_
  intro s hs
  refine tendsto_order.mpr ⟨fun _ h => ?_,fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with j hj
    exact h.trans_le (code_box _ _ _ _ _ hk hb' hj _).1
  · have hd : 0 < a/3 := by positivity
    filter_upwards [(auxiliary_optimal hα hγ hu hτ hb s s hs hs he hd hd).2,
      eventually_gt_atTop 0] with j h hj
    have : Nonempty (Fin (Mcode γ j)) := ⟨⟨0,Mcode_pos ..⟩⟩
    rw [codeError,dite_eq_left hj]
    exact (small_mean (right_box hj hk hb' _ _ _ _) hd (h hj)).trans_lt (by linarith)
end GaussianComparison.Limit.Replica
