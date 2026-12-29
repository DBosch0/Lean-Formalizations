/- Conditional block law and actual index sampling. -/
import GaussianComparison.Limit.ReplicaLeaves
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static GaussianComparison.Cascade.Poisson
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {n p m : ℕ}

theorem separation_le {ζ : ℝ} (hζ : ζ ∈ Ioo (0:ℝ) 1) : separation ζ ≤ 1 := by
  let W := fun (e : ℕ → ℝ) i => ENNReal.ofReal (wS ζ e i) / S1 ζ e
  refine le_trans (b := ∫⁻ _ : ℕ → ℝ, (1:ℝ≥0∞) ∂nuE) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [S1_pos (ζ := ζ),S1_lt_top hζ] with e h h'
  have hw : ∑' i, W e i = 1 := by
    simp only [W,div_eq_mul_inv,ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel h.ne' h'.ne
  refine le_trans (b := ∑' i, ∑' j, W e i * W e j) ?_ (by simp [ENNReal.tsum_mul_left,hw])
  exact tsum_le_tsum fun i => tsum_le_tsum fun j => by
    split; exact bot_le; exact le_rfl

theorem gaussian_conditioned [Nonempty (Fin m)] (hn : 0 < n) (hp : 0 < p) {κ β α : ℝ}
    (hk : 0 < κ) (hb : κ < β) (ha : 0 < α) (B r a τ : ℝ) (C : Code p m)
    {A : Set (((Fin n → ℝ) × (Fin p → ℝ)) × ((Fin n → ℝ) × (Fin p → ℝ)))}
    (hA : MeasurableSet A) :
    let b := rootField hp a C
    let u := bulkField τ C
    let ν := (innerLaw hn κ B r).prod (tilt b u (β*√α) (κ*√α))
    let P := distinct ((gaussPi n).prod (gaussPi p)) (κ/β)
      (fun z => ENNReal.ofReal (innerWeight hn β B r z.1) *
        ENNReal.ofReal (Z b u (β*√α) z.2))
    P A / P Set.univ = (ν.prod ν) A := by
  intro b u ν P
  have hζ : κ/β ∈ Ioo (0:ℝ) 1 := ⟨div_pos hk (hk.trans hb),(div_lt_one (hk.trans hb)).mpr hb⟩
  have hi := inner_prob hn hk B r
  have ho := tilt_probability b u (mul_lt_mul_of_pos_right hb (sqrt_pos.mpr ha))
    (mul_pos (hk.trans hb) (sqrt_pos.mpr ha))
  have hv : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have h (S) (hs : MeasurableSet S) : P S = separation (κ/β) * (ν.prod ν) S :=
    gaussian_leaves hn hp hk hb ha B r a τ C hs
  rw [h _ hA,h _ MeasurableSet.univ,measure_univ,mul_one,mul_comm,
    ENNReal.mul_div_cancel_right (separation_pos hζ).ne' (lt_of_le_of_lt (separation_le hζ)
      ENNReal.one_lt_top).ne]

def sample (b : Fin m → ℝ) (u : Fin m → Fin p → ℝ) (β : ℝ) (i : Fin m) (g : Fin p → ℝ) :=
  exp (β * field b u i g) / Z b u β g

theorem sampled_right [Nonempty (Fin m)] (hp : 0 < p) {k β : ℝ} (hk : 0 < k) (hb : k < β)
    (a τ r ε : ℝ) (C : Code p m) :
    let b := rootField hp a C
    let u := bulkField τ C
    let μ := tilt b u β k
    (∫ z, ∑ i, ∑ j, if i = j ∨ 3*ε < |gR0 C i j-r^2| then
        sample b u β i z.1 * sample b u β j z.2 else 0 ∂μ.prod μ) =
      rightError hp a τ k β r ε C := by
  intro b u μ
  have hβ := hk.trans hb
  have : IsProbabilityMeasure μ := tilt_probability b u hb hβ
  have hi (i) : Integrable (sample b u β i) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold sample Z field dotProduct; fun_prop
    filter_upwards with g
    have hz : exp (β * field b u i g) ≤ Z b u β g := single_le_sum
      (f := fun j => exp (β*field b u j g)) (fun _ _ => (exp_pos _).le) (mem_univ i)
    have hpos := (exp_pos _).trans_le hz
    unfold sample
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one hpos).mpr hz
  let f := fun i j (z : (Fin p → ℝ) × (Fin p → ℝ)) =>
    if i = j ∨ 3*ε < |gR0 C i j-r^2| then sample b u β i z.1 * sample b u β j z.2 else 0
  have hf (i j) : Integrable (f i j) (μ.prod μ) := by
    unfold f
    split
    · exact (hi i).mul_prod (hi j)
    exact integrable_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  unfold rightError repeatsOrFar
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  apply sum_congr rfl
  intro j _
  unfold f
  split
  · rw [integral_prod_mul]
    exact congrArg₂ (· * ·) (selected_index b u hb hβ i) (selected_index b u hb hβ j)
  simp
end GaussianComparison.Limit.Replica
