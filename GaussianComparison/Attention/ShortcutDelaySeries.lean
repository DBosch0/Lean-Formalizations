import GaussianComparison.Attention.ShortcutDelayPlan
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem geometric_union_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : ℕ → Set Ω) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, μ.real (D i) ≤ C*exp (-(i:ℝ))) :
    μ.real (⋃ i, D i) ≤ C*(1-exp (-1))⁻¹ := by
  have hi : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hs := (summable_geometric_of_lt_one (exp_pos _).le hi).mul_left C
  have ht : (∑' i : ℕ, C*exp (-1)^i) = C*(1-exp (-1))⁻¹ := by
    rw [tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le hi]
  rw [Measure.real,← ht,← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (tsum_nonneg (fun i => by positivity)),ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  apply (measure_iUnion_le D).trans
  apply tsum_le_tsum
  intro i
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),← exp_natCast_mul]
  simpa [Measure.real] using h i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

def ResponsePlan.nets (P : ResponsePlan) (v : E) (b : E → ℝ) (X : TrainingPairs E n) :=
  ∀ i : ℕ, NearResponsive v b P.σ P.M (P.B*(i+1:ℝ)) (P.Z*(i+1:ℝ)^2) X

theorem ResponsePlan.net_tail (P : ResponsePlan) (hn : 3.8*(finrank ℝ E:ℝ) ≤ n)
    (hn' : 0 < n) (v : E) (b : E → ℝ) :
    (sampleLaw (tokenLaw E) n).real {X | ¬ P.nets v b X} ≤ exp (-(n:ℝ))*(1-exp (-1))⁻¹ := by
  let D := fun i : ℕ => {X : TrainingPairs E n |
    ¬ NearResponsive v b P.σ P.M (P.B*(i+1:ℝ)) (P.Z*(i+1:ℝ)^2) X}
  refine le_trans (measureReal_mono ?_) (geometric_union_bound D (exp_pos _).le ?_)
  · intro X hx
    exact Set.mem_iUnion.mpr (not_forall.mp hx)
  intro i
  have hB := P.width
  have hi : 1 ≤ (i:ℝ)+1 := by simp
  have hz : 1000 ≤ P.Z := by nlinarith [P.exponent]
  have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hi (n := 2)) (show 0 ≤ P.Z by linarith)
  have hc : flatCost P.σ P.M ≤ exp (P.Z*((i:ℝ)+1)^2/100) := by
    linarith [add_one_le_exp (P.Z*((i:ℝ)+1)^2/100),P.cost]
  apply (separated_net P.angle P.box (one_le_mul_of_one_le_of_one_le
    (by linarith : 1 ≤ P.B) hi) (by rw [mul_pow,← mul_assoc]; exact mul_le_mul_of_nonneg_right P.exponent (sq_nonneg _)) hc hn v b).trans
  rw [← exp_add,exp_le_exp]
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have h₂ : 10*((i:ℝ)+1) ≤ P.Z*((i:ℝ)+1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ((i:ℝ)+1))]
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) i)]


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {V : ∀ d, F d} {α : ℝ}

theorem ResponsePlan.gaussian_nets (P : ResponsePlan) (V : ∀ d, F d) (b : ∀ d, F d → ℝ)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (ha : 3.9 ≤ α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ s in trainingFilter F N, P.nets (V s.1) (b s.1) s.2 := by
  have hn := positive_sample_limit (by linarith : 0 < α) hN
  have ht : Tendsto (fun d => (N d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hi := (tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const (1-exp (-1))⁻¹
  rw [zero_mul] at hi
  rw [trainingFilter,probable_event]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hi (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [hd,hN.eventually (lt_mem_nhds (by linarith : 3.8 < α)),
    hn.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with d he hh hp hd'
  exact P.net_tail (by rw [he]; exact ((lt_div_iff₀ (by positivity)).mp hh).le) hp (V d) (b d)

end
end GaussianComparison.Attention.Shortcut
