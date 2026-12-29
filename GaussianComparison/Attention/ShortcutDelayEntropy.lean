import GaussianComparison.Attention.ShortcutDelayCover
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Metric Finset
noncomputable section
variable {A N Z : ℝ}

theorem score_mesh (hn : 0 < N) (hz : 1 ≤ Z) (ha : 40*Z ≤ A) :
    exp Z*(4*(exp (-2*A)*√N)) ≤ exp (-A)*√N ∧
    1+2*(16*exp Z*√N+exp (-2*A)*√N)/(exp (-2*A)*√N) ≤ exp (3*A) := by
  have hs : 0 < √N := by positivity
  have h₁ : 35 ≤ exp (A-Z) := by linarith [add_one_le_exp (A-Z)]
  have h₂ : 1 ≤ exp (Z+2*A) := one_le_exp_iff.mpr (by linarith)
  constructor
  · rw [show exp Z*(4*(exp (-2*A)*√N)) = 4*exp (Z+ -2*A)*√N by rw [exp_add]; ring]
    apply mul_le_mul_of_nonneg_right _ hs.le
    apply le_trans (mul_le_mul_of_nonneg_right (show 4 ≤ exp (A-Z) by linarith)
      (exp_pos _).le)
    rw [← exp_add]
    exact le_of_eq (by congr 1; ring)
  · have hi : 1+2*(16*exp Z*√N+exp (-2*A)*√N)/(exp (-2*A)*√N) = 3+32*exp (Z+2*A) := by
      rw [exp_add,show -2*A = -(2*A) by ring,exp_neg]
      field_simp
      ring
    rw [hi]
    apply le_trans (b := 35*exp (Z+2*A)) (by linarith)
    apply le_trans (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
    rw [← exp_add]
    exact le_of_eq (by congr 1; ring)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {S : Set E}
    {ι : Type*} [Fintype ι]

theorem score_slab (V : Submodule ℝ F) (f : E → F) (label : E → ι)
    (hn : 1 ≤ N) (hd : (finrank ℝ E:ℝ) ≤ N) (hz : 1 ≤ Z) (ha : 40*Z ≤ A)
    (hk : 40*Z*N ≤ A*((finrank ℝ E:ℝ)-1))
    (hv : 4*(finrank ℝ V:ℝ) ≤ (finrank ℝ E:ℝ)-1)
    (hc : (Fintype.card ι:ℝ) ≤ exp (Z*N))
    (hu : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ exp Z*‖x-y‖)
    (hi : ∀ x ∈ S, ∀ y ∈ S, label x = label y → ‖x-y‖ ≤ exp Z*‖f x-f y‖)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∃ v : V, ‖f x-f y-(v:F)‖ ≤ exp (-2*A)*√N) :
    (stdGaussian E).real S ≤ exp (-7*N) := by
  have hn' : 0 < N := by linarith
  have ha' : 0 ≤ A := by linarith
  obtain ⟨he,hcover⟩ := score_mesh hn' hz ha
  let T := {x ∈ S | ‖x‖ ≤ 8*√N}
  have hT := score_cover V f label hn'.le ha' (exp_pos _).le (exp_pos _).le
    (by positivity) he (S := T) (fun _ h => h.2)
    (fun x hx y hy => hu x hx.1 y hy.1) (fun x hx y hy => hi x hx.1 y hy.1)
    (fun x hx y hy => hs x hx.1 y hy.1)
  have hh : (stdGaussian E).real T ≤ exp (-8*N) := by
    apply hT.trans
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hc
      (pow_le_pow_left₀ (by positivity) hcover _) (by positivity) (by positivity)) (by positivity))
    rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
    linarith only [hk,mul_le_mul_of_nonneg_left hv ha',mul_le_mul_of_nonneg_right hz hn'.le]
  have ht : S ⊆ T ∪ {x | 8*√N < ‖x‖} :=
    fun x hx => (le_or_gt ‖x‖ (8*√N)).imp_left (fun h => ⟨hx,h⟩)
  apply (measureReal_mono ht).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hh (gaussian_large_norm E hd)).trans
  have hu' : exp (-15*N) ≤ exp (-8*N) := exp_le_exp.mpr (by linarith)
  apply le_trans (b := 2*exp (-8*N)) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp N] : 2 ≤ exp N)
    (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)


theorem score_subset_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (D : Bool × Finset (Fin n) → Set Ω)
    (h : ∀ j, μ.real (D j) ≤ exp (-7*(n:ℝ))) :
    μ.real (⋃ j, D j) ≤ exp (-5*(n:ℝ)) := by
  apply (measureReal_iUnion_fintype_le D).trans
  apply (sum_le_sum (s := univ) (fun j _ => h j)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_finset,Fintype.card_fin]
  push_cast
  have hh : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hh
    (pow_le_pow_left₀ (by norm_num) hh n) (by positivity) (by positivity)) (by positivity))
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

end
end GaussianComparison.Attention.Shortcut
