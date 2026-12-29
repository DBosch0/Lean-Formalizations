import GaussianComparison.Attention.ShortcutDelayReplace
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {p A : ℝ}

def ManyIn (S : Set Ω) (p : ℝ) (X : Fin n → Ω) :=
  ∃ I : Finset (Fin n), p*n ≤ I.card ∧ ∀ i ∈ I, X i ∈ S

theorem iid_rows (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω)
    (I : Finset (Fin n)) :
    (sampleLaw μ n).real {X | ∀ i ∈ I, X i ∈ S} = (μ.real S)^I.card := by
  have he : {X : Fin n → Ω | ∀ i ∈ I, X i ∈ S} =
      Set.univ.pi (fun i => if i ∈ I then S else Set.univ) := by
    ext X
    simp [Set.mem_pi]
  rw [he,Measure.real,sampleLaw,Measure.pi_pi]
  simp only [apply_ite μ,measure_univ,prod_ite_mem,univ_inter,prod_const,ENNReal.toReal_pow,
    Measure.real]

theorem many_in_tail {S : Set Ω} (h : μ.real S ≤ exp (-A)) (ha : 0 ≤ A) (p : ℝ) (n : ℕ) :
    (sampleLaw μ n).real {X | ManyIn S p X} ≤ exp ((1-A*p)*n) := by
  let D := fun I : Finset (Fin n) => {X : Fin n → Ω | p*n ≤ I.card ∧ ∀ i ∈ I, X i ∈ S}
  have hi (I : Finset (Fin n)) : (sampleLaw μ n).real (D I) ≤ exp (-A*(p*n)) := by
    by_cases hh : p*n ≤ I.card
    · simp only [D,hh,true_and,iid_rows]
      apply (pow_le_pow_left₀ measureReal_nonneg h _).trans
      rw [← exp_natCast_mul,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hh ha]
    · simp [D,hh]; positivity
  have he : {X : Fin n → Ω | ManyIn S p X} ⊆ ⋃ I, D I := by
    rintro X ⟨I,hI,hX⟩
    exact Set.mem_iUnion.mpr ⟨I,hI,hX⟩
  apply (measureReal_mono he).trans
  apply (measureReal_iUnion_fintype_le D).trans
  apply (sum_le_sum (s := univ) (fun I _ => hi I)).trans
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hh : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh n) (by positivity))
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  linarith


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e v w : E}

def SeparatedDir (v w : E) (σ : ℝ) :=
  ∃ e, ‖e‖ = 1 ∧ 2*σ ≤ |⟪v,e⟫_ℝ| ∧ ⟪e,w⟫_ℝ = 0

theorem many_flat {σ B M Z : ℝ} (hs : 0 < σ) (hw : SeparatedDir v w σ)
    (hm : 1 ≤ M) (hb : 1 ≤ B) (hz : 1000*B^2 ≤ Z)
    (hc : flatCost σ M ≤ exp (Z/100)) (b : ℝ) (n : ℕ) :
    (sampleLaw (tokenLaw E) n).real
      {X | ManyIn (flatRow v w b M B (2*exp (-Z))) 0.75 X} ≤ exp (-0.7*Z*n) := by
  obtain ⟨e,he,hv,hg⟩ := hw
  have hz' : 1000 ≤ Z := by nlinarith
  have h₁ := flat_row_probability he hs hv hg hm hb
    (by positivity : 0 < 2*exp (-Z)) b
  have h₂ : flatCost σ M*exp (5*B^2)*(2*exp (-Z)) ≤ exp (-(0.96*Z)) := by
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
      (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le)
      (by positivity) (by positivity))
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith
  apply (many_in_tail (h₁.trans h₂) (by linarith) 0.75 n).trans
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end
end GaussianComparison.Attention.Shortcut
