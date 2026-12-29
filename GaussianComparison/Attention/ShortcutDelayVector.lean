import GaussianComparison.Attention.ShortcutDelayPartition
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] {A N Z B L h τ : ℝ} {S : Set E}

theorem coord_norm_bound {a b : EuclideanSpace ℝ ι} (hl : 0 ≤ L)
    (hc : ∀ i, |a i| ≤ L*|b i|) : ‖a‖ ≤ L*‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc i) _

def vectorScore (f : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => f i (x i)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem score_pieces (f g : ι → ℝ → ℝ) (a : E → EuclideanSpace ℝ ι)
    (hl : 0 ≤ L) (hh : 0 < h) (ht : 0 < τ)
    (hd : ∀ i, ScoreSmooth (f i) (g i) B L)
    (ha : ∀ x y, ‖a x-a y‖ = τ/2*‖x-y‖)
    (hr : ∀ x ∈ S, ∀ i, |a x i| ≤ B ∧ h ≤ |g i (a x i)|)
    (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) :
    let b := fun x => τ⁻¹ • vectorScore f (a x)
    ‖b x-b y‖ ≤ L/2*‖x-y‖ ∧
    ((fun i => fieldPiece B L h (a x i)) = (fun i => fieldPiece B L h (a y i)) →
      ‖x-y‖ ≤ 4/h*‖b x-b y‖) := by
  dsimp only
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < τ⁻¹)]
  constructor
  · have hi : ‖vectorScore f (a x)-vectorScore f (a y)‖ ≤ L*‖a x-a y‖ :=
      coord_norm_bound hl (fun i => (hd i).upper (hr x hx i).1 (hr y hy i).1)
    rw [ha] at hi
    rw [inv_mul_le_iff₀ ht]
    linarith
  · intro he
    have hi : ‖a x-a y‖ ≤ 2/h*‖vectorScore f (a x)-vectorScore f (a y)‖ :=
      coord_norm_bound (by positivity) (fun i => (hd i).lower hl hh (hr x hx i).1
        (hr y hy i).1 (hr x hx i).2 (hr y hy i).2 (congrFun he i))
    rw [ha] at hi
    field_simp at hi ⊢
    linarith

theorem vector_slab (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (f g : ι → ℝ → ℝ) (a : E → EuclideanSpace ℝ ι)
    (hl : 0 ≤ L) (hh : 0 < h) (ht : 0 < τ)
    (hd : ∀ i, ScoreSmooth (f i) (g i) B L)
    (ha : ∀ x y, ‖a x-a y‖ = τ/2*‖x-y‖)
    (hr : ∀ x ∈ S, ∀ i, |a x i| ≤ B ∧ h ≤ |g i (a x i)|)
    (hn : 1 ≤ N) (hE : (finrank ℝ E:ℝ) ≤ N) (hm : (Fintype.card ι:ℝ) ≤ N)
    (hz : 1 ≤ Z) (hA : 40*Z ≤ A) (hk : 40*Z*N ≤ A*((finrank ℝ E:ℝ)-1))
    (hv : 4*(finrank ℝ V:ℝ) ≤ (finrank ℝ E:ℝ)-1)
    (h₁ : L/2 ≤ exp Z) (h₂ : 4/h ≤ exp Z) (hc : (pieceCount B L h:ℝ) ≤ exp Z)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∃ v : V,
      ‖vectorScore f (a x)-vectorScore f (a y)-v.val‖ ≤ τ*(exp (-2*A)*√N)) :
    (stdGaussian E).real S ≤ exp (-7*N) := by
  classical
  have hi := score_pieces f g a hl hh ht hd ha hr
  refine score_slab V (fun x => τ⁻¹ • vectorScore f (a x))
    (fun x i => fieldPiece B L h (a x i)) hn hE hz hA hk hv ?_ ?_ ?_ ?_
  · rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) hc _).trans
    rw [← exp_natCast_mul,exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_left hm (by linarith)
  · intro x hx y hy
    exact (hi x hx y hy).1.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  · intro x hx y hy he
    exact ((hi x hx y hy).2 he).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  · intro x hx y hy
    obtain ⟨v,hv'⟩ := hs x hx y hy
    refine ⟨τ⁻¹ • v,?_⟩
    rw [Submodule.coe_smul_of_tower,← smul_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < τ⁻¹),inv_mul_le_iff₀ ht]
    exact hv'

end
end GaussianComparison.Attention.Shortcut
