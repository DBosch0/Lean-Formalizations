import GaussianComparison.Attention.ShortcutEscapeEvent

/-! Paper VII, Theorem 6.4. Design control of the empirical linearisation. -/
namespace GaussianComparison.Attention.Shortcut
open Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem weighted_energy (X : Example E) (ht : |X.t| ≤ 1/2) (hs : |X.s| ≤ 1/2) (w : E) :
    ⟪X.weighted,w⟫_ℝ^2 + ⟪X.p,w⟫_ℝ^2 ≤ pairEnergy X w := by
  unfold pairEnergy Example.weighted
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (sq_nonneg ⟪X.x,w⟫_ℝ)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (sq_nonneg ⟪X.y,w⟫_ℝ)
  rw [sq_abs] at h1 h2
  nlinarith only [h1,h2,sq_nonneg ⟪X.x,w⟫_ℝ,sq_nonneg ⟪X.y,w⟫_ℝ,
    sq_nonneg (X.t*⟪X.x,w⟫_ℝ+X.s*⟪X.y,w⟫_ℝ)]

theorem off_row_pairing (v : E) (d : ℝ) (x : E × E) (w z : E) :
    let X := gaussianExample v d x
    ⟪offRow v d x w,z⟫_ℝ ≤ |X.k| * ((pairEnergy X w+pairEnergy X z)/2) := by
  intro X
  have h := weighted_energy X (target_bound v x) (target_bound v x.swap)
  change ⟪X.k • (⟪X.p,w⟫_ℝ • X.weighted + ⟪X.weighted,w⟫_ℝ • X.p),z⟫_ℝ ≤ _
  simp only [real_inner_smul_left,inner_add_left]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith only [h w,h z,
    sq_nonneg (⟪X.p,w⟫_ℝ+⟪X.weighted,z⟫_ℝ),sq_nonneg (⟪X.p,w⟫_ℝ-⟪X.weighted,z⟫_ℝ),
    sq_nonneg (⟪X.p,z⟫_ℝ+⟪X.weighted,w⟫_ℝ),sq_nonneg (⟪X.p,z⟫_ℝ-⟪X.weighted,w⟫_ℝ)]

theorem off_operator_pairing {A B d : ℝ} {v : E} {X : TrainingPairs E n}
    (hd : 0 < d) (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : (n:ℝ) ≤ A*d)
    (h : DesignBound (offData v d X) B) (ρ : ℝ) {w z : E} (hz : ‖z‖ = ‖w‖) :
    ⟪offOperator v d ρ X w,z⟫_ℝ ≤ (|1-2*ρ| + A*B^2/2)*‖w‖^2 := by
  let Y := offData v d X
  have hi (i : Fin n) : ⟪offRow v d (X i) w,z⟫_ℝ ≤
      (A*B/2)*(pairEnergy (Y i) w + pairEnergy (Y i) z) := by
    have hk : |(Y i).k| ≤ A*B := by
      change |‖(Y i).p‖^2/d| ≤ _
      rw [abs_of_nonneg (by positivity),div_le_iff₀ hd]
      exact (weight_of_design h i hb).trans (by nlinarith [mul_le_mul_of_nonneg_right hn hb])
    refine (off_row_pairing v d (X i) w z).trans ?_
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (add_nonneg (pairEnergy_nonneg _ _) (pairEnergy_nonneg _ _))) (by norm_num)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hu
  have hs := hu.trans (mul_le_mul_of_nonneg_left (add_le_add (h w) (h z)) (by positivity))
  rw [hz] at hs
  have hj : (n:ℝ)⁻¹ * (∑ i, ⟪offRow v d (X i) w,z⟫_ℝ) ≤ A*B^2*‖w‖^2 := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
    by_cases hn0 : (n:ℝ) = 0
    · rw [hn0,inv_zero,zero_mul]; positivity
    field_simp
    exact le_of_eq (by ring)
  have ht : (1-2*ρ)*⟪w,z⟫_ℝ ≤ |1-2*ρ| * ‖w‖^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,sq,← hz]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (by rw [hz])) (abs_nonneg _)
  rw [off_apply]
  simp only [inner_sub_left,real_inner_smul_left,sum_inner]
  linarith only [hj,ht]


theorem off_operator_bound {A B d : ℝ} {v : E} {X : TrainingPairs E n}
    (hd : 0 < d) (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : (n:ℝ) ≤ A*d)
    (h : DesignBound (offData v d X) B) (ρ : ℝ) (w : E) :
    ‖offOperator v d ρ X w‖ ≤ (|1-2*ρ| + A*B^2/2)*‖w‖ := by
  let y := offOperator v d ρ X w
  change ‖y‖ ≤ _
  by_cases hw : w = 0
  · simp [y,hw]
  by_cases hy : y = 0
  · rw [hy,norm_zero]; positivity
  have hp := norm_pos_iff.mpr hy
  let z := (‖w‖/‖y‖) • y
  have hz : ‖z‖ = ‖w‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have he : ⟪y,z⟫_ℝ = ‖w‖*‖y‖ := by
    unfold z
    rw [inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have ht : ⟪y,z⟫_ℝ ≤ _ := off_operator_pairing hd ha hb hn h ρ hz
  rw [he] at ht
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hw)).mp
  exact ht.trans (le_of_eq (by ring))

def testPolynomial (g a m₁ m₂ m₃ : ℝ) :=
  a^2*m₁+2*a*m₂+m₃-g*(a^2+2*a*m₁+m₂)

theorem test_polynomial_identity {v : E} (hv : ‖v‖ = 1) {M : E →ₗ[ℝ] E} (hs : M.IsSymmetric)
    (g a : ℝ) :
    let y := a • v + M v
    ⟪y,M y⟫_ℝ - g*‖y‖^2 =
      testPolynomial g a ⟪v,M v⟫_ℝ (‖M v‖^2) ⟪M v,M (M v)⟫_ℝ := by
  intro y
  have he : ⟪v,M (M v)⟫_ℝ = ‖M v‖^2 := by rw [← hs v (M v),real_inner_self_eq_norm_sq]
  rw [← real_inner_self_eq_norm_sq]
  simp only [testPolynomial,y,map_add,map_smul,inner_add_right,inner_add_left,real_inner_smul_left,
    inner_smul_right,he,real_inner_self_eq_norm_sq,hv,real_inner_comm v (M v)]
  ring

def testScore (M : E →ₗ[ℝ] E) (v : E) (a : ℝ) :=
  testPolynomial 1.05375 a ⟪v,M v⟫_ℝ (‖M v‖^2) ⟪M v,M (M v)⟫_ℝ

theorem test_of_score {v : E} (hv : ‖v‖ = 1) {M : E →ₗ[ℝ] E} (hs : M.IsSymmetric)
    {K a δ : ℝ} (hk : 1.05375 < K) (hm : ∀ w, ‖M w‖ ≤ K*‖w‖)
    (hd : 0 < δ) (ht : δ ≤ testScore M v a) :
    RayleighTest M v (√(δ/(K-1.05375))/(|a|+K)) := by
  have hp : 0 < K-1.05375 := by linarith
  have hh : 0 < |a|+K := by linarith [abs_nonneg a]
  refine ⟨a • v + M v,K,√(δ/(K-1.05375)),|a|+K,0,a,1,hk,hh,hm,?_,by simp,by simp,?_⟩
  · rw [sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
    unfold testScore at ht
    linarith [test_polynomial_identity hv hs 1.05375 a]
  · rw [div_mul_cancel₀ _ hh.ne',add_zero]

theorem test_polynomial_limit (g B C s j : ℝ) (hs : 0 < s) :
    testPolynomial g (s-C) C (C^2+s^2) (C^3+(2*C+B)*s^2+j) =
      2*s^2*((C+B)/2+s+j/(2*s^2)-g) := by
  unfold testPolynomial
  field_simp
  ring

end
end GaussianComparison.Attention.Shortcut
