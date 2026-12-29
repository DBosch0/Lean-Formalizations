import GaussianComparison.Attention.ShortcutOffOperator

/-! Paper VII, Theorem 6.4. Cubic defect under a design norm bound. -/
namespace GaussianComparison.Attention.Shortcut
open Real Module ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def pairEnergy (X : Example E) (w : E) :=
  ⟪X.x,w⟫_ℝ^2 + ⟪X.y,w⟫_ℝ^2 + ⟪X.p,w⟫_ℝ^2

def DesignBound (X : Fin n → Example E) (B : ℝ) : Prop :=
  ∀ w, ∑ i, pairEnergy (X i) w ≤ n * B * ‖w‖^2

theorem pairEnergy_nonneg (X : Example E) (w : E) : 0 ≤ pairEnergy X w := by
  unfold pairEnergy
  positivity

theorem energy_of_design {X : Fin n → Example E} {B : ℝ} (h : DesignBound X B)
    (i : Fin n) (w : E) : pairEnergy (X i) w ≤ n * B * ‖w‖^2 :=
  (Finset.single_le_sum (f := fun j => pairEnergy (X j) w)
    (fun j _ => pairEnergy_nonneg (X j) w) (Finset.mem_univ i)).trans (h w)

theorem weight_of_design {X : Fin n → Example E} {B : ℝ} (h : DesignBound X B)
    (i : Fin n) (hb : 0 ≤ B) : ‖(X i).p‖^2 ≤ n*B := by
  have he := energy_of_design h i (X i).p
  unfold pairEnergy at he
  rw [real_inner_self_eq_norm_sq] at he
  by_contra! hl
  have hp : 0 < ‖(X i).p‖^2 := lt_of_le_of_lt (by positivity) hl
  nlinarith only [he,mul_lt_mul_of_pos_right hl hp,
    sq_nonneg ⟪(X i).x,(X i).p⟫_ℝ,sq_nonneg ⟪(X i).y,(X i).p⟫_ℝ]

private theorem row_defect {x p w z : E} {t k A B : ℝ} (ht : |t| ≤ 1/2)
    (ha : ⟪x,w⟫_ℝ^2 + ⟪p,w⟫_ℝ^2 ≤ A) (hb : ⟪x,z⟫_ℝ^2 + ⟪p,z⟫_ℝ^2 ≤ B) :
    |⟪(-2:ℝ) • (rowGrad x p k t w - (-k*t/4) • symOp x p w),z⟫_ℝ| ≤
      |k| * (A/2) * ((A+B)/2) := by
  have hl : |logit x p w| ≤ A/2 := by
    unfold logit
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (⟪x,w⟫_ℝ+⟪p,w⟫_ℝ),sq_nonneg (⟪x,w⟫_ℝ-⟪p,w⟫_ℝ)]
  have hs : |⟪symOp x p w,z⟫_ℝ| ≤ (A+B)/2 := by
    rw [sym_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left,abs_le]
    constructor <;> nlinarith [sq_nonneg (⟪x,w⟫_ℝ+⟪p,z⟫_ℝ),sq_nonneg (⟪x,w⟫_ℝ-⟪p,z⟫_ℝ),
      sq_nonneg (⟪p,w⟫_ℝ+⟪x,z⟫_ℝ),sq_nonneg (⟪p,w⟫_ℝ-⟪x,z⟫_ℝ)]
  have he : (-2:ℝ) • (rowGrad x p k t w - (-k*t/4) • symOp x p w) =
      (-k*(score 2 t (logit x p w)-score 2 t 0)) • symOp x p w := by
    simp only [rowGrad,score,residual,sigmoid_zero]
    module
  rw [he,real_inner_smul_left,abs_mul,abs_mul,abs_neg]
  have hf := (score_variation ht _).trans hl
  have hA := (abs_nonneg _).trans hl
  gcongr


theorem pair_defect (X : Example E) (w z : E) (ht : |X.t| ≤ 1/2) (hs : |X.s| ≤ 1/2) :
    |⟪(-2:ℝ) • (X.grad 0 w - X.hess 0 w),z⟫_ℝ| ≤
      |X.k| * pairEnergy X w * ((pairEnergy X w + pairEnergy X z)/2) := by
  have he : X.hess 0 w = (-X.k*X.t/4) • symOp X.x X.p w +
      (-X.k*X.s/4) • symOp X.y (-X.p) w := by
    simp only [Example.hess,Example.weighted,Example.total,smul_apply,sym_apply,
      inner_sub_left,inner_neg_left,real_inner_smul_left,smul_zero,add_zero]
    module
  have hx (v : E) : ⟪X.x,v⟫_ℝ^2 + ⟪X.p,v⟫_ℝ^2 ≤ pairEnergy X v := by
    unfold pairEnergy
    linarith [sq_nonneg ⟪X.y,v⟫_ℝ]
  have hy (v : E) : ⟪X.y,v⟫_ℝ^2 + ⟪-X.p,v⟫_ℝ^2 ≤ pairEnergy X v := by
    rw [inner_neg_left,neg_sq]
    unfold pairEnergy
    linarith [sq_nonneg ⟪X.x,v⟫_ℝ]
  rw [he,Example.grad]
  simp only [add_zero,smul_zero,sub_zero,add_sub_add_comm,smul_add,inner_add_left]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (row_defect ht (hx w) (hx z)) (row_defect hs (hy w) (hy z))).trans
    (by right; ring)

theorem design_pairing {X : Fin n → Example E} {B K : ℝ} (h : DesignBound X B)
    (hb : 0 ≤ B) (hk : 0 ≤ K) (hw : ∀ i, |(X i).k| ≤ K)
    (ht : ∀ i, |(X i).t| ≤ 1/2) (hs : ∀ i, |(X i).s| ≤ 1/2)
    (ρ : ℝ) (w z : E) (hz : ‖z‖ = ‖w‖) :
    ⟪update X ρ 0 w - linearStep X ρ 0 w,z⟫_ℝ ≤ K*n*B^2*‖w‖^4 := by
  let e := fun i => (-2:ℝ) • ((X i).grad 0 w - (X i).hess 0 w)
  have he : update X ρ 0 w - linearStep X ρ 0 w = (n:ℝ)⁻¹ • ∑ i, e i := by
    simp only [update,linearStep,empGrad,empHess,e,smul_apply,add_apply,sub_apply,
      sum_apply,ContinuousLinearMap.id_apply,Finset.sum_sub_distrib,← Finset.smul_sum,
      Fintype.card_fin]
    module
  have hi (i) : ⟪e i,z⟫_ℝ ≤ (K*(n*B*‖w‖^2))*pairEnergy (X i) w := by
    have hw' := energy_of_design h i w
    have hz' := energy_of_design h i z
    rw [hz] at hz'
    have h₁ := pairEnergy_nonneg (X i) w
    have h₂ := pairEnergy_nonneg (X i) z
    refine (le_abs_self _).trans ((pair_defect _ w z (ht i) (hs i)).trans ?_)
    rw [mul_right_comm K]
    gcongr
    · exact hw i
    · linarith
  rw [he,real_inner_smul_left,sum_inner]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum] at hu
  have hm := hu.trans (mul_le_mul_of_nonneg_left (h w) (by positivity))
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  · field_simp
    exact le_of_eq (by ring)


theorem design_remainder {X : Fin n → Example E} {B K : ℝ} (h : DesignBound X B)
    (hb : 0 ≤ B) (hk : 0 ≤ K) (hw : ∀ i, |(X i).k| ≤ K)
    (ht : ∀ i, |(X i).t| ≤ 1/2) (hs : ∀ i, |(X i).s| ≤ 1/2)
    (ρ : ℝ) (w : E) :
    ‖update X ρ 0 w - linearStep X ρ 0 w‖ ≤ K*n*B^2*‖w‖^3 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  let r := update X ρ 0 w - linearStep X ρ 0 w
  change ‖r‖ ≤ _
  by_cases hr : r = 0
  · rw [hr,norm_zero]; positivity
  have hp := norm_pos_iff.mpr hr
  let z := (‖w‖/‖r‖) • r
  have hz : ‖z‖ = ‖w‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have he : ⟪r,z⟫_ℝ = ‖w‖*‖r‖ := by
    unfold z
    rw [inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hu : ⟪r,z⟫_ℝ ≤ _ := design_pairing h hb hk hw ht hs ρ w z hz
  rw [he] at hu
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hw0)).mp
  exact hu.trans (le_of_eq (by ring))

theorem off_remainder {v : E} {d B A : ℝ} {X : TrainingPairs E n} (hd : 0 < d)
    (hb : 0 ≤ B) (ha : 0 ≤ A) (hn : (n:ℝ) ≤ A*d)
    (h : DesignBound (offData v d X) B) (ρ : ℝ) (w : E) :
    ‖update (offData v d X) ρ 0 w - offOperator v d ρ X w‖ ≤
      (A^2*B^3)*d*‖w‖^2*‖w‖ := by
  have hk (i) : |(offData v d X i).k| ≤ A*B := by
    change |‖(offData v d X i).p‖^2/d| ≤ _
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hd]
    exact (weight_of_design h i hb).trans (by nlinarith [mul_le_mul_of_nonneg_right hn hb])
  have ht (i) : |(offData v d X i).t| ≤ 1/2 := target_bound v (X i)
  have hs (i) : |(offData v d X i).s| ≤ 1/2 := target_bound v (X i).swap
  refine (design_remainder h hb (by positivity) hk ht hs ρ w).trans ?_
  calc
    _ ≤ A*B*(A*d)*B^2*‖w‖^3 := by gcongr
    _ = _ := by ring

end
end GaussianComparison.Attention.Shortcut
