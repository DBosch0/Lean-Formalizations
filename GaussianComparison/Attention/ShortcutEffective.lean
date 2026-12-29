import GaussianComparison.Attention.ShortcutJointFields

namespace GaussianComparison.Attention.Shortcut
open Real ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

def effective (t l : ℝ) := -2*score 2 t l

theorem weighted_cubic {a z : ℝ} (ha : a ≤ 0.88) (hz : 0 ≤ z) (hu : z ≤ 1) :
    4*(a-z)*(z*(1-z)) ≤ 1/2 := by
  have he := mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hz (sub_nonneg.mpr hu))
  have hi := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (z-0.31))
  linarith only [he,hi,sq_nonneg (z-0.3),sq_nonneg (z-0.31),hz,hu]

theorem effective_bound {t : ℝ} (ht : |t| ≤ 0.38) (l : ℝ) : |effective t l| ≤ 1/2 := by
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  have hi := sigmoid_nonneg l
  have hu := sigmoid_le_one l
  have he := weighted_cubic (show 1/2+t ≤ 0.88 by linarith) hi hu
  have hj := weighted_cubic (show 1/2-t ≤ 0.88 by linarith) (sub_nonneg.mpr hu)
    (show 1-sigmoid l ≤ 1 by linarith)
  rw [abs_le]
  unfold effective score residual
  constructor <;> linarith only [he,hj]

theorem effective_zero (t : ℝ) : effective t 0 = t := by
  simp [effective,score,residual,sigmoid]
  ring

theorem effective_change {t : ℝ} (ht : |t| ≤ 0.38) (l : ℝ) :
    |effective t l - t| ≤ min 1 (2*|l|) := by
  have he := score_variation (ht.trans (by norm_num : (0.38:ℝ) ≤ 1/2)) l
  apply le_min
  · exact (abs_sub _ _).trans (by linarith [effective_bound ht l])
  · rw [show effective t l - t = -2*(score 2 t l-score 2 t 0) by
      have hz := effective_zero t
      unfold effective at *
      linarith,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def adjusted (X : Example E) (u w : E) : Example E :=
  { X with t := effective X.t (logit (X.x+u) (X.p+2 • u) w)
           s := effective X.s (logit (X.y-u) (-(X.p+2 • u)) w) }

def localStep (X : Fin n → Example E) (r : ℝ) (u w : E) :=
  linearStep (fun i => adjusted (X i) u w) r u

theorem adjusted_self (X : Example E) (u w : E) :
    (adjusted X u w).hess u w = X.grad u w := by
  simp only [Example.hess,adjusted,Example.grad,rowGrad,sym_apply,smul_apply,Example.weighted,
    Example.total,inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left,effective,score,Example.p,two_smul]
  module

theorem local_update (X : Fin n → Example E) (r : ℝ) (u w : E) :
    localStep X r u w w = update X r u w := by
  simp only [localStep,linearStep,empHess,sub_apply,add_apply,smul_apply,id_apply,sum_apply,
    adjusted_self,update,empGrad]

theorem local_zero (X : Fin n → Example E) (r : ℝ) (u : E) :
    localStep X r u 0 = linearStep X r u := by
  have he (a : Example E) : adjusted a u 0 = a := by simp [adjusted,logit,effective_zero]
  simp only [localStep,he]


theorem target_abs38 (v : E) (y : E × E) : |targetField v y| ≤ 0.38 := by
    unfold targetField teacherField deviationAt
    rw [abs_le]
    constructor <;> linarith [sigmoid_nonneg (teacherLogit (field v y.1,field v y.2)),
      sigmoid_le_one (teacherLogit (field v y.1,field v y.2))]

theorem adjusted_bound (v : E) (d : ℝ) (x : E × E) (u w : E) :
    |(adjusted (gaussianExample v d x) u w).t| ≤ 1/2 ∧
    |(adjusted (gaussianExample v d x) u w).s| ≤ 1/2 := by
  have ht := target_abs38 v
  exact ⟨effective_bound (ht x) _,effective_bound (ht x.swap) _⟩

def localChange (X : Example E) (u w : E) :=
  min 1 (4*pairFieldsSq X u w)

theorem local_change_range (X : Example E) (u w : E) :
    0 ≤ localChange X u w ∧ localChange X u w ≤ 1 := by
  unfold localChange pairFieldsSq
  exact ⟨by positivity,min_le_left _ _⟩

theorem adjusted_change (v : E) (d : ℝ) (x : E × E) (u w : E) :
    let X := gaussianExample v d x
    |(adjusted X u w).t-X.t| ≤ localChange X u w ∧
    |(adjusted X u w).s-X.s| ≤ localChange X u w := by
  intro X
  have ht := target_abs38 v
  have hi {a b : E} (h : FieldControl a b (fieldSize X u)) {t : ℝ} (hc : |t| ≤ 0.38) :
      |effective t (logit a b w)-t| ≤ localChange X u w := by
    apply (effective_change hc _).trans
    unfold localChange logit
    rw [abs_mul,← field_sq]
    have hh := mul_le_mul (h w).1 (h w).2 (abs_nonneg _) (sqrt_nonneg _)
    exact min_le_min le_rfl (by linarith)
  exact ⟨hi (field_control X u).1 (ht x),hi (field_control X u).2 (ht x.swap)⟩

end
end GaussianComparison.Attention.Shortcut
