import GaussianComparison.Attention.ShortcutSimplexForce

/-! Paper VII, Section 7. The exact paired row gradient with the recomputed Gram weight. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v x : E}

def antiTokens (x : E) := ((2:ℝ) • x,-((2:ℝ) • x))

theorem anti_example (v x : E) (d : ℝ) :
    gaussianExample v d (antiTokens x) =
      let t := deviationAt (2*⟪v,x⟫_ℝ^2)
      ⟨x,-x,4*‖x‖^2/d,t,t⟩ := by
  have h : ((1/2:ℝ) • (2:ℝ) • x) = x := by rw [smul_smul]; norm_num
  simp only [gaussianExample,antiTokens,h,smul_neg,sub_neg_eq_add,← two_smul ℝ x,norm_smul,
    Real.norm_eq_abs,targetField,teacherField,teacherLogit,field,innerSL_apply_apply,
    real_inner_smul_left,real_inner_smul_right,inner_neg_right,Prod.fst_swap,Prod.snd_swap]
  congr 1 <;> norm_num <;> ring_nf

theorem opposite_grad (x g w : E) (k T : ℝ) :
    (Example.grad ⟨x,-x,k,T-1/2,T-1/2⟩ g w) =
      (-2*k*pairedForce T ⟪x+g,w⟫_ℝ) • (x+g) := by
  have hp : x - -x + 2 • g = (2:ℝ) • (x+g) := by module
  have hy : -x-g = -(x+g) := by abel
  simp only [Example.grad,Example.p,hp,hy,rowGrad,score,residual,logit,sym_apply,
    inner_neg_left,real_inner_smul_left,smul_neg,neg_mul_neg,pairedForce,logisticFactor]
  rw [show ⟪x+g,w⟫_ℝ * (2*⟪x+g,w⟫_ℝ) = 2*⟪x+g,w⟫_ℝ^2 by ring]
  module

theorem anti_grad (v x g w : E) (d : ℝ) (hx : ⟪v,x⟫_ℝ^2 = simplexA^2) :
    (gaussianExample v d (antiTokens x)).grad g w =
      (-2*(4*‖x‖^2/d)*pairedForce simplexT ⟪x+g,w⟫_ℝ) • (x+g) := by
  rw [anti_example,hx,show deviationAt (2*simplexA^2) = simplexT-1/2 by
    unfold deviationAt simplexT; ring]
  exact opposite_grad _ _ _ _ _

theorem padding_grad (v g w : E) (d : ℝ) :
    (gaussianExample v d (0,0)).grad g w = 0 := by
  simp [gaussianExample,Example.grad,rowGrad,score]

def embedPair (u v : E) (z : ℝ × ℝ) := z.1 • u + z.2 • v
def simplexToken (v q : E) (a B : ℝ) := a • v + B • q

structure CentredFrame {m : ℕ} (u v : E) (Q : Fin m → E) : Prop where
  centred : ∑ j, Q j = 0
  unit : ∀ j, ‖Q j‖ = 1
  left : ∀ j, ⟪u,Q j⟫_ℝ = 0
  right : ∀ j, ⟪v,Q j⟫_ℝ = 0

variable {m : ℕ} {Q : Fin m → E}

theorem CentredFrame.token (h : CentredFrame u v Q) (ha : Axes u v)
    (j : Fin m) (a B g : ℝ) (z : ℝ × ℝ) :
    let x := simplexToken v (Q j) a B
    ⟪v,x⟫_ℝ = a ∧ ‖x‖^2 = a^2+B^2 ∧
      ⟪x + g • u,embedPair u v z⟫_ℝ = g*z.1+a*z.2 := by
  have hv : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,ha.orth]
  have hq : ⟪Q j,v⟫_ℝ = 0 := by rw [real_inner_comm,h.right]
  have hp : ⟪Q j,u⟫_ℝ = 0 := by rw [real_inner_comm,h.left]
  simp only [simplexToken,embedPair,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  simp [h.unit,h.right,ha.unitU,ha.unitV,hp,hq,ha.orth,hv]
  constructor <;> ring


def sideDesign (v : E) (Q : Fin m → E) (a B d : ℝ) (j : Fin m) :=
  gaussianExample v d (antiTokens (simplexToken v (Q j) a B))

theorem CentredFrame.side (h : CentredFrame u v Q) (ha : Axes u v)
    (a B d g : ℝ) (z : ℝ × ℝ) (hs : a^2 = simplexA^2) :
    (∑ j, (sideDesign v Q a B d j).grad (g • u) (embedPair u v z)) =
      ((m:ℝ)*(-2*(4*(a^2+B^2)/d)*pairedForce simplexT (g*z.1+a*z.2))) • (g • u+a • v) := by
  let t := -2*(4*(a^2+B^2)/d)*pairedForce simplexT (g*z.1+a*z.2)
  have he (j : Fin m) : (sideDesign v Q a B d j).grad (g • u) (embedPair u v z) =
      t • (g • u + a • v) + (t*B) • Q j := by
    obtain ⟨hp,hq,hr⟩ := h.token ha j a B g z
    rw [sideDesign,anti_grad _ _ _ _ _ (by rw [hp,hs]),hq,hr]
    unfold simplexToken t
    module
  simp only [he,Finset.sum_add_distrib]
  rw [Finset.sum_const,← Finset.smul_sum,h.centred,smul_zero,add_zero,
    Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

end
end GaussianComparison.Attention.Shortcut
