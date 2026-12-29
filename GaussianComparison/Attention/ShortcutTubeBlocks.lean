import GaussianComparison.Attention.ShortcutTubeFactor
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

structure TubeBlock where
  first : ℝ
  second : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

def TubeBlock.quad (h : TubeBlock) (a b : ℝ) := h.xx*a^2+2*h.xy*a*b+h.yy*b^2

def tubeCoeff (k t s x y : ℝ) :=
  let p := score k t (x*(x-y))
  let q := score k s (y*(y-x))
  let d := k*slopeDerivative (1/2+t) (sigmoid (x*(x-y)))
  let e := k*slopeDerivative (1/2+s) (sigmoid (y*(y-x)))
  let a := 2*x-y
  let b := 2*y-x
  TubeBlock.mk (p*a-q*y) (q*b-p*x) (d*a^2+2*p+e*y^2)
    (-(d*a*x)-p-e*b*y-q) (e*b^2+2*q+d*x^2)

theorem score_as_slope (k t l : ℝ) :
    score k t l = k*logitSlope (1/2+t) (sigmoid l) := by
  unfold score residual logitSlope
  ring

theorem tube_coeff_quad (k t s x y a b : ℝ) :
    (tubeCoeff k t s x y).quad a b = fieldBlock k t s x y a b := by
  simp only [TubeBlock.quad,tubeCoeff,score_as_slope,fieldBlock,tube_row_identity,tubeRow,tubeDot]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Example.tube (Y : Example E) (u w : E) :=
  tubeCoeff Y.k Y.t Y.s ⟪Y.x+u,w⟫_ℝ ⟪Y.y-u,w⟫_ℝ

theorem tube_pair_quad (Y : Example E) (u w z : E) :
    pairCurve Y u w z = (Y.tube u w).quad ⟪Y.x+u,z⟫_ℝ ⟪Y.y-u,z⟫_ℝ := by
  rw [pair_as_block,Example.tube,tube_coeff_quad]; rfl

theorem tube_gradient (Y : Example E) (u w : E) :
    Y.grad u w = (Y.tube u w).first • (Y.x+u) + (Y.tube u w).second • (Y.y-u) := by
  have hi : Y.p+2 • u = Y.x+u-(Y.y-u) := by unfold Example.p; rw [two_smul]; abel
  simp only [Example.grad,rowGrad,hi,neg_sub,logit,sym_apply,inner_sub_left,Example.tube,tubeCoeff]
  module

theorem tube_update (X : Fin 512 → Example E) (u w : E) :
    update X 0.0025 u w = (0.995:ℝ) • w -
      (1/256:ℝ) • ∑ i, ((X i).tube u w).first • ((X i).x+u) +
        (-(1/256:ℝ)) • ∑ i, ((X i).tube u w).second • ((X i).y-u) := by
  simp only [update,empGrad,tube_gradient,sum_add_distrib,Fintype.card_fin,Nat.cast_ofNat]
  module

def tubeStep (X : Fin 512 → Example E) (u : E) (H : Fin 512 → TubeBlock) (z : E) :=
  0.995*‖z‖^2 - (1/256)*∑ i, (H i).quad ⟪(X i).x+u,z⟫_ℝ ⟪(X i).y-u,z⟫_ℝ

theorem tube_step_identity (X : Fin 512 → Example E) (u w z : E) :
    stepCurve X 0.0025 u w z = tubeStep X u (fun i => (X i).tube u w) z := by
  simp only [stepCurve,tubeStep,tube_pair_quad,Nat.cast_ofNat]
  ring

def TubeBlock.Near (H K : TubeBlock) (e : ℝ) :=
  |H.xx-K.xx| ≤ e ∧ |H.xy-K.xy| ≤ e ∧ |H.yy-K.yy| ≤ e

theorem TubeBlock.Near.error {H K : TubeBlock} {e : ℝ} (h : H.Near K e) (a b : ℝ) :
    |H.quad a b-K.quad a b| ≤ 2*e*(a^2+b^2) := by
  have h₁ := mul_le_mul_of_nonneg_right h.1 (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right h.2.1 (abs_nonneg (2*a*b))
  have h₃ := mul_le_mul_of_nonneg_right h.2.2 (sq_nonneg b)
  have hu : |2*a*b| ≤ a^2+b^2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (a+b),sq_nonneg (a-b)]
  have hh := h₂.trans (mul_le_mul_of_nonneg_left hu ((abs_nonneg _).trans h.1))
  rw [← abs_mul] at hh
  have he : H.quad a b-K.quad a b =
      (H.xx-K.xx)*a^2+(H.xy-K.xy)*(2*a*b)+(H.yy-K.yy)*b^2 := by
    unfold quad; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (H.yy-K.yy),abs_sq]
  refine (add_le_add (abs_add_le _ _) h₃).trans ?_
  rw [abs_mul (H.xx-K.xx),abs_sq]
  linarith

theorem TubeDesign.block_error {X : Fin 512 → Example E} {u w : E} {M S e : ℝ}
    (h : TubeDesign X u M S) {H : Fin 512 → TubeBlock}
    (hh : ∀ i, ((X i).tube u w).Near (H i) e) (z : E) :
    |stepCurve X 0.0025 u w z - tubeStep X u H z| ≤ 4*S*e*‖z‖^2 := by
  have he := (abs_nonneg _).trans (hh 0).1
  have ht := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ =>
    (hh i).error ⟪(X i).x+u,z⟫_ℝ ⟪(X i).y-u,z⟫_ℝ)
  rw [sum_sub_distrib,← Finset.mul_sum] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_left (h.total z) (by positivity))
  rw [tube_step_identity,tubeStep,tubeStep,sub_sub_sub_cancel_left,abs_sub_comm,← mul_sub,
    abs_mul,abs_of_pos (show (0:ℝ) < 1/256 by norm_num)]
  push_cast at hb
  linarith only [hb]
end
end GaussianComparison.Attention.Shortcut
