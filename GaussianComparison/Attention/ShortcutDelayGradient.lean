import GaussianComparison.Attention.ShortcutDelayChannels
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ}

theorem row_rotate (A B w : E) (k t : ℝ) :
    rowGrad ((√2)⁻¹ • (A+B)) (√2 • B) k t w =
      (k*logisticFactor (1/2+t) (⟪B,w⟫_ℝ^2 + ⟪B,w⟫_ℝ * ⟪A,w⟫_ℝ)) •
      (⟪B,w⟫_ℝ • A + (2 * ⟪B,w⟫_ℝ + ⟪A,w⟫_ℝ) • B) := by
  have hl : logit ((√2)⁻¹ • (A+B)) (√2 • B) w =
      ⟪B,w⟫_ℝ^2 + ⟪B,w⟫_ℝ * ⟪A,w⟫_ℝ := by
    rw [logit,real_inner_smul_left,real_inner_smul_left,inner_add_left]
    field_simp
    ring
  have hs : symOp ((√2)⁻¹ • (A+B)) (√2 • B) w =
      ⟪B,w⟫_ℝ • A + (2 * ⟪B,w⟫_ℝ + ⟪A,w⟫_ℝ) • B := by
    rw [sym_apply,real_inner_smul_left,real_inner_smul_left,inner_add_left,
      smul_smul,smul_smul,inv_mul_eq_div,div_mul_cancel₀ _ (by positivity),
      mul_comm (√2),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
    module
  rw [rowGrad,hl,hs]
  unfold score residual logisticFactor
  congr 1
  ring

theorem both_rotate (A B w : E) (k t s : ℝ) :
    rowGrad ((√2)⁻¹ • (A+B)) (√2 • B) k t w +
    rowGrad ((√2)⁻¹ • (A-B)) (-(√2 • B)) k s w =
      sumScore false k (1/2+t) (1/2+s) ⟪B,w⟫_ℝ ⟪A,w⟫_ℝ • A +
      sumScore true k (1/2+t) (1/2+s) ⟪B,w⟫_ℝ ⟪A,w⟫_ℝ • B := by
  rw [sub_eq_add_neg,← smul_neg,row_rotate,row_rotate,inner_neg_left,neg_sq]
  simp only [sumScore,scoreTerm,Bool.false_eq_true,↓reduceIte]
  module

def delayAxis (Y u : E) := (1/2:ℝ) • Y + √2 • u

theorem axis_scale (Y u : E) : √2 • delayAxis Y u = (√2)⁻¹ • Y + (2:ℝ) • u := by
  rw [delayAxis,smul_add,smul_smul,smul_smul,mul_self_sqrt (by norm_num),
    show √2*(1/2:ℝ) = (√2)⁻¹ by field_simp; rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]

variable [FiniteDimensional ℝ E] (M : ChannelMap E n) (Y : Fin n → E) (v u w : E)
    (d : ℝ) (i : Fin n)

def axisWeight (j : Fin n) := ‖(√2)⁻¹ • Y j‖^2/d
def axisPair (a : Channel n) (j : Fin n) := pairValues (a j) ⟪Y j,v⟫_ℝ
def axisRead (j : Fin n) := ⟪Y j,w⟫_ℝ/2 + √2 * ⟪u,w⟫_ℝ

def channelScores (a x : Channel n) (g : Bool) :=
  localScores g (axisWeight Y d) (fun j => teacherDiag (axisPair Y v a j))
    (fun j => teacherDiag (axisPair Y v a j).swap) (axisRead Y u w) x

theorem pair_weight : gramWeight d (channelPairs M Y i) = axisWeight Y d i := by
  rw [gramWeight,channel_difference]; rfl

theorem channel_grad :
    (sampleDesign v d (channelPairs M Y) i).grad u w =
    channelScores Y v u w d (M v) ((1/2:ℝ) • M w) false i • ((1/2:ℝ) • channelRow M i) +
    channelScores Y v u w d (M v) ((1/2:ℝ) • M w) true i • delayAxis (Y i) u := by
  let A := (1/2:ℝ) • channelRow M i
  let B := delayAxis (Y i) u
  let X := sampleDesign v d (channelPairs M Y) i
  have hx : X.x+u = (√2)⁻¹ • (A+B) := by
    change (1/2:ℝ) • ((√2)⁻¹ • (channelRow M i + Y i)) + u = _
    unfold A B delayAxis
    rw [smul_add _ _ (_ + _),smul_add _ _ (√2 • u),smul_smul _ (√2),inv_mul_cancel₀ (by positivity),one_smul]
    module
  have hy : X.y-u = (√2)⁻¹ • (A-B) := by
    change (1/2:ℝ) • ((√2)⁻¹ • (channelRow M i - Y i)) - u = _
    unfold A B delayAxis
    rw [smul_sub _ _ (_ + _),smul_add _ _ (√2 • u),smul_smul _ (√2),inv_mul_cancel₀ (by positivity),one_smul]
    module
  have hp : X.p+2 • u = √2 • B := by
    rw [show X.p = (√2)⁻¹ • Y i from channel_difference M Y i,axis_scale]
    norm_cast
  have ht : X.t = teacherField (axisPair Y v (M v) i) :=
    congrArg teacherField (pair_read M Y v i)
  have hs : X.s = teacherField (axisPair Y v (M v) i).swap :=
    by
      change teacherField (readPair v (channelPairs M Y i)).swap = _
      rw [pair_read]; rfl
  have ha : ⟪A,w⟫_ℝ = ((1/2:ℝ) • M w) i := by
    unfold A; rw [real_inner_smul_left,channelRow_inner]; rfl
  have hb : ⟪B,w⟫_ℝ = axisRead Y u w i := by
    unfold B delayAxis axisRead
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    ring
  change X.grad u w = _
  rw [Example.grad,hx,hy,hp,both_rotate,ht,hs,ha,hb,
    show X.k = axisWeight Y d i from pair_weight M Y d i]
  rfl

theorem channel_sum (a c : Channel n) :
    (∑ j, (a j • ((1/2:ℝ) • channelRow M j) + c j • delayAxis (Y j) u)) =
    (1/2:ℝ) • adjoint M a + (diffTranspose Y c + (√2 * ∑ j, c j) • u) := by
  have hm := channel_adjoint (channelRow M) a
  rw [row_inverse] at hm
  rw [Finset.sum_add_distrib,hm,Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
  · change _ = (1/2:ℝ) • adjoint (channel Y) c + _
    simp only [delayAxis,smul_add,Finset.sum_add_distrib,channel_adjoint,
      Finset.smul_sum,Finset.mul_sum,Finset.sum_smul]
    congr 1
    · exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
    · apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul,mul_comm]

def delayScore (g : Bool) :=
  channelScores Y v u w d (M v) ((1/2:ℝ) • M w) g

theorem channel_update (r : ℝ) :
    update (sampleDesign v d (channelPairs M Y)) r u w =
      w - (2:ℝ) • (r • w + (n:ℝ)⁻¹ •
        ((1/2:ℝ) • adjoint M (delayScore M Y v u w d false) +
        (diffTranspose Y (delayScore M Y v u w d true) +
        (√2 * ∑ j, delayScore M Y v u w d true j) • u))) := by
  unfold update empGrad delayScore
  simp_rw [Fintype.card_fin,channel_grad]
  rw [channel_sum]

def gatePath (X : Fin n → E × E) (h : E) (r : ℝ) (U : ℕ → E) : ℕ → E
  | 0 => h
  | j+1 => update (sampleDesign v d X) r (U j) (gatePath X h r U j)

def logisticRun (h : E) (r : ℝ) (U : ℕ → E) : QueryRun v n where
  path N := gatePath v d (channelPairs N Y) h r U
  start _ _ := rfl
  score N j := delayScore N Y v (U j) (gatePath v d (channelPairs N Y) h r U j) d false
  score_fixed := by
    intro N N' j hv hw hx
    unfold delayScore
    rw [hx,hw,hv]
  step := by
    intro N N' j hv hw hx ha
    rw [gatePath,gatePath.eq_2 (X := channelPairs N' Y),channel_update,channel_update,ha]
    unfold delayScore
    rw [hx,hw,hv]
end
end GaussianComparison.Attention.Shortcut
