import GaussianComparison.Quant.ShiftMean

namespace GaussianComparison.Quant.ProfileMetric
open Profile BlockData Variational Matrix Finset Rotation
open scoped RealInnerProductSpace Classical
noncomputable section
variable {a h v : ℝ} (A : Data a h v)

abbrev E := EuclideanSpace ℝ A.P
def H : LinearMap.BilinForm ℝ (E A) :=
  LinearMap.mk₂ ℝ (fun x y : E A => ∑ i, A.l i*x i*y i)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum]; apply sum_congr rfl; intros; ring)

theorem energy (x : E A) : a*‖x‖^2 ≤ H A x x ∧ H A x x ≤ h*‖x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,mul_sum,H,LinearMap.mk₂_apply,mul_assoc,← sq]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (A.low i) (sq_nonneg _),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (A.high i) (sq_nonneg _)⟩

def metric : MetricData (E A) :=
  ⟨H A,⊤,WithLp.toLp 2 A.w,0,a,A.pos,
    fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _,fun x => (energy A x).1⟩

def T : E A →ₗ[ℝ] E A := Matrix.toEuclideanLin A.T

theorem form (x y : E A) : ⟪x,T A y⟫ = bil A.T x.ofLp y.ofLp := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rfl

theorem sym : (T A).IsSymmetric := by
  intro x y
  rw [real_inner_comm,form,form]
  simpa only [bil,A.sym] using dotProduct_transpose_mulVec A.T y.ofLp x.ofLp

theorem op (x : E A) : ‖T A x‖ ≤ h*‖x‖ := by
  have hh := positive A
  by_cases hx : x = 0
  · simp [hx]
  by_cases ht : T A x = 0
  · rw [ht,norm_zero]; positivity
  have h1 := norm_pos_iff.mpr hx
  have h2 := norm_pos_iff.mpr ht
  let y := (‖x‖/‖T A x‖) • T A x
  have hy : ‖y‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ h2.ne']
  have hb := Profile.bil_bound A y.ofLp x.ofLp
  rw [← form,← EuclideanSpace.real_norm_sq_eq,← EuclideanSpace.real_norm_sq_eq,hy,
    show ⟪y,T A x⟫ = ‖x‖*‖T A x‖ by
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp,abs_of_pos (by positivity)] at hb
  apply le_of_mul_le_mul_left _ h1
  linarith

structure Config (b : Params) (a h : ℝ) : Prop where
  lower : a = b.a
  upper : h ≤ b.H
  weight : 1 ≤ b.W

variable {b : Params} (c : Config b a h)
def input (c : Config b a h) : Input b where
  P := A.P
  n := dim A
  pos := Fintype.card_pos
  e := (EuclideanSpace.basisFun A.P ℝ).reindex (Fintype.equivFin A.P)
  m := metric A
  T := T A
  lower := c.lower
  data := by
    refine ⟨rfl,rfl,b.large,fun x => (energy A x).2.trans
      (mul_le_mul_of_nonneg_right c.upper (sq_nonneg _)),?_,sym A,
      fun x => (op A x).trans (mul_le_mul_of_nonneg_right c.upper (norm_nonneg _)),
      b.mono,b.mem,b.bound⟩
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i, A.w i ^ 2 ≤ _
    rw [Profile.energy]
    exact le_mul_of_one_le_left (by positivity) c.weight


def unit (i : A.P) : E A := EuclideanSpace.single i 1

theorem diag (x : E A) (i : A.P) : H A x (unit A i) = A.l i*x i := by
  simp [H,unit]

theorem read (x : E A) (i : A.P) : ⟪x,unit A i⟫ = x i := by
  simp [unit,EuclideanSpace.inner_single_right]

theorem inv {z : ℝ} (hz : 0 ≤ z) (x : E A) (i : A.P) :
    M (metric A) z x i = x i/(A.l i+z) := by
  have he : H A (M (metric A) z x) (unit A i)+z*⟪M (metric A) z x,unit A i⟫ =
      ⟪x,unit A i⟫ := (Variational.spec (metric A) hz (innerₗ (E A) x)).2 _ Submodule.mem_top
  rw [diag,read,read,← add_mul,mul_comm] at he
  exact (eq_div_iff (add_pos_of_pos_of_nonneg (A.pos.trans_le (A.low i)) hz).ne').mpr he

theorem trace (D : E A →ₗ[ℝ] E A) : LinearMap.trace ℝ (E A) D =
    ∑ i, D (unit A i) i := by
  let e := EuclideanSpace.basisFun A.P ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
  simp [Matrix.trace,LinearMap.toMatrix_apply,e,unit,EuclideanSpace.basisFun_apply]

theorem full (x : E A) (i : A.P) :
    SpreadTransfer.full (metric A) x i = A.l i*x i := by
  rw [← read,SpreadTransfer.full,CompressedMetric.form]
  exact diag A x i

theorem spread : Rotation.spread (input A c) =
    BlockData.spec A.l (fun x => x^2)-(BlockData.spec A.l id)^2 := by
  change SpreadBound.spread (SpreadTransfer.full (metric A)) (dim A) = _
  rw [SpreadBound.spread,trace,trace]
  simp [BlockData.spec,avg,Profile.dim,sq,full,unit]

theorem mass : Rotation.mass (input A c) = 1 := by
  change ‖(metric A).w‖^2/(Fintype.card A.P:ℝ) = 1
  rw [EuclideanSpace.real_norm_sq_eq]
  exact A.norm

variable {z y : ℝ}
theorem first (hz : 0 ≤ z) :
    initial (input A c) .R z y = BlockData.spec A.l (fun l => (l+z)⁻¹) := by
  change TraceStep.total (metric A) LinearMap.id z / dim A = _
  rw [TraceStep.total,trace]
  simp [BlockData.spec,avg,Profile.dim,inv A hz,unit]

theorem mixed (hz : 0 ≤ z) : initial (input A c) .J z y = J A.l A.T z := by
  change TraceStep.total (metric A) (T A) z / dim A = _
  rw [TraceStep.total,trace]
  unfold BlockData.J avg
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change (A.T *ᵥ (M (metric A) z (unit A i)).ofLp) i = _
  simp [mulVec,dotProduct,inv A hz,unit,div_eq_mul_inv]

theorem training (hz : 0 ≤ z) : initial (input A c) .L z y = L A.l A.w z := by
  change Variational.energy (metric A) (dim A) z = _
  rw [(TestKernel.initial _ _ rfl hz).2]
  change z * (∑ i, A.l i * A.w i * M (metric A) z (metric A).w i) / dim A = _
  rw [mul_sum]
  refine congrArg (fun v : ℝ => v/dim A) (sum_congr rfl fun i _ => ?_)
  rw [inv A hz]
  change z*(A.l i * A.w i * (A.w i / (A.l i+z))) = A.w i^2 * (z*A.l i/(A.l i+z))
  ring

theorem err (hz : 0 ≤ z) :
    (TestKernel.err (metric A) z).ofLp = -BlockData.err A.l A.w z := by
  rw [(TestKernel.initial _ 1 rfl hz).1]
  ext i
  simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,inv A hz,Pi.neg_apply,BlockData.err]
  change -z*(A.w i/(A.l i+z)) = _
  ring

theorem testing (hz : 0 ≤ z) (hy : 0 ≤ y) :
    initial (input A c) .K z y = K A.l A.T A.w z y := by
  change TestKernel.K (metric A) (T A) (dim A) z y = _
  rw [TestKernel.K,form,err A hz,err A hy]
  simp [K,bil,mulVec_neg,Profile.dim]
end
end GaussianComparison.Quant.ProfileMetric
