import GaussianComparison.Quant.RayLimit
import GaussianComparison.Quant.TerminalLimit

namespace GaussianComparison.Quant.Gap
open Rotation Variational Trajectory Real HaarPath
open scoped RealInnerProductSpace
noncomputable section
variable {b : Params} (A : Input b)
abbrev E := EuclideanSpace ℝ A.P
def target (u : ℕ → E A) (i : ℕ) := (path A.m b.f u i).target 0
def pinned (u : ℕ → E A) (i : ℕ) := (path A.m b.f u i).fixed
def err (u : ℕ → E A) (i : ℕ) := target A u i - A.m.w
def fit (u : ℕ → E A) (i : ℕ) := A.m.H (err A u i) (err A u i)/(A.n:ℝ)
def test (u : ℕ → E A) (i : ℕ) := ⟪err A u i,A.T (err A u i)⟫/(A.n:ℝ)
def proj (u : ℕ → E A) (i : ℕ) := ⟪u i,target A u i⟫
def residual (u : ℕ → E A) (i : ℕ) := b.f (proj A u i) - proj A u i
def rad (u : ℕ → E A) (i : ℕ) := ‖target A u i-pinned A u i‖/√(A.n-i:ℕ)
def length (u : ℕ → E A) (i : ℕ) := ‖target A u A.n-target A u i‖/√(A.n-i:ℕ)
variable {A} {i k : ℕ} {u : ℕ → E A}

theorem expression (hi : Frame A.m u i) :
    fit A u i = energy (constraints A.m b.f u i) A.n 0 ∧
    test A u i = TestKernel.K (constraints A.m b.f u i) A.T A.n 0 0 := by
  obtain ⟨h,_,hw⟩ := PathBounds.constant A.m b.f u i
  simp [fit,test,err,target,energy,obj,TestKernel.K,TestKernel.err,h,hw,
    ((current A.m b.f u hi).2 0 le_rfl).1]

theorem gap (hk : Frame A.m u k) (hi : i ≤ k) :
    (A.n:ℝ)*(fit A u k-fit A u i) =
      A.m.H (target A u k-target A u i) (target A u k-target A u i) := by
  have hf : Frame A.m u i := fun j hj => hk j (hj.trans_le hi)
  obtain ⟨hq,ht⟩ := current A.m b.f u hf
  have hx : target A u k-(constraints A.m b.f u i).q ∈ (constraints A.m b.f u i).S := by
    rw [active,A.data.top,← hq]
    refine ⟨Submodule.mem_top,fun j hj => ?_⟩
    rw [inner_sub_right,target,decisions _ _ _ hk (hj.trans_le hi) le_rfl,
      constraint _ _ _ hf hj,sub_self]
  have he := (minimum _ le_rfl hx).1
  obtain ⟨h,_,hw⟩ := PathBounds.constant A.m b.f u i
  simp only [form,obj,h,hw,zero_smul,add_zero,zero_mul,← (ht 0 le_rfl).1] at he
  have hp : (A.n:ℝ) ≠ 0 := by exact_mod_cast A.pos.ne'
  rw [fit,fit,← sub_div,mul_div_cancel₀ _ hp]
  exact sub_eq_iff_eq_add'.mpr he

theorem increment (h : Frame A.m u (i+1)) :
    b.a/(A.n:ℝ)*(residual A u i)^2 ≤ fit A u (i+1)-fit A u i := by
  have hp : (0:ℝ) < A.n := by exact_mod_cast A.pos
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ (A.n:ℝ),gap h (Nat.le_succ i)]
  have he : residual A u i = ⟪u i,target A u (i+1)-target A u i⟫ := by
    rw [inner_sub_right,target,decisions _ _ _ h (Nat.lt_succ_self i) le_rfl]
    rfl
  have hl := abs_real_inner_le_norm (u i) (target A u (i+1)-target A u i)
  rw [← he,(h i (Nat.lt_succ_self i)).2.2.1,one_mul] at hl
  rw [← A.lower,← sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl 2)
    A.m.pos.le).trans (A.m.lower _)

theorem rest (hk : Frame A.m u k) (hi : i ≤ k) :
    ‖pinned A u k-pinned A u i‖^2 ≤ b.B^2*((k-i:ℕ):ℝ) := by
  induction k,hi using Nat.le_induction with
  | base => simp
  | succ k hi ih =>
    have hf : Frame A.m u k := fun j hj => hk j (by omega)
    have ho : ⟪u k,pinned A u i⟫ = 0 := by
      rw [pinned,sum_fixed,A.data.init,zero_add,inner_sum]
      exact Finset.sum_eq_zero fun j hj => by
        rw [real_inner_smul_right,real_inner_comm,
          (hk k (by omega)).2.2.2 _ ((Finset.mem_range.mp hj).trans_le hi),mul_zero]
    let c := choose b.f (path A.m b.f u k) (u k)
    have hc : c^2 ≤ b.B^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (b.bound _) 2
    change ‖pinned A u k + c • u k - pinned A u i‖^2 ≤ _
    rw [add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,real_inner_comm (u k),
      inner_sub_right,ho,show ⟪u k,pinned A u k⟫ = 0 from orthogonal _ _ _ hk,
      norm_smul,Real.norm_eq_abs,(hk k (by omega)).2.2.1,mul_one,sq_abs,
      Nat.succ_sub hi,Nat.cast_succ]
    linarith [ih hf]

theorem last {O : Mat A} (ho : O ∈ Matrix.orthogonalGroup (Fin A.n) ℝ) (hi : i < A.n) :
    |length A (dirs A.e O) i| ≤ |rad A (dirs A.e O) i| + b.B := by
  let v := dirs A.e O
  have hp : (0:ℝ) < (A.n-i:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have hb := (abs_nonneg _).trans (b.bound 0)
  have h := rest (frame A.e A.m ho A.data.top A.data.init le_rfl) hi.le
  have hh := sqrt_le_sqrt h
  rw [sqrt_sq (norm_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq hb] at hh
  have he : target A v A.n = pinned A v A.n :=
    final_target A.e A.m b.f ho A.data.top A.data.init le_rfl
  unfold length rad
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),div_le_iff₀ (sqrt_pos.mpr hp),
    add_mul,div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne',he]
  have ht := norm_sub_le_norm_sub_add_norm_sub (pinned A v A.n) (pinned A v i) (target A v i)
  rw [norm_sub_rev (pinned A v i)] at ht
  exact ht.trans ((add_le_add_left hh _).trans_eq (add_comm _ _))

def bound (b : Params) := 4*b.H*(max b.W (b.B^2))
def C (b : Params) := √(bound b/b.a)
theorem basic (h : Frame A.m u i) (hi : i ≤ A.n) :
    |fit A u i| ≤ bound b ∧ ‖err A u i‖ ≤ C b * √(A.n:ℝ) ∧
    |test A u i| ≤ b.H*(C b)^2 := by
  have hb := PathBounds.bounds (PathBounds.budget A.pos (zero_lt_one.trans_le b.large)
    A.data.upper A.data.weight A.data.init b.bound h hi)
  have hf : |fit A u i| ≤ bound b := (expression h).1 ▸ hb.1
  have hp : (0:ℝ) < A.n := by exact_mod_cast A.pos
  have he : ‖err A u i‖ ≤ C b * √(A.n:ℝ) := by
    have hl := (div_le_iff₀ hp).mp ((le_abs_self _).trans hf)
    have h1 := (A.m.lower _).trans hl
    rw [A.lower,mul_comm] at h1
    have h2 := sqrt_le_sqrt ((le_div_iff₀ b.pos).mpr h1)
    rw [sqrt_sq (norm_nonneg _),mul_div_right_comm,sqrt_mul' _ hp.le] at h2
    exact h2
  refine ⟨hf,he,?_⟩
  rw [test,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh := zero_lt_one.trans_le b.large
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul he ((A.data.op _).trans
    (mul_le_mul_of_nonneg_left he hh.le)) (norm_nonneg _) ((norm_nonneg _).trans he)).trans_eq ?_)
  rw [show C b * √(A.n:ℝ) * (b.H * (C b * √(A.n:ℝ))) =
    b.H*C b^2*(√(A.n:ℝ))^2 by ring,sq_sqrt hp.le]

theorem comparison (h : Frame A.m u A.n) (hi : i ≤ A.n) :
    b.a*‖err A u A.n-err A u i‖^2 ≤ A.n*(fit A u A.n-fit A u i) ∧
    |test A u A.n-test A u i| ≤ 2*C b*b.H/√b.a * √(fit A u A.n-fit A u i) := by
  have hl : b.a*‖err A u A.n-err A u i‖^2 ≤ A.n*(fit A u A.n-fit A u i) := by
    rw [gap h hi,err,err,sub_sub_sub_cancel_right,← A.lower]
    exact A.m.lower _
  exact ⟨hl,TerminalLimit.transfer A.T b.pos (zero_le_one.trans b.large)
    (by exact_mod_cast A.pos) (sqrt_nonneg _) A.data.op (basic h le_rfl).2.1
    (basic (A:=A) (i:=i) (fun j hj => h j (hj.trans_le hi)) hi).2.1 hl⟩
end
end GaussianComparison.Quant.Gap
