import GaussianComparison.Quant.HaarMaximal
import GaussianComparison.Quant.SpreadScale
import GaussianComparison.Quant.SpreadBound

namespace GaussianComparison.Quant.HaarCompression
open Compression LinearMap Variational HaarSpace HaarPath Trajectory
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem self (u x y : E) : ⟪dropOne u x,y⟫ = ⟪x,dropOne u y⟫ := by
  rw [Compression.apply,Compression.apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm u x,mul_comm]

def process (F : E →ₗ[ℝ] E) (v : ℕ → E) : ℕ → E →ₗ[ℝ] E
  | 0 => F
  | i+1 => shrink (v i) (process F v i)

theorem history (F : E →ₗ[ℝ] E) (i : ℕ) (v w : ℕ → E) (h : ∀ j < i, v j = w j) :
    process F v i = process F w i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [process,process,h i (by omega),ih (fun j hj => h j (by omega))]

theorem structureOf (F : E →ₗ[ℝ] E) (v : ℕ → E) (i : ℕ) (hs : F.IsSymmetric)
    (hn : ∀ j < i, ‖v j‖ = 1) (ho : ∀ j < i, ∀ k < j, ⟪v k,v j⟫ = 0) :
    (process F v i).IsSymmetric ∧
    (∀ x, ∀ j < i, ⟪v j,process F v i x⟫ = 0) ∧
    ∀ x y, (∀ j < i, ⟪v j,x⟫ = 0) → (∀ j < i, ⟪v j,y⟫ = 0) →
      ⟪process F v i x,y⟫ = ⟪F x,y⟫ := by
  induction i with
  | zero => exact ⟨hs,fun _ j h => by omega,fun _ _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun j hj => hn _ (by omega)) (fun j hj => ho _ (by omega))
    simp only [process,shrink,mul_apply_eq_comp]
    refine ⟨?_,?_,?_⟩
    · intro x y
      simp only [mul_apply_eq_comp]
      rw [self,h1,← self]
    · intro x j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|h
      · exact kill _ (hn _ (by omega)) _
      rw [Compression.apply,inner_sub_right,h2 _ _ h,real_inner_smul_right,ho i (by omega) j h]
      ring
    intro x y hx hy
    rw [self,Compression.apply,Compression.apply,hx i (by omega),hy i (by omega),
      zero_smul,sub_zero,sub_zero]
    exact h3 _ _ (fun j hj => hx _ (by omega)) (fun j hj => hy _ (by omega))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] (U : G →ₗᵢ[ℝ] E)

def lift (F : G →ₗ[ℝ] G) := U.toLinearMap.comp (F.comp (adjoint U.toLinearMap))

theorem move (F : G →ₗ[ℝ] G) (x : G) : lift U F (U x) = U (F x) := by
  exact congrArg (fun w => U (F w)) (DFunLike.congr_fun U.adjoint_comp_self' x)

theorem spread_eq (F : G →ₗ[ℝ] G) (d : ℝ) : spread (lift U F) d = spread F d := by
  have he : lift U F ^ 2 = lift U (F^2) := by
    ext x
    rw [sq,mul_apply_eq_comp]
    exact move U F (F (adjoint U.toLinearMap x))
  have h (A : G →ₗ[ℝ] G) : trace ℝ E (lift U A) = trace ℝ G A := by
    unfold lift
    rw [trace_comp_comm',comp_assoc,U.adjoint_comp_self']
    simp
  rw [spread,he,h,h,spread]

theorem delete (F : G →ₗ[ℝ] G) (x : G) (d : ℝ) :
    spread (shrink (U x) (lift U F)) d = spread (shrink x F) d := by
  have h (y : G) : dropOne (U x) (U y) = U (dropOne x y) := by
    rw [Compression.apply,Compression.apply,U.inner_map_map,map_sub,map_smul]
  have h' (y : E) : adjoint U.toLinearMap (dropOne (U x) y) =
      dropOne x (adjoint U.toLinearMap y) := by
    apply ext_inner_left ℝ
    intro z
    rw [adjoint_inner_right,← self,← self,adjoint_inner_right]
    exact congrArg (fun w => ⟪w,y⟫) (h z)
  suffices he : shrink (U x) (lift U F) = lift U (shrink x F) by rw [he,spread_eq]
  ext y
  simp only [shrink,lift,mul_apply_eq_comp,comp_apply,h']
  exact h _

open FreeTrace
variable {n k : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    {O : Matrix (Fin n) (Fin n) ℝ} (hk : k ≤ n) (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)


theorem range_iff (x : E) : x ∈ range (embed e hk hO).toLinearMap ↔
    ∀ j < k, ⟪dirs e O j,x⟫ = 0 := by
  have he (i : Fin k) : dirs e O i.val = iso e hO (e (i.castLE hk)) := by
    rw [image,dirs,dite_eq_left (i.isLt.trans_le hk)]
    rfl
  constructor
  · rintro ⟨y,rfl⟩ j hj
    change ⟪_,iso e hO y⟫ = _
    rw [show dirs e O j = _ from he ⟨j,hj⟩,(iso e hO).inner_map_map]
    exact (mem e hk y).mp y.property ⟨j,hj⟩
  obtain ⟨y,rfl⟩ := (iso e hO).surjective x
  intro hy
  refine ⟨⟨y,(mem e hk y).mpr fun i => ?_⟩,rfl⟩
  have hh := hy i.val i.isLt
  rw [he,(iso e hO).inner_map_map] at hh
  exact hh

theorem factor (F : E →ₗ[ℝ] E) (hs : F.IsSymmetric) :
    process F (dirs e O) k = HaarCompression.lift (embed e hk hO)
      (pull (embed e hk hO) F) := by
  let V := embed e hk hO
  let A := process F (dirs e O) k
  obtain ⟨ha,hb,hc⟩ := structureOf F (dirs e O) k hs
    (by
      intro j hj
      rw [dirs,dite_eq_left (hj.trans_le hk)]
      exact (columns e hO).1 _)
    (by
      intro j hj i hi
      rw [dirs,dite_eq_left (hi.trans (hj.trans_le hk)),dirs,dite_eq_left (hj.trans_le hk)]
      exact (columns e hO).2 (fun he => hi.ne (congrArg Fin.val he)))
  have hp (y : E) : V (adjoint V.toLinearMap (A y)) = A y :=
    project V ((range_iff e hk hO _).mpr (hb y))
  have hv (z : space e hk) : ∀ j < k, ⟪dirs e O j,V z⟫ = 0 :=
    (range_iff e hk hO _).mp ⟨z,rfl⟩
  ext x
  apply ext_inner_right ℝ
  intro y
  change ⟪A x,y⟫ = ⟪V (adjoint V.toLinearMap (F (V (adjoint V.toLinearMap x)))),y⟫
  let P := fun z => V (adjoint V.toLinearMap z)
  have hP (a b : E) : ⟪P a,b⟫ = ⟪a,P b⟫ := by
    change ⟪V.toLinearMap _,b⟫ = ⟪a,V.toLinearMap _⟫
    rw [← adjoint_inner_right V.toLinearMap,← adjoint_inner_left V.toLinearMap]
  change ∀ y, P (process F (dirs e O) k y) = _ at hp
  calc
    _ = ⟪A x,P y⟫ := by rw [← hP,show P (A x) = A x from hp x]
    _ = ⟪A (P x),P y⟫ := by rw [ha,ha,hP x,hp]
    _ = ⟪F (P x),P y⟫ := hc _ _ (hv _) (hv _)
    _ = _ := (hP _ _).symm

theorem norm_pull {F : E →ₗ[ℝ] E} {H : ℝ} (hf : ∀ x, ‖F x‖ ≤ H*‖x‖) (x : G) :
    ‖pull U F x‖ ≤ H*‖x‖ := by
  by_cases hz : ‖pull U F x‖ = 0
  · rw [hz,← U.norm_map x]
    exact (norm_nonneg _).trans (hf _)
  apply le_of_mul_le_mul_left _ ((norm_nonneg _).lt_of_ne (Ne.symm hz))
  rw [← sq,← real_inner_self_eq_norm_sq]
  exact (adjoint_inner_right U.toLinearMap (pull U F x) (F (U x))).le.trans
    ((real_inner_le_norm _ _).trans (by
      change ‖U _‖ * ‖F (U x)‖ ≤ _
      rw [U.norm_map]
      exact mul_le_mul_of_nonneg_left ((hf _).trans_eq (by rw [U.norm_map])) (norm_nonneg _)))

theorem symm_pull {F : E →ₗ[ℝ] E} (hs : F.IsSymmetric) : (pull U F).IsSymmetric := by
  intro x y
  simp only [pull,comp_apply,adjoint_inner_left,adjoint_inner_right]
  exact hs _ _


open SpreadScale
def statistic (F : E →ₗ[ℝ] E) (d i : ℕ) (v : ℕ → E) :=
  spread (process F v i) ((d-i:ℕ):ℝ)/scale (d-i:ℕ) - spread F d/scale d

theorem cont (F : E →ₗ[ℝ] E) (d i : ℕ) : Continuous (statistic F d i) := by
  have hc (j : ℕ) (f : (ℕ → E) → E) (hf : Continuous f) :
      Continuous (fun v => process F v j (f v)) := by
    induction j generalizing f with
    | zero => exact F.continuous_of_finiteDimensional.comp hf
    | succ j ih =>
      have hh := ih (fun v => f v - ⟪v j,f v⟫ • v j) (by fun_prop)
      simp only [process,shrink,mul_apply_eq_comp,Compression.apply]
      have hv : Continuous (fun v : ℕ → E => v j) := continuous_apply _
      exact hh.sub ((hv.inner hh).smul hv)
  let b := stdOrthonormalBasis ℝ E
  have h1 : Continuous (fun v => trace ℝ E (process F v i)) := by
    simp_rw [TraceStep.trace_sum b]
    exact continuous_finsetSum _ (fun j _ => continuous_const.inner (hc i _ continuous_const))
  have h2 : Continuous (fun v => trace ℝ E (process F v i ^ 2)) := by
    simp_rw [TraceStep.trace_sum b,sq,mul_apply_eq_comp]
    exact continuous_finsetSum _ (fun j _ =>
      continuous_const.inner (hc i _ (hc i _ continuous_const)))
  unfold statistic spread
  exact ((h2.div_const _ |>.sub ((h1.div_const _).pow 2)).div_const _).sub continuous_const

end
end GaussianComparison.Quant.HaarCompression
