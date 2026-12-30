import GaussianComparison.Quant.Trajectory

/-! The matrix Haar law and the successive constrained minimisers. -/
namespace GaussianComparison.Quant.HaarPath
open Variational Trajectory FreshDirection MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    {O : Matrix (Fin n) (Fin n) ℝ}

theorem columns (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Orthonormal ℝ (fun j => act e O (e j)) := by
  have hc (i j : Fin n) : ⟪e i,act e O (e j)⟫ = O i j := by
    have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j)
      ((LinearMap.toMatrix e.toBasis e.toBasis).apply_symm_apply O)
    simpa [act,LinearMap.toMatrix_apply,e.coe_toBasis_repr_apply,e.repr_apply_apply] using he
  have ht : O.transpose * O = 1 := by simpa [Matrix.star_eq_conjTranspose] using h.1
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [← e.sum_inner_mul_inner]
  simp_rw [fun k => show ⟪act e O (e i),e k⟫ = O k i by rw [real_inner_comm,hc],hc]
  exact (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) ht).trans Matrix.one_apply

def dirs (O : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :=
  if hi : i < n then act e O (e ⟨i,hi⟩) else 0

variable (m : MetricData E) (rd : ℝ → ℝ)
theorem frame (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hs : m.S = ⊤) (hq : m.q = 0) {i : ℕ} (hi : i ≤ n) : Frame m (dirs e O) i := by
  intro j hj
  have hjn := hj.trans_le hi
  rw [dirs,dite_eq_left hjn,hs,hq]
  refine ⟨Submodule.mem_top,inner_zero_right _,(columns e h).1 ⟨j,hjn⟩,fun k hk => ?_⟩
  rw [dirs,dite_eq_left (hk.trans hjn)]
  exact (columns e h).2 (show (⟨k,hk.trans hjn⟩ : Fin n) ≠ ⟨j,hjn⟩ from
    fun he => hk.ne (congrArg Fin.val he))

variable [FiniteDimensional ℝ E]

theorem exhausted (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (constraints m rd (dirs e O) n).S = ⊥ := by
  have hs := (columns e h).linearIndependent.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis e.toBasis).symm
  apply eq_bot_iff.mpr
  intro x hx
  have hx' := ((active m rd (dirs e O) n x).mp hx).2
  have hl : Submodule.span ℝ (Set.range fun j => act e O (e j)) ≤
      LinearMap.ker (innerₗ E x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪x,act e O (e j)⟫ = 0
    rw [real_inner_comm]
    simpa [dirs,j.isLt] using hx' j.val j.isLt
  rw [hs] at hl
  exact inner_self_eq_zero.mp (show ⟪x,x⟫ = 0 from hl (Submodule.mem_top (x:=x)))

theorem final_target (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hs : m.S = ⊤) (hq : m.q = 0) {z : ℝ} (hz : 0 ≤ z) :
    (path m rd (dirs e O) n).target z = (path m rd (dirs e O) n).fixed := by
  have hc := current m rd _ (frame e m h hs hq le_rfl)
  rw [(hc.2 z hz).1,hc.1]
  have hf := feasible (constraints m rd (dirs e O) n) hz
  rw [exhausted e m rd h,Submodule.mem_bot] at hf
  exact sub_eq_zero.mp hf

def pastVec {k : ℕ} (x : Fin k → E) (i : ℕ) := if hi : i < k then x ⟨i,hi⟩ else 0

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurable_dirs (i : ℕ) :
    Measurable (fun O => dirs e O i) := by
  by_cases hi : i < n
  · simp only [dirs,hi,↓reduceDIte]
    let L := (LinearMap.applyₗ (e ⟨i,hi⟩)).comp
      (LinearMap.toMatrix e.toBasis e.toBasis).symm.toLinearMap
    exact L.continuous_of_finiteDimensional.measurable
  simp [dirs,hi]

theorem resample {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (h : Limit.IsHaarO n η)
    {k : ℕ} (hk : k < n) (S : Submodule ℝ E)
    (hS : ∀ x ∈ S, ∀ i : Fin k, ⟪e (i.castLE hk.le),x⟫ = 0)
    (b : OrthonormalBasis (Fin (n-k)) ℝ S)
    {Z : Type*} [MeasurableSpace Z] (F : State E → E → Z)
    (hf : Measurable (fun p : (Fin k → E) × E => F (path m rd (pastVec p.1) k) p.2)) :
    IdentDistrib (fun O => F (path m rd (dirs e O) k) (dirs e O k))
      (fun t : Matrix (Fin n) (Fin n) ℝ × S =>
        F (path m rd (dirs e t.1) k) (act e t.1 ↑(DirectionLaw.direction t.2)))
      η (η.prod (stdGaussian S)) := by
  have := h.prob
  let v := fun i : Fin k => e (i.castLE hk.le)
  have hv (i : Fin k) : ⟪v i,e ⟨k,hk⟩⟫ = 0 :=
    e.orthonormal.2 (fun he => i.isLt.ne (congrArg Fin.val he))
  have hh (A : Matrix (Fin n) (Fin n) ℝ) :
      path m rd (pastVec (history (act e) v A)) k = path m rd (dirs e A) k := by
    apply history_eq
    intro j hj
    simp [pastVec,history,v,dirs,hj,hj.trans hk]
  have hd := fresh (haar e h) v (e.orthonormal.1 ⟨k,hk⟩) hv S hS b (Nat.sub_pos_of_lt hk)
    (fun x y => F (path m rd (pastVec x) k) y) hf (act_meas e)
  simp only [hh] at hd
  simp only [show ∀ A, dirs e A k = act e A (e ⟨k,hk⟩) from fun A => by simp [dirs,hk]]
  exact hd
end
end GaussianComparison.Quant.HaarPath
