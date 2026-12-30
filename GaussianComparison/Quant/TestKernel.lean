import GaussianComparison.Quant.TraceStep

namespace GaussianComparison.Quant.TestKernel
open Variational PathGram Set
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : MetricData E) (T : E →ₗ[ℝ] E) (p : ℝ)

def err (z : ℝ) := Q m z - m.w
def K (z t : ℝ) := ⟪err m z,T (err m t)⟫ / p

theorem start (hs : m.S = ⊤) : Q m 0 = m.w := by
  have hx : m.w - m.q ∈ m.S := by rw [hs]; exact Submodule.mem_top
  apply ((minimum m le_rfl hx).2.2.mp _).symm
  have h := (minimum m le_rfl hx).2.1
  have he : obj m 0 m.w = 0 := by simp [obj]
  exact le_antisymm (he.le.trans (by
    simpa [obj] using (mul_nonneg m.pos.le (sq_nonneg _)).trans (m.lower (Q m 0-m.w)))) h

theorem initial (hs : m.S = ⊤) {z : ℝ} (hz : 0 ≤ z) :
    err m z = (-z) • M m z m.w ∧
    energy m p z = z*m.H m.w (M m z m.w)/p := by
  have he : Q m z - m.w = (-z) • M m z m.w := by
    simpa [start m hs] using diff m hz le_rfl
  refine ⟨he,?_⟩
  have hx : Q m z ∈ m.S := by rw [hs]; exact Submodule.mem_top
  rw [energy,expand,stationary m hz hx]
  have hh := congrArg (m.H m.w) he
  rw [map_sub,map_smul,smul_eq_mul] at hh
  congr 1
  linarith

theorem initial_test (hs : m.S = ⊤) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    K m T p z t = z*t*⟪M m z m.w,T (M m t m.w)⟫/p := by
  rw [K,(initial m p hs hz).1,(initial m p hs ht).1,map_smul,real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem symmetric (h : T.IsSymmetric) (z t : ℝ) : K m T p z t = K m T p t z := by
  rw [K,K,← h,real_inner_comm]

theorem derivative (t : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (fun y => K m T p y t) (-⟪M m z (Q m z),T (err m t)⟫/p) (Ici 0) z := by
  let L := (innerₗ E (T (err m t))).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivWithinAt z ((Variational.derivative m hz).sub_const m.w)
  rw [map_neg] at h
  have he : (fun y => K m T p y t) = fun y => L (Q m y - m.w)/p := by
    ext y
    rw [K,real_inner_comm]
    rfl
  rw [he,real_inner_comm]
  exact h.div_const p

theorem divided (t : ℝ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    dd (fun x => K m T p x t) z y = -⟪M m z (Q m y),T (err m t)⟫/p := by
  unfold dd
  split
  · subst y
    exact (derivative m T p t hz).derivWithin (uniqueDiffOn_Ici 0 z hz)
  rename_i hn
  simp only [K]
  rw [← sub_div,← inner_sub_left,err,err,sub_sub_sub_cancel_right,
    diff m hz hy,real_inner_smul_left,← neg_sub z y,div_right_comm,neg_mul,neg_div,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

theorem drift (t b : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    derivWithin (fun x => K m T p x t) (Ici 0) z - b*dd (fun x => K m T p x t) z 0 =
      ⟪M m z (b • Q m 0 - Q m z),T (err m t)⟫/p := by
  rw [(derivative m T p t hz).derivWithin (uniqueDiffOn_Ici 0 z hz),divided m T p t hz le_rfl,
    map_sub,map_smul,inner_sub_left,real_inner_smul_left]
  ring

theorem increment (h : T.IsSymmetric) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t)
    {u : E} (hu : u ∈ m.S) (hn : u ≠ 0) {x : E} (hx : x-m.q ∈ m.S) :
    let c := fun y => (⟪u,x⟫-⟪u,Q m y⟫)/⟪u,M m y u⟫
    K (pin m u x) T p z t - K m T p z t =
      (c z*⟪M m z u,T (err m t)⟫ + c t*⟪M m t u,T (err m z)⟫ +
        c z*c t*⟪M m z u,T (M m t u)⟫)/p := by
  intro c
  have he (y : ℝ) (hy : 0 ≤ y) : err (pin m u x) y = err m y + c y • M m y u := by
    change Q (pin m u x) y - m.w = _
    rw [(update m hy hu hn hx).1,add_sub_right_comm]
    rfl
  rw [K,K,he _ hz,he _ ht,map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    ← h (err m z) (M m t u),real_inner_comm (M m t u) (T (err m z))]
  ring
end
end GaussianComparison.Quant.TestKernel
