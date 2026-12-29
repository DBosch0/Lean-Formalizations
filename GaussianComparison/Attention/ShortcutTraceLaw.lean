import GaussianComparison.Attention.ShortcutOrientation
import Mathlib.Analysis.InnerProductSpace.Trace

namespace GaussianComparison.Attention.Shortcut
open Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M A : E →L[ℝ] E} {v u x : E} {l : ℝ}

def tracePower (M : E →L[ℝ] E) (k : ℕ) :=
  LinearMap.trace ℝ E (M.toLinearMap ^ k) / finrank ℝ E

structure TraceLaw (Z : ℕ → ℝ) (l d : ℝ) : Prop where
  start : Z 0 = 1
  pos : ∀ k, 0 < Z k
  lo : ∀ k, 0.4*Z k ≤ Z (k+1)
  hi : ∀ k, Z (k+1) ≤ l*Z k
  edge : ∀ k, Z k ≤ l^k/d + 1.0525^k

theorem trace_power_sum (h : M.toLinearMap.IsSymmetric) (k : ℕ) :
    tracePower M k = (∑ i, (h.eigenvalues rfl i)^k) / finrank ℝ E := by
  rw [tracePower,LinearMap.trace_eq_sum_inner _ (h.eigenvectorBasis rfl)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (M.toLinearMap ^ k) (h.eigenvectorBasis rfl i) =
      (h.eigenvalues rfl i)^k • (h.eigenvectorBasis rfl i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h.apply_eigenvectorBasis,smul_smul,pow_succ]
      rfl
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (h.eigenvectorBasis rfl).orthonormal.norm_eq_one i]
  ring

theorem trace_power_edge (h : Leading M l (1.0525/l) x) (k : ℕ)
    (hd : 0 < finrank ℝ E) :
    tracePower M k ≤ l^k/finrank ℝ E + 1.0525^k := by
  have hp := zero_lt_one.trans h.expands
  let b := stdOrthonormalBasis ℝ E
  have hi (i : Fin (finrank ℝ E)) :
      ⟪b i,(M.toLinearMap ^ k) (b i)⟫_ℝ ≤ l^k*⟪b i,x⟫_ℝ^2 + 1.0525^k := by
    have ht := (h.test_tail (b.orthonormal.norm_eq_one i) (b i) k)
    have he : flight M l k (b i) = (l^k)⁻¹ • ((M.toLinearMap ^ k) (b i)) := by
      rw [flight,← map_smul (M.toLinearMap ^ k),pow_apply_eq_iterate]
      rfl
    rw [he,real_inner_smul_right,real_inner_comm x,← sq,b.orthonormal.norm_eq_one i,
      mul_one,div_pow,← div_eq_inv_mul] at ht
    have hh := (div_le_iff₀ (pow_pos hp k)).mp
      (sub_le_iff_le_add.mp (abs_le.mp ht).2)
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')] at hh
    rw [real_inner_comm x (b i)]
    linarith
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  have hs := b.sum_sq_norm_inner_right x
  simp only [Real.norm_eq_abs,sq_abs,h.unit,one_pow] at hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hs,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [tracePower,LinearMap.trace_eq_sum_inner _ b,div_le_iff₀ (by positivity),
    add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith


theorem MarginInputs.trace_law (h : MarginInputs M A v u)
    (hx : SeparatedMode M v 1.05375 1.070 1.0525 0.05 l x)
    (hd : 0 < finrank ℝ E) :
    TraceLaw (tracePower M) l (finrank ℝ E) := by
  let hs := h.off.symm
  have hi (i : Fin (finrank ℝ E)) : 0.4 ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ l := by
    let y := hs.eigenvectorBasis rfl i
    have hy : ‖y‖ = 1 := (hs.eigenvectorBasis rfl).orthonormal.norm_eq_one _
    have he : M y = (hs.eigenvalues rfl i) • y := hs.apply_eigenvectorBasis rfl i
    have ha := h.lower y
    have hb := hx.leading.bound y
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hy] at ha
    rw [he,norm_smul,Real.norm_eq_abs,hy] at hb
    constructor <;> linarith [le_abs_self (hs.eigenvalues rfl i)]
  have hh (k : ℕ) : 0.4*tracePower M k ≤ tracePower M (k+1) ∧
      tracePower M (k+1) ≤ l*tracePower M k := by
    rw [trace_power_sum hs,trace_power_sum hs,← mul_div_assoc,← mul_div_assoc,
      Finset.mul_sum,Finset.mul_sum]
    constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
      apply Finset.sum_le_sum <;> intro i _ <;> rw [pow_succ'] <;>
      exact mul_le_mul_of_nonneg_right (by linarith [(hi i).1,(hi i).2])
        (pow_nonneg (by linarith [(hi i).1]) _)
  have h0 : tracePower M 0 = 1 := by
    rw [trace_power_sum hs]
    simp [div_self (show (finrank ℝ E:ℝ) ≠ 0 by positivity)]
  refine ⟨h0,?_,fun k => (hh k).1,fun k => (hh k).2,fun k => trace_power_edge hx.leading k hd⟩
  intro k
  induction k with
  | zero => rw [h0]; norm_num
  | succ k ih => exact lt_of_lt_of_le (by positivity) (hh k).1

end
end GaussianComparison.Attention.Shortcut
