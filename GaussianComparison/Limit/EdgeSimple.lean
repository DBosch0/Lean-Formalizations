/- A polynomial certificate of simple spectrum for real Wishart matrices. -/
import GaussianComparison.Limit.RootCond
open MeasureTheory Real Filter Topology Set Finset Matrix ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
variable {n p : ℕ}

def momentDet {R : Type} [CommRing R] (A : Matrix (Fin p) (Fin p) R) :=
  Matrix.det (Matrix.of fun i j : Fin p => (A^(i.val+j.val)).trace)

theorem momentDet_vandermonde {A : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (h : ∀ k : ℕ, (A^k).trace = ∑ i, d i ^ k) :
    momentDet A = (vandermonde d).det * (vandermonde d).det := by
  have he : (Matrix.of fun i j : Fin p => (A^(i.val+j.val)).trace) =
      (vandermonde d)ᵀ * vandermonde d := by
    ext i j
    rw [Matrix.of_apply,h]; simp [Matrix.mul_apply,vandermonde_apply,pow_add]
  rw [momentDet,he,det_mul,det_transpose]

theorem simple_of_momentDet (X : Matrix (Fin n) (Fin p) ℝ)
    (h : momentDet (Xᵀ * X) ≠ 0) : Function.Injective (Ridge.eig X) := by
  have he (k : ℕ) : ((Xᵀ * X)^k).trace = ∑ i, Ridge.eig X i ^ k := by
    let H := isHermitian_conjTranspose_mul_self X
    change ((Xᴴ * X)^k).trace = _
    conv_lhs => rw [H.spectral_theorem,← map_pow,Matrix.trace_map,diagonal_pow,trace_diagonal]
    rfl
  rw [momentDet_vandermonde he] at h
  exact det_vandermonde_ne_zero_iff.mp (left_ne_zero_of_mul h)

theorem simple_example (hn : p ≤ n) :
    ∃ Y : Matrix (Fin n) (Fin p) ℝ, momentDet (Yᵀ * Y) ≠ 0 := by
  let Y : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j =>
    if i = Fin.castLE hn j then (j.val:ℝ) else 0
  let d := fun j : Fin p => (j.val:ℝ)^2
  have he : Yᵀ * Y = Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.castLE hn i)]
    · by_cases hij : i = j
      · subst j; simp [Y,d,pow_two]
      · simp [Y,hij]
    · intro k _ hk; simp [Y,hk]
    · simp
  have hd : Function.Injective d := by
    intro i j hij
    unfold d at hij
    have hh := (sq_eq_sq₀ (Nat.cast_nonneg (α:=ℝ) i.val) (Nat.cast_nonneg (α:=ℝ) j.val)).mp hij
    exact Fin.ext (by exact_mod_cast hh)
  have hc := det_vandermonde_ne_zero_iff.mpr hd
  refine ⟨Y,?_⟩
  rw [he,momentDet_vandermonde (d:=d) (by intro k; rw [diagonal_pow,trace_diagonal]; rfl)]
  exact mul_ne_zero hc hc

theorem momentDet_map {R : Type} [CommRing R] (f : R →+* ℝ)
    (Y : Matrix (Fin n) (Fin p) R) :
    f (momentDet (Yᵀ * Y)) = momentDet ((Y.map f)ᵀ * Y.map f) := by
  rw [momentDet,momentDet,f.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,Matrix.of_apply]
  have hp := Matrix.map_pow (Yᵀ*Y) f (i.val+j.val)
  rw [Matrix.map_mul] at hp
  change _ = (((Yᵀ.map f) * Y.map f)^(i.val+j.val)).trace
  rw [← hp]
  simp [Matrix.trace]

theorem continuous_momentDet : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ =>
    momentDet (Xᵀ * X)) := by
  unfold momentDet
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
  fun_prop

theorem momentDet_line (Y Z : Matrix (Fin n) (Fin p) ℝ) (hy : momentDet (Yᵀ * Y) ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, momentDet ((Y+t • Z)ᵀ * (Y+t • Z)) ≠ 0 := by
  let M := Matrix.of fun i j => Polynomial.C (Y i j) + Polynomial.X * Polynomial.C (Z i j)
  let P := momentDet (Mᵀ * M)
  have he (t : ℝ) : P.eval t = momentDet ((Y+t • Z)ᵀ * (Y+t • Z)) := by
    have hm : M.map (Polynomial.evalRingHom t) = Y+t • Z := by
      ext i j
      change Polynomial.eval t (Polynomial.C (Y i j) + Polynomial.X * Polynomial.C (Z i j)) = _
      simp; exact mul_comm _ _
    rw [← hm]
    exact momentDet_map (Polynomial.evalRingHom t) M
  have hp : P ≠ 0 := by
    intro hz
    have hh := he 0
    simp [hz] at hh; exact hy hh.symm
  have hh := (Polynomial.finite_setOfPred_isRoot hp).countable.measure_zero volume
  filter_upwards [ae_iff.mpr (show volume {x | ¬ ¬ P.IsRoot x} = 0 by simpa using hh)] with t ht
  rw [← he]
  exact ht
end GaussianComparison.Limit
