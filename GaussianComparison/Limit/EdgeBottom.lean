/- The bottom singular value is Lipschitz. The derivative of its square is obtained
by touching it from above with a fixed Rayleigh quotient. -/
import GaussianComparison.Limit.SpecLaw
import GaussianComparison.Gaussian.OpNormMoments
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

def idx (X : MatX) := (exists_min_image univ (Ridge.eig X) univ_nonempty).choose
def low (X : MatX) := Ridge.eig X (idx X)
def dir (X : MatX) := evec (isHermitian_conjTranspose_mul_self X) (idx X)

theorem low_le (X : MatX) (i : Fin p) : low X ≤ Ridge.eig X i :=
  (exists_min_image univ (Ridge.eig X) univ_nonempty).choose_spec.2 i (mem_univ i)

theorem low_nn (X : MatX) : 0 ≤ low X := Ridge.eig_nonneg ..

theorem dir_unit (X : MatX) : dir X ⬝ᵥ dir X = 1 := by
  unfold dir; rw [evec_dot,ite_eq_left rfl]

theorem eigen (X : MatX) : (Xᵀ*X) *ᵥ dir X = low X • dir X :=
  mulVec_evec (isHermitian_conjTranspose_mul_self X) _

theorem attained (X : MatX) : (X *ᵥ dir X) ⬝ᵥ (X *ᵥ dir X) = low X := by
  rw [← vecMul_transpose X (dir X),← dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,
    eigen,dotProduct_smul,dir_unit,smul_eq_mul,mul_one]

theorem low_rayleigh (X : MatX) {v : Fin p → ℝ} (hv : v ⬝ᵥ v = 1) :
    low X ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
  let H := isHermitian_conjTranspose_mul_self X
  have he : v ⬝ᵥ ((Xᴴ * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
    rw [conjTranspose_eq_transpose_of_trivial,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rw [← he,quad_evec H]
  conv_lhs => rw [← mul_one (low X),← hv,sq_evec H,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (low_le X i) (sq_nonneg _)

theorem dir_abs (X : MatX) (i : Fin p) : |dir X i| ≤ 1 := by
  have h := abs_le_enrm (dir X) i
  have hu := dir_unit X
  rw [dotProduct,← enrm_mul_self] at hu
  nlinarith [enrm_nonneg (dir X)]

theorem low_sqrt_sub (X Y : MatX) : √(low X) - √(low Y) ≤ (√n*p)*‖X-Y‖ := by
  let u := dir Y
  let v := (X-Y) *ᵥ u
  have hv : enrm v ≤ √n * (p*‖X-Y‖) := by
    apply (enrm_le_sqrt_mul_norm _).trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    change |∑ j, (X-Y) i j * u j| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb := sum_le_card_nsmul (univ : Finset (Fin p)) (fun j => |(X-Y) i j * u j|) ‖X-Y‖
      (fun j _ => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (dir_abs Y j)).trans
          (by simpa only [Real.norm_eq_abs] using
            (Matrix.norm_apply_le_norm (X-Y) (i:=i) (j:=j))))
    simpa using hb
  have he : enrm (Y *ᵥ u) = √(low Y) := by
    rw [← attained Y]; simp [u,enrm,dotProduct,pow_two]
  have hx : √(low X) ≤ enrm (X *ᵥ u) := by
    have hh := Real.sqrt_le_sqrt (low_rayleigh X (dir_unit Y))
    simpa [enrm,u,dotProduct,pow_two] using hh
  have hh : enrm (X *ᵥ u) ≤ enrm v + enrm (Y *ᵥ u) := by
    have h := norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (Y *ᵥ u) : EuclideanSpace ℝ (Fin n))
    rw [norm_eq_enrm,norm_eq_enrm,norm_eq_enrm] at h
    simpa [v,Matrix.sub_mulVec] using h
  rw [he] at hh
  linarith

theorem low_lip : LipschitzWith ⟨√n*p,by positivity⟩ (fun X : MatX => √(low X)) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq,dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨low_sqrt_sub X Y,by rw [norm_sub_rev]; exact low_sqrt_sub Y X⟩

theorem continuous_low : Continuous (low (n:=n) (p:=p)) := by
  have he : (fun X : MatX => √(low X)) ^ 2 = low := funext fun X => Real.sq_sqrt (low_nn X)
  rw [← he]; exact low_lip.continuous.pow 2

theorem low_diff (X H : MatX) (hd : DifferentiableAt ℝ (fun s : ℝ => low (X+s • H)) 0) :
    HasDerivAt (fun s : ℝ => low (X+s • H)) (2*((X *ᵥ dir X) ⬝ᵥ (H *ᵥ dir X))) 0 := by
  let f := fun s : ℝ => low (X+s • H)
  let g := fun s : ℝ => ((X+s • H) *ᵥ dir X) ⬝ᵥ ((X+s • H) *ᵥ dir X)
  have he : IsLocalMin (fun s => g s-f s) 0 := by
    refine Eventually.of_forall fun s => ?_
    have h : g 0 = f 0 := by simp [g,f,attained]
    change g 0 - f 0 ≤ g s-f s
    rw [h,sub_self]
    exact sub_nonneg.mpr (low_rayleigh _ (dir_unit X))
  have hg : HasDerivAt g (2*((X *ᵥ dir X) ⬝ᵥ (H *ᵥ dir X))) 0 := by
    let u := X *ᵥ dir X
    let v := H *ᵥ dir X
    have hh : g = fun s => u ⬝ᵥ u + s*(v ⬝ᵥ u) + (s*(u ⬝ᵥ v) + s*(s*(v ⬝ᵥ v))) := by
      funext s
      simp only [u,v,g,add_mulVec,smul_mulVec,dotProduct_add,add_dotProduct,
        smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_add]
    rw [hh]
    have h := hasDerivAt_id' (0:ℝ)
    convert (((h.mul_const (v ⬝ᵥ u)).const_add (u ⬝ᵥ u)).add
      ((h.mul_const (u ⬝ᵥ v)).add (h.mul (h.mul_const (v ⬝ᵥ v))))) using 1
    simp [dotProduct_comm v u,u,v,two_mul]
  have heq := he.hasDerivAt_eq_zero (hg.sub hd.hasDerivAt)
  rw [sub_eq_zero.mp heq]
  exact hd.hasDerivAt

end GaussianComparison.Limit.Edge
