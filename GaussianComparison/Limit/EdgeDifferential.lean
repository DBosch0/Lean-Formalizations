/- Directional derivative with the pole moving along with the minimum. -/
import GaussianComparison.Limit.EdgeMoving
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

variable {t : ℝ}

def delta (X H : MatX) := 2*((X *ᵥ dir X) ⬝ᵥ (H *ᵥ dir X))
def dA (X H : MatX) := Hᵀ*X + Xᵀ*H - delta X H • (1 : Matrix (Fin p) (Fin p) ℝ)
def dField (t : ℝ) (X H : MatX) := (H-field t X*dA X H)*R t X

theorem field_diff (ht : 0 < t) (X Y : MatX) :
    field t Y - field t X = (Y-X-field t Y*(A t Y-A t X))*R t X := by
  have hh : field t Y * A t Y = Y := by rw [field,Matrix.mul_assoc,RA ht,Matrix.mul_one]
  rw [Matrix.mul_sub,hh,show Y-X-(Y-field t Y*A t X) = field t Y*A t X-X by abel,
    Matrix.sub_mul,Matrix.mul_assoc,AR ht,Matrix.mul_one]
  rfl

theorem A_diff (t : ℝ) (X H : MatX) (s : ℝ) :
    A t (X+s • H)-A t X = s • (Hᵀ*X + Xᵀ*H) + s^2 • (Hᵀ*H) -
      (low (X+s • H)-low X) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  simp only [A,pole,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_add,sub_smul,pow_two]
  abel

theorem A_derivative (t : ℝ) (X H : MatX)
    (hd : DifferentiableAt ℝ (fun s : ℝ => low (X+s • H)) 0) :
    HasDerivAt (fun s : ℝ => A t (X+s • H)) (dA X H) 0 := by
  have hh := hasDerivAt_id' (0:ℝ)
  have he := (((hh.smul_const (Hᵀ*X + Xᵀ*H)).add
    ((hh.pow 2).smul_const (Hᵀ*H))).sub
      (((low_diff X H hd).sub_const (low X)).smul_const (1 : Matrix (Fin p) (Fin p) ℝ))).add_const (A t X)
  have hf : (fun s : ℝ => A t (X+s • H)) = fun s =>
      (s • (Hᵀ*X + Xᵀ*H) + s^2 • (Hᵀ*H) - (low (X+s • H)-low X) •
        (1 : Matrix (Fin p) (Fin p) ℝ)) + A t X := by
    funext s
    rw [← A_diff, sub_add_cancel]
  rw [hf]
  simpa only [dA,delta,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,zero_mul,one_smul,zero_smul,add_zero] using! he

private theorem tprod {l : Filter ℝ} {a b c : ℕ}
    {f : ℝ → Matrix (Fin a) (Fin b) ℝ} {g : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {u : Matrix (Fin a) (Fin b) ℝ} {v : Matrix (Fin b) (Fin c) ℝ}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun s => f s * g s) l (𝓝 (u*v)) := by
  have hc : Continuous (fun z : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
    z.1 * z.2) := continuous_fst.matrix_mul continuous_snd
  exact (hc.tendsto (u,v)).comp (hf.prodMk_nhds hg)

theorem field_derivative (ht : 0 < t) (X H : MatX)
    (hd : DifferentiableAt ℝ (fun s : ℝ => low (X+s • H)) 0) :
    HasDerivAt (fun s : ℝ => field t (X+s • H)) (dField t X H) 0 := by
  have ha := (hasDerivAt_iff_tendsto_slope_zero.mp (A_derivative t X H hd))
  simp only [zero_add,zero_smul,add_zero] at ha
  have hf : Tendsto (fun s : ℝ => field t (X+s • H)) (𝓝[≠] 0) (𝓝 (field t X)) := by
    have hc : Continuous (fun s : ℝ => field t (X+s • H)) :=
      (continuous_field ht).comp (by fun_prop : Continuous (fun s : ℝ => X+s • H))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine (tprod (tendsto_const_nhds (x:=H) |>.sub (tprod hf ha))
    (tendsto_const_nhds (x:=R t X))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  simp only [zero_add,zero_smul,add_zero,field_diff ht,add_sub_cancel_left]
  rw [← Matrix.smul_mul,smul_sub _ (s • H),inv_smul_smul₀ hs',Matrix.mul_smul]

theorem coord_derivative (ht : 0 < t) (X H : MatX)
    (hd : DifferentiableAt ℝ (fun s : ℝ => low (X+s • H)) 0) (i : Fin n) (j : Fin p) :
    HasDerivAt (fun s : ℝ => field t (X+s • H) i j) (dField t X H i j) 0 := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (field_derivative ht X H hd)
  have hc : Continuous (fun M : MatX => M i j) := by fun_prop
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact (hc.tendsto _).comp h
end GaussianComparison.Limit.Edge
