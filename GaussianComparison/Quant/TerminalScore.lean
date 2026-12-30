import GaussianComparison.Quant.KernelFlow
import GaussianComparison.Quant.PooledRisk

namespace GaussianComparison.Quant.TerminalScore
open KernelFlow ProfileSpace ProfileGroup Matrix BlockData Filter Topology
noncomputable section
variable {a h v : ℝ}

structure Evolution (F : space a h v → ℝ) where
  coef : space a h v → Coeff
  kernel : space a h v → Kernel
  same : ∀ x y, (∀ i, x.val (idx i) = y.val (idx i)) → coef x = coef y
  solves : ∀ x, Solves (coef x) (kernel x)
  unique : ∀ x, Unique (coef x)
  start : ∀ x (q r : ℚ), kernel x 0 |(q:ℝ)| |(r:ℝ)| = x.val (.inr (.inr (.inr (q,r))))
  limit : ∀ x, Tendsto (fun t => kernel x t 0 0) atTop (𝓝 (F x))

theorem affinity {F : space a h v → ℝ} (e : Evolution F) (x y z : space a h v)
    (hm : ∀ i, z.val i = (x.val i+y.val i)/2)
    (hf : ∀ i, x.val (idx i) = y.val (idx i)) : (F x+F y)/2 = F z := by
  have hy := e.solves y
  have hz := e.solves z
  rw [← e.same x y hf] at hy
  rw [e.same z x (fun i => by rw [hm,← hf]; ring)] at hz
  refine terminal (e.solves x) hy hz (e.unique x)
    (rational (e.solves x) hy hz ?_) (e.limit x) (e.limit y) (e.limit z)
  intro q r
  rw [e.start,e.start,e.start,hm]

variable {P I : Type*} [Fintype P] [Fintype I]

def energy (W : Matrix P I ℝ) (i : I) := ∑ j, W j i ^ 2

def errors (W E : Matrix P I ℝ) : Matrix P I ℝ :=
  Matrix.of fun j i => Real.sqrt (energy W i / Fintype.card P) * E j i

theorem rescale (T : Matrix P P ℝ) (W E : Matrix P I ℝ) :
    ((errors W E)ᵀ * T * errors W E).trace / (Wᵀ * W).trace =
      ∑ i, (energy W i / ∑ j, energy W j) *
        (bil T (fun j => E j i) (fun j => E j i) / Fintype.card P) := by
  have hw : (Wᵀ * W).trace = ∑ i, energy W i := by
    simp [Matrix.trace,energy,Matrix.mul_apply,sq]
  rw [hw,Matrix.mul_assoc,Matrix.trace,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 ≤ energy W i / Fintype.card P :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  let x := fun j => E j i
  let c := Real.sqrt (energy W i / Fintype.card P)
  change bil T (c • x) (c • x) / _ = _ * (bil T x x / _)
  have he : bil T (c • x) (c • x) = (energy W i / Fintype.card P) * bil T x x := by
    rw [bil,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← sq,show c^2 = _ from Real.sq_sqrt hp]
    rfl
  rw [he]
  ring


def unit (W : Matrix P I ℝ) (i : I) (j : P) :=
  Real.sqrt (Fintype.card P / energy W i) * W j i

omit [Fintype I] in
theorem unit_norm [Nonempty P] (W : Matrix P I ℝ) (i : I) (hi : 0 < energy W i) :
    avg (fun j => unit W i j ^ 2) = 1 := by
  have hp : (0:ℝ) < Fintype.card P := by positivity
  simp only [avg,unit,mul_pow,Real.sq_sqrt (div_nonneg hp.le hi.le),← Finset.mul_sum]
  change (Fintype.card P / energy W i) * energy W i / _ = _
  rw [div_mul_cancel₀ _ hi.ne',div_self hp.ne']

def batch (A : Profile.Data a h v) {r : ℕ} [NeZero r] (W : Matrix A.P (Fin r) ℝ)
    (hw : ∀ i, 0 < energy W i) : PooledRisk.Batch a h v where
  base := A
  r := r
  w := unit W
  hw := fun i => unit_norm W i (hw i)
  t := fun i => energy W i / ∑ j, energy W j
  ht := fun i => div_nonneg (hw i).le (Finset.sum_nonneg fun j _ => (hw j).le)
  hs := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty).ne'

theorem weighted (A : Profile.Data a h v) {r : ℕ} [NeZero r] (W E : Matrix A.P (Fin r) ℝ)
    (hw : ∀ i, 0 < energy W i) :
    ((errors W E)ᵀ * A.T * errors W E).trace / (Wᵀ * W).trace =
      ∑ i : Fin r, (batch A W hw).t i *
        (bil A.T (fun j => E j i) (fun j => E j i) / Fintype.card A.P) :=
  rescale _ _ _

end
end GaussianComparison.Quant.TerminalScore
