/-
Paper V, `app:cavity`: the truncation of quadratic losses (`lem:huber`, proved in `HuberIn.lean`) and the law `gInf` of an
infinite family of standard Gaussians. The cavity argument itself is in the files `Cav*.lean`.
-/
import GaussianComparison.Cascade.Product

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-! ### Truncation of quadratic losses -/

/-- `h_T(s) = s²/2` for `s ≤ T`, and `Ts − T²/2` for `s > T`. -/
def hTr (T s : ℝ) : ℝ := if s ≤ T then s ^ 2 / 2 else T * s - T ^ 2 / 2

/-- `u_T(y) = h_T(|H^{1/2}y|)`. -/
def uTr (H : KM k) (T : ℝ) (y : Fin k → ℝ) : ℝ := hTr T √(y ⬝ᵥ (H *ᵥ y))

-- `lem_huber` (`lem:huber`) is proved in `HuberIn.lean` (free energies `fnu_gap` in `Huber.lean`; inner functionals
-- `tinQ_gap`, from `ruelle_log`, in `HuberIn.lean`).


/-- An infinite family of independent standard Gaussians. -/
def gInf (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => ProbabilityTheory.gaussianReal 0 1

end GaussianComparison.Cascade
