import GaussianComparison.Attention.ShortcutDiscrete

/-! Paper VII. Integer numerators for the four finite quadrature certificates. -/
namespace GaussianComparison.Attention.Shortcut
open Real

def integerValue (k : TeacherIndex) (t u i j : ℤ) : ℤ :=
  let x := 2*t*i-(t+u)*j
  let y := 2*u*j-(t+u)*i
  match k with
  | .tau => t
  | .beta => t*i*(i-j)
  | .energy => x^2+y^2
  | .third => 2*t*x^2-2*(t+u)*x*y+2*u*y^2

def integerDenom (k : TeacherIndex) : ℕ :=
  match k with
  | .tau => 100*gridScale
  | .beta => 100*gridScale*384^2
  | .energy => (400*gridScale)^2*384^2
  | .third => (400*gridScale)^3*384^2

def integerFactor (i : ℤ) := gridExp (2*i^2).natAbs

def integerNode (k : TeacherIndex) (i j : ℤ) : ℤ :=
  (integerFactor i : ℤ) * integerFactor j *
    integerValue k (gridTarget (i*(i-j))) (gridTarget (j*(j-i))) i j

def integerPanel (f : ℤ → ℤ) (j : ℤ) :=
  7*f j+32*f (j+1)+12*f (j+2)+32*f (j+3)+7*f (j+4)

def integerSum (n : ℕ) (f : ℤ → ℤ) :=
  ∑ i ∈ Finset.range n, integerPanel f (edgeIndex i)

def integerRule (k : TeacherIndex) :=
  integerSum 768 (fun j => integerSum 768 (fun i => integerNode k i j))

noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem integer_value_exact (k : TeacherIndex) (t u i j : ℤ) :
    nodeValue k (t/(100*(gridScale:ℝ))) (u/(100*(gridScale:ℝ))) (gridPoint i) (gridPoint j) =
      (integerValue k t u i j : ℝ) / integerDenom k := by
  have h := grid_pos
  unfold integerDenom
  generalize gridScale = d at h ⊢
  cases k <;> simp only [nodeValue,integerValue,rowEntry,gridPoint] <;>
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> field_simp <;> ring

def nodeUnit (k : TeacherIndex) := 2/gridPi * gridUnit^2 / integerDenom k

theorem integer_node_exact (k : TeacherIndex) (i j : ℤ) :
    nodeApprox k i j = nodeUnit k * integerNode k i j := by
  unfold nodeApprox readTarget
  rw [integer_value_exact]
  unfold nodeUnit integerNode integerFactor gridFactor decodeGrid
  push_cast
  ring

def panelUnit : ℝ := 4*(1/384)/90

theorem integer_sum_exact (n : ℕ) (f : ℤ → ℤ) (c : ℝ) :
    indexSum n (fun i => c*f i) = panelUnit*c*integerSum n f := by
  unfold indexSum integerSum
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold gridPanel panelUnit integerPanel
  push_cast
  ring

theorem integer_rule_exact (k : TeacherIndex) :
    roundedRule k = panelUnit*(panelUnit*nodeUnit k)*(integerRule k : ℝ) := by
  unfold roundedRule integerRule
  simp only [integer_node_exact, integer_sum_exact]

def integerCentre (k : TeacherIndex) : ℤ :=
  match k with
  | .tau => 6990243
  | .beta => 4420349
  | .energy => 778834
  | .third => 158448

def commonDen (k : TeacherIndex) : ℤ :=
  8640^2 * 314159265358979323846 * (gridScale:ℤ)^2 * integerDenom k

def integerTest (k : TeacherIndex) (z : ℤ) : Prop :=
  |2*10^28*z-integerCentre k*commonDen k| ≤ commonDen k

private theorem integer_centre_eq (k : TeacherIndex) :
    gridCentral k = (integerCentre k:ℝ)/10^8 := by
  cases k <;> norm_num [gridCentral,integerCentre]

private theorem multiplier_eq (k : TeacherIndex) :
    panelUnit*(panelUnit*nodeUnit k) = 2*10^20/(commonDen k:ℝ) := by
  unfold panelUnit nodeUnit commonDen gridPi gridUnit
  push_cast
  ring

theorem integer_check (k : TeacherIndex) (z : ℤ) (h : integerTest k z) :
    |panelUnit*(panelUnit*nodeUnit k)*z-gridCentral k| ≤ 0.00000001 := by
  have hp : 0 < (commonDen k : ℝ) := by
    apply Int.cast_pos.mpr
    cases k <;> decide +kernel
  have hh : |2*10^28*(z:ℝ)-(integerCentre k:ℝ)*commonDen k| ≤ (commonDen k:ℝ) := by
    unfold integerTest at h
    exact_mod_cast h
  rw [multiplier_eq,integer_centre_eq,abs_le]
  rw [abs_le] at hh
  constructor <;> field_simp <;> linarith

theorem lattice_of_integer (h : ∀ k, integerTest k (integerRule k)) : LatticeChecks := by
  intro k
  rw [integer_rule_exact]
  exact integer_check k _ (h k)


/-- Candidate numerators from code/p7_certificate.py. The equality with
the full sums is a separate proof obligation. -/
def candidateNumerator (k : TeacherIndex) : ℤ :=
  match k with
  | .tau => 819671130134859639839973816545259616346704371832242954918932194850816113017662480319685152221773685041380
  | .beta => 76430446045291873106668358291285844444701378071266209053230652092565002678646514866122699089262030144116119680
  | .energy => 2154640428433354202400195590571066909421530450472051900611808985149875663093954947682585600655294977960729071540966953566204553775208535770899200
  | .third => 17533873607520678337345989705227429224383905266422348184288393254678837962163991243600560027088709373256072370029222344700938066133878063801004361321618021336550163069345927296000

theorem candidate_check (k : TeacherIndex) : integerTest k (candidateNumerator k) := by
  unfold integerTest
  cases k <;> decide +kernel

theorem moments_of_numerators (h : ∀ k, integerRule k = candidateNumerator k) :
    MomentBox (tau teacherLaw) (beta teacherLaw) ∧ 0.0076 ≤ energyMean ∧
      energyMean ≤ 0.008 ∧ 0.0015 ≤ thirdMean := by
  apply moment_from_lattice
  apply lattice_of_integer
  intro k
  rw [h k]
  exact candidate_check k

end
end GaussianComparison.Attention.Shortcut
