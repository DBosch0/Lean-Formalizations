import GaussianComparison.Attention.ShortcutNoWrap
import GaussianComparison.Attention.ShortcutGridCheck
import GaussianComparison.Attention.ShortcutQuadratic

/-! Paper VII. Unconditional certificates for Proposition A.1 and Theorem 6.4. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem integer_verified (k : TeacherIndex) : integerRule k = candidateNumerator k := by
  refine rule_of_shells grid_shell_check ?_ k
  intro j
  cases j <;> decide +kernel

theorem grid_verified : LatticeChecks :=
  lattice_of_integer fun k => by rw [integer_verified]; exact candidate_check k

attribute [local irreducible] roundedRule
theorem central_verified (k : TeacherIndex) : |k.mean-gridCentral k| < 0.00000232 := by
  have he {a b c : ℝ} (h : |a-b| < 0.00000231) (h' : |b-c| ≤ 0.00000001) :
      |a-c| < 0.00000232 := by linarith only [abs_sub_le a b c,h,h']
  exact @he k.mean (roundedRule k) (gridCentral k) (rounded_total k) (grid_verified k)

theorem strict_verified :
    0.069894 < tau teacherLaw ∧ tau teacherLaw < 0.069911 ∧
    0.044195 < beta teacherLaw ∧ beta teacherLaw < 0.044212 ∧
    0.0076 < energyMean ∧ energyMean < 0.008 ∧ 0.0015 < thirdMean := by
  have ht := abs_lt.mp (central_verified .tau)
  have hb := abs_lt.mp (central_verified .beta)
  have hi := abs_lt.mp (central_verified .energy)
  have hj := abs_lt.mp (central_verified .third)
  simp only [TeacherIndex.mean,gridCentral] at ht hb hi hj
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem certified_box : MomentBox (tau teacherLaw) (beta teacherLaw) :=
  (moment_from_lattice grid_verified).1

theorem paper_ridge (d : ℝ) :
    let a := 9*tau teacherLaw/4-d
    let b := beta teacherLaw-d
    let e := tau teacherLaw/4-d
    let s := √(16*e) / √(16*a/31)
    let interval := (31*beta teacherLaw-18*tau teacherLaw)/23 < d ∧ d < tau teacherLaw/4
    (bandParams a b e ↔ interval) ∧ (bandParams a b e ∧ a*s*(1+s) < 1 ↔ interval) :=
  ⟨ridge_range certified_box d,basin_ridge_range certified_box d⟩

theorem paper_parameters {α : ℝ} (hl : 2 ≤ α) (hu : α ≤ 4) :
    let a := 9*tau teacherLaw/4-0.02/α
    let b := beta teacherLaw-0.02/α
    let e := tau teacherLaw/4-0.02/α
    let s := √(16*e) / √(16*a/31)
    bandParams a b e ∧ 0.00008129 < 8*a/31-b ∧
      admissible a b e ∧ s ≤ 1.6 ∧ a*s*(1+s) < 0.632 :=
  parameter_box certified_box hl hu

variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v : ∀ d, F d} {N : ℕ → ℕ}

theorem paper_separation {u h : ∀ d, F d} {α p c K : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d) ∧ ⟪v d,h d⟫_ℝ = 0 ∧ ‖h d‖ ≤ K)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 2 ≤ α) (hu : α ≤ 4)
    (hp : 1/2 < p) (hc : 0 < c) (hk : 0 ≤ K) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ escapeSeparated (u d) (v d) (c • v d + h d) α d p b (0.01/((N d:ℝ)/d)) X})
        atTop (𝓝 0) := by
  obtain ⟨hm,hi,hi',hj⟩ := moments_of_numerators integer_verified
  exact gaussian_separation hd hv hN ha hu hm hi hi' hj hp hc hk

end
end GaussianComparison.Attention.Shortcut
