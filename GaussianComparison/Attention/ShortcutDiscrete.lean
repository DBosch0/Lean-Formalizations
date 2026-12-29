import GaussianComparison.Attention.ShortcutNode

/-! Paper VII, Appendix A. The full rounded finite sum on integer grid indices. -/
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def edgeIndex (i : ℕ) : ℤ := 4*(i:ℤ)-1536

def gridPanel (f : ℤ → ℝ) (j : ℤ) :=
  (7*f j+32*f (j+1)+12*f (j+2)+32*f (j+3)+7*f (j+4))/90

def indexSum (n : ℕ) (f : ℤ → ℝ) :=
  ∑ i ∈ Finset.range n, 4*(1/384:ℝ)*gridPanel f (edgeIndex i)

theorem panel_indices (n : ℕ) (f : ℝ → ℝ) :
    panelSum n (1/384) f = indexSum n (fun i => f (gridPoint i)) := by
  unfold panelSum indexSum
  apply Finset.sum_congr rfl
  intro i _
  unfold booleMean gridPanel panelCentre panelEdge edgeIndex gridPoint
  push_cast
  ring_nf

theorem grid_panel_distance {f g : ℤ → ℝ} {C : ℝ}
    (he : ∀ i, |i| ≤ 1536 → |f i-g i| ≤ C) {i : ℕ} (hi : i < 768) :
    |gridPanel f (edgeIndex i)-gridPanel g (edgeIndex i)| ≤ C := by
  have hx (j : ℤ) (hj : 0 ≤ j) (hk : j ≤ 4) :=
    abs_le.mp (he (edgeIndex i+j) (by unfold edgeIndex; rw [abs_le]; omega))
  have h₀ := hx 0 le_rfl (by decide)
  rw [add_zero] at h₀
  have h₁ := hx 1 (by decide) (by decide)
  have h₂ := hx 2 (by decide) (by decide)
  have h₃ := hx 3 (by decide) (by decide)
  have h₄ := hx 4 (by decide) le_rfl
  unfold gridPanel
  rw [abs_le]
  constructor <;> linarith

theorem index_distance {f g : ℤ → ℝ} {C : ℝ}
    (he : ∀ i, |i| ≤ 1536 → |f i-g i| ≤ C) {n : ℕ} (hn : n = 768) :
    |indexSum n f-indexSum n g| ≤ 8*C := by
  unfold indexSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have heq : 8*C = ∑ _i ∈ Finset.range n, 4*(1/384:ℝ)*C := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hn]
    norm_num
    ring
  rw [heq]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4*(1/384))]
  exact mul_le_mul_of_nonneg_left (grid_panel_distance he ((Finset.mem_range.mp hi).trans_eq hn))
    (by norm_num)

def roundedRule (k : TeacherIndex) :=
  indexSum 768 (fun j => indexSum 768 (fun i => nodeApprox k i j))

attribute [local irreducible] indexSum

theorem rounded_error (k : TeacherIndex) :
    |roundedRule k - teacherRule k| ≤ 64*10^(-18:ℤ) := by
  unfold roundedRule teacherRule tensorRule
  simp only [panel_indices]
  rw [show (64:ℝ)*10^(-18:ℤ) = 8*(8*10^(-18:ℤ)) by norm_num]
  apply index_distance _ rfl
  intro j hj
  exact index_distance (fun i hi => node_accuracy k hi hj) rfl

attribute [local irreducible] teacherRule roundedRule
private theorem combine_rounded {a b c d : ℝ} (h : |a-b| < 10^(-11:ℤ))
    (hh : |b-c| ≤ 0.0000023) (hr : |d-c| ≤ 64*10^(-18:ℤ)) :
    |a-d| < 0.00000231 := by
  rw [abs_sub_comm] at hr
  norm_num at h hr
  linarith [abs_sub_le a b d, abs_sub_le b c d]

theorem rounded_total (k : TeacherIndex) : |k.mean-roundedRule k| < 0.00000231 := by
  have ht : |k.mean - teacherBoxIntegral k.realFn| < 10^(-11 : ℤ) := by
    cases k
    · exact teacher_truncation.1
    · exact teacher_truncation.2
    · exact block_truncation.1
    · exact block_truncation.2
  exact @combine_rounded k.mean (teacherBoxIntegral k.realFn) (teacherRule k) (roundedRule k)
    ht (teacher_rule_error k) (rounded_error k)

def gridCentral (k : TeacherIndex) : ℝ :=
  match k with
  | .tau => 0.06990243
  | .beta => 0.04420349
  | .energy => 0.00778834
  | .third => 0.00158448

def LatticeChecks : Prop := ∀ k, |roundedRule k - gridCentral k| ≤ 0.00000001

private theorem central_bound {a b c : ℝ} (h : |a-b| < 0.00000231)
    (h' : |b-c| ≤ 0.00000001) : |a-c| < 0.00000232 := by
  linarith [abs_sub_le a b c]

theorem moment_from_lattice (h : LatticeChecks) :
    MomentBox (tau teacherLaw) (beta teacherLaw) ∧ 0.0076 ≤ energyMean ∧
      energyMean ≤ 0.008 ∧ 0.0015 ≤ thirdMean := by
  have he (k : TeacherIndex) := abs_lt.mp
    (@central_bound k.mean (roundedRule k) (gridCentral k) (rounded_total k) (h k))
  have ht := he .tau
  have hb := he .beta
  have hi := he .energy
  have hj := he .third
  simp only [TeacherIndex.mean, gridCentral] at ht hb hi hj
  unfold MomentBox
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> linarith

end
end GaussianComparison.Attention.Shortcut
