import GaussianComparison.Attention.ShortcutStripAverage
namespace GaussianComparison.Attention.Shortcut
open Real Set MeasureTheory
noncomputable section

theorem target_magnitude : |targetXX| ≤ 1 ∧ |targetYY| ≤ 1 ∧ |targetXY| ≤ 1 := by
  have hh (f : Fields → ℝ) (hf : ∀ z, |f z| ≤ z.1^2+z.2^2) :
      |∫ z, trueTarget z*f z ∂axisLaw2| ≤ 1 := by
    obtain ⟨hi,hm⟩ := pair_moment_sum (1/4) 2
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun z => ?_)).trans ?_
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (true_unit z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (true_unit z).2).trans (hf z)
    rw [hm,(gaussian_moments 0 (1/4)).1]
    norm_num
  refine ⟨hh (fun z => z.1^2) ?_,hh (fun z => z.2^2) ?_,hh (fun z => z.1*z.2) ?_⟩
  · intro z; rw [abs_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_right (sq_nonneg _)
  · intro z; rw [abs_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_left (sq_nonneg _)
  · intro z; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.1+z.2),sq_nonneg (z.1-z.2)]

def stripTW (q : ℝ) (x y : ℂ) :=
  q*((2*x-y)^2*targetXX+x^2*targetYY-2*(2*x-y)*x*targetXY)

def stripFix (l w : ℂ) :=
  let p := stripSig l*(1-stripSig l)
  p*(1-2*stripSig l)*w + p*targetZ

def stripTeacher (q : ℝ) (x y : ℂ) :=
  stripAvg q 0 0 x y - stripFix (q*(x*(x-y))) (stripTW q x y)

theorem stripTeacher_real (q x y : ℝ) : stripTeacher q x y = ↑(teacherTest q (x,y)) := by
  have hh : stripTW q x y = ↑(targetW q (x,y)) := by simp [stripTW,targetW]
  rw [stripTeacher,hh,show (0:ℂ) = ↑(0:ℝ) by simp,stripAvg_real]
  unfold teacherTest targetCorrection stripFix teacherLogit
  simp only [← Complex.ofReal_sub,← Complex.ofReal_mul,stripSig_real]
  push_cast
  rfl

theorem stripTW_size {q : ℝ} {x y : ℂ} (hq : |q| ≤ 1) (hx : ‖x‖ ≤ 7) (hy : ‖y‖ ≤ 7) :
    ‖stripTW q x y‖ ≤ 1000 := by
  have hh : ‖2*x-y‖ ≤ 21 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]; linarith
  obtain ⟨h₁,h₂,h₃⟩ := target_magnitude
  unfold stripTW
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hq).trans
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul (x^2),norm_mul _ (targetXY:ℂ),norm_mul _ x,norm_mul (2:ℂ),
    norm_pow,norm_pow,Complex.norm_ofNat]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (b := (21^2*1+7^2*1+2*21*7*1:ℝ)) _ (by norm_num)
  gcongr

theorem stripFix_size {l w : ℂ} (hl : |l.im| ≤ 49/32) (hw : ‖w‖ ≤ 1000) :
    ‖stripFix l w‖ ≤ 1004 := by
  obtain ⟨hx,hy,hz⟩ := stripSig_bounds hl
  have hp : ‖stripSig l*(1-stripSig l)‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  have hh : ‖stripSig l*(1-stripSig l)*(1-2*stripSig l)‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans hz
  have ht : ‖(targetZ:ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,targetZ,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_sub targetXX targetXY,target_magnitude.1,target_magnitude.2.2]
  apply (norm_add_le _ _).trans
  rw [norm_mul _ w,norm_mul _ (targetZ:ℂ)]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hh).trans hw)
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans ht)).trans (by norm_num)

theorem position_slices {q : ℝ} (hq : |q| ≤ 1/4) : MeshSlices (positionTest q) := by
  apply StripModel.slices (G := fun x y => stripTeacher q ((1:ℝ)+x) (-(1:ℝ)+y))
  constructor
  · intro x y
    rw [← Complex.ofReal_add,← Complex.ofReal_neg,← Complex.ofReal_add,stripTeacher_real]
    rfl
  · intro f g z hf hg hs
    have h := (logistic_denominator (hs.student (a := 1) (by norm_num) hq)).2
    unfold stripLogit at h
    unfold stripTeacher stripAvg stripFix stripW stripTW stripFactor stripSlope stripSig
    fun_prop (disch := assumption)
  · intro x y h
    obtain ⟨hx,hy,_⟩ := h.shift (a := 1) (by norm_num)
    have hl := h.student (a := 1) (by norm_num) hq
    have hq' : |q| ≤ 1 := by linarith
    apply (norm_sub_le _ _).trans
    exact (add_le_add (stripAvg_size hq' (d := 0) (by norm_num) hx hy
      (by norm_num : ‖(0:ℂ)‖ ≤ 1) hl) (stripFix_size hl (stripTW_size hq' hx hy))).trans
        (by norm_num)

attribute [local irreducible] meshMean

def MeshMultiplier (F : Fields → ℝ) :=
  ∀ ρ, |multiplier ρ F-(1-2*ρ-2*meshMean F)| < 5/10^8

theorem MeshSlices.multiplier_error {F : Fields → ℝ} (h : MeshSlices F)
    (hf : RealEnvelope F) : MeshMultiplier F := by
  intro ρ
  rw [multiplier,sub_sub_sub_cancel_left,abs_sub_comm]
  exact h.total hf (by norm_num : |(2:ℝ)| ≤ 4)

theorem transverse_mesh {q : ℝ} (hq : |q| ≤ 1/4) :
    MeshMultiplier (positionTest q) ∧ MeshMultiplier (residualTest q) :=
  ⟨(position_slices hq).multiplier_error (position_envelope (by linarith)),
    (residual_slices hq).multiplier_error (residual_envelope (by linarith))⟩

theorem semantic_mesh {q d : ℝ} (hq : |q| ≤ 3/4) (hd : |d| ≤ 1) :
    MeshMultiplier (semanticTest q d) :=
  (semantic_slices hq hd).multiplier_error (semantic_test_envelope (by linarith) hd)
end
end GaussianComparison.Attention.Shortcut
