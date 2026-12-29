import GaussianComparison.Attention.ShortcutStripFactors
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {a q d : ℝ} {T : Fields → ℝ} {G : ℂ → ℂ → ℂ} {x y : ℂ}

def stripW (q d : ℝ) (p z : ℂ) :=
  q*((2*p-z)^2+p^2)/4 + q*d^2*(3*p-z)^2

def stripAvg (q d : ℝ) (t p z : ℂ) :=
  stripSlope t (q*(p*(p-z)))*stripW q d p z +
  stripFactor t (q*(p*(p-z)))*meanZ d

theorem stripAvg_real (q d t p z : ℝ) : stripAvg q d t p z = ↑(avgTest q t d (p,z)) := by
  unfold stripAvg avgTest teacherLogit meanW stripW
  simp only [← Complex.ofReal_sub,← Complex.ofReal_mul,stripFactor_real,stripSlope_real]
  push_cast
  rfl

theorem stripW_size (hq : |q| ≤ 1) (hd : |d| ≤ 1) (hx : ‖x‖ ≤ 7) (hy : ‖y‖ ≤ 7) :
    ‖stripW q d x y‖ ≤ 1000 := by
  have hh : ‖2*x-y‖ ≤ 21 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]; linarith
  have hi : ‖3*x-y‖ ≤ 28 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]; linarith
  have hs : ‖(2*x-y)^2+x^2‖ ≤ 490 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow,norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,pow_le_pow_left₀ (norm_nonneg _) hx 2]
  unfold stripW
  apply (norm_add_le _ _).trans
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (b := (1*490/4+1*1^2*28^2:ℝ)) _ (by norm_num)
  gcongr

theorem stripAvg_size {t : ℂ} (hq : |q| ≤ 1) (hd : |d| ≤ 1) (hx : ‖x‖ ≤ 7) (hy : ‖y‖ ≤ 7)
    (ht : ‖t‖ ≤ 1) (hs : |((q:ℂ)*(x*(x-y))).im| ≤ 49/32) :
    ‖stripAvg q d t x y‖ ≤ 3010 := by
  have hz : ‖(meanZ d:ℂ)‖ ≤ 5 := by
    rw [Complex.norm_real,Real.norm_eq_abs,meanZ,abs_of_nonneg (by positivity)]
    nlinarith [abs_le.mp hd]
  obtain ⟨h₁,h₂⟩ := strip_factors ht hs
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h₂ (stripW_size hq hd hx hy) (norm_nonneg _) (by norm_num))
    (mul_le_mul h₁ hz (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem StripAxis.average (h : StripAxis a q T G) (hq : |q| ≤ 1) (hd : |d| ≤ 1) :
    MeshSlices (fun z => avgTest q (T z) d (axisShift a z)) := by
  apply StripModel.slices (G := fun x y => stripAvg q d (G x y) (a+x) (-a+y))
  constructor
  · intro x y
    rw [h.target,← Complex.ofReal_add,← Complex.ofReal_neg,← Complex.ofReal_add,stripAvg_real]
    rfl
  · intro f g z hf hg hs
    obtain ⟨h₁,h₂⟩ := h.factors hf hg hs
    unfold stripAvg
    exact (h₂.mul (show DifferentiableAt ℂ (fun w => stripW q d (a+f w) (-a+g w)) z by
      unfold stripW; fun_prop)).add (h₁.mul_const _)
  · intro x y hs
    obtain ⟨hx,hy,_⟩ := hs.shift h.small
    exact (stripAvg_size hq hd hx hy (h.bound hs) (h.safe hs)).trans (by norm_num)

theorem semantic_slices (hq : |q| ≤ 3/4) (hd : |d| ≤ 1) : MeshSlices (semanticTest q d) := by
  have ht := (semantic_strip hq).average (by linarith) hd
  rw [show axisShift 0 = id by funext z; simp [axisShift]] at ht
  exact ht

theorem residual_slices (hq : |q| ≤ 1/4) : MeshSlices (residualTest q) :=
  (shifted_strip (a := 1) (by norm_num) hq).average (by linarith) (by norm_num)
end
end GaussianComparison.Attention.Shortcut
