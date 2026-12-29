import GaussianComparison.Attention.ShortcutStripModel
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section

def stripSig (z : ℂ) := (1+Complex.exp (-z))⁻¹
def stripFactor (t z : ℂ) := (stripSig z-t)*(stripSig z*(1-stripSig z))
def stripSlope (t z : ℂ) := (stripSig z*(1-stripSig z))^2 +
  (stripSig z-t)*(stripSig z*(1-stripSig z)*(1-2*stripSig z))

theorem stripSig_real (x : ℝ) : stripSig x = ↑(sigmoid x) := by
  simp [stripSig,sigmoid_def,Complex.ofReal_exp]

theorem stripFactor_real (t x : ℝ) : stripFactor t x = ↑(logisticFactor t x) := by
  simp [stripFactor,logisticFactor,stripSig_real]

theorem stripSlope_real (t x : ℝ) : stripSlope t x = ↑(logisticSlope t x) := by
  simp [stripSlope,logisticSlope,stripSig_real]

theorem stripSig_bounds {z : ℂ} (hz : |z.im| ≤ 49/32) :
    ‖stripSig z‖ ≤ 1 ∧ ‖1-stripSig z‖ ≤ 1 ∧ ‖1-2*stripSig z‖ ≤ 1 := by
  obtain ⟨hp,hn⟩ := logistic_denominator hz
  have hh : ‖stripSig z-1/2‖ ≤ 1/2 := halfplane_sigmoid hp hn
  have he : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  refine ⟨by linarith [norm_le_norm_sub_add (stripSig z) (1/2:ℂ)],?_,?_⟩
  · rw [show 1-stripSig z = 1/2-(stripSig z-1/2) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [show 1-2*stripSig z = -2*(stripSig z-1/2) by ring,norm_mul,norm_neg,Complex.norm_ofNat]
    linarith

theorem strip_factors {t z : ℂ} (ht : ‖t‖ ≤ 1) (hz : |z.im| ≤ 49/32) :
    ‖stripFactor t z‖ ≤ 2 ∧ ‖stripSlope t z‖ ≤ 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := stripSig_bounds hz
  have ha : ‖stripSig z-t‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hb : ‖stripSig z*(1-stripSig z)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂
  have hc : ‖stripSig z*(1-stripSig z)*(1-2*stripSig z)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans h₃
  constructor
  · rw [stripFactor,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha
  · apply (norm_add_le _ _).trans
    rw [norm_pow,norm_mul (stripSig z-t)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2,
      mul_le_of_le_one_right (norm_nonneg (stripSig z-t)) hc]

theorem strip_factor_holo {t l : ℂ → ℂ} {z : ℂ} (ht : DifferentiableAt ℂ t z)
    (hl : DifferentiableAt ℂ l z) (hz : |(l z).im| ≤ 49/32) :
    DifferentiableAt ℂ (fun w => stripFactor (t w) (l w)) z ∧
    DifferentiableAt ℂ (fun w => stripSlope (t w) (l w)) z := by
  have he : DifferentiableAt ℂ (fun w => stripSig (l w)) z := by
    unfold stripSig
    fun_prop (disch := exact (logistic_denominator hz).2)
  unfold stripFactor stripSlope
  constructor <;> fun_prop

structure StripAxis (a q : ℝ) (T : Fields → ℝ) (G : ℂ → ℂ → ℂ) : Prop where
  small : |a| ≤ 1
  target : ∀ x y : ℝ, G x y = T (x,y)
  holo : ∀ {f g : ℂ → ℂ} {z}, DifferentiableAt ℂ f z → DifferentiableAt ℂ g z →
    StripPair (f z) (g z) → DifferentiableAt ℂ (fun w => G (f w) (g w)) z
  bound : ∀ {x y}, StripPair x y → ‖G x y‖ ≤ 1
  safe : ∀ {x y}, StripPair x y → |((q:ℂ)*stripLogit a x y).im| ≤ 49/32

variable {a q : ℝ} {T : Fields → ℝ} {G : ℂ → ℂ → ℂ}

theorem stripLogit_real (a x y : ℝ) : stripLogit a x y = ↑(shiftedAxis a (x,y)) := by
  simp [stripLogit,shiftedAxis,teacherLogit]

theorem shifted_strip (ha : |a| ≤ 1) (hq : |q| ≤ 1/4) :
    StripAxis a q meanTarget (fun _ _ => ↑(meanTarget (0,0))) := by
  refine ⟨ha,fun _ _ => rfl,fun _ _ _ => differentiableAt_const _,?_,fun h => h.student ha hq⟩
  intro x y _
  obtain ⟨hl,hu⟩ := mean_unit (0,0)
  simpa [abs_of_nonneg hl] using hu

theorem semantic_strip (hq : |q| ≤ 3/4) : StripAxis 0 q trueTarget stripTarget := by
  refine ⟨by norm_num,stripTarget_real,fun ha hb h => h.target_holo ha hb,fun h => h.target,?_⟩
  intro x y h
  simp only [stripLogit,Complex.ofReal_zero,zero_add,neg_zero,Complex.mul_im (q:ℂ),
    Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,abs_mul]
  exact (mul_le_mul hq h.teacher (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem StripAxis.factors (h : StripAxis a q T G) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (hs : StripPair (f z) (g z)) :
    DifferentiableAt ℂ (fun w => stripFactor (G (f w) (g w)) (q*stripLogit a (f w) (g w))) z ∧
    DifferentiableAt ℂ (fun w => stripSlope (G (f w) (g w)) (q*stripLogit a (f w) (g w))) z := by
  exact strip_factor_holo (l := fun w => q*stripLogit a (f w) (g w))
    (h.holo hf hg hs) (by unfold stripLogit; fun_prop) (h.safe hs)

theorem StripAxis.axial (h : StripAxis a q T G) :
    MeshSlices (fun z => shiftedAxis a z * logisticFactor (T z) (q*shiftedAxis a z)) ∧
    MeshSlices (fun z => shiftedAxis a z^2 * logisticSlope (T z) (q*shiftedAxis a z)) := by
  constructor
  · apply StripModel.slices (G := fun x y => stripLogit a x y * stripFactor (G x y) (q*stripLogit a x y))
    constructor
    · intro x y
      rw [stripLogit_real,h.target,← Complex.ofReal_mul,stripFactor_real,Complex.ofReal_mul]
    · intro f g z hf hg hs
      exact (show DifferentiableAt ℂ (fun w => stripLogit a (f w) (g w)) z by
        unfold stripLogit; fun_prop).mul (h.factors hf hg hs).1
    · intro x y hs
      rw [norm_mul]
      exact (mul_le_mul (hs.shift h.small).2.2 (strip_factors (h.bound hs) (h.safe hs)).1
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · apply StripModel.slices (G := fun x y => stripLogit a x y^2 * stripSlope (G x y) (q*stripLogit a x y))
    constructor
    · intro x y
      rw [stripLogit_real,h.target,← Complex.ofReal_mul,stripSlope_real]
      push_cast
      rfl
    · intro f g z hf hg hs
      exact (show DifferentiableAt ℂ (fun w => stripLogit a (f w) (g w)^2) z by
        unfold stripLogit; fun_prop).mul (h.factors hf hg hs).2
    · intro x y hs
      rw [norm_mul,norm_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hs.shift h.small).2.2 2)
        (strip_factors (h.bound hs) (h.safe hs)).2 (norm_nonneg _) (by norm_num)).trans (by norm_num)

attribute [local irreducible] meshMean
def AxisError (L T : Fields → ℝ) (q : ℝ) :=
  |axialGain L T q - (-4)*meshMean (fun z => L z * logisticFactor (T z) (q*L z))| < 5/10^8 ∧
  |axialSlope L T q - (-4)*meshMean (fun z => L z^2 * logisticSlope (T z) (q*L z))| < 5/10^8

theorem shifted_error (ha : |a| ≤ 1) (hq : |q| ≤ 1/4) :
    AxisError (shiftedAxis a) meanTarget q := by
  obtain ⟨hg,hs⟩ := (shifted_strip ha hq).axial
  obtain ⟨he,he'⟩ := shifted_envelopes ha q
  exact ⟨hg.total he (by norm_num : |(-4:ℝ)| ≤ 4),hs.total he' (by norm_num : |(-4:ℝ)| ≤ 4)⟩

theorem semantic_error (hq : |q| ≤ 3/4) : AxisError teacherLogit trueTarget q := by
  have hh := (semantic_strip hq).axial
  rw [show shiftedAxis 0 = teacherLogit by funext z; simp [shiftedAxis]] at hh
  obtain ⟨he,he'⟩ := semantic_envelopes q
  exact ⟨hh.1.total he (by norm_num : |(-4:ℝ)| ≤ 4),hh.2.total he' (by norm_num : |(-4:ℝ)| ≤ 4)⟩
end
end GaussianComparison.Attention.Shortcut
