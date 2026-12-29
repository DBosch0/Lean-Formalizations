import GaussianComparison.Attention.ShortcutStripPair
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {F : Fields → ℝ} {G : ℂ → ℂ → ℂ}

structure StripModel (F : Fields → ℝ) (G : ℂ → ℂ → ℂ) : Prop where
  real : ∀ x y : ℝ, G x y = F (x,y)
  holo : ∀ {a b : ℂ → ℂ} {z}, DifferentiableAt ℂ a z → DifferentiableAt ℂ b z →
    StripPair (a z) (b z) → DifferentiableAt ℂ (fun w => G (a w) (b w)) z
  bound : ∀ {x y}, StripPair x y → ‖G x y‖ ≤ 10^6

theorem StripModel.line (h : StripModel F G) {a b : ℂ → ℂ}
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hp : ∀ z ∈ meshRegion, StripPair (a z) (b z))
    (he : ∀ z ∈ meshRegion, 5 ≤ |z.re| → 5 ≤ |(a z).re| ∨ 5 ≤ |(b z).re|) :
    MeshControl (fun z => complexDensity (a z) (b z)*G (a z) (b z)) := by
  constructor
  · intro z hz
    exact ((show DifferentiableAt ℂ (fun w => complexDensity (a w) (b w)) z by
      unfold complexDensity; fun_prop).mul (h.holo (ha z) (hb z) (hp z hz))).differentiableWithinAt
  · intro z hz
    have hs := hp z hz
    have hu := hs.density.trans (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (a z).re,sq_nonneg (b z).re]))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (h.bound hs)
  · intro z hz hx
    have hs := hp z hz
    rw [norm_mul]
    exact (mul_le_mul (hs.edge_decay (he z hz hx)) (h.bound hs) (norm_nonneg _)
      (by norm_num)).trans (by norm_num)

theorem StripModel.slices (h : StripModel F G) : MeshSlices F := by
  intro b hb
  constructor
  · refine ⟨_,h.line (a := fun _ => b) (b := id) (by fun_prop) differentiable_id
      (fun _ hz => (strip_slice hz hb).swap) (fun _ _ hx => Or.inr hx),?_⟩
    intro x
    simp only [id_eq,h.real,complexDensity_real,meshWeighted,Complex.ofReal_mul]
  · refine ⟨_,h.line (a := id) (b := fun _ => b) differentiable_id (by fun_prop)
      (fun _ hz => strip_slice hz hb) (fun _ _ hx => Or.inl hx),?_⟩
    intro x
    simp only [id_eq,h.real,complexDensity_real,meshWeighted,Complex.ofReal_mul]

def stripTarget (x y : ℂ) := 1/2+complexField (x*(x-y))

theorem stripTarget_real (x y : ℝ) : stripTarget x y = ↑(trueTarget (x,y)) := by
  unfold stripTarget trueTarget teacherField teacherLogit
  simp only [← Complex.ofReal_sub,← Complex.ofReal_mul,complexField_real]
  push_cast
  rfl

theorem StripPair.target {x y : ℂ} (h : StripPair x y) : ‖stripTarget x y‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  norm_num
  linarith [complexField_bound h.teacher]

theorem StripPair.target_holo {a b : ℂ → ℂ} {z} (h : StripPair (a z) (b z))
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z) :
    DifferentiableAt ℂ (fun w => stripTarget (a w) (b w)) z := by
  have hn := (logistic_denominator h.teacher).2
  unfold stripTarget complexField
  fun_prop (disch := assumption)

theorem moment_slices : MeshSlices trueTarget ∧
    MeshSlices (fun z => trueTarget z * z.1^2) ∧
    MeshSlices (fun z => trueTarget z * z.2^2) ∧
    MeshSlices (fun z => trueTarget z * (z.1*z.2)) := by
  refine ⟨StripModel.slices (G := stripTarget) ⟨stripTarget_real,fun ha hb h => h.target_holo ha hb,
    fun h => h.target.trans (by norm_num)⟩,?_,?_,?_⟩
  · apply StripModel.slices (G := fun x y => stripTarget x y*x^2)
    constructor
    · intro x y; simp [stripTarget_real]
    · intro a b z ha hb h
      exact (h.target_holo ha hb).mul (ha.pow 2)
    · intro x y h
      rw [norm_mul,norm_pow]
      exact (mul_le_mul h.target (pow_le_pow_left₀ (norm_nonneg _) h.norm 2)
        (by positivity) (by norm_num)).trans (by norm_num)
  · apply StripModel.slices (G := fun x y => stripTarget x y*y^2)
    constructor
    · intro x y; simp [stripTarget_real]
    · intro a b z ha hb h
      exact (h.target_holo ha hb).mul (hb.pow 2)
    · intro x y h
      rw [norm_mul,norm_pow]
      exact (mul_le_mul h.target (pow_le_pow_left₀ (norm_nonneg _) h.swap.norm 2)
        (by positivity) (by norm_num)).trans (by norm_num)
  · apply StripModel.slices (G := fun x y => stripTarget x y*(x*y))
    constructor
    · intro x y; simp [stripTarget_real]
    · intro a b z ha hb h
      exact (h.target_holo ha hb).mul (ha.mul hb)
    · intro x y h
      rw [norm_mul,norm_mul]
      exact (mul_le_mul h.target (mul_le_mul h.norm h.swap.norm (norm_nonneg _) (by norm_num))
        (by positivity) (by norm_num)).trans (by norm_num)
end
end GaussianComparison.Attention.Shortcut
