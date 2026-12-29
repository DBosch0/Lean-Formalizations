import GaussianComparison.Attention.ShortcutGramCheck
import GaussianComparison.Attention.ShortcutTubeBlocks
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section
variable {s : PassageSeed} {u w y : PassageSpace} {a e R q : ℝ}

theorem passage_design_bound (s : PassageSeed) (hu : ‖u‖ ≤ 1) :
    TubeDesign (passageDesign s) u 12 9 := (gram_verified s).tube hu le_rfl

theorem passage_cap (u : PassageSpace) (K i : ℕ) (hu : ‖u‖ ≤ 1) :
    ‖switchGate u K i‖ ≤ 1 := by
  unfold switchGate
  split
  · simp
  · exact hu

abbrev PassageMatrix := Fin 128 → Fin 128 → ℝ

/-- Centre data alone suffice for a step, including its local curvature. -/
structure PassageStep (s : PassageSeed) (u w y : PassageSpace) (a e R q : ℝ) : Prop where
  radius : R ∈ Set.Icc 0 (1/10^5)
  nonneg : 0 ≤ a
  caps : TubeCaps (passageDesign s) u w (a-0.001)
  defect : dist (update (passageDesign s) 0.0025 u w) y ≤ e
  slope : 0 ≤ q
  factors : ∃ (H : Fin 512 → TubeBlock) (J C D : PassageMatrix),
    (∀ i, (((passageDesign s) i).tube u w).Near (H i) (1/10^10)) ∧
    (∀ z, |tubeStep (passageDesign s) u H z-tubeQuad J z| ≤ 49/10^8*‖z‖^2) ∧
    tupleSq (tubeResidual J C q 1) ≤ (2/10^8)^2 ∧
    tupleSq (tubeResidual J D q (-1)) ≤ (2/10^8)^2

theorem PassageStep.derivative (h : PassageStep s u w y a e R q) (hu : ‖u‖ ≤ 1) :
    ‖fderiv ℝ (update (passageDesign s) 0.0025 u) w‖ ≤ q+52/10^8 := by
  obtain ⟨H,J,C,D,hb,hj,hc,hd⟩ := h.factors
  refine tube_factor_derivative h.slope hc hd ?_
  intro z
  have hi := (passage_design_bound s hu).block_error hb z
  exact (abs_sub_le _ _ _).trans ((add_le_add hi (hj z)).trans (by linarith [sq_nonneg ‖z‖]))

theorem PassageStep.sound (h : PassageStep s u w y a e R q) (hu : ‖u‖ ≤ 1) :
    StepTest (update (passageDesign s) 0.0025 u) w y R e
      (q+1/10^6) (480*(0.2*a^3+1.3*a)) :=
  ((gram_verified s).tube hu (by norm_num : (9:ℝ) ≤ 10)).passage_step
    (by decide) h.nonneg h.caps h.radius.1 h.radius.2 h.defect
    ((h.derivative hu).trans (by linarith))
end
end GaussianComparison.Attention.Shortcut
