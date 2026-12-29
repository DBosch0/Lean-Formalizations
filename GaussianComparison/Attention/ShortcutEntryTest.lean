import GaussianComparison.Attention.ShortcutEntryCurvature
import GaussianComparison.Attention.ShortcutTrap
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Metric Set
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {X : Fin n → Example E} {u w : E} {M S K H R B δ r : ℝ}

def entryB (M S K H : ℝ) := 4*M*S*K*tubePoly (H+1)
def entryRadius (M B δ : ℝ) := min (1/(2.5*M)) (δ/(2*B))
def entryGap (D : E → E) (w : E) := 1-‖fderiv ℝ D w‖

theorem EntryDesign.entry (h : EntryDesign X u M S K) (hn : 0 < n)
    (hh : 0 ≤ H) (hc : EntryCaps X u w H) (hr : 0 < R) (hd : 2.5*(M*R) ≤ 1)
    (hb : entryB M S K H*R ≤ δ/2) (hδ : 0 < δ)
    (hg : δ ≤ entryGap (update X r u) w)
    (hm : dist (update X r u w) w ≤ δ*R/2) :
    GateTrap (update X r u) w R := by
  let F := update X r u
  let q := ‖fderiv ℝ F w‖
  let b := entryB M S K H
  have hq : 0 ≤ q := norm_nonneg _
  have ht : 0 ≤ b := by
    have h₁ := h.op
    have h₂ := h.stack
    have h₃ := h.gram
    have h₄ := tubePoly_nonneg (show 0 ≤ H+1 by positivity)
    unfold b entryB; positivity
  have hs : StepTest F w (F w) R 0 q b :=
    ⟨hr.le,ht,by simp,le_rfl,fun z _ => (smooth_gate X r u).differentiable one_ne_zero z,
      fun _ hz => h.operator_gap hn hh hd hc hz r⟩
  change δ ≤ 1-q at hg
  change b*R ≤ δ/2 at hb
  have hi : q+b*R < 1 := by linarith
  have hu : dist (F w) w + 0 ≤ (1-q-b*R)*R := by
    change dist (F w) w ≤ _ at hm
    linarith [mul_le_mul_of_nonneg_right (show δ/2 ≤ 1-q-b*R by linarith) hr.le]
  refine ⟨hr,hs.invariant hu,⟨⟨q+b*R,by positivity⟩,?_,?_⟩⟩
  · exact_mod_cast hi
  · exact LipschitzOnWith.of_dist_le_mul (fun _ hu _ hv => hs.lip hu hv)

theorem entry_radius_bounds (hm : 0 < M) (hb : 0 < B) (hδ : 0 < δ) :
    0 < entryRadius M B δ ∧ 2.5*(M*entryRadius M B δ) ≤ 1 ∧
    B*entryRadius M B δ ≤ δ/2 := by
  have h₁ := (le_div_iff₀ (show 0 < 2.5*M by positivity)).mp
    (min_le_left (1/(2.5*M)) (δ/(2*B)))
  have h₂ := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
    (min_le_right (1/(2.5*M)) (δ/(2*B)))
  unfold entryRadius
  exact ⟨by positivity,by linarith,by linarith⟩

theorem EntryDesign.entry_test (h : EntryDesign X u M S K) (hn : 0 < n)
    (hh : 0 ≤ H) (hc : EntryCaps X u w H) (hm : 0 < M)
    (hb : 0 < B) (hu : entryB M S K H ≤ B) (hδ : 0 < δ)
    (hg : δ ≤ entryGap (update X r u) w)
    (hd : dist (update X r u w) w ≤ δ*entryRadius M B δ/2) :
    GateTrap (update X r u) w (entryRadius M B δ) := by
  obtain ⟨hr,h₁,h₂⟩ := entry_radius_bounds hm hb hδ
  exact h.entry hn hh hc hr h₁ ((mul_le_mul_of_nonneg_right hu hr.le).trans h₂) hδ hg hd
end
end GaussianComparison.Attention.Shortcut
