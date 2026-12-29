import GaussianComparison.Attention.ShortcutMarginTests
import GaussianComparison.Attention.ShortcutThreeLimit

namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

def positionDiag (ρ g : ℝ) := ρ+rawU 1+g^2*rawG 1

theorem position_values {α : ℝ} (hα : 0 < α) (ρ : ℝ) (g : ℕ → ℝ) :
    let R := limitRun 1 0 0 0 ρ α one_ne_zero hα g
    (R 1).values.1 = positionDiag ρ (g 0) ∧
    (R 2).values.1 = positionDiag ρ (g 0)*positionDiag ρ (g 1) +
      (rawU 2+g 1*g 0*rawG 2)/(4*α) := by
  have hp := (isolated_pos 0 0 one_ne_zero).first (g 0) ρ
  have hs := (isolated_pos 0 0 one_ne_zero).second
    (show 0 < (1:ℝ)/2/√α by positivity) (g 0) (g 1) ρ
  rw [scale_sq hα] at hs
  constructor
  · exact hp.trans (by change (1:ℝ)*_ = _; unfold positionDiag; ring)
  · exact hs.trans (by change (1:ℝ)*_ = _; unfold positionDiag; ring)

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {q α : ℝ} {p : ℕ → ℝ}

def gateColumn (e : ∀ d, Fin 3 → F d) (p : ℕ → ℝ) (g : ℝ)
    (x : Σ d, TrainingPairs (F d) (N d)) :=
  linearStep (sampleDesign (e x.1 1) x.1 x.2) (p x.1) (g • e x.1 0) (e x.1 0)

theorem gaussian_position_columns (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (hp : Tendsto p atTop (𝓝 q)) (hα : 0 < α)
    (hn : Tendsto N atTop atTop) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (g h : ℝ) :
    Tendsto (fun x => ⟪e x.1 0,gateColumn e p g x⟫_ℝ) (trainingFilter F N)
      (𝓝 (positionDiag (1-2*q) g)) ∧
    Tendsto (fun x => ⟪gateColumn e p h x,gateColumn e p g x⟫_ℝ) (trainingFilter F N)
      (𝓝 (positionDiag (1-2*q) g*positionDiag (1-2*q) h+(rawU 2+h*g*rawG 2)/(4*α))) := by
  let G : ℕ → ℝ := fun i => if i = 0 then g else h
  have ht (k : ℕ) := (linear_overlap_limit hd e he 1 0 one_ne_zero
    (tendsto_const_nhds (x := (0:ℝ))) hp hα hn hN G k).fst_nhds
  obtain ⟨ha,hb⟩ := position_values hα (1-2*q) G
  have h₁ := ht 1
  have h₂ := ht 2
  rw [ha] at h₁
  rw [hb] at h₂
  have hs {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {n : ℕ} (X : Fin n → Example E) (r : ℝ) (a b c : E) :
      ⟪b,linearStep X r a c⟫_ℝ = ⟪linearStep X r a b,c⟫_ℝ := by
    rw [← (update_deriv X r a).fderiv]
    exact (update_symmetric X r a b c).symm
  constructor
  · apply h₁.congr
    intro x
    simp [signedOverlaps,synthesize,Fin.sum_univ_succ,linearIter,gateColumn,G]
  · apply h₂.congr
    intro x
    simp only [signedOverlaps,linearIter,gateColumn]
    rw [hs]
    simp [synthesize,Fin.sum_univ_succ,G]


theorem position_diag_range (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hm : MomentBox (tau teacherLaw) (beta teacherLaw)) :
    1.1521 < positionDiag (1-2*(0.01/α)) 1 ∧ positionDiag (1-2*(0.01/α)) 1 < 1.1523 := by
  rw [positionDiag,rawU_one,rawG_one]
  have hp : 0 < α := by linarith
  have hl : 0.0025 ≤ 0.01/α := (le_div_iff₀ hp).mpr (by linarith)
  have hh : 0.01/α ≤ 0.00257 := (div_le_iff₀ hp).mpr (by linarith)
  constructor <;> linarith [hm.1,hm.2.1]

theorem gaussian_column_residual (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (hp : Tendsto p atTop (𝓝 q)) (hα : 0 < α)
    (hn : Tendsto N atTop atTop) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (g : ℝ) :
    Tendsto (fun x => ‖gateColumn e p g x‖^2 - ⟪e x.1 0,gateColumn e p g x⟫_ℝ^2)
      (trainingFilter F N) (𝓝 ((rawU 2+g*g*rawG 2)/(4*α))) := by
  obtain ⟨ha,hb⟩ := gaussian_position_columns hd e he hp hα hn hN g g
  simpa only [real_inner_self_eq_norm_sq,← sq,add_sub_cancel_left] using hb.sub (ha.pow 2)

theorem gaussian_position_tests (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (hp : Tendsto p atTop (𝓝 (0.01/α))) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hn : Tendsto N atTop atTop) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hm : MomentBox (tau teacherLaw) (beta teacherLaw)) (ht : rawU 2 + rawG 2 ≤ 0.0178) :
    ∀ᶠ x in trainingFilter F N,
      let u := e x.1 0
      let v := e x.1 1
      let A := linearStep (sampleDesign v x.1 x.2) (p x.1) u
      PositionTests A.toLinearMap u ∧
      1.1521 < ⟪u,A u⟫_ℝ ∧ ⟪u,A u⟫_ℝ < 1.1523 ∧ ‖A u‖^2-⟪u,A u⟫_ℝ^2 < 0.001142 := by
  have hα : 0 < α := by linarith
  have hi := (gaussian_position_columns hd e he hp hα hn hN 1 1).1
  obtain ⟨hl,hh⟩ := position_diag_range ha hu hm
  have hc : (rawU 2+1*1*rawG 2)/(4*α) < 0.001142 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hi.eventually (lt_mem_nhds hl),hi.eventually (gt_mem_nhds hh),
    (gaussian_column_residual hd e he hp hα hn hN 1).eventually (gt_mem_nhds hc)] with x h₁ h₂ h₃
  simp only [gateColumn,one_smul] at h₁ h₂ h₃
  exact ⟨⟨⟨lt_trans (by norm_num) h₁,h₂.le.trans (by norm_num)⟩,h₃.le.trans (by norm_num)⟩,
    h₁,h₂,h₃⟩

end
end GaussianComparison.Attention.Shortcut
