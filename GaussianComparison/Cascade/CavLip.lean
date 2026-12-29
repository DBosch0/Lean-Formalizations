import GaussianComparison.Cascade.CavGrad
import GaussianComparison.Cascade.CavMoll

open Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Bridge
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal
noncomputable section
namespace GaussianComparison.Cascade.Cav
open TinExt

variable {k : ℕ} {u : (Fin k → ℝ) → ℝ} {Q : KM k} {α : ℝ}

/-- The stationary bound for arbitrary Lipschitz losses, with the original matrix constraint. -/
theorem typeAllB_lip (hα : 0 < α) (hok : (Loss.lip u Q).OK) :
    TypeAllB α (.lip u Q) 0 := by
  intro m V μ hV hU lam hl n p hz ν hν νp hp ht
  obtain ⟨c,hu⟩ := hok.1
  let δ (j : ℕ) := ((j : ℝ) + 1)⁻¹
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have he : Tendsto (fun j => 2 * (c * δ j)) atTop (𝓝 0) := by
    simpa using (hd.const_mul (c : ℝ)).const_mul 2
  refine upper_approx_loss hV hU hν hα hl hok hok.2.1 rfl he fun j => ?_
  have hdj : 0 < δ j := by unfold δ; positivity
  obtain ⟨D,hD⟩ := moll_U3 hdj c.2 (liftU_lip hu)
  let v := uS (liftU u) (δ j)
  have hv : (Loss.lip v Q).OK := by
    refine ⟨⟨_,hD.lipschitzWith⟩,hok.2.1,Eventually.of_forall fun y => ?_⟩
    unfold v
    rw [moll_grad_eq hu hdj]
    exact moll_constraint hu hdj hok y
  obtain ⟨a,b,hs,hb⟩ := smooth_upper hV hU hν hα hl hD hv (Q := Q) hok.2.1 (by
    intro P _ _ hPg r hr ρ v' _ _ _
    apply SbB_le_QL hr hok.2.1
    rw [hPg]
    exact moll_constraint hu hdj hok) hz hp ht
  refine ⟨a,b,⟨hs.hA, hs.hB, hs.stat⟩, fun ε hε => ?_⟩
  have hc : ∀ y, |v y - u y| ≤ c * δ j := uS_close hdj c.2 (liftU_lip hu)
  have hi := (abs_le.mp (TinQ_close (Qty_psd hν.1.1) hs.hB hl hD.lipschitzWith hu hc)).2
  filter_upwards [hb ε hε] with i h
  have hf := Fnu_close hV (hz.pos i).1 (hz.pos i).2 (hp i) hl hu hD.lipschitzWith
    (fun y => by rw [abs_sub_comm]; exact hc y)
  simp only [Pnu, Loss.u] at h ⊢
  unfold v at *
  linarith only [hf,hi,h]
end GaussianComparison.Cascade.Cav
