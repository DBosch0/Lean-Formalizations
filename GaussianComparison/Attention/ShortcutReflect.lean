import GaussianComparison.Attention.ShortcutSimplexLift

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def flipPos (z : Plane) : Plane := (-z.1,z.2)

variable {ρ δ g : ℝ} {z w : Plane}

theorem flipPos_twice (z : Plane) : flipPos (flipPos z) = z := by simp [flipPos]

private theorem flip_fields (g : ℝ) (z : Plane) :
    g*(flipPos z).1+simplexA*(flipPos z).2 = -(g*z.1-simplexA*z.2) ∧
    g*(flipPos z).1-simplexA*(flipPos z).2 = -(g*z.1+simplexA*z.2) := by
  simp only [flipPos]; constructor <;> ring

theorem signed_flip (ρ δ g : ℝ) (z : Plane) :
    signedPlane ρ (-δ) g (flipPos z) = flipPos (signedPlane ρ δ g z) := by
  simp only [signedPlane,(flip_fields g z).1,(flip_fields g z).2,force_odd]
  simp only [flipPos]
  congr 1 <;> ring

theorem reaches.flip (h : reaches (signedPlane ρ δ g) z w) :
    reaches (signedPlane ρ (-δ) g) (flipPos z) (flipPos w) := by
  have ht : Continuous flipPos := by unfold flipPos; fun_prop
  have he : Function.Semiconj flipPos (signedPlane ρ δ g) (signedPlane ρ (-δ) g) :=
    fun x => (signed_flip _ _ _ _).symm
  unfold reaches at *
  simpa only [Function.comp_def,show ∀ n : ℕ, flipPos ((signedPlane ρ δ g)^[n] z) =
    (signedPlane ρ (-δ) g)^[n] (flipPos z) from fun n => he.iterate_right n z] using
    (ht.tendsto w).comp h

theorem StablePair.flip (h : StablePair ρ δ g z) : StablePair ρ (-δ) g (flipPos z) := by
  have he (x : ℝ) : forceSlope simplexT (-x) = forceSlope simplexT x := by
    simp [forceSlope]
  have hm : slopeMix (-δ) g (flipPos z) = -slopeMix δ g z := by
    simp only [slopeMix,(flip_fields g z).1,(flip_fields g z).2,he]
    ring
  refine ⟨h.decay,h.gate,by rw [abs_neg]; exact h.balance,?_,?_,?_⟩
  · rw [(flip_fields g z).1,he]; exact h.neg
  · rw [(flip_fields g z).2,he]; exact h.pos
  · rw [hm,abs_neg]; exact h.mix

theorem BranchReady.flip (h : BranchReady ρ δ z) : BranchReady ρ (-δ) (flipPos z) :=
  ⟨h.stable.flip,by rw [signed_flip,h.fixed]⟩


theorem SmallOn.flip_step (h : SmallOn ρ δ z) (hd : δ < 0) (hm : 0 ≤ z.1)
    (hc : 0 < z.2) (ht : z.1 ≤ 0.01*|δ| *z.2) :
    let y := flipPos (signedPlane ρ δ 1 z)
    0.1*|δ| *z.2 ≤ y.1 ∧ y.1 ≤ |δ| *z.2 ∧ z.2 ≤ y.2 ∧ y.2 ≤ 2*z.2 ∧ ‖y‖ ≤ 2*z.2 := by
  obtain ⟨A,C,u,v,hf⟩ := h.coeffs
  obtain ⟨ha,ha'⟩ := hf.upper
  obtain ⟨hb,hb'⟩ := hf.lower
  obtain ⟨hu,hu'⟩ := hf.right
  obtain ⟨hv,hv'⟩ := hf.left
  have hd' := h.mix
  rw [abs_of_neg hd] at ht hd' ⊢
  have hj : z.1 ≤ z.2 := by nlinarith
  have hn := neg_pos.mpr hd
  have hp : 0 ≤ -δ*z.2 := by positivity
  have he : 0 ≤ -δ*z.1 := by positivity
  have hx : 0.1 * -δ*z.2 ≤ -(A*z.1+δ*u*z.2) := by
    linarith [mul_le_mul_of_nonneg_right ha' hm,mul_le_mul_of_nonneg_right hu hp]
  have hy : -(A*z.1+δ*u*z.2) ≤ -δ*z.2 := by
    linarith [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hu' hp]
  have hz : z.2 ≤ δ*v*z.1+C*z.2 := by
    linarith [mul_le_mul_of_nonneg_right hb hc.le,mul_le_mul_of_nonneg_right hv' he,
      mul_le_mul_of_nonneg_right hd' hm]
  have hw : δ*v*z.1+C*z.2 ≤ 2*z.2 := by
    linarith [mul_le_mul_of_nonneg_right hb' hc.le,mul_le_mul_of_nonneg_right hv he]
  rw [hf.form]
  refine ⟨hx,hy,hz,hw,?_⟩
  simp only [flipPos,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith [mul_le_mul_of_nonneg_right hd' hc.le]⟩,by linarith,hw⟩

end
end GaussianComparison.Attention.Shortcut
