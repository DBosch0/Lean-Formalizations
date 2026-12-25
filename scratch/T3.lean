import FrozenCGMT.Cascade.Shells
open scoped Matrix.Norms.Elementwise
variable (n k a : ℕ)
abbrev MN (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ
example (M : MN n k →L[ℝ] (Fin a → ℝ)) : ℝ :=
  @Norm.norm _ (ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ) (E := MN n k) (F := Fin a → ℝ)) M
noncomputable def toN (M : MN n k →L[ℝ] (Fin a → ℝ)) : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (MN n k) (UniformSpace.toTopologicalSpace) _ (Fin a → ℝ) _ _ _ _ := M
