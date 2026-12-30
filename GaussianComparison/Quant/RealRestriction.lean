import GaussianComparison.Quant.DiagonalDrift
import GaussianComparison.Quant.PathExtract

namespace GaussianComparison.Quant.RealRestriction
open Filter Set Topology Variational DriftFields DiagonalDrift DiscEstimate
open scoped RealInnerProductSpace
noncomputable section
variable {z : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ}

theorem derivative (hz : 0 ≤ z) (h : DifferentiableAt ℂ F z)
    (he : ∀ x ≥ (0:ℝ), F x = f x) {b : ℝ} (hd : HasDerivWithinAt f b (Ici 0) z) :
    deriv F z = (b:ℂ) := by
  have h1 := h.hasDerivAt.comp_ofReal.hasDerivWithinAt (s:=Ici 0)
  have h2 := hd.ofReal_comp.congr (f₁:=fun x : ℝ => F x) (fun x hx => he x hx) (he z hz)
  exact (h1.derivWithin (uniqueDiffOn_Ici 0 z hz)).symm.trans
    (h2.derivWithin (uniqueDiffOn_Ici 0 z hz))

theorem divided (hz : 0 ≤ z) (h : DifferentiableAt ℂ F z)
    (he : ∀ x ≥ (0:ℝ), F x = f x)
    (hd : DifferentiableWithinAt ℝ f (Ici 0) z) {y : ℝ} (hy : 0 ≤ y) :
    dd F z y = PathGram.dd f z y := by
  by_cases hzy : z = y
  · subst y
    simpa [dd,PathGram.dd] using derivative hz h he hd.hasDerivWithinAt
  simp [dd,PathGram.dd,hzy,he _ hz,he _ hy]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : MetricData E} {p d : ℝ} {X : State}

structure Record (X : State) (m : MetricData E) (p : ℝ) : Prop where
  real : ∀ x ≥ (0:ℝ), X.L x = energy m p x
  reg : ∀ x ≥ (0:ℝ), AnalyticAt ℂ X.L x
  fixed : X.B = ((‖m.q‖^2/p:ℝ):ℂ)
  orth : ∀ x ∈ m.S, ⟪m.q,x⟫ = 0

theorem gram (h : Record X m p) (hp : 0 < p) {y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    cov X ((d/p : ℝ):ℂ) z y =
      ((⟪Q m z-m.q,Q m y-m.q⟫/d:ℝ):ℂ) := by
  have aux (x) (hx : 0 ≤ x) : ⟪m.q,Q m x⟫ = ‖m.q‖^2 := by
    have he := h.orth _ (feasible m hx)
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at he
    exact sub_eq_zero.mp he
  rw [cov,divided hz (h.reg _ hz).differentiableAt h.real
    (energy_deriv m p hz).differentiableWithinAt hy,PathGram.divided m p hz hy,h.fixed,
    inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm m.q (Q m z),
    aux _ hz,aux _ hy,real_inner_self_eq_norm_sq]
  push_cast
  rw [div_eq_mul_inv (d:ℂ),mul_inv_rev,inv_inv]
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

theorem slope (h : Record X m p) (hp : 0 < p) (d : ℝ) :
    deriv (G X ((d/p : ℝ):ℂ)) 0 =
      ((-⟪M m 0 (Q m 0-m.q),Q m 0-m.q⟫/d:ℝ):ℂ) := by
  have hl : AnalyticAt ℂ X.L 0 := by simpa using h.reg 0 le_rfl
  have hg : AnalyticAt ℂ (G X ((d/p : ℝ):ℂ)) 0 :=
    ((DriftAnalytic.divided hl 0).sub analyticAt_const).mul analyticAt_const
  have hz : M m 0 m.q = 0 := by
    apply rigid m le_rfl
    exact ((spec m le_rfl (innerₗ E m.q)).2 _ (spec m le_rfl _).1).trans
      (h.orth _ (spec m le_rfl _).1)
  have hd := (((Variational.derivative m le_rfl).sub_const m.q).inner ℝ
    (hasDerivWithinAt_const (0:ℝ) (Ici 0) (Q m 0-m.q))).div_const d
  rw [inner_zero_right,zero_add,inner_neg_left] at hd
  rw [map_sub,hz,sub_zero]
  simpa using derivative (F:=G X ((d/p : ℝ):ℂ)) (z:=0) le_rfl
    (by simpa using hg.differentiableAt)
    (fun x hx => by simpa [G] using gram (d:=d) h hp hx (y:=0) le_rfl) hd

theorem estimate (h : Record X m p) (hp : 0 < p) (hd : 0 < d) :
    ‖deriv (G X ((d/p : ℝ):ℂ)) 0‖ ≤ (variance X ((d/p:ℝ):ℂ)).re / m.a := by
  have he := gram (d:=d) h hp (z:=0) le_rfl (y:=0) le_rfl
  simp only [Complex.ofReal_zero,real_inner_self_eq_norm_sq] at he
  rw [slope h hp,variance,he,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_neg,abs_of_pos hd,div_right_comm _ d m.a]
  apply div_le_div_of_nonneg_right _ hd.le
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_bound m le_rfl _) (norm_nonneg _)).trans_eq (by ring))
end
end GaussianComparison.Quant.RealRestriction
