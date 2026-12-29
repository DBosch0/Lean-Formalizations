import GaussianComparison.Attention.ShortcutPhaseScale
import GaussianComparison.Attention.ShortcutGateSpectrum

/-! Paper VII, Theorem 7.1. Departure estimates for the empirical logistic update. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : E → E}

def CubicRemainder (f : E → E) :=
  ∃ (M : E →L[ℝ] E) (C : ℝ), HasFDerivAt f M 0 ∧ 0 ≤ C ∧
    ∀ {r : ℝ} {x y : E}, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(f x-M x)-(f y-M y)‖ ≤ C*r^2*‖x-y‖

theorem CubicRemainder.add (h : CubicRemainder f) (h' : CubicRemainder g) :
    CubicRemainder (fun x => f x + g x) := by
  obtain ⟨A,C,ha,hc,h⟩ := h
  obtain ⟨B,D,hb,hd,h'⟩ := h'
  refine ⟨A+B,C+D,ha.add hb,by positivity,fun {r x y} hx hy => ?_⟩
  simp only [add_apply]
  rw [show (f x + g x - (A x + B x)) - (f y + g y - (A y + B y)) =
    ((f x - A x) - (f y - A y)) + ((g x - B x) - (g y - B y)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (h hx hy) (h' hx hy)).trans (le_of_eq (by ring)))

theorem CubicRemainder.scale (h : CubicRemainder f) (a : ℝ) :
    CubicRemainder (fun x => a • f x) := by
  obtain ⟨A,C,ha,hc,h⟩ := h
  refine ⟨a • A,‖a‖*C,ha.const_smul a,by positivity,fun {r x y} hx hy => ?_⟩
  simp only [smul_apply,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left (h hx hy) (norm_nonneg a)).trans (le_of_eq (by ring))

theorem cubic_linear (M : E →L[ℝ] E) : CubicRemainder M :=
  ⟨M,0,M.hasFDerivAt,le_rfl,by simp⟩

theorem cubic_sum {ι : Type*} (s : Finset ι) {F : ι → E → E} (h : ∀ i, CubicRemainder (F i)) :
    CubicRemainder (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact cubic_linear 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem cubic_row (p q : E) (k : ℝ) {t : ℝ} (ht : |t| ≤ 1/2) :
    CubicRemainder (rowGrad p q k t) := by
  have he : rowGrad p q k t = fun x => (k/2) • rowGrad p q 2 t x := by
    funext x
    simp only [rowGrad,score,smul_smul]
    congr 1
    ring
  rw [he]
  apply CubicRemainder.scale
  refine ⟨rowHessian p q t 0,6*(‖p‖*‖q‖)^2,rowGrad_deriv _ _ _ _,by positivity,?_⟩
  intro r x y hx hy
  have hd (z : E) := (rowGrad_deriv p q z t).sub (rowHessian p q t 0).hasFDerivAt
  apply (convex_closedBall (0:E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) _ (by simpa using hy) (by simpa using hx)
  intro z hz
  have hu : ‖z‖ ≤ r := by simpa using hz
  exact (rowHessian_diff ht p q z).trans (by gcongr)

variable {ι : Type*} [Fintype ι]

theorem cubic_update (X : ι → Example E) (ρ : ℝ) (u : E)
    (ht : ∀ i, |(X i).t| ≤ 1/2 ∧ |(X i).s| ≤ 1/2) : CubicRemainder (update X ρ u) := by
  have hi : CubicRemainder (fun x : E => x) := cubic_linear (ContinuousLinearMap.id ℝ E)
  have hg (i : ι) : CubicRemainder ((X i).grad u) :=
    (cubic_row _ _ _ (ht i).1).add (cubic_row _ _ _ (ht i).2)
  have hu := (hi.scale ρ).add ((cubic_sum Finset.univ hg).scale (Fintype.card ι : ℝ)⁻¹)
  unfold update empGrad
  simpa only [neg_smul,sub_eq_add_neg] using hi.add (hu.scale (-2))

theorem odd_update (X : ι → Example E) (ρ : ℝ) (u x : E) :
    update X ρ u (-x) = -update X ρ u x := by
  have h (i : ι) : (X i).grad u (-x) = -(X i).grad u x := by
    simp only [Example.grad,rowGrad,logit,inner_neg_right,neg_mul_neg,map_neg,smul_neg]
    abel
  have he : empGrad X ρ u (-x) = -empGrad X ρ u x := by
    simp only [empGrad,h,Finset.sum_neg_distrib,smul_neg]
    abel
  rw [update,he,smul_neg,update]
  abel

theorem CubicRemainder.departure {L q : ℝ} {e : E} (hc : CubicRemainder f)
    (hz : f 0 = 0) (hl : Leading (fderiv ℝ f 0) L q e) :
    ∃ C, Departure f (fderiv ℝ f 0) L C := by
  obtain ⟨M,C,hd,hc,h⟩ := hc
  refine ⟨C+1,hl.expands,hl.bound,by positivity,hz,?_⟩
  intro r x y hx hy
  rw [hd.fderiv]
  apply (h hx hy).trans
  gcongr
  linarith

theorem update_symmetric (X : ι → Example E) (ρ : ℝ) (u : E) :
    (fderiv ℝ (update X ρ u) 0).toLinearMap.IsSymmetric :=
  gate_symmetric X ρ u 0


theorem update_phase {L a q ρ : ℝ} {e w u : E} {X : ι → Example E}
    (ht : ∀ i, |(X i).t| ≤ 1/2 ∧ |(X i).s| ≤ 1/2)
    (hl : Leading (fderiv ℝ (update X ρ u) 0) L q e)
    (hs : StablePoint (update X ρ u) w) (ha : 0 < a)
    (harc : ∀ s ∈ Icc a (L*a), reaches (update X ρ u) (depart (update X ρ u) L (s • e)) w) :
    PhaseMap (update X ρ u) L a e w := by
  obtain ⟨C,hC⟩ := (cubic_update X ρ u ht).departure (update_zero X ρ u) hl
  exact ⟨(analytic_gate X ρ u).continuous,odd_update X ρ u,⟨C,q,hC,hl⟩,hs,ha,harc⟩

omit [Fintype ι] in
theorem sample_targets (v : E) (d : ℝ) (X : ι → E × E) (i : ι) :
    |(gaussianExample v d (X i)).t| ≤ 1/2 ∧ |(gaussianExample v d (X i)).s| ≤ 1/2 :=
  ⟨deviation_bound _,deviation_bound _⟩

theorem wins.order {x y u v : E} (h : wins f y x) (hy : |⟪u,y⟫_ℝ| < |⟪v,y⟫_ℝ|) :
    ∃ z, reaches f x z ∧ |⟪u,z⟫_ℝ| < |⟪v,z⟫_ℝ| := by
  rcases h with hz|hz
  · exact ⟨_,hz,hy⟩
  · exact ⟨_,hz,by simpa using hy⟩

variable [FiniteDimensional ℝ E]

theorem sample_selection {A L a b q r ρ : ℝ} {x y z w e v u : E} {X : ι → Example E}
    (ht : ∀ i, |(X i).t| ≤ 1/2 ∧ |(X i).s| ≤ 1/2)
    (hF : Leading (fderiv ℝ (update X ρ u) 0) A q v)
    (hG : Leading (fderiv ℝ (update X ρ 0) 0) L r e)
    (hx : ⟪e,x⟫_ℝ ≠ 0) (he : ⟪v,e⟫_ℝ ≠ 0)
    (hi : ∀ n, ⟪v,(fderiv ℝ (update X ρ 0) 0)^[n] x⟫_ℝ ≠ 0)
    (hz : StablePoint (update X ρ u) z) (hy : StablePoint (update X ρ u) y)
    (hw : StablePoint (update X ρ 0) w) (hw' : reaches (update X ρ u) w y)
    (ha : 0 < a) (hb : 0 < b)
    (h₁ : ∀ s ∈ Icc a (A*a), reaches (update X ρ u) (depart (update X ρ u) A (s • v)) z)
    (h₂ : ∀ s ∈ Icc b (L*b), reaches (update X ρ 0) (depart (update X ρ 0) L (s • e)) w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ,
      ((k:ℝ) ≤ phaseClock L ε-D → wins (update X ρ u) z ((update X ρ 0)^[k] (ε • x))) ∧
      (phaseClock L ε+D ≤ (k:ℝ) → wins (update X ρ u) y ((update X ρ 0)^[k] (ε • x))) :=
  (update_phase ht hF hz ha h₁).selection (update_phase ht hG hw hb h₂) hy hw' hx he hi
end
end GaussianComparison.Attention.Shortcut
