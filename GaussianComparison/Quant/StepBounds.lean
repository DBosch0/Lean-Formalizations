import GaussianComparison.Quant.StepDrift

namespace GaussianComparison.Quant.StepBounds
open Variational PathBounds LinearMap StepGeometry Real
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (U : G →ₗᵢ[ℝ] E) {m : MetricData E} {T : E →ₗ[ℝ] E} {d p : ℕ} {H W A z t : ℝ}

theorem monotone (m : MetricData E) {y : ℝ} (hy : 0 ≤ y) (hz : y ≤ z) :
    ‖Q m z‖ ≤ ‖Q m y‖ := by
  rcases hz.eq_or_lt with rfl|hlt
  · exact le_rfl
  have h1 := (minimum m hy (feasible m (hy.trans hz))).2.1
  have h2 := (minimum m (hy.trans hz) (feasible m hy)).2.1
  unfold obj at h1 h2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith

theorem project (x : E) : ‖adjoint U.toLinearMap x‖ ≤ ‖x‖ := by
  by_cases hx : ‖adjoint U.toLinearMap x‖ = 0
  · exact hx.trans_le (norm_nonneg _)
  apply le_of_mul_le_mul_left _ ((norm_nonneg _).lt_of_ne (Ne.symm hx))
  rw [← sq,← real_inner_self_eq_norm_sq,adjoint_inner_right]
  exact (real_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.coe_toLinearMap,U.norm_map])

def limit (a H W A : ℝ) := max (√(cap a H W*A)) (H*(√(cap a H W*A)+√(W*A))/a)

theorem rescale {x c : ℝ} (hd : 0 < d) (ha : (p:ℝ)/d ≤ A)
    (hc : 0 ≤ c) (hx : x^2 ≤ c*p) : x/√(d:ℝ) ≤ √(c*A) := by
  apply le_sqrt_of_sq_le
  rw [div_pow,sq_sqrt (by positivity)]
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha hc)

theorem bounds (h : Budget m p H W) (hd : 0 < d) (ha : (p:ℝ)/d ≤ A)
    (ht : ∀ x, ‖T x‖ ≤ H*‖x‖) (hz : 0 ≤ z) (hy : 0 ≤ t) :
    ‖target U m z‖/√(d:ℝ) ≤ limit m.a H W A ∧
    ‖linear U m T z t‖/√(d:ℝ) ≤ limit m.a H W A := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast h.hp
  have hh := h.hh
  have h0 := m.pos
  have hw : 0 ≤ W := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h.weight) hp
  have hc : 0 ≤ cap m.a H W := by unfold cap; positivity
  have h1 := rescale hd ha hc (PathBounds.bounds h).2
  have h2 := rescale hd ha hw h.weight
  refine ⟨le_trans (div_le_div_of_nonneg_right ((project U _).trans (monotone m le_rfl hz))
    (by positivity)) (h1.trans (le_max_left ..)),le_trans ?_ (le_max_right ..)⟩
  have h3 := (project U _).trans (norm_bound m hz (T (TestKernel.err m t)))
  refine (div_le_div_of_nonneg_right (h3.trans (div_le_div_of_nonneg_right
    (ht _) h0.le)) (by positivity : 0 ≤ √(d:ℝ))).trans ?_
  rw [div_right_comm,mul_div_assoc]
  have h4 := (norm_sub_le (Q m t) m.w).trans
    (add_le_add (monotone m le_rfl hy) le_rfl)
  have h5 := div_le_div_of_nonneg_right h4 (by positivity : 0 ≤ √(d:ℝ))
  rw [add_div] at h5
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h5.trans (add_le_add h1 h2)) hh.le) h0.le


open MeasureTheory StepEstimate StepCost StepDrift SlopeError FieldDiscs
variable [MeasurableSpace G] [BorelSpace G] {f : ℝ → ℝ} {B u : ℝ}

theorem allFields (e : OrthonormalBasis (Fin d) ℝ G) (h : Budget m p H W) (hh : 1 ≤ H)
    (hd : 2 ≤ d) (hp : d ≤ p) (ha : (p:ℝ)/d ≤ A)
    (hU : range U.toLinearMap = m.S) (hq : ∀ x ∈ m.S, ⟪x,m.q⟫ = 0)
    (hT : T.IsSymmetric) (hT' : ∀ x, ‖T x‖ ≤ H*‖x‖)
    (hf : Monotone f) (grid : Finset ℝ) (hg : ∀ x, f x ∈ grid) (hb : ∀ x, |f x| ≤ B)
    (hu : 0 < u) (hu' : u < 1) (hz : 0 ≤ z) (ht : 0 ≤ t) (j : Tag) :
    Fits (sphere G) (fun x => clock d j *
      (FeatureState.observe (post U m f x) p (d-1) T j z t - FeatureState.observe m p d T j z t))
      (mean U m T f p d j z t) (cost m.a H B (limit m.a H W A) j z t) (args d grid.card u) := by
  have hd' : 0 < d := by omega
  have s : Coefficients.Setup (sphere G) U m d H :=
    ⟨DirectionLaw.uniform e hd',by rw [Module.finrank_eq_card_basis e.toBasis,Fintype.card_fin],
      hd',hU,h.hh,fun x hx => by simpa [hx] using h.upper x⟩
  obtain ⟨hx,hl⟩ := bounds U h hd' ha hT' hz ht
  obtain ⟨hy,hr⟩ := bounds U h hd' ha hT' ht hz
  have hv := estimates s e hf grid hg hb hu hu' hp hh hT' hz ht hx hy hl hr j
  have he : change U m T f p d j z t =ᵐ[sphere G] (fun x => clock d j *
      (FeatureState.observe (post U m f x) p (d-1) T j z t - FeatureState.observe m p d T j z t)) := by
    filter_upwards [s.sphere.unit] with x hn
    have hs : U x ∈ m.S := hU ▸ show U x ∈ range U.toLinearMap from ⟨x,rfl⟩
    exact (exactStep U m T f p hd hT hz ht hs ((U.norm_map _).trans hn) (hq _ hs) j).symm
  exact ⟨(Estimate.lp hv).ae_eq he,by rw [← integral_congr_ae he]; exact Estimate.bias hv,
    le_trans (le_of_eq (integral_congr_ae (by filter_upwards [he] with x hxx; rw [hxx])))
      (Estimate.second hv)⟩

end
end GaussianComparison.Quant.StepBounds
