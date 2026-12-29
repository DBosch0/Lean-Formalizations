import GaussianComparison.Cascade.IsingCalls
import GaussianComparison.Gaussian.IBP
/-! Scalar densities for the tilted standard normal and the score identity. -/
open MeasureTheory ProbabilityTheory Real Filter Topology Set
noncomputable section
namespace GaussianComparison.Cascade.Ising

structure Density (c : ℝ) where
  p : ℝ → ℝ
  m : ℝ → ℝ
  pos : ∀ s, 0 < p s
  prob : ∫ s, p s = 1
  mass : Integrable p
  score : ∀ s, HasDerivAt p ((c*m s-s)*p s) s
  cont : Continuous m
  strict : StrictMono m
  range_m : Set.range m = interior

variable {c σ z a : ℝ}

lemma Density.cont_p (P : Density c) : Continuous P.p :=
  continuous_iff_continuousAt.mpr fun s => (P.score s).continuousAt

lemma Density.mean_int (P : Density c) : Integrable (fun s => P.m s * P.p s) :=
  P.mass.bdd_mul P.cont.aestronglyMeasurable (c := 1) (Eventually.of_forall fun s => by
    have H : P.m s ∈ interior := P.range_m ▸ Set.mem_range_self _
    rw [norm_eq_abs]; exact abs_le.mpr ⟨H.1.le,H.2.le⟩)

def tail (f : ℝ → ℝ) (s : ℝ) := ∫ u in Ioi s, f u

variable (P : Profile)

private lemma coord (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ w : Mark, g (w 0) ∂normal) = ∫ s, φ s * g s := by
  have e : normal.map (fun w => w 0) = gaussianReal 0 1 := brLaw_map_eval (r := 0)
    (fun _ => gaussianReal 0 1) 0
  rw [← Gauss.integral_gauss_eq,← e,integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable]

def Profile.weight (σ z a s : ℝ) := exp (z * P.L (a+σ*s))
def Profile.norm (σ z a : ℝ) := ∫ w : Mark, P.weight σ z a (w 0) ∂normal
def Profile.pdf (σ z a s : ℝ) := φ s * (P.weight σ z a s / P.norm σ z a)

lemma Profile.weight_deriv (s : ℝ) : HasDerivAt (P.weight σ z a)
    (z*σ*P.m (a+σ*s) * P.weight σ z a s) s := by
  have h : HasDerivAt (fun t : ℝ => a+σ*t) σ s := by simpa using
    (((hasDerivAt_id' s).const_mul σ).const_add a)
  unfold weight
  convert (((P.deriv _).comp s h).const_mul z).exp using 1
  simp only [Function.comp_apply]; ring!

lemma Profile.avg_pdf (σ z a : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    P.avg σ z f a = ∫ s, f (a+σ*s)*P.pdf σ z a s := by
  have hc : Continuous (P.weight σ z a) := continuous_iff_continuousAt.mpr fun s =>
    (P.weight_deriv s).continuousAt
  have h := coord (fun s => (P.weight σ z a s/P.norm σ z a)*f (a+σ*s))
    ((hc.measurable.div_const _).mul (hf.comp (by fun_prop)))
  rw [Profile.avg,tilt,integral_tilted]
  simp only [smul_eq_mul]
  refine h.trans (integral_congr_ae (Eventually.of_forall fun s => ?_))
  unfold pdf; ring

lemma Profile.pdf_prob (hp : P.finite σ z a) : ∫ s, P.pdf σ z a s = 1 := by
  have := isProbabilityMeasure_tilted hp
  have H := P.avg_pdf σ z a (fun _ => 1) measurable_const
  simpa [avg,tilt] using H.symm

def Profile.density (hσ : 0 < σ) (_hz : 0 ≤ z) (hp : P.finite σ z a) : Density (z*σ) where
  p := P.pdf σ z a
  m := fun s => P.m (a+σ*s)
  pos s := by
    have h : 0 < P.norm σ z a := integral_exp_pos hp
    unfold pdf weight; rw [φ_eq]; positivity
  prob := P.pdf_prob hp
  mass := by
    by_contra hn
    have H := P.pdf_prob hp
    rw [integral_undef hn] at H
    exact zero_ne_one H
  score s := by
    unfold pdf
    convert (hasDerivAt_φ s).mul ((P.weight_deriv s).div_const (P.norm σ z a)) using 1
    ring
  cont := P.cont.comp (by fun_prop : Continuous (fun t => a+σ*t))
  strict := fun _ _ h => P.strict (by nlinarith)
  range_m := by
    rw [← P.range_m]
    exact Set.Subset.antisymm (by rintro _ ⟨t,rfl⟩; exact ⟨_,rfl⟩)
      (by rintro _ ⟨t,rfl⟩; exact ⟨(t-a)/σ,by dsimp; rw [mul_div_cancel₀ _ hσ.ne',add_sub_cancel]⟩)

end GaussianComparison.Cascade.Ising
