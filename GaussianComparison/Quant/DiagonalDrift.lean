import GaussianComparison.Quant.FlowDerivative
import GaussianComparison.Quant.DriftAnalytic

namespace GaussianComparison.Quant.DiagonalDrift
open DiscEstimate DriftFields Filter Topology
noncomputable section
variable {F : ℂ → ℂ} {X : State} {s : ℂ}

theorem twice (h : AnalyticAt ℂ F 0) :
    deriv (deriv F) 0 = 2*deriv (fun z => dd F z 0) 0 := by
  let g := fun z => dd F z 0
  have hg : AnalyticAt ℂ g 0 := DriftAnalytic.divided h 0
  have he (z : ℂ) : F z = F 0 + z*g z := by
    by_cases hz : z = 0
    · simp [hz]
    simp only [g,dd,hz,↓reduceIte,sub_zero,mul_div_cancel₀ _ hz]
    ring
  have hu : deriv F =ᶠ[𝓝 (0:ℂ)] fun z => g z + z*deriv g z := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have hd := ((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).const_add (F 0)
    simpa only [one_mul] using (hd.congr_of_eventuallyEq
      (show F =ᶠ[𝓝 z] _ from Eventually.of_forall he)).deriv
  rw [hu.deriv_eq]
  have hd := hg.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' (0:ℂ)).mul hg.deriv.differentiableAt.hasDerivAt)
  simpa [two_mul,g] using! hd.deriv

def G (X : State) (s : ℂ) (z : ℂ) := cov X s z 0
def D (X : State) (z : ℂ) := (X.R z)⁻¹

theorem diagonal (hl : AnalyticAt ℂ X.L 0) (s A b : ℂ) :
    HasDerivAt (fun z => gamma X s A b z z) ((2-2*b)*deriv (G X s) 0) 0 := by
  have h : AnalyticAt ℂ (G X s) 0 :=
    ((DriftAnalytic.divided hl 0).sub analyticAt_const).mul analyticAt_const
  have hd : HasDerivAt (fun z => cov X s z z) (2*deriv (G X s) 0) 0 := by
    have hu := (((DriftAnalytic.divided hl 0).differentiableAt.hasDerivAt.sub_const X.B).mul_const
      s⁻¹).deriv
    have he : deriv (G X s) 0 = deriv (fun z => dd X.L z 0) 0*s⁻¹ := hu
    simp only [cov,dd,↓reduceIte,he]
    convert (hl.deriv.differentiableAt.hasDerivAt.sub_const X.B).mul_const s⁻¹ using 1
    rw [twice hl]; unfold dd; ring
  have hg := h.differentiableAt.hasDerivAt
  convert (((hg.add hg).const_mul b).const_sub A).add hd using 1 <;> first | rfl | ring

theorem formula (hl : AnalyticAt ℂ X.L 0) (hr : AnalyticAt ℂ X.R 0) (hn : X.R 0 ≠ 0)
    (s A b : ℂ) :
    deriv (drift X s A b).L 0 =
      s*(deriv (D X) 0 * (A+(1-2*b)*variance X s) +
        D X 0*((2-2*b)*deriv (G X s) 0)) := by
  have h : AnalyticAt ℂ (D X) 0 := hr.inv hn
  have hd := ((h.differentiableAt.hasDerivAt.const_mul s).mul (diagonal hl s A b)).deriv
  refine hd.trans ?_
  simp only [gamma,variance]
  ring

variable {P : ℝ → State} {u A b : ℝ → ℂ} {T t : ℝ}

def change (X : State) (s A b : ℂ) :=
  (2-2*b)*(variance X s + D X 0*deriv (G X s) 0) +
    (deriv (D X) 0-1)*(A+(1-2*b)*variance X s)

theorem differentiate (hl : AnalyticAt ℂ (P t).L 0) (hr : AnalyticAt ℂ (P t).R 0)
    (hn : (P t).R 0 ≠ 0) (hu : u t ≠ 0)
    (hs : HasDerivWithinAt u (-u t) (Set.Icc 0 T) t)
    (h1 : HasDerivWithinAt (fun w => deriv (P w).L 0)
      (deriv (drift (P t) (u t) (A t) (b t)).L 0) (Set.Icc 0 T) t)
    (h2 : HasDerivWithinAt (fun w => (P w).B) (u t*A t) (Set.Icc 0 T) t) :
    HasDerivWithinAt (fun w => variance (P w) (u w))
      (change (P t) (u t) (A t) (b t)) (Set.Icc 0 T) t := by
  have h := (h1.sub h2).div hs hu
  rw [formula hl hr hn] at h
  convert h using 1
  · ext1 w
    simp [variance,cov,dd,div_eq_mul_inv]
  simp only [change,variance,cov,dd,↓reduceIte,Pi.sub_apply]
  field_simp
  ring

open FieldDiscs DiscIntegral DiscEstimate Metric Set in
theorem endpoint {V M N : ℝ} (hp : Regular P T V M)
    (hq : Regular (fun w => drift (P w) (u w) (A w) (b w)) T V N)
    (hn : 0 < N) (hv : 0 < V)
    (hc : RealTime (fun w => drift (P w) (u w) (A w) (b w)) T V)
    (he : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      ∀ r ∈ Icc 0 T, read (P r) (j,z,y) - read (P 0) (j,z,y) =
        ∫ w in (0:ℝ)..r, read (drift (P w) (u w) (A w) (b w)) (j,z,y))
    (ht : t ∈ Icc 0 T) (hr : (P t).R 0 ≠ 0) (hu : u t ≠ 0)
    (hs : HasDerivWithinAt u (-u t) (Icc 0 T) t) :
    HasDerivWithinAt (fun w => (variance (P w) (u w)).re)
      (change (P t) (u t) (A t) (b t)).re (Icc 0 T) t := by
  have h0 : (0:ℂ) ∈ disc V := mem_closedBall_self hv.le
  have h := differentiate (P:=P) (A:=A) (b:=b)
    (hp.left t ht .L 0 h0 0 h0) (hp.left t ht .R 0 h0 0 h0) hr hu hs
    (FlowDerivative.shift hp hq hn hv hc he ht .L)
    (FlowDerivative.base hp hq hn hv hc he ht .B)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h
end
end GaussianComparison.Quant.DiagonalDrift
