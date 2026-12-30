import GaussianComparison.Quant.Rotation

namespace GaussianComparison.Quant.RotationField
open Set Filter Topology Real Variational HaarPath HaarSpace FreeTrace Trajectory
open FieldDiscs FeatureState GridClock GridFlow Rotation DriftFields DiagonalDrift
open scoped RealInnerProductSpace NNReal
noncomputable section
variable {b : Params} (w : Sample b) {U : ℝ} (t : ℝ)

theorem lt : layer w t < width w := GridClock.lt w.input.pos t
def iso := embed w.input.e (lt w t).le w.orth
def regressor := StepGeometry.target (iso w t) (state w (layer w t)) 0
def var := SlopeError.V (free w t) (regressor w t)
def spread := SpreadBound.spread (CompressedMetric.op (iso w t) w.input.m) (free w t)

theorem onto : LinearMap.range (iso w t).toLinearMap = (state w (layer w t)).S :=
  embed_range w.input.m w.input.e w.orth b.f w.input.data.top (lt w t).le

theorem same :
    CompressedMetric.op (iso w t) (state w (layer w t)) = CompressedMetric.op (iso w t) w.input.m := by
  ext x : 1
  apply ext_inner_right ℝ
  intro y
  rw [CompressedMetric.form,CompressedMetric.form]
  exact congrArg (fun H : LinearMap.BilinForm ℝ (EuclideanSpace ℝ w.input.P) =>
    H (iso w t x) (iso w t y)) (PathBounds.constant _ _ _ _).1

theorem start : (var w 0:ℝ) = mass w.input := by
  have hv := StepIdentity.target_image (onto w 0) (fixed w (lt w 0).le) (z:=0) le_rfl
  have he : state w (layer w 0) = w.input.m := by rw [layer,GridClock.zero]; rfl
  rw [he,TestKernel.start _ w.input.data.top,w.input.data.init,sub_zero] at hv
  change ‖regressor w 0‖^2/(free w 0:ℝ) = _
  rw [← (iso w 0).norm_map,regressor,he,hv,free,layer,GridClock.zero,Nat.sub_zero]
  rfl

def fraction := ((GridClock.scale (width w) t : ℝ):ℂ)
structure Match (X : State) : Prop where
  real : ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), read X (j,z,y) = obs w (layer w t) j z y
  analytic : ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), AnalyticAt ℂ (fun u => read X (j,u,y)) z ∧
      AnalyticAt ℂ (fun u => read X (j,z,u)) y

variable {w t} {X : State} (h : Match w t X)
include h

theorem seen (j : Tag) (z : ℝ) (hz : 0 ≤ z) (y : ℝ) (hy : 0 ≤ y) :
    read X (j,z,y) = observe (state w (layer w t)) (width w) (free w t) w.input.T j z y :=
  (h.real j z hz y hy).trans (congrArg Complex.ofReal (see w (lt w t).le j hz hy))

theorem record : RealRestriction.Record X (state w (layer w t)) (width w) :=
  ⟨fun z hz => seen h .L z hz 0 le_rfl,fun z hz => (h.analytic .L z hz 0 le_rfl).1,
    seen h .B 0 le_rfl 0 le_rfl,fixed w (lt w t).le⟩

theorem variance_eq : variance X (fraction w t) = (var w t:ℝ) :=
  StepIdentity.variance_eq (onto w t) (record h) w.input.pos (free w t)

theorem upper : ‖deriv (G X (fraction w t)) 0‖ ≤ (variance X (fraction w t)).re/b.a := by
  rw [← lower w (layer w t)]
  exact RealRestriction.estimate (d:=(free w t:ℝ)) (record h)
    (by exact_mod_cast w.input.pos) (by exact_mod_cast Nat.sub_pos_of_lt (lt w t))

theorem spectral : 1/b.H ≤ (X.R 0).re ∧ spread w t/b.H^2 ≤ (deriv (D X) 0).re-1 := by
  have hv : DifferentiableAt ℂ X.R (0:ℂ) := by
    have h1 : AnalyticAt ℂ X.R ((0:ℝ):ℂ) := (h.analytic .R 0 le_rfl 0 le_rfl).1
    simpa using h1.differentiableAt
  unfold spread
  rw [← same]
  exact SpreadBound.finite _ _ (onto w t) (HaarSpace.dim w.input.e (lt w t).le)
    (Nat.sub_pos_of_lt (lt w t)) (zero_lt_one.trans_le b.large)
    (fun x hx => by simpa [hx] using (budget w (lt w t).le).upper x)
    (fun z hz => seen h .R z hz 0 le_rfl) hv

theorem prediction (j : Tag) (z : ℝ) (hz : 0 ≤ z) (y : ℝ) (hy : 0 ≤ y) :
    read (drift X (fraction w t) (CutoffMoments.A b.f (var w t))
      (CutoffMoments.slope b.f (var w t))) (j,z,y) = pred w (layer w t) j z y := by
  have hv := (StepIdentity.allFields (onto w t) (fixed w (lt w t).le) w.input.pos
    (Nat.sub_pos_of_lt (lt w t)) w.input.data.sym (seen h) h.analytic hz hy j b.f).2
  have hc := current _ b.f _ (frameAt w (lt w t).le)
  exact hv.trans (congrArg Complex.ofReal (PrefixMatch.mean _ (width w) (free w t) b.f
    ⟨hc.1,hc.2⟩ (onto w t) (fixed w (lt w t).le) w.input.m
    (PathBounds.constant _ _ _ _).2.2.symm hz hy j).symm)

end
end GaussianComparison.Quant.RotationField
