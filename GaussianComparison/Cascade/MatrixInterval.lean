import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! A one-coordinate proof of the matrix-weighted inequality on intervals.
For a positive definite matrix G and a column b, solve (G u)' = G c - b
with both endpoint values zero. The boundary term in the comparison then
vanishes. The form of the inequality allows further coordinates to be
held fixed while one coordinate is integrated out. -/
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.Operator
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw.Interval
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "V" => I → ℝ
local notation "M" => Matrix I I ℝ

omit [DecidableEq I] in
private lemma sym (G : M) (h : G.IsHermitian) (u v : V) :
    u ⬝ᵥ G *ᵥ v = v ⬝ᵥ G *ᵥ u := by
  have e : Gᵀ = G := by simpa using h.eq
  rw [dotProduct_mulVec, ← e, vecMul_transpose, e, dotProduct_comm]

omit [DecidableEq I] in
private lemma dp {u v : ℝ → (V)} {a b : V} {x : ℝ}
    (hu : HasDerivAt u a x) (hv : HasDerivAt v b x) :
    HasDerivAt (fun t => u t ⬝ᵥ v t) (a ⬝ᵥ v x + u x ⬝ᵥ b) x := by
  simp only [dotProduct, ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hu i).mul (hasDerivAt_pi.mp hv i)

omit [DecidableEq I] in
-- Matrix-vector product rule.
theorem mv {G : ℝ → M} {H : M} {u : ℝ → (V)} {a : V} {x : ℝ}
    (hg : ∀ i j, HasDerivAt (fun t => G t i j) (H i j) x) (hu : HasDerivAt u a x) :
    HasDerivAt (fun t => G t *ᵥ u t) (H *ᵥ u x + G x *ᵥ a) x :=
  hasDerivAt_pi.mpr fun i => dp (hasDerivAt_pi.mpr (hg i)) hu

private lemma solve {G : ℝ → M} {H : M} {x : ℝ}
    (hg : ∀ i j, HasDerivAt (fun t => G t i j) (H i j) x) (hp : (G x).PosDef)
    {F : ℝ → (V)} (hf : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun t => (G t)⁻¹ *ᵥ F t) x := by
  have hg' : DifferentiableAt ℝ (fun t i j => G t i j) x :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => (hg i j).differentiableAt
  have dg : DifferentiableAt ℝ G x :=
    (Matrix.ofLinearEquiv ℝ : (I → I → ℝ) ≃ₗ[ℝ] M).toContinuousLinearEquiv.differentiableAt.comp x hg'
  have di : DifferentiableAt ℝ (fun t => (G t)⁻¹) x := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse (𝕜 := ℝ) hp.isUnit).comp x dg
  have de (i j : I) : DifferentiableAt ℝ (fun t => (G t)⁻¹ i j) x :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiableAt.comp x di
  exact differentiableAt_pi.mpr fun i =>
    (dp (hasDerivAt_pi.mpr (fun j => (de i j).hasDerivAt)) hf.hasDerivAt).differentiableAt

def avg (l r : ℝ) (G : ℝ → M) : M := Matrix.of fun i j => ∫ t in l..r, G t i j

omit [DecidableEq I] in
theorem avg_mul (l r : ℝ) (G : ℝ → M) (hg : ∀ i j, Continuous fun t => G t i j)
    (c : V) (i : I) :
    (∫ t in l..r, (G t *ᵥ c) i) = (avg l r G *ᵥ c) i := by
  simp only [mulVec, dotProduct, avg, of_apply]
  rw [intervalIntegral.integral_finsetSum (f := fun j t => G t i j * c j) fun j _ => ((hg i j).mul continuous_const).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_mul_const]

omit [DecidableEq I] in
theorem avg_pos {l r : ℝ} (hl : l < r) {G : ℝ → M}
    (hg : ∀ i j, Continuous fun t => G t i j) (hp : ∀ t, (G t).PosDef) :
    (avg l r G).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [avg, conjTranspose_apply, of_apply, star_trivial]
    exact intervalIntegral.integral_congr fun t _ => by
      simpa using congrArg (fun m : M => m i j) (hp t).isHermitian.eq
  · intro v hv
    have hc (i : I) : Continuous fun t => (G t *ᵥ v) i :=
      continuous_finsetSum _ fun j _ => (hg i j).mul continuous_const
    have hpos (t : ℝ) : 0 < star v ⬝ᵥ G t *ᵥ v := (hp t).dotProduct_mulVec_pos hv
    have hcc : Continuous fun t => star v ⬝ᵥ G t *ᵥ v :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
    have h := intervalIntegral.integral_pos hl hcc.continuousOn (fun t _ => (hpos t).le)
      ⟨l,⟨le_rfl,hl.le⟩,hpos l⟩
    unfold dotProduct at h ⊢
    rw [intervalIntegral.integral_finsetSum (f := fun i t => star v i * (G t *ᵥ v) i) fun i _ =>
      (continuous_const.mul (hc i)).intervalIntegrable _ _] at h
    simp_rw [intervalIntegral.integral_const_mul, avg_mul l r G hg] at h
    exact h

omit [DecidableEq I] in
private lemma gain {G H K : M} {b d c u v : V} {h : ℝ}
    (hp : G.PosDef) (hh : H.IsHermitian)
    (eq : H *ᵥ u + G *ᵥ v = G *ᵥ c - b)
    (bound : ∀ y : V, G *ᵥ y = b + H *ᵥ u →
      h + 2 * (u ⬝ᵥ d) + u ⬝ᵥ K *ᵥ u ≤ y ⬝ᵥ G *ᵥ y) :
    h - c ⬝ᵥ G *ᵥ c + (2 * (v ⬝ᵥ b + u ⬝ᵥ d) +
      (v ⬝ᵥ H *ᵥ u + u ⬝ᵥ (K *ᵥ u + H *ᵥ v))) ≤ 0 := by
  have e : G *ᵥ (c - v) = b + H *ᵥ u := by
    rw [mulVec_sub, sub_eq_iff_eq_add, add_assoc, eq, add_sub_cancel]
  have h1 := bound (c-v) e
  rw [sub_dotProduct, mulVec_sub, dotProduct_sub, dotProduct_sub, sym G hp.isHermitian c v] at h1
  have h2 := congrArg (fun z => v ⬝ᵥ z) eq
  simp only [dotProduct_add, dotProduct_sub] at h2
  have h3 : 0 ≤ v ⬝ᵥ G *ᵥ v := by
    by_cases hv : v = 0
    · simp [hv]
    · simpa using (hp.dotProduct_mulVec_pos hv).le
  rw [dotProduct_add, sym H hh u v]
  linarith

private lemma prim {f : ℝ → ℝ} (hf : Continuous f) (l x : ℝ) :
    HasDerivAt (fun t => ∫ s in l..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Eliminate one coordinate from the quadratic inequality. The conclusion
uses the inverse of the integral of G, so the correction is constant. -/
theorem marginal {l r : ℝ} (hl : l < r)
    {G H K : ℝ → M} {b d : ℝ → (V)} {h : ℝ → ℝ}
    (hp : ∀ t, (G t).PosDef)
    (hg : ∀ t i j, HasDerivAt (fun x => G x i j) (H t i j) t)
    (hh : ∀ t i j, HasDerivAt (fun x => H x i j) (K t i j) t)
    (hb : ∀ t, HasDerivAt b (d t) t)
    (hc : Continuous h)
    (bound : ∀ t (u y : V), G t *ᵥ y = b t + H t *ᵥ u →
      h t + 2 * (u ⬝ᵥ d t) + u ⬝ᵥ K t *ᵥ u ≤ y ⬝ᵥ G t *ᵥ y) :
    ∃ c : V, avg l r G *ᵥ c = (fun i => ∫ t in l..r, b t i) ∧
      (∫ t in l..r, h t) ≤ c ⬝ᵥ avg l r G *ᵥ c := by
  have cg (i j : I) : Continuous fun t => G t i j :=
    continuous_iff_continuousAt.mpr fun t => (hg t i j).continuousAt
  have cb (i : I) : Continuous fun t => b t i :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pi.mp (hb t) i).continuousAt
  have sh (t : ℝ) : (H t).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial]
    have e : (fun x => G x j i) = fun x => G x i j := by
      funext x
      simpa using congrArg (fun m : M => m i j) (hp x).isHermitian.eq
    have h1 := hg t j i
    rw [e] at h1
    exact h1.unique (hg t i j)
  let c := (avg l r G)⁻¹ *ᵥ (fun i => ∫ t in l..r, b t i)
  have ec : avg l r G *ᵥ c = (fun i => ∫ t in l..r, b t i) := by
    unfold c
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp (avg_pos hl cg hp).isUnit),
      one_mulVec]
  refine ⟨c,ec,?_⟩
  let F (t : ℝ) (i : I) := ∫ x in l..t, (G x *ᵥ c) i - b x i
  have cm (i : I) : Continuous fun x => (G x *ᵥ c) i :=
    continuous_finsetSum _ fun j _ => (cg i j).mul continuous_const
  have dF (t : ℝ) : HasDerivAt F (G t *ᵥ c - b t) t :=
    hasDerivAt_pi.mpr fun i => prim ((cm i).sub (cb i)) l t
  let u (t : ℝ) := (G t)⁻¹ *ᵥ F t
  have du (t : ℝ) := (solve (hg t) (hp t) (dF t).differentiableAt).hasDerivAt
  have sol : (fun t => G t *ᵥ u t) = F := by
    funext t
    unfold u
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hp t).isUnit), one_mulVec]
  have ul : u l = 0 := by
    have h0 : F l = 0 := by funext i; simp [F]
    simp [u,h0]
  have ur : u r = 0 := by
    have hr : F r = 0 := by
      funext i
      unfold F
      rw [intervalIntegral.integral_sub ((cm i).intervalIntegrable _ _) ((cb i).intervalIntegrable _ _),
        avg_mul l r G cg, ec]
      simp
    simp [u,hr]
  let P (t : ℝ) := (∫ x in l..t, h x - c ⬝ᵥ G x *ᵥ c) +
    (2 * (u t ⬝ᵥ b t) + u t ⬝ᵥ H t *ᵥ u t)
  have cq : Continuous fun x => c ⬝ᵥ G x *ᵥ c :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (cm i)
  have dec : Antitone P := by
    apply antitone_of_hasDerivAt_nonpos (fun t => (prim (hc.sub cq) l t).add
      (((dp (du t) (hb t)).const_mul 2).add (dp (du t) (mv (hh t) (du t)))))
    intro t
    have de : H t *ᵥ u t + G t *ᵥ deriv u t = G t *ᵥ c - b t := by
      have he : HasDerivAt (fun x => G x *ᵥ u x) _ t := mv (hg t) (du t)
      rw [sol] at he
      exact he.unique (dF t)
    exact gain (hp t) (sh t) de (bound t (u t))
  have h1 := dec hl.le
  simp only [P,ul,ur,zero_dotProduct,mul_zero,add_zero,intervalIntegral.integral_same] at h1
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (cq.intervalIntegrable _ _)] at h1
  apply sub_nonpos.mp
  convert h1 using 2
  unfold dotProduct
  rw [intervalIntegral.integral_finsetSum (f := fun i t => c i * (G t *ᵥ c) i)
    fun i _ => (continuous_const.mul (cm i)).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, avg_mul l r G cg]

end GaussianComparison.Cascade.FixedLaw.Interval
