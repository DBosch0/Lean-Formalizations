import GaussianComparison.BEN.PicardGlobal

/-! Galerkin approximation with distinct conjugates and paired H¹ sources.
All bounds use common curvature constants. No norm of the vector of labels
enters the flow estimates except through the initial gradient. -/
open MeasureTheory intervalIntegral RealInnerProductSpace Polynomial Set Filter Topology
open scoped NNReal BoundedContinuousFunction

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GaussianComparison.BENRow

open GaussianComparison.Legendre GaussianComparison.BENP

variable {Kg : ℕ}

local notation "EB" => EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Ew" => EuclideanSpace ℝ κ
local notation "Ev" => EuclideanSpace ℝ ι

/-- `v_i = ℓ'((Xw)_i − ξ_i)`. -/
noncomputable def dualVRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (ξ : ι → ℝ) (w : Ew) : Ev :=
  WithLp.toLp 2 fun i => lp i (∑ j, X i j * w j - ξ i)

/-- `∇Φ(w) = Xᵀℓ'(Xw − ξ) + r'(w)`. -/
noncomputable def gradFRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (w : Ew) : Ew :=
  WithLp.toLp 2 fun j => ∑ i, X i j * dualVRows X lp ξ w i + r' (w j)


section Grad

variable {X : ι → κ → ℝ} {s A μ L : ℝ} {lp : ι → ℝ → ℝ} {r' : ℝ → ℝ} (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s) (hA : 0 ≤ A)

include hs hX hA in
/-- `v` is `As`-Lipschitz in `w`. -/
lemma dualV_lipRows (hl : ∀ i a b, |lp i a - lp i b| ≤ A * |a - b|) (w w' : Ew) :
    ‖dualVRows X lp ξ w - dualVRows X lp ξ w'‖ ≤ A * s * ‖w - w'‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [nsq]
  have h := mul_le_mul_of_nonneg_left (Xw_le hs hX (w - w')) (sq_nonneg A)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : ∑ j, X i j * (w - w') j = (∑ j, X i j * w j - ξ i) - (∑ j, X i j * w' j - ξ i) := by
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have h1 := hl i (∑ j, X i j * w j - ξ i) (∑ j, X i j * w' j - ξ i)
  rw [← e] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  exact h2

/-- `⟪∇Φ(w) − ∇Φ(w'), x⟫ = (Δv)·Xx + Δr'·x`. -/
private lemma grad_innerRows (w w' x : Ew) : ⟪gradFRows X lp r' ξ w - gradFRows X lp r' ξ w', x⟫ =
    bil X (fun i => (dualVRows X lp ξ w - dualVRows X lp ξ w') i) (fun j => x j) +
      ∑ j, (r' (w j) - r' (w' j)) * x j := by
  rw [inner_sum, bil_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∑ i, X i j * (dualVRows X lp ξ w - dualVRows X lp ξ w') i =
      ∑ i, X i j * dualVRows X lp ξ w i - ∑ i, X i j * dualVRows X lp ξ w' i := by
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  simp only [PiLp.sub_apply, gradFRows]
  ring

include hs hX hA in
/-- **`∇Φ` is `(As² + L)`-Lipschitz.** -/
lemma gradF_lipRows (hL : 0 ≤ L) (hl : ∀ i a b, |lp i a - lp i b| ≤ A * |a - b|) (hr : ML r' μ L) (w w' : Ew) :
    ‖gradFRows X lp r' ξ w - gradFRows X lp r' ξ w'‖ ≤ (A * s ^ 2 + L) * ‖w - w'‖ := by
  set D := gradFRows X lp r' ξ w - gradFRows X lp r' ξ w'
  have h1 := grad_innerRows (X := X) (lp := lp) (r' := r') ξ w w' D
  have h0 : ⟪D, D⟫ = ‖D‖ ^ 2 := real_inner_self_eq_norm_sq D
  have b1 := (le_abs_self _).trans (bil_le hs hX (dualVRows X lp ξ w - dualVRows X lp ξ w') D)
  have b2 : s * ‖dualVRows X lp ξ w - dualVRows X lp ξ w'‖ * ‖D‖ ≤ s * (A * s * ‖w - w'‖) * ‖D‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dualV_lipRows ξ hs hX hA hl w w') hs) (norm_nonneg _)
  set R : Ew := WithLp.toLp 2 fun j => r' (w j) - r' (w' j)
  have hR : ‖R‖ ≤ L * ‖w - w'‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, nsq, nsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hr.lip (w j) (w' j)) 2
    rw [sq_abs, mul_pow, sq_abs] at h2
    exact h2
  have b3 : ∑ j, (r' (w j) - r' (w' j)) * D j ≤ L * ‖w - w'‖ * ‖D‖ := by
    have : ∑ j, (r' (w j) - r' (w' j)) * D j = ⟪R, D⟫ := by rw [inner_sum]
    rw [this]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  rcases (norm_nonneg D).eq_or_lt with hD | hD
  · rw [← hD]; positivity
  · refine le_of_mul_le_mul_right ?_ hD
    nlinarith

/-- **`∇Φ` is monotone.** -/
lemma gradF_monoRows (hμ : 0 ≤ μ) (hm : ∀ i a b, 0 ≤ (lp i a - lp i b) * (a - b)) (hr : ML r' μ L) (w w' : Ew) :
    0 ≤ ⟪gradFRows X lp r' ξ w - gradFRows X lp r' ξ w', w - w'⟫ := by
  rw [grad_innerRows]
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun j _ => ?_)
  · have e : ∑ j, X i j * (w - w') j = (∑ j, X i j * w j - ξ i) - (∑ j, X i j * w' j - ξ i) := by
      simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]; exact hm i _ _
  · have := hr.mono (w j) (w' j)
    exact (mul_nonneg hμ (sq_nonneg _)).trans this


end Grad

private lemma dualV_xi_lipRows {X : ι → κ → ℝ} {A : ℝ} {lp : ι → ℝ → ℝ} (hA : 0 ≤ A) (hl : ∀ i a b, |lp i a - lp i b| ≤ A * |a - b|)
    (ξ ξ' : ι → ℝ) (w : Ew) :
    ‖dualVRows X lp ξ w - dualVRows X lp ξ' w‖ ≤ A * ‖(WithLp.toLp 2 ξ : Ev) - WithLp.toLp 2 ξ'‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [nsq, mul_pow, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hl i (∑ j, X i j * w j - ξ i) (∑ j, X i j * w j - ξ' i)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  simp only [PiLp.sub_apply, dualVRows, PiLp.toLp_apply]
  exact h2.trans (le_of_eq (by ring))

/-- The field `G(t, w) = ∇Φ_{ξ − h^L(t)}(w) + h^R(t)`. -/
noncomputable def GsRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ) (t : ℝ)
    (w : Ew) : Ew :=
  gradFRows X lp r' (xiT ξ hL t) w + WithLp.toLp 2 fun j => hR j t

/-- `v(t, w) = ℓ'(Xw − ξ + h^L(t))`. -/
noncomputable def VsRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (t : ℝ) (w : Ew) : Ev :=
  dualVRows X lp (xiT ξ hL t) w

/-- The path `(w, v, v, −w)` of a curve. -/
noncomputable def gsPathRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -GsRows X lp r' ξ hL hR t (γ t) j, fun i t => VsRows X lp ξ hL t (γ t) i,
    fun i t => VsRows X lp ξ hL t (γ t) i, fun j t => -γ t j⟩

/-- Its derivatives. -/
noncomputable def gsDRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (γ : ℝ → Ew) : Path ι κ :=
  ⟨fun j t => -(fderiv ℝ (fun p : ℝ × Ew => GsRows X lp r' ξ hL hR p.1 p.2) (t, γ t)
      ((1 : ℝ), -GsRows X lp r' ξ hL hR t (γ t))) j,
    fun i t => (fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hL p.1 p.2) (t, γ t)
      ((1 : ℝ), -GsRows X lp r' ξ hL hR t (γ t))) i,
    fun i t => (fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hL p.1 p.2) (t, γ t)
      ((1 : ℝ), -GsRows X lp r' ξ hL hR t (γ t))) i,
    fun j t => GsRows X lp r' ξ hL hR t (γ t) j⟩

variable [Nonempty ι]
section Src

variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L NL NR : ℝ} {dψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ} (H : ∀ i, DLossHyp (lp i) A)
  (hlp : ∀ i u, dψ i (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
  {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i)) (cR : ∀ j, ContDiff ℝ 1 (hsR j))
  (hNL : 0 ≤ NL) (hNR : 0 ≤ NR)
  (lL : ∀ t t', ‖svec hsL t - svec hsL t'‖ ≤ NL * |t - t'|)
  (lR : ∀ t t', ‖svec hsR t - svec hsR t'‖ ≤ NR * |t - t'|)


include H hlp cL in
private lemma Vs_contDiffRows : ContDiff ℝ 1 fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  have pk : ∀ k : κ, ContDiff ℝ 1 fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  show ContDiff ℝ 1 fun p : ℝ × Ew => lp i (∑ k, X i k * p.2 k - (ξ i - hsL i p.1))
  exact ((H i).cd).comp ((ContDiff.sum fun k _ => contDiff_const.mul (pk k)).sub
    (contDiff_const.sub ((cL i).comp contDiff_fst)))

include H hlp hr1 cL cR in
private lemma Gs_contDiffRows : ContDiff ℝ 1 fun p : ℝ × Ew => GsRows X lp r' ξ hsL hsR p.1 p.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  have pk : ∀ k : κ, ContDiff ℝ 1 fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2 i := fun i =>
    contDiff_euclidean.1 (Vs_contDiffRows (X := X) H hlp ξ cL) i
  show ContDiff ℝ 1 fun p : ℝ × Ew => (∑ i, X i j * VsRows X lp ξ hsL p.1 p.2 i + r' (p.2 j)) + hsR j p.1
  exact ((ContDiff.sum fun i _ => contDiff_const.mul (hv i)).add (hr1.comp (pk j))).add ((cR j).comp contDiff_fst)

include H hlp hs hX in
private lemma Vs_liptRows (t t' : ℝ) (w : Ew) : ‖VsRows X lp ξ hsL t w - VsRows X lp ξ hsL t' w‖ ≤
    A * ‖svec hsL t - svec hsL t'‖ := by
  have := dualV_xi_lipRows (X := X) (H (Classical.arbitrary ι)).hA ((fun i => (H i).lip)) (xiT ξ hsL t) (xiT ξ hsL t') w
  rwa [xiT_sub, norm_neg] at this

include H hlp hs hX hμ hL hr hr1 cL cR hNL hNR lL lR in
/-- **The field with sources is a monotone, Lipschitz, `C¹` time-dependent field.** -/
private theorem gs_fieldRows : NAField (GsRows X lp r' ξ hsL hsR) (A * s ^ 2 + L) (A * s * NL + NR) := by
  have hA := (H (Classical.arbitrary ι)).hA
  have dG : ∀ t x y, GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t y =
      gradFRows X lp r' (xiT ξ hsL t) x - gradFRows X lp r' (xiT ξ hsL t) y := fun t x y => by
    simp only [GsRows]; abel
  refine ⟨Gs_contDiffRows (X := X) H hlp ξ hr1 cL cR, fun t x y => ?_, fun t x y => ?_, fun t t' x => ?_, by positivity,
    by positivity⟩
  · rw [dG]; exact gradF_monoRows (X := X) _ hμ ((fun i => (H i).mono)) hr x y
  · rw [dG]; exact gradF_lipRows _ hs hX hA hL ((fun i => (H i).lip)) hr x y
  · have e : GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t' x =
        (WithLp.toLp 2 (fun j => ∑ i, X i j * (VsRows X lp ξ hsL t x - VsRows X lp ξ hsL t' x) i) : Ew) +
          (svec hsR t - svec hsR t') := by
      ext j
      simp only [GsRows, svec, VsRows, gradFRows, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, mul_sub,
        Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (XTu_le hs hX _).trans (mul_le_mul_of_nonneg_left (Vs_liptRows (hsL := hsL) H hlp ξ hs hX t t' x) hs)
    have h2 := mul_le_mul_of_nonneg_left (lL t t') (mul_nonneg hs hA)
    have h3 := lR t t'
    nlinarith [abs_nonneg (t - t')]

include H hlp hs hX hμ hL hr hr1 cL cR hNL hNR lL lR in
/-- **The flow with sources exists.** -/
private theorem gs_existsRows : ∃ γ : ℝ → Ew, γ 0 = 0 ∧ ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t :=
  na_flow_exists (gs_fieldRows H hlp ξ hs hX hμ hL hr hr1 cL cR hNL hNR lL lR) 0

variable {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t)

include hγ in
private lemma gs_contRows : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt

include H hlp hr1 cL cR hγ in
/-- **The path of the flow with sources is smooth.** -/
private theorem gs_smoothRows : Smooth (gsPathRows X lp r' ξ hsL hsR γ) (gsDRows X lp r' ξ hsL hsR γ) := by
  have cG := Gs_contDiffRows (X := X) H hlp ξ hr1 cL cR
  have cV := Vs_contDiffRows (X := X) H hlp ξ cL
  have hc : Continuous fun t => ((t : ℝ), γ t) := continuous_id.prodMk (gs_contRows ξ hγ)
  have hcd : ∀ t, HasDerivAt (fun t => ((t : ℝ), γ t)) ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t)) t := fun t =>
    (hasDerivAt_id t).prodMk (hγ t)
  have dG : ∀ t, HasDerivAt (fun t => GsRows X lp r' ξ hsL hsR t (γ t))
      (fderiv ℝ (fun p : ℝ × Ew => GsRows X lp r' ξ hsL hsR p.1 p.2) (t, γ t)
        ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t))) t := fun t => by
    have := ((cG.differentiable (by norm_num)) (t, γ t)).hasFDerivAt.comp_hasDerivAt t (hcd t); exact this
  have dV : ∀ t, HasDerivAt (fun t => VsRows X lp ξ hsL t (γ t))
      (fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2) (t, γ t)
        ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t))) t := fun t => by
    have := ((cV.differentiable (by norm_num)) (t, γ t)).hasFDerivAt.comp_hasDerivAt t (hcd t); exact this
  have cu : Continuous fun t => GsRows X lp r' ξ hsL hsR t (γ t) := by
    have := cG.continuous.comp hc; exact this
  have dir : Continuous fun t => ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t)) := continuous_const.prodMk cu.neg
  have k1 : Continuous fun t => fderiv ℝ (fun p : ℝ × Ew => GsRows X lp r' ξ hsL hsR p.1 p.2) (t, γ t)
      ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t)) :=
    by have := ((cG.continuous_fderiv (by norm_num)).comp hc).clm_apply dir; exact this
  have k2 : Continuous fun t => fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2) (t, γ t)
      ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t)) :=
    by have := ((cV.continuous_fderiv (by norm_num)).comp hc).clm_apply dir; exact this
  have co : ∀ (j : κ), Continuous fun x : Ew => x j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have coi : ∀ (j : ι), Continuous fun x : Ev => x j := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  refine ⟨fun j t => ?_, fun i t => ?_, fun i t => ?_, fun j t => ?_, fun j => ?_, fun i => ?_, fun i => ?_,
    fun j => ?_⟩
  · exact (hasDerivAt_coord (dG t) j).neg
  · exact hasDerivAt_coord (dV t) i
  · exact hasDerivAt_coord (dV t) i
  · have h := (hasDerivAt_coord (hγ t) j).neg
    rw [PiLp.neg_apply, neg_neg] at h
    exact h
  · exact ((co j).comp k1).neg
  · exact (coi i).comp k2
  · exact (coi i).comp k2
  · exact (co j).comp cu


end Src

section H1

variable {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L : ℝ} {dψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ} (H : ∀ i, DLossHyp (lp i) A)
  (hlp : ∀ i u, dψ i (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')
  {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, ContDiff ℝ 1 (hsL i)) (cR : ∀ j, ContDiff ℝ 1 (hsR j))


include H hlp hs hX in
/-- `‖G(t, x) − G(t', x)‖ ≤ As‖h^L(t) − h^L(t')‖ + ‖h^R(t) − h^R(t')‖`. -/
private lemma Gs_sub_leRows (t t' : ℝ) (x : Ew) : ‖GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t' x‖ ≤
    s * A * ‖svec hsL t - svec hsL t'‖ + ‖svec hsR t - svec hsR t'‖ := by
  have e : GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t' x =
      (WithLp.toLp 2 (fun j => ∑ i, X i j * (VsRows X lp ξ hsL t x - VsRows X lp ξ hsL t' x) i) : Ew) +
        (svec hsR t - svec hsR t') := by
    ext j
    simp only [GsRows, svec, VsRows, gradFRows, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (XTu_le hs hX _).trans (mul_le_mul_of_nonneg_left (Vs_liptRows (hsL := hsL) H hlp ξ hs hX t t' x) hs)
  linarith [show s * (A * ‖svec hsL t - svec hsL t'‖) = s * A * ‖svec hsL t - svec hsL t'‖ by ring]

include H hlp hs hX hL hr in
private lemma Gs_lipxRows (t : ℝ) (x y : Ew) : ‖GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t y‖ ≤
    (A * s ^ 2 + L) * ‖x - y‖ := by
  have e : GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t y =
      gradFRows X lp r' (xiT ξ hsL t) x - gradFRows X lp r' (xiT ξ hsL t) y := by simp only [GsRows]; abel
  rw [e]; exact gradF_lipRows _ hs hX (H (Classical.arbitrary ι)).hA hL ((fun i => (H i).lip)) hr x y

include H hlp hμ hr in
private lemma Gs_monoRows (t : ℝ) (x y : Ew) :
    0 ≤ ⟪GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t y, x - y⟫ := by
  have e : GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t y =
      gradFRows X lp r' (xiT ξ hsL t) x - gradFRows X lp r' (xiT ξ hsL t) y := by simp only [GsRows]; abel
  rw [e]; exact gradF_monoRows (X := X) _ hμ ((fun i => (H i).mono)) hr x y

include H hlp hs hX hr1 cL cR in
/-- **The time derivative of the field**: `‖∂_tG(t, x)‖ ≤ m(t)`. -/
private lemma Gs_timeRows (t : ℝ) (x : Ew) :
    ‖fderiv ℝ (fun p : ℝ × Ew => GsRows X lp r' ξ hsL hsR p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))‖ ≤
      mfun hsL hsR A s t := by
  have cG := Gs_contDiffRows (X := X) H hlp ξ hr1 cL cR
  have hc : HasDerivAt (fun σ : ℝ => ((σ : ℝ), x)) ((1 : ℝ), (0 : Ew)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd : HasDerivAt (fun σ => GsRows X lp r' ξ hsL hsR σ x)
      (fderiv ℝ (fun p : ℝ × Ew => GsRows X lp r' ξ hsL hsR p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))) t := by
    have := ((cG.differentiable (by norm_num)) (t, x)).hasFDerivAt.comp_hasDerivAt t hc; exact this
  exact norm_deriv_le_dom hd (svec_hasDerivAt cL t) (svec_hasDerivAt cR t) (mul_nonneg hs (H (Classical.arbitrary ι)).hA)
    fun σ => Gs_sub_leRows H hlp ξ hs hX σ t x

include H hlp hs hX cL in
/-- `‖∂_tv(t, x)‖ ≤ A‖h^L'(t)‖`. -/
private lemma Vs_timeRows (t : ℝ) (x : Ew) :
    ‖fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))‖ ≤
      A * ‖svec (fun i => deriv (hsL i)) t‖ := by
  have cV := Vs_contDiffRows (X := X) H hlp ξ cL
  have hc : HasDerivAt (fun σ : ℝ => ((σ : ℝ), x)) ((1 : ℝ), (0 : Ew)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd : HasDerivAt (fun σ => VsRows X lp ξ hsL σ x)
      (fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2) (t, x) ((1 : ℝ), (0 : Ew))) t := by
    have := ((cV.differentiable (by norm_num)) (t, x)).hasFDerivAt.comp_hasDerivAt t hc; exact this
  have := norm_deriv_le_dom hd (svec_hasDerivAt cL t) (hasDerivAt_const t (0 : ℝ)) (H (Classical.arbitrary ι)).hA
    fun σ => by
      have := Vs_liptRows (hsL := hsL) H hlp ξ hs hX σ t x
      simpa using this
  simpa using this

/-- The speed bound `U = ‖G(0, 0)‖ + ∫₀ᵀ m`. -/
noncomputable def Uh1Rows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (A s T : ℝ) : ℝ :=
  ‖GsRows X lp r' ξ hL hR 0 0‖ + ∫ t in (0:ℝ)..T, mfun hL hR A s t

/-- The regularity constant, in the `H¹` seminorm of the sources. -/
noncomputable def C1srcRows (X : ι → κ → ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ) (hL : ι → ℝ → ℝ) (hR : κ → ℝ → ℝ)
    (A s L T : ℝ) : ℝ :=
  let U := Uh1Rows X lp r' ξ hL hR A s T
  T ^ 2 * (∫ t in (0:ℝ)..T, 2 * mfun hL hR A s t ^ 2 + 2 * ((A * s ^ 2 + L) * U) ^ 2) +
    2 * (∫ t in (0:ℝ)..T, 2 * A ^ 2 * ‖svec (fun i => deriv (hL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2) + T * U ^ 2

variable {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t)

include H hlp hs hX hμ hr hr1 cL cR h0 hγ in
/-- **The speed bound with `C¹` sources.** -/
private theorem gs_speed_intRows {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖GsRows X lp r' ξ hsL hsR t (γ t)‖ ≤ Uh1Rows X lp r' ξ hsL hsR A s T := by
  have hmc := mfun_continuous (A := A) (s := s) cL cR
  have h := na_speed_int (Gs_contDiffRows (X := X) H hlp ξ hr1 cL cR) (Gs_monoRows H hlp ξ hμ hr) hγ hmc
    (fun σ => Gs_timeRows H hlp ξ hs hX hr1 cL cR σ (γ σ)) ht.1
  rw [h0] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ (hmc.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall fun σ => (norm_nonneg _).trans (Gs_timeRows H hlp ξ hs hX hr1 cL cR σ 0)

include H hlp hs hX hμ hL hr hr1 cL cR h0 hγ in
/-- **The regularity bound with `C¹` sources, in their `H¹` seminorm.** -/
private theorem gs_dsq_h1Rows {T : ℝ} (hT : 0 < T) :
    dsq T (gsDRows X lp r' ξ hsL hsR γ) ≤ C1srcRows X lp r' ξ hsL hsR A s L T := by
  have hA := (H (Classical.arbitrary ι)).hA
  have hsm := gs_smoothRows H hlp ξ hr1 cL cR hγ
  set U := Uh1Rows X lp r' ξ hsL hsR A s T
  have hsp : ∀ t ∈ Icc 0 T, ‖GsRows X lp r' ξ hsL hsR t (γ t)‖ ≤ U := fun t ht =>
    gs_speed_intRows H hlp ξ hs hX hμ hr hr1 cL cR h0 hγ ht
  have hU : 0 ≤ U := (norm_nonneg _).trans (hsp 0 ⟨le_rfl, hT.le⟩)
  have cG := Gs_contDiffRows (X := X) H hlp ξ hr1 cL cR
  have cV := Vs_contDiffRows (X := X) H hlp ξ cL
  have hmc := mfun_continuous (A := A) (s := s) cL cR
  have cdL : Continuous fun t => ‖svec (fun i => deriv (hsL i)) t‖ :=
    (svec_continuous fun i => (cL i).continuous_deriv (by norm_num)).norm
  have sq2 : ∀ a b x : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ x → x ≤ a + b → x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b x ha hb hx h => by
    nlinarith [sq_nonneg (a - b)]
  have hLw : 0 ≤ A * s ^ 2 + L := by positivity
  have e1 := sum_int_sq_le' hT.le (fun t => fderiv ℝ (fun p : ℝ × Ew => GsRows X lp r' ξ hsL hsR p.1 p.2) (t, γ t)
      ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t))) (gsDRows X lp r' ξ hsL hsR γ).a hsm.ca
    (fun t => by rw [nsq]; simp [gsDRows])
    (b := fun t => 2 * mfun hsL hsR A s t ^ 2 + 2 * ((A * s ^ 2 + L) * U) ^ 2)
    ((continuous_const.mul (hmc.pow 2)).add continuous_const) fun t ht => by
      have h1 := fderiv_prod_le' hLw (fun t x y => Gs_lipxRows H hlp ξ hs hX hL hr t x y)
        ((cG.differentiable (by norm_num)) (t, γ t)) (-GsRows X lp r' ξ hsL hsR t (γ t))
      rw [norm_neg] at h1
      have h2 := Gs_timeRows H hlp ξ hs hX hr1 cL cR t (γ t)
      have h3 := mul_le_mul_of_nonneg_left (hsp t ht) hLw
      exact sq2 (mfun hsL hsR A s t) ((A * s ^ 2 + L) * U) _ ((norm_nonneg _).trans h2) (by positivity)
        (norm_nonneg _) (by linarith)
  have e2 := sum_int_sq_le' hT.le (fun t => fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2) (t, γ t)
      ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t))) (gsDRows X lp r' ξ hsL hsR γ).v2 hsm.cv2
    (fun t => by rw [nsq]; simp [gsDRows])
    (b := fun t => 2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2)
    ((continuous_const.mul (cdL.pow 2)).add continuous_const) fun t ht => by
      have h1 := fderiv_prod_le' (mul_nonneg hA hs) (fun t x y => dualV_lipRows _ hs hX hA ((fun i => (H i).lip)) x y)
        ((cV.differentiable (by norm_num)) (t, γ t)) (-GsRows X lp r' ξ hsL hsR t (γ t))
      rw [norm_neg] at h1
      have h2 := Vs_timeRows H hlp ξ hs hX cL t (γ t)
      have h3 := mul_le_mul_of_nonneg_left (hsp t ht) (mul_nonneg hA hs)
      have := sq2 (A * ‖svec (fun i => deriv (hsL i)) t‖) (A * s * U)
        ‖fderiv ℝ (fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2) (t, γ t) ((1 : ℝ), -GsRows X lp r' ξ hsL hsR t (γ t))‖
        (mul_nonneg hA (norm_nonneg _)) (by positivity) (norm_nonneg _) (by linarith)
      linarith [show 2 * (A * ‖svec (fun i => deriv (hsL i)) t‖) ^ 2 =
        2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 by ring]
  have e4 := sum_int_sq_le hT.le (fun t => GsRows X lp r' ξ hsL hsR t (γ t)) (gsDRows X lp r' ξ hsL hsR γ).ρ hsm.cρ
    (fun t => by rw [nsq]; simp [gsDRows]) hsp
  have e3 : ∑ i, ∫ t in (0:ℝ)..T, (gsDRows X lp r' ξ hsL hsR γ).v1 i t * (gsDRows X lp r' ξ hsL hsR γ).v1 i t ≤
      ∫ t in (0:ℝ)..T, 2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2 := e2
  rw [dsq]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 (sq_nonneg T)) e2) e3) e4).trans
    (le_of_eq ?_)
  simp only [C1srcRows]
  ring

end H1

section Flow
variable {X : ι → κ → ℝ} {s A μ L : ℝ} {dψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ} (H : ∀ i, DLossHyp (lp i) A)
  (hlp : ∀ i u, dψ i (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
  (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : ML r' μ L) (hr1 : ContDiff ℝ 1 r')

include H in
private lemma Vs_continuousRows {hsL : ι → ℝ → ℝ} (cL : ∀ i, Continuous (hsL i)) :
    Continuous fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2 := by
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  have pk : ∀ k : κ, Continuous fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  show Continuous fun p : ℝ × Ew => lp i (∑ k, X i k * p.2 k - (ξ i - hsL i p.1))
  exact (H i).cd.continuous.comp ((continuous_finsetSum _ fun k _ => continuous_const.mul (pk k)).sub
    (continuous_const.sub ((cL i).comp continuous_fst)))

include H in
private lemma Gs_continuousRows {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (hr' : Continuous r') (cL : ∀ i, Continuous (hsL i))
    (cR : ∀ j, Continuous (hsR j)) : Continuous fun p : ℝ × Ew => GsRows X lp r' ξ hsL hsR p.1 p.2 := by
  refine (EuclideanSpace.equiv κ ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
  have pk : ∀ k : κ, Continuous fun p : ℝ × Ew => p.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  have hv : ∀ i, Continuous fun p : ℝ × Ew => VsRows X lp ξ hsL p.1 p.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (Vs_continuousRows (X := X) H ξ cL)
  show Continuous fun p : ℝ × Ew => (∑ i, X i j * VsRows X lp ξ hsL p.1 p.2 i + r' (p.2 j)) + hsR j p.1
  exact ((continuous_finsetSum _ fun i _ => continuous_const.mul (hv i)).add (hr'.comp (pk j))).add
    ((cR j).comp continuous_fst)

variable {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ} (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
  {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t)

include H hr cL cR hγ in
/-- The path of the flow with continuous sources has continuous components. -/
private lemma gs_pcontRows : PCont (gsPathRows X lp r' ξ hsL hsR γ) := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have cp : Continuous fun t => ((t : ℝ), γ t) := continuous_id.prodMk hc
  have cG := (Gs_continuousRows (X := X) H ξ hr.cont cL cR).comp cp
  have cV := (Vs_continuousRows (X := X) H ξ cL).comp cp
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cG).neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cV
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cV
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hc).neg

include H hr cL cR h0 hγ in
private lemma gs_wContRows (j : κ) (t : ℝ) : (gsPathRows X lp r' ξ hsL hsR γ).w j t = γ t j := by
  have hc := (gs_pcontRows H ξ hr cL cR hγ).a j
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => (hasDerivAt_coord (hγ s) j).congr_deriv
      (show _ = (gsPathRows X lp r' ξ hsL hsR γ).a j s from rfl))
    (hc.intervalIntegrable _ _)
  show ∫ s in (0:ℝ)..t, (gsPathRows X lp r' ξ hsL hsR γ).a j s = _
  rw [h, h0]; simp

include H hlp hr cL cR h0 hγ in
/-- **The path of the flow with continuous sources solves the BEN system with sources.** -/
private theorem gs_flowSrcContRows {T : ℝ} (hT : 0 < T) :
    FlowSrc X (fun i v => dψ i v + ξ i) r' hsL hsR T (gsPathRows X lp r' ξ hsL hsR γ) where
  adm := by
    have h := gs_pcontRows H ξ hr cL cR hγ
    exact ⟨fun j => memLp_cont hT (h.a j).continuousOn, fun i => memLp_cont hT (h.v2 i).continuousOn,
      fun i => memLp_cont hT (h.v1 i).continuousOn, fun j => memLp_cont hT (h.ρ j).continuousOn⟩
  dual t _ i := by
    simp_rw [gs_wContRows H ξ hr cL cR h0 hγ]
    show dψ i (lp i (∑ j, X i j * γ t j - (ξ i - hsL i t))) + ξ i = _
    rw [hlp]; ring
  grad t _ j := by
    rw [gs_wContRows H ξ hr cL cR h0 hγ]
    show -(∑ i, X i j * VsRows X lp ξ hsL t (γ t) i + r' (γ t j) + hsR j t) =
      -(∑ i, X i j * VsRows X lp ξ hsL t (γ t) i) - r' (γ t j) - hsR j t
    ring
  v12 := rfl
  ρw j t := by rw [gs_wContRows H ξ hr cL cR h0 hγ]; rfl

omit cL cR h0 hγ

include H hs hX in
/-- `‖v(t, x) − v'(t, x)‖ ≤ A‖h^L(t) − h'^L(t)‖` for two source vectors. -/
private lemma Vs_src_leRows (hL' : ι → ℝ → ℝ) (t : ℝ) (x : Ew) :
    ‖VsRows X lp ξ hsL t x - VsRows X lp ξ hL' t x‖ ≤ A * ‖svec hsL t - svec hL' t‖ := by
  have := dualV_xi_lipRows (X := X) (H (Classical.arbitrary ι)).hA ((fun i => (H i).lip)) (xiT ξ hsL t) (xiT ξ hL' t) x
  have e : (WithLp.toLp 2 (xiT ξ hsL t) : Ev) - WithLp.toLp 2 (xiT ξ hL' t) = -(svec hsL t - svec hL' t) := by
    ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.toLp_apply, xiT, svec]; ring
  rwa [e, norm_neg] at this

include H hs hX in
/-- `‖G(t, x) − G'(t, x)‖ ≤ As‖h^L(t) − h'^L(t)‖ + ‖h^R(t) − h'^R(t)‖` for two pairs of sources. -/
private lemma Gs_src_leRows (hL' : ι → ℝ → ℝ) (hR' : κ → ℝ → ℝ) (t : ℝ) (x : Ew) :
    ‖GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hL' hR' t x‖ ≤
      s * A * ‖svec hsL t - svec hL' t‖ + ‖svec hsR t - svec hR' t‖ := by
  have e : GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hL' hR' t x =
      (WithLp.toLp 2 (fun j => ∑ i, X i j * (VsRows X lp ξ hsL t x - VsRows X lp ξ hL' t x) i) : Ew) +
        (svec hsR t - svec hR' t) := by
    ext j
    simp only [GsRows, svec, VsRows, gradFRows, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (XTu_le hs hX _).trans (mul_le_mul_of_nonneg_left (Vs_src_leRows (hsL := hsL) H ξ hs hX hL' t x) hs)
  linarith [show s * (A * ‖svec hsL t - svec hL' t‖) = s * A * ‖svec hsL t - svec hL' t‖ by ring]

variable {hL' : ι → ℝ → ℝ} {hR' : κ → ℝ → ℝ} {γ' : ℝ → EuclideanSpace ℝ κ}

include H hlp hs hX hL hr in
/-- **Stability of the flow in the sources**: if the sources are `η`-close on `[0, T]`, the flows from `0` are
`(As + 1)η·Gb`-close there. -/
private theorem flow_src_closeRows {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) (h0 : γ 0 = 0)
    (hγ : ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t) (h0' : γ' 0 = 0)
    (hγ' : ∀ t, HasDerivAt γ' (-GsRows X lp r' ξ hL' hR' t (γ' t)) t)
    (dL : ∀ t ∈ Icc 0 T, ‖svec hsL t - svec hL' t‖ ≤ η) (dR : ∀ t ∈ Icc 0 T, ‖svec hsR t - svec hR' t‖ ≤ η) :
    ∀ t ∈ Icc 0 T, ‖γ' t - γ t‖ ≤ (s * A + 1) * η * Gb A s L T := by
  have hA := (H (Classical.arbitrary ι)).hA
  set K : ℝ≥0 := ⟨A * s ^ 2 + L, by positivity⟩
  have hlip : ∀ t, LipschitzWith K (fun x => -GsRows X lp r' ξ hsL hsR t x) := fun t =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← norm_neg, neg_sub_neg, neg_sub]
      exact Gs_lipxRows H hlp ξ hs hX hL hr t x y
  have cγ : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have cγ' : Continuous γ' := continuous_iff_continuousAt.2 fun t => (hγ' t).continuousAt
  intro t ht
  have := dist_le_of_approx_trajectories_ODE (v := fun t x => -GsRows X lp r' ξ hsL hsR t x) (εf := 0)
    (εg := (s * A + 1) * η) (δ := 0) hlip cγ.continuousOn (fun t _ => (hγ t).hasDerivWithinAt)
    (fun t _ => by simp) cγ'.continuousOn (fun t _ => (hγ' t).hasDerivWithinAt)
    (fun t ht' => by
      rw [dist_eq_norm, neg_sub_neg]
      have h1 := Gs_src_leRows (hsL := hsL) (hsR := hsR) H ξ hs hX (r' := r') hL' hR' t (γ' t)
      have h2 := dL t (Ico_subset_Icc_self ht')
      have h3 := dR t (Ico_subset_Icc_self ht')
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hA)
      linarith [show (s * A + 1) * η = s * A * η + η by ring])
    (by rw [h0, h0', dist_self]) t ht
  rw [dist_comm, dist_eq_norm, sub_zero, zero_add, gronwallBound_zero_eq] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact gronwallBound_mono le_rfl zero_le_one (by positivity) ht.2


include H hlp hs hX hL hr in
private theorem gs_closeRows {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) (h0 : γ 0 = 0)
    (hγ : ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t) (h0' : γ' 0 = 0)
    (hγ' : ∀ t, HasDerivAt γ' (-GsRows X lp r' ξ hL' hR' t (γ' t)) t)
    (dL : ∀ t ∈ Icc 0 T, ‖svec hsL t - svec hL' t‖ ≤ η) (dR : ∀ t ∈ Icc 0 T, ‖svec hsR t - svec hR' t‖ ≤ η) :
    Close (gsPathRows X lp r' ξ hL' hR' γ') (gsPathRows X lp r' ξ hsL hsR γ) T (Cc A s L T * η) := by
  have hA := (H (Classical.arbitrary ι)).hA
  have hG := Gb_nonneg (s := s) hA hL hT
  have hd := flow_src_closeRows H hlp ξ hs hX hL hr hT hη h0 hγ h0' hγ' dL dR
  set d := (s * A + 1) * η * Gb A s L T
  have hd0 : 0 ≤ d := by positivity
  have hC : Cc A s L T * η = (s * A + 1) * η + (A * s ^ 2 + L) * d + (A * s * d + d) + A * η := by
    simp only [Cc, d]; ring
  have hGs : ∀ t ∈ Icc 0 T, ‖GsRows X lp r' ξ hL' hR' t (γ' t) - GsRows X lp r' ξ hsL hsR t (γ t)‖ ≤
      (s * A + 1) * η + (A * s ^ 2 + L) * d := fun t ht => by
    have e : GsRows X lp r' ξ hL' hR' t (γ' t) - GsRows X lp r' ξ hsL hsR t (γ t) =
        (GsRows X lp r' ξ hL' hR' t (γ' t) - GsRows X lp r' ξ hsL hsR t (γ' t)) +
          (GsRows X lp r' ξ hsL hsR t (γ' t) - GsRows X lp r' ξ hsL hsR t (γ t)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := Gs_src_leRows (hsL := hsL) (hsR := hsR) H ξ hs hX (r' := r') hL' hR' t (γ' t)
    rw [norm_sub_rev] at h1
    have h2 := Gs_lipxRows H hlp ξ hs hX hL hr (hsL := hsL) (hsR := hsR) t (γ' t) (γ t)
    have h3 := mul_le_mul_of_nonneg_left (dL t ht) (mul_nonneg hs hA)
    have h4 := mul_le_mul_of_nonneg_left (hd t ht) (by positivity : (0:ℝ) ≤ A * s ^ 2 + L)
    linarith [dR t ht, show (s * A + 1) * η = s * A * η + η by ring]
  have hVs : ∀ t ∈ Icc 0 T, ‖VsRows X lp ξ hL' t (γ' t) - VsRows X lp ξ hsL t (γ t)‖ ≤ A * η + A * s * d := fun t ht => by
    have e : VsRows X lp ξ hL' t (γ' t) - VsRows X lp ξ hsL t (γ t) =
        (VsRows X lp ξ hL' t (γ' t) - VsRows X lp ξ hsL t (γ' t)) + (VsRows X lp ξ hsL t (γ' t) - VsRows X lp ξ hsL t (γ t)) := by
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := Vs_src_leRows (hsL := hsL) H ξ hs hX hL' t (γ' t)
    rw [norm_sub_rev] at h1
    have h2 := dualV_lipRows (X := X) (lp := lp) (xiT ξ hsL t) hs hX hA (fun i => (H i).lip) (γ' t) (γ t)
    have h3 := mul_le_mul_of_nonneg_left (dL t ht) hA
    have h4 := mul_le_mul_of_nonneg_left (hd t ht) (mul_nonneg hA hs)
    have : ‖VsRows X lp ξ hsL t (γ' t) - VsRows X lp ξ hsL t (γ t)‖ ≤ A * s * ‖γ' t - γ t‖ := h2
    linarith
  have hAη : 0 ≤ A * η := mul_nonneg hA hη
  have hη1 : 0 ≤ (s * A + 1) * η := by positivity
  have hLd : 0 ≤ (A * s ^ 2 + L) * d := by positivity
  have hsd : 0 ≤ A * s * d := by positivity
  refine ⟨fun j t ht => ?_, fun i t ht => ?_, fun i t ht => ?_, fun j t ht => ?_⟩
  · have := (coord_le _ j).trans (hGs t ht)
    simp only [gsPathRows]
    rw [← abs_neg, show -(-GsRows X lp r' ξ hL' hR' t (γ' t) j - -GsRows X lp r' ξ hsL hsR t (γ t) j) =
      (GsRows X lp r' ξ hL' hR' t (γ' t) - GsRows X lp r' ξ hsL hsR t (γ t)) j by simp; ring, hC]
    linarith
  · have := (coord_le _ i).trans (hVs t ht)
    simp only [gsPathRows]
    rw [show VsRows X lp ξ hL' t (γ' t) i - VsRows X lp ξ hsL t (γ t) i =
      (VsRows X lp ξ hL' t (γ' t) - VsRows X lp ξ hsL t (γ t)) i by simp, hC]
    linarith
  · have := (coord_le _ i).trans (hVs t ht)
    simp only [gsPathRows]
    rw [show VsRows X lp ξ hL' t (γ' t) i - VsRows X lp ξ hsL t (γ t) i =
      (VsRows X lp ξ hL' t (γ' t) - VsRows X lp ξ hsL t (γ t)) i by simp, hC]
    linarith
  · have := (coord_le _ j).trans (hd t ht)
    simp only [gsPathRows]
    rw [← abs_neg, show -(-γ' t j - -γ t j) = (γ' t - γ t) j by simp; ring, hC]
    linarith

end Flow

private lemma C1srcRows_le {X : ι → κ → ℝ} {A s L T G0 dL dR : ℝ} {lp : ι → ℝ → ℝ} {r' : ℝ → ℝ}
    (ξ : ι → ℝ) {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (cL : ∀ i, ContDiff ℝ 1 (hsL i)) (cR : ∀ j, ContDiff ℝ 1 (hsR j)) (hT : 0 ≤ T)
    (hG0 : ‖GsRows X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hsR j)) t‖ ^ 2 ≤ dR * Fintype.card κ) :
    C1srcRows X lp r' ξ hsL hsR A s L T ≤ C1norm G0 dL dR A s L T * Fintype.card κ := by
  have hmc : Continuous (mfun hsL hsR A s) := mfun_continuous cL cR
  have cdL : Continuous fun t => ‖svec (fun i => deriv (hsL i)) t‖ :=
    (svec_continuous fun i => (cL i).continuous_deriv (by norm_num)).norm
  have cdR : Continuous fun t => ‖svec (fun j => deriv (hsR j)) t‖ :=
    (svec_continuous fun j => (cR j).continuous_deriv (by norm_num)).norm
  -- Bound `∫₀ᵀ mfun(t)² dt`
  have hcL2 : Continuous fun t => 2 * A ^ 2 * s ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 :=
    continuous_const.mul (cdL.pow 2)
  have hcR2 : Continuous fun t => 2 * ‖svec (fun j => deriv (hsR j)) t‖ ^ 2 :=
    continuous_const.mul (cdR.pow 2)
  have hm2 : ∫ t in (0:ℝ)..T, mfun hsL hsR A s t ^ 2 ≤
      2 * (A ^ 2 * s ^ 2 * dL + dR) * Fintype.card κ := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hT ((hmc.pow 2).intervalIntegrable 0 T)
      ((hcL2.add hcR2).intervalIntegrable 0 T)
      fun t _ => mfun_sq_le (hsL := hsL) (hsR := hsR) (A := A) (s := s) t
    simp only [Pi.add_apply, Pi.pow_apply] at h1
    rw [intervalIntegral.integral_add (hcL2.intervalIntegrable 0 T) (hcR2.intervalIntegrable 0 T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hdL (by positivity : (0 : ℝ) ≤ 2 * A ^ 2 * s ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hdR (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  -- Bound `Uh1² ≤ U1src · p`
  have hU2 : Uh1Rows X lp r' ξ hsL hsR A s T ^ 2 ≤ U1src G0 dL dR A s T * Fintype.card κ := by
    unfold Uh1Rows U1src
    have hcs := int_sq_le_T_mul_int_sq hT hmc
    have h2 : (∫ t in (0:ℝ)..T, mfun hsL hsR A s t) ^ 2 ≤
        2 * T * (A ^ 2 * s ^ 2 * dL + dR) * Fintype.card κ := by
      have := mul_le_mul_of_nonneg_left hm2 hT
      linarith
    nlinarith [sq_nonneg (‖GsRows X lp r' ξ hsL hsR 0 0‖ - ∫ t in (0:ℝ)..T, mfun hsL hsR A s t)]
  -- Bound the two integrals in `C1srcRows`
  set U := Uh1Rows X lp r' ξ hsL hsR A s T
  have hi1 : ∫ t in (0:ℝ)..T, (2 * mfun hsL hsR A s t ^ 2 + 2 * ((A * s ^ 2 + L) * U) ^ 2) ≤
      (4 * (A ^ 2 * s ^ 2 * dL + dR) + 2 * T * (A * s ^ 2 + L) ^ 2 * U1src G0 dL dR A s T) *
        Fintype.card κ := by
    rw [intervalIntegral.integral_add (f := fun t => 2 * mfun hsL hsR A s t ^ 2)
          (g := fun _ => 2 * ((A * s ^ 2 + L) * U) ^ 2)
          ((continuous_const.mul (hmc.pow 2)).intervalIntegrable 0 T)
          (continuous_const.intervalIntegrable 0 T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1 := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left hU2 (by positivity : (0 : ℝ) ≤ 2 * T * (A * s ^ 2 + L) ^ 2)
    have h3 : T * (2 * ((A * s ^ 2 + L) * U) ^ 2) = 2 * T * (A * s ^ 2 + L) ^ 2 * U ^ 2 := by ring
    linarith
  have hi2 : ∫ t in (0:ℝ)..T, (2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2 + 2 * (A * s * U) ^ 2) ≤
      (2 * A ^ 2 * dL + 2 * T * (A * s) ^ 2 * U1src G0 dL dR A s T) * Fintype.card κ := by
    rw [intervalIntegral.integral_add (f := fun t => 2 * A ^ 2 * ‖svec (fun i => deriv (hsL i)) t‖ ^ 2)
          (g := fun _ => 2 * (A * s * U) ^ 2)
          ((continuous_const.mul (cdL.pow 2)).intervalIntegrable 0 T)
          (continuous_const.intervalIntegrable 0 T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1 := mul_le_mul_of_nonneg_left hdL (by positivity : (0 : ℝ) ≤ 2 * A ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hU2 (by positivity : (0 : ℝ) ≤ 2 * T * (A * s) ^ 2)
    have h3 : T * (2 * (A * s * U) ^ 2) = 2 * T * (A * s) ^ 2 * U ^ 2 := by ring
    linarith
  unfold C1srcRows C1norm
  have ha := mul_le_mul_of_nonneg_left hi1 (sq_nonneg T)
  have hb := mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ 2)
  have hc := mul_le_mul_of_nonneg_left hU2 hT
  linarith

set_option maxHeartbeats 600000 in
theorem galerkin_rate_H1Rows {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T G0 dL dR : ℝ} {ψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ}
    (H : ∀ i, PsiHyp (ψ i) A κ' B₃ B₄) (hlp : ∀ i u, iteratedDeriv 1 (ψ i) (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ∀ i, ML (iteratedDeriv 1 (ψ i)) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ)
    (hG0 : ‖GsRows X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2 ≤ dR * Fintype.card κ)
    {gR : EB → EB} (hR : RPair T gR r') {yL : ι → EB} {yR : κ → EB}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL (ψ i) T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0)
    {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t) :
    FlowSrc X (fun i v => iteratedDeriv 1 (ψ i) v + ξ i) r' hsL hsR T (gsPathRows X lp r' ξ hsL hsR γ) ∧
      (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPathRows X lp r' ξ hsL hsR γ)).sq t) ≤
        (2 * ((L + s) ^ 2 / μ ^ 2) + 2) *
          (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1))) ∧
      ∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2 ≤ (L + s) ^ 2 / (2 * μ) *
        (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1))) := by
  have HL := fun i => (H i).loss (hlp i)
  set z := gsPathRows X lp r' ξ hsL hsR γ
  have hz := gs_flowSrcContRows HL hlp ξ hr cL cR h0 hγ hT
  have pz := gs_pcontRows HL ξ hr cL cR hγ
  set N : ℝ := (Fintype.card κ : ℝ)
  set M : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 hp
  set den : ℝ := (2 * Kg - 1) * (2 * Kg + 1)
  have hden : 0 < den := by
    have hk : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
    simp only [den]; nlinarith
  set c0 := √(M + N) * √T
  set W := T ^ 3 * N + 2 * T * M + T * N
  set Φ := PhiH1 N M T G0 dL dR A s L W ((Cc A s L T * c0) ^ 2) den
  have key : ∀ δ > 0, perrP (Kg := Kg) T z ≤ Φ δ := by
    intro δ hδ
    obtain ⟨hL', cL', ⟨NL, hNL, lL⟩, hL0, dLc, dLd⟩ := exists_C1_approx hT mL eL hδ
    obtain ⟨hR', cR', ⟨NR, hNR, lR⟩, hR0, dRc, dRd⟩ := exists_C1_approx hT mR eR hδ
    obtain ⟨γ', h0', hγ'⟩ := gs_existsRows HL hlp ξ hs hX hμ.le hL.le hr hr1 cL' cR' hNL hNR lL lR
    set z' := gsPathRows X lp r' ξ hL' hR' γ'
    have pz' := gs_pcontRows HL ξ hr (fun i => (cL' i).continuous) (fun j => (cR' j).continuous) hγ'
    -- the projection error of the approximating flow
    have hG0' : ‖GsRows X lp r' ξ hL' hR' 0 0‖ ^ 2 ≤ G0 * N := by
      have e : GsRows X lp r' ξ hL' hR' 0 0 = GsRows X lp r' ξ hsL hsR 0 0 := by
        have e1 : xiT ξ hL' 0 = xiT ξ hsL 0 := funext fun i => by simp [xiT, hL0 i]
        simp only [GsRows, e1, hR0]
      rw [e]; exact hG0
    have hdL' : ∫ t in (0:ℝ)..T, ‖svec (fun i => deriv (hL' i)) t‖ ^ 2 ≤
        ((1 + δ) * dL + M * (δ + δ ^ 2) / N) * N := by
      refine dLd.trans (le_of_eq_of_le rfl ?_)
      have := mul_le_mul_of_nonneg_left hdL (by positivity : (0:ℝ) ≤ 1 + δ)
      have e : ((1 + δ) * dL + M * (δ + δ ^ 2) / N) * N = (1 + δ) * (dL * N) + M * (δ + δ ^ 2) := by
        field_simp
      rw [e]; linarith
    have hdR' : ∫ t in (0:ℝ)..T, ‖svec (fun j => deriv (hR' j)) t‖ ^ 2 ≤
        ((1 + δ) * dR + N * (δ + δ ^ 2) / N) * N := by
      refine dRd.trans (le_of_eq_of_le rfl ?_)
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0:ℝ) ≤ 1 + δ)
      have e : ((1 + δ) * dR + N * (δ + δ ^ 2) / N) * N = (1 + δ) * (dR * N) + N * (δ + δ ^ 2) := by
        field_simp
      rw [e]; linarith
    have hP' : perrP (Kg := Kg) T z' ≤
        T ^ 2 * (C1norm G0 ((1 + δ) * dL + M * (δ + δ ^ 2) / N) ((1 + δ) * dR + N * (δ + δ ^ 2) / N) A s L T * N) /
          den := by
      have h1 := approx_path hT hK (gs_smoothRows HL hlp ξ hr1 cL' cR' hγ')
      have h2 := gs_dsq_h1Rows HL hlp ξ hs hX hμ.le hL.le hr hr1 cL' cR' h0' hγ' hT
      have h3 := C1srcRows_le (A := A) (s := s) (L := L) ξ cL' cR' hT.le hG0' hdL' hdR'
      refine h1.trans ?_
      simp only [Dapp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg T)) hden.le
    -- the two flows are uniformly close
    set η := c0 * δ
    have hη : 0 ≤ η := by positivity
    have sM : √M ≤ √(M + N) := Real.sqrt_le_sqrt (by linarith)
    have sN : √N ≤ √(M + N) := Real.sqrt_le_sqrt (by have : 0 ≤ M := Nat.cast_nonneg _; linarith)
    have dL'' : ∀ t ∈ Icc 0 T, ‖svec hsL t - svec hL' t‖ ≤ η := fun t ht =>
      (dLc t ht).trans (by simp only [η, c0, M]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right sM (by positivity))
    have dR'' : ∀ t ∈ Icc 0 T, ‖svec hsR t - svec hR' t‖ ≤ η := fun t ht =>
      (dRc t ht).trans (by simp only [η, c0, N]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right sN (by positivity))
    have hcl := (gs_closeRows HL hlp ξ hs hX hL.le hr hT.le hη h0 hγ h0' hγ' dL'' dR'').symm
    have hp := perrP_pert (Kg := Kg) hT pz pz' hcl hδ
    refine hp.trans (le_of_le_of_eq (add_le_add (mul_le_mul_of_nonneg_left hP' (by positivity)) le_rfl) ?_)
    simp only [Φ, PhiH1, η]
    have e : (1 + 1 / δ) * (W * (Cc A s L T * (c0 * δ)) ^ 2) = (δ + δ ^ 2) * (W * (Cc A s L T * c0) ^ 2) := by
      field_simp; ring
    simp only [W] at e ⊢
    rw [e]
  have hlim : perrP (Kg := Kg) T z ≤ Φ 0 := by
    have ht : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) :=
      ((PhiH1_cont _ _ _ _ _ _ _ _ _ _ _ _).tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  have hΦ0 : Φ 0 = T ^ 2 * (C1norm G0 dL dR A s L T * N) / den := PhiH1_zero _ _ _ _ _ _ _ _ _ _ _ _
  rw [hΦ0] at hlim
  obtain ⟨g1, g2⟩ := galerkin_rate_path_src_bound_rows (Kg := Kg) hμ hL hs hT hK hX ξ hψ hr hR cL cR hcL hcR hz pz.a pz.ρ hlim
  have hw : ∀ j, z.w j T = γ T j := fun j => gs_wContRows HL ξ hr cL cR h0 hγ j T
  refine ⟨hz, g1, le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) g2⟩
  rw [hw j]

/-- **Normalized `lem:galerkin` with `H¹` sources**: dividing by `n = αp`, the squared `L²(0, T)` error and the terminal
error are `≤ C/((2K−1)(2K+1))`, and their square roots `≤ √C/K`, with `C` independent of `n`, `p`, `K`. -/
theorem galerkin_rate_H1_normRows {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T G0 dL dR α : ℝ} {ψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ}
    (H : ∀ i, PsiHyp (ψ i) A κ' B₃ B₄) (hlp : ∀ i u, iteratedDeriv 1 (ψ i) (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ∀ i, ML (iteratedDeriv 1 (ψ i)) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ) (hα : 0 < α)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ) (hG0n : 0 ≤ G0) (hdLn : 0 ≤ dL) (hdRn : 0 ≤ dR)
    (hG0 : ‖GsRows X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2 ≤ dR * Fintype.card κ)
    {gR : EB → EB} (hR : RPair T gR r') {yL : ι → EB} {yR : κ → EB}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL (ψ i) T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0)
    {γ : ℝ → EuclideanSpace ℝ κ} (h0 : γ 0 = 0) (hγ : ∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t) :
    let Cp := α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1norm G0 dL dR A s L T))
    let Ce := α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1norm G0 dL dR A s L T))
    (Fintype.card ι : ℝ)⁻¹ * (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPathRows X lp r' ξ hsL hsR γ)).sq t) ≤
        Cp / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
      (Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤ Ce / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
          (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPathRows X lp r' ξ hsL hsR γ)).sq t)) ≤ Real.sqrt Cp / Kg ∧
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2)) ≤ Real.sqrt Ce / Kg := by
  intro Cp Ce
  obtain ⟨_, g1, g2⟩ := galerkin_rate_H1Rows H hlp ξ hs hX hμ hL hψ hr hr1 cL cR mL mR eL eR hT hK hp hG0 hdL hdR hR
    hcL hcR h0 hγ
  have hp_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 hp
  have hn_pos : (0 : ℝ) < Fintype.card ι := by rw [hnp]; positivity
  have hk_pos : (0 : ℝ) < Kg := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hden_pos : (0 : ℝ) < (2 * Kg - 1) * (2 * Kg + 1) := by
    have hk1 : (1 : ℝ) ≤ Kg := by exact_mod_cast hK
    nlinarith
  have hC1 : 0 ≤ C1norm G0 dL dR A s L T := C1norm_nonneg hG0n hdLn hdRn hT.le
  have hdiv : ∀ c : ℝ, (Fintype.card ι : ℝ)⁻¹ *
      (c * (T ^ 2 * (C1norm G0 dL dR A s L T * Fintype.card κ) / ((2 * Kg - 1) * (2 * Kg + 1)))) =
        (α⁻¹ * (c * (T ^ 2 * C1norm G0 dL dR A s L T))) / ((2 * Kg - 1) * (2 * Kg + 1)) := fun c => by
    rw [hnp]; field_simp
  have hb1 := (mul_le_mul_of_nonneg_left g1 (inv_nonneg.2 hn_pos.le)).trans_eq (hdiv _)
  have hb2 := (mul_le_mul_of_nonneg_left g2 (inv_nonneg.2 hn_pos.le)).trans_eq (hdiv _)
  have hsqrt : ∀ x c : ℝ, 0 ≤ c → x ≤ c / ((2 * Kg - 1) * (2 * Kg + 1)) →
      Real.sqrt x ≤ Real.sqrt c / Kg := fun x c hc hx => by
    have hle : x ≤ c / (Kg : ℝ) ^ 2 := by
      refine hx.trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_legendre_den_le hK) hc
    calc Real.sqrt x ≤ Real.sqrt (c / (Kg : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt c / Real.sqrt ((Kg : ℝ) ^ 2) := Real.sqrt_div hc _
      _ = Real.sqrt c / Kg := by rw [Real.sqrt_sq hk_pos.le]
  exact ⟨hb1, hb2, hsqrt _ _ (by positivity) hb1, hsqrt _ _ (by positivity) hb2⟩


private theorem gs_exists_contRows {X : ι → κ → ℝ} {s A μ L : ℝ} {dψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ}
    (H : ∀ i, DLossHyp (lp i) A) (hlp : ∀ i u, dψ i (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s) (hX : OpB X s)
    (hL : 0 ≤ L) (hr : ML r' μ L) {hsL : ι → ℝ → ℝ} {hsR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j)) :
    ∃ γ : ℝ → Ew, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t) := by
  have hK : 0 ≤ A * s ^ 2 + L := by have := (H (Classical.arbitrary ι)).hA; positivity
  refine picard_global hK 0 (fun t x => -GsRows X lp r' ξ hsL hsR t x) (fun x => ?_) (fun t x y => ?_)
  · -- `t ↦ -GsRows ... t x` is continuous
    have hGs : Continuous (fun t => GsRows X lp r' ξ hsL hsR t x) := by
      have h1 : Continuous (fun t => (WithLp.toLp 2 (fun j => ∑ i, X i j *
          lp i ((∑ k, X i k * x k) - ξ i + hsL i t) + r' (x j)) : Ew)) := by
        refine (EuclideanSpace.equiv κ ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
        exact (continuous_finsetSum _ fun i _ => continuous_const.mul
          ((H i).continuous.comp (continuous_const.add (cL i)))).add continuous_const
      have h2 : Continuous (svec hsR) := svec_continuous cR
      convert h1.add h2 using 1
      ext t j
      simp only [GsRows, gradFRows, dualVRows, xiT, svec, PiLp.add_apply, PiLp.toLp_apply]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ => by congr 2; ring
    exact hGs.neg
  · rw [show -GsRows X lp r' ξ hsL hsR t x - -GsRows X lp r' ξ hsL hsR t y =
      -(GsRows X lp r' ξ hsL hsR t x - GsRows X lp r' ξ hsL hsR t y) by abel, norm_neg]
    exact Gs_lipxRows H hlp ξ hs hX hL hr t x y


/-- **Normalized `lem:galerkin` with `H¹(0, T)` sources, with flow existence proved** (discharging the
flow hypothesis of `galerkin_rate_H1_normRows`). -/
theorem galerkin_rate_H1_norm_existsRows {Kg : ℕ} {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T G0 dL dR α : ℝ}
    {ψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ}
    (H : ∀ i, PsiHyp (ψ i) A κ' B₃ B₄) (hlp : ∀ i u, iteratedDeriv 1 (ψ i) (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ∀ i, ML (iteratedDeriv 1 (ψ i)) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ) (hα : 0 < α)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ) (hG0n : 0 ≤ G0) (hdLn : 0 ≤ dL) (hdRn : 0 ≤ dR)
    (hG0 : ‖GsRows X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ)
    (hdL : ∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2 ≤ dL * Fintype.card κ)
    (hdR : ∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2 ≤ dR * Fintype.card κ)
    {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} (hR : RPair T gR r')
    {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL (ψ i) T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0) :
    ∃ γ : ℝ → Ew, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t) ∧
      let Cp := α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1norm G0 dL dR A s L T))
      let Ce := α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1norm G0 dL dR A s L T))
      (Fintype.card ι : ℝ)⁻¹ * (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPathRows X lp r' ξ hsL hsR γ)).sq t) ≤
          Cp / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
        (Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤ Ce / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
        Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
            (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPathRows X lp r' ξ hsL hsR γ)).sq t)) ≤ Real.sqrt Cp / Kg ∧
        Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2)) ≤ Real.sqrt Ce / Kg := by
  obtain ⟨γ, h0, hγ⟩ := gs_exists_contRows (fun i => (H i).loss (hlp i)) hlp ξ hs hX hL.le hr cL cR
  exact ⟨γ, h0, hγ, galerkin_rate_H1_normRows H hlp ξ hs hX hμ hL hψ hr hr1 cL cR mL mR eL eR
    hT hK hp hα hnp hG0n hdLn hdRn hG0 hdL hdR hR hcL hcR h0 hγ⟩

end GaussianComparison.BENRow
