/-
Paper V: the derivative of the free energy of a Gaussian cascade in a parameter (tools for `lem:sumrule`; no claim of the
paper).

The exponent is `H(ω, R) = −λ[Φ_R(Y) + G]`, where `Y = Σ_l Σ_e ω_l(e) y_{l,e}(R)` and `G = Σ_l Σ_e ω_l(e) g_{l,e}(R)` are linear
in standard Gaussian marks `ω_l ∈ ℝ^E`, and `y`, `g` depend on a parameter `t`. With `u_q = ⟨∇Φ_R(Y), ẏ_q⟩ + ġ_q` and
`v_q = ⟨∇Φ_R(Y), y_q⟩ + g_q`, `q = (l,e)`, the main result `hasDerivAt_gauss` is

  `d/dt E X_0 = −λ Σ_q { Ẽ⟨D²Φ_R(Y)[y_q, ẏ_q] − λ u_q v_q⟩ + λδ Σ_{i=l}^r E⟨u_q(x¹) v_q(x²)⟩_i }`.

Everything here is proved.
-/
import GaussianComparison.Cascade.RecIbp

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Tilted averages of sums of unbounded functions -/

section Growth

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {r : ℕ} {P : ℕ → Measure M}

lemma tlt_integrable_EG {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L φ : Branch M r → ℝ} (hL : LipB K L) {C c : ℝ}
    (hφ : EG C c φ) : Integrable (fun ω => exp (lgW P L (Icc 1 r) ω) * φ ω) (brLaw P r) := by
  have hG := lgW_lip hK hP hL (I := Icc 1 r) subset_rfl
  refine EG.integrable (C := exp |lgW P L (Icc 1 r) 0| * C) (c := KW r K + c) ⟨hG.continuous.rexp.measurable.mul hφ.meas,
    mul_nonneg (exp_pos _).le hφ.hC, add_nonneg (KW_nonneg hK) hφ.hc, fun ω => ?_⟩ hP
  rw [abs_mul, abs_of_pos (exp_pos _)]
  have h4 : exp (lgW P L (Icc 1 r) ω) ≤ exp |lgW P L (Icc 1 r) 0| * exp (KW r K * ∑ i, ‖ω i‖) := by
    rw [← exp_add]
    exact exp_le_exp.2 ((le_abs_self _).trans (hG.abs_le ω))
  refine (mul_le_mul h4 (hφ.bd ω) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [add_mul (KW r K) c, exp_add (KW r K * _)]; ring

lemma tlt_sum_EG {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ} (hL : LipB K L) {ι : Type*} (I : Finset ι)
    {φ : ι → Branch M r → ℝ} {C c : ι → ℝ} (hφ : ∀ i ∈ I, EG (C i) (c i) (φ i)) :
    tlt P L (fun ω => ∑ i ∈ I, φ i ω) = ∑ i ∈ I, tlt P L (φ i) := by
  simp only [tlt_exp, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => tlt_integrable_EG hK hP hL (hφ i hi)

end Growth

/-- Standard Gaussian marks have all exponential moments. -/
lemma expMom_gauss {E : Type*} [Fintype E] : ExpMom (fun _ : ℕ => gaussV (E := E) 1) where
  prob _ := inferInstance
  exp _ c := by
    refine (GaussianComparison.Limit.integrable_exp_sum_abs (ι := E) |c|).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)))
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_univ i)

/-! ### The exponent -/

variable {E T V : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {r : ℕ}

/-- `Σ_l Σ_e ω_l(e) y_{l,e}`. -/
def linS {W : Type*} [AddCommMonoid W] [Module ℝ W] (y : Fin (r + 1) → E → W) (ω : Branch (E → ℝ) r) : W :=
  ∑ l, ∑ e, ω l e • y l e

/-- The exponent `−λ[Φ_R(Y) + G]`. -/
def gH (lam : ℝ) (Φ : T → V → ℝ) (y : Fin (r + 1) → E → T → V) (g : Fin (r + 1) → E → T → ℝ) (ω : Branch (E → ℝ) r)
    (R : T) : ℝ := -lam * (Φ R (linS (fun l e => y l e R) ω) + linS (fun l e => g l e R) ω)

/-- `⟨∇Φ_R(Y), w⟩ + c`. -/
def gO (Φ : T → V → ℝ) (y : Fin (r + 1) → E → T → V) (w : T → V) (c : T → ℝ) (x : Branch (E → ℝ) r × T) : ℝ :=
  fderiv ℝ (Φ x.2) (linS (fun l e => y l e x.2) x.1) (w x.2) + c x.2

/-- `D²Φ_R(Y)[v, w]`. -/
def gO2 (Φ : T → V → ℝ) (y : Fin (r + 1) → E → T → V) (v w : T → V) (x : Branch (E → ℝ) r × T) : ℝ :=
  fderiv ℝ (fderiv ℝ (Φ x.2)) (linS (fun l e => y l e x.2) x.1) (v x.2) (w x.2)

/-- A landscape with everywhere bounded first and second derivatives. -/
structure PhiOK (Φ : T → V → ℝ) (C₀ C₁ C₂ : ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  smooth : ∀ R, ContDiff ℝ 2 (Φ R)
  bd0 : ∀ R, |Φ R 0| ≤ C₀
  h1 : 0 ≤ C₁
  h2 : 0 ≤ C₂
  bd1 : ∀ R Y, ‖fderiv ℝ (Φ R) Y‖ ≤ C₁
  bd2 : ∀ R Y, ‖fderiv ℝ (fderiv ℝ (Φ R)) Y‖ ≤ C₂

/-- Bounded measurable coefficients. -/
structure VB {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] (B : ℝ) (w : T → W) : Prop where
  meas : Measurable w
  bd : ∀ R, ‖w R‖ ≤ B

section Lin

lemma norm_linS_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {y : Fin (r + 1) → E → W} {B : ℝ}
    (hB : 0 ≤ B) (hy : ∀ l e, ‖y l e‖ ≤ B) (ω ω' : Branch (E → ℝ) r) :
    ‖linS y ω - linS y ω'‖ ≤ Fintype.card E * B * ∑ l, ‖ω l - ω' l‖ := by
  simp only [linS, ← Finset.sum_sub_distrib, ← sub_smul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans ?_
  calc ∑ e, ‖(ω l e - ω' l e) • y l e‖ ≤ ∑ _e : E, ‖ω l - ω' l‖ * B := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm (ω l - ω' l) e) (hy l e) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

lemma norm_linS_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {y : Fin (r + 1) → E → W} {B : ℝ}
    (hB : 0 ≤ B) (hy : ∀ l e, ‖y l e‖ ≤ B) (ω : Branch (E → ℝ) r) :
    ‖linS y ω‖ ≤ Fintype.card E * B * ∑ l, ‖ω l‖ := by
  have := norm_linS_sub_le hB hy ω 0
  simpa [linS] using this

lemma linS_sub {W : Type*} [AddCommGroup W] [Module ℝ W] (y y' : Fin (r + 1) → E → W) (ω : Branch (E → ℝ) r) :
    linS y ω - linS y' ω = linS (fun l e => y l e - y' l e) ω := by
  simp only [linS, ← Finset.sum_sub_distrib, ← smul_sub]

lemma linS_sh {W : Type*} [AddCommGroup W] [Module ℝ W] (y : Fin (r + 1) → E → W) (j : Fin (r + 1)) (e : E) (s : ℝ)
    (ω : Branch (E → ℝ) r) : linS y (sh j (Pi.single e (1 : ℝ)) s ω) = linS y ω + s • y j e := by
  have h1 : linS y (sh j (Pi.single e (1 : ℝ)) s ω) - linS y ω = s • y j e := by
    simp only [linS, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single e]
    · simp [sh]
    · intro e' _ he; simp [sh, he]
    · simp
    · intro l _ hl; simp [sh, hl]
    · simp
  rw [← h1]; abel

lemma measurable_linS {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {y : Fin (r + 1) → E → T → W} (hy : ∀ l e, Measurable (y l e)) :
    Measurable fun x : Branch (E → ℝ) r × T => linS (fun l e => y l e x.2) x.1 := by
  refine Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun e _ => ?_
  exact Measurable.smul ((measurable_pi_apply e).comp ((measurable_pi_apply l).comp measurable_fst))
    ((hy l e).comp measurable_snd)

lemma hasDerivAt_line {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : W → Z} {f' : W →L[ℝ] Z} {Y : W} (hf : HasFDerivAt f f' Y) (w : W) :
    HasDerivAt (fun s : ℝ => f (Y + s • w)) (f' w) 0 := hf.hasLineDerivAt w

/-- A directional derivative depends measurably on a parameter. -/
lemma measurable_fderiv_dir {X : Type*} [MeasurableSpace X] {Ψ : X → V → ℝ} (hm : Measurable (Function.uncurry Ψ))
    (hd : ∀ x, Differentiable ℝ (Ψ x)) {Y w : X → V} (hY : Measurable Y) (hw : Measurable w) :
    Measurable fun x => fderiv ℝ (Ψ x) (Y x) (w x) := by
  refine measurable_of_tendsto_metrizable
    (f := fun (N : ℕ) x => ((N : ℝ) + 1) * (Ψ x (Y x + ((N : ℝ) + 1)⁻¹ • w x) - Ψ x (Y x))) (fun N => ?_)
    (tendsto_pi_nhds.2 fun x => ?_)
  · have h1 : Measurable fun x => Ψ x (Y x + ((N : ℝ) + 1)⁻¹ • w x) :=
      hm.comp (measurable_id.prodMk (hY.add (hw.const_smul _)))
    have h2 : Measurable fun x => Ψ x (Y x) := hm.comp (measurable_id.prodMk hY)
    exact (h1.sub h2).const_mul _
  · have h1 := hasDerivAt_line ((hd x) (Y x)).hasFDerivAt (w x)
    have h4 := hasDerivAt_iff_tendsto_slope.1 h1
    have h5 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
      · simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · have : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := by positivity
        exact this.ne'
    refine (h4.comp h5).congr fun N => ?_
    simp only [Function.comp_def, slope_def_field, zero_smul, add_zero, sub_zero]
    field_simp

end Lin

section Exponent

variable {Φ : T → V → ℝ} {C₀ C₁ C₂ : ℝ} (hΦ : PhiOK Φ C₀ C₁ C₂)
include hΦ

lemma PhiOK.diff (R : T) : Differentiable ℝ (Φ R) := (hΦ.smooth R).differentiable (by norm_num)

lemma PhiOK.diff2 (R : T) : Differentiable ℝ (fderiv ℝ (Φ R)) :=
  ((hΦ.smooth R).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

lemma PhiOK.lip (R : T) (Y Y' : V) : |Φ R Y - Φ R Y'| ≤ C₁ * ‖Y - Y'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (fun Z _ => hΦ.diff R Z)
    (fun Z _ => hΦ.bd1 R Z) convex_univ (Set.mem_univ Y') (Set.mem_univ Y)

variable {y : Fin (r + 1) → E → T → V} {g : Fin (r + 1) → E → T → ℝ} {B : ℝ} (hy : ∀ l e, VB B (y l e))
  (hg : ∀ l e, VB B (g l e)) (hB : 0 ≤ B) (lam : ℝ)
include hy

include hg hB in
/-- The exponent is admissible. -/
lemma gH_OK : HOK (gH lam Φ y g) (|lam| * ((C₁ + 1) * (Fintype.card E * B))) (|lam| * C₀) where
  hK := by have := hΦ.h1; positivity
  meas := by
    have h1 : Measurable fun x : Branch (E → ℝ) r × T => Φ x.2 (linS (fun l e => y l e x.2) x.1) :=
      hΦ.meas.comp (measurable_snd.prodMk (measurable_linS fun l e => (hy l e).1))
    exact (h1.add (measurable_linS fun l e => (hg l e).1)).const_mul _
  lip R ω ω' := by
    have h1 := hΦ.lip R (linS (fun l e => y l e R) ω) (linS (fun l e => y l e R) ω')
    have h2 := norm_linS_sub_le hB (fun l e => (hy l e).2 R) ω ω'
    have h3 := norm_linS_sub_le hB (fun l e => (hg l e).2 R) ω ω'
    rw [Real.norm_eq_abs] at h3
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hΦ.h1)
    have h5 : |gH lam Φ y g ω R - gH lam Φ y g ω' R| ≤
        |lam| * ((C₁ + 1) * (Fintype.card E * B)) * ∑ i, ‖ω i - ω' i‖ := by
      have e : gH lam Φ y g ω R - gH lam Φ y g ω' R = -lam * ((Φ R (linS (fun l e => y l e R) ω) -
          Φ R (linS (fun l e => y l e R) ω')) + (linS (fun l e => g l e R) ω - linS (fun l e => g l e R) ω')) := by
        simp only [gH]; ring
      rw [e, abs_mul, abs_neg, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      linarith
    linarith [le_abs_self (gH lam Φ y g ω R - gH lam Φ y g ω' R)]
  bd0 R := by
    have e1 : linS (fun l e => y l e R) (0 : Branch (E → ℝ) r) = 0 := by simp [linS]
    have e2 : linS (fun l e => g l e R) (0 : Branch (E → ℝ) r) = 0 := by simp [linS]
    rw [gH, e1, e2, add_zero, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hΦ.bd0 R) (abs_nonneg _)

lemma gO_OB {w : T → V} {c : T → ℝ} (hw : VB B w) (hc : VB B c) : OB (C₁ * B + B) (gO Φ y w c) where
  meas := by
    have h1 := measurable_fderiv_dir (X := Branch (E → ℝ) r × T) (Ψ := fun x => Φ x.2)
      (hΦ.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (fun x => hΦ.diff x.2)
      (measurable_linS fun l e => (hy l e).1) (hw.1.comp measurable_snd)
    exact h1.add (hc.1.comp measurable_snd)
  bd x := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hc.2 _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hΦ.bd1 _ _) (hw.2 _) (norm_nonneg _) hΦ.h1)

lemma gO2_OB {v w : T → V} (hv : VB B v) (hw : VB B w) : OB (C₂ * B * B) (gO2 Φ y v w) where
  meas := by
    have h1 : Measurable (Function.uncurry fun (x : Branch (E → ℝ) r × T) (Z : V) => fderiv ℝ (Φ x.2) Z (w x.2)) :=
      measurable_fderiv_dir (X := (Branch (E → ℝ) r × T) × V) (Ψ := fun x => Φ x.1.2)
        (hΦ.meas.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
        (fun x => hΦ.diff x.1.2) measurable_snd (hw.1.comp (measurable_snd.comp measurable_fst))
    have h2 := measurable_fderiv_dir h1 (fun x => (hΦ.diff2 x.2).clm_apply (differentiable_const _))
      (measurable_linS fun l e => (hy l e).1) (hv.1.comp measurable_snd)
    have e : gO2 Φ y v w = fun x : Branch (E → ℝ) r × T => fderiv ℝ (fun Z => fderiv ℝ (Φ x.2) Z (w x.2))
        (linS (fun l e => y l e x.2) x.1) ((v ∘ Prod.snd) x) := ?_
    · rw [e]; exact h2
    funext x
    have h3 := ((hΦ.diff2 x.2 (linS (fun l e => y l e x.2) x.1)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (w x.2) (linS (fun l e => y l e x.2) x.1))).fderiv
    simp only [gO2]
    rw [h3]; simp
  bd x := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hΦ.bd2 _ _) (hv.2 _) (norm_nonneg _) hΦ.h2)) (hw.2 _) (norm_nonneg _) ?_)
    exact mul_nonneg hΦ.h2 ((norm_nonneg _).trans (hv.2 x.2))

omit hy in
lemma gH_dir (j : Fin (r + 1)) (e : E) :
    DirD j (Pi.single e (1 : ℝ)) (fun x => gH lam Φ y g x.1 x.2) (fun x => -lam * gO Φ y (y j e) (g j e) x) := by
  intro ω R
  simp only [gH, linS_sh, gO]
  have h2 := hasDerivAt_line (hΦ.diff R (linS (fun l e => y l e R) ω)).hasFDerivAt (y j e R)
  have h4 : HasDerivAt (fun s : ℝ => linS (fun l e => g l e R) ω + s • g j e R) (g j e R) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g j e R)).const_add (linS (fun l e => g l e R) ω)
  exact (h2.add h4).const_mul _

omit hy in
lemma gO_dir (w : T → V) (c : T → ℝ) (j : Fin (r + 1)) (e : E) :
    DirD j (Pi.single e (1 : ℝ)) (gO Φ y w c) (gO2 Φ y (y j e) w) := by
  intro ω R
  simp only [gO, linS_sh, gO2]
  have h2 := hasDerivAt_line (hΦ.diff2 R (linS (fun l e => y l e R) ω)).hasFDerivAt (y j e R)
  have h4 := h2.clm_apply (hasDerivAt_const (0 : ℝ) (w R))
  simpa using h4.add_const (c R)

end Exponent

/-- Integration by parts for one coordinate of one mark. -/
lemma ibp_gauss {π₀ : Measure T} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {Φ : T → V → ℝ} {C₀ C₁ C₂ : ℝ}
    (hΦ : PhiOK Φ C₀ C₁ C₂) {y : Fin (r + 1) → E → T → V} {g : Fin (r + 1) → E → T → ℝ} {B : ℝ}
    (hy : ∀ l e, VB B (y l e)) (hg : ∀ l e, VB B (g l e)) (hB : 0 ≤ B) (lam : ℝ) {w : T → V} {c : T → ℝ}
    (hw : VB B w) (hc : VB B c) (l : Fin (r + 1)) (e : E) :
    tlt (fun _ => gaussV (E := E) 1) (lfE π₀ (gH lam Φ y g)) (fun ω => ω l e * av π₀ (gH lam Φ y g) (gO Φ y w c) ω) =
      tlt (fun _ => gaussV (E := E) 1) (lfE π₀ (gH lam Φ y g)) (av π₀ (gH lam Φ y g) fun x =>
          gO2 Φ y (y l e) w x + gO Φ y w c x * (-lam * gO Φ y (y l e) (g l e) x)) -
        dl r * ∑ i ∈ Icc (l : ℕ) r, lev (fun _ => gaussV (E := E) 1) π₀ (gH lam Φ y g) i fun x x' =>
          gO Φ y w c x * (-lam * gO Φ y (y l e) (g l e) x') := by
  have hv : IbpDir ((fun _ : ℕ => gaussV (E := E) 1) l) (fun z => z e) (Pi.single e (1 : ℝ)) := ibpDir_gauss e
  have := ibp_tlt (gH_OK hΦ hy hg hB lam) expMom_gauss hπ₀ l (Pi.single e (1 : ℝ)) (gH_dir hΦ lam l e)
    (gO_OB hΦ hy hw hc) (gO2_OB hΦ hy (hy l e) hw) ((gO_OB hΦ hy (hy l e) (hg l e)).const_mul _) (gO_dir hΦ w c l e) hv
  exact this

/-! ### The derivative in a parameter -/

section Main

variable {π₀ : Measure T} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {Φ : T → V → ℝ} {C₀ C₁ C₂ : ℝ} (hΦ : PhiOK Φ C₀ C₁ C₂)
  {y : ℝ → Fin (r + 1) → E → T → V} {g : ℝ → Fin (r + 1) → E → T → ℝ} {y' : Fin (r + 1) → E → T → V}
  {g' : Fin (r + 1) → E → T → ℝ} {B t₀ : ℝ} (hB : 0 ≤ B) (lam : ℝ)
  (hy : ∀ᶠ t in 𝓝 t₀, ∀ l e, VB B (y t l e)) (hg : ∀ᶠ t in 𝓝 t₀, ∀ l e, VB B (g t l e))
  (hy' : ∀ l e, VB B (y' l e)) (hg' : ∀ l e, VB B (g' l e))
  (hyq : ∀ᶠ t in 𝓝 t₀, ∀ l e R, ‖y t l e R - y t₀ l e R‖ ≤ |t - t₀| * B)
  (hgq : ∀ᶠ t in 𝓝 t₀, ∀ l e R, ‖g t l e R - g t₀ l e R‖ ≤ |t - t₀| * B)
  (hyd : ∀ l e R, HasDerivAt (fun t => y t l e R) (y' l e R) t₀)
  (hgd : ∀ l e R, HasDerivAt (fun t => g t l e R) (g' l e R) t₀)
include hπ₀ hΦ hB hy hg hy' hg' hyq hgq hyd hgd

/-- **The derivative of the free energy of a Gaussian cascade.** -/
theorem hasDerivAt_gauss :
    HasDerivAt (fun t => casc (fun _ => gaussV (E := E) 1) (lfE π₀ (gH lam Φ (y t) (g t))))
      (-lam * ∑ l : Fin (r + 1), ∑ e : E,
        (tlt (fun _ => gaussV (E := E) 1) (lfE π₀ (gH lam Φ (y t₀) (g t₀))) (av π₀ (gH lam Φ (y t₀) (g t₀)) fun x =>
            gO2 Φ (y t₀) (y t₀ l e) (y' l e) x +
              gO Φ (y t₀) (y' l e) (g' l e) x * (-lam * gO Φ (y t₀) (y t₀ l e) (g t₀ l e) x)) -
          dl r * ∑ i ∈ Icc (l : ℕ) r, lev (fun _ => gaussV (E := E) 1) π₀ (gH lam Φ (y t₀) (g t₀)) i fun x x' =>
            gO Φ (y t₀) (y' l e) (g' l e) x * (-lam * gO Φ (y t₀) (y t₀ l e) (g t₀ l e) x'))) t₀ := by
  have hP : ExpMom (fun _ : ℕ => gaussV (E := E) 1) := expMom_gauss
  have hy₀ := hy.self_of_nhds
  have hg₀ := hg.self_of_nhds
  have h₀ := gH_OK hΦ hy₀ hg₀ hB lam
  set H := gH lam Φ (y t₀) (g t₀)
  set H' : Branch (E → ℝ) r × T → ℝ := fun x => -lam * ∑ l, ∑ e, x.1 l e * gO Φ (y t₀) (y' l e) (g' l e) x
  have hD : ∀ ω R, HasDerivAt (fun t => gH lam Φ (y t) (g t) ω R) (H' (ω, R)) t₀ := fun ω R => by
    have h1 : HasDerivAt (fun t => linS (fun l e => y t l e R) ω) (linS (fun l e => y' l e R) ω) t₀ :=
      HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun e _ => (hyd l e R).fun_const_smul _
    have h2 : HasDerivAt (fun t => linS (fun l e => g t l e R) ω) (linS (fun l e => g' l e R) ω) t₀ :=
      HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun e _ => (hgd l e R).fun_const_smul _
    have h3 := (((hΦ.diff R _).hasFDerivAt.comp_hasDerivAt t₀ h1).add h2).const_mul (-lam)
    refine h3.congr_deriv ?_
    simp only [H', gO, linS, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have hNB : 0 ≤ Fintype.card E * B := by positivity
  have key := hasDerivAt_casc (H := fun t => gH lam Φ (y t) (g t)) (H' := H') hπ₀ hP
    (hy.and hg |>.mono fun t h => gH_OK hΦ h.1 h.2 hB lam) (C := |lam| * ((C₁ + 1) * (Fintype.card E * B))) (c := 1)
    (by have := hΦ.h1; positivity) zero_le_one ?_ hD
  · refine key.congr_deriv ?_
    have hOB : ∀ l e, OB (C₁ * B + B) (gO Φ (y t₀) (y' l e) (g' l e)) := fun l e => gO_OB hΦ hy₀ (hy' l e) (hg' l e)
    have hav : ∀ ω, av π₀ H H' ω = -lam * ∑ l, ∑ e, ω l e * av π₀ H (gO Φ (y t₀) (y' l e) (g' l e)) ω := fun ω => by
      have hi : ∀ l e, Integrable (fun R => gO Φ (y t₀) (y' l e) (g' l e) (ω, R)) (π₀.tilted (H ω)) := fun l e => by
        have : NeZero π₀ := ⟨hπ₀⟩
        have := isProbabilityMeasure_tilted (h₀.int (π₀ := π₀) ω)
        exact (OB.integrable ⟨(hOB l e).1.comp measurable_prodMk_left, fun R => (hOB l e).2 _⟩ _)
      simp only [av, H']
      rw [integral_const_mul, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => (hi l e).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_finsetSum _ fun e _ => (hi l e).const_mul _]
      exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _
    have hEG : ∀ l e, EG (C₁ * B + B) (1 + 0) fun ω : Branch (E → ℝ) r =>
        ω l e * av π₀ H (gO Φ (y t₀) (y' l e) (g' l e)) ω := fun l e => by
      have h1 := (hOB l e).av h₀ hπ₀
      have h2 : EG (C₁ * B + B) 0 (av π₀ H (gO Φ (y t₀) (y' l e) (g' l e))) :=
        ⟨h1.1, h1.nonneg 0, le_rfl, fun ω => by simpa using h1.2 ω⟩
      exact h2.mul_coord (continuous_apply e) (fun z => norm_le_pi_norm z e) l
    have hL := h₀.lfE_lip (π₀ := π₀) hπ₀
    rw [show av π₀ H H' = _ from funext hav]
    rw [tlt_const_mul]
    congr 1
    have e1 := tlt_sum_EG h₀.hK hP hL (univ : Finset (Fin (r + 1) × E))
      (φ := fun q ω => ω q.1 q.2 * av π₀ H (gO Φ (y t₀) (y' q.1 q.2) (g' q.1 q.2)) ω) fun q _ => hEG q.1 q.2
    rw [Fintype.sum_prod_type] at e1
    have e2 : (fun ω : Branch (E → ℝ) r => ∑ l, ∑ e, ω l e * av π₀ H (gO Φ (y t₀) (y' l e) (g' l e)) ω) = fun ω =>
        ∑ q : Fin (r + 1) × E, ω q.1 q.2 * av π₀ H (gO Φ (y t₀) (y' q.1 q.2) (g' q.1 q.2)) ω := by
      funext ω; rw [Fintype.sum_prod_type]
    rw [e2, e1]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => ?_
    exact ibp_gauss hπ₀ hΦ hy₀ hg₀ hB lam (hy' l e) (hg' l e) l e
  · filter_upwards [hyq, hgq] with t h1 h2 ω R
    have hb : 0 ≤ |t - t₀| * B := by positivity
    have a1 := norm_linS_le hb (fun l e => h1 l e R) ω
    have a2 := norm_linS_le hb (fun l e => h2 l e R) ω
    rw [← linS_sub] at a1 a2
    rw [Real.norm_eq_abs] at a2
    have a3 := (hΦ.lip R (linS (fun l e => y t l e R) ω) (linS (fun l e => y t₀ l e R) ω)).trans
      (mul_le_mul_of_nonneg_left a1 hΦ.h1)
    have e : gH lam Φ (y t) (g t) ω R - gH lam Φ (y t₀) (g t₀) ω R = -lam * ((Φ R (linS (fun l e => y t l e R) ω) -
        Φ R (linS (fun l e => y t₀ l e R) ω)) + (linS (fun l e => g t l e R) ω - linS (fun l e => g t₀ l e R) ω)) := by
      simp only [gH]; ring
    rw [e, abs_mul, abs_neg]
    set N := ∑ i, ‖ω i‖
    have hN : N ≤ exp (1 * N) := by rw [one_mul]; linarith [add_one_le_exp N]
    have a4 : |(Φ R (linS (fun l e => y t l e R) ω) - Φ R (linS (fun l e => y t₀ l e R) ω)) +
        (linS (fun l e => g t l e R) ω - linS (fun l e => g t₀ l e R) ω)| ≤
        |t - t₀| * ((C₁ + 1) * (Fintype.card E * B)) * N := by
      refine (abs_add_le _ _).trans ((add_le_add a3 a2).trans (le_of_eq ?_)); ring
    have h1' := hΦ.h1
    calc |lam| * _ ≤ |lam| * (|t - t₀| * ((C₁ + 1) * (Fintype.card E * B)) * N) :=
          mul_le_mul_of_nonneg_left a4 (abs_nonneg _)
      _ ≤ |lam| * (|t - t₀| * ((C₁ + 1) * (Fintype.card E * B)) * exp (1 * N)) := by gcongr
      _ = _ := by ring

end Main

end GaussianComparison.Cascade
