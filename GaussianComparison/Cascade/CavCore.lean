/-
Paper V, tools for `app:cavity`: `core` combines `tilt_cmp` and `mm`.

For an exponent `𝒲(θ(ω,s), x(s), h(ω,s,ξ,y))` that is continuous and has exponential moments, the expected logarithm of
`⟨e^𝒲⟩` and the averages of two replicas for `∝ e^𝒲` change little when the parameters `θ` and the covariances of the fresh
field `h` change little on average. The bound is uniform over the Gibbs measures.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavMM

open Finset Real MeasureTheory Filter Topology ProbabilityTheory Matrix
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-- Truncation at `±M`. -/
def clp (M x : ℝ) : ℝ := max (-M) (min M x)

lemma clp_cont (M : ℝ) : Continuous (clp M) := by unfold clp; fun_prop

lemma clp_mem {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : clp M x ∈ Set.Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clp_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clp M x| ≤ |x| := by
  unfold clp
  rcases le_total M x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg hM]; exact h.trans (le_abs_self _)
  · rw [min_eq_right h]
    rcases le_total (-M) x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_neg, abs_of_nonneg hM]; linarith [neg_abs_le x]

lemma clp_sub {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : (x - clp M x) ^ 2 ≤ exp (-(2 * M)) * exp (4 * |x|) := by
  have hx : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ exp (2 * a) := fun a ha => by
    have := Real.add_one_le_exp a
    have e : exp (2 * a) = exp a ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ ha (by linarith) 2
  by_cases h : |x| ≤ M
  · have : clp M x = x := by
      obtain ⟨a, b⟩ := abs_le.1 h
      unfold clp; rw [min_eq_right b, max_eq_right a]
    rw [this, sub_self, zero_pow two_ne_zero]; positivity
  · push Not at h
    have h1 : (x - clp M x) ^ 2 ≤ |x| ^ 2 := by
      rw [← sq_abs (x - clp M x)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      unfold clp
      rcases le_total M x with a | a
      · rw [min_eq_left a, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        linarith [le_abs_self x]
      · rw [min_eq_right a]
        rcases le_total (-M) x with b | b
        · rw [max_eq_right b, sub_self, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left b, abs_of_nonpos (by linarith)]; linarith [neg_abs_le x]
    refine h1.trans ((hx _ (abs_nonneg _)).trans ?_)
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)

section Core

variable {D X E' Ω S0 N Y : Type} [Fintype D] [DecidableEq D] [Fintype E'] [Finite X] [MeasurableSpace Ω]
  [MeasurableSpace S0] [Countable S0] [MeasurableSingletonClass S0]

/-- The Gibbs measure with the noise, as a kernel from the disorder and the fresh randomness. -/
def KK [MeasurableSpace N] [MeasurableSpace Y] (κ0 : Kernel Ω S0) (κN : Measure N) : Kernel (Ω × Y) (S0 × N) :=
  (κ0.comap Prod.fst measurable_fst) ×ₖ Kernel.const _ κN

instance [MeasurableSpace N] [MeasurableSpace Y] (κ0 : Kernel Ω S0) [IsMarkovKernel κ0] (κN : Measure N) [IsProbabilityMeasure κN] :
    IsMarkovKernel (KK (Y := Y) κ0 κN) := by unfold KK; infer_instance

lemma KK_apply [MeasurableSpace N] [MeasurableSpace Y] (κ0 : Kernel Ω S0) [IsMarkovKernel κ0] (κN : Measure N)
    [IsProbabilityMeasure κN] (q : Ω × Y) : KK κ0 κN q = (κ0 q.1).prod κN := by
  unfold KK; rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]

/-- The exponent as a function of the disorder and of the configuration. -/
def WW (𝒲 : (E' → ℝ) → X → (D → ℝ) → ℝ) (θ : Ω → S0 → E' → ℝ) (xx : S0 → X) (h : Ω → S0 → N → Y → D → ℝ) (q : Ω × Y)
    (p : S0 × N) : ℝ := 𝒲 (θ q.1 p.1) (xx p.1) (h q.1 p.1 p.2 q.2)

/-- One system: a Gibbs measure `κ₀`, a fresh field with its covariances, and exponential moments of the exponent. -/
structure SysOK [MeasurableSpace N] [MeasurableSpace Y] (𝒲 : (E' → ℝ) → X → (D → ℝ) → ℝ) (P : Measure Ω) (κ0 : Kernel Ω S0)
    (κN : Measure N) (Q : Measure Y) (θ : Ω → S0 → E' → ℝ) (xx : S0 → X) (h : Ω → S0 → N → Y → D → ℝ)
    (S : Ω → S0 → S0 → Matrix D D ℝ) (Sd : Ω → S0 → Matrix D D ℝ) (C : ℝ) : Prop where
  fld : ∀ ω, FldOK κN Q (h ω) (S ω) (Sd ω)
  eb : EB (P.prod Q) (KK κ0 κN) (WW 𝒲 θ xx h) C
  meas : ∀ s, Measurable fun q : Ω × N × Y => h q.1 s q.2.1 q.2.2

variable {𝒲 : (E' → ℝ) → X → (D → ℝ) → ℝ} (h𝒲 : ∀ x, Continuous fun p : (E' → ℝ) × (D → ℝ) => 𝒲 p.1 x p.2)
  {Ψ : X → X → (D → ℝ) → (D → ℝ) → ℝ} (hΨ : ∀ x x', Continuous fun p : (D → ℝ) × (D → ℝ) => Ψ x x' p.1 p.2)
  (hΨ1 : ∀ x x' h h', |Ψ x x' h h'| ≤ 1)

/-- The truncated weight. -/
def wM (𝒲 : (E' → ℝ) → X → (D → ℝ) → ℝ) (M : ℝ) (θ : E' → ℝ) (x : X) (h : D → ℝ) : ℝ := exp (clp M (𝒲 θ x h))

include h𝒲 hΨ hΨ1 in
omit [DecidableEq D] [Finite X] in
lemma wM_ok {M : ℝ} (hM : 0 ≤ M) : WOK Ψ (wM 𝒲 M) (exp (-M)) (exp M) where
  b0 := exp_pos _
  B1 := Real.one_le_exp hM
  Ψc := hΨ
  Ψ1 := hΨ1
  wc x := ((clp_cont M).comp (h𝒲 x)).rexp
  wb θ x h := ⟨exp_le_exp.2 (clp_mem hM _).1, exp_le_exp.2 (clp_mem hM _).2⟩

section One

variable [MeasurableSpace N] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {κ0 : Kernel Ω S0} [IsMarkovKernel κ0]
  {κN : Measure N} [IsProbabilityMeasure κN] {Q : Measure Y} [IsProbabilityMeasure Q] {θ : Ω → S0 → E' → ℝ} {xx : S0 → X}
  {h : Ω → S0 → N → Y → D → ℝ} {S : Ω → S0 → S0 → Matrix D D ℝ} {Sd : Ω → S0 → Matrix D D ℝ} {C : ℝ}

omit [IsProbabilityMeasure P] in
lemma SysOK.C0 [IsProbabilityMeasure P] (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C) : 0 ≤ C :=
  (integral_nonneg fun q => (exp_pos _).le).trans hs.eb.bd

lemma SysOK.eb_clp (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C) {M : ℝ} (hM : 0 ≤ M) :
    EB (P.prod Q) (KK κ0 κN) (fun q p => clp M (WW 𝒲 θ xx h q p)) C := by
  have hm : Measurable (Function.uncurry fun q p => clp M (WW 𝒲 θ xx h q p)) := (clp_cont M).measurable.comp hs.eb.meas
  have hle : ∀ q : (Ω × Y) × (S0 × N), exp (4 * |clp M (WW 𝒲 θ xx h q.1 q.2)|) ≤ exp (4 * |WW 𝒲 θ xx h q.1 q.2|) := fun q =>
    exp_le_exp.2 (by linarith [clp_abs hM (WW 𝒲 θ xx h q.1 q.2)])
  have hi : Integrable (fun q : (Ω × Y) × (S0 × N) => exp (4 * |clp M (WW 𝒲 θ xx h q.1 q.2)|)) ((P.prod Q) ⊗ₘ (KK κ0 κN)) :=
    hs.eb.int.mono' (hm.abs.const_mul 4).exp.aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle q)
  exact ⟨hm, hi, (integral_mono hi hs.eb.int hle).trans hs.eb.bd⟩

/-- The truncation error. -/
lemma SysOK.trunc (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C) {M : ℝ} (hM : 0 ≤ M) :
    |∫ q, log (XX (KK κ0 κN q) (WW 𝒲 θ xx h q)) ∂(P.prod Q) -
      ∫ q, log (XX (KK κ0 κN q) fun p => clp M (WW 𝒲 θ xx h q p)) ∂(P.prod Q)| ≤ 9 * C * exp (-M) ∧
    ∀ φ : (Ω × Y) → (S0 × N) → (S0 × N) → ℝ, (Measurable fun q : (Ω × Y) × (S0 × N) × (S0 × N) => φ q.1 q.2.1 q.2.2) →
      (∀ ω x y, |φ ω x y| ≤ 1) →
      |∫ q, RA (KK κ0 κN q) (WW 𝒲 θ xx h q) (φ q) ∂(P.prod Q) -
        ∫ q, RA (KK κ0 κN q) (fun p => clp M (WW 𝒲 θ xx h q p)) (φ q) ∂(P.prod Q)| ≤ 36 * C * exp (-M) := by
  have hC := hs.C0
  have hD : ∫ q, (WW 𝒲 θ xx h q.1 q.2 - clp M (WW 𝒲 θ xx h q.1 q.2)) ^ 2 ∂((P.prod Q) ⊗ₘ (KK κ0 κN)) ≤ exp (-(2 * M)) * C := by
    refine (integral_mono (hs.eb.sq_int (hs.eb_clp hM)) (hs.eb.int.const_mul _) fun q => clp_sub hM _).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hs.eb.bd (exp_pos _).le
  have key := tilt_cmp hs.eb (hs.eb_clp hM) hD (exp_pos M)
  have e : exp M / 2 * (exp (-(2 * M)) * C) + 8 * C / exp M ≤ 9 * C * exp (-M) := by
    have e1 : exp (-(2 * M)) = exp (-M) * exp (-M) := by rw [← exp_add]; ring_nf
    have e2 : exp M * exp (-M) = 1 := by rw [← exp_add]; simp
    have e3 : 8 * C / exp M = 8 * C * exp (-M) := by rw [exp_neg]; rfl
    have e4 : exp M / 2 * (exp (-(2 * M)) * C) = C * exp (-M) / 2 := by
      rw [e1]; linear_combination (C * exp (-M) / 2) * e2
    rw [e3, e4]; nlinarith [mul_nonneg hC (exp_pos (-M)).le]
  exact ⟨key.1.trans e, fun φ hφ h1 => (key.2 φ hφ h1).trans (by linarith)⟩

/-- The logarithm as a `TT`. -/
lemma log_TT (hW : WOK (fun _ _ _ _ => (1 : ℝ)) (wM 𝒲 M) b B) (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C) (hM : 0 ≤ M) :
    ∫ q, log (XX (KK κ0 κN q) fun p => clp M (WW 𝒲 θ xx h q p)) ∂(P.prod Q) =
      ∫ ω, TT (fun _ _ _ _ => (1 : ℝ)) (wM 𝒲 M) (κ0 ω) κN Q (h ω) (θ ω) xx (fun _ _ => 1) (fun X => log X / X ^ 2) ∂P := by
  rw [integral_prod _ (hs.eb_clp hM).log_int]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [KK_apply]
  have hX := X_mem hW (κ0 ω) κN Q (hs.fld ω) (θ ω) xx y
  have hX0 : 0 < ∫ p, wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) ∂((κ0 ω).prod κN) := hW.b0.trans_le hX.1
  have e : XX ((κ0 ω).prod κN) (fun p => clp M (WW 𝒲 θ xx h (ω, y) p)) =
    ∫ p, wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) ∂((κ0 ω).prod κN) := rfl
  rw [e]
  have e2 : ∫ p, ∫ p', (1 : ℝ) * (1 * (wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) * wM 𝒲 M (θ ω p'.1) (xx p'.1) (h ω p'.1 p'.2 y)))
      ∂((κ0 ω).prod κN) ∂((κ0 ω).prod κN) = (∫ p, wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) ∂((κ0 ω).prod κN)) ^ 2 := by
    simp only [one_mul, integral_const_mul, integral_mul_const]; ring
  rw [e2]
  field_simp

/-- The test functions. -/
def phA (Ψ : X → X → (D → ℝ) → (D → ℝ) → ℝ) (xx : S0 → X) (h : Ω → S0 → N → Y → D → ℝ) (A : Ω → S0 → S0 → ℝ) (q : Ω × Y)
    (p p' : S0 × N) : ℝ := A q.1 p.1 p'.1 * Ψ (xx p.1) (xx p'.1) (h q.1 p.1 p.2 q.2) (h q.1 p'.1 p'.2 q.2)

lemma SysOK.phm (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C)
    (hΨc : ∀ x x', Continuous fun p : (D → ℝ) × (D → ℝ) => Ψ x x' p.1 p.2) {A : Ω → S0 → S0 → ℝ}
    (hAm : ∀ s s', Measurable fun ω => A ω s s') :
    Measurable fun q : (Ω × Y) × (S0 × N) × (S0 × N) => phA Ψ xx h A q.1 q.2.1 q.2.2 := by
  have h1 : Measurable fun q : (S0 × S0) × (Ω × Y × N × N) => A q.2.1 q.1.1 q.1.2 *
      Ψ (xx q.1.1) (xx q.1.2) (h q.2.1 q.1.1 q.2.2.2.1 q.2.2.1) (h q.2.1 q.1.2 q.2.2.2.2 q.2.2.1) := by
    refine measurable_from_prod_countable_right fun s => ?_
    have a1 : Measurable fun q : Ω × Y × N × N => (h q.1 s.1 q.2.2.1 q.2.1, h q.1 s.2 q.2.2.2 q.2.1) :=
      ((hs.meas s.1).comp (f := fun q : Ω × Y × N × N => (q.1, q.2.2.1, q.2.1)) (by fun_prop)).prodMk
        ((hs.meas s.2).comp (f := fun q : Ω × Y × N × N => (q.1, q.2.2.2, q.2.1)) (by fun_prop))
    exact ((hAm s.1 s.2).comp measurable_fst).mul ((hΨc (xx s.1) (xx s.2)).measurable.comp a1)
  exact h1.comp (f := fun q : (Ω × Y) × (S0 × N) × (S0 × N) =>
    ((q.2.1.1, q.2.2.1), (q.1.1, q.1.2, q.2.1.2, q.2.2.2))) (by fun_prop)

omit [Countable S0] [MeasurableSingletonClass S0] [IsProbabilityMeasure P] [IsMarkovKernel κ0] in
lemma SysOK.ph1 (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C) (hΨ1 : ∀ x x' h h', |Ψ x x' h h'| ≤ 1) {A : Ω → S0 → S0 → ℝ}
    (hA : ∀ ω s s', |A ω s s'| ≤ 1) (q : Ω × Y) (p p' : S0 × N) : |phA Ψ xx h A q p p'| ≤ 1 := by
  unfold phA; rw [abs_mul]; exact mul_le_one₀ (hA _ _ _) (abs_nonneg _) (hΨ1 _ _ _ _)

/-- The averages as a `TT`. -/
lemma RA_TT (hW : WOK Ψ (wM 𝒲 M) b B) (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C) (hM : 0 ≤ M) {A : Ω → S0 → S0 → ℝ}
    (hAm : ∀ s s', Measurable fun ω => A ω s s') (hA : ∀ ω s s', |A ω s s'| ≤ 1) :
    ∫ q, RA (KK κ0 κN q) (fun p => clp M (WW 𝒲 θ xx h q p)) (phA Ψ xx h A q) ∂(P.prod Q) =
      ∫ ω, TT Ψ (wM 𝒲 M) (κ0 ω) κN Q (h ω) (θ ω) xx (A ω) (fun X => (X ^ 2)⁻¹) ∂P := by
  rw [integral_prod _ ((hs.eb_clp hM).RA_int (hs.phm hW.Ψc hAm) (M := 1) (hs.ph1 hW.Ψ1 hA))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [KK_apply]
  unfold RA
  rw [div_eq_mul_inv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Eventually.of_forall fun p' => ?_)
  simp only [wM, WW, phA]; ring

lemma TT_int (hW : WOK Ψ (wM 𝒲 M) b B) (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C) (hM : 0 ≤ M) {A : Ω → S0 → S0 → ℝ}
    (hAm : ∀ s s', Measurable fun ω => A ω s s') (hA : ∀ ω s s', |A ω s s'| ≤ 1) :
    Integrable (fun ω => TT Ψ (wM 𝒲 M) (κ0 ω) κN Q (h ω) (θ ω) xx (A ω) (fun X => (X ^ 2)⁻¹)) P := by
  have hi := ((hs.eb_clp hM).RA_int (hs.phm hW.Ψc hAm) (M := 1) (hs.ph1 hW.Ψ1 hA)).integral_prod_left
  refine hi.congr (Eventually.of_forall fun ω => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [KK_apply]
  unfold RA
  rw [div_eq_mul_inv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Eventually.of_forall fun p' => ?_)
  simp only [wM, WW, phA]; ring

end One

set_option maxHeartbeats 1600000 in
include h𝒲 hΨ hΨ1 in
/-- **Continuity of the free energy and of two-replica averages in the covariances of the fresh field**, uniformly over the
Gibbs measures. -/
theorem core (C : ℝ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω S0 N Y N' Y' : Type} [MeasurableSpace Ω] [MeasurableSpace S0] [Countable S0]
      [MeasurableSingletonClass S0] [MeasurableSpace N] [MeasurableSpace Y] [MeasurableSpace N'] [MeasurableSpace Y']
      (P : Measure Ω) [IsProbabilityMeasure P] (κ0 : Kernel Ω S0) [IsMarkovKernel κ0]
      (κN : Measure N) [IsProbabilityMeasure κN] (Q : Measure Y) [IsProbabilityMeasure Q]
      (κN' : Measure N') [IsProbabilityMeasure κN'] (Q' : Measure Y') [IsProbabilityMeasure Q']
      (xx : S0 → X) {θ θ' : Ω → S0 → E' → ℝ}
      {h : Ω → S0 → N → Y → D → ℝ} {S : Ω → S0 → S0 → Matrix D D ℝ} {Sd : Ω → S0 → Matrix D D ℝ}
      (_ : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C)
      {h' : Ω → S0 → N' → Y' → D → ℝ} {S' : Ω → S0 → S0 → Matrix D D ℝ} {Sd' : Ω → S0 → Matrix D D ℝ}
      (_ : SysOK 𝒲 P κ0 κN' Q' θ' xx h' S' Sd' C)
      (_ : ∀ ω s e, |θ' ω s e| ≤ R) (_ : ∀ ω s s' a b, |S' ω s s' a b| ≤ R) (_ : ∀ ω s a b, |Sd' ω s a b| ≤ R)
      (_ : ∀ ω, ∃ R₁, (∀ s e, |θ ω s e| ≤ R₁) ∧ (∀ s s' a b, |S ω s s' a b| ≤ R₁) ∧ ∀ s a b, |Sd ω s a b| ≤ R₁)
      (_ : Integrable (fun ω => dsys (κ0 ω) (S ω) (S' ω) (Sd ω) (Sd' ω) (θ ω) (θ' ω)) P),
      |∫ q, log (XX (KK κ0 κN q) (WW 𝒲 θ xx h q)) ∂(P.prod Q) - ∫ q, log (XX (KK κ0 κN' q) (WW 𝒲 θ' xx h' q)) ∂(P.prod Q')| ≤
        ε + K * ∫ ω, dsys (κ0 ω) (S ω) (S' ω) (Sd ω) (Sd' ω) (θ ω) (θ' ω) ∂P ∧
      ∀ A : Ω → S0 → S0 → ℝ, (∀ s s', Measurable fun ω => A ω s s') → (∀ ω s s', |A ω s s'| ≤ 1) →
        |∫ q, RA (KK κ0 κN q) (WW 𝒲 θ xx h q) (phA Ψ xx h A q) ∂(P.prod Q) -
          ∫ q, RA (KK κ0 κN' q) (WW 𝒲 θ' xx h' q) (phA Ψ xx h' A q) ∂(P.prod Q')| ≤
        ε + K * ∫ ω, dsys (κ0 ω) (S ω) (S' ω) (Sd ω) (Sd' ω) (θ ω) (θ' ω) ∂P := by
  -- the truncation level
  obtain ⟨M, hM, hMe⟩ : ∃ M : ℝ, 0 ≤ M ∧ 36 * max C 0 * exp (-M) ≤ ε / 3 := by
    have h1 : Tendsto (fun M : ℝ => 36 * max C 0 * exp (-M)) atTop (𝓝 (36 * max C 0 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _
    rw [mul_zero] at h1
    obtain ⟨M, hM⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).and (eventually_ge_atTop 0)).exists
    exact ⟨M, hM.2, hM.1.le⟩
  have hW := wM_ok h𝒲 hΨ hΨ1 hM
  have hW1 := wM_ok (Ψ := fun _ _ _ _ => (1 : ℝ)) h𝒲 (fun _ _ => continuous_const) (fun _ _ _ _ => by simp) hM
  have hpos : ∀ x ∈ Set.Icc (exp (-M)) (exp M), x ≠ 0 := fun x hx => ((exp_pos _).trans_le hx.1).ne'
  have g1 : ContinuousOn (fun X : ℝ => log X / X ^ 2) (Set.Icc (exp (-M)) (exp M)) :=
    (Real.continuousOn_log.mono fun x hx => hpos x hx).div (continuous_pow 2).continuousOn fun x hx => pow_ne_zero 2 (hpos x hx)
  have g2 : ContinuousOn (fun X : ℝ => (X ^ 2)⁻¹) (Set.Icc (exp (-M)) (exp M)) :=
    ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun x hx => pow_ne_zero 2 (hpos x hx)
  obtain ⟨K1, hK1, H1⟩ := mm hW1 g1 R (show 0 < ε / 3 by positivity)
  obtain ⟨K2, hK2, H2⟩ := mm hW g2 R (show 0 < ε / 3 by positivity)
  refine ⟨max K1 K2, le_max_of_le_left hK1, ?_⟩
  intro Ω S0 N Y N' Y' _ _ _ _ _ _ _ _ P _ κ0 _ κN _ Q _ κN' _ Q' _ xx θ θ' h S Sd hs h' S' Sd' hs' hR1 hR2 hR3 hR hI
  set DD : Ω → ℝ := fun ω => dsys (κ0 ω) (S ω) (S' ω) (Sd ω) (Sd' ω) (θ ω) (θ' ω)
  have hDD : 0 ≤ ∫ ω, DD ω ∂P := integral_nonneg fun ω => add_nonneg
    (integral_nonneg fun s => integral_nonneg fun s' => eD_nonneg _ _)
    (integral_nonneg fun s => add_nonneg (eD_nonneg _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hC := hs.C0
  rw [max_eq_left hC] at hMe
  have hMe' : 9 * C * exp (-M) ≤ ε / 3 := by
    have := mul_nonneg hC (exp_pos (-M)).le; nlinarith
  -- averaging a pointwise bound
  have avg : ∀ {f f' : Ω → ℝ} {K : ℝ}, 0 ≤ K → K ≤ max K1 K2 → Integrable f P → Integrable f' P →
      (∀ ω, |f ω - f' ω| ≤ ε / 3 + K * DD ω) → |∫ ω, f ω ∂P - ∫ ω, f' ω ∂P| ≤ ε / 3 + max K1 K2 * ∫ ω, DD ω ∂P := by
    intro f f' K hK hKm hf hf' hb
    rw [← integral_sub hf hf']
    refine (abs_integral_le_integral_abs).trans ((integral_mono (hf.sub hf').abs
      ((integrable_const _).add (hI.const_mul K)) hb).trans ?_)
    have e0 : ∫ x, ((fun _ : Ω => ε / 3) + fun x => K * DD x) x ∂P = ε / 3 + K * ∫ x, DD x ∂P := by
      rw [integral_add' (integrable_const _) (hI.const_mul K), integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    refine e0.le.trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right hKm hDD) _
  have li : ∀ {N Y : Type} [MeasurableSpace N] [MeasurableSpace Y] {κN : Measure N} [IsProbabilityMeasure κN] {Q : Measure Y}
      [IsProbabilityMeasure Q] {θ : Ω → S0 → E' → ℝ} {h : Ω → S0 → N → Y → D → ℝ} {S : Ω → S0 → S0 → Matrix D D ℝ}
      {Sd : Ω → S0 → Matrix D D ℝ} (hs : SysOK 𝒲 P κ0 κN Q θ xx h S Sd C),
      Integrable (fun ω => TT (fun _ _ _ _ => (1 : ℝ)) (wM 𝒲 M) (κ0 ω) κN Q (h ω) (θ ω) xx (fun _ _ => 1)
        (fun X => log X / X ^ 2)) P := by
    intro N Y _ _ κN _ Q _ θ h S Sd hs
    refine (hs.eb_clp hM).log_int.integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [KK_apply]
    have hX := X_mem hW1 (κ0 ω) κN Q (hs.fld ω) (θ ω) xx y
    have hX0 : 0 < ∫ p, wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) ∂((κ0 ω).prod κN) := hW1.b0.trans_le hX.1
    have e : XX ((κ0 ω).prod κN) (fun p => clp M (WW 𝒲 θ xx h (ω, y) p)) =
      ∫ p, wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) ∂((κ0 ω).prod κN) := rfl
    rw [e]
    have e2 : ∫ p, ∫ p', (1 : ℝ) * (1 * (wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) * wM 𝒲 M (θ ω p'.1) (xx p'.1) (h ω p'.1 p'.2 y)))
        ∂((κ0 ω).prod κN) ∂((κ0 ω).prod κN) = (∫ p, wM 𝒲 M (θ ω p.1) (xx p.1) (h ω p.1 p.2 y) ∂((κ0 ω).prod κN)) ^ 2 := by
      simp only [one_mul, integral_const_mul, integral_mul_const]; ring
    rw [e2]
    field_simp
  constructor
  · have a1 := (hs.trunc hM).1
    have a2 := (hs'.trunc hM).1
    have a3 := avg hK1 (le_max_left _ _) (li hs) (li hs') fun ω => H1 (κ0 ω) κN Q κN' Q' (hs.fld ω) (hs'.fld ω) (θ ω) (θ' ω) xx
      (A := fun _ _ => 1) (by simp) (hR1 ω) (hR2 ω) (hR3 ω) (hR ω)
    rw [← log_TT hW1 hs hM, ← log_TT hW1 hs' hM] at a3
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · intro A hAm hA
    have a1 := (hs.trunc hM).2 (phA Ψ xx h A) (hs.phm hΨ hAm) (hs.ph1 hΨ1 hA)
    have a2 := (hs'.trunc hM).2 (phA Ψ xx h' A) (hs'.phm hΨ hAm) (hs'.ph1 hΨ1 hA)
    have a3 := avg hK2 (le_max_right _ _) (TT_int hW hs hM hAm hA) (TT_int hW hs' hM hAm hA) fun ω =>
      H2 (κ0 ω) κN Q κN' Q' (hs.fld ω) (hs'.fld ω) (θ ω) (θ' ω) xx (hA ω) (hR1 ω) (hR2 ω) (hR3 ω) (hR ω)
    rw [← RA_TT hW hs hM hAm hA, ← RA_TT hW hs' hM hAm hA] at a3
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end Core

end GaussianComparison.Cascade.Cav
