/-
Paper V, `app:cavity`, `lem:cavinc`: the exact and the approximate exponents.

Over the Gibbs measure of a reference system, the exponent `−λ Σ_{i<n}[u(y_i+δ_i) − u(y_i)] + X + Z`, where the `δ_i` are small
independent Gaussian vectors, `X` is bounded given the reference system and `Z` is a Gaussian field, may be replaced by its
second order expansion.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavTaylor

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

section Inc

variable {k r : ℕ} {I S X Ω₀ J₁ J₂ : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Ω₀] [Countable J₁] [Countable J₂]

/-- The fresh disorder: the arrays of the small vectors, and the field `Z`. -/
abbrev YY (J₁ J₂ : Type) := (ℕ × J₁ → ℝ) × (J₂ → ℝ)

/-- Its law. -/
abbrev QY (J₁ J₂ : Type) : Measure (YY J₁ J₂) := (gInf (ℕ × J₁)).prod (gInf J₂)

/-- The exact exponent. -/
def We (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (n : Ω₀ → ℕ) (y : Ω₀ → S → ℕ → Fin k → ℝ) (D : S × X → Fin k → J₁ →₀ ℝ) (X₀ : Ω₀ → S × X → ℝ)
    (χ : (Leaf r × S) × X → J₂ →₀ ℝ) (q : (Ω₀ × TX I) × YY J₁ J₂) (s : (Leaf r × S) × X) : ℝ :=
  -lam * SE u (D (s.1.2, s.2)) (y q.1.1 s.1.2) (n q.1.1) q.2.1 + X₀ q.1.1 (s.1.2, s.2) + lc q.2.2 (χ s)

/-- The approximate exponent. -/
def Wa (lam : ℝ) (G : (Fin k → ℝ) → Fin k → ℝ) (Hs : (Fin k → ℝ) → KM k) (n : Ω₀ → ℕ) (y : Ω₀ → S → ℕ → Fin k → ℝ) (D : S × X → Fin k → J₁ →₀ ℝ)
    (X₀ : Ω₀ → S × X → ℝ) (χ : (Leaf r × S) × X → J₂ →₀ ℝ) (q : (Ω₀ × TX I) × YY J₁ J₂) (s : (Leaf r × S) × X) : ℝ :=
  -lam * SA G Hs (D (s.1.2, s.2)) (y q.1.1 s.1.2) (n q.1.1) q.2.1 + X₀ q.1.1 (s.1.2, s.2) + lc q.2.2 (χ s)

/-- The hypotheses. -/
structure IncOK (lam e : ℝ) (u : (Fin k → ℝ) → ℝ) (G : (Fin k → ℝ) → Fin k → ℝ) (Hs : (Fin k → ℝ) → KM k) (L : ℝ) (Q₀ : Measure Ω₀) (n : Ω₀ → ℕ)
    (y : Ω₀ → S → ℕ → Fin k → ℝ) (D : S × X → Fin k → J₁ →₀ ℝ) (X₀ : Ω₀ → S × X → ℝ) (χ : (Leaf r × S) × X → J₂ →₀ ℝ) (Θ : Ω₀ → ℝ) (V C D₂ : ℝ) : Prop where
  hlam : 0 < lam
  he : 0 < e
  he1 : e ≤ 1
  hu : U3 u G Hs L
  mn : Measurable n
  my : ∀ s i, Measurable fun ω => y ω s i
  mX : ∀ s, Measurable fun ω => X₀ ω s
  mΘ : Measurable Θ
  hD : ∀ s a, lc (D s a) (D s a) ≤ e
  bX : ∀ ω s, |X₀ ω s| ≤ Θ ω
  bχ : ∀ s, lc (χ s) (χ s) ≤ V
  iC : Integrable (fun ω => exp (n ω * (cR k (aR k L (4 * lam)) * e) + 4 * Θ ω)) Q₀
  hC : 4 * exp (8 * V) * ∫ ω, exp (n ω * (cR k (aR k L (4 * lam)) * e) + 4 * Θ ω) ∂Q₀ ≤ C
  iD : Integrable (fun ω => (n ω : ℝ) * ((200 * k + 2 * k ^ 4) * L ^ 2 * e ^ 2) + (n ω : ℝ) ^ 2 * (51 * k * L) ^ 2 * e ^ 3) Q₀
  hD₂ : lam ^ 2 * ∫ ω, ((n ω : ℝ) * ((200 * k + 2 * k ^ 4) * L ^ 2 * e ^ 2) + (n ω : ℝ) ^ 2 * (51 * k * L) ^ 2 * e ^ 3) ∂Q₀ ≤ D₂

variable {lam e : ℝ} {u : (Fin k → ℝ) → ℝ} {G : (Fin k → ℝ) → Fin k → ℝ} {Hs : (Fin k → ℝ) → KM k} {L : ℝ} {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {n : Ω₀ → ℕ}
  {y : Ω₀ → S → ℕ → Fin k → ℝ} {D : S × X → Fin k → J₁ →₀ ℝ} {X₀ : Ω₀ → S × X → ℝ} {χ : (Leaf r × S) × X → J₂ →₀ ℝ} {Θ : Ω₀ → ℝ} {V C D₂ : ℝ}
  (h : IncOK lam e u G Hs L Q₀ n y D X₀ χ Θ V C D₂)

include h

/-- Exponential moments for a fixed reference system and a fixed configuration. -/
lemma inc_exp {F : (ℕ × J₁ → ℝ) → ℝ} {M : ℝ} (hF : Integrable (fun ζ => exp (4 * lam * |F ζ|)) (gInf (ℕ × J₁)))
    (hM : ∫ ζ, exp (4 * lam * |F ζ|) ∂gInf (ℕ × J₁) ≤ 2 * exp M) (mF : Measurable F) (ω : Ω₀) (s : (Leaf r × S) × X) :
    Integrable (fun q : YY J₁ J₂ => exp (4 * |(-lam * F q.1 + X₀ ω (s.1.2, s.2) + lc q.2 (χ s))|)) (QY J₁ J₂) ∧
      ∫ q : YY J₁ J₂, exp (4 * |(-lam * F q.1 + X₀ ω (s.1.2, s.2) + lc q.2 (χ s))|) ∂QY J₁ J₂ ≤ 4 * exp (8 * V) * exp (M + 4 * Θ ω) := by
  obtain ⟨i2, m2⟩ := lc_exp (χ s) (s := 4) (h.bχ s)
  have hb : ∀ q : YY J₁ J₂, exp (4 * |(-lam * F q.1 + X₀ ω (s.1.2, s.2) + lc q.2 (χ s))|) ≤ exp (4 * Θ ω) * (exp (4 * lam * |F q.1|) * exp (4 * |lc q.2 (χ s)|)) := fun q => by
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have h1 := abs_add_le (-lam * F q.1 + X₀ ω (s.1.2, s.2)) (lc q.2 (χ s))
    have h2 := abs_add_le (-lam * F q.1) (X₀ ω (s.1.2, s.2))
    have h3 := h.bX ω (s.1.2, s.2)
    have h4 : |(-lam * F q.1)| = lam * |F q.1| := by rw [abs_mul, abs_neg, abs_of_pos h.hlam]
    rw [h4] at h2; linarith
  have i3 := (hF.mul_prod i2).const_mul (exp (4 * Θ ω))
  have m1 : Measurable fun q : YY J₁ J₂ => -lam * F q.1 + X₀ ω (s.1.2, s.2) + lc q.2 (χ s) :=
    (((mF.comp measurable_fst).const_mul _).add_const _).add ((measurable_lc _).comp measurable_snd)
  have i4 := i3.mono' ((m1.abs.const_mul 4).exp).aestronglyMeasurable (Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb q)
  refine ⟨i4, (integral_mono i4 i3 hb).trans ?_⟩
  rw [integral_const_mul, integral_prod_mul (μ := gInf (ℕ × J₁)) (ν := gInf J₂) (fun ζ => exp (4 * lam * |F ζ|)) fun ξ => exp (4 * |lc ξ (χ s)|)]
  have h5 : (∫ ζ, exp (4 * lam * |F ζ|) ∂gInf (ℕ × J₁)) * ∫ ξ, exp (4 * |lc ξ (χ s)|) ∂gInf J₂ ≤ 2 * exp M * (2 * exp (4 ^ 2 * V / 2)) :=
    mul_le_mul hM m2 (integral_nonneg fun _ => (exp_pos _).le) (by positivity)
  refine (mul_le_mul_of_nonneg_left h5 (exp_pos _).le).trans (le_of_eq ?_)
  rw [exp_add, show (4 : ℝ) ^ 2 * V / 2 = 8 * V by ring]; ring

omit h in
lemma meas_SE (hu : U3 u G Hs L) (hn : Measurable n) (hy : ∀ s i, Measurable fun ω => y ω s i) (s : S × X) :
    Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => SE u (D s) (y q.1 s.1) (n q.1) q.2 := by
  have h1 : ∀ i, Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => dR u (D s) (y q.1 s.1 i) (rw' q.2 i) := fun i => by
    have a : Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => y q.1 s.1 i := (hy s.1 i).comp measurable_fst
    have b : Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => dl' (D s) (rw' q.2 i) := (meas_dl.comp (meas_rw i)).comp measurable_snd
    exact (hu.cont.measurable.comp (a.add b)).sub (hu.cont.measurable.comp a)
  have h2 : Measurable fun q : ℕ × (Ω₀ × (ℕ × J₁ → ℝ)) => ∑ i ∈ range q.1, dR u (D s) (y q.2.1 s.1 i) (rw' q.2.2 i) :=
    measurable_from_prod_countable_right fun n => Finset.measurable_fun_sum (range n) fun i _ => h1 i
  exact h2.comp (f := fun q : Ω₀ × (ℕ × J₁ → ℝ) => (n q.1, q)) ((hn.comp measurable_fst).prodMk measurable_id)

omit h in
lemma meas_SA (hu : U3 u G Hs L) (hn : Measurable n) (hy : ∀ s i, Measurable fun ω => y ω s i) (s : S × X) :
    Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => SA G Hs (D s) (y q.1 s.1) (n q.1) q.2 := by
  have h1 : ∀ i, Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => wR G Hs (D s) (y q.1 s.1 i) (rw' q.2 i) := fun i => by
    have a : Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => y q.1 s.1 i := (hy s.1 i).comp measurable_fst
    have b : Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => dl' (D s) (rw' q.2 i) := (meas_dl.comp (meas_rw i)).comp measurable_snd
    have g1 : Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => G (y q.1 s.1 i) := hu.cG.measurable.comp a
    have g2 : Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => hC Hs (D s) (y q.1 s.1 i) := by
      have : Continuous fun y => hC Hs (D s) y := by
        unfold hC
        have hH : ∀ a b, Continuous fun y => Hs y a b := fun a b => (continuous_apply_apply a b).comp hu.cH
        fun_prop
      exact this.measurable.comp a
    have g3 : Measurable fun q : Ω₀ × (ℕ × J₁ → ℝ) => G (y q.1 s.1 i) ⬝ᵥ dl' (D s) (rw' q.2 i) := by
      simp only [dotProduct]
      exact Finset.measurable_fun_sum _ fun a _ => ((measurable_pi_apply a).comp g1).mul ((measurable_pi_apply a).comp b)
    exact g3.add g2
  have h2 : Measurable fun q : ℕ × (Ω₀ × (ℕ × J₁ → ℝ)) => ∑ i ∈ range q.1, wR G Hs (D s) (y q.2.1 s.1 i) (rw' q.2.2 i) :=
    measurable_from_prod_countable_right fun n => Finset.measurable_fun_sum (range n) fun i _ => h1 i
  exact h2.comp (f := fun q : Ω₀ × (ℕ × J₁ → ℝ) => (n q.1, q)) ((hn.comp measurable_fst).prodMk measurable_id)

omit h in
/-- The mean of a nonnegative function, from a bound for each configuration. -/
lemma mean_fiber {Ω S0 N Y : Type} [MeasurableSpace Ω] [MeasurableSpace S0] [Countable S0] [MeasurableSingletonClass S0] [MeasurableSpace N] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ0 : Kernel Ω S0} [IsMarkovKernel κ0] {κN : Measure N} [IsProbabilityMeasure κN]
    {Q : Measure Y} [IsProbabilityMeasure Q] {F : (Ω × Y) × (S0 × N) → ℝ} (hm : Measurable F) (h0 : ∀ q, 0 ≤ F q) {c : Ω → ℝ}
    (hc : Integrable c P) (h : ∀ ω s, Integrable (fun q : N × Y => F ((ω, q.2), (s, q.1))) (κN.prod Q) ∧ ∫ q : N × Y, F ((ω, q.2), (s, q.1)) ∂κN.prod Q ≤ c ω) :
    ∫ q, F q ∂((P.prod Q) ⊗ₘ KK κ0 κN) ≤ ∫ ω, c ω ∂P := by
  have e : ∀ q, exp (4 * |log (1 + F q) / 4|) = 1 + F q := fun q => by
    have h1 : 0 ≤ log (1 + F q) := Real.log_nonneg (by linarith [h0 q])
    rw [abs_of_nonneg (by positivity), mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.exp_log (by linarith [h0 q])]
  have hW := EB_fiber (P := P) (κ0 := κ0) (κN := κN) (Q := Q) (W := fun a b => log (1 + F (a, b)) / 4) (c := fun ω => 1 + c ω)
    (((hm.const_add 1).log).div_const 4) ((integrable_const _).add hc) fun ω s => by
      simp only [e]
      refine ⟨(integrable_const _).add (h ω s).1, ?_⟩
      rw [integral_add (integrable_const _) (h ω s).1]
      have := (h ω s).2; simp only [integral_const, probReal_univ, one_smul]; linarith
  have h1 := hW.bd
  have h2 := hW.int
  simp only [e] at h1 h2
  have h3 : Integrable F ((P.prod Q) ⊗ₘ KK κ0 κN) := by
    have := h2.sub (integrable_const (1 : ℝ))
    exact this.congr (Eventually.of_forall fun q => by simp)
  rw [integral_add (integrable_const _) h3, integral_add (integrable_const _) hc] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- **The exact exponent may be replaced by its expansion.** -/
theorem inc_cmp (hr : 1 ≤ r) {π₀ : Measure S} [IsProbabilityMeasure π₀] {πX : Measure X} [IsProbabilityMeasure πX] {h₀ : Ω₀ → S → ℝ}
    (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun q => log (XX (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q))) ((Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂)) ∧
    |∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) -
      ∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wa lam G Hs n y D X₀ χ q)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂)| ≤ t / 2 * D₂ + 8 * C / t ∧
    ∀ φ : (Leaf r × S) × X → (Leaf r × S) × X → ℝ, (∀ x x', |φ x x'| ≤ 1) →
      |∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q) φ ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) -
        ∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wa lam G Hs n y D X₀ χ q) φ ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂)| ≤ 4 * (t / 2 * D₂ + 8 * C / t) := by
  have hne : Nonempty S := nonempty_of_isProbabilityMeasure π₀
  set c0 : Leaf r × S := (fun _ => 0, hne.some)
  set P := Q₀.prod (treeLaw (Pg I))
  set κ0 := κX (r := r) π₀ πX hh₀ φ₀ c0
  set κN : Measure Unit := Measure.dirac ()
  have hrow := fun (ω : Ω₀) (s : S × X) => rows_cmp (u := u) (G := G) (Hs := Hs) (L := L) h.hu h.he h.he1 (h.hD s) (y ω s.1) (n ω)
  have h4 : 0 ≤ 4 * lam := by have := h.hlam; linarith
  have mfst : MeasurePreserving (Prod.fst : Ω₀ × TX I → Ω₀) P Q₀ := measurePreserving_fst
  have iC : Integrable (fun ω : Ω₀ × TX I => 4 * exp (8 * V) * exp (n ω.1 * (cR k (aR k L (4 * lam)) * e) + 4 * Θ ω.1)) P :=
    ((mfst.integrable_comp h.iC.aestronglyMeasurable).2 h.iC).const_mul _
  have eC : ∫ ω : Ω₀ × TX I, 4 * exp (8 * V) * exp (n ω.1 * (cR k (aR k L (4 * lam)) * e) + 4 * Θ ω.1) ∂P ≤ C := by
    rw [integral_const_mul]
    have := mp_int mfst h.iC.aestronglyMeasurable
    rw [this]; exact h.hC
  -- measurability of the two exponents
  have mE : Measurable (Function.uncurry fun (q : (Ω₀ × TX I) × YY J₁ J₂) (s : ((Leaf r × S) × X) × Unit) => We lam u n y D X₀ χ q s.1) := by
    refine measurable_from_prod_countable_left fun s => ?_
    have a1 := (meas_SE (J₁ := J₁) (D := D) h.hu h.mn h.my (s.1.1.2, s.1.2)).comp (f := fun q : (Ω₀ × TX I) × YY J₁ J₂ => (q.1.1, q.2.1)) (by fun_prop)
    have a2 : Measurable fun q : (Ω₀ × TX I) × YY J₁ J₂ => X₀ q.1.1 (s.1.1.2, s.1.2) := (h.mX _).comp measurable_fst.fst
    have a3 : Measurable fun q : (Ω₀ × TX I) × YY J₁ J₂ => lc q.2.2 (χ s.1) := (measurable_lc _).comp measurable_snd.snd
    exact ((a1.const_mul (-lam)).add a2).add a3
  have mA : Measurable (Function.uncurry fun (q : (Ω₀ × TX I) × YY J₁ J₂) (s : ((Leaf r × S) × X) × Unit) => Wa lam G Hs n y D X₀ χ q s.1) := by
    refine measurable_from_prod_countable_left fun s => ?_
    have a1 := (meas_SA (J₁ := J₁) (D := D) h.hu h.mn h.my (s.1.1.2, s.1.2)).comp (f := fun q : (Ω₀ × TX I) × YY J₁ J₂ => (q.1.1, q.2.1)) (by fun_prop)
    have a2 : Measurable fun q : (Ω₀ × TX I) × YY J₁ J₂ => X₀ q.1.1 (s.1.1.2, s.1.2) := (h.mX _).comp measurable_fst.fst
    have a3 : Measurable fun q : (Ω₀ × TX I) × YY J₁ J₂ => lc q.2.2 (χ s.1) := (measurable_lc _).comp measurable_snd.snd
    exact ((a1.const_mul (-lam)).add a2).add a3
  have uSE : ∀ (ω : Ω₀) (s : S × X), Measurable fun ζ : ℕ × J₁ → ℝ => SE u (D s) (y ω s.1) (n ω) ζ := fun ω s =>
    (meas_SE (J₁ := J₁) (D := D) h.hu h.mn h.my s).comp (f := fun ζ : ℕ × J₁ → ℝ => (ω, ζ)) (by fun_prop)
  have uSA : ∀ (ω : Ω₀) (s : S × X), Measurable fun ζ : ℕ × J₁ → ℝ => SA G Hs (D s) (y ω s.1) (n ω) ζ := fun ω s =>
    (meas_SA (J₁ := J₁) (D := D) h.hu h.mn h.my s).comp (f := fun ζ : ℕ × J₁ → ℝ => (ω, ζ)) (by fun_prop)
  -- the noise is trivial
  have snd1 : ∀ {f : YY J₁ J₂ → ℝ} {A : ℝ}, Integrable f (QY J₁ J₂) → ∫ q, f q ∂QY J₁ J₂ ≤ A → Integrable (fun q : Unit × YY J₁ J₂ => f q.2) (κN.prod (QY J₁ J₂)) ∧
      ∫ q : Unit × YY J₁ J₂, f q.2 ∂κN.prod (QY J₁ J₂) ≤ A := fun {f A} hf hA => by
    refine ⟨hf.comp_snd _, ?_⟩
    have := integral_fun_snd (μ := κN) (ν := QY J₁ J₂) (f := f)
    simp only [probReal_univ, one_smul] at this
    rw [this]; exact hA
  have E1 : EB (P.prod (QY J₁ J₂)) (KK κ0 κN) (fun q s => We lam u n y D X₀ χ q s.1) C := by
    have := EB_fiber (P := P) (κ0 := κ0) (κN := κN) (Q := QY J₁ J₂) mE iC fun ω s => by
      have h5 := inc_exp h (F := SE u (D (s.1.2, s.2)) (y ω.1 s.1.2) (n ω.1)) (((hrow ω.1 (s.1.2, s.2)).2.2 _ h4).1.1) (((hrow ω.1 (s.1.2, s.2)).2.2 _ h4).1.2)
        (uSE _ _) ω.1 s
      exact snd1 h5.1 h5.2
    exact ⟨this.meas, this.int, this.bd.trans eC⟩
  have E2 : EB (P.prod (QY J₁ J₂)) (KK κ0 κN) (fun q s => Wa lam G Hs n y D X₀ χ q s.1) C := by
    have := EB_fiber (P := P) (κ0 := κ0) (κN := κN) (Q := QY J₁ J₂) mA iC fun ω s => by
      have h5 := inc_exp h (F := SA G Hs (D (s.1.2, s.2)) (y ω.1 s.1.2) (n ω.1)) (((hrow ω.1 (s.1.2, s.2)).2.2 _ h4).2.1) (((hrow ω.1 (s.1.2, s.2)).2.2 _ h4).2.2)
        (uSA _ _) ω.1 s
      exact snd1 h5.1 h5.2
    exact ⟨this.meas, this.int, this.bd.trans eC⟩
  have hD : ∫ q, (We lam u n y D X₀ χ q.1 q.2.1 - Wa lam G Hs n y D X₀ χ q.1 q.2.1) ^ 2 ∂((P.prod (QY J₁ J₂)) ⊗ₘ KK κ0 κN) ≤ D₂ := by
    have iD : Integrable (fun ω : Ω₀ × TX I => lam ^ 2 * ((n ω.1 : ℝ) * ((200 * k + 2 * k ^ 4) * L ^ 2 * e ^ 2) + (n ω.1 : ℝ) ^ 2 * (51 * k * L) ^ 2 * e ^ 3)) P :=
      ((mfst.integrable_comp h.iD.aestronglyMeasurable).2 h.iD).const_mul _
    refine (mean_fiber (P := P) (κ0 := κ0) (κN := κN) (Q := QY J₁ J₂) (F := fun q => (We lam u n y D X₀ χ q.1 q.2.1 - Wa lam G Hs n y D X₀ χ q.1 q.2.1) ^ 2)
      ((mE.sub mA).pow_const 2) (fun q => sq_nonneg _) iD fun ω s => ?_).trans ?_
    · have h6 := hrow ω.1 (s.1.2, s.2)
      have e1 : ∀ q : YY J₁ J₂, (We lam u n y D X₀ χ (ω, q) s - Wa lam G Hs n y D X₀ χ (ω, q) s) ^ 2 =
          lam ^ 2 * (SE u (D (s.1.2, s.2)) (y ω.1 s.1.2) (n ω.1) q.1 - SA G Hs (D (s.1.2, s.2)) (y ω.1 s.1.2) (n ω.1) q.1) ^ 2 := fun q => by unfold We Wa; ring
      have i7 : Integrable (fun q : YY J₁ J₂ => (We lam u n y D X₀ χ (ω, q) s - Wa lam G Hs n y D X₀ χ (ω, q) s) ^ 2) (QY J₁ J₂) := by
        simp only [e1]; exact (h6.1.comp_fst (gInf J₂)).const_mul _
      refine snd1 (f := fun q => (We lam u n y D X₀ χ (ω, q) s - Wa lam G Hs n y D X₀ χ (ω, q) s) ^ 2) i7 ?_
      simp only [e1]
      rw [integral_const_mul]
      have := integral_fun_fst (μ := gInf (ℕ × J₁)) (ν := gInf J₂) (f := fun ζ => (SE u (D (s.1.2, s.2)) (y ω.1 s.1.2) (n ω.1) ζ - SA G Hs (D (s.1.2, s.2)) (y ω.1 s.1.2) (n ω.1) ζ) ^ 2)
      simp only [probReal_univ, one_smul] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left h6.2.1 (sq_nonneg _)
    · rw [integral_const_mul]
      have := mp_int mfst h.iD.aestronglyMeasurable
      rw [this]; exact h.hD₂
  obtain ⟨T1, T2⟩ := tilt_cmp E1 E2 hD ht
  have hae : ∀ᵐ q ∂P.prod (QY J₁ J₂), κ0 q.1 = GX r π₀ πX h₀ φ₀ q.1 ∧ IsProbabilityMeasure (GX r π₀ πX h₀ φ₀ q.1) := by
    have h8 : ∀ᵐ ω ∂P, κ0 ω = GX r π₀ πX h₀ φ₀ ω ∧ IsProbabilityMeasure (GX r π₀ πX h₀ φ₀ ω) := by
      filter_upwards [GSx_prob (r := r) (π₀ := π₀) (Q₀ := Q₀) hh₀ φ₀ hr] with ω hω
      exact ⟨κX_eq hh₀ φ₀ c0 hω, by unfold GX; infer_instance⟩
    exact (measurePreserving_fst (μ := P) (ν := QY J₁ J₂)).quasiMeasurePreserving.ae h8
  have c1 : ∀ W : (Ω₀ × TX I) × YY J₁ J₂ → (Leaf r × S) × X → ℝ, ∀ᵐ q ∂P.prod (QY J₁ J₂), log (XX (KK κ0 κN q) (fun s => W q s.1)) = log (XX (GX r π₀ πX h₀ φ₀ q.1) (W q)) := fun W => by
    filter_upwards [hae] with q hq
    have := hq.2
    rw [KK_apply, hq.1, XX_fst]
  have c2 : ∀ (W : (Ω₀ × TX I) × YY J₁ J₂ → (Leaf r × S) × X → ℝ) (φ : (Leaf r × S) × X → (Leaf r × S) × X → ℝ), ∀ᵐ q ∂P.prod (QY J₁ J₂),
      RA (KK κ0 κN q) (fun s => W q s.1) (fun s s' => φ s.1 s'.1) = RA (GX r π₀ πX h₀ φ₀ q.1) (W q) φ := fun W φ => by
    filter_upwards [hae] with q hq
    have := hq.2
    rw [KK_apply, hq.1]; exact RA_fst _ _ _ _
  refine ⟨E1.log_int.congr (c1 _), ?_, fun φ hφ => ?_⟩
  · rw [integral_congr_ae (c1 (We lam u n y D X₀ χ)), integral_congr_ae (c1 (Wa lam G Hs n y D X₀ χ))] at T1
    exact T1
  · have := T2 (fun _ s s' => φ s.1 s'.1) ((measurable_of_countable fun a : ((Leaf r × S) × X) × ((Leaf r × S) × X) => φ a.1 a.2).comp
      (f := fun q : ((Ω₀ × TX I) × YY J₁ J₂) × (((Leaf r × S) × X) × Unit) × (((Leaf r × S) × X) × Unit) => (q.2.1.1, q.2.2.1)) (by fun_prop)) fun _ s s' => hφ _ _
    rw [integral_congr_ae (c2 (We lam u n y D X₀ χ) φ), integral_congr_ae (c2 (Wa lam G Hs n y D X₀ χ) φ)] at this
    exact this

end Inc

end GaussianComparison.Cascade.Cav
