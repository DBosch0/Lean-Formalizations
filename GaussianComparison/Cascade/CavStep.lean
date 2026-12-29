/-
Paper V, `app:cavity`, `lem:cavfun`: one step of the cavity argument. A fresh Gaussian field on a Gibbs measure over a cascade
is compared with a cascade field whose covariances depend on the depth only, and the result is evaluated.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavLim

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

section Lim

variable {K r : ℕ} {C X : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X] {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ} (hv : VOK v cL V0) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K)

/-- The exponent of the limit system. -/
def Wl (r : ℕ) (C : Type) (v : X → (Fin K → ℝ) → ℝ) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K) (ξ : List ℕ × Fin K → ℝ) (p : ((Leaf r × C) × X) × (Fin K → ℝ)) : ℝ :=
  f p.1.2 - v p.1.2 fun d => lc ξ (cφ b p.1.1.1 d) + lc p.2 (cψ (bd - b r) d)

lemma Wl_eq (ξ : List ℕ × Fin K → ℝ) (p : ((Leaf r × C) × X) × (Fin K → ℝ)) :
    Wl r C v f b bd ξ p = f p.1.2 + TinLip.Hk 1 (v p.1.2) bd r b (br (mk1 ξ) p.1.1.1) p.2 := by
  have : (fun d => lc ξ (cφ b p.1.1.1 d) + lc p.2 (cψ (bd - b r) d)) = wq b (br (mk1 ξ) p.1.1.1) + msq (bd - b r) *ᵥ p.2 := by
    funext d; rw [lc_cφ, lc_cψ]; rfl
  unfold Wl TinLip.Hk
  rw [this]; ring

include hv

lemma Wl_meas (ξ : List ℕ × Fin K → ℝ) : Measurable (Wl r C v f b bd ξ) := by
  have e : Wl r C v f b bd ξ = fun p => f p.1.2 + TinLip.Hk 1 (v p.1.2) bd r b (br (mk1 ξ) p.1.1.1) p.2 := funext fun p => Wl_eq f b bd ξ p
  rw [e]
  refine measurable_from_prod_countable_right fun c => ?_
  have : Continuous fun ν : Fin K → ℝ => TinLip.Hk 1 (v c.2) bd r b (br (mk1 ξ) c.1.1) ν := by
    unfold TinLip.Hk; exact continuous_const.mul ((hv.lip c.2).continuous.comp (by fun_prop))
  exact this.measurable.const_add (f c.2)

lemma exp_Hb (ξ : List ℕ × Fin K → ℝ) (s : (Leaf r × C) × X) :
    exp (Wb (Hb (r := r) v f b bd) (mk1 ξ) s) = ∫ ν, exp (Wl r C v f b bd ξ (s, ν)) ∂gaussV (E := Fin K) 1 := by
  have hi := TinExt.int_leaf (hv.lip s.2) zero_le_one bd b (br (mk1 ξ) s.1.1)
  simp only [Wl_eq, exp_add]
  rw [integral_const_mul]
  unfold Wb Hb lfE
  rw [exp_add, Real.exp_log (integral_exp_pos hi)]

lemma nav_eq (Ψ : X → (Fin K → ℝ) → ℝ) (ξ : List ℕ × Fin K → ℝ) (s : (Leaf r × C) × X) :
    (∫ ν, Ψ s.2 (fun d => lc ξ (cφ b s.1.1 d) + lc ν (cψ (bd - b r) d)) * exp (Wl r C v f b bd ξ (s, ν)) ∂gaussV (E := Fin K) 1) /
      exp (Wb (Hb (r := r) v f b bd) (mk1 ξ) s) = nav (r := r) v b bd Ψ (br (mk1 ξ) s.1.1, s.2) := by
  rw [exp_Hb hv]
  have : ∀ ν : Fin K → ℝ, (fun d => lc ξ (cφ b s.1.1 d) + lc ν (cψ (bd - b r) d)) = wq b (br (mk1 ξ) s.1.1) + msq (bd - b r) *ᵥ ν := fun ν => by
    funext d; rw [lc_cφ, lc_cψ]; rfl
  simp only [Wl_eq, exp_add, this]
  have e : ∀ ν : Fin K → ℝ, Ψ s.2 (wq b (br (mk1 ξ) s.1.1) + msq (bd - b r) *ᵥ ν) * (exp (f s.2) * exp (TinLip.Hk 1 (v s.2) bd r b (br (mk1 ξ) s.1.1) ν)) =
      exp (f s.2) * (Ψ s.2 (wq b (br (mk1 ξ) s.1.1) + msq (bd - b r) *ᵥ ν) * exp (TinLip.Hk 1 (v s.2) bd r b (br (mk1 ξ) s.1.1) ν)) := fun ν => by ring
  simp only [e]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (exp_pos _).ne']
  rfl

variable {Ψ₁ Ψ₂ : X → (Fin K → ℝ) → ℝ} (hΨ₁ : ∀ x, Continuous (Ψ₁ x)) (hΨ₂ : ∀ x, Continuous (Ψ₂ x)) (h₁ : ∀ x h, |Ψ₁ x h| ≤ 1)
  (h₂ : ∀ x h, |Ψ₂ x h| ≤ 1)

/-- The noise is integrated out. -/
lemma lim_noise (κ : Measure ((Leaf r × C) × X)) [IsProbabilityMeasure κ] (ξ : List ℕ × Fin K → ℝ)
    (hi : Integrable (fun q => exp (Wl r C v f b bd ξ q)) (κ.prod (gInf (Fin K)))) :
    XX (κ.prod (gInf (Fin K))) (Wl r C v f b bd ξ) = XX κ (Wb (Hb v f b bd) (mk1 ξ)) := by
  rw [gInf_fin] at hi ⊢
  exact XX_noise κ _ hi fun s => exp_Hb hv f b bd ξ s

include hΨ₁ hΨ₂ h₁ h₂

lemma lim_noise_avg (κ : Measure ((Leaf r × C) × X)) [IsProbabilityMeasure κ] (ξ : List ℕ × Fin K → ℝ)
    (hi : Integrable (fun q => exp (Wl r C v f b bd ξ q)) (κ.prod (gInf (Fin K)))) {A : (Leaf r × C) × X → (Leaf r × C) × X → ℝ}
    (hA : ∀ s s', |A s s'| ≤ 1) :
    RA (κ.prod (gInf (Fin K))) (Wl r C v f b bd ξ) (fun p p' => A p.1 p'.1 *
        (Ψ₁ p.1.2 (fun d => lc ξ (cφ b p.1.1.1 d) + lc p.2 (cψ (bd - b r) d)) * Ψ₂ p'.1.2 (fun d => lc ξ (cφ b p'.1.1.1 d) + lc p'.2 (cψ (bd - b r) d)))) =
      RA κ (Wb (Hb v f b bd) (mk1 ξ)) fun s s' => A s s' * (nav (r := r) v b bd Ψ₁ (br (mk1 ξ) s.1.1, s.2) * nav (r := r) v b bd Ψ₂ (br (mk1 ξ) s'.1.1, s'.2)) := by
  rw [gInf_fin] at hi ⊢
  have mg : ∀ {Ψ : X → (Fin K → ℝ) → ℝ}, (∀ x, Continuous (Ψ x)) → Measurable fun p : ((Leaf r × C) × X) × (Fin K → ℝ) =>
      Ψ p.1.2 (fun d => lc ξ (cφ b p.1.1.1 d) + lc p.2 (cψ (bd - b r) d)) := fun {Ψ} hΨ => by
    refine measurable_from_prod_countable_right fun c => ?_
    exact (hΨ c.2).measurable.comp (measurable_pi_iff.2 fun d => ((measurable_lc (cψ (bd - b r) d)).const_add (lc ξ (cφ b c.1.1 d))))
  have h := RA_noise κ (gaussV (E := Fin K) 1) (Wl_meas hv f b bd ξ) hi (W' := Wb (Hb v f b bd) (mk1 ξ)) (fun s => exp_Hb hv f b bd ξ s) (A := A) (mg hΨ₁) (mg hΨ₂)
    (fun q => h₁ _ _) (fun q => h₂ _ _) hA
  rw [h]
  simp only [nav_eq hv]

end Lim

/-! ### The systems -/

section Step

variable {K r : ℕ} {I S X Ω₀ J : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Ω₀] [Countable J]

/-- The reference Gibbs measure with the prior on `X`. -/
def GX (r : ℕ) (π₀ : Measure S) (πX : Measure X) (h₀ : Ω₀ → S → ℝ) (φ₀ : S → ℕ → I → ℝ) (ω : Ω₀ × TX I) : Measure ((Leaf r × S) × X) :=
  (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2).prod πX

/-- The exponent of the true system. -/
def Wt' {C : Type} (v : X → (Fin K → ℝ) → ℝ) (θ : C × X → ℝ) (φ : C × X → Fin K → J →₀ ℝ) (y : J → ℝ) (s : C × X) : ℝ :=
  θ s - v s.2 fun a => lc y (φ s a)

/-- A test function of two replicas. -/
def tst {C : Type} (Ψ₁ Ψ₂ : X → (Fin K → ℝ) → ℝ) (A : C → C → ℝ) (φ : C × X → Fin K → J →₀ ℝ) (y : J → ℝ) (s s' : C × X) : ℝ :=
  A s.1 s'.1 * (Ψ₁ s.2 (fun a => lc y (φ s a)) * Ψ₂ s'.2 fun a => lc y (φ s' a))

variable {π₀ : Measure S} [IsProbabilityMeasure π₀] {πX : Measure X} [IsProbabilityMeasure πX] {h₀ : Ω₀ → S → ℝ}
  (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]

include hh₀ in
lemma meas_GSx : Measurable fun ω : Ω₀ × TX I => GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2 := by
  have m1 : Measurable fun x : Ω₀ × TX I => treeMeas r x.2.1 π₀ := (measurable_treeMeas _).comp measurable_snd.fst
  exact GI.measurable_tilted m1 fun c => ((hh₀ c.2).comp measurable_fst).add ((meas_YL φ₀ c).comp measurable_snd)

/-- The kernel of the reference system. -/
def κX (π₀ : Measure S) [IsProbabilityMeasure π₀] (πX : Measure X) (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) (c0 : Leaf r × S) :
    Kernel (Ω₀ × TX I) ((Leaf r × S) × X) := prK _ (meas_GSx (r := r) (π₀ := π₀) hh₀ φ₀) c0 ×ₖ Kernel.const _ πX

instance (c0 : Leaf r × S) : IsMarkovKernel (κX (r := r) π₀ πX hh₀ φ₀ c0) := by unfold κX; infer_instance

include hh₀ in
lemma GSx_prob (hr : 1 ≤ r) : ∀ᵐ ω ∂Q₀.prod (treeLaw (Pg I)), IsProbabilityMeasure (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) := by
  have mG := meas_GSx (r := r) (π₀ := π₀) hh₀ φ₀
  have ms : MeasurableSet {ω : Ω₀ × TX I | IsProbabilityMeasure (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2)} := by
    have : {ω : Ω₀ × TX I | IsProbabilityMeasure (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2)} = {ω | GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2 Set.univ = 1} := by
      ext ω; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [this]; exact ((Measure.measurable_coe MeasurableSet.univ).comp mG) (measurableSet_singleton 1)
  exact (Measure.ae_prod_iff_ae_ae ms).2 (Eventually.of_forall fun x => GS_prob hr (h₀ x) φ₀)

lemma κX_eq (c0 : Leaf r × S) {ω : Ω₀ × TX I} (h : IsProbabilityMeasure (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2)) :
    κX (r := r) π₀ πX hh₀ φ₀ c0 ω = GX r π₀ πX h₀ φ₀ ω := by
  unfold κX GX
  rw [Kernel.prod_apply, Kernel.const_apply, prK_eq (meas_GSx hh₀ φ₀) c0 h]

/-- Splitting the disorder: the fresh marks of the limit are marks on the tree. -/
lemma split_marks {F : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ) → ℝ}
    (hi : Integrable (fun q : (Ω₀ × TX I) × (List ℕ × Fin K → ℝ) => F (q.1, mk1 q.2)) ((Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K))))
    (hF : AEStronglyMeasurable F ((Q₀.prod (treeLaw (Pg I))).prod (markLaw (gK K)))) :
    ∫ q, F (q.1, mk1 q.2) ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)) =
      ∫ x, ∫ q, F ((x, q.1), q.2) ∂(treeLaw (Pg I)).prod (markLaw (gK K)) ∂Q₀ := by
  have hp : ∀ l, IsProbabilityMeasure (gK K l) := (expMom_Pg (I := Fin K)).prob
  have := markLaw_prob' (P := gK K)
  have h1 : MeasurePreserving (fun q : (Ω₀ × TX I) × (List ℕ × Fin K → ℝ) => (q.1, mk1 q.2)) ((Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)))
      ((Q₀.prod (treeLaw (Pg I))).prod (markLaw (gK K))) := (MeasurePreserving.id _).prod mk1_mp
  have h2 := (measurePreserving_prodAssoc Q₀ (treeLaw (Pg I)) (markLaw (gK K))).symm MeasurableEquiv.prodAssoc
  have i1 : Integrable F ((Q₀.prod (treeLaw (Pg I))).prod (markLaw (gK K))) := (h1.integrable_comp hF).1 hi
  have i2 := (h2.integrable_comp hF).2 i1
  rw [mp_int h1 hF, ← mp_int h2 hF]
  exact integral_prod _ i2

lemma XX_fst {C N : Type} [MeasurableSpace C] [MeasurableSpace N] (κ : Measure C) [IsProbabilityMeasure κ] (κN : Measure N) [IsProbabilityMeasure κN]
    (W : C → ℝ) : XX (κ.prod κN) (fun p => W p.1) = XX κ W := by
  unfold XX
  have := integral_fun_fst (μ := κ) (ν := κN) (f := fun a => exp (W a))
  simpa using this

lemma RA_fst {C N : Type} [MeasurableSpace C] [MeasurableSpace N] (κ : Measure C) [IsProbabilityMeasure κ] (κN : Measure N) [IsProbabilityMeasure κN]
    (W : C → ℝ) (A : C → C → ℝ) : RA (κ.prod κN) (fun p => W p.1) (fun p p' => A p.1 p'.1) = RA κ W A := by
  unfold RA
  rw [XX_fst]
  congr 1
  have h : ∀ x : C, ∫ y : C × N, A x y.1 * (exp (W x) * exp (W y.1)) ∂κ.prod κN = ∫ y, A x y * (exp (W x) * exp (W y)) ∂κ := fun x => by
    have := integral_fun_fst (μ := κ) (ν := κN) (f := fun y => A x y * (exp (W x) * exp (W y)))
    simpa using this
  simp only [h]
  have := integral_fun_fst (μ := κ) (ν := κN) (f := fun x => ∫ y, A x y * (exp (W x) * exp (W y)) ∂κ)
  simpa using this

lemma lc_abs_two {J : Type} (f g : J →₀ ℝ) {V : ℝ} (hf : lc f f ≤ V) (hg : lc g g ≤ V) : |lc f g| ≤ V := by
  have hV := (lc_self_nonneg f).trans hf
  have h := lc_abs_le (a := f) (b := g) (Real.sqrt_nonneg V) (Real.sqrt_nonneg V) (by rwa [Real.sq_sqrt hV]) (by rwa [Real.sq_sqrt hV])
  rwa [Real.mul_self_sqrt hV] at h

/-- The value of the limit system. -/
def FV (r : ℕ) {K : ℕ} {X : Type} [MeasurableSpace X] (πX : Measure X) (v : X → (Fin K → ℝ) → ℝ) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K) : ℝ :=
  casc (r := r) (gK K) (lfE πX (Hb v f b bd))

/-- Its level averages. -/
def FL (r : ℕ) {K : ℕ} {X : Type} [MeasurableSpace X] (πX : Measure X) (v : X → (Fin K → ℝ) → ℝ) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K)
    (Ψ₁ Ψ₂ : X → (Fin K → ℝ) → ℝ) (l : ℕ) : ℝ :=
  lev (r := r) (gK K) πX (Hb v f b bd) l fun x y => nav (r := r) v b bd Ψ₁ x * nav (r := r) v b bd Ψ₂ y

end Step

/-! ### The value of the limit system -/

/-- Averages are bounded, whatever the exponent. -/
lemma RA_le_one {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] (ν : Measure A) [IsFiniteMeasure ν] (W : A → ℝ) {φ : A → A → ℝ}
    (h : ∀ x y, |φ x y| ≤ 1) : |RA ν W φ| ≤ 1 := by
  rw [RA_tilted]; exact avg_le zero_le_one fun c => avg_le zero_le_one fun c' => h _ _

section Value

variable {K r : ℕ} {I S X Ω₀ : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace Ω₀] {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ} (hv : VOK v cL V0)
  {π₀ : Measure S} [IsProbabilityMeasure π₀] {πX : Measure X} [IsProbabilityMeasure πX] {h₀ : Ω₀ → S → ℝ}
  (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] (hr : 1 ≤ r) (f : X → ℝ)
  (b : ℕ → KM K) (bd : KM K)

include hv in
lemma meas_Wb : Measurable (Function.uncurry fun (q : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ)) (c : (Leaf r × S) × X) => Wb (Hb (r := r) v f b bd) q.2 c) := by
  refine measurable_from_prod_countable_left fun c => ?_
  have h3 : Measurable fun ω : Branch (Fin K → ℝ) r => Hb v f b bd ω c.2 :=
    (TinExt.lip_leaf (hv.lip c.2) zero_le_one bd b (r := r)).continuous.measurable.const_add (f c.2)
  have h2 : Measurable fun q : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ) => br (r := r) q.2 c.1.1 := (measurable_br c.1.1).comp measurable_snd
  exact h3.comp h2

/-- The kernel, with the fresh marks as parameters. -/
def κ1 (π₀ : Measure S) [IsProbabilityMeasure π₀] (πX : Measure X) (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) (c0 : Leaf r × S) :
    Kernel ((Ω₀ × TX I) × (List ℕ → Fin K → ℝ)) ((Leaf r × S) × X) := (κX (r := r) π₀ πX hh₀ φ₀ c0).comap Prod.fst measurable_fst

instance (c0 : Leaf r × S) : IsMarkovKernel (κ1 (r := r) (K := K) π₀ πX hh₀ φ₀ c0) := by unfold κ1; infer_instance

lemma κ1_apply (c0 : Leaf r × S) (q : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ)) : κ1 (r := r) π₀ πX hh₀ φ₀ c0 q = κX (r := r) π₀ πX hh₀ φ₀ c0 q.1 := by
  unfold κ1; rw [Kernel.comap_apply]

include hr in
lemma κ1_ae (c0 : Leaf r × S) (x : Ω₀) : ∀ᵐ q ∂(treeLaw (Pg I)).prod (markLaw (gK K)),
    κ1 (r := r) π₀ πX hh₀ φ₀ c0 ((x, q.1), q.2) = (GS (r := r) π₀ (h₀ x) φ₀ q.1).prod πX := by
  have hp : ∀ l, IsProbabilityMeasure (gK K l) := (expMom_Pg (I := Fin K)).prob
  have := markLaw_prob' (P := gK K)
  filter_upwards [(measurePreserving_fst (μ := treeLaw (Pg I)) (ν := markLaw (gK K))).quasiMeasurePreserving.ae (GS_prob (r := r) (π₀ := π₀) hr (h₀ x) φ₀)] with q hq
  rw [κ1_apply]
  exact κX_eq hh₀ φ₀ c0 (ω := (x, q.1)) hq

include hv hh₀ hr

lemma lim_log (hi : Integrable (fun q : (Ω₀ × TX I) × (List ℕ × Fin K → ℝ) => log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wb (Hb (r := r) v f b bd) (mk1 q.2))))
      ((Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)))) :
    ∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wb (Hb (r := r) v f b bd) (mk1 q.2))) ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)) =
      FV r πX v f b bd := by
  have hne : Nonempty S := nonempty_of_isProbabilityMeasure π₀
  set c0 : Leaf r × S := (fun _ => 0, hne.some)
  obtain ⟨K₂, C₂, hb⟩ := Hb_HOK (r := r) hv f b bd
  set F : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ) → ℝ := fun q => log (XX (κ1 (r := r) π₀ πX hh₀ φ₀ c0 q) (Wb (Hb (r := r) v f b bd) q.2)) with hF
  have mF : Measurable F := (sm_XX (κ1 (r := r) π₀ πX hh₀ φ₀ c0) (meas_Wb hv f b bd)).measurable.log
  have e1 : ∀ᵐ q ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)), log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wb (Hb (r := r) v f b bd) (mk1 q.2))) =
      F (q.1, mk1 q.2) := by
    filter_upwards [(measurePreserving_fst (μ := Q₀.prod (treeLaw (Pg I))) (ν := gInf (List ℕ × Fin K))).quasiMeasurePreserving.ae
      (GSx_prob (r := r) (π₀ := π₀) hh₀ φ₀ hr)] with q hq
    simp only [hF]; rw [κ1_apply, κX_eq hh₀ φ₀ c0 hq]
  rw [integral_congr_ae e1]
  refine (split_marks (F := F) (hi.congr e1) mF.aestronglyMeasurable).trans ?_
  have e2 : ∀ x, ∫ q, F ((x, q.1), q.2) ∂(treeLaw (Pg I)).prod (markLaw (gK K)) = FV r πX v f b bd := fun x => by
    rw [FV, ← eval_log (expMom_Pg (I := Fin K)) hb hr (π₀ := π₀) (πX := πX) (h₀ x) φ₀]
    refine integral_congr_ae ?_
    filter_upwards [κ1_ae (K := K) (π₀ := π₀) (πX := πX) hh₀ φ₀ hr c0 x] with q hq
    simp only [hF]; rw [hq]
  simp only [e2]; simp

variable {Ψ₁ Ψ₂ : X → (Fin K → ℝ) → ℝ} (hΨ₁ : ∀ x, Continuous (Ψ₁ x)) (hΨ₂ : ∀ x, Continuous (Ψ₂ x)) (h₁ : ∀ x h, |Ψ₁ x h| ≤ 1)
  (h₂ : ∀ x h, |Ψ₂ x h| ≤ 1)
include hΨ₁ hΨ₂ h₁ h₂

omit hh₀ in
lemma FL_abs {l : ℕ} (hl : l ≤ r) : |FL r πX v f b bd Ψ₁ Ψ₂ l| ≤ 1 := by
  obtain ⟨K₂, C₂, hb⟩ := Hb_HOK (r := r) hv f b bd
  have hF := OB.pair (nav_OB (r := r) hv b bd hΨ₁ h₁) (nav_OB (r := r) hv b bd hΨ₂ h₂)
  rw [one_mul] at hF
  have hP := expMom_Pg (I := Fin K)
  have b1 := hb.lev_mono hP (NeZero.ne πX) hl hF (PB.const 1) fun x y => (le_abs_self _).trans (hF.bd x y)
  have b2 := hb.lev_mono hP (NeZero.ne πX) hl (PB.const (-1)) hF fun x y => (abs_le.1 (hF.bd x y)).1
  rw [hb.lev_const hP (NeZero.ne πX) hl] at b1 b2
  exact abs_le.2 ⟨b2, b1⟩

lemma lim_avg {A : Ω₀ → ℕ → S → S → ℝ} (mA : ∀ l s s', Measurable fun x => A x l s s') (bA : ∀ x l s s', |A x l s s'| ≤ 1) :
    ∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wb (Hb (r := r) v f b bd) (mk1 q.2)) (fun c c' => A q.1.1 (meet c.1.1 c'.1.1) c.1.2 c'.1.2 *
        (nav (r := r) v b bd Ψ₁ (br (mk1 q.2) c.1.1, c.2) * nav (r := r) v b bd Ψ₂ (br (mk1 q.2) c'.1.1, c'.2)))
          ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)) =
      ∫ ω, ∫ c, ∫ c', A ω.1 (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1) ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2
          ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2 ∂Q₀.prod (treeLaw (Pg I)) := by
  have hne : Nonempty S := nonempty_of_isProbabilityMeasure π₀
  set c0 : Leaf r × S := (fun _ => 0, hne.some)
  obtain ⟨K₂, C₂, hb⟩ := Hb_HOK (r := r) hv f b bd
  have O1 := nav_OB (r := r) hv b bd hΨ₁ h₁
  have O2 := nav_OB (r := r) hv b bd hΨ₂ h₂
  have hF2 := OB.pair O1 O2
  set F2 : Branch (Fin K → ℝ) r × X → Branch (Fin K → ℝ) r × X → ℝ := fun x y => nav (r := r) v b bd Ψ₁ x * nav (r := r) v b bd Ψ₂ y with hF2d
  have bF2 : ∀ x y, |F2 x y| ≤ 1 := fun x y => by simpa using hF2.bd x y
  -- the function of the disorder and of the marks
  set T : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ) → (Leaf r × S) × X → (Leaf r × S) × X → ℝ := fun q c c' =>
    A q.1.1 (meet c.1.1 c'.1.1) c.1.2 c'.1.2 * F2 (br q.2 c.1.1, c.2) (br q.2 c'.1.1, c'.2) with hT
  have bT : ∀ q c c', |T q c c'| ≤ 1 := fun q c c' => by
    simp only [hT]; rw [abs_mul]; exact mul_le_one₀ (bA _ _ _ _) (abs_nonneg _) (bF2 _ _)
  have mT : Measurable fun q : ((Ω₀ × TX I) × (List ℕ → Fin K → ℝ)) × ((Leaf r × S) × X) × ((Leaf r × S) × X) => T q.1 q.2.1 q.2.2 := by
    refine measurable_from_prod_countable_left fun c => ?_
    have a1 : Measurable fun q : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ) => A q.1.1 (meet c.1.1.1 c.2.1.1) c.1.1.2 c.2.1.2 :=
      (mA _ _ _).comp measurable_fst.fst
    have a2 : ∀ c : (Leaf r × S) × X, Measurable fun q : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ) => (br (r := r) q.2 c.1.1, c.2) := fun c =>
      ((measurable_br c.1.1).comp measurable_snd).prodMk measurable_const
    exact a1.mul ((O1.1.comp (a2 c.1)).mul (O2.1.comp (a2 c.2)))
  set F : (Ω₀ × TX I) × (List ℕ → Fin K → ℝ) → ℝ := fun q => RA (κ1 (r := r) π₀ πX hh₀ φ₀ c0 q) (Wb (Hb (r := r) v f b bd) q.2) (T q) with hF
  have mF : Measurable F := sm_RA (κ1 (r := r) π₀ πX hh₀ φ₀ c0) (meas_Wb hv f b bd) mT
  have hP := expMom_Pg (I := Fin K)
  have hp : ∀ l, IsProbabilityMeasure (gK K l) := hP.prob
  have := markLaw_prob' (P := gK K)
  have bF : ∀ᵐ q ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)), |F (q.1, mk1 q.2)| ≤ 1 := Eventually.of_forall fun q => by
    simp only [hF]; exact RA_le_one _ _ (bT _)
  have hi : Integrable (fun q : (Ω₀ × TX I) × (List ℕ × Fin K → ℝ) => F (q.1, mk1 q.2)) ((Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K))) := by
    have hm : Measurable fun q : (Ω₀ × TX I) × (List ℕ × Fin K → ℝ) => (q.1, mk1 q.2) :=
      ((MeasurePreserving.id (Q₀.prod (treeLaw (Pg I)))).prod (mk1_mp (I := Fin K))).measurable
    exact (integrable_const (1 : ℝ)).mono' (mF.comp hm).aestronglyMeasurable bF
  have e1 : ∀ᵐ q ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf (List ℕ × Fin K)), RA (GX r π₀ πX h₀ φ₀ q.1) (Wb (Hb (r := r) v f b bd) (mk1 q.2)) (T (q.1, mk1 q.2)) =
      F (q.1, mk1 q.2) := by
    filter_upwards [(measurePreserving_fst (μ := Q₀.prod (treeLaw (Pg I))) (ν := gInf (List ℕ × Fin K))).quasiMeasurePreserving.ae
      (GSx_prob (r := r) (π₀ := π₀) hh₀ φ₀ hr)] with q hq
    simp only [hF]; rw [κ1_apply, κX_eq hh₀ φ₀ c0 hq]
  refine (integral_congr_ae e1).trans ?_
  refine (split_marks (F := F) hi mF.aestronglyMeasurable).trans ?_
  have e2 : ∀ x, ∫ q, F ((x, q.1), q.2) ∂(treeLaw (Pg I)).prod (markLaw (gK K)) =
      ∫ t, ∫ c, ∫ c', A x (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1) ∂GS (r := r) π₀ (h₀ x) φ₀ t ∂GS (r := r) π₀ (h₀ x) φ₀ t
        ∂treeLaw (Pg I) := fun x => by
    refine Eq.trans ?_ (eval_avg hP hb hr (π₀ := π₀) (πX := πX) (h₀ x) φ₀ (bA x) hF2)
    refine integral_congr_ae ?_
    filter_upwards [κ1_ae (K := K) (π₀ := π₀) (πX := πX) hh₀ φ₀ hr c0 x] with q hq
    simp only [hF]; rw [hq]
  simp only [e2]
  -- the right side
  have mG := meas_GSx (r := r) (π₀ := π₀) hh₀ φ₀
  have bv : ∀ x (c c' : Leaf r × S), |A x (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1)| ≤ 1 := fun x c c' => by
    rw [abs_mul]; exact mul_le_one₀ (bA _ _ _ _) (abs_nonneg _) (FL_abs hv hr f b bd hΨ₁ hΨ₂ h₁ h₂ (meet_le _ _))
  have m1 : ∀ c : Leaf r × S, Measurable fun ω : Ω₀ × TX I => ∫ c', A ω.1 (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1)
      ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2 := fun c =>
    meas_avg mG (F := fun ω c' => A ω.1 (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1)) fun c' =>
      ((mA _ _ _).comp measurable_fst).mul_const _
  have m2 := meas_avg mG (F := fun ω c => ∫ c', A ω.1 (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1)
      ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) m1
  exact (integral_prod _ ((integrable_const (1 : ℝ)).mono' m2.aestronglyMeasurable (Eventually.of_forall fun ω =>
    avg_le zero_le_one fun c => avg_le zero_le_one fun c' => bv _ _ _))).symm

end Value

section Main

variable {K : ℕ} {X : Type} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ}
  (hv : VOK v cL V0) {Ψ₁ Ψ₂ : X → (Fin K → ℝ) → ℝ} (hΨ₁ : ∀ x, Continuous (Ψ₁ x)) (hΨ₂ : ∀ x, Continuous (Ψ₂ x)) (h₁ : ∀ x h, |Ψ₁ x h| ≤ 1)
  (h₂ : ∀ x h, |Ψ₂ x h| ≤ 1)

/-- The hypotheses on a true system. -/
structure TrueOK {r : ℕ} {I S X Ω₀ J : Type} [Fintype I] [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω₀] {K : ℕ} (cL : NNReal) (V0 : ℝ)
    (Q₀ : Measure Ω₀) (θ : Ω₀ × TX I → (Leaf r × S) × X → ℝ) (φ : Ω₀ × TX I → (Leaf r × S) × X → Fin K → J →₀ ℝ) (Θ V : Ω₀ × TX I → ℝ) (C : ℝ) : Prop where
  mθ : ∀ s, Measurable fun ω => θ ω s
  mφ : ∀ s a, Measurable fun q : (Ω₀ × TX I) × (J → ℝ) => lc q.2 (φ q.1 s a)
  bΘ : ∀ ω s, |θ ω s| ≤ Θ ω
  bV : ∀ ω s a, lc (φ ω s a) (φ ω s a) ≤ V ω
  int : Integrable (fun ω => cE K cL V0 (Θ ω) (V ω)) (Q₀.prod (treeLaw (Pg I)))
  bC : ∫ ω, cE K cL V0 (Θ ω) (V ω) ∂Q₀.prod (treeLaw (Pg I)) ≤ C

/-- The hypotheses on the limit. -/
structure LimOK (r : ℕ) {K : ℕ} {X : Type} (R : ℝ) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K) : Prop where
  f : ∀ x, |f x| ≤ R
  mono : MonoT r b
  psd : (bd - b r).PosSemidef
  b : ∀ l ≤ r, ∀ i j, |b l i j| ≤ R
  bd : ∀ i j, |bd i j| ≤ R

include hv hΨ₁ hΨ₂ h₁ h₂

set_option maxHeartbeats 1000000 in
/-- **One step.** The fresh field is replaced by a cascade field with covariances `b_J` and `bd`, and the result is evaluated. -/
theorem step (C R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {I S Ω₀ J : Type} [Fintype I] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω₀] [Countable J] {r : ℕ} (hr : 1 ≤ r) {π₀ : Measure S} [IsProbabilityMeasure π₀]
    {πX : Measure X} [IsProbabilityMeasure πX] {h₀ : Ω₀ → S → ℝ} (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) {Q₀ : Measure Ω₀}
    [IsProbabilityMeasure Q₀] {θ : Ω₀ × TX I → (Leaf r × S) × X → ℝ} {φ : Ω₀ × TX I → (Leaf r × S) × X → Fin K → J →₀ ℝ} {Θ V : Ω₀ × TX I → ℝ}
    (hT : TrueOK cL V0 Q₀ θ φ Θ V C) {f : X → ℝ} {b : ℕ → KM K} {bd : KM K} (hL : LimOK r R f b bd) {Dt : ℝ}
    (hDi : Integrable (fun ω => Dst (GX r π₀ πX h₀ φ₀ ω) (θ ω) (φ ω) f b bd) (Q₀.prod (treeLaw (Pg I))))
    (hD : ∫ ω, Dst (GX r π₀ πX h₀ φ₀ ω) (θ ω) (φ ω) f b bd ∂Q₀.prod (treeLaw (Pg I)) ≤ Dt),
    Integrable (fun q => log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (φ q.1) q.2))) ((Q₀.prod (treeLaw (Pg I))).prod (gInf J)) ∧
    |∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (φ q.1) q.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf J) - FV r πX v f b bd| ≤ ε + K₀ * Dt ∧
    ∀ A : Ω₀ → ℕ → S → S → ℝ, (∀ l s s', Measurable fun x => A x l s s') → (∀ x l s s', |A x l s s'| ≤ 1) →
      |∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (φ q.1) q.2) (tst Ψ₁ Ψ₂ (fun c c' => A q.1.1 (meet c.1 c'.1) c.2 c'.2) (φ q.1) q.2)
          ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf J) -
        ∫ ω, ∫ c, ∫ c', A ω.1 (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1) ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2
          ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2 ∂Q₀.prod (treeLaw (Pg I))| ≤ ε + K₀ * Dt := by
  obtain ⟨K₀, hK₀, key⟩ := core (E' := Unit) (𝒲 := 𝒲v v) hv.cont (Ψ := fun x x' h h' => Ψ₁ x h * Ψ₂ x' h')
    (fun x x' => ((hΨ₁ x).comp continuous_fst).mul ((hΨ₂ x').comp continuous_snd))
    (fun x x' h h' => by rw [abs_mul]; exact mul_le_one₀ (h₁ _ _) (abs_nonneg _) (h₂ _ _)) (max C (cE K cL V0 R R)) (max R 0) hε
  refine ⟨K₀, hK₀, ?_⟩
  intro I S Ω₀ J _ _ _ _ _ _ r hr π₀ _ πX _ h₀ hh₀ φ₀ Q₀ _ θ φ Θ V hT f b bd hL Dt hDi hD
  have hne : Nonempty S := nonempty_of_isProbabilityMeasure π₀
  set c0 : Leaf r × S := (fun _ => 0, hne.some)
  set P := Q₀.prod (treeLaw (Pg I))
  set κ0 := κX (r := r) π₀ πX hh₀ φ₀ c0
  have hae : ∀ᵐ ω ∂P, κ0 ω = GX r π₀ πX h₀ φ₀ ω ∧ IsProbabilityMeasure (GX r π₀ πX h₀ φ₀ ω) := by
    filter_upwards [GSx_prob (r := r) (π₀ := π₀) (Q₀ := Q₀) hh₀ φ₀ hr] with ω hω
    exact ⟨κX_eq hh₀ φ₀ c0 hω, by unfold GX; infer_instance⟩
  -- the two systems
  have hs := lcSys (J := Unit) hv (P := P) (κ0 := κ0) (xx := Prod.snd) hT.mθ (ψ := fun _ _ _ => 0) hT.mφ (fun s a => by simp) hT.bΘ
    (fun ω s a => by simpa using hT.bV ω s a) hT.int (hT.bC.trans (le_max_left C (cE K cL V0 R R)))
  have hcov : ∀ s : (Leaf r × S) × X, ∀ d d', lc (cφ b s.1.1 d) (cφ b s.1.1 d') + lc (cψ (bd - b r) d) (cψ (bd - b r) d') = bd d d' := fun s d d' => by
    rw [cov_cφ hL.mono, cov_cψ hL.psd, meet_self', Matrix.sub_apply]; ring
  have hs' := lcSys (J := Fin K) hv (P := P) (κ0 := κ0) (xx := Prod.snd) (θ := fun _ s => f s.2) (fun s => measurable_const)
    (φ := fun _ s => cφ b s.1.1) (ψ := fun _ _ => cψ (bd - b r)) (fun s a => (measurable_lc _).comp measurable_snd)
    (fun s a => (measurable_lc _).comp measurable_snd) (Θ := fun _ => R) (V := fun _ => R) (fun ω s => hL.f s.2)
    (fun ω s a => by rw [hcov]; exact (le_abs_self _).trans (hL.bd a a)) (integrable_const _)
    (C := max C (cE K cL V0 R R)) (by simp)
  have hcov2 : ∀ (γ : Leaf r) d d', b (meet γ γ) d d' + lc (cψ (bd - b r) d) (cψ (bd - b r) d') = bd d d' := fun γ d d' => by
    rw [cov_cψ hL.psd, meet_self', Matrix.sub_apply]; ring
  have eD : ∀ ω, dsys (κ0 ω) (fun s s' => Matrix.of fun d d' => lc (φ ω s d) (φ ω s' d')) (fun s s' => Matrix.of fun d d' => lc (cφ b s.1.1 d) (cφ b s'.1.1 d'))
      (fun s => Matrix.of fun d d' => lc (φ ω s d) (φ ω s d') + lc ((fun _ => 0 : Fin K → Unit →₀ ℝ) d) ((fun _ => 0 : Fin K → Unit →₀ ℝ) d'))
      (fun s => Matrix.of fun d d' => lc (cφ b s.1.1 d) (cφ b s.1.1 d') + lc (cψ (bd - b r) d) (cψ (bd - b r) d'))
      (fun s (_ : Unit) => θ ω s) (fun s _ => f s.2) = Dst (κ0 ω) (θ ω) (φ ω) f b bd := fun ω => by
    unfold dsys Dst Cav.eD
    simp only [Matrix.of_apply, cov_cφ hL.mono, hcov2, map_zero, add_zero, Finset.univ_unique, Finset.sum_singleton]
  have hD' : ∀ᵐ ω ∂P, Dst (GX r π₀ πX h₀ φ₀ ω) (θ ω) (φ ω) f b bd = Dst (κ0 ω) (θ ω) (φ ω) f b bd := by
    filter_upwards [hae] with ω hω; rw [hω.1]
  have key2 := key P κ0 (gInf Unit) (gInf J) (gInf (Fin K)) (gInf (List ℕ × Fin K)) Prod.snd hs hs' (fun ω s e => (hL.f _).trans (le_max_left _ _))
    (fun ω s s' a a' => by
      rw [Matrix.of_apply, cov_cφ hL.mono]; exact (hL.b _ (meet_le _ _) _ _).trans (le_max_left _ _))
    (fun ω s a a' => by rw [Matrix.of_apply, hcov]; exact (hL.bd _ _).trans (le_max_left _ _))
    (fun ω => ⟨max (Θ ω) (V ω), fun s e => (hT.bΘ ω s).trans (le_max_left _ _), fun s s' a a' => by
      rw [Matrix.of_apply]; exact (lc_abs_two _ _ (hT.bV ω s a) (hT.bV ω s' a')).trans (le_max_right _ _), fun s a a' => by
      rw [Matrix.of_apply]; simp only [map_zero, add_zero]
      exact (lc_abs_two _ _ (hT.bV ω s a) (hT.bV ω s a')).trans (le_max_right _ _)⟩)
    (by simp only [eD]; exact hDi.congr hD')
  simp only [eD] at key2
  rw [← integral_congr_ae hD'] at key2
  have hmono : ε + K₀ * ∫ ω, Dst (GX r π₀ πX h₀ φ₀ ω) (θ ω) (φ ω) f b bd ∂P ≤ ε + K₀ * Dt := by
    have := mul_le_mul_of_nonneg_left hD hK₀; linarith
  -- the true system
  have haeT : ∀ᵐ q ∂P.prod (gInf J), κ0 q.1 = GX r π₀ πX h₀ φ₀ q.1 ∧ IsProbabilityMeasure (GX r π₀ πX h₀ φ₀ q.1) :=
    (measurePreserving_fst (μ := P) (ν := gInf J)).quasiMeasurePreserving.ae hae
  have eT : ∀ q, WW (𝒲v v) (fun ω s (_ : Unit) => θ ω s) Prod.snd (hv' φ fun _ _ _ => (0 : Unit →₀ ℝ)) q =
      fun p => Wt' v (θ q.1) (φ q.1) q.2 p.1 := fun q => by
    funext p
    have h5 : hv' φ (fun _ _ _ => (0 : Unit →₀ ℝ)) q.1 p.1 p.2 q.2 = fun a => lc q.2 (φ q.1 p.1 a) := funext fun a => by simp [hv']
    simp only [WW, 𝒲v, Wt', h5]
  have T0 : ∀ᵐ q ∂P.prod (gInf J), log (XX (KK κ0 (gInf Unit) q) (WW (𝒲v v) (fun ω s (_ : Unit) => θ ω s) Prod.snd (hv' φ fun _ _ _ => (0 : Unit →₀ ℝ)) q)) =
      log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (φ q.1) q.2)) := by
    filter_upwards [haeT] with q hq
    have := hq.2
    rw [KK_apply, hq.1, eT, XX_fst]
  have T1 := integral_congr_ae T0
  -- the limit system
  have haeL : ∀ᵐ q ∂P.prod (gInf (List ℕ × Fin K)), κ0 q.1 = GX r π₀ πX h₀ φ₀ q.1 ∧ IsProbabilityMeasure (GX r π₀ πX h₀ φ₀ q.1) ∧
      Integrable (fun p => exp (Wl r S v f b bd q.2 p)) ((GX r π₀ πX h₀ φ₀ q.1).prod (gInf (Fin K))) := by
    have h3 := hs'.eb.ae
    filter_upwards [(measurePreserving_fst (μ := P) (ν := gInf (List ℕ × Fin K))).quasiMeasurePreserving.ae hae, h3] with q hq h4
    have := hq.2
    refine ⟨hq.1, hq.2, ?_⟩
    rw [KK_apply, hq.1] at h4
    exact int_exp _ (Wl_meas hv f b bd q.2) h4
  have eL : ∀ q : (Ω₀ × TX I) × (List ℕ × Fin K → ℝ), WW (𝒲v v) (fun _ s (_ : Unit) => f s.2) Prod.snd (hv' (fun _ s => cφ b s.1.1) fun _ _ => cψ (bd - b r)) q =
      Wl r S v f b bd q.2 := fun q => rfl
  have e3 : ∀ᵐ q ∂P.prod (gInf (List ℕ × Fin K)), log (XX (KK κ0 (gInf (Fin K)) q) (WW (𝒲v v) (fun _ s (_ : Unit) => f s.2) Prod.snd
      (hv' (fun _ s => cφ b s.1.1) fun _ _ => cψ (bd - b r)) q)) = log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wb (Hb (r := r) v f b bd) (mk1 q.2))) := by
    filter_upwards [haeL] with q hq
    have := hq.2.1
    rw [KK_apply, hq.1, eL, lim_noise hv f b bd _ q.2 hq.2.2]
  have L1 := (integral_congr_ae e3).trans (lim_log hv hh₀ φ₀ hr f b bd (hs'.eb.log_int.congr e3))
  rw [T1, L1] at key2
  refine ⟨hs.eb.log_int.congr T0, key2.1.trans hmono, fun A mA bA => ?_⟩
  have k := key2.2 (fun ω s s' => A ω.1 (meet s.1.1 s'.1.1) s.1.2 s'.1.2) (fun s s' => (mA _ _ _).comp measurable_fst) fun ω s s' => bA _ _ _ _
  have T2 : ∫ q, RA (KK κ0 (gInf Unit) q) (WW (𝒲v v) (fun ω s (_ : Unit) => θ ω s) Prod.snd (hv' φ fun _ _ _ => (0 : Unit →₀ ℝ)) q)
      (phA (fun x x' h h' => Ψ₁ x h * Ψ₂ x' h') Prod.snd (hv' φ fun _ _ _ => (0 : Unit →₀ ℝ)) (fun ω s s' => A ω.1 (meet s.1.1 s'.1.1) s.1.2 s'.1.2) q)
        ∂P.prod (gInf J) =
      ∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (φ q.1) q.2) (tst Ψ₁ Ψ₂ (fun c c' => A q.1.1 (meet c.1 c'.1) c.2 c'.2) (φ q.1) q.2) ∂P.prod (gInf J) := by
    refine integral_congr_ae ?_
    filter_upwards [haeT] with q hq
    have := hq.2
    have h5 : ∀ p : ((Leaf r × S) × X) × (Unit → ℝ), hv' φ (fun _ _ _ => (0 : Unit →₀ ℝ)) q.1 p.1 p.2 q.2 = fun a => lc q.2 (φ q.1 p.1 a) := fun p =>
      funext fun a => by simp [hv']
    have h6 : phA (fun x x' h h' => Ψ₁ x h * Ψ₂ x' h') Prod.snd (hv' φ fun _ _ _ => (0 : Unit →₀ ℝ)) (fun ω s s' => A ω.1 (meet s.1.1 s'.1.1) s.1.2 s'.1.2) q =
        fun p p' => tst Ψ₁ Ψ₂ (fun c c' => A q.1.1 (meet c.1 c'.1) c.2 c'.2) (φ q.1) q.2 p.1 p'.1 := by
      funext p p'; simp only [phA, tst, h5]
    rw [KK_apply, hq.1, eT, h6]
    exact RA_fst _ _ _ _
  have L2 : ∫ q, RA (KK κ0 (gInf (Fin K)) q) (WW (𝒲v v) (fun _ s (_ : Unit) => f s.2) Prod.snd (hv' (fun _ s => cφ b s.1.1) fun _ _ => cψ (bd - b r)) q)
      (phA (fun x x' h h' => Ψ₁ x h * Ψ₂ x' h') Prod.snd (hv' (fun _ s => cφ b s.1.1) fun _ _ => cψ (bd - b r))
        (fun ω s s' => A ω.1 (meet s.1.1 s'.1.1) s.1.2 s'.1.2) q) ∂P.prod (gInf (List ℕ × Fin K)) =
      ∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wb (Hb (r := r) v f b bd) (mk1 q.2)) (fun c c' => A q.1.1 (meet c.1.1 c'.1.1) c.1.2 c'.1.2 *
        (nav (r := r) v b bd Ψ₁ (br (mk1 q.2) c.1.1, c.2) * nav (r := r) v b bd Ψ₂ (br (mk1 q.2) c'.1.1, c'.2))) ∂P.prod (gInf (List ℕ × Fin K)) := by
    refine integral_congr_ae ?_
    filter_upwards [haeL] with q hq
    have := hq.2.1
    rw [KK_apply, hq.1, eL]
    exact lim_noise_avg hv f b bd hΨ₁ hΨ₂ h₁ h₂ _ q.2 hq.2.2 (A := fun s s' => A q.1.1 (meet s.1.1 s'.1.1) s.1.2 s'.1.2) fun s s' => bA _ _ _ _
  rw [T2, L2, lim_avg hv hh₀ φ₀ hr f b bd hΨ₁ hΨ₂ h₁ h₂ mA bA] at k
  exact k.trans hmono

end Main

/-- The averages of two replicas. -/
def av2 {C : Type} [MeasurableSpace C] (G : Measure C) (F : C → C → ℝ) : ℝ := ∫ c, ∫ c', F c c' ∂G ∂G

/-- The distance for a field that depends on the first component only. -/
def DD {r K : ℕ} {S X J : Type} [MeasurableSpace S] [MeasurableSpace X] (G : Measure (Leaf r × S)) (πX : Measure X) (θ : (Leaf r × S) × X → ℝ)
    (φ : Leaf r × S → Fin K → J →₀ ℝ) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K) : ℝ :=
  av2 G (fun c c' => ∑ d, ∑ d', |lc (φ c d) (φ c' d') - b (meet c.1 c'.1) d d'|) +
    (∫ c, ∑ d, ∑ d', |lc (φ c d) (φ c d') - bd d d'| ∂G + ∫ c, ∫ x, |θ (c, x) - f x| ∂πX ∂G)

section DD

variable {K r : ℕ} {S X J : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X]

lemma Dst_DD {G : Measure (Leaf r × S)} [IsProbabilityMeasure G] {πX : Measure X} [IsProbabilityMeasure πX] {θ : (Leaf r × S) × X → ℝ}
    {φ : Leaf r × S → Fin K → J →₀ ℝ} {f : X → ℝ} {b : ℕ → KM K} {bd : KM K} {Θ V R : ℝ} (hΘ : ∀ s, |θ s| ≤ Θ) (hV : ∀ c a, lc (φ c a) (φ c a) ≤ V)
    (hf : ∀ x, |f x| ≤ R) :
    Dst (G.prod πX) θ (fun s => φ s.1) f b bd = DD G πX θ φ f b bd := by
  unfold Dst DD av2
  have e1 : ∀ F : Leaf r × S → ℝ, ∫ c : (Leaf r × S) × X, F c.1 ∂G.prod πX = ∫ c, F c ∂G := fun F => by
    have := integral_fun_fst (μ := G) (ν := πX) (f := F); simpa using this
  have e2 : ∀ c : (Leaf r × S) × X, ∫ c' : (Leaf r × S) × X, ∑ d, ∑ d', |lc (φ c.1 d) (φ c'.1 d') - b (meet c.1.1 c'.1.1) d d'| ∂G.prod πX =
      ∫ c', ∑ d, ∑ d', |lc (φ c.1 d) (φ c' d') - b (meet c.1.1 c'.1) d d'| ∂G := fun c =>
    e1 fun c' => ∑ d, ∑ d', |lc (φ c.1 d) (φ c' d') - b (meet c.1.1 c'.1) d d'|
  simp only [e2]
  rw [e1 fun c => ∫ c', ∑ d, ∑ d', |lc (φ c d) (φ c' d') - b (meet c.1 c'.1) d d'| ∂G]
  congr 1
  have b1 : ∀ c, |(∑ d, ∑ d', |lc (φ c d) (φ c d') - bd d d'| : ℝ)| ≤ ∑ d, ∑ d', (V + |bd d d'|) := fun c => by
    rw [abs_of_nonneg (by positivity)]
    refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ => ?_
    exact (abs_sub _ _).trans (add_le_add_left (lc_abs_two _ _ (hV c d) (hV c d')) _)
  have i1 : Integrable (fun s : (Leaf r × S) × X => ∑ d, ∑ d', |lc (φ s.1 d) (φ s.1 d') - bd d d'|) (G.prod πX) :=
    (integrable_const _).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun s => b1 s.1)
  have i2 : Integrable (fun s : (Leaf r × S) × X => |θ s - f s.2|) (G.prod πX) :=
    (integrable_const (Θ + R)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hΘ s) (hf _)))
  rw [integral_add i1 i2, e1 fun c => ∑ d, ∑ d', |lc (φ c d) (φ c d') - bd d d'|, integral_prod _ i2]

end DD

section StepC

variable {K : ℕ} {X : Type} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ}
  (hv : VOK v cL V0) {Ψ₁ Ψ₂ : X → (Fin K → ℝ) → ℝ} (hΨ₁ : ∀ x, Continuous (Ψ₁ x)) (hΨ₂ : ∀ x, Continuous (Ψ₂ x)) (h₁ : ∀ x h, |Ψ₁ x h| ≤ 1)
  (h₂ : ∀ x h, |Ψ₂ x h| ≤ 1)

include hv hΨ₁ hΨ₂ h₁ h₂

/-- `step` for a field that depends on the first component only. -/
theorem step_c (C R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {I S Ω₀ J : Type} [Fintype I] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω₀] [Countable J] {r : ℕ} (hr : 1 ≤ r) {π₀ : Measure S} [IsProbabilityMeasure π₀]
    {πX : Measure X} [IsProbabilityMeasure πX] {h₀ : Ω₀ → S → ℝ} (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) {Q₀ : Measure Ω₀}
    [IsProbabilityMeasure Q₀] {θ : Ω₀ × TX I → (Leaf r × S) × X → ℝ} {φ : Ω₀ × TX I → Leaf r × S → Fin K → J →₀ ℝ} {Θ V : Ω₀ × TX I → ℝ}
    (hT : TrueOK cL V0 Q₀ θ (fun ω s => φ ω s.1) Θ V C) (iΘ : Integrable Θ (Q₀.prod (treeLaw (Pg I)))) (iV : Integrable V (Q₀.prod (treeLaw (Pg I))))
    (mc : ∀ c c' a a', Measurable fun ω => lc (φ ω c a) (φ ω c' a'))
    {f : X → ℝ} {b : ℕ → KM K} {bd : KM K} (hL : LimOK r R f b bd) {Dt : ℝ}
    (hD : ∫ ω, DD (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) πX (θ ω) (φ ω) f b bd ∂Q₀.prod (treeLaw (Pg I)) ≤ Dt),
    Integrable (fun q => log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2))) ((Q₀.prod (treeLaw (Pg I))).prod (gInf J)) ∧
    |∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf J) - FV r πX v f b bd| ≤ ε + K₀ * Dt ∧
    ∀ A : Ω₀ → ℕ → S → S → ℝ, (∀ l s s', Measurable fun x => A x l s s') → (∀ x l s s', |A x l s s'| ≤ 1) →
      |∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2) (tst Ψ₁ Ψ₂ (fun c c' => A q.1.1 (meet c.1 c'.1) c.2 c'.2) (fun s => φ q.1 s.1) q.2)
          ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf J) -
        ∫ ω, av2 (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) (fun c c' => A ω.1 (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd Ψ₁ Ψ₂ (meet c.1 c'.1))
          ∂Q₀.prod (treeLaw (Pg I))| ≤ ε + K₀ * Dt := by
  obtain ⟨K₀, hK₀, key⟩ := step hv hΨ₁ hΨ₂ h₁ h₂ C R hε
  refine ⟨K₀, hK₀, ?_⟩
  intro I S Ω₀ J _ _ _ _ _ _ r hr π₀ _ πX _ h₀ hh₀ φ₀ Q₀ _ θ φ Θ V hT iΘ iV mc f b bd hL Dt hD
  have hV : ∀ ω c a, lc (φ ω c a) (φ ω c a) ≤ V ω := fun ω c a => by
    have : Nonempty X := nonempty_of_isProbabilityMeasure πX
    exact hT.bV ω (c, Classical.arbitrary X) a
  have e : ∀ᵐ ω ∂Q₀.prod (treeLaw (Pg I)), DD (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) πX (θ ω) (φ ω) f b bd =
      Dst (GX r π₀ πX h₀ φ₀ ω) (θ ω) (fun s => φ ω s.1) f b bd := by
    filter_upwards [GSx_prob (r := r) (π₀ := π₀) (Q₀ := Q₀) hh₀ φ₀ hr] with ω hω
    exact (Dst_DD (hT.bΘ ω) (hV ω) hL.f).symm
  have mG := meas_GSx (r := r) (π₀ := π₀) hh₀ φ₀
  -- integrability
  have mD : Measurable fun ω : Ω₀ × TX I => DD (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) πX (θ ω) (φ ω) f b bd := by
    unfold DD av2
    refine Measurable.add ?_ (Measurable.add ?_ ?_)
    · refine meas_avg mG (F := fun ω c => ∫ c', ∑ d, ∑ d', |lc (φ ω c d) (φ ω c' d') - b (meet c.1 c'.1) d d'| ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) fun c => ?_
      refine meas_avg mG (F := fun ω c' => ∑ d, ∑ d', |lc (φ ω c d) (φ ω c' d') - b (meet c.1 c'.1) d d'|) fun c' => ?_
      exact Finset.measurable_fun_sum _ fun d _ => Finset.measurable_fun_sum _ fun d' _ => ((mc c c' d d').sub_const _).abs
    · refine meas_avg mG (F := fun ω c => ∑ d, ∑ d', |lc (φ ω c d) (φ ω c d') - bd d d'|) fun c => ?_
      exact Finset.measurable_fun_sum _ fun d _ => Finset.measurable_fun_sum _ fun d' _ => ((mc c c d d').sub_const _).abs
    · refine meas_avg mG (F := fun ω c => ∫ x, |θ ω (c, x) - f x| ∂πX) fun c => ?_
      exact meas_avg (G := fun _ => πX) measurable_const (F := fun ω x => |θ ω (c, x) - f x|) fun x => ((hT.mθ (c, x)).sub_const _).abs
  have bd1 : ∀ᵐ ω ∂Q₀.prod (treeLaw (Pg I)), ‖DD (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) πX (θ ω) (φ ω) f b bd‖ ≤
      2 * (K * (K * (V ω + |R|))) + (Θ ω + |R|) := by
    filter_upwards [GSx_prob (r := r) (π₀ := π₀) (Q₀ := Q₀) hh₀ φ₀ hr] with ω hω
    have hne : Nonempty (Leaf r × S) := nonempty_of_isProbabilityMeasure (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2)
    have hneX : Nonempty X := nonempty_of_isProbabilityMeasure πX
    have hR := le_abs_self R
    have hΘ0 : 0 ≤ Θ ω := (abs_nonneg _).trans (hT.bΘ ω (Classical.arbitrary _))
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0
      have a3 := avg_le (G := GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) (A := Θ ω + |R|) (by positivity) (f := fun c => ∫ x, |θ ω (c, x) - f x| ∂πX) fun c =>
        avg_le (by positivity) fun x => by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hT.bΘ ω _) ((hL.f x).trans hR))
      unfold DD av2; simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero, zero_add, Real.norm_eq_abs, Nat.cast_zero, zero_mul, mul_zero]
      exact a3
    have hV0 : 0 ≤ V ω := (lc_self_nonneg _).trans (hV ω (Classical.arbitrary _) ⟨0, h0⟩)
    have g : ∀ (M : KM K) (c c' : Leaf r × S), (∀ i j, |M i j| ≤ R) → |(∑ d, ∑ d', |lc (φ ω c d) (φ ω c' d') - M d d'| : ℝ)| ≤ K * (K * (V ω + |R|)) := fun M c c' hM => by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ ∑ _d : Fin K, ∑ _d' : Fin K, (V ω + |R|) := Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ =>
            (abs_sub _ _).trans (add_le_add (lc_abs_two _ _ (hV ω c d) (hV ω c' d')) ((hM d d').trans hR))
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have a1 := avg_le (G := GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) (A := K * (K * (V ω + |R|))) (by positivity)
      (f := fun c => ∫ c', ∑ d, ∑ d', |lc (φ ω c d) (φ ω c' d') - b (meet c.1 c'.1) d d'| ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) fun c =>
        avg_le (by positivity) fun c' => g _ c c' fun i j => hL.b _ (meet_le _ _) i j
    have a2 := avg_le (G := GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) (A := K * (K * (V ω + |R|))) (by positivity)
      (f := fun c => ∑ d, ∑ d', |lc (φ ω c d) (φ ω c d') - bd d d'|) fun c => g _ c c hL.bd
    have a3 := avg_le (G := GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) (A := Θ ω + |R|) (by positivity) (f := fun c => ∫ x, |θ ω (c, x) - f x| ∂πX) fun c =>
      avg_le (by positivity) fun x => by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hT.bΘ ω _) ((hL.f x).trans hR))
    unfold DD av2
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (∫ c, ∑ d, ∑ d', |lc (φ ω c d) (φ ω c d') - bd d d'| ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2)
      (∫ c, ∫ x, |θ ω (c, x) - f x| ∂πX ∂GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2)
    simp only [Real.norm_eq_abs] at this ⊢
    linarith
  have iD : Integrable (fun ω => DD (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) πX (θ ω) (φ ω) f b bd) (Q₀.prod (treeLaw (Pg I))) :=
    Integrable.mono' (g := fun ω => 2 * (K * (K * (V ω + |R|))) + (Θ ω + |R|))
      (((((iV.add (integrable_const _)).const_mul _).const_mul _).const_mul _).add (iΘ.add (integrable_const _))) mD.aestronglyMeasurable bd1
  exact key hr hh₀ φ₀ hT hL (iD.congr e) ((integral_congr_ae e).symm.le.trans hD)

end StepC

end GaussianComparison.Cascade.Cav
