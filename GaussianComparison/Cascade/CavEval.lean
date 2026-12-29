/-
Paper V, `app:cavity`, `lem:cavfun`, Step 2: evaluation of the limit exponents. A cascade with independent marks that shares
only the leaf with the reference system contributes its own root value to the free energy, and its own level averages to
averages of two replicas.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavField
import GaussianComparison.Cascade.CavAdd
import GaussianComparison.Cascade.CavCore

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Tilted measures -/

section Tilt

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

lemma RA_tilted (ν : Measure A) (W : A → ℝ) (φ : A → A → ℝ) :
    RA ν W φ = ∫ x, ∫ y, φ x y ∂ν.tilted W ∂ν.tilted W := by
  unfold RA XX
  simp only [integral_tilted, smul_eq_mul]
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  ring

lemma tilted_prod_left (ρ : Measure A) [IsFiniteMeasure ρ] (πX : Measure B) [IsProbabilityMeasure πX] {H : A → ℝ} (hH : Measurable H) :
    (ρ.tilted H).prod πX = (ρ.prod πX).tilted fun q => H q.1 := by
  have e : ∫ q : A × B, exp (H q.1) ∂ρ.prod πX = ∫ a, exp (H a) ∂ρ := by
    have := integral_fun_fst (μ := ρ) (ν := πX) (f := fun a => exp (H a))
    simpa using this
  unfold Measure.tilted
  rw [prod_withDensity_left (by fun_prop), e]

/-- Replica averages for a measure that is tilted twice. -/
lemma RA_tilted_tilted (ρ : Measure A) {H W V : A → ℝ} (hH : Integrable (fun a => exp (H a)) ρ) (hV : ∀ a, V a = H a + W a) (φ : A → A → ℝ) :
    RA (ρ.tilted H) W φ = ∫ x, ∫ y, φ x y ∂ρ.tilted V ∂ρ.tilted V := by
  rw [RA_tilted, tilted_tilted hH]
  have : H + W = V := funext fun a => (hV a).symm
  rw [this]

lemma tilted_mp {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν) {g : B → ℝ} (hg : Measurable g) :
    MeasurePreserving f (μ.tilted fun a => g (f a)) (ν.tilted g) := by
  refine ⟨hf.measurable, ?_⟩
  have e : ∫ a, exp (g (f a)) ∂μ = ∫ b, exp (g b) ∂ν := mp_int hf (g := fun b => exp (g b)) hg.exp.aestronglyMeasurable
  have hm : Measurable fun b => ENNReal.ofReal (exp (g b) / ∫ b, exp (g b) ∂ν) := (hg.exp.div_const _).ennreal_ofReal
  unfold Measure.tilted
  rw [e]
  ext t ht
  rw [Measure.map_apply hf.measurable ht, withDensity_apply _ (hf.measurable ht), withDensity_apply _ ht]
  exact (hf.setLIntegral_comp_preimage ht hm)

/-- Two replicas from a measure on a countable set. -/
lemma pi_two {C : Type} [MeasurableSpace C] {G : Measure C} [SigmaFinite G] {F : C → C → ℝ} (hF : Integrable (Function.uncurry F) (G.prod G)) :
    ∫ x : Fin 2 → C, F (x 0) (x 1) ∂Measure.pi (fun _ => G) = ∫ x, ∫ y, F x y ∂G ∂G := by
  have h := (measurePreserving_finTwoArrow G).integral_comp' (f := MeasurableEquiv.finTwoArrow) (Function.uncurry F)
  have h2 := integral_prod _ hF
  simp only [Function.uncurry_apply_pair] at h2
  rw [← h2, ← h]; rfl

lemma RA_abs [Countable A] [MeasurableSingletonClass A] [Countable B] [MeasurableSingletonClass B] {X : Type} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (ρ : Measure A) [IsFiniteMeasure ρ] (πX : Measure X) [IsProbabilityMeasure πX] {ν : Measure B}
    {f : A × X → B} (hf : MeasurePreserving f (ρ.prod πX) ν) {H : A → ℝ} {W : A × X → ℝ} {V : B → ℝ} (hV : ∀ a, V (f a) = H a.1 + W a)
    (hH : Integrable (fun a => exp (H a)) ρ) {f2 : B → B → ℝ} {M : ℝ} (h2 : ∀ c c', |f2 c c'| ≤ M) :
    RA ((ρ.tilted H).prod πX) W (fun c c' => f2 (f c) (f c')) = ∫ c : Fin 2 → B, f2 (c 0) (c 1) ∂Measure.pi fun _ => ν.tilted V := by
  have hG := tilted_mp hf (g := V) (measurable_of_countable _)
  rw [tilted_prod_left ρ πX (measurable_of_countable H), RA_tilted_tilted _ (hH.comp_fst πX) hV]
  have hGfin : IsZeroOrProbabilityMeasure (ν.tilted V) := by infer_instance
  generalize ν.tilted V = GJ at hG hGfin
  have hi2 : Integrable (Function.uncurry f2) (GJ.prod GJ) :=
    (integrable_const M).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun c => h2 _ _)
  rw [pi_two hi2, ← mp_int hG (g := fun c => ∫ c', f2 c c' ∂GJ) (measurable_of_countable _).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  exact (mp_int hG (g := fun c' => f2 (f c) c') (measurable_of_countable _).aestronglyMeasurable)

end Tilt

/-! ### Two families of marks on one tree -/

section Zip

variable {M₁ M₂ : Type} [MeasurableSpace M₁] [MeasurableSpace M₂] {r : ℕ}

/-- The two families of marks as one. -/
def zipT (q : ((List ℕ → ℝ) × (List ℕ → M₁)) × (List ℕ → M₂)) : (List ℕ → ℝ) × (List ℕ → M₁ × M₂) :=
  (q.1.1, fun u => (q.1.2 u, q.2 u))

lemma zipT_mp {P₁ : ℕ → Measure M₁} {P₂ : ℕ → Measure M₂} [∀ l, IsProbabilityMeasure (P₁ l)] [∀ l, IsProbabilityMeasure (P₂ l)] :
    MeasurePreserving zipT ((treeLaw P₁).prod (markLaw P₂)) (treeLaw (PP P₁ P₂)) := by
  have := expLaw_prob; have := markLaw_prob' (P := P₁); have := markLaw_prob' (P := P₂)
  have e1 : ∀ u : List ℕ, IsProbabilityMeasure (P₁ u.length) := fun u => inferInstance
  have e2 : ∀ u : List ℕ, IsProbabilityMeasure (P₂ u.length) := fun u => inferInstance
  have h2 : MeasurePreserving (fun (q : (List ℕ → M₁) × (List ℕ → M₂)) (u : List ℕ) => (q.1 u, q.2 u))
      ((markLaw P₁).prod (markLaw P₂)) (markLaw (PP P₁ P₂)) := infinitePi_zip (fun u : List ℕ => P₁ u.length) fun u => P₂ u.length
  exact ((MeasurePreserving.id expLaw).prod h2).comp (measurePreserving_prodAssoc expLaw (markLaw P₁) (markLaw P₂))

lemma treeMeas_assoc {S X : Type} [MeasurableSpace S] [MeasurableSpace X] (e : List ℕ → ℝ) (π₀ : Measure S) (πX : Measure X) [SFinite π₀]
    [SFinite πX] : MeasurePreserving (fun q : (Leaf r × S) × X => (q.1.1, (q.1.2, q.2))) ((treeMeas r e π₀).prod πX)
      (treeMeas r e (π₀.prod πX)) := by
  have : SFinite (Measure.sum fun γ : Leaf r => ENNReal.ofReal (rpcW e γ) • Measure.dirac γ) := inferInstance
  exact measurePreserving_prodAssoc _ π₀ πX

end Zip

/-! ### Evaluation -/

section Eval

variable {r : ℕ} {I S X : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X] {M₂ : Type} [NormedAddCommGroup M₂] [MeasurableSpace M₂] [BorelSpace M₂] [SecondCountableTopology M₂]
  {P₂ : ℕ → Measure M₂} (hP₂ : ExpMom P₂) {π₀ : Measure S} [IsProbabilityMeasure π₀] {πX : Measure X} [IsProbabilityMeasure πX]
  {Hb : Branch M₂ r → X → ℝ} {K₂ C₂ : ℝ} (hb : HOK Hb K₂ C₂) (hr : 1 ≤ r) (h : S → ℝ) (φ : S → ℕ → I → ℝ)
include hP₂ hb hr

/-- The fresh exponent. -/
def Wb (Hb : Branch M₂ r → X → ℝ) (m₂ : List ℕ → M₂) (c : (Leaf r × S) × X) : ℝ := Hb (br m₂ c.1.1) c.2

/-- The Gibbs measure of the joint system. -/
lemma joint_ae : ∀ᵐ q ∂(treeLaw (Pg I)).prod (markLaw P₂),
    Integrable (fun c : Leaf r × S => exp (Hl h φ (br q.1.2 c.1) c.2)) (treeMeas r q.1.1 π₀) ∧
    0 < ∫ c : Leaf r × S, exp (Hl h φ (br q.1.2 c.1) c.2) ∂treeMeas r q.1.1 π₀ ∧
    0 < ∫ c : Leaf r × (S × X), exp (HP (Hl h φ) Hb (br (zipT q).2 c.1) c.2) ∂treeMeas r (zipT q).1 (π₀.prod πX) ∧
    IsFiniteMeasure (treeMeas r q.1.1 π₀) := by
  have := hP₂.prob; have := markLaw_prob' (P := P₂)
  obtain ⟨K₁, C₁, h1⟩ := Hl_HOK (r := r) h φ
  have hJ := HOK_prod h1 hb
  have hEP := expMom_prod (expMom_Pg (I := I)) hP₂
  have hfin := recFin_of_lip hJ.hK hEP (NeZero.ne (π₀.prod πX)) (fun ω => hJ.int ω) (Eventually.of_forall hJ.lip)
  have g2 := (treeMeas_good_ae hr _ (π₀.prod πX) (NeZero.ne _) hJ.meas hfin).2
  have g1 := (Hl_good (π₀ := π₀) hr h φ).2
  have a := (measurePreserving_fst (μ := treeLaw (Pg I)) (ν := markLaw P₂)).quasiMeasurePreserving.ae g1
  have b := (zipT_mp (P₁ := Pg I) (P₂ := P₂)).quasiMeasurePreserving.ae g2
  filter_upwards [a, b] with q x y
  exact ⟨x.1, x.2.1, y.2.1, x.2.2⟩

omit hP₂ hb hr in
lemma XX_joint {q : TX I × (List ℕ → M₂)} [IsFiniteMeasure (treeMeas r q.1.1 π₀)] :
    XX ((GS (r := r) π₀ h φ q.1).prod πX) (Wb Hb q.2) =
      (∫ c : Leaf r × (S × X), exp (HP (Hl h φ) Hb (br (zipT q).2 c.1) c.2) ∂treeMeas r (zipT q).1 (π₀.prod πX)) /
        ∫ c : Leaf r × S, exp (Hl h φ (br q.1.2 c.1) c.2) ∂treeMeas r q.1.1 π₀ := by
  have m1 : Measurable fun c : Leaf r × S => Hl h φ (br q.1.2 c.1) c.2 := measurable_of_countable _
  unfold XX GS gibbsT
  rw [tilted_prod_left _ πX m1]
  refine (tilt_add _ (fun c : (Leaf r × S) × X => Hl h φ (br q.1.2 c.1.1) c.1.2)
    (fun c : (Leaf r × S) × X => HP (Hl h φ) Hb (br (zipT q).2 c.1.1) (c.1.2, c.2)) (Wb Hb q.2) (fun c => rfl)).trans ?_
  congr 1
  · exact mp_int (treeMeas_assoc (r := r) q.1.1 π₀ πX) (g := fun c : Leaf r × (S × X) => exp (HP (Hl h φ) Hb (br (zipT q).2 c.1) c.2))
      (measurable_of_countable _).aestronglyMeasurable
  · have := integral_fun_fst (μ := treeMeas r q.1.1 π₀) (ν := πX) (f := fun a : Leaf r × S => exp (Hl h φ (br q.1.2 a.1) a.2))
    simpa using this

/-- **The free energy of the fresh cascade.** -/
theorem eval_log : ∫ q, log (XX ((GS (r := r) π₀ h φ q.1).prod πX) (Wb Hb q.2)) ∂(treeLaw (Pg I)).prod (markLaw P₂) =
    casc (r := r) P₂ (lfE πX Hb) := by
  have := hP₂.prob; have := markLaw_prob' (P := P₂)
  obtain ⟨K₁, C₁, h1⟩ := Hl_HOK (r := r) h φ
  have hJ := HOK_prod h1 hb
  have hEP := expMom_prod (expMom_Pg (I := I)) hP₂
  have hfin := recFin_of_lip hJ.hK hEP (NeZero.ne (π₀.prod πX)) (fun ω => hJ.int ω) (Eventually.of_forall hJ.lip)
  have g2 := (treeMeas_good_ae hr _ (π₀.prod πX) (NeZero.ne _) hJ.meas hfin).1
  have g1 := (Hl_good (π₀ := π₀) hr h φ).1
  have hz := zipT_mp (P₁ := Pg I) (P₂ := P₂)
  have e2 := ruelle_log hr _ hEP.prob (π₀.prod πX) (NeZero.ne _) _ hJ.meas hfin
  have e1 := Hl_casc (π₀ := π₀) hr h φ
  have e3 := casc_prod (expMom_Pg (I := I)) hP₂ h1 hb (NeZero.ne π₀) (NeZero.ne πX)
  have i2 := hz.integrable_comp_of_integrable g2
  have i1 := g1.comp_fst (markLaw P₂)
  have e4 : ∫ q, (logZT (π₀.prod πX) (HP (Hl h φ) Hb) (zipT q) - logZT π₀ (Hl (r := r) h φ) q.1) ∂(treeLaw (Pg I)).prod (markLaw P₂) =
      casc (r := r) P₂ (lfE πX Hb) := by
    refine (integral_sub i2 i1).trans ?_
    simp only [Function.comp_apply]
    rw [mp_int hz (g := logZT (π₀.prod πX) (HP (Hl h φ) Hb)) g2.1, integral_fun_fst, e2, e1, e3]; simp
  rw [← e4]
  refine integral_congr_ae ?_
  filter_upwards [joint_ae (πX := πX) hP₂ hb hr h φ (π₀ := π₀)] with q hq
  have := hq.2.2.2
  rw [XX_joint, Real.log_div hq.2.2.1.ne' hq.2.1.ne']; rfl

omit hP₂ hb hr in
/-- The joint system as a tilt of the reference system. -/
lemma RA_joint {q : TX I × (List ℕ → M₂)} (h1 : Integrable (fun c : Leaf r × S => exp (Hl h φ (br q.1.2 c.1) c.2)) (treeMeas r q.1.1 π₀))
    [IsFiniteMeasure (treeMeas r q.1.1 π₀)] {f2 : Leaf r × (S × X) → Leaf r × (S × X) → ℝ} {A : ℝ} (hf : ∀ c c', |f2 c c'| ≤ A) :
    RA ((GS (r := r) π₀ h φ q.1).prod πX) (Wb Hb q.2) (fun c c' => f2 (c.1.1, (c.1.2, c.2)) (c'.1.1, (c'.1.2, c'.2))) =
      ∫ c : Fin 2 → Leaf r × (S × X), f2 (c 0) (c 1) ∂Measure.pi fun _ => gibbsT (π₀.prod πX) (HP (Hl (r := r) h φ) Hb) (zipT q) := by
  exact RA_abs (treeMeas r q.1.1 π₀) πX (treeMeas_assoc (r := r) q.1.1 π₀ πX) (H := fun c : Leaf r × S => Hl h φ (br q.1.2 c.1) c.2)
    (W := Wb Hb q.2) (V := fun c : Leaf r × (S × X) => HP (Hl h φ) Hb (br (zipT q).2 c.1) c.2) (fun a => rfl) h1 hf

/-- **Averages of two replicas** for the fresh cascade. -/
theorem eval_avg {a : ℕ → S → S → ℝ} {CA C : ℝ} (ha : ∀ l s s', |a l s s'| ≤ CA) {F : Branch M₂ r × X → Branch M₂ r × X → ℝ} (hF : PB C F) :
    ∫ q, RA ((GS (r := r) π₀ h φ q.1).prod πX) (Wb Hb q.2) (fun c c' => a (meet c.1.1 c'.1.1) c.1.2 c'.1.2 *
        F (br q.2 c.1.1, c.2) (br q.2 c'.1.1, c'.2)) ∂(treeLaw (Pg I)).prod (markLaw P₂) =
      ∫ t, ∫ c, ∫ c', a (meet c.1 c'.1) c.2 c'.2 * lev P₂ πX Hb (meet c.1 c'.1) F ∂GS (r := r) π₀ h φ t ∂GS (r := r) π₀ h φ t
        ∂treeLaw (Pg I) := by
  have := hP₂.prob; have := markLaw_prob' (P := P₂)
  obtain ⟨K₁, C₁, h1⟩ := Hl_HOK (r := r) h φ
  have hJ := HOK_prod h1 hb
  have hEP := expMom_prod (expMom_Pg (I := I)) hP₂
  have hfin := recFin_of_lip hJ.hK hEP (NeZero.ne (π₀.prod πX)) (fun ω => hJ.int ω) (Eventually.of_forall hJ.lip)
  have hz := zipT_mp (P₁ := Pg I) (P₂ := P₂)
  have mF := hF.meas
  have hCA : ∀ l (s s' : S), |a l s s'| ≤ |CA| := fun l s s' => (ha l s s').trans (le_abs_self _)
  have hC' : ∀ x y, |F x y| ≤ |C| := fun x y => (hF.bd x y).trans (le_abs_self _)
  -- the joint system
  set FJ : ℕ → Branch ((I → ℝ) × M₂) r × (S × X) → Branch ((I → ℝ) × M₂) r × (S × X) → ℝ := fun l x y =>
    a l x.2.1 y.2.1 * F (r2 x) (r2 y)
  have mr2 : Measurable (r2 : Branch ((I → ℝ) × M₂) r × (S × X) → _) := (measurable_b2.comp measurable_fst).prodMk measurable_snd.snd
  have ma : ∀ l, Measurable fun q : S × S => a l q.1 q.2 := fun l => measurable_of_countable _
  have mFJ : ∀ l, Measurable (Function.uncurry (FJ l)) := fun l =>
    ((ma l).comp (f := fun q : (Branch ((I → ℝ) × M₂) r × (S × X)) × (Branch ((I → ℝ) × M₂) r × (S × X)) => (q.1.2.1, q.2.2.1)) (by fun_prop)).mul
      (mF.comp ((mr2.comp measurable_fst).prodMk (mr2.comp measurable_snd)))
  have bFJ : ∀ l x y, |FJ l x y| ≤ |CA| * |C| := fun l x y => by
    simp only [FJ]; rw [abs_mul]; exact mul_le_mul (hCA _ _ _) (hC' _ _) (abs_nonneg _) (abs_nonneg _)
  have c2 := lem_cascade_ii hr _ hEP.prob (π₀.prod πX) (NeZero.ne _) _ hJ.meas hfin FJ mFJ ⟨_, bFJ⟩
  -- the reference system
  set FR : ℕ → Branch (I → ℝ) r × S → Branch (I → ℝ) r × S → ℝ := fun l x y => a l x.2 y.2 * lev P₂ πX Hb l F
  have bl : ∀ l ≤ r, |lev P₂ πX Hb l F| ≤ |C| := fun l hl => by
    rw [abs_le]
    have b1 := hb.lev_mono hP₂ (NeZero.ne πX) hl hF (PB.const |C|) fun x y => (le_abs_self _).trans (hC' x y)
    have b2 := hb.lev_mono hP₂ (NeZero.ne πX) hl (PB.const (-|C|)) hF fun x y => (abs_le.1 (hC' x y)).1
    rw [hb.lev_const hP₂ (NeZero.ne πX) hl] at b1 b2
    exact ⟨b2, b1⟩
  have mFR : ∀ l, Measurable (Function.uncurry (FR l)) := fun l =>
    ((ma l).comp (f := fun q : (Branch (I → ℝ) r × S) × (Branch (I → ℝ) r × S) => (q.1.2, q.2.2)) (by fun_prop)).mul_const _
  -- outside the levels `l ≤ r` the functions do not matter
  set FR' : ℕ → Branch (I → ℝ) r × S → Branch (I → ℝ) r × S → ℝ := fun l => if l ≤ r then FR l else 0
  have mFR' : ∀ l, Measurable (Function.uncurry (FR' l)) := fun l => by
    simp only [FR']; split_ifs
    · exact mFR l
    · exact measurable_const
  have bFR' : ∀ l x y, |FR' l x y| ≤ |CA| * |C| := fun l x y => by
    simp only [FR']; split_ifs with hl
    · simp only [FR]; rw [abs_mul]; exact mul_le_mul (hCA _ _ _) (bl l hl) (abs_nonneg _) (abs_nonneg _)
    · simp only [Pi.zero_apply, abs_zero]; positivity
  have c1 := lem_cascade_ii hr _ expMom_Pg.prob π₀ (NeZero.ne _) _ h1.meas (Hl_finite h φ) FR' mFR' ⟨_, bFR'⟩
  have ep : pairB (PP (Pg I) P₂) (π₀.prod πX) (HP (Hl h φ) Hb) FJ = pairB (Pg I) π₀ (Hl (r := r) h φ) FR' := by
    unfold pairB
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hA : PB |CA| fun x y : Branch (I → ℝ) r × S => a l x.2 y.2 :=
      ⟨(ma l).comp (f := fun q : (Branch (I → ℝ) r × S) × (Branch (I → ℝ) r × S) => (q.1.2, q.2.2)) (by fun_prop), fun x y => hCA _ _ _⟩
    have e1 := lev_prod (expMom_Pg (I := I)) hP₂ h1 hb (NeZero.ne π₀) (NeZero.ne πX) hl' hA hF
    have e2 : lev (Pg I) π₀ (Hl (r := r) h φ) l (FR' l) = lev (Pg I) π₀ (Hl (r := r) h φ) l (fun x y => a l x.2 y.2) * lev P₂ πX Hb l F := by
      have := h1.lev_const_mul expMom_Pg (NeZero.ne π₀) hl' hA (lev P₂ πX Hb l F)
      rw [mul_comm, ← this]
      congr 1; funext x y; simp only [FR', hl', if_true, FR]; ring
    rw [e2, ← e1]; rfl
  -- the left side
  have mJ : ∀ s, Measurable fun ω => HP (Hl (r := r) h φ) Hb ω s := fun s => hJ.meas.comp (f := fun ω => (ω, s)) (measurable_id.prodMk measurable_const)
  have eL : ∫ q, RA ((GS (r := r) π₀ h φ q.1).prod πX) (Wb Hb q.2) (fun c c' => a (meet c.1.1 c'.1.1) c.1.2 c'.1.2 *
        F (br q.2 c.1.1, c.2) (br q.2 c'.1.1, c'.2)) ∂(treeLaw (Pg I)).prod (markLaw P₂) =
      repE (treeLaw (PP (Pg I) P₂)) (gibbsT (π₀.prod πX) (HP (Hl h φ) Hb)) 2 (fun ω c => FJ (meet (c 0).1 (c 1).1) (br ω.2 (c 0).1, (c 0).2)
        (br ω.2 (c 1).1, (c 1).2)) := by
    unfold repE
    have mm : Measurable fun ω : (List ℕ → ℝ) × (List ℕ → (I → ℝ) × M₂) => ∫ c, FJ (meet (c 0).1 (c 1).1) (br ω.2 (c 0).1, (c 0).2)
        (br ω.2 (c 1).1, (c 1).2) ∂Measure.pi fun _ : Fin 2 => gibbsT (π₀.prod πX) (HP (Hl (r := r) h φ) Hb) ω := by
      refine GI.measurable_repl (measurable_gibbsT (π₀.prod πX) mJ) (fun x => by unfold gibbsT; infer_instance) fun c => ?_
      exact (mFJ _).comp ((((measurable_br _).comp measurable_snd).prodMk measurable_const).prodMk
        (((measurable_br _).comp measurable_snd).prodMk measurable_const))
    rw [← mp_int hz mm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [joint_ae (πX := πX) hP₂ hb hr h φ (π₀ := π₀)] with q hq
    have := hq.2.2.2
    exact RA_joint (Hb := Hb) (πX := πX) h φ hq.1 (f2 := fun c c' => FJ (meet c.1 c'.1) (br (zipT q).2 c.1, c.2) (br (zipT q).2 c'.1, c'.2))
      (fun c c' => bFJ _ _ _)
  rw [eL, c2, ep, ← c1]
  unfold repE
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  set G := GS (r := r) π₀ h φ t with hG
  set f2 : Leaf r × S → Leaf r × S → ℝ := fun c c' => FR' (meet c.1 c'.1) (br t.2 c.1, c.2) (br t.2 c'.1, c'.2)
  have hi2 : Integrable (Function.uncurry f2) (G.prod G) :=
    (integrable_const (|CA| * |C|)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun c => bFR' _ _ _)
  refine (pi_two hi2).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun c => integral_congr_ae (Eventually.of_forall fun c' => ?_))
  simp only [f2, FR', meet_le, if_true, FR]

end Eval

end GaussianComparison.Cascade.Cav
