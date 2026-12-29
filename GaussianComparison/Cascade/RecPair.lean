/-
Paper V: averages over two replicas in the recursive form (tools for `sec:interp`; no claim of the paper).

`HOK π₀ H K C₀` collects what is needed of an exponent `H ω s`: jointly measurable, `K`-Lipschitz in the marks for every
`s`, and `|H 0 s| ≤ C₀`. Under it `Ẽ[· | 𝒢_l]` is the integral for a probability measure `brM l ω` on one replica
(`condB_eq_int`), and `E⟨·⟩_l` is linear and monotone on bounded measurable functions of two replicas
(`lev_add`, `lev_const_mul`, `lev_mono`, `lev_const`, `lev_swap`, `lev_abs_le_sqrt`). Everything here is proved.
-/
import GaussianComparison.Cascade.RecCont

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {M S : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace S] {r : ℕ} {P : ℕ → Measure M}

/-- An admissible exponent. -/
structure HOK (H : Branch M r → S → ℝ) (K C₀ : ℝ) : Prop where
  hK : 0 ≤ K
  meas : Measurable (Function.uncurry H)
  lip : ∀ s, LipB K fun ω => H ω s
  bd0 : ∀ s, |H 0 s| ≤ C₀

/-- A bounded measurable function of one replica. -/
structure OB {X : Type*} [MeasurableSpace X] (C : ℝ) (g : X → ℝ) : Prop where
  meas : Measurable g
  bd : ∀ x, |g x| ≤ C

/-- A bounded measurable function of two replicas. -/
structure PB {X : Type*} [MeasurableSpace X] (C : ℝ) (F : X → X → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  bd : ∀ x y, |F x y| ≤ C

section OBlemmas

variable {X : Type*} [MeasurableSpace X] {C D : ℝ}

lemma OB.const (c : ℝ) : OB (X := X) |c| fun _ => c := ⟨measurable_const, fun _ => le_rfl⟩

lemma OB.nonneg {g : X → ℝ} (h : OB C g) (x : X) : 0 ≤ C := (abs_nonneg _).trans (h.2 x)

lemma OB.add {f g : X → ℝ} (hf : OB C f) (hg : OB D g) : OB (C + D) fun x => f x + g x :=
  ⟨hf.1.add hg.1, fun x => (abs_add_le _ _).trans (add_le_add (hf.2 x) (hg.2 x))⟩

lemma OB.mul {f g : X → ℝ} (hf : OB C f) (hg : OB D g) : OB (C * D) fun x => f x * g x :=
  ⟨hf.1.mul hg.1, fun x => by
    rw [abs_mul]; exact mul_le_mul (hf.2 x) (hg.2 x) (abs_nonneg _) (hf.nonneg x)⟩

lemma OB.const_mul {f : X → ℝ} (hf : OB C f) (c : ℝ) : OB (|c| * C) fun x => c * f x := (OB.const c).mul hf

lemma OB.sum {ι : Type*} (I : Finset ι) {f : ι → X → ℝ} {C : ι → ℝ} (hf : ∀ i ∈ I, OB (C i) (f i)) :
    OB (∑ i ∈ I, C i) fun x => ∑ i ∈ I, f i x :=
  ⟨Finset.measurable_fun_sum _ fun i hi => (hf i hi).1, fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (hf i hi).2 x)⟩

lemma OB.integrable {g : X → ℝ} (h : OB C g) (μ : Measure X) [IsFiniteMeasure μ] : Integrable g μ :=
  (integrable_const C).mono' h.1.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact h.2 x)

lemma PB.left {F : X → X → ℝ} (h : PB C F) (x : X) : OB C (F x) :=
  ⟨h.1.comp measurable_prodMk_left, h.2 x⟩

lemma PB.const (c : ℝ) : PB (X := X) |c| fun _ _ => c := ⟨measurable_const, fun _ _ => le_rfl⟩

lemma PB.add {F G : X → X → ℝ} (hF : PB C F) (hG : PB D G) : PB (C + D) fun x y => F x y + G x y :=
  ⟨hF.1.add hG.1, fun x y => (abs_add_le _ _).trans (add_le_add (hF.2 x y) (hG.2 x y))⟩

lemma PB.mul {F G : X → X → ℝ} (hF : PB C F) (hG : PB D G) : PB (C * D) fun x y => F x y * G x y :=
  ⟨hF.1.mul hG.1, fun x y => by
    rw [abs_mul]; exact mul_le_mul (hF.2 x y) (hG.2 x y) (abs_nonneg _) ((abs_nonneg _).trans (hF.2 x y))⟩

lemma PB.const_mul {F : X → X → ℝ} (hF : PB C F) (c : ℝ) : PB (|c| * C) fun x y => c * F x y := (PB.const c).mul hF

lemma PB.sum {ι : Type*} (I : Finset ι) {F : ι → X → X → ℝ} {C : ι → ℝ} (hF : ∀ i ∈ I, PB (C i) (F i)) :
    PB (∑ i ∈ I, C i) fun x y => ∑ i ∈ I, F i x y :=
  ⟨Finset.measurable_fun_sum _ fun i hi => (hF i hi).1, fun x y =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (hF i hi).2 x y)⟩

lemma PB.swap {F : X → X → ℝ} (hF : PB C F) : PB C fun x y => F y x :=
  ⟨hF.1.comp measurable_swap, fun x y => hF.2 y x⟩

lemma OB.pair {f g : X → ℝ} (hf : OB C f) (hg : OB D g) : PB (C * D) fun x y => f x * g y :=
  ⟨(hf.1.comp measurable_fst).mul (hg.1.comp measurable_snd), fun x y => by
    rw [abs_mul]; exact mul_le_mul (hf.2 x) (hg.2 y) (abs_nonneg _) (hf.nonneg x)⟩

end OBlemmas

section Leaf

variable {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]

lemma HOK.abs_le (h : HOK H K C₀) (ω : Branch M r) (s : S) : |H ω s| ≤ C₀ + K * ∑ i, ‖ω i‖ :=
  ((h.lip s).abs_le ω).trans (by linarith [h.bd0 s])

lemma HOK.int (h : HOK H K C₀) (ω : Branch M r) : Integrable (fun s => exp (H ω s)) π₀ := by
  refine (integrable_const (exp (C₀ + K * ∑ i, ‖ω i‖))).mono'
    (h.meas.comp measurable_prodMk_left).exp.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 ((le_abs_self _).trans (h.abs_le ω s))

lemma HOK.lfE_lip (h : HOK H K C₀) (hπ₀ : π₀ ≠ 0) : LipB K (lfE π₀ H) :=
  Cascade.lfE_lip hπ₀ h.int (Eventually.of_forall h.lip)

lemma HOK.Z_pos (h : HOK H K C₀) (hπ₀ : π₀ ≠ 0) (ω : Branch M r) : 0 < ∫ s, exp (H ω s) ∂π₀ :=
  have : NeZero π₀ := ⟨hπ₀⟩
  integral_exp_pos (h.int ω)

/-- The Gibbs average at a leaf, with an explicit density. -/
lemma HOK.av_eq (h : HOK H K C₀) (hπ₀ : π₀ ≠ 0) (g : Branch M r × S → ℝ) (ω : Branch M r) :
    av π₀ H g ω = ∫ s, exp (H ω s - lfE π₀ H ω) * g (ω, s) ∂π₀ := by
  simp only [av, integral_tilted, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [lfE]
  rw [exp_sub, exp_log (h.Z_pos hπ₀ ω)]

lemma OB.nice (h : HOK H K C₀) {C : ℝ} {g : Branch M r × S → ℝ} (hg : OB C g) : Nice π₀ H C g where
  sm ω := (hg.1.comp measurable_prodMk_left).aestronglyMeasurable
  bd ω := Eventually.of_forall fun s => hg.2 _
  meas := av_measurable h.meas hg.1

lemma OB.av (h : HOK H K C₀) (hπ₀ : π₀ ≠ 0) {C : ℝ} {g : Branch M r × S → ℝ} (hg : OB C g) :
    OB C (av π₀ H g) := ⟨av_measurable h.meas hg.1, (hg.nice h).abs_av_le hπ₀ h.int⟩

end Leaf

/-! ### One replica -/

section One

variable (P) in
/-- The density of `brM`. -/
def dn (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) (η : Branch M r) (s : S) : ℝ :=
  exp (lgW P (lfE π₀ H) (Ioc l r) η) * exp (H η s - lfE π₀ H η)

variable (P) in
/-- The law of one replica given the marks `ω` up to depth `l`. -/
def brM (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) (ω : Branch M r) : Measure (Branch M r × S) :=
  (((brLaw P r).prod π₀).withDensity fun x => ENNReal.ofReal (dn P π₀ H l (spl ω x.1 l) x.2)).map
    fun x => (spl ω x.1 l, x.2)

variable {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]

lemma dn_nonneg (l : ℕ) (η : Branch M r) (s : S) : 0 ≤ dn P π₀ H l η s :=
  mul_nonneg (exp_pos _).le (exp_pos _).le

lemma measurable_spl_left (ω : Branch M r) (l : ℕ) : Measurable fun ω' : Branch M r => spl ω ω' l :=
  (measurable_glue _).comp measurable_prodMk_left

lemma measurable_spl (l : ℕ) : Measurable fun x : Branch M r × Branch M r => spl x.1 x.2 l := measurable_glue _

variable (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0)
include h hP hπ₀

lemma HOK.dn_meas (l : ℕ) : Measurable (Function.uncurry (dn P π₀ H l)) := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have h1 : Measurable (lgW P (lfE π₀ H) (Ioc l r)) := (lgW_lip h.hK hP hL (Ioc_sub l r)).continuous.measurable
  exact ((h1.comp measurable_fst).exp).mul ((h.meas.sub (hL.continuous.measurable.comp measurable_fst)).exp)

/-- An integrable bound for the density. -/
lemma HOK.dn_le (l : ℕ) (ω : Branch M r) : ∃ A B : ℝ, ∀ (ω' : Branch M r) s,
    dn P π₀ H l (spl ω ω' l) s ≤ A * exp (B * ∑ i, ‖ω' i‖) := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have h1 := (lgW_lip h.hK hP hL (Ioc_sub l r)).spl (KW_nonneg h.hK) ω l
  have h2 := hL.spl h.hK ω l
  have h3 : ∀ s, LipB K fun ω' => H (spl ω ω' l) s := fun s => (h.lip s).spl h.hK ω l
  refine ⟨exp (|lgW P (lfE π₀ H) (Ioc l r) (spl ω 0 l)| + (C₀ + K * ∑ i, ‖spl ω 0 l i‖) + |lfE π₀ H (spl ω 0 l)|),
    KW r K + K + K, fun ω' s => ?_⟩
  rw [dn, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have a1 := (le_abs_self _).trans (h1.abs_le ω')
  have a2 := (neg_le_abs _).trans (h2.abs_le ω')
  have a3 := (le_abs_self _).trans ((h3 s).abs_le ω')
  have a4 := h.abs_le (spl ω 0 l) s
  linarith

lemma HOK.dn_integrable (l : ℕ) (ω : Branch M r) {C : ℝ} {g : Branch M r × S → ℝ} (hg : OB C g) :
    Integrable (fun x : Branch M r × S => dn P π₀ H l (spl ω x.1 l) x.2 * g (spl ω x.1 l, x.2))
      ((brLaw P r).prod π₀) := by
  have := brLaw_prob (r := r) hP
  obtain ⟨A, B, hb⟩ := h.dn_le hP hπ₀ l ω
  have hm : Measurable fun x : Branch M r × S => (spl ω x.1 l, x.2) :=
    ((measurable_spl_left ω l).comp measurable_fst).prodMk measurable_snd
  have hi : Integrable (fun x : Branch M r × S => (A * exp (B * ∑ i, ‖x.1 i‖)) * C) ((brLaw P r).prod π₀) :=
    ((integrable_exp_sum hP B).const_mul A).mul_prod (integrable_const C)
  refine hi.mono' (((h.dn_meas hP hπ₀ l).comp hm).mul (hg.1.comp hm)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dn_nonneg _ _ _)]
  exact mul_le_mul (hb _ _) (hg.2 _) (abs_nonneg _) ((dn_nonneg _ _ _).trans (hb x.1 x.2))

/-- `Ẽ[g | 𝒢_l]` as one integral. -/
lemma HOK.condB_prod (l : ℕ) (ω : Branch M r) {C : ℝ} {g : Branch M r × S → ℝ} (hg : OB C g) :
    condB P π₀ H l g ω = ∫ x, dn P π₀ H l (spl ω x.1 l) x.2 * g (spl ω x.1 l, x.2) ∂((brLaw P r).prod π₀) := by
  have := brLaw_prob (r := r) hP
  rw [integral_prod _ (h.dn_integrable hP hπ₀ l ω hg), condB_eq, dcond]
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  dsimp only
  rw [prod_Wt, h.av_eq hπ₀, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp only [dn]; ring)

/-- `Ẽ[g | 𝒢_l] = ∫ g d(brM l ω)`. -/
lemma HOK.condB_eq_int (l : ℕ) (ω : Branch M r) {C : ℝ} {g : Branch M r × S → ℝ} (hg : OB C g) :
    condB P π₀ H l g ω = ∫ x, g x ∂brM P π₀ H l ω := by
  have hm : Measurable fun x : Branch M r × S => (spl ω x.1 l, x.2) :=
    ((measurable_spl_left ω l).comp measurable_fst).prodMk measurable_snd
  have hd : Measurable fun x : Branch M r × S => ENNReal.ofReal (dn P π₀ H l (spl ω x.1 l) x.2) :=
    ((h.dn_meas hP hπ₀ l).comp hm).ennreal_ofReal
  rw [brM, integral_map hm.aemeasurable hg.1.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), h.condB_prod hP hπ₀ l ω hg]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (dn_nonneg _ _ _), smul_eq_mul])

lemma HOK.condB_const {l : ℕ} (hl : l ≤ r) (ω : Branch M r) (c : ℝ) : condB P π₀ H l (fun _ => c) ω = c := by
  have : av π₀ H (fun _ : Branch M r × S => c) = fun _ => c := funext fun ω => by
    have := tilted_prob hπ₀ (h.int (π₀ := π₀)) ω
    simp [av]
  rw [condB_eq, this, dcond_one h.hK hP (h.lfE_lip hπ₀) hl]

lemma HOK.brM_prob {l : ℕ} (hl : l ≤ r) (ω : Branch M r) : IsProbabilityMeasure (brM P π₀ H l ω) := by
  have h1 := h.condB_eq_int hP hπ₀ l ω (OB.const 1)
  rw [h.condB_const hP hπ₀ hl ω 1] at h1
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  refine ⟨?_⟩
  rw [Measure.real] at h1
  exact (ENNReal.toReal_eq_one_iff _).1 h1.symm

/-- `Ẽ[g(a,·) | 𝒢_l](ω)` is measurable in `(a, ω)`. -/
lemma HOK.condB_meas {A : Type*} [MeasurableSpace A] (l : ℕ) {C : ℝ} {g : A → Branch M r × S → ℝ}
    (hg : Measurable (Function.uncurry g)) (hb : ∀ a x, |g a x| ≤ C) :
    Measurable fun x : A × Branch M r => condB P π₀ H l (g x.1) x.2 := by
  have := brLaw_prob (r := r) hP
  have e : (fun x : A × Branch M r => condB P π₀ H l (g x.1) x.2) = fun x => ∫ y,
      dn P π₀ H l (spl x.2 y.1 l) y.2 * g x.1 (spl x.2 y.1 l, y.2) ∂((brLaw P r).prod π₀) := funext fun x =>
    h.condB_prod hP hπ₀ l x.2 ⟨hg.comp measurable_prodMk_left, hb x.1⟩
  rw [e]
  have m1 : Measurable fun z : (A × Branch M r) × (Branch M r × S) => (spl z.1.2 z.2.1 l, z.2.2) :=
    ((measurable_spl l).comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
  have m2 : Measurable fun z : (A × Branch M r) × (Branch M r × S) =>
      dn P π₀ H l (spl z.1.2 z.2.1 l) z.2.2 * g z.1.1 (spl z.1.2 z.2.1 l, z.2.2) :=
    ((h.dn_meas hP hπ₀ l).comp m1).mul (hg.comp ((measurable_fst.comp measurable_fst).prodMk m1))
  exact (m2.stronglyMeasurable.integral_prod_right' (ν := (brLaw P r).prod π₀)).measurable

lemma HOK.condB_OB {l : ℕ} (hl : l ≤ r) {C : ℝ} {g : Branch M r × S → ℝ} (hg : OB C g) :
    OB C (condB P π₀ H l g) :=
  ⟨dcond_measurable h.hK hP (h.lfE_lip hπ₀) (hg.av h hπ₀).1 l,
    dcond_bdd h.hK hP (h.lfE_lip hπ₀) (hg.av h hπ₀).1 (hg.av h hπ₀).2 hl⟩

end One

/-! ### Two replicas -/

lemma lev_eq_tlt {H : Branch M r → S → ℝ} {π₀ : Measure S} {l : ℕ} {F : Branch M r × S → Branch M r × S → ℝ} :
    lev P π₀ H l F = tlt P (lfE π₀ H) (condPair P π₀ H l F) := rfl

section Two

variable {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0)
include h hP hπ₀

lemma HOK.condB_pair {l : ℕ} (hl : l ≤ r) (ω : Branch M r) {C : ℝ} {F : Branch M r × S → Branch M r × S → ℝ}
    (hF : PB C F) : OB C fun x => condB P π₀ H l (F x) ω := by
  have h1 := h.condB_meas hP hπ₀ l hF.1 hF.2
  have h2 : Measurable fun x : Branch M r × S => (x, ω) := measurable_prodMk_right
  have h3 := h1.comp h2
  exact ⟨h3, fun x => (h.condB_OB hP hπ₀ hl (hF.left x)).2 ω⟩

/-- `Ẽ[F(x¹,x²) | 𝒢_l]` as a double integral for one probability measure. -/
lemma HOK.condPair_eq_int {l : ℕ} (hl : l ≤ r) (ω : Branch M r) {C : ℝ} {F : Branch M r × S → Branch M r × S → ℝ}
    (hF : PB C F) : condPair P π₀ H l F ω = ∫ x, ∫ y, F x y ∂brM P π₀ H l ω ∂brM P π₀ H l ω := by
  rw [condPair, h.condB_eq_int hP hπ₀ l ω (h.condB_pair hP hπ₀ hl ω hF)]
  exact integral_congr_ae (Eventually.of_forall fun x => h.condB_eq_int hP hπ₀ l ω (hF.left x))

/-- The same as an integral over the product. -/
lemma HOK.condPair_eq_prod {l : ℕ} (hl : l ≤ r) (ω : Branch M r) {C : ℝ} {F : Branch M r × S → Branch M r × S → ℝ}
    (hF : PB C F) : condPair P π₀ H l F ω = ∫ x, F x.1 x.2 ∂(brM P π₀ H l ω).prod (brM P π₀ H l ω) := by
  have := h.brM_prob hP hπ₀ hl ω
  rw [h.condPair_eq_int hP hπ₀ hl ω hF]
  exact (integral_prod (fun x => F x.1 x.2) (OB.integrable (C := C) ⟨hF.1, fun x => hF.2 x.1 x.2⟩ _)).symm

lemma HOK.condB_meas_diag (l : ℕ) {C : ℝ} {G : Branch M r → Branch M r × S → ℝ}
    (hG : Measurable (Function.uncurry G)) (hb : ∀ a x, |G a x| ≤ C) :
    Measurable fun ω : Branch M r => condB P π₀ H l (G ω) ω := by
  have h3 := h.condB_meas hP hπ₀ l hG hb
  have h4 : Measurable fun ω : Branch M r => (ω, ω) := measurable_id.prodMk measurable_id
  have h5 := h3.comp h4
  simpa only [Function.comp_def] using h5

lemma HOK.condB_meas_flip (l : ℕ) {C : ℝ} {F : Branch M r × S → Branch M r × S → ℝ} (hF : PB C F) :
    Measurable (Function.uncurry fun (ω : Branch M r) (x : Branch M r × S) => condB P π₀ H l (F x) ω) := by
  have h3 := (h.condB_meas hP hπ₀ l hF.1 hF.2).comp (measurable_swap (α := Branch M r) (β := Branch M r × S))
  simpa only [Function.comp_def, Function.uncurry_def, Prod.fst_swap, Prod.snd_swap] using h3

lemma HOK.condPair_OB {l : ℕ} (hl : l ≤ r) {C : ℝ} {F : Branch M r × S → Branch M r × S → ℝ} (hF : PB C F) :
    OB C (condPair P π₀ H l F) := by
  have h1 := fun ω => h.condB_pair hP hπ₀ hl ω hF
  have h2 := h.condB_meas_flip hP hπ₀ l hF
  constructor
  · unfold condPair
    exact h.condB_meas_diag hP hπ₀ l h2 (fun ω x => (h1 ω).2 x)
  · intro ω
    unfold condPair
    exact (h.condB_OB hP hπ₀ hl (h1 ω)).2 ω

variable {l : ℕ} (hl : l ≤ r) {C D : ℝ} {F G : Branch M r × S → Branch M r × S → ℝ}
include hl

lemma HOK.condPair_add (hF : PB C F) (hG : PB D G) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => F x y + G x y) ω = condPair P π₀ H l F ω + condPair P π₀ H l G ω := by
  have := h.brM_prob hP hπ₀ hl ω
  rw [h.condPair_eq_prod hP hπ₀ hl ω (hF.add hG), h.condPair_eq_prod hP hπ₀ hl ω hF,
    h.condPair_eq_prod hP hπ₀ hl ω hG]
  exact integral_add (OB.integrable (C := C) ⟨hF.1, fun x => hF.2 x.1 x.2⟩ _)
    (OB.integrable (C := D) ⟨hG.1, fun x => hG.2 x.1 x.2⟩ _)

lemma HOK.condPair_const_mul (hF : PB C F) (c : ℝ) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => c * F x y) ω = c * condPair P π₀ H l F ω := by
  rw [h.condPair_eq_prod hP hπ₀ hl ω (hF.const_mul c), h.condPair_eq_prod hP hπ₀ hl ω hF]
  exact integral_const_mul _ _

lemma HOK.condPair_mono (hF : PB C F) (hG : PB D G) (hFG : ∀ x y, F x y ≤ G x y) (ω : Branch M r) :
    condPair P π₀ H l F ω ≤ condPair P π₀ H l G ω := by
  have := h.brM_prob hP hπ₀ hl ω
  rw [h.condPair_eq_prod hP hπ₀ hl ω hF, h.condPair_eq_prod hP hπ₀ hl ω hG]
  exact integral_mono (OB.integrable (C := C) ⟨hF.1, fun x => hF.2 x.1 x.2⟩ _)
    (OB.integrable (C := D) ⟨hG.1, fun x => hG.2 x.1 x.2⟩ _) fun x => hFG x.1 x.2

lemma HOK.condPair_const (c : ℝ) (ω : Branch M r) : condPair P π₀ H l (fun _ _ => c) ω = c := by
  simp only [condPair, h.condB_const hP hπ₀ hl]

lemma HOK.condPair_swap (hF : PB C F) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => F y x) ω = condPair P π₀ H l F ω := by
  have := h.brM_prob hP hπ₀ hl ω
  rw [h.condPair_eq_int hP hπ₀ hl ω hF.swap, h.condPair_eq_int hP hπ₀ hl ω hF]
  exact integral_integral_swap (OB.integrable (C := C) ⟨hF.swap.1, fun x => hF.2 x.2 x.1⟩ _)

omit hP hπ₀ h hl in
lemma tlt_exp (L φ : Branch M r → ℝ) :
    tlt P L φ = ∫ ω, exp (lgW P L (Icc 1 r) ω) * φ ω ∂brLaw P r := by simp only [tlt, prod_Wt]

omit hl in
lemma HOK.tlt_int {φ : Branch M r → ℝ} (hφ : OB C φ) :
    Integrable (fun ω => exp (lgW P (lfE π₀ H) (Icc 1 r) ω) * φ ω) (brLaw P r) := by
  simpa only [prod_Wt] using tlt_integrable h.hK hP (h.lfE_lip hπ₀) hφ.1 hφ.2

omit hl in
lemma HOK.tlt_add {φ ψ : Branch M r → ℝ} (hφ : OB C φ) (hψ : OB D ψ) :
    tlt P (lfE π₀ H) (fun ω => φ ω + ψ ω) = tlt P (lfE π₀ H) φ + tlt P (lfE π₀ H) ψ := by
  simp only [tlt_exp, mul_add]
  exact integral_add (h.tlt_int hP hπ₀ hφ) (h.tlt_int hP hπ₀ hψ)

omit h hP hπ₀ hl in
lemma tlt_const_mul (L φ : Branch M r → ℝ) (c : ℝ) : tlt P L (fun ω => c * φ ω) = c * tlt P L φ := by
  simp only [tlt_exp, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; ring)

omit hl in
lemma HOK.tlt_sum {ι : Type*} (I : Finset ι) {φ : ι → Branch M r → ℝ} {C : ι → ℝ} (hφ : ∀ i ∈ I, OB (C i) (φ i)) :
    tlt P (lfE π₀ H) (fun ω => ∑ i ∈ I, φ i ω) = ∑ i ∈ I, tlt P (lfE π₀ H) (φ i) := by
  simp only [tlt_exp, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => h.tlt_int hP hπ₀ (hφ i hi)

omit hl in
lemma HOK.tlt_mono {φ ψ : Branch M r → ℝ} (hφ : OB C φ) (hψ : OB D ψ) (hle : ∀ ω, φ ω ≤ ψ ω) :
    tlt P (lfE π₀ H) φ ≤ tlt P (lfE π₀ H) ψ := by
  simp only [tlt_exp]
  exact integral_mono (h.tlt_int hP hπ₀ hφ) (h.tlt_int hP hπ₀ hψ) fun ω =>
    mul_le_mul_of_nonneg_left (hle ω) (exp_pos _).le

omit hl in
lemma HOK.tlt_const (c : ℝ) : tlt P (lfE π₀ H) (fun _ => c) = c :=
  Cascade.tlt_const h.hK hP (h.lfE_lip hπ₀) c

lemma HOK.lev_add (hF : PB C F) (hG : PB D G) :
    lev P π₀ H l (fun x y => F x y + G x y) = lev P π₀ H l F + lev P π₀ H l G := by
  simp only [lev_eq_tlt]
  rw [← h.tlt_add hP hπ₀ (h.condPair_OB hP hπ₀ hl hF) (h.condPair_OB hP hπ₀ hl hG)]
  congr 1; funext ω; exact h.condPair_add hP hπ₀ hl hF hG ω

lemma HOK.lev_const_mul (hF : PB C F) (c : ℝ) :
    lev P π₀ H l (fun x y => c * F x y) = c * lev P π₀ H l F := by
  simp only [lev_eq_tlt, ← tlt_const_mul]
  congr 1; funext ω; exact h.condPair_const_mul hP hπ₀ hl hF c ω

lemma HOK.lev_sub (hF : PB C F) (hG : PB D G) :
    lev P π₀ H l (fun x y => F x y - G x y) = lev P π₀ H l F - lev P π₀ H l G := by
  have := h.lev_add hP hπ₀ hl hF (hG.const_mul (-1))
  rw [h.lev_const_mul hP hπ₀ hl hG] at this
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at this
  exact this

lemma HOK.lev_const (c : ℝ) : lev P π₀ H l (fun _ _ => c) = c := by
  have : condPair P π₀ H l (fun _ _ => c) = fun _ => c := funext fun ω => h.condPair_const hP hπ₀ hl c ω
  rw [lev_eq_tlt, this, h.tlt_const hP hπ₀]

lemma HOK.lev_mono (hF : PB C F) (hG : PB D G) (hFG : ∀ x y, F x y ≤ G x y) : lev P π₀ H l F ≤ lev P π₀ H l G :=
  h.tlt_mono hP hπ₀ (h.condPair_OB hP hπ₀ hl hF) (h.condPair_OB hP hπ₀ hl hG) (h.condPair_mono hP hπ₀ hl hF hG hFG)

lemma HOK.lev_swap (hF : PB C F) : lev P π₀ H l (fun x y => F y x) = lev P π₀ H l F := by
  simp only [lev_eq_tlt]
  congr 1; funext ω; exact h.condPair_swap hP hπ₀ hl hF ω

lemma HOK.lev_sum {ι : Type*} (I : Finset ι) {F : ι → Branch M r × S → Branch M r × S → ℝ} {C : ι → ℝ}
    (hF : ∀ i ∈ I, PB (C i) (F i)) :
    lev P π₀ H l (fun x y => ∑ i ∈ I, F i x y) = ∑ i ∈ I, lev P π₀ H l (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using h.lev_const hP hπ₀ hl 0
  | insert a I ha ih =>
    have h1 := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [h.lev_add hP hπ₀ hl (hF a (Finset.mem_insert_self _ _)) (PB.sum I h1), ih h1]

lemma HOK.lev_nonneg (hF : PB C F) (h0 : ∀ x y, 0 ≤ F x y) : 0 ≤ lev P π₀ H l F := by
  rw [← h.lev_const hP hπ₀ hl 0]
  exact h.lev_mono hP hπ₀ hl (PB.const 0) hF h0

/-- Cauchy–Schwarz against a function bounded by `B`: `|E⟨F G⟩_l| ≤ B √E⟨G²⟩_l` if `|F| ≤ B|G'|`, in the form used
below: if `|F| ≤ B u` with `u ≥ 0`, then `|E⟨F⟩_l| ≤ B √(E⟨u²⟩_l)`. -/
lemma HOK.lev_abs_le_sqrt (hF : PB C F) {u : Branch M r × S → Branch M r × S → ℝ} (hu : PB D u) {B : ℝ}
    (hB : 0 ≤ B) (hFu : ∀ x y, |F x y| ≤ B * u x y) :
    |lev P π₀ H l F| ≤ B * √(lev P π₀ H l fun x y => u x y ^ 2) := by
  set q := lev P π₀ H l fun x y => u x y ^ 2
  have hu2 : PB (D * D) fun x y => u x y ^ 2 := by simpa only [pow_two] using hu.mul hu
  have hq : 0 ≤ q := h.lev_nonneg hP hπ₀ hl hu2 fun _ _ => sq_nonneg _
  -- `(E⟨u⟩)² ≤ E⟨u²⟩`
  set m := lev P π₀ H l u with hm
  have hsq : m ^ 2 ≤ q := by
    have h1 : 0 ≤ lev P π₀ H l fun x y => (u x y ^ 2 + (-(2 * m)) * u x y) + m ^ 2 :=
      h.lev_nonneg hP hπ₀ hl ((hu2.add (hu.const_mul _)).add (PB.const _)) fun x y => by nlinarith [sq_nonneg (u x y - m)]
    rw [h.lev_add hP hπ₀ hl (hu2.add (hu.const_mul _)) (PB.const _), h.lev_add hP hπ₀ hl hu2 (hu.const_mul _),
      h.lev_const_mul hP hπ₀ hl hu, h.lev_const hP hπ₀ hl] at h1
    nlinarith
  have hmq : m ≤ √q := Real.le_sqrt_of_sq_le hsq
  have h2 : lev P π₀ H l F ≤ B * m := by
    rw [← h.lev_const_mul hP hπ₀ hl hu]
    exact h.lev_mono hP hπ₀ hl hF (hu.const_mul _) fun x y => (le_abs_self _).trans (hFu x y)
  have h3 : -(B * m) ≤ lev P π₀ H l F := by
    rw [← neg_mul, ← h.lev_const_mul hP hπ₀ hl hu]
    exact h.lev_mono hP hπ₀ hl (hu.const_mul _) hF fun x y => by linarith [neg_le_of_abs_le (hFu x y)]
  exact _root_.abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Tower property for two replicas: `Ẽ[⟨f⟩ Ẽ[g | 𝒢_l]] = E⟨f(x¹)g(x²)⟩_l`. -/
lemma HOK.tlt_mul_condB {f g : Branch M r × S → ℝ} (hf : OB C f) (hg : OB D g) :
    tlt P (lfE π₀ H) (fun ω => av π₀ H f ω * condB P π₀ H l g ω) = lev P π₀ H l fun x y => f x * g y := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hf' := hf.av h hπ₀
  have hg' := h.condB_OB hP hπ₀ hl hg
  have h1 : tlt P (lfE π₀ H) (fun ω => condB P π₀ H l g ω * dcond P (lfE π₀ H) l (av π₀ H f) ω) =
      tlt P (lfE π₀ H) fun ω => condB P π₀ H l g ω * av π₀ H f ω :=
    tilt_tower h.hK hP hL hf'.1 hg'.1 hf'.2 hg'.2 hl (dcond_upTo (av π₀ H g) l)
  have e : condPair P π₀ H l (fun x y => f x * g y) = fun ω => condB P π₀ H l g ω * dcond P (lfE π₀ H) l (av π₀ H f) ω := by
    funext ω
    have e1 : ∀ x, condB P π₀ H l (fun y => f x * g y) ω = condB P π₀ H l g ω * f x := fun x => by
      rw [h.condB_eq_int hP hπ₀ l ω (hg.const_mul (f x)), h.condB_eq_int hP hπ₀ l ω hg, integral_const_mul, mul_comm]
    simp only [condPair, e1]
    rw [h.condB_eq_int hP hπ₀ l ω (hf.const_mul _), integral_const_mul, ← h.condB_eq_int hP hπ₀ l ω hf, condB_eq (g := f)]
  rw [lev_eq_tlt, e, h1]
  congr 1; funext ω; ring

end Two

/-! ### Positivity, without any assumption -/

lemma condB_nonneg_of (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) {g : Branch M r × S → ℝ} (hg : ∀ x, 0 ≤ g x)
    (ω : Branch M r) : 0 ≤ condB P π₀ H l g ω := by
  refine integral_nonneg fun ω' => mul_nonneg ?_ (integral_nonneg fun s => hg _)
  rw [prod_Wt]; exact (exp_pos _).le

lemma lev_nonneg_of (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) {F : Branch M r × S → Branch M r × S → ℝ}
    (hF : ∀ x y, 0 ≤ F x y) : 0 ≤ lev P π₀ H l F := by
  have h1 : ∀ ω, 0 ≤ condPair P π₀ H l F ω := fun ω =>
    condB_nonneg_of π₀ H l (fun x => condB_nonneg_of π₀ H l (hF x) ω) ω
  refine integral_nonneg fun ω => mul_nonneg ?_ (h1 ω)
  rw [prod_Wt]; exact (exp_pos _).le

/-! ### Changing an exponent or an observable off a set of full measure -/

section Congr

variable {π₀ : Measure S} {H H' : Branch M r → S → ℝ}

lemma lfE_congr (hH : ∀ᵐ s ∂π₀, ∀ ω, H ω s = H' ω s) : lfE π₀ H = lfE π₀ H' := by
  funext ω
  simp only [lfE]
  exact congrArg log (integral_congr_ae (hH.mono fun s hs => by simp only [hs ω]))

lemma tilted_congr_ae (hH : ∀ᵐ s ∂π₀, ∀ ω, H ω s = H' ω s) (ω : Branch M r) : π₀.tilted (H ω) = π₀.tilted (H' ω) :=
  tilted_congr (hH.mono fun s hs => hs ω)

lemma av_congr (hH : ∀ᵐ s ∂π₀, ∀ ω, H ω s = H' ω s) {g g' : Branch M r × S → ℝ}
    (hg : ∀ᵐ s ∂π₀, ∀ ω, g (ω, s) = g' (ω, s)) : av π₀ H g = av π₀ H' g' := by
  funext ω
  simp only [av, ← tilted_congr_ae hH]
  exact integral_congr_ae ((tilted_absolutelyContinuous _ _).ae_le (hg.mono fun s hs => hs ω))

lemma condB_congr (hH : ∀ᵐ s ∂π₀, ∀ ω, H ω s = H' ω s) {g g' : Branch M r × S → ℝ}
    (hg : ∀ᵐ s ∂π₀, ∀ ω, g (ω, s) = g' (ω, s)) (l : ℕ) : condB P π₀ H l g = condB P π₀ H' l g' := by
  funext ω
  rw [condB_eq, condB_eq, lfE_congr hH, av_congr hH hg]

lemma condPair_congr (hH : ∀ᵐ s ∂π₀, ∀ ω, H ω s = H' ω s) {T : Set S} (hT : ∀ᵐ s ∂π₀, s ∈ T)
    {F F' : Branch M r × S → Branch M r × S → ℝ} (hF : ∀ x y, x.2 ∈ T → y.2 ∈ T → F x y = F' x y) (l : ℕ) :
    condPair P π₀ H l F = condPair P π₀ H' l F' := by
  funext ω
  refine congrFun (condB_congr (P := P) hH (hT.mono fun s hs ω' => ?_) l) ω
  exact congrFun (condB_congr (P := P) hH (hT.mono fun s' hs' ω'' => hF _ _ hs hs') l) ω

lemma lev_congr (hH : ∀ᵐ s ∂π₀, ∀ ω, H ω s = H' ω s) {T : Set S} (hT : ∀ᵐ s ∂π₀, s ∈ T)
    {F F' : Branch M r × S → Branch M r × S → ℝ} (hF : ∀ x y, x.2 ∈ T → y.2 ∈ T → F x y = F' x y) (l : ℕ) :
    lev P π₀ H l F = lev P π₀ H' l F' := by
  rw [lev_eq_tlt, lev_eq_tlt, lfE_congr hH, condPair_congr hH hT hF]

end Congr

end GaussianComparison.Cascade
