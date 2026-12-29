/-
Paper V: averages over a cascade in the recursive form (tools for `lem:cascade` (iii); no claim of the paper).

For a Lipschitz leaf `L` (`LipB`, see `RecLip.lean`) the tilted law of a branch has density `∏_{i=1}^r W_i = e^{G}` with
`G` Lipschitz. This file proves, for bounded measurable functions of the marks:

* `spl_mp`: two independent branches glued at depth `l` form a branch;
* `mass_one`: `E[W_{l+1}⋯W_r | 𝒢_l] = 1`;
* `tilt_tower`: `Ẽ[ψ Ẽ[φ|𝒢_l]] = Ẽ[ψ φ]` for `ψ` depending on the marks up to depth `l`;
* `tilt_sq_mono`: `Ẽ[Ẽ[φ|𝒢_l]²]` is non-decreasing in `l`;
* `level_psd`: the level averages of a Gram overlap are Gram matrices, positive semi-definite and non-decreasing.

Everything here is proved.
-/
import GaussianComparison.Cascade.RecLip
import GaussianComparison.Annealed.EfronStein

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianComparison.Cascade

variable {M S : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace S] {r : ℕ} {P : ℕ → Measure M}

/-! ### Gluing two branches -/

/-- The branch equal to `ω` where `q` holds and to `ω'` elsewhere. -/
def glue (q : Fin (r + 1) → Prop) [DecidablePred q] (x : Branch M r × Branch M r) : Branch M r :=
  fun i => if q i then x.1 i else x.2 i

lemma measurable_glue (q : Fin (r + 1) → Prop) [DecidablePred q] :
    Measurable (glue q : Branch M r × Branch M r → Branch M r) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : q i
  · simp only [glue, h, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [glue, h, ite_false]; exact (measurable_pi_apply i).comp measurable_snd

lemma glue_mp (hP : ExpMom P) (q : Fin (r + 1) → Prop) [DecidablePred q] :
    MeasurePreserving (glue q) ((brLaw P r).prod (brLaw P r)) (brLaw P r) := by
  have := hP.prob
  refine ⟨measurable_glue q, ?_⟩
  symm
  unfold brLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_glue q) (MeasurableSet.univ_pi hs)]
  have e : glue q ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if q i then s i else Set.univ) ×ˢ (Set.univ.pi fun i => if q i then Set.univ else s i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, glue]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> by_cases hq : q i <;> simp_all
    · rintro ⟨h1, h2⟩ i
      have h1 := h1 i
      have h2 := h2 i
      by_cases hq : q i <;> simp_all
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hq : q i <;> simp [hq]

lemma spl_eq_glue (ω ω' : Branch M r) (l : ℕ) :
    spl ω ω' l = glue (fun i : Fin (r + 1) => (i : ℕ) ≤ l) (ω, ω') := rfl

/-- Two independent branches glued at depth `l` form a branch. -/
lemma spl_mp (hP : ExpMom P) (l : ℕ) :
    MeasurePreserving (fun x : Branch M r × Branch M r => spl x.1 x.2 l) ((brLaw P r).prod (brLaw P r)) (brLaw P r) :=
  glue_mp hP _

lemma integral_spl (hP : ExpMom P) (l : ℕ) {f : Branch M r → ℝ} (hf : Integrable f (brLaw P r)) :
    ∫ ω, f ω ∂brLaw P r = ∫ ω, ∫ ω', f (spl ω ω' l) ∂brLaw P r ∂brLaw P r := by
  have := brLaw_prob (r := r) hP
  have hmp := spl_mp (r := r) hP l
  have hi : Integrable (fun x : Branch M r × Branch M r => f (spl x.1 x.2 l)) ((brLaw P r).prod (brLaw P r)) :=
    hmp.integrable_comp_of_integrable hf
  rw [← integral_prod _ hi]
  conv_lhs => rw [← hmp.map_eq]
  exact integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)

/-- One coordinate can be integrated first. -/
lemma integral_coord (hP : ExpMom P) (j : Fin (r + 1)) {f : Branch M r → ℝ} (hfm : Measurable f)
    (hf : Integrable f (brLaw P r)) :
    ∫ ω, f ω ∂brLaw P r = ∫ ω, ∫ z, f (Function.update ω j z) ∂P j ∂brLaw P r := by
  have := brLaw_prob (r := r) hP
  have := hP.prob
  have hmp := glue_mp (r := r) hP fun i => i = j
  have hg : ∀ x : Branch M r × Branch M r, glue (fun i => i = j) x = Function.update x.2 j (x.1 j) := by
    intro x; funext i
    by_cases h : i = j
    · subst h; simp [glue]
    · simp [glue, h]
  have hi : Integrable (fun x : Branch M r × Branch M r => f (glue (fun i => i = j) x))
      ((brLaw P r).prod (brLaw P r)) := hmp.integrable_comp_of_integrable hf
  have h1 : ∫ ω, f ω ∂brLaw P r =
      ∫ x, f (glue (fun i => i = j) x) ∂((brLaw P r).prod (brLaw P r)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hfm.aestronglyMeasurable
  rw [h1, integral_prod_symm _ hi]
  have hev : MeasurePreserving (Function.eval j) (brLaw P r) (P j) :=
    measurePreserving_eval (fun l : Fin (r + 1) => P l) j
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  simp only [hg]
  rw [← hev.map_eq]
  exact (integral_map hev.measurable.aemeasurable
    (hfm.comp (measurable_update ω')).aestronglyMeasurable).symm

/-! ### The tilted law -/

lemma LipB.mono {K K' : ℝ} (hKK : K ≤ K') {X : Branch M r → ℝ} (h : LipB K X) : LipB K' X := fun ω ω' =>
  (h ω ω').trans (by
    have := mul_le_mul_of_nonneg_right hKK (Finset.sum_nonneg fun i (_ : i ∈ univ) => norm_nonneg (ω i - ω' i))
    linarith)

/-- `log ∏_{i ∈ I} W_i = Σ_{i ∈ I} ζ_i (X_i − X_{i−1})`. -/
def lgW (P : ℕ → Measure M) (L : Branch M r → ℝ) (I : Finset ℕ) (ω : Branch M r) : ℝ :=
  ∑ i ∈ I, zt r i * (Xrec P L (r - i) ω - Xrec P L (r - i + 1) ω)

lemma prod_Wt (L : Branch M r → ℝ) (I : Finset ℕ) (ω : Branch M r) :
    ∏ i ∈ I, Wt P L i ω = Real.exp (lgW P L I ω) := by
  simp only [Wt, show gridZ r = zt r from rfl, lgW, Real.exp_sum]

/-- The Lipschitz constant of `lgW`. -/
def KW (r : ℕ) (K : ℝ) : ℝ := ∑ i ∈ Icc 1 r, zt r i * (2 * K)

lemma zt_nonneg (r l : ℕ) : 0 ≤ zt r l := mul_nonneg (Nat.cast_nonneg l) (dl_pos r).le

lemma KW_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ KW r K :=
  Finset.sum_nonneg fun i _ => mul_nonneg (zt_nonneg r i) (by positivity)

lemma lgW_lip {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ} (hL : LipB K L) {I : Finset ℕ}
    (hI : I ⊆ Icc 1 r) : LipB (KW r K) (lgW P L I) := by
  have h1 : LipB (∑ i ∈ I, zt r i * (2 * K)) (lgW P L I) := by
    intro ω ω'
    simp only [lgW]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_Icc.1 (hI hi)
    have a := hL.xrec hK hP (r - i) (by omega) ω ω'
    have b := hL.xrec hK hP (r - i + 1) (by omega) ω' ω
    have e : ∑ j, ‖ω' j - ω j‖ = ∑ j, ‖ω j - ω' j‖ := Finset.sum_congr rfl fun j _ => norm_sub_rev _ _
    rw [e] at b
    have := mul_le_mul_of_nonneg_left (add_le_add a b) (zt_nonneg r i)
    linarith
  exact h1.mono (Finset.sum_le_sum_of_subset_of_nonneg hI fun i _ _ => mul_nonneg (zt_nonneg r i) (by positivity))

lemma sum_spl_le (ω ω₁ ω₂ : Branch M r) (l : ℕ) :
    ∑ i, ‖spl ω ω₁ l i - spl ω ω₂ l i‖ ≤ ∑ i, ‖ω₁ i - ω₂ i‖ := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : (i : ℕ) ≤ l <;> simp [spl, h]

lemma LipB.spl {K : ℝ} (hK : 0 ≤ K) {X : Branch M r → ℝ} (h : LipB K X) (ω : Branch M r) (l : ℕ) :
    LipB K fun ω' => X (Cascade.spl ω ω' l) := fun ω₁ ω₂ =>
  (h _ _).trans (by
    have := mul_le_mul_of_nonneg_left (sum_spl_le ω ω₁ ω₂ l) hK
    linarith)

/-- `e^{G} φ` is integrable for `G` Lipschitz and `φ` bounded. -/
lemma integrable_exp_mul {K : ℝ} (hP : ExpMom P) {G : Branch M r → ℝ} (hG : LipB K G) {φ : Branch M r → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) :
    Integrable (fun ω => Real.exp (G ω) * φ ω) (brLaw P r) := by
  refine ((hG.integrable_exp hP 1).mul_const C).mono'
    ((Real.continuous_exp.comp hG.continuous).measurable.mul hφ).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
  exact mul_le_mul (Real.exp_le_exp.2 (le_abs_self _)) (hC ω) (abs_nonneg _) (Real.exp_pos _).le

/-- `φ` depends on the marks up to depth `l` only. -/
def UpTo (l : ℕ) (φ : Branch M r → ℝ) : Prop :=
  ∀ ω ω' : Branch M r, (∀ i : Fin (r + 1), (i : ℕ) ≤ l → ω i = ω' i) → φ ω = φ ω'

lemma spl_le (ω ω' : Branch M r) {l : ℕ} {i : Fin (r + 1)} (h : (i : ℕ) ≤ l) : spl ω ω' l i = ω i := by simp [spl, h]

lemma UpTo.spl {l : ℕ} {φ : Branch M r → ℝ} (h : UpTo l φ) (ω ω' : Branch M r) : φ (Cascade.spl ω ω' l) = φ ω :=
  h _ _ fun _ hi => spl_le ω ω' hi

lemma UpTo.mono {l l' : ℕ} (hl : l ≤ l') {φ : Branch M r → ℝ} (h : UpTo l φ) : UpTo l' φ :=
  fun ω ω' hω => h ω ω' fun i hi => hω i (hi.trans hl)

lemma xrec_upTo (L : Branch M r → ℝ) {i m : ℕ} (hm : m ≤ r) (hi : r - m ≤ i) : UpTo i (Xrec P L m) :=
  fun _ _ h => xrec_congr m hm fun j hj => h j (hj.trans hi)

lemma lgW_upTo (L : Branch M r → ℝ) {I : Finset ℕ} {l : ℕ} (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ l) (hl : l ≤ r) :
    UpTo l (lgW P L I) := by
  intro ω ω' h
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := hI i hi
  rw [xrec_upTo L (i := l) (m := r - i) (by omega) (by omega) ω ω' h,
    xrec_upTo L (i := l) (m := r - i + 1) (by omega) (by omega) ω ω' h]

/-- The recursion, indexed by the depth. -/
lemma xrec_depth (L : Branch M r → ℝ) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) (ω : Branch M r) :
    Xrec P L (r - i + 1) ω = (zt r i)⁻¹ * log (∫ z, Real.exp (zt r i *
      Xrec P L (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z)) ∂P i) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, m < r ∧ i = r - m := ⟨r - i, by omega, by omega⟩
  have : r - (r - m) = m := by omega
  rw [this]; rfl

/-- `E_i W_i = 1`. -/
lemma integral_Wt {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ} (hL : LipB K L) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ r) (ω : Branch M r) :
    ∫ z, Wt P L i (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z) ∂P i = 1 := by
  have := hP.prob i
  have hζ := zt_pos (r := r) (l := i) (by omega)
  have hint := (hL.xrec hK hP (r - i) (by omega)).integrable_exp_update hK hP (zt r i) ω ⟨i, Nat.lt_succ_of_le hi⟩ i
  have hpos := integral_exp_pos hint
  have e : ∀ z, Wt P L i (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z) =
      Real.exp (zt r i * Xrec P L (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z)) *
        (∫ z, Real.exp (zt r i * Xrec P L (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z)) ∂P i)⁻¹ := by
    intro z
    have hx : Xrec P L (r - i + 1) (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z) = Xrec P L (r - i + 1) ω := by
      refine xrec_congr _ (by omega) fun j hj => Function.update_of_ne ?_ _ _
      intro hji; rw [hji] at hj; simp only at hj; omega
    rw [Wt, show gridZ r = zt r from rfl, hx, xrec_depth L h1 hi, mul_sub, ← mul_assoc, mul_inv_cancel₀ hζ.ne', one_mul, Real.exp_sub,
      Real.exp_log hpos, div_eq_mul_inv]
  simp only [e]
  rw [integral_mul_const, mul_inv_cancel₀ hpos.ne']

lemma exp_lgW_succ (L : Branch M r → ℝ) {l m : ℕ} (hlm : l ≤ m) (η : Branch M r) :
    Real.exp (lgW P L (Ioc l (m + 1)) η) = Wt P L (m + 1) η * Real.exp (lgW P L (Ioc l m) η) := by
  have hins : Ioc l (m + 1) = insert (m + 1) (Ioc l m) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hni : m + 1 ∉ Ioc l m := by simp
  rw [← prod_Wt, hins, Finset.prod_insert hni, prod_Wt]

lemma lgW_update (L : Branch M r → ℝ) {l m : ℕ} (hm : m < r) (η : Branch M r) (z : M) :
    lgW P L (Ioc l m) (Function.update η ⟨m + 1, by omega⟩ z) = lgW P L (Ioc l m) η := by
  refine lgW_upTo L (l := m) (fun i hi => ?_) hm.le _ _ fun i hi => Function.update_of_ne ?_ _ _
  · have := Finset.mem_Ioc.1 hi; omega
  · intro h; rw [h] at hi; simp only at hi; omega

lemma spl_update (ω ω' : Branch M r) {l m : ℕ} (hlm : l ≤ m) (hm : m < r) (z : M) :
    spl ω (Function.update ω' ⟨m + 1, by omega⟩ z) l = Function.update (spl ω ω' l) ⟨m + 1, by omega⟩ z := by
  funext i
  by_cases hi : i = ⟨m + 1, by omega⟩
  · subst hi; simp [spl, show ¬ (m + 1 ≤ l) by omega]
  · simp [spl, hi]

/-- `E[W_{l+1}⋯W_m | 𝒢_l] = 1`. -/
lemma mass_one {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ} (hL : LipB K L) (ω : Branch M r) (l : ℕ) :
    ∀ m, l ≤ m → m ≤ r → ∫ ω', Real.exp (lgW P L (Ioc l m) (spl ω ω' l)) ∂brLaw P r = 1 := by
  have := brLaw_prob (r := r) hP
  intro m hlm
  induction m, hlm using Nat.le_induction with
  | base => intro _; simp [lgW]
  | succ m hlm ih =>
    intro hm
    have hsub : Ioc l (m + 1) ⊆ Icc 1 r := fun i hi => by
      have := Finset.mem_Ioc.1 hi; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hlip := (lgW_lip hK hP hL hsub).spl (KW_nonneg hK) ω l
    have hint : Integrable (fun ω' => Real.exp (lgW P L (Ioc l (m + 1)) (spl ω ω' l))) (brLaw P r) := by
      simpa using integrable_exp_mul hP hlip (φ := fun _ => 1) measurable_const (C := 1) (by simp)
    rw [integral_coord hP ⟨m + 1, by omega⟩ (f := fun ω' => Real.exp (lgW P L (Ioc l (m + 1)) (spl ω ω' l)))
      (Real.continuous_exp.comp hlip.continuous).measurable hint, ← ih (by omega)]
    refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
    have e : ∀ z, Real.exp (lgW P L (Ioc l (m + 1)) (spl ω (Function.update ω' ⟨m + 1, by omega⟩ z) l)) =
        Wt P L (m + 1) (Function.update (spl ω ω' l) ⟨m + 1, by omega⟩ z) *
          Real.exp (lgW P L (Ioc l m) (spl ω ω' l)) := fun z => by
      rw [spl_update ω ω' hlm (by omega), exp_lgW_succ L hlm, lgW_update L (by omega)]
    simp only [e]
    rw [integral_mul_const, integral_Wt hK hP hL (by omega) hm, one_mul]

/-- `Ẽ[φ | 𝒢_l]` for a function `φ` of the marks. -/
def dcond (P : ℕ → Measure M) (L : Branch M r → ℝ) (l : ℕ) (φ : Branch M r → ℝ) (ω : Branch M r) : ℝ :=
  ∫ ω', (∏ i ∈ Ioc l r, Wt P L i (spl ω ω' l)) * φ (spl ω ω' l) ∂brLaw P r

/-- `Ẽ φ`. -/
def tlt (P : ℕ → Measure M) (L : Branch M r → ℝ) (φ : Branch M r → ℝ) : ℝ :=
  ∫ ω, (∏ i ∈ Icc 1 r, Wt P L i ω) * φ ω ∂brLaw P r

lemma Ioc_sub (l r : ℕ) : Ioc l r ⊆ Icc 1 r := fun i hi => by
  have := Finset.mem_Ioc.1 hi; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

section Cond

variable {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : Branch M r → ℝ} (hL : LipB K L)

include hK hP hL

lemma dcond_integrable {φ : Branch M r → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) (l : ℕ)
    (ω : Branch M r) :
    Integrable (fun ω' => (∏ i ∈ Ioc l r, Wt P L i (spl ω ω' l)) * φ (spl ω ω' l)) (brLaw P r) := by
  simp only [prod_Wt]
  have hm : Measurable fun ω' : Branch M r => spl ω ω' l := by
    have : (fun ω' : Branch M r => spl ω ω' l) = fun ω' => glue (fun i : Fin (r + 1) => (i : ℕ) ≤ l) (ω, ω') := rfl
    rw [this]; exact (measurable_glue _).comp measurable_prodMk_left
  exact integrable_exp_mul hP ((lgW_lip hK hP hL (Ioc_sub l r)).spl (KW_nonneg hK) ω l) (hφ.comp hm) fun _ => hC _

lemma tlt_integrable {φ : Branch M r → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) :
    Integrable (fun ω => (∏ i ∈ Icc 1 r, Wt P L i ω) * φ ω) (brLaw P r) := by
  simp only [prod_Wt]
  exact integrable_exp_mul hP (lgW_lip hK hP hL subset_rfl) hφ hC

lemma dcond_measurable {φ : Branch M r → ℝ} (hφ : Measurable φ) (l : ℕ) : Measurable (dcond P L l φ) := by
  have := brLaw_prob (r := r) hP
  have hm : Measurable fun x : Branch M r × Branch M r => spl x.1 x.2 l := measurable_glue _
  have hG := (Real.continuous_exp.comp (lgW_lip hK hP hL (Ioc_sub l r)).continuous).measurable
  have : Measurable fun x : Branch M r × Branch M r =>
      (∏ i ∈ Ioc l r, Wt P L i (spl x.1 x.2 l)) * φ (spl x.1 x.2 l) := by
    simp only [prod_Wt]
    exact (hG.comp hm).mul (hφ.comp hm)
  exact (this.stronglyMeasurable.integral_prod_right' (ν := brLaw P r)).measurable

lemma dcond_one {l : ℕ} (hl : l ≤ r) (ω : Branch M r) (c : ℝ) : dcond P L l (fun _ => c) ω = c := by
  simp only [dcond, prod_Wt]
  rw [integral_mul_const, mass_one hK hP hL ω l r hl le_rfl, one_mul]

lemma dcond_mono {φ ψ : Branch M r → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) {C D : ℝ} (hC : ∀ ω, |φ ω| ≤ C)
    (hD : ∀ ω, |ψ ω| ≤ D) (h : ∀ ω, φ ω ≤ ψ ω) (l : ℕ) (ω : Branch M r) : dcond P L l φ ω ≤ dcond P L l ψ ω := by
  refine integral_mono (dcond_integrable hK hP hL hφ hC l ω) (dcond_integrable hK hP hL hψ hD l ω) fun ω' => ?_
  refine mul_le_mul_of_nonneg_left (h _) ?_
  rw [prod_Wt]; exact (Real.exp_pos _).le

lemma dcond_bdd {φ : Branch M r → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) {l : ℕ} (hl : l ≤ r)
    (ω : Branch M r) : |dcond P L l φ ω| ≤ C := by
  have hC' : ∀ c : ℝ, ∀ _ : Branch M r, |c| ≤ |c| := fun _ _ => le_rfl
  rw [abs_le]
  constructor
  · rw [← dcond_one hK hP hL hl ω (-C)]
    exact dcond_mono hK hP hL measurable_const hφ (hC' _) hC (fun ω => (abs_le.1 (hC ω)).1) l ω
  · rw [← dcond_one hK hP hL hl ω C]
    exact dcond_mono hK hP hL hφ measurable_const hC (hC' _) (fun ω => (abs_le.1 (hC ω)).2) l ω

omit hK hP hL in
lemma dcond_upTo (φ : Branch M r → ℝ) (l : ℕ) : UpTo l (dcond P L l φ) := by
  intro ω ω' h
  have : ∀ η, spl ω η l = spl ω' η l := fun η => by
    funext i
    by_cases hi : (i : ℕ) ≤ l
    · simp [spl, hi, h i hi]
    · simp [spl, hi]
  simp only [dcond, this]

omit hK hP hL in
lemma dcond_of_upTo_mul {ψ φ : Branch M r → ℝ} {l : ℕ} (hψ : UpTo l ψ) (ω : Branch M r) :
    dcond P L l (fun ω => ψ ω * φ ω) ω = ψ ω * dcond P L l φ ω := by
  simp only [dcond, hψ.spl]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω' => by dsimp only; ring)

/-- `Ẽ φ = E[W_1⋯W_l Ẽ[φ | 𝒢_l]]`. -/
lemma tlt_eq {φ : Branch M r → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) {l : ℕ} (hl : l ≤ r) :
    tlt P L φ = ∫ ω, Real.exp (lgW P L (Icc 1 l) ω) * dcond P L l φ ω ∂brLaw P r := by
  rw [tlt, integral_spl hP l (tlt_integrable hK hP hL hφ hC)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [dcond]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  have hun : Icc 1 r = Icc 1 l ∪ Ioc l r := by ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdis : Disjoint (Icc 1 l) (Ioc l r) := Finset.disjoint_left.2 fun i h1 h2 => by
    have := Finset.mem_Icc.1 h1; have := Finset.mem_Ioc.1 h2; omega
  dsimp only
  rw [hun, Finset.prod_union hdis, prod_Wt (I := Icc 1 l),
    (lgW_upTo L (I := Icc 1 l) (l := l) (fun i hi => Finset.mem_Icc.1 hi) hl).spl, mul_assoc]

/-- **Tower property**: `Ẽ[ψ Ẽ[φ | 𝒢_l]] = Ẽ[ψ φ]` for bounded `φ, ψ`, with `ψ` depending on `𝒢_l` only. -/
lemma tilt_tower {φ ψ : Branch M r → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) {C D : ℝ} (hC : ∀ ω, |φ ω| ≤ C)
    (hD : ∀ ω, |ψ ω| ≤ D) {l : ℕ} (hl : l ≤ r) (hψl : UpTo l ψ) :
    tlt P L (fun ω => ψ ω * dcond P L l φ ω) = tlt P L fun ω => ψ ω * φ ω := by
  have hb : ∀ {a b : Branch M r → ℝ} {A B : ℝ}, (∀ ω, |a ω| ≤ A) → (∀ ω, |b ω| ≤ B) → ∀ ω, |a ω * b ω| ≤ A * B :=
    fun ha hb ω => by
      rw [abs_mul]; exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) ((abs_nonneg _).trans (ha ω))
  have hdm := dcond_measurable hK hP hL hφ l
  have hdb := dcond_bdd hK hP hL hφ hC hl
  rw [tlt_eq hK hP hL (φ := fun ω => ψ ω * dcond P L l φ ω) (hψ.mul hdm) (hb hD hdb) hl,
    tlt_eq hK hP hL (φ := fun ω => ψ ω * φ ω) (hψ.mul hφ) (hb hD hC) hl]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  have h1 : dcond P L l (dcond P L l φ) ω = dcond P L l φ ω := by
    have := dcond_of_upTo_mul (P := P) (L := L) (φ := fun _ => 1) (dcond_upTo (P := P) (L := L) φ l) ω
    simpa only [mul_one, dcond_one hK hP hL hl ω 1] using this
  rw [dcond_of_upTo_mul hψl, dcond_of_upTo_mul hψl, h1]

/-- **Monotonicity**: `Ẽ[Ẽ[φ | 𝒢_l]²] ≤ Ẽ[Ẽ[φ | 𝒢_{l+1}]²]`. -/
lemma tilt_sq_mono {φ : Branch M r → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) {l l' : ℕ} (hll : l ≤ l')
    (hl : l' ≤ r) : tlt P L (fun ω => dcond P L l φ ω ^ 2) ≤ tlt P L fun ω => dcond P L l' φ ω ^ 2 := by
  set a := dcond P L l φ
  set b := dcond P L l' φ
  have ham : Measurable a := dcond_measurable hK hP hL hφ l
  have hbm : Measurable b := dcond_measurable hK hP hL hφ l'
  have hab : ∀ ω, |a ω| ≤ C := dcond_bdd hK hP hL hφ hC (hll.trans hl)
  have hbb : ∀ ω, |b ω| ≤ C := dcond_bdd hK hP hL hφ hC hl
  have hal : UpTo l a := dcond_upTo φ l
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h1 : tlt P L (fun ω => a ω * b ω) = tlt P L fun ω => a ω * φ ω :=
    tilt_tower hK hP hL hφ ham hC hab hl (hal.mono hll)
  have h2 : tlt P L (fun ω => a ω * a ω) = tlt P L fun ω => a ω * φ ω :=
    tilt_tower hK hP hL hφ ham hC hab (hll.trans hl) hal
  have hb : ∀ {a b : Branch M r → ℝ}, (∀ ω, |a ω| ≤ C) → (∀ ω, |b ω| ≤ C) → ∀ ω, |a ω * b ω| ≤ C * C :=
    fun ha hb ω => by rw [abs_mul]; exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) hC0
  have iab := tlt_integrable hK hP hL (φ := fun ω => a ω * b ω) (ham.mul hbm) (hb hab hbb)
  have iaa := tlt_integrable hK hP hL (φ := fun ω => a ω * a ω) (ham.mul ham) (hb hab hab)
  have ibb := tlt_integrable hK hP hL (φ := fun ω => b ω * b ω) (hbm.mul hbm) (hb hbb hbb)
  have key : 0 ≤ ∫ ω, ((∏ i ∈ Icc 1 r, Wt P L i ω) * (b ω * b ω) + (∏ i ∈ Icc 1 r, Wt P L i ω) * (a ω * a ω) -
      2 * ((∏ i ∈ Icc 1 r, Wt P L i ω) * (a ω * b ω))) ∂brLaw P r := by
    refine integral_nonneg fun ω => ?_
    have : (∏ i ∈ Icc 1 r, Wt P L i ω) * (b ω * b ω) + (∏ i ∈ Icc 1 r, Wt P L i ω) * (a ω * a ω) -
      2 * ((∏ i ∈ Icc 1 r, Wt P L i ω) * (a ω * b ω)) = (∏ i ∈ Icc 1 r, Wt P L i ω) * (b ω - a ω) ^ 2 := by ring
    dsimp only
    rw [this, prod_Wt]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have e1 := integral_sub (ibb.add iaa) (iab.const_mul 2)
  have e2 := integral_add ibb iaa
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_const_mul] at key
  simp only [tlt, pow_two] at h1 h2 ⊢
  linarith

end Cond

/-! ### Gibbs averages at the leaves, and the level averages of a Gram overlap -/

/-- The Gibbs average of `g(ω, ·)` at the leaf with marks `ω`. -/
def av (π₀ : Measure S) (H : Branch M r → S → ℝ) (g : Branch M r × S → ℝ) (ω : Branch M r) : ℝ :=
  ∫ s, g (ω, s) ∂π₀.tilted (H ω)

/-- An observable of one replica that is bounded by `C` for `π₀`-almost every `s`, with a measurable Gibbs average. -/
structure Nice (π₀ : Measure S) (H : Branch M r → S → ℝ) (C : ℝ) (g : Branch M r × S → ℝ) : Prop where
  sm : ∀ ω, AEStronglyMeasurable (fun s => g (ω, s)) π₀
  bd : ∀ ω, ∀ᵐ s ∂π₀, |g (ω, s)| ≤ C
  meas : Measurable (av π₀ H g)

section Level

variable {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {π₀ : Measure S} (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
  (hint : ∀ ω, Integrable (fun s => Real.exp (H ω s)) π₀) (hL : LipB K (lfE π₀ H))

include hπ₀ hint in
lemma tilted_prob (ω : Branch M r) : IsProbabilityMeasure (π₀.tilted (H ω)) :=
  have : NeZero π₀ := ⟨hπ₀⟩
  isProbabilityMeasure_tilted (hint ω)

include hπ₀ hint in
lemma Nice.integrable {C : ℝ} {g : Branch M r × S → ℝ} (hg : Nice π₀ H C g) (ω : Branch M r) :
    Integrable (fun s => g (ω, s)) (π₀.tilted (H ω)) := by
  have := tilted_prob hπ₀ hint ω
  exact (integrable_const C).mono' ((hg.sm ω).mono_ac (tilted_absolutelyContinuous _ _))
    ((tilted_absolutelyContinuous _ _).ae_le (hg.bd ω))

include hπ₀ hint in
lemma Nice.abs_av_le {C : ℝ} {g : Branch M r × S → ℝ} (hg : Nice π₀ H C g) (ω : Branch M r) :
    |av π₀ H g ω| ≤ C := by
  have := tilted_prob hπ₀ hint ω
  have h := norm_integral_le_of_norm_le_const (μ := π₀.tilted (H ω)) (f := fun s => g (ω, s)) (C := C)
    ((tilted_absolutelyContinuous _ _).ae_le (hg.bd ω))
  simpa [av] using h

include hπ₀ hint in
lemma av_sum {ι : Type*} (I : Finset ι) (w : ι → ℝ) {C : ℝ} {g : ι → Branch M r × S → ℝ}
    (hg : ∀ a ∈ I, Nice π₀ H C (g a)) (ω : Branch M r) :
    av π₀ H (fun x => ∑ a ∈ I, w a * g a x) ω = ∑ a ∈ I, w a * av π₀ H (g a) ω := by
  simp only [av]
  rw [integral_finsetSum _ fun a ha => ((hg a ha).integrable hπ₀ hint ω).const_mul _]
  simp only [integral_const_mul]

include hπ₀ hint in
lemma Nice.sum {ι : Type*} (I : Finset ι) (w : ι → ℝ) {C : ℝ} {g : ι → Branch M r × S → ℝ}
    (hg : ∀ a ∈ I, Nice π₀ H C (g a)) : Nice π₀ H (∑ a ∈ I, |w a| * C) (fun x => ∑ a ∈ I, w a * g a x) where
  sm ω := Finset.aestronglyMeasurable_fun_sum _ fun a ha => ((hg a ha).sm ω).const_mul _
  bd ω := by
    have := (Filter.eventually_all_finset I).2 fun a ha => (hg a ha).bd ω
    filter_upwards [this] with s hs
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs a ha) (abs_nonneg _)
  meas := by
    have : av π₀ H (fun x => ∑ a ∈ I, w a * g a x) = fun ω => ∑ a ∈ I, w a * av π₀ H (g a) ω :=
      funext fun ω => av_sum hπ₀ hint I w hg ω
    rw [this]
    exact Finset.measurable_fun_sum _ fun a ha => (hg a ha).meas.const_mul _

lemma condB_eq (l : ℕ) (g : Branch M r × S → ℝ) (ω : Branch M r) :
    condB P π₀ H l g ω = dcond P (lfE π₀ H) l (av π₀ H g) ω := rfl

include hK hP hπ₀ hint hL

lemma condB_sum {ι : Type*} (I : Finset ι) (w : ι → ℝ) {C : ℝ} {g : ι → Branch M r × S → ℝ}
    (hg : ∀ a ∈ I, Nice π₀ H C (g a)) (l : ℕ) (ω : Branch M r) :
    condB P π₀ H l (fun x => ∑ a ∈ I, w a * g a x) ω = ∑ a ∈ I, w a * condB P π₀ H l (g a) ω := by
  simp only [condB_eq, dcond, av_sum hπ₀ hint I w hg]
  have e : ∀ ω', (∏ i ∈ Ioc l r, Wt P (lfE π₀ H) i (spl ω ω' l)) * ∑ a ∈ I, w a * av π₀ H (g a) (spl ω ω' l) =
      ∑ a ∈ I, w a * ((∏ i ∈ Ioc l r, Wt P (lfE π₀ H) i (spl ω ω' l)) * av π₀ H (g a) (spl ω ω' l)) := fun ω' => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun a ha =>
    (dcond_integrable hK hP hL (hg a ha).meas ((hg a ha).abs_av_le hπ₀ hint) l ω).const_mul _]
  simp only [integral_const_mul]

omit hK hP hπ₀ hint hL in
/-- Gibbs averages of jointly measurable observables are measurable. -/
lemma av_measurable [SFinite π₀] (hH : Measurable (Function.uncurry H)) {g : Branch M r × S → ℝ} (hg : Measurable g) :
    Measurable (av π₀ H g) := by
  have h1 : Measurable fun ω : Branch M r => ∫ s, Real.exp (H ω s) ∂π₀ :=
    (hH.exp.stronglyMeasurable.integral_prod_right' (ν := π₀)).measurable
  have h2 : Measurable fun x : Branch M r × S => Real.exp (H x.1 x.2) / (∫ s, Real.exp (H x.1 s) ∂π₀) * g x :=
    (hH.exp.div (h1.comp measurable_fst)).mul hg
  have e : av π₀ H g = fun ω => ∫ s, Real.exp (H ω s) / (∫ s, Real.exp (H ω s) ∂π₀) * g (ω, s) ∂π₀ := by
    funext ω; simp only [av, integral_tilted, smul_eq_mul]
  rw [e]
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := π₀)).measurable

variable {m k : ℕ} {C c : ℝ} {f : Branch M r × S → Matrix (Fin m) (Fin k) ℝ}
  (hf : ∀ a i, Nice π₀ H C fun x => f x a i)

include hf

/-- Given `𝒢_l`, the average of a Gram overlap of two replicas is the Gram matrix of the conditional mean. -/
lemma condPair_gram (l : ℕ) (ω : Branch M r) (i j : Fin k) :
    condPair P π₀ H l (fun x y => c⁻¹ * ∑ a, f x a i * f y a j) ω =
      c⁻¹ * ∑ a, condB P π₀ H l (fun x => f x a i) ω * condB P π₀ H l (fun x => f x a j) ω := by
  have h1 : ∀ x, condB P π₀ H l (fun y => c⁻¹ * ∑ a, f x a i * f y a j) ω =
      ∑ a, (c⁻¹ * condB P π₀ H l (fun x => f x a j) ω) * f x a i := fun x => by
    have : (fun y => c⁻¹ * ∑ a, f x a i * f y a j) = fun y => ∑ a, (c⁻¹ * f x a i) * f y a j := by
      funext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, condB_sum hK hP hπ₀ hint hL _ _ fun a _ => hf a j]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [condPair, h1]
  rw [condB_sum hK hP hπ₀ hint hL _ _ fun a _ => hf a i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The quadratic form of a level average. -/
lemma lev_quad {l : ℕ} (hl : l ≤ r) (v : Fin k → ℝ) :
    ∑ i, ∑ j, v i * lev P π₀ H l (fun x y => c⁻¹ * ∑ a, f x a i * f y a j) * v j =
      c⁻¹ * ∑ a, tlt P (lfE π₀ H) fun ω =>
        dcond P (lfE π₀ H) l (av π₀ H fun x => ∑ i, v i * f x a i) ω ^ 2 := by
  set D : Fin m → Fin k → Branch M r → ℝ := fun a i => condB P π₀ H l (fun x => f x a i) with hD
  have hDm : ∀ a i, Measurable (D a i) := fun a i => dcond_measurable hK hP hL (hf a i).meas l
  have hDb : ∀ a i ω, |D a i ω| ≤ C := fun a i => dcond_bdd hK hP hL (hf a i).meas ((hf a i).abs_av_le hπ₀ hint) hl
  have hint2 : ∀ a i j, Integrable (fun ω => (∏ i ∈ Icc 1 r, Wt P (lfE π₀ H) i ω) * (D a i ω * D a j ω)) (brLaw P r) :=
    fun a i j => tlt_integrable hK hP hL (φ := fun ω => D a i ω * D a j ω) ((hDm a i).mul (hDm a j)) (C := C * C)
      fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hDb a i ω) (hDb a j ω) (abs_nonneg _) ((abs_nonneg _).trans (hDb a i ω))
  have h1 : ∀ i j, lev P π₀ H l (fun x y => c⁻¹ * ∑ a, f x a i * f y a j) =
      ∑ a, c⁻¹ * tlt P (lfE π₀ H) fun ω => D a i ω * D a j ω := fun i j => by
    simp only [lev, condPair_gram hK hP hπ₀ hint hL hf, tlt]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun a _ => (hint2 a i j).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [hD]; ring
  have h2 : ∀ a, tlt P (lfE π₀ H) (fun ω => dcond P (lfE π₀ H) l (av π₀ H fun x => ∑ i, v i * f x a i) ω ^ 2) =
      ∑ i, ∑ j, v i * v j * tlt P (lfE π₀ H) fun ω => D a i ω * D a j ω := fun a => by
    simp only [← condB_eq, condB_sum hK hP hπ₀ hint hL _ _ fun i _ => hf a i, tlt]
    simp only [← integral_const_mul]
    simp only [← integral_finsetSum _ fun j _ => (hint2 a _ j).const_mul _]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint2 a i j).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hD]; ring
  have h3 : ∀ i j, v i * lev P π₀ H l (fun x y => c⁻¹ * ∑ a, f x a i * f y a j) * v j =
      ∑ a, c⁻¹ * (v i * v j * tlt P (lfE π₀ H) fun ω => D a i ω * D a j ω) := fun i j => by
    rw [h1, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h3, h2]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma lev_symm (l : ℕ) (i j : Fin k) :
    lev P π₀ H l (fun x y => c⁻¹ * ∑ a, f x a i * f y a j) = lev P π₀ H l (fun x y => c⁻¹ * ∑ a, f x a j * f y a i) := by
  simp only [lev, condPair_gram hK hP hπ₀ hint hL hf]
  simp only [mul_comm]

omit hK hP hπ₀ hint hL hf in
lemma psd_of_quad {A : Matrix (Fin k) (Fin k) ℝ} (hs : ∀ i j, A i j = A j i)
    (hq : ∀ v : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, v i * A i j * v j) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_) fun v => ?_
  · simpa using hs j i
  · have := hq v
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    simpa only [mul_assoc] using this

omit hK hP hL hf in
include hπ₀ hint in
/-- Jensen's inequality at a leaf. -/
lemma av_sq_le {C : ℝ} {g : Branch M r × S → ℝ} (hg : Nice π₀ H C g) (ω : Branch M r) :
    av π₀ H g ω ^ 2 ≤ ∫ s, g (ω, s) ^ 2 ∂π₀.tilted (H ω) := by
  have := tilted_prob hπ₀ hint ω
  have hbd := (tilted_absolutelyContinuous π₀ (H ω)).ae_le (hg.bd ω)
  exact _root_.GaussianComparison.Annealed.ES.sq_integral_le (MemLp.of_bound ((hg.sm ω).mono_ac (tilted_absolutelyContinuous _ _)) C hbd)

omit hK hP hπ₀ hint hL hf in
lemma dcond_top (L φ : Branch M r → ℝ) (hP : ExpMom P) (ω : Branch M r) : dcond P L r φ ω = φ ω := by
  have := brLaw_prob (r := r) hP
  have h : ∀ ω', spl ω ω' r = ω := fun ω' => funext fun i => spl_le ω ω' (by have := i.2; omega)
  simp [dcond, h]

omit hπ₀ hint hf in
lemma tlt_const (C : ℝ) : tlt P (lfE π₀ H) (fun _ => C) = C := by
  have := brLaw_prob (r := r) hP
  rw [tlt_eq hK hP hL measurable_const (C := |C|) (fun _ => le_rfl) (Nat.zero_le r)]
  simp only [dcond_one hK hP hL (Nat.zero_le r)]
  simp [lgW]

/-- **The level averages of a Gram overlap** `c⁻¹ f(x¹)ᵀf(x²)` are positive semi-definite, non-decreasing in the level,
and at most `Q` if `f(x)ᵀf(x) ⪯ cQ` for almost every `x`. -/
theorem level_psd (hc : 0 < c) {Q : Matrix (Fin k) (Fin k) ℝ} (hQs : ∀ i j, Q i j = Q j i)
    (hQ : ∀ ω, ∀ᵐ s ∂π₀, ∀ v : Fin k → ℝ, ∑ a, (∑ i, v i * f (ω, s) a i) ^ 2 ≤ c * ∑ i, ∑ j, v i * Q i j * v j)
    (R : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (hR : ∀ l i j, R l i j = lev P π₀ H l fun x y => c⁻¹ * ∑ a, f x a i * f y a j) :
    (R 0).PosSemidef ∧ (∀ l < r, (R (l + 1) - R l).PosSemidef) ∧ (Q - R r).PosSemidef := by
  have hsym : ∀ l i j, R l i j = R l j i := fun l i j => by rw [hR, hR, lev_symm hK hP hπ₀ hint hL hf]
  have hquad : ∀ l ≤ r, ∀ v : Fin k → ℝ, ∑ i, ∑ j, v i * R l i j * v j = c⁻¹ * ∑ a, tlt P (lfE π₀ H) fun ω =>
      dcond P (lfE π₀ H) l (av π₀ H fun x => ∑ i, v i * f x a i) ω ^ 2 := fun l hl v => by
    simp only [hR]; exact lev_quad hK hP hπ₀ hint hL hf hl v
  have hN : ∀ (v : Fin k → ℝ) a, Nice π₀ H (∑ i, |v i| * C) fun x => ∑ i, v i * f x a i := fun v a =>
    Nice.sum hπ₀ hint univ v fun i _ => hf a i
  have hci : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
  refine ⟨psd_of_quad (hsym 0) fun v => ?_, fun l hl => psd_of_quad (fun i j => ?_) fun v => ?_,
    psd_of_quad (fun i j => ?_) fun v => ?_⟩
  · rw [hquad 0 (Nat.zero_le r) v]
    refine mul_nonneg hci (Finset.sum_nonneg fun a _ => integral_nonneg fun ω => ?_)
    rw [prod_Wt]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · simp only [Matrix.sub_apply, hsym _ i j]
  · have e : ∑ i, ∑ j, v i * (R (l + 1) - R l) i j * v j =
        ∑ i, ∑ j, v i * R (l + 1) i j * v j - ∑ i, ∑ j, v i * R l i j * v j := by
      simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e, hquad (l + 1) hl v, hquad l hl.le v, ← mul_sub, ← Finset.sum_sub_distrib]
    exact mul_nonneg hci (Finset.sum_nonneg fun a _ => sub_nonneg.2
      (tilt_sq_mono hK hP hL (hN v a).meas ((hN v a).abs_av_le hπ₀ hint) (Nat.le_succ l) hl))
  · simp only [Matrix.sub_apply, hsym _ i j, hQs i j]
  · have e : ∑ i, ∑ j, v i * (Q - R r) i j * v j =
        ∑ i, ∑ j, v i * Q i j * v j - ∑ i, ∑ j, v i * R r i j * v j := by
      simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    set q := ∑ i, ∑ j, v i * Q i j * v j with hq
    rw [e, hquad r le_rfl v, sub_nonneg]
    simp only [dcond_top _ _ hP]
    set D := ∑ i, |v i| * C
    have hsqb : ∀ a ω, |av π₀ H (fun x => ∑ i, v i * f x a i) ω ^ 2| ≤ D ^ 2 := fun a ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hN v a).abs_av_le hπ₀ hint ω) 2
    have hi := fun a => tlt_integrable hK hP hL (φ := fun ω => av π₀ H (fun x => ∑ i, v i * f x a i) ω ^ 2)
      ((hN v a).meas.pow_const 2) (hsqb a)
    have h1 : ∑ a, tlt P (lfE π₀ H) (fun ω => av π₀ H (fun x => ∑ i, v i * f x a i) ω ^ 2) ≤ c * q := by
      rw [← tlt_const hK hP hL (c * q)]
      simp only [tlt]
      rw [← integral_finsetSum _ fun a _ => hi a]
      refine integral_mono (integrable_finsetSum _ fun a _ => hi a)
        (tlt_integrable hK hP hL measurable_const (C := |c * q|) fun _ => le_rfl) fun ω => ?_
      dsimp only
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by rw [prod_Wt]; exact (Real.exp_pos _).le)
      have hp := tilted_prob hπ₀ hint ω
      have hac := tilted_absolutelyContinuous π₀ (H ω)
      have hi2 : ∀ a, Integrable (fun s => (∑ i, v i * f (ω, s) a i) ^ 2) (π₀.tilted (H ω)) := fun a => by
        refine (integrable_const (D ^ 2)).mono' ((((hN v a).sm ω).mono_ac hac).pow 2) ?_
        filter_upwards [hac.ae_le ((hN v a).bd ω)] with s hs
        rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      calc ∑ a, av π₀ H (fun x => ∑ i, v i * f x a i) ω ^ 2
          ≤ ∑ a, ∫ s, (∑ i, v i * f (ω, s) a i) ^ 2 ∂π₀.tilted (H ω) :=
            Finset.sum_le_sum fun a _ => av_sq_le hπ₀ hint (hN v a) ω
        _ = ∫ s, ∑ a, (∑ i, v i * f (ω, s) a i) ^ 2 ∂π₀.tilted (H ω) := (integral_finsetSum _ fun a _ => hi2 a).symm
        _ ≤ ∫ _s, c * q ∂π₀.tilted (H ω) := by
            refine integral_mono_ae (integrable_finsetSum _ fun a _ => hi2 a) (integrable_const _) ?_
            filter_upwards [hac.ae_le (hQ ω)] with s hs using hs v
        _ = c * q := by simp
    calc _ ≤ c⁻¹ * (c * q) := mul_le_mul_of_nonneg_left h1 hci
      _ = q := by field_simp

end Level

end GaussianComparison.Cascade
