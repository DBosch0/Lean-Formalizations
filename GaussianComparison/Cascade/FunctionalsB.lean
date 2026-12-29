/-
Paper V, `lem:functionals` (b): averages over `s` replicas and their tree overlaps are Lipschitz in the path, uniformly in
the depth (`lem_functionals_b`, with the constant `C_s = 2π s(s+1)`).

The two fields of `ψ_f(q)` and `ψ_f(q')` are built from the two halves of doubled marks. `interp_rand` is applied with the
base measure `Σ_γ v_γ δ_γ ⊗ μ` tilted by `f`. The difference of the covariances at `(γ,x), (γ',y)` is
`2 xᵀ(q'_J − q_J)y` with `J = γ∧γ'`, at most `2‖q'_J − q_J‖_F`, and `J` is uniform by `lem:cascade` (i)–(ii).
-/
import GaussianComparison.Cascade.GibbsInterpRand
import GaussianComparison.Cascade.PsiLip
import GaussianComparison.Cascade.CascadeLaw

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open GI

variable {k m r : ℕ}

lemma nF_nn (A : KM k) : 0 ≤ nF A := Real.sqrt_nonneg _

/-! ### Measurability of tree Gibbs measures with countably many configurations -/

section TreeMeas

variable {M S : Type} [MeasurableSpace M] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

lemma measurable_treeMeas (π₀ : Measure S) [SFinite π₀] : Measurable fun e : List ℕ → ℝ => treeMeas r e π₀ := by
  refine measurable_of_singletons fun c => ?_
  have h := measurable_lintegral_treeMeas (r := r) (X := List ℕ → ℝ) π₀ measurable_id
    (F := fun _ c' => ({c} : Set (Leaf r × S)).indicator 1 c') fun γ => by
      exact (measurable_one.indicator (measurableSet_singleton c)).comp (measurable_const.prodMk measurable_snd)
  have e : (fun e : List ℕ → ℝ => ∫⁻ c', ({c} : Set (Leaf r × S)).indicator 1 c' ∂treeMeas r (id e) π₀) =
      fun e => treeMeas r e π₀ {c} := funext fun e => by
    rw [lintegral_indicator_one (measurableSet_singleton c)]; rfl
  rwa [e] at h

lemma measurable_gibbsT (π₀ : Measure S) [SFinite π₀] {H : Branch M r → S → ℝ} (hH : ∀ s, Measurable fun ω => H ω s) :
    Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => gibbsT π₀ H x :=
  measurable_tilted ((measurable_treeMeas π₀).comp measurable_fst) fun c =>
    (hH c.2).comp ((measurable_br c.1).comp measurable_snd)

lemma measurable_repE_inner (π₀ : Measure S) [SFinite π₀] {H : Branch M r → S → ℝ} (hH : ∀ s, Measurable fun ω => H ω s)
    {s : ℕ} (φ : (Fin s → Leaf r × S) → ℝ) :
    Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => ∫ c, φ c ∂Measure.pi fun _ : Fin s => gibbsT π₀ H x :=
  measurable_repl (measurable_gibbsT π₀ hH) (fun x => by unfold gibbsT; infer_instance) fun _ => measurable_const

/-- Changing the mark space. -/
lemma repE_map_marks {M' : Type} [MeasurableSpace M'] {P : ℕ → Measure M} {P' : ℕ → Measure M'}
    [∀ l, IsProbabilityMeasure (P l)] [∀ l, IsProbabilityMeasure (P' l)] {g : M' → M} (hg : Measurable g)
    (hP : ∀ l, (P' l).map g = P l) (π₀ : Measure S) [SFinite π₀] {H : Branch M r → S → ℝ}
    (hH : ∀ s, Measurable fun ω => H ω s) {s : ℕ} (φ : (Fin s → Leaf r × S) → ℝ) :
    repE (treeLaw P') (gibbsT π₀ fun ω x => H (fun i => g (ω i)) x) s (fun _ => φ) =
      repE (treeLaw P) (gibbsT π₀ H) s fun _ => φ := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have : ∀ u : List ℕ, IsProbabilityMeasure (P' u.length) := fun u => inferInstance
  have h1 : (markLaw P').map (fun x u => g (x u)) = markLaw P := by
    unfold markLaw
    rw [Measure.infinitePi_map_pi _ fun _ => hg]
    simp_rw [hP]
  have : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure (markLaw P') := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have hgm : Measurable fun (x : List ℕ → M') u => g (x u) := by fun_prop
  have h2 : (treeLaw P').map (Prod.map id fun (x : List ℕ → M') u => g (x u)) = treeLaw P := by
    unfold treeLaw
    rw [← Measure.map_prod_map _ _ measurable_id hgm, h1, Measure.map_id]
  unfold repE
  rw [← h2, integral_map (measurable_id.prodMap hgm).aemeasurable (measurable_repE_inner π₀ hH φ).aestronglyMeasurable]
  rfl

end TreeMeas

/-! ### The two fields on the tree -/

section Field

variable (V : Fin m → Fin k → ℝ) (f : Fin m → ℝ) (q q' : ℕ → KM k)

/-- The marks used by a configuration. -/
def treeS (c : Leaf r × Fin m) : Finset (List ℕ × E2 k) :=
  univ.image fun p : Fin (r + 1) × E2 k => (anc c.1 p.1, p.2)

/-- The coefficients of `√2 w^q_γ·x`, on the first half of the marks. -/
def cA (c : Leaf r × Fin m) (j : List ℕ × E2 k) : ℝ :=
  Sum.elim (fun i => if j.1.length ≤ r ∧ anc c.1 j.1.length = j.1 then alf (incr q j.1.length) V c.2 i else 0) (fun _ => 0) j.2

/-- The coefficients of `√2 w^{q'}_γ·x`, on the second half of the marks. -/
def cB (c : Leaf r × Fin m) (j : List ℕ × E2 k) : ℝ :=
  Sum.elim (fun _ => 0) (fun i => if j.1.length ≤ r ∧ anc c.1 j.1.length = j.1 then alf (incr q' j.1.length) V c.2 i else 0) j.2

lemma sum_treeS (c : Leaf r × Fin m) (F : List ℕ × E2 k → ℝ) :
    ∑ j ∈ treeS (k := k) c, F j = ∑ l : Fin (r + 1), ∑ e, F (anc c.1 l, e) := by
  unfold treeS
  rw [Finset.sum_image, Fintype.sum_prod_type]
  intro p _ p' _ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (anc_inj c.1 h.1) h.2

lemma mem_treeS (c : Leaf r × Fin m) {j : List ℕ × E2 k} (h : j.1.length ≤ r ∧ anc c.1 j.1.length = j.1) : j ∈ treeS c :=
  Finset.mem_image.2 ⟨(⟨j.1.length, by omega⟩, j.2), mem_univ _, Prod.ext h.2 rfl⟩

lemma cA_off (c : Leaf r × Fin m) {j : List ℕ × E2 k} (h : j ∉ treeS c) : cA V q c j = 0 := by
  rcases j with ⟨u, i | i⟩
  · simp only [cA, Sum.elim_inl]; rw [if_neg fun h' => h (mem_treeS c h')]
  · rfl

lemma cB_off (c : Leaf r × Fin m) {j : List ℕ × E2 k} (h : j ∉ treeS c) : cB V q' c j = 0 := by
  rcases j with ⟨u, i | i⟩
  · rfl
  · simp only [cB, Sum.elim_inr]; rw [if_neg fun h' => h (mem_treeS c h')]

lemma cond_anc (γ γ' : Leaf r) (l : Fin (r + 1)) :
    ((anc γ l).length ≤ r ∧ anc γ' (anc γ l).length = anc γ l) ↔ (l : ℕ) ≤ meet γ γ' := by
  have hl : (l : ℕ) ≤ r := by omega
  rw [anc_length γ hl, le_meet_iff hl]
  exact ⟨fun h => h.2.symm, fun h => ⟨hl, h.symm⟩⟩

lemma cA_anc (c c' : Leaf r × Fin m) (l : Fin (r + 1)) (i : Fin k) :
    cA V q c' (anc c.1 l, Sum.inl i) = if (l : ℕ) ≤ meet c.1 c'.1 then alf (incr q l) V c'.2 i else 0 := by
  have h := cond_anc c.1 c'.1 l
  rw [anc_length c.1 (show (l : ℕ) ≤ r by omega)] at h
  simp only [cA, Sum.elim_inl, anc_length c.1 (show (l : ℕ) ≤ r by omega), h]

lemma cB_anc (c c' : Leaf r × Fin m) (l : Fin (r + 1)) (i : Fin k) :
    cB V q' c' (anc c.1 l, Sum.inr i) = if (l : ℕ) ≤ meet c.1 c'.1 then alf (incr q' l) V c'.2 i else 0 := by
  have h := cond_anc c.1 c'.1 l
  rw [anc_length c.1 (show (l : ℕ) ≤ r by omega)] at h
  simp only [cB, Sum.elim_inr, anc_length c.1 (show (l : ℕ) ≤ r by omega), h]

lemma meet_self' (γ : Leaf r) : meet γ γ = r := le_antisymm (meet_le _ _) ((le_meet_iff le_rfl _ _).2 rfl)

lemma sum_le_alf {q : ℕ → KM k} (hq : MonoT r q) {J : ℕ} (hJ : J ≤ r) (x y : Fin m) :
    ∑ l : Fin (r + 1), (if (l : ℕ) ≤ J then ∑ i, alf (incr q l) V x i * alf (incr q l) V y i else 0) =
      2 * (V x ⬝ᵥ (q J *ᵥ V y)) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ J then ∑ i, alf (incr q l) V x i * alf (incr q l) V y i else 0),
    ← Finset.sum_filter]
  have hf : (range (r + 1)).filter (· ≤ J) = range (J + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf, Finset.sum_congr rfl fun l hl => alf_inner (V := V) (incr_psd hq (by have := Finset.mem_range.1 hl; omega)) x y,
    ← Finset.mul_sum, ← dotProduct_sum, ← sum_mulVec, sum_range_incr]

lemma Kc_A {q : ℕ → KM k} (hq : MonoT r q) (c c' : Leaf r × Fin m) :
    Kc treeS (cA V q) c c' = 2 * (V c.2 ⬝ᵥ (q (meet c.1 c'.1) *ᵥ V c'.2)) := by
  rw [Kc, sum_treeS, ← sum_le_alf V hq (meet_le _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [cA_anc, meet_self', show (l : ℕ) ≤ r from by omega, if_true]
  have : ∀ i, cA V q c (anc c.1 l, Sum.inr i) = 0 := fun i => rfl
  simp only [this, zero_mul, Finset.sum_const_zero, add_zero]
  split_ifs <;> simp

lemma Kc_B {q' : ℕ → KM k} (hq' : MonoT r q') (c c' : Leaf r × Fin m) :
    Kc treeS (cB V q') c c' = 2 * (V c.2 ⬝ᵥ (q' (meet c.1 c'.1) *ᵥ V c'.2)) := by
  rw [Kc, sum_treeS, ← sum_le_alf V hq' (meet_le _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [cB_anc, meet_self', show (l : ℕ) ≤ r from by omega, if_true]
  have : ∀ i, cB V q' c (anc c.1 l, Sum.inl i) = 0 := fun i => rfl
  simp only [this, zero_mul, Finset.sum_const_zero, zero_add]
  split_ifs <;> simp

lemma orth_AB (c c' : Leaf r × Fin m) : ∑ j ∈ treeS c, cA V q c j * cB V q' c' j = 0 :=
  Finset.sum_eq_zero fun j _ => by rcases j with ⟨u, i | i⟩ <;> simp [cA, cB]

/-- The interpolating exponent on the tree is `HI` at `θ = sin² t`. -/
lemma HS_eq {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {t : ℝ} (ht : 0 ≤ cos t) (hs : 0 ≤ sin t)
    (ξ : List ℕ × E2 k → ℝ) (c : Leaf r × Fin m) :
    f c.2 + HS treeS (cA V q) (cB V q') t ξ c = HI V f q q' (sin t ^ 2) (br (fun u e => ξ (u, e)) c.1) c.2 := by
  have h1 : √(1 - sin t ^ 2) = cos t := by rw [← cos_sq', Real.sqrt_sq ht]
  have h2 : √(sin t ^ 2) = sin t := Real.sqrt_sq hs
  have hc : ∀ (l : Fin (r + 1)) e, cf (cA V q) (cB V q') t c (anc c.1 l, e) = cfI V q q' (sin t ^ 2) l e c.2 := fun l e => by
    rcases e with i | i
    · have : cB V q' c (anc c.1 l, Sum.inl i) = 0 := rfl
      simp only [cf, cfI, cA_anc, this, meet_self', show (l : ℕ) ≤ r from by omega, if_true, h1, Sum.elim_inl]; ring
    · have : cA V q c (anc c.1 l, Sum.inr i) = 0 := rfl
      simp only [cf, cfI, cB_anc, this, meet_self', show (l : ℕ) ≤ r from by omega, if_true, h2, Sum.elim_inr]; ring
  have hv : 1 / 2 * ∑ j ∈ treeS c, cf (cA V q) (cB V q') t c j ^ 2 =
      V c.2 ⬝ᵥ (((1 - sin t ^ 2) • q r + sin t ^ 2 • q' r) *ᵥ V c.2) := by
    have e : ∑ j ∈ treeS c, cf (cA V q) (cB V q') t c j ^ 2 =
        cos t ^ 2 * Kc treeS (cA V q) c c + 2 * cos t * sin t * ∑ j ∈ treeS c, cA V q c j * cB V q' c j +
          sin t ^ 2 * Kc treeS (cB V q') c c := by
      simp only [Kc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold cf; ring
    rw [e, orth_AB, Kc_A V hq, Kc_B V hq', meet_self', add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← cos_sq']
    ring
  unfold HS HI
  rw [hv, sum_treeS]
  simp only [hc, br]
  ring

/-- The law of the doubled marks. -/
lemma markLaw_P2 : markLaw (P2 k) = (gInf (List ℕ × E2 k)).map fun ξ u e => ξ (u, e) := by
  have h := Measure.infinitePi_map_curry (μ := fun (_ : List ℕ) (_ : E2 k) => ProbabilityTheory.gaussianReal 0 1)
  have e : (fun ξ : List ℕ × E2 k → ℝ => fun u e => ξ (u, e)) = MeasurableEquiv.curry (List ℕ) (E2 k) ℝ := rfl
  rw [e, gInf, h, markLaw]
  congr 1; funext u
  exact (Measure.infinitePi_eq_pi (μ := fun _ : E2 k => ProbabilityTheory.gaussianReal 0 1)).symm

end Field

/-! ### `lem:functionals` (b) -/

section Main

variable {V : Fin m → Fin k → ℝ} {μ f : Fin m → ℝ}

/-- The base measure: the cascade weights and `μ`, tilted by `f`. -/
def baseM (μ f : Fin m → ℝ) (r : ℕ) (e : List ℕ → ℝ) : Measure (Leaf r × Fin m) := (treeMeas r e (muM μ)).tilted fun c => f c.2

lemma integrable_exp_base (f : Fin m → ℝ) {e : List ℕ → ℝ} (he : IsFiniteMeasure (treeMeas r e (muM μ))) :
    Integrable (fun c : Leaf r × Fin m => exp (f c.2)) (treeMeas r e (muM μ)) := by
  refine (integrable_const (exp (∑ x, |f x|))).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun c => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (mem_univ c.2))

lemma gibbsT_eq_base {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {t : ℝ} (ht : 0 ≤ cos t) (hs : 0 ≤ sin t)
    {e : List ℕ → ℝ} (he : IsFiniteMeasure (treeMeas r e (muM μ))) (ξ : List ℕ × E2 k → ℝ) :
    gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2)) (e, fun u e => ξ (u, e)) =
      (baseM μ f r e).tilted (HS treeS (cA V q) (cB V q') t ξ) := by
  unfold gibbsT baseM
  rw [tilted_tilted]
  · congr 1
    funext c
    exact (HS_eq V f hq hq' ht hs ξ c).symm
  · exact integrable_exp_base f he

lemma measurable_baseM : Measurable (baseM μ f r) :=
  measurable_tilted (measurable_treeMeas _) fun _ => measurable_const

lemma baseM_good (hV : FinSet V μ) (hr : 1 ≤ r) :
    ∀ᵐ e ∂expLaw, IsFiniteMeasure (treeMeas r e (muM μ)) ∧ IsFiniteMeasure (baseM μ f r e) ∧ baseM μ f r e ≠ 0 := by
  filter_upwards [rpcW_sum ruelleFact hr] with e he
  have h1 : treeMeas r e (muM μ) Set.univ = (muM μ) Set.univ := by
    rw [treeMeas, ← Set.univ_prod_univ, Measure.prod_prod, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul, Set.indicator_univ,
      Pi.one_apply, mul_one]
    rw [he.2, one_mul]
  have hf : IsFiniteMeasure (treeMeas r e (muM μ)) := ⟨by rw [h1]; exact measure_lt_top _ _⟩
  have hne : treeMeas r e (muM μ) ≠ 0 := fun h => muM_ne_zero hV.ne hV.pos (Measure.measure_univ_eq_zero.1 (by rw [← h1, h]; rfl))
  have : NeZero (treeMeas r e (muM μ)) := ⟨hne⟩
  refine ⟨hf, by unfold baseM; infer_instance, ?_⟩
  have := isProbabilityMeasure_tilted (integrable_exp_base (r := r) f hf)
  exact this.ne_zero

lemma integral_marks {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] {P : Measure A}
    {Q : Measure B} {R : Measure (A × D)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : B → D} {F : A × D → ℝ} {M : ℝ}
    (hm : Measurable F) (hb : ∀ x, |F x| ≤ M) (hcm : Measurable g) (h1 : R = (P.prod Q).map (Prod.map id g)) :
    ∫ x, F x ∂R = ∫ a, ∫ b, F (a, g b) ∂Q ∂P := by
  rw [h1, integral_map (measurable_id.prodMap hcm).aemeasurable hm.aestronglyMeasurable]
  exact integral_prod (fun x : A × B => F (Prod.map id g x)) ((integrable_const M).mono'
    (hm.comp (measurable_id.prodMap hcm)).aestronglyMeasurable (Eventually.of_forall fun x => hb _))

/-- Averages over the interpolating cascade, with the Gaussian marks written out. -/
lemma repE_eq_GA (hV : FinSet V μ) (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {t : ℝ}
    (ht : 0 ≤ cos t) (hs : 0 ≤ sin t) {s : ℕ} (φ : (Fin s → Leaf r × Fin m) → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ c, |φ c| ≤ M) :
    repE (treeLaw (P2 k)) (gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2))) s (fun _ => φ) =
      ∫ e, ∫ ξ, GA treeS (cA V q) (cB V q') (baseM μ f r e) s φ t ξ ∂gInf (List ℕ × E2 k) ∂expLaw := by
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have hHm : ∀ x, Measurable fun ω => HI (r := r) V f q q' (sin t ^ 2) ω x := fun x => by unfold HI; fun_prop
  have hcm : Measurable fun (ξ : List ℕ × E2 k → ℝ) (u : List ℕ) (e : E2 k) => ξ (u, e) := by fun_prop
  have h1 : treeLaw (P2 k) = (expLaw.prod (gInf (List ℕ × E2 k))).map (Prod.map id fun ξ u e => ξ (u, e)) := by
    unfold treeLaw
    rw [← Measure.map_prod_map _ _ measurable_id hcm, Measure.map_id, markLaw_P2]
  have hm := measurable_repE_inner (muM μ) hHm φ
  have hb : ∀ x, |∫ c, φ c ∂Measure.pi fun _ : Fin s => gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2)) x| ≤ M := fun x => by
    have : IsZeroOrProbabilityMeasure (gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2)) x) := by
      unfold gibbsT; infer_instance
    exact abs_repl_le _ hM0 hM
  have h2 := integral_marks (hm := hm) (hb := hb) (hcm := hcm) (h1 := h1)
  refine h2.trans (integral_congr_ae ?_)
  filter_upwards [baseM_good (f := f) hV hr] with e he
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [gibbsT_eq_base hq hq' ht hs he.1]
  rfl

/-- The bound along the interpolation. -/
lemma repE_K_le (hV : FinSet V μ) (hU : UnitV V) (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {t : ℝ}
    (ht : 0 ≤ cos t) (hs : 0 ≤ sin t) :
    repE (treeLaw (P2 k)) (gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2))) 2 (fun _ c =>
      |Kc treeS (cB V q') (c 0) (c 1) - Kc treeS (cA V q) (c 0) (c 1)|) ≤
      2 * (dl r * ∑ l ∈ range (r + 1), nF (q l - q' l)) := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hθ : sin t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [sin_sq_add_cos_sq t]⟩
  have hOK := HI_OK (r := r) hU f q q' hθ
  have hfin : RecFin (P2 k) (muM μ) (HI (r := r) V f q q' (sin t ^ 2)) :=
    recFin_of_lip hOK.hK expMom_gauss hπ (fun ω => hOK.int ω) (Eventually.of_forall hOK.lip)
  have hP : ∀ l, IsProbabilityMeasure (P2 k l) := fun l => inferInstance
  set N : ℝ := ∑ l ∈ range (r + 1), nF (q l - q' l)
  have hN : ∀ l ≤ r, nF (q l - q' l) ≤ N := fun l hl =>
    Finset.single_le_sum (f := fun l => nF (q l - q' l)) (fun _ _ => nF_nn _) (Finset.mem_range.2 (by omega))
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => nF_nn _
  have hKl : ∀ c c' : Leaf r × Fin m, |Kc treeS (cB V q') c c' - Kc treeS (cA V q) c c'| ≤
      2 * nF (q (meet c.1 c'.1) - q' (meet c.1 c'.1)) := fun c c' => by
    rw [Kc_A V hq, Kc_B V hq', ← mul_sub, ← dotProduct_sub, ← sub_mulVec, abs_mul, abs_two, nF_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_quad_le_nF hU _ _ _) zero_le_two
  have hG : ∀ c c' : Leaf r × Fin m, |2 * nF (q (meet c.1 c'.1) - q' (meet c.1 c'.1))| ≤ 2 * N := fun c c' => by
    rw [abs_of_nonneg (mul_nonneg zero_le_two (nF_nn _))]
    exact mul_le_mul_of_nonneg_left (hN _ (meet_le _ _)) zero_le_two
  -- the average of a function of the tree overlap
  have h2 : repE (treeLaw (P2 k)) (gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2))) 2 (fun _ c =>
      2 * nF (q (meet (c 0).1 (c 1).1) - q' (meet (c 0).1 (c 1).1))) = 2 * (dl r * N) := by
    set g : ℕ → ℝ := fun l => if l ≤ r then 2 * nF (q l - q' l) else 0
    have hg : ∀ l, |g l| ≤ 2 * N := fun l => by
      simp only [g]; split_ifs with h
      · rw [abs_of_nonneg (mul_nonneg zero_le_two (nF_nn _))]
        exact mul_le_mul_of_nonneg_left (hN _ h) zero_le_two
      · rw [abs_zero]; positivity
    have h3 := lem_cascade_ii hr (P2 k) hP (muM μ) hπ _ hOK.meas hfin (fun l _ _ => g l) (fun l => measurable_const)
      ⟨2 * N, fun l _ _ => hg l⟩
    have h4 : (fun (_ : (List ℕ → ℝ) × (List ℕ → E2 k → ℝ)) (c : Fin 2 → Leaf r × Fin m) => g (meet (c 0).1 (c 1).1)) =
        fun _ c => 2 * nF (q (meet (c 0).1 (c 1).1) - q' (meet (c 0).1 (c 1).1)) := by
      funext _ c; simp only [g, if_pos (meet_le (c 0).1 (c 1).1)]
    rw [← h4]
    refine h3.trans ?_
    unfold pairB
    rw [Finset.sum_congr rfl fun l hl => hOK.lev_const expMom_gauss hπ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) (g l)]
    have : ∑ l ∈ range (r + 1), g l = 2 * N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl => if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
    rw [this]; ring
  rw [← h2]
  have hHm : ∀ x, Measurable fun ω => HI (r := r) V f q q' (sin t ^ 2) ω x := fun x => by unfold HI; fun_prop
  have hTP : IsProbabilityMeasure (treeLaw (P2 k)) := by
    have : ∀ u : List ℕ, IsProbabilityMeasure (P2 k u.length) := fun u => inferInstance
    unfold treeLaw expLaw markLaw; infer_instance
  have hz : ∀ x, IsZeroOrProbabilityMeasure (gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2)) x) := fun x => by
    unfold gibbsT; infer_instance
  have hint : ∀ {φ : (Fin 2 → Leaf r × Fin m) → ℝ}, (∀ c, |φ c| ≤ 2 * N) →
      Integrable (fun x => ∫ c, φ c ∂Measure.pi fun _ : Fin 2 => gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2)) x)
        (treeLaw (P2 k)) := fun {φ} h =>
    (integrable_const (2 * N)).mono' (measurable_repE_inner (muM μ) hHm φ).aestronglyMeasurable
      (Eventually.of_forall fun x => abs_repl_le _ (by positivity) h)
  have hb1 : ∀ c : Fin 2 → Leaf r × Fin m, |(|Kc treeS (cB V q') (c 0) (c 1) - Kc treeS (cA V q) (c 0) (c 1)|)| ≤ 2 * N :=
    fun c => by rw [abs_abs]; exact (hKl _ _).trans ((le_abs_self _).trans (hG _ _))
  refine integral_mono (hint hb1) (hint fun c => hG (c 0) (c 1)) fun x => ?_
  have hfi : ∀ {φ : (Fin 2 → Leaf r × Fin m) → ℝ}, (∀ c, |φ c| ≤ 2 * N) → Integrable φ
      (Measure.pi fun _ : Fin 2 => gibbsT (muM μ) (HI (r := r) V f q q' (sin t ^ 2)) x) := fun h =>
    (integrable_const (2 * N)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall h)
  exact integral_mono (hfi hb1) (hfi fun c => hG (c 0) (c 1)) fun c => hKl _ _

/-- **`lem:functionals` (b)** on two half-marks, with the explicit constant `2π s(s+1)`. -/
theorem lem_functionals_b_explicit (hV : FinSet V μ) (hU : UnitV V) (hr : 1 ≤ r) {s : ℕ}
    (φ : (Fin s → Leaf r × Fin m) → ℝ) {M : ℝ} (hM : ∀ c, |φ c| ≤ M) {q q' : ℕ → KM k} (hq : MonoT r q)
    (hq' : MonoT r q') :
    |repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q)) s (fun _ => φ) -
      repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q')) s (fun _ => φ)| ≤
      2 * π * s * (s + 1) * M * (dl r * ∑ l ∈ range (r + 1), nF (q l - q' l)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => (fun _ => 0, ⟨0, hV.ne⟩))
  have hexp : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  set N : ℝ := ∑ l ∈ range (r + 1), nF (q l - q' l)
  have hN : ∀ l ≤ r, nF (q l - q' l) ≤ N := fun l hl =>
    Finset.single_le_sum (f := fun l => nF (q l - q' l)) (fun _ _ => nF_nn _) (Finset.mem_range.2 (by omega))
  have hB : ∀ c c' : Leaf r × Fin m, |Kc treeS (cB V q') c c' - Kc treeS (cA V q) c c'| ≤ 2 * N := fun c c' => by
    rw [Kc_A V hq, Kc_B V hq', ← mul_sub, ← dotProduct_sub, ← sub_mulVec, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_quad_le_nF hU _ _ _).trans ?_) zero_le_two
    rw [nF_sub_comm]; exact hN _ (meet_le _ _)
  have key := interp_rand (Q := expLaw) treeS (fun _ => cA V q) (fun _ => cB V q') (baseM μ f r) measurable_baseM
    ((baseM_good hV hr).mono fun _ h => h.2.1) ((baseM_good hV hr).mono fun _ h => h.2.2) (fun _ _ => measurable_const)
    (fun _ _ => measurable_const) (fun _ c j hj => cA_off V q c hj) (fun _ c j hj => cB_off V q' c hj)
    (fun _ c c' => orth_AB V q q' c c') (fun _ => hB) (φ := fun _ => φ) (fun _ => measurable_const) hM0 fun _ => hM
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  rw [← repE_eq_GA (f := f) hV hr hq hq' (t := π / 2) (by simp) (by simp) φ hM0 hM,
    ← repE_eq_GA (f := f) hV hr hq hq' (t := 0) (by simp) (by simp) φ hM0 hM] at key
  have e0 : repE (treeLaw (P2 k)) (gibbsT (muM μ) (HI (r := r) V f q q' (sin 0 ^ 2))) s (fun _ => φ) =
      repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q)) s fun _ => φ := by
    rw [← repE_map_marks (P := gK k) (P' := P2 k) (g := fun z a => z (Sum.inl a)) (by fun_prop) (fun _ => map_inl_gauss)
      (muM μ) (fun x => by unfold Hq wq; fun_prop) φ]
    congr 2; funext ω x; rw [sin_zero, zero_pow two_ne_zero]; exact HI_zero f q q' ω x
  have e1 : repE (treeLaw (P2 k)) (gibbsT (muM μ) (HI (r := r) V f q q' (sin (π / 2) ^ 2))) s (fun _ => φ) =
      repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q')) s fun _ => φ := by
    rw [← repE_map_marks (P := gK k) (P' := P2 k) (g := fun z a => z (Sum.inr a)) (by fun_prop) (fun _ => map_inr_gauss)
      (muM μ) (fun x => by unfold Hq wq; fun_prop) φ]
    congr 2; funext ω x; rw [sin_pi_div_two, one_pow]; exact HI_one f q q' ω x
  rw [e0, e1, abs_sub_comm] at key
  refine key.trans ?_
  have hI : ∫ t in (0 : ℝ)..(π / 2), ∫ e, ∫ ξ, GA treeS (cA V q) (cB V q') (baseM μ f r e) 2
      (fun c => |Kc treeS (cB V q') (c 0) (c 1) - Kc treeS (cA V q) (c 0) (c 1)|) t ξ ∂gInf (List ℕ × E2 k) ∂expLaw ≤
      ∫ _ in (0 : ℝ)..(π / 2), 2 * (dl r * N) := by
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg fun e => integral_nonneg fun ξ =>
      integral_nonneg fun c => abs_nonneg _) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
    rw [← repE_eq_GA (f := f) hV hr hq hq' hc hs (fun c => |Kc treeS (cB V q') (c 0) (c 1) - Kc treeS (cA V q) (c 0) (c 1)|)
      ((abs_nonneg _).trans (hB (fun _ => 0, ⟨0, hV.ne⟩) (fun _ => 0, ⟨0, hV.ne⟩))) fun c => by rw [abs_abs]; exact hB _ _]
    exact repE_K_le hV hU hr hq hq' hc hs
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **`lem:functionals` (b)**: averages `E⟨φ⟩_{q,f}` of bounded functions of `s` replicas `x¹,…,x^s` and their tree
overlaps are Lipschitz in `q`, with a constant `C_s‖φ‖_∞`, `C_s = 2π s(s+1)`, that does not depend on the depth. The
extension to `𝒬` follows from this bound; it is used only through `lem_functionals_c` and `nuStar`. -/
theorem lem_functionals_b (k : ℕ) : ∃ C : ℕ → ℝ, ∀ {m r s : ℕ} {V : Fin m → Fin k → ℝ} {μ f : Fin m → ℝ},
    FinSet V μ → UnitV V → 1 ≤ r → ∀ (φ : (Fin s → Fin m) → (Fin s → Fin s → ℕ) → ℝ) (M : ℝ), (∀ x j, |φ x j| ≤ M) →
    ∀ q q' : ℕ → KM k, MonoT r q → MonoT r q' →
      let av := fun q : ℕ → KM k => repE (treeLaw (gK k)) (gibbsT (r := r) (muM μ) (Hq V f q)) s fun _ c =>
        φ (fun i => (c i).2) fun i j => meet (c i).1 (c j).1
      |av q - av q'| ≤ C s * M * (dl r * ∑ l ∈ range (r + 1), nF (q l - q' l)) :=
  ⟨fun s => 2 * π * s * (s + 1), fun hV hU hr φ M hM q q' hq hq' =>
    lem_functionals_b_explicit hV hU hr (fun c => φ (fun i => (c i).2) fun i j => meet (c i).1 (c j).1)
      (fun c => hM _ _) hq hq'⟩

end Main

end GaussianComparison.Cascade
