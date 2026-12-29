/-
Paper V, tools for `lem:contactgg` (c) and `lem:cavconc`: `lem:ggibp` for a perturbation field on the cascade.

* `infinitePi_zip`: a product of two infinite products is the infinite product of the products.
* `MarkRes`: a set of independent standard Gaussians that can be resampled inside the mark of every vertex.
* `tree_gg`: a Gibbs measure on (leaf, configuration), whose exponent contains `b·Y` with
  `Y = Σ_{l≤r} Σ_i c_l(s,i) ξ_i(anc γ l)` and covariance `K(s,s')Ĵ(γ,γ')^{b₀}`, `K(s,s) = 1`, satisfies the
  Ghirlanda–Guerra identity of that kernel up to `(bs)⁻¹E⟨|Y − E⟨Y⟩|⟩`. An outer disorder `x ~ Q` is allowed.

Everything here is proved.
-/
import GaussianComparison.Cascade.GGIbpMain
import GaussianComparison.Cascade.FunctionalsB
import GaussianComparison.Cascade.CascadeDer

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open GGIbp

/-! ### Products of infinite products -/

lemma infinitePi_zip {U A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : U → Measure A) (ν : U → Measure B)
    [∀ u, IsProbabilityMeasure (μ u)] [∀ u, IsProbabilityMeasure (ν u)] :
    MeasurePreserving (fun (q : (U → A) × (U → B)) (u : U) => (q.1 u, q.2 u))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) (Measure.infinitePi fun u => (μ u).prod (ν u)) := by
  have hz : Measurable fun (q : (U → A) × (U → B)) (u : U) => (q.1 u, q.2 u) := by fun_prop
  refine ⟨hz, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hz (MeasurableSet.pi (Finset.countable_toSet s) fun u _ => ht u)]
  have h1 : MeasurePreserving (Prod.map (s.restrict : (U → A) → _) (s.restrict : (U → B) → _))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      ((Measure.pi fun u : s => μ u).prod (Measure.pi fun u : s => ν u)) :=
    MeasurePreserving.prod ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict μ⟩
      ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict ν⟩
  have h2 := (measurePreserving_arrowProdEquivProdArrow A B s (fun u : s => μ u) fun u : s => ν u).symm
  have h3 := h2.comp h1
  have hms : MeasurableSet (Set.univ.pi fun u : s => t u) := MeasurableSet.univ_pi fun u => ht u
  have h4 := h3.measure_preimage hms.nullMeasurableSet
  rw [Measure.pi_pi] at h4
  rw [← Finset.prod_coe_sort s fun u => (μ u).prod (ν u) (t u), ← h4]
  congr 1
  ext q
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply, Finset.mem_coe]
  exact ⟨fun h u => h u.1 u.2, fun h u hu => h ⟨u, hu⟩⟩

/-- Marks, resampled at every vertex. -/
lemma mp_resample {U M I : Type*} [MeasurableSpace M] (μ : U → Measure M) [∀ u, IsProbabilityMeasure (μ u)]
    {ins : M → (I → ℝ) → M} (hins : ∀ u, MeasurePreserving (fun q : M × (I → ℝ) => ins q.1 q.2)
      ((μ u).prod (Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1)) (μ u))
    {enc : U × I → ℕ} (henc : Function.Injective enc) :
    MeasurePreserving (fun (q : (U → M) × (ℕ → ℝ)) (u : U) => ins (q.1 u) fun i => q.2 (enc (u, i)))
      ((Measure.infinitePi μ).prod Γ) (Measure.infinitePi μ) := by
  have h1 : MeasurePreserving (fun (ξ : ℕ → ℝ) (u : U) (i : I) => ξ (enc (u, i))) Γ
      (Measure.infinitePi fun _ : U => Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1) := by
    have a1 : MeasurePreserving (fun (ξ : ℕ → ℝ) (j : U × I) => ξ (enc j)) Γ
        (Measure.infinitePi fun _ : U × I => ProbabilityTheory.gaussianReal 0 1) :=
      ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj henc⟩
    have a2 := Measure.infinitePi_map_curry (μ := fun (_ : U) (_ : I) => ProbabilityTheory.gaussianReal 0 1)
    have a3 : MeasurePreserving (MeasurableEquiv.curry U I ℝ)
        (Measure.infinitePi fun _ : U × I => ProbabilityTheory.gaussianReal 0 1)
        (Measure.infinitePi fun _ : U => Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1) :=
      ⟨(MeasurableEquiv.curry U I ℝ).measurable, a2⟩
    exact a3.comp a1
  have h2 := (MeasurePreserving.id (Measure.infinitePi μ)).prod h1
  have h3 := infinitePi_zip μ fun _ : U => Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1
  have h4 : MeasurePreserving (fun (z : U → M × (I → ℝ)) (u : U) => ins (z u).1 (z u).2)
      (Measure.infinitePi fun u => (μ u).prod (Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1))
      (Measure.infinitePi μ) := by
    refine ⟨measurable_pi_iff.2 fun u => (hins u).measurable.comp (measurable_pi_apply u), ?_⟩
    have := Measure.infinitePi_map_pi (μ := fun u => (μ u).prod (Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1))
      (f := fun _ (q : M × (I → ℝ)) => ins q.1 q.2) fun u => (hins u).measurable
    rw [this]
    congr 1; funext u; exact (hins u).map_eq
  exact (h4.comp h3).comp h2

/-! ### Sums over the marks on a branch -/

variable {r : ℕ}

lemma tree_tsum {I : Type*} (γ : Leaf r) {F : List ℕ × I → ℝ} (h0 : ∀ u i, ¬(u.length ≤ r ∧ anc γ u.length = u) → F (u, i) = 0)
    (hs : ∀ l : Fin (r + 1), (Function.support fun i => F (anc γ l, i)).Finite) :
    ∑' q, F q = ∑ l : Fin (r + 1), ∑' i, F (anc γ l, i) := by
  have hinj : Function.Injective fun q : Fin (r + 1) × I => ((anc γ q.1, q.2) : List ℕ × I) := fun q q' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (anc_inj γ h.1) h.2
  have hsup : Function.support F ⊆ Set.range fun q : Fin (r + 1) × I => ((anc γ q.1, q.2) : List ℕ × I) := by
    rintro ⟨u, i⟩ hu
    by_cases hc : u.length ≤ r ∧ anc γ u.length = u
    · exact ⟨(⟨u.length, by omega⟩, i), Prod.ext hc.2 rfl⟩
    · exact absurd (h0 u i hc) hu
  rw [← hinj.tsum_eq hsup]
  have hfin : (Function.support fun q : Fin (r + 1) × I => F (anc γ q.1, q.2)).Finite := by
    refine (Set.finite_iUnion fun l => (hs l).image fun i => (l, i)).subset ?_
    rintro ⟨l, i⟩ hq
    exact Set.mem_iUnion.2 ⟨l, i, hq, rfl⟩
  rw [(summable_of_hasFiniteSupport hfin).tsum_prod, tsum_fintype]

/-! ### The setting -/

section Field

variable {X M S I : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace S] [Countable I]

/-- A perturbation field on the cascade: the exponent `H` contains `b·Y`, and `Y` is a sum along the branch of Gaussians
that can be resampled (`ins`) without changing the rest `H₀` of the exponent. -/
structure TreeField (Q : Measure X) (P : ℕ → Measure M) (π₀ : Measure S) (H H₀ Y : X → Branch M r → S → ℝ)
    (ins : M → (I → ℝ) → M) (c : X → ℕ → S → I → ℝ) (K : X → S → S → ℝ) (b : ℝ) (b0 : ℕ) : Prop where
  insP : ∀ l, MeasurePreserving (fun q : M × (I → ℝ) => ins q.1 q.2)
    ((P l).prod (Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1)) (P l)
  hH : Measurable fun q : X × Branch M r × S => H q.1 q.2.1 q.2.2
  hH₀ : Measurable fun q : X × Branch M r × S => H₀ q.1 q.2.1 q.2.2
  hY : Measurable fun q : X × Branch M r × S => Y q.1 q.2.1 q.2.2
  split : ∀ x (ω : Branch M r) (ξ : Fin (r + 1) → I → ℝ) s,
    H x (fun l => ins (ω l) (ξ l)) s = H₀ x ω s + b * Y x (fun l => ins (ω l) (ξ l)) s
  Yeq : ∀ x (ω : Branch M r) (ξ : Fin (r + 1) → I → ℝ) s,
    Y x (fun l => ins (ω l) (ξ l)) s = ∑ l : Fin (r + 1), ∑' i, c x l s i * ξ l i
  cm : ∀ l i, Measurable fun q : X × S => c q.1 l q.2 i
  supp : ∀ x l s, (Function.support (c x l s)).Finite
  cov : ∀ x, ∀ l ≤ r, ∀ s s', ∑' i, c x l s i * c x l s' i = Jinc r b0 l * K x s s'
  diag : ∀ x s, K x s s = 1
  Km : Measurable fun q : X × S × S => K q.1 q.2.1 q.2.2
  int : ∀ᵐ q ∂(Q.prod (treeLaw P)), Integrable (fun c : Leaf r × S => exp (H₀ q.1 (br q.2.2 c.1) c.2)) (treeMeas r q.2.1 π₀)

/-- The disorder: the outer disorder, the weights and the marks. -/
abbrev TDis (X M : Type) := X × ((List ℕ → ℝ) × (List ℕ → M))

open Classical in
/-- The reference measure, changed on a null set into a probability measure. -/
def mB (r : ℕ) (π₀ : Measure S) (e : List ℕ → ℝ) : Measure (Leaf r × S) :=
  if treeMeas r e π₀ Set.univ = 1 then treeMeas r e π₀ else (Measure.dirac fun _ => 0).prod π₀

/-- The coefficients of the field on all marks of the tree. -/
def cT (c : X → ℕ → S → I → ℝ) (x : X) (z : Leaf r × S) (q : List ℕ × I) : ℝ :=
  if q.1.length ≤ r ∧ anc z.1 q.1.length = q.1 then c x q.1.length z.2 q.2 else 0

/-- An enumeration of the marks. -/
def encT (I : Type) [Countable I] : List ℕ × I → ℕ := (Countable.exists_injective_nat (List ℕ × I)).choose

lemma encT_inj : Function.Injective (encT I) := (Countable.exists_injective_nat (List ℕ × I)).choose_spec

/-- The coefficients of the field, enumerated. -/
def aT (c : X → ℕ → S → I → ℝ) (ω : TDis X M) (z : Leaf r × S) : ℕ → ℝ := Function.extend (encT I) (cT c ω.1 z) 0

lemma tsum_extend {J : Type*} {f : J → ℕ} (hf : Function.Injective f) (g : J → ℝ) (h : ℕ → ℝ → ℝ) (h0 : ∀ j, h j 0 = 0) :
    ∑' j, h j (Function.extend f g 0 j) = ∑' q, h (f q) (g q) := by
  rw [← hf.tsum_eq (f := fun j => h j (Function.extend f g 0 j))]
  · exact tsum_congr fun q => by rw [hf.extend_apply]
  · intro j hj
    by_contra hc
    refine hj ?_
    dsimp only
    rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hc ⟨q, hq⟩]
    exact h0 j

lemma Jhat_pow_eq (b0 : ℕ) (γ γ' : Leaf r) :
    ∑ l : Fin (r + 1), (if (l : ℕ) ≤ meet γ γ' then Jinc r b0 l else 0) = Jhat γ γ' ^ b0 := by
  have hm := meet_le γ γ'
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ meet γ γ' then Jinc r b0 l else 0), ← Finset.sum_filter]
  have hf : (range (r + 1)).filter (· ≤ meet γ γ') = range (meet γ γ' + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  have : ∀ j, ∑ l ∈ range (j + 1), Jinc r b0 l = (((j : ℝ) + 1) * dl r) ^ b0 := fun j => by
    induction j with
    | zero => simp [Jinc]
    | succ j ih => rw [Finset.sum_range_succ, ih, Jinc]; simp
  rw [this]; rfl

lemma measurable_brJ : Measurable fun q : (List ℕ → M) × Leaf r => br q.1 q.2 :=
  measurable_from_prod_countable_left fun γ => measurable_br γ

variable {Q : Measure X} [IsProbabilityMeasure Q] {P : ℕ → Measure M} [hP : ∀ l, IsProbabilityMeasure (P l)]
  {π₀ : Measure S} [IsProbabilityMeasure π₀] {H H₀ Y : X → Branch M r → S → ℝ} {ins : M → (I → ℝ) → M}
  {c : X → ℕ → S → I → ℝ} {K : X → S → S → ℝ} {b : ℝ} {b0 : ℕ}

lemma measurable_treeMeas_gen : Measurable fun e : List ℕ → ℝ => treeMeas r e π₀ := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h := measurable_lintegral_treeMeas (r := r) (X := List ℕ → ℝ) π₀ measurable_id
    (F := fun _ c' => s.indicator 1 c') fun γ =>
      (measurable_one.indicator hs).comp (measurable_const.prodMk measurable_snd)
  have e : (fun e : List ℕ → ℝ => ∫⁻ c', s.indicator 1 c' ∂treeMeas r (id e) π₀) = fun e => treeMeas r e π₀ s :=
    funext fun e => by rw [lintegral_indicator_one hs]; rfl
  rwa [e] at h

lemma measurable_mB : Measurable (mB r π₀) :=
  Measurable.ite ((Measure.measurable_coe MeasurableSet.univ).comp measurable_treeMeas_gen (measurableSet_singleton 1))
    measurable_treeMeas_gen measurable_const

instance mB_prob (e : List ℕ → ℝ) : IsProbabilityMeasure (mB r π₀ e) := by
  unfold mB
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

lemma expLaw_prob : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
lemma markLaw_prob' : IsProbabilityMeasure (markLaw P) := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  unfold markLaw; infer_instance
lemma treeLaw_prob : IsProbabilityMeasure (treeLaw P) := by
  have := expLaw_prob; have := markLaw_prob' (P := P); unfold treeLaw; infer_instance

lemma mB_ae (hr : 1 ≤ r) : ∀ᵐ ω : TDis X M ∂(Q.prod (treeLaw P)), mB r π₀ ω.2.1 = treeMeas r ω.2.1 π₀ := by
  have := expLaw_prob; have := markLaw_prob' (P := P); have := treeLaw_prob (P := P)
  have h1 : ∀ᵐ e ∂expLaw, mB r π₀ e = treeMeas r e π₀ := by
    filter_upwards [rpcW_sum ruelleFact hr] with e he
    unfold mB; rw [if_pos (by rw [treeMeas_univ]; exact he.2)]
  have h2 : ∀ᵐ y ∂treeLaw P, mB r π₀ y.1 = treeMeas r y.1 π₀ :=
    (measurePreserving_fst (μ := expLaw) (ν := markLaw P)).quasiMeasurePreserving.ae h1
  exact (measurePreserving_snd (μ := Q) (ν := treeLaw P)).quasiMeasurePreserving.ae h2

/-- The kernel on the tree. -/
def κT (K : X → S → S → ℝ) (b0 : ℕ) (ω : TDis X M) (z z' : Leaf r × S) : ℝ := K ω.1 z.2 z'.2 * Jhat z.1 z'.1 ^ b0

lemma measurable_exT {F : X → Branch M r → S → ℝ} (hF : Measurable fun q : X × Branch M r × S => F q.1 q.2.1 q.2.2) :
    Measurable (Function.uncurry fun (ω : TDis X M) (z : Leaf r × S) => F ω.1 (br ω.2.2 z.1) z.2) := by
  have h1 : Measurable fun q : TDis X M × (Leaf r × S) => br q.1.2.2 q.2.1 :=
    measurable_brJ.comp (f := fun q : TDis X M × (Leaf r × S) => (q.1.2.2, q.2.1)) (by fun_prop)
  exact hF.comp (f := fun q : TDis X M × (Leaf r × S) => (q.1.1, br q.1.2.2 q.2.1, q.2.2))
    (measurable_fst.fst.prodMk (h1.prodMk measurable_snd.snd))

lemma TreeField.cov_eq (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (ω : TDis X M) (z z' : Leaf r × S) :
    κT K b0 ω z z' = ∑' j, aT c ω z j * aT c ω z' j := by
  have e1 : ∑' j, aT c ω z j * aT c ω z' j = ∑' q, cT c ω.1 z q * cT c ω.1 z' q := by
    unfold aT
    rw [← (encT_inj (I := I)).tsum_eq]
    · exact tsum_congr fun q => by rw [encT_inj.extend_apply, encT_inj.extend_apply]
    · intro j hj
      by_contra hc
      refine hj ?_
      dsimp only
      rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hc ⟨q, hq⟩]
      simp
  have anc_c : ∀ (l : Fin (r + 1)) i, cT c ω.1 z (anc z.1 l, i) = c ω.1 l z.2 i := fun l i => by
    have hl : (l : ℕ) ≤ r := by omega
    simp only [cT, anc_length z.1 hl, hl, true_and, if_true]
  have anc_c' : ∀ (l : Fin (r + 1)) i, cT c ω.1 z' (anc z.1 l, i) = if (l : ℕ) ≤ meet z.1 z'.1 then c ω.1 l z'.2 i else 0 :=
    fun l i => by
      have hl : (l : ℕ) ≤ r := by omega
      have h := cond_anc z.1 z'.1 l
      rw [anc_length z.1 hl] at h
      simp only [cT, anc_length z.1 hl, h]
  rw [e1, tree_tsum z.1 (fun u i hu => by simp only [cT, hu, if_false, zero_mul]) fun l => ?_]
  · simp only [anc_c, anc_c']
    rw [κT, ← Jhat_pow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rw [h.cov ω.1 l (by omega)]; ring
    · simp
  · refine (h.supp ω.1 l z.2).subset fun i hi => ?_
    simp only [anc_c] at hi
    exact left_ne_zero_of_mul hi

/-- The hypotheses of `lem:ggibp` hold. -/
lemma TreeField.fieldOK (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (hr : 1 ≤ r) {F : X → Branch M r → S → ℝ}
    (hF : Measurable fun q : X × Branch M r × S => F q.1 q.2.1 q.2.2) {R : Measure (TDis X M)}
    (hi : ∀ᵐ ω ∂R, Integrable (fun z : Leaf r × S => exp (F ω.1 (br ω.2.2 z.1) z.2)) (mB r π₀ ω.2.1)) :
    FieldOK R (fun ω : TDis X M => mB r π₀ ω.2.1) (fun ω z => F ω.1 (br ω.2.2 z.1) z.2) (aT c) (κT K b0) where
  hm := measurable_mB.comp measurable_snd.fst
  prob ω := inferInstance
  hH := measurable_exT hF
  hHi := hi
  ha j := by
    by_cases hj : ∃ q, encT I q = j
    · obtain ⟨q, rfl⟩ := hj
      have e : (fun x : TDis X M × (Leaf r × S) => aT c x.1 x.2 (encT I q)) = fun x => if q.1.length ≤ r ∧ anc x.2.1 q.1.length = q.1 then
          c x.1.1 q.1.length x.2.2 q.2 else 0 := funext fun x => by simp only [aT, encT_inj.extend_apply, cT]
      rw [e]
      refine Measurable.ite ?_ ((h.cm _ _).comp (measurable_fst.fst.prodMk measurable_snd.snd)) measurable_const
      exact (measurable_snd.fst : Measurable fun x : TDis X M × (Leaf r × S) => x.2.1)
        (MeasurableSet.of_discrete (s := {γ : Leaf r | q.1.length ≤ r ∧ anc γ q.1.length = q.1}))
    · have e : (fun x : TDis X M × (Leaf r × S) => aT c x.1 x.2 j) = fun _ => 0 :=
        funext fun x => Function.extend_apply' _ _ _ hj
      rw [e]; exact measurable_const
  supp ω z := by
    have hfin : (Function.support (cT c ω.1 z)).Finite := by
      refine (Set.finite_iUnion fun l : Fin (r + 1) => (h.supp ω.1 l z.2).image fun i => (anc z.1 l, i)).subset ?_
      rintro ⟨u, i⟩ hq
      by_cases hc : u.length ≤ r ∧ anc z.1 u.length = u
      · refine Set.mem_iUnion.2 ⟨⟨u.length, by omega⟩, i, ?_, Prod.ext hc.2 rfl⟩
        simp only [Function.mem_support, cT, hc, and_self, if_true] at hq
        exact hq
      · exact absurd (by simp only [cT, hc, if_false]) hq
    obtain ⟨N, hN⟩ := (hfin.image (encT I)).bddAbove
    refine ⟨N + 1, fun j hj => ?_⟩
    by_cases hc : ∃ q, encT I q = j
    · obtain ⟨q, rfl⟩ := hc
      simp only [aT, encT_inj.extend_apply]
      by_contra hne
      have := hN ⟨q, hne, rfl⟩
      omega
    · exact Function.extend_apply' _ _ _ hc
  norm ω z := by
    have h1 := h.cov_eq ω z z
    have e : ∑' j, aT c ω z j ^ 2 = ∑' j, aT c ω z j * aT c ω z j := tsum_congr fun j => pow_two _
    rw [e, ← h1, κT, h.diag, one_mul, Jhat, meet_self']
    have : ((r : ℝ) + 1) * dl r = 1 := by unfold dl; field_simp
    rw [this, one_pow]
  κa ω z z' := h.cov_eq ω z z'
  κm := by
    unfold κT
    have h1 : Measurable fun x : TDis X M × (Leaf r × S) × (Leaf r × S) => K x.1.1 x.2.1.2 x.2.2.2 :=
      h.Km.comp (f := fun x : TDis X M × (Leaf r × S) × (Leaf r × S) => (x.1.1, x.2.1.2, x.2.2.2)) (by fun_prop)
    have h2 : Measurable fun x : TDis X M × (Leaf r × S) × (Leaf r × S) => Jhat x.2.1.1 x.2.2.1 :=
      (measurable_of_countable fun q : Leaf r × Leaf r => Jhat q.1 q.2).comp
        (f := fun x : TDis X M × (Leaf r × S) × (Leaf r × S) => (x.2.1.1, x.2.2.1)) (by fun_prop)
    exact h1.mul (h2.pow_const _)

/-! ### Resampling the field -/

/-- The disorder with the field resampled. -/
def ΘT (ins : M → (I → ℝ) → M) (w : TDis X M × (ℕ → ℝ)) : TDis X M :=
  (w.1.1, (w.1.2.1, fun u => ins (w.1.2.2 u) fun i => w.2 (encT I (u, i))))

lemma TreeField.mpΘ (h : TreeField Q P π₀ H H₀ Y ins c K b b0) :
    MeasurePreserving (ΘT (X := X) ins) ((Q.prod (treeLaw P)).prod Γ) (Q.prod (treeLaw P)) := by
  have := expLaw_prob; have := markLaw_prob' (P := P); have := treeLaw_prob (P := P)
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have h1 := mp_resample (fun u : List ℕ => P u.length) (ins := ins) (fun u => h.insP u.length) (encT_inj (I := I))
  have h2 : MeasurePreserving (fun q : ((List ℕ → ℝ) × (List ℕ → M)) × (ℕ → ℝ) =>
      ((q.1.1, fun u => ins (q.1.2 u) fun i => q.2 (encT I (u, i))) : (List ℕ → ℝ) × (List ℕ → M)))
      ((treeLaw P).prod Γ) (treeLaw P) :=
    ((MeasurePreserving.id expLaw).prod h1).comp (measurePreserving_prodAssoc expLaw (markLaw P) Γ)
  exact ((MeasurePreserving.id Q).prod h2).comp (measurePreserving_prodAssoc Q (treeLaw P) Γ)

lemma TreeField.Y_Θ (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (w : TDis X M × (ℕ → ℝ)) (z : Leaf r × S) :
    Y (ΘT ins w).1 (br (ΘT ins w).2.2 z.1) z.2 = Yt (aT c) w.1 w.2 z := by
  have e : br (ΘT ins w).2.2 z.1 = fun l => ins (br w.1.2.2 z.1 l) fun i => w.2 (encT I (anc z.1 l, i)) := rfl
  rw [e]
  show Y w.1.1 _ z.2 = _
  rw [h.Yeq, Yt]
  have e2 : ∑' j, aT c w.1 z j * w.2 j = ∑' q, cT c w.1.1 z q * w.2 (encT I q) :=
    tsum_extend encT_inj (cT c w.1.1 z) (fun j y => y * w.2 j) fun j => zero_mul _
  have anc_c : ∀ (l : Fin (r + 1)) i, cT c w.1.1 z (anc z.1 l, i) = c w.1.1 l z.2 i := fun l i => by
    have hl : (l : ℕ) ≤ r := by omega
    simp only [cT, anc_length z.1 hl, hl, true_and, if_true]
  rw [e2, tree_tsum z.1 (fun u i hu => by simp only [cT, hu, if_false, zero_mul]) fun l => ?_]
  · simp only [anc_c]
  · refine (h.supp w.1.1 l z.2).subset fun i hi => ?_
    simp only [anc_c] at hi
    exact left_ne_zero_of_mul hi

lemma TreeField.H_Θ (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (w : TDis X M × (ℕ → ℝ)) (z : Leaf r × S) :
    H (ΘT ins w).1 (br (ΘT ins w).2.2 z.1) z.2 = H₀ w.1.1 (br w.1.2.2 z.1) z.2 + b * Yt (aT c) w.1 w.2 z := by
  rw [← h.Y_Θ w z]
  exact h.split w.1.1 (br w.1.2.2 z.1) (fun l i => w.2 (encT I (anc z.1 l, i))) z.2

/-- The Gibbs measure of the system. -/
abbrev GT (π₀ : Measure S) (H : X → Branch M r → S → ℝ) (ω : TDis X M) : Measure (Leaf r × S) := gibbsT π₀ (H ω.1) ω.2

/-- The Gibbs measure over the changed reference measure. -/
def GB (π₀ : Measure S) (H : X → Branch M r → S → ℝ) (ω : TDis X M) : Measure (Leaf r × S) :=
  (mB r π₀ ω.2.1).tilted fun z => H ω.1 (br ω.2.2 z.1) z.2

lemma Gq_zero (H : X → Branch M r → S → ℝ) (ω : TDis X M) :
    Gq (fun ω : TDis X M => mB r π₀ ω.2.1) (fun ω z => H ω.1 (br ω.2.2 z.1) z.2) (aT c) 0 (ω, (0 : ℕ → ℝ)) = GB π₀ H ω := by
  unfold Gq Gb GB
  congr 1
  funext z
  simp only [hf, zero_mul, add_zero]

/-- Replica averages are measurable in the disorder. -/
lemma TreeField.avg_meas (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (hr : 1 ≤ r) {s : ℕ} (hs : s ≠ 0)
    {F : TDis X M → (Fin s → Leaf r × S) → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable fun ω : TDis X M => ∫ x, F ω x ∂(Measure.pi fun _ : Fin s => GB π₀ H ω) := by
  have hOK := h.fieldOK hr (F := H) h.hH (R := (0 : Measure (TDis X M))) (by simp)
  have h1 := hOK.measurable_avg' 0 hs (F := fun q x => F q.1 x)
    (hF.comp (f := fun q : (TDis X M × (ℕ → ℝ)) × (Fin s → Leaf r × S) => (q.1.1, q.2)) (by fun_prop))
  have h2 := h1.comp (f := fun ω : TDis X M => (ω, (0 : ℕ → ℝ))) (by fun_prop)
  have e : (fun ω : TDis X M => ∫ x, F ω x ∂(Measure.pi fun _ : Fin s => GB π₀ H ω)) =
      (avg (fun ω : TDis X M => mB r π₀ ω.2.1) (fun ω z => H ω.1 (br ω.2.2 z.1) z.2) (aT c) 0
        fun q x => F q.1 x) ∘ fun ω => (ω, (0 : ℕ → ℝ)) := by
    funext ω
    rw [← Gq_zero (c := c) H ω]
    rfl
  rw [e]; exact h2

/-- The Gibbs measure on the resampled disorder. -/
def GΘ (π₀ : Measure S) (H₀ : X → Branch M r → S → ℝ) (c : X → ℕ → S → I → ℝ) (b : ℝ) (w : TDis X M × (ℕ → ℝ)) :
    Measure (Leaf r × S) :=
  (mB r π₀ w.1.2.1).tilted fun z => H₀ w.1.1 (br w.1.2.2 z.1) z.2 + b * Yt (aT c) w.1 w.2 z

lemma TreeField.GB_Θ (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (w : TDis X M × (ℕ → ℝ)) :
    GB π₀ H (ΘT ins w) = GΘ π₀ H₀ c b w := by
  unfold GB GΘ
  have e2 : (ΘT ins w).2.1 = w.1.2.1 := rfl
  rw [e2]
  congr 1
  funext z
  exact h.H_Θ w z

/-- Replica averages are transferred to the resampled disorder. -/
lemma TreeField.repE_Θ (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (hr : 1 ≤ r) {s : ℕ} (hs : s ≠ 0)
    (F : TDis X M → (Fin s → Leaf r × S) → ℝ) (hF : Measurable (Function.uncurry F)) :
    repE (Q.prod (treeLaw P)) (GT π₀ H) s F = repE ((Q.prod (treeLaw P)).prod Γ) (GΘ π₀ H₀ c b) s
        fun w => F (ΘT ins w) := by
  have := treeLaw_prob (P := P)
  have hae := mB_ae (Q := Q) (P := P) (π₀ := π₀) hr
  have hm := h.avg_meas hr hs hF
  have hmp := h.mpΘ
  unfold repE
  have e1 : ∫ ω, ∫ x, F ω x ∂(Measure.pi fun _ : Fin s => GT π₀ H ω) ∂(Q.prod (treeLaw P)) =
      ∫ ω, ∫ x, F ω x ∂(Measure.pi fun _ : Fin s => GB π₀ H ω) ∂(Q.prod (treeLaw P)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have : GT π₀ H ω = GB π₀ H ω := by unfold GB; rw [hω]; rfl
    rw [this]
  have e2 := integral_map (μ := (Q.prod (treeLaw P)).prod Γ) hmp.measurable.aemeasurable
    (f := fun ω : TDis X M => ∫ x, F ω x ∂(Measure.pi fun _ : Fin s => GB π₀ H ω)) hm.aestronglyMeasurable
  rw [hmp.map_eq] at e2
  rw [e1, e2]
  simp only [h.GB_Θ]

/-- **`lem:ggibp` on the cascade.** The Ghirlanda–Guerra defect of the kernel `K(s,s')Ĵ(γ,γ')^{b₀}` is at most
`(bs)⁻¹E⟨|Y − E⟨Y⟩|⟩`. -/
theorem TreeField.gg (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (hr : 1 ≤ r) (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s)
    {φ : X → (Fin s → Leaf r × S) → ℝ} (hφ : Measurable (Function.uncurry φ)) (hφ1 : ∀ x y, |φ x y| ≤ 1) :
    gDef (Q.prod (treeLaw P)) (GT π₀ H) s (fun ω => φ ω.1) (κT K b0) ≤
      (b * s)⁻¹ * repE (Q.prod (treeLaw P)) (GT π₀ H) 1 fun ω y => |Y ω.1 (br ω.2.2 (y 0).1) (y 0).2 -
        repE (Q.prod (treeLaw P)) (GT π₀ H) 1 fun ω y => Y ω.1 (br ω.2.2 (y 0).1) (y 0).2| := by
  have := treeLaw_prob (P := P)
  have hae := mB_ae (Q := Q) (P := P) (π₀ := π₀) hr
  have hOK := h.fieldOK hr (F := H₀) h.hH₀ (R := Q.prod (treeLaw P)) (by
    filter_upwards [h.int, hae] with ω h1 h2
    rw [h2]; exact h1)
  have key := lem_ggibp (Q.prod (treeLaw P)) Γ hOK (MeasurePreserving.id Γ) (Y := fun w z => Yt (aT c) w.1 w.2 z)
    (fun ω ω' z => rfl) hb one_pos hs (φ := fun ω => φ ω.1)
    (hφ.comp (f := fun q : TDis X M × (Fin s → Leaf r × S) => (q.1.1, q.2)) (by fun_prop)) fun ω y => hφ1 ω.1 y
  simp only [mul_one] at key
  -- measurability of the observables
  have mφ : Measurable fun q : TDis X M × (Fin s → Leaf r × S) => φ q.1.1 q.2 :=
    hφ.comp (f := fun q : TDis X M × (Fin s → Leaf r × S) => (q.1.1, q.2)) (by fun_prop)
  have mφ' : Measurable fun q : TDis X M × (Fin (s + 1) → Leaf r × S) => φ q.1.1 fun i => q.2 i.castSucc := by
    have h1 : Measurable fun q : TDis X M × (Fin (s + 1) → Leaf r × S) => ((q.1.1, fun i : Fin s => q.2 i.castSucc) : X × (Fin s → Leaf r × S)) := by
      fun_prop
    exact hφ.comp h1
  have mκ : ∀ {t : ℕ} (i j : Fin t), Measurable fun q : TDis X M × (Fin t → Leaf r × S) => κT K b0 q.1 (q.2 i) (q.2 j) :=
    fun i j => hOK.κm.comp (f := fun q : TDis X M × (Fin _ → Leaf r × S) => (q.1, q.2 i, q.2 j)) (by fun_prop)
  have mY : Measurable fun q : TDis X M × (Fin 1 → Leaf r × S) => Y q.1.1 (br q.1.2.2 (q.2 0).1) (q.2 0).2 :=
    (measurable_exT h.hY).comp (f := fun q : TDis X M × (Fin 1 → Leaf r × S) => (q.1, q.2 0)) (by fun_prop)
  have eg : gDef (Q.prod (treeLaw P)) (GT π₀ H) s (fun ω => φ ω.1) (κT K b0) =
      gDef ((Q.prod (treeLaw P)).prod Γ) (GΘ π₀ H₀ c b) s (fun w => φ w.1.1) fun w => κT K b0 w.1 := by
    unfold gDef
    rw [h.repE_Θ hr (s := s + 1) (by omega) (fun ω x => φ ω.1 (fun i => x i.castSucc) * κT K b0 ω (x 0) (x (Fin.last s)))
      (mφ'.mul (mκ _ _)), h.repE_Θ hr (s := s) (by omega) (fun ω => φ ω.1) mφ,
      h.repE_Θ hr (s := 2) (by omega) (fun ω x => κT K b0 ω (x 0) (x 1)) (mκ _ _)]
    have e3 : ∀ i : Fin s, (if (i : ℕ) = 0 then 0 else repE (Q.prod (treeLaw P)) (GT π₀ H) (s + 1)
        fun ω x => φ ω.1 (fun i => x i.castSucc) * κT K b0 ω (x 0) (x i.castSucc)) =
        if (i : ℕ) = 0 then 0 else repE ((Q.prod (treeLaw P)).prod Γ) (GΘ π₀ H₀ c b) (s + 1)
          fun w x => φ w.1.1 (fun i => x i.castSucc) * κT K b0 w.1 (x 0) (x i.castSucc) := fun i => by
      rw [h.repE_Θ hr (s := s + 1) (by omega) (fun ω x => φ ω.1 (fun i => x i.castSucc) * κT K b0 ω (x 0) (x i.castSucc))
        (mφ'.mul (mκ _ _))]
      rfl
    rw [Finset.sum_congr rfl fun i _ => e3 i]
    rfl
  have eY : repE (Q.prod (treeLaw P)) (GT π₀ H) 1 (fun ω y => Y ω.1 (br ω.2.2 (y 0).1) (y 0).2) =
      repE ((Q.prod (treeLaw P)).prod Γ) (GΘ π₀ H₀ c b) 1 fun w y => Yt (aT c) w.1 w.2 (y 0) := by
    rw [h.repE_Θ hr one_ne_zero (fun ω y => Y ω.1 (br ω.2.2 (y 0).1) (y 0).2) mY]
    simp only [h.Y_Θ]
  rw [eg]
  refine key.trans (le_of_eq ?_)
  rw [eY]
  congr 1
  rw [h.repE_Θ hr one_ne_zero (fun ω y => |Y ω.1 (br ω.2.2 (y 0).1) (y 0).2 - _|) ((mY.sub_const _).abs)]
  simp only [h.Y_Θ]
  rfl

end Field

end GaussianComparison.Cascade
