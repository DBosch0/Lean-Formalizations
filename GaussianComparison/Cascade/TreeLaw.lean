/-
Paper V, `eq:ruelle`: the measure-theoretic plumbing for the tree induction behind `ruelle_log`.

* `infinitePi_zip`: an infinite product of products is the product of the two infinite products.
* `infinitePi_option`: splitting off one coordinate of an infinite product.
* `infinitePi_cons`: a product over the vertices `List ℕ` of the tree is the root times the products over the
  subtrees `j :: ·`.
* `infinitePi_update`: the root coordinate of a product over `List ℕ` is independent of the others.
-/
import GaussianComparison.Cascade.Poisson

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

universe u v

namespace GaussianComparison.Cascade.Poisson

section Plumbing

/-- The univ set as a finite spanning family in the square cylinders. -/
def fsUniv {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i, X i))
    [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (squareCylinders fun i => {s : Set (X i) | MeasurableSet s}) where
  set := fun _ => univ
  set_mem := fun _ => ⟨∅, fun _ => univ, fun i _ => MeasurableSet.univ, by simp⟩
  finite := fun _ => measure_lt_top _ _
  spanning := iUnion_const _

/-- **Zip**: `Π_i (μ_i ⊗ ν_i) ≅ (Π_i μ_i) ⊗ (Π_i ν_i)`. -/
theorem infinitePi_zip {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i => (μ i).prod (ν i)).map (fun ω => (fun i => (ω i).1, fun i => (ω i).2)) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  classical
  symm
  refine Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet) (fun i => MeasurableSet.univ))
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet) (fun i => MeasurableSet.univ))
    (fsUniv _) (fsUniv _) ?_
  rintro _ ⟨I, t, ht, rfl⟩ _ ⟨I', t', ht', rfl⟩
  simp only [Set.mem_pi, mem_univ, forall_const, mem_setOf_eq] at ht ht'
  have hm : Measurable fun ω : ∀ i, X i × Y i => (fun i => (ω i).1, fun i => (ω i).2) := by fun_prop
  rw [Measure.map_apply hm ((MeasurableSet.pi I.countable_toSet fun i _ => ht i).prod
    (MeasurableSet.pi I'.countable_toSet fun i _ => ht' i))]
  set T : ∀ i, Set (X i) := fun i => if i ∈ I then t i else univ
  set T' : ∀ i, Set (Y i) := fun i => if i ∈ I' then t' i else univ
  have hT : ∀ i, MeasurableSet (T i) := fun i => by simp only [T]; split_ifs <;> simp_all
  have hT' : ∀ i, MeasurableSet (T' i) := fun i => by simp only [T']; split_ifs <;> simp_all
  have hpre : (fun ω : ∀ i, X i × Y i => (fun i => (ω i).1, fun i => (ω i).2)) ⁻¹'
      ((I : Set ι).pi t ×ˢ (I' : Set ι).pi t') = ((I ∪ I' : Finset ι) : Set ι).pi (fun i => T i ×ˢ T' i) := by
    ext ω
    simp only [Set.mem_preimage, mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_union, T, T']
    constructor
    · rintro ⟨h1, h2⟩ i hi
      refine ⟨?_, ?_⟩
      · split_ifs with h
        · exact h1 i h
        · exact mem_univ _
      · split_ifs with h
        · exact h2 i h
        · exact mem_univ _
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := (h i (Or.inl hi)).1; rw [if_pos (Finset.mem_coe.1 hi)] at this; exact this
      · have := (h i (Or.inr hi)).2; rw [if_pos (Finset.mem_coe.1 hi)] at this; exact this
  rw [hpre, Measure.infinitePi_pi _ (fun i _ => (hT i).prod (hT' i)),
    Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht' i)]
  simp_rw [Measure.prod_prod, Finset.prod_mul_distrib]
  congr 1
  · rw [← Finset.prod_subset Finset.subset_union_left (fun i _ hi => by simp [T, hi])]
    exact Finset.prod_congr rfl fun i hi => by simp [T, hi]
  · rw [← Finset.prod_subset Finset.subset_union_right (fun i _ hi => by simp [T', hi])]
    exact Finset.prod_congr rfl fun i hi => by simp [T', hi]

/-- **Option split**: `μ_none ⊗ Π_j μ_{some j} ≅ Π_o μ_o`. -/
theorem infinitePi_option {κ : Type*} {X : Option κ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    ((μ none).prod (Measure.infinitePi fun j => μ (some j))).map
      (fun p : X none × (∀ j, X (some j)) => fun o => Option.rec p.1 p.2 o) = Measure.infinitePi μ := by
  classical
  have hm : Measurable fun p : X none × (∀ j, X (some j)) => fun o => (Option.rec p.1 p.2 o : X o) := by
    refine measurable_pi_iff.2 fun o => ?_
    cases o with
    | none => exact measurable_fst
    | some j => exact (measurable_pi_apply j).comp measurable_snd
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set T : ∀ o, Set (X o) := fun o => if o ∈ s then t o else univ
  have hpre : (fun p : X none × (∀ j, X (some j)) => fun o => (Option.rec p.1 p.2 o : X o)) ⁻¹'
      ((s : Set (Option κ)).pi t) = T none ×ˢ ((eraseNone s : Finset κ) : Set κ).pi (fun j => t (some j)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_eraseNone, T]
    constructor
    · intro h
      refine ⟨?_, fun j hj => h (some j) hj⟩
      split_ifs with h0
      · exact h none h0
      · exact mem_univ _
    · rintro ⟨h0, h1⟩ o ho
      cases o with
      | none => rwa [if_pos ho] at h0
      | some j => exact h1 j ho
  have hT0 : MeasurableSet (T none) := by simp only [T]; split_ifs <;> simp_all
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun j hj => ht _)]
  have hsub : s ⊆ insertNone (eraseNone s) := by rw [insertNone_eraseNone]; exact Finset.subset_insert _ _
  have h1 : ∏ o ∈ s, μ o (t o) = ∏ o ∈ s, μ o (T o) :=
    Finset.prod_congr rfl fun o ho => by simp [T, ho]
  rw [h1, Finset.prod_subset hsub (fun o _ ho => by simp [T, ho]), prod_insertNone]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [T, mem_eraseNone.1 hj]


/-- A vertex function from its root value and its subtrees. -/
def consT {X : Type*} (z : X) (T : ℕ → List ℕ → X) : List ℕ → X
  | [] => z
  | j :: u => T j u

/-- The root/children coordinates of a vertex. -/
def toOpt : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | j :: u => some (j, u)

lemma toOpt_inj : Function.Injective toOpt := by
  intro u v h
  cases u <;> cases v <;> simp_all [toOpt]

lemma measurable_consT {X : Type*} [MeasurableSpace X] :
    Measurable fun p : X × (ℕ → List ℕ → X) => consT p.1 p.2 := by
  refine measurable_pi_iff.2 fun u => ?_
  cases u with
  | nil => exact measurable_fst
  | cons j u => exact (measurable_pi_apply u).comp ((measurable_pi_apply j).comp measurable_snd)

/-- **Root and subtrees**: a product over the vertices is the root times the products over the subtrees. -/
theorem infinitePi_cons {X : Type*} [MeasurableSpace X] (μ : List ℕ → Measure X) [∀ u, IsProbabilityMeasure (μ u)] :
    ((μ []).prod (Measure.infinitePi fun j => Measure.infinitePi fun u => μ (j :: u))).map
      (fun p => consT p.1 p.2) = Measure.infinitePi μ := by
  set Pπ : Option (ℕ × List ℕ) → Measure X := fun o => Option.rec (μ []) (fun p => μ (p.1 :: p.2)) o
  haveI : ∀ o, IsProbabilityMeasure (Pπ o) := fun o => by cases o <;> simp only [Pπ] <;> infer_instance
  have hA := Measure.map_infinitePi_infinitePi_of_inj (P := Pπ) toOpt_inj
  have hμ : (fun u => Pπ (toOpt u)) = μ := by
    funext u; cases u <;> rfl
  rw [hμ] at hA
  have hB := infinitePi_option (X := fun _ => X) Pπ
  have hC := Measure.infinitePi_map_curry_symm (X := X) (fun (j : ℕ) (u : List ℕ) => μ (j :: u))
  have hU : Measurable (⇑(MeasurableEquiv.curry ℕ (List ℕ) X).symm) := MeasurableEquiv.measurable _
  have hR : Measurable fun p : X × (ℕ × List ℕ → X) => fun o => (Option.rec p.1 p.2 o : X) := by
    refine measurable_pi_iff.2 fun o => ?_
    cases o with
    | none => exact measurable_fst
    | some j => exact (measurable_pi_apply j).comp measurable_snd
  have hI : Measurable fun (ω : Option (ℕ × List ℕ) → X) (i : List ℕ) => ω (toOpt i) := by fun_prop
  rw [← hA, ← hB]
  simp only [Pπ]
  rw [← hC, ← Measure.map_id (μ := μ []), Measure.map_prod_map _ _ measurable_id hU,
    Measure.map_map hR (measurable_id.prodMap hU), Measure.map_map hI (hR.comp (measurable_id.prodMap hU)),
    Measure.map_id]
  congr 1
  funext p u
  cases u <;> rfl


/-- **The root is independent of the rest**: replacing the root coordinate of a product over the vertices by an
independent draw of the same law does not change the law. -/
theorem infinitePi_update {X : Type*} [MeasurableSpace X] (μ : List ℕ → Measure X)
    [∀ u, IsProbabilityMeasure (μ u)] :
    ((μ []).prod (Measure.infinitePi μ)).map (fun p => Function.update p.2 [] p.1) = Measure.infinitePi μ := by
  have h := infinitePi_cons μ
  set Pc := Measure.infinitePi fun j => Measure.infinitePi fun u => μ (j :: u)
  have hupd : Measurable fun p : X × (List ℕ → X) => Function.update p.2 [] p.1 := by
    refine measurable_pi_iff.2 fun u => ?_
    by_cases hu : u = []
    · subst hu; simpa using measurable_fst
    · simp only [Function.update_of_ne hu]; exact (measurable_pi_apply u).comp measurable_snd
  have hsnd : Measurable fun q : X × (X × (ℕ → List ℕ → X)) => (q.1, q.2.2) :=
    measurable_fst.prodMk measurable_snd.snd
  calc ((μ []).prod (Measure.infinitePi μ)).map (fun p => Function.update p.2 [] p.1)
      = ((μ []).prod (((μ []).prod Pc).map (fun p => consT p.1 p.2))).map
          (fun p => Function.update p.2 [] p.1) := by rw [h]
    _ = (((μ []).prod ((μ []).prod Pc)).map (Prod.map id fun p => consT p.1 p.2)).map
          (fun p => Function.update p.2 [] p.1) := by
        rw [← Measure.map_prod_map _ _ measurable_id measurable_consT, Measure.map_id]
    _ = ((μ []).prod ((μ []).prod Pc)).map ((fun p => consT p.1 p.2) ∘ fun q => (q.1, q.2.2)) := by
        rw [Measure.map_map hupd (measurable_id.prodMap measurable_consT)]
        congr 1
        funext q u
        cases u with
        | nil => simp [consT]
        | cons j u => simp [consT, Function.update_of_ne (List.cons_ne_nil j u)]
    _ = (((μ []).prod ((μ []).prod Pc)).map fun q => (q.1, q.2.2)).map (fun p => consT p.1 p.2) :=
        (Measure.map_map measurable_consT hsnd).symm
    _ = Measure.infinitePi μ := by
        rw [show (fun q : X × (X × (ℕ → List ℕ → X)) => (q.1, q.2.2)) = Prod.map id Prod.snd from rfl,
          ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_snd_prod,
          measure_univ, one_smul, h]

end Plumbing


/-! ### The tree sum -/

section Tree

variable {M : Type u} [MeasurableSpace M]

/-- I.i.d. `Exp(1)` variables on the vertices. -/
def expL : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ => eM

/-- Independent marks on the vertices, with law `P l` at depth `l`. -/
def markL (P : ℕ → Measure M) : Measure (List ℕ → M) := Measure.infinitePi fun u => P u.length

/-- The cascade and the marks. -/
def treeL (P : ℕ → Measure M) : Measure ((List ℕ → ℝ) × (List ℕ → M)) := expL.prod (markL P)

instance : IsProbabilityMeasure expL := by unfold expL; infer_instance

instance markL_prob (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] : IsProbabilityMeasure (markL P) := by
  unfold markL; infer_instance

instance treeL_prob (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] : IsProbabilityMeasure (treeL P) := by
  unfold treeL; infer_instance

/-- The subtree below the child `j`. -/
def sh {α : Type*} (j : ℕ) (f : List ℕ → α) : List ℕ → α := fun u => f (j :: u)

/-- The arrivals `e_{[k]}` below the root. -/
def rootA (e : List ℕ → ℝ) : ℕ → ℝ := fun k => e [k]

/-- Prepending a mark to a sequence of marks. -/
def cnM (z : M) (l : ℕ → M) : ℕ → M
  | 0 => z
  | i + 1 => l i

lemma measurable_cnM : Measurable fun p : M × (ℕ → M) => cnM p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

lemma measurable_sh {α : Type*} [MeasurableSpace α] (j : ℕ) : Measurable (sh (α := α) j) :=
  measurable_pi_iff.2 fun u => measurable_pi_apply _

lemma measurable_rootA : Measurable rootA := measurable_pi_iff.2 fun k => measurable_pi_apply _

/-- **The tree sum** `Σ_γ u_γ Y(marks along γ)` with exponents `ζs` from the top, computed recursively: the root sum
over the children `j` with weights `Γ_j^{−1/ζ}` of the subtree sums. A leaf `Y` sees the marks along its branch,
root first. -/
def TS : List ℝ → ((ℕ → M) → ℝ≥0∞) → (List ℕ → ℝ) → (List ℕ → M) → ℝ≥0∞
  | [], Y, _, m => Y fun _ => m []
  | ζ :: zs, Y, e, m =>
      ∑' j, ENNReal.ofReal (wS ζ (rootA e) j) * TS zs (fun l => Y (cnM (m []) l)) (sh j e) (sh j m)

/-- **The `[0,∞]` recursion**: `Y_r = Y`, `Y_{l−1} = (E_l Y_l^{ζ_l})^{1/ζ_l}`. -/
def YR : List ℝ → (ℕ → Measure M) → ((ℕ → M) → ℝ≥0∞) → M → ℝ≥0∞
  | [], _, Y, z => Y fun _ => z
  | ζ :: zs, P, Y, z => (∫⁻ z', YR zs (fun l => P (l + 1)) (fun l => Y (cnM z l)) z' ^ ζ ∂P 1) ^ (1 / ζ)

/-- The tree sum does not see the arrival at its root. -/
lemma TS_congr_e : ∀ (zs : List ℝ) (Y : (ℕ → M) → ℝ≥0∞) (e e' : List ℕ → ℝ) (m : List ℕ → M),
    (∀ u, u ≠ [] → e u = e' u) → TS zs Y e m = TS zs Y e' m
  | [], Y, e, e', m, h => rfl
  | ζ :: zs, Y, e, e', m, h => by
    simp only [TS]
    have hr : rootA e = rootA e' := funext fun k => h [k] (List.cons_ne_nil _ _)
    rw [hr]
    refine tsum_congr fun j => ?_
    rw [TS_congr_e zs _ (sh j e) (sh j e') (sh j m) fun u _ => h (j :: u) (List.cons_ne_nil _ _)]

/-- With a constant leaf the tree sum does not see the marks. -/
lemma TS_const : ∀ (zs : List ℝ) (c : ℝ≥0∞) (e : List ℕ → ℝ) (m m' : List ℕ → M),
    TS zs (fun _ => c) e m = TS zs (fun _ => c) e m'
  | [], c, e, m, m' => rfl
  | ζ :: zs, c, e, m, m' => by
    simp only [TS]
    exact tsum_congr fun j => by rw [TS_const zs c (sh j e) (sh j m) (sh j m')]

lemma YR_one : ∀ (zs : List ℝ) (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (z : M),
    (∀ ζ ∈ zs, 0 < ζ) → YR zs P (fun _ => 1) z = 1
  | [], P, _, z, _ => rfl
  | ζ :: zs, P, _, z, hz => by
    simp only [YR]
    have : ∀ z', YR zs (fun l => P (l + 1)) (fun _ => 1) z' = 1 := fun z' =>
      YR_one zs (fun l => P (l + 1)) z' fun ζ' h => hz ζ' (List.mem_cons_of_mem _ h)
    simp only [this, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one]

/-- Measurability of the tree sum, with a parameter. -/
lemma measurable_TS : ∀ (zs : List ℝ) {Θ : Type*} [MeasurableSpace Θ] (Y : Θ → (ℕ → M) → ℝ≥0∞)
    (hY : Measurable (Function.uncurry Y)) (E : Θ → List ℕ → ℝ) (hE : Measurable E) (m : Θ → List ℕ → M)
    (hm : Measurable m), Measurable fun θ => TS zs (Y θ) (E θ) (m θ)
  | [], Θ, _, Y, hY, E, hE, m, hm => by
    simp only [TS]
    exact hY.comp (measurable_id.prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply []).comp hm))
  | ζ :: zs, Θ, _, Y, hY, E, hE, m, hm => by
    simp only [TS]
    refine Measurable.tsum fun j => ?_
    refine (ENNReal.measurable_ofReal.comp ((measurable_wS j).comp (measurable_rootA.comp hE))).mul ?_
    refine measurable_TS zs (fun θ l => Y θ (cnM (m θ []) l)) ?_ (fun θ => sh j (E θ)) ((measurable_sh j).comp hE)
      (fun θ => sh j (m θ)) ((measurable_sh j).comp hm)
    exact hY.comp (measurable_fst.prodMk (measurable_cnM.comp
      (((measurable_pi_apply []).comp (hm.comp measurable_fst)).prodMk measurable_snd)))

/-- Measurability of the `[0,∞]` recursion in the root mark, with a parameter. -/
lemma measurable_YR : ∀ (zs : List ℝ) (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {Θ : Type u}
    [MeasurableSpace Θ] (Y : Θ → (ℕ → M) → ℝ≥0∞), Measurable (Function.uncurry Y) →
    Measurable fun q : Θ × M => YR zs P (Y q.1) q.2
  | [], P, _, Θ, _, Y, hY => by
    simp only [YR]
    exact hY.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))
  | ζ :: zs, P, _, Θ, _, Y, hY => by
    simp only [YR]
    have h := measurable_YR zs (fun l => P (l + 1)) (Θ := Θ × M) (fun q l => Y q.1 (cnM q.2 l))
      (hY.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_cnM.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    exact ((h.pow_const ζ).lintegral_prod_right').pow_const _

lemma measurable_TS0 (zs : List ℝ) {Y : (ℕ → M) → ℝ≥0∞} (hY : Measurable Y) :
    Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => TS zs Y x.1 x.2 :=
  measurable_TS zs (fun _ => Y) (hY.comp measurable_snd) _ measurable_fst _ measurable_snd

end Tree


/-! ### Integrals over the tree -/

section Integrals

variable {M : Type u} [MeasurableSpace M]

lemma lint_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [SFinite ν] {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.2 ∂(μ.prod ν) = ∫⁻ y, f y ∂ν := by
  rw [lintegral_prod (fun p : α × β => f p.2) (hf.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

lemma infinitePi_zip' {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.infinitePi (fun i => (μ i).prod (ν i)) =
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map fun p i => (p.1 i, p.2 i) := by
  rw [← infinitePi_zip, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (Measure.map_id).symm

/-- The subtrees of the arrivals. -/
abbrev Pie : Measure (ℕ → List ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expL

/-- The subtrees of the marks. -/
abbrev Pim (P : ℕ → Measure M) : Measure (ℕ → List ℕ → M) :=
  Measure.infinitePi fun _ : ℕ => markL fun l => P (l + 1)

lemma lint_markL (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {f : (ℕ → List ℕ → M) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ m, f (fun j => sh j m) ∂markL P = ∫⁻ T, f T ∂Pim P := by
  have h := infinitePi_cons (fun u : List ℕ => P u.length)
  rw [markL, ← h, lintegral_map (f := fun m => f (fun j => sh j m))
    (hf.comp (measurable_pi_iff.2 fun j => measurable_sh j)) measurable_consT]
  exact lint_snd _ _ hf

lemma lint_expL {f : (ℕ → ℝ) → (ℕ → List ℕ → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ e, f (rootA e) (fun j => sh j e) ∂expL = ∫⁻ T, f (fun k => T k []) T ∂Pie := by
  have h := infinitePi_cons (fun _ : List ℕ => eM)
  have hm : Measurable fun e : List ℕ → ℝ => f (rootA e) (fun j => sh j e) :=
    hf.comp (measurable_rootA.prodMk (measurable_pi_iff.2 fun j => measurable_sh j))
  have hk : Measurable fun T : ℕ → List ℕ → ℝ => fun k => T k [] :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply []).comp (measurable_pi_apply k)
  rw [expL, ← h, lintegral_map (f := fun e => f (rootA e) (fun j => sh j e)) hm measurable_consT]
  exact lint_snd eM Pie (f := fun T => f (fun k => T k []) T) (by exact hf.comp (hk.prodMk measurable_id))

lemma Pie_update :
    Pie = (nuE.prod Pie).map fun q : (ℕ → ℝ) × (ℕ → List ℕ → ℝ) => fun j => Function.update (q.2 j) [] (q.1 j) := by
  have hupd : Measurable fun p : ℝ × (List ℕ → ℝ) => Function.update p.2 [] p.1 := by
    refine measurable_pi_iff.2 fun u => ?_
    by_cases hu : u = []
    · subst hu; simpa using measurable_fst
    · simp only [Function.update_of_ne hu]; exact (measurable_pi_apply u).comp measurable_snd
  have h1 := infinitePi_update (fun _ : List ℕ => eM)
  have h2 := Measure.infinitePi_map_pi (fun _ : ℕ => eM.prod expL) (f := fun _ => fun p : ℝ × (List ℕ → ℝ) =>
    Function.update p.2 [] p.1) (fun _ => hupd)
  have h3 := infinitePi_zip' (fun _ : ℕ => eM) (fun _ : ℕ => expL)
  simp only [Pie]
  conv_lhs => rw [show (fun _ : ℕ => expL) = fun _ : ℕ => (eM.prod expL).map
    (fun p : ℝ × (List ℕ → ℝ) => Function.update p.2 [] p.1) from funext fun _ => h1.symm]
  rw [← h2, h3, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma lint_Pie {f : (ℕ → ℝ) → (ℕ → List ℕ → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ T, f (fun k => T k []) T ∂Pie =
      ∫⁻ q, f q.1 (fun j => Function.update (q.2 j) [] (q.1 j)) ∂(nuE.prod Pie) := by
  have hu : Measurable fun q : (ℕ → ℝ) × (ℕ → List ℕ → ℝ) => fun j => Function.update (q.2 j) [] (q.1 j) := by
    refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun u => ?_
    by_cases hu : u = []
    · subst hu; simp only [Function.update_self]; exact (measurable_pi_apply j).comp measurable_fst
    · simp only [Function.update_of_ne hu]
      exact (measurable_pi_apply u).comp ((measurable_pi_apply j).comp measurable_snd)
  conv_lhs => rw [Pie_update]
  have hk : Measurable fun T : ℕ → List ℕ → ℝ => fun k => T k [] :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply []).comp (measurable_pi_apply k)
  rw [lintegral_map (f := fun T => f (fun k => T k []) T) (by exact hf.comp (hk.prodMk measurable_id)) hu]
  refine lintegral_congr fun q => ?_
  simp

/-- **One step of the tree**: given the root mark `z`, the tree sum is `(E Z^ζ)^{1/ζ} S_1`, where `Z` is a subtree
sum with the root mark prepended to its leaf. -/
theorem TS_step {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (zs : List ℝ) (P : ℕ → Measure M)
    [∀ l, IsProbabilityMeasure (P l)] {Y : (ℕ → M) → ℝ≥0∞} (hY : Measurable Y) {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Measurable g) (z : M) :
    ∫⁻ x, g (TS (ζ :: zs) Y x.1 (Function.update x.2 [] z)) ∂treeL P =
      ∫⁻ e, g ((∫⁻ x, TS zs (fun l => Y (cnM z l)) x.1 x.2 ^ ζ ∂treeL fun l => P (l + 1)) ^ (1 / ζ) *
        S1 ζ e) ∂nuE := by
  set P' : ℕ → Measure M := fun l => P (l + 1)
  set Yz : (ℕ → M) → ℝ≥0∞ := fun l => Y (cnM z l)
  have hcz : Measurable fun l : ℕ → M => cnM z l := measurable_cnM.comp (measurable_const.prodMk measurable_id)
  have hYz : Measurable Yz := hY.comp hcz
  set Z : (List ℕ → ℝ) × (List ℕ → M) → ℝ≥0∞ := fun x => TS zs Yz x.1 x.2
  have hZ : Measurable Z := measurable_TS0 zs hYz
  -- the integrand in the subtree coordinates
  set G : (ℕ → ℝ) → (ℕ → List ℕ → ℝ) → (ℕ → List ℕ → M) → ℝ≥0∞ :=
    fun a T Tm => g (∑' j, ENNReal.ofReal (wS ζ a j) * Z (T j, Tm j))
  have hZj : ∀ j, Measurable fun q : (ℕ → ℝ) × ((ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M)) => Z (q.2.1 j, q.2.2 j) :=
    fun j => hZ.comp (f := fun q : (ℕ → ℝ) × ((ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M)) => (q.2.1 j, q.2.2 j))
      (by fun_prop)
  have hwj : ∀ j, Measurable fun q : (ℕ → ℝ) × ((ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M)) =>
      ENNReal.ofReal (wS ζ q.1 j) := fun j => ENNReal.measurable_ofReal.comp ((measurable_wS j).comp measurable_fst)
  have hG : Measurable fun q : (ℕ → ℝ) × ((ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M)) => G q.1 q.2.1 q.2.2 :=
    hg.comp (f := fun q : (ℕ → ℝ) × ((ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M)) =>
      ∑' j, ENNReal.ofReal (wS ζ q.1 j) * Z (q.2.1 j, q.2.2 j)) (Measurable.tsum fun j => (hwj j).mul (hZj j))
  have hG2 : ∀ a, Measurable fun p : (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M) => G a p.1 p.2 := fun a =>
    hG.comp (f := fun p : (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M) => (a, p)) (measurable_const.prodMk measurable_id)
  have hG' : Measurable fun q : ((ℕ → ℝ) × (ℕ → List ℕ → ℝ)) × (ℕ → List ℕ → M) => G q.1.1 q.1.2 q.2 :=
    hG.comp (f := fun q : ((ℕ → ℝ) × (ℕ → List ℕ → ℝ)) × (ℕ → List ℕ → M) => (q.1.1, (q.1.2, q.2)))
      (by fun_prop)
  have hGi : Measurable fun x : (ℕ → ℝ) × (ℕ → List ℕ → ℝ) => ∫⁻ Tm, G x.1 x.2 Tm ∂Pim P :=
    hG'.lintegral_prod_right'
  have key : ∀ e m, TS (ζ :: zs) Y e (Function.update m [] z) =
      ∑' j, ENNReal.ofReal (wS ζ (rootA e) j) * Z (sh j e, sh j m) := by
    intro e m
    simp only [TS, Function.update_self, Z, Yz]
    refine tsum_congr fun j => ?_
    congr 2
  have hupdz : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => Function.update x.2 [] z := by
    refine measurable_pi_iff.2 fun u => ?_
    by_cases hu : u = []
    · subst hu; simp
    · simp only [Function.update_of_ne hu]; exact (measurable_pi_apply u).comp measurable_snd
  have hF : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) =>
      g (TS (ζ :: zs) Y x.1 (Function.update x.2 [] z)) :=
    hg.comp (f := fun x : (List ℕ → ℝ) × (List ℕ → M) => TS (ζ :: zs) Y x.1 (Function.update x.2 [] z))
      (measurable_TS (ζ :: zs) (fun _ => Y) (hY.comp measurable_snd) _ measurable_fst _ hupdz)
  -- the left side
  have hL : ∫⁻ x, g (TS (ζ :: zs) Y x.1 (Function.update x.2 [] z)) ∂treeL P =
      ∫⁻ q, ∫⁻ Tm, G q.1 q.2 Tm ∂Pim P ∂(nuE.prod Pie) := by
    rw [treeL, lintegral_prod _ hF.aemeasurable]
    simp_rw [key]
    have h1 : ∀ e, ∫⁻ m, g (∑' j, ENNReal.ofReal (wS ζ (rootA e) j) * Z (sh j e, sh j m)) ∂markL P =
        ∫⁻ Tm, G (rootA e) (fun j => sh j e) Tm ∂Pim P := fun e =>
      lint_markL P (f := fun Tm => G (rootA e) (fun j => sh j e) Tm)
        (hG.comp (f := fun Tm : ℕ → List ℕ → M => (rootA e, ((fun j => sh j e), Tm))) (by fun_prop))
    simp_rw [h1]
    rw [lint_expL (f := fun a T => ∫⁻ Tm, G a T Tm ∂Pim P) hGi, lint_Pie (f := fun a T => ∫⁻ Tm, G a T Tm ∂Pim P) hGi]
    refine lintegral_congr fun q => lintegral_congr fun Tm => ?_
    simp only [G]
    congr 1
    refine tsum_congr fun j => ?_
    congr 1
    exact TS_congr_e zs Yz _ _ _ fun u hu => Function.update_of_ne hu _ _
  -- the right side
  have hc : Measurable fun e => (∫⁻ x, Z x ^ ζ ∂treeL P') ^ (1 / ζ) * S1 ζ e := measurable_const.mul measurable_S1
  have hlaw := law_SZe (ρ := treeL P') hζ hZ
  have hSZ : Measurable fun x => g (SZe Z ζ x) := hg.comp (measurable_SZe hZ)
  have hR : ∫⁻ e, g ((∫⁻ x, Z x ^ ζ ∂treeL P') ^ (1 / ζ) * S1 ζ e) ∂nuE =
      ∫⁻ x, g (SZe Z ζ x) ∂muS (treeL P') := by
    rw [← lintegral_map hg hc, ← hlaw, lintegral_map hg (measurable_SZe hZ)]
  have hRHS : (∫⁻ x, TS zs (fun l => Y (cnM z l)) x.1 x.2 ^ ζ ∂treeL fun l => P (l + 1)) =
      ∫⁻ x, Z x ^ ζ ∂treeL P' := rfl
  rw [hL, hRHS, hR, muS, lintegral_prod (fun x => g (SZe Z ζ x)) hSZ.aemeasurable,
    lintegral_prod (fun x => ∫⁻ Tm, G x.1 x.2 Tm ∂Pim P) hGi.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hzip := infinitePi_zip' (fun _ : ℕ => expL) (fun _ : ℕ => markL P')
  have hSa : Measurable fun ω : ℕ → (List ℕ → ℝ) × (List ℕ → M) => g (SZe Z ζ (a, ω)) :=
    hSZ.comp (f := fun ω : ℕ → (List ℕ → ℝ) × (List ℕ → M) => (a, ω)) (measurable_const.prodMk measurable_id)
  rw [show (Measure.infinitePi fun _ : ℕ => treeL P') =
      Measure.infinitePi (fun _ : ℕ => expL.prod (markL P')) from rfl, hzip,
    lintegral_map hSa (by fun_prop)]
  have hm2 : Measurable fun p : (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M) =>
      g (SZe Z ζ (a, fun i => (p.1 i, p.2 i))) :=
    hSa.comp (f := fun p : (ℕ → List ℕ → ℝ) × (ℕ → List ℕ → M) => fun i => (p.1 i, p.2 i)) (by fun_prop)
  rw [lintegral_prod _ hm2.aemeasurable]
  rfl

lemma lint_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (ν : Measure β) [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.1 ∂(μ.prod ν) = ∫⁻ x, f x ∂μ := by
  rw [lintegral_prod (fun p : α × β => f p.1) (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

lemma measurable_YR0 (zs : List ℝ) (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    {Y : (ℕ → M) → ℝ≥0∞} (hY : Measurable Y) : Measurable (YR zs P Y) :=
  (measurable_YR zs P (Θ := PUnit.{u + 1}) (fun _ => Y) (hY.comp measurable_snd)).comp
    (f := fun z : M => (PUnit.unit, z)) (measurable_const.prodMk measurable_id)

/-- Fixing the root mark: `E h = ∫ E h(·, root = z') dP₀(z')`. -/
lemma lint_root (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    {h : (List ℕ → ℝ) × (List ℕ → M) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂treeL P = ∫⁻ z', ∫⁻ x, h (x.1, Function.update x.2 [] z') ∂treeL P ∂P 0 := by
  have hu := infinitePi_update (fun u : List ℕ => P u.length)
  have hupd : Measurable fun p : M × (List ℕ → M) => Function.update p.2 [] p.1 := by
    refine measurable_pi_iff.2 fun u => ?_
    by_cases hu : u = []
    · subst hu; simpa using measurable_fst
    · simp only [Function.update_of_ne hu]; exact (measurable_pi_apply u).comp measurable_snd
  have hj : Measurable fun q : ((List ℕ → ℝ) × M) × (List ℕ → M) => h (q.1.1, Function.update q.2 [] q.1.2) :=
    hh.comp (f := fun q : ((List ℕ → ℝ) × M) × (List ℕ → M) => (q.1.1, Function.update q.2 [] q.1.2))
      (measurable_fst.fst.prodMk (hupd.comp (f := fun q : ((List ℕ → ℝ) × M) × (List ℕ → M) => (q.1.2, q.2))
        (measurable_fst.snd.prodMk measurable_snd)))
  have hj2 : Measurable fun q : (List ℕ → ℝ) × M => ∫⁻ m, h (q.1, Function.update m [] q.2) ∂markL P :=
    hj.lintegral_prod_right'
  rw [treeL, lintegral_prod h hh.aemeasurable]
  have h1 : ∀ e, ∫⁻ m, h (e, m) ∂markL P = ∫⁻ z', ∫⁻ m, h (e, Function.update m [] z') ∂markL P ∂P 0 := by
    intro e
    have hm : Measurable fun m : List ℕ → M => h (e, m) := hh.comp (measurable_const.prodMk measurable_id)
    conv_lhs => rw [markL, ← hu]
    rw [lintegral_map hm hupd, lintegral_prod (fun a : M × (List ℕ → M) => h (e, Function.update a.2 [] a.1))
      (by exact (hm.comp hupd).aemeasurable)]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun x z' => ∫⁻ m, h (x, Function.update m [] z') ∂markL P)
    (by exact hj2.aemeasurable)]
  refine lintegral_congr fun z' => ?_
  rw [lintegral_prod (fun x : (List ℕ → ℝ) × (List ℕ → M) => h (x.1, Function.update x.2 [] z'))
    (hj.comp (f := fun x : (List ℕ → ℝ) × (List ℕ → M) => ((x.1, z'), x.2)) (by fun_prop)).aemeasurable]

/-- **The law of the tree sum**: given the root mark `z`, the tree sum `Σ_γ u_γ Y_γ` has the law of `Y₀(z) · Σ_γ u_γ`,
where `Y₀` is the `[0,∞]` recursion `YR`. Every exponent lies in `(0,1)`; no order and no moment is needed. -/
theorem TS_law : ∀ (zs : List ℝ) (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    {Y : (ℕ → M) → ℝ≥0∞}, Measurable Y → (∀ ζ ∈ zs, ζ ∈ Ioo (0 : ℝ) 1) → ∀ {g : ℝ≥0∞ → ℝ≥0∞}, Measurable g →
    ∀ z : M, ∫⁻ x, g (TS zs Y x.1 (Function.update x.2 [] z)) ∂treeL P =
      ∫⁻ e, g (YR zs P Y z * TS zs (fun _ => 1) e (fun _ => z)) ∂expL
  | [], P, _, Y, hY, hzs, g, hg, z => by
    simp only [TS, YR, Function.update_self, mul_one, lintegral_const, measure_univ]
  | ζ :: zs, P, _, Y, hY, hzs, g, hg, z => by
    have hζ : ζ ∈ Ioo (0 : ℝ) 1 := hzs ζ (List.mem_cons_self ..)
    have hzs' : ∀ ζ' ∈ zs, ζ' ∈ Ioo (0 : ℝ) 1 := fun ζ' h => hzs ζ' (List.mem_cons_of_mem _ h)
    have hcz : ∀ z : M, Measurable fun l : ℕ → M => cnM z l := fun z =>
      measurable_cnM.comp (measurable_const.prodMk measurable_id)
    -- the moment of the subtree sums
    set μU : ℝ≥0∞ := ∫⁻ e, TS zs (fun _ => 1) e (fun _ => z) ^ ζ ∂expL
    have hU : Measurable fun e : List ℕ → ℝ => TS zs (fun _ => 1) e (fun _ => z) :=
      measurable_TS zs (fun _ => fun _ => 1) measurable_const (fun e => e) measurable_id _ measurable_const
    have hmom : ∀ (Y' : (ℕ → M) → ℝ≥0∞), Measurable Y' →
        ∫⁻ x, TS zs Y' x.1 x.2 ^ ζ ∂treeL (fun l => P (l + 1)) = (∫⁻ z', YR zs (fun l => P (l + 1)) Y' z' ^ ζ ∂P 1) * μU := by
      intro Y' hY'
      have hT := measurable_TS0 zs hY'
      rw [lint_root (fun l => P (l + 1)) (h := fun x => TS zs Y' x.1 x.2 ^ ζ) (hT.pow_const ζ), ← lintegral_mul_const _
        ((measurable_YR0 zs (fun l => P (l + 1)) hY').pow_const ζ)]
      refine lintegral_congr fun z' => ?_
      rw [TS_law zs (fun l => P (l + 1)) hY' hzs' (g := fun y => y ^ ζ) (measurable_id.pow_const ζ) z']
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hζ.1.le]
      refine (lintegral_congr fun e => by rw [TS_const zs 1 e (fun _ => z') (fun _ => z)]).trans ?_
      rw [lintegral_const_mul _ (hU.pow_const ζ)]
    -- the left side
    rw [TS_step hζ zs P hY hg z, hmom (fun l => Y (cnM z l)) (hY.comp (hcz z)), ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hζ.1).le]
    -- the right side, as a tree sum with a constant leaf
    have hc : Measurable fun y => g (YR (ζ :: zs) P Y z * y) := hg.comp (measurable_const.mul measurable_id)
    have hR : ∫⁻ e, g (YR (ζ :: zs) P Y z * TS (ζ :: zs) (fun _ => 1) e (fun _ => z)) ∂expL =
        ∫⁻ x, (fun y => g (YR (ζ :: zs) P Y z * y)) (TS (ζ :: zs) (fun _ => 1) x.1 (Function.update x.2 [] z))
          ∂treeL P := by
      have hU1 : Measurable fun e : List ℕ → ℝ => TS (ζ :: zs) (fun _ => 1) e (fun _ => z) :=
        measurable_TS (ζ :: zs) (fun _ => fun _ => 1) measurable_const (fun e => e) measurable_id _ measurable_const
      rw [treeL, ← lint_fst expL (markL P) (f := fun e => g (YR (ζ :: zs) P Y z * TS (ζ :: zs) (fun _ => 1) e (fun _ => z)))
        (by exact hc.comp hU1)]
      refine lintegral_congr fun x => ?_
      simp only []
      rw [TS_const (ζ :: zs) 1 x.1 (Function.update x.2 [] z) (fun _ => z)]
    rw [hR, TS_step hζ zs P measurable_const hc z]
    have h1 : ∫⁻ x, TS zs (fun l => (fun _ => (1 : ℝ≥0∞)) (cnM z l)) x.1 x.2 ^ ζ ∂treeL (fun l => P (l + 1)) = μU := by
      rw [hmom _ measurable_const]
      simp only [YR_one zs (fun l => P (l + 1)) _ fun ζ' h => (hzs' ζ' h).1, ENNReal.one_rpow, lintegral_const, measure_univ,
        one_mul]
    rw [h1]
    simp_rw [mul_assoc]
    rfl

end Integrals

/-! ### Moments of the stable variable -/

section Moments

variable {ζ : ℝ}

/-- **Tail bound**: `P(S_1 > x) ≤ K_ζ x^{−ζ}/(1 − e^{−1})`, by Markov's inequality for `1 − e^{−S_1/x}`. -/
lemma S1_tail (hζ : ζ ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    nuE {e | ENNReal.ofReal x < S1 ζ e} ≤ ENNReal.ofReal (Kζ ζ * x ^ (-ζ) / (1 - exp (-1))) := by
  set t := 1 / x
  have ht : 0 < t := one_div_pos.2 hx
  set f : (ℕ → ℝ) → ℝ := fun e => 1 - gL t (S1 ζ e)
  have hfm : Measurable f := measurable_const.sub ((gL_cont ht).measurable.comp measurable_S1)
  have hf0 : ∀ e, 0 ≤ f e := fun e => by simp only [f]; linarith [(gL_mem ht.le (S1 ζ e)).2]
  have hf1 : ∀ e, f e ≤ 1 := fun e => by simp only [f]; linarith [(gL_mem ht.le (S1 ζ e)).1]
  have hfi : Integrable f nuE := Integrable.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun e => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 e)]; exact hf1 e)
  have hgm : Measurable fun e => gL t (S1 ζ e) := (gL_cont ht).measurable.comp measurable_S1
  have hgi : Integrable (fun e => gL t (S1 ζ e)) nuE := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gL_mem ht.le (S1 ζ e)).1]; exact (gL_mem ht.le _).2)
  have hint : ∫ e, f e ∂nuE = 1 - exp (-(t ^ ζ * Kζ ζ)) := by
    simp only [f]
    rw [integral_sub (integrable_const _) hgi, lap_S1 hζ ht]
    simp
  set ε := 1 - exp (-1 : ℝ)
  have hε : 0 < ε := by simp only [ε]; linarith [(Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num))]
  have hsub : {e | ENNReal.ofReal x < S1 ζ e} ⊆ {e | ε ≤ f e} := by
    intro e he
    simp only [mem_setOf_eq] at he ⊢
    simp only [f, gL]
    split_ifs with htop
    · simp only [ε]; linarith [exp_pos (-1 : ℝ)]
    · have hxs : x < (S1 ζ e).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hx.le htop).1 he
      have h1 : 1 < t * (S1 ζ e).toReal := by
        simp only [t]; rw [one_div, ← div_eq_inv_mul, one_lt_div hx]; exact hxs
      have := exp_lt_exp.2 (show -(t * (S1 ζ e).toReal) < -1 by linarith)
      simp only [ε]; linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf0) hfi ε
  rw [hint] at hmk
  have hexp : 1 - exp (-(t ^ ζ * Kζ ζ)) ≤ t ^ ζ * Kζ ζ := by linarith [add_one_le_exp (-(t ^ ζ * Kζ ζ))]
  have htz : t ^ ζ = x ^ (-ζ) := by simp only [t]; rw [one_div, inv_rpow hx.le, rpow_neg hx.le]
  have hreal : nuE.real {e | ε ≤ f e} ≤ Kζ ζ * x ^ (-ζ) / ε := by
    rw [htz] at hexp hmk
    rw [le_div_iff₀ hε]; linarith
  calc nuE {e | ENNReal.ofReal x < S1 ζ e} ≤ nuE {e | ε ≤ f e} := measure_mono hsub
    _ = ENNReal.ofReal (nuE.real {e | ε ≤ f e}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **Moments**: `E S_1^β < ∞` for `0 < β < ζ`. -/
lemma S1_mom (hζ : ζ ∈ Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) (hβζ : β < ζ) : ∫⁻ e, S1 ζ e ^ β ∂nuE < ⊤ := by
  set f : (ℕ → ℝ) → ℝ := fun e => (S1 ζ e).toReal
  have hfm : Measurable f := measurable_S1.ennreal_toReal
  have hae : ∀ᵐ e ∂nuE, S1 ζ e ^ β = ENNReal.ofReal (f e ^ β) := by
    filter_upwards [S1_lt_top hζ] with e he
    simp only [f]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ.le, ENNReal.ofReal_toReal he.ne]
  rw [lintegral_congr_ae hae, lintegral_rpow_eq_lintegral_meas_lt_mul nuE (Eventually.of_forall fun e =>
    ENNReal.toReal_nonneg) hfm.aemeasurable hβ]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  set C := Kζ ζ / (1 - exp (-1 : ℝ))
  set G : ℝ → ℝ≥0∞ := fun t => (Ioc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (t ^ (β - 1))) t +
    (Ioi (1 : ℝ)).indicator (fun t => ENNReal.ofReal (C * t ^ (β - 1 - ζ))) t
  have hbd : ∀ t ∈ Ioi (0 : ℝ), nuE {a | t < f a} * ENNReal.ofReal (t ^ (β - 1)) ≤ G t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsub : {a | t < f a} ⊆ {e | ENNReal.ofReal t < S1 ζ e} := fun a ha =>
      (ENNReal.ofReal_lt_iff_lt_toReal ht0.le (by
        intro h; simp only [mem_setOf_eq, f, h, ENNReal.toReal_top] at ha; linarith)).2 ha
    by_cases h1 : t ≤ 1
    · have : G t ≥ ENNReal.ofReal (t ^ (β - 1)) := by
        simp only [G, Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, h1⟩)]; exact le_self_add
      refine le_trans ?_ this
      calc nuE {a | t < f a} * ENNReal.ofReal (t ^ (β - 1)) ≤ 1 * ENNReal.ofReal (t ^ (β - 1)) :=
            mul_le_mul_of_nonneg_right prob_le_one zero_le'
        _ = _ := one_mul _
    · have h1' : 1 < t := lt_of_not_ge h1
      have : G t = ENNReal.ofReal (C * t ^ (β - 1 - ζ)) := by
        simp only [G, Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => h1 h.2),
          Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from h1'), zero_add]
      rw [this]
      calc nuE {a | t < f a} * ENNReal.ofReal (t ^ (β - 1))
          ≤ ENNReal.ofReal (Kζ ζ * t ^ (-ζ) / (1 - exp (-1))) * ENNReal.ofReal (t ^ (β - 1)) :=
            mul_le_mul_of_nonneg_right ((measure_mono hsub).trans (S1_tail hζ ht0)) zero_le'
        _ = ENNReal.ofReal (C * t ^ (β - 1 - ζ)) := by
            rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg Kζ_nonneg (rpow_nonneg ht0.le _))
              (by linarith [(Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num))]))]
            congr 1
            simp only [C]
            rw [show β - 1 - ζ = -ζ + (β - 1) by ring, rpow_add ht0]
            ring
  have hGm : Measurable G := by
    refine Measurable.add ?_ ?_
    · exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioc
    · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))).indicator
        measurableSet_Ioi
  calc ∫⁻ t in Ioi 0, nuE {a | t < f a} * ENNReal.ofReal (t ^ (β - 1))
      ≤ ∫⁻ t in Ioi 0, G t := setLIntegral_mono hGm hbd
    _ ≤ ∫⁻ t, G t := setLIntegral_le_lintegral _ _
    _ = (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (β - 1))) +
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (C * t ^ (β - 1 - ζ)) := by
        rw [lintegral_add_left (f := fun t => (Ioc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (t ^ (β - 1))) t)
          (by exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioc),
          lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioi]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
        · have hI : IntegrableOn (fun t : ℝ => t ^ (β - 1)) (Ioc 0 1) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
              (intervalIntegral.intervalIntegrable_rpow' (by linarith))
          exact hI.lintegral_lt_top
        · have hI : IntegrableOn (fun t : ℝ => C * t ^ (β - 1 - ζ)) (Ioi 1) :=
            (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C
          exact hI.lintegral_lt_top

/-- `E e_0 < ∞`. -/
lemma e0_lint : ∫⁻ e, ENNReal.ofReal (e 0) ∂nuE < ⊤ := by
  rw [lintegral_nuE_eval ENNReal.measurable_ofReal, lintegral_eM ENNReal.measurable_ofReal]
  have hI : IntegrableOn (fun x : ℝ => exp (-x) * x ^ ((2 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent two_pos
  have h1 : (fun x : ℝ => (Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (exp (-x))) x * ENNReal.ofReal x) =
      (Ici (0 : ℝ)).indicator fun x => ENNReal.ofReal (exp (-x) * x ^ ((2 : ℝ) - 1)) := by
    funext x
    by_cases hx : x ∈ Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (exp_pos _).le]
      norm_num
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [h1, lintegral_indicator measurableSet_Ici]
  exact ((integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 hI).lintegral_lt_top

/-- `log S_1` is integrable. -/
lemma S1_log (hζ : ζ ∈ Ioo (0 : ℝ) 1) : Integrable (fun e => log (S1 ζ e).toReal) nuE := by
  set β := ζ / 2
  have hβ : 0 < β := half_pos hζ.1
  have hmom := S1_mom hζ hβ (half_lt_self hζ.1)
  have hm : Measurable fun e => log (S1 ζ e).toReal := measurable_S1.ennreal_toReal.log
  have hp : Integrable (fun e => (S1 ζ e ^ β).toReal) nuE :=
    integrable_toReal_of_lintegral_ne_top (measurable_S1.pow_const β).aemeasurable hmom.ne
  have he0 : Integrable (fun e : ℕ → ℝ => e 0) nuE := by
    refine ⟨(measurable_pi_apply 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact e0_lint
    · filter_upwards [nuE_pos] with e he; exact (he 0).le
  refine Integrable.mono' ((hp.div_const β).add (he0.div_const ζ)) hm.aestronglyMeasurable ?_
  filter_upwards [nuE_pos, S1_lt_top hζ] with e he hS
  have hw : ENNReal.ofReal (wS ζ e 0) ≤ S1 ζ e := ENNReal.le_tsum (f := fun i => ENNReal.ofReal (wS ζ e i)) 0
  have hw0 : 0 < wS ζ e 0 := wS_pos he 0
  have hy : wS ζ e 0 ≤ (S1 ζ e).toReal := (ENNReal.ofReal_le_iff_le_toReal hS.ne).1 hw
  have hy0 : 0 < (S1 ζ e).toReal := lt_of_lt_of_le hw0 hy
  have hwe : wS ζ e 0 = e 0 ^ (-1 / ζ) := by
    simp only [wS, Gam, zero_add, Finset.sum_range_one]; rw [max_eq_left (he 0).le]
  have hlow : -log (S1 ζ e).toReal ≤ e 0 / ζ := by
    have h1 := log_le_log hw0 hy
    rw [hwe, log_rpow (he 0)] at h1
    have h2 : log (e 0) ≤ e 0 := (log_le_sub_one_of_pos (he 0)).trans (by linarith)
    have h4 : 1 / ζ * log (e 0) ≤ 1 / ζ * e 0 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hζ.1).le
    have h5 : -1 / ζ * log (e 0) = -(1 / ζ * log (e 0)) := by ring
    have h6 : e 0 / ζ = 1 / ζ * e 0 := by ring
    linarith
  have hup : log (S1 ζ e).toReal ≤ (S1 ζ e ^ β).toReal / β := by
    rw [← ENNReal.toReal_rpow]; exact log_le_rpow_div hy0.le hβ
  have hpos1 : 0 ≤ (S1 ζ e ^ β).toReal / β := div_nonneg ENNReal.toReal_nonneg hβ.le
  have hpos2 : 0 ≤ e 0 / ζ := div_nonneg (he 0).le hζ.1.le
  rw [Real.norm_eq_abs, abs_le]
  show -((S1 ζ e ^ β).toReal / β + e 0 / ζ) ≤ _ ∧ _ ≤ (S1 ζ e ^ β).toReal / β + e 0 / ζ
  constructor <;> linarith

end Moments

/-! ### The normalisation `U = Σ_γ u_γ` -/

section Norm

/-- The tree sum is the same for any type of marks when the leaf is constant. -/
lemma TS_const_type {M : Type u} {M' : Type v} : ∀ (zs : List ℝ) (c : ℝ≥0∞) (e : List ℕ → ℝ) (m : List ℕ → M)
    (m' : List ℕ → M'), TS zs (fun _ => c) e m = TS zs (fun _ => c) e m'
  | [], c, e, m, m' => rfl
  | ζ :: zs, c, e, m, m' => by
    simp only [TS]
    exact tsum_congr fun j => by rw [TS_const_type zs c (sh j e) (sh j m) (sh j m')]

/-- `U = Σ_γ u_γ`, the normalisation of the cascade weights. -/
def UT (zs : List ℝ) (e : List ℕ → ℝ) : ℝ≥0∞ := TS (M := PUnit.{1}) zs (fun _ => 1) e fun _ => PUnit.unit

lemma measurable_UT (zs : List ℝ) : Measurable (UT zs) :=
  measurable_TS zs (fun _ => fun _ => 1) measurable_const (fun e => e) measurable_id _ measurable_const

lemma UT_step {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (zs : List ℝ) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ e, g (UT (ζ :: zs) e) ∂expL = ∫⁻ e, g ((∫⁻ e', UT zs e' ^ ζ ∂expL) ^ (1 / ζ) * S1 ζ e) ∂nuE := by
  have h := TS_step (M := PUnit.{1}) hζ zs (fun _ => Measure.dirac PUnit.unit) (Y := fun _ => 1) measurable_const hg
    PUnit.unit
  have hl : ∫⁻ x, g (TS (ζ :: zs) (fun _ => (1 : ℝ≥0∞)) x.1 (Function.update x.2 [] (PUnit.unit : PUnit.{1})))
      ∂treeL (fun _ => Measure.dirac (PUnit.unit : PUnit.{1})) = ∫⁻ e, g (UT (ζ :: zs) e) ∂expL := by
    rw [treeL, ← lint_fst expL (markL fun _ => Measure.dirac (PUnit.unit : PUnit.{1}))
      (f := fun e => g (UT (ζ :: zs) e)) (hg.comp (measurable_UT _))]
    rfl
  have hr : ∫⁻ x, TS zs (fun l => (fun _ => (1 : ℝ≥0∞)) (cnM (PUnit.unit : PUnit.{1}) l)) x.1 x.2 ^ ζ
      ∂treeL (fun l => (fun _ => Measure.dirac (PUnit.unit : PUnit.{1})) (l + 1)) =
      ∫⁻ e', UT zs e' ^ ζ ∂expL := by
    rw [treeL, ← lint_fst expL (markL fun l => (fun _ => Measure.dirac (PUnit.unit : PUnit.{1})) (l + 1))
      (f := fun e => UT zs e ^ ζ) ((measurable_UT _).pow_const ζ)]
    rfl
  rw [← hl, h, hr]

/-- Equal integrals of all functions give equal laws. -/
lemma map_eq_of_lint {α' β' : Type*} [MeasurableSpace α'] [MeasurableSpace β'] {μ : Measure α'} {ν : Measure β'}
    {F : α' → ℝ≥0∞} {G : β' → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ g : ℝ≥0∞ → ℝ≥0∞, Measurable g → ∫⁻ x, g (F x) ∂μ = ∫⁻ y, g (G y) ∂ν) : μ.map F = ν.map G := by
  ext S hS
  rw [Measure.map_apply hF hS, Measure.map_apply hG hS]
  have := h (S.indicator 1) (measurable_one.indicator hS)
  rwa [show (fun x => S.indicator 1 (F x)) = (F ⁻¹' S).indicator (1 : α' → ℝ≥0∞) from rfl,
    show (fun y => S.indicator 1 (G y)) = (G ⁻¹' S).indicator (1 : β' → ℝ≥0∞) from rfl,
    lintegral_indicator_one (hF hS), lintegral_indicator_one (hG hS)] at this

lemma ae_of_map_eq {α' β' : Type*} [MeasurableSpace α'] [MeasurableSpace β'] {μ : Measure α'} {ν : Measure β'}
    {F : α' → ℝ≥0∞} {G : β' → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (h : μ.map F = ν.map G)
    {S : Set ℝ≥0∞} (hS : MeasurableSet S) (hν : ∀ᵐ y ∂ν, G y ∈ S) : ∀ᵐ x ∂μ, F x ∈ S := by
  have h1 : ∀ᵐ s ∂ν.map G, s ∈ S := (ae_map_iff hG.aemeasurable hS).2 hν
  rw [← h] at h1
  exact (ae_map_iff hF.aemeasurable hS).1 h1

/-- The properties of the normalisation along a strictly increasing list of exponents in `(0,1)`. -/
structure NormOK (zs : List ℝ) : Prop where
  pos : ∀ᵐ e ∂expL, 0 < UT zs e
  fin : ∀ᵐ e ∂expL, UT zs e < ⊤
  mom : ∀ β, 0 < β → (∀ ζ ∈ zs.head?, β < ζ) → ∫⁻ e, UT zs e ^ β ∂expL < ⊤
  log : Integrable (fun e => log (UT zs e).toReal) expL

theorem normOK : ∀ zs : List ℝ, (∀ ζ ∈ zs, ζ ∈ Ioo (0 : ℝ) 1) → zs.Pairwise (· < ·) → NormOK zs
  | [], _, _ => by
    refine ⟨Eventually.of_forall fun e => ?_, Eventually.of_forall fun e => ?_, fun β hβ _ => ?_, ?_⟩
    · simp [UT, TS]
    · simp [UT, TS]
    · simp [UT, TS]
    · simp [UT, TS]
  | ζ :: zs, hzs, hp => by
    have hζ : ζ ∈ Ioo (0 : ℝ) 1 := hzs ζ (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hp
    have IH := normOK zs (fun ζ' h => hzs ζ' (List.mem_cons_of_mem _ h)) hp.2
    set m := ∫⁻ e', UT zs e' ^ ζ ∂expL
    have hmt : m < ⊤ := IH.mom ζ hζ.1 fun ζ' h => hp.1 ζ' (List.mem_of_mem_head? h)
    have hm0 : m ≠ 0 := by
      intro h0
      rw [lintegral_eq_zero_iff ((measurable_UT zs).pow_const ζ)] at h0
      have : ∀ᵐ e ∂expL, False := by
        filter_upwards [h0, IH.pos, IH.fin] with e h1 h2 h3
        simp only [Pi.zero_apply] at h1
        exact (ENNReal.rpow_pos h2 h3.ne).ne' h1
      obtain ⟨e, he⟩ := this.exists
      exact he
    set κ := m ^ (1 / ζ)
    have hκ0 : κ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm0) hmt.ne).ne'
    have hκt : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hζ.1).le hmt.ne
    have hS : Measurable fun e => κ * S1 ζ e := measurable_const.mul measurable_S1
    have hlaw : expL.map (UT (ζ :: zs)) = nuE.map fun e => κ * S1 ζ e :=
      map_eq_of_lint (measurable_UT _) hS fun g hg => UT_step hζ zs hg
    refine ⟨?_, ?_, fun β hβ hβζ => ?_, ?_⟩
    · refine ae_of_map_eq (S := Ioi 0) (measurable_UT _) hS hlaw measurableSet_Ioi ?_
      filter_upwards [S1_pos (ζ := ζ)] with e he
      exact ENNReal.mul_pos hκ0 he.ne'
    · refine ae_of_map_eq (S := Iio ⊤) (measurable_UT _) hS hlaw measurableSet_Iio ?_
      filter_upwards [S1_lt_top hζ] with e he
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hκt) he
    · have hβ' : β < ζ := hβζ ζ rfl
      rw [UT_step hζ zs (g := fun y => y ^ β) (measurable_id.pow_const β)]
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le]
      rw [lintegral_const_mul _ (measurable_S1.pow_const β)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hβ.le hκt) (S1_mom hζ hβ hβ')
    · have hf : Measurable fun y : ℝ≥0∞ => log y.toReal := ENNReal.measurable_toReal.log
      have h1 : Integrable (fun y : ℝ≥0∞ => log y.toReal) (nuE.map fun e => κ * S1 ζ e) := by
        rw [integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable]
        refine ((integrable_const (log κ.toReal)).add (S1_log hζ)).congr ?_
        filter_upwards [S1_pos (ζ := ζ), S1_lt_top hζ] with e h0 ht
        simp only [Function.comp_apply, ENNReal.toReal_mul]
        rw [log_mul (ENNReal.toReal_pos hκ0 hκt).ne' (ENNReal.toReal_pos h0.ne' ht.ne).ne']
        rfl
      rw [← hlaw] at h1
      exact (integrable_map_measure hf.aestronglyMeasurable (measurable_UT _).aemeasurable).1 h1

end Norm

/-! ### The law of the tree sum and its logarithm -/

section LogLaw

variable {M : Type u} [MeasurableSpace M]

/-- **The law of the tree sum**, with a random root mark: `Σ_γ u_γ Y_γ ∼ Y₀(z) · U`, with `z ∼ P₀` independent of
`U = Σ_γ u_γ`. -/
theorem A_law (zs : List ℝ) (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {Y : (ℕ → M) → ℝ≥0∞}
    (hY : Measurable Y) (hzs : ∀ ζ ∈ zs, ζ ∈ Ioo (0 : ℝ) 1) :
    (treeL P).map (fun x => TS zs Y x.1 x.2) = ((P 0).prod expL).map fun q => YR zs P Y q.1 * UT zs q.2 := by
  have hA := measurable_TS0 zs hY
  have hΦ : Measurable fun q : M × (List ℕ → ℝ) => YR zs P Y q.1 * UT zs q.2 :=
    ((measurable_YR0 zs P hY).comp measurable_fst).mul ((measurable_UT zs).comp measurable_snd)
  refine map_eq_of_lint hA hΦ fun g hg => ?_
  rw [lint_root P (h := fun x => g (TS zs Y x.1 x.2)) (hg.comp hA),
    lintegral_prod (fun q : M × (List ℕ → ℝ) => g (YR zs P Y q.1 * UT zs q.2)) (hg.comp hΦ).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [TS_law zs P hY hzs hg z]
  refine lintegral_congr fun e => ?_
  simp only [UT]
  rw [TS_const_type zs 1 e (fun _ => z) (fun _ => PUnit.unit)]

/-- **`E log Σ_γ u_γ Y_γ = E log Y₀ + E log U`**, when `Y₀ ∈ (0,∞)` a.s. with `log Y₀` integrable. -/
theorem A_log (zs : List ℝ) (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {Y : (ℕ → M) → ℝ≥0∞}
    (hY : Measurable Y) (hzs : ∀ ζ ∈ zs, ζ ∈ Ioo (0 : ℝ) 1) (N : NormOK zs)
    (h0 : ∀ᵐ z ∂P 0, 0 < YR zs P Y z ∧ YR zs P Y z < ⊤)
    (hl : Integrable (fun z => log (YR zs P Y z).toReal) (P 0)) :
    Integrable (fun x => log (TS zs Y x.1 x.2).toReal) (treeL P) ∧
      ∫ x, log (TS zs Y x.1 x.2).toReal ∂treeL P =
        ∫ z, log (YR zs P Y z).toReal ∂P 0 + ∫ e, log (UT zs e).toReal ∂expL := by
  have hA := measurable_TS0 zs hY
  have hΦ : Measurable fun q : M × (List ℕ → ℝ) => YR zs P Y q.1 * UT zs q.2 :=
    ((measurable_YR0 zs P hY).comp measurable_fst).mul ((measurable_UT zs).comp measurable_snd)
  have hf : Measurable fun y : ℝ≥0∞ => log y.toReal := ENNReal.measurable_toReal.log
  have hlaw := A_law zs P hY hzs
  have hsplit : (fun q : M × (List ℕ → ℝ) => log (YR zs P Y q.1 * UT zs q.2).toReal) =ᵐ[(P 0).prod expL]
      fun q => log (YR zs P Y q.1).toReal + log (UT zs q.2).toReal := by
    have h1 : ∀ᵐ q ∂(P 0).prod expL, 0 < YR zs P Y q.1 ∧ YR zs P Y q.1 < ⊤ :=
      (Measure.quasiMeasurePreserving_fst (μ := P 0) (ν := expL)).ae h0
    have h2 : ∀ᵐ q ∂(P 0).prod expL, 0 < UT zs q.2 ∧ UT zs q.2 < ⊤ :=
      (Measure.quasiMeasurePreserving_snd (μ := P 0) (ν := expL)).ae (N.pos.and N.fin)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [ENNReal.toReal_mul, log_mul (ENNReal.toReal_pos hq1.1.ne' hq1.2.ne).ne'
      (ENNReal.toReal_pos hq2.1.ne' hq2.2.ne).ne']
  have hint2 : Integrable (fun q : M × (List ℕ → ℝ) => log (YR zs P Y q.1).toReal + log (UT zs q.2).toReal)
      ((P 0).prod expL) :=
    (hl.comp_fst expL).add (N.log.comp_snd (P 0))
  have hint1 : Integrable (fun q : M × (List ℕ → ℝ) => log (YR zs P Y q.1 * UT zs q.2).toReal)
      ((P 0).prod expL) := hint2.congr hsplit.symm
  have hI : Integrable (fun y : ℝ≥0∞ => log y.toReal) ((treeL P).map fun x => TS zs Y x.1 x.2) := by
    rw [hlaw, integrable_map_measure hf.aestronglyMeasurable hΦ.aemeasurable]
    exact hint1
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hA.aemeasurable).1 hI, ?_⟩
  rw [← integral_map hA.aemeasurable hf.aestronglyMeasurable, hlaw,
    integral_map hΦ.aemeasurable hf.aestronglyMeasurable, integral_congr_ae hsplit,
    integral_add (hl.comp_fst expL) (N.log.comp_snd (P 0)),
    integral_fun_fst (f := fun z => log (YR zs P Y z).toReal),
    integral_fun_snd (f := fun e => log (UT zs e).toReal)]
  simp

end LogLaw

end GaussianComparison.Cascade.Poisson
