/-
Paper V, `lem:finsync`, first half: limits of replica arrays.

* `repLaw P G`: the law of `(ω, x¹, x², …)` with `x^i` i.i.d. from `G ω`. It reproduces `repE` (`integral_rep`) and is
  invariant under transpositions of replicas (`repLaw_swap`).
* `ArrS r`: the compact space of pairs of arrays `(𝖪, Ĵ)` with entries in `[−1,1]`, unit diagonal, symmetric, positive
  semi-definite, and `Ĵ ∈ {δ, 2δ, …, 1}`.
* `measure_ext_mono`: finite measures on a compact space that agree on the monomials of a separating finite family agree
  (Stone–Weierstrass).
* `scalarGG_of_mono`: exchangeable arrays with the GG identities for monomials satisfy `ScalarGG`.
-/
import GaussianComparison.Cascade.Lower
import GaussianComparison.Cascade.CascadeTower

open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Infinitely many replicas -/

section Rep

variable {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C]

lemma measurable_infPi {G : Ω → Measure C} (hG : Measurable G) (hp : ∀ ω, IsProbabilityMeasure (G ω)) :
    Measurable fun ω => Measure.infinitePi fun _ : ℕ => G ω := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_squareCylinders (α := fun _ : ℕ => C)).symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ) ?_
  rintro S ⟨s, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  have e : (fun ω => (Measure.infinitePi fun _ : ℕ => G ω) ((s : Set ℕ).pi t)) = fun ω => ∏ i ∈ s, G ω (t i) :=
    funext fun ω => Measure.infinitePi_pi _ fun i _ => ht' i
  rw [e]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht' i)).comp hG

/-- The kernel `ω ↦ G(ω)^{⊗ℕ}`. -/
def repK (G : Ω → Measure C) (hG : Measurable G) (hp : ∀ ω, IsProbabilityMeasure (G ω)) : Kernel Ω (ℕ → C) :=
  ⟨fun ω => Measure.infinitePi fun _ : ℕ => G ω, measurable_infPi hG hp⟩

variable (P : Measure Ω) [IsProbabilityMeasure P] {G : Ω → Measure C} (hG : Measurable G) (hp : ∀ ω, IsProbabilityMeasure (G ω))

instance : IsMarkovKernel (repK G hG hp) := ⟨fun ω => by
  show IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => G ω); infer_instance⟩

/-- The law of `(ω, x¹, x², …)`. -/
def repLaw : Measure (Ω × (ℕ → C)) := P ⊗ₘ repK G hG hp

instance : IsProbabilityMeasure (repLaw P hG hp) := by unfold repLaw; infer_instance

lemma integral_rep {s : ℕ} {F : Ω → (Fin s → C) → ℝ} (hF : Measurable (Function.uncurry F)) {B : ℝ} (hB : ∀ ω x, |F ω x| ≤ B) :
    ∫ z, F z.1 (fun i => z.2 i) ∂repLaw P hG hp = repE P G s F := by
  have hm : Measurable fun z : Ω × (ℕ → C) => F z.1 fun i : Fin s => z.2 i :=
    hF.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd))
  have hi : Integrable (fun z : Ω × (ℕ → C) => F z.1 fun i : Fin s => z.2 i) (repLaw P hG hp) :=
    Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun z => hB _ _)
  unfold repLaw at hi ⊢
  rw [Measure.integral_compProd hi]
  unfold repE
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hr : Measurable fun x : ℕ → C => fun i : Fin s => x i := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have e : (Measure.infinitePi fun _ : ℕ => G ω).map (fun x => fun i : Fin s => x i) = Measure.pi fun _ : Fin s => G ω := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => G ω) (f := fun i : Fin s => (i : ℕ)) Fin.val_injective
  show ∫ x, F ω (fun i => x i) ∂(Measure.infinitePi fun _ : ℕ => G ω) = _
  refine Eq.trans ?_ (congrArg (fun κ => ∫ y, F ω y ∂κ) e)
  exact (integral_map hr.aemeasurable (hF.of_uncurry_left.aestronglyMeasurable)).symm

lemma repLaw_swap (a b : ℕ) : (repLaw P hG hp).map (fun z => (z.1, fun i => z.2 (Equiv.swap a b i))) = repLaw P hG hp := by
  have hr : Measurable fun x : ℕ → C => fun i : ℕ => x (Equiv.swap a b i) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hm : Measurable fun z : Ω × (ℕ → C) => (z.1, fun i => z.2 (Equiv.swap a b i)) :=
    measurable_fst.prodMk (hr.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hm hA]
  unfold repLaw
  rw [Measure.compProd_apply (hm hA), Measure.compProd_apply hA]
  refine lintegral_congr fun ω => ?_
  have e : (Measure.infinitePi fun _ : ℕ => G ω).map (fun x => fun i : ℕ => x (Equiv.swap a b i)) = Measure.infinitePi fun _ : ℕ => G ω :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => G ω) (f := fun i : ℕ => Equiv.swap a b i) (Equiv.swap a b).injective
  show (Measure.infinitePi fun _ : ℕ => G ω) _ = (Measure.infinitePi fun _ : ℕ => G ω) _
  conv_rhs => rw [← e]
  rw [Measure.map_apply hr (measurable_prodMk_left hA)]
  rfl

end Rep

/-! ### Measures and monomials -/

theorem measure_ext_mono {Z ι : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [Fintype ι] (c : ι → C(Z, ℝ)) (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y)
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ι → ℕ, ∫ x, ∏ i, c i x ^ n i ∂μ = ∫ x, ∏ i, c i x ^ n i ∂ν) : μ = ν := by
  classical
  have hint : ∀ (f : C(Z, ℝ)) (κ : Measure Z) [IsFiniteMeasure κ], Integrable f κ := fun f κ _ =>
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  set A : Subalgebra ℝ C(Z, ℝ) := Algebra.adjoin ℝ (Set.range c)
  have hA : ∀ g ∈ A, ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
    intro g hg
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hg
    have hmon : ∀ g ∈ Submonoid.closure (Set.range c), ∃ n : ι → ℕ, ∀ x, g x = ∏ i, c i x ^ n i := fun g hg => by
      induction hg using Submonoid.closure_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        refine ⟨Pi.single i 1, fun x => ?_⟩
        rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
        simp
      | one => exact ⟨0, fun x => by simp⟩
      | mul f g _ _ hf hg =>
        obtain ⟨n, hn⟩ := hf
        obtain ⟨n', hn'⟩ := hg
        exact ⟨n + n', fun x => by simp [hn, hn', pow_add, Finset.prod_mul_distrib]⟩
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, hn⟩ := hmon g hg
      simp_rw [hn]; exact h n
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (hint f μ) (hint g μ), integral_add (hint f ν) (hint g ν), hf, hg]
    | smul a f _ hf =>
      simp only [ContinuousMap.smul_apply, integral_smul, hf]
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y hxy => by
    by_contra hcon
    push Not at hcon
    exact hxy (hsep x y fun i => hcon _ ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩)
  have : HasOuterApproxClosed Z := by
    let : TopologicalSpace.MetrizableSpace Z := TopologicalSpace.metrizableSpace_of_t3_secondCountable Z
    infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : f.toContinuousMap ∈ A.topologicalClosure := by rw [hdense]; trivial
  refine eq_of_forall_dist_le fun ε hε => ?_
  set M := μ.real Set.univ + ν.real Set.univ + 1
  have hM : 0 < M := by positivity
  obtain ⟨g, hgA, hg⟩ := Metric.mem_closure_iff.1 hf (ε / M) (by positivity)
  have key : ∀ {κ : Measure Z} [IsFiniteMeasure κ], |∫ x, f x ∂κ - ∫ x, g x ∂κ| ≤ ε / M * κ.real Set.univ := fun {κ} _ => by
    have hfi := hint f.toContinuousMap κ
    have hgi := hint g κ
    rw [← integral_sub (f := fun x => f x) hfi hgi]
    refine norm_integral_le_of_norm_le_const (μ := κ) (f := fun x => f x - g x) (C := ε / M) (Eventually.of_forall fun x => ?_)
    have := ContinuousMap.dist_apply_le_dist (f := f.toContinuousMap) (g := g) x
    rw [Real.dist_eq] at this
    exact this.trans hg.le
  have h1 := abs_le.1 (key (κ := μ))
  have h2 := abs_le.1 (key (κ := ν))
  rw [hA g hgA] at h1
  rw [Real.dist_eq]
  have h3 : ε / M * μ.real Set.univ + ε / M * ν.real Set.univ ≤ ε := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left (by simp only [M]; linarith) hε.le
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-! ### The space of arrays -/

/-- `[−1,1]`. -/
abbrev I1 : Type := Set.Icc (-1 : ℝ) 1

/-- The values of `Ĵ`. -/
def Jval (r : ℕ) : Set ℝ := (fun l : ℕ => ((l : ℝ) + 1) * dl r) '' (range (r + 1) : Set ℕ)

lemma isClosed_Jval (r : ℕ) : IsClosed (Jval r) := ((range (r + 1)).finite_toSet.image _).isClosed

/-- Pairs of arrays `(𝖪, Ĵ)`. -/
def ArrS (r : ℕ) : Set (Fin 2 → ℕ → ℕ → I1) :=
  {x | (∀ j i, (x j i i : ℝ) = 1) ∧ (∀ j i i', (x j i i' : ℝ) = x j i' i) ∧
    (∀ j (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ i, ∑ i', c i * c i' * (x j i i' : ℝ)) ∧ ∀ i i', (x 1 i i' : ℝ) ∈ Jval r}

/-- The type of such pairs. -/
abbrev ArrT (r : ℕ) : Type := ArrS r

lemma cont_entry (j : Fin 2) (i i' : ℕ) : Continuous fun x : Fin 2 → ℕ → ℕ → I1 => (x j i i' : ℝ) := by fun_prop

lemma isClosed_ArrS (r : ℕ) : IsClosed (ArrS r) := by
  simp only [ArrS, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun i => isClosed_eq (cont_entry j i i) continuous_const)
    (IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun i' =>
      isClosed_eq (cont_entry j i i') (cont_entry j i' i)) (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun j => isClosed_iInter fun N => isClosed_iInter fun c => isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun i' _ => continuous_const.mul (cont_entry j i i')
  · exact isClosed_iInter fun i => isClosed_iInter fun i' => (isClosed_Jval r).preimage (cont_entry 1 i i')

instance (r : ℕ) : CompactSpace (ArrT r) := isCompact_iff_compactSpace.1 (isClosed_ArrS r).isCompact

instance (r : ℕ) : BorelSpace (ArrT r) := Subtype.borelSpace (· ∈ ArrS r)

instance (r : ℕ) : TopologicalSpace.MetrizableSpace (ArrT r) := inferInstance

/-- The entry `(j; i, i')`. -/
def ent {r : ℕ} (j : Fin 2) (i i' : ℕ) (x : ArrT r) : ℝ := x.1 j i i'

lemma cont_e {r : ℕ} (j : Fin 2) (i i' : ℕ) : Continuous fun x : ArrT r => x.1 j i i' :=
  (by fun_prop : Continuous fun x : Fin 2 → ℕ → ℕ → I1 => x j i i').comp continuous_subtypeVal

lemma cont_ent {r : ℕ} (j : Fin 2) (i i' : ℕ) : Continuous (ent (r := r) j i i') := (cont_entry j i i').comp continuous_subtypeVal

lemma ent_mem {r : ℕ} (j : Fin 2) (i i' : ℕ) (x : ArrT r) : |ent j i i' x| ≤ 1 := abs_le.2 (x.1 j i i').2

/-- The transposition of two replicas. -/
def swA {r : ℕ} (a b : ℕ) (x : ArrT r) : ArrT r :=
  ⟨fun j i i' => x.1 j (Equiv.swap a b i) (Equiv.swap a b i'), fun j i => x.2.1 j _, fun j i i' => x.2.2.1 j _ _, fun j N c => by
    -- a relabelled section of a positive semi-definite array
    set M := max N (max a b + 1)
    have hsw : ∀ i : Fin N, Equiv.swap a b i < M := fun i => by
      rcases eq_or_ne (i : ℕ) a with h | h
      · rw [h, Equiv.swap_apply_left]; omega
      · rcases eq_or_ne (i : ℕ) b with h' | h'
        · rw [h', Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h h']; have := i.2; omega
    let σ : Fin N → Fin M := fun i => ⟨Equiv.swap a b i, hsw i⟩
    have h := x.2.2.2.1 j M fun m => ∑ i, if σ i = m then c i else 0
    refine h.trans (le_of_eq ?_)
    have e1 : ∀ g : Fin M → ℝ, ∑ m, (∑ i, if σ i = m then c i else 0) * g m = ∑ i, c i * g (σ i) := fun g => by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [e1 fun m => ∑ m', (∑ i, if σ i = m' then c i else 0) * (x.1 j m m' : ℝ)]
    exact Finset.sum_congr rfl fun i _ => by rw [e1 fun m' => (x.1 j (σ i) m' : ℝ)], fun i i' => x.2.2.2.2 _ _⟩

lemma cont_swA {r : ℕ} (a b : ℕ) : Continuous (swA (r := r) a b) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun j => continuous_pi fun i => continuous_pi fun i' => cont_e j _ _

/-! ### From monomials to all test functions -/

/-- The two sides of the GG identity for a defect index, under a law of arrays. -/
def ggL {r : ℕ} (ν : Measure (ArrT r)) (i : DIdx) : ℝ :=
  let φ : ArrT r → ℝ := fun x => ∏ a : Fin i.s, ∏ b : Fin i.s, ent 0 a b x ^ (i.e a b).1 * ent 1 a b x ^ (i.e a b).2
  let κ : ℕ → ArrT r → ℝ := fun ℓ x => ent 0 0 ℓ x ^ i.a0 * ent 1 0 ℓ x ^ i.b0
  ∫ x, φ x * κ i.s x ∂ν - (i.s : ℝ)⁻¹ * ((∫ x, φ x ∂ν) * ∫ x, κ 1 x ∂ν) - (i.s : ℝ)⁻¹ * ∑ ℓ ∈ Ico 1 i.s, ∫ x, φ x * κ ℓ x ∂ν

section Ext

variable {r : ℕ} (ν : Measure (ArrT r)) [IsProbabilityMeasure ν]

/-- The box of the first `s` replicas and one more overlap. -/
abbrev Box (s : ℕ) : Type := (Fin 2 → Fin s → Fin s → I1) × (Fin 2 → I1)

/-- The coordinates of the box. -/
def boxC (s : ℕ) : (Fin 2 × Fin s × Fin s) ⊕ Fin 2 → C(Box s, ℝ)
  | .inl t => ⟨fun z => z.1 t.1 t.2.1 t.2.2, by fun_prop⟩
  | .inr j => ⟨fun z => z.2 j, by fun_prop⟩

/-- The restriction of an array to the box, with the overlap `(0,ℓ)`. -/
def toBox (s ℓ : ℕ) (x : ArrT r) : Box s := (fun j a b => x.1 j a b, fun j => x.1 j 0 ℓ)

lemma cont_toBox (s ℓ : ℕ) : Continuous (toBox (r := r) s ℓ) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun j => continuous_pi fun a => continuous_pi fun b => cont_e j _ _
  · exact continuous_pi fun j => cont_e j _ _

/-- The right side of the GG identities, as a measure on the box. -/
def rhsM (s : ℕ) : Measure (Box s) :=
  ENNReal.ofReal ((s : ℝ)⁻¹) • ((ν.map fun x => (toBox s 1 x).1).prod (ν.map fun x => (toBox s 1 x).2)) +
    ENNReal.ofReal ((s : ℝ)⁻¹) • ∑ ℓ ∈ Ico 1 s, ν.map (toBox s ℓ)

lemma integral_rhsM {s : ℕ} {f : (Fin 2 → Fin s → Fin s → I1) → ℝ} {g : (Fin 2 → I1) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hA : ∀ w, |f w| ≤ A) (hB : ∀ w, |g w| ≤ B) :
    ∫ z, f z.1 * g z.2 ∂rhsM ν s = (s : ℝ)⁻¹ * ((∫ x, f (toBox s 1 x).1 ∂ν) * ∫ x, g (toBox s 1 x).2 ∂ν) +
      (s : ℝ)⁻¹ * ∑ ℓ ∈ Ico 1 s, ∫ x, f (toBox s ℓ x).1 * g (toBox s ℓ x).2 ∂ν := by
  have hm : Measurable fun z : Box s => f z.1 * g z.2 := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hb : ∀ z : Box s, ‖f z.1 * g z.2‖ ≤ A * B := fun z => by
    rw [norm_mul]; exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((abs_nonneg _).trans (hA z.1))
  have hi : ∀ (κ : Measure (Box s)) [IsFiniteMeasure κ], Integrable (fun z : Box s => f z.1 * g z.2) κ := fun κ _ =>
    Integrable.of_bound hm.aestronglyMeasurable (A * B) (Eventually.of_forall hb)
  have c1 := (cont_toBox (r := r) s 1).measurable
  have p1 : IsProbabilityMeasure (ν.map fun x => (toBox s 1 x).1) := (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp c1).aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (ν.map fun x => (toBox s 1 x).2) := (Measure.isProbabilityMeasure_map_iff (measurable_snd.comp c1).aemeasurable).2 inferInstance
  have hs : (ENNReal.ofReal ((s : ℝ)⁻¹)).toReal = (s : ℝ)⁻¹ := ENNReal.toReal_ofReal (by positivity)
  unfold rhsM
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top) ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, hs, smul_eq_mul, smul_eq_mul, integral_prod_mul,
    integral_finsetSum_measure fun ℓ _ => hi _,
    integral_map (φ := fun x => (toBox s 1 x).1) (measurable_fst.comp c1).aemeasurable hf.aestronglyMeasurable,
    integral_map (φ := fun x => (toBox s 1 x).2) (measurable_snd.comp c1).aemeasurable hg.aestronglyMeasurable]
  congr 2
  exact Finset.sum_congr rfl fun ℓ _ => integral_map (cont_toBox s ℓ).measurable.aemeasurable hm.aestronglyMeasurable

/-- The GG identities for monomials give the equality of the two measures on the box. -/
lemma box_eq (h : ∀ i : DIdx, 2 ≤ i.s → ggL ν i = 0) {s : ℕ} (hs : 2 ≤ s) : ν.map (toBox s s) = rhsM ν s := by
  have hp : IsProbabilityMeasure (ν.map (toBox s s)) := (Measure.isProbabilityMeasure_map_iff (cont_toBox s s).measurable.aemeasurable).2 inferInstance
  have hfin : IsFiniteMeasure (rhsM ν s) := by
    have : ∀ (κ : Measure (Box s)) [IsFiniteMeasure κ], IsFiniteMeasure (ENNReal.ofReal ((s : ℝ)⁻¹) • κ) := fun κ _ => ⟨by
      rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    unfold rhsM
    infer_instance
  refine measure_ext_mono (boxC s) (fun x y hxy => ?_) fun n => ?_
  · refine Prod.ext (funext fun j => funext fun a => funext fun b => Subtype.ext (hxy (.inl (j, a, b)))) (funext fun j => Subtype.ext (hxy (.inr j)))
  set i : DIdx := ⟨s, fun a b => (n (.inl (0, a, b)), n (.inl (1, a, b))), n (.inr 0), n (.inr 1)⟩
  set f : (Fin 2 → Fin s → Fin s → I1) → ℝ := fun w => ∏ t : Fin 2 × Fin s × Fin s, (w t.1 t.2.1 t.2.2 : ℝ) ^ n (.inl t)
  set g : (Fin 2 → I1) → ℝ := fun w => ∏ j : Fin 2, (w j : ℝ) ^ n (.inr j)
  have e0 : ∀ z : Box s, ∏ t, boxC s t z ^ n t = f z.1 * g z.2 := fun z => by rw [Fintype.prod_sum_type]; rfl
  simp_rw [e0]
  have hf : Continuous f := by simp only [f]; fun_prop
  have hg : Continuous g := by simp only [g]; fun_prop
  have one : ∀ (t : I1) (m : ℕ), |(t : ℝ) ^ m| ≤ 1 := fun t m => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 t.2)
  have hf1 : ∀ w, |f w| ≤ 1 := fun w => by
    simp only [f]; rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => one _ _
  have hg1 : ∀ w, |g w| ≤ 1 := fun w => by
    simp only [g]; rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => one _ _
  rw [integral_rhsM ν hf.measurable hg.measurable hf1 hg1, integral_map (f := fun z : Box s => f z.1 * g z.2) (cont_toBox s s).measurable.aemeasurable
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).measurable.aestronglyMeasurable]
  have h0 := h i hs
  have ef : ∀ ℓ (x : ArrT r), f (toBox s ℓ x).1 = ∏ a : Fin s, ∏ b : Fin s, ent 0 a b x ^ (i.e a b).1 * ent 1 a b x ^ (i.e a b).2 := fun ℓ x => by
    simp only [f]
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_mul_distrib]; rfl
  have eg : ∀ ℓ (x : ArrT r), g (toBox s ℓ x).2 = ent 0 0 ℓ x ^ i.a0 * ent 1 0 ℓ x ^ i.b0 := fun ℓ x => by
    simp only [g]; rw [Fin.prod_univ_two]; rfl
  simp_rw [ef, eg]
  unfold ggL at h0
  dsimp only at h0
  linarith

/-- **Exchangeable arrays with the GG identities for monomials satisfy the hypotheses of `fact:sync`.** -/
theorem scalarGG_of_mono (h : ∀ i : DIdx, 2 ≤ i.s → ggL ν i = 0) (hsw : ∀ a b, ν.map (swA a b) = ν) :
    ScalarGG ν (fun (j : Fin 2) i i' => ent (r := r) j i i') where
  meas j i i' := (cont_ent j i i').measurable
  symm j i i' x := x.2.2.1 j i i'
  exch a b := by
    have hm : Measurable fun (x : ArrT r) (j : Fin 2) (i i' : ℕ) => ent j i i' x :=
      measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' => (cont_ent j i i').measurable
    conv_rhs => rw [← hsw a b, Measure.map_map hm (cont_swA a b).measurable]
    rfl
  psd j M x := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; exact x.2.2.1 j b a, fun v => ?_⟩
    refine (x.2.2.2.1 j M v).trans (le_of_eq ?_)
    simp only [dotProduct, mulVec, star_trivial, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by unfold ent; ring
  diag j := ⟨1, one_pos, fun i x => x.2.1 j i⟩
  gg s hs Φ hΦ hΦb φ hφ hφb := by
    obtain ⟨A, hA⟩ := hΦb
    obtain ⟨B, hB⟩ := hφb
    set f : (Fin 2 → Fin s → Fin s → I1) → ℝ := fun w => Φ fun j a b => if a = b then 0 else (w j a b : ℝ)
    set g : (Fin 2 → I1) → ℝ := fun w => φ fun j => (w j : ℝ)
    have hf : Measurable f := hΦ.comp (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => by
      by_cases hab : a = b
      · simp only [hab, if_true]; exact measurable_const
      · simp only [hab, if_false]; fun_prop)
    have hg : Measurable g := hφ.comp (by fun_prop)
    have h1 := integral_rhsM ν hf hg (fun w => hA _) fun w => hB _
    rw [← box_eq ν h hs, integral_map (f := fun z : Box s => f z.1 * g z.2) (cont_toBox s s).measurable.aemeasurable
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable] at h1
    have e : ∀ ℓ (x : ArrT r), f (toBox s ℓ x).1 = Φ (resArrs (fun (j : Fin 2) i i' => ent (r := r) j i i') s x) := fun ℓ x => rfl
    have e' : ∀ ℓ (x : ArrT r), g (toBox s ℓ x).2 = φ fun j => ent j 0 ℓ x := fun ℓ x => rfl
    simp_rw [e, e'] at h1
    rw [h1, one_div, mul_assoc]

end Ext

end GaussianComparison.Cascade
