/-
Paper V, `lem:cascade` (i)–(ii): agreement of the genuine Ruelle cascade and the recursive form for one and two
replicas.

Route:
1. Second derivative of `ruelle_log` (`deriv12_eq.2`) with an independent Rademacher mark at depth `l₀` telescopes on
   the recursive side to `oneB (f²) - Σ_{j ≥ l₀} (ζ_{j+1} − ζ_j) lev j (f ⊗ f)`, and on the genuine side to
   `oneB (f²) - repE 2 (1{l₀ ≤ meet} f ⊗ f)`.
2. Polarization and differencing give agreement on all measurable rectangles at fixed `meet = l₀`.
3. Dynkin's π–λ theorem (`MeasurableSpace.induction_on_inter`) and dyadic simple-function approximation extend to all
   bounded measurable `F(l, x, y)`, proving `lem:cascade` (ii) and (i).
-/
import GaussianComparison.Cascade.CascadeTower

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open Poisson

section Helpers

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

/-- Beta-reduced composition of measurable functions (avoiding `Function.comp` unfolding). -/
private lemma measurable_comp_app {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f (g x) :=
  hf.comp hg

/-- Beta-reduced product of measurable real functions (avoids `Pi.mul` `whnf` unfolding). -/
private lemma measurable_mul_app {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x * g x :=
  hf.mul hg

/-- Beta-reduced inverse of a measurable real function (avoids `Pi.inv` `whnf` unfolding). -/
private lemma measurable_inv_app {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun x => (f x)⁻¹ :=
  hf.inv

/-- Associativity of product measures `(μ.prod (ν.prod ρ)).map prodAssoc.symm = (μ.prod ν).prod ρ`. -/
private lemma map_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    (μ.prod (ν.prod ρ)).map MeasurableEquiv.prodAssoc.symm = (μ.prod ν).prod ρ := by
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.prod ht),
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable (hs.prod ht)), Measure.prod_apply hs]
  have hsec : ∀ a : α, (ν.prod ρ) (Prod.mk a ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ t))) =
      ν (Prod.mk a ⁻¹' s) * ρ t := fun a => by
    have hpre : Prod.mk a ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ t)) = (Prod.mk a ⁻¹' s) ×ˢ t := by
      ext ⟨b, c⟩; simp [MeasurableEquiv.prodAssoc]
    rw [hpre, Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs)]

/-- Measurability helper for a 2-replica integrand depending on `meet` and `(br m γ₁, s₁), (br m γ₂, s₂)`. -/
private lemma measurable_rep2_integrand {m : List ℕ → M} {Φ : Leaf r → Leaf r → (Branch M r × S) → (Branch M r × S) → ℝ}
    (hΦ : ∀ γ₁ γ₂, Measurable (Function.uncurry (Φ γ₁ γ₂))) :
    Measurable fun p : (Leaf r × S) × (Leaf r × S) =>
      Φ p.1.1 p.2.1 (br m p.1.1, p.1.2) (br m p.2.1, p.2.2) := by
  have h1 : Measurable fun p : (Leaf r × Leaf r) × (S × S) =>
      Φ p.1.1 p.1.2 (br m p.1.1, p.2.1) (br m p.1.2, p.2.2) :=
    measurable_from_prod_countable_right fun q => by
      have hp : Measurable fun y : S × S => ((br m q.1, y.1), (br m q.2, y.2)) :=
        (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
      exact (hΦ q.1 q.2).comp hp
  exact h1.comp (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

private lemma measurable_Wprod_spl (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    {L : Branch M r → ℝ} (hL : Measurable L) (l : ℕ) (ω : Branch M r) :
    Measurable fun ω' => Wprod P L l r (spl ω ω' l) :=
  (measurable_Wprod P hL l r).comp ((spl_mp_gen P l).measurable.comp (measurable_const.prodMk measurable_id))

/-- Almost everywhere in `ω`, `ω' ↦ Wprod l r (spl ω ω' l)` is integrable with integral `1`. -/
lemma Wprod_spl_int_one (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) {l : ℕ} (hl : l ≤ r) :
    ∀ᵐ ω ∂brLaw P r,
      Integrable (fun ω' => Wprod P (lfE π₀ H) l r (spl ω ω' l)) (brLaw P r) ∧
      ∫ ω', Wprod P (lfE π₀ H) l r (spl ω ω' l) ∂brLaw P r = 1 := by
  have hL := measurable_lfE π₀ hH
  filter_upwards [lintegral_Wprod_spl_ae' P π₀ hH hfin hl] with ω hω
  have hm := measurable_Wprod_spl P hL l ω
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Wprod_nonneg _ _ _ _ _), hω]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Wprod_nonneg _ _ _ _ _) hm.aestronglyMeasurable,
      hω, ENNReal.toReal_one]

/-- Parameterized measurability of `(x, ω) ↦ condB l (g x) ω`. -/
lemma measurable_condB_param (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (l : ℕ)
    {g : (Branch M r × S) → (Branch M r × S) → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable fun p : (Branch M r × S) × Branch M r => condB P π₀ H l (g p.1) p.2 := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hL := measurable_lfE π₀ hH
  have hleaf : Measurable fun p : (Branch M r × S) × Branch M r => ∫ s, g p.1 (p.2, s) ∂π₀.tilted (H p.2) := by
    have heq : ∀ p : (Branch M r × S) × Branch M r,
        ∫ s, g p.1 (p.2, s) ∂π₀.tilted (H p.2) =
          (∫ s, exp (H p.2 s) ∂π₀)⁻¹ * ∫ s, exp (H p.2 s) * g p.1 (p.2, s) ∂π₀ :=
      fun p => integral_tilted_eq π₀ (H p.2) (fun s => g p.1 (p.2, s))
    simp_rw [heq]
    have hZ0 : Measurable fun ω : Branch M r => ∫ s, exp (H ω s) ∂π₀ :=
      hH.exp.stronglyMeasurable.integral_prod_right'.measurable
    have hZ : Measurable fun p : (Branch M r × S) × Branch M r => ∫ s, exp (H p.2 s) ∂π₀ :=
      hZ0.comp measurable_snd
    have hN0 : Measurable fun q : ((Branch M r × S) × Branch M r) × S => exp (H q.1.2 q.2) * g q.1.1 (q.1.2, q.2) :=
      ((hH.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).exp).mul
        (hg.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hN : Measurable fun p : (Branch M r × S) × Branch M r => ∫ s, exp (H p.2 s) * g p.1 (p.2, s) ∂π₀ :=
      hN0.stronglyMeasurable.integral_prod_right'.measurable
    exact hZ.inv.mul hN
  have hspl_m : Measurable fun q : ((Branch M r × S) × Branch M r) × Branch M r => spl q.1.2 q.2 l :=
    (spl_mp_gen P l).measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hW_m : Measurable fun q : ((Branch M r × S) × Branch M r) × Branch M r =>
      Wprod P (lfE π₀ H) l r (spl q.1.2 q.2 l) :=
    (measurable_Wprod P hL l r).comp hspl_m
  have hp_m : Measurable fun q : ((Branch M r × S) × Branch M r) × Branch M r => (q.1.1, spl q.1.2 q.2 l) :=
    (measurable_fst.comp measurable_fst).prodMk hspl_m
  have hlf_m := measurable_comp_app hleaf hp_m
  have hbody := measurable_mul_app hW_m hlf_m
  have hres := (hbody.stronglyMeasurable.integral_prod_right' (ν := brLaw P r)).measurable
  have heq : (fun p : (Branch M r × S) × Branch M r => condB P π₀ H l (g p.1) p.2) =
      fun p => ∫ ω', Wprod P (lfE π₀ H) l r (spl p.2 ω' l) *
        ∫ s, g p.1 (spl p.2 ω' l, s) ∂π₀.tilted (H (spl p.2 ω' l)) ∂brLaw P r := by
    funext p; unfold condB; rfl
  rw [heq]; exact hres

/-- Measurability of `condPair l g`. -/
lemma measurable_condPair (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (l : ℕ)
    {g : (Branch M r × S) → (Branch M r × S) → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (condPair P π₀ H l g) := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hL := measurable_lfE π₀ hH
  have hc := measurable_condB_param P π₀ hH l hg
  have hleaf : Measurable fun q : Branch M r × Branch M r =>
      ∫ s, condB P π₀ H l (g (q.2, s)) q.1 ∂π₀.tilted (H q.2) := by
    have heq : ∀ q : Branch M r × Branch M r,
        ∫ s, condB P π₀ H l (g (q.2, s)) q.1 ∂π₀.tilted (H q.2) =
          (∫ s, exp (H q.2 s) ∂π₀)⁻¹ * ∫ s, exp (H q.2 s) * condB P π₀ H l (g (q.2, s)) q.1 ∂π₀ :=
      fun q => integral_tilted_eq π₀ (H q.2) (fun s => condB P π₀ H l (g (q.2, s)) q.1)
    simp_rw [heq]
    have hZ0 : Measurable fun ω : Branch M r => ∫ s, exp (H ω s) ∂π₀ :=
      hH.exp.stronglyMeasurable.integral_prod_right'.measurable
    have hZ : Measurable fun q : Branch M r × Branch M r => ∫ s, exp (H q.2 s) ∂π₀ :=
      hZ0.comp measurable_snd
    have hp1 : Measurable fun p : (Branch M r × Branch M r) × S => (p.1.2, p.2) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hp2 : Measurable fun p : (Branch M r × Branch M r) × S => ((p.1.2, p.2), p.1.1) :=
      hp1.prodMk (measurable_fst.comp measurable_fst)
    have hN1 := measurable_comp_app hH.exp hp1
    have hN2 := measurable_comp_app hc hp2
    have hN0 := measurable_mul_app hN1 hN2
    have hN := (hN0.stronglyMeasurable.integral_prod_right' (ν := π₀)).measurable
    exact measurable_mul_app (measurable_inv_app hZ) hN
  have hW_m : Measurable fun q : Branch M r × Branch M r => Wprod P (lfE π₀ H) l r (spl q.1 q.2 l) :=
    (measurable_Wprod P hL l r).comp (spl_mp_gen P l).measurable
  have hp_m : Measurable fun q : Branch M r × Branch M r => (q.1, spl q.1 q.2 l) :=
    measurable_fst.prodMk (spl_mp_gen P l).measurable
  have hlf_m := measurable_comp_app hleaf hp_m
  have hbody := measurable_mul_app hW_m hlf_m
  have hres := (hbody.stronglyMeasurable.integral_prod_right' (ν := brLaw P r)).measurable
  have heq : condPair P π₀ H l g = fun ω => ∫ ω', Wprod P (lfE π₀ H) l r (spl ω ω' l) *
      ∫ s, condB P π₀ H l (g (spl ω ω' l, s)) ω ∂π₀.tilted (H (spl ω ω' l)) ∂brLaw P r := by
    funext ω; unfold condPair condB; rfl
  rw [heq]; exact hres

/-- Bound `|condB l f ω| ≤ C` whenever `Wprod l r (spl ω · l)` integrates to `1`. -/
lemma abs_condB_le (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) {H : Branch M r → S → ℝ} (hH : Measurable (Function.uncurry H))
    {l : ℕ} {ω : Branch M r}
    (hWint : Integrable (fun ω' => Wprod P (lfE π₀ H) l r (spl ω ω' l)) (brLaw P r))
    (hW1 : ∫ ω', Wprod P (lfE π₀ H) l r (spl ω ω' l) ∂brLaw P r = 1)
    {f : Branch M r × S → ℝ} {C : ℝ} (hf : Measurable f) (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) :
    |condB P π₀ H l f ω| ≤ C := by
  calc |condB P π₀ H l f ω|
      ≤ ∫ ω', |Wprod P (lfE π₀ H) l r (spl ω ω' l) * ∫ s, f (spl ω ω' l, s) ∂π₀.tilted (H (spl ω ω' l))| ∂brLaw P r :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω', C * Wprod P (lfE π₀ H) l r (spl ω ω' l) ∂brLaw P r :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hWint.const_mul C)
          (Eventually.of_forall fun ω' => by
            dsimp only
            rw [abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
            exact mul_le_mul_of_nonneg_left
              (abs_leaf_avg_le π₀ (hH.comp (f := fun s : S => (spl ω ω' l, s)) (measurable_const.prodMk measurable_id))
                (hf.comp (f := fun s : S => (spl ω ω' l, s)) (measurable_const.prodMk measurable_id)) hC (fun s => hfb _))
              (Wprod_nonneg _ _ _ _ _))
    _ = C := by rw [integral_const_mul, hW1, mul_one]

/-- Leaf dominated convergence on `π₀.tilted (H ω)`. -/
private lemma leaf_tendsto_dom (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0)
    (H : Branch M r → S → ℝ) (ω : Branch M r) {gn : ℕ → S → ℝ} {g : S → ℝ} {C : ℝ}
    (hgn : ∀ n, Measurable (gn n)) (hC : 0 ≤ C) (hgnb : ∀ n s, |gn n s| ≤ C)
    (hglim : ∀ s, Tendsto (fun n => gn n s) atTop (𝓝 (g s))) :
    (∀ n, |∫ s, gn n s ∂π₀.tilted (H ω)| ≤ C) ∧
    Tendsto (fun n => ∫ s, gn n s ∂π₀.tilted (H ω)) atTop (𝓝 (∫ s, g s ∂π₀.tilted (H ω))) := by
  have : NeZero π₀ := ⟨hπ₀⟩
  by_cases hZ : ∫ s, exp (H ω s) ∂π₀ = 0
  · simp [integral_tilted_eq, hZ, hC]
  · have hInt : Integrable (fun s => exp (H ω s)) π₀ := by by_contra hc; exact hZ (integral_undef hc)
    have : IsProbabilityMeasure (π₀.tilted (H ω)) := isProbabilityMeasure_tilted hInt
    refine ⟨fun n => ?_, tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hgn n).aestronglyMeasurable)
      (integrable_const C) (fun n => Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hgnb n s)
      (Eventually.of_forall hglim)⟩
    calc |∫ s, gn n s ∂π₀.tilted (H ω)| ≤ ∫ s, |gn n s| ∂π₀.tilted (H ω) := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂π₀.tilted (H ω) := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun s => hgnb n s)
      _ = C := by simp

/-- Leaf additivity on `π₀.tilted (H ω)`. -/
private lemma leaf_add (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0)
    (H : Branch M r → S → ℝ) (ω : Branch M r) {g₁ g₂ : S → ℝ} {C : ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hb₁ : ∀ s, |g₁ s| ≤ C) (hb₂ : ∀ s, |g₂ s| ≤ C) :
    ∫ s, (g₁ s + g₂ s) ∂π₀.tilted (H ω) = (∫ s, g₁ s ∂π₀.tilted (H ω)) + ∫ s, g₂ s ∂π₀.tilted (H ω) := by
  have : NeZero π₀ := ⟨hπ₀⟩
  by_cases hZ : ∫ s, exp (H ω s) ∂π₀ = 0
  · simp [integral_tilted_eq, hZ]
  · have hInt : Integrable (fun s => exp (H ω s)) π₀ := by by_contra hc; exact hZ (integral_undef hc)
    have : IsProbabilityMeasure (π₀.tilted (H ω)) := isProbabilityMeasure_tilted hInt
    exact integral_add
      ((integrable_const C).mono' hg₁.aestronglyMeasurable (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hb₁ s))
      ((integrable_const C).mono' hg₂.aestronglyMeasurable (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hb₂ s))

end Helpers

/-! ### Rademacher second-derivative identity (`twoRep_ge_sq`) -/

section RadSecondDeriv

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

/-- Step A of `twoRep_ge_sq`: genuine cascade side of the Rademacher 2nd derivative. -/
private lemma twoRep_ge_sq_lhs (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {l₀ : ℕ} (hl₀ : l₀ ≤ r) {f : Branch M r × S → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) :
    ∫ x', G2gen π₀ (fun ω' s => H (brFst ω') s)
        (fun ω' s => radV (ω' ⟨l₀, Nat.lt_succ_of_le hl₀⟩).2 * f (brFst ω', s)) 0 x'
        ∂treeLaw (fun l => (P l).prod radM) =
      oneB P π₀ H (fun x => f x ^ 2) -
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l₀ ≤ meet (c 0).1 (c 1).1 then
        f (br ω.2 (c 0).1, (c 0).2) * f (br ω.2 (c 1).1, (c 1).2) else 0) := by
  have : ∀ l, IsProbabilityMeasure ((P l).prod radM) := fun l => inferInstance
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure (markLaw (fun _ => radM)) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have : IsProbabilityMeasure (treeLaw P) := by unfold treeLaw; infer_instance
  set P' : ℕ → Measure (M × Bool) := fun l => (P l).prod radM
  have : ∀ u : List ℕ, IsProbabilityMeasure (P' u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P') := by unfold markLaw; infer_instance
  set H' : Branch (M × Bool) r → S → ℝ := fun ω' s => H (brFst ω') s
  set k0 : Fin (r + 1) := ⟨l₀, Nat.lt_succ_of_le hl₀⟩
  set G' : Branch (M × Bool) r → S → ℝ := fun ω' s => radV (ω' k0).2 * f (brFst ω', s)
  have hH' : Measurable (Function.uncurry H') := hH.comp (measurable_brFst.prodMap measurable_id)
  have hG' : Measurable (Function.uncurry G') :=
    ((by fun_prop : Measurable radV).comp (measurable_snd.comp ((measurable_pi_apply k0).comp measurable_fst))).mul
      (hf.comp (measurable_brFst.prodMap measurable_id))
  have hG'b : ∀ ω' s, |G' ω' s| ≤ C := fun ω' s => by simp only [G', abs_mul, abs_radV, one_mul]; exact hfb _
  have hfin' : RecFin P' π₀ H' := recFin_prod_fst P π₀ hH hfin
  have hH0 : Hpert H' G' 0 = H' := by funext ω' s; simp [Hpert]
  have hzip : (markLaw P').map (fun m : List ℕ → M × Bool => (fun u => (m u).1, fun u => (m u).2)) =
      (markLaw P).prod (markLaw fun _ => radM) := by
    unfold markLaw P'
    exact infinitePi_zip (fun u : List ℕ => P u.length) (fun _ : List ℕ => radM)
  set φ : ((List ℕ → ℝ) × (List ℕ → M × Bool)) → ((List ℕ → ℝ) × (List ℕ → M)) × (List ℕ → Bool) :=
    fun x' => ((x'.1, fun u => (x'.2 u).1), fun u => (x'.2 u).2)
  set φinv : (((List ℕ → ℝ) × (List ℕ → M)) × (List ℕ → Bool)) → (List ℕ → ℝ) × (List ℕ → M × Bool) :=
    fun q => (q.1.1, fun u => (q.1.2 u, q.2 u))
  have hφm : Measurable φ :=
    (measurable_fst.prodMk (measurable_pi_iff.2 fun u => measurable_fst.comp ((measurable_pi_apply u).comp measurable_snd))).prodMk
      (measurable_pi_iff.2 fun u => measurable_snd.comp ((measurable_pi_apply u).comp measurable_snd))
  have hφinvm : Measurable φinv :=
    (measurable_fst.comp measurable_fst).prodMk <|
      measurable_pi_iff.2 fun u =>
        ((measurable_pi_apply u).comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply u).comp measurable_snd)
  have hφ_left : ∀ x', φinv (φ x') = x' := fun x' => by ext <;> rfl
  have hφ_right : ∀ q, φ (φinv q) = q := fun q => rfl
  have hφmap : (treeLaw P').map φ = (treeLaw P).prod (markLaw fun _ => radM) := by
    unfold treeLaw
    have hunzipm : Measurable fun m : List ℕ → M × Bool => (fun u => (m u).1, fun u => (m u).2) :=
      (measurable_pi_iff.2 fun u => measurable_fst.comp (measurable_pi_apply u)).prodMk
        (measurable_pi_iff.2 fun u => measurable_snd.comp (measurable_pi_apply u))
    have h1 : (expLaw.prod (markLaw P')).map
        (Prod.map id (fun m : List ℕ → M × Bool => (fun u => (m u).1, fun u => (m u).2))) =
        expLaw.prod ((markLaw P).prod (markLaw fun _ => radM)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hunzipm, Measure.map_id, hzip]
    have h2 := congrArg (Measure.map MeasurableEquiv.prodAssoc.symm) h1
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hunzipm),
      map_prodAssoc_symm] at h2
    exact h2
  have hφinv_mp : MeasurePreserving φinv ((treeLaw P).prod (markLaw fun _ => radM)) (treeLaw P') := by
    refine ⟨hφinvm, ?_⟩
    rw [← hφmap, Measure.map_map hφinvm hφm, show φinv ∘ φ = id from funext hφ_left, Measure.map_id]
  set Ψ : ((List ℕ → ℝ) × (List ℕ → M)) × (List ℕ → Bool) → ℝ := fun q =>
    (∫ c, f (br q.1.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H q.1) -
    (∫ c, radV (q.2 (anc c.1 l₀)) * f (br q.1.2 c.1, c.2) ∂gibbsT π₀ H q.1) ^ 2
  have hG2_eq : ∀ x', G2gen π₀ H' G' 0 x' = Ψ (φ x') := fun x' => by
    simp only [G2gen, G1gen, hH0, Ψ, φ]
    have hg : gibbsT π₀ H' x' = gibbsT π₀ H (x'.1, fun u => (x'.2 u).1) := rfl
    have hbr : ∀ γ : Leaf r, brFst (br x'.2 γ) = br (fun u => (x'.2 u).1) γ := fun γ => funext fun i => rfl
    rw [hg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only [G', hbr, mul_pow, radV_sq, one_mul]
  have hΨ_eq : Ψ = G2gen π₀ H' G' 0 ∘ φinv := funext fun q => by
    rw [Function.comp_apply, hG2_eq, hφ_right]
  have hΨm : AEStronglyMeasurable Ψ ((treeLaw P).prod (markLaw fun _ => radM)) := by
    rw [hΨ_eq]
    exact (aestronglyMeasurable_G12 hr P' π₀ hπ₀ hH' hG' hC hG'b hfin' 0).2.comp_measurePreserving hφinv_mp
  have hΨb : ∀ᵐ q ∂(treeLaw P).prod (markLaw fun _ => radM), |Ψ q| ≤ 2 * C ^ 2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst).ae (treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2] with q hq
    have : IsProbabilityMeasure (gibbsT π₀ H q.1) := gibbsT_prob_of_good hq.1 hq.2.1
    have h1 : |∫ c, f (br q.1.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H q.1| ≤ C ^ 2 := by
      calc |∫ c, f (br q.1.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H q.1|
          ≤ ∫ c, |f (br q.1.2 c.1, c.2) ^ 2| ∂gibbsT π₀ H q.1 := abs_integral_le_integral_abs
        _ ≤ ∫ _, C ^ 2 ∂gibbsT π₀ H q.1 := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun c => by
              dsimp only; rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hfb _))
        _ = C ^ 2 := by simp
    have h2 : |∫ c, radV (q.2 (anc c.1 l₀)) * f (br q.1.2 c.1, c.2) ∂gibbsT π₀ H q.1| ≤ C := by
      calc |∫ c, radV (q.2 (anc c.1 l₀)) * f (br q.1.2 c.1, c.2) ∂gibbsT π₀ H q.1|
          ≤ ∫ c, |radV (q.2 (anc c.1 l₀)) * f (br q.1.2 c.1, c.2)| ∂gibbsT π₀ H q.1 := abs_integral_le_integral_abs
        _ ≤ ∫ _, C ∂gibbsT π₀ H q.1 := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun c => by
              dsimp only; rw [abs_mul, abs_radV, one_mul]; exact hfb _)
        _ = C := by simp
    have h3 : (∫ c, radV (q.2 (anc c.1 l₀)) * f (br q.1.2 c.1, c.2) ∂gibbsT π₀ H q.1) ^ 2 ≤ C ^ 2 :=
      sq_le_sq_of_abs_le h2
    have h4 : 0 ≤ (∫ c, radV (q.2 (anc c.1 l₀)) * f (br q.1.2 c.1, c.2) ∂gibbsT π₀ H q.1) ^ 2 := sq_nonneg _
    have h5 := abs_sub (∫ c, f (br q.1.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H q.1)
      ((∫ c, radV (q.2 (anc c.1 l₀)) * f (br q.1.2 c.1, c.2) ∂gibbsT π₀ H q.1) ^ 2)
    rw [abs_of_nonneg h4] at h5
    linarith
  have hΨint : Integrable Ψ ((treeLaw P).prod (markLaw fun _ => radM)) :=
    (integrable_const (2 * C ^ 2)).mono' hΨm (hΨb.mono fun q hq => by rw [Real.norm_eq_abs]; exact hq)
  have hpush : ∫ x', G2gen π₀ H' G' 0 x' ∂treeLaw P' = ∫ q, Ψ q ∂(treeLaw P).prod (markLaw fun _ => radM) := by
    rw [← hφmap, integral_map hφm.aemeasurable (by rwa [hφmap])]
    exact integral_congr_ae (Eventually.of_forall hG2_eq)
  rw [hpush, integral_prod _ hΨint]
  have hinner : ∀ᵐ x ∂treeLaw P, ∫ b, Ψ (x, b) ∂markLaw (fun _ => radM) =
      (∫ c, f (br x.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H x) -
      ∫ c : Fin 2 → Leaf r × S, (if l₀ ≤ meet (c 0).1 (c 1).1 then
        f (br x.2 (c 0).1, (c 0).2) * f (br x.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H x) := by
    filter_upwards [(treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2] with x hx
    have : IsProbabilityMeasure (gibbsT π₀ H x) := gibbsT_prob_of_good hx.1 hx.2.1
    have hsq : ∀ b : List ℕ → Bool,
        (∫ c, radV (b (anc c.1 l₀)) * f (br x.2 c.1, c.2) ∂gibbsT π₀ H x) ^ 2 =
        ∫ c : Fin 2 → Leaf r × S, (radV (b (anc (c 0).1 l₀)) * radV (b (anc (c 1).1 l₀))) *
          (f (br x.2 (c 0).1, (c 0).2) * f (br x.2 (c 1).1, (c 1).2)) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H x) := by
      intro b
      have hfm : Measurable fun c : Leaf r × S => radV (b (anc c.1 l₀)) * f (br x.2 c.1, c.2) :=
        measurable_leafProd (F := fun c => radV (b (anc c.1 l₀)) * f (br x.2 c.1, c.2)) fun γ => by
          have hg : Measurable fun s : S => f (br x.2 γ, s) :=
            hf.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
          exact hg.const_mul (radV (b (anc γ l₀)))
      rw [sq, ← integral_mul_const]
      have h2 : ∫ c₁, (∫ c₂, (radV (b (anc c₁.1 l₀)) * f (br x.2 c₁.1, c₁.2)) *
          (radV (b (anc c₂.1 l₀)) * f (br x.2 c₂.1, c₂.2)) ∂gibbsT π₀ H x) ∂gibbsT π₀ H x =
          ∫ c₁, (radV (b (anc c₁.1 l₀)) * f (br x.2 c₁.1, c₁.2)) *
            (∫ c₂, radV (b (anc c₂.1 l₀)) * f (br x.2 c₂.1, c₂.2) ∂gibbsT π₀ H x) ∂gibbsT π₀ H x :=
        integral_congr_ae (Eventually.of_forall fun c₁ => integral_const_mul _ _)
      rw [← h2, ← integral_pi_fin2 (gibbsT π₀ H x)
        (F := fun c₁ c₂ => (radV (b (anc c₁.1 l₀)) * f (br x.2 c₁.1, c₁.2)) * (radV (b (anc c₂.1 l₀)) * f (br x.2 c₂.1, c₂.2)))
        ((hfm.comp measurable_fst).mul (hfm.comp measurable_snd))
        (C := C ^ 2) (fun c₁ c₂ => by
          rw [abs_mul, abs_mul, abs_mul, abs_radV, abs_radV, one_mul, one_mul, sq]
          exact mul_le_mul (hfb _) (hfb _) (abs_nonneg _) hC)]
      refine integral_congr_ae (Eventually.of_forall fun c => by ring)
    simp only [Ψ]
    simp_rw [hsq]
    have hJm : Measurable fun p : (List ℕ → Bool) × (Fin 2 → Leaf r × S) =>
        (radV (p.1 (anc (p.2 0).1 l₀)) * radV (p.1 (anc (p.2 1).1 l₀))) *
          (f (br x.2 (p.2 0).1, (p.2 0).2) * f (br x.2 (p.2 1).1, (p.2 1).2)) := by
      have hrad_pair : Measurable fun p : (List ℕ → Bool) × Leaf r => radV (p.1 (anc p.2 l₀)) :=
        measurable_from_prod_countable_left fun γ =>
          (by fun_prop : Measurable radV).comp (measurable_pi_apply (anc γ l₀))
      have h1 : Measurable fun p : (List ℕ → Bool) × (Fin 2 → Leaf r × S) => radV (p.1 (anc (p.2 0).1 l₀)) :=
        hrad_pair.comp (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)))
      have h2 : Measurable fun p : (List ℕ → Bool) × (Fin 2 → Leaf r × S) => radV (p.1 (anc (p.2 1).1 l₀)) :=
        hrad_pair.comp (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)))
      have hfLeaf : Measurable fun c : Leaf r × S => f (br x.2 c.1, c.2) :=
        measurable_leafProd (F := fun c => f (br x.2 c.1, c.2)) fun γ =>
          hf.comp (f := fun s : S => (br x.2 γ, s)) (measurable_const.prodMk measurable_id)
      have hf0 : Measurable fun p : (List ℕ → Bool) × (Fin 2 → Leaf r × S) => f (br x.2 (p.2 0).1, (p.2 0).2) :=
        hfLeaf.comp ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)
      have hf1 : Measurable fun p : (List ℕ → Bool) × (Fin 2 → Leaf r × S) => f (br x.2 (p.2 1).1, (p.2 1).2) :=
        hfLeaf.comp ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)
      exact (h1.mul h2).mul (hf0.mul hf1)
    have hJint : Integrable (fun p : (List ℕ → Bool) × (Fin 2 → Leaf r × S) =>
        (radV (p.1 (anc (p.2 0).1 l₀)) * radV (p.1 (anc (p.2 1).1 l₀))) *
          (f (br x.2 (p.2 0).1, (p.2 0).2) * f (br x.2 (p.2 1).1, (p.2 1).2)))
        ((markLaw fun _ => radM).prod (Measure.pi fun _ : Fin 2 => gibbsT π₀ H x)) :=
      (integrable_const (C ^ 2)).mono' hJm.aestronglyMeasurable (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_radV, abs_radV, one_mul, one_mul, abs_mul, sq]
        exact mul_le_mul (hfb _) (hfb _) (abs_nonneg _) hC)
    rw [integral_sub (integrable_const _) hJint.integral_prod_left, integral_const, probReal_univ, one_smul,
      integral_integral_swap hJint]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    dsimp only
    rw [integral_mul_const, integral_markLaw_rad]
    by_cases h : l₀ ≤ meet (c 0).1 (c 1).1
    · have h' := (le_meet_iff hl₀ (c 0).1 (c 1).1).1 h
      simp [h, h']
    · have h' : anc (c 0).1 l₀ ≠ anc (c 1).1 l₀ := fun hc => h ((le_meet_iff hl₀ (c 0).1 (c 1).1).2 hc)
      simp [h, h']
  rw [integral_congr_ae hinner]
  have hf2m : Measurable (Function.uncurry fun (ω : Branch M r) (s : S) => f (ω, s) ^ 2) := hf.pow_const 2
  have hI1 : Integrable (fun x => ∫ c, f (br x.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H x) (treeLaw P) := by
    have hm1 := (aestronglyMeasurable_G12 hr P π₀ hπ₀ hH hf2m (sq_nonneg C)
      (fun ω s => by rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hfb _)) hfin 0).1
    have h1' : (fun x => ∫ c, f (br x.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H x) =
        G1gen π₀ H (fun ω s => f (ω, s) ^ 2) 0 := by
      have hH0' : Hpert H (fun ω s => f (ω, s) ^ 2) 0 = H := by funext ω s; simp [Hpert]
      funext x; simp [G1gen, hH0']
    rw [h1']
    refine (integrable_const (C ^ 2)).mono' hm1 ?_
    filter_upwards [(treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2] with x hx
    have : IsProbabilityMeasure (gibbsT π₀ H x) := gibbsT_prob_of_good hx.1 hx.2.1
    rw [Real.norm_eq_abs, ← h1']
    calc |∫ c, f (br x.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H x|
        ≤ ∫ c, |f (br x.2 c.1, c.2) ^ 2| ∂gibbsT π₀ H x := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ^ 2 ∂gibbsT π₀ H x := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun c => by
            dsimp only; rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hfb _))
      _ = C ^ 2 := by simp
  have hIsub : Integrable (fun x => (∫ c, f (br x.2 c.1, c.2) ^ 2 ∂gibbsT π₀ H x) -
      ∫ c : Fin 2 → Leaf r × S, (if l₀ ≤ meet (c 0).1 (c 1).1 then
        f (br x.2 (c 0).1, (c 0).2) * f (br x.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H x))
      (treeLaw P) := hΨint.integral_prod_left.congr hinner
  have hI2 : Integrable (fun x => ∫ c : Fin 2 → Leaf r × S, (if l₀ ≤ meet (c 0).1 (c 1).1 then
      f (br x.2 (c 0).1, (c 0).2) * f (br x.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H x))
      (treeLaw P) := (hI1.sub hIsub).congr (Eventually.of_forall fun x => by simp)
  rw [integral_sub hI1 hI2]
  have hone := oneB_eq_repE hr P π₀ hπ₀ hH (G := fun ω s => f (ω, s) ^ 2) hf2m (sq_nonneg C)
    (fun ω s => by rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hfb _)) hfin
  have huf : (Function.uncurry fun (ω : Branch M r) (s : S) => f (ω, s) ^ 2) = fun x => f x ^ 2 :=
    funext fun ⟨_, _⟩ => rfl
  rw [huf] at hone
  rw [hone]; rfl

/-- Step B1: `∫ Wprod' 0 j * (D1rec' 0 (r - j))² = 1{l₀ ≤ j} lev j (f ⊗ f)`. -/
private lemma twoRep_ge_sq_D1sq (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {l₀ : ℕ} (hl₀ : l₀ ≤ r) {f : Branch M r × S → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) {j : ℕ} (hj : j ≤ r) :
    ∫ ω', Wprod (fun l => (P l).prod radM) (lfE π₀ fun ω' s => H (brFst ω') s) 0 j ω' *
        D1rec (fun l => (P l).prod radM) π₀ (fun ω' s => H (brFst ω') s)
          (fun ω' s => radV (ω' ⟨l₀, Nat.lt_succ_of_le hl₀⟩).2 * f (brFst ω', s)) 0 (r - j) ω' ^ 2
        ∂brLaw (fun l => (P l).prod radM) r =
      if l₀ ≤ j then lev P π₀ H j (fun x y => f x * f y) else 0 := by
  have : ∀ l, IsProbabilityMeasure ((P l).prod radM) := fun l => inferInstance
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have : IsProbabilityMeasure (brLaw (fun l => (P l).prod radM) r) := by unfold brLaw; infer_instance
  set P' : ℕ → Measure (M × Bool) := fun l => (P l).prod radM
  have : ∀ u : List ℕ, IsProbabilityMeasure (P' u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P') := by unfold markLaw; infer_instance
  set H' : Branch (M × Bool) r → S → ℝ := fun ω' s => H (brFst ω') s
  set k0 : Fin (r + 1) := ⟨l₀, Nat.lt_succ_of_le hl₀⟩
  set G' : Branch (M × Bool) r → S → ℝ := fun ω' s => radV (ω' k0).2 * f (brFst ω', s)
  have hH' : Measurable (Function.uncurry H') := hH.comp (measurable_brFst.prodMap measurable_id)
  have hG' : Measurable (Function.uncurry G') :=
    ((by fun_prop : Measurable radV).comp (measurable_snd.comp ((measurable_pi_apply k0).comp measurable_fst))).mul
      (hf.comp (measurable_brFst.prodMap measurable_id))
  have hG'b : ∀ ω' s, |G' ω' s| ≤ C := fun ω' s => by simp only [G', abs_mul, abs_radV, one_mul]; exact hfb _
  have hfin' : RecFin P' π₀ H' := recFin_prod_fst P π₀ hH hfin
  have hL := measurable_lfE π₀ hH
  have hL' := measurable_lfE π₀ hH'
  have hleaf_m := measurable_leaf_avg π₀ hH hf
  have hD1c := D1rec_zero_eq_condB P' π₀ hπ₀ hH' hG' hC hG'b hfin' (r - j) (Nat.sub_le r j)
  rw [show r - (r - j) = j by omega] at hD1c
  by_cases hlj : l₀ ≤ j
  · simp only [hlj, ite_true]
    have hD1_ge : ∀ᵐ ω' ∂brLaw P' r,
        D1rec P' π₀ H' G' 0 (r - j) ω' = radV (ω' k0).2 * condB P π₀ H j f (brFst ω') := by
      filter_upwards [hD1c] with ω' hω'
      rw [hω']
      unfold condB
      have h1 : ∀ ω'', Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) *
          ∫ s, G' (spl ω' ω'' j) s ∂π₀.tilted (H' (spl ω' ω'' j)) =
          radV (ω' k0).2 * (Wprod P (lfE π₀ H) j r (spl (brFst ω') (brFst ω'') j) *
            ∫ s, f (spl (brFst ω') (brFst ω'') j, s) ∂π₀.tilted (H (spl (brFst ω') (brFst ω'') j))) := fun ω'' => by
        have hk0 : spl ω' ω'' j k0 = ω' k0 := by simp [spl, k0, hlj]
        have hbr : brFst (spl ω' ω'' j) = spl (brFst ω') (brFst ω'') j := by
          funext i; by_cases hi : (i : ℕ) ≤ j <;> simp [brFst, spl, hi]
        have hW : Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) = Wprod P (lfE π₀ H) j r (spl (brFst ω') (brFst ω'') j) := by
          have : lfE π₀ H' = fun ω => lfE π₀ H (brFst ω) := rfl
          rw [this, Wprod_prod_fst P (lfE π₀ H) le_rfl, hbr]
        have hHspl : H' (spl ω' ω'' j) = H (spl (brFst ω') (brFst ω'') j) := by funext s; simp [H', hbr]
        have hGspl : (fun s => G' (spl ω' ω'' j) s) = fun s => radV (ω' k0).2 * f (spl (brFst ω') (brFst ω'') j, s) := by
          funext s; simp [G', hk0, hbr]
        rw [hW, hHspl, hGspl, integral_const_mul]; ring
      show (∫ ω'', Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) *
          ∫ s, G' (spl ω' ω'' j) s ∂π₀.tilted (H' (spl ω' ω'' j)) ∂brLaw P' r) = _
      simp_rw [h1]
      rw [integral_const_mul]
      congr 1
      have hmap := brLaw_prod_map_fst (r := r) P
      have hmf : Measurable fun ω => Wprod P (lfE π₀ H) j r (spl (brFst ω') ω j) *
          ∫ s, f (spl (brFst ω') ω j, s) ∂π₀.tilted (H (spl (brFst ω') ω j)) :=
        (measurable_Wprod_spl P hL j (brFst ω')).mul
          (hleaf_m.comp ((spl_mp_gen P j).measurable.comp (measurable_const.prodMk measurable_id)))
      conv_rhs => rw [← hmap]
      exact (integral_map (f := fun ω => Wprod P (lfE π₀ H) j r (spl (brFst ω') ω j) *
        ∫ s, f (spl (brFst ω') ω j, s) ∂π₀.tilted (H (spl (brFst ω') ω j)))
        measurable_brFst.aemeasurable hmf.aestronglyMeasurable).symm
    have h1 : ∀ᵐ ω' ∂brLaw P' r,
        Wprod P' (lfE π₀ H') 0 j ω' * D1rec P' π₀ H' G' 0 (r - j) ω' ^ 2 =
        Wprod P (lfE π₀ H) 0 j (brFst ω') * condB P π₀ H j f (brFst ω') ^ 2 := by
      filter_upwards [hD1_ge] with ω' hω'
      have : lfE π₀ H' = fun ω => lfE π₀ H (brFst ω) := rfl
      rw [hω', mul_pow, radV_sq, one_mul, this, Wprod_prod_fst P (lfE π₀ H) hj]
    rw [integral_congr_ae h1]
    have hcBm : Measurable (condB P π₀ H j f) :=
      (((measurable_Wprod P hL j r).comp (spl_mp_gen P j).measurable).mul
        (hleaf_m.comp (spl_mp_gen P j).measurable)).stronglyMeasurable.integral_prod_right'.measurable
    have hmap := brLaw_prod_map_fst (r := r) P
    have hmf : Measurable fun ω => Wprod P (lfE π₀ H) 0 j ω * condB P π₀ H j f ω ^ 2 :=
      (measurable_Wprod P hL 0 j).mul (hcBm.pow_const 2)
    have hpush : ∫ ω', Wprod P (lfE π₀ H) 0 j (brFst ω') * condB P π₀ H j f (brFst ω') ^ 2 ∂brLaw P' r =
        ∫ ω, Wprod P (lfE π₀ H) 0 j ω * condB P π₀ H j f ω ^ 2 ∂brLaw P r := by
      conv_rhs => rw [← hmap]
      exact (integral_map (f := fun ω => Wprod P (lfE π₀ H) 0 j ω * condB P π₀ H j f ω ^ 2)
        measurable_brFst.aemeasurable hmf.aestronglyMeasurable).symm
    rw [hpush]
    have hcB_dep : ∀ ω₁ ω₂ : Branch M r, (∀ i : Fin (r + 1), (i : ℕ) ≤ j → ω₁ i = ω₂ i) →
        condB P π₀ H j f ω₁ = condB P π₀ H j f ω₂ := fun ω₁ ω₂ h => by
      unfold condB
      refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
      dsimp only
      have : spl ω₁ ω' j = spl ω₂ ω' j := funext fun i => by simp only [spl]; split_ifs with hi; exact h i hi; rfl
      rw [this]
    have hmfR : Measurable fun ω => Wprod P (lfE π₀ H) 0 r ω * condB P π₀ H j f ω ^ 2 :=
      (measurable_Wprod P hL 0 r).mul (hcBm.pow_const 2)
    have hlev_eq : lev P π₀ H j (fun x y => f x * f y) =
        ∫ ω, Wprod P (lfE π₀ H) 0 r ω * condB P π₀ H j f ω ^ 2 ∂brLaw P r := by
      unfold lev
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [← Wprod_zero_r, condPair_prod_fn, sq]
    rw [hlev_eq,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (Wprod_nonneg _ _ _ _ _) (sq_nonneg _)) hmf.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (Wprod_nonneg _ _ _ _ _) (sq_nonneg _)) hmfR.aestronglyMeasurable]
    congr 1
    have hWsp : ∀ ω, ENNReal.ofReal (Wprod P (lfE π₀ H) 0 r ω * condB P π₀ H j f ω ^ 2) =
        ENNReal.ofReal (Wprod P (lfE π₀ H) j r ω) *
        ENNReal.ofReal (Wprod P (lfE π₀ H) 0 j ω * condB P π₀ H j f ω ^ 2) := fun ω => by
      have : Wprod P (lfE π₀ H) 0 r ω = Wprod P (lfE π₀ H) j r ω * Wprod P (lfE π₀ H) 0 j ω := by
        unfold Wprod
        rw [mul_comm, ← Finset.prod_union (by simp [Finset.disjoint_left]; omega)]
        congr 1; ext i; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      rw [this, mul_assoc, ENNReal.ofReal_mul (Wprod_nonneg _ _ _ _ _)]
    simp_rw [hWsp]
    have hgm : Measurable fun ω => ENNReal.ofReal (Wprod P (lfE π₀ H) 0 j ω * condB P π₀ H j f ω ^ 2) :=
      ENNReal.measurable_ofReal.comp hmf
    exact (lintegral_Wprod_mul P π₀ hH hfin j (r - j) r rfl hj le_rfl hgm
      fun ω₁ ω₂ h => by rw [Wprod_congr_depth P (lfE π₀ H) hj h, hcB_dep ω₁ ω₂ h]).symm
  · simp only [hlj, ite_false]
    have hjlt : j < l₀ := lt_of_not_ge hlj
    have hnot_m : Measurable Bool.not := by fun_prop
    have hrad_not : radM.map Bool.not = radM := by
      ext s hs
      rw [Measure.map_apply hnot_m hs]
      simp only [radM, add_apply, smul_apply, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ (hnot_m hs)]
      by_cases ht : true ∈ s <;> by_cases hf' : false ∈ s <;> simp [ht, hf', add_comm]
    set flp : Branch (M × Bool) r → Branch (M × Bool) r := fun ω'' i =>
      if i = k0 then ((ω'' i).1, !(ω'' i).2) else ω'' i
    have hflp_m : Measurable flp := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases hi : i = k0
      · simp only [flp, hi, ite_true]
        exact (measurable_fst.comp (measurable_pi_apply k0)).prodMk
          (hnot_m.comp (measurable_snd.comp (measurable_pi_apply k0)))
      · simp only [flp, hi, ite_false]; exact measurable_pi_apply i
    have hflp_mp : (brLaw P' r).map flp = brLaw P' r := by
      symm; unfold brLaw
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hflp_m (MeasurableSet.univ_pi hs)]
      have hpre : flp ⁻¹' Set.univ.pi s = Set.univ.pi fun i =>
          if i = k0 then (fun p : M × Bool => (p.1, !p.2)) ⁻¹' s i else s i := by
        ext ω''; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, flp]
        exact forall_congr' fun i => by by_cases hi : i = k0 <;> simp [hi]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = k0
      · simp only [hi, ite_true]
        have hflpm : Measurable fun p : M × Bool => (p.1, !p.2) := measurable_fst.prodMk (hnot_m.comp measurable_snd)
        have hm : (P' k0).map (fun p : M × Bool => (p.1, !p.2)) = P' k0 := by
          show ((P k0).prod radM).map (Prod.map id Bool.not) = (P k0).prod radM
          rw [← Measure.map_prod_map _ _ measurable_id hnot_m, Measure.map_id, hrad_not]
        rw [← Measure.map_apply hflpm (hs k0), hm]
      · simp [hi]
    have hD1_lt : ∀ᵐ ω' ∂brLaw P' r, D1rec P' π₀ H' G' 0 (r - j) ω' = 0 := by
      filter_upwards [hD1c] with ω' hω'
      rw [hω']
      have hspl : ∀ ω'', spl ω' ω'' j k0 = ω'' k0 := fun ω'' => by simp [spl, k0, not_le.2 hjlt]
      have hneg : ∀ ω'', Wprod P' (lfE π₀ H') j r (spl ω' (flp ω'') j) *
            ∫ s, G' (spl ω' (flp ω'') j) s ∂π₀.tilted (H' (spl ω' (flp ω'') j)) =
          -(Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) *
            ∫ s, G' (spl ω' ω'' j) s ∂π₀.tilted (H' (spl ω' ω'' j))) := fun ω'' => by
        have hbr : brFst (spl ω' (flp ω'') j) = brFst (spl ω' ω'' j) := by
          funext i; simp only [brFst, spl, flp]; split_ifs <;> rfl
        have hW : Wprod P' (lfE π₀ H') j r (spl ω' (flp ω'') j) = Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) := by
          have : lfE π₀ H' = fun ω => lfE π₀ H (brFst ω) := rfl
          rw [this, Wprod_prod_fst P (lfE π₀ H) le_rfl, Wprod_prod_fst P (lfE π₀ H) le_rfl, hbr]
        have hHs : H' (spl ω' (flp ω'') j) = H' (spl ω' ω'' j) := by funext s; simp [H', hbr]
        have hGs : (fun s => G' (spl ω' (flp ω'') j) s) = fun s => -(G' (spl ω' ω'' j) s) := by
          funext s
          have hr' : radV (!(ω'' k0).2) = -radV (ω'' k0).2 := by cases (ω'' k0).2 <;> norm_num [radV]
          simp only [G', hspl, flp, ite_true, hbr, hr', neg_mul]
        rw [hW, hHs, hGs, integral_neg, mul_neg]
      have hfm' : Measurable fun ω'' => Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) *
          ∫ s, G' (spl ω' ω'' j) s ∂π₀.tilted (H' (spl ω' ω'' j)) :=
        (measurable_Wprod_spl P' hL' j ω').mul
          ((measurable_leaf_avg π₀ hH' hG').comp ((spl_mp_gen P' j).measurable.comp (measurable_const.prodMk measurable_id)))
      have heq : (∫ ω'', Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) *
            ∫ s, G' (spl ω' ω'' j) s ∂π₀.tilted (H' (spl ω' ω'' j)) ∂brLaw P' r) =
          -(∫ ω'', Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) *
            ∫ s, G' (spl ω' ω'' j) s ∂π₀.tilted (H' (spl ω' ω'' j)) ∂brLaw P' r) := by
        conv_lhs => rw [← hflp_mp]
        rw [integral_map hflp_m.aemeasurable hfm'.aestronglyMeasurable]
        simp_rw [hneg]; rw [integral_neg]
      show (∫ ω'', Wprod P' (lfE π₀ H') j r (spl ω' ω'' j) *
          ∫ s, G' (spl ω' ω'' j) s ∂π₀.tilted (H' (spl ω' ω'' j)) ∂brLaw P' r) = 0
      linarith
    have h0 : ∀ᵐ ω' ∂brLaw P' r, Wprod P' (lfE π₀ H') 0 j ω' * D1rec P' π₀ H' G' 0 (r - j) ω' ^ 2 = 0 :=
      hD1_lt.mono fun ω' hω' => by simp [hω']
    rw [integral_congr_ae h0, integral_zero]

/-- Step B2: recursive side of the Rademacher 2nd derivative by telescoping + Abel summation. -/
private lemma twoRep_ge_sq_rhs (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {l₀ : ℕ} (hl₀ : l₀ ≤ r) {f : Branch M r × S → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) :
    ∫ ω', D2rec (fun l => (P l).prod radM) π₀ (fun ω' s => H (brFst ω') s)
        (fun ω' s => radV (ω' ⟨l₀, Nat.lt_succ_of_le hl₀⟩).2 * f (brFst ω', s)) 0 r ω'
        ∂brLaw (fun l => (P l).prod radM) r =
      oneB P π₀ H (fun x => f x ^ 2) - ∑ j ∈ Finset.Icc l₀ r, splitMass r j * lev P π₀ H j (fun x y => f x * f y) := by
  have : ∀ l, IsProbabilityMeasure ((P l).prod radM) := fun l => inferInstance
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have : IsProbabilityMeasure (brLaw (fun l => (P l).prod radM) r) := by unfold brLaw; infer_instance
  set P' : ℕ → Measure (M × Bool) := fun l => (P l).prod radM
  have : ∀ u : List ℕ, IsProbabilityMeasure (P' u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P') := by unfold markLaw; infer_instance
  set H' : Branch (M × Bool) r → S → ℝ := fun ω' s => H (brFst ω') s
  set k0 : Fin (r + 1) := ⟨l₀, Nat.lt_succ_of_le hl₀⟩
  set G' : Branch (M × Bool) r → S → ℝ := fun ω' s => radV (ω' k0).2 * f (brFst ω', s)
  have hH' : Measurable (Function.uncurry H') := hH.comp (measurable_brFst.prodMap measurable_id)
  have hG' : Measurable (Function.uncurry G') :=
    ((by fun_prop : Measurable radV).comp (measurable_snd.comp ((measurable_pi_apply k0).comp measurable_fst))).mul
      (hf.comp (measurable_brFst.prodMap measurable_id))
  have hG'b : ∀ ω' s, |G' ω' s| ≤ C := fun ω' s => by simp only [G', abs_mul, abs_radV, one_mul]; exact hfb _
  have hfin' : RecFin P' π₀ H' := recFin_prod_fst P π₀ hH hfin
  have hL := measurable_lfE π₀ hH
  have hL' := measurable_lfE π₀ hH'
  set a : ℕ → ℝ := fun j => ∫ ω', Wprod P' (lfE π₀ H') 0 j ω' * D2rec P' π₀ H' G' 0 (r - j) ω' ∂brLaw P' r
  have ha0 : a 0 = ∫ ω', D2rec P' π₀ H' G' 0 r ω' ∂brLaw P' r := by simp [a, Wprod]
  have hD1b : ∀ m ≤ r, ∀ᵐ ω' ∂brLaw P' r, |D1rec P' π₀ H' G' 0 m ω'| ≤ C := fun m hm =>
    (xrec_deriv12 P' π₀ hπ₀ hH' hG' hC hG'b hfin' m hm).mono fun ω' hω' => (hω'.2 0 ⟨by norm_num, by norm_num⟩).2.2.1
  have hD2b : ∀ m ≤ r, ∀ᵐ ω' ∂brLaw P' r, |D2rec P' π₀ H' G' 0 m ω'| ≤ 2 * ((m : ℝ) + 1) * C ^ 2 := fun m hm =>
    (xrec_deriv12 P' π₀ hπ₀ hH' hG' hC hG'b hfin' m hm).mono fun ω' hω' => (hω'.2 0 ⟨by norm_num, by norm_num⟩).2.2.2
  have hD1sq : ∀ j ≤ r, ∫ ω', Wprod P' (lfE π₀ H') 0 j ω' * D1rec P' π₀ H' G' 0 (r - j) ω' ^ 2 ∂brLaw P' r =
      if l₀ ≤ j then lev P π₀ H j (fun x y => f x * f y) else 0 := fun j hj =>
    twoRep_ge_sq_D1sq P π₀ hπ₀ hH hfin hl₀ hf hC hfb hj
  have har : a r = oneB P π₀ H (fun x => f x ^ 2) - lev P π₀ H r (fun x y => f x * f y) := by
    simp only [a, Nat.sub_self]
    have h1 : ∀ᵐ ω' ∂brLaw P' r, Wprod P' (lfE π₀ H') 0 r ω' * D2rec P' π₀ H' G' 0 0 ω' =
        Wprod P (lfE π₀ H) 0 r (brFst ω') * (∫ s, f (brFst ω', s) ^ 2 ∂π₀.tilted (H (brFst ω'))) -
        Wprod P' (lfE π₀ H') 0 r ω' * D1rec P' π₀ H' G' 0 0 ω' ^ 2 := by
      filter_upwards with ω'
      have hD2 : D2rec P' π₀ H' G' 0 0 ω' =
          (∫ s, f (brFst ω', s) ^ 2 ∂π₀.tilted (H (brFst ω'))) - D1rec P' π₀ H' G' 0 0 ω' ^ 2 := by
        have hH0 : Hpert H' G' 0 = H' := by funext ω s; simp [Hpert]
        simp only [D2rec, D1rec, hH0]
        rw [integral_tilted_eq]
        congr 1
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [H', G', mul_pow, radV_sq, one_mul]
      have : lfE π₀ H' = fun ω => lfE π₀ H (brFst ω) := rfl
      rw [hD2, mul_sub, this, Wprod_prod_fst P (lfE π₀ H) le_rfl]
    have hf2m : Measurable fun p : Branch M r × S => f p ^ 2 := hf.pow_const 2
    have hleaf2_m := measurable_leaf_avg π₀ hH (g := fun p : Branch M r × S => f p ^ 2) hf2m
    have hleaf2_b : ∀ ω, |∫ s, f (ω, s) ^ 2 ∂π₀.tilted (H ω)| ≤ C ^ 2 := fun ω => by
      have hHm : Measurable fun s : S => H ω s :=
        hH.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id)
      have hgm : Measurable fun s : S => f (ω, s) ^ 2 :=
        hf2m.comp (f := fun s : S => (ω, s)) (measurable_const.prodMk measurable_id)
      exact abs_leaf_avg_le π₀ (h := fun s => H ω s) (g := fun s => f (ω, s) ^ 2) hHm hgm
        (sq_nonneg C) (fun s => by rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hfb _))
    have hmf2 : Measurable fun ω => Wprod P (lfE π₀ H) 0 r ω * ∫ s, f (ω, s) ^ 2 ∂π₀.tilted (H ω) :=
      (measurable_Wprod P hL 0 r).mul hleaf2_m
    have hi1 : Integrable (fun ω' => Wprod P (lfE π₀ H) 0 r (brFst ω') *
        ∫ s, f (brFst ω', s) ^ 2 ∂π₀.tilted (H (brFst ω'))) (brLaw P' r) := by
      have hmap := brLaw_prod_map_fst (r := r) P
      have h0 := integrable_Wprod_mul P π₀ hH hfin (Nat.zero_le r) le_rfl hleaf2_m hleaf2_b
      rw [← hmap] at h0
      exact (integrable_map_measure hmf2.aestronglyMeasurable measurable_brFst.aemeasurable).1 h0
    have hi2 : Integrable (fun ω' => Wprod P' (lfE π₀ H') 0 r ω' * D1rec P' π₀ H' G' 0 0 ω' ^ 2) (brLaw P' r) :=
      ((integrable_Wprod P' π₀ hH' hfin' (Nat.zero_le r) le_rfl).1.const_mul (C ^ 2)).mono'
        ((measurable_Wprod P' hL' 0 r).mul ((measurable_D1rec P' π₀ hH' hG' 0 0).pow_const 2)).aestronglyMeasurable
        ((hD1b 0 (Nat.zero_le r)).mono fun ω' hω' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), abs_of_nonneg (sq_nonneg _), mul_comm (C ^ 2)]
          exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hω') (Wprod_nonneg _ _ _ _ _))
    rw [integral_congr_ae h1, integral_sub hi1 hi2]
    have hmap := brLaw_prod_map_fst (r := r) P
    have ht1 : ∫ ω', Wprod P (lfE π₀ H) 0 r (brFst ω') * ∫ s, f (brFst ω', s) ^ 2 ∂π₀.tilted (H (brFst ω')) ∂brLaw P' r =
        oneB P π₀ H (fun x => f x ^ 2) := by
      have hm := (integral_map (μ := brLaw P' r)
        (f := fun ω => Wprod P (lfE π₀ H) 0 r ω * ∫ s, f (ω, s) ^ 2 ∂π₀.tilted (H ω))
        measurable_brFst.aemeasurable hmf2.aestronglyMeasurable).symm
      rw [hm, hmap]
      unfold oneB
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [Wprod_zero_r]
    have ht2 := hD1sq r le_rfl
    simp only [Nat.sub_self, hl₀, ite_true] at ht2
    rw [ht1, ht2]
  have hstep : ∀ j, 1 ≤ j → j ≤ r →
      a (j - 1) - a j = gridZ r j * ((if l₀ ≤ j then lev P π₀ H j (fun x y => f x * f y) else 0) -
        (if l₀ ≤ j - 1 then lev P π₀ H (j - 1) (fun x y => f x * f y) else 0)) := by
    intro j hj1 hjr
    set m := r - j
    have hm : m < r := by omega
    have hrm : r - m = j := by omega
    have hrm1 : r - (j - 1) = m + 1 := by omega
    set k : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hjr⟩
    have hH0' : Hpert H' G' 0 = H' := by funext ω s; simp [Hpert]
    have hD2step : ∀ᵐ ω' ∂brLaw P' r,
        D2rec P' π₀ H' G' 0 (m + 1) ω' =
        (∫ z, Wt P' (lfE π₀ H') j (Function.update ω' k z) *
          (D2rec P' π₀ H' G' 0 m (Function.update ω' k z) + gridZ r j * D1rec P' π₀ H' G' 0 m (Function.update ω' k z) ^ 2) ∂P' j) -
        gridZ r j * D1rec P' π₀ H' G' 0 (m + 1) ω' ^ 2 := by
      filter_upwards [hfin'.step m hm] with ω' hω'
      have hω'' : Integrable (fun z => exp (gridZ r j * Xrec P' (lfE π₀ H') (r - j) (Function.update ω' k z))) (P' j) := by
        simpa only [m, hrm] using hω'
      simp only [D2rec, hrm, hH0']
      rw [← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have hwt := Wt_eq_ratio P' π₀ H' hj1 hjr hω'' z
      dsimp only [k]
      rw [hwt, mul_assoc]
    set φ : Branch (M × Bool) r → ℝ := fun ω' =>
      max (-(2 * ((m : ℝ) + 1) * C ^ 2 + C ^ 2)) (min (2 * ((m : ℝ) + 1) * C ^ 2 + C ^ 2)
        (D2rec P' π₀ H' G' 0 m ω' + gridZ r j * D1rec P' π₀ H' G' 0 m ω' ^ 2))
    have hφm : Measurable φ := measurable_const.max (measurable_const.min
      ((measurable_D2rec P' π₀ hH' hG' 0 m).add (measurable_const.mul ((measurable_D1rec P' π₀ hH' hG' 0 m).pow_const 2))))
    have hφb : ∀ ω', |φ ω'| ≤ 2 * ((m : ℝ) + 1) * C ^ 2 + C ^ 2 := fun ω' => by
      have hBnd : 0 ≤ 2 * ((m : ℝ) + 1) * C ^ 2 + C ^ 2 := by positivity
      simp only [φ, abs_le]; constructor <;> [exact le_max_left _ _; exact max_le (by linarith) (min_le_left _ _)]
    have hζ1 : gridZ r j ≤ 1 := by
      exact (gridZ_lt_one r (by omega)).le
    have hζ0 : 0 < gridZ r j := zt_pos' hj1
    have hφ_ae : ∀ᵐ ω' ∂brLaw P' r, φ ω' = D2rec P' π₀ H' G' 0 m ω' + gridZ r j * D1rec P' π₀ H' G' 0 m ω' ^ 2 := by
      filter_upwards [hD1b m hm.le, hD2b m hm.le] with ω' h1 h2
      have h3 : |D2rec P' π₀ H' G' 0 m ω' + gridZ r j * D1rec P' π₀ H' G' 0 m ω' ^ 2| ≤ 2 * ((m : ℝ) + 1) * C ^ 2 + C ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add h2 ?_)
        rw [abs_mul, abs_of_pos hζ0, abs_of_nonneg (sq_nonneg _)]
        calc gridZ r j * D1rec P' π₀ H' G' 0 m ω' ^ 2 ≤ 1 * C ^ 2 :=
              mul_le_mul hζ1 (sq_le_sq_of_abs_le h1) (sq_nonneg _) zero_le_one
          _ = C ^ 2 := one_mul _
      simp only [φ, min_eq_right (abs_le.1 h3).2, max_eq_right (abs_le.1 h3).1]
    have hstep_eq : a (j - 1) = (∫ ω', Wprod P' (lfE π₀ H') 0 j ω' * φ ω' ∂brLaw P' r) -
        gridZ r j * ∫ ω', Wprod P' (lfE π₀ H') 0 (j - 1) ω' * D1rec P' π₀ H' G' 0 (m + 1) ω' ^ 2 ∂brLaw P' r := by
      simp only [a, hrm1]
      have h1 : ∀ᵐ ω' ∂brLaw P' r, Wprod P' (lfE π₀ H') 0 (j - 1) ω' * D2rec P' π₀ H' G' 0 (m + 1) ω' =
          Wprod P' (lfE π₀ H') 0 (j - 1) ω' * (∫ z, Wt P' (lfE π₀ H') j (Function.update ω' k z) * φ (Function.update ω' k z) ∂P' j) -
          gridZ r j * (Wprod P' (lfE π₀ H') 0 (j - 1) ω' * D1rec P' π₀ H' G' 0 (m + 1) ω' ^ 2) := by
        filter_upwards [hD2step, ae_update P' hφ_ae k] with ω' hω' hφz
        rw [hω', mul_sub]
        congr 1
        · congr 1; exact integral_congr_ae (hφz.mono fun z hz => by dsimp only; rw [hz])
        · ring
      have hiA : Integrable (fun ω' => Wprod P' (lfE π₀ H') 0 (j - 1) ω' *
          ∫ z, Wt P' (lfE π₀ H') j (Function.update ω' k z) * φ (Function.update ω' k z) ∂P' j) (brLaw P' r) := by
        have hi0 := integrable_Wprod_mul P' π₀ hH' hfin' (Nat.zero_le j) hjr hφm hφb
        have hupd := brLaw_update P' k
        have hupdm := measurable_update_prod (M := M × Bool) (r := r) k
        have hmf : Measurable fun ω' => Wprod P' (lfE π₀ H') 0 j ω' * φ ω' := (measurable_Wprod P' hL' 0 j).mul hφm
        have hi2 : Integrable (fun q : Branch (M × Bool) r × (M × Bool) =>
            Wprod P' (lfE π₀ H') 0 j (Function.update q.1 k q.2) * φ (Function.update q.1 k q.2))
            ((brLaw P' r).prod (P' j)) := by
          rw [← hupd] at hi0
          exact (integrable_map_measure hmf.aestronglyMeasurable hupdm.aemeasurable).1 hi0
        refine hi2.integral_prod_left.congr (Eventually.of_forall fun ω' => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        have hWsp : Wprod P' (lfE π₀ H') 0 j (Function.update ω' k z) =
            Wprod P' (lfE π₀ H') 0 (j - 1) ω' * Wt P' (lfE π₀ H') j (Function.update ω' k z) := by
          have hsp : Wprod P' (lfE π₀ H') 0 j (Function.update ω' k z) =
              Wprod P' (lfE π₀ H') 0 (j - 1) (Function.update ω' k z) * Wt P' (lfE π₀ H') j (Function.update ω' k z) := by
            unfold Wprod
            rw [show Finset.Ioc 0 j = insert j (Finset.Ioc 0 (j - 1)) by
              ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
              Finset.prod_insert (by simp), mul_comm]
          have hne : ∀ i : Fin (r + 1), (i : ℕ) ≤ j - 1 → i ≠ k := fun i hi' hc => by
            rw [hc] at hi'; simp only [k] at hi'; omega
          rw [hsp, Wprod_congr_depth P' (lfE π₀ H') (a := 0) (b := j - 1) (by omega)
            (fun i hi' => Function.update_of_ne (hne i hi') z ω')]
        rw [hWsp, mul_assoc]
      have hiB : Integrable (fun ω' => Wprod P' (lfE π₀ H') 0 (j - 1) ω' * D1rec P' π₀ H' G' 0 (m + 1) ω' ^ 2) (brLaw P' r) :=
        ((integrable_Wprod P' π₀ hH' hfin' (Nat.zero_le (j - 1)) (by omega)).1.const_mul (C ^ 2)).mono'
          ((measurable_Wprod P' hL' 0 (j - 1)).mul ((measurable_D1rec P' π₀ hH' hG' 0 (m + 1)).pow_const 2)).aestronglyMeasurable
          ((hD1b (m + 1) (by omega)).mono fun ω' hω' => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), abs_of_nonneg (sq_nonneg _), mul_comm (C ^ 2)]
            exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hω') (Wprod_nonneg _ _ _ _ _))
      rw [integral_congr_ae h1, integral_sub hiA (hiB.const_mul (gridZ r j)), integral_const_mul]
      congr 1
      exact integral_Wprod_step P' π₀ hH' hfin' hj1 hjr hφm hφb
    have hphi_split : ∫ ω', Wprod P' (lfE π₀ H') 0 j ω' * φ ω' ∂brLaw P' r =
        a j + gridZ r j * ∫ ω', Wprod P' (lfE π₀ H') 0 j ω' * D1rec P' π₀ H' G' 0 m ω' ^ 2 ∂brLaw P' r := by
      have h1 : ∀ᵐ ω' ∂brLaw P' r, Wprod P' (lfE π₀ H') 0 j ω' * φ ω' =
          Wprod P' (lfE π₀ H') 0 j ω' * D2rec P' π₀ H' G' 0 m ω' +
          gridZ r j * (Wprod P' (lfE π₀ H') 0 j ω' * D1rec P' π₀ H' G' 0 m ω' ^ 2) := by
        filter_upwards [hφ_ae] with ω' hω'; rw [hω']; ring
      have hiD2 : Integrable (fun ω' => Wprod P' (lfE π₀ H') 0 j ω' * D2rec P' π₀ H' G' 0 m ω') (brLaw P' r) :=
        ((integrable_Wprod P' π₀ hH' hfin' (Nat.zero_le j) hjr).1.const_mul (2 * ((m : ℝ) + 1) * C ^ 2)).mono'
          ((measurable_Wprod P' hL' 0 j).mul (measurable_D2rec P' π₀ hH' hG' 0 m)).aestronglyMeasurable
          ((hD2b m hm.le).mono fun ω' hω' => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm (2 * ((m : ℝ) + 1) * C ^ 2)]
            exact mul_le_mul_of_nonneg_left hω' (Wprod_nonneg _ _ _ _ _))
      have hiD1 : Integrable (fun ω' => Wprod P' (lfE π₀ H') 0 j ω' * D1rec P' π₀ H' G' 0 m ω' ^ 2) (brLaw P' r) :=
        ((integrable_Wprod P' π₀ hH' hfin' (Nat.zero_le j) hjr).1.const_mul (C ^ 2)).mono'
          ((measurable_Wprod P' hL' 0 j).mul ((measurable_D1rec P' π₀ hH' hG' 0 m).pow_const 2)).aestronglyMeasurable
          ((hD1b m hm.le).mono fun ω' hω' => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), abs_of_nonneg (sq_nonneg _), mul_comm (C ^ 2)]
            exact mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hω') (Wprod_nonneg _ _ _ _ _))
      rw [integral_congr_ae h1, integral_add hiD2 (hiD1.const_mul _), integral_const_mul]
    rw [hstep_eq, hphi_split, show m + 1 = r - (j - 1) from hrm1.symm, hD1sq j hjr, hD1sq (j - 1) (by omega)]
    ring
  have htele : a 0 - a r = ∑ j ∈ Finset.Icc 1 r, (a (j - 1) - a j) := by
    have h1 : ∀ n : ℕ, a 0 - a n = ∑ j ∈ range n, (a j - a (j + 1)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; linarith
    rw [h1 r]
    refine Finset.sum_bij (fun i _ => i + 1) (fun i hi => by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h => by omega)
      (fun j hj => ⟨j - 1, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega, by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun i _ => by simp)
  have hsum_step : ∑ j ∈ Finset.Icc 1 r, (a (j - 1) - a j) =
      ∑ j ∈ Finset.Icc 1 r, gridZ r j * ((if l₀ ≤ j then lev P π₀ H j (fun x y => f x * f y) else 0) -
        (if l₀ ≤ j - 1 then lev P π₀ H (j - 1) (fun x y => f x * f y) else 0)) :=
    Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  set v : ℕ → ℝ := fun j => if l₀ ≤ j then lev P π₀ H j (fun x y => f x * f y) else 0
  have habel : v r - ∑ j ∈ Finset.Icc 1 r, gridZ r j * (v j - v (j - 1)) =
      ∑ j ∈ Finset.Icc l₀ r, splitMass r j * lev P π₀ H j (fun x y => f x * f y) := by
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, gridZ r j * (v j - v (j - 1)) =
        gridZ r m * v m - ∑ j ∈ range m, splitMass r j * v j := by
      intro m
      induction m with
      | zero => simp [gridZ, Grid.zero]
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih, Finset.sum_range_succ, Nat.add_sub_cancel]
        unfold splitMass
        ring
    have e : v r - ∑ j ∈ Finset.Icc 1 r, gridZ r j * (v j - v (j - 1)) =
        ∑ j ∈ range (r+1), splitMass r j * v j := by
      rw [hind, Finset.sum_range_succ, splitMass, show gridZ r (r+1) = 1 from Grid.last]
      ring
    rw [e]

    rw [← Finset.sum_subset (s₁ := Finset.Icc l₀ r) (s₂ := range (r + 1))
      (fun j hj => by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun j hj hnot => by
        simp only [v, Finset.mem_Icc, Finset.mem_range] at hj hnot ⊢
        have hneg : ¬ l₀ ≤ j := by omega
        simp [hneg])]
    refine Finset.sum_congr rfl fun j hj => by simp [v, (Finset.mem_Icc.1 hj).1]
  have hvr : v r = lev P π₀ H r (fun x y => f x * f y) := by simp [v, hl₀]
  rw [← ha0]
  linarith [htele, hsum_step, har, habel, hvr]

/-- **Tail 2-replica identity on `f ⊗ f`**. -/
theorem twoRep_ge_sq (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {l₀ : ℕ} (hl₀ : l₀ ≤ r) {f : Branch M r × S → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l₀ ≤ meet (c 0).1 (c 1).1 then
        f (br ω.2 (c 0).1, (c 0).2) * f (br ω.2 (c 1).1, (c 1).2) else 0) =
      ∑ j ∈ Finset.Icc l₀ r, splitMass r j * lev P π₀ H j (fun x y => f x * f y) := by
  have : ∀ l, IsProbabilityMeasure ((P l).prod radM) := fun l => inferInstance
  set k0 : Fin (r + 1) := ⟨l₀, Nat.lt_succ_of_le hl₀⟩
  have hH' : Measurable (Function.uncurry fun ω' s => H (brFst ω') s) :=
    hH.comp (measurable_brFst.prodMap measurable_id)
  have hG' : Measurable (Function.uncurry fun ω' s => radV (ω' k0).2 * f (brFst ω', s)) :=
    ((by fun_prop : Measurable radV).comp (measurable_snd.comp ((measurable_pi_apply k0).comp measurable_fst))).mul
      (hf.comp (measurable_brFst.prodMap measurable_id))
  have hG'b : ∀ ω' s, |radV (ω' k0).2 * f (brFst ω', s)| ≤ C := fun ω' s => by
    rw [abs_mul, abs_radV, one_mul]; exact hfb _
  have hD2eq := (deriv12_eq hr (fun l => (P l).prod radM) π₀ hπ₀ hH' hG' hC hG'b (recFin_prod_fst P π₀ hH hfin)).2
  have hLHS := twoRep_ge_sq_lhs hr P π₀ hπ₀ hH hfin hl₀ hf hC hfb
  have hRHS := twoRep_ge_sq_rhs hr P π₀ hπ₀ hH hfin hl₀ hf hC hfb
  linarith

end RadSecondDeriv

/-! ### Polarization, differencing, π–λ theorem, and `lem:cascade` (i)–(ii) -/

section TwoRep

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

private lemma measurable_ite_prod {p : Prop} [Decidable p] {f₁ f₂ : Branch M r × S → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (Function.uncurry fun x y : Branch M r × S => if p then f₁ x * f₂ y else 0) := by
  by_cases h : p
  · simp only [h, ite_true]; exact (hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd)
  · simp only [h, ite_false]; exact measurable_const

private lemma measurable_ite_fn {p : Prop} [Decidable p] {F : (Branch M r × S) → (Branch M r × S) → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun x y : Branch M r × S => if p then F x y else 0) := by
  by_cases h : p
  · simp only [h, ite_true]; exact hF
  · simp only [h, ite_false]; exact measurable_const

/-- Polarization of `lev j` on `f₁ ± f₂`. -/
private lemma lev_polarize (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {j : ℕ} (hj : j ≤ r) {f₁ f₂ : Branch M r × S → ℝ} {C : ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hC : 0 ≤ C) (hb₁ : ∀ x, |f₁ x| ≤ C) (hb₂ : ∀ x, |f₂ x| ≤ C) :
    lev P π₀ H j (fun x y => (f₁ x + f₂ x) * (f₁ y + f₂ y)) -
      lev P π₀ H j (fun x y => (f₁ x - f₂ x) * (f₁ y - f₂ y)) =
      4 * lev P π₀ H j (fun x y => f₁ x * f₂ y) := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hL := measurable_lfE π₀ hH
  have hcB_m : ∀ g : Branch M r × S → ℝ, Measurable g → Measurable (condB P π₀ H j g) := fun g hg =>
    (((measurable_Wprod P hL j r).comp (spl_mp_gen P j).measurable).mul
      ((measurable_leaf_avg π₀ hH hg).comp (spl_mp_gen P j).measurable)).stronglyMeasurable.integral_prod_right'.measurable
  have hcB_add : ∀ᵐ ω ∂brLaw P r,
      condB P π₀ H j (fun x => f₁ x + f₂ x) ω = condB P π₀ H j f₁ ω + condB P π₀ H j f₂ ω ∧
      condB P π₀ H j (fun x => f₁ x - f₂ x) ω = condB P π₀ H j f₁ ω - condB P π₀ H j f₂ ω := by
    filter_upwards [Wprod_spl_int_one P π₀ hH hfin hj] with ω ⟨hWint, _⟩
    have hgi : ∀ g : Branch M r × S → ℝ, Measurable g → (∀ x, |g x| ≤ C) →
        Integrable (fun ω' => Wprod P (lfE π₀ H) j r (spl ω ω' j) * ∫ s, g (spl ω ω' j, s) ∂π₀.tilted (H (spl ω ω' j))) (brLaw P r) :=
      fun g hg hgb => (hWint.const_mul C).mono'
        ((measurable_Wprod_spl P hL j ω).mul
          ((measurable_leaf_avg π₀ hH hg).comp ((spl_mp_gen P j).measurable.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (Eventually.of_forall fun ω' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
          exact mul_le_mul_of_nonneg_left
            (abs_leaf_avg_le π₀ (hH.comp (f := fun s : S => (spl ω ω' j, s)) (measurable_const.prodMk measurable_id))
              (hg.comp (f := fun s : S => (spl ω ω' j, s)) (measurable_const.prodMk measurable_id)) hC (fun s => hgb _))
            (Wprod_nonneg _ _ _ _ _))
    constructor
    · unfold condB
      have h1 : ∀ ω', (∏ i ∈ Finset.Ioc j r, Wt P (lfE π₀ H) i (spl ω ω' j)) *
            ∫ s, (f₁ (spl ω ω' j, s) + f₂ (spl ω ω' j, s)) ∂π₀.tilted (H (spl ω ω' j)) =
          Wprod P (lfE π₀ H) j r (spl ω ω' j) * ∫ s, f₁ (spl ω ω' j, s) ∂π₀.tilted (H (spl ω ω' j)) +
          Wprod P (lfE π₀ H) j r (spl ω ω' j) * ∫ s, f₂ (spl ω ω' j, s) ∂π₀.tilted (H (spl ω ω' j)) := fun ω' => by
        have hadd := leaf_add π₀ hπ₀ H (spl ω ω' j)
          (g₁ := fun s => f₁ (spl ω ω' j, s)) (g₂ := fun s => f₂ (spl ω ω' j, s))
          (hf₁.comp (f := fun s : S => (spl ω ω' j, s)) (measurable_const.prodMk measurable_id))
          (hf₂.comp (f := fun s : S => (spl ω ω' j, s)) (measurable_const.prodMk measurable_id))
          (fun s => hb₁ _) (fun s => hb₂ _)
        rw [hadd, mul_add]; rfl
      simp_rw [h1]
      exact integral_add (hgi f₁ hf₁ hb₁) (hgi f₂ hf₂ hb₂)
    · unfold condB
      have h1 : ∀ ω', (∏ i ∈ Finset.Ioc j r, Wt P (lfE π₀ H) i (spl ω ω' j)) *
            ∫ s, (f₁ (spl ω ω' j, s) - f₂ (spl ω ω' j, s)) ∂π₀.tilted (H (spl ω ω' j)) =
          Wprod P (lfE π₀ H) j r (spl ω ω' j) * ∫ s, f₁ (spl ω ω' j, s) ∂π₀.tilted (H (spl ω ω' j)) -
          Wprod P (lfE π₀ H) j r (spl ω ω' j) * ∫ s, f₂ (spl ω ω' j, s) ∂π₀.tilted (H (spl ω ω' j)) := fun ω' => by
        have hsub : (fun s => f₁ (spl ω ω' j, s) - f₂ (spl ω ω' j, s)) =
            fun s => f₁ (spl ω ω' j, s) + (-f₂ (spl ω ω' j, s)) := funext fun s => sub_eq_add_neg _ _
        have hadd := leaf_add π₀ hπ₀ H (spl ω ω' j)
          (g₁ := fun s => f₁ (spl ω ω' j, s)) (g₂ := fun s => -f₂ (spl ω ω' j, s))
          (hf₁.comp (f := fun s : S => (spl ω ω' j, s)) (measurable_const.prodMk measurable_id))
          (hf₂.comp (f := fun s : S => (spl ω ω' j, s)) (measurable_const.prodMk measurable_id)).neg
          (fun s => hb₁ _) (fun s => by rw [abs_neg]; exact hb₂ _)
        rw [hsub, hadd, integral_neg, ← sub_eq_add_neg, mul_sub]; rfl
      simp_rw [h1]
      exact integral_sub (hgi f₁ hf₁ hb₁) (hgi f₂ hf₂ hb₂)
  have hI : ∀ g : Branch M r × S → ℝ, Measurable g → (∀ x, |g x| ≤ 2 * C) →
      Integrable (fun ω => (∏ i ∈ Finset.Icc 1 r, Wt P (lfE π₀ H) i ω) * condB P π₀ H j g ω ^ 2) (brLaw P r) := fun g hg hgb => by
    have hmeas : Measurable fun ω => (∏ i ∈ Finset.Icc 1 r, Wt P (lfE π₀ H) i ω) * condB P π₀ H j g ω ^ 2 := by
      simp_rw [← Wprod_zero_r]
      exact (measurable_Wprod P hL 0 r).mul ((hcB_m g hg).pow_const 2)
    refine ((integrable_Wprod P π₀ hH hfin (Nat.zero_le r) le_rfl).1.const_mul ((2 * C) ^ 2)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [Wprod_spl_int_one P π₀ hH hfin hj] with ω ⟨hWint, hW1⟩
    rw [← Wprod_zero_r, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _),
      abs_of_nonneg (sq_nonneg _), mul_comm ((2 * C) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq_of_abs_le (abs_condB_le P π₀ hH hWint hW1 hg (by positivity) hgb))
      (Wprod_nonneg _ _ _ _ _)
  have hfadd : Measurable fun x => f₁ x + f₂ x := hf₁.add hf₂
  have hfsub : Measurable fun x => f₁ x - f₂ x := hf₁.sub hf₂
  unfold lev
  simp_rw [condPair_prod_fn, ← sq]
  rw [← integral_sub (hI _ hfadd fun x => (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x]))
    (hI _ hfsub fun x => (abs_sub _ _).trans (by linarith [hb₁ x, hb₂ x])), ← integral_const_mul]
  refine integral_congr_ae (hcB_add.mono fun ω ⟨h1, h2⟩ => ?_)
  dsimp only; rw [h1, h2]; ring

/-- Tail 2-replica identity on product functions `f₁(x) f₂(y)`, by polarization. -/
private lemma twoRep_ge_prod (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {l : ℕ} (hl : l ≤ r) {f₁ f₂ : Branch M r × S → ℝ} {C : ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hC : 0 ≤ C) (hb₁ : ∀ x, |f₁ x| ≤ C) (hb₂ : ∀ x, |f₂ x| ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) =
      ∑ j ∈ Finset.Icc l r, splitMass r j * lev P π₀ H j (fun x y => f₁ x * f₂ y) := by
  have hadd := twoRep_ge_sq hr P π₀ hπ₀ hH hfin hl (hf₁.add hf₂) (by positivity : 0 ≤ 2 * C)
    (fun x => (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x]))
  have hsub := twoRep_ge_sq hr P π₀ hπ₀ hH hfin hl (hf₁.sub hf₂) (by positivity : 0 ≤ 2 * C)
    (fun x => (abs_sub _ _).trans (by linarith [hb₁ x, hb₂ x]))
  have hint_ge : ∀ (g₁ g₂ : Branch M r × S → ℝ), Measurable g₁ → Measurable g₂ →
      (∀ x, |g₁ x| ≤ 2 * C) → (∀ x, |g₂ x| ≤ 2 * C) →
      Integrable (fun ω => ∫ c : Fin 2 → Leaf r × S, (if l ≤ meet (c 0).1 (c 1).1 then
        g₁ (br ω.2 (c 0).1, (c 0).2) * g₂ (br ω.2 (c 1).1, (c 1).2) else 0)
        ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) (treeLaw P) := fun g₁ g₂ hg₁ hg₂ hb₁' hb₂' =>
    integrable_repE2_inner hr P π₀ hπ₀ hH hfin
      (Φ := fun γ₁ γ₂ x y => if l ≤ meet γ₁ γ₂ then g₁ x * g₂ y else 0)
      (fun γ₁ γ₂ => measurable_ite_prod hg₁ hg₂)
      (by positivity : 0 ≤ (2 * C) ^ 2)
      (fun γ₁ γ₂ x y => by
        split_ifs
        · rw [abs_mul, sq]; exact mul_le_mul (hb₁' x) (hb₂' y) (abs_nonneg _) (by positivity)
        · simp; positivity)
  have hsym_rep : repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) =
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        f₂ (br ω.2 (c 0).1, (c 0).2) * f₁ (br ω.2 (c 1).1, (c 1).2) else 0) := by
    refine integral_congr_ae ((treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2.mono fun ω hω => ?_)
    have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hω.1 hω.2.1
    have hfm1 : Measurable fun p : (Leaf r × S) × (Leaf r × S) =>
        if l ≤ meet p.1.1 p.2.1 then f₁ (br ω.2 p.1.1, p.1.2) * f₂ (br ω.2 p.2.1, p.2.2) else 0 :=
      measurable_rep2_integrand (Φ := fun γ₁ γ₂ x y => if l ≤ meet γ₁ γ₂ then f₁ x * f₂ y else 0)
        fun γ₁ γ₂ => measurable_ite_prod hf₁ hf₂
    have hfm2 : Measurable fun p : (Leaf r × S) × (Leaf r × S) =>
        if l ≤ meet p.1.1 p.2.1 then f₂ (br ω.2 p.1.1, p.1.2) * f₁ (br ω.2 p.2.1, p.2.2) else 0 :=
      measurable_rep2_integrand (Φ := fun γ₁ γ₂ x y => if l ≤ meet γ₁ γ₂ then f₂ x * f₁ y else 0)
        fun γ₁ γ₂ => measurable_ite_prod hf₂ hf₁
    dsimp only
    rw [integral_pi_fin2 (gibbsT π₀ H ω)
          (F := fun c₁ c₂ => if l ≤ meet c₁.1 c₂.1 then f₁ (br ω.2 c₁.1, c₁.2) * f₂ (br ω.2 c₂.1, c₂.2) else 0)
          hfm1 (C := C ^ 2) (fun c₁ c₂ => by
            by_cases h : l ≤ meet c₁.1 c₂.1
            · simp only [h, ite_true, abs_mul, sq]; exact mul_le_mul (hb₁ _) (hb₂ _) (abs_nonneg _) hC
            · simp only [h, ite_false, abs_zero]; positivity),
        integral_pi_fin2 (gibbsT π₀ H ω)
          (F := fun c₁ c₂ => if l ≤ meet c₁.1 c₂.1 then f₂ (br ω.2 c₁.1, c₁.2) * f₁ (br ω.2 c₂.1, c₂.2) else 0)
          hfm2 (C := C ^ 2) (fun c₁ c₂ => by
            by_cases h : l ≤ meet c₁.1 c₂.1
            · simp only [h, ite_true, abs_mul, sq]; exact mul_le_mul (hb₂ _) (hb₁ _) (abs_nonneg _) hC
            · simp only [h, ite_false, abs_zero]; positivity)]
    rw [integral_integral_swap ((integrable_const (C ^ 2)).mono' hfm1.aestronglyMeasurable (Eventually.of_forall fun p => by
      simp only [Function.uncurry, Real.norm_eq_abs]; by_cases h : l ≤ meet p.1.1 p.2.1
      · simp only [h, ite_true, abs_mul, sq]; exact mul_le_mul (hb₁ _) (hb₂ _) (abs_nonneg _) hC
      · simp only [h, ite_false, abs_zero]; positivity))]
    have hmeet_sym : ∀ γ₁ γ₂ : Leaf r, meet γ₁ γ₂ = meet γ₂ γ₁ := fun γ₁ γ₂ => by
      simp only [meet]; congr 1; funext j; exact propext eq_comm
    refine integral_congr_ae (Eventually.of_forall fun c₂ => integral_congr_ae (Eventually.of_forall fun c₁ => ?_))
    dsimp only; rw [hmeet_sym c₁.1 c₂.1, mul_comm]
  have hfadd : Measurable fun x => f₁ x + f₂ x := hf₁.add hf₂
  have hfsub : Measurable fun x => f₁ x - f₂ x := hf₁.sub hf₂
  have hpol_lhs : repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        (f₁ (br ω.2 (c 0).1, (c 0).2) + f₂ (br ω.2 (c 0).1, (c 0).2)) *
        (f₁ (br ω.2 (c 1).1, (c 1).2) + f₂ (br ω.2 (c 1).1, (c 1).2)) else 0) -
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        (f₁ (br ω.2 (c 0).1, (c 0).2) - f₂ (br ω.2 (c 0).1, (c 0).2)) *
        (f₁ (br ω.2 (c 1).1, (c 1).2) - f₂ (br ω.2 (c 1).1, (c 1).2)) else 0) =
      4 * repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) := by
    unfold repE
    rw [← integral_sub (hint_ge _ _ hfadd hfadd (fun x => (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x]))
          (fun x => (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x])))
        (hint_ge _ _ hfsub hfsub (fun x => (abs_sub _ _).trans (by linarith [hb₁ x, hb₂ x]))
          (fun x => (abs_sub _ _).trans (by linarith [hb₁ x, hb₂ x])))]
    have hmid : ∀ᵐ ω ∂treeLaw P,
        (∫ c : Fin 2 → Leaf r × S, (if l ≤ meet (c 0).1 (c 1).1 then
          (f₁ (br ω.2 (c 0).1, (c 0).2) + f₂ (br ω.2 (c 0).1, (c 0).2)) *
          (f₁ (br ω.2 (c 1).1, (c 1).2) + f₂ (br ω.2 (c 1).1, (c 1).2)) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) -
        (∫ c : Fin 2 → Leaf r × S, (if l ≤ meet (c 0).1 (c 1).1 then
          (f₁ (br ω.2 (c 0).1, (c 0).2) - f₂ (br ω.2 (c 0).1, (c 0).2)) *
          (f₁ (br ω.2 (c 1).1, (c 1).2) - f₂ (br ω.2 (c 1).1, (c 1).2)) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) =
        2 * (∫ c : Fin 2 → Leaf r × S, (if l ≤ meet (c 0).1 (c 1).1 then
          f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) +
        2 * (∫ c : Fin 2 → Leaf r × S, (if l ≤ meet (c 0).1 (c 1).1 then
          f₂ (br ω.2 (c 0).1, (c 0).2) * f₁ (br ω.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) := by
      filter_upwards [(treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2] with ω hω
      have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hω.1 hω.2.1
      have hI : ∀ (g₁ g₂ : Branch M r × S → ℝ), Measurable g₁ → Measurable g₂ →
          (∀ x, |g₁ x| ≤ 2 * C) → (∀ x, |g₂ x| ≤ 2 * C) →
          Integrable (fun c : Fin 2 → Leaf r × S => if l ≤ meet (c 0).1 (c 1).1 then
            g₁ (br ω.2 (c 0).1, (c 0).2) * g₂ (br ω.2 (c 1).1, (c 1).2) else 0)
            (Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) := fun g₁ g₂ hg₁ hg₂ hb₁' hb₂' => by
        have hm0 := measurable_rep2_integrand (m := ω.2)
          (Φ := fun γ₁ γ₂ x y => if l ≤ meet γ₁ γ₂ then g₁ x * g₂ y else 0) fun γ₁ γ₂ => measurable_ite_prod hg₁ hg₂
        have hpair : Measurable fun c : Fin 2 → Leaf r × S => (c 0, c 1) :=
          (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
        have hm : Measurable fun c : Fin 2 → Leaf r × S => if l ≤ meet (c 0).1 (c 1).1 then
            g₁ (br ω.2 (c 0).1, (c 0).2) * g₂ (br ω.2 (c 1).1, (c 1).2) else 0 := hm0.comp hpair
        exact (integrable_const ((2 * C) ^ 2)).mono' hm.aestronglyMeasurable
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs]; split_ifs
            · rw [abs_mul, sq]; exact mul_le_mul (hb₁' _) (hb₂' _) (abs_nonneg _) (by positivity)
            · simp; positivity)
      rw [← integral_sub (hI _ _ hfadd hfadd (fun x => (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x]))
            (fun x => (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x])))
          (hI _ _ hfsub hfsub (fun x => (abs_sub _ _).trans (by linarith [hb₁ x, hb₂ x]))
            (fun x => (abs_sub _ _).trans (by linarith [hb₁ x, hb₂ x]))),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hI _ _ hf₁ hf₂ (fun x => (hb₁ x).trans (by linarith)) (fun x => (hb₂ x).trans (by linarith))).const_mul 2)
          ((hI _ _ hf₂ hf₁ (fun x => (hb₂ x).trans (by linarith)) (fun x => (hb₁ x).trans (by linarith))).const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun c => by dsimp only; split_ifs <;> ring)
    rw [integral_congr_ae hmid, integral_add
      ((hint_ge _ _ hf₁ hf₂ (fun x => (hb₁ x).trans (by linarith)) (fun x => (hb₂ x).trans (by linarith))).const_mul 2)
      ((hint_ge _ _ hf₂ hf₁ (fun x => (hb₂ x).trans (by linarith)) (fun x => (hb₁ x).trans (by linarith))).const_mul 2),
      integral_const_mul, integral_const_mul]
    have hsym' : (∫ ω, ∫ c : Fin 2 → Leaf r × S, (if l ≤ meet (c 0).1 (c 1).1 then
          f₂ (br ω.2 (c 0).1, (c 0).2) * f₁ (br ω.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) ∂treeLaw P) =
        (∫ ω, ∫ c : Fin 2 → Leaf r × S, (if l ≤ meet (c 0).1 (c 1).1 then
          f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) ∂treeLaw P) :=
      hsym_rep.symm
    rw [hsym']; ring
  have hadd' : repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        (f₁ (br ω.2 (c 0).1, (c 0).2) + f₂ (br ω.2 (c 0).1, (c 0).2)) *
        (f₁ (br ω.2 (c 1).1, (c 1).2) + f₂ (br ω.2 (c 1).1, (c 1).2)) else 0) =
      ∑ j ∈ Finset.Icc l r, splitMass r j * lev P π₀ H j (fun x y => (f₁ x + f₂ x) * (f₁ y + f₂ y)) := hadd
  have hsub' : repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l ≤ meet (c 0).1 (c 1).1 then
        (f₁ (br ω.2 (c 0).1, (c 0).2) - f₂ (br ω.2 (c 0).1, (c 0).2)) *
        (f₁ (br ω.2 (c 1).1, (c 1).2) - f₂ (br ω.2 (c 1).1, (c 1).2)) else 0) =
      ∑ j ∈ Finset.Icc l r, splitMass r j * lev P π₀ H j (fun x y => (f₁ x - f₂ x) * (f₁ y - f₂ y)) := hsub
  have hdiff_rhs : ∑ j ∈ Finset.Icc l r, splitMass r j * lev P π₀ H j (fun x y => (f₁ x + f₂ x) * (f₁ y + f₂ y)) -
      ∑ j ∈ Finset.Icc l r, splitMass r j * lev P π₀ H j (fun x y => (f₁ x - f₂ x) * (f₁ y - f₂ y)) =
      4 * (∑ j ∈ Finset.Icc l r, splitMass r j * lev P π₀ H j (fun x y => f₁ x * f₂ y)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_sub, lev_polarize P π₀ hπ₀ hH hfin (Finset.mem_Icc.1 hj).2 hf₁ hf₂ hC hb₁ hb₂]
    ring

  linarith [hadd', hsub', hpol_lhs, hdiff_rhs]

/-- **Exact-level 2-replica identity on product functions `f₁(x) f₂(y)`**, by differencing `l₀` and `l₀ + 1`. -/
theorem twoRep_eq_prod (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {l₀ : ℕ} (hl₀ : l₀ ≤ r) {f₁ f₂ : Branch M r × S → ℝ} {C : ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hC : 0 ≤ C) (hb₁ : ∀ x, |f₁ x| ≤ C) (hb₂ : ∀ x, |f₂ x| ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) =
      splitMass r l₀ * lev P π₀ H l₀ (fun x y => f₁ x * f₂ y) := by
  by_cases hlr : l₀ = r
  · have h1 := twoRep_ge_prod hr P π₀ hπ₀ hH hfin le_rfl hf₁ hf₂ hC hb₁ hb₂
    have heq_iff : ∀ γ₁ γ₂ : Leaf r, (r ≤ meet γ₁ γ₂) ↔ (meet γ₁ γ₂ = r) := fun γ₁ γ₂ =>
      ⟨fun h => le_antisymm (meet_le γ₁ γ₂) h, fun h => h.ge⟩
    rw [hlr]
    simpa only [heq_iff, Finset.Icc_self, sum_singleton] using h1
  · have hl1 : l₀ + 1 ≤ r := by omega
    have h1 := twoRep_ge_prod hr P π₀ hπ₀ hH hfin hl₀ hf₁ hf₂ hC hb₁ hb₂
    have h2 := twoRep_ge_prod hr P π₀ hπ₀ hH hfin hl1 hf₁ hf₂ hC hb₁ hb₂
    have hI : ∀ l', Integrable (fun ω => ∫ c : Fin 2 → Leaf r × S, (if l' ≤ meet (c 0).1 (c 1).1 then
        f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0)
        ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)) (treeLaw P) := fun l' =>
      integrable_repE2_inner hr P π₀ hπ₀ hH hfin
        (Φ := fun γ₁ γ₂ x y => if l' ≤ meet γ₁ γ₂ then f₁ x * f₂ y else 0)
        (fun γ₁ γ₂ => measurable_ite_prod hf₁ hf₂) (sq_nonneg C)
        (fun γ₁ γ₂ x y => by
          by_cases h : l' ≤ meet γ₁ γ₂
          · simp only [h, ite_true, abs_mul, sq]; exact mul_le_mul (hb₁ x) (hb₂ y) (abs_nonneg _) hC
          · simp only [h, ite_false, abs_zero]; positivity)
    have hsub_lhs : repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l₀ ≤ meet (c 0).1 (c 1).1 then
          f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) -
        repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if l₀ + 1 ≤ meet (c 0).1 (c 1).1 then
          f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) =
        repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
          f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0) := by
      unfold repE
      rw [← integral_sub (hI l₀) (hI (l₀ + 1))]
      refine integral_congr_ae ((treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2.mono fun ω hω => ?_)
      have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hω.1 hω.2.1
      have hIi : ∀ l', Integrable (fun c : Fin 2 → Leaf r × S => if l' ≤ meet (c 0).1 (c 1).1 then
          f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0)
          (Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) := fun l' => by
        have hm0 := measurable_rep2_integrand (m := ω.2)
          (Φ := fun γ₁ γ₂ x y => if l' ≤ meet γ₁ γ₂ then f₁ x * f₂ y else 0) fun γ₁ γ₂ => measurable_ite_prod hf₁ hf₂
        have hpair : Measurable fun c : Fin 2 → Leaf r × S => (c 0, c 1) :=
          (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
        have hm : Measurable fun c : Fin 2 → Leaf r × S => if l' ≤ meet (c 0).1 (c 1).1 then
            f₁ (br ω.2 (c 0).1, (c 0).2) * f₂ (br ω.2 (c 1).1, (c 1).2) else 0 := hm0.comp hpair
        exact (integrable_const (C ^ 2)).mono' hm.aestronglyMeasurable
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs]; by_cases h : l' ≤ meet (c 0).1 (c 1).1
            · simp only [h, ite_true, abs_mul, sq]; exact mul_le_mul (hb₁ _) (hb₂ _) (abs_nonneg _) hC
            · simp only [h, ite_false, abs_zero]; positivity)
      dsimp only
      rw [← integral_sub (hIi l₀) (hIi (l₀ + 1))]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      dsimp only
      by_cases h : meet (c 0).1 (c 1).1 = l₀
      · simp [h]
      · by_cases h' : l₀ ≤ meet (c 0).1 (c 1).1
        · have h'' : l₀ + 1 ≤ meet (c 0).1 (c 1).1 := by omega
          simp [h, h', h'']
        · have h'' : ¬ (l₀ + 1 ≤ meet (c 0).1 (c 1).1) := by omega
          simp [h, h', h'']
    have hsub_rhs : ∑ j ∈ Finset.Icc l₀ r, splitMass r j * lev P π₀ H j (fun x y => f₁ x * f₂ y) -
        ∑ j ∈ Finset.Icc (l₀ + 1) r, splitMass r j * lev P π₀ H j (fun x y => f₁ x * f₂ y) =
        splitMass r l₀ * lev P π₀ H l₀ (fun x y => f₁ x * f₂ y) := by
      rw [show Finset.Icc l₀ r = insert l₀ (Finset.Icc (l₀ + 1) r) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]; ring
    rw [← hsub_lhs, h1, h2, hsub_rhs]

/-- Dominated convergence for `repE 2` at fixed `meet = l₀`. -/
lemma repE2_tendsto_dom (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) (l₀ : ℕ)
    {Fn : ℕ → (Branch M r × S) → (Branch M r × S) → ℝ} {F : (Branch M r × S) → (Branch M r × S) → ℝ} {C : ℝ}
    (hFn : ∀ n, Measurable (Function.uncurry (Fn n))) (hF : Measurable (Function.uncurry F))
    (hC : 0 ≤ C) (hFnb : ∀ n x y, |Fn n x y| ≤ C) (hlim : ∀ x y, Tendsto (fun n => Fn n x y) atTop (𝓝 (F x y))) :
    Tendsto (fun n => repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        Fn n (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0)) atTop
      (𝓝 (repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        F (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0))) := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have : IsProbabilityMeasure (treeLaw P) := by unfold treeLaw; infer_instance
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (integrable_repE2_inner hr P π₀ hπ₀ hH hfin
      (Φ := fun γ₁ γ₂ x y => if meet γ₁ γ₂ = l₀ then Fn n x y else 0)
      (fun γ₁ γ₂ => measurable_ite_fn (hFn n)) hC
      (fun γ₁ γ₂ x y => by
        by_cases h : meet γ₁ γ₂ = l₀
        · simp only [h, ite_true]; exact hFnb n x y
        · simp only [h, ite_false, abs_zero]; exact hC)).aestronglyMeasurable)
    (integrable_const C)
    (fun n => (treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2.mono fun ω hω => by
      have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hω.1 hω.2.1
      rw [Real.norm_eq_abs]
      calc |∫ c : Fin 2 → Leaf r × S, (if meet (c 0).1 (c 1).1 = l₀ then
              Fn n (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω)|
          ≤ ∫ c : Fin 2 → Leaf r × S, |if meet (c 0).1 (c 1).1 = l₀ then
              Fn n (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0| ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin 2 → Leaf r × S, C ∂(Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
              (Eventually.of_forall fun c => by
                dsimp only; by_cases h : meet (c 0).1 (c 1).1 = l₀
                · simp only [h, ite_true]; exact hFnb n _ _
                · simp only [h, ite_false, abs_zero]; exact hC)
        _ = C := by simp)
    ((treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2.mono fun ω hω => by
      have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hω.1 hω.2.1
      refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const C)
        (fun n => Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs]; by_cases h : meet (c 0).1 (c 1).1 = l₀
          · simp only [h, ite_true]; exact hFnb n _ _
          · simp only [h, ite_false, abs_zero]; exact hC)
        (Eventually.of_forall fun c => by
          by_cases h : meet (c 0).1 (c 1).1 = l₀
          · simp only [h, ite_true]; exact hlim _ _
          · simp [h])
      have hm0 := measurable_rep2_integrand (m := ω.2)
        (Φ := fun γ₁ γ₂ x y => if meet γ₁ γ₂ = l₀ then Fn n x y else 0) fun γ₁ γ₂ => measurable_ite_fn (hFn n)
      have hpair : Measurable fun c : Fin 2 → Leaf r × S => (c 0, c 1) :=
        (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
      have hm : Measurable fun c : Fin 2 → Leaf r × S => if meet (c 0).1 (c 1).1 = l₀ then
          Fn n (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0 := hm0.comp hpair
      exact hm.aestronglyMeasurable)

/-- Dominated convergence for `lev l₀`. -/
lemma lev_tendsto_dom (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) {l₀ : ℕ} (hl₀ : l₀ ≤ r)
    {Fn : ℕ → (Branch M r × S) → (Branch M r × S) → ℝ} {F : (Branch M r × S) → (Branch M r × S) → ℝ} {C : ℝ}
    (hFn : ∀ n, Measurable (Function.uncurry (Fn n))) (hF : Measurable (Function.uncurry F))
    (hC : 0 ≤ C) (hFnb : ∀ n x y, |Fn n x y| ≤ C) (hlim : ∀ x y, Tendsto (fun n => Fn n x y) atTop (𝓝 (F x y))) :
    Tendsto (fun n => lev P π₀ H l₀ (Fn n)) atTop (𝓝 (lev P π₀ H l₀ F)) := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hL := measurable_lfE π₀ hH
  have hWdef : ∀ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i ω') = Wprod P (lfE π₀ H) l₀ r ω' := fun _ => rfl
  have hcp_dom : ∀ᵐ ω ∂brLaw P r,
      (∀ n, |condPair P π₀ H l₀ (Fn n) ω| ≤ C) ∧
      Tendsto (fun n => condPair P π₀ H l₀ (Fn n) ω) atTop (𝓝 (condPair P π₀ H l₀ F ω)) := by
    filter_upwards [Wprod_spl_int_one P π₀ hH hfin hl₀] with ω ⟨hWint, hW1⟩
    have hspl_ω : Measurable fun ω' => spl ω ω' l₀ :=
      (spl_mp_gen P l₀).measurable.comp (measurable_const.prodMk measurable_id)
    have hpair_ω : Measurable fun p : Branch M r × S => (p, ω) := measurable_id.prodMk measurable_const
    have hcB_b : ∀ x n, |condB P π₀ H l₀ (Fn n x) ω| ≤ C := fun x n =>
      abs_condB_le P π₀ hH hWint hW1
        ((hFn n).comp (f := fun p : Branch M r × S => (x, p)) (measurable_const.prodMk measurable_id)) hC (fun y => hFnb n x y)
    have hcB_lim : ∀ x, Tendsto (fun n => condB P π₀ H l₀ (Fn n x) ω) atTop (𝓝 (condB P π₀ H l₀ (F x) ω)) := fun x => by
      have heq_n : ∀ n, condB P π₀ H l₀ (Fn n x) ω =
          ∫ ω', Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, Fn n x (spl ω ω' l₀, s) ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r :=
        fun n => by unfold condB; congr 1
      have heq_lim : condB P π₀ H l₀ (F x) ω =
          ∫ ω', Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, F x (spl ω ω' l₀, s) ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r := by
        unfold condB; congr 1
      simp_rw [heq_n, heq_lim]
      refine tendsto_integral_of_dominated_convergence (fun ω' => C * Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀))
        (fun n => by
          have hfn : Measurable fun p : Branch M r × S => Fn n x p :=
            (hFn n).comp (f := fun p : Branch M r × S => (x, p)) (measurable_const.prodMk measurable_id)
          have hlf0 := measurable_leaf_avg π₀ hH (g := fun p : Branch M r × S => Fn n x p) hfn
          have hlf := measurable_comp_app hlf0 hspl_ω
          exact (measurable_mul_app (measurable_Wprod_spl P hL l₀ ω) hlf).aestronglyMeasurable)
        (hWint.const_mul C)
        (fun n => Eventually.of_forall fun ω' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
          have hHm : Measurable fun s : S => H (spl ω ω' l₀) s :=
            hH.comp (f := fun s : S => (spl ω ω' l₀, s)) (measurable_const.prodMk measurable_id)
          have hgm : Measurable fun s : S => Fn n x (spl ω ω' l₀, s) :=
            (hFn n).comp (f := fun s : S => (x, (spl ω ω' l₀, s))) (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          exact mul_le_mul_of_nonneg_left
            (abs_leaf_avg_le π₀ (h := fun s => H (spl ω ω' l₀) s) (g := fun s => Fn n x (spl ω ω' l₀, s))
              hHm hgm hC (fun s => hFnb n x _)) (Wprod_nonneg _ _ _ _ _))
        (Eventually.of_forall fun ω' =>
          ((leaf_tendsto_dom π₀ hπ₀ H (spl ω ω' l₀)
            (gn := fun n s => Fn n x (spl ω ω' l₀, s)) (g := fun s => F x (spl ω ω' l₀, s))
            (fun n => (hFn n).comp (f := fun s : S => (x, (spl ω ω' l₀, s))) (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
            hC (fun n s => hFnb n x _) (fun s => hlim x _)).2).const_mul _)
    have hcbm := fun n => measurable_comp_app (measurable_condB_param P π₀ hH l₀ (hFn n)) hpair_ω
    have hgm0 := fun n => measurable_leaf_avg π₀ hH (g := fun p : Branch M r × S => condB P π₀ H l₀ (Fn n p) ω) (hcbm n)
    have hgm := fun n => measurable_comp_app (hgm0 n) hspl_ω
    refine ⟨fun n => abs_condB_le P π₀ hH hWint hW1 (hcbm n) hC (fun x => hcB_b x n), ?_⟩
    have heq_n : ∀ n, condPair P π₀ H l₀ (Fn n) ω =
        ∫ ω', Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) *
          ∫ s, condB P π₀ H l₀ (Fn n (spl ω ω' l₀, s)) ω ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r :=
      fun n => by unfold condPair condB; congr 1
    have heq_lim : condPair P π₀ H l₀ F ω =
        ∫ ω', Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) *
          ∫ s, condB P π₀ H l₀ (F (spl ω ω' l₀, s)) ω ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r := by
      unfold condPair condB; congr 1
    simp_rw [heq_n, heq_lim]
    refine tendsto_integral_of_dominated_convergence (fun ω' => C * Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀))
      (fun n => (measurable_mul_app (measurable_Wprod_spl P hL l₀ ω) (hgm n)).aestronglyMeasurable)
      (hWint.const_mul C)
      (fun n => Eventually.of_forall fun ω' => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
        have hHm : Measurable fun s : S => H (spl ω ω' l₀) s :=
          hH.comp (f := fun s : S => (spl ω ω' l₀, s)) (measurable_const.prodMk measurable_id)
        have hgm' : Measurable fun s : S => condB P π₀ H l₀ (Fn n (spl ω ω' l₀, s)) ω :=
          (hcbm n).comp (f := fun s : S => (spl ω ω' l₀, s)) (measurable_const.prodMk measurable_id)
        exact mul_le_mul_of_nonneg_left
          (abs_leaf_avg_le π₀ (h := fun s => H (spl ω ω' l₀) s) (g := fun s => condB P π₀ H l₀ (Fn n (spl ω ω' l₀, s)) ω)
            hHm hgm' hC (fun s => hcB_b _ n)) (Wprod_nonneg _ _ _ _ _))
      (Eventually.of_forall fun ω' =>
        ((leaf_tendsto_dom π₀ hπ₀ H (spl ω ω' l₀)
          (gn := fun n s => condB P π₀ H l₀ (Fn n (spl ω ω' l₀, s)) ω)
          (g := fun s => condB P π₀ H l₀ (F (spl ω ω' l₀, s)) ω)
          (fun n => (hcbm n).comp (f := fun s : S => (spl ω ω' l₀, s)) (measurable_const.prodMk measurable_id))
          hC (fun n s => hcB_b _ n) (fun s => hcB_lim _)).2).const_mul _)
  refine tendsto_integral_of_dominated_convergence (fun ω => C * Wprod P (lfE π₀ H) 0 r ω)
    (fun n => by
      have hm : Measurable fun ω => (∏ i ∈ Finset.Icc 1 r, Wt P (lfE π₀ H) i ω) * condPair P π₀ H l₀ (Fn n) ω := by
        simp_rw [← Wprod_zero_r]
        exact measurable_mul_app (measurable_Wprod P hL 0 r) (measurable_condPair P π₀ hH l₀ (hFn n))
      exact hm.aestronglyMeasurable)
    ((integrable_Wprod P π₀ hH hfin (Nat.zero_le r) le_rfl).1.const_mul C)
    (fun n => hcp_dom.mono fun ω hω => by
      rw [← Wprod_zero_r, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hω.1 n) (Wprod_nonneg _ _ _ _ _))
    (hcp_dom.mono fun ω hω => hω.2.const_mul _)

/-- Additivity of `repE 2` at fixed `meet = l₀`. -/
private lemma repE2_add (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) (l₀ : ℕ)
    {F G : (Branch M r × S) → (Branch M r × S) → ℝ} {C : ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hFb : ∀ x y, |F x y| ≤ C) (hGb : ∀ x y, |G x y| ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        F (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) + G (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) =
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        F (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) +
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        G (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) := by
  have hIF := integrable_repE2_inner hr P π₀ hπ₀ hH hfin
    (Φ := fun γ₁ γ₂ x y => if meet γ₁ γ₂ = l₀ then F x y else 0)
    (fun γ₁ γ₂ => measurable_ite_fn hF) hC
    (fun γ₁ γ₂ x y => by
      by_cases h : meet γ₁ γ₂ = l₀
      · simp only [h, ite_true]; exact hFb x y
      · simp only [h, ite_false, abs_zero]; exact hC)
  have hIG := integrable_repE2_inner hr P π₀ hπ₀ hH hfin
    (Φ := fun γ₁ γ₂ x y => if meet γ₁ γ₂ = l₀ then G x y else 0)
    (fun γ₁ γ₂ => measurable_ite_fn hG) hC
    (fun γ₁ γ₂ x y => by
      by_cases h : meet γ₁ γ₂ = l₀
      · simp only [h, ite_true]; exact hGb x y
      · simp only [h, ite_false, abs_zero]; exact hC)
  unfold repE
  rw [← integral_add hIF hIG]
  refine integral_congr_ae ((treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2.mono fun ω hω => ?_)
  have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hω.1 hω.2.1
  have hI : ∀ (K : (Branch M r × S) → (Branch M r × S) → ℝ), Measurable (Function.uncurry K) →
      (∀ x y, |K x y| ≤ C) →
      Integrable (fun c : Fin 2 → Leaf r × S => if meet (c 0).1 (c 1).1 = l₀ then
        K (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0)
        (Measure.pi fun _ : Fin 2 => gibbsT π₀ H ω) := fun K hK hKb => by
    have hm0 := measurable_rep2_integrand (m := ω.2)
      (Φ := fun γ₁ γ₂ x y => if meet γ₁ γ₂ = l₀ then K x y else 0) fun γ₁ γ₂ => measurable_ite_fn hK
    have hpair : Measurable fun c : Fin 2 → Leaf r × S => (c 0, c 1) :=
      (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
    have hm : Measurable fun c : Fin 2 → Leaf r × S => if meet (c 0).1 (c 1).1 = l₀ then
        K (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0 := hm0.comp hpair
    exact (integrable_const C).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs]; by_cases h : meet (c 0).1 (c 1).1 = l₀
        · simp only [h, ite_true]; exact hKb _ _
        · simp only [h, ite_false, abs_zero]; exact hC)
  dsimp only
  rw [← integral_add (hI F hF hFb) (hI G hG hGb)]
  refine integral_congr_ae (Eventually.of_forall fun c => by dsimp only; split_ifs <;> ring)

/-- Additivity of `lev l₀`. -/
private lemma lev_add (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) {l₀ : ℕ} (hl₀ : l₀ ≤ r)
    {F G : (Branch M r × S) → (Branch M r × S) → ℝ} {C : ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hC : 0 ≤ C) (hFb : ∀ x y, |F x y| ≤ C) (hGb : ∀ x y, |G x y| ≤ C) :
    lev P π₀ H l₀ (fun x y => F x y + G x y) = lev P π₀ H l₀ F + lev P π₀ H l₀ G := by
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have hL := measurable_lfE π₀ hH
  have hcp_ae : ∀ᵐ ω ∂brLaw P r,
      condPair P π₀ H l₀ (fun x y => F x y + G x y) ω = condPair P π₀ H l₀ F ω + condPair P π₀ H l₀ G ω ∧
      |condPair P π₀ H l₀ F ω| ≤ C ∧ |condPair P π₀ H l₀ G ω| ≤ C := by
    filter_upwards [Wprod_spl_int_one P π₀ hH hfin hl₀] with ω ⟨hWint, hW1⟩
    have hcB_b : ∀ (K : (Branch M r × S) → (Branch M r × S) → ℝ), Measurable (Function.uncurry K) →
        (∀ x y, |K x y| ≤ C) → ∀ x, |condB P π₀ H l₀ (K x) ω| ≤ C := fun K hK hKb x =>
      abs_condB_le P π₀ hH hWint hW1 (hK.comp (f := fun p : Branch M r × S => (x, p)) (measurable_const.prodMk measurable_id)) hC (hKb x)
    have hcB_i : ∀ (K : (Branch M r × S) → (Branch M r × S) → ℝ), Measurable (Function.uncurry K) →
        (∀ x y, |K x y| ≤ C) → ∀ x,
        Integrable (fun ω' => Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, K x (spl ω ω' l₀, s) ∂π₀.tilted (H (spl ω ω' l₀))) (brLaw P r) :=
      fun K hK hKb x => (hWint.const_mul C).mono'
        ((measurable_Wprod_spl P hL l₀ ω).mul
          ((measurable_leaf_avg π₀ hH (hK.comp (f := fun p : Branch M r × S => (x, p)) (measurable_const.prodMk measurable_id))).comp
            ((spl_mp_gen P l₀).measurable.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (Eventually.of_forall fun ω' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
          exact mul_le_mul_of_nonneg_left
            (abs_leaf_avg_le π₀ (hH.comp (f := fun s : S => (spl ω ω' l₀, s)) (measurable_const.prodMk measurable_id))
              (hK.comp (f := fun s : S => (x, (spl ω ω' l₀, s))) (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              hC (fun s => hKb x _))
            (Wprod_nonneg _ _ _ _ _))
    have hcB_add : ∀ x, condB P π₀ H l₀ (fun y => F x y + G x y) ω = condB P π₀ H l₀ (F x) ω + condB P π₀ H l₀ (G x) ω := fun x => by
      unfold condB
      have h1 : ∀ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω' l₀)) *
            ∫ s, (F x (spl ω ω' l₀, s) + G x (spl ω ω' l₀, s)) ∂π₀.tilted (H (spl ω ω' l₀)) =
          Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, F x (spl ω ω' l₀, s) ∂π₀.tilted (H (spl ω ω' l₀)) +
          Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, G x (spl ω ω' l₀, s) ∂π₀.tilted (H (spl ω ω' l₀)) := fun ω' => by
        have hadd := leaf_add π₀ hπ₀ H (spl ω ω' l₀)
          (g₁ := fun s => F x (spl ω ω' l₀, s)) (g₂ := fun s => G x (spl ω ω' l₀, s))
          (hF.comp (f := fun s : S => (x, (spl ω ω' l₀, s))) (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (hG.comp (f := fun s : S => (x, (spl ω ω' l₀, s))) (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (fun s => hFb x _) (fun s => hGb x _)
        rw [hadd, mul_add]; rfl
      simp_rw [h1]
      exact integral_add (hcB_i F hF hFb x) (hcB_i G hG hGb x)
    have hspl_ω : Measurable fun ω' => spl ω ω' l₀ :=
      (spl_mp_gen P l₀).measurable.comp (measurable_const.prodMk measurable_id)
    have hpair_ω : Measurable fun p : Branch M r × S => (p, ω) := measurable_id.prodMk measurable_const
    have hcp_i : ∀ (K : (Branch M r × S) → (Branch M r × S) → ℝ), Measurable (Function.uncurry K) →
        (∀ x y, |K x y| ≤ C) →
        Integrable (fun ω' => Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) *
          ∫ s, condB P π₀ H l₀ (K (spl ω ω' l₀, s)) ω ∂π₀.tilted (H (spl ω ω' l₀))) (brLaw P r) := fun K hK hKb => by
      have hcbm := measurable_comp_app (measurable_condB_param P π₀ hH l₀ hK) hpair_ω
      have hlf0 := measurable_leaf_avg π₀ hH (g := fun p : Branch M r × S => condB P π₀ H l₀ (K p) ω) hcbm
      have hlf := measurable_comp_app hlf0 hspl_ω
      exact (hWint.const_mul C).mono' (measurable_mul_app (measurable_Wprod_spl P hL l₀ ω) hlf).aestronglyMeasurable
        (Eventually.of_forall fun ω' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
          have hHm : Measurable fun s : S => H (spl ω ω' l₀) s :=
            hH.comp (f := fun s : S => (spl ω ω' l₀, s)) (measurable_const.prodMk measurable_id)
          have hgm := measurable_comp_app hcbm ((measurable_const (a := spl ω ω' l₀)).prodMk measurable_id)
          exact mul_le_mul_of_nonneg_left
            (abs_leaf_avg_le π₀ (h := fun s => H (spl ω ω' l₀) s) (g := fun s => condB P π₀ H l₀ (K (spl ω ω' l₀, s)) ω)
              hHm hgm hC (fun s => hcB_b K hK hKb _))
            (Wprod_nonneg _ _ _ _ _))
    have hcbmF := measurable_comp_app (measurable_condB_param P π₀ hH l₀ hF) hpair_ω
    have hcbmG := measurable_comp_app (measurable_condB_param P π₀ hH l₀ hG) hpair_ω
    refine ⟨?_,
      abs_condB_le P π₀ hH hWint hW1 hcbmF hC (hcB_b F hF hFb),
      abs_condB_le P π₀ hH hWint hW1 hcbmG hC (hcB_b G hG hGb)⟩
    have h1 : ∀ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω' l₀)) *
          ∫ s, condB P π₀ H l₀ (fun y => F (spl ω ω' l₀, s) y + G (spl ω ω' l₀, s) y) ω ∂π₀.tilted (H (spl ω ω' l₀)) =
        Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, condB P π₀ H l₀ (F (spl ω ω' l₀, s)) ω ∂π₀.tilted (H (spl ω ω' l₀)) +
        Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, condB P π₀ H l₀ (G (spl ω ω' l₀, s)) ω ∂π₀.tilted (H (spl ω ω' l₀)) := fun ω' => by
      simp_rw [hcB_add]
      have hgF := measurable_comp_app hcbmF ((measurable_const (a := spl ω ω' l₀)).prodMk measurable_id)
      have hgG := measurable_comp_app hcbmG ((measurable_const (a := spl ω ω' l₀)).prodMk measurable_id)
      have hadd := leaf_add π₀ hπ₀ H (spl ω ω' l₀)
        (g₁ := fun s => condB P π₀ H l₀ (F (spl ω ω' l₀, s)) ω)
        (g₂ := fun s => condB P π₀ H l₀ (G (spl ω ω' l₀, s)) ω)
        hgF hgG
        (fun s => hcB_b F hF hFb _) (fun s => hcB_b G hG hGb _)
      rw [hadd, mul_add]; rfl
    change ∫ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω' l₀)) *
        ∫ s, condB P π₀ H l₀ (fun y => F (spl ω ω' l₀, s) y + G (spl ω ω' l₀, s) y) ω ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r =
      (∫ ω', Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, condB P π₀ H l₀ (F (spl ω ω' l₀, s)) ω ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r) +
      ∫ ω', Wprod P (lfE π₀ H) l₀ r (spl ω ω' l₀) * ∫ s, condB P π₀ H l₀ (G (spl ω ω' l₀, s)) ω ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r
    simp_rw [h1]
    exact integral_add (hcp_i F hF hFb) (hcp_i G hG hGb)
  have hlev_i : ∀ (K : (Branch M r × S) → (Branch M r × S) → ℝ), Measurable (Function.uncurry K) →
      (∀ᵐ ω ∂brLaw P r, |condPair P π₀ H l₀ K ω| ≤ C) →
      Integrable (fun ω => (∏ i ∈ Finset.Icc 1 r, Wt P (lfE π₀ H) i ω) * condPair P π₀ H l₀ K ω) (brLaw P r) := fun K hK hKb => by
    have hm : Measurable fun ω => (∏ i ∈ Finset.Icc 1 r, Wt P (lfE π₀ H) i ω) * condPair P π₀ H l₀ K ω := by
      simp_rw [← Wprod_zero_r]
      exact measurable_mul_app (measurable_Wprod P hL 0 r) (measurable_condPair P π₀ hH l₀ hK)
    exact ((integrable_Wprod P π₀ hH hfin (Nat.zero_le r) le_rfl).1.const_mul C).mono' hm.aestronglyMeasurable
      (hKb.mono fun ω hω => by
        rw [← Wprod_zero_r, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wprod_nonneg _ _ _ _ _), mul_comm C]
        exact mul_le_mul_of_nonneg_left hω (Wprod_nonneg _ _ _ _ _))
  unfold lev
  rw [← integral_add (hlev_i F hF (hcp_ae.mono fun _ h => h.2.1)) (hlev_i G hG (hcp_ae.mono fun _ h => h.2.2))]
  refine integral_congr_ae (hcp_ae.mono fun ω hω => by dsimp only; rw [hω.1, mul_add])

/-- Scaling of `repE 2` and `lev l₀`. -/
private lemma repE2_lev_smul (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (l₀ : ℕ)
    (a : ℝ) (G : (Branch M r × S) → (Branch M r × S) → ℝ) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        a * G (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) =
      a * repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        G (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) ∧
    splitMass r l₀ * lev P π₀ H l₀ (fun x y => a * G x y) = a * (splitMass r l₀ * lev P π₀ H l₀ G) := by
  constructor
  · simp only [repE]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun c => by dsimp only; split_ifs <;> ring)
  · simp only [lev, condPair, condB]
    have h1 : ∀ (ω : Branch M r) (x : Branch M r × S),
        (∫ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω' l₀)) *
          ∫ s, a * G x (spl ω ω' l₀, s) ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r) =
        a * ∫ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω' l₀)) *
          ∫ s, G x (spl ω ω' l₀, s) ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r := fun ω x => by
      simp_rw [integral_const_mul, ← mul_assoc, mul_comm _ a, mul_assoc, integral_const_mul]
    have h2 : ∀ ω : Branch M r,
        (∫ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω' l₀)) *
          ∫ s, (∫ ω'', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω'' l₀)) *
            ∫ s', a * G (spl ω ω' l₀, s) (spl ω ω'' l₀, s') ∂π₀.tilted (H (spl ω ω'' l₀)) ∂brLaw P r)
            ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r) =
        a * ∫ ω', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω' l₀)) *
          ∫ s, (∫ ω'', (∏ i ∈ Finset.Ioc l₀ r, Wt P (lfE π₀ H) i (spl ω ω'' l₀)) *
            ∫ s', G (spl ω ω' l₀, s) (spl ω ω'' l₀, s') ∂π₀.tilted (H (spl ω ω'' l₀)) ∂brLaw P r)
            ∂π₀.tilted (H (spl ω ω' l₀)) ∂brLaw P r := fun ω => by
      simp_rw [h1, integral_const_mul, ← mul_assoc, mul_comm _ a, mul_assoc, integral_const_mul]
    simp_rw [h2, ← mul_assoc, mul_comm _ a, mul_assoc, integral_const_mul]
    ring

/-- Indicator agreement at fixed `meet = l₀`, by Dynkin's π–λ theorem. -/
private lemma twoRep_eq_indicator (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) {l₀ : ℕ} (hl₀ : l₀ ≤ r)
    (E : Set ((Branch M r × S) × (Branch M r × S))) (hE : MeasurableSet E) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        E.indicator (fun _ => (1 : ℝ)) ((br ω.2 (c 0).1, (c 0).2), (br ω.2 (c 1).1, (c 1).2)) else 0) =
      splitMass r l₀ * lev P π₀ H l₀ (fun x y => E.indicator (fun _ => (1 : ℝ)) (x, y)) := by
  have hzero : repE (treeLaw P) (gibbsT π₀ H) 2 (fun _ _ => (0 : ℝ)) = 0 ∧
      splitMass r l₀ * lev P π₀ H l₀ (fun _ _ => (0 : ℝ)) = 0 := by
    have h := repE2_lev_smul P π₀ H l₀ 0 (fun _ _ => (1 : ℝ))
    exact ⟨by simpa using h.1, by simpa using h.2⟩
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    (C := fun E _ =>
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
          E.indicator (fun _ => (1 : ℝ)) ((br ω.2 (c 0).1, (c 0).2), (br ω.2 (c 1).1, (c 1).2)) else 0) =
        splitMass r l₀ * lev P π₀ H l₀ (fun x y => E.indicator (fun _ => (1 : ℝ)) (x, y))) ?_ ?_ ?_ ?_ E hE
  · simp only [Set.indicator_empty, ite_self, hzero.1, hzero.2]
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hEq : ∀ x y, (A ×ˢ B).indicator (fun _ => (1 : ℝ)) (x, y) =
        A.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) y := fun x y => by
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
    simp_rw [hEq]
    exact twoRep_eq_prod hr P π₀ hπ₀ hH hfin hl₀ (measurable_const.indicator hA) (measurable_const.indicator hB)
      zero_le_one (fun x => by by_cases hx : x ∈ A <;> simp [hx]) (fun y => by by_cases hy : y ∈ B <;> simp [hy])
  · intro A hA ihA
    have huniv := twoRep_eq_prod hr P π₀ hπ₀ hH hfin hl₀ (f₁ := fun _ => (1 : ℝ)) (f₂ := fun _ => (1 : ℝ))
      measurable_const measurable_const zero_le_one (fun _ => by simp) (fun _ => by simp)
    simp only [mul_one] at huniv
    have hcomp : ∀ x y, Aᶜ.indicator (fun _ => (1 : ℝ)) (x, y) + A.indicator (fun _ => (1 : ℝ)) (x, y) = 1 := fun x y => by
      by_cases h : (x, y) ∈ A <;> simp [h]
    have h1 := repE2_add hr P π₀ hπ₀ hH hfin l₀
      (F := fun x y => Aᶜ.indicator (fun _ => (1 : ℝ)) (x, y)) (G := fun x y => A.indicator (fun _ => (1 : ℝ)) (x, y))
      (measurable_const.indicator hA.compl) (measurable_const.indicator hA) zero_le_one
      (fun x y => by by_cases h : (x, y) ∈ Aᶜ <;> simp [h]) (fun x y => by by_cases h : (x, y) ∈ A <;> simp [h])
    have h2 := lev_add P π₀ hπ₀ hH hfin hl₀
      (F := fun x y => Aᶜ.indicator (fun _ => (1 : ℝ)) (x, y)) (G := fun x y => A.indicator (fun _ => (1 : ℝ)) (x, y))
      (measurable_const.indicator hA.compl) (measurable_const.indicator hA) zero_le_one
      (fun x y => by by_cases h : (x, y) ∈ Aᶜ <;> simp [h]) (fun x y => by by_cases h : (x, y) ∈ A <;> simp [h])
    simp_rw [hcomp] at h1 h2
    linarith [congrArg (splitMass r l₀ * ·) h2]
  · intro f hdisj hfm ihf
    set Sn : ℕ → (Branch M r × S) → (Branch M r × S) → ℝ := fun n x y =>
      ∑ i ∈ range n, (f i).indicator (fun _ => (1 : ℝ)) (x, y)
    have hSn_m : ∀ n, Measurable (Function.uncurry (Sn n)) := fun n =>
      Finset.measurable_sum _ fun i _ => measurable_const.indicator (hfm i)
    have hSn_b : ∀ n x y, |Sn n x y| ≤ 1 := fun n x y => by
      have h0 : 0 ≤ Sn n x y := Finset.sum_nonneg fun i _ => by by_cases h : (x, y) ∈ f i <;> simp [h]
      rw [abs_of_nonneg h0]
      by_cases hex : ∃ i ∈ range n, (x, y) ∈ f i
      · obtain ⟨i₀, hi₀, hmem⟩ := hex
        have hsum : Sn n x y = (f i₀).indicator (fun _ => (1 : ℝ)) (x, y) := by
          refine Finset.sum_eq_single i₀ (fun j _ hji => ?_) (fun hnot => absurd hi₀ hnot)
          have hnotm : (x, y) ∉ f j := fun hj => Set.disjoint_left.1 (hdisj hji) hj hmem
          simp [hnotm]
        simp [hsum, hmem]
      · push Not at hex
        have hsum : Sn n x y = 0 := Finset.sum_eq_zero fun j hj => by simp [hex j hj]
        linarith
    have hSn_eq : ∀ n,
        repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
            Sn n (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) =
          splitMass r l₀ * lev P π₀ H l₀ (Sn n) := fun n => by
      induction n with
      | zero => simp [Sn, hzero.1, hzero.2]
      | succ n ihn =>
        have hsp' : Sn (n + 1) = fun x y => Sn n x y + (f n).indicator (fun _ => (1 : ℝ)) (x, y) :=
          funext fun x => funext fun y => Finset.sum_range_succ _ n
        have hfn_m : Measurable (Function.uncurry fun x y => (f n).indicator (fun _ => (1 : ℝ)) (x, y)) :=
          measurable_const.indicator (hfm n)
        have hfn_b : ∀ x y, |(f n).indicator (fun _ => (1 : ℝ)) (x, y)| ≤ 1 := fun x y => by
          by_cases hm : (x, y) ∈ f n <;> simp [hm]
        rw [hsp', repE2_add hr P π₀ hπ₀ hH hfin l₀ (F := Sn n) (G := fun x y => (f n).indicator (fun _ => (1 : ℝ)) (x, y))
            (hSn_m n) hfn_m zero_le_one (hSn_b n) hfn_b,
          lev_add P π₀ hπ₀ hH hfin hl₀ (F := Sn n) (G := fun x y => (f n).indicator (fun _ => (1 : ℝ)) (x, y))
            (hSn_m n) hfn_m zero_le_one (hSn_b n) hfn_b, mul_add, ihn, ihf n]
    have hSn_lim : ∀ x y, Tendsto (fun n => Sn n x y) atTop (𝓝 ((⋃ i, f i).indicator (fun _ => (1 : ℝ)) (x, y))) := by
      intro x y
      by_cases hmem : (x, y) ∈ ⋃ i, f i
      · rw [Set.indicator_of_mem hmem]
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hmem
        refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) fun n hn => ?_
        have hsum : Sn n x y = (f i₀).indicator (fun _ => (1 : ℝ)) (x, y) := by
          refine Finset.sum_eq_single i₀ (fun j _ hji => ?_) (fun hnot => absurd (Finset.mem_range.2 (by omega)) hnot)
          have hnotm : (x, y) ∉ f j := fun hj => Set.disjoint_left.1 (hdisj hji) hj hi₀
          simp [hnotm]
        simp [hsum, hi₀]
      · rw [Set.indicator_of_notMem hmem]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun hj => hmem (Set.mem_iUnion.2 ⟨j, hj⟩)) _
    have hUm : Measurable (Function.uncurry fun x y => (⋃ i, f i).indicator (fun _ => (1 : ℝ)) (x, y)) :=
      measurable_const.indicator (MeasurableSet.iUnion hfm)
    have hL1t := repE2_tendsto_dom hr P π₀ hπ₀ hH hfin l₀ hSn_m hUm zero_le_one hSn_b hSn_lim
    have hL2t := (lev_tendsto_dom P π₀ hπ₀ hH hfin hl₀ hSn_m hUm zero_le_one hSn_b hSn_lim).const_mul (splitMass r l₀)
    exact tendsto_nhds_unique hL1t (hL2t.congr fun n => (hSn_eq n).symm)

/-- Nonnegative bounded measurable agreement at fixed `meet = l₀`, via dyadic simple functions. -/
private lemma twoRep_eq_nonneg (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) {l₀ : ℕ} (hl₀ : l₀ ≤ r)
    (G : (Branch M r × S) → (Branch M r × S) → ℝ) {C : ℝ}
    (hG : Measurable (Function.uncurry G)) (hC : 0 ≤ C) (hG0 : ∀ x y, 0 ≤ G x y) (hGC : ∀ x y, G x y ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        G (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) =
      splitMass r l₀ * lev P π₀ H l₀ G := by
  set N : ℕ := Nat.ceil C + 1
  set E : ℕ → ℕ → Set ((Branch M r × S) × (Branch M r × S)) := fun n j =>
    {p | ((j : ℝ) + 1) / 2 ^ n ≤ G p.1 p.2}
  have hEm : ∀ n j, MeasurableSet (E n j) := fun n j => measurableSet_le measurable_const hG
  set Gn : ℕ → (Branch M r × S) → (Branch M r × S) → ℝ := fun n x y =>
    ∑ j ∈ range (N * 2 ^ n), ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y)
  have hGn_m : ∀ n, Measurable (Function.uncurry (Gn n)) := fun n =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_const.indicator (hEm n j))
  have hGn_val : ∀ n x y, Gn n x y = (Nat.floor (G x y * 2 ^ n) : ℝ) / 2 ^ n := by
    intro n x y
    set k : ℕ := Nat.floor (G x y * 2 ^ n)
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    have hklt : k < N * 2 ^ n := by
      have h1 : (k : ℝ) ≤ G x y * 2 ^ n := Nat.floor_le (mul_nonneg (hG0 x y) h2pos.le)
      have h2 : G x y * 2 ^ n ≤ C * 2 ^ n := mul_le_mul_of_nonneg_right (hGC x y) h2pos.le
      have h3 : C * 2 ^ n < (N : ℝ) * 2 ^ n := by
        have : C < N := by have := Nat.le_ceil C; simp only [N]; push_cast; linarith
        exact mul_lt_mul_of_pos_right this h2pos
      exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ) * 2 ^ n)
    have hiff : ∀ j : ℕ, ((j : ℝ) + 1) / 2 ^ n ≤ G x y ↔ j < k := fun j => by
      rw [div_le_iff₀ h2pos]
      constructor
      · intro h; have : j + 1 ≤ k := Nat.le_floor (by push_cast; exact h); omega
      · intro h
        have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
        have hfl := Nat.floor_le (mul_nonneg (hG0 x y) h2pos.le)
        push_cast at this; linarith
    have hsum : Gn n x y = ∑ j ∈ range k, ((1 : ℝ) / 2 ^ n) := by
      simp only [Gn]
      rw [← Finset.sum_subset (Finset.range_mono hklt.le) (fun j hj hnot => by
        rw [Finset.mem_range] at hj hnot
        have hnf : (x, y) ∉ E n j := fun hm => hnot ((hiff j).1 hm)
        rw [Set.indicator_of_notMem hnf, mul_zero])]
      refine Finset.sum_congr rfl fun j hj => by
        have hf' : (x, y) ∈ E n j := (hiff j).2 (Finset.mem_range.1 hj)
        rw [Set.indicator_of_mem hf', mul_one]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hGn_b : ∀ n x y, |Gn n x y| ≤ C := fun n x y => by
    rw [hGn_val]
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) h2pos.le), div_le_iff₀ h2pos]
    exact (Nat.floor_le (mul_nonneg (hG0 x y) h2pos.le)).trans (mul_le_mul_of_nonneg_right (hGC x y) h2pos.le)
  have hGn_lim : ∀ x y, Tendsto (fun n => Gn n x y) atTop (𝓝 (G x y)) := fun x y => by
    simp_rw [hGn_val]
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun n => (1 : ℝ) / 2 ^ n) ?_ ?_)
    · refine Eventually.of_forall fun n => ?_
      have h2pos : (0 : ℝ) < 2 ^ n := by positivity
      have h1 : (Nat.floor (G x y * 2 ^ n) : ℝ) ≤ G x y * 2 ^ n := Nat.floor_le (mul_nonneg (hG0 x y) h2pos.le)
      have h2 : G x y * 2 ^ n < (Nat.floor (G x y * 2 ^ n) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [le_sub_iff_add_le, show -((1 : ℝ) / 2 ^ n) + G x y = (G x y * 2 ^ n - 1) / 2 ^ n by
            field_simp [h2pos.ne']; ring,
          div_le_div_iff_of_pos_right h2pos]; linarith
      · rw [sub_le_iff_le_add, show (1 : ℝ) / 2 ^ n + G x y = (1 + G x y * 2 ^ n) / 2 ^ n by
            field_simp [h2pos.ne'],
          div_le_div_iff_of_pos_right h2pos]; linarith
    · simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hzero : repE (treeLaw P) (gibbsT π₀ H) 2 (fun _ _ => (0 : ℝ)) = 0 ∧
      splitMass r l₀ * lev P π₀ H l₀ (fun _ _ => (0 : ℝ)) = 0 := by
    have h := repE2_lev_smul P π₀ H l₀ 0 (fun _ _ => (1 : ℝ))
    exact ⟨by simpa using h.1, by simpa using h.2⟩
  have hGn_eq : ∀ n,
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
          Gn n (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) =
        splitMass r l₀ * lev P π₀ H l₀ (Gn n) := fun n => by
    have hind_sum : ∀ m : ℕ,
        repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
            ∑ j ∈ range m, ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) ((br ω.2 (c 0).1, (c 0).2), (br ω.2 (c 1).1, (c 1).2)) else 0) =
          splitMass r l₀ * lev P π₀ H l₀ (fun x y => ∑ j ∈ range m, ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y)) := by
      intro m
      induction m with
      | zero => simp [hzero.1, hzero.2]
      | succ m ihm =>
        have hsp : ∀ x y, (∑ j ∈ range (m + 1), ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y)) =
            (∑ j ∈ range m, ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y)) +
            ((1 : ℝ) / 2 ^ n) * (E n m).indicator (fun _ => (1 : ℝ)) (x, y) :=
          fun x y => Finset.sum_range_succ _ m
        simp_rw [hsp]
        have h1 : (2 ^ n : ℝ)⁻¹ ≤ 1 := by
          rw [← one_div]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
        have hbA : ∀ x y, |∑ j ∈ range m, ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y)| ≤ (m : ℝ) + 1 := fun x y => by
          have hle : ∑ j ∈ range m, |((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y)| ≤ ∑ _j ∈ range m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n), one_div]
            by_cases hmem : (x, y) ∈ E n j
            · rw [Set.indicator_of_mem hmem, abs_one, mul_one]; exact h1
            · rw [Set.indicator_of_notMem hmem, abs_zero, mul_zero]; exact zero_le_one
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle
          exact (Finset.abs_sum_le_sum_abs _ _).trans (by linarith)
        have hbB : ∀ x y, |((1 : ℝ) / 2 ^ n) * (E n m).indicator (fun _ => (1 : ℝ)) (x, y)| ≤ (m : ℝ) + 1 := fun x y => by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n), one_div]
          by_cases hmem : (x, y) ∈ E n m
          · rw [Set.indicator_of_mem hmem, abs_one, mul_one]; linarith
          · rw [Set.indicator_of_notMem hmem, abs_zero, mul_zero]; positivity
        have hsum_m : Measurable (Function.uncurry fun x y =>
            ∑ j ∈ range m, ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y)) :=
          Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_const.indicator (hEm n j))
        have hterm_m : Measurable (Function.uncurry fun x y =>
            ((1 : ℝ) / 2 ^ n) * (E n m).indicator (fun _ => (1 : ℝ)) (x, y)) :=
          measurable_const.mul (measurable_const.indicator (hEm n m))
        have hsm := repE2_lev_smul P π₀ H l₀ ((1 : ℝ) / 2 ^ n) (fun x y => (E n m).indicator (fun _ => (1 : ℝ)) (x, y))
        rw [repE2_add hr P π₀ hπ₀ hH hfin l₀
            (F := fun x y => ∑ j ∈ range m, ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y))
            (G := fun x y => ((1 : ℝ) / 2 ^ n) * (E n m).indicator (fun _ => (1 : ℝ)) (x, y))
            hsum_m hterm_m (by positivity) hbA hbB,
          lev_add P π₀ hπ₀ hH hfin hl₀
            (F := fun x y => ∑ j ∈ range m, ((1 : ℝ) / 2 ^ n) * (E n j).indicator (fun _ => (1 : ℝ)) (x, y))
            (G := fun x y => ((1 : ℝ) / 2 ^ n) * (E n m).indicator (fun _ => (1 : ℝ)) (x, y))
            hsum_m hterm_m (by positivity) hbA hbB,
          mul_add, ihm, hsm.1, hsm.2,
          twoRep_eq_indicator hr P π₀ hπ₀ hH hfin hl₀ (E n m) (hEm n m)]
    exact hind_sum (N * 2 ^ n)
  have hL1t := repE2_tendsto_dom hr P π₀ hπ₀ hH hfin l₀ hGn_m hG hC hGn_b hGn_lim
  have hL2t := (lev_tendsto_dom P π₀ hπ₀ hH hfin hl₀ hGn_m hG hC hGn_b hGn_lim).const_mul (splitMass r l₀)
  exact tendsto_nhds_unique hL1t (hL2t.congr fun n => (hGn_eq n).symm)

/-- **Exact-level 2-replica identity for any bounded measurable `F(x, y)`**. -/
theorem twoRep_eq_level (hr : 1 ≤ r) (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)]
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H)
    {l₀ : ℕ} (hl₀ : l₀ ≤ r) (F : (Branch M r × S) → (Branch M r × S) → ℝ) {C : ℝ}
    (hF : Measurable (Function.uncurry F)) (hC : 0 ≤ C) (hFb : ∀ x y, |F x y| ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        F (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) =
      splitMass r l₀ * lev P π₀ H l₀ F := by
  set Fp : (Branch M r × S) → (Branch M r × S) → ℝ := fun x y => max (F x y) 0
  set Fm : (Branch M r × S) → (Branch M r × S) → ℝ := fun x y => max (-F x y) 0
  have hFp_m : Measurable (Function.uncurry Fp) := hF.max measurable_const
  have hFm_m : Measurable (Function.uncurry Fm) := hF.neg.max measurable_const
  have hFp_eq := twoRep_eq_nonneg hr P π₀ hπ₀ hH hfin hl₀ Fp hFp_m hC
    (fun _ _ => le_max_right _ _) (fun x y => max_le ((le_abs_self _).trans (hFb x y)) hC)
  have hFm_eq := twoRep_eq_nonneg hr P π₀ hπ₀ hH hfin hl₀ Fm hFm_m hC
    (fun _ _ => le_max_right _ _) (fun x y => max_le ((neg_le_abs _).trans (hFb x y)) hC)
  have hsplit : ∀ x y, F x y = Fp x y + (-1) * Fm x y := fun x y => by
    simp only [Fp, Fm]; rcases le_total 0 (F x y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hFp_b : ∀ x y, |Fp x y| ≤ C := fun x y => by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hFb x y)) hC
  have hFm_b : ∀ x y, |(-1 : ℝ) * Fm x y| ≤ C := fun x y => by
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hFb x y)) hC
  have hFm'_m : Measurable (Function.uncurry fun x y => (-1 : ℝ) * Fm x y) := measurable_const.mul hFm_m
  have hL : (fun (ω : (List ℕ → ℝ) × (List ℕ → M)) (c : Fin 2 → Leaf r × S) => if meet (c 0).1 (c 1).1 = l₀ then
      F (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) =
      fun ω c => if meet (c 0).1 (c 1).1 = l₀ then
        Fp (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) +
        (-1) * Fm (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0 := by
    funext ω c; simp_rw [hsplit]
  have hR : F = fun x y => Fp x y + (-1) * Fm x y := funext fun x => funext fun y => hsplit x y
  rw [hL, repE2_add hr P π₀ hπ₀ hH hfin l₀ (F := Fp) (G := fun x y => (-1 : ℝ) * Fm x y) hFp_m hFm'_m hC hFp_b hFm_b,
    (repE2_lev_smul P π₀ H l₀ (-1) Fm).1, hFp_eq, hFm_eq]
  conv_rhs => rw [hR]
  rw [lev_add P π₀ hπ₀ hH hfin hl₀ (F := Fp) (G := fun x y => (-1 : ℝ) * Fm x y) hFp_m hFm'_m hC hFp_b hFm_b, mul_add,
    (repE2_lev_smul P π₀ H l₀ (-1) Fm).2]

/-- **`lem:cascade` (ii)**: given `J = l`, the two replicas are conditionally independent and identically distributed
given `𝒢_l`, with the tilted law of a branch followed by a draw from the Gibbs measure of its leaf. In formulas,
`E⟨F(J, x¹, x²)⟩ = Σ_l (ζ_{l+1} − ζ_l) E⟨F(l,·,·)⟩_l`, where a replica is seen through its branch of marks and its `s`. -/
theorem grid_cascade_ii (hr : 1 ≤ r) (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (π₀ : Measure S)
    [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) (H : Branch M r → S → ℝ) (hH : Measurable (Function.uncurry H))
    (hfin : RecFin P π₀ H) (F : ℕ → Branch M r × S → Branch M r × S → ℝ)
    (hF : ∀ l, Measurable (Function.uncurry (F l))) (hFb : ∃ C, ∀ l x y, |F l x y| ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => F (meet (c 0).1 (c 1).1) (br ω.2 (c 0).1, (c 0).2)
      (br ω.2 (c 1).1, (c 1).2)) = gridPair P π₀ H F := by
  have := hP
  obtain ⟨C, hC⟩ := hFb
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hC'b : ∀ l x y, |F l x y| ≤ C' := fun l x y => (hC l x y).trans (le_max_left C 0)
  have hpart : ∀ (ω : (List ℕ → ℝ) × (List ℕ → M)) (c : Fin 2 → Leaf r × S),
      F (meet (c 0).1 (c 1).1) (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) =
      ∑ l ∈ range (r + 1), if meet (c 0).1 (c 1).1 = l then
        F l (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0 := fun ω c => by
    have hmem : meet (c 0).1 (c 1).1 ∈ range (r + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le (c 0).1 (c 1).1))
    rw [Finset.sum_ite_eq (range (r + 1)) (meet (c 0).1 (c 1).1)]
    simp [hmem]
  have hsum : repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => F (meet (c 0).1 (c 1).1) (br ω.2 (c 0).1, (c 0).2)
        (br ω.2 (c 1).1, (c 1).2)) =
      ∑ l ∈ range (r + 1), repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => if meet (c 0).1 (c 1).1 = l then
        F l (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0) := by
    unfold repE
    rw [← integral_finsetSum _ fun l _ => integrable_repE2_inner hr P π₀ hπ₀ hH hfin
      (Φ := fun γ₁ γ₂ x y => if meet γ₁ γ₂ = l then F l x y else 0)
      (fun γ₁ γ₂ => measurable_ite_fn (hF l)) hC'0
      (fun γ₁ γ₂ x y => by
        by_cases h : meet γ₁ γ₂ = l
        · simp only [h, ite_true]; exact hC'b l x y
        · simp only [h, ite_false, abs_zero]; exact hC'0)]
    refine integral_congr_ae ((treeMeas_good_ae hr P π₀ hπ₀ hH hfin).2.mono fun ω hω => ?_)
    have : IsProbabilityMeasure (gibbsT π₀ H ω) := gibbsT_prob_of_good hω.1 hω.2.1
    dsimp only
    rw [← integral_finsetSum _ fun l _ => by
      have hm0 := measurable_rep2_integrand (m := ω.2)
        (Φ := fun γ₁ γ₂ x y => if meet γ₁ γ₂ = l then F l x y else 0) fun γ₁ γ₂ => measurable_ite_fn (hF l)
      have hpair : Measurable fun c : Fin 2 → Leaf r × S => (c 0, c 1) :=
        (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
      have hm : Measurable fun c : Fin 2 → Leaf r × S => if meet (c 0).1 (c 1).1 = l then
          F l (br ω.2 (c 0).1, (c 0).2) (br ω.2 (c 1).1, (c 1).2) else 0 := hm0.comp hpair
      exact (integrable_const C').mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs]; by_cases h : meet (c 0).1 (c 1).1 = l
          · simp only [h, ite_true]; exact hC'b l _ _
          · simp only [h, ite_false, abs_zero]; exact hC'0)]
    refine integral_congr_ae (Eventually.of_forall fun c => hpart ω c)
  rw [hsum, gridPair]
  refine Finset.sum_congr rfl fun l hl => ?_
  exact twoRep_eq_level hr P π₀ hπ₀ hH hfin (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) (F l) (hF l) hC'0 (hC'b l)

/-- **`lem:cascade` (i)**: `E⟨1{J = l}⟩ = ζ_{l+1} − ζ_l` for `l = 0, …, r`. -/
theorem grid_cascade_i (hr : 1 ≤ r) (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (π₀ : Measure S)
    [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) (H : Branch M r → S → ℝ) (hH : Measurable (Function.uncurry H))
    (hfin : RecFin P π₀ H) {l : ℕ} (hl : l ≤ r) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun _ c => if meet (c 0).1 (c 1).1 = l then 1 else 0) = splitMass r l := by
  have := hP
  have : NeZero π₀ := ⟨hπ₀⟩
  have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
  have h := twoRep_eq_level hr P π₀ hπ₀ hH hfin hl (fun _ _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by simp)
  have hleaf_spl : ∀ᵐ ω ∂brLaw P r, ∀ᵐ ω' ∂brLaw P r, Integrable (fun s => exp (H (spl ω ω' l) s)) π₀ := by
    have hmp := spl_mp_gen P (r := r) l
    have h1 := hfin.leaf
    rw [← hmp.map_eq] at h1
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map hmp.measurable.aemeasurable h1)
  have hc1 : ∀ᵐ ω ∂brLaw P r, condB P π₀ H l (fun _ => (1 : ℝ)) ω = 1 := by
    filter_upwards [Wprod_spl_int_one P π₀ hH hfin hl, hleaf_spl] with ω ⟨_, hW1⟩ hleaf
    have h1 : ∀ᵐ ω' ∂brLaw P r,
        (∏ i ∈ Finset.Ioc l r, Wt P (lfE π₀ H) i (spl ω ω' l)) * (∫ _ : S, (1 : ℝ) ∂π₀.tilted (H (spl ω ω' l))) =
        Wprod P (lfE π₀ H) l r (spl ω ω' l) := by
      filter_upwards [hleaf] with ω' hω'
      have : IsProbabilityMeasure (π₀.tilted (H (spl ω ω' l))) := isProbabilityMeasure_tilted hω'
      simp [Wprod]
    unfold condB
    rw [integral_congr_ae h1, hW1]
  have hlev : lev P π₀ H l (fun _ _ => (1 : ℝ)) = 1 := by
    unfold lev
    have hcp : ∀ᵐ ω ∂brLaw P r, (∏ i ∈ Finset.Icc 1 r, Wt P (lfE π₀ H) i ω) * condPair P π₀ H l (fun _ _ => (1 : ℝ)) ω =
        Wprod P (lfE π₀ H) 0 r ω := by
      filter_upwards [hc1] with ω hω
      have heq : (fun (_ _ : Branch M r × S) => (1 : ℝ)) = fun x y => (1 : ℝ) * (1 : ℝ) := by funext x y; norm_num
      rw [heq, condPair_prod_fn, hω, mul_one, mul_one, Wprod_zero_r]
    rw [integral_congr_ae hcp]
    exact (integrable_Wprod P π₀ hH hfin (Nat.zero_le r) le_rfl).2
  simpa [hlev] using h

end TwoRep

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}

theorem lem_cascade_ii (hr : 1 ≤ r) (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (π₀ : Measure S)
    [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) (H : Branch M r → S → ℝ) (hH : Measurable (Function.uncurry H))
    (hfin : RecFin P π₀ H) (F : ℕ → Branch M r × S → Branch M r × S → ℝ)
    (hF : ∀ l, Measurable (Function.uncurry (F l))) (hFb : ∃ C, ∀ l x y, |F l x y| ≤ C) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun ω c => F (meet (c 0).1 (c 1).1) (br ω.2 (c 0).1, (c 0).2)
      (br ω.2 (c 1).1, (c 1).2)) = pairB P π₀ H F := by
  simpa only [gridPair, uniform_splitMass, pairB, Finset.mul_sum] using
    grid_cascade_ii hr P hP π₀ hπ₀ H hH hfin F hF hFb

theorem lem_cascade_i (hr : 1 ≤ r) (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (π₀ : Measure S)
    [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) (H : Branch M r → S → ℝ) (hH : Measurable (Function.uncurry H))
    (hfin : RecFin P π₀ H) {l : ℕ} (hl : l ≤ r) :
    repE (treeLaw P) (gibbsT π₀ H) 2 (fun _ c => if meet (c 0).1 (c 1).1 = l then 1 else 0) = dl r := by
  simpa only [uniform_splitMass] using grid_cascade_i hr P hP π₀ hπ₀ H hH hfin hl

end GaussianComparison.Cascade
