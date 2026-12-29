import GaussianComparison.W2.ChaosJoint
import GaussianComparison.W2.QuadraticChaos
import GaussianComparison.W2.JointS

open MeasureTheory Filter Topology Finset WithLp
namespace GaussianComparison.Bridge
open GaussianComparison.Est (Consts)
open W2 (piLaw piPM pi2Law)
set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

private lemma mp_sq {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure A} {ν : Measure E} {f : A → E}
    (h : MeasurePreserving f μ ν) : ∫ x, ‖f x‖ ^ 2 ∂μ = ∫ y, ‖y‖ ^ 2 ∂ν := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable]

private lemma tagged_sq {K : Type*} [Fintype K] [DecidableEq K]
    {Ξ : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [SecondCountableTopology Ξ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {σ : ℕ → Type*}
    [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)] [∀ n, DecidableEq (σ n)]
    {Pr : ∀ n, Measure (Ω n)} {y : ∀ n, Ω n → σ n → Ξ × EuclideanSpace ℝ K}
    {J : Measure (Ξ × EuclideanSpace ℝ K)} {P : Measure Ξ} [IsProbabilityMeasure P] {H : ℝ}
    (R : RowConv Pr y J P H) (hξ : Integrable (fun x => ‖x‖ ^ 2) P)
    (hex : ∀ n, W2.Exch (Pr n) fun ω i => toLp 2 (y n ω i))
    (hi : ∀ n i, Integrable (fun ω => ‖(y n ω i).2‖ ^ 2) (Pr n)) (e : ∀ n, σ n) :
    Tendsto (fun n => ∫ ω, ‖toLp 2 (y n ω (e n))‖ ^ 2 ∂Pr n)
      atTop (𝓝 (∫ x, ‖x‖ ^ 2 ∂J.map (toLp 2))) := by
  have := R.pr
  have := R.pJ
  let d := fun _ : Ξ => (0:ℝ)
  let g := fun x : ℝ × EuclideanSpace ℝ K => ‖x.2‖ ^ 2
  have gc : Continuous g := by unfold g; fun_prop
  have hl := R.quad_L1 (j := d) continuous_const (by simp [d]) gc zero_le_one
    (by intro x; simp [g]; nlinarith [sq_nonneg x.1])
  let B := ∫ x, ‖x.2‖ ^ 2 ∂J
  let A := fun n ω => (Fintype.card (σ n) : ℝ)⁻¹ * ∑ i, ‖(y n ω i).2‖ ^ 2
  simp_rw [integral_empM,integral_map (RowConv.cont_rd (j := d) continuous_const).measurable.aemeasurable
    gc.aestronglyMeasurable] at hl
  change Tendsto (fun n => ∫ ω, |A n ω - B| ∂Pr n) _ _ at hl
  have ha : Tendsto (fun n => ∫ ω, A n ω ∂Pr n) atTop (𝓝 B) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
    have ia : Integrable (A n) (Pr n) :=
      (integrable_finsetSum _ fun i _ => hi n i).const_mul _
    simpa [integral_sub ia (integrable_const B)] using
      (abs_integral_le_integral_abs (μ := Pr n) (f := fun ω => A n ω - B))
  have hfst : MeasurePreserving Prod.fst J P := ⟨measurable_fst,R.fst⟩
  have hsnd := (integrable_map_measure (cont_nsq _).aestronglyMeasurable measurable_snd.aemeasurable).mp R.sq
  rw [integral_map (WithLp.measurable_toLp 2 _).aemeasurable (cont_nsq _).aestronglyMeasurable]
  simp_rw [WithLp.prod_norm_sq_eq_of_L2]
  erw [integral_add (hfst.integrable_comp_of_integrable hξ) hsnd,mp_sq hfst]
  refine ((ha.const_add (∫ x, ‖x‖ ^ 2 ∂P))).congr fun n => ?_
  have hi' := fun i => (R.inp n i).integrable_comp_of_integrable hξ
  erw [integral_add (hi' (e n)) (hi n (e n)),mp_sq (R.inp n (e n))]
  congr 1
  exact (exch_avg (fun i => (WithLp.measurable_toLp 2 _).comp (R.meas n i)) (hex n)
    (h := fun a => ‖a.ofLp.2‖ ^ 2) (by fun_prop) (hi n) (e n)).symm

private lemma pi_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (hi : Integrable (fun x => ‖x‖ ^ 2) μ) (m : ℕ) :
    ∫ x, ‖x‖ ^ 2 ∂piLaw μ m = ∑ _j : Fin m, ∫ x, ‖x‖ ^ 2 ∂μ := by
  unfold W2.piLaw
  rw [integral_map (WithLp.measurable_toLp 2 _).aemeasurable (cont_nsq _).aestronglyMeasurable]
  refine (tup_sq (y := fun v : Fin m → E => v) (fun j =>
    (measurePreserving_eval (fun _ => μ) j).integrable_comp_of_integrable hi)).2.trans ?_
  exact sum_congr rfl fun j _ => mp_sq (measurePreserving_eval (fun _ => μ) j)


variable {EL ER : Type*} [NormedAddCommGroup EL] [InnerProductSpace ℝ EL] [FiniteDimensional ℝ EL]
  [MeasurableSpace EL] [BorelSpace EL] [NormedAddCommGroup ER] [InnerProductSpace ℝ ER]
  [FiniteDimensional ℝ ER] [MeasurableSpace ER] [BorelSpace ER]
lemma pi2_sq (μ : Measure EL) [IsProbabilityMeasure μ] (ν : Measure ER) [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x => ‖x‖ ^ 2) μ) (hν : Integrable (fun x => ‖x‖ ^ 2) ν) (m m' : ℕ) :
    ∫ x, ‖x‖ ^ 2 ∂pi2Law μ ν m m' =
      (∑ _j : Fin m, ∫ x, ‖x‖ ^ 2 ∂μ) + ∑ _j : Fin m', ∫ x, ‖x‖ ^ 2 ∂ν := by
  have : IsProbabilityMeasure (piLaw μ m) := (piPM μ m).2
  have : IsProbabilityMeasure (piLaw ν m') := (piPM ν m').2
  unfold W2.pi2Law
  rw [integral_map (WithLp.measurable_toLp 2 _).aemeasurable (cont_nsq _).aestronglyMeasurable]
  have h1 := (measurePreserving_fst (μ := piLaw μ m) (ν := piLaw ν m'))
  have h2 := (measurePreserving_snd (μ := piLaw μ m) (ν := piLaw ν m'))
  simp_rw [WithLp.prod_norm_sq_eq_of_L2]
  erw [integral_add (h1.integrable_comp_of_integrable (integrable_sq_piLaw μ hμ m))
    (h2.integrable_comp_of_integrable (integrable_sq_piLaw ν hν m')),mp_sq h1,mp_sq h2,
    pi_sq μ hμ,pi_sq ν hν]

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {ΞL ΞR : Type*} [NormedAddCommGroup ΞL] [InnerProductSpace ℝ ΞL] [FiniteDimensional ℝ ΞL]
  [NormedAddCommGroup ΞR] [InnerProductSpace ℝ ΞR] [FiniteDimensional ℝ ΞR]
  [MeasurableSpace ΞL] [MeasurableSpace ΞR] [BorelSpace ΞL] [BorelSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K}
  {ι κ Λ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, Fintype (Λ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {N : ℕ → ℕ} {Q : ∀ n, Consts (ι n) (κ n)}
  {F : ∀ n, IIDFam (Q n) FL FR (Λ n) (N n)} {PL : Measure ΞL} {PR : Measure ΞR}
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]

theorem seq_chaosJLR_quadratic (S : SeqHyp F PL PR) (hξ : Integrable (fun x : ΞL => ‖x‖ ^ 2) PL)
    (hς : Integrable (fun x : ΞR => ‖x‖ ^ 2) PR) {m m' : ℕ} (e : ∀ n, Fin m → ι n)
    (he : ∀ n, Function.Injective (e n)) (e' : ∀ n, Fin m' → κ n) (he' : ∀ n, Function.Injective (e' n))
    (Φ : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (ΞR × EuclideanSpace ℝ K))) → ℝ)
    (hΦ : Measurable Φ) {C : ℝ} (hC : 0 ≤ C) (hsq : ∀ x, |Φ x| ≤ C * (1 + ‖x‖ ^ 2))
    (hc : ∀ᵐ x ∂(pi2Law (jlawE FL (F 0).C₀.QR PL) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m m'),
      ContinuousAt Φ x) :
    Tendsto (fun n => ∫ ω, Φ (toLp 2 (toLp 2 fun j => pairv F n ω (e n j),
        toLp 2 fun k => pairvR F n ω (e' n k))) ∂(Pn PL PR n)) atTop
      (𝓝 (∫ x, Φ x ∂(pi2Law (jlawE FL (F 0).C₀.QR PL) (jlawER FR ((Q 0).α • (F 0).C₀.QL) PR) m m'))) := by
  have hy : ∀ n, Measurable fun ω j => pairv F n ω (e n j) := fun n =>
    measurable_pi_iff.2 fun j => measurable_pairv n (e n j)
  have hz : ∀ n, Measurable fun ω k => pairvR F n ω (e' n k) := fun n =>
    measurable_pi_iff.2 fun k => measurable_pairvR n (e' n k)
  have hsqc : Continuous fun x : WithLp 2 ((PiLp 2 fun _ : Fin m => WithLp 2 (ΞL × EuclideanSpace ℝ K)) ×
      (PiLp 2 fun _ : Fin m' => WithLp 2 (ΞR × EuclideanSpace ℝ K))) => ‖x‖ ^ 2 := by fun_prop
  have hmy := fun n => tup_sq (P := Pn PL PR n) (y := fun ω j => pairv F n ω (e n j))
    fun j => (pairv_sq S hξ n (e n j)).1
  have hmz := fun n => tup_sq (P := Pn PL PR n) (y := fun ω k => pairvR F n ω (e' n k))
    fun k => (pairvR_sq S hς n (e' n k)).1
  have hi := integrable_sq_jlawE S hξ
  have hj := integrable_sq_jlawER S hς
  have h := W2.chaos_quadratic (seq_chaosJLR_weak S e he e' he')
    (fun (_ : Unit) x => ‖x‖ ^ 2) (fun _ => hsqc) (fun _ _ => sq_nonneg _)
    (fun _ => integrable_sq_pi2Law _ _ hi hj m m')
    (fun n _ => (integrable_tup2PM (hy n) (hz n) hsqc).2 (by
      simp_rw [norm_sq_tup2]; exact (hmy n).1.add (hmz n).1))
    (by
      intro _
      change Tendsto _ _ (𝓝 (∫ x, ‖x‖ ^ 2 ∂pi2Law _ _ m m'))
      rw [pi2_sq _ _ hi hj]
      have hL := fun j => tagged_sq (rowConvL S ⟨zero_le_one,le_rfl⟩) hξ exch_pairv
        (fun n i => (rowv_sq S n i).1) (fun n => e n j)
      have hR := fun j => tagged_sq (rowConvR S ⟨zero_le_one,le_rfl⟩) hς exch_pairvR
        (fun n i => (rowvR_sq S n i).1) (fun n => e' n j)
      refine ((tendsto_finsetSum univ fun j _ => hL j).add
        (tendsto_finsetSum univ fun j _ => hR j)).congr fun n => ?_
      erw [integral_tup2PM (P := Pn PL PR n) (hy n) (hz n) hsqc]
      simp_rw [norm_sq_tup2]
      rw [integral_add (hmy n).1 (hmz n).1,(hmy n).2,(hmz n).2]
      rfl)
    hΦ hc hC (by simpa using hsq)
  refine h.congr fun n => ?_
  exact integral_map (W2.measurable_tup2 (hy n) (hz n)).aemeasurable hΦ.aestronglyMeasurable

end GaussianComparison.Bridge
