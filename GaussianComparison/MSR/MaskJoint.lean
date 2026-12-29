import GaussianComparison.MSR.ChaosNI
import GaussianComparison.MSR.MaskL1
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

namespace GaussianComparison.MSR

open GaussianComparison.Bridge
open GaussianComparison.Est (Consts)

variable {M : ℕ}

private lemma intSlices {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (Pat M)} [IsProbabilityMeasure π] {f : Inp M → ℝ} (hc : Continuous f)
    (hs : ∀ p, MemLp (fun y => f (y,p)) 2 μ) : Integrable f (μ.prod π) :=
  (integrable_prod_iff' hc.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (hs p).integrable one_le_two, Integrable.of_finite⟩

private lemma devSlices {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (Pat M)} [IsProbabilityMeasure π] {σ : Type*} [Fintype σ] [Nonempty σ]
    {f : Inp M → ℝ} (hc : Continuous f) (hs : ∀ p, MemLp (fun y => f (y,p)) 2 μ)
    (s : σ → Pat M) {u : ℝ} (hu : 0 < u) :
    (Measure.pi fun _ : σ => μ) {y | Bf μ f * tvd s π + u ≤ |dev (μ.prod π) f fun i => (y i, s i)|} ≤
      ENNReal.ofReal (Vf μ f / (Fintype.card σ * u ^ 2)) := by

  have he : ∫ x, f x ∂(μ.prod π) = ∑ p, π.real {p} * ∫ y, f (y,p) ∂μ := by
    rw [integral_prod_symm f (intSlices hc hs), integral_fintype Integrable.of_finite]
    rfl
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h := cheb_indep (σ := σ) μ (f := fun i y => f (y, s i)) (fun i => hs (s i)) hu
  refine (measure_mono fun y hy => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_setOf_eq] at hy ⊢
    have hb : |(Fintype.card σ : ℝ)⁻¹ * ∑ i, ∫ y, f (y, s i) ∂μ - ∫ x, f x ∂(μ.prod π)| ≤ Bf μ f * tvd s π := by
      rw [he, avg_freq s fun q => ∫ y, f (y, q) ∂μ, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_comm, tvd, sum_mul]
      refine sum_le_sum fun q _ => ?_
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun q => |∫ y, f (y, q) ∂μ|) (fun _ _ => abs_nonneg _) (mem_univ q)) (abs_nonneg _)
    have h3 := abs_sub_le ((Fintype.card σ : ℝ)⁻¹ * ∑ i, f (y i, s i))
      ((Fintype.card σ : ℝ)⁻¹ * ∑ i, ∫ y, f (y, s i) ∂μ) (∫ x, f x ∂(μ.prod π))
    have h5 : |dev (μ.prod π) f fun i => (y i, s i)| =
      |(Fintype.card σ : ℝ)⁻¹ * ∑ i, f (y i, s i) - ∫ x, f x ∂(μ.prod π)| := rfl
    rw [h5] at hy
    linarith
  · have hv : (Fintype.card σ : ℝ)⁻¹ * ∑ i, variance (fun y => f (y, s i)) μ ≤ Vf μ f := by
      have h1 : ∑ i : σ, variance (fun y => f (y, s i)) μ ≤ ∑ i : σ, Vf μ f := sum_le_sum fun i _ =>
        single_le_sum (f := fun q => variance (fun y => f (y, q)) μ) (fun _ _ => variance_nonneg _ _) (mem_univ (s i))
      rw [sum_const, card_univ, nsmul_eq_mul] at h1
      calc _ ≤ (Fintype.card σ : ℝ)⁻¹ * (Fintype.card σ * Vf μ f) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    calc _ ≤ (Fintype.card σ : ℝ)⁻¹ * Vf μ f / u ^ 2 := by gcongr
      _ = _ := by field_simp

namespace MaskPop

private lemma avgSlices
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {π : Measure (Pat M)} [IsProbabilityMeasure π]
    {Ms Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ms n)] [∀ n, MeasurableSpace (Ω n)]
    {N : ∀ n, Measure (Ms n)} [∀ n, IsProbabilityMeasure (N n)] {B : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (B n)] {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    (hn : Tendsto (fun n => (Fintype.card (σ n) : ℝ)) atTop atTop)
    {s : ∀ n, Ms n → σ n → Pat M} (hs : ∀ n, Measurable (s n))
    {y : ∀ n, Ω n → σ n → ℝ} (hy : ∀ n, MeasurePreserving (y n) (B n) (Measure.pi fun _ : σ n => μ))
    (hN : ∀ t : ℝ, 0 < t → Tendsto (fun n => N n {m | t ≤ tvd (s n m) π}) atTop (𝓝 0))
    {f : Inp M → ℝ} (hc : Continuous f) (hf : ∀ p, MemLp (fun y => f (y,p)) 2 μ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ((N n).prod (B n)) {q | t ≤ |dev (μ.prod π) f fun i => (y n q.2 i, s n q.1 i)|})
      atTop (𝓝 0) := by
  set b := Bf μ f + 1 with hb
  have hb0 : 0 < b := by have := Bf_nonneg μ f; linarith
  have h1 : Tendsto (fun n => ENNReal.ofReal (Vf μ f / (Fintype.card (σ n) * (t / 2) ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (hn.atTop_mul_const (by positivity)))
  have h2 := (hN (t / 2 / b) (by positivity)).add h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun n => ?_
  have hm : MeasurableSet {q : Ms n × Ω n | t ≤ |dev (μ.prod π) f fun i => (y n q.2 i, s n q.1 i)|} := by
    refine measurableSet_le measurable_const (Measurable.abs (Measurable.sub ?_ measurable_const))
    refine (Finset.measurable_sum _ fun i _ => hc.measurable.comp ?_).const_mul _
    exact ((measurable_pi_apply i).comp ((hy n).measurable.comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp ((hs n).comp measurable_fst))
  have h := prod_le_of_sections (N n) (B n) hm {m | t / 2 / b ≤ tvd (s n m) π}ᶜ
    (ε := ENNReal.ofReal (Vf μ f / (Fintype.card (σ n) * (t / 2) ^ 2))) fun m hm' => ?_
  · rwa [compl_compl] at h
  · simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hm'
    refine le_trans ?_ (devSlices (π := π) hc hf (s n m) (half_pos ht))
    refine le_trans (measure_mono fun ω hω => ?_) ((Measure.le_map_apply (μ := B n) (hy n).measurable.aemeasurable
      {y' | Bf μ f * tvd (s n m) π + t / 2 ≤ |dev (μ.prod π) f fun i => (y' i, s n m i)|}).trans (le_of_eq ?_))
    · have hω' : t ≤ |dev (μ.prod π) f fun i => (y n ω i, s n m i)| := hω
      have h3 : Bf μ f * tvd (s n m) π ≤ t / 2 := by
        have h4 := tvd_nonneg (s n m) π
        calc _ ≤ b * tvd (s n m) π := mul_le_mul_of_nonneg_right (by rw [hb]; linarith) h4
          _ ≤ b * (t / 2 / b) := mul_le_mul_of_nonneg_left hm'.le hb0.le
          _ = t / 2 := by field_simp
      show _ ≤ |dev (μ.prod π) f fun i => (y n ω i, s n m i)|
      linarith
    · rw [(hy n).map_eq]

end MaskPop
namespace PopProb

variable {K τ : Type*} [Fintype K] [Fintype τ] [DecidableEq K]
variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [MeasurableSpace ΞL] [OpensMeasurableSpace ΞL]
  [SecondCountableTopology ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞR] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞR]
variable {S : Cols K} {P : PopProb S τ ΞL ΞR}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
variable {R : ∀ n, Measure ((ι n → ΞL) × (κ n → ΞR))} [∀ n, IsProbabilityMeasure (R n)]

private lemma weakInputL {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (Z : P.Sizes ι κ) (I : P.Inputs R) {j : ΞL → E} (hj : Continuous j) :
    (∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJLj j), ContinuousAt f q) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f) ∧
    ((∀ t : ℝ, 0 < t → Tendsto (fun n => R n {w | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ *
        ∑ i, ‖j (w.1 i)‖ ^ 2 - ∫ x, ‖j x‖ ^ 2 ∂P.PL|}) atTop (𝓝 0)) → Integrable (fun x => ‖j x‖ ^ 2) P.PL →
      ∀ (f : E × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
        (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
        W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJL j q)) (P.limJLj j) f) := by
  have := P.pL
  have := limJLj_prob (P := P) hj
  have hae := (weakJL' Z I hj).1
  refine ⟨hae, fun htest hj2 f C hf hC hfw => ?_⟩
  have e1 := limJLj_fst (P := P) hj
  have e2 := limJLj_snd (P := P) hj
  have eI : ∫ x, ‖x‖ ^ 2 ∂(P.PL.map j) = ∫ x, ‖j x‖ ^ 2 ∂P.PL :=
    integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
  refine quad_pair (fun n q => P.pairJL j q) (fun g M hg hM => hae g M hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [e2]; exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)
  · rw [e1]
    intro t ht
    rw [eI]
    have hp : ∀ n, {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
        t ≤ |∫ x, ‖x‖ ^ 2 ∂(empM fun i => (P.pairJL j q i).1) - ∫ x, ‖j x‖ ^ 2 ∂P.PL|} =
        {q | q.1 ∈ {w : (ι n → ΞL) × (κ n → ΞR) | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ‖j (w.1 i)‖ ^ 2 -
          ∫ x, ‖j x‖ ^ 2 ∂P.PL|}} := fun n => by
      ext q; simp only [Set.mem_setOf_eq, integral_empM]; rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (htest t ht) (fun _ => bot_le) fun n => ?_
    simp only [hp]
    exact prod_fst_le _ _ _
  · rw [e2]; exact (weakL' Z I).2.1
theorem jointInputL {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [ProperSpace E] (Z : P.Sizes ι κ) (I : P.Inputs R)
    {j : ΞL → E} (hj : Continuous j) (htest : (∀ t : ℝ, 0 < t → Tendsto (fun n => R n {w | t ≤ |(Fintype.card (ι n) : ℝ)⁻¹ *
        ∑ i, ‖j (w.1 i)‖ ^ 2 - ∫ x, ‖j x‖ ^ 2 ∂P.PL|}) atTop (𝓝 0)))
    (hj2 : Integrable (fun x => ‖j x‖ ^ 2) P.PL) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => PR' (K := K) R n
      {q | ENNReal.ofReal ε ≤ W2.W2sq (empM (P.pairJL j q)) (P.limJLj j)}) atTop (𝓝 0) := by
  have := P.pL
  have := limJLj_prob (P := P) hj
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    fun f hf hb => (weakInputL Z I hj).2 htest hj2 f 1 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])
  · rw [limJLj_fst hj]
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [limJLj_snd hj]
    exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL Z.mL)
private lemma weakInputR {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (Z : P.Sizes ι κ) (I : P.Inputs R) {j : ΞR → E} (hj : Continuous j) :
    (∀ (f : E × EuclideanSpace ℝ K → ℝ) (M : ℝ), Measurable f → (∀ q, |f q| ≤ M) →
      (∀ᵐ q ∂(P.limJRj j), ContinuousAt f q) →
      W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f) ∧
    ((∀ t : ℝ, 0 < t → Tendsto (fun n => R n {w | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ *
        ∑ i, ‖j (w.2 i)‖ ^ 2 - ∫ x, ‖j x‖ ^ 2 ∂P.PR|}) atTop (𝓝 0)) → Integrable (fun x => ‖j x‖ ^ 2) P.PR →
      ∀ (f : E × EuclideanSpace ℝ K → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
        (∀ q, |f q| ≤ C * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) →
        W2.ConvP (PR' (K := K) R) (fun n q => empM (P.pairJR j q)) (P.limJRj j) f) := by
  have := P.pR
  have := limJRj_prob (P := P) hj
  have hae := (weakJR' Z I hj).1
  refine ⟨hae, fun htest hj2 f C hf hC hfw => ?_⟩
  have e1 := limJRj_fst (P := P) hj
  have e2 := limJRj_snd (P := P) hj
  have eI : ∫ x, ‖x‖ ^ 2 ∂(P.PR.map j) = ∫ x, ‖j x‖ ^ 2 ∂P.PR :=
    integral_map hj.measurable.aemeasurable (cont_nsq _).aestronglyMeasurable
  refine quad_pair (fun n q => P.pairJR j q) (fun g M hg hM => hae g M hg.measurable hM
    (ae_of_all _ fun x => hg.continuousAt)) ?_ ?_ ?_ ?_ hf hC hfw
  · rw [e1]; exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [e2]; exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
  · rw [e1]
    intro t ht
    rw [eI]
    have hp : ∀ n, {q : ((ι n → ΞL) × (κ n → ΞR)) × (Fin (NC (ι n) (κ n) K + 1) → ℝ) |
        t ≤ |∫ x, ‖x‖ ^ 2 ∂(empM fun i => (P.pairJR j q i).1) - ∫ x, ‖j x‖ ^ 2 ∂P.PR|} =
        {q | q.1 ∈ {w : (ι n → ΞL) × (κ n → ΞR) | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ * ∑ i, ‖j (w.2 i)‖ ^ 2 -
          ∫ x, ‖j x‖ ^ 2 ∂P.PR|}} := fun n => by
      ext q; simp only [Set.mem_setOf_eq, integral_empM]; rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (htest t ht) (fun _ => bot_le) fun n => ?_
    simp only [hp]
    exact prod_fst_le _ _ _
  · rw [e2]; exact (weakR' Z I).2.1
theorem jointInputR {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [ProperSpace E] (Z : P.Sizes ι κ) (I : P.Inputs R)
    {j : ΞR → E} (hj : Continuous j) (htest : (∀ t : ℝ, 0 < t → Tendsto (fun n => R n {w | t ≤ |(Fintype.card (κ n) : ℝ)⁻¹ *
        ∑ i, ‖j (w.2 i)‖ ^ 2 - ∫ x, ‖j x‖ ^ 2 ∂P.PR|}) atTop (𝓝 0)))
    (hj2 : Integrable (fun x => ‖j x‖ ^ 2) P.PR) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => PR' (K := K) R n
      {q | ENNReal.ofReal ε ≤ W2.W2sq (empM (P.pairJR j q)) (P.limJRj j)}) atTop (𝓝 0) := by
  have := P.pR
  have := limJRj_prob (P := P) hj
  refine W2.w2_of_convP (fun n q => empM_prob _) (fun n q => integrable_empM _ _) (integrable_prodSq ?_ ?_)
    fun f hf hb => (weakInputR Z I hj).2 htest hj2 f 1 hf zero_le_one fun q => by
      rw [one_mul]; exact (hb q).trans (by linarith [norm_prod_sq q])
  · rw [limJRj_fst hj]
    exact (integrable_map_measure (cont_nsq _).aestronglyMeasurable hj.measurable.aemeasurable).2 hj2
  · rw [limJRj_snd hj]
    exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) Z.mR)
end PopProb
namespace MaskPop
variable {D : MaskPop} {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
variable {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [ProperSpace E] {j : Inp M → E}

theorem masksJointL (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (hN : Freqs πL πR N)
    (hj : Continuous j) (hf : ∀ p, MemLp (fun y => ‖j (y,p)‖ ^ 2) 2 D.μy) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM ((D.sgd πL πR).pop.pairJL j ω))
        ((D.sgd πL πR).pop.limJLj j)}) atTop (𝓝 0) := by
  have := D.py
  have := D.pw
  let f := fun x => ‖j x‖ ^ 2
  have hc : Continuous f := hj.norm.pow 2
  refine PopProb.jointInputL (Z.sizes (D := D.sgd πL πR) hM) (inputs Z hN) hj ?_ (intSlices hc hf)
  intro t ht
  have h := avgSlices (μ := D.μy) (N := N)
    (B := fun n => (Measure.pi fun _ : ι n => D.μy).prod (Measure.pi fun _ : κ n => D.μw)) Z.hn
    (s := fun n m => m.1) (fun n => measurable_fst) (y := fun n q => q.1)
    (fun n => measurePreserving_fst) hN.L hc hf ht
  refine h.congr fun n => ?_
  have hm : MeasurableSet {w : (ι n → Inp M) × (κ n → Inp M) | t ≤ |dev (D.μy.prod πL) f w.1|} := by
    refine measurableSet_le measurable_const (Measurable.abs (Measurable.sub ?_ measurable_const))
    exact (Finset.measurable_sum _ fun i _ => hc.measurable.comp
      ((measurable_pi_apply i).comp measurable_fst)).const_mul _
  exact (Measure.map_apply measurable_zip hm).symm
theorem masksJointR (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (hN : Freqs πL πR N)
    (hj : Continuous j) (hf : ∀ p, MemLp (fun y => ‖j (y,p)‖ ^ 2) 2 D.μw) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM ((D.sgd πL πR).pop.pairJR j ω))
        ((D.sgd πL πR).pop.limJRj j)}) atTop (𝓝 0) := by
  have := D.py
  have := D.pw
  let f := fun x => ‖j x‖ ^ 2
  have hc : Continuous f := hj.norm.pow 2
  refine PopProb.jointInputR (Z.sizes (D := D.sgd πL πR) hM) (inputs Z hN) hj ?_ (intSlices hc hf)
  intro t ht
  have h := avgSlices (μ := D.μw) (N := N)
    (B := fun n => (Measure.pi fun _ : ι n => D.μy).prod (Measure.pi fun _ : κ n => D.μw)) (grow_p Z)
    (s := fun n m => m.2) (fun n => measurable_snd) (y := fun n q => q.2)
    (fun n => measurePreserving_snd) hN.R hc hf ht
  refine h.congr fun n => ?_
  have hm : MeasurableSet {w : (ι n → Inp M) × (κ n → Inp M) | t ≤ |dev (D.μw.prod πR) f w.2|} := by
    refine measurableSet_le measurable_const (Measurable.abs (Measurable.sub ?_ measurable_const))
    exact (Finset.measurable_sum _ fun i _ => hc.measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)).const_mul _
  exact (Measure.map_apply measurable_zip hm).symm
end MaskPop
end GaussianComparison.MSR
