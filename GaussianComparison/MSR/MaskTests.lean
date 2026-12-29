import GaussianComparison.MSR.MaskMoving
import GaussianComparison.MSR.MaskJointEnergy
open MeasureTheory ProbabilityTheory Filter Topology Finset GaussianComparison.Gauss
open GaussianComparison.Bridge
noncomputable section
namespace GaussianComparison.MSR.MaskPop
open SGDPop PopProb
set_option maxHeartbeats 180000
variable {M : ℕ} {D : MaskPop}
variable {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [ProperSpace E] {a : Inp M → E}

private lemma shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (a b : ℝ) :
    (∫ ω, |X ω - a| ∂μ) ≤ (∫ ω, |X ω - b| ∂μ) + |a - b| := by
  by_cases h : Integrable (fun ω => |X ω - a|) μ
  · have hx := (integrable_norm_iff (hX.sub_const a).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs] using h)
    have hy : Integrable X μ := by
      have ht : Integrable (fun ω => X ω - a + a) μ := hx.add (integrable_const a)
      simpa using ht
    have hz : Integrable (fun ω => |X ω - b|) μ := (hy.sub (integrable_const b)).abs
    have hc := integrable_const (μ := μ) |a - b|
    have hi : Integrable (fun ω => |X ω - b| + |a - b|) μ := hz.add hc
    refine (integral_mono h hi fun ω => ?_).trans (le_of_eq ?_)
    · simpa only [abs_sub_comm b a] using abs_sub_le (X ω) b a
    · rw [integral_add hz hc, integral_const, probReal_univ, one_smul]
  · rw [integral_undef h]
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _)


private lemma second {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}
    (hi : Integrable (fun x => ‖x‖ ^ 2) μ) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
  have h := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at h
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun x => ?_) h)
  rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]


omit [ProperSpace E] in
private lemma secondL (ha : Continuous a) (hm : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μy) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.sgd πL πR).pop.limJLj a ≠ ⊤ := by
  have := D.py
  let S := D.sgd πL πR
  let P := S.pop
  have := P.pL
  have := P.pR
  have := limJLj_prob (P := P) ha
  refine second (integrable_prodSq ?_ ?_)
  · rw [limJLj_fst ha]
    refine (integrable_map_measure (cont_nsq _).aestronglyMeasurable ha.measurable.aemeasurable).2 ?_
    exact (integrable_prod_iff' (ha.norm.pow 2).aestronglyMeasurable).2
      ⟨ae_of_all _ fun p => (hm p).integrable one_le_two, Integrable.of_finite⟩
  · rw [limJLj_snd ha]
    exact sq_of_one (integrable_sq_lawF P.FL P.fp.QR P.PL P.fp.sokL S.memL)

omit [SecondCountableTopology E] [ProperSpace E] in
private lemma measL {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : SGDPop M) (ha : Continuous a) (i : ι) :
    Measurable (fun ω : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ) => S.pop.pairJL a ω i) :=
  (ha.measurable.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).prodMk
    (S.pop.continuous_rows (Sum.inl i)).measurable

private lemma quadAux {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [ProperSpace X] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {σ : ℕ → Type*} [∀ n, Fintype (σ n)] [∀ n, Nonempty (σ n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {μ : Measure X} [IsProbabilityMeasure μ]
    (y : ∀ n, Ω n → σ n → X) (hs : ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ≠ ⊤)
    (hw : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ENNReal.ofReal ε ≤ W2.W2sq (empM (y n ω)) μ}) atTop (𝓝 0))
    {f : X → ℝ} (hf : Measurable f) (hc : ∀ᵐ x ∂μ, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    W2.ConvP P (fun n ω => empM (y n ω)) μ f := by
  refine W2.convP_of_W2_ae (ν := fun n ω => empM (y n ω)) (fun n ω => empM_prob _) hs
    (fun n ω => second (integrable_empM _ _)) ?_ hf hc hC hb
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hw (δ ^ 2) (by positivity)) (fun n => bot_le) fun n =>
      measure_mono fun ω hω => of_not_not fun h => not_lt_of_ge (w2_lt hδ h) hω

theorem quadL (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]
    (hN : Freqs πL πR N) (ha : Continuous a) (hm : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μy)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(D.sgd πL πR).pop.limJLj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    W2.ConvP (fun n => (D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1)))
      (fun n ω => empM (fun j : ι n => (D.sgd πL πR).pop.pairJL a ω j)) ((D.sgd πL πR).pop.limJLj a) f := by
  have := limJLj_prob (P := (D.sgd πL πR).pop) ha
  exact quadAux (σ := ι) (fun n ω => (D.sgd πL πR).pop.pairJL a ω)
    (secondL (D := D) (πL := πL) (πR := πR) ha hm)
    (masksJointL (D := D) (N := N) Z hM hN ha hm) hf hc hC hb

omit [ProperSpace E] in
private lemma secondR (ha : Continuous a) (hm : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μw) :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.sgd πL πR).pop.limJRj a ≠ ⊤ := by
  have := D.pw
  let S := D.sgd πL πR
  let P := S.pop
  have := P.pL
  have := P.pR
  have := limJRj_prob (P := P) ha
  refine second (integrable_prodSq ?_ ?_)
  · rw [limJRj_fst ha]
    refine (integrable_map_measure (cont_nsq _).aestronglyMeasurable ha.measurable.aemeasurable).2 ?_
    exact (integrable_prod_iff' (ha.norm.pow 2).aestronglyMeasurable).2
      ⟨ae_of_all _ fun p => (hm p).integrable one_le_two, Integrable.of_finite⟩
  · rw [limJRj_snd ha]
    exact sq_of_one (integrable_sq_lawF P.FR (P.α • P.fp.QL) P.PR (P.fp.sokR P.α) S.memR)

omit [SecondCountableTopology E] [ProperSpace E] in
private lemma measR {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : SGDPop M) (ha : Continuous a) (i : κ) :
    Measurable (fun ω : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ) => S.pop.pairJR a ω i) :=
  (ha.measurable.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).prodMk
    (S.pop.continuous_rows (Sum.inr i)).measurable

theorem quadR (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]
    (hN : Freqs πL πR N) (ha : Continuous a) (hm : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μw)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(D.sgd πL πR).pop.limJRj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    W2.ConvP (fun n => (D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1)))
      (fun n ω => empM (fun j : κ n => (D.sgd πL πR).pop.pairJR a ω j)) ((D.sgd πL πR).pop.limJRj a) f := by
  have := limJRj_prob (P := (D.sgd πL πR).pop) ha
  exact quadAux (σ := κ) (fun n ω => (D.sgd πL πR).pop.pairJR a ω)
    (secondR (D := D) (πL := πL) (πR := πR) ha hm)
    (masksJointR (D := D) (N := N) Z hM hN ha hm) hf hc hC hb

theorem meanQuadL (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]
    (hN : Freqs πL πR N) (ha : Continuous a) (hm : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μy)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(D.sgd πL πR).pop.limJLj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :

    Tendsto (fun n => ∫ ω, |(∫ x, f x ∂(empM fun j : ι n => (D.sgd πL πR).pop.pairJL a ω j)) -
      ∫ x, f x ∂(D.sgd πL πR).pop.limJLj a| ∂(D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))) atTop (𝓝 0) := by
  have := D.py
  have := D.pw
  let S := D.sgd πL πR
  let Ω := fun n => ((ι n → Inp M) × (κ n → Inp M)) × (Fin (NC (ι n) (κ n) (SK M) + 1) → ℝ)
  let Pr := fun n => (D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
  let X := fun n (ω : Ω n) => ∫ x, f x ∂(empM fun j : ι n => S.pop.pairJL a ω j)
  have mx : ∀ n, Measurable (X n) := fun n => by
    simp only [X, integral_empM' _ hf]
    exact (Finset.measurable_sum _ fun j _ => hf.comp (measL S ha j)).const_mul _
  let Y := fun y => ∑ p, ‖a (y,p)‖ ^ 2
  have my : MemLp Y 2 D.μy := memLp_finsetSum univ fun p _ => hm p
  have cy : Continuous Y := continuous_finsetSum _ fun p _ =>
    ((ha.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
  have H : ∀ n, Integrable (fun ω => X n ω ^ 2) (Pr n) ∧
      ∫ ω, X n ω ^ 2 ∂Pr n ≤ 3 * C ^ 2 * (1 + (∫ y, Y y ^ 2 ∂D.μy) + 1 ^ 2 * stateBound D πL πR) := fun n => by
    let PP := (N n).prod ((Measure.pi fun _ : ι n => D.μy).prod (Measure.pi fun _ : κ n => D.μw))
    have hz : MeasurePreserving zip PP (D.law (N n)) := ⟨measurable_zip,rfl⟩
    have mp : ∀ j : ι n, MeasurePreserving (fun ω : Ω n => (ω.1.1 j).1) (Pr n) D.μy := fun j => by
      have h : MeasurePreserving (fun q : (ι n → Inp M) => (q j).1) ((D.law (N n)).map Prod.fst) D.μy := by
        refine ⟨measurable_fst.comp (measurable_pi_apply _), ?_⟩
        rw [← hz.map_eq, Measure.map_map measurable_fst hz.measurable,
          Measure.map_map (show Measurable (fun q : (ι n → Inp M) => (q j).1) from measurable_fst.comp (measurable_pi_apply _)) (measurable_fst.comp hz.measurable)]
        exact ((measurePreserving_eval (fun _ => D.μy) j).comp
          (measurePreserving_fst.comp (measurePreserving_snd (μ := N n)))).map_eq
      exact h.comp ((show MeasurePreserving Prod.fst (D.law (N n)) _ from ⟨measurable_fst,rfl⟩).comp measurePreserving_fst)
    obtain ⟨iA,vA⟩ := avg_input_sq (ξ := fun ω : Ω n => fun j => (ω.1.1 j).1) mp cy.measurable my
    obtain ⟨iB,vB⟩ := stateEnergy (πL := πL) (πR := πR) (D := D) (N n) Z.hα (Z.hnp n)
    let A := fun ω : Ω n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, Y ((ω.1.1 j).1)
    let B := fun ω : Ω n => ‖(S.pop.inst S.pop.fp ω.1.1 ω.1.2).core.X (Frozen.Core.thS 1 ω.2)‖ ^ 2 / Fintype.card (ι n)
    let U := fun ω : Ω n => 3 * C ^ 2 * (1 + A ω ^ 2 + 1 ^ 2 * B ω ^ 2)
    have hp : ∀ ω, X n ω ^ 2 ≤ U ω := fun ω => by
      have hn : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.2 Fintype.card_pos
      have ha0 := Z.hα
      have he : |X n ω| ≤ C * (1 + A ω + 1 * B ω) := by
        unfold X
        rw [integral_empM' _ hf, abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
        have hrow : ∀ j : ι n, |f (S.pop.pairJL a ω j)| ≤
            C * (1 + (Y (ω.1.1 j).1 + ‖S.pop.rows ω (Sum.inl j)‖ ^ 2)) := fun j => by
          refine (hb _).trans (mul_le_mul_of_nonneg_left (add_le_add_right
            ((norm_prod_sq (S.pop.pairJL a ω j)).trans (add_le_add_left ?_ _)) _) hC)
          exact single_le_sum (f := fun p => ‖a ((ω.1.1 j).1,p)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (ω.1.1 j).2)
        refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _ |>.trans
          (sum_le_sum fun j _ => hrow j)) (inv_nonneg.2 hn.le)).trans ?_
        have hr : (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, ‖S.pop.rows ω (Sum.inl j)‖ ^ 2 ≤ 1 * B ω := by
          unfold B
          rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
          rw [one_mul, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) (inv_nonneg.2 hn.le)
        simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        unfold A
        rw [mul_left_comm, mul_add _ (_ * 1), inv_mul_cancel_left₀ hn.ne']
        exact mul_le_mul_of_nonneg_left (by linarith only [hr]) hC
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
      unfold U
      rw [mul_pow, mul_comm 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1 - A ω), sq_nonneg (1 - 1 * B ω), sq_nonneg (A ω - 1 * B ω)]) (sq_nonneg _)
    have iu : Integrable U (Pr n) := (((integrable_const 1).add iA).add (iB.const_mul _)).const_mul _
    have hi := iu.mono' ((mx n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp ω)
    refine ⟨hi,(integral_mono hi iu hp).trans ?_⟩
    unfold U
    rw [integral_const_mul, integral_add (show Integrable (fun ω => 1 + A ω ^ 2) (Pr n) from (integrable_const 1).add iA) (show Integrable (fun ω => 1 ^ 2 * B ω ^ 2) (Pr n) from iB.const_mul _),
      integral_add (integrable_const 1) (show Integrable (fun ω => A ω ^ 2) (Pr n) from iA), integral_const_mul, integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right vA _) (mul_le_mul_of_nonneg_left vB (sq_nonneg _))) (by positivity)
  exact convL1_of_sq (Pr := Pr) (fun _ => inferInstance) mx (fun n => (H n).1) (fun n => (H n).2)
    (quadL (D := D) (N := N) Z hM hN ha hm hf hc hC hb)
theorem meanQuadR (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]
    (hN : Freqs πL πR N) (ha : Continuous a) (hm : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μw)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(D.sgd πL πR).pop.limJRj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :

    Tendsto (fun n => ∫ ω, |(∫ x, f x ∂(empM fun j : κ n => (D.sgd πL πR).pop.pairJR a ω j)) -
      ∫ x, f x ∂(D.sgd πL πR).pop.limJRj a| ∂(D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))) atTop (𝓝 0) := by
  have := D.py
  have := D.pw
  let S := D.sgd πL πR
  let Ω := fun n => ((ι n → Inp M) × (κ n → Inp M)) × (Fin (NC (ι n) (κ n) (SK M) + 1) → ℝ)
  let Pr := fun n => (D.law (N n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
  let X := fun n (ω : Ω n) => ∫ x, f x ∂(empM fun j : κ n => S.pop.pairJR a ω j)
  have mx : ∀ n, Measurable (X n) := fun n => by
    simp only [X, integral_empM' _ hf]
    exact (Finset.measurable_sum _ fun j _ => hf.comp (measR S ha j)).const_mul _
  let Y := fun y => ∑ p, ‖a (y,p)‖ ^ 2
  have my : MemLp Y 2 D.μw := memLp_finsetSum univ fun p _ => hm p
  have cy : Continuous Y := continuous_finsetSum _ fun p _ =>
    ((ha.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
  have H : ∀ n, Integrable (fun ω => X n ω ^ 2) (Pr n) ∧
      ∫ ω, X n ω ^ 2 ∂Pr n ≤ 3 * C ^ 2 * (1 + (∫ y, Y y ^ 2 ∂D.μw) + D.α ^ 2 * stateBound D πL πR) := fun n => by
    let PP := (N n).prod ((Measure.pi fun _ : ι n => D.μy).prod (Measure.pi fun _ : κ n => D.μw))
    have hz : MeasurePreserving zip PP (D.law (N n)) := ⟨measurable_zip,rfl⟩
    have mp : ∀ j : κ n, MeasurePreserving (fun ω : Ω n => (ω.1.2 j).1) (Pr n) D.μw := fun j => by
      have h : MeasurePreserving (fun q : (κ n → Inp M) => (q j).1) ((D.law (N n)).map Prod.snd) D.μw := by
        refine ⟨measurable_fst.comp (measurable_pi_apply _), ?_⟩
        rw [← hz.map_eq, Measure.map_map measurable_snd hz.measurable,
          Measure.map_map (show Measurable (fun q : (κ n → Inp M) => (q j).1) from measurable_fst.comp (measurable_pi_apply _)) (measurable_snd.comp hz.measurable)]
        exact ((measurePreserving_eval (fun _ => D.μw) j).comp
          (measurePreserving_snd.comp (measurePreserving_snd (μ := N n)))).map_eq
      exact h.comp ((show MeasurePreserving Prod.snd (D.law (N n)) _ from ⟨measurable_snd,rfl⟩).comp measurePreserving_fst)
    obtain ⟨iA,vA⟩ := avg_input_sq (ξ := fun ω : Ω n => fun j => (ω.1.2 j).1) mp cy.measurable my
    obtain ⟨iB,vB⟩ := stateEnergy (πL := πL) (πR := πR) (D := D) (N n) Z.hα (Z.hnp n)
    let A := fun ω : Ω n => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, Y ((ω.1.2 j).1)
    let B := fun ω : Ω n => ‖(S.pop.inst S.pop.fp ω.1.1 ω.1.2).core.X (Frozen.Core.thS 1 ω.2)‖ ^ 2 / Fintype.card (ι n)
    let U := fun ω : Ω n => 3 * C ^ 2 * (1 + A ω ^ 2 + D.α ^ 2 * B ω ^ 2)
    have hp : ∀ ω, X n ω ^ 2 ≤ U ω := fun ω => by
      have hn : (0 : ℝ) < Fintype.card (κ n) := Nat.cast_pos.2 Fintype.card_pos
      have ha0 := Z.hα
      have he : |X n ω| ≤ C * (1 + A ω + D.α * B ω) := by
        unfold X
        rw [integral_empM' _ hf, abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
        have hrow : ∀ j : κ n, |f (S.pop.pairJR a ω j)| ≤
            C * (1 + (Y (ω.1.2 j).1 + ‖S.pop.rows ω (Sum.inr j)‖ ^ 2)) := fun j => by
          refine (hb _).trans (mul_le_mul_of_nonneg_left (add_le_add_right
            ((norm_prod_sq (S.pop.pairJR a ω j)).trans (add_le_add_left ?_ _)) _) hC)
          exact single_le_sum (f := fun p => ‖a ((ω.1.2 j).1,p)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (ω.1.2 j).2)
        refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _ |>.trans
          (sum_le_sum fun j _ => hrow j)) (inv_nonneg.2 hn.le)).trans ?_
        have hr : (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, ‖S.pop.rows ω (Sum.inr j)‖ ^ 2 ≤ D.α * B ω := by
          unfold B
          rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
          rw [Z.hnp n, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ ha0.ne', div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) (inv_nonneg.2 hn.le)
        simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        unfold A
        rw [mul_left_comm, mul_add _ (_ * 1), inv_mul_cancel_left₀ hn.ne']
        exact mul_le_mul_of_nonneg_left (by linarith only [hr]) hC
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
      unfold U
      rw [mul_pow, mul_comm 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1 - A ω), sq_nonneg (1 - D.α * B ω), sq_nonneg (A ω - D.α * B ω)]) (sq_nonneg _)
    have iu : Integrable U (Pr n) := (((integrable_const 1).add iA).add (iB.const_mul _)).const_mul _
    have hi := iu.mono' ((mx n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp ω)
    refine ⟨hi,(integral_mono hi iu hp).trans ?_⟩
    unfold U
    rw [integral_const_mul, integral_add (show Integrable (fun ω => 1 + A ω ^ 2) (Pr n) from (integrable_const 1).add iA) (show Integrable (fun ω => D.α ^ 2 * B ω ^ 2) (Pr n) from iB.const_mul _),
      integral_add (integrable_const 1) (show Integrable (fun ω => A ω ^ 2) (Pr n) from iA), integral_const_mul, integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right vA _) (mul_le_mul_of_nonneg_left vB (sq_nonneg _))) (by positivity)
  exact convL1_of_sq (Pr := Pr) (fun _ => inferInstance) mx (fun n => (H n).1) (fun n => (H n).2)
    (quadR (D := D) (N := N) Z hM hN ha hm hf hc hC hb)

/-- Conditional comparison to the moving empirical-pattern prediction.
Continuity is only required almost everywhere at cluster laws. -/
theorem movingMeanL (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    (hj : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μy)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (ha : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      Tendsto (fun k => l1 (emp (s (m k))) πL) atTop (𝓝 0) →
      Tendsto (fun k => l1 (emp (c (m k))) πR) atTop (𝓝 0) →
      ∀ᵐ x ∂(D.sgd πL πR).pop.limJLj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2))
    : Tendsto (fun n => ∫ ω, |(∫ x, f x ∂(empM fun j : ι n =>
        (D.sgd (emp (s n)) (emp (c n))).pop.pairJL a ω j)) -
        ∫ x, f x ∂(D.sgd (emp (s n)) (emp (c n))).pop.limJLj a|
        ∂(D.law (Measure.dirac (s n, c n))).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  let m : ℕ → ℕ := fun k => ns (φ (φ' k))
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have hc := ha m hmt _ _ hvl2 hvl2'
  have h1 := meanQuadL (D := D) (N := fun k => Measure.dirac (s (m k), c (m k))) Z' hM hF hj hmom hf hc hC hb
  have := limJLj_prob (P := (D.sgd (mkπ v) (mkπ v')).pop) hj
  have h2 := W2.tendsto_integral_of_W2_ae (μ := (D.sgd (mkπ v) (mkπ v')).pop.limJLj a)
    (ν := fun k => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.limJLj a)
    (fun k => limJLj_prob (P := (D.sgd (emp (s (m k))) (emp (c (m k)))).pop) hj)
    (secondL (D := D) (πL := mkπ v) (πR := mkπ v') hj hmom)
    (fun k => secondL (D := D) (πL := emp (s (m k))) (πR := emp (c (m k))) hj hmom)
    (jointContL Z hM hj hmom hvl2 hvl2') hf hc hC hb
  have h3 := h1.add (h2.sub (tendsto_const_nhds (x := ∫ x, f x ∂(D.sgd (mkπ v) (mkπ v')).pop.limJLj a))).abs
  rw [sub_self, abs_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun k => integral_nonneg fun _ => abs_nonneg _) fun k => ?_
  simp only
  have he : ∀ ω : ((ι (m k) → Inp M) × (κ (m k) → Inp M)) × (Fin (NC (ι (m k)) (κ (m k)) (SK M) + 1) → ℝ), (fun j : ι (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJL a ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJL a ω j := fun ω => funext fun j => agreeL (D := D) a ω j
  refine le_trans ?_ (shift ((D.law (Measure.dirac (s (m k), c (m k)))).prod (gaussPi (NC (ι (m k)) (κ (m k)) (SK M) + 1)))
    (fun ω => ∫ x, f x ∂(empM fun j : ι (m k) => (D.sgd (mkπ v) (mkπ v')).pop.pairJL a ω j)) ?_ _ _)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards with ω
    rw [he ω]
  · simp only [integral_empM' _ hf]
    exact (Finset.measurable_sum _ fun j _ =>
      hf.comp (measL (D.sgd (mkπ v) (mkπ v')) hj j)).const_mul _

/-- Conditional comparison to the moving empirical-pattern prediction.
Continuity is only required almost everywhere at cluster laws. -/
theorem movingMeanR (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    (hj : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μw)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (ha : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      Tendsto (fun k => l1 (emp (s (m k))) πL) atTop (𝓝 0) →
      Tendsto (fun k => l1 (emp (c (m k))) πR) atTop (𝓝 0) →
      ∀ᵐ x ∂(D.sgd πL πR).pop.limJRj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2))
    : Tendsto (fun n => ∫ ω, |(∫ x, f x ∂(empM fun j : κ n =>
        (D.sgd (emp (s n)) (emp (c n))).pop.pairJR a ω j)) -
        ∫ x, f x ∂(D.sgd (emp (s n)) (emp (c n))).pop.limJRj a|
        ∂(D.law (Measure.dirac (s n, c n))).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  let m : ℕ → ℕ := fun k => ns (φ (φ' k))
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have hc := ha m hmt _ _ hvl2 hvl2'
  have h1 := meanQuadR (D := D) (N := fun k => Measure.dirac (s (m k), c (m k))) Z' hM hF hj hmom hf hc hC hb
  have := limJRj_prob (P := (D.sgd (mkπ v) (mkπ v')).pop) hj
  have h2 := W2.tendsto_integral_of_W2_ae (μ := (D.sgd (mkπ v) (mkπ v')).pop.limJRj a)
    (ν := fun k => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.limJRj a)
    (fun k => limJRj_prob (P := (D.sgd (emp (s (m k))) (emp (c (m k)))).pop) hj)
    (secondR (D := D) (πL := mkπ v) (πR := mkπ v') hj hmom)
    (fun k => secondR (D := D) (πL := emp (s (m k))) (πR := emp (c (m k))) hj hmom)
    (jointContR Z hM hj hmom hvl2 hvl2') hf hc hC hb
  have h3 := h1.add (h2.sub (tendsto_const_nhds (x := ∫ x, f x ∂(D.sgd (mkπ v) (mkπ v')).pop.limJRj a))).abs
  rw [sub_self, abs_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun k => integral_nonneg fun _ => abs_nonneg _) fun k => ?_
  simp only
  have he : ∀ ω : ((ι (m k) → Inp M) × (κ (m k) → Inp M)) × (Fin (NC (ι (m k)) (κ (m k)) (SK M) + 1) → ℝ), (fun j : κ (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJR a ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJR a ω j := fun ω => funext fun j => agreeR (D := D) a ω j
  refine le_trans ?_ (shift ((D.law (Measure.dirac (s (m k), c (m k)))).prod (gaussPi (NC (ι (m k)) (κ (m k)) (SK M) + 1)))
    (fun ω => ∫ x, f x ∂(empM fun j : κ (m k) => (D.sgd (mkπ v) (mkπ v')).pop.pairJR a ω j)) ?_ _ _)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards with ω
    rw [he ω]
  · simp only [integral_empM' _ hf]
    exact (Finset.measurable_sum _ fun j _ =>
      hf.comp (measR (D.sgd (mkπ v) (mkπ v')) hj j)).const_mul _

theorem movingProbL (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    (hj : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μy)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (ha : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      Tendsto (fun k => l1 (emp (s (m k))) πL) atTop (𝓝 0) →
      Tendsto (fun k => l1 (emp (c (m k))) πR) atTop (𝓝 0) →
      ∀ᵐ x ∂(D.sgd πL πR).pop.limJLj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (D.law (Measure.dirac (s n, c n))).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ε ≤ |(∫ x, f x ∂(empM fun j : ι n =>
        (D.sgd (emp (s n)) (emp (c n))).pop.pairJL a ω j)) -
        ∫ x, f x ∂(D.sgd (emp (s n)) (emp (c n))).pop.limJLj a|}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  let m : ℕ → ℕ := fun k => ns (φ (φ' k))
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have hc := ha m hmt _ _ hvl2 hvl2'
  have h1 := quadL (D := D) (N := fun k => Measure.dirac (s (m k), c (m k))) Z' hM hF hj hmom hf hc hC hb _ (half_pos hε)
  have := limJLj_prob (P := (D.sgd (mkπ v) (mkπ v')).pop) hj
  have h2 := W2.tendsto_integral_of_W2_ae (μ := (D.sgd (mkπ v) (mkπ v')).pop.limJLj a)
    (ν := fun k => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.limJLj a)
    (fun k => limJLj_prob (P := (D.sgd (emp (s (m k))) (emp (c (m k)))).pop) hj)
    (secondL (D := D) (πL := mkπ v) (πR := mkπ v') hj hmom)
    (fun k => secondL (D := D) (πL := emp (s (m k))) (πR := emp (c (m k))) hj hmom)
    (jointContL Z hM hj hmom hvl2 hvl2') hf hc hC hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h2.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with k hk
  rw [Real.dist_eq] at hk
  refine measure_mono fun ω hω => ?_
  have ht : (fun j : ι (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJL a ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJL a ω j := funext fun j => agreeL (D := D) a ω j
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [ht] at hω
  exact (show ∀ a b c : ℝ, ε ≤ |a - b| → |b - c| < ε / 2 → ε / 2 ≤ |a - c| from
    fun a b c h₁ h₂ => by linarith [abs_sub_le a c b, abs_sub_comm b c]) _ _ _ hω hk

theorem movingProbR (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    (hj : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μw)
    {f : E × EuclideanSpace ℝ (SK M) → ℝ} (hf : Measurable f)
    (ha : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      Tendsto (fun k => l1 (emp (s (m k))) πL) atTop (𝓝 0) →
      Tendsto (fun k => l1 (emp (c (m k))) πR) atTop (𝓝 0) →
      ∀ᵐ x ∂(D.sgd πL πR).pop.limJRj a, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (D.law (Measure.dirac (s n, c n))).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ε ≤ |(∫ x, f x ∂(empM fun j : κ n =>
        (D.sgd (emp (s n)) (emp (c n))).pop.pairJR a ω j)) -
        ∫ x, f x ∂(D.sgd (emp (s n)) (emp (c n))).pop.limJRj a|}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  let m : ℕ → ℕ := fun k => ns (φ (φ' k))
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have hc := ha m hmt _ _ hvl2 hvl2'
  have h1 := quadR (D := D) (N := fun k => Measure.dirac (s (m k), c (m k))) Z' hM hF hj hmom hf hc hC hb _ (half_pos hε)
  have := limJRj_prob (P := (D.sgd (mkπ v) (mkπ v')).pop) hj
  have h2 := W2.tendsto_integral_of_W2_ae (μ := (D.sgd (mkπ v) (mkπ v')).pop.limJRj a)
    (ν := fun k => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.limJRj a)
    (fun k => limJRj_prob (P := (D.sgd (emp (s (m k))) (emp (c (m k)))).pop) hj)
    (secondR (D := D) (πL := mkπ v) (πR := mkπ v') hj hmom)
    (fun k => secondR (D := D) (πL := emp (s (m k))) (πR := emp (c (m k))) hj hmom)
    (jointContR Z hM hj hmom hvl2 hvl2') hf hc hC hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h2.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with k hk
  rw [Real.dist_eq] at hk
  refine measure_mono fun ω hω => ?_
  have ht : (fun j : κ (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJR a ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJR a ω j := funext fun j => agreeR (D := D) a ω j
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [ht] at hω
  exact (show ∀ a b c : ℝ, ε ≤ |a - b| → |b - c| < ε / 2 → ε / 2 ≤ |a - c| from
    fun a b c h₁ h₂ => by linarith [abs_sub_le a c b, abs_sub_comm b c]) _ _ _ hω hk

end GaussianComparison.MSR.MaskPop
