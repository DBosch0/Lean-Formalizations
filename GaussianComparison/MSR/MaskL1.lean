import GaussianComparison.MSR.JointLawS
import GaussianComparison.MSR.MaskCont
import GaussianComparison.MSR.MaskUnif

open MeasureTheory ProbabilityTheory Filter Topology Finset GaussianComparison.Gauss
open GaussianComparison.Bridge
noncomputable section
namespace GaussianComparison.MSR.MaskPop
open SGDPop PopProb
set_option maxHeartbeats 360000
variable {M : ℕ} {D : MaskPop}
variable {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]

section Single
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]

private def bound (D : MaskPop) (πL πR : Measure (Pat M))
    [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] :=
  let P := (D.sgd πL πR).pop
  (1 + (2 * ∫ y, D.hL M y ^ 2 ∂D.μy + 2 * P.α⁻¹ ^ 2 * ∫ w, D.hR M w ^ 2 ∂D.μw)) * P.UC P.fp

-- The reference population stays fixed. Only the input distribution varies.
private lemma energy (N : Measure ((ι → Pat M) × (κ → Pat M))) [IsProbabilityMeasure N]
    (hα : 0 < D.α) (hnp : (Fintype.card ι : ℝ) = D.α * Fintype.card κ) :
    let S := D.sgd πL πR
    let B := fun ω : Ωs ι κ M => (Fintype.card κ : ℝ)⁻¹ * ∑ j, ‖S.trv ω j‖ ^ 2
    Integrable (fun ω => B ω ^ 2) (Ps ι κ (D.law N)) ∧
    ∫ ω, B ω ^ 2 ∂Ps ι κ (D.law N) ≤ D.α ^ 2 * bound D πL πR := by
  intro S B
  have := D.py
  have := D.pw
  let P := S.pop
  let Q := P.cst hα 0 hnp (one_le_card ι)
  let PP := N.prod ((Measure.pi fun _ : ι => D.μy).prod (Measure.pi fun _ : κ => D.μw))
  let G := gaussPi (NC ι κ (SK M) + 1)
  let A := ((ι → Pat M) × (κ → Pat M)) × ((ι → ℝ) × (κ → ℝ))
  let push := fun q : A × (Fin (NC ι κ (SK M) + 1) → ℝ) => Ts (zip q.1, q.2)
  have mp : MeasurePreserving push (PP.prod G) (Ps ι κ (D.law N)) := by
    have hz : MeasurePreserving zip PP (D.law N) := ⟨measurable_zip,rfl⟩
    exact (mp_Ts (D.law N)).comp (hz.prod (MeasurePreserving.id _))
  have hc : Continuous (fun y => D.G.lp y 0) :=
    D.hl0.comp (continuous_id.prodMk continuous_const)
  have ml : Measurable (D.hL M) := by unfold hL; fun_prop
  have mr : Measurable (D.hR M) := by unfold hR; fun_prop
  obtain ⟨iL, vL⟩ := avg_input_sq (Pr := PP) (ξ := fun w : A => w.2.1)
    (fun i => (measurePreserving_eval (fun _ => D.μy) i).comp
      (measurePreserving_fst.comp measurePreserving_snd)) ml D.hL_mem
  obtain ⟨iR, vR⟩ := avg_input_sq (Pr := PP) (ξ := fun w : A => w.2.2)
    (fun i => (measurePreserving_eval (fun _ => D.μw) i).comp
      (measurePreserving_snd.comp measurePreserving_snd)) mr D.hR_mem
  let aL := fun w : A => (Fintype.card ι : ℝ)⁻¹ * ∑ i, D.hL M (w.2.1 i)
  let aR := fun w : A => (Fintype.card κ : ℝ)⁻¹ * ∑ i, D.hR M (w.2.2 i)
  obtain ⟨u1,u2⟩ := P.Ux_moment (Q := Q) P.fp rfl
  have iL2 : Integrable (fun w => 2 * aL w ^ 2) PP := iL.const_mul 2
  have iR2 : Integrable (fun w => 2 * P.α⁻¹ ^ 2 * aR w ^ 2) PP := iR.const_mul _
  have iS : Integrable (fun w => 2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2) PP := iL2.add iR2
  have iB : Integrable (fun w => 1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) PP :=
    (integrable_const 1).add iS
  have hprod := (iB.mul_prod u1).const_mul (D.α ^ 2)
  have hle : ∀ q : A × (Fin (NC ι κ (SK M) + 1) → ℝ), B (push q) ^ 2 ≤
      D.α ^ 2 * ((1 + (2 * aL q.1 ^ 2 + 2 * P.α⁻¹ ^ 2 * aR q.1 ^ 2)) * P.Ux P.fp q.2) := by
    intro q
    let x := (P.inst P.fp (zip q.1).1 (zip q.1).2).core.X (Frozen.Core.thS 1 q.2)
    have h1 : ∑ j, ‖S.trv (push q) j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sum_norm_rowL_sq, Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _) (sum_le_sum fun j _ => ?_)
      unfold push
      rw [trv_Ts]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_πs_le (S.pop.rows (zip q.1, q.2) (Sum.inr j))) 2
    have he : B (push q) ≤ D.α * (‖x‖ ^ 2 / Fintype.card ι) := by
      refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))).trans (le_of_eq ?_)
      rw [hnp]; field_simp
    have h0 : 0 ≤ B (push q) := by unfold B; positivity
    refine (pow_le_pow_left₀ h0 he 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ((P.X4_le P.fp (Q := Q) rfl (zip q.1).1 (zip q.1).2 (s := 1)
      ⟨zero_le_one, le_rfl⟩ q.2).trans (mul_le_mul_of_nonneg_right ?_ (by unfold Ux; positivity))) (sq_nonneg _)
    have hg : ‖(P.inst P.fp (zip q.1).1 (zip q.1).2).base.gf 0‖ ^ 2 / Fintype.card ι ≤
        aL q.1 + P.α⁻¹ * aR q.1 := by
      rw [P.gf0_sq]
      refine (div_le_div_of_nonneg_right (add_le_add
        (sum_le_sum fun i _ => D.g_le_L πL πR ((zip q.1).1 i))
        (sum_le_sum fun j _ => D.g_le_R πL πR ((zip q.1).2 j))) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      change (∑ i, D.hL M (q.1.2.1 i) + ∑ j, D.hR M (q.1.2.2 j)) / _ = _
      unfold aL aR
      have e : (Fintype.card ι : ℝ) = P.α * Fintype.card κ := hnp
      rw [e]; field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) hg 2, sq_nonneg (aL q.1 - P.α⁻¹ * aR q.1)]
  have mB : Measurable (fun ω => B ω ^ 2) :=
    ((Finset.measurable_sum _ fun j _ => (S.continuous_trv j).norm.measurable.pow_const 2).const_mul _).pow_const 2
  have hi := hprod.mono' (mB.comp mp.measurable).aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle q)
  refine ⟨(mp.integrable_comp mB.aestronglyMeasurable).1 hi, ?_⟩
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mB.aestronglyMeasurable]
  refine (integral_mono hi hprod hle).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have e0 := integral_prod_mul (μ := PP) (ν := gaussPi (NC ι κ (SK M) + 1))
    (fun w => 1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) (P.Ux (ι := ι) (κ := κ) P.fp)
  refine (le_of_eq e0).trans ?_
  have e1 : ∫ w, (1 + (2 * aL w ^ 2 + 2 * P.α⁻¹ ^ 2 * aR w ^ 2)) ∂PP =
      1 + (2 * ∫ w, aL w ^ 2 ∂PP + 2 * P.α⁻¹ ^ 2 * ∫ w, aR w ^ 2 ∂PP) := by
    rw [integral_add (integrable_const 1) iS, integral_add iL2 iR2, integral_const_mul, integral_const_mul]
    simp
    rfl
  rw [e1]
  have hU0 : 0 ≤ ∫ g, P.Ux (ι := ι) (κ := κ) P.fp g ∂(gaussPi (NC ι κ (SK M) + 1)) :=
    integral_nonneg fun g => by unfold Ux; positivity
  have hb0 : 0 ≤ 2 * ∫ ξ, D.hL M ξ ^ 2 ∂D.μy + 2 * P.α⁻¹ ^ 2 * ∫ ς, D.hR M ς ^ 2 ∂D.μw := by
    have a1 := integral_nonneg (μ := D.μy) fun ξ => sq_nonneg (D.hL M ξ)
    have a2 := integral_nonneg (μ := D.μw) fun ξ => sq_nonneg (D.hR M ξ)
    positivity
  unfold bound
  refine mul_le_mul ?_ u2 hU0 (by linarith only [hb0])
  have := mul_le_mul_of_nonneg_left vR (show 0 ≤ 2 * P.α⁻¹ ^ 2 by positivity)
  linarith only [vL, this]

end Single

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

/-- The empirical quadratic test converges in mean absolute error even when
the masks are dependent. The fourth moment estimate uses only the input laws. -/
theorem masks_quad_L1_ae (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]
    (hN : Freqs πL πR N) {f : EuclideanSpace ℝ (TI M) → ℝ}
    (hf : Measurable f) (ha : ∀ᵐ x ∂(D.sgd πL πR).dmft, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun n => ∫ ω, |(∫ x, f x ∂(empM fun j : κ n => (D.sgd πL πR).trv ω j)) -
        ∫ x, f x ∂(D.sgd πL πR).dmft| ∂Ps (ι n) (κ n) (D.law (N n))) atTop (𝓝 0) := by
  let S := D.sgd πL πR
  let X := fun n (ω : Ωs (ι n) (κ n) M) => ∫ x, f x ∂(empM fun j : κ n => S.trv ω j)
  have hm : ∀ n, Measurable (X n) := fun n => by
    simp only [X, integral_empM' _ hf]
    exact (Finset.measurable_sum _ fun j _ => hf.comp (S.continuous_trv j).measurable).const_mul _
  let Pr := fun n => Ps (ι n) (κ n) (D.law (N n))
  have H : ∀ n, Integrable (fun ω => X n ω ^ 2) (Pr n) ∧
      ∫ ω, X n ω ^ 2 ∂Pr n ≤ 2 * C ^ 2 * (1 + D.α ^ 2 * bound D πL πR) := fun n => by
    obtain ⟨iB,vB⟩ := energy (πL := πL) (πR := πR) (D := D) (N n) Z.hα (Z.hnp n)
    let B := fun ω : Ωs (ι n) (κ n) M => (Fintype.card (κ n) : ℝ)⁻¹ * ∑ j, ‖S.trv ω j‖ ^ 2
    have hpt : ∀ ω, X n ω ^ 2 ≤ 2 * C ^ 2 * (1 + B ω ^ 2) := fun ω => by
      have hn : (0 : ℝ) < Fintype.card (κ n) := Nat.cast_pos.2 Fintype.card_pos
      have he : |X n ω| ≤ C * (1 + B ω) := by
        unfold X
        rw [integral_empM' _ hf, abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
        refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hb _)) (inv_nonneg.2 hn.le)).trans (le_of_eq ?_)
        simp only [B, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (by nlinarith [sq_nonneg (C * (1 - B ω))])
    have iD : Integrable (fun ω => 2 * C ^ 2 * (1 + B ω ^ 2)) (Pr n) :=
      ((integrable_const 1).add iB).const_mul _
    have hi := iD.mono' ((hm n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hi, (integral_mono hi iD hpt).trans ?_⟩
    rw [integral_const_mul, integral_add (integrable_const 1) iB, integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right vB _) (by positivity)
  exact convL1_of_sq (Pr := Pr) (fun _ => inferInstance) hm (fun n => (H n).1) (fun n => (H n).2)
    (masks_quad_ae Z hM hN hf ha hC hb)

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

private lemma dmft_second (S : SGDPop M) : ∫⁻ x, ‖x‖ₑ ^ 2 ∂S.dmft ≠ ⊤ := by
  have hi := S.integrable_sq_dmft.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hi
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun x => ?_) hi)
  rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Conditional comparison to the moving empirical-pattern prediction.
Continuity is only required almost everywhere at cluster laws. -/
theorem any_masks_quad_L1_ae (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    {f : EuclideanSpace ℝ (SGDPop.TI M) → ℝ} (hf : Measurable f)
    (ha : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      ∀ (πL πR : Measure (Pat M)) [IsProbabilityMeasure πL] [IsProbabilityMeasure πR],
      Tendsto (fun k => l1 (emp (s (m k))) πL) atTop (𝓝 0) →
      Tendsto (fun k => l1 (emp (c (m k))) πR) atTop (𝓝 0) →
      ∀ᵐ x ∂(D.sgd πL πR).dmft, ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2))
    : Tendsto (fun n => ∫ ω, |(∫ x, f x ∂(empM fun j : κ n =>
        (D.sgd (emp (s n)) (emp (c n))).trv ω j)) -
        ∫ x, f x ∂(D.sgd (emp (s n)) (emp (c n))).dmft|
        ∂Ps (ι n) (κ n) (D.law (Measure.dirac (s n, c n)))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  set m : ℕ → ℕ := fun k => ns (φ (φ' k)) with hm
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have hc := ha m hmt _ _ hvl2 hvl2'
  have h1 := masks_quad_L1_ae Z' hM hF hf hc hC hb
  have h2 := W2.tendsto_integral_of_W2_ae (fun _ => inferInstance)
    (dmft_second _) (fun _ => dmft_second _) (dmft_cont Z hM hvl2 hvl2') hf hc hC hb
  have h3 := h1.add (h2.sub (tendsto_const_nhds (x := ∫ x, f x ∂(D.sgd (mkπ v) (mkπ v')).dmft))).abs
  rw [sub_self, abs_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun k => integral_nonneg fun _ => abs_nonneg _) fun k => ?_
  simp only
  have he : ∀ ω : Ωs (ι (m k)) (κ (m k)) M, (fun j : κ (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).trv ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).trv ω j := fun ω => funext fun j => D.trv_congr ω j
  refine le_trans ?_ (shift (Ps (ι (m k)) (κ (m k)) (D.law (Measure.dirac (s (m k), c (m k)))))
    (fun ω => ∫ x, f x ∂(empM fun j : κ (m k) => (D.sgd (mkπ v) (mkπ v')).trv ω j)) ?_ _ _)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards with ω
    rw [he ω]
  · simp only [integral_empM' _ hf]
    exact (Finset.measurable_sum _ fun j _ =>
      hf.comp ((D.sgd (mkπ v) (mkπ v')).continuous_trv j).measurable).const_mul _

end GaussianComparison.MSR.MaskPop
