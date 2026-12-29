import GaussianComparison.MSR.JointLawS
import GaussianComparison.MSR.MaskCont
import GaussianComparison.MSR.MaskUnif

open MeasureTheory ProbabilityTheory Filter Topology Finset GaussianComparison.Gauss
open GaussianComparison.Bridge
noncomputable section
namespace GaussianComparison.MSR.MaskPop
open SGDPop PopProb
set_option maxHeartbeats 145000
variable {M : ℕ} {D : MaskPop}
variable {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]

section Single
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]

def stateBound (D : MaskPop) (πL πR : Measure (Pat M))
    [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] :=
  let P := (D.sgd πL πR).pop
  (1 + (2 * ∫ y, D.hL M y ^ 2 ∂D.μy + 2 * P.α⁻¹ ^ 2 * ∫ w, D.hR M w ^ 2 ∂D.μw)) * P.UC P.fp

-- The reference population stays fixed. Only the input distribution varies.
lemma stateEnergy (N : Measure ((ι → Pat M) × (κ → Pat M))) [IsProbabilityMeasure N]
    (hα : 0 < D.α) (hnp : (Fintype.card ι : ℝ) = D.α * Fintype.card κ) :
    let S := D.sgd πL πR
    let B := fun ω : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ) => ‖(S.pop.inst S.pop.fp ω.1.1 ω.1.2).core.X (Frozen.Core.thS 1 ω.2)‖ ^ 2 / Fintype.card ι
    Integrable (fun ω => B ω ^ 2) ((D.law N).prod (gaussPi (NC ι κ (SK M) + 1))) ∧
    ∫ ω, B ω ^ 2 ∂(D.law N).prod (gaussPi (NC ι κ (SK M) + 1)) ≤ stateBound D πL πR := by
  intro S B
  have := D.py
  have := D.pw
  let P := S.pop
  let Q := P.cst hα 0 hnp (one_le_card ι)
  let PP := N.prod ((Measure.pi fun _ : ι => D.μy).prod (Measure.pi fun _ : κ => D.μw))
  let G := gaussPi (NC ι κ (SK M) + 1)
  let A := ((ι → Pat M) × (κ → Pat M)) × ((ι → ℝ) × (κ → ℝ))
  let push := fun q : A × (Fin (NC ι κ (SK M) + 1) → ℝ) => (zip q.1, q.2)
  have mp : MeasurePreserving push (PP.prod G) ((D.law N).prod (gaussPi (NC ι κ (SK M) + 1))) := by
    have hz : MeasurePreserving zip PP (D.law N) := ⟨measurable_zip,rfl⟩
    exact (hz.prod (MeasurePreserving.id _))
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
  have hprod := iB.mul_prod u1
  have hle : ∀ q : A × (Fin (NC ι κ (SK M) + 1) → ℝ), B (push q) ^ 2 ≤
      ((1 + (2 * aL q.1 ^ 2 + 2 * P.α⁻¹ ^ 2 * aR q.1 ^ 2)) * P.Ux P.fp q.2) := by
    intro q
    refine (P.X4_le P.fp (Q := Q) rfl (zip q.1).1 (zip q.1).2 (s := 1)
      ⟨zero_le_one, le_rfl⟩ q.2).trans (mul_le_mul_of_nonneg_right ?_ (by unfold Ux; positivity))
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
    (((P.continuous_X P.fp).norm.pow 2).div_const _).measurable.pow_const 2
  have hi := hprod.mono' (mB.comp mp.measurable).aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle q)
  refine ⟨(mp.integrable_comp mB.aestronglyMeasurable).1 hi, ?_⟩
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mB.aestronglyMeasurable]
  refine (integral_mono hi hprod hle).trans ?_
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
  unfold stateBound
  refine mul_le_mul ?_ u2 hU0 (by linarith only [hb0])
  have := mul_le_mul_of_nonneg_left vR (show 0 ≤ 2 * P.α⁻¹ ^ 2 by positivity)
  linarith only [vL, this]

end Single


end GaussianComparison.MSR.MaskPop
