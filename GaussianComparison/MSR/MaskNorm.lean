import GaussianComparison.MSR.MaskWeight
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory
open GaussianComparison.Bridge GaussianComparison.Annealed
open GaussianComparison.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 360000

namespace GaussianComparison.MSR


noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)

def weightB (μ ν : Measure ℝ) (α : ℝ) (q : ℕ) (f g : ℝ → ℝ) :=
  Real.sqrt (2 * (2 ^ (2*q) * (1 + 2 ^ q * (1 + |∫ x, f x ∂μ| + α⁻¹ ^ q * (1 + |∫ x, g x ∂ν|)))))

def weightA (μ ν : Measure ℝ) (α : ℝ) (f g : ℝ → ℝ) :=
  Real.sqrt (2 * (3 * c4 μ f) + 2 * (3 * c4 ν g) * α ^ 2)

/-- The normalised input norm meets the weight condition. The constants
involve only scalar moments and the aspect ratio. -/
theorem normWeight (Q : Consts ι κ) (q : ℕ) {h k : ℝ → ℝ} (mh : Measurable h) (mk : Measurable k)
    (ih : MemLp (fun x => h x ^ (2*q)) 4 μ) (ik : MemLp (fun x => k x ^ (2*q)) 4 ν) :
    let f := fun x => h x ^ (2*q)
    let g := fun x => k x ^ (2*q)
    InputWeight (PW ι κ μ ν) (lamH h k) (fun w => dev μ f w.1 ^ 2 + dev ν g w.2 ^ 2)
      q nR (weightB μ ν Q.α q f g) (weightA μ ν Q.α f g) := by
  intro f g
  let L := fun x : ι → ℝ => dev μ f x
  let R := fun x : κ → ℝ => dev ν g x
  let μL := Measure.pi fun _ : ι => μ
  let μR := Measure.pi fun _ : κ => ν
  have mL : MemLp L 4 μL := PopProb.memLp_dev4 μ ih
  have mR : MemLp R 4 μR := PopProb.memLp_dev4 ν ik
  have iL := Frozen.integrable_pow4 mL
  have iR := Frozen.integrable_pow4 mR
  have hα := Q.hα
  have hn := nR_pos Q
  have hp := pR_pos Q
  refine ⟨measurable_lamH mh mk,lamH_nonneg h k,Real.sqrt_nonneg _,Real.sqrt_nonneg _,
    fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _),?_,?_,?_⟩
  · have l : MemLp (fun x => L x ^ 2) 2 μL :=
      (memLp_two_iff_integrable_sq (mL.aestronglyMeasurable.pow 2)).2
        (iL.congr (ae_of_all _ fun _ => by simp only [Pi.pow_apply]; ring))
    have r : MemLp (fun x => R x ^ 2) 2 μR :=
      (memLp_two_iff_integrable_sq (mR.aestronglyMeasurable.pow 2)).2
        (iR.congr (ae_of_all _ fun _ => by simp only [Pi.pow_apply]; ring))
    exact (l.comp_measurePreserving (measurePreserving_fst (ν := μR))).add
      (r.comp_measurePreserving (measurePreserving_snd (μ := μL)))
  · obtain ⟨a,ea⟩ := int_comp_eval_fst μL μR iL
    obtain ⟨b,eb⟩ := int_comp_eval_snd μL μR iR
    have hl : ∫ x, L x ^ 4 ∂μL ≤ 3 * c4 μ f / nR ^ 2 := Frozen.dev_four_le μ (mh.pow_const _) ih
    have hr : ∫ x, R x ^ 4 ∂μR ≤ 3 * c4 ν g / pR ^ 2 := Frozen.dev_four_le ν (mk.pow_const _) ik
    have hdom : Integrable (fun w : (ι → ℝ) × (κ → ℝ) => 2 * L w.1 ^ 4 + 2 * R w.2 ^ 4) (μL.prod μR) :=
      (a.const_mul 2).add (b.const_mul 2)
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hdom
      (ae_of_all _ fun w => by
        change (L w.1 ^ 2 + R w.2 ^ 2) ^ 2 ≤ _
        nlinarith only [sq_nonneg (L w.1 ^ 2 - R w.2 ^ 2)])).trans ?_
    rw [integral_add (a.const_mul 2) (b.const_mul 2),integral_const_mul,integral_const_mul,ea,eb]
    refine (add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    have hf : 0 ≤ c4 μ f := integral_nonneg fun _ => by positivity
    have hg : 0 ≤ c4 ν g := integral_nonneg fun _ => by positivity
    unfold weightA
    rw [div_pow,Real.sq_sqrt (by positivity),← np_ratio Q]
    apply le_of_eq
    field_simp
  · intro w
    let d := L w.1 ^ 2 + R w.2 ^ 2
    let a := ∫ x, f x ∂μ
    let b := ∫ x, g x ∂ν
    let c := Q.α⁻¹ ^ q
    let U := 2 ^ (2*q) * (1 + 2 ^ q * (1 + |a| + c * (1 + |b|)))
    have hd : 0 ≤ d := by unfold d; positivity
    have hc : 0 ≤ c := by unfold c; positivity
    have hu : 0 ≤ U := by unfold U; positivity
    have e : weightB μ ν Q.α q f g ^ 2 = 2 * U := Real.sq_sqrt (by positivity : 0 ≤ 2 * U)
    have l := lamH_nonneg h k w
    have bd : lamH h k w ^ (2*q) ≤ 2 ^ q * ((1+|a|)*(1+d) + c * ((1+|b|)*(1+d))) := by
      refine (lamH_pow_le Q h k q w).trans (mul_le_mul_of_nonneg_left
        (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hc)) (by positivity))
      · change nR⁻¹ * ∑ i, f (w.1 i) ≤ _
        have eq : nR⁻¹ * ∑ i, f (w.1 i) = L w.1 + a := (sub_add_cancel _ _).symm
        rw [eq]
        have hd1 : L w.1 ^ 2 ≤ d := le_add_of_nonneg_right (sq_nonneg _)
        nlinarith only [le_abs_self a, hd1, sq_nonneg (L w.1 - 1), mul_nonneg (abs_nonneg a) hd,hd]
      · change pR⁻¹ * ∑ i, g (w.2 i) ≤ _
        have eq : pR⁻¹ * ∑ i, g (w.2 i) = R w.2 + b := (sub_add_cancel _ _).symm
        rw [eq]
        have hd1 : R w.2 ^ 2 ≤ d := le_add_of_nonneg_left (sq_nonneg _)
        nlinarith only [le_abs_self b, hd1, sq_nonneg (R w.2 - 1), mul_nonneg (abs_nonneg b) hd,hd]
    have he : (1 + lamH h k w) ^ (2*q) ≤ U * (1+d) := by
      have h0 : (1 + lamH h k w) ^ (2*q) ≤ 2 ^ (2*q) * (1 + lamH h k w ^ (2*q)) := by
        simpa using add_pow_le' zero_le_one zero_le_one l (2*q)
      refine h0.trans ((mul_le_mul_of_nonneg_left (add_le_add_right bd 1) (by positivity : 0 ≤ (2:ℝ)^(2*q))).trans ?_)
      unfold U
      rw [mul_assoc ((2:ℝ)^(2*q))]
      exact mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
    rcases le_total d 1 with h1|h1
    · left
      apply (pow_le_pow_iff_left₀ (by positivity) (show 0 ≤ weightB μ ν Q.α q f g from Real.sqrt_nonneg _) two_ne_zero).1
      rw [← pow_mul, Nat.mul_comm q 2,e]
      exact he.trans (by nlinarith)
    · right
      rw [e]
      exact he.trans (show U * (1+d) ≤ 2 * U * d by nlinarith)

end
end GaussianComparison.MSR

namespace GaussianComparison.MSR
theorem InputWeight.pull {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {R : Measure X} {lam T : X → ℝ} {q : ℕ} {n B A : ℝ}
    (h : InputWeight R lam T q n B A) {f : Ω → X} (mp : MeasurePreserving f P R) :
    InputWeight P (lam ∘ f) (T ∘ f) q n B A := by
  refine ⟨h.ml.comp mp.measurable, fun w => h.pos _, h.b,h.a,fun w => h.t _,
    h.mt.comp_measurePreserving mp,?_,fun w => h.split _⟩
  have hb := h.small
  have hi := h.mt.integrable_sq
  rw [← mp.map_eq] at hb hi
  rw [integral_map mp.measurable.aemeasurable hi.aestronglyMeasurable] at hb
  exact hb

theorem forgetPatterns {M : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (sL : ι → Pat M) (sR : κ → Pat M) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : (ι → Inp M) × (κ → Inp M) =>
      ((fun i => (w.1 i).1), (fun j => (w.2 j).1)))
      ((Measure.pi fun i => μ.prod (Measure.dirac (sL i))).prod (Measure.pi fun j => ν.prod (Measure.dirac (sR j))))
      (PW ι κ μ ν) := by
  have m := attachPreserving (μ := μ) (ν := ν) sL sR
  have hf : Measurable (fun w : (ι → Inp M) × (κ → Inp M) =>
      ((fun i => (w.1 i).1), (fun j => (w.2 j).1))) := by fun_prop
  refine ⟨hf, ?_⟩
  rw [← m.map_eq, Measure.map_map hf m.measurable]
  exact Measure.map_id

end GaussianComparison.MSR
