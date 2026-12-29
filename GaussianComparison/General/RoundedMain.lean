import GaussianComparison.General.RoundedUniform
open MeasureTheory Filter Topology Matrix GaussianComparison.Annealed
open GaussianComparison.Est (Consts)
namespace GaussianComparison.Bridge.LimitSol

lemma ratio_limit {a : ℝ} {p q : ℕ → ℝ} {d : ℝ} (hp : Tendsto p atTop atTop)
    (h : ∀ n, |q n - a| ≤ d / p n) : Tendsto q atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact h n)
    (hp.const_div_atTop d)

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)]
  {K : Type*} [Fintype K] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  {α : ℝ} (S : LimitSol α FL FR PL PR) (ha : 0 < α)
  (Q : ∀ n, Consts (ι n) (κ n)) (H : ∀ n, PopHyp (Q n) FL FR PL PR)
  (w : ∀ n, (ι n → ΞL) × (κ n → ΞR))
  (hc : ∀ n, (Q n).c₃ = (Q 0).c₃) (hd : ∀ n, (Q n).c₄ = (Q 0).c₄)
  (hp : ∀ n, (Q n).π₀ = (Q 0).π₀) (hf : ∀ n, (Q n).φ₁ = (Q 0).φ₁)
  (hg : ∀ n, (Q n).φ₂ = (Q 0).φ₂)
  [Nonempty K] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
  {d : ℝ} (hd0 : 0 ≤ d) (hsize : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) atTop atTop)
  (hr : ∀ n, |(Q n).α - α| ≤ d / (Fintype.card (κ n) : ℝ))
  (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL)
  (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)

local notation "F" => (fun n => S.family ha (H n) (w n))
local notation "P" => (fun n => PA (ι n) (κ n) PL PR (NC (ι n) (κ n) K))

include hc hd hp hf hg hd0 hsize hr hg4L hg4R
set_option maxHeartbeats 650000 in
/-- Order parameters relative to the fixed limiting solution, at every point
of the path. The constant is chosen before the dimension and time. -/
theorem comparison (i : Fin 4 × K × K) :
    ∃ C : ℝ, ∀ n s, s ∈ Set.Icc (0:ℝ) 1 →
      |(∫ p, ent ((F n).m p.1) i (Frozen.Core.thS s p.2) ∂(P n)) - S.target i| ≤ C / (Q n).s ∧
      ProbabilityTheory.variance (fun p => ent ((F n).m p.1) i (Frozen.Core.thS s p.2)) (P n)
        ≤ C / (Fintype.card (ι n) : ℝ) := by
  obtain ⟨C, _, hC⟩ := S.uniform ha Q H w (S.bias d) (ratio_limit hsize hr) hc hd hp hf hg i
  refine ⟨max C (Real.sqrt C + S.bias d), fun n s hs => ?_⟩
  have h := S.start ha (H n) (w n) hd0 (hr n)
  have h1 := rounded_mean_ent_ann PL PR _ (F n) h hg4L hg4R i hs
  have h2 := rounded_var_ent_ann PL PR _ (F n) h hg4L hg4R i hs
  have hn := (Q n).s_pos
  refine ⟨?_, h2.trans (div_le_div_of_nonneg_right ((hC n).1.trans (le_max_left _ _)) (by positivity))⟩
  refine (abs_sub_le _ (tgt (F n).C₀ i) _).trans ?_
  rw [abs_sub_comm (tgt (F n).C₀ i)]
  refine (add_le_add h1 (S.target_error ha (H n) (w n) hd0 (hr n) i)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) hn.le)
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hC n).1) hn.le)
    (div_le_div_of_nonneg_left h.pos hn (by nlinarith [(Q n).hn, (Q n).s_sq]))

noncomputable def correction := (trace (S.χR * S.QL) + trace (S.χL * S.QR)) / 2

set_option maxHeartbeats 600000 in
theorem value (h1 : ∀ n, Integrable (Vs (F n) 1) (P n)) (h0 : ∀ n, Integrable (Vs (F n) 0) (P n)) :
    ∃ C : ℝ, ∀ n, |(∫ p, Vs (F n) 1 p ∂(P n)) - (∫ p, Vs (F n) 0 p ∂(P n)) -
      (Fintype.card (ι n) : ℝ) * S.correction| ≤ C := by
  classical
  let k := Classical.arbitrary K
  obtain ⟨C, _, hC⟩ := S.uniform ha Q H w (S.bias d) (ratio_limit hsize hr) hc hd hp hf hg (0,k,k)
  refine ⟨C + d * |S.correction|, fun n => ?_⟩
  have hv := rounded_value_ann PL PR _ (F n) (S.start ha (H n) (w n) hd0 (hr n)) hg4L hg4R (h1 n) (h0 n)
  refine (abs_sub_le _ ((Fintype.card (ι n) : ℝ) * cstar (F n).C₀) _).trans
    (add_le_add (hv.trans (hC n).2.2) ?_)
  have he : cstar (F n).C₀ = (α / (Q n).α) * S.correction := by
    change (trace (S.χR * ((α / (Q n).α) • S.QL)) + trace (((α / (Q n).α) • S.χL) * S.QR)) / 2 = _
    rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    unfold correction
    ring
  have hp' := pR_pos (Q n)
  have hq := (Q n).hα
  rw [he, (Q n).hnp, show (Q n).α * Fintype.card (κ n) * (α / (Q n).α * S.correction) -
      (Q n).α * Fintype.card (κ n) * S.correction =
      (α - (Q n).α) * Fintype.card (κ n) * S.correction by field_simp,
      abs_mul, abs_mul, abs_of_pos hp', abs_sub_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp').mp (hr n)) (abs_nonneg _)

end GaussianComparison.Bridge.LimitSol
