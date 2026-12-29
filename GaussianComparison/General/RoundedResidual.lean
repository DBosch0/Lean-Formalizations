import GaussianComparison.General.RoundedMain
open MeasureTheory Filter Topology Matrix GaussianComparison.Annealed
open GaussianComparison.Est (Consts)
namespace GaussianComparison.Bridge.LimitSol


private lemma residualSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {m t b n C A : ℝ} (mx : AEStronglyMeasurable X μ) (hi : Integrable (fun w => (X w - m) ^ 2) μ)
    (hx : ∫ w, (X w - m) ^ 2 ∂μ ≤ C) (hm : |m| ≤ A)
    (ht : |t| ≤ b / n) :
    Integrable (fun w => (t * X w) ^ 2) μ ∧
    ∫ w, (t * X w) ^ 2 ∂μ ≤ b ^ 2 * (2*C + 2*A^2) / n ^ 2 := by
  have hd : Integrable (fun w => 2 * (X w - m) ^ 2 + 2 * A ^ 2) μ :=
    (hi.const_mul 2).add (integrable_const _)
  have hb : ∀ w, X w ^ 2 ≤ 2 * (X w - m) ^ 2 + 2 * A ^ 2 := fun w => by
    have h := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg (X w - 2*m)]
  have hx2 : ∫ w, X w ^ 2 ∂μ ≤ 2*C + 2*A^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hd (ae_of_all _ hb)).trans ?_
    rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith
  have hX : Integrable (fun w => X w ^ 2) μ := by
    exact hd.mono' (mx.pow 2) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb w)
  simp only [mul_pow]
  refine ⟨hX.const_mul _, ?_⟩
  rw [integral_const_mul]
  have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, div_pow] at h
  refine (mul_le_mul h hx2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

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

/-- The two right-block perturbations in the rounding footnote correspond to
indices 0 and 2. The same squared L² bound holds for every entry. -/
theorem roundingResidual (i : Fin 4 × K × K) :
    ∃ C : ℝ, ∀ n s, s ∈ Set.Icc (0:ℝ) 1 →
      Integrable (fun p => (((Q n).α - α) * ent ((F n).m p.1) i (Frozen.Core.thS s p.2)) ^ 2) (P n) ∧
      ∫ p, (((Q n).α - α) * ent ((F n).m p.1) i (Frozen.Core.thS s p.2)) ^ 2 ∂(P n) ≤
        C / (Fintype.card (ι n) : ℝ) ^ 2 := by
  obtain ⟨C,h0,hC⟩ := S.uniform ha Q H w (S.bias d) (ratio_limit hsize hr) hc hd hp hf hg i
  refine ⟨(d*(α+d)) ^ 2 * (2*C + 2*(|S.target i| + S.bias d)^2),fun n s hs => ?_⟩
  have h := S.start ha (H n) (w n) hd0 (hr n)
  obtain ⟨hi,he⟩ := rounded_dev PL PR _ (F n) h hg4L hg4R i hs
  have hn := (Q n).hn
  have hp1 : (1:ℝ) ≤ Fintype.card (κ n) := by exact_mod_cast Fintype.card_pos
  have hp0 : (0:ℝ) < Fintype.card (κ n) := by linarith
  have hα := (Q n).hα
  have hh : (Q n).α ≤ α+d := by
    have := (le_abs_self _).trans ((hr n).trans (div_le_self hd0 hp1))
    linarith
  refine residualSq (cont_entS (F n) i s).aestronglyMeasurable hi
    (he.trans ((div_le_div_of_nonneg_right (hC n).1 (by positivity)).trans (div_le_self h0 hn))) ?_ ?_
  · have hb := (S.target_error ha (H n) (w n) hd0 (hr n) i).trans (div_le_self h.pos hn)
    rw [abs_sub_comm] at hb
    have hu := abs_sub_le (tgt (F n).C₀ i) (S.target i) 0
    rw [sub_zero, sub_zero] at hu
    exact hu.trans (by linarith only [hb])
  · refine (hr n).trans ?_
    rw [show (Fintype.card (ι n) : ℝ) = (Q n).α * Fintype.card (κ n) from (div_eq_iff hp0.ne').mp (np_ratio (Q n))]
    rw [div_le_div_iff₀ hp0 (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hd0) hp0.le]

end GaussianComparison.Bridge.LimitSol
