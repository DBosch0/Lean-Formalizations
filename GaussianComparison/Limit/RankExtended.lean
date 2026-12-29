import GaussianComparison.Limit.RankTwo

open Real MeasureTheory Set Filter Topology Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit

def pairFeasible (α s q : ℝ) : Prop :=
  ∃ x ∈ Ioo (wm α) (wp α), ∃ y ∈ Ioo (wm α) (wp α), (1+q)*x + (1-q)*y ≤ 2*s

open Classical in
def rateExtended (α s q : ℝ) : EReal :=
  if pairFeasible α s q then (Rq α s q : EReal) else ⊤

def scaledLog (p : ℕ) (u : ℝ) : EReal :=
  if u = 0 then ⊥ else (Real.log u / p : ℝ)

/-- The concluding lower bound of the rank-two lemma, including an empty feasible set. -/
theorem ranktwo_extended {α q s : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hq : q ∈ Ioo (-1 : ℝ) 1)
    (u₁ u₂ : ∀ j, Mat (p j) 1) (hu : ∀ j, sqn (u₁ j) = 1 ∧ sqn (u₂ j) = 1 ∧ frob (u₁ j) (u₂ j) = q)
    (η : ∀ j, Measure (Matrix (Fin (p j)) (Fin (p j)) ℝ)) (hη : ∀ j, IsHaarSO (p j) (η j))
    (V₀ : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℝ) (hV₀ : ∀ j, V₀ j ∈ orthogonalGroup (Fin (p j)) ℝ)
    (hsp : s < wp α) {ε : ℝ} (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X | -rateExtended α s q - (ε : EReal) ≤
      scaledLog (p j) ((haarCoset (η j) (V₀ j)).real {V | quadF (specDiag α X) (Vᵀ * u₁ j) ≤ s ∧
        quadF (specDiag α X) (Vᵀ * u₂ j) ≤ s})} := by
  by_cases hsm : wm α < s
  swap
  · have hem : ¬ pairFeasible α s q := by
      rintro ⟨x,hx,y,hy,hxy⟩
      have h1 := mul_lt_mul_of_pos_left hx.1 (show 0 < 1+q by linarith [hq.1])
      have h2 := mul_lt_mul_of_pos_left hy.1 (show 0 < 1-q by linarith [hq.2])
      linarith
    simp [ProbTo1,rateExtended,hem]
  have hfe : pairFeasible α s q := ⟨s,⟨hsm,hsp⟩,s,⟨hsm,hsp⟩,by linarith⟩
  set Vs := {v | ∃ mp ∈ Ioo (wm α) (wp α), ∃ mm ∈ Ioo (wm α) (wp α),
    (1 + q) * mp + (1 - q) * mm ≤ 2 * s ∧ v = Iq α mp + Iq α mm}
  have hne : Vs.Nonempty := ⟨_, s, ⟨hsm, hsp⟩, s, ⟨hsm, hsp⟩, by linarith, rfl⟩
  have hbdd : BddBelow Vs := ⟨0, by
    rintro v ⟨mp, hmp, mm, hmm, -, rfl⟩
    linarith [Iq_nonneg hα hmp, Iq_nonneg hα hmm]⟩
  obtain ⟨v, ⟨mp, hmp, mm, hmm, hc, rfl⟩, hv⟩ :=
    exists_lt_of_csInf_lt hne (show sInf Vs < sInf Vs + ε / 4 by linarith)
  obtain ⟨mp', hmp', mm', hmm', hlt, hI⟩ := strict_pair hα hq hmp hmm hc (γ := ε / 4) (by positivity)
  have hlow := ranktwo_lower hα hs hq u₁ u₂ hu η hη V₀ hV₀ hmp' hmm' hlt (ε := ε / 2) (by positivity)
  refine probTo1_mono' (fun j X hX => ?_) hlow
  simp only [Set.mem_ofPred_eq] at hX ⊢
  have hpR : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
  have hlog := Real.log_le_log (exp_pos _) hX
  rw [Real.log_exp] at hlog
  rw [rateExtended, ite_eq_left hfe, scaledLog, ite_eq_right (lt_of_lt_of_le (exp_pos _) hX).ne',
    ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff, le_div_iff₀ hpR]
  have hR : Rq α s q = sInf Vs := rfl
  have : Iq α mp' + Iq α mm' + ε / 2 ≤ Rq α s q + ε := by rw [hR]; linarith
  have := mul_le_mul_of_nonneg_left this hpR.le
  linarith

end GaussianComparison.Limit
