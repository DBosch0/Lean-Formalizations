import GaussianComparison.General.RoundedTransfer

/-! Control of the constants along arbitrary rounded dimension sequences. -/
open MeasureTheory Filter Topology Matrix GaussianComparison.Annealed
open GaussianComparison.Est (Consts fro froSq)
namespace GaussianComparison.Bridge.LimitSol
set_option maxHeartbeats 700000

private def HasLimit (f : ℕ → ℝ) := ∃ x, Tendsto f atTop (𝓝 x)
private lemma HasLimit.congr {f g : ℕ → ℝ} (hf : HasLimit f) (h : ∀ n, f n = g n) : HasLimit g := funext h ▸ hf
private lemma constL (c : ℝ) : HasLimit (fun _ => c) := ⟨_, tendsto_const_nhds⟩
private lemma sumL {I : Type*} [Fintype I] {f : ℕ → I → ℝ} (h : ∀ i, HasLimit fun n => f n i) :
    HasLimit fun n => ∑ i, f n i := by
  unfold HasLimit at h
  choose x hx using h
  exact ⟨∑ i, x i, tendsto_finsetSum _ fun i _ => hx i⟩
variable {f g : ℕ → ℝ}
private lemma addL (a : HasLimit f) (b : HasLimit g) : HasLimit fun n => f n + g n :=
  ⟨_, a.choose_spec.add b.choose_spec⟩
private lemma mulL (a : HasLimit f) (b : HasLimit g) : HasLimit fun n => f n * g n :=
  ⟨_, a.choose_spec.mul b.choose_spec⟩
private lemma powL (k : ℕ) (a : HasLimit f) : HasLimit fun n => f n ^ k :=
  ⟨_, a.choose_spec.pow k⟩
private lemma sqrtL (a : HasLimit f) : HasLimit fun n => Real.sqrt (f n) :=
  ⟨_, a.choose_spec.sqrt⟩
private lemma expL (a : HasLimit f) : HasLimit fun n => Real.exp (f n) :=
  ⟨_, a.choose_spec.rexp⟩

variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)]
  {K : Type*} [Fintype K] [DecidableEq K]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  {α : ℝ} (S : LimitSol α FL FR PL PR) (ha : 0 < α)
  (Q : ∀ n, Consts (ι n) (κ n)) (H : ∀ n, PopHyp (Q n) FL FR PL PR)
  (w : ∀ n, (ι n → ΞL) × (κ n → ΞR)) (B : ℝ)
  (hα : Tendsto (fun n => (Q n).α) atTop (𝓝 α))
  (hc : ∀ n, (Q n).c₃ = (Q 0).c₃) (hd : ∀ n, (Q n).c₄ = (Q 0).c₄)
  (hp : ∀ n, (Q n).π₀ = (Q 0).π₀) (hf : ∀ n, (Q n).φ₁ = (Q 0).φ₁)
  (hg : ∀ n, (Q n).φ₂ = (Q 0).φ₂)

local notation "F" => (fun n => S.family ha (H n) (w n))

include hα hc hd hp hf hg

private lemma constants (i : Fin 4 × K × K) :
    HasLimit fun n => roundedCE PL PR B (F n) i := by
  have hμ : ∀ n, (Q n).μ = FL.μ := fun n => (H n).hμL.symm
  have hi : HasLimit (fun n => (Q n).α⁻¹) := ⟨_, hα.inv₀ ha.ne'⟩
  have hr : HasLimit (fun n => (Q n).α) := ⟨_, hα⟩
  have ht : HasLimit fun n => tgt (F n).C₀ i := by
    rcases i with ⟨k,a,b⟩
    fin_cases k
    · exact mulL (mulL (constL α) hi) (constL (S.QL a b)) |>.congr (by intros; rw [← div_eq_mul_inv]; rfl)
    · exact constL (S.QR a b)
    · exact mulL (mulL (constL α) hi) (constL (S.χL a b)) |>.congr (by intros; rw [← div_eq_mul_inv]; rfl)
    · exact constL (S.χR a b)
  have hq : ∀ n, (F n).C₀.QL = (α / (Q n).α) • S.QL := fun _ => rfl
  have hr' : ∀ n, (F n).C₀.QR = S.QR := fun _ => rfl
  have hm : ∀ n, (F n).m₀.μ = (Q n).μ := fun _ => rfl
  have hn : ∀ n, (Fintype.card (ι n) : ℝ) / Fintype.card (κ n) = (Q n).α := fun n => np_ratio (Q n)
  have he : ∀ n, (Q n).α • ((F n).C₀.QL) = α • S.QL := fun n => by
    rw [hq, smul_smul, mul_div_cancel₀ _ (Q n).hα.ne']
  simp only [roundedCE, Vc, KΦ, KΨ, M4c, Frozen.Model.M4, G0, Kbc, Kc, Cvar, cT, mS, RSm,
    VB, cD, cZ, t0, Est.Frozen.A1, Est.Frozen.A2, Est.Frozen.B1, Est.Frozen.B2, Est.Frozen.C1',
    Est.Frozen.C2, Est.Frozen.K1, Est.Frozen.K2, Est.Frozen.K3, Est.Frozen.K4, Est.Frozen.K5,
    Est.Frozen.K6, Est.Frozen.K7, Est.Frozen.K8, Est.Frozen.K9, Est.Frozen.K11, Est.Frozen.K12,
    Est.Frozen.K13, Est.Frozen.K14, Est.Frozen.K15, Est.Frozen.K16, Est.Frozen.K17, Est.Frozen.K18,
    Consts.V, Consts.β, hn, hm, hμ, hc, hd, hp, hf, hg, hr', he]
  simp only [hq, fro, froSq, Matrix.smul_apply, smul_eq_mul, trace_smul, div_eq_mul_inv]
  with_reducible repeat' first | exact ht | exact hr | exact hi | apply constL | apply addL | apply mulL | apply sqrtL | apply expL | apply powL | (apply sumL; intro)

/-- One constant suffices for the entire sequence. The choices of derivative
bounds and test scales are held fixed, while the aspect ratio can vary. -/
theorem uniform (i : Fin 4 × K × K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    roundedCE PL PR B (F n) i ≤ C ∧ rounded_cObsA PL PR B (F n) ≤ C ∧
    roundedCVa PL PR B (F n) ≤ C := by
  have hi : HasLimit (fun n => (Q n).α⁻¹) := ⟨_, hα.inv₀ ha.ne'⟩
  have hr : HasLimit (fun n => (Q n).α) := ⟨_, hα⟩
  have hμ : ∀ n, (Q n).μ = FL.μ := fun n => (H n).hμL.symm
  have he := S.constants ha Q H w B hα hc hd hp hf hg
  have hD : HasLimit (fun n => roundedCD PL PR B (F n)) :=
    mulL (mulL (constL _) (addL (constL _) (powL 2 hr))) (sumL he)
  have hM : HasLimit (fun n => MZ PL PR (F n) 2) := by
    have hq : ∀ n, (F n).C₀.QL = (α / (Q n).α) • S.QL := fun _ => rfl
    have hr' : ∀ n, (F n).C₀.QR = S.QR := fun _ => rfl
    have hm : ∀ n, (F n).m₀.μ = (Q n).μ := fun _ => rfl
    simp only [MZ, cZ, t0, RSk, RSm, hm, hμ, hq, hr', trace_smul, smul_eq_mul, div_eq_mul_inv]
    with_reducible repeat' first | exact hi | apply constL | apply addL | apply mulL | apply powL
  have hO : HasLimit (fun n => rounded_cObsA PL PR B (F n)) := by
    simp only [rounded_cObsA, cObs, cO1, cO2, Consts.β, hc, hμ]
    with_reducible repeat' first | exact hM | exact hD | exact hr | exact hi | apply constL | apply addL | apply mulL | apply sqrtL | apply powL
  have hV : HasLimit (fun n => roundedCVa PL PR B (F n)) := by
    simp only [roundedCVa, hμ, div_eq_mul_inv]
    with_reducible repeat' first | exact hM | exact hD | exact hr | exact hi | apply constL | apply addL | apply mulL
  obtain ⟨a,ha'⟩ := (he i).choose_spec.bddAbove_range
  obtain ⟨b,hb⟩ := hO.choose_spec.bddAbove_range
  obtain ⟨c,hc'⟩ := hV.choose_spec.bddAbove_range
  refine ⟨max 0 (max a (max b c)), le_max_left _ _, fun n => ?_⟩
  exact ⟨le_max_of_le_right (le_max_of_le_left (ha' (Set.mem_range_self n))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hb (Set.mem_range_self n)))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hc' (Set.mem_range_self n))))⟩

end GaussianComparison.Bridge.LimitSol
