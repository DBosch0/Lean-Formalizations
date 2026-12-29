import GaussianComparison.Attention.ShortcutBlockTrace

/-! Paper VII, Theorem 6.3. The three-step limits and strict inequalities. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
noncomputable section

def gateE (i : ℕ) : ℝ := if i = 0 then 0 else 1
def gateL (i : ℕ) : ℝ := if i = 1 then 0 else 1

def gainE (ρ a : ℝ) := earlyThree (ρ+rawU 1+rawG 1) (ρ+rawU 1)
  (a^2*rawU 2) (a^2*rawG 2) (a^4*rawU 3)
def gainL (ρ a : ℝ) := delayedThree (ρ+rawU 1+rawG 1) (ρ+rawU 1)
  (a^2*rawU 2) (a^2*rawG 2) (a^4*rawU 3) (a^4*rawG 3)
def gainC (ρ a : ℝ) := semanticThree (ρ+rawU 1) (ρ+rawC 1) (a^2*rawC 2) (a^4*rawC 3)

theorem scale_sq {α : ℝ} (hα : 0 < α) : (1/2/√α)^2 = 1/(4*α) := by
  rw [div_pow,Real.sq_sqrt hα.le]
  ring

theorem gain_signs {ρ a : ℝ} (ha : 0 < a) (hb : 0 ≤ ρ+rawU 1) (hc : 0 ≤ ρ+rawC 1) :
    0 < gainE ρ a ∧ gainE ρ a < gainL ρ a ∧ 0 < gainC ρ a := by
  obtain ⟨hu,hg,ht⟩ := raw_second
  have hu3 := rawU_three
  have hg3 := rawG_three
  have hc3 := rawC_three
  have hg1 : 0 < rawG 1 := by rw [rawG_one]; linarith [teacher_moments.1]
  refine ⟨?_,?_,?_⟩
  · unfold gainE earlyThree
    positivity
  · rw [← sub_pos,gainL,gainE,three_gap,add_sub_cancel_left]
    positivity
  · unfold gainC semanticThree
    positivity

theorem paper_gains {α : ℝ} (h : 2 ≤ α) :
    0 ≤ 1-2*(0.01/α)+rawU 1 ∧ 0 ≤ 1-2*(0.01/α)+rawC 1 := by
  have he : 0.01/α ≤ 0.01 := (div_le_iff₀ (by linarith : 0 < α)).mpr (by linarith)
  rw [rawU_one,rawC_one]
  constructor <;> linarith [teacher_moments.1,teacher_moments.2]

def projections (x : ℝ × ℝ × ℝ) := (x.1,x.2.1)

variable {α m : ℝ} (c l ρ : ℝ) (hm : m ≠ 0) (hα : 0 < α)

theorem gate_values (g : ℕ → ℝ) :
    let a := 1/2/√α
    projections (limitRun m c l 0 ρ α hm hα g 3).values =
    (m * responseThree (fun x y k => rawU k+x*y*rawG k) a ρ (ρ+rawU 1) (g 0) (g 1) (g 2),
     c * gainC ρ a) := by
  let a := 1/2/√α
  have ha : 0 < a := by unfold a; positivity
  have hp := (isolated_pos c l hm).third ha (g 0) (g 1) (g 2) ρ
  have hs := (isolated_sem c l hm).third ha (g 0) (g 1) (g 2) ρ
  dsimp only at hp hs
  rw [start_noise] at hp hs
  rw [response_sem] at hs
  exact Prod.ext hp hs

theorem gate_E_values :
    projections (limitRun m c l 0 ρ α hm hα gateE 3).values =
      (m*gainE ρ (1/2/√α),c*gainC ρ (1/2/√α)) := by
  rw [gate_values]
  exact Prod.ext (congrArg (m * ·) (response_011 rawU rawG _ ρ)) rfl

theorem gate_L_values :
    projections (limitRun m c l 0 ρ α hm hα gateL 3).values =
      (m*gainL ρ (1/2/√α),c*gainC ρ (1/2/√α)) := by
  rw [gate_values]
  exact Prod.ext (congrArg (m * ·) (response_101 rawU rawG _ ρ)) rfl


theorem ratio_rankings {m c E L C : ℝ} (hm : m ≠ 0) (he : 0 < E) (hl : E < L)
    (hc : 0 < C) (lo : E/C < |c/m|) (hi : |c/m| < L/C) :
    |m*E| < |c*C| ∧ |c*C| < |m*L| := by
  rw [abs_div] at lo hi
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos he,abs_of_pos hc,abs_of_pos (he.trans hl)]
  rw [div_lt_div_iff₀ hc (abs_pos.mpr hm)] at lo
  rw [div_lt_div_iff₀ (abs_pos.mpr hm) hc] at hi
  constructor <;> linarith

theorem limit_rankings
    (hb : 0 ≤ ρ+rawU 1) (hc : 0 ≤ ρ+rawC 1)
    (lo : gainE ρ (1/2/√α) / gainC ρ (1/2/√α) < |c/m|)
    (hi : |c/m| < gainL ρ (1/2/√α) / gainC ρ (1/2/√α)) :
    0 < 1 * overlapGap (limitRun m c l 0 ρ α hm hα gateE 3).values ∧
    0 < (-1) * overlapGap (limitRun m c l 0 ρ α hm hα gateL 3).values := by
  obtain ⟨he,hl,ht⟩ := gain_signs (a := 1/2/√α) (by positivity) hb hc
  obtain ⟨h₁,h₂⟩ := ratio_rankings hm he hl ht lo hi
  have hgap (x : ℝ × ℝ × ℝ) : overlapGap x = |(projections x).2| - |(projections x).1| := rfl
  rw [hgap,hgap,gate_E_values,gate_L_values,one_mul,neg_one_mul,neg_sub]
  exact ⟨sub_pos.mpr h₁,sub_pos.mpr h₂⟩

section Training

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {reg : ℝ}

def threeObs (u v w : ∀ d, F d) (m c reg : ℝ) (r : ℕ → ℝ) (g : ℕ → ℝ)
    (x : Σ d, TrainingPairs (F d) (N d)) :=
  trainingValues (u x.1) (v x.1) (w x.1) m c (r x.1) x.1 (reg*x.1/N x.1) g 3 x.2

private theorem paired_ranking {X : Type} {L : Filter X} {f g : X → ℝ × ℝ × ℝ}
    {a b : ℝ × ℝ × ℝ} (hf : Tendsto f L (𝓝 a)) (hg : Tendsto g L (𝓝 b))
    (ha : 0 < 1 * overlapGap a) (hb : 0 < (-1) * overlapGap b) :
    ∀ᶠ x in L, 0 < overlapGap (f x) ∧ overlapGap (g x) < 0 := by
  rw [one_mul] at ha
  rw [neg_one_mul,neg_pos] at hb
  exact ((ranking_cont.continuousAt.tendsto.comp hf).eventually (lt_mem_nhds ha)).and
    ((ranking_cont.continuousAt.tendsto.comp hg).eventually (gt_mem_nhds hb))

include hm

theorem three_limits (h : FixedData N u v w α l)
    (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ᶠ d in atTop, 0 < r d) :
    let a := 1/2/√α
    let b := 1-2*(reg/α)
    Tendsto (fun x => (projections (threeObs u v w m c reg r gateE x),
      projections (threeObs u v w m c reg r gateL x))) (trainingFilter F N)
      (𝓝 ((m*gainE b a,c*gainC b a),(m*gainL b a,c*gainC b a))) := by
  dsimp only
  have hp : Continuous projections := continuous_fst.prodMk continuous_snd.fst
  have he := hp.continuousAt.tendsto.comp (fixed_time h m c hm hr hrp reg gateE 3)
  have hl := hp.continuousAt.tendsto.comp (fixed_time h m c hm hr hrp reg gateL 3)
  rw [gate_E_values] at he
  rw [gate_L_values] at hl
  exact he.prodMk_nhds hl

theorem three_rankings (h : FixedData N u v w α l)
    (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ᶠ d in atTop, 0 < r d)
    (hb : 0 ≤ 1-2*(reg/α)+rawU 1) (hc : 0 ≤ 1-2*(reg/α)+rawC 1)
    (lo : gainE (1-2*(reg/α)) (1/2/√α) / gainC (1-2*(reg/α)) (1/2/√α) < |c/m|)
    (hi : |c/m| < gainL (1-2*(reg/α)) (1/2/√α) / gainC (1-2*(reg/α)) (1/2/√α)) :
    let ranks := fun s => ∀ᶠ x in trainingFilter F N,
      0 < overlapGap (threeObs u v w m c reg s gateE x) ∧
      overlapGap (threeObs u v w m c reg s gateL x) < 0
    ranks r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ranks (fun _ => t) := by
  obtain ⟨he,hl⟩ := limit_rankings c l _ hm h.positive hb hc lo hi
  constructor
  · exact paired_ranking (fixed_time h m c hm hr hrp reg gateE 3)
      (fixed_time h m c hm hr hrp reg gateL 3) he hl
  · filter_upwards [fixed_ranking h m c hm reg gateE 3 1 he,
      fixed_ranking h m c hm reg gateL 3 (-1) hl] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    rw [one_mul] at hx
    rw [neg_one_mul,neg_pos] at hx'
    exact ⟨hx,hx'⟩

end Training
end
end GaussianComparison.Attention.Shortcut
