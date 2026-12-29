/-
Paper IV, `app:ampub`, `app:linub`: the achievability theorem for the attention model of `def:model`.

**Status: proved.** `ach_risk`: a field law `b(z) + Σ_j C_j(V_j/√α + g_j)` built from orthonormal adapted functions gives an
upper bound on `min 𝓛_n`, with ridge cost `(λ/(2α))(θ'² + m² + |C|²/σ²)`.
-/
import GaussianComparison.Attention.AchGen

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

/-! ### The loss -/

lemma logit_nonneg (x : ℝ) : 0 ≤ logit x := by unfold logit; positivity

lemma logit_le_one (x : ℝ) : logit x ≤ 1 := by
  unfold logit; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-x)]

lemma logit_lip (x y : ℝ) : |logit x - logit y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y with H
  · rw [abs_sub_comm, abs_sub_comm x]; exact H y x (le_of_not_ge h)
  have ha := Real.exp_pos (-x)
  have hb := Real.exp_pos (-y)
  have hab : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  have h1 : logit y - logit x = (Real.exp (-x) - Real.exp (-y)) / ((1 + Real.exp (-x)) * (1 + Real.exp (-y))) := by
    unfold logit; field_simp; ring
  have h2 : Real.exp (-x) - Real.exp (-y) ≤ Real.exp (-x) * (y - x) := by
    have h3 := Real.add_one_le_exp (x - y)
    have h4 : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by rw [← Real.exp_add]; congr 1; ring
    rw [h4]; nlinarith
  have h5 : 0 ≤ logit y - logit x := by rw [h1]; exact div_nonneg (by linarith) (by positivity)
  rw [abs_sub_comm, abs_of_nonneg h5, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ y - x), h1, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha.le (sub_nonneg.2 h), mul_nonneg hb.le (sub_nonneg.2 h), mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.2 h)]

lemma score_lip (a b a' b' : ℝ) :
    |a * (a - b) - a' * (a' - b')| ≤ 2 * (√(a ^ 2 + b ^ 2) + √(a' ^ 2 + b' ^ 2)) * √((a - a') ^ 2 + (b - b') ^ 2) := by
  set A := √(a ^ 2 + b ^ 2)
  set B := √(a' ^ 2 + b' ^ 2)
  set D := √((a - a') ^ 2 + (b - b') ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have h1 : |a| ≤ A := Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
  have h2 : |a'| ≤ B := Real.abs_le_sqrt (by nlinarith [sq_nonneg b'])
  have h3 : |b'| ≤ B := Real.abs_le_sqrt (by nlinarith [sq_nonneg a'])
  have h4 : |a - a'| ≤ D := Real.abs_le_sqrt (by nlinarith [sq_nonneg (b - b')])
  have h5 : |b - b'| ≤ D := Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - a')])
  have e : a * (a - b) - a' * (a' - b') = a * ((a - a') - (b - b')) + (a - a') * (a' - b') := by ring
  rw [e]
  have h6 : |(a - a') - (b - b')| ≤ 2 * D := (abs_sub _ _).trans (by linarith)
  have h7 : |a' - b'| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  calc _ ≤ |a * ((a - a') - (b - b'))| + |(a - a') * (a' - b')| := abs_add_le _ _
    _ ≤ A * (2 * D) + D * (2 * B) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul h1 h6 (abs_nonneg _) hA) (mul_le_mul h4 h7 (abs_nonneg _) hD)
    _ = _ := by ring

lemma sq_diff_le {t s s' : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hs' : 0 ≤ s' ∧ s' ≤ 1) : |(t - s) ^ 2 - (t - s') ^ 2| ≤ 2 * |s - s'| := by
  have e : (t - s) ^ 2 - (t - s') ^ 2 = (s' - s) * (2 * t - s - s') := by ring
  rw [e, abs_mul, abs_sub_comm s' s, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2, hs'.1, hs'.2]

lemma Tm_mem (P : Params) (hs : Fin 2 → ℝ) (l : Fin 2) : 0 ≤ Tm P hs l l ∧ Tm P hs l l ≤ 1 := by
  have h1 : 0 ≤ P.A l l := P.hA.1 l l
  have h2 : P.A l l ≤ 1 := by rw [← P.hA.2 l]; exact Finset.single_le_sum (fun j _ => P.hA.1 l j) (Finset.mem_univ l)
  have h3 : 0 ≤ Sm hs l l ∧ Sm hs l l ≤ 1 := by
    fin_cases l
    · exact ⟨logit_nonneg _, logit_le_one _⟩
    · exact ⟨logit_nonneg _, logit_le_one _⟩
  have h4 := P.hω
  simp only [Tm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [h4.1, h4.2, mul_nonneg (sub_nonneg.2 h4.2) h3.1, mul_nonneg h4.1 h1]
  · nlinarith [h4.1, h4.2, mul_nonneg (sub_nonneg.2 h4.2) (sub_nonneg.2 h3.2), mul_nonneg h4.1 (sub_nonneg.2 h2)]

lemma gLoss_lip (P : Params) (h h' hs : Fin 2 → ℝ) :
    |gLoss P h hs - gLoss P h' hs| ≤ 8 * P.σ ^ 2 * (√(∑ l, h l ^ 2) + √(∑ l, h' l ^ 2)) * √(∑ l, (h l - h' l) ^ 2) := by
  have hσ := sq_nonneg P.σ
  have h1 := (logit_lip (h 0 * (h 0 - h 1)) (h' 0 * (h' 0 - h' 1))).trans (score_lip _ _ _ _)
  have h2 := (logit_lip (h 1 * (h 1 - h 0)) (h' 1 * (h' 1 - h' 0))).trans (score_lip _ _ _ _)
  have c1 := sq_diff_le (Tm_mem P hs 0) (s := s1 h) (s' := s1 h') ⟨logit_nonneg _, logit_le_one _⟩ ⟨logit_nonneg _, logit_le_one _⟩
  have c2 := sq_diff_le (Tm_mem P hs 1) (s := s2 h) (s' := s2 h') ⟨logit_nonneg _, logit_le_one _⟩ ⟨logit_nonneg _, logit_le_one _⟩
  have e : gLoss P h hs - gLoss P h' hs = P.σ ^ 2 * (((Tm P hs 0 0 - s1 h) ^ 2 - (Tm P hs 0 0 - s1 h') ^ 2) +
      ((Tm P hs 1 1 - s2 h) ^ 2 - (Tm P hs 1 1 - s2 h') ^ 2)) := by unfold gLoss; ring
  rw [e, abs_mul, abs_of_nonneg hσ]
  simp only [Fin.sum_univ_two]
  rw [add_comm (h 1 ^ 2), add_comm (h' 1 ^ 2), add_comm ((h 1 - h' 1) ^ 2)] at h2
  have h3 : |s1 h - s1 h'| ≤ _ := h1
  have h4 : |s2 h - s2 h'| ≤ _ := h2
  have h5 := (abs_add_le ((Tm P hs 0 0 - s1 h) ^ 2 - (Tm P hs 0 0 - s1 h') ^ 2) ((Tm P hs 1 1 - s2 h) ^ 2 - (Tm P hs 1 1 - s2 h') ^ 2)).trans (add_le_add c1 c2)
  refine (mul_le_mul_of_nonneg_left h5 hσ).trans ?_
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hσ
  linarith

/-- Change of the teacher field. -/
def Dt (P : Params) (r : ℝ) (z : Fin 2 × Fin 2 → ℝ) : ℝ :=
  2 * P.σ ^ 2 * ∑ l, |Tm P (fun l => r * hstar P z l) l l - Tm P (hstar P z) l l|

lemma gLoss_teacher (P : Params) (h : Fin 2 → ℝ) (r : ℝ) (z : Fin 2 × Fin 2 → ℝ) :
    gLoss P h (fun l => r * hstar P z l) ≤ gLoss P h (hstar P z) + Dt P r z := by
  have hσ := sq_nonneg P.σ
  have h1 : ∀ (t t' s : ℝ), 0 ≤ t ∧ t ≤ 1 → 0 ≤ t' ∧ t' ≤ 1 → 0 ≤ s ∧ s ≤ 1 → (t - s) ^ 2 ≤ (t' - s) ^ 2 + 2 * |t - t'| := fun t t' s ht ht' hs => by
    have := (abs_le.1 (sq_diff_le hs ht ht')).2
    nlinarith
  have c1 := h1 _ _ (s1 h) (Tm_mem P (fun l => r * hstar P z l) 0) (Tm_mem P (hstar P z) 0) ⟨logit_nonneg _, logit_le_one _⟩
  have c2 := h1 _ _ (s2 h) (Tm_mem P (fun l => r * hstar P z l) 1) (Tm_mem P (hstar P z) 1) ⟨logit_nonneg _, logit_le_one _⟩
  unfold gLoss Dt
  rw [Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add c1 c2) hσ]

lemma continuous_logit : Continuous logit := by
  have h : Continuous fun z : ℝ => 1 + Real.exp (-z) := by fun_prop
  exact Continuous.div continuous_const h fun x => (add_pos one_pos (Real.exp_pos _)).ne'

lemma continuous_Tm (P : Params) (l : Fin 2) : Continuous fun hs : Fin 2 → ℝ => Tm P hs l l := by
  simp only [Tm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (Continuous.const_mul ?_ _).add continuous_const
  fin_cases l
  · change Continuous fun h : Fin 2 → ℝ => logit (h 0 * (h 0 - h 1)); exact continuous_logit.comp (by fun_prop)
  · change Continuous fun h : Fin 2 → ℝ => logit (h 1 * (h 1 - h 0)); exact continuous_logit.comp (by fun_prop)

lemma continuous_Dt (P : Params) : Continuous fun q : ℝ × (Fin 2 × Fin 2 → ℝ) => Dt P q.1 q.2 := by
  have h : ∀ l, Continuous fun q : ℝ × (Fin 2 × Fin 2 → ℝ) => |Tm P (fun l => q.1 * hstar P q.2 l) l l - Tm P (hstar P q.2) l l| := fun l => by
    have h1 : Continuous fun q : ℝ × (Fin 2 × Fin 2 → ℝ) => (fun l => q.1 * hstar P q.2 l : Fin 2 → ℝ) := continuous_pi fun l => by unfold hstar; fun_prop
    have h2 : Continuous fun q : ℝ × (Fin 2 × Fin 2 → ℝ) => hstar P q.2 := continuous_pi fun l => by unfold hstar; fun_prop
    exact (((continuous_Tm P l).comp h1).sub ((continuous_Tm P l).comp h2)).abs
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun l _ => h l)

attribute [local irreducible] Dt in
lemma continuous_Dt_right (P : Params) (r : ℝ) : Continuous fun z => Dt P r z := by
  have h : Continuous fun z : Fin 2 × Fin 2 → ℝ => (r, z) := by fun_prop
  exact Continuous.comp (g := fun q : ℝ × (Fin 2 × Fin 2 → ℝ) => Dt P q.1 q.2) (f := fun z => (r, z)) (continuous_Dt P) h

lemma Dt_nonneg (P : Params) (r : ℝ) (z : Fin 2 × Fin 2 → ℝ) : 0 ≤ Dt P r z := by unfold Dt; positivity

lemma Dt_le (P : Params) (r : ℝ) (z : Fin 2 × Fin 2 → ℝ) : Dt P r z ≤ 4 * P.σ ^ 2 := by
  have h1 : ∀ l, |Tm P (fun l => r * hstar P z l) l l - Tm P (hstar P z) l l| ≤ 1 := fun l => by
    have a := Tm_mem P (fun l => r * hstar P z l) l
    have b := Tm_mem P (hstar P z) l
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  unfold Dt; rw [Fin.sum_univ_two]
  nlinarith [h1 0, h1 1, sq_nonneg P.σ]

lemma tendsto_Dt (P : Params) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) : Tendsto (fun j => ∫ z, Dt P (r j) z ∂zLaw) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := zLaw) (F := fun j z => Dt P (r j) z) (f := fun z => Dt P 1 z) (fun _ => 4 * P.σ ^ 2)
    (fun j => ((continuous_Dt P).comp (Continuous.prodMk_right (r j))).aestronglyMeasurable) (integrable_const _)
    (fun j => ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (Dt_nonneg _ _ _)]; exact Dt_le _ _ _)
    (ae_of_all _ fun z => ((continuous_Dt P).comp (Continuous.prodMk_left z)).continuousAt.tendsto.comp hr)
  have h0 : ∀ z, Dt P 1 z = 0 := fun z => by simp [Dt]
  simpa [h0] using h

/-- The loss as a function of `z` and the orthogonal part of the fields. -/
def phiA (P : Params) (th m : ℝ) (z : Fin 2 × Fin 2 → ℝ) (H : Fin 2 → Fin 1 → ℝ) : ℝ := gLoss P (fun l => bvec P th m z l + H l 0) (hstar P z)

lemma continuous_bvec (P : Params) (th m : ℝ) : Continuous (bvec P th m) :=
  continuous_pi fun l => by unfold bvec hExpl; fun_prop

lemma memLp_bvec (P : Params) (th m : ℝ) (l : Fin 2) : MemLp (fun z => bvec P th m z l) 2 zLaw := by
  have h1 := ((memLp_coord (E := Fin 2 × Fin 2) 1 (0, l)).const_mul th).add ((memLp_coord (E := Fin 2 × Fin 2) 1 (1, l)).const_mul m)
  exact (h1.const_mul P.σ).add (memLp_const (piS l * m))

attribute [local irreducible] gLoss logit

set_option maxHeartbeats 800000 in
lemma testFn_phiA (P : Params) (th m : ℝ) : TestFn zLaw (phiA P th m) where
  meas := by
    have h1 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) => (fun l => bvec P th m q.1 l + q.2 l 0 : Fin 2 → ℝ) :=
      measurable_pi_iff.2 fun l => ((measurable_pi_apply l).comp ((continuous_bvec P th m).measurable.comp measurable_fst)).add (by fun_prop)
    have h2 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) => hstar P q.1 :=
      measurable_pi_iff.2 fun l => by unfold hstar; fun_prop
    exact (continuous_gLoss P).measurable.comp (h1.prodMk h2)
  bdd := ⟨2 * P.σ ^ 2, fun z H => by unfold phiA; rw [abs_of_nonneg (gLoss_nonneg _ _ _)]; exact gLoss_le _ _ _⟩
  lip := by
    set bn : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ l, bvec P th m z l ^ 2 with hbn
    have hbm : Measurable bn := Finset.measurable_sum _ fun l _ => ((measurable_pi_apply l).comp (continuous_bvec P th m).measurable).pow_const 2
    have hb0 : ∀ z, 0 ≤ bn z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨16 * P.σ ^ 2, fun z => 2 * √(bn z), by positivity, hbm.sqrt.const_mul 2, ?_, fun z => by positivity, ?_⟩
    · refine MemLp.const_mul ?_ 2
      rw [memLp_two_iff_integrable_sq hbm.sqrt.aestronglyMeasurable]
      have h1 : ∀ z, √(bn z) ^ 2 = bn z := fun z => Real.sq_sqrt (hb0 z)
      simp_rw [h1]
      exact integrable_finsetSum _ fun l _ => (memLp_bvec P th m l).integrable_sq
    · intro z H H'
      have htri : ∀ H : Fin 2 → Fin 1 → ℝ, √(∑ l, (bvec P th m z l + H l 0) ^ 2) ≤ 2 * √(bn z) + 2 * √(nsq H) := fun H => by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h1 : ∑ l, (bvec P th m z l + H l 0) ^ 2 ≤ 2 * bn z + 2 * nsq H := by
          simp only [hbn, nsq, Fin.sum_univ_one, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun l _ => by nlinarith [sq_nonneg (bvec P th m z l - H l 0)]
        nlinarith [Real.sq_sqrt (hb0 z), Real.sq_sqrt (nsq_nonneg H), mul_nonneg (Real.sqrt_nonneg (bn z)) (Real.sqrt_nonneg (nsq H)), hb0 z, nsq_nonneg H]
      have hdiff : ∑ l, ((bvec P th m z l + H l 0) - (bvec P th m z l + H' l 0)) ^ 2 = nsq (H - H') := by
        simp only [nsq, Fin.sum_univ_one, Pi.sub_apply, add_sub_add_left_eq_sub]
      refine (gLoss_lip P _ _ _).trans ?_
      rw [hdiff]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_left (add_le_add (htri H) (htri H')) (show 0 ≤ 8 * P.σ ^ 2 by positivity)
      linarith

/-! ### The risk -/

lemma probTo1_push' {Ω Ω' : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSpace (Ω' j)] {μ : ∀ j, Measure (Ω j)}
    {ν : ∀ j, Measure (Ω' j)} [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    {A : ∀ j, Set (Ω j)} {S : ∀ j, Set (Ω' j)} (hA : ProbTo1 μ A)
    (h : ∀ᶠ j in atTop, ∃ g : Ω j → Ω' j, MeasurePreserving g (μ j) (ν j) ∧ ∀ ω ∈ A j, g ω ∈ S j) : ProbTo1 ν S := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_ (Eventually.of_forall fun j => measureReal_le_one)
  filter_upwards [h] with j hj
  obtain ⟨g, hg, hj⟩ := hj
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have := Measure.le_map_apply (μ := μ j) hg.measurable.aemeasurable (S j)
  rw [hg.map_eq] at this
  have hsub : A j ⊆ g ⁻¹' S j := fun ω hω => hj ω hω
  exact (measure_mono hsub).trans this

/-- Intersection with a measurable event. -/
lemma probTo1_inter {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {A B : ∀ j, Set (Ω j)} (hA : ProbTo1 μ A) (hB : ProbTo1 μ B) (hBm : ∀ j, MeasurableSet (B j)) : ProbTo1 μ fun j => A j ∩ B j := by
  have h1 : Tendsto (fun j => (μ j).real (A j) + (μ j).real (B j) - 1) atTop (𝓝 1) := by
    have := (hA.add hB).sub_const 1; norm_num at this; exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_) fun j => measureReal_le_one
  have h2 : (μ j).real (A j) ≤ (μ j).real (A j ∩ B j) + (μ j).real (B j)ᶜ := by
    refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    by_cases h : x ∈ B j
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  rw [probReal_compl_eq_one_sub (hBm j)] at h2
  simp only; linarith

lemma risk_nonneg (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (Q : Fin d → ℝ) : 0 ≤ risk P u Qs x Q := by
  have h1 : 0 ≤ Q ⬝ᵥ Q := dot_self_nonneg Q
  have h2 := P.hlam
  unfold risk fro2; positivity

lemma continuous_dot_data {n d : ℕ} (v : Fin d → ℝ) (μ : Fin n) (l : Fin 2) : Continuous fun x : Data n d => x μ l ⬝ᵥ v := by
  have h : ∀ i, Continuous fun x : Data n d => x μ l i * v i := fun i => by
    have h1 : Continuous fun x : Data n d => x μ l i := (continuous_apply i).comp ((continuous_apply l).comp (continuous_apply μ))
    exact h1.mul continuous_const
  exact continuous_finsetSum Finset.univ fun i _ => h i

set_option maxHeartbeats 800000 in
lemma continuous_risk_diff (P : Params) {n d : ℕ} (u Qs Q : Fin d → ℝ) :
    Continuous fun x : Data n d => risk P u Qs x Q - riskF P u Qs x Q := by
  have hf : ∀ μ, Continuous fun x : Data n d => fields u Q (x μ) := fun μ => continuous_pi fun l => by
    unfold fields; exact ((continuous_dot_data Q μ l).div_const _).add continuous_const
  have ht : ∀ μ, Continuous fun x : Data n d => tfields Qs (x μ) := fun μ => continuous_pi fun l => by
    unfold tfields; exact (continuous_dot_data Qs μ l).div_const _
  have hSm : ∀ i k, Continuous fun h : Fin 2 → ℝ => Sm h i k := fun i k => by
    have a1 : Continuous s1 := continuous_logit.comp (by fun_prop)
    have a2 : Continuous s2 := continuous_logit.comp (by fun_prop)
    fin_cases i <;> fin_cases k
    · exact a1
    · exact continuous_const.sub a1
    · exact continuous_const.sub a2
    · exact a2
  have hx : ∀ μ k i, Continuous fun x : Data n d => x μ k i := fun μ k i => (continuous_apply i).comp ((continuous_apply k).comp (continuous_apply μ))
  have hT : ∀ i k, Continuous fun h : Fin 2 → ℝ => Tm P h i k := fun i k => by
    have : Continuous fun h : Fin 2 → ℝ => (1 - P.ω) * Sm h i k + P.ω * P.A i k := (continuous_const.mul (hSm i k)).add continuous_const
    exact this
  have b1 : ∀ μ i q, Continuous fun x : Data n d => (Tm P (tfields Qs (x μ)) * x μ - Sm (fields u Q (x μ)) * x μ) i q := fun μ i q => by
    have c1 : ∀ k, Continuous fun x : Data n d => Tm P (tfields Qs (x μ)) i k * x μ k q := fun k => ((hT i k).comp (ht μ)).mul (hx μ k q)
    have c2 : ∀ k, Continuous fun x : Data n d => Sm (fields u Q (x μ)) i k * x μ k q := fun k => ((hSm i k).comp (hf μ)).mul (hx μ k q)
    have c3 := (continuous_finsetSum Finset.univ fun k _ => c1 k).sub (continuous_finsetSum Finset.univ fun k _ => c2 k)
    exact c3
  have b2 : ∀ μ, Continuous fun x : Data n d => ∑ i, ∑ q, ((Tm P (tfields Qs (x μ)) * x μ - Sm (fields u Q (x μ)) * x μ) i q) ^ 2 := fun μ =>
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun q _ => (b1 μ i q).pow 2
  have b3 : ∀ μ, Continuous fun x : Data n d => gLoss P (fields u Q (x μ)) (tfields Qs (x μ)) := fun μ =>
    (continuous_gLoss P).comp ((hf μ).prodMk (ht μ))
  have d1 : Continuous fun x : Data n d => risk P u Qs x Q :=
    continuous_const.mul ((continuous_finsetSum Finset.univ fun μ _ => continuous_const.mul (b2 μ)).add continuous_const)
  have d2 : Continuous fun x : Data n d => riskF P u Qs x Q :=
    continuous_const.mul ((continuous_finsetSum Finset.univ fun μ _ => b3 μ).add continuous_const)
  exact d1.sub d2

lemma frame_dot {d s p : ℕ} {E : Matrix (Fin d) (Fin s) ℝ} {E' : Matrix (Fin d) (Fin p) ℝ} (h1 : Eᵀ * E = 1) (h2 : E'ᵀ * E' = 1) (h3 : Eᵀ * E' = 0)
    (a c : Fin s → ℝ) (b e : Fin p → ℝ) : (E *ᵥ a + E' *ᵥ b) ⬝ᵥ (E *ᵥ c + E' *ᵥ e) = a ⬝ᵥ c + b ⬝ᵥ e := by
  have g : ∀ {q r : ℕ} (A : Matrix (Fin d) (Fin q) ℝ) (B : Matrix (Fin d) (Fin r) ℝ) (v : Fin q → ℝ) (w : Fin r → ℝ), (A *ᵥ v) ⬝ᵥ (B *ᵥ w) = v ⬝ᵥ ((Aᵀ * B) *ᵥ w) := fun A B v w => by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
  have h3' : E'ᵀ * E = 0 := by
    have := congrArg Matrix.transpose h3
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  rw [add_dotProduct, dotProduct_add, dotProduct_add, g, g, g, g, h1, h2, h3, h3']
  simp

/-- An orthonormal frame adapted to the teacher and the positional direction. -/
lemma exists_frame {d : ℕ} {u Qs : Fin d → ℝ} (hunit : u ⬝ᵥ u = 1) (horth : u ⬝ᵥ Qs = 0) (hQ0 : 0 < Qs ⬝ᵥ Qs) :
    ∃ E : Matrix (Fin d) (Fin 2) ℝ, Eᵀ * E = 1 ∧ (∀ i, √(Qs ⬝ᵥ Qs) * E i 0 = Qs i) ∧ ∀ i, E i 1 = u i := by
  set N := √(Qs ⬝ᵥ Qs) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 hQ0
  have hNN : N * N = Qs ⬝ᵥ Qs := Real.mul_self_sqrt hQ0.le
  let E : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i a => if a = 0 then N⁻¹ * Qs i else u i
  have hE : Eᵀ * E = 1 := by
    have a1 : ∑ i, N⁻¹ * Qs i * (N⁻¹ * Qs i) = 1 := by
      have : ∑ i, N⁻¹ * Qs i * (N⁻¹ * Qs i) = N⁻¹ * N⁻¹ * (Qs ⬝ᵥ Qs) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, ← hNN]; field_simp
    have a2 : ∑ i, u i * (N⁻¹ * Qs i) = 0 := by
      have : ∑ i, u i * (N⁻¹ * Qs i) = N⁻¹ * (u ⬝ᵥ Qs) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, horth, mul_zero]
    have a3 : ∑ i, N⁻¹ * Qs i * u i = 0 := by rw [← a2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have a4 : ∑ i, u i * u i = 1 := hunit
    ext a b
    rw [Matrix.mul_apply]
    fin_cases a <;> fin_cases b
    · simpa [E] using a1
    · simpa [E] using a3
    · simpa [E] using a2
    · simpa [E] using a4
  refine ⟨E, hE, fun i => ?_, fun i => by simp [E]⟩
  simp only [E, Matrix.of_apply, if_true]; rw [← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]

/-- The value of the risk at the explored weight. -/
lemma attn_value (P : Params) (th m : ℝ) {n d p : ℕ} (hd : 0 < d) {u Qs : Fin d → ℝ} (hQ0 : 0 < Qs ⬝ᵥ Qs) {E : Matrix (Fin d) (Fin 2) ℝ}
    {E' : Matrix (Fin d) (Fin p) ℝ} (hE : Eᵀ * E = 1) (hE2 : E'ᵀ * E' = 1) (hE3 : Eᵀ * E' = 0) (hEQ : ∀ i, √(Qs ⬝ᵥ Qs) * E i 0 = Qs i)
    (hEu : ∀ i, E i 1 = u i) (z : Fin n → Fin 2 × Fin 2 → ℝ) (G : (Fin n × Fin 2) × Fin p → ℝ) (R : Fin p → Fin 1 → ℝ) (x : Data n d)
    (hx : ∀ μ l i, x μ l i = P.σ * (∑ a, z μ (a, l) * E i a + ∑ k, G ((μ, l), k) * E' i k)) :
    ∃ Q, riskF P u Qs x Q = (n : ℝ)⁻¹ * ∑ μ, gLoss P (fun l => bvec P th m (z μ) l + ∑ k, G ((μ, l), k) * R k 0) (fun l => √(Qs ⬝ᵥ Qs / d) * hstar P (z μ) l) +
        (n : ℝ)⁻¹ * (P.lam / 2 * (d * ((th ^ 2 + m ^ 2) + (∑ k, ∑ b, R k b ^ 2) / P.σ ^ 2))) := by
  have hσ := P.hσ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  set N := √(Qs ⬝ᵥ Qs) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 hQ0
  set r := √(Qs ⬝ᵥ Qs / d) with hr
  have hxv : ∀ μ l, x μ l = P.σ • (E *ᵥ (fun a => z μ (a, l)) + E' *ᵥ fun k => G ((μ, l), k)) := fun μ l => by
    funext i
    simp only [hx, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    congr 2
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  let Q : Fin d → ℝ := √(d : ℝ) • (E *ᵥ ![th, m] + E' *ᵥ fun k => (P.σ)⁻¹ * R k 0)
  have hu : u = E *ᵥ ![0, 1] + E' *ᵥ 0 := by
    funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hEu]
  have hQs : Qs = N • (E *ᵥ ![1, 0] + E' *ᵥ 0) := by
    funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hEQ]
  have hm : mOv u Q = m := by
    unfold mOv
    have : u ⬝ᵥ Q = √(d : ℝ) * m := by
      rw [hu]; simp only [Q]
      rw [dotProduct_smul, frame_dot hE hE2 hE3]; simp [dotProduct, Fin.sum_univ_two]
    rw [this]; field_simp
  have hf : ∀ μ, fields u Q (x μ) = fun l => bvec P th m (z μ) l + ∑ k, G ((μ, l), k) * R k 0 := fun μ => by
    funext l
    have h1 : x μ l ⬝ᵥ Q = √(d : ℝ) * (P.σ * (z μ (0, l) * th + z μ (1, l) * m) + ∑ k, G ((μ, l), k) * R k 0) := by
      rw [hxv]; simp only [Q]
      rw [smul_dotProduct, dotProduct_smul, frame_dot hE hE2 hE3]
      have h2 : (fun k => G ((μ, l), k)) ⬝ᵥ (fun k => (P.σ)⁻¹ * R k 0) = (P.σ)⁻¹ * ∑ k, G ((μ, l), k) * R k 0 := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h2]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp
    simp only [fields, hm, h1, bvec, hExpl]
    field_simp; ring
  have ht : ∀ μ, tfields Qs (x μ) = fun l => r * hstar P (z μ) l := fun μ => by
    funext l
    have h1 : x μ l ⬝ᵥ Qs = N * (P.σ * z μ (0, l)) := by
      rw [hxv, hQs, smul_dotProduct, dotProduct_smul, frame_dot hE hE2 hE3]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      ring
    have h2 : r = N / √(d : ℝ) := Real.sqrt_div hQ0.le _
    simp only [tfields, h1, h2, hstar]; ring
  have hQQ : Q ⬝ᵥ Q = d * ((th ^ 2 + m ^ 2) + (∑ k, ∑ b, R k b ^ 2) / P.σ ^ 2) := by
    simp only [Q]
    rw [smul_dotProduct, dotProduct_smul, frame_dot hE hE2 hE3, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hd0.le]
    congr 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_one, Finset.sum_div]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by field_simp
  refine ⟨Q, ?_⟩
  have hval : riskF P u Qs x Q = (n : ℝ)⁻¹ * ∑ μ, gLoss P (fun l => bvec P th m (z μ) l + ∑ k, G ((μ, l), k) * R k 0) (fun l => r * hstar P (z μ) l) +
      (n : ℝ)⁻¹ * (P.lam / 2 * (d * ((th ^ 2 + m ^ 2) + (∑ k, ∑ b, R k b ^ 2) / P.σ ^ 2))) := by
    rw [riskF, hQQ, mul_add]
    congr 2
    exact Finset.sum_congr rfl fun μ _ => by rw [hf, ht]
  exact hval

/-- The reduction to the fields as an event of probability tending to one. -/
lemma gram_event (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) (hn : Tendsto n atTop atTop) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
      ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) (fun j => {x | ∀ Q, |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ c j}) ∧
      ∀ j, MeasurableSet {x : Data (n j) (d j) | ∀ Q, |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ c j} := by
  obtain ⟨Cg, hCg, hgram⟩ := lem_gram (u := u) (Qs := Qs) P hS.sizes
  have hG : ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q, |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ Cg * √(Real.log (n j) / d j)} := by
    have h1 : Tendsto (fun j => 1 - ((n j : ℝ) ^ 2)⁻¹) atTop (𝓝 1) := by
      have h2 : Tendsto (fun j => ((n j : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hn))
      simpa using h2.const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds hgram (Eventually.of_forall fun j => measureReal_le_one)
  have hGm : ∀ j, MeasurableSet {x : Data (n j) (d j) | ∀ Q, |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ Cg * √(Real.log (n j) / d j)} := fun j => by
    have hcl : IsClosed {x : Data (n j) (d j) | ∀ Q, |risk P (u j) (Qs j) x Q - riskF P (u j) (Qs j) x Q| ≤ Cg * √(Real.log (n j) / d j)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun Q => isClosed_le (continuous_risk_diff P (u j) (Qs j) Q).abs continuous_const
    have : BorelSpace (Data (n j) (d j)) := inferInstanceAs (BorelSpace (Fin (n j) → Fin 2 → Fin (d j) → ℝ))
    exact hcl.measurableSet
  have hlog : Tendsto (fun j => Cg * √(Real.log (n j) / d j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => Real.log (n j) / (n j : ℝ)) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (tendsto_natCast_atTop_atTop.comp hn)
    have h2 := h1.mul hS.sizes.ratio
    rw [zero_mul] at h2
    have h3 : Tendsto (fun j => Real.log (n j) / (d j : ℝ)) atTop (𝓝 0) := by
      refine h2.congr' ?_
      filter_upwards [hn.eventually_gt_atTop 0] with j hj
      have : (n j : ℝ) ≠ 0 := (Nat.cast_pos.2 hj).ne'
      field_simp
    simpa using h3.sqrt.const_mul Cg
  exact ⟨_, hlog, hG, hGm⟩

set_option maxHeartbeats 1600000 in
theorem ach_risk (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) (th m : ℝ) {J : ℕ}
    {V : Fin J → (Fin 2 × Fin 2 → ℝ) × (Fin J → Fin 2 → ℝ) → Fin 2 → ℝ} {e : Fin J → ℝ} (hV : OrthoFam zLaw V e) (C : Fin 1 → Fin J → ℝ) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤
      ∫ ω, phiA P th m ω.1 (idealF V (√α)⁻¹ C ω) ∂sampLaw zLaw 2 J +
        P.lam / (2 * α) * ((th ^ 2 + m ^ 2) + (∑ b, ∑ j, C b j ^ 2) / P.σ ^ 2) + ε} := by
  intro ε hε
  have hσ := P.hσ
  obtain ⟨hn, hp, hρ⟩ := sizes_sub hS.hα hS.sizes 2
  obtain ⟨ε', hε', hev⟩ := ridge_ev hS.hα P.hlam P.hσ hS.sizes (th ^ 2 + m ^ 2) (∑ b, ∑ j, C b j ^ 2) (show 0 < ε / 2 by positivity)
  let r : ℕ → ℝ := fun j => √(Qs j ⬝ᵥ Qs j / d j)
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hS.teacher
    rw [Real.sqrt_one] at h; exact h
  have hDm : ∀ j, Continuous fun z => Dt P (r j) z := fun j => continuous_Dt_right P (r j)
  have hach := ach_test hV hn hp hρ C (testFn_phiA P th m) (φ' := fun j z H => gLoss P (fun l => bvec P th m z l + H l 0) (fun l => r j * hstar P z l))
    (D := fun j => Dt P (r j)) (fun j z H => gLoss_teacher P _ _ _)
    (fun j => Integrable.of_bound (hDm j).aestronglyMeasurable (4 * P.σ ^ 2) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Dt_nonneg _ _ _)]; exact Dt_le _ _ _)) (fun j => (hDm j).measurable) (fun j z => Dt_nonneg _ _ _) (tendsto_Dt P hr) ε' hε'
  -- the field form of the risk
  have hF : ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∃ Q, riskF P (u j) (Qs j) x Q ≤
      ∫ ω, phiA P th m ω.1 (idealF V (√α)⁻¹ C ω) ∂sampLaw zLaw 2 J +
        P.lam / (2 * α) * ((th ^ 2 + m ^ 2) + (∑ b, ∑ j, C b j ^ 2) / P.σ ^ 2) + ε / 2} := by
    refine probTo1_push' hach ?_
    have hQpos : ∀ᶠ j in atTop, 0 < Qs j ⬝ᵥ Qs j / d j := hS.teacher.eventually (lt_mem_nhds one_pos)
    filter_upwards [hev, hQpos] with j hj hQj
    have hd0 : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.sizes.pos j).2
    have hQ0 : 0 < Qs j ⬝ᵥ Qs j := by
      have := mul_pos hQj hd0; rwa [div_mul_cancel₀ _ hd0.ne'] at this
    obtain ⟨E, hE, hEQ, hEu⟩ := exists_frame (hS.unit j) (hS.orth j) hQ0
    obtain ⟨E', hE1, hE2, hE3⟩ := exists_compl E hE
    refine ⟨_, mp_data (L := 2) (n := n j) P.σ (Equiv.prodComm (Fin 2) (Fin 2)) E E' hE1, fun y hy => ?_⟩
    obtain ⟨R, hR1, hR2⟩ := hy
    obtain ⟨Q, hQ⟩ := attn_value P th m (hS.sizes.pos j).2 hQ0 hE hE2 hE3 hEQ hEu y.1 y.2 R _ (fun μ l i => rfl)
    refine ⟨Q, ?_⟩
    refine hQ.le.trans ?_
    exact hj _ _ _ hR1 hR2
  obtain ⟨c, hc, hG, hGm⟩ := gram_event P hS hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (probTo1_inter hF hG hGm) tendsto_const_nhds ?_ (Eventually.of_forall fun j => measureReal_le_one)
  filter_upwards [hc.eventually (ge_mem_nhds (show 0 < ε / 2 by positivity))] with j hj
  refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
  obtain ⟨⟨Q, hQ⟩, hx2⟩ := hx
  have h1 : minRisk P (u j) (Qs j) x Set.univ ≤ risk P (u j) (Qs j) x Q := csInf_le ⟨0, by
    rintro _ ⟨Q', _, rfl⟩; exact risk_nonneg P _ _ _ _⟩ ⟨Q, Set.mem_univ _, rfl⟩
  have h2 := (abs_le.1 (hx2 Q)).2
  change minRisk P (u j) (Qs j) x Set.univ ≤ _
  linarith

end Explore

end GaussianComparison.Attention
