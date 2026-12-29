/- Averaging the conditional collision law. Good sets may vary in dimension.
No measurable eigenvector selection or almost sure coupling is needed. -/
import GaussianComparison.Limit.ReplicaConditional
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
attribute [local instance] code_prob

theorem average_good {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (G : ∀ j, Set (Ω j)) (hg : ∀ j, (G j).Nonempty) (hm : ∀ j, MeasurableSet (G j))
    (hbad : ProbTo0 μ (fun j => (G j)ᶜ)) (F : ∀ j, Ω j → ℝ)
    (hf : ∀ j, Measurable (F j)) (hu : ∀ j x, |F j x| ≤ 1) {c : ℝ}
    (h : ∀ x : ∀ j, Ω j, (∀ j, x j ∈ G j) → Tendsto (fun j => F j (x j)) atTop (𝓝 c)) :
    Tendsto (fun j => ∫ x, F j x ∂μ j) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hex (j : ℕ) : ∃ x ∈ G j, ∀ y ∈ G j, ε/2 ≤ |F j y - c| → ε/2 ≤ |F j x - c| := by
    by_cases hn : ∃ y ∈ G j, ε/2 ≤ |F j y - c|
    · obtain ⟨x,hx,ht⟩ := hn
      exact ⟨x,hx,fun _ _ _ => ht⟩
    obtain ⟨x,hx⟩ := hg j
    exact ⟨x,hx,fun y hy ht => (hn ⟨y,hy,ht⟩).elim⟩
  choose x hx hx' using hex
  have ht := (h x hx).eventually (Metric.ball_mem_nhds c (half_pos he))
  have hs : Tendsto (fun j => (μ j).real (G j)ᶜ * (1+|c|)) atTop (𝓝 0) := by
    simpa using (show Tendsto _ _ _ from hbad).mul_const (1+|c|)
  filter_upwards [ht,hs.eventually (gt_mem_nhds (half_pos he))] with j hj hj'
  rw [Real.dist_eq] at hj
  have hi : Integrable (F j) (μ j) := (integrable_const (1:ℝ)).mono'
    (hf j).aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hu j y)
  have hk := (integrable_const (μ := μ j) (1+|c|)).indicator (hm j).compl
  have hi' := hi.sub (integrable_const c)
  rw [Real.dist_eq,← show (∫ _ : Ω j, c ∂μ j) = c by simp,← integral_sub hi (integrable_const c)]
  refine (abs_integral_le_integral_abs ..).trans_lt ((integral_mono hi'.abs
    ((integrable_const (ε/2)).add hk) ?_).trans_lt ?_)
  · intro y
    change |F j y - c| ≤ ε/2 + (G j)ᶜ.indicator (fun _ => 1+|c|) y
    by_cases hy : y ∈ G j
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hy),add_zero]
      exact le_of_not_gt fun h' => hj.not_ge (hx' j y hy h'.le)
    rw [indicator_of_mem (mem_compl hy)]
    exact (abs_sub _ _).trans (by have := hu j y; linarith)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hk,integral_indicator (hm j).compl,
      setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul]
    linarith

private theorem diag_props {p n : ℕ} (hn : 0 < n) (m : ℕ) (β : ℝ) :
    let F := fun X : Mat n p => ((m:ℝ)+1) * ∫ R, mix m β X 2 (value X R) ∂shellUnif p
    Measurable F ∧ ∀ X, |F X| ≤ 1 := by
  intro F
  have he : F = fun X => ∫ C, ∑ i, prob β X C i ^ 2 ∂codeMeas p (m+1) := by
    funext X
    simpa only [F,mul_one] using (marked_code hn β X m 2 (F := fun _ => 1) measurable_const
      (A := 1) (fun _ => by simp)).symm
  rw [he]
  constructor
  · have hm (i : Fin (m+1)) : Measurable (fun z : Mat n p × (Fin (m+1) → Mat p 1) =>
        boltz β z.1 (z.2 i)) := by simp only [boltz,sqn,frob,Matrix.mul_apply]; fun_prop
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact Finset.measurable_sum _ fun i _ =>
      ((hm i).div (Finset.measurable_sum _ fun j _ => hm j)).pow_const 2
  intro X
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  filter_upwards with C
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  refine (sum_le_sum (g := fun i => prob β X C i) ?_).trans (prob_sum β X C).le
  intro i _
  rw [pow_two]
  exact mul_le_of_le_one_left (prob_unit β X C i).1 (prob_unit β X C i).2

set_option maxHeartbeats 800000 in
theorem orig_limit {dimB : ℕ → ℕ} (n m : ℕ → ℕ) (r : ℕ → ℝ) {γ α β κ l q : ℝ}
    (ha : 0 < α) (hk : 0 < κ) (hb : κ < β) (hq : 0 < q)
    (scale : (q-l) / √q = 1/(α*κ)) (hn : ∀ j, 0 < n j) (hr : ∀ j, 0 < r j)
    (hsize : ∀ j, r j * (↑(dimB j+1 : ℕ):ℝ) = n j) (hr' : Tendsto r atTop (𝓝 α))
    (hM : ∀ j, Mcode γ (dimB j+1) = m j+1)
    (G : ∀ j, Set (Mat (n j) (dimB j+1))) (hg : ∀ j, (G j).Nonempty)
    (hm : ∀ j, MeasurableSet (G j))
    (hbad : ProbTo0 (fun j => Xlaw (n j) (dimB j+1)) (fun j => (G j)ᶜ))
    (hs : ∀ X : ∀ j, Mat (n j) (dimB j+1), (∀ j, X j ∈ G j) →
      ∃ (s : Band dimB) (L U : ℝ), 0 < L ∧
      (∀ j, s.l j = dW (r j) (X j) (s.o j)) ∧
      (∀ j, s.d j = fun i => dW (r j) (X j) ((s.o j).succAbove i)) ∧
      (∀ j i, s.l j ≤ dW (r j) (X j) i) ∧ (∀ j i, dW (r j) (X j) i ∈ Icc L U) ∧
      Tendsto s.l atTop (𝓝 l) ∧ Tendsto s.b atTop (𝓝 q) ∧ Tendsto s.c atTop (𝓝 q) ∧
      Tendsto (fun j => ((m j:ℝ)+1) * s.test j (mix (m j) β (X j) 1) (s.inside j)ᶜ)
        atTop (𝓝 0)) :
    Tendsto (fun j => orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0)
      atTop (𝓝 (1 - κ/β)) := by
  simp_rw [fun j => orig_collision (β := β) (hn j) (hM j)]
  apply average_good _ G hg hm hbad _ (fun j => (diag_props (p := dimB j+1) (hn j) (m j) β).1)
    (fun j => (diag_props (p := dimB j+1) (hn j) (m j) β).2)
  intro X hx
  obtain ⟨s,L,U,hL,hl,hd,hmin,bounds,hbot,hlo,hhi,hloc⟩ := hs X hx
  refine (conditional_diagonal s n m X r ha hk hb hL hq scale hn hr hsize hr'
    hl hd hmin bounds hbot hlo hhi hloc).congr' ?_
  filter_upwards with j
  rw [hl,hd,shell_to_ray (hn j) (X j) (s.o j) (hr j) (hsize j)
    (mix_properties _ (hk.trans hb).le _ 2).1.measurable]
end GaussianComparison.Limit.Replica
