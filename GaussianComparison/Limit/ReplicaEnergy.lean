/- Localization of an actual Gibbs draw via the frozen free energy at a lower temperature parameter. -/
import GaussianComparison.Limit.HierLim
import GaussianComparison.Limit.ReplicaSigned

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open PureCode
variable {n p m : ℕ}

private lemma boltz_v (b : ℝ) (x : (Noise n p 1 → ℝ) × Code p m) (i : Fin m) :
    boltz b (Xc x.1) (x.2 i) = exp (-b * vR n p x.1 (x.2 i)) := by
  rw [boltz,vR,Real.sqrt_mul (Nat.cast_nonneg _),mul_assoc]

/-- Comparison with the warmer Gibbs law by nonnegativity of relative entropy. -/
theorem gibbs_excess [NeZero m] {b l : ℝ} (hl : 0 < l) (hb : l < b)
    (x : (Noise n p 1 → ℝ) × Code p m) :
    ∑ i, prob b (Xc x.1) x.2 i * (vR n p x.1 (x.2 i) - vmin x) ≤
      l / (b-l) * (vmin x - Fsoft l x) := by
  let Z := fun t => part t (Xc x.1) x.2
  let P := fun t => prob t (Xc x.1) x.2
  have hz (t) : 0 < Z t := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have hp (t i) : 0 < P t i := div_pos (exp_pos _) (hz t)
  have he (t i) : log (P t i) = -t * vR n p x.1 (x.2 i) - log (Z t) := by
    unfold P prob
    rw [boltz_v t x,log_div (exp_pos _).ne' (hz t).ne',log_exp]
  have hf (t) : Fsoft t x = -(1/t) * log (Z t) := by
    unfold Fsoft Z part
    simp_rw [boltz_v _ x]
  have hmin (t) (ht : 0 < t) : -t * vmin x ≤ log (Z t) := by
    have h : Fsoft t x ≤ vmin x := le_ciInf fun i => Fsoft_le ht x i
    rw [hf] at h
    field_simp at h
    linarith
  have hpt (i : Fin m) :
      (b-l) * (P b i * (vR n p x.1 (x.2 i) - vmin x)) -
        l * (vmin x - Fsoft l x) * P b i ≤ P l i - P b i := by
    have a := log_le_sub_one_of_pos (div_pos (hp l i) (hp b i))
    rw [log_div (hp l i).ne' (hp b i).ne',he,he] at a
    have c := mul_le_mul_of_nonneg_right a (hp b i).le
    rw [sub_mul (P l i / P b i),div_mul_cancel₀ _ (hp b i).ne',one_mul] at c
    have d := mul_le_mul_of_nonneg_right (hmin b (hl.trans hb)) (hp b i).le
    have e : l * (vmin x - Fsoft l x) = l * vmin x + log (Z l) := by
      rw [hf]; field_simp; ring
    rw [e]
    linarith only [c,d]
  have h := sum_le_sum (s := univ) (fun i _ => hpt i)
  unfold P at h
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,prob_sum,prob_sum] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hb)]
  linarith only [h]

def deviation (b c : ℝ) (x : (Noise n p 1 → ℝ) × Code p m) :=
  ∑ i, prob b (Xc x.1) x.2 i * |vR n p x.1 (x.2 i) - c|

theorem deviation_meas (b c : ℝ) :
    Measurable (deviation (n := n) (p := p) (m := m) b c) := by
  have h (i : Fin m) : Measurable (fun x : (Noise n p 1 → ℝ) × Code p m =>
      boltz b (Xc x.1) (x.2 i)) := by
    simp_rw [boltz_v b]
    exact continuous_exp.measurable.comp (measurable_const.mul (measurable_vR_i i))
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((h i).div (Finset.measurable_fun_sum _ fun j _ => h j)).mul
      ((measurable_vR_i i).sub measurable_const).abs

theorem deviation_bound [NeZero m] {b l c d : ℝ} (hl : 0 < l) (hb : l < b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (x : (Noise n p 1 → ℝ) × Code p m) :
    deviation b c x ≤ l/(b-l) * (vmin x - Fsoft l x) + (vmin x - c) + 2*d +
      {y | vmin y ≤ c-d}.indicator (fun _ => 2*c) x := by
  let a := {y : (Noise n p 1 → ℝ) × Code p m | vmin y ≤ c-d}.indicator (fun _ => 2*c) x
  have h (i : Fin m) : |vR n p x.1 (x.2 i) - c| ≤
      vR n p x.1 (x.2 i) - vmin x + (vmin x - c + 2*d + a) := by
    unfold a
    rw [Set.indicator]
    split
    · exact abs_le.mpr ⟨by linarith [vR_nonneg x.1 (x.2 i)],by linarith⟩
    · rename_i h
      change ¬ vmin x ≤ c-d at h
      exact abs_le.mpr ⟨by linarith [vmin_le x i],by linarith⟩
  have u := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (prob_unit b (Xc x.1) x.2 i).1)
  simp_rw [mul_add _ (vR _ _ _ _ - vmin x)] at u
  rw [sum_add_distrib,← sum_mul,prob_sum,one_mul] at u
  exact u.trans ((add_le_add_left (gibbs_excess hl hb x) _).trans_eq (by unfold a; ring))

theorem deviation_nn (b c : ℝ) (x : (Noise n p 1 → ℝ) × Code p m) :
    0 ≤ deviation b c x :=
  sum_nonneg fun _ _ => mul_nonneg (prob_unit ..).1 (abs_nonneg _)

variable {α γ b : ℝ} {N P : ℕ → ℕ}

theorem deviation_int (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < b) (hs : Sizes α N P) (j : ℕ) :
    Integrable (deviation b (√(sq α γ) * N j)) (μ γ N P j) := by
  obtain ⟨l,hk,hlb⟩ := exists_between hb
  have hl := lt_trans (hier_opt hα hγ).2.2.2.1 hk
  let c := √(sq α γ)
  have hc : 0 ≤ c := sqrt_nonneg _
  let d : ℝ := 1
  let S := fun j => {x | v1 γ N P j x ≤ (c-d) * N j}
  have hn := (hs.pos j).1
  have hp := (hs.pos j).2
  have hn' : 0 < (N j : ℝ) := by exact_mod_cast hn
  have : NeZero (Mcode γ (P j)) := ⟨(Mcode_pos ..).ne'⟩
  have hm : MeasurableSet (S j) := measurableSet_le (measurable_v1 j hn) measurable_const
  have hv := integrable_v1 (γ := γ) (n := N) (p := P) j hn hp
  have hf : Integrable (fun x => softMin γ N P l j x) (μ γ N P j) := by
    simp_rw [softMin_eq l j hn]
    exact integrable_Fsoft j hp hl
  have h₁ := (hv.sub hf).const_mul (l/(b-l))
  have h₂ := hv.sub (integrable_const (c*N j))
  have h₃ : Integrable (fun _ => 2*(d*N j)) (μ γ N P j) := integrable_const _
  have h₄ := (integrable_const (μ := μ γ N P j) (2*(c*N j))).indicator hm
  have hi := ((h₁.add h₂).add h₃).add h₄
  refine hi.mono' (deviation_meas ..).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_eq_abs,abs_of_nonneg (deviation_nn ..)]
  simp only [Pi.add_apply, Pi.sub_apply,S,v1_eq_vmin j hn,softMin_eq l j hn, sub_mul c d]
  exact deviation_bound hl hlb (mul_nonneg hc hn'.le) (mul_nonneg zero_le_one hn'.le) x

/-- Mean absolute energy error for one selected word in the original ensemble. -/
theorem selected_energy (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < b) (hs : Sizes α N P) :
    Tendsto (fun j => (∫ x, deviation b (√(sq α γ) * N j) x ∂μ γ N P j) / N j)
      atTop (𝓝 0) := by
  obtain ⟨l,hk,hlb⟩ := exists_between hb
  have hl := lt_trans (hier_opt hα hγ).2.2.2.1 hk
  let c := √(sq α γ)
  have hc : 0 ≤ c := sqrt_nonneg _
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun j =>
    ha.trans_le (div_nonneg (integral_nonneg (fun x => deviation_nn _ _ x)) (Nat.cast_nonneg _)), ?_⟩
  intro ε hε
  let d := ε/4
  have hd : 0 < d := by unfold d; positivity
  let S := fun j => {x | v1 γ N P j x ≤ (c-d) * N j}
  have ht : Tendsto (fun j => (μ γ N P j).real (S j)) atTop (𝓝 0) :=
    pure_lower_tail hα hγ hd hs
  have h := ((((lem_frozen_b hα hγ hk hs).const_mul (l/(b-l))).add
    ((thm_hiersupinf_lim hα hγ hs).sub_const c)).add_const (2*d)).add (ht.mul_const (2*c))
  filter_upwards [h.eventually (gt_mem_nhds (by dsimp [c,d]; linarith : _ < ε))] with j hj
  apply lt_of_le_of_lt _ hj
  have hn := (hs.pos j).1
  have hp := (hs.pos j).2
  have hn' : 0 < (N j : ℝ) := by exact_mod_cast hn
  have : NeZero (Mcode γ (P j)) := ⟨(Mcode_pos ..).ne'⟩
  have hm : MeasurableSet (S j) := measurableSet_le (measurable_v1 j hn) measurable_const
  have hv := integrable_v1 (γ := γ) (n := N) (p := P) j hn hp
  have hf : Integrable (fun x => softMin γ N P l j x) (μ γ N P j) := by
    simp_rw [softMin_eq l j hn]
    exact integrable_Fsoft j hp hl
  have h₁ := (hv.sub hf).const_mul (l/(b-l))
  have h₂ := hv.sub (integrable_const (c*N j))
  have h₃ : Integrable (fun _ => 2*(d*N j)) (μ γ N P j) := integrable_const _
  have h₄ := (integrable_const (μ := μ γ N P j) (2*(c*N j))).indicator hm
  have hi := ((h₁.add h₂).add h₃).add h₄
  have hm' := integral_mono_of_nonneg
    (μ := μ γ N P j) (f := deviation b (c*N j)) (ae_of_all _ (fun x => deviation_nn _ _ x)) hi
  refine (div_le_div_of_nonneg_right (hm' ?_) hn'.le).trans (le_of_eq ?_)
  · filter_upwards with x
    simp only [Pi.add_apply, Pi.sub_apply,S,v1_eq_vmin j hn,softMin_eq l j hn, sub_mul c d]
    exact deviation_bound hl hlb (mul_nonneg hc hn'.le) (mul_nonneg hd.le hn'.le) x
  · rw [integral_add' ((h₁.add h₂).add h₃) h₄,integral_add' (h₁.add h₂) h₃,
      integral_add' h₁ h₂]
    simp only [Pi.sub_apply]
    rw [integral_const_mul,integral_sub hv (integrable_const _),
      integral_indicator_const _ hm]
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,c]
    field_simp
end GaussianComparison.Limit.Replica
