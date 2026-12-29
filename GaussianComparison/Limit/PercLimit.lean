import GaussianComparison.Limit.PercTrunc

/-! From bounded positive-temperature pressure to the uncapped ground state.
The external pressure theorem enters only through convergence for each fixed
integer cap and each fixed positive integer inverse temperature. -/
open Finset Real MeasureTheory Filter Topology
noncomputable section
namespace GaussianComparison.Limit.Perc

section
variable {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
  {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]

private lemma transfer {Y : ∀ j, Ω j → ℝ} (hi : ∀ j, Integrable (Y j) (μ j))
    {Z : ℕ → ∀ j, Ω j → ℝ} (hz : ∀ m j, Integrable (Z m j) (μ j))
    {v b : ℕ → ℝ} (hv : ∀ m, ConvL1 μ (Z m) (v m)) (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ m, ∀ᶠ j in atTop, (∫ x, |Y j x - Z m j x| ∂μ j) ≤ b m) :
    ∃ a, Tendsto v atTop (𝓝 a) ∧ ConvL1 μ Y a := by
  have near (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m in atTop, ∀ᶠ j in atTop, (∫ x, |Y j x - v m| ∂μ j) < ε := by
    filter_upwards [hb.eventually (gt_mem_nhds (half_pos hε))] with m hm
    filter_upwards [hd m, (hv m).eventually (gt_mem_nhds (half_pos hε))] with j hj hj'
    have h1 := ((hi j).sub (hz m j)).abs
    have h2 := ((hz m j).sub (integrable_const (v m))).abs
    refine lt_of_le_of_lt (integral_mono ((hi j).sub (integrable_const (v m))).abs
      (h1.add h2) (fun x => abs_sub_le _ _ _)) ?_
    rw [integral_add' h1 h2]
    exact lt_of_lt_of_eq (add_lt_add (hj.trans_lt hm) hj') (add_halves ε)
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (near _ (half_pos hε))
    refine ⟨N, fun k hk l hl => ?_⟩
    obtain ⟨j,hk',hl'⟩ := ((hN k hk).and (hN l hl)).exists
    have h1 := ((hi j).sub (integrable_const (v k))).abs
    have h2 := ((hi j).sub (integrable_const (v l))).abs
    have hu := integral_mono (integrable_const |v k - v l|) (h1.add h2)
      (fun x => show |v k - v l| ≤ |Y j x - v k| + |Y j x - v l| by
        rw [abs_sub_comm (Y j x) (v k)]; exact abs_sub_le _ _ _)
    rw [integral_add' h1 h2, integral_const, probReal_univ, one_smul] at hu
    rw [Real.dist_eq]
    exact hu.trans_lt ((add_lt_add hk' hl').trans_eq (add_halves ε))
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a,ha,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨m,hm,hm'⟩ := ((near _ (half_pos hε)).and
    (Metric.tendsto_nhds.mp ha _ (half_pos hε))).exists
  rw [Real.dist_eq] at hm'
  filter_upwards [hm] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h1 := ((hi j).sub (integrable_const (v m))).abs
  have h2 : Integrable (fun _ => |v m - a|) (μ j) := integrable_const _
  refine lt_of_le_of_lt (integral_mono ((hi j).sub (integrable_const a)).abs
    (h1.add h2) (fun x => abs_sub_le _ _ _)) ?_
  rw [integral_add' h1 h2, integral_const, probReal_univ, one_smul]
  exact (add_lt_add hj hm').trans_eq (add_halves ε)
end

variable {n p : ℕ}

def free (M b : ℕ) (x : Fin n → Row p) : ℝ :=
  -log (∑ σ : Sign p, exp (-((b : ℝ)+1) * cost M 0 x σ)) / (((b : ℝ)+1)*n)

theorem soft_error (hn : 0 < n) (M b : ℕ) (x : Fin n → Row p) :
    |energy M x - free M b x| ≤ (p : ℝ) / n * log 2 / (b+1) := by
  let β := (b : ℝ)+1
  have hβ : 0 < β := by unfold β; positivity
  have hn' : (0:ℝ) < n := by positivity
  let f := fun σ => exp (-β * cost M 0 x σ)
  have h1 : exp (-β * ground M 0 x) ≤ ∑ σ, f σ := by
    obtain ⟨σ,hσ,he⟩ := exists_mem_eq_inf' univ_nonempty (cost M 0 x)
    rw [ground, he]
    exact single_le_sum (f := f) (fun _ _ => (exp_pos _).le) hσ
  have h2 : ∑ σ, f σ ≤ (2:ℝ)^p * exp (-β * ground M 0 x) := by
    calc
      _ ≤ ∑ _σ : Sign p, exp (-β * ground M 0 x) :=
        sum_le_sum fun σ hσ => exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (inf'_le _ hσ) (neg_nonpos.mpr hβ.le))
      _ = _ := by simp [Sign]
  have hl := log_le_log (exp_pos _) h1
  have hu := log_le_log ((exp_pos _).trans_le h1) h2
  rw [log_exp] at hl
  rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp] at hu
  change |ground M 0 x / n - -log (∑ σ, f σ) / (β*n)| ≤ (p:ℝ) / n * log 2 / β
  rw [abs_of_nonneg]
  · field_simp
    linarith
  · field_simp
    linarith

private lemma fInt (hn : 0 < n) (hp : 0 < p) (M b : ℕ) :
    Integrable (free M b) (rows n p) := by
  have he := ((gInt (n := n) hp M 0).div_const (n:ℝ)).abs
  apply (he.add (integrable_const ((p:ℝ) / n * log 2 / (b+1)))).mono'
  · unfold free cost field loss
    apply Measurable.aestronglyMeasurable
    simp only [Nat.not_lt_zero,ite_false]
    fun_prop
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    change |free M b x| ≤ |energy M x| + _
    have h := abs_sub_abs_le_abs_sub (free M b x) (energy M x)
    rw [abs_sub_comm (free M b x)] at h
    linarith [soft_error hn M b x]

theorem ground_limit {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p)
    (v : ℕ → ℕ → ℝ)
    (hv : ∀ M b, ConvL1 (fun j => rows (n j) (p j)) (fun _ => free M b) (v M b)) :
    ∃ a : ℕ → ℝ, (∀ M, Tendsto (v M) atTop (𝓝 (a M)) ∧
      ConvL1 (fun j => rows (n j) (p j)) (fun _ => energy M) (a M)) ∧
      ∃ e, Tendsto a atTop (𝓝 e) ∧ ConvL1 (fun j => rows (n j) (p j)) (fun _ => full) e := by
  let μ := fun j => rows (n j) (p j)
  have hi (M j : ℕ) : Integrable (energy M) (μ j) :=
    (gInt (hs.pos j).2 M 0).div_const _
  have hM (M : ℕ) : ∃ a, Tendsto (v M) atTop (𝓝 a) ∧ ConvL1 μ (fun _ => energy M) a := by
    apply transfer (hi M) (fun b j => fInt (hs.pos j).1 (hs.pos j).2 M b)
      (hv M) (b := fun b => (α⁻¹+1)*log 2 / ((b:ℝ)+1))
    · simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((α⁻¹+1)*log 2)
    · intro b
      filter_upwards [(hs.ratio.inv₀ hα.ne').eventually
        (gt_mem_nhds (show α⁻¹ < α⁻¹+1 by linarith))] with j hj
      rw [inv_div] at hj
      have hu := integral_mono ((hi M j).sub (fInt (hs.pos j).1 (hs.pos j).2 M b)).abs
        (integrable_const _) (soft_error (hs.pos j).1 M b)
      rw [integral_const,probReal_univ,one_smul] at hu
      exact hu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj.le
        (log_nonneg (by norm_num))) (by positivity))
  choose a ha using hM
  refine ⟨a,ha,transfer (fun j => (gInt (hs.pos j).2 0 (n j)).div_const _) hi
    (fun M => (ha M).2) tail_zero (fun M => Eventually.of_forall fun j =>
      truncation (hs.pos j).2 (hs.pos j).1 M)⟩

