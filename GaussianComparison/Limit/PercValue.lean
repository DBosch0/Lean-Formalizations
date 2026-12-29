import GaussianComparison.Limit.PercLimit

/-! Comparison with the actual maximum on the nonnegative sphere.
An exponential moment and a union bound control all sign vectors at once. -/
open Real Finset MeasureTheory Filter Topology
noncomputable section
namespace GaussianComparison.Limit.Perc

variable {n p : ℕ}

def value (x : Fin n → Row p) : ℝ :=
  univ.inf' univ_nonempty (fun σ : Sign p =>
    PsiPerc n (Matrix.of fun i _ => field σ (x i)) / n)

private lemma compare (hn : 0 < n) (x : Fin n → Row p) {C : ℝ}
    (h : ∀ σ : Sign p, ∑ i, |field σ (x i)| ≤ C*n) :
    |value x - √(full x)| ≤ C / √n := by
  let f := fun σ : Sign p => PsiPerc n (Matrix.of fun i _ => field σ (x i)) / n
  have hn' : (0:ℝ) < n := by positivity
  have he (σ : Sign p) : √(cost 0 n x σ / n) =
      √n * √(∑ i, (max (field σ (x i)) 0)^2) / n := by
    simp only [cost,Fin.isLt,ite_true,loss,sqrt_div (by positivity : 0 ≤ ∑ i, (max (field σ (x i)) 0)^2)]
    field_simp
    rw [sq_sqrt hn'.le]
  have hlo (σ : Sign p) : √(cost 0 n x σ / n) - C / √n ≤ f σ := by
    rw [he]
    unfold f
    have hb := PsiPerc_ge hn (Matrix.of fun i _ => field σ (x i))
    simp only [Matrix.of_apply] at hb
    rw [sub_div' (show √(n:ℝ) ≠ 0 by positivity),le_div_iff₀ (by positivity)]
    field_simp at hb ⊢
    nlinarith [h σ]
  have hhi (σ : Sign p) : f σ ≤ √(cost 0 n x σ / n) := by
    rw [he]
    exact div_le_div_of_nonneg_right (PsiPerc_le hn _) hn'.le
  obtain ⟨τ,hτ,ht⟩ := exists_mem_eq_inf' univ_nonempty (cost 0 n x)
  have hu : value x ≤ √(full x) := by
    rw [full,ground,ht]
    exact (inf'_le f hτ).trans (hhi τ)
  rw [abs_of_nonpos (sub_nonpos.mpr hu),neg_sub,sub_le_comm]
  apply le_inf'
  intro σ hσ
  exact (sub_le_sub (sqrt_le_sqrt (div_le_div_of_nonneg_right
    (inf'_le (cost 0 n x) hσ) hn'.le)) le_rfl).trans (hlo σ)

private def K := ∫ z, exp (1*|z|) ∂N01
private def weight (σ : Sign p) (x : Fin n → Row p) := exp (∑ i, 1*|field σ (x i)|)

private lemma wt (hp : 0 < p) (σ : Sign p) :
    Integrable (weight σ) (rows n p) ∧ (∫ x, weight σ x ∂rows n p) = K^n := by
  have he : (weight σ : (Fin n → Row p) → ℝ) =
      fun x => ∏ i, exp (1*|field σ (x i)|) := by funext x; rw [weight,exp_sum]
  rw [he]
  constructor
  · exact Integrable.fintype_prod (f := fun _ z => exp (1*|field σ z|))
      fun _ => (normal hp σ).integrable_comp_of_integrable (integrable_exp_abs_N01 1)
  · rw [rows, integral_fintype_prod_eq_prod (f := fun _ z => exp (1*|field σ z|))]
    have hh : ∫ z, exp (1*|field σ z|) ∂gaussV 1 = K :=
      (integral_map (normal hp σ).measurable.aemeasurable
        (f := fun z => exp (1*|z|)) (by fun_prop)).symm.trans (by rw [(normal hp σ).map_eq]; rfl)
    simp only [hh, Finset.prod_const,card_univ,Fintype.card_fin]

private lemma bad (hp : 0 < p) {C : ℝ}
    (hc : p * log 2 + n * (K+1) ≤ C*n) :
    (rows n p).real {x | ¬ ∀ σ : Sign p, ∑ i, |field σ (x i)| ≤ C*n} ≤ exp (-(n:ℝ)) := by
  let W := fun x : Fin n → Row p => ∑ σ : Sign p, weight σ x
  have hi : Integrable W (rows n p) := integrable_finsetSum _ fun σ _ => (wt hp σ).1
  have hw : ∀ x, 0 ≤ W x := fun x => sum_nonneg fun _ _ => (exp_pos _).le
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hw) hi (exp (C*n))
  have he : ∫ x, W x ∂rows n p = (2:ℝ)^p * K^n := by
    unfold W
    rw [integral_finsetSum _ (fun σ _ => (wt hp σ).1)]
    simp [fun σ => (wt (n := n) hp σ).2,Sign]
  rw [he] at hm
  refine le_trans (b := (rows n p).real {x | exp (C*n) ≤ W x})
    (measureReal_mono ?_ (measure_ne_top _ _)) ?_
  · intro x hx
    simp only [Set.mem_ofPred_eq,not_forall,not_le] at hx
    obtain ⟨σ,hσ⟩ := hx
    exact le_trans (show exp (C*n) ≤ weight σ x by simpa [weight] using (exp_le_exp.mpr hσ.le))
      (single_le_sum (f := fun τ => weight τ x) (fun _ _ => (exp_pos _).le) (mem_univ σ))
  · apply le_of_mul_le_mul_left _ (exp_pos (C*n))
    apply hm.trans
    have hk : 0 ≤ K := integral_nonneg fun _ => (exp_pos _).le
    calc
      _ ≤ (2:ℝ)^p * (exp K)^n := by gcongr; linarith [add_one_le_exp K]
      _ = exp (p * log 2 + n * K) := by rw [exp_add, exp_natCast_mul, exp_natCast_mul, exp_log (by norm_num)]
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr; linarith


theorem value_limit {α e : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p)
    (he : ConvL1 (fun j => rows (n j) (p j)) (fun _ => full) e) :
    ConvProb (fun j => rows (n j) (p j)) (fun _ => value) (√e) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (continuous_sqrt.continuousAt (x := e)) _ (half_pos hε)
  let C := (α⁻¹+1)*log 2+(K+1)
  have hn := tendsto_n_atTop hα hs
  have hc : Tendsto (fun j => C / √(n j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  have hb : Tendsto (fun j => exp (-(n j : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hn)
  have hlim := hb.add (he.div_const δ)
  rw [zero_div,add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos hε)), (hs.ratio.inv₀ hα.ne').eventually
    (gt_mem_nhds (show α⁻¹ < α⁻¹+1 by linarith))] with j hj hp
  rw [inv_div,div_lt_iff₀ (Nat.cast_pos.mpr (hs.pos j).1)] at hp
  have hu : p j * log 2 + n j * (K+1) ≤ C*n j := by
    unfold C
    nlinarith [mul_le_mul_of_nonneg_right hp.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  let μ := rows (n j) (p j)
  let A := {x : Fin (n j) → Row (p j) | ¬ ∀ σ : Sign (p j),
    ∑ i, |field σ (x i)| ≤ C*n j}
  let B := {x : Fin (n j) → Row (p j) | δ ≤ |full x - e|}
  have hB : μ.real B ≤ (∫ x, |full x - e| ∂μ) / δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    have hi : Integrable full μ := (gInt (hs.pos j).2 0 (n j)).div_const _
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hi.sub (integrable_const e)).abs δ
  refine (measureReal_mono (s₂ := A ∪ B) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (bad (hs.pos j).2 hu) hB))
  intro x hx
  by_cases h : ∀ σ : Sign (p j), ∑ i, |field σ (x i)| ≤ C*n j
  · right
    change δ ≤ |full x - e|
    by_contra! hl
    have hh := hd (x := full x) (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at hh
    have hg := (compare (hs.pos j).1 x h).trans_lt hj
    change ε < |value x - √e| at hx
    exact hx.not_ge ((abs_sub_le _ (√(full x)) _).trans
      ((add_lt_add hg hh).trans_eq (add_halves ε)).le)
  · exact Or.inl h


/-- The bounded pressure limits determine the actual min--max value. -/
theorem truncation_limit {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p)
    (v : ℕ → ℕ → ℝ)
    (hv : ∀ M b, ConvL1 (fun j => rows (n j) (p j)) (fun _ => free M b) (v M b)) :
    ∃ (a : ℕ → ℝ) (e : ℝ), (∀ M, Tendsto (v M) atTop (𝓝 (a M))) ∧
      Tendsto a atTop (𝓝 e) ∧
      ConvL1 (fun j => rows (n j) (p j)) (fun _ => full) e ∧
      ConvProb (fun j => rows (n j) (p j)) (fun _ => value) (√e) := by
  obtain ⟨a,ha,e,he,h⟩ := ground_limit hα hs v hv
  exact ⟨a,e,fun M => (ha M).1,he,h,value_limit hα hs h⟩

