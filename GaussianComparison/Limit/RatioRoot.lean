import GaussianComparison.Limit.EdgeEndpoints

open Real MeasureTheory Set Filter Topology Finset ProbabilityTheory Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open FiniteRank

private lemma rescale_window {x δ : ℝ} (hd : 0 < δ) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) :
    ∀ᶠ j in atTop, ∀ y : ℝ, |y-x| ≤ δ/2 → |c j*y-x| ≤ δ := by
  filter_upwards [hc.eventually (lt_mem_nhds zero_lt_one),
    (hc.mul_const (x-δ/2)).eventually (lt_mem_nhds (show x-δ < 1*(x-δ/2) by linarith)),
    (hc.mul_const (x+δ/2)).eventually (gt_mem_nhds (show 1*(x+δ/2) < x+δ by linarith))]
    with j hj hl hu y hy
  rw [abs_le] at hy ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show x-δ/2 ≤ y by linarith) hj.le]
  · linarith [mul_le_mul_of_nonneg_left (show y ≤ x+δ/2 by linarith) hj.le]

/- Apply the finite conditional estimate after scaling all three edge inputs. -/
set_option maxHeartbeats 1200000 in
theorem rootcond_ratio {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) :
    let m := 1 - cs α (sq α γ)
    ∀ ε > 0, ∃ ε' > 0, ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      ∀ e₁ : Mat (p j) 1, sqn e₁ = 1 → Wprime ((n j : ℝ) / p j) X * e₁ =
          (sInf (Set.range (isHermitian_conjTranspose_mul_self (((n j : ℝ) / p j) ^ (-(1 / 2 : ℝ)) • X)).eigenvalues)) • e₁ →
        (unitUnif (p j)).real {u | |quadF (Wprime ((n j : ℝ) / p j) X) u - sq α γ| ≤ ε' ∧ ε < |frob u e₁ ^ 2 - m|} ≤
          ε * (unitUnif (p j)).real {u | |quadF (Wprime ((n j : ℝ) / p j) X) u - sq α γ| ≤ ε'}} := by
  obtain ⟨hgap,hstj⟩ := Edge.gaussian_inputs hα hs
  intro m ε hε
  have hα0 : 0 < α := by linarith
  obtain ⟨hws, hG0, hmeq, hh0pos, hh0lt⟩ := mval hα hγ hbelow
  set s := sq α γ
  set w := wm α
  set G0 := mpG α w
  set h0 := (s - w) * G0
  have hm : m = 1 - h0 := hmeq
  rw [hm]
  have hρ0 : 0 < s - w := sub_pos.2 hws
  have hw : 0 < w := wm_pos hα
  set ε1 := min ε ((1 - h0) / 2)
  have hε1 : 0 < ε1 := lt_min hε (by linarith)
  obtain ⟨η, hη0, hη12, hη⟩ := pure_dev (h0 := h0) hε1
  -- continuity of `(x, y, z) ↦ xyz`
  have hcont : ContinuousAt (fun v : ℝ × ℝ × ℝ => v.1 * v.2.1 * v.2.2) (s - w, 1, G0) := by fun_prop
  obtain ⟨τ, hτ0, hτv⟩ := Metric.continuousAt_iff.1 hcont η hη0
  have hτ : ∀ x y z : ℝ, |x - (s - w)| < τ → |y - 1| < τ → |z - G0| < τ → |x * y * z - h0| < η := by
    intro x y z hx hy hz
    have := @hτv (x, y, z) (by
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq]
      exact max_lt hx (max_lt hy hz))
    simpa [Real.dist_eq, h0] using this
  set ε' := min (min (τ / 3) ((s - w) / 4)) (η * (s - w) / 4)
  have hε'0 : 0 < ε' := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε'τ : ε' ≤ τ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'ρ : ε' ≤ (s - w) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'η : ε' ≤ η * (s - w) / 4 := min_le_right _ _
  set τ1 := min (min (τ / 3) ((s - w) / 4)) (w / 2)
  have hτ10 : 0 < τ1 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ1τ : τ1 ≤ τ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hτ1ρ : τ1 ≤ (s - w) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτ1w : τ1 ≤ w := le_trans (min_le_right _ _) (by linarith)
  refine ⟨ε', hε'0, ?_⟩
  set Cc := 192 * (s - w) * (h0 + 1) / η ^ 2
  have hCc : 0 < Cc := by positivity
  -- the bad events
  set B1 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ |
    ¬ ∃ k₁, ∀ k, k ≠ k₁ → dW α X k₁ + (2*Cc) * log (p j) / p j ≤ dW α X k}
  set B2 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | cntX X (α * (w - τ1/2)) ≠ 0}
  set B3 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | ¬ ∃ k, |dW α X k - w| ≤ τ1/2}
  set B4 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | ∃ k₁, (∀ k, dW α X k₁ ≤ dW α X k) ∧
      τ / 4 < |(p j : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter (· ≠ k₁), 1 / (dW α X k - dW α X k₁) - G0|}
  have hB1 : ProbTo0 (fun j => Xlaw (n j) (p j)) B1 := hgap (2*Cc) (by positivity)
  have hB2 : ProbTo0 (fun j => Xlaw (n j) (p j)) B2 := edge_low hα hs (half_pos hτ10)
  have hwl : w ≤ wp α := (lt_trans (wm_lt_one hα) (one_lt_wp hα)).le
  have hB3 : ProbTo0 (fun j => Xlaw (n j) (p j)) B3 := exists_eig_near hα hs ⟨le_rfl, hwl⟩ (half_pos hτ10) (by linarith)
  have hB4 : ProbTo0 (fun j => Xlaw (n j) (p j)) B4 := hstj (τ / 4) (by positivity)
  have hB := probTo0_union (probTo0_union (probTo0_union hB1 hB2) hB3) hB4
  -- the dimension conditions
  set c0 : ℝ := (√(2 * π))⁻¹ * exp (-(3 / 2))
  have hc0 : 0 < c0 := by positivity
  have hev : ∀ᶠ P : ℝ in atTop, 4 ≤ P ∧ 1 / (P - 1) < τ ∧ 4 / (1 - h0) ≤ P - 1 ∧ 6 * (s - w) / ε' ≤ P - 1 ∧
      (Bd η P < 1 ∧ √2 * P * Tm η P ≤ ε * c0 * (1 - Bd η P)) := by
    filter_upwards [eventually_ge_atTop 4, eventually_gt_atTop (1 + 1 / τ),
      eventually_ge_atTop (1 + 4 / (1 - h0)), eventually_ge_atTop (1 + 6 * (s - w) / ε'),
      asym_real hη0 hε hc0] with P h1 h2 h3 h4 h5
    refine ⟨h1, ?_, by linarith, by linarith, h5⟩
    have hP1 : 0 < P - 1 := by
      have : 0 < 1 / τ := by positivity
      linarith
    rw [div_lt_iff₀ hP1]
    have : 1 / τ < P - 1 := by linarith
    rw [div_lt_iff₀ hτ0] at this
    linarith
  have hpt : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  refine probTo1_of_compl (B := fun j => ((B1 j ∪ B2 j) ∪ B3 j) ∪ B4 j) ?_ hB
  let ρ := fun j => (n j : ℝ) / p j
  have hc : Tendsto (fun j => α / ρ j) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := α)).div hs.ratio hα0.ne'
    rw [div_self hα0.ne'] at h
    exact h
  have hd : Tendsto (fun j => ρ j / α) atTop (𝓝 1) := by
    simpa [ρ, hα0.ne'] using hs.ratio.div_const α
  filter_upwards [hpt.eventually hev, hc.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    rescale_window (x := w) hτ10 hc, rescale_window (x := G0) (half_pos hτ0) hd]
    with j hj hcj hwj hGj
  obtain ⟨hp4, hpτ, hph, hpε, hasym⟩ := hj
  intro X hX
  by_contra hXB
  apply hX
  obtain ⟨k₁, hgk⟩ : ∃ k₁, ∀ k, k ≠ k₁ → dW α X k₁ + (2*Cc) * log (p j) / p j ≤ dW α X k := by
    by_contra h; exact hXB (Or.inl (Or.inl (Or.inl h)))
  have hcnt : cntX X (α * (w - τ1/2)) = 0 := by
    by_contra h; exact hXB (Or.inl (Or.inl (Or.inr h)))
  obtain ⟨k2, hk2⟩ : ∃ k, |dW α X k - w| ≤ τ1/2 := by
    by_contra h; exact hXB (Or.inl (Or.inr h))
  have hst : ∀ k₁', (∀ k, dW α X k₁' ≤ dW α X k) →
      |(p j : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter (· ≠ k₁'), 1 / (dW α X k - dW α X k₁') - G0| ≤ τ / 4 := by
    intro k₁' hk
    by_contra h; push Not at h; exact hXB (Or.inr ⟨k₁', hk, h⟩)
  have hlo : w - τ1/2 ≤ dW α X k₁ := by
    rw [cntX_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcnt
    have := hcnt (Finset.mem_univ k₁)
    push Not at this
    have h := le_of_lt this
    simp only [dW]
    rw [le_div_iff₀ hα0]; linarith
  have hgP : 0 ≤ (2*Cc) * log (p j) / p j := by
    have : (0 : ℝ) ≤ log (p j) := Real.log_nonneg (by linarith)
    positivity
  have hmin : ∀ k, dW α X k₁ ≤ dW α X k := fun k => by
    by_cases hk : k = k₁
    · rw [hk]
    · linarith [hgk k hk]
  have hhi : dW α X k₁ ≤ w + τ1/2 := le_trans (hmin k2) (by linarith [(abs_le.1 hk2).2])
  have hg := hst k₁ hmin
  have hr : 0 < ρ j := div_pos (by exact_mod_cast (hs.pos j).1) (by exact_mod_cast (hs.pos j).2)
  have ed (k) : dW (ρ j) X k = α / ρ j * dW α X k := by
    unfold dW
    field_simp
  have he := hwj (dW α X k₁) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [← ed] at he
  refine per_X hr X hρ0 hh0pos hh0lt hε1 (min_le_left _ _) (min_le_right _ _) hη0 hη12 hη hτ0 hτ hε'0 hε'τ hε'ρ
    hε'η hτ10 hτ1τ hτ1ρ hw hp4 hpτ hph hpε hasym (k₁ := k₁) ?_
    (by linarith [(abs_le.mp he).1]) (by linarith [(abs_le.mp he).2]) ?_
  · intro k hk
    rw [ed,ed]
    change 1/2 < α / ρ j at hcj
    have h := mul_le_mul_of_nonneg_left (hgk k hk) (by positivity : 0 ≤ α / ρ j)
    change _ + Cc * _ / _ ≤ _
    rw [mul_add] at h
    refine le_trans (add_le_add_right ?_ _) h
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right hcj.le hgP)
  · have inv (k) : 1 / (dW (ρ j) X k - dW (ρ j) X k₁) =
        (ρ j / α) * (1 / (dW α X k - dW α X k₁)) := by
      rw [ed,ed,← mul_sub,one_div,mul_inv,inv_div,one_div]
    simp_rw [inv,← Finset.mul_sum]
    rw [mul_left_comm]
    apply hGj
    linarith

end GaussianComparison.Limit
