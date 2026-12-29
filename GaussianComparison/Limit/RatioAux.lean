import GaussianComparison.Limit.ReplicaHardLimit

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
attribute [local instance] words_nonempty code_prob
variable {p m : ℕ}

-- The same trial point works for every tilt above a slightly smaller cutoff.
private theorem uniform_lower {α γ κ A τ2 ε η : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (hk : 0 < κ) (hA : 0 ≤ A) (ht : 0 < τ2) (he : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ k > 0, κ*√α-δ ≤ k → ∀ a : ℝ, k*|√A-a| ≤ ε/3 →
      (codeMeas p (Mcode γ p)).real {C | (∀ i, sqn (C i) = p) ∧
        Ztl hp k a √τ2 C <
          exp (p*(α*κ*Jt α γ A τ2 κ - ε))} ≤ η := by
  obtain ⟨v,ζ,b',w,hv,hζ,hb',hw,hvw,hvγ,hval⟩ :=
    exists_tiltJ_gt ha hk ht hg hA (by positivity : 0 < ε/3)
  obtain ⟨δ,hδ,hl⟩ := tilt_lower_pt (sqrt_nonneg A) (sqrt_pos.mpr ht)
    (by positivity : 0 < κ*√α) hv hζ hb' hw hvw hvγ (lt_min (by positivity : 0 < ε/3) hη)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hl] with p h hp k hk0 hkδ a hnear
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0,Mcode_pos γ p⟩⟩
  have := isProbabilityMeasure_shellUnif p
  have : IsProbabilityMeasure (codeMeas p (Mcode γ p)) := by unfold codeMeas; infer_instance
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((h hp k hkδ).trans (min_le_right ..))
  rintro C ⟨hc,hn⟩
  rw [Set.mem_ofPred_eq]
  apply lt_of_not_ge
  intro hc'
  have hl' := hard_shift hp hk0 (√A) a (√τ2) C hc
  apply hn.not_ge
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc' (exp_pos _).le).trans hl')
  rw [← exp_add,exp_le_exp]
  have hs := min_le_left (ε/3) η
  linarith [mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left hval.le (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p)]

private theorem budget_le (hp : 2 ≤ p) {r γ η k a τ D : ℝ} (hs : |k*a - slope r| ≤ η)
    (C : Code p m) (hc : ∀ i, sqn (C i) = p)
    (hn : exp (p * (γ + peakRate r + (k*τ)^2/2 - η)) ≤ D) (i : Fin m) :
    exp (k * rootField (by omega : 0 < p) a C i +
      k^2*(bulkField τ C i ⬝ᵥ bulkField τ C i)/2) / D ≤
      exp (p * budget r γ η (cosine (axis0 hp) (C i))) := by
  have hp0 : 0 < p := by omega
  rw [outer_exponent hp0 a τ k C i (hc i)]
  refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hn).trans ?_
  rw [← exp_sub,exp_le_exp,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let v := cosine (axis0 hp) (C i)
  have he : (k*a - slope r)*v ≤ η := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cosine_unit hp0 (sum_e0_sq hp0)
      (hc i))).trans hs
  change k*a*v + (k*τ)^2/2 - _ ≤ budget r γ η v
  unfold budget
  linarith

private theorem right_mono {r ε ε' : ℝ} (h : ε ≤ ε') (C : Code p m)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    repeatsOrFar r ε' C w ≤ repeatsOrFar r ε C w := by
  unfold repeatsOrFar
  refine sum_le_sum (s := Finset.univ) fun i _ => sum_le_sum (s := Finset.univ) fun j _ => ?_
  split
  · rename_i h'
    rw [ite_eq_left (show i = j ∨ 3*ε < |gR0 C i j - r^2| from h'.imp_right fun hh => by linarith)]
  split
  · exact mul_nonneg (hw _) (hw _)
  exact le_rfl

-- Only the slope and the Gaussian variance cost move in the first-moment bound.
set_option maxHeartbeats 900000 in
private theorem moving_indices {α γ κ A τ2 r ε ξ ρ : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (hk : 0 < κ) (hA : 0 ≤ A) (ht : 0 < τ2)
    (hr : 0 ≤ r) (hr' : r < 1) (hgap : Cf r < γ)
    (hs : κ*√α*√A = slope r)
    (hj : α*κ*Jt α γ A τ2 κ = γ + peakRate r + (κ*√α*√τ2)^2/2)
    (a : ℕ → ℝ) (ha' : Tendsto a atTop (𝓝 (√A)))
    {P : ℕ → ℕ} (hP : Tendsto P atTop atTop)
    (K : ℕ → ℝ) (hK : Tendsto K atTop (𝓝 (κ*√α)))
    (W : ∀ j : ℕ, 0 < P j → Code (P j) (Mcode γ (P j)) → Fin (Mcode γ (P j)) → ℝ)
    (hw : ∀ (j : ℕ) (hp : 0 < (P j)) (C : Code (P j) (Mcode γ (P j))), (∀ i, sqn (C i) = (P j)) →
      (∀ i, 0 ≤ W j hp C i) ∧ (∑ i, W j hp C i) = 1 ∧
      ∀ D : ℝ, 0 < D → D ≤ Ztl hp (K j) (a j) (√τ2) C →
      ∀ i, W j hp C i ≤ exp ((K j)*rootField hp (a j) C i +
        (K j)^2*(bulkField (√τ2) C i ⬝ᵥ bulkField (√τ2) C i)/2) / D)
    (he : 0 < ε) (hx : 0 < ξ) (hρ : 0 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ hp : 0 < (P j),
      (codeMeas (P j) (Mcode γ (P j))).real
        {C | ξ < repeatsOrFar r ε C (W j hp C)} ≤ ρ := by
  have hk' : 0 < κ * √α := by positivity
  have hsl : 0 ≤ slope r := div_nonneg hr (by nlinarith)
  let u := min ε ((γ-Cf r)/(2*(slope r+1)))
  have hu : 0 < u := lt_min he (div_pos (sub_pos.mpr hgap) (by positivity))
  have hs' : slope r * u ≤ (γ-Cf r)/2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*(slope r+1))).mp
      (show u ≤ (γ-Cf r)/(2*(slope r+1)) from min_le_right ..)
    linarith
  let η := min (u^2/18) ((γ-Cf r)/6)
  have hη : 0 < η := lt_min (by positivity) (div_pos (sub_pos.mpr hgap) (by norm_num))
  have hd : 18*η ≤ u^2 := by linarith [show η ≤ u^2/18 from min_le_left ..]
  have hgu : slope r*u + 3*η ≤ γ-Cf r := by
    linarith [show η ≤ (γ-Cf r)/6 from min_le_right ..]
  obtain ⟨δ,hδ,hnorm⟩ := uniform_lower ha hg hk hA ht (half_pos hη) (half_pos hρ)
  have hnear : Tendsto (fun j => K j*|√A-a j|) atTop (𝓝 0) := by
    have h := hK.mul ((tendsto_const_nhds (x := √A)).sub ha').abs
    rw [sub_self,abs_zero,mul_zero] at h
    exact h
  have hslim : Tendsto (fun j => K j*a j) atTop (𝓝 (slope r)) := by
    rw [← hs]
    exact hK.mul ha'
  have hcost := ((hK.mul_const (√τ2)).pow 2).div_const 2
  have htail : Tendsto (fun p : ℕ => exp (-(p*η))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hη))
  have hsmall := ((htail.const_mul 2).add ((htail.const_mul 2).pow 2))
  norm_num at hsmall
  filter_upwards [hP.eventually hnorm,hP.eventually (boosted_totals hr hr' hg.le hη),
    hP.eventually (eventually_ge_atTop 2),hK.eventually (lt_mem_nhds hk'),
    hK.eventually (lt_mem_nhds (show κ*√α-δ < κ*√α by linarith)),
    hnear.eventually (gt_mem_nhds (by positivity : 0 < η/2/3)),
    Metric.tendsto_nhds.mp hslim η hη,
    hcost.eventually (gt_mem_nhds (show (κ*√α*√τ2)^2/2 < (κ*√α*√τ2)^2/2 + η/2 by linarith)),
    hP.eventually (htail.eventually (gt_mem_nhds (by positivity : 0 < ξ/3))),
    hP.eventually (hsmall.eventually (gt_mem_nhds (half_pos hρ)))]
    with j hn hmass hp hk0 hkδ hnear' hs0 hcost' htail' hsmall' hp0
  let p := P j
  have hN := hn hp0 (K j) hk0 hkδ.le (a j) hnear'.le
  rw [hj] at hN
  have hM := hmass (axis0 hp) (ortho hp) (rest hp) (sum_e0_sq hp0)
    (ortho_unit hp).1 (ortho_unit hp).2 (rest_meas hp) (fun R => (rest_unit hp R).1)
    (fun R => (rest_unit hp R).2)
  let μ := codeMeas p (Mcode γ p)
  have hnull : μ.real {C | ¬ ∀ i, sqn (C i) = p} ≤ 0 := by
    rw [measureReal_def,ae_iff.mp (ae_code_shell hp0),ENNReal.toReal_zero]
  have hW : μ.real {C | 1 < totalOne (W1 hp r γ η) C} ≤ 2*exp (-(p*η)) := hM.1
  have hV : μ.real {C | 1 < totalTwo (W2 hp r γ η) C} ≤ (2*exp (-(p*η)))^2 := hM.2
  have hsum := (measureReal_union_le _ _).trans (add_le_add hW hV)
  have hsum' := (measureReal_union_le _ _).trans (add_le_add hN hsum)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (((measureReal_union_le _ _).trans
    (add_le_add hnull hsum')).trans (by linarith))
  intro C hC
  change ξ < repeatsOrFar r ε C (W j hp0 C) at hC
  by_contra hbad
  simp only [p,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hbad
  obtain ⟨hc,hbad,hW',hV'⟩ := hbad
  have hn' := le_of_not_gt fun h => hbad ⟨hc,h⟩
  rw [Real.dist_eq] at hs0
  have hnew : exp ((p:ℝ) * (γ + peakRate r + (K j*√τ2)^2/2 - η)) ≤
      Ztl hp0 (K j) (a j) (√τ2) C := by
    apply le_trans _ hn'
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change (K j*√τ2)^2/2 < _ at hcost'
    linarith
  obtain ⟨hw0,hw1,hmajor⟩ := hw j hp0 C hc
  have hgood := right_good hp hr hr' hu hη hd hgu C hc hW' hV' _ hw0 hw1
    (fun i => (hmajor _ ((exp_pos _).trans_le hnew) le_rfl i).trans (budget_le hp hs0.le C hc hnew i))
  exact hC.not_ge ((right_mono (show u ≤ ε from min_le_left ..) C _ hw0).trans
    (hgood.trans (by linarith)))

private theorem average_radii {P : ℕ → ℕ} (hp : Tendsto P atTop atTop)
    (f : ℕ → ℝ → ℝ) (hm : ∀ j, Measurable (f j))
    (hu : ∀ j r, f j r ∈ Icc (0:ℝ) 1)
    (ht : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 1) → Tendsto (fun j => f j (s j)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f j (radiusRatio x) ∂gaussPi (P j)) atTop (𝓝 0) := by
  classical
  let μ := fun j => gaussPi (P j)
  obtain ⟨K,G,hK,hg,hbad,hev⟩ := diagonal_sets μ
    (fun k _ x => |radiusRatio x - 1| < 1/((k:ℝ)+1)) (fun k => (root_dev _ (by positivity)).comp hp)
  let H := fun j => if (G j).Nonempty then G j else Set.univ
  have hne (j) : (H j).Nonempty := by
    unfold H; split
    · assumption
    exact Set.univ_nonempty
  have hme (j) : MeasurableSet (H j) := by unfold H; split; exact hg j; exact MeasurableSet.univ
  have hb : ProbTo0 μ (fun j => (H j)ᶜ) := by
    unfold ProbTo0 at *
    exact hbad.congr' (by filter_upwards [hev] with j hj; simp [H,hj.1])
  refine average_good μ H hne hme hb (fun j x => f j (radiusRatio x)) ?_ ?_ ?_
  · exact fun j => (hm j).comp (measurable_nrm.div_const (√(P j:ℝ)))
  · intro j x
    rw [abs_of_nonneg (hu j _).1]
    exact (hu j _).2
  · intro x hx
    apply ht (fun j => radiusRatio (x j))
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hev,(tendsto_one_div_add_atTop_nhds_zero_nat.comp hK).eventually
      (gt_mem_nhds he)] with j hj hj'
    rw [Real.dist_eq]
    exact (hj.2 _ (by simpa [H,hj.1] using hx j)).trans hj'

-- Keep both outer temperatures at their finite-size values. The inner
-- temperature and the probability of a split do not depend on the ratio.
private theorem outer_means {α γ τ2 β ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ)
    (ht : tau2min α γ ≤ τ2) (hb : kstar α γ < β) (he : 0 < ε) (hs : Sizes α n p) :
    let K := fun j => kstar α γ * √((n j : ℝ) / p j)
    let b := fun j => β * √((n j : ℝ) / p j)
    Tendsto (fun j => rightMean γ (A0star α γ) (B0star α γ) (√τ2) (K j) (b j) ε (p j))
      atTop (𝓝 0) ∧
    Tendsto (fun j => hardMean γ (A0star α γ) (B0star α γ) (√τ2) (K j) ε (p j))
      atTop (𝓝 0) := by
  intro K b
  obtain ⟨hb0,hb1,_,hk,_⟩ := hier_opt hα hγ
  obtain ⟨ha,hgap,hslope,hj⟩ := optimal_outer hα hγ ht
  have ha0 : 0 < α := by linarith
  have ht' := (Pform_opt_le hα hγ ht).1.trans_le ht
  have hK : Tendsto K atTop (𝓝 (kstar α γ * √α)) := hs.ratio.sqrt.const_mul _
  have hr (j) : 0 < √((n j : ℝ) / p j) :=
    sqrt_pos.mpr (div_pos (by exact_mod_cast (hs.pos j).1) (by exact_mod_cast (hs.pos j).2))
  have hk' (j) : 0 < K j := mul_pos hk (hr j)
  have hb' (j) : K j < b j := mul_lt_mul_of_pos_right hb (hr j)
  let A := A0star α γ
  let B := B0star α γ
  let τ := √τ2
  have hr1 : √B < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt hb0 hb1
  constructor
  · refine average_radii hs.tend (fun j => codeError γ A B τ (K j) (b j) ε (p j))
      (fun j => code_meas _ _ _ _ _ _ _ (hs.pos j).2)
      (fun j => code_box _ _ _ _ _ (hk' j) (hb' j) (hs.pos j).2) ?_
    intro s hS
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun j =>
      h.trans_le (code_box _ _ _ _ _ (hk' j) (hb' j) (hs.pos j).2 _).1,fun a h => ?_⟩
    have hd : 0 < a/3 := by positivity
    let W := fun j (hp : 0 < p j) (C : Code (p j) (Mcode γ (p j))) =>
      indexProb (rootField hp (√A*s j) C) (bulkField τ C) (b j) (K j)
    suffices H : ∀ᶠ j in atTop, ∀ hp : 0 < p j, (codeMeas (p j) (Mcode γ (p j))).real
        {C | a/3 < repeatsOrFar (√B) ε C (W j hp C)} ≤ a/3 by
      filter_upwards [H] with j hj
      rw [codeError,dite_eq_left (hs.pos j).2]
      exact (small_mean (right_box (hs.pos j).2 (hk' j) (hb' j) _ _ _ _) hd
        (hj (hs.pos j).2)).trans_lt (by linarith)
    refine moving_indices ha0 hγ hk ha ht' (sqrt_nonneg B) hr1 hgap hslope hj
      (fun j => √A*s j) (by simpa [A] using hS.const_mul (√A)) hs.tend K hK W ?_ he hd hd
    intro j hp C hc
    obtain ⟨h0,h1,h2⟩ := probabilities (rootField hp (√A*s j) C) (bulkField τ C)
      (hb' j) ((hk' j).trans (hb' j))
    refine ⟨h0,h1,fun D hD hD' i => (h2 i).trans ?_⟩
    have H := hard_lower hp (hk' j) (hb' j) (√A*s j) (√A*s j) τ C hc
    simp only [sub_self,abs_zero,mul_zero,neg_zero,exp_zero,one_mul] at H
    exact div_le_div_of_nonneg_left (exp_pos _).le hD (hD'.trans H)
  · refine average_radii hs.tend (fun j => hardCode γ A B τ (K j) ε (p j))
      (fun j => hardCode_meas _ _ _ _ _ _ (hs.pos j).2)
      (fun j => hardCode_box _ _ _ _ _ _ (hs.pos j).2) ?_
    intro s hS
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun j =>
      h.trans_le (hardCode_box _ _ _ _ _ _ (hs.pos j).2 _).1,fun a h => ?_⟩
    have hd : 0 < a/3 := by positivity
    let W := fun j (hp : 0 < p j) (C : Code (p j) (Mcode γ (p j))) =>
      hardIndex (rootField hp (√A*s j) C) (bulkField τ C) (K j)
    suffices H : ∀ᶠ j in atTop, ∀ hp : 0 < p j, (codeMeas (p j) (Mcode γ (p j))).real
        {C | a/3 < repeatsOrFar (√B) ε C (W j hp C)} ≤ a/3 by
      filter_upwards [H] with j hj
      rw [hardCode,dite_eq_left (hs.pos j).2]
      exact (small_mean (fun C => hardError_box _ _ _ _ _ C) hd
        (hj (hs.pos j).2)).trans_lt (by linarith)
    refine moving_indices ha0 hγ hk ha ht' (sqrt_nonneg B) hr1 hgap hslope hj
      (fun j => √A*s j) (by simpa [A] using hS.const_mul (√A)) hs.tend K hK W ?_ he hd hd
    intro j hp C _
    obtain ⟨h0,h1,h2⟩ := hard_probs (rootField hp (√A*s j) C) (bulkField τ C) (K j)
    refine ⟨h0,h1,fun D hD hD' i => (h2 i).trans ?_⟩
    rw [hardZ_eq]
    exact div_le_div_of_nonneg_left (exp_pos _).le hD hD'

/-- Both sampling rules at the exact aspect ratio. Each error includes
a repeated codeword as well as the two overlap deviations. -/
theorem auxiliary_pair_ratio {α γ τ2 β ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hτ : tau2min α γ ≤ τ2) (hb : kstar α γ < β) (he : 0 < ε) (hs : Sizes α n p) :
    Tendsto (fun j => jointError ((n j : ℝ) / p j) γ (kstar α γ) β (A0star α γ) (B0star α γ)
      (√τ2) ε (n j) (p j)) atTop (𝓝 0) ∧
    Tendsto (fun j => hardJointError ((n j : ℝ) / p j) γ (kstar α γ) β (A0star α γ) (B0star α γ)
      (√τ2) ε (n j) (p j)) atTop (𝓝 0) := by
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hs.tend
    filter_upwards [hs.ratio.eventually (lt_mem_nhds hα)] with j hj
    have h := (lt_div_iff₀ (by exact_mod_cast (hs.pos j).2 : (0:ℝ) < p j)).mp hj
    rw [one_mul] at h
    exact_mod_cast h.le
  have hl := (left_root_limit hα hγ (below_us hα hγ hbelow) hτ hb he).comp hn
  obtain ⟨hr,hh⟩ := outer_means hα hγ hτ hb (show 0 < ε/3 by positivity) hs
  have hk := (hier_opt hα hγ).2.2.2.1
  constructor
  · have h := ((hl.const_sub 1).mul (hr.const_sub 1)).const_sub 1
    rw [sub_zero,mul_one,sub_self] at h
    exact h.congr fun j => (joint_formula (hs.pos j).1 (hs.pos j).2
      (show 0 < (n j : ℝ) / p j from div_pos (by exact_mod_cast (hs.pos j).1)
        (by exact_mod_cast (hs.pos j).2)) hk hb γ _ _ _ _).symm
  · have h := ((hl.const_sub 1).mul (hh.const_sub 1)).const_sub 1
    rw [sub_zero,mul_one,sub_self] at h
    exact h.congr fun j => (hard_joint_formula (hs.pos j).1 (hs.pos j).2 hk hb γ _ _ _ _).symm

end GaussianComparison.Limit.Replica
