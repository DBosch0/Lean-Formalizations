import GaussianComparison.Limit.RankExtended
open Real MeasureTheory Set Filter Topology Finset ProbabilityTheory Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit

set_option maxHeartbeats 2000000 in
theorem ranktwo_ratio {α q y mp mm ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hq : q ∈ Ioo (-1 : ℝ) 1)
    (u₁ u₂ : ∀ j, Mat (p j) 1) (hu : ∀ j, sqn (u₁ j) = 1 ∧ sqn (u₂ j) = 1 ∧ frob (u₁ j) (u₂ j) = q)
    (η : ∀ j, Measure (Matrix (Fin (p j)) (Fin (p j)) ℝ)) (hη : ∀ j, IsHaarSO (p j) (η j))
    (V₀ : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℝ) (hV₀ : ∀ j, V₀ j ∈ orthogonalGroup (Fin (p j)) ℝ)
    (hmp : mp ∈ Ioo (wm α) (wp α)) (hmm : mm ∈ Ioo (wm α) (wp α)) (hlt : (1 + q) * mp + (1 - q) * mm < 2 * y)
    (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X | exp (-(p j) * (Iq α mp + Iq α mm + ε)) ≤
      (haarCoset (η j) (V₀ j)).real {V | quadF (specDiag ((n j : ℝ) / p j) X) (Vᵀ * u₁ j) ≤ y ∧
        quadF (specDiag ((n j : ℝ) / p j) X) (Vᵀ * u₂ j) ≤ y}} := by
  have hα0 : 0 < α := by linarith
  obtain ⟨s,hlo,hsy⟩ := exists_between (show ((1+q)*mp+(1-q)*mm)/2 < y by linarith)
  set gap := 2 * s - ((1 + q) * mp + (1 - q) * mm)
  have hgap : 0 < gap := by simp only [gap]; linarith
  set ε' := min (min (ε / 8) 1) (gap / 4)
  have hε' : 0 < ε' := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hε'8 : ε' ≤ ε / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'1 : ε' ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'g : ε' ≤ gap / 4 := min_le_right _ _
  -- tilts and cores
  obtain ⟨t1, e1, hpos1, he1, her1, hsign1, hb1⟩ := exists_good_tilt hα hmp (ε := ε' / 2) (by positivity)
  obtain ⟨t2, e2, hpos2, he2, her2, hsign2, hb2⟩ := exists_good_tilt hα hmm (ε := ε' / 2) (by positivity)
  have hr1 : 0 < mp := lt_trans (wm_pos hα) hmp.1
  have hr2 : 0 < mm := lt_trans (wm_pos hα) hmm.1
  obtain ⟨δ1, hδ1, hδe1, b1, η1, κmin1, κmax1, C1, hb1p, hη1, hκmin1, hκmax1, hηκ1, B1, hB1, hg1⟩ :=
    qhyp_core hα hs hpos1 he1 her1 hsign1 hε' hr1
  obtain ⟨δ2, hδ2, hδe2, b2, η2, κmin2, κmax2, C2, hb2p, hη2, hκmin2, hκmax2, hηκ2, B2, hB2, hg2⟩ :=
    qhyp_core hα hs hpos2 he2 her2 hsign2 hε' hr2
  have hT1 := exists_two_eig_near hα hs he1 hδ1 hδe1
  have hT2 := exists_two_eig_near hα hs he2 hδ2 hδe2
  -- the angle tolerance
  set K := max |mp| |mm| + 1
  have hK0 : 0 ≤ K := by positivity
  set θ := min (1 / 2) (gap / (24 * (1 + K)))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hθg : 6 * θ * (1 + K) ≤ gap / 4 := by
    have h := min_le_right (1 / 2 : ℝ) (gap / (24 * (1 + K)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set E := max 1 (max b1 b2)
  have hE : 1 ≤ E := le_max_left _ _
  set G1 := (1 + 2 * t1 * (e1 - mp)) * |mt α mp t1| / |e1 - mp| + ε' / 2
  set G2 := (1 + 2 * t2 * (e2 - mm)) * |mt α mm t2| / |e2 - mm| + ε' / 2
  have her1' : 0 < |e1 - mp| := abs_pos.2 (sub_ne_zero.2 her1)
  have her2' : 0 < |e2 - mm| := abs_pos.2 (sub_ne_zero.2 her2)
  have hG1 : 0 ≤ G1 := by
    have := hpos1 e1 he1; positivity
  have hG2 : 0 ≤ G2 := by
    have := hpos2 e2 he2; positivity
  obtain ⟨θ0, hθ0, P0, hsz⟩ := pair_sizes (θ := θ) hE hθ hκmin1 hκmin2 hκmax1 hκmax2 hη1.le hη2.le hηκ1 hηκ2
    (X1 := G1 / κmin1 + η1 / (|e1 - mp| / 2)) (X2 := G2 / κmin2 + η2 / (|e2 - mm| / 2)) (by positivity)
    (by positivity)
  have hB := probTo0_union (probTo0_union hB1 hB2) (probTo0_union hT1 hT2)
  have hev : ∀ᶠ j in atTop, 3 ≤ (p j : ℝ) ∧ P0 ≤ (p j : ℝ) := by
    filter_upwards [ev_ge_of_tend hs.tend 3, ev_ge_of_tend hs.tend P0] with j h1 h2
    exact ⟨h1, h2⟩
  have hscale := (hs.ratio.div_const α).mul_const y
  rw [div_self hα0.ne',one_mul] at hscale
  refine probTo1_of_compl (((hev.and (hg1.and hg2)).and
    (hscale.eventually (lt_mem_nhds hsy))).mono fun j hboth X hX => ?_) hB
  obtain ⟨hj, hcut⟩ := hboth
  obtain ⟨⟨hp3, hpP⟩, hgj1, hgj2⟩ := hj
  by_contra hX'
  simp only [Set.mem_union, not_or] at hX'
  obtain ⟨⟨hXB1, hXB2⟩, hXT1, hXT2⟩ := hX'
  simp only [Set.mem_ofPred_eq, not_not] at hXT1 hXT2
  obtain ⟨hdb1, hq1⟩ := hgj1 X hXB1
  obtain ⟨hdb2, hq2⟩ := hgj2 X hXB2
  obtain ⟨k0, k0', -, hk0, -⟩ := hXT1
  obtain ⟨k1a, k1b, hk1ab, hk1a, hk1b⟩ := hXT2
  obtain ⟨k1, h01, hk1⟩ : ∃ k1, k0 ≠ k1 ∧ |dW α X k1 - e2| ≤ δ2 := by
    by_cases h : k0 = k1a
    · exact ⟨k1b, fun h' => hk1ab (h.symm.trans h'), hk1b⟩
    · exact ⟨k1a, h, hk1a⟩
  apply hX
  show exp (-(p j) * (Iq α mp + Iq α mm + ε)) ≤ _
  set d := dW α X
  have hp3' : 3 ≤ p j := by exact_mod_cast hp3
  have hpR : (0 : ℝ) < p j := by linarith
  have hdE : ∀ k, |d k| ≤ E := fun k => le_trans (hdb1 k) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨Hbil, HX⟩ := hsz (p j) hpP
  have hfin := pair_qlower_finite (θ := θ) h01 (hq1 k0 hk0) (hq2 k1 hk1) hE hdE hθ0 Hbil HX
  -- the Gaussian event is inside the target event
  have hsub : {z : (Fin (p j) → ℝ) × (Fin (p j) → ℝ) |
      0 < ∑ k, z.1 k ^ 2 ∧ 0 < ∑ k, z.2 k ^ 2 ∧
      (∑ k, d k * z.1 k ^ 2) / (∑ k, z.1 k ^ 2) ∈ Icc (mp - ε') (mp + ε') ∧
      (∑ k, d k * z.2 k ^ 2) / (∑ k, z.2 k ^ 2) ∈ Icc (mm - ε') (mm + ε') ∧
      |∑ k, z.1 k * z.2 k| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2) ∧
      |∑ k, d k * (z.1 k * z.2 k)| ≤ θ * √((∑ k, z.1 k ^ 2) * ∑ k, z.2 k ^ 2)} ⊆
      {z | z ∈ Gd ∧ (d * wv q 1 z) ⬝ᵥ wv q 1 z ≤ s ∧ (d * wv q (-1) z) ⬝ᵥ wv q (-1) z ≤ s} := by
    intro z hz
    obtain ⟨hz1, hz2, hr1z, hr2z, hc1, hc2⟩ := hz
    have hK1 : |mp| + ε' ≤ K := by
      have := le_max_left |mp| |mm|; simp only [K]; linarith
    have hK2 : |mm| + ε' ≤ K := by
      have := le_max_right |mp| |mm|; simp only [K]; linarith
    have hval : ((1 + q) * (mp + ε') + (1 - q) * (mm + ε')) / 2 + 6 * θ * (1 + K) ≤ s := by
      have e : ((1 + q) * (mp + ε') + (1 - q) * (mm + ε')) / 2 = s - gap / 2 + ε' := by simp only [gap]; ring
      linarith
    obtain ⟨hGd, hw1⟩ := pair_quad_le hq hθ.le hθ2 hK1 hK2 hz1 hz2 hr1z hr2z hc1 hc2 1 (by norm_num)
    obtain ⟨-, hw2⟩ := pair_quad_le hq hθ.le hθ2 hK1 hK2 hz1 hz2 hr1z hr2z hc1 hc2 (-1) (by norm_num)
    exact ⟨hGd, le_trans hw1 hval, le_trans hw2 hval⟩
  obtain ⟨hu1, hu2, hang⟩ := hu j
  let ρ := (n j : ℝ) / p j
  have hr : 0 < ρ := div_pos (by exact_mod_cast (hs.pos j).1) hpR
  have scale (v : Fin (p j) → ℝ) :
      (dW ρ X * v) ⬝ᵥ v = (α / ρ) * ((dW α X * v) ⬝ᵥ v) := by
    simp only [dotProduct,Pi.mul_apply,dW,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have move (v : Fin (p j) → ℝ) (hv : (d * v) ⬝ᵥ v ≤ s) : (dW ρ X * v) ⬝ᵥ v ≤ y := by
    rw [scale]
    refine (mul_le_mul_of_nonneg_left (hv.trans hcut.le) (by positivity : 0 ≤ α / ρ)).trans ?_
    change α / ρ * (ρ / α * y) ≤ y
    field_simp
    exact le_rfl
  have hhaar := haar_pair_ge hp3' hu1 hu2 hq hang (η j) (hη j) (V₀ j) (hV₀ j) (specDiag ρ X) y
  rw [specDiag_event hr X q y] at hhaar
  refine le_trans ?_ (le_trans hfin (le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hhaar))
  case refine_2 =>
    intro z hz
    obtain ⟨hz,h1,h2⟩ := hsub hz
    exact ⟨hz,move _ h1,move _ h2⟩
  -- exponents
  have hL1 : Lt α mp t1 + G1 + ε' ≤ Iq α mp + 2 * ε' := by simp only [G1]; linarith
  have hL2 : Lt α mm t2 + G2 + ε' ≤ Iq α mm + 2 * ε' := by simp only [G2]; linarith
  rw [← Real.exp_add]
  apply exp_le_exp.2
  have h : (Lt α mp t1 + G1 + ε') + (Lt α mm t2 + G2 + ε') ≤ Iq α mp + Iq α mm + ε := by linarith
  have := mul_le_mul_of_nonneg_left h hpR.le
  linarith

/-- The concluding lower bound of the rank-two lemma, including an empty feasible set. -/
theorem ranktwo_ratio_extended {α q s : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hq : q ∈ Ioo (-1 : ℝ) 1)
    (u₁ u₂ : ∀ j, Mat (p j) 1) (hu : ∀ j, sqn (u₁ j) = 1 ∧ sqn (u₂ j) = 1 ∧ frob (u₁ j) (u₂ j) = q)
    (η : ∀ j, Measure (Matrix (Fin (p j)) (Fin (p j)) ℝ)) (hη : ∀ j, IsHaarSO (p j) (η j))
    (V₀ : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℝ) (hV₀ : ∀ j, V₀ j ∈ orthogonalGroup (Fin (p j)) ℝ)
    (hsp : s < wp α) {ε : ℝ} (hε : 0 < ε) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X | -rateExtended α s q - (ε : EReal) ≤
      scaledLog (p j) ((haarCoset (η j) (V₀ j)).real {V | quadF (specDiag ((n j : ℝ) / p j) X) (Vᵀ * u₁ j) ≤ s ∧
        quadF (specDiag ((n j : ℝ) / p j) X) (Vᵀ * u₂ j) ≤ s})} := by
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
  have hlow := ranktwo_ratio hα hs hq u₁ u₂ hu η hη V₀ hV₀ hmp' hmm' hlt (ε := ε / 2) (by positivity)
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
