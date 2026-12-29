/- The auxiliary right overlap under the original random code distribution.
The scalar identities match the optimal path and the hard maximum rate. -/
import GaussianComparison.Limit.ReplicaRight
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
attribute [local instance] code_prob
variable {p m : ℕ}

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

def rightError (hp : 0 < p) (a τ k b r ε : ℝ) (C : Code p m) :=
  repeatsOrFar r ε C (indexProb (rootField hp a C) (bulkField τ C) b k)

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

/- The soft index probabilities and the hard winner share a Gaussian
first-moment bound. This argument only needs that bound and a normaliser
at least as large as the exponential moment of the maximum. -/
set_option maxHeartbeats 800000 in
theorem index_concentration {α γ κ A τ2 r ε ξ ρ : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (hk : 0 < κ) (hA : 0 ≤ A) (ht : 0 < τ2)
    (hr : 0 ≤ r) (hr' : r < 1) (hgap : Cf r < γ)
    (hs : κ*√α*√A = slope r)
    (hj : α*κ*Jt α γ A τ2 κ = γ + peakRate r + (κ*√α*√τ2)^2/2)
    (a : ℕ → ℝ) (ha' : Tendsto a atTop (𝓝 (√A)))
    (W : ∀ p : ℕ, 0 < p → Code p (Mcode γ p) → Fin (Mcode γ p) → ℝ)
    (hw : ∀ (p : ℕ) (hp : 0 < p) (C : Code p (Mcode γ p)), (∀ i, sqn (C i) = p) →
      (∀ i, 0 ≤ W p hp C i) ∧ (∑ i, W p hp C i) = 1 ∧
      ∀ D : ℝ, 0 < D → D ≤ Ztl hp (κ*√α) (a p) (√τ2) C →
      ∀ i, W p hp C i ≤ exp ((κ*√α)*rootField hp (a p) C i +
        (κ*√α)^2*(bulkField (√τ2) C i ⬝ᵥ bulkField (√τ2) C i)/2) / D)
    (he : 0 < ε) (hx : 0 < ξ) (hρ : 0 < ρ) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p,
      (codeMeas p (Mcode γ p)).real
        {C | ξ < repeatsOrFar r ε C (W p hp C)} ≤ ρ := by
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
  have hnorm := hard_normalizer ha hg hk hA ht hη (half_pos hρ)
  have hnear : Tendsto (fun p => κ*√α*|√A-a p|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := √A)).sub ha').abs.const_mul (κ*√α)
  have htail : Tendsto (fun p : ℕ => exp (-(p*η))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hη))
  have hsmall := ((htail.const_mul 2).add ((htail.const_mul 2).pow 2))
  norm_num at hsmall
  filter_upwards [hnorm,boosted_totals hr hr' hg.le hη,eventually_ge_atTop 2,
    hnear.eventually (gt_mem_nhds (by positivity : 0 < η/3)),
    htail.eventually (gt_mem_nhds (by positivity : 0 < ξ/3)),
    hsmall.eventually (gt_mem_nhds (half_pos hρ))] with p hn hmass hp hnear' htail' hsmall' hp0
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0,Mcode_pos γ p⟩⟩
  have hN := hn hp0 (a p) hnear'.le
  rw [hj] at hN
  have hM := hmass (axis0 hp) (ortho hp) (rest hp) (sum_e0_sq hp0)
    (ortho_unit hp).1 (ortho_unit hp).2 (rest_meas hp) (fun R => (rest_unit hp R).1)
    (fun R => (rest_unit hp R).2)
  let P := codeMeas p (Mcode γ p)
  have hnull : P.real {C | ¬ ∀ i, sqn (C i) = p} ≤ 0 := by
    rw [measureReal_def,ae_iff.mp (ae_code_shell hp0),ENNReal.toReal_zero]
  have hW : P.real {C | 1 < totalOne (W1 hp r γ η) C} ≤ 2*exp (-(p*η)) := hM.1
  have hV : P.real {C | 1 < totalTwo (W2 hp r γ η) C} ≤ (2*exp (-(p*η)))^2 := hM.2
  have hsum := (measureReal_union_le _ _).trans (add_le_add hW hV)
  have hsum' := (measureReal_union_le _ _).trans (add_le_add hN hsum)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (((measureReal_union_le _ _).trans
    (add_le_add hnull hsum')).trans (by linarith))
  intro C hC
  change ξ < repeatsOrFar r ε C (W p hp0 C) at hC
  by_contra hbad
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hbad
  obtain ⟨hc,hbad,hW',hV'⟩ := hbad
  have hn' := le_of_not_gt fun h => hbad ⟨hc,h⟩
  have hs0 : |κ*√α*a p - slope r| ≤ η := by
    rw [← hs,← mul_sub,abs_mul,abs_of_pos hk',abs_sub_comm]
    linarith
  obtain ⟨hw0,hw1,hmajor⟩ := hw p hp0 C hc
  have hgood := right_good hp hr hr' hu hη hd hgu C hc hW' hV' _ hw0 hw1
    (fun i => (hmajor _ ((exp_pos _).trans_le hn') le_rfl i).trans (budget_le hp hs0 C hc hn' i))
  exact hC.not_ge ((right_mono (show u ≤ ε from min_le_left ..) C _ hw0).trans
    (hgood.trans (by linarith)))

set_option maxHeartbeats 800000 in
theorem right_concentration {α γ κ A τ2 b r ε ξ ρ : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (hk : 0 < κ) (hA : 0 ≤ A) (ht : 0 < τ2) (hb : κ*√α < b)
    (hr : 0 ≤ r) (hr' : r < 1) (hgap : Cf r < γ)
    (hs : κ*√α*√A = slope r)
    (hj : α*κ*Jt α γ A τ2 κ = γ + peakRate r + (κ*√α*√τ2)^2/2)
    (a : ℕ → ℝ) (ha' : Tendsto a atTop (𝓝 (√A)))
    (he : 0 < ε) (hx : 0 < ξ) (hρ : 0 < ρ) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p,
      (codeMeas p (Mcode γ p)).real
        {C | ξ < rightError hp (a p) (√τ2) (κ*√α) b r ε C} ≤ ρ := by
  have hk' := mul_pos hk (sqrt_pos.mpr ha)
  refine index_concentration ha hg hk hA ht hr hr' hgap hs hj a ha'
    (fun p hp C => indexProb (rootField hp (a p) C) (bulkField (√τ2) C) b (κ*√α)) ?_ he hx hρ
  intro p hp C hc
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0,Mcode_pos ..⟩⟩
  obtain ⟨h0,h1,h2⟩ := probabilities (rootField hp (a p) C) (bulkField (√τ2) C) hb (hk'.trans hb)
  refine ⟨h0,h1,fun D hD hd i => (h2 i).trans ?_⟩
  have h := hard_lower hp hk' hb (a p) (a p) (√τ2) C hc
  simp only [sub_self,abs_zero,mul_zero,neg_zero,exp_zero,one_mul] at h
  exact div_le_div_of_nonneg_left (exp_pos _).le hD (hd.trans h)
end GaussianComparison.Limit.Replica
