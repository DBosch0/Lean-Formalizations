import GaussianComparison.Limit.SecMom
import GaussianComparison.Limit.RemClassQ
import GaussianComparison.Limit.RankTwo

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static

noncomputable section
namespace GaussianComparison.Limit

/-- The random overlap estimate of prop:fixedcode (b) holds for any positive
deterministic code sizes. The factor M² cancels in the Markov bound. -/
theorem prop_fixedcode_b_sizes {M : ℕ → ℕ} (hM : ∀ j, 0 < M j)
    {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hp_inj : Function.Injective p)
    (hw : 1 - α ^ (-(1 / 2 : ℝ)) ≤ sgam α γ) {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    [IsProbabilityMeasure P] (code : ∀ j, Ω' → Fin (M j) → Mat (p j) 1)
    (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (M j)) :
    ∀ᵐ ω' ∂P, TpLimsupNonpos (n := n) (fun j => code j ω') ((1 - sgam α γ) ^ 2) := by
  obtain ⟨hs01, -, -, -⟩ := sgam_props (by linarith : 0 < α) hγ
  set β : ℝ := (1 - sgam α γ) ^ 2 with hβdef
  have h1s : 0 < 1 - sgam α γ := by linarith [hs01.2]
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
    rw [hβdef]; nlinarith [hs01.1, hs01.2]⟩
  -- `αβ ≤ 1`, from `1 − s_γ ≤ α^{−1/2}`
  have hαβ : α * β ≤ 1 := by
    have ha0 : 0 < α := by linarith
    have h1 : 1 - sgam α γ ≤ α ^ (-(1 / 2 : ℝ)) := by linarith
    have h2 : β ≤ (α ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [hβdef]; exact pow_le_pow_left₀ h1s.le h1 2
    have h3 : (α ^ (-(1 / 2 : ℝ))) ^ 2 = α⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num [Real.rpow_neg_one]
    rw [h3] at h2
    calc α * β ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left h2 ha0.le
      _ = 1 := mul_inv_cancel₀ ha0.ne'
  set L : ℝ := -log (1 - β)
  have hL : 0 < L := neg_pos.2 (log_neg (by linarith [hβ.2]) (by linarith [hβ.1]))
  refine ae_forall_pos_eventually
    (fun ε j ω' => M j ≤ 1 ∨ Tp (n j) (code j ω') β ≤ ε) ?_
    (fun ε ε' j ω hle h => h.imp id fun h' => h'.trans hle)
  intro ε hε
  set η : ℝ := ε / L
  have hη : 0 < η := div_pos hε hL
  have hev_n : ∀ᶠ j in atTop, (n j : ℝ) ≤ (α + η) * p j := by
    have := hs.ratio.eventually (gt_mem_nhds (show α < α + η by linarith))
    filter_upwards [this] with j hj
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    rw [div_lt_iff₀ hp0] at hj; linarith
  have hev_p : ∀ᶠ j in atTop, 2 ≤ p j := hs.tend.eventually_ge_atTop 2
  let B : ∀ j, Set (Fin (M j) → Mat (p j) 1) := fun j =>
    {c | ¬ (∀ i, sqn (c i) = p j) ∨ exp (ε * p j) * (M j : ℝ) ^ 2 ≤
      ∑ i, ∑ i' ∈ univ.erase i, (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2)) (frob (c i) (c i') / p j)}
  have hB : ∀ᶠ j in atTop, codeMeas (p j) (M j) (B j) ≤
      ENNReal.ofReal (π * exp (L / β) * p j * exp (-(ε / 2) * p j)) := by
    filter_upwards [hev_n, hev_p] with j hn hp2
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    refine (code_pairsum_markov hp2 (hM j) (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2))
      (by fun_prop) ?_ (b := exp (L * (η * p j / 2 + 1 / β))) (exp_pos _).le ?_ (exp_pos (ε * p j))).trans ?_
    · intro q hq
      exact Real.rpow_nonneg (by nlinarith [hβ.2, hβ.1]) _
    · intro θ hθ
      have hT := Tp_integrand_le (m := p j - 1) hβ (t := (n j : ℝ) / 2) (by positivity) hθ
      rw [show p j - 1 - 1 = p j - 2 by omega] at hT
      have hneg : -(n j : ℝ) / 2 = -((n j : ℝ) / 2) := by ring
      simp only [hneg]
      refine hT.trans ?_
      rw [Real.rpow_def_of_pos (by linarith [hβ.2])]
      refine exp_le_exp.2 ?_
      have hcast : ((p j - 2 : ℕ) : ℝ) = p j - 2 := by push_cast [Nat.cast_sub hp2]; ring
      rw [hcast]
      have hkey : -(η * p j / 2 + 1 / β) ≤ min ((p j - 2) / (2 * β) - (n j : ℝ) / 2) 0 := by
        refine le_min ?_ (by have : 0 < 1 / β := by have := hβ.1; positivity
                             nlinarith [hη, hp0])
        have h1 : α * p j / 2 ≤ p j / (2 * β) := by
          rw [le_div_iff₀ (by linarith [hβ.1])]; nlinarith [hp0]
        have h2 : (p j - 2) / (2 * β) = p j / (2 * β) - 1 / β := by
          field_simp [hβ.1.ne']
        rw [h2]; nlinarith
      have : log (1 - β) = -L := by simp [L]
      rw [this]; nlinarith
    · refine ENNReal.ofReal_le_ofReal ?_
      have e : exp (L * (η * p j / 2 + 1 / β)) / exp (ε * p j) = exp (L / β) * exp (-(ε / 2) * p j) := by
        rw [← exp_sub, ← exp_add]; congr 1; simp only [η]; field_simp; ring
      have hsq : √(p j : ℝ) ≤ p j := by
        have : (1 : ℝ) ≤ p j := by exact_mod_cast (show 1 ≤ p j by omega)
        calc √(p j : ℝ) ≤ √(p j : ℝ) * √(p j : ℝ) := le_mul_of_one_le_right (Real.sqrt_nonneg _)
                (by rw [Real.one_le_sqrt]; exact this)
          _ = p j := Real.mul_self_sqrt hp0.le
      calc π * exp (L * (η * p j / 2 + 1 / β)) * √(p j : ℝ) / exp (ε * p j)
          = π * √(p j : ℝ) * (exp (L * (η * p j / 2 + 1 / β)) / exp (ε * p j)) := by ring
        _ = π * exp (L / β) * √(p j : ℝ) * exp (-(ε / 2) * p j) := by rw [e]; ring
        _ ≤ π * exp (L / β) * p j * exp (-(ε / 2) * p j) := by gcongr
  have hae := ae_eventually_code_notMem hp_inj P code hmeas hcode B (by positivity) (half_pos hε) hB
  filter_upwards [hae] with ω' hω'
  filter_upwards [hω'] with j hj
  right
  simp only [B, Set.mem_ofPred_eq, not_or, not_not, not_le] at hj
  obtain ⟨hsh, hlt⟩ := hj
  have hp0 : 0 < p j := (hs.pos j).2
  refine log_avg_le hε.le ?_ (hM j) hp0 hlt
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => Real.rpow_nonneg ?_ _
  have : ovl (code j ω') i i' ^ 2 ≤ 1 := ovl_sq_le_one hp0 (hsh i) (hsh i')
  nlinarith [hβ.2, hβ.1]

/-- For the pure code the two angular rates agree at every threshold.
The open spectral support excludes the lower edge itself. -/
theorem pure_spectral_rate {α : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}
    (hα : 1 < α) (hs : Sizes α n p) (hpure : ∀ j, ν j = Measure.dirac (pureLand (n j))) (x : ℝ) :
    let rate : EReal := if 0 ≤ x ∧ wm α < x ^ 2 then
      (if x ≤ 1 then (Iq α (x ^ 2) : EReal) else 0) else ⊤
    LamQm α p ν x = rate ∧ LamQp α p ν x = rate := by
  intro rate
  have h1 : (1 : ℝ) ∈ Ioo (wm α) (wp α) := ⟨wm_lt_one hα, one_lt_wp hα⟩
  have aux (J : ℝ → EReal) (hj : ∀ r, 0 ≤ r → J r = if √r ≤ x then 0 else ⊤) :
      (⨅ r ∈ Ioo (wm α) (wp α), (Iq α r : EReal) + J r) = rate := by
    apply le_antisymm
    · unfold rate
      split
      · rename_i hx
        split
        · rename_i hx1
          have hr : x ^ 2 ∈ Ioo (wm α) (wp α) :=
            ⟨hx.2, by nlinarith [hx.1, h1.2]⟩
          refine (iInf₂_le (f := fun r _ => (Iq α r : EReal) + J r) (x ^ 2) hr).trans ?_
          rw [hj _ (sq_nonneg _), Real.sqrt_sq hx.1, ite_eq_left le_rfl, add_zero]
        · rename_i hx1
          refine (iInf₂_le (f := fun r _ => (Iq α r : EReal) + J r) 1 h1).trans ?_
          rw [hj _ zero_le_one, Real.sqrt_one, ite_eq_left (le_of_not_ge hx1), add_zero]
          exact_mod_cast Iq_one_le hα
      · exact le_top
    · refine le_iInf₂ fun r hr => ?_
      have hr0 := (wm_pos hα).le.trans hr.1.le
      rw [hj _ hr0]
      split
      · rename_i hroot
        have hx := (Real.sqrt_nonneg r).trans hroot
        have hrx : r ≤ x ^ 2 := (Real.sqrt_le_iff.mp hroot).2
        unfold rate
        rw [ite_eq_left (And.intro hx (hr.1.trans_le hrx)), add_zero]
        split
        · rename_i hx1
          exact EReal.coe_le_coe_iff.mpr (Iq_anti_low hα hr.1 hrx (by nlinarith))
        · exact_mod_cast Iq_nonneg hα hr
      · rw [EReal.coe_add_top]
        exact le_top
  exact ⟨aux _ (fun _ hr => (pure_J hs hpure hr).1), aux _ (fun _ hr => (pure_J hs hpure hr).2)⟩

end GaussianComparison.Limit
