import GaussianComparison.Limit.ResidualLaw

open Finset Real MeasureTheory Matrix Filter Topology Set
open scoped ENNReal
open GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Planted

/-- The Markov estimate in fixed-code (b) is uniform in the number selected.
Sum over the membership masks before applying Borel–Cantelli. -/
theorem residual_tp {α γ m δ : ℝ} {n p M : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hp_inj : Function.Injective p)
    (hw : 1 - α ^ (-(1 / 2 : ℝ)) ≤ sgam α γ) {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    [IsProbabilityMeasure P] (code : ∀ j, Ω' → Fin (M j) → Mat (p j+1) 1)
    (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j+1) (M j)) :
    ∀ᵐ ω' ∂P, TpLimsupNonpos (n := n) (fun j => residCode (code j ω') m δ) ((1 - sgam α γ) ^ 2) := by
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
    (fun ε j ω' => (edgeShell (code j ω') m δ).card ≤ 1 ∨ Tp (n j) (residCode (code j ω') m δ) β ≤ ε) ?_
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
  let B : ∀ j k, Set (Fin k → Mat (p j) 1) := fun j k =>
    {c | ¬ (∀ i, sqn (c i) = p j) ∨ exp (ε * p j) * (k : ℝ) ^ 2 ≤
      ∑ i, ∑ i' ∈ univ.erase i, (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2)) (frob (c i) (c i') / p j)}
  have hB : ∀ᶠ j in atTop, ∀ k, 0 < k → codeMeas (p j) k (B j k) ≤
      ENNReal.ofReal (π * exp (L / β) * p j * exp (-(ε / 2) * p j)) := by
    filter_upwards [hev_n, hev_p] with j hn hp2 k hk
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    refine (code_pairsum_markov hp2 hk (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2))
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
  let E := fun j => {c : Fin (M j) → Mat (p j+1) 1 | 0 < (edgeShell c m δ).card ∧ residCode c m δ ∈ B j _}
  have he : ∀ᶠ j in atTop, codeMeas (p j+1) (M j) (E j) ≤
      ENNReal.ofReal ((π * exp (L / β) * exp (ε/2)) * ((p j+1:ℕ):ℝ) * exp (-(ε / 2) * ((p j+1:ℕ):ℝ))) := by
    filter_upwards [hB,hev_p] with j hj hp
    refine (residual_bad (p := p j+1) (by omega) (B j) hj).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    rw [show -(ε / 2) * ((p j:ℝ)+1) = -(ε / 2) * p j - ε / 2 by ring, exp_sub]
    field_simp
    nlinarith [show 0 < π * exp (L / β) * exp (-(ε/2) * p j) by positivity]
  have hae := ae_eventually_code_notMem (p := fun j => p j + 1)
    (fun i j h => hp_inj (Nat.succ.inj h)) P code hmeas hcode E (by positivity) (half_pos hε) he
  filter_upwards [hae] with ω' hω'
  filter_upwards [hω'] with j hj
  by_cases hk : 0 < (edgeShell (code j ω') m δ).card
  swap
  · left; omega
  right
  have hn : ¬ residCode (code j ω') m δ ∈ B j _ := fun hc => hj ⟨hk,hc⟩
  obtain ⟨hsh, hlt⟩ := not_or.mp hn
  have hsh := not_not.mp hsh
  have hlt := lt_of_not_ge hlt
  have hp0 : 0 < p j := (hs.pos j).2
  refine log_avg_le hε.le ?_ hk hp0 hlt
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => Real.rpow_nonneg ?_ _
  have : ovl (residCode (code j ω') m δ) i i' ^ 2 ≤ 1 := ovl_sq_le_one hp0 (hsh i) (hsh i')
  nlinarith [hβ.2, hβ.1]

end GaussianComparison.Limit.Planted
