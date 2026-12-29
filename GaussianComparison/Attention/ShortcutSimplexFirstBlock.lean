import GaussianComparison.Attention.ShortcutCompactRate
import GaussianComparison.Attention.ShortcutSimplexDuration

/-! Paper VII. A long initial on block brings the whole state within O(δ) of the positional root. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ M S p γ q : ℝ} {f s : ℝ → Plane}

theorem positional_rate (h : ActiveRoot ρ 1 M) :
    ∃ N : ℕ, ∃ e q B : ℝ, 0 < e ∧ 0 < q ∧ q < 1 ∧ 0 ≤ B ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), ∀ w : Plane, w.1 ∈ Icc 0.01 0.013 → |w.2| < e →
      ∀ k : ℕ, dist (onOrbit ρ δ w (k+N)) (M,0) ≤ q^k + B*|δ| := by
  have ha := positional_axis h
  have hf : ContDiff ℝ 1 (Function.uncurry (signedFamily ρ 1)) :=
    (signed_smooth ρ 1).of_le (by simp)
  have hd := (h.near_stable ha.gate ha.plus ha.minus).self_of_nhds
  have hi : ‖fderiv ℝ (signedFamily ρ 1 0) (M,0)‖ < 1 :=
    hd.plane.trans (by linarith [h.strict])
  obtain ⟨z,hz⟩ := ha.branch
  have ht := hz.stable.self_of_nhds
  rw [hz.base] at ht
  have hs : StrongSink (signedFamily ρ 1 0) (M,0) := ⟨ha.fixed,ht,hi⟩
  let U := (fun t : ℝ => (t,(0:ℝ))) '' Icc 0.01 0.013
  have hu : IsCompact U := isCompact_Icc.image ha.cont
  have hb : ∀ y ∈ U, reaches (signedFamily ρ 1 0) y (M,0) := by
    rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
    exact ha.capture ⟨by linarith,by linarith [h.lower]⟩
  obtain ⟨N,e,q,he,hq,hq',hr⟩ := hs.compact_rate hf hu hb
  let b := dist (signedFamily ρ 1 1 (M,0)) (M,0)
  refine ⟨N,e,q,b/(1-q),he,hq,hq',div_nonneg dist_nonneg (by linarith),?_⟩
  filter_upwards [hr] with δ hδ w hw hw' k
  have hy : dist w (w.1,0) < e := by simp [Prod.dist_eq,hw']
  have hk := hδ (w.1,0) ⟨w.1,hw,rfl⟩ w hy k
  have heq : dist (signedFamily ρ 1 δ (M,0)) (M,0) = |δ| *b := by
    have H := signed_affine ρ 1 δ (M,0)
    rw [hs.fixed] at H
    rw [dist_eq_norm,H,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
  rw [heq,mul_comm |δ|,← div_mul_eq_mul_div] at hk
  exact hk

theorem first_exit_position (h : SimplexRates ρ) (hp : 0 < p) (hg : 0 < γ)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop,
      let δ := shrinkBy γ L
      let ε := shrinkBy p L
      ∃ n : ℕ, (n:ℝ)*log 1.08 ≤ p*L ∧
        (onOrbit ρ δ (ε,ε) n).1 ∈ Icc (0.01:ℝ) 0.013 ∧ |(onOrbit ρ δ (ε,ε) n).2| < e := by
  let a := min e 0.01
  have ha : 0 < a := lt_min he (by norm_num)
  have ht := mul_pos (by norm_num : (0:ℝ) < 0.45) (log_pos (by norm_num : (1:ℝ) < 1.08))
  have hk : Tendsto (fun L : ℝ => (fastRate ρ-slowRate ρ)*p*L) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos (sub_pos.mpr h.order.2.1) hp)
  filter_upwards [(shrinkBy_zero hg).eventually (gt_mem_nhds
      (by positivity : 0 < a/64)),(shrinkBy_zero hp).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 0.01)),(shrink_cost p hg).eventually
      (gt_mem_nhds ht),hk.eventually (eventually_gt_atTop (-fastRate ρ*log (a/4)))]
      with L hd hε hc hb
  let δ := shrinkBy γ L
  let ε := shrinkBy p L
  have h₁ : 0 < δ := shrinkBy_pos _ _
  have h₂ : 0 < ε := shrinkBy_pos _ _
  have heq : ‖(ε,ε)‖ = ε := by simp [Prod.norm_def,abs_of_pos h₂]
  have hel : log ε = -(p*L) := shrinkBy_log _ _
  have hu : a ≤ 0.01 := min_le_right _ _
  have hd' : 64*|δ| ≤ a := by
    rw [abs_of_pos h₁]
    change δ < a/64 at hd
    linarith
  obtain ⟨n,hn,hi,hl,hs,ht'⟩ := h.exits (by linarith : |δ| ≤ 0.05) le_rfl
    (heq.trans_lt hε) (by rw [heq]; exact h₂)
    (by rw [heq,hel,neg_neg]; exact hc.le)
  rw [heq,hel,neg_neg] at ht'
  have hx : upperFast δ (ε,ε) ≤ 4*ε := by
    simp only [upperFast,abs_of_pos h₂]
    nlinarith [mul_le_mul_of_nonneg_right hd' h₂.le]
  have hm := (hi.positive_lower h₁.le h₂.le h₂.le).2 hn
  have hlow : 0.05*(fastGain ρ^n*ε) ≤ (onOrbit ρ δ (ε,ε) n).1 := by
    have hf := h.fast_pos
    refine le_trans ?_ hm
    dsimp
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hclock : -fastRate ρ*log (a/4) < signedClock ρ ε ε := by
    rw [signedClock,hel]
    linarith
  have htop : ‖onOrbit ρ δ (ε,ε) n‖ ≤ 0.013 := by linarith
  obtain ⟨hpos,hlow'⟩ := hi.fast_exit_bound h h₂ h₂ hx (abs_of_pos h₂).le hlow htop ha hd' hclock
  refine ⟨n,ht',⟨?_,(le_abs_self _).trans ((norm_fst_le _).trans htop)⟩,
    hlow'.trans_le (min_le_left _ _)⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hpos] at hl
  exact (le_max_iff.mp hl).resolve_right (hlow'.trans_le hu).not_ge


theorem long_block_budget (N : ℕ) (hp : 0 < p) (hg : 0 < γ) (hq : 0 < q) (hq' : q < 1) :
    ∃ j₀ > 0, ∀ᶠ L : ℝ in atTop, ∀ n J : ℕ, (n:ℝ)*log 1.08 ≤ p*L →
      j₀*L ≤ (J:ℝ) → ∃ k : ℕ, J = k+N+n ∧ q^k ≤ shrinkBy γ L := by
  have hl := log_pos (by norm_num : (1:ℝ) < 1.08)
  have hr := neg_pos.mpr (log_neg hq hq')
  refine ⟨p/log 1.08+1+γ/(-log q),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N:ℝ)] with L hL n J hn hJ
  have hL' : 0 ≤ L := by exact le_trans (by positivity) hL
  have ht : (n:ℝ) ≤ p/log 1.08*L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    exact hn
  have hh : (n:ℝ)+N+γ/(-log q)*L ≤ J := by linarith
  have he : (n:ℝ)+N ≤ J := (le_add_of_nonneg_right (by positivity)).trans hh
  have hi : n+N ≤ J := by exact_mod_cast he
  let k := J-N-n
  have hk : J = k+N+n := by unfold k; omega
  refine ⟨k,hk,?_⟩
  have hj : (J:ℝ) = k+(N:ℝ)+n := by exact_mod_cast hk
  have hb : γ/(-log q)*L ≤ (k:ℝ) := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hb
  apply (log_le_log_iff (by positivity) (shrinkBy_pos γ L)).mp
  rw [shrinkBy_log,log_pow]
  linarith

theorem SignedBranches.initial_on (h : SignedBranches ρ M S f s) (hp : 0 < p) (hg : 0 < γ) :
    ∃ j₀ C : ℝ, 0 < j₀ ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ J : ℕ, j₀*L ≤ (J:ℝ) →
        let δ := shrinkBy γ L
        let ε := shrinkBy p L
        let w := onOrbit ρ δ (ε,ε) J
        0.4 ≤ w.1 ∧ w.1 ≤ 1 ∧ |w.2| ≤ C*δ := by
  obtain ⟨N,e,q,B,he,hq,hq',hb,ht⟩ := positional_rate h.fast
  obtain ⟨j,hj,h₀⟩ := long_block_budget N hp hg hq hq'
  have hu := (shrinkBy_zero hg).const_mul (1+B)
  rw [mul_zero] at hu
  refine ⟨j,1+B,hj,by positivity,?_⟩
  filter_upwards [h₀,first_exit_position h.rates hp hg he,(shrinkBy_zero hg).eventually ht,
    hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.1))] with L h₁ h₂ h₃ h₄ J hJ
  obtain ⟨n,hn,ha,hc⟩ := h₂
  obtain ⟨k,hk,hd⟩ := h₁ n J hn hJ
  have hx := h₃ _ ha hc k
  rw [abs_of_pos (shrinkBy_pos γ L)] at hx
  let w := onOrbit ρ (shrinkBy γ L) (shrinkBy p L,shrinkBy p L) J
  have hy : dist w (M,0) ≤ (1+B)*shrinkBy γ L := by
    unfold w
    rw [hk,onOrbit,Function.iterate_add_apply]
    exact hx.trans (by linarith)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,max_le_iff] at hy
  obtain ⟨ha',hb'⟩ := abs_le.mp hy.1
  change (1+B)*shrinkBy γ L < 0.1 at h₄
  change 0.4 ≤ w.1 ∧ w.1 ≤ 1 ∧ |w.2| ≤ _
  exact ⟨by linarith [h.fast.lower],by linarith [h.fast.upper],hy.2⟩

end
end GaussianComparison.Attention.Shortcut
