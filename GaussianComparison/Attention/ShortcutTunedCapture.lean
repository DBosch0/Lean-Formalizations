import GaussianComparison.Attention.ShortcutTunedStep
import GaussianComparison.Attention.ShortcutSimplexCapture

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ M S r c : ℝ} {f s : ℝ → Plane}

theorem SimplexRates.tuned_exit (hs : SimplexRates ρ) (hr : 0 < r) (hu : r ≤ 0.05)
    (hc : 0 < c) (hw : c ≤ 0.0005) :
    ∃ n : ℕ, let z := onOrbit ρ (tunedMix r) (r*c,c) n
             |z.1| ≤ 0.002*r ∧ 0.0004 ≤ z.2 ∧ z.2 ≤ 0.002 := by
  obtain ⟨hl,hh,_⟩ := hs.tuned_gap hr hu
  have hex : ∃ n : ℕ, 0.0005 ≤ tunedSlow ρ r^n*c := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (0.0005/c) (show 1 < tunedSlow ρ r by linarith)
    exact ⟨n,((div_lt_iff₀ hc).mp hn).le⟩
  let n := Nat.find hex
  have he : 0.0005 ≤ tunedSlow ρ r^n*c := Nat.find_spec hex
  have hy : tunedSlow ρ r^n*c ≤ 0.001 := by
    by_cases hn : n = 0
    · rw [hn,pow_zero,one_mul]; linarith
    have hi : tunedSlow ρ r^(n-1)*c < 0.0005 :=
      lt_of_not_ge (Nat.find_min hex (show n-1 < n by omega))
    rw [← Nat.sub_add_cancel (show 1 ≤ n by omega),pow_succ',mul_assoc]
    nlinarith
  obtain ⟨ha,hb,hd,_⟩ := (hs.tuned_track hr hu hc n hy).box hr hu (by linarith) hy
  exact ⟨n,ha.trans (by nlinarith),by linarith,(le_abs_self _).trans (hb.trans (by linarith))⟩

theorem tunedMix_zero : Tendsto tunedMix (𝓝 0) (𝓝 0) := by
  have ht : ContinuousAt tunedMix 0 := by
    unfold tunedMix
    fun_prop (disch := norm_num [simplexA])
  simpa [show tunedMix 0 = 0 by simp [tunedMix]] using ht.tendsto

theorem SignedBranches.tuned_capture (h : SignedBranches ρ M S f s) :
    ∀ᶠ r : ℝ in 𝓝 0, 0 < r → ∀ c : ℝ, 0 < c → c ≤ 0.0005 →
      reaches (signedPlane ρ (tunedMix r) 1) (r*c,c) (s (tunedMix r)) := by
  obtain ⟨v,hv,hw⟩ := (semantic_axis h.slow (by norm_num : (1:ℝ)^2 ≤ 1)).segment
    h.sem (by norm_num [simplexA] : (0:ℝ) < simplexA*0.0004)
  filter_upwards [tunedMix_zero.eventually hw,gt_mem_nhds (by norm_num : (0:ℝ) < 0.05),
    gt_mem_nhds hv] with r hb hu ht
  intro hr c hc hc'
  obtain ⟨n,ha,hd,he⟩ := h.rates.tuned_exit hr hu.le hc hc'
  let z := onOrbit ρ (tunedMix r) (r*c,c) n
  apply (shift_reaches _ _ _ n).mp
  apply hb (simplexA*z.2) ⟨mul_le_mul_of_nonneg_left hd (by norm_num [simplexA]),
    by unfold simplexA z; linarith [h.slow.lower]⟩
  have hl : |z.1| < v := ha.trans_lt (by linarith)
  have hp : simplexA ≠ 0 := by norm_num [simplexA]
  change dist z (0,simplexA*z.2/simplexA) < v
  simpa [Prod.dist_eq,Real.dist_eq,mul_div_cancel_left₀ _ hp,hv] using (max_lt hl hv)

end
end GaussianComparison.Attention.Shortcut
