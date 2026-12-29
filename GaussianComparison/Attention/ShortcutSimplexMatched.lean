import GaussianComparison.Attention.ShortcutScaleInterval
import GaussianComparison.Attention.ShortcutReverseClock
import GaussianComparison.Attention.ShortcutSimplexFirstBlock

/-! Paper VII. Matched exposure with no prior ordering of the two scales. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ M S p γ j k : ℝ} {f s : ℝ → Plane}

def scaleAt (ρ p γ : ℝ) := mainScale (fastRate ρ) (slowRate ρ) (log ρ) p γ
def reverseCap (ρ γ : ℝ) := γ/(slowRate ρ*(1-log ρ/fastRate ρ))

theorem SignedBranches.return_box (h : SignedBranches ρ M S f s)
    (hg : 0 < γ) (hk : 0 < k) (hu : k < reverseCap ρ γ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ w : Plane, 0.4 ≤ w.1 → w.1 ≤ 1 → |w.2| ≤ C*shrinkBy γ L →
      let δ := shrinkBy γ L
      reaches (signedPlane ρ δ 1) ((signedPlane ρ δ 0)^[⌈k*L⌉₊] w) (f δ) := by
  have hr := h.rates
  obtain ⟨ha,hb,hd,hgap⟩ := hr.reverse_exponents hk hu
  have hρ : 0 < ρ := by linarith [hr.low]
  have hc : 1 < slowGain ρ := by linarith [(signed_rates hr.low hr.high.le).2.2.1]
  have hz := h.signed_box hg ha hb hd hgap (by positivity : 0 < 0.4*ρ)
    (by have := hr.slow_pos; positivity : 0 < C*slowGain ρ)
  have hx := (shrinkBy_zero hg).const_mul C
  rw [mul_zero] at hx
  filter_upwards [hz,hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.1)),
    eventually_ge_atTop (0:ℝ)] with L h₁ h₃ hL w hm hm' hy
  let K := ⌈k*L⌉₊
  change reaches _ ((signedPlane ρ (shrinkBy γ L) 0)^[K] w) _
  rw [off_iter]
  obtain ⟨h₄,h₅⟩ := ceil_decay hρ hr.high (mul_nonneg hk.le hL)
  apply h₁
  · dsimp only
    have hi := mul_le_mul h₄ hm (by norm_num) (pow_nonneg hρ.le K)
    linarith
  · exact (mul_le_of_le_one_right (pow_nonneg hρ.le K) hm').trans h₅
  · have hi : simplexA*|w.2| ≤ S := by
      unfold simplexA
      change C*shrinkBy γ L < 0.1 at h₃
      linarith [h.slow.lower]
    refine (h.slow.off_signed_upper hi K).trans ((mul_le_mul_of_nonneg_left hy
      (pow_nonneg hr.slow_pos.le K)).trans ?_)
    have he := mul_le_mul_of_nonneg_left (ceil_growth hc (mul_nonneg hk.le hL) γ) hC.le
    unfold slowRate
    unfold K
    linarith

theorem SignedBranches.reverse (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hg : 0 < γ) (hk : 0 < k) (hu : k < reverseCap ρ γ) :
    ∃ j₀ > 0, ∀ᶠ L : ℝ in atTop, ∀ J : ℕ, j₀*L ≤ (J:ℝ) →
      let δ := shrinkBy γ L
      let ε := shrinkBy p L
      let w := onOrbit ρ δ (ε,ε) J
      reaches (signedPlane ρ δ 1) ((signedPlane ρ δ 0)^[⌈k*L⌉₊] w) (f δ) := by
  obtain ⟨j₀,C,hj,hC,ht⟩ := h.initial_on hp hg
  refine ⟨j₀,hj,?_⟩
  filter_upwards [h.return_box hg hk hu hC,ht] with L h₁ h₂ J hJ
  obtain ⟨hm,hm',hy⟩ := h₂ J hJ
  exact h₁ _ hm hm' hy

def MatchedLimits {E : Type*} [TopologicalSpace E] (F G : E → E)
    (w x y : E) (K J : ℕ) :=
  reaches F (F^[J] (G^[K] w)) y ∧ reaches F (G^[K] (F^[J] w)) x

theorem SignedBranches.matched (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hg : 0 < γ) (hk : scaleAt ρ p γ < k) (hu : k < reverseCap ρ γ) :
    ∃ j₀ > 0, ∀ᶠ L : ℝ in atTop, ∀ J : ℕ, j₀*L ≤ (J:ℝ) →
      let δ := shrinkBy γ L
      let ε := shrinkBy p L
      MatchedLimits (signedPlane ρ δ 1) (signedPlane ρ δ 0) (ε,ε)
        (f δ) (s δ) ⌈k*L⌉₊ J := by
  have hk' : 0 < k :=
    ((h.rates.triple.first_positive hp).trans_le (le_max_left _ _)).trans hk
  obtain ⟨j₀,hj,ht⟩ := h.reverse hp hg hk' hu
  obtain ⟨D,_,hb⟩ := h.duration_log hp hg
  have hx : Tendsto (fun L : ℝ => (k-scaleAt ρ p γ)*L) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr hk)
  refine ⟨j₀,hj,?_⟩
  filter_upwards [ht,hb,hx.eventually (eventually_ge_atTop D)] with L h₁ h₂ h₃ J hJ
  have hi : scaleAt ρ p γ*L + D ≤ (⌈k*L⌉₊:ℝ) := by linarith [Nat.le_ceil (k*L)]
  exact ⟨(shift_reaches _ _ _ J).mpr ((h₂ _).2 hi),h₁ J hJ⟩


theorem SignedBranches.matched_dimension (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hg : 0 < γ) (hk : scaleAt ρ p γ < k) (hu : k < reverseCap ρ γ) :
    ∃ j₀ > 0, ∀ᶠ d : ℕ in atTop, ∀ J : ℕ, j₀*log d ≤ (J:ℝ) →
      let δ := (d:ℝ)^(-γ)
      let ε := (d:ℝ)^(-p)
      MatchedLimits (signedPlane ρ δ 1) (signedPlane ρ δ 0) (ε,ε)
        (f δ) (s δ) ⌈k*log d⌉₊ J := by
  obtain ⟨j₀,hj,ht⟩ := h.matched hp hg hk hu
  refine ⟨j₀,hj,?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually ht,
    eventually_gt_atTop (0:ℕ)] with d h₁ h₂
  have hh : 0 < (d:ℝ) := by exact_mod_cast h₂
  simpa only [Function.comp_apply,shrinkBy_power _ hh] using h₁


theorem SignedBranches.reverse_root (h : SignedBranches ρ M S f s)
    (hg : 0 < γ) (hk : 0 < k) (hu : k < reverseCap ρ γ) :
    ∀ᶠ L : ℝ in atTop, let δ := shrinkBy γ L; reaches (signedPlane ρ δ 1) ((signedPlane ρ δ 0)^[⌈k*L⌉₊] (f δ)) (f δ) := by
  obtain ⟨C,hC,hc⟩ := (positional_axis h.fast).displacement h.pos
  have ht := (shrinkBy_zero hg).const_mul C
  rw [mul_zero] at ht
  filter_upwards [h.return_box hg hk hu hC,(shrinkBy_zero hg).eventually hc,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.1))] with L h₁ h₂ h₃
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos (shrinkBy_pos γ L),
    max_le_iff] at h₂
  obtain ⟨hl,hu'⟩ := abs_le.mp h₂.1
  change C*shrinkBy γ L < 0.1 at h₃
  exact h₁ _ (by linarith [h.fast.lower]) (by linarith [h.fast.upper]) h₂.2

end
end GaussianComparison.Attention.Shortcut
