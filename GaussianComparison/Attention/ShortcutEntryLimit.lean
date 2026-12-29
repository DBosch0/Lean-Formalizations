import GaussianComparison.Attention.ShortcutEntryTest
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Metric Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {X : Fin n → Example E} {u w : E} {M S K H r : ℝ}

theorem EntryDesign.caps (h : EntryDesign X u M S K)
    (hw : 2.5*(M*‖w‖) ≤ H) : EntryCaps X u w H := by
  intro i
  have he := h.row i w
  unfold pairFieldsSq at he
  have hf := he
  rw [add_comm] at hf
  have hp := h.op
  exact ⟨gradient_cap_mono (gradient_cap_step he) (by positivity) hw,
    gradient_cap_mono (gradient_cap_step hf) (by positivity) hw⟩

theorem EntryDesign.eventual (h : EntryDesign X u M S K) (hn : 0 < n)
    (hm : 0 < M) {z : ℕ → E} (hz : Tendsto z atTop (𝓝 w))
    (hf : update X r u w = w) (hg : 0 < entryGap (update X r u) w) :
    ∃ H B δ : ℝ, 0 ≤ H ∧ 0 < B ∧ entryB M S K H ≤ B ∧ 0 < δ ∧
      ∀ᶠ i in atTop, EntryCaps X u (z i) H ∧ δ ≤ entryGap (update X r u) (z i) ∧
        dist (update X r u (z i)) (z i) ≤ δ*entryRadius M B δ/2 ∧
        GateTrap (update X r u) (z i) (entryRadius M B δ) := by
  let F := update X r u
  let δ := entryGap F w / 2
  let H := 2.5*(M*‖w‖)+1
  let B := max 1 (entryB M S K H)
  have hh : 0 ≤ H := by unfold H; positivity
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu : entryB M S K H ≤ B := le_max_right _ _
  have hd : 0 < δ := half_pos hg
  have hr := (entry_radius_bounds hm hb hd).1
  have hc : ContDiff ℝ 1 F := smooth_gate X r u
  have hc' : Continuous (entryGap F) :=
    continuous_const.sub (hc.continuous_fderiv one_ne_zero).norm
  have ht : Tendsto (fun i => dist (F (z i)) (z i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,show F w = w from hf,dist_self] using
      ((hc.continuous.tendsto w).comp hz).dist hz
  have ht' : Tendsto (fun i => 2.5*(M*‖z i‖)) atTop (𝓝 (2.5*(M*‖w‖))) :=
    (hz.norm.const_mul _).const_mul _
  refine ⟨H,B,δ,hh,hb,hu,hd,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < δ*entryRadius M B δ/2 by positivity)),
    ht'.eventually (gt_mem_nhds (show 2.5*(M*‖w‖) < H by unfold H; linarith)),
    ((hc'.tendsto w).comp hz).eventually (lt_mem_nhds (show δ < entryGap F w from
      half_lt_self hg))] with i hi hj hk
  exact ⟨h.caps hj.le,hk.le,hi.le,h.entry_test hn hh (h.caps hj.le) hm hb hu hd hk.le hi.le⟩

def rateRadius (C δ : ℝ) := entryRadius C (6*C^6) δ

theorem entry_scaled {C δ L T : ℝ} (hc : 0 < C) (hd : 0 < δ)
    (hl : 1 ≤ L) (ht : 1 ≤ T) (hs : 0 ≤ S) (hk : 0 ≤ K)
    (hh : 0 ≤ H) (hm' : M ≤ C*L) (hs' : S ≤ C) (hk' : K ≤ C)
    (hh' : H+1 ≤ C*T) :
    let R := rateRadius C δ/(L*T^3)
    0 < R ∧ 2.5*(M*R) ≤ 1 ∧ entryB M S K H*R ≤ δ/2 := by
  have hL : 0 < L := by linarith
  have hT : 0 < T := by linarith
  have hA : H+1 ≤ (H+1)^3 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ H+1 by linarith) (show 1 ≤ 3 by decide)
  have hb : entryB M S K H ≤ 6*C^6*(L*T^3) := by
    have he : tubePoly (H+1) ≤ 1.5*(C*T)^3 := by
      unfold tubePoly
      linarith [pow_le_pow_left₀ (show 0 ≤ H+1 by positivity) hh' 3]
    have hp := tubePoly_nonneg (show 0 ≤ H+1 by positivity)
    unfold entryB
    calc
      _ ≤ 4*(C*L)*C*C*(1.5*(C*T)^3) := by gcongr
      _ = _ := by ring
  obtain ⟨hr,hr₁,hr₂⟩ := entry_radius_bounds hc (show 0 < 6*C^6 by positivity) hd
  change 0 < rateRadius C δ at hr
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2.5*(C*L*rateRadius C δ) := by gcongr
      _ = 2.5*(C*rateRadius C δ)*L := by ring
      _ ≤ 1*L := mul_le_mul_of_nonneg_right hr₁ hL.le
      _ ≤ _ := by simpa using le_mul_of_one_le_right hL.le (one_le_pow₀ ht (n := 3))
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 6*C^6*(L*T^3)*rateRadius C δ := by gcongr
      _ = 6*C^6*rateRadius C δ*(L*T^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr₂ (by positivity)

theorem entry_small_step {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ)
    {a scale : ℕ → ℝ} (hp : ∀ᶠ d in atTop, 0 < scale d)
    (ha : Tendsto (fun d => a d * scale d) atTop (𝓝 0)) :
    ∀ᶠ d in atTop, a d ≤ δ*(rateRadius C δ/scale d)/2 := by
  have hr : 0 < rateRadius C δ := (entry_radius_bounds hc (by positivity) hd).1
  filter_upwards [hp,ha.eventually (gt_mem_nhds (show 0 < δ*rateRadius C δ/2 by positivity))]
    with d hs he
  rw [← mul_div_assoc,div_right_comm]
  exact (le_div_iff₀ hs).mpr he.le

theorem entry_scales (d : ℝ) (hd : 0 ≤ d) :
    √d*(√d)^3 = d^2 ∧ √d*(1:ℝ)^3 = √d := by
  exact ⟨by rw [show √d*(√d)^3 = ((√d)^2)^2 by ring,sq_sqrt hd], by simp⟩

theorem EntryDesign.scaled (h : EntryDesign X u M S K) (hn : 0 < n)
    {C δ L T : ℝ} (hc : 0 < C) (hd : 0 < δ) (hl : 1 ≤ L) (ht : 1 ≤ T)
    (hh : 0 ≤ H) (hm : M ≤ C*L) (hs : S ≤ C) (hk : K ≤ C) (ha : H+1 ≤ C*T)
    (hw : EntryCaps X u w H) (hg : δ ≤ entryGap (update X r u) w)
    (he : dist (update X r u w) w ≤ δ*(rateRadius C δ/(L*T^3))/2) :
    GateTrap (update X r u) w (rateRadius C δ/(L*T^3)) := by
  obtain ⟨hr,h₁,h₂⟩ := entry_scaled hc hd hl ht h.stack h.gram hh hm hs hk ha
  exact h.entry hn hh hw hr h₁ h₂ hd hg he
end
end GaussianComparison.Attention.Shortcut
