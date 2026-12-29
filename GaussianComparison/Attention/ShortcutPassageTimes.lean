import GaussianComparison.Attention.ShortcutPassageGeometry

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {Z : ℕ → ℝ} {l L m d : ℝ} {K t : ℕ}

theorem scale_age (hz : TraceLaw Z l d) (hl : 1 < l) (hL : 1 < L)
    (hu : L ≤ 1.165) (hm : 0 < m) (K t : ℕ) :
    exitScale Z l L m K t ≤ l^t*(1+m*1.165^(t-K)) := by
  have hp := zero_lt_one.trans hl
  have ht := hz.pos K
  unfold exitScale restoredScale
  split
  · rename_i hk
    have hi := (hz.pow_upper hp.le K).trans (pow_le_pow_right₀ hl.le hk.le)
    have hb := mul_le_mul hi (pow_le_pow_left₀ (zero_lt_one.trans hL).le hu (t-K))
      (by have := zero_lt_one.trans hL; positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hb hm.le]
  · linarith only [show 0 ≤ l^t*m*1.165^(t-K) by positivity]

def decayReady (C m ε τ δ : ℝ) :=
  0 < δ ∧ δ ≤ ε*τ ∧
  ∀ j : ℕ, τ ≤ δ*(1+m*1.165^j) →
    0.999^j*C ≤ ε/2 ∧ (j:ℝ)*0.20*0.94^j ≤ ε

theorem decay_exists {C ε τ : ℝ} (hm : 0 < m) (he : 0 < ε) (ht : 0 < τ) :
    ∃ δ, decayReady C m ε τ δ := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (0.999:ℝ))
    (by norm_num) (by norm_num)).mul_const C
  have k := (tendsto_self_mul_const_pow_of_lt_one (r := (0.94:ℝ))
    (by norm_num) (by norm_num)).mul_const 0.20
  rw [zero_mul] at h k
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.eventually (ge_mem_nhds (half_pos he))).and
    (k.eventually (ge_mem_nhds he)))
  let δ := min (ε*τ) (τ/(2*(1+m*1.165^N)))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,min_le_left _ _,fun j hj => ?_⟩
  have hi : N ≤ j := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.165) hh.le) hm.le
    have hu : δ ≤ τ/(2*(1+m*1.165^N)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hu
    linarith only [hu,hj,mul_le_mul_of_nonneg_left hh' hd.le,ht]
  obtain ⟨h1,h2⟩ := hN j hi
  exact ⟨h1,by rw [mul_right_comm]; exact h2⟩

theorem decay_window {C ε τ δ a : ℝ} (h : decayReady C m ε τ δ)
    (hz : TraceLaw Z l d) (hl : 1 < l) (hL : 1 < L)
    (hu : L ≤ 1.165) (hl' : 1.1519 < L) (hm : 0 < m) (ha : 0 < a)
    (hs : τ ≤ a*exitScale Z l L m K t) (hd : a*l^t < δ) :
    a*l^t ≤ ε*(a*exitScale Z l L m K t) ∧
      (t-K:ℕ)*0.20*(1.070/L)^(t-K) ≤ ε := by
  have hp := zero_lt_one.trans hL
  have ht := (hs.trans (mul_le_mul_of_nonneg_left (scale_age hz hl hL hu hm K t) ha.le))
  rw [← mul_assoc] at ht
  have hi := (h.2.2 (t-K) (ht.trans (mul_le_mul_of_nonneg_right hd.le (by positivity)))).2
  refine ⟨hd.le.trans (h.2.1.trans (mul_le_mul_of_nonneg_left hs ?_)),?_⟩
  · exact (show 0 ≤ (↑(t-K:ℕ):ℝ)*0.20*0.94^(t-K) by positivity).trans hi
  · apply le_trans _ hi
    gcongr
    rw [div_le_iff₀ hp]
    linarith


theorem decay_teacher {C ε τ δ a : ℝ} (h : decayReady C (m+1) ε τ δ)
    (hz : TraceLaw Z l d) (hl : 1 < l) (hL : 1 < L)
    (hu : L ≤ 1.165) (hl' : l ≤ 1.070) (hm : 0 < m)
    (hs : τ ≤ a*exitScale Z l L m K t) (hd : a < δ) :
    0.999^t*C ≤ ε/2 := by
  have hi : exitScale Z l L m K t ≤ 1+(m+1)*1.165^t := by
    have hp := zero_lt_one.trans hl
    have h1 : l ≤ 1.165 := by linarith
    have h2 := pow_le_pow_left₀ hp.le h1 t
    unfold exitScale restoredScale
    split
    · rename_i hk
      have hh := (hz.pow_upper hp.le K).trans (pow_le_pow_left₀ hp.le h1 K)
      have hj := mul_le_mul hh (pow_le_pow_left₀ (zero_lt_one.trans hL).le hu (t-K))
        (by have := zero_lt_one.trans hL; positivity) (by positivity)
      rw [← pow_add,Nat.add_sub_of_le hk.le] at hj
      linarith only [h2,mul_le_mul_of_nonneg_left hj hm.le]
    · linarith only [h2,show 0 ≤ m*1.165^t by positivity]
  exact (h.2.2 t (hs.trans (mul_le_mul hd.le hi
    ((pow_pos (zero_lt_one.trans hl) t).le.trans (le_add_of_nonneg_right
      (restored_nonneg hz (zero_lt_one.trans hL) hm _ _))) h.1.le))).1

def passageSmall (C ε b : ℝ) := trackSmall C b ∧ b ≤ 1 ∧ 400*trackingCost C*b^2 ≤ ε/2

theorem passage_small {C ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝 (0:ℝ), passageSmall C ε b := by
  have h : Continuous (fun b : ℝ => 400*trackingCost C*b^2) := by fun_prop
  exact (trackSmall_eventually C).and ((ge_mem_nhds zero_lt_one).and
    ((h.tendsto 0).eventually (ge_mem_nhds (by simpa using half_pos he))))

theorem passageSmall.error {C ε b s : ℝ} (h : passageSmall C ε b) (hs : 0 ≤ s) (hu : s ≤ b) :
    400*trackingCost C*s^3 ≤ ε/2*s := by
  have hd : 0 ≤ trackingCost C := by unfold trackingCost; positivity
  have ht := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hu 2)
    (show 0 ≤ 400*trackingCost C by positivity)).trans h.2.2
  linarith only [mul_le_mul_of_nonneg_right ht hs]

end
end GaussianComparison.Attention.Shortcut
