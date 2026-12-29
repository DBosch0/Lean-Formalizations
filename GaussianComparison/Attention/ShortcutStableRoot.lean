import GaussianComparison.Attention.ShortcutScoreError
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
noncomputable section

variable {Z W : ℕ → ℝ} {ε p t l L a b T P R κ : ℝ} {d : ℕ}

def scoreCentre (Z : ℕ → ℝ) (l L p d : ℝ) : ℝ := by
  classical
  exact if h : ∃ k, Centre Z l L p d k then h.choose else 0

theorem stable_root (hw : TraceLaw W 1.071 1) (hp : 0.04 ≤ P-log 1.071)
    (ht : 11 ≤ κ) (hs : 10 ≤ T-κ) (he : ε ≤ 0.001)
    (hk : |scoreQ W P T R κ| ≤ 365*ε) :
    ∃ k, ScoreRoot (scoreQ W P T R) T k ∧ |κ-k| ≤ 9125*ε := by
  have h₀ : 0 < scoreQ W P T R 0 := by
    linarith only [(hw.score_slopes P T R (s := 0) le_rfl (show 0 ≤ κ by linarith)).1,
      (abs_le.mp hk).1, he,mul_le_mul hp ht (by norm_num) (by linarith)]
  have h₁ : scoreQ W P T R T < 0 := by
    linarith only [(hw.score_slopes P T R (s := κ) (t := T) (by linarith) (by linarith)).1,
      (abs_le.mp hk).2, he,mul_le_mul hp hs (by norm_num) (by linarith)]
  obtain ⟨k,hk',_⟩ := hw.root (by linarith : log 1.071 < P) (by linarith) h₀ h₁
  refine ⟨k,hk',?_⟩
  rcases le_total κ k with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hk'.zero,(abs_le.mp hk).2,(hw.score_slopes P T R (by linarith : 0 ≤ κ) h).1,
      mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hk'.zero,(abs_le.mp hk).1,(hw.score_slopes P T R hk'.interior.1.le h).1,
      mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]

theorem centre_error (hd : 4 ≤ log d) (he : 0 < ε) (he' : ε ≤ 0.001)
    (hp : 0 < p) (hp' : p < 6*log 1.05375)
    (hl : 1.05375 < l) (hL : 1.1519 < L) (hL' : L ≤ 1.165)
    (ha : log d*|l-a| < ε) (hb : log d*|L-b| < ε)
    (hz : ∀ k ≤ logWindow d, |log (Z k)-log (W k)| ≤ ε)
    (hw : TraceLaw W 1.071 1) (hc : Centre Z l L p d κ)
    (ht : 11 ≤ κ) (hs : 11 ≤ scoreTime p d l-κ) :
    Centre W a b p d (scoreCentre W a b p d) ∧ |κ-scoreCentre W a b p d| ≤ 9125*ε := by
  obtain ⟨hu,hv,hq⟩ := score_error hd he he' hp hp' hl hL hL' ha hb hz
  have hi := hq κ hc.interior.1.le hc.interior.2.le
  rw [hc.zero,zero_sub,abs_neg] at hi
  obtain ⟨k,hk,heq⟩ := stable_root hw hu ht (by linarith [(abs_le.mp hv).2]) he' hi
  have hh : ∃ k, Centre W a b p d k := ⟨k,hk⟩
  rw [scoreCentre,dite_eq_left hh]
  have eq := hk.unique _ hh.choose_spec.interior.1.le hh.choose_spec.zero
  rw [eq]
  exact ⟨hk,heq⟩

theorem root_room (hp : 0 < p) :
    ∀ᶠ d : ℕ in atTop, 4 ≤ log d ∧
      11 ≤ scoreRate p/(2*(log 1.165-log 0.4))*log d := by
  have ht : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := sub_pos.mpr (log_lt_log (by norm_num : (0:ℝ) < 0.4) (by norm_num : (0.4:ℝ) < 1.165))
  have hh := score_rate_pos hp
  exact (ht.eventually (eventually_ge_atTop 4)).and
    ((ht.const_mul_atTop (by positivity : 0 < scoreRate p/(2*(log 1.165-log 0.4)))).eventually
      (eventually_ge_atTop 11))


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n J H : ℕ} {X : Fin n → Example E} {u v h : E} {r D k : ℝ}

theorem Selected.move (hs : Selected X u v h r b κ D H J) (hk : |κ-k| ≤ 1) :
    Selected X u v h r b k (D+1) H J := by
  intro K
  obtain ⟨t,ht,hh,hr⟩ := hs K
  refine ⟨t,ht,hh,fun i hi hi' => ?_⟩
  obtain ⟨h₁,h₂⟩ := hr i hi hi'
  exact ⟨fun ht => h₁ (by linarith [(abs_le.mp hk).1]),
    fun ht => h₂ (by linarith [(abs_le.mp hk).2])⟩

end
end GaussianComparison.Attention.Shortcut
