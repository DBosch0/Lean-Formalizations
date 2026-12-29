import GaussianComparison.Attention.ShortcutFixedCone
import GaussianComparison.Attention.ShortcutCancel

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ δ B D d : ℝ} {m p : ℕ}

theorem GramWeights.transverse_gap (hw : GramWeights m p B D d δ)
    (hm : (m:ℝ) = d-1) (hd : 18 ≤ d)
    (hn : (Fintype.card (PairSlots m p):ℝ) ≤ 4*d) (hδ : |δ| ≤ 1/2) (ρ g : ℝ) :
    ρ ≤ transverseSlope m ρ δ g B D 0 ∧ transverseSlope m ρ δ g B D 0 < slowGain ρ := by
  have ht : 0 < (m:ℝ)-1 := by linarith
  have hc : (Fintype.card (PairSlots m p):ℝ)*d/(32*m)*2 ≤ ((m:ℝ)-1)/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < (32:ℝ)*m),hm]
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ d by linarith)]
  have he (x y : ℝ) (hy : y ≤ 2)
      (hx : x^2 = (Fintype.card (PairSlots m p):ℝ)*d/(32*m)*y-simplexA^2) :
      x^2/(m-1:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ ht,hx,one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv]
    exact (sub_le_self _ (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hy (by have := hw.dimension; positivity)).trans hc)
  obtain ⟨hl,hu⟩ := abs_le.mp hδ
  have ha := he B (1+δ) (by linarith) hw.plus
  have hb := he D (1-δ) (by linarith) hw.minus
  have hg : 0 < simplexT-1/2 := gain_range.1.trans' (by norm_num)
  have hp := mul_pos (show 0 < (1+δ)/2 by linarith) hg
  have hq := mul_pos (show 0 < (1-δ)/2 by linarith) hg
  simp only [transverseSlope,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,sub_zero,slope_zero,
    slowGain,simplexA,simplexGain]
  constructor
  · linarith [mul_nonneg hp.le (div_nonneg (sq_nonneg B) ht.le),
      mul_nonneg hq.le (div_nonneg (sq_nonneg D) ht.le)]
  · linarith [mul_le_mul_of_nonneg_left ha hp.le,mul_le_mul_of_nonneg_left hb hq.le]

theorem positive_tuning (hd : 0 < δ) (hu : δ ≤ 0.025) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 0.05 ∧ tunedMix (-r) = δ := by
  have hc : ContinuousOn tunedMix (Icc 0 0.05) := by
    intro x hx
    have hn : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    unfold tunedMix
    fun_prop (disch := unfold simplexA; positivity)
  have ht := (tuned_interval (by norm_num : (0:ℝ) < 0.05) le_rfl).2
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 0.05) hc
    (show -δ ∈ Icc (tunedMix 0.05) (tunedMix 0) from
      ⟨by linarith,by simp [tunedMix,hd.le]⟩)
  refine ⟨r,lt_of_le_of_ne hr.1 ?_,hr.2,?_⟩
  · intro h
    subst r
    simp [tunedMix,hd.ne'] at he
  · rw [show tunedMix (-r) = -tunedMix r by unfold tunedMix; rw [neg_sq]; ring,he,neg_neg]


theorem SimplexRates.fixed_spectrum (h : SimplexRates ρ) (hd : 0 < δ) (hu : δ ≤ 0.025) :
    ∃ r L N : ℝ, 0 < r ∧ r ≤ 0.05 ∧ 1.10 < N ∧ N < 1.12 ∧ 1.19 < L ∧ L < 1.22 ∧
      fderiv ℝ (signedPlane ρ δ 1) 0 (1,r) = (L,r*L) ∧
      fderiv ℝ (signedPlane ρ δ 1) 0 (-r,1) = (-r*N,N) ∧
      ∀ k : ℕ, 0 < ρ^k+r*slowGain ρ^k := by
  obtain ⟨r,hr,hb,he⟩ := positive_tuning hd hu
  obtain ⟨ha,hc,hf,hg,_⟩ := h.tuned_gap hr hb
  have hs := tuned_derivatives ρ (show |(-r)| < 1 by rw [abs_neg,abs_of_pos hr]; linarith)
  have ht : tunedCross (-r) = -tunedCross r := by
    unfold tunedCross tunedMix
    rw [neg_sq]
    ring
  have hn : tunedSlow ρ (-r) = tunedSlow ρ r := by unfold tunedSlow; rw [ht,neg_mul_neg]
  have hl : tunedFast ρ (-r) = tunedFast ρ r := by unfold tunedFast; rw [ht,neg_mul_neg]
  rw [he,hn,hl,neg_neg] at hs
  refine ⟨r,_,_,hr,hb,ha,hc,hf,hg,hs.2,hs.1,?_⟩
  intro k
  have hp : 0 < ρ := by linarith [h.low]
  have hy := h.slow_pos
  positivity

theorem fixed_off_spectrum (ρ δ : ℝ) (w : Plane) :
    fderiv ℝ (signedPlane ρ δ 0) 0 w = (ρ*w.1,slowGain ρ*w.2) := by
  simp only [signal_derivative,signalBlock,slopeMean,slopeMix,Prod.fst_zero,Prod.snd_zero,
    mul_zero,add_zero,sub_zero,slope_zero,slowGain,simplexGain]
  ext <;> ring

end
end GaussianComparison.Attention.Shortcut
