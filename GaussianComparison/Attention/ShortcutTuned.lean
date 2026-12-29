import GaussianComparison.Attention.ShortcutSimplexMatched
import GaussianComparison.Attention.ShortcutSimplexJacobian

/-! Paper VII, Theorem 7.3. Exact cancellation and a strict cubic gap. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def tunedMix (r : ℝ) := -(1-simplexA^2)*r/(simplexA*(1-r^2))
def tunedCross (r : ℝ) := tunedMix r * simplexA * simplexGain
def tunedSlow (ρ r : ℝ) := slowGain ρ+tunedCross r*r
def tunedFast (ρ r : ℝ) := fastGain ρ-tunedCross r*r

variable {ρ r : ℝ}

theorem tuned_formula (ρ r : ℝ) :
    tunedMix r = -(fastGain ρ-slowGain ρ)*r/(simplexA*simplexGain*(1-r^2)) := by
  have hn : simplexGain ≠ 0 := by linarith [gain_range.1]
  unfold fastGain slowGain tunedMix
  rw [show ρ+simplexGain-(ρ+simplexA^2*simplexGain) = (1-simplexA^2)*simplexGain by ring]
  rw [show -((1-simplexA^2)*simplexGain)*r = (-(1-simplexA^2)*r)*simplexGain by ring,
    show simplexA*simplexGain*(1-r^2) = (simplexA*(1-r^2))*simplexGain by ring,
    mul_div_mul_right _ _ hn]

theorem tuned_interval (hr : 0 < r) (hu : r ≤ 0.05) :
    -0.6*r ≤ tunedMix r ∧ tunedMix r ≤ -0.5*r := by
  have hd : 0 < simplexA*(1-r^2) := by unfold simplexA; nlinarith
  unfold tunedMix
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  unfold simplexA
  have hs := mul_le_mul_of_nonneg_right (show r^2 ≤ 0.05^2 by nlinarith) hr.le
  constructor <;> nlinarith [show 0 ≤ r^3 by positivity]

theorem tuned_cross_bound (hr : 0 < r) (hu : r ≤ 0.05) :
    |tunedCross r| ≤ 0.1*r ∧ tunedCross r < 0 := by
  obtain ⟨hl,hg⟩ := tuned_interval hr hu
  have hh : 0 < simplexGain := by linarith [gain_range.1]
  have hn : tunedMix r < 0 := by linarith
  unfold tunedCross simplexA
  refine ⟨?_,mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by norm_num)) hh⟩
  rw [abs_mul,abs_mul,abs_of_neg hn,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
  nlinarith [mul_le_mul (by linarith : -tunedMix r ≤ 0.6*r) gain_range.2.le hh.le
    (by positivity)]

theorem tuned_eigen_identity (ρ : ℝ) (hu : |r| < 1) :
    fastGain ρ*r+tunedCross r = r*tunedSlow ρ r := by
  have hp : 0 < 1-r^2 := by nlinarith [sq_abs r,abs_nonneg r]
  unfold tunedSlow tunedCross tunedMix fastGain slowGain simplexA
  field_simp
  ring

theorem tuned_derivatives (ρ : ℝ) (hu : |r| < 1) :
    fderiv ℝ (signedPlane ρ (tunedMix r) 1) 0 (r,1) = (r*tunedSlow ρ r,tunedSlow ρ r) ∧
    fderiv ℝ (signedPlane ρ (tunedMix r) 1) 0 (1,-r) = (tunedFast ρ r,-r*tunedFast ρ r) := by
  have he := tuned_eigen_identity ρ hu
  unfold tunedSlow tunedCross fastGain slowGain simplexGain at he
  simp only [signal_derivative,signalBlock,slopeMean,slopeMix,Prod.fst_zero,Prod.snd_zero,
    mul_zero,add_zero,sub_zero,slope_zero,tunedFast,tunedSlow,fastGain,slowGain,tunedCross,
    simplexGain]
  constructor <;> ext <;> first | ring1 | linarith only [he]

theorem SimplexRates.tuned_gap (h : SimplexRates ρ) (hr : 0 < r) (hu : r ≤ 0.05) :
    1.10 < tunedSlow ρ r ∧ tunedSlow ρ r < 1.12 ∧
    1.19 < tunedFast ρ r ∧ tunedFast ρ r < 1.22 ∧
    tunedFast ρ r + 0.1 < tunedSlow ρ r ^ 3 := by
  obtain ⟨hx,hn⟩ := tuned_cross_bound hr hu
  have hm : 0 ≤ -tunedCross r*r := by nlinarith
  have he : -tunedCross r*r ≤ 0.001 := by
    rw [abs_of_neg hn] at hx
    nlinarith
  obtain ⟨ha,hb,_,hd,_⟩ := signed_rates h.low h.high.le
  have hc : 1.10 < tunedSlow ρ r := by
    unfold tunedSlow slowGain simplexA
    linarith [h.low,gain_range.1]
  have hf : tunedFast ρ r < 1.22 := by unfold tunedFast; linarith
  refine ⟨hc,?_,?_,hf,?_⟩
  · unfold tunedSlow; linarith
  · unfold tunedFast; linarith
  · linarith [pow_le_pow_left₀ (by norm_num) hc.le 3]

theorem tuned_limits (ρ : ℝ) :
    Tendsto (tunedSlow ρ) (𝓝 0) (𝓝 (slowGain ρ)) ∧
    Tendsto (tunedFast ρ) (𝓝 0) (𝓝 (fastGain ρ)) := by
  have ha : ContinuousAt tunedMix 0 := by
    unfold tunedMix
    fun_prop (disch := norm_num [simplexA])
  have hc : ContinuousAt (fun r => tunedCross r*r) 0 := by unfold tunedCross; fun_prop
  unfold tunedSlow tunedFast
  simpa using And.intro
    (tendsto_const_nhds (x := slowGain ρ) |>.add hc.tendsto)
    (tendsto_const_nhds (x := fastGain ρ) |>.sub hc.tendsto)

end
end GaussianComparison.Attention.Shortcut
