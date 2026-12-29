import GaussianComparison.Attention.ShortcutClippedTrace
import GaussianComparison.Annealed.EfronStein

namespace GaussianComparison.Attention.Shortcut
open Real Module Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M N : E →ₗ[ℝ] E}

open MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E] {n : ℕ}

def expectedCut (v : E) (d r : ℝ) (n k : ℕ) :=
  ∫ X, clippedTrace v d r k X ∂sampleLaw (tokenLaw E) n

theorem clipped_variance (v : E) (d r : ℝ) (n k : ℕ) :
    let μ := sampleLaw (tokenLaw E) n
    let f := fun X => clippedTrace v d r k X - expectedCut v d r n k
    Integrable (fun X => (f X)^2) μ ∧
    (∫ X, (f X)^2 ∂μ) ≤ n*(1.071^k / finrank ℝ E)^2 := by
  intro μ f
  let F := clippedTrace (n := n) v d r k
  let g := fun i X => F (Function.update X i 0)
  have hF : MemLp F 2 μ := MemLp.of_bound (clipped_cont _ _ _ _).measurable.aestronglyMeasurable
    (1.071^k) (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact clipped_range _ _ _ _ _)
  have hg (i : Fin n) : MemLp (g i) 2 μ := by
    have hh : Continuous (g i) := (clipped_cont _ _ _ _).comp (by fun_prop)
    apply MemLp.of_bound hh.measurable.aestronglyMeasurable (1.071^k)
    exact ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact clipped_range _ _ _ _ _
  have he := GaussianComparison.Annealed.ES.efron_stein (tokenLaw E) F g hF hg
    (fun i X t => by simp [g])
  refine ⟨(hF.sub (memLp_const _)).integrable_sq,he.trans ?_⟩
  have hi (i : Fin n) : (∫ X, (F X-g i X)^2 ∂μ) ≤ (1.071^k / finrank ℝ E)^2 := by
    have hh := integral_mono (hF.sub (hg i)).integrable_sq
      (integrable_const (((1.071:ℝ)^k / finrank ℝ E)^2)) (fun X => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (clip_delete v d r k X i) 2)
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  simp


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

theorem window_clipped {ε : ℝ} (he : 0 < ε) (v : ∀ d, F d) (r : ℕ → ℝ)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hN : ∀ᶠ d in atTop, (N d:ℝ) ≤ 5*d) :
    ∀ᶠ x in trainingFilter F N, ∀ k ≤ logWindow x.1,
      |clippedTrace (v x.1) x.1 (r x.1) k x.2 - expectedCut (v x.1) x.1 (r x.1) (N x.1) k| <
        ε*1.001^k := by
  let f := fun d k (X : TrainingPairs (F d) (N d)) =>
    (clippedTrace (v d) d (r d) k X-expectedCut (v d) d (r d) (N d) k)/1.001^k
  suffices ∀ᶠ x in trainingFilter F N, ∀ k ≤ logWindow x.1, |f x.1 k x.2| < ε by
    filter_upwards [this] with x hx k hk
    have hi := hx k hk
    unfold f at hi
    rwa [abs_div,abs_of_pos (show (0:ℝ) < 1.001^k by positivity),div_lt_iff₀ (by positivity)] at hi
  apply window_probable (by norm_num : (0:ℝ) ≤ 5) he
  filter_upwards [hd,hN,eventually_gt_atTop 2] with d hd' hn ht
  intro k
  obtain ⟨hi,hb⟩ := clipped_variance (v d) d (r d) (N d) k
  simp only [f,div_pow]
  constructor
  · exact hi.div_const _
  rw [integral_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hp : 2 < (d:ℝ) := by exact_mod_cast ht
  have hd0 : 0 < (d:ℝ) := by linarith
  rw [hd'] at hb
  apply (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.le)).trans
  apply (mul_le_mul (show (d:ℝ)-2 ≤ d by linarith)
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) (by positivity) hd0.le).trans
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.071)
    (by norm_num : (1.071:ℝ) ≤ 1.07*1.001) k
  rw [mul_pow] at hh
  field_simp
  nlinarith only [pow_le_pow_left₀ (by positivity) hh 2]


theorem log_relative {x y ε : ℝ} (hx : 0 < x) (he : 0 < ε) (hu : ε ≤ 1/2)
    (h : |x-y| ≤ ε*x) : |log x-log y| ≤ 2*ε := by
  have hh := abs_le.mp h
  have hy : 0 < y := by nlinarith
  have h1 := log_le_sub_one_of_pos (div_pos hx hy)
  have h2 := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h1
  rw [log_div hy.ne' hx.ne'] at h2
  have hi : x/y ≤ 1+2*ε := by
    rw [div_le_iff₀ hy]
    have ht : x ≤ 2*y := by nlinarith
    nlinarith
  have hj : y/x ≤ 1+ε := (div_le_iff₀ hx).mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem gaussian_log_trace {ε : ℝ} (he : 0 < ε)
    (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ x in trainingFilter F N,
      let r := 0.01/((N x.1:ℝ)/x.1)
      let M := linearStep (sampleDesign (V x.1) x.1 x.2) r 0
      ∀ k ≤ logWindow x.1,
        |log (tracePower M k)-log (expectedCut (V x.1) x.1 r (N x.1) k)| ≤ ε := by
  let δ := min (ε/2) (1/2)
  have hp : 0 < δ := by unfold δ; positivity
  filter_upwards [window_clipped hp V (fun d => 0.01/((N d:ℝ)/d)) hd (ratio_five hN hu),
    gaussian_margins ha hu hd hv hN he,gaussian_trace_growth ha hu hd hv hN] with x hf hm hg
  obtain ⟨_,h,_,_,_,_,hx,_⟩ := hm
  intro r M k hk
  have ht : 1.012^k ≤ tracePower M k := (hg k).2.1
  have hi := hf k hk
  rw [clip_exact h hx] at hi
  apply le_trans (log_relative (lt_of_lt_of_le (by positivity) ht) hp
    (min_le_right _ _) (hi.le.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.001) (by norm_num : (1.001:ℝ) ≤ 1.012) k).trans ht) hp.le)))
  unfold δ
  linarith [min_le_left (ε/2) (1/2)]

end
end GaussianComparison.Attention.Shortcut
