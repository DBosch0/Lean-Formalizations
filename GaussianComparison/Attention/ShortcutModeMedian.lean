import GaussianComparison.Attention.ShortcutFlatDesign
import GaussianComparison.Attention.ShortcutMedian

namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n d : ℕ} {X : TrainingPairs E n} {r B l q : ℝ} {u v e : E}

theorem design_symmetric (v u : E) (d r : ℝ) (X : TrainingPairs E n) :
    (linearStep (sampleDesign v d X) r u).toLinearMap.IsSymmetric := by
  rw [← (update_deriv _ _ _).fderiv]
  exact update_symmetric _ _ _

variable [FiniteDimensional ℝ E]

def topStep (v u : E) (d r : ℝ) (X : TrainingPairs E n) :=
  if hd : 0 < finrank ℝ E then
    (design_symmetric v u d r X).eigenvalues rfl ⟨0,hd⟩ else 0

theorem topStep_cont (v u : E) (d r : ℝ) : Continuous (topStep (n := n) v u d r) := by
  unfold topStep
  split
  · exact ordered_continuous (design_symmetric v u d r) (design_step_cont v d r u) _
  · exact continuous_const

theorem Leading.topStep_eq {a : ℝ} (h : Leading (linearStep (sampleDesign v a X) r u) l q e) :
    topStep v u a r X = l := by
  have he : e ≠ 0 := norm_ne_zero_iff.mp (h.unit ▸ one_ne_zero : ‖e‖ ≠ 0)
  have : Nontrivial E := ⟨e,0,he⟩
  have hd := finrank_pos (R := ℝ) (M := E)
  let j : Fin (finrank ℝ E) := ⟨0,hd⟩
  let hs := design_symmetric v u a r X
  let b := hs.eigenvectorBasis rfl
  rw [topStep,dite_eq_left hd]
  apply le_antisymm
  · have hi := h.bound (b j)
    have hh : linearStep (sampleDesign v a X) r u (b j) = hs.eigenvalues rfl j • b j :=
      hs.apply_eigenvectorBasis rfl j
    rw [hh,norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one,mul_one] at hi
    exact (le_abs_self _).trans hi
  · have hi := eigen_rayleigh hs e
    have hh : ∑ i, hs.eigenvalues rfl i * ⟪b i,e⟫_ℝ^2 ≤ hs.eigenvalues rfl j * ‖e‖^2 := by
      rw [energy_basis b,Finset.mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (hs.eigenvalues_antitone rfl (show j ≤ i from Nat.zero_le _)) (sq_nonneg _)
    rw [← hi,ContinuousLinearMap.coe_coe,h.eigen,real_inner_smul_left,
      real_inner_self_eq_norm_sq,h.unit,one_pow,mul_one,mul_one] at hh
    exact hh

theorem variationSlope_pos (B : ℝ) (hn : 0 < n) : 0 < variationSlope B n := by
  unfold variationSlope changeFactor momentFactor
  positivity

variable [MeasurableSpace E] [BorelSpace E]

def modeMedian (v u : E) (d r : ℝ) (n : ℕ) :=
  middleValue (sampleLaw (tokenLaw E) n) (topStep v u d r)

def irregular (v u : E) (d r B : ℝ) (n : ℕ) :=
  {X : TrainingPairs E n | ¬RegularMode v u d r B X (topStep v u d r X)}

theorem topStep_tail (b : OrthonormalBasis (Fin d) ℝ E) (hd : 1 ≤ d) (hn : 0 < n)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1)
    (hi : (sampleLaw (tokenLaw E) n).real (irregular v u d r B n) ≤ 1/4)
    {z : ℝ} (hz : 0 ≤ z) :
    (sampleLaw (tokenLaw E) n).real {X | (z+4)*variationSlope B n ≤
      |topStep v u d r X-modeMedian v u d r n|} ≤
    (sampleLaw (tokenLaw E) n).real (irregular v u d r B n) + 2*exp (-z^2/2) := by
  have hf := (topStep_cont (n := n) v u d r).measurable
  obtain ⟨c,hc⟩ := design_concentration b hf
    {X | RegularMode v u d r B X (topStep v u d r X)} (variationSlope_pos B hn)
    (fun _ hx _ hy => RegularMode.lip hx hy hn (by exact_mod_cast hd) hu hv)
  exact median_tail _ hf hi hc hz

end
end GaussianComparison.Attention.Shortcut
