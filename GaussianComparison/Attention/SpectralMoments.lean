import GaussianComparison.Attention.RotInv

/-! Passage from weak convergence in probability on bounded spectra to
the trace moments in both rotation lemmas of Paper IV. -/
open Matrix MeasureTheory Filter Topology Finset
namespace GaussianComparison.Attention
open GaussianComparison.Limit

private lemma trace_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (ha : A.IsHermitian) (j : ℕ) :
    (A ^ j).trace = ∑ i, ha.eigenvalues i ^ j := by
  conv_lhs => rw [ha.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    diagonal_pow, trace_diagonal]
  simp

/-- Uniform spectral bounds suffice. The limiting law need not be
assumed separately to have bounded support. -/
theorem trace_moments_of_weak {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (PP : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (PP N)]
    (A : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (hs : ∀ N ω, (A N ω).IsHermitian)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {C : ℝ} (hc : 0 ≤ C)
    (hbd : ∀ N ω i, |(hs N ω).eigenvalues i| ≤ C)
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∃ B, ∀ x, |f x| ≤ B) →
      ConvProb PP (fun N ω => (N : ℝ)⁻¹ * ∑ i, f ((hs N ω).eigenvalues i)) (∫ x, f x ∂ρ)) :
    ∀ j : ℕ, ConvProb PP (fun N ω => (N : ℝ)⁻¹ * ((A N ω)^j).trace) (∫ x, x^j ∂ρ) := by
  let p (x : ℝ) := max (-C) (min C x)
  have cp : Continuous p := by unfold p; fun_prop
  have ep (x : ℝ) (hx : |x| ≤ C) : p x = x := by
    rw [abs_le] at hx
    simp [p,min_eq_right hx.2,max_eq_right hx.1]
  let g (x : ℝ) := min 1 |p x - x|
  have cg : Continuous g := by unfold g; fun_prop
  have ng (x : ℝ) : 0 ≤ g x := le_min zero_le_one (abs_nonneg _)
  have bg (x : ℝ) : |g x| ≤ 1 := by rw [abs_of_nonneg (ng x)]; exact min_le_left _ _
  have eg (N) (ω : Ω N) (i) : g ((hs N ω).eigenvalues i) = 0 := by
    simp [g,ep _ (hbd N ω i)]
  have ig : Integrable g ρ := (integrable_const (1 : ℝ)).mono'
    cg.aestronglyMeasurable (Eventually.of_forall fun x => by simpa using bg x)
  have z : (∫ x, g x ∂ρ) = 0 := by
    by_contra hn
    have h := hw g cg ⟨1,bg⟩ (|(∫ x, g x ∂ρ)| / 2) (half_pos (abs_pos.mpr hn))
    have he : |(∫ x, g x ∂ρ)| / 2 < |(∫ x, g x ∂ρ)| := half_lt_self (abs_pos.mpr hn)
    simp only [eg,sum_const_zero,mul_zero,zero_sub,abs_neg,he,Set.ofPred_true,probReal_univ] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  have hp : ∀ᵐ x ∂ρ, p x = x := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg ng ig).mp z] with x hx
    change min 1 |p x - x| = 0 at hx
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      ((min_le_iff.mp hx.le).resolve_left (by norm_num)) (abs_nonneg _)))
  intro j
  have hb (x : ℝ) : |p x| ≤ C := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have h := hw (fun x => p x ^ j) (cp.pow j)
    ⟨C ^ j,fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _⟩
  have hi : (∫ x, p x ^ j ∂ρ) = ∫ x, x ^ j ∂ρ :=
    integral_congr_ae (hp.mono fun x hx => congrArg (fun t => t ^ j) hx)
  simp_rw [fun N ω i => ep _ (hbd N ω i),hi] at h
  simp_rw [fun N ω => trace_pow (hs N ω)]
  exact h
end GaussianComparison.Attention
