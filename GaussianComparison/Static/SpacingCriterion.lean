import GaussianComparison.Static.RandomCrossing

/-! The order-statistic spacing and the unconditional density at zero. -/
open Finset MeasureTheory Real Matrix Filter Topology
open GaussianComparison.Gauss
namespace GaussianComparison.Static
noncomputable section
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nontrivial IR] {N : ℕ}
local notation "γ" => gaussPi (N + 1)

omit [DecidableEq IL] in
/-- The second order statistic is the largest leave-one-out minimum, even at ties. -/
theorem continuous_spacing : Continuous (fun H : IL × IR → ℝ => spacing H) := by
  have hn (r : IR) : (univ.erase r).Nonempty := by
    obtain ⟨s,h⟩ := exists_ne r
    exact ⟨s,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  let g (H : IL × IR → ℝ) (r : IR) := (univ.erase r).inf' (hn r) (phiIn H)
  have he (H : IL × IR → ℝ) : spacing H =
      univ.sup' univ_nonempty (g H) - univ.inf' univ_nonempty (phiIn H) := by
    have h1 := Classical.choose_spec (exists_min_image univ (phiIn H) univ_nonempty)
    have h2 := Classical.choose_spec (exists_min_image (univ.erase (R1star H)) (phiIn H) (hn _))
    change R2star H ∈ _ ∧ ∀ s ∈ _, phiIn H (R2star H) ≤ phiIn H s at h2
    have hbest : ∀ s, phiIn H (R1star H) ≤ phiIn H s := fun s => h1.2 s (mem_univ s)
    have hmin : phiIn H (R1star H) = univ.inf' univ_nonempty (phiIn H) :=
      le_antisymm (le_inf' _ _ fun s _ => hbest s) (inf'_le _ (mem_univ _))
    have hsecond : phiIn H (R2star H) = univ.sup' univ_nonempty (g H) := by
      refine le_antisymm ((show phiIn H (R2star H) ≤ g H (R1star H) from
        le_inf' _ _ h2.2).trans (le_sup' _ (mem_univ _))) (sup'_le _ _ fun r _ => ?_)
      by_cases hr : R1star H = r
      · subst r; exact inf'_le _ h2.1
      · exact (inf'_le _ (mem_erase.mpr ⟨hr,mem_univ _⟩)).trans (hbest _)
    exact congrArg₂ (· - ·) hsecond hmin
  simp_rw [he]
  have hc (r : IR) : Continuous (fun H : IL × IR → ℝ => phiIn H r) :=
    Continuous.finset_sup'_apply univ_nonempty fun l _ => continuous_apply (l,r)
  exact (Continuous.finset_sup'_apply univ_nonempty fun r _ =>
    Continuous.finset_inf'_apply (hn r) fun s _ => hc s).sub
      (Continuous.finset_inf'_apply univ_nonempty fun s _ => hc s)

variable {A B : Matrix (IL × IR) (Fin (N+1)) ℝ}

theorem spacing_probability_ratio (A B : Matrix (IL × IR) (Fin (N+1)) ℝ)
    (f : IL × IR → ℝ) (t h : ℝ) :
    tieRatio f (fun _ _ => 1) A B t h =
      h⁻¹ * (γ {g | spacing (Ht A B f t g) < h}).toReal := by
  have hc : Continuous (Ht A B f t) := by
    simp_rw [show Ht A B f t = fun g => (√t • A + √(1-t) • B) *ᵥ g + f from funext (Ht_eq A B f t)]
    exact (contMV _).add continuous_const
  have hm : MeasurableSet {g | spacing (Ht A B f t g) < h} := measurableSet_lt (continuous_spacing.comp hc).measurable measurable_const
  unfold tieRatio
  simp only [one_mul]
  have hi : (fun g => (Set.Iio h).indicator (fun _ => (1:ℝ)) (spacing (Ht A B f t g))) =
      {g | spacing (Ht A B f t g) < h}.indicator (1 : (Fin (N+1) → ℝ) → ℝ) := by
    funext g
    simp [Set.indicator]
  rw [hi, integral_indicator_one hm]
  rfl

/-- The averaged crossing density is the right derivative of the small-gap probability. -/
theorem random_spacing_density_limit {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ]
    (hnd : NonDegen A B) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun h => h⁻¹ * ∫ f, (γ {g | spacing (Ht A B f t g) < h}).toReal ∂μ)
      (𝓝[>] 0) (𝓝 (∫ f, crossingJ (fun _ _ => 1) A B f t ∂μ)) := by
  refine (random_tie_limit (μ := μ) (fun _ _ => 1) hnd ht).congr fun h => ?_
  simp_rw [spacing_probability_ratio, integral_const_mul]

theorem spacing_criterion {k ι κ : Type*} [Fintype k] [Fintype ι] [Fintype κ]
    (f : IL × IR → ℝ) {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ} (hL : ∀ L, OnShell n QL (Lc L))
    (hR : ∀ R, OnShell p QR (Rc R)) (h : GaussRep A B n p QL QR Lc Rc) (hnd : NonDegen A B)
    {Pbar : ℝ} (hP : ∀ x y, |Pi2 n p QL QR Lc Rc x y| ≤ Pbar) :
    |(∫ g, Vmm (A *ᵥ g + f) ∂γ) / n - (∫ g, Vmm (B *ᵥ g + f) ∂γ) / n| ≤
      Pbar / 2 * ∫ t in Set.Ioo (0 : ℝ) 1, crossingJ (fun _ _ => 1) A B f t := by
  apply cor_spacing f hn hp hL hR h hnd hP
  · intro t ht
    exact (tendsto_tieRatio (fun _ _ => 1) A B f ht.1.le ht.2.le (hnd t ht)).congr (spacing_probability_ratio A B f t)
  · simpa only [integral_dirac] using spacing_density_integrable (μ := Measure.dirac f) hnd h.indep

/-- Sequence form of the spacing criterion, allowing the covariance bound and
the integrated right density to vary with the instance. -/
theorem spacing_vanishing {gap bound density : ℕ → ℝ}
    (h : ∀ i, |gap i| ≤ bound i / 2 * density i)
    (ht : Tendsto (fun i => bound i * density i) atTop (𝓝 0)) :
    Tendsto gap atTop (𝓝 0) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero, Real.norm_eq_abs]
  have hl : Tendsto (fun i => bound i / 2 * density i) atTop (𝓝 0) := by
    simpa only [div_mul_eq_mul_div, zero_div] using ht.div_const 2
  exact squeeze_zero (fun i => abs_nonneg _) h hl

end
end GaussianComparison.Static
