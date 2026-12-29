import GaussianComparison.Static.Synchronization
import GaussianComparison.Cascade.Ruelle

/-! Talagrand positivity for the scalar arrays of Papers II and V. -/
open MeasureTheory Matrix Finset GaussianComparison.Static

namespace GaussianComparison.Cascade

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {d : ℕ} {Λ : Fin d → ℕ → ℕ → Ω → ℝ}

private lemma gg_coord (h : ScalarGG P Λ) (j : Fin d) : GGArray P (Λ j) := by
  refine ⟨h.meas j, h.symm j, ?_, ?_⟩
  · intro a b
    have hm : ∀ σ : ℕ → ℕ, Measurable fun ω k i l => Λ k (σ i) (σ l) ω :=
      fun σ => Measurable.of_eval fun k => Measurable.of_eval fun i =>
        Measurable.of_eval fun l => h.meas _ _ _
    have e := congrArg (fun μ : Measure (Fin d → ℕ → ℕ → ℝ) => μ.map (fun x => x j)) (h.exch a b)
    rw [Measure.map_map (measurable_pi_apply j) (hm (Equiv.swap a b)),
      Measure.map_map (measurable_pi_apply j) (show Measurable (fun ω k i l => Λ k i l ω) from hm id)] at e
    exact e
  · rintro s hs φ hφ ⟨C,hC⟩ ψ hψ ⟨D,hD⟩
    exact h.gg s hs (fun w => φ (w j)) (hφ.comp (measurable_pi_apply j)) ⟨C, fun w => hC _⟩
      (fun x => ψ (x j)) (hψ.comp (measurable_pi_apply j)) ⟨D, fun x => hD _⟩

private lemma swap_nonneg {z : ℕ → ℕ → Ω → ℝ} (h : GGArray P z) (a b i l : ℕ)
    (hi : ∀ᵐ ω ∂P, 0 ≤ z i l ω) :
    ∀ᵐ ω ∂P, 0 ≤ z (Equiv.swap a b i) (Equiv.swap a b l) ω := by
  have hm : Measurable fun ω i l => z (Equiv.swap a b i) (Equiv.swap a b l) ω :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => h.meas _ _
  have hs : MeasurableSet {w : ℕ → ℕ → ℝ | ¬ 0 ≤ w i l} :=
    (measurableSet_le (measurable_const (a := (0 : ℝ)))
      (show Measurable fun w : ℕ → ℕ → ℝ => w i l by fun_prop)).compl
  have e := congrArg (fun μ : Measure (ℕ → ℕ → ℝ) => μ {w | ¬ 0 ≤ w i l}) (h.exch a b)
  rw [Measure.map_apply hm hs, Measure.map_apply (measurable_arr h) hs] at e
  rw [ae_iff] at hi ⊢
  exact e.trans hi

-- If all distinct overlaps are below -ε, the quadratic form on the all-ones
-- vector is bounded above by M(c + ε - Mε), negative for large M.
private lemma nonneg_first [IsProbabilityMeasure P] (h : ScalarGG P Λ) (j : Fin d) :
    ∀ᵐ ω ∂P, 0 ≤ Λ j 0 1 ω := by
  obtain ⟨c,hc,hd⟩ := h.diag j
  have bound : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, -ε ≤ Λ j 0 1 ω := by
    intro ε hε
    rw [ae_iff]
    simp only [not_le]
    by_contra hn
    obtain ⟨M,hM⟩ := exists_nat_gt (max 1 ((c + ε) / ε))
    have hM2 : 2 ≤ M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM : (1 : ℝ) < M)
    have hneg := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hM)
    have hp := lem_near_pos (gg_coord h j) (measurableSet_Iio (a := -ε))
      (ENNReal.toReal_pos hn (measure_ne_top _ _)) hM2
    obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero
      (show P (evA (Λ j) (Set.Iio (-ε)) M) ≠ 0 from fun e => by
        simp [measureReal_def, e] at hp)
    have hs := (h.psd j M ω).dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
    simp only [dotProduct, mulVec, of_apply, Pi.star_apply, star_trivial, one_mul, mul_one] at hs
    have hr : ∀ i : Fin M, (∑ l : Fin M, Λ j i l ω) ≤ c + ε - M * ε := by
      intro i
      calc
        _ ≤ ∑ l : Fin M, ((if l = i then c + ε else 0) - ε) := by
          refine sum_le_sum fun l _ => ?_
          by_cases he : l = i
          · subst l; simp [hd]
          · have hl : Λ j i l ω < -ε := hω i l i.isLt l.isLt (fun e => he (Fin.ext e.symm))
            simpa [he] using hl.le
        _ = _ := by simp [sum_sub_distrib]
    have hu := hs.trans (sum_le_sum (s := univ) fun i _ => hr i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < (M : ℝ)) (sub_neg.mpr hneg)).not_ge hu
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => bound (1 / (n + 1)) (by positivity))] with ω hw
  by_contra! hneg
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hneg)
  linarith [hw n]

/-- Joint scalar GG identities imply Talagrand positivity in every coordinate. -/
theorem posFact : PosFact := by
  intro Ω _ P _ d Λ h j i l hil
  have g := gg_coord h j
  let u := Equiv.swap 0 i 1
  have hui : u ≠ i := by
    simpa [Equiv.swap_apply_left] using (Equiv.swap 0 i).injective.ne (one_ne_zero : (1 : ℕ) ≠ 0)
  have hi : ∀ᵐ ω ∂P, 0 ≤ Λ j i u ω := by
    simpa [u] using swap_nonneg g 0 i 0 1 (nonneg_first h j)
  simpa [Equiv.swap_apply_of_ne_of_ne hui.symm hil] using swap_nonneg g u l i u hi

/-- Only synchronization remains to supply Paper V's combined input. -/
theorem syncPos_iff_syncFact : SyncPos ↔ SyncFact :=
  ⟨fun h => h.2, fun h => ⟨posFact, h⟩⟩

/-- Positivity and synchronization, the full array input for Paper V. -/
theorem syncPos : SyncPos := syncPos_iff_syncFact.mpr syncFact

end GaussianComparison.Cascade
