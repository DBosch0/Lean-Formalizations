import GaussianComparison.Static.Separated

open Real MeasureTheory Matrix Filter Topology
open scoped MatrixOrder
noncomputable section
namespace GaussianComparison.Static

/-- Uniform constant followed by the supremum of expected auxiliary values.
Only nonempty slices enter the supremum. Each left point witnesses such a slice. -/
theorem offshell_sup {k : ℕ} {α : ℝ} (hα : 0 < α)
    {KL KR : Set (Matrix (Fin k) (Fin k) ℝ)} (hKL : IsCompact KL) (hKR : IsCompact KR)
    (hKLpd : ∀ Q ∈ KL, Q.PosDef) (hKRpd : ∀ Q ∈ KR, Q.PosDef) :
    ∃ C > 0, ∀ {n p : ℕ → ℕ} (_hpos : ∀ j, 0 < n j ∧ 0 < p j) (_hn : Tendsto n atTop atTop)
    (_hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α))
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (_hcL : ∀ j, IsCompact (X := Matrix (Fin (n j)) (Fin k) ℝ) (SL j))
    (_hcR : ∀ j, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ) (SR j))
    (_hL0 : ∀ j, (SL j).Nonempty) (_hR0 : ∀ j, (SR j).Nonempty)
    (_hGL : ∀ j, ∀ L ∈ SL j, cg (n j : ℝ) L L ∈ KL) (_hGR : ∀ j, ∀ R ∈ SR j, cg (p j : ℝ) R R ∈ KR)
    {ϖ : ℝ → ℝ} (_hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (_hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j)),
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop,
      -(C * (δ + ϖ (C * δ))) - ε ≤
        (EV1 (SL j) (SR j) (f j) - sSup {v : ℝ | ∃ Q ∈ KL,
          (sliceL (SL j) Q δ).Nonempty ∧ v = EVaux (SL j) (SR j) (f j) Q δ}) / n j := by
  obtain ⟨C,hC,h⟩ := thm_offshell_aniso hα hKL hKR hKLpd hKRpd
  refine ⟨C,hC,?_⟩
  intro n p hpos hn hnp SL SR hcL hcR hL0 hR0 hGL hGR ϖ hw f hf δ hδ ε hε
  have he := h hpos hn hnp hcL hcR hL0 hR0 hGL hGR hw le_rfl
    (fun j L hl L' hl' R hr R' hr' => by
      simpa [dLRA,dLR] using hf j L hl L' hl' R hr R' hr') δ hδ ε hε
  filter_upwards [he] with j hj
  have hnj : 0 < (n j : ℝ) := by exact_mod_cast (hpos j).1
  rw [le_div_iff₀ hnj, le_sub_comm]
  refine csSup_le ?_ ?_
  · obtain ⟨L,hL⟩ := hL0 j
    refine ⟨_,_,hGL j L hL,⟨L,hL,?_⟩,rfl⟩
    intro w
    simp only [sub_self, zero_mulVec, dotProduct_zero, abs_zero]
    exact mul_nonneg hδ.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
  · rintro _ ⟨Q,hQ,hne,rfl⟩
    exact le_sub_comm.mp ((le_div_iff₀ hnj).mp (hj Q hQ hne))

end GaussianComparison.Static
