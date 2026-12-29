import GaussianComparison.Cascade.SymPathNS

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Cascade

theorem averaged_path {k : ℕ} (ab lam0 : ℝ) (QL QR : KM k)
    {n p a b r : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    {ϖ : ℝ → ℝ} {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (hS : ∀ j, ShellSets (n j) (p j) QL QR (SL j) (SR j) ϖ (f j))
    {Λ : ℝ → KM k} (hΛ : PathLam Λ)
    (hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, (lam0 • (1 : KM k) - Λ t).PosSemidef ∧
      (lam0 • (1 : KM k) + Λ t).PosSemidef)
    {Ah0 Bh : KM k} (hA : Ah0 * Ah0ᵀ = Apath Λ 0) (hB : Bh * Bhᵀ = QR)
    (NL : ∀ j, Fin (a j) → Mat (n j) k) (NR : ∀ j, Fin (b j) → Mat (p j) k)
    (η β lam ε : ℕ → ℝ)
    (had : ∀ᶠ j in atTop, (n j : ℝ) / p j ≤ ab ∧ (p j : ℝ) / n j ≤ ab ∧
      η j ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ β j ∧ 1 ≤ lam j ∧ ε j ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ r j ∧
      MinNet (n j) (SL j) (NL j) (η j) ∧ MinNet (p j) (SR j) (NR j) (η j))
    (herr : ∀ C > 0, LimsupLe (fun j => C * (η j + ϖ (η j) +
      (1 / β j + 1 / lam j) * log (C / η j) + lam j * ε j +
      lam j * ((lam j ^ 2 * ε j * p j) ^ (-(1 / 6) : ℝ) +
        ((r j : ℝ) + 1) ^ (-(1 / 6) : ℝ)))) 0)
    (hav : LimsupLe (fun j => lam j / 2 * ∫ t in (0 : ℝ)..1,
      pairB (r := r j) (mkL (n j) (p j) k) (unifNet (NR j))
        ((Sys.mk (lam j) (unifNet (NR j)) (PhiB (NL j) (f j) (β j))).H (trSt (r j) Λ QR (ε j) t))
        fun _ x y => frob (symPart ((Sys.mk (lam j) (unifNet (NR j)) (PhiB (NL j) (f j) (β j))).ovLL
          (trSt (r j) Λ QR (ε j) t) x y) - Λ (1-t)) (symPart (ovRR x y) - QR)) 0) :
    LimsupLe (fun j => (EV1 (SL j) (SR j) (f j) - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  obtain ⟨C,hC,H⟩ := thm_sympath_nosync ab lam0 QL QR
  intro δ hδ
  filter_upwards [had,herr C hC _ (half_pos hδ),hav _ (half_pos hδ)] with j hj he ha
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hj
  have ht := H _ _ _ _ _ _ (hS j) h1 h2 Λ hΛ hl Ah0 Bh hA hB _ h3 _ h4 _ h5 _ h6 _ h7 _ _ _ _ h8 h9
  linarith only [(abs_le.mp ht).2,he,ha]
end GaussianComparison.Cascade
