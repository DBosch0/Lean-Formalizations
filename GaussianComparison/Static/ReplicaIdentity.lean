import GaussianComparison.Static.RandomBounds

/-! The two-level identities at interior times and as one-sided derivatives. -/
open Finset Matrix MeasureTheory Real
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option maxHeartbeats 350000
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nonempty IR] {N : ℕ}
local notation "γ" => gaussPi (N + 1)
variable {A B : Matrix (IL × IR) (Fin (N+1)) ℝ}
  {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ] (hf : Integrable id μ)
  {β m : ℝ} (hb : 0 < β) (hm : m ≠ 0)

include hf hb hm

/-- The exact three-term formula for arbitrary finite product sets. -/
theorem random_replica_identity (hAB : A * Bᵀ = 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let D := fun x y => (A*Aᵀ-B*Bᵀ) x y
    HasDerivWithinAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (β/2 * ∫ f, ∫ g, (avgDiag β m (Ht A B f t g) D -
        (1+m)*avgSame β m (Ht A B f t g) D + m*avgPair β m (Ht A B f t g) D) ∂γ ∂μ)
      (Set.Icc 0 1) t := by
  intro D
  have hd := random_interp_closed (A := A) (B := B) hf hb hm hAB t ht
  refine hd.congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  dsimp only
  have hi (x y) : Integrable (fun g => D x y * dw β m (Ht A B f t g) x y) γ :=
    (integrable_dw A B f x y t).const_mul _
  have e (g) : β/2 * (avgDiag β m (Ht A B f t g) D -
      (1+m)*avgSame β m (Ht A B f t g) D + m*avgPair β m (Ht A B f t g) D) =
      1/2 * ∑ x, ∑ y, D x y * dw β m (Ht A B f t g) x y := by
    rw [collect]; ring
  rw [← integral_const_mul]
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  simp_rw [integral_const_mul]
  rfl

theorem random_pair_deriv (hAB : A * Bᵀ = 0) {n c : ℝ} (W : IL × IR → IL × IR → ℝ)
    (hD : ∀ x y, (A*Aᵀ-B*Bᵀ) x y = n * W x y - c)
    (hW : ∀ x y, x.2 = y.2 → W x y = 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (β*n*m/2 * meanPair μ A B β m W t) (Set.Icc 0 1) t := by
  have hd := random_interp_closed (A := A) (B := B) hf hb hm hAB t ht
  refine hd.congr_deriv ?_
  unfold meanPair landscapePair
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  dsimp only
  have hi (x y) : Integrable (fun g => (n*W x y-c) * dw β m (Ht A B f t g) x y) γ :=
    (integrable_dw A B f x y t).const_mul _
  rw [← integral_const_mul]
  simp_rw [← collect_shell β m _ n c W hW]
  rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  simp_rw [integral_const_mul,hD]

variable {k ι κ : Type} [Fintype k] [Fintype ι] [Fintype κ]

theorem random_shell_deriv {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0)
    {QL QR : Matrix k k ℝ} {L : IL → Matrix ι k ℝ} {R : IR → Matrix κ k ℝ}
    (hR : ∀ i, OnShell p QR (R i)) (h : GaussRep A B n p QL QR L R)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (β*n*m/2 * meanPair μ A B β m (Pi2 n p QL QR L R) t) (Set.Icc 0 1) t :=
  random_pair_deriv (μ := μ) (β := β) (m := m) (A := A) (B := B) hf hb hm h.indep _ (shell_D hn hp h) (Pi2_shared hp hR) ht

theorem random_offshell_deriv {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0)
    {Mf : Matrix ι k ℝ → Matrix k k ℝ} {Nf : Matrix κ k ℝ → Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hN : ∀ i, Nf (Rc i) * (Nf (Rc i))ᵀ = cg p (Rc i) (Rc i))
    (h : GaussRepOff (A := A) (B := B) n p Mf Nf Lc Rc)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => ∫ f, ∫ g, Fnest β m (Ht A B f s g) ∂γ ∂μ)
      (β*n*m/2 * meanPair μ A B β m (bracketOff n p Mf Nf Lc Rc) t) (Set.Icc 0 1) t := by
  refine random_pair_deriv (μ := μ) (β := β) (m := m) (A := A) (B := B) hf hb hm h.indep (n := n) (c := 0) (bracketOff n p Mf Nf Lc Rc) (fun x y => ?_) (fun x y hxy => ?_) ht
  · rw [sub_zero, Matrix.sub_apply, h.covZ, h.covPsi, bracketOff, ← offshell_D_eq]
    simp only [cg, frob_smul_left, frob_smul_right]
    rw [frob_comm (Mf (Lc x.1) * (Mf (Lc y.1))ᵀ) ((Rc x.2)ᵀ * Rc y.2),
      frob_comm (Nf (Rc x.2) * (Nf (Rc y.2))ᵀ) ((Lc x.1)ᵀ * Lc y.1)]
    field_simp
  · rw [bracketOff, hxy, hN, sub_self]
    simp [frob]

end GaussianComparison.Static
