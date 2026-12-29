import GaussianComparison.AMP.Field
import GaussianComparison.AMP.ExploreBoth

/-! Simultaneous projections for a rectangular matrix and its transpose. -/
open Matrix Finset Filter Topology
open GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP
variable {K : ℕ} {X : Type} {l : Filter X} {I J : X → Type}
  [∀ x, Fintype (I x)] [∀ x, Fintype (J x)]

def scaled {ι κ : Type} (s : ℝ) (A : ι × κ → ℝ) := s • (mat A)ᵀ

private lemma forward {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (A : ι × κ → ℝ)
    (w : ι → ℝ) (v : κ → ℝ) :
    (scaled s A *ᵥ w) ⬝ᵥ v = s * bil A w v := by
  rw [scaled, smul_mulVec, smul_dotProduct, dotProduct_comm, dotProduct_transpose_mulVec]
  rfl

private lemma backward {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (A : ι × κ → ℝ)
    (w : ι → ℝ) (v : κ → ℝ) :
    ((scaled s A)ᵀ *ᵥ v) ⬝ᵥ w = s * bil A w v := by
  rw [scaled, transpose_smul, transpose_transpose, smul_mulVec, smul_dotProduct, dotProduct_comm]
  rfl

theorem both_fields {f g : ∀ x, Fin K → I x → ℝ} {u h : ∀ x, Fin K → J x → ℝ}
    {s : X → ℝ} {A : ∀ x, I x × J x → ℝ}
    (hop : BoundedOp l (fun x => scaled (s x) (A x)))
    {C D E F : Sq K} (T : Factor C) (U : Factor D)
    (hf : Gram l f f C) (hu : Gram l u u D)
    (hg : Gram l (fun x => s x • g x) (fun x => s x • g x) E)
    (hh : Gram l (fun x => s x • h x) (fun x => s x • h x) F)
    (B R : Sq K) (hB : Gram l f (fun x => s x • g x) (B*U.L))
    (hR : Gram l u (fun x => s x • h x) (R*T.L))
    (hb : ∀ j i, j ≤ i → B j i = 0) (hr : ∀ j i, j < i → R j i = 0)
    (he : ∀ x j, Explored (A x) (gs (act T.L⁻¹ (f x))) (g x)
      (gs (act U.L⁻¹ (u x))) (h x) j) :
    (∀ j, Near l (fun x => scaled (s x) (A x) *ᵥ f x j)
      (fun x => act T.L (s x • h x) j + act B (u x) j)) ∧
    (∀ j, Near l (fun x => (scaled (s x) (A x))ᵀ *ᵥ u x j)
      (fun x => act U.L (s x • g x) j + act R (f x) j)) := by
  constructor
  · refine field hop T U hf hu hg hh B R hB hR (fun j i => i < j)
      (by intros; omega) (fun j i e => hb j i (le_of_not_gt e)) (fun j i e => hr i j e) ?_ ?_
    · intro x j y hy
      dsimp only
      rw [forward, (he x j).1 y hy, Pi.smul_apply, smul_dotProduct, smul_eq_mul]; ring
    · intro x j i hij
      dsimp only
      rw [forward, (he x i).2 _ (fun k hk => gs_orth _ (hk.trans_lt hij).ne'), Pi.smul_apply,
        dotProduct_smul, smul_eq_mul]; ring
  · refine field hop.transpose U T hu hf hh hg R B hR hB (fun j i => i ≤ j)
      (by intros; omega) (fun j i e => hr j i (lt_of_not_ge e)) (fun j i e => hb i j e) ?_ ?_
    · intro x j y hy
      dsimp only
      rw [backward, (he x j).2 _ (fun i hi => (dotProduct_comm _ _).trans (hy i hi)),
        Pi.smul_apply, smul_dotProduct, smul_eq_mul, dotProduct_comm (g x j) y]; ring
    · intro x j i hij
      dsimp only
      rw [backward, (he x i).1 _ (fun k hk => gs_orth _ (hk.trans_le hij).ne),
        Pi.smul_apply, dotProduct_smul, smul_eq_mul, dotProduct_comm (h x i)]; ring

end GaussianComparison.AMP
