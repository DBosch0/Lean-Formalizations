import GaussianComparison.AMP.Factor
import GaussianComparison.AMP.ExploreBoth
import GaussianComparison.Attention.ExploreLim
import GaussianComparison.Limit.PairAngle

/-! Deterministic limits of the two triangular explorations, in coordinates
normalized by the square root of the number of columns. -/
open Matrix Finset Filter Topology Real
open GaussianComparison.Limit GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP

variable {K : ℕ} {ι κ : Type}

def act (L : Sq K) (f : Fin K → ι → ℝ) (i : Fin K) := ∑ j, L i j • f j

lemma act_mul (L M : Sq K) (f : Fin K → ι → ℝ) :
    act (L*M) f = act L (act M f) := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [sum_comm]

lemma act_one (f : Fin K → ι → ℝ) : act 1 f = f := by
  funext i; simp [act, Matrix.one_apply, ite_smul]

lemma act_cancel {C : Sq K} (T : Factor C) (f : Fin K → ι → ℝ) :
    act T.L (act T.L⁻¹ f) = f := by
  rw [← act_mul, Matrix.mul_nonsing_inv _ T.unit, act_one]

section Limits
variable {X : Type} {l : Filter X} {I J : X → Type} [∀ x, Fintype (I x)] [∀ x, Fintype (J x)]

def Near (l : Filter X) (v w : ∀ x, I x → ℝ) := Z0 l (fun x => v x - w x)

lemma Near.refl (v : ∀ x, I x → ℝ) : Near l v v := by
  simp only [Near, sub_self]; exact Z0.zero

lemma Near.symm {v w : ∀ x, I x → ℝ} (h : Near l v w) : Near l w v := by
  unfold Near Z0 at *
  refine h.congr fun x => ?_
  dsimp only
  rw [← neg_sub (v x) (w x), neg_dotProduct, dotProduct_neg, neg_neg]

lemma Near.trans {u v w : ∀ x, I x → ℝ} (h : Near l u v) (g : Near l v w) : Near l u w := by
  unfold Near at *
  simpa only [sub_add_sub_cancel] using h.add g

lemma Near.add {u v w z : ∀ x, I x → ℝ} (h : Near l u v) (g : Near l w z) :
    Near l (fun x => u x + w x) (fun x => v x + z x) := by
  unfold Near at *
  simpa only [add_sub_add_comm] using h.add g

lemma Near.sub {u v w z : ∀ x, I x → ℝ} (h : Near l u v) (g : Near l w z) :
    Near l (fun x => u x - w x) (fun x => v x - z x) := by
  have hh := Z0.add h g.symm
  unfold Near
  convert hh using 1
  funext x i; simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma Near.smul {v w : ∀ x, I x → ℝ} (h : Near l v w) (a : ℝ) :
    Near l (fun x => a • v x) (fun x => a • w x) := by
  unfold Near at *
  simpa only [smul_sub] using h.smul (tendsto_const_nhds (x := a))

lemma Near.sum {β : Type} (s : Finset β) {v w : β → ∀ x, I x → ℝ}
    (h : ∀ i ∈ s, Near l (v i) (w i)) :
    Near l (fun x => ∑ i ∈ s, v i x) (fun x => ∑ i ∈ s, w i x) := by
  unfold Near
  simp_rw [← sum_sub_distrib]
  exact Z0.sum _ h

def Gram (l : Filter X) (f : ∀ x, Fin K → I x → ℝ) (g : ∀ x, Fin K → I x → ℝ) (C : Sq K) :=
  ∀ i j, Tendsto (fun x => f x i ⬝ᵥ g x j) l (𝓝 (C i j))

variable {f g : ∀ x, Fin K → I x → ℝ} {C : Sq K}

lemma Gram.left (h : Gram l f g C) (L : Sq K) :
    Gram l (fun x => act L (f x)) g (L*C) := by
  intro i j
  simp only [act, sum_dotProduct, smul_dotProduct, smul_eq_mul, Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ => (h k j).const_mul _

lemma Gram.flip (h : Gram l f g C) : Gram l g f Cᵀ := by
  intro i j; simp_rw [dotProduct_comm (g _ i)]; exact h j i

lemma Gram.right (h : Gram l f g C) (L : Sq K) :
    Gram l f (fun x => act L (g x)) (C*Lᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.flip.left L).flip

lemma Gram.white (h : Gram l f f C) (T : Factor C) :
    Gram l (fun x => act T.L⁻¹ (f x)) (fun x => act T.L⁻¹ (f x)) 1 := by
  simpa only [T.whiten] using (h.left T.L⁻¹).right T.L⁻¹

lemma Gram.gs_close (h : Gram l f f 1) (j : Fin K) :
    Near l (fun x => gs (f x) j) (fun x => f x j) ∧
      ∀ᶠ x in l, gs (f x) j ⬝ᵥ gs (f x) j = 1 := by
  have hgs := gs_tendsto f (e := fun _ => 1) (fun _ => Or.inr rfl)
    (fun _ he => absurd he one_ne_zero) (fun i j => by simpa [Matrix.one_apply] using h i j) j.val j rfl
  refine ⟨hgs.1, ?_⟩
  filter_upwards [hgs.2.eventually (lt_mem_nhds one_pos)] with x hx
  exact (gs_self (f x) j).resolve_right fun he => by rw [he, dotProduct_zero] at hx; exact lt_irrefl _ hx

def BoundedOp (l : Filter X) (M : ∀ x, Matrix (J x) (I x) ℝ) :=
  ∃ D : ℝ, ∀ᶠ x in l, ∀ v, (M x *ᵥ v) ⬝ᵥ (M x *ᵥ v) ≤ D * (v ⬝ᵥ v)

lemma BoundedOp.transpose {M : ∀ x, Matrix (J x) (I x) ℝ} (h : BoundedOp l M) :
    BoundedOp l (fun x => (M x)ᵀ) := by
  obtain ⟨D,hD⟩ := h
  refine ⟨max D 0, ?_⟩
  filter_upwards [hD] with x hx v
  let w := (M x)ᵀ *ᵥ v
  have h1 := (dot_sq_le v (M x *ᵥ w)).trans (mul_le_mul_of_nonneg_left (hx w) (dot_self_nonneg v))
  rw [← dotProduct_transpose_mulVec] at h1
  by_cases e : w = 0
  · change w ⬝ᵥ w ≤ _
    rw [e, zero_dotProduct]; exact mul_nonneg (le_max_right _ _) (dot_self_nonneg _)
  have hw : 0 < w ⬝ᵥ w := lt_of_le_of_ne (dot_self_nonneg _) (fun he => e (dot_self_zero he.symm))
  refine le_trans (b := D * (v ⬝ᵥ v)) (le_of_mul_le_mul_right ?_ hw)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (dot_self_nonneg _))
  change (w ⬝ᵥ w)^2 ≤ _ at h1
  rw [pow_two] at h1
  exact h1.trans_eq (by ring)

lemma Near.mul {M : ∀ x, Matrix (J x) (I x) ℝ} (hm : BoundedOp l M)
    {v w : ∀ x, I x → ℝ} (h : Near l v w) :
    Near l (fun x => M x *ᵥ v x) (fun x => M x *ᵥ w x) := by
  obtain ⟨D,hD⟩ := hm
  have hv := (show Tendsto _ _ _ from (show Z0 l (fun x => v x - w x) from h)).const_mul D
  rw [mul_zero] at hv
  unfold Near Z0
  simp_rw [← mulVec_sub]
  exact squeeze_zero' (Eventually.of_forall fun _ => dot_self_nonneg _) (hD.mono fun _ hx => hx _) hv

end Limits
end GaussianComparison.AMP
