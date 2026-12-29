import GaussianComparison.AMP.RowGram

/-! Stability of the finite AMP iteration in normalized Euclidean norm. -/
open Matrix Finset Filter Topology
open scoped NNReal
open GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP
variable {K d : ℕ} {X : Type} {l : Filter X} {I J : X → Type}
  [∀ x, Fintype (I x)] [∀ x, Fintype (J x)] {s : X → ℝ}

lemma Near.lip {v w : ∀ x, I x → Vec d}
    (h : ∀ i, Near l (fun x => s x • fun a => v x a i) (fun x => s x • fun a => w x a i))
    {F : Vec d → ℝ} {c : ℝ≥0} (hf : LipschitzWith c F) :
    Near l (fun x => s x • fun a => F (v x a)) (fun x => s x • fun a => F (w x a)) := by
  let e := fun (i : Fin d) (x : X) =>
    (s x • fun a => v x a i) - (s x • fun a => w x a i)
  have he : Tendsto (fun x => (c : ℝ)^2 * ∑ i, e i x ⬝ᵥ e i x) l (𝓝 0) := by
    simpa using (tendsto_finsetSum univ (f := fun i x => e i x ⬝ᵥ e i x)
      (a := fun _ => (0 : ℝ)) (fun i _ => h i)).const_mul ((c : ℝ)^2)
  refine squeeze_zero (fun x => dot_self_nonneg _) (fun x => ?_) he
  simp only [dotProduct, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← pow_two]
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h1 := hf.dist_le_mul (v x a) (w x a)
  rw [Real.dist_eq, dist_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (Cascade.AmpSE.norm_sq_le_sum _) (sq_nonneg _))
  simp only [Pi.sub_apply] at h3
  simp only [mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm ((c : ℝ)^2)]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

def msgs {ι : Type} (s : ℝ) (F : Rule) (v : Fin d → ι → ℝ) (j : Fin K) : ι → ℝ :=
  s • fun a => F j (Cascade.rs j (fun i => v i a))

lemma near_msg {v w : ∀ x, Fin d → I x → ℝ} {j : Fin K} (hj : j.val < d)
    (h : ∀ i : Fin d, i.val ≤ j.val → Near l (fun x => s x • v x i) (fun x => s x • w x i))
    {F : Rule} (hf : ∀ i, ∃ c, LipschitzWith c (F i)) :
    Near l (fun x => msgs (s x) F (v x) j) (fun x => msgs (s x) F (w x) j) := by
  refine Near.lip (v := fun x a => Cascade.rs j (fun i => v x i a))
    (w := fun x a => Cascade.rs j (fun i => w x i a)) (s := s) ?_ (hf j).choose_spec
  intro i
  simp only [Cascade.rs, dite_eq_left (show i.val < d by omega)]
  exact h ⟨_, by omega⟩ (Nat.le_of_lt_succ i.isLt)

lemma near_act {v w : ∀ x, Fin K → I x → ℝ} {M : Sq K} {j : Fin K}
    (h : ∀ i, M j i ≠ 0 → Near l (fun x => v x i) (fun x => w x i)) :
    Near l (fun x => act M (v x) j) (fun x => act M (w x) j) := by
  refine Near.sum univ (v := fun i x => M j i • v x i) (w := fun i x => M j i • w x i) ?_
  intro i _
  by_cases e : M j i = 0
  · simp only [e, zero_smul]; exact Near.refl _
  exact (h i e).smul _

private lemma update {v w : ∀ x, I x → ℝ} {a b y z : ∀ x, J x → ℝ}
    {M : ∀ x, Matrix (J x) (I x) ℝ} (hop : BoundedOp l M)
    (h : Near l v w) (g : Near l a b)
    (he : ∀ x, y x = M x *ᵥ v x - a x)
    (hi : Near l (fun x => M x *ᵥ w x) (fun x => z x + b x)) :
    Near l y z := by
  have h1 := ((h.mul hop).trans hi).sub g
  simp only [add_sub_cancel_right] at h1
  rw [funext he]; exact h1

theorem stability {M : ∀ x, Matrix (J x) (I x) ℝ} (hop : BoundedOp l M)
    (F G : Rule) (hf : ∀ i, ∃ c, LipschitzWith c (F i)) (hg : ∀ i, ∃ c, LipschitzWith c (G i))
    (B R : Sq K) (hb : ∀ j i, j ≤ i → B j i = 0) (hr : ∀ j i, j < i → R j i = 0)
    (y z : ∀ x, Fin K → J x → ℝ) (u v : ∀ x, Fin (K+1) → I x → ℝ)
    (h0 : ∀ x, u x 0 = v x 0)
    (hy : ∀ j x, s x • y x j = M x *ᵥ msgs (s x) F (u x) j - act B (msgs (s x) G (y x)) j)
    (hu : ∀ j : Fin K, ∀ x, s x • u x j.succ = (M x)ᵀ *ᵥ msgs (s x) G (y x) j - act R (msgs (s x) F (u x)) j)
    (hz : ∀ j, Near l (fun x => M x *ᵥ msgs (s x) F (v x) j)
      (fun x => s x • z x j + act B (msgs (s x) G (z x)) j))
    (hv : ∀ j : Fin K, Near l (fun x => (M x)ᵀ *ᵥ msgs (s x) G (z x) j)
      (fun x => s x • v x j.succ + act R (msgs (s x) F (v x)) j)) :
    (∀ j, Near l (fun x => s x • y x j) (fun x => s x • z x j)) ∧
    (∀ j, Near l (fun x => s x • u x j) (fun x => s x • v x j)) := by
  let Y := fun j => Near l (fun x => s x • y x j) (fun x => s x • z x j)
  let U := fun j => Near l (fun x => s x • u x j) (fun x => s x • v x j)
  suffices hh : ∀ m ≤ K, (∀ j : Fin K, j.val < m → Y j) ∧ (∀ j : Fin (K+1), j.val ≤ m → U j) from
    ⟨fun j => (hh K le_rfl).1 j j.isLt, fun j => (hh K le_rfl).2 j (Nat.le_of_lt_succ j.isLt)⟩
  intro m hm
  induction m with
  | zero =>
    refine ⟨by intros; omega, fun j hj => ?_⟩
    have e : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    simp only [e,U,h0]; exact Near.refl _
  | succ m ih =>
    obtain ⟨hY,hU⟩ := ih (by omega)
    have hY' : ∀ j : Fin K, j.val < m+1 → Y j := by
      intro j hj
      refine update hop (near_msg (j := j) (by omega) (fun i hi => hU i (by omega)) hf)
        (near_act ?_) (hy j) (hz j)
      intro i hi
      have e := lt_of_not_ge (mt (hb j i) hi)
      exact near_msg i.isLt (fun k hk => hY k (by omega)) hg
    refine ⟨hY', fun j hj => ?_⟩
    cases j using Fin.cases with
    | zero => exact hU _ (Nat.zero_le _)
    | succ j =>
      change j.val + 1 ≤ m+1 at hj
      refine update hop.transpose (near_msg j.isLt (fun i hi => hY' i (by omega)) hg)
        (near_act ?_) (hu j) (hv j)
      intro i hi
      have e := le_of_not_gt (mt (hr j i) hi)
      exact near_msg (by omega) (fun k hk => hU k (by omega)) hf

end GaussianComparison.AMP
