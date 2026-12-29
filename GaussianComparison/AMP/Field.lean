import GaussianComparison.AMP.Frames

/-! The projection correction in a Gaussian exploration converges to the
Onsager term. We work with both time orderings (< and ≤) at once. -/
open Matrix Finset Filter Topology
open GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP

variable {K : ℕ}

private lemma projection {ι : Type} [Fintype ι] (u : Fin K → ι → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (q : Fin K → Prop) [DecidablePred q] (v : ι → ℝ)
    (h : ∀ y, (∀ i, q i → u i ⬝ᵥ y = 0) → v ⬝ᵥ y = 0) :
    v = ∑ i, (if q i then v ⬝ᵥ u i else 0) • u i := by
  let c := fun i => if q i then v ⬝ᵥ u i else 0
  let r := v - ∑ i, c i • u i
  have hr : ∀ i, q i → u i ⬝ᵥ r = 0 := by
    intro i hi
    rw [dotProduct_comm]
    unfold r
    simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, hu, smul_eq_mul]
    simp [c,hi]
  apply sub_eq_zero.mp
  apply dot_self_zero
  change (v - ∑ i, c i • u i) ⬝ᵥ r = 0
  rw [sub_dotProduct,h r hr,sum_dotProduct, sum_eq_zero, sub_zero]
  intro i _
  rw [smul_dotProduct]
  by_cases hi : q i
  · rw [hr i hi, smul_zero]
  · simp [c,hi]

variable {X : Type} {l : Filter X} {I J : X → Type} [∀ x, Fintype (I x)] [∀ x, Fintype (J x)]

private lemma gs_ok {a : ∀ x, Fin K → I x → ℝ} (ha : Gram l a a 1) :
    ∀ᶠ x in l, ∀ i j, gs (a x) i ⬝ᵥ gs (a x) j = if i = j then 1 else 0 := by
  filter_upwards [eventually_all.mpr (fun i => (ha.gs_close i).2)] with x hx i j
  by_cases h : i = j
  · subst j; simp [hx]
  · simp [h, gs_orth _ h]

private lemma dot_limit {a g : ∀ x, Fin K → I x → ℝ} {C D : Sq K}
    (ha : Gram l a a 1) (hg : Gram l g g D) (hc : Gram l a g C) (i j : Fin K) :
    Tendsto (fun x => gs (a x) i ⬝ᵥ g x j) l (𝓝 (C i j)) := by
  have hd := (show Z0 l (fun x => gs (a x) i - a x i) from (ha.gs_close i).1).dot
    ((hg j j).eventually (ge_mem_nhds (lt_add_one _)))
  simpa only [sub_dotProduct, sub_add_cancel, zero_add] using hd.add (hc i j)

private lemma white_field {a g : ∀ x, Fin K → I x → ℝ} {b h : ∀ x, Fin K → J x → ℝ}
    {M : ∀ x, Matrix (J x) (I x) ℝ} (hop : BoundedOp l M)
    {C D E F : Sq K} (ha : Gram l a a 1) (hb : Gram l b b 1)
    (hg : Gram l g g E) (hh : Gram l h h F)
    (hc : Gram l a g C) (hd : Gram l b h D)
    (q : Fin K → Fin K → Prop) [∀ j, DecidablePred (q j)]
    (hc0 : ∀ j i, ¬ q j i → C j i = 0) (hd0 : ∀ j i, q j i → D i j = 0)
    (orth : ∀ x j y, (∀ i, q j i → gs (b x) i ⬝ᵥ y = 0) →
      (M x *ᵥ gs (a x) j) ⬝ᵥ y = (gs (a x) j ⬝ᵥ gs (a x) j) * (h x j ⬝ᵥ y))
    (cross : ∀ x j i, q j i → (M x *ᵥ gs (a x) j) ⬝ᵥ gs (b x) i =
      (gs (b x) i ⬝ᵥ gs (b x) i) * (gs (a x) j ⬝ᵥ g x i))
    (j : Fin K) :
    Near l (fun x => M x *ᵥ a x j) (fun x => h x j + act C (b x) j) := by
  let c := fun i x => if q j i then gs (a x) j ⬝ᵥ g x i - gs (b x) i ⬝ᵥ h x j else 0
  have ht : ∀ i, Tendsto (c i) l (𝓝 (C j i)) := by
    intro i
    by_cases hi : q j i
    · simpa [c, hi, hd0 j i hi] using (dot_limit ha hg hc j i).sub (dot_limit hb hh hd i j)
    · simp [c, hi, hc0 j i hi, tendsto_const_nhds]
  have hs : Near l (fun x => ∑ i, c i x • gs (b x) i) (fun x => act C (b x) j) := by
    refine Near.sum _ (v := fun i x => c i x • gs (b x) i)
      (w := fun i x => C j i • b x i) fun i _ => ?_
    have h1 : Near l (fun x => c i x • gs (b x) i) (fun x => C j i • gs (b x) i) := by
      unfold Near
      simp_rw [← sub_smul]
      exact Z0.smul_bdd ((hb.gs_close i).2.mono fun _ he => he.le)
        (by simpa using (ht i).sub_const (C j i))
    exact h1.trans ((hb.gs_close i).1.smul _)
  have heq : ∀ᶠ x in l, M x *ᵥ gs (a x) j = h x j + ∑ i, c i x • gs (b x) i := by
    filter_upwards [(ha.gs_close j).2, gs_ok hb] with x hx hu
    have e := projection (gs (b x)) hu (q j) (M x *ᵥ gs (a x) j - h x j)
      (fun y hy => by rw [sub_dotProduct, orth x j y hy, hx, one_mul, sub_self])
    rw [add_comm, ← sub_eq_iff_eq_add, e]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : q j i
    · simp [c,hi,sub_dotProduct,cross x j i hi,hu,dotProduct_comm (h x j)]
    · simp [c,hi]
  refine ((ha.gs_close j).1.symm.mul hop).trans ?_
  have hsum := (Near.refl (l := l) (fun x => h x j)).add hs
  unfold Near Z0 at *
  refine hsum.congr' ?_
  filter_upwards [heq] with x hx
  rw [hx]

/-- From whitened vectors back to the original AMP messages. -/
theorem field {f g : ∀ x, Fin K → I x → ℝ} {u h : ∀ x, Fin K → J x → ℝ}
    {M : ∀ x, Matrix (J x) (I x) ℝ} (hop : BoundedOp l M)
    {C D E F : Sq K} (T : Factor C) (U : Factor D)
    (hf : Gram l f f C) (hu : Gram l u u D) (hg : Gram l g g E) (hh : Gram l h h F)
    (B R : Sq K) (hB : Gram l f g (B*U.L)) (hR : Gram l u h (R*T.L))
    (q : Fin K → Fin K → Prop) [∀ j, DecidablePred (q j)]
    (hq : ∀ j i k m, k ≤ j → i ≤ m → q k m → q j i)
    (hb0 : ∀ j i, ¬ q j i → B j i = 0) (hr0 : ∀ j i, q j i → R i j = 0)
    (orth : ∀ x j y, (∀ i, q j i → gs (act U.L⁻¹ (u x)) i ⬝ᵥ y = 0) →
      let w := gs (act T.L⁻¹ (f x)) j
      (M x *ᵥ w) ⬝ᵥ y = (w ⬝ᵥ w) * (h x j ⬝ᵥ y))
    (cross : ∀ x j i, q j i →
      let w := gs (act T.L⁻¹ (f x)) j
      let v := gs (act U.L⁻¹ (u x)) i
      (M x *ᵥ w) ⬝ᵥ v = (v ⬝ᵥ v) * (w ⬝ᵥ g x i))
    (j : Fin K) :
    Near l (fun x => M x *ᵥ f x j) (fun x => act T.L (h x) j + act B (u x) j) := by
  have lo : ∀ j i, ¬q j i → (T.L⁻¹ * (B * U.L)) j i = 0 := by
    intro j i hn
    rw [Matrix.mul_apply]; apply sum_eq_zero
    intro k _
    rcases lt_or_ge j k with e|e
    · rw [T.inv_lower j k e,zero_mul]
    rw [Matrix.mul_apply, sum_eq_zero, mul_zero]
    intro m _
    rcases lt_or_ge m i with a|a
    · rw [U.lower m i a,mul_zero]
    rw [hb0 k m (fun h => hn (hq j i k m e a h)),zero_mul]
  have hi : ∀ j i, q j i → (U.L⁻¹ * (R * T.L)) i j = 0 := by
    intro j i hy
    rw [Matrix.mul_apply]; apply sum_eq_zero
    intro k _
    rcases lt_or_ge i k with e|e
    · rw [U.inv_lower i k e,zero_mul]
    rw [Matrix.mul_apply, sum_eq_zero, mul_zero]
    intro m _
    rcases lt_or_ge m j with a|a
    · rw [T.lower m j a,mul_zero]
    rw [hr0 m k (hq m k j i a e hy),zero_mul]
  have s := white_field hop (hf.white T) (hu.white U) hg hh (hB.left T.L⁻¹) (hR.left U.L⁻¹)
    q lo hi orth cross
  have hs := Near.sum univ (v := fun i x => T.L j i • (M x *ᵥ act T.L⁻¹ (f x) i))
    (w := fun i x => T.L j i • (h x i + act (T.L⁻¹ * (B * U.L)) (act U.L⁻¹ (u x)) i))
    (fun i _ => (s i).smul (T.L j i))
  have e : ∀ x, (∑ i, T.L j i • (M x *ᵥ act T.L⁻¹ (f x) i)) = M x *ᵥ f x j := by
    intro x
    simp_rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    exact congrArg (M x *ᵥ ·) (congrFun (act_cancel T (f x)) j)
  have e' : ∀ x, (∑ i, T.L j i • (h x i + act (T.L⁻¹ * (B * U.L)) (act U.L⁻¹ (u x)) i)) =
      act T.L (h x) j + act B (u x) j := by
    intro x
    simp_rw [smul_add, sum_add_distrib, act_mul, act_cancel U]
    exact congrArg (act T.L (h x) j + ·) (congrFun (act_cancel T (act B (u x))) j)
  simp_rw [e,e'] at hs
  exact hs

end GaussianComparison.AMP
