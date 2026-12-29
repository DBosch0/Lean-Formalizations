/-
Paper IV, `app:ampub`, `app:ubk`: the limit of the exploration, deterministic part.

**Status: proved.** Along any filter on which finitely many empirical averages converge, the Gram–Schmidt vectors are close to
the original ones (`gs_tendsto`), and the fields `G R`, with `R = Σ_j c_j u_j`, are close in normalised `ℓ²` to
`Σ_j c_j (√(n/p)⁻¹ v_j + g_j)` (`field_tendsto`).
-/
import GaussianComparison.Attention.Explore

open Finset Real MeasureTheory Matrix Filter Topology

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

variable {X : Type} {l : Filter X} {ι : X → Type} [∀ x, Fintype (ι x)] {J : ℕ}

lemma dot_sq_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa only [dotProduct, pow_two] using this

/-- `|v_x|² → 0`. -/
def Z0 (l : Filter X) (v : ∀ x, ι x → ℝ) : Prop := Tendsto (fun x => v x ⬝ᵥ v x) l (𝓝 0)

lemma Z0.add {v w : ∀ x, ι x → ℝ} (hv : Z0 l v) (hw : Z0 l w) : Z0 l fun x => v x + w x := by
  have h : Tendsto (fun x => 2 * (v x ⬝ᵥ v x) + 2 * (w x ⬝ᵥ w x)) l (𝓝 0) := by
    simpa using (hv.const_mul 2).add (hw.const_mul 2)
  refine squeeze_zero (fun x => dot_self_nonneg _) (fun x => ?_) h
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v x i - w x i)]

lemma Z0.zero : Z0 l fun x => (0 : ι x → ℝ) := by
  simp only [Z0, dotProduct_zero]; exact tendsto_const_nhds

lemma Z0.sum {α : Type*} (s : Finset α) {v : α → ∀ x, ι x → ℝ} (h : ∀ a ∈ s, Z0 l (v a)) : Z0 l fun x => ∑ a ∈ s, v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Z0.zero (l := l) (ι := ι)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A convergent multiple of a vanishing vector. -/
lemma Z0.smul {v : ∀ x, ι x → ℝ} (hv : Z0 l v) {c : X → ℝ} {c0 : ℝ} (hc : Tendsto c l (𝓝 c0)) : Z0 l fun x => c x • v x := by
  have h : Tendsto (fun x => c x * (c x * (v x ⬝ᵥ v x))) l (𝓝 0) := by simpa using hc.mul (hc.mul hv)
  refine h.congr fun x => ?_
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- A vanishing multiple of a bounded vector. -/
lemma Z0.smul_bdd {v : ∀ x, ι x → ℝ} {K : ℝ} (hv : ∀ᶠ x in l, v x ⬝ᵥ v x ≤ K) {c : X → ℝ} (hc : Tendsto c l (𝓝 0)) :
    Z0 l fun x => c x • v x := by
  have h : Tendsto (fun x => c x * c x * K) l (𝓝 0) := by simpa using (hc.mul hc).mul_const K
  refine squeeze_zero' (Eventually.of_forall fun x => dot_self_nonneg _) ?_ h
  filter_upwards [hv] with x hx
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (mul_self_nonneg _)

lemma Z0.dot {v w : ∀ x, ι x → ℝ} (hv : Z0 l v) {K : ℝ} (hw : ∀ᶠ x in l, w x ⬝ᵥ w x ≤ K) :
    Tendsto (fun x => v x ⬝ᵥ w x) l (𝓝 0) := by
  have h : Tendsto (fun x => √((v x ⬝ᵥ v x) * K)) l (𝓝 0) := by
    have := (hv.mul_const K).sqrt; simpa using this
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hw] with x hx
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((dot_sq_le _ _).trans (mul_le_mul_of_nonneg_left hx (dot_self_nonneg _)))

/-- If the Gram matrix tends to `diag(e)`, `e_j ∈ {0,1}`, and the vectors with `e_j = 0` vanish, Gram–Schmidt changes the
vectors by a vanishing amount. -/
lemma gs_tendsto (a : ∀ x, Fin J → ι x → ℝ) {e : Fin J → ℝ} (he : ∀ j, e j = 0 ∨ e j = 1) (hz : ∀ j, e j = 0 → ∀ x, a x j = 0)
    (hG : ∀ i j, Tendsto (fun x => a x i ⬝ᵥ a x j) l (𝓝 (if i = j then e i else 0))) :
    ∀ (m : ℕ) (j : Fin J), j.val = m → Z0 l (fun x => gs (a x) j - a x j) ∧ Tendsto (fun x => a x j ⬝ᵥ gs (a x) j) l (𝓝 (e j)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj
    have hsm : ∀ i < j, Tendsto (fun x => a x j ⬝ᵥ gs (a x) i) l (𝓝 0) := fun i hi => by
      have h1 := (ih i.val (by rw [← hj]; exact hi) i rfl).1
      have hb : ∀ᶠ x in l, a x j ⬝ᵥ a x j ≤ (if j = j then e j else 0) + 1 := (hG j j).eventually (ge_mem_nhds (by linarith))
      have h2 := (h1.dot hb).add (hG i j)
      rw [if_neg hi.ne, add_zero] at h2
      refine h2.congr fun x => ?_
      rw [sub_dotProduct, sub_add_cancel, dotProduct_comm]
    have hr : Tendsto (fun x => gr (a x) j ⬝ᵥ gr (a x) j) l (𝓝 (e j)) := by
      simp_rw [gr_self]
      have h2 : Tendsto (fun x => ∑ i : Fin J, if i < j then (a x j ⬝ᵥ gs (a x) i) ^ 2 else 0) l (𝓝 (∑ i : Fin J, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        by_cases hi : i < j
        · simp only [if_pos hi]; simpa using (hsm i hi).pow 2
        · simp only [if_neg hi]; exact tendsto_const_nhds
      have h3 := (hG j j).sub h2
      simpa using h3
    have hd : Tendsto (fun x => a x j ⬝ᵥ gs (a x) j) l (𝓝 (e j)) := by
      simp_rw [dot_gs_self]
      have := hr.sqrt
      rcases he j with h | h <;> rw [h] at this ⊢ <;> simpa using this
    refine ⟨?_, hd⟩
    rcases he j with h | h
    · have h0 : ∀ x, gs (a x) j = 0 := fun x => by
        rcases gs_self (a x) j with h' | h'
        · have h1 := dot_gs_self (a x) j
          rw [hz j h x, zero_dotProduct] at h1
          have h2 := gs_smul (a x) j
          rw [← h1, zero_smul] at h2
          rw [gs_eq, ← h2, smul_zero]
        · exact h'
      have : (fun x => gs (a x) j - a x j) = fun x => (0 : ι x → ℝ) := by funext x; rw [h0, hz j h x, sub_zero]
      rw [this]; exact Z0.zero
    · have h1 : Tendsto (fun x => 1 - 2 * (a x j ⬝ᵥ gs (a x) j) + a x j ⬝ᵥ a x j) l (𝓝 0) := by
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hd.const_mul 2) |>.add (hG j j)
        rw [if_pos rfl, h] at h2; norm_num at h2; exact h2
      refine h1.congr' ?_
      filter_upwards [hd.eventually (lt_mem_nhds (show 0 < e j by rw [h]; exact one_pos))] with x hx
      have h2 : gs (a x) j ⬝ᵥ gs (a x) j = 1 := (gs_self (a x) j).resolve_right fun h' => by rw [h', dotProduct_zero] at hx; exact lt_irrefl _ hx
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, dotProduct_comm (gs (a x) j) (a x j)]; ring

variable {κ : X → Type} [∀ x, Fintype (κ x)]

/-- **The fields.** `a` are the normalised vectors `v_j/√n`, `g'_j = g_j/√n`, `h'_j = h_j/√p`; `ρ = √(p/n) → β`. -/
theorem field_tendsto (a g' : ∀ x, Fin J → ι x → ℝ) (h' : ∀ x, Fin J → κ x → ℝ) {e : Fin J → ℝ} (he : ∀ j, e j = 0 ∨ e j = 1)
    (hz : ∀ j, e j = 0 → ∀ x, a x j = 0) (hG : ∀ i j, Tendsto (fun x => a x i ⬝ᵥ a x j) l (𝓝 (if i = j then e i else 0)))
    (hH : ∀ i j, Tendsto (fun x => h' x i ⬝ᵥ h' x j) l (𝓝 (if i = j then 1 else 0)))
    (hag : ∀ i j, i ≤ j → Tendsto (fun x => a x i ⬝ᵥ g' x j) l (𝓝 0)) {K : ℝ} (hgb : ∀ j, ∀ᶠ x in l, g' x j ⬝ᵥ g' x j ≤ K)
    {ρ : X → ℝ} {β : ℝ} (hρ : Tendsto ρ l (𝓝 β)) (c : Fin J → ℝ) :
    Z0 l (fun x => ∑ j, c j • ((ρ x * (h' x j ⬝ᵥ gs (h' x) j)) • gs (a x) j + (gs (h' x) j ⬝ᵥ gs (h' x) j) •
        (g' x j - ∑ i, if i ≤ j then (gs (a x) i ⬝ᵥ g' x j) • gs (a x) i else 0)) - ∑ j, c j • (β • a x j + g' x j)) ∧
    ∀ j, Tendsto (fun x => gs (h' x) j ⬝ᵥ gs (h' x) j) l (𝓝 1) := by
  have hA := fun j => gs_tendsto a he hz hG j.val j rfl
  have hU := fun j => gs_tendsto h' (e := fun _ => 1) (fun _ => Or.inr rfl) (fun _ h => absurd h one_ne_zero) hH j.val j rfl
  have hUU : ∀ j, Tendsto (fun x => gs (h' x) j ⬝ᵥ gs (h' x) j) l (𝓝 1) := fun j => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hU j).2.eventually (lt_mem_nhds one_pos)] with x hx
    exact ((gs_self (h' x) j).resolve_right fun h => by rw [h, dotProduct_zero] at hx; exact lt_irrefl _ hx).symm
  refine ⟨?_, hUU⟩
  have hgsb : ∀ i, ∀ᶠ x in l, gs (a x) i ⬝ᵥ gs (a x) i ≤ 1 := fun i => Eventually.of_forall fun x => by
    rcases gs_self (a x) i with h | h
    · rw [h]
    · rw [h, dotProduct_zero]; exact zero_le_one
  have hab : ∀ i, ∀ᶠ x in l, a x i ⬝ᵥ a x i ≤ (if i = i then e i else 0) + 1 := fun i => (hG i i).eventually (ge_mem_nhds (by linarith))
  have hterm : ∀ j, Z0 l fun x => c j • ((ρ x * (h' x j ⬝ᵥ gs (h' x) j)) • (gs (a x) j - a x j) +
      ((ρ x * (h' x j ⬝ᵥ gs (h' x) j) - β) • a x j + ((gs (h' x) j ⬝ᵥ gs (h' x) j - 1) • g' x j +
        ∑ i, (if i ≤ j then -(gs (h' x) j ⬝ᵥ gs (h' x) j) * (gs (a x) i ⬝ᵥ g' x j) else 0) • gs (a x) i))) := fun j => by
    have hcoef : Tendsto (fun x => ρ x * (h' x j ⬝ᵥ gs (h' x) j)) l (𝓝 β) := by simpa using hρ.mul (hU j).2
    refine Z0.smul (Z0.add ((hA j).1.smul hcoef) (Z0.add (Z0.smul_bdd (hab j) (by simpa using hcoef.sub_const β))
      (Z0.add (Z0.smul_bdd (hgb j) (by simpa using (hUU j).sub_const 1)) (Z0.sum _ fun i _ => Z0.smul_bdd (hgsb i) ?_)))) (tendsto_const_nhds (x := c j))
    by_cases hij : i ≤ j
    · simp only [if_pos hij]
      have h1 : Tendsto (fun x => gs (a x) i ⬝ᵥ g' x j) l (𝓝 0) := by
        have := ((hA i).1.dot (hgb j)).add (hag i j hij)
        rw [add_zero] at this
        exact this.congr fun x => by rw [sub_dotProduct, sub_add_cancel]
      simpa using (hUU j).neg.mul h1
    · simp only [if_neg hij]; exact tendsto_const_nhds
  have := Z0.sum Finset.univ fun j _ => hterm j
  refine (congrArg (Z0 l) (funext fun x => ?_)).mp this
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub]
    congr 1
    have : ∑ i, (if i ≤ j then -(gs (h' x) j ⬝ᵥ gs (h' x) j) * (gs (a x) i ⬝ᵥ g' x j) else 0) • gs (a x) i =
        -((gs (h' x) j ⬝ᵥ gs (h' x) j) • ∑ i, if i ≤ j then (gs (a x) i ⬝ᵥ g' x j) • gs (a x) i else 0) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [smul_smul, neg_mul, neg_smul]
      · simp
    rw [this]; module

end Explore

end GaussianComparison.Attention
