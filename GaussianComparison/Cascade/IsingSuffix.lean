import GaussianComparison.Cascade.IsingRoot

/-! Conditional log partition functions and means depend only on the increments
above the conditioning level. Flattening the preceding heights therefore lets
us apply the zero-variance duality argument at every level. -/
open GaussianComparison.Static MeasureTheory Real
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {r i j k : ℕ} {x y : ℕ → ℝ} {q b : Grid}

def field (t : ℝ) : Field := ![-t,t]

lemma at_zero (q : Grid) (_hj : j ≤ r) (t : ℝ) :
    state q (field t) j (0 : Tree r) = t := by simp [state,center,field]

lemma Curve.step (hq : MonoT r q) (hj : j+1 ≤ r)
    (C : Curve r i j q) (D : Curve r i (j+1) q) (t : ℝ) :
    C.L t = (zt r (j+1))⁻¹ * log (∫ z : Mark, exp (zt r (j+1) *
      D.L (t + sd q (j+1)*z 0)) ∂normal) ∧
    C.m t = tilt (sd q (j+1)) (fun s => zt r (j+1)*D.L s) D.m t := by
  have hs : Same r q q := fun _ _ _ => rfl
  have a := back_log D hj hq hq hs (field t) 0
  have b := back_obs D hj hq hs (field t) 0 (sign_ob r hq _) D.m (D.mean q hq hs _)
  rw [C.logZ q hq hs,at_zero q (by omega)] at a
  change meanAt _ _ _ _ _ = _ at b
  rw [C.mean q hq hs,at_zero q (by omega)] at b
  exact ⟨add_right_cancel a,b⟩

lemma Curve.step_value (hq : MonoT r q) (hi : i ≤ r) (hj : j+1 ≤ i)
    (C : Curve r i j q) (D : Curve r i (j+1) q) (t : ℝ) :
    C.v t = tilt (sd q (j+1)) (fun s => zt r (j+1)*D.L s) D.v t := by
  have hs : Same r q q := fun _ _ _ => rfl
  have h := back_obs D (hj.trans hi) hq hs (field t) 0 (square_ob hq _ hi) D.v (D.value hj q hq hs _)
  change sqAt _ _ _ _ _ _ = _ at h
  rw [C.value (by omega) q hq hs,at_zero q (by omega)] at h
  exact h

lemma Curve.terminal (hq : MonoT r q) (hi : i ≤ r) (C : Curve r i i q) (t : ℝ) :
    C.v t = (C.m t)^2 := by
  have hs : Same r q q := fun _ _ _ => rfl
  have h := sq_same (q := q) (field t) hi 0
  rwa [C.value le_rfl q hq hs,C.mean q hq hs,at_zero q hi] at h

private lemma last (hq : MonoT r q) (C : Curve r i r q) (t : ℝ) :
    C.L t = log (cosh t) ∧ C.m t = response (2*t) := by
  have hs : Same r q q := fun _ _ _ => rfl
  have a := C.logZ q hq hs (field t) 0
  have b := C.mean q hq hs (field t) 0
  rw [part,Nat.sub_self,Xrec,(leaf_values hq _ _).1,at_zero q le_rfl] at a
  rw [meanAt,dcond_top _ _ marks,(leaf_values hq _ _).2,at_zero q le_rfl] at b
  exact ⟨add_right_cancel a.symm,b.symm⟩

lemma Curve.suffix (hq : MonoT r q) (hb : MonoT r b) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j q) (D : Curve r i j b)
    (he : ∀ l, j < l → l ≤ r → sd q l = sd b l) : C.L = D.L ∧ C.m = D.m := by
  induction hj using Nat.decreasingInduction with
  | self =>
    exact ⟨funext fun t => (last hq C t).1.trans (last hb D t).1.symm,
      funext fun t => (last hq C t).2.trans (last hb D t).2.symm⟩
  | of_succ j hj ih =>
    obtain ⟨A⟩ := curve_exists hq hi _ hj
    obtain ⟨B⟩ := curve_exists hb hi _ hj
    obtain ⟨hL,hm⟩ := ih A B (fun l hl => he l (by omega))
    constructor <;> funext t
    · rw [(C.step hq hj A t).1,(D.step hb hj B t).1,hL,he _ (by omega) hj]
    rw [(C.step hq hj A t).2,(D.step hb hj B t).2,hL,hm,he _ (by omega) hj]

lemma Curve.flat (hq : MonoT r q) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j q) (D : Curve r i 0 q) (he : ∀ l, 0 < l → l ≤ j → sd q l = 0) :
    C.L = D.L ∧ C.m = D.m := by
  induction j with
  | zero => exact C.suffix hq hq hi hj D (fun _ _ _ => rfl)
  | succ j ih =>
    obtain ⟨A⟩ := curve_exists hq hi j (by omega)
    obtain ⟨hL,hm⟩ := ih (by omega) A (fun l h hl => he l h (by omega))
    rw [← hL,← hm]
    have h := he _ (Nat.succ_pos j) le_rfl
    constructor <;> funext t
    · rw [(A.step hq hj C t).1,h]
      simp [normal,inv_mul_cancel_left₀ (zt_pos (Nat.succ_pos j)).ne']
    have hp := isProbabilityMeasure_tilted (step_int C hj hq t)
    rw [(A.step hq hj C t).2,tilt]
    rw [h] at hp ⊢
    simp only [zero_mul,add_zero] at hp ⊢
    simp

def flatten (x : ℕ → ℝ) (j k : ℕ) := if k < j then 0 else x k - x j

lemma flatten_zero (x : ℕ → ℝ) (j : ℕ) : flatten x j 0 = 0 := by
  cases j <;> simp [flatten]

lemma flatten_mono (hx : x ∈ Mono1 r) (j : ℕ) : flatten x j ∈ Mono1 r := by
  refine ⟨(flatten_zero x j).ge,fun k hk => ?_⟩
  unfold flatten
  split_ifs
  · exact le_rfl
  · rw [show j = k+1 by omega,sub_self]
  · omega
  exact sub_le_sub_right (hx.2 k hk) _

lemma Curve.flattened (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) (D : Curve r i 0 (grid r (flatten x j))) :
    C.L = D.L ∧ C.m = D.m := by
  have H := mono_grid (flatten_mono hx j)
  obtain ⟨A⟩ := curve_exists H hi _ hj
  have a : ∀ l, j < l → l ≤ r → sd (grid r x) l = sd (grid r (flatten x j)) l := by
    intro l hl h
    simp [sd,dq,qs,grid,min_eq_left h,min_eq_left (show l-1 ≤ r by omega),
      flatten,show l ≠ 0 by omega,show ¬ l < j by omega,show ¬ l-1 < j by omega]
  have b : ∀ l, 0 < l → l ≤ j → sd (grid r (flatten x j)) l = 0 := by
    intro l hl h
    simp [sd,dq,qs,grid,min_eq_left (h.trans hj),min_eq_left (show l-1 ≤ r by omega),
      flatten,show l ≠ 0 by omega,show l-1 < j by omega]
    rcases h.eq_or_lt with e|e
    · simp [e]
    simp [e]
  obtain ⟨f,g⟩ := C.suffix (mono_grid hx) H hi hj A a
  rw [f,g]
  exact A.flat H hi hj D b

lemma Curve.cross (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r)
    (hi : i ≤ r) (hj : j ≤ r) (hz : x j = y j) (hxy : ∀ k ≤ r, x k ≤ y k)
    (C : Curve r i j (grid r x)) (D : Curve r i j (grid r y)) {s t e : ℝ}
    (hs : D.m (s+e) < C.m s) (ht : C.m t < D.m (t+e)) : t < s := by
  have hp := flatten_mono hx j
  have hq := flatten_mono hy j
  obtain ⟨A⟩ := curve_exists (mono_grid hp) hi 0 (Nat.zero_le _)
  obtain ⟨B⟩ := curve_exists (mono_grid hq) hi 0 (Nat.zero_le _)
  rw [(C.flattened hx hi hj A).2,(D.flattened hy hi hj B).2] at hs ht
  refine single_cross hp hq (flatten_zero _ _) (flatten_zero _ _) ?_ hi A B hs ht
  intro k hk
  unfold flatten
  rw [hz]; split
  · exact le_rfl
  exact sub_le_sub_right (hxy k hk) _

end GaussianComparison.Cascade.Ising
