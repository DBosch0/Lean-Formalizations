import GaussianComparison.Cascade.IsingDual

/-! Raising any collection of positive-index heights decreases the root
level average. The inverse responses are the centered optimizing fields
of the grids with their initial variance removed. -/
open GaussianComparison.Static MeasureTheory Finset
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {r i : ℕ} {x y : ℕ → ℝ} {ν : Field}

lemma single_cross (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) (hz : x 0 = 0) (hz' : y 0 = 0)
    (hxy : ∀ k ≤ r, x k ≤ y k) (hi : i ≤ r)
    (C : Curve r i 0 (grid r x)) (D : Curve r i 0 (grid r y)) {s t e : ℝ}
    (hs : D.m (s+e) < C.m s) (ht : C.m t < D.m (t+e)) : t < s := by
  by_contra! h
  have M : Monotone C.m := C.shape.mono
  have N : Monotone D.m := D.shape.mono
  obtain ⟨a,ha,ha'⟩ := exists_between hs
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  have A : a ∈ interior := ⟨lt_of_le_of_lt (abs_le.mp (D.bound _).1).1 ha,
    ha'.trans_le (abs_le.mp (C.bound _).1).2⟩
  have B : b ∈ interior := ⟨lt_of_le_of_lt (abs_le.mp (C.bound _).1).1 hb,
    hb'.trans_le (abs_le.mp (D.bound _).1).2⟩
  have H := field_spread hx hy hz hz' hxy A B ((ha'.trans_le (M h)).trans hb)
  have f := (centered hx hz hi C A).1
  have g := (centered hx hz hi C B).1
  have l := (centered hy hz' hi D A).1
  have m := (centered hy hz' hi D B).1
  linarith only [H,M.reflect_lt (f.trans_lt ha'),M.reflect_lt (hb.trans_eq g.symm),
    N.reflect_lt (ha.trans_eq l.symm),N.reflect_lt (m.trans_lt hb')]

private lemma cross_sq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : Integrable u P) (hv : Integrable v P)
    (hu' : Integrable (fun w => u w ^ 2) P) (hv' : Integrable (fun w => v w ^ 2) P)
    (he : ∫ w, u w ∂P = ∫ w, v w ∂P)
    (hb : ∀ w, |u w| ≤ 1 ∧ |v w| ≤ 1)
    (h : ∀ w z, u w < v w → v z < u z → u w + v w ≤ u z + v z) :
    (∫ w, v w ^ 2 ∂P) ≤ ∫ w, u w ^ 2 ∂P := by
  let S := insert (-2:ℝ) {a | ∃ w, u w < v w ∧ a = u w+v w}
  have bd : BddAbove S := by
    refine ⟨2,fun a ha => ?_⟩
    rcases ha with rfl|⟨w,_,rfl⟩
    · norm_num
    linarith [(abs_le.mp (hb w).1).2,(abs_le.mp (hb w).2).2]
  let k := sSup S
  have hp (w) : 0 ≤ (u w-v w)*(u w+v w-k) := by
    rcases lt_trichotomy (u w) (v w) with H|H|H
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr H.le)
        (sub_nonpos.mpr (le_csSup bd (Set.mem_insert_of_mem _ ⟨w,H,rfl⟩)))
    · simp [H]
    refine mul_nonneg (sub_nonneg.mpr H.le) (sub_nonneg.mpr (csSup_le ⟨-2,Set.mem_insert _ _⟩ ?_))
    rintro a (rfl|⟨z,hz,rfl⟩)
    · linarith [(abs_le.mp (hb w).1).1,(abs_le.mp (hb w).2).1]
    exact h z w hz H
  have Q := integral_mono (hv'.sub (hv.const_mul k)) (hu'.sub (hu.const_mul k))
    (fun w => by simp only [Pi.sub_apply]; nlinarith only [hp w])
  simp only [Pi.sub_apply] at Q
  rw [integral_sub hv' (hv.const_mul _),integral_sub hu' (hu.const_mul _),
    integral_const_mul,integral_const_mul,he] at Q
  linarith only [Q]

theorem root_earlier (hν : IntType ν) (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r)
    (hz : x 0 = y 0) (hxy : ∀ k ≤ r, x k ≤ y k) :
    level ν r y 0 ≤ level ν r x 0 := by
  let p := fun k => x k + -x 0
  let q := fun k => y k + -x 0
  have hp : p ∈ Mono1 r := ⟨by simp [p],fun k hk => add_le_add_left (hx.2 k hk) _⟩
  have hq : q ∈ Mono1 r := ⟨by simp [q,hz],fun k hk => add_le_add_left (hy.2 k hk) _⟩
  have hs : Same r (grid r p) (grid r x) := fun j a b => (same_add x (-x 0) r j a b).symm
  have ht : Same r (grid r q) (grid r y) := fun j a b => (same_add y (-x 0) r j a b).symm
  have h := Nat.zero_le r
  obtain ⟨C⟩ := curve_exists (mono_grid hp) h 0 h
  obtain ⟨D⟩ := curve_exists (mono_grid hq) h 0 h
  let s := fun w : Tree r => sd (grid r x) 0 * w 0 0 + center (opt ν r x)
  let e := center (opt ν r y) - center (opt ν r x)
  have U (w : Tree r) : meanAt r (grid r x) (opt ν r x) 0 w = C.m (s w) := by
    rw [C.mean _ (mono_grid hx) hs,state_root]
  have V (w : Tree r) : meanAt r (grid r y) (opt ν r y) 0 w = D.m (s w + e) := by
    rw [D.mean _ (mono_grid hy) ht,state_root]; congr 1; unfold s e; rw [sd_zero,sd_zero,hz]; ring
  have := branch_prob r
  rw [root_level ν hy h,root_level ν hx h]
  simp_rw [sq_same _ h]
  refine cross_sq ((mean_ob (mono_grid hx) (opt ν r x) h).integrable _)
    ((mean_ob (mono_grid hy) (opt ν r y) h).integrable _)
    ((square_ob (mono_grid hx) (opt ν r x) h).integrable _)
    ((square_ob (mono_grid hy) (opt ν r y) h).integrable _)
    ((root_mean hν hx).trans (root_mean hν hy).symm) ?_ ?_
  · intro w; rw [U,V]; exact ⟨(C.bound _).1,(D.bound _).1⟩
  intro w z
  rw [U,V,U,V]
  intro hw hz'
  have H := single_cross hp hq (by simp [p]) (by simp [q,hz])
    (fun k hk => add_le_add_left (hxy k hk) _) h C D hz' hw
  exact add_le_add (C.shape.mono H.le)
    (D.shape.mono (add_le_add_left H.le _))

theorem controls_root (hi : 0 < i) : Controls r 0 i := by
  intro ν hν x y hx hy hle he
  refine root_earlier hν hx hy (he 0 (Nat.zero_le r) hi.ne) ?_
  intro k hk
  by_cases e : k = i
  · rwa [e]
  exact (he k hk e).le

theorem root_controls (hi : 0 < i) (hir : i ≤ r) : Controls r i 0 :=
  (controls_root hi).reverse hi hir

def InteriorComparison : Prop :=
  ∀ r i j : ℕ, 0 < i → i < j → j ≤ r → Controls r i j

theorem InteriorComparison.offDiagonal (H : InteriorComparison) : OffDiagonal := by
  apply Earlier.offDiagonal
  intro ν hν r hr x y hx hy j hj hle he i h
  rcases Nat.eq_zero_or_pos i with e|hi
  · subst i; exact controls_root h ν hν x y hx hy hle he
  exact H r i j hi h hj ν hν x y hx hy hle he

end GaussianComparison.Cascade.Ising

namespace GaussianComparison.Cascade

theorem bmConvFact_of_interior (h : Ising.InteriorComparison) : BMConvFact :=
  bmConvFact_of_offDiagonal h.offDiagonal

end GaussianComparison.Cascade
