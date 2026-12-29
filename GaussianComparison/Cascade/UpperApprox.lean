/-
Paper V, `thm:upper_brouwer` (c) for landscapes that do not depend on `R`, with an approximately convex outer term.

If `Φ_R = Φ` does not depend on `R`, then `𝖳[A,B] = 𝖳_out[A] + 𝖳_in[B]` (`eq_split`), so the minimiser of
`A ↦ 𝖳[A, B_end] + ℬ(A, B)` does not depend on `B_end`, and no fixed point is needed. Nor is continuity of the outer
velocity: the Euler scheme (`follow_R_gen`) accepts any bounded monotone velocity. So it suffices that `𝖳_out` is within
`ζ` of a convex function `T̂` on `𝒦_A` (no continuity of `T̂`); the outer velocity is a `κ`-minimiser of
`A ↦ T̂[A] + ℬ(A, ρ(s))`, and the cost is `2ζ`.

* `upper_approx`: `𝔽_n(λ) ≤ 𝒮_{n,r}(λ) + err + 2ζ`.
-/
import GaussianComparison.Cascade.BrouwerC

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

section Approx

variable {QL QR : KM k} {SR : Set (Mat p k)} {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ}

/-- `𝖳_out` is bounded on `𝒦_A`. -/
lemma Tout_bdd (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) :
    ∃ C, ∀ A ∈ KA r QL, |Tout n lam π₀ r A| ≤ C := by
  obtain ⟨C, hC⟩ := h.T_bdd (r := r)
  have hB := KB_const (r := r) h.hQR
  refine ⟨C + |Tin p lam Φ r fun _ => QR|, fun A hA => ?_⟩
  have e := eq_split h hr hA.1 hB.1
  have := hC A hA _ hB
  rw [e] at this
  calc |Tout n lam π₀ r A| = |(Tout n lam π₀ r A + Tin p lam Φ r fun _ => QR) - Tin p lam Φ r fun _ => QR| := by
        ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

lemma Tout_trunc (A : ℕ → KM k) : Tout n lam π₀ r (trunc r A) = Tout n lam π₀ r A := by
  unfold Tout
  rw [gF_congr (n := n) (p := p) (r := r) (a := trunc r A) (a' := A) fun l hl => trunc_le hl]

/-- A `κ`-minimiser of `A ↦ T̂[A] + ℬ(A, B)` among truncated paths of `𝒦_A`. -/
lemma exists_near_min (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) {That : (ℕ → KM k) → ℝ} {ζ : ℝ}
    (hζ : ∀ A ∈ KA r QL, |Tout n lam π₀ r A - That A| ≤ ζ) {κ : ℝ} (hκ : 0 < κ) {B : ℕ → KM k} (hB : B ∈ KB r QR) :
    ∃ A ∈ KA r QL, trunc r A = A ∧ ∀ A' ∈ KA r QL,
      That A + Bfun lam r QR A B ≤ That (trunc r A') + Bfun lam r QR A' B + κ := by
  obtain ⟨C, hC⟩ := Tout_bdd h hr
  set S := (fun A => That A + Bfun lam r QR A B) '' (trunc r '' KA r QL)
  have hne : S.Nonempty := ⟨_, _, ⟨0, zero_KA h.hQL, rfl⟩, rfl⟩
  have hbdd : BddBelow S := ⟨-C - ζ - |lam| * (k * k * trace QL * trace QR), by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    have hA' := trunc_KA hA
    have h1 := hζ _ hA'
    have h2 := hC _ hA'
    have h3 := Bfun_bdd lam hA' hB
    have := abs_le.1 h1; have := abs_le.1 h2; have := abs_le.1 h3
    linarith⟩
  obtain ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hκ)
  refine ⟨trunc r A, trunc_KA hA, ?_, fun A' hA' => ?_⟩
  · funext l; by_cases hl : l ≤ r
    · rw [trunc_le hl, trunc_le hl]
    · rw [trunc_gt (by omega), trunc_gt (by omega)]
  · have hm : sInf S ≤ That (trunc r A') + Bfun lam r QR (trunc r A') B := csInf_le hbdd ⟨_, ⟨A', hA', rfl⟩, rfl⟩
    have e : Bfun lam r QR (trunc r A') B = Bfun lam r QR A' B :=
      Bfun_congr lam QR (fun l hl => trunc_le hl) fun _ _ => rfl
    linarith

open Classical in
/-- The outer velocity: a `κ`-minimiser of `A ↦ T̂[A] + ℬ(A, ρ(s))`. -/
def VAapx (S : Sys n p k) (r : ℕ) (QL QR : KM k) (That : (ℕ → KM k) → ℝ) (κ : ℝ) (s : State k) : ℕ → KM k :=
  if hs : ∃ A ∈ KA r QL, trunc r A = A ∧ ∀ A' ∈ KA r QL,
      That A + Bfun S.lam r QR A (Brho S r QR s) ≤ That (trunc r A') + Bfun S.lam r QR A' (Brho S r QR s) + κ
  then hs.choose else 0

lemma VAapx_spec (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) {That : (ℕ → KM k) → ℝ} {ζ : ℝ}
    (hζ : ∀ A ∈ KA r QL, |Tout n lam π₀ r A - That A| ≤ ζ) {κ : ℝ} (hκ : 0 < κ) {s : State k} (hs : IsState r s) :
    VAapx (Sys.mk lam π₀ fun _ => Φ) r QL QR That κ s ∈ KA r QL ∧
      trunc r (VAapx (Sys.mk lam π₀ fun _ => Φ) r QL QR That κ s) = VAapx (Sys.mk lam π₀ fun _ => Φ) r QL QR That κ s ∧
      ∀ A' ∈ KA r QL, That (VAapx (Sys.mk lam π₀ fun _ => Φ) r QL QR That κ s) +
        Bfun lam r QR (VAapx (Sys.mk lam π₀ fun _ => Φ) r QL QR That κ s) (Brho (Sys.mk lam π₀ fun _ => Φ) r QR s) ≤
        That (trunc r A') + Bfun lam r QR A' (Brho (Sys.mk lam π₀ fun _ => Φ) r QR s) + κ := by
  have hex := exists_near_min h hr hζ hκ (Brho_KB h hr hs)
  unfold VAapx
  rw [dif_pos hex]
  exact hex.choose_spec

lemma VAapx_ok (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) {That : (ℕ → KM k) → ℝ} {ζ : ℝ}
    (hζ : ∀ A ∈ KA r QL, |Tout n lam π₀ r A - That A| ≤ ζ) {κ : ℝ} (hκ : 0 < κ) :
    VelOK r (VAapx (Sys.mk lam π₀ fun _ => Φ) r QL QR That κ) (trace QL) :=
  ⟨fun s hs => (VAapx_spec h hr hζ hκ hs).1.1, fun s hs l i j => by
    have := KA_entry (VAapx_spec h hr hζ hκ hs).1 l i j
    rwa [(VAapx_spec h hr hζ hκ hs).2.1] at this⟩

/-- **`thm:upper_brouwer` (c) for `R`-independent landscapes, with an approximately convex outer term**: if `𝖳_out` is
within `ζ` of a convex function on `𝒦_A`, then `𝔽_n(λ) ≤ 𝒮_{n,r}(λ) + err + 2ζ`. No fixed point and no continuity of
the convex function are needed. -/
theorem upper_approx (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) {ε om : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hW : ∀ s : State k, SEps r QL QR ε s → (Sys.mk lam π₀ fun _ => Φ).Wbr r s ≤ om)
    {That : (ℕ → KM k) → ℝ} {ζ : ℝ} (hC : ConvexOn ℝ (KA r QL) That)
    (hζ : ∀ A ∈ KA r QL, |Tout n lam π₀ r A - That A| ≤ ζ) :
    (Sys.mk lam π₀ fun _ => Φ).FF ≤ (Sys.mk lam π₀ fun _ => Φ).Snr r QL QR + errB n p r QL QR lam ε om + 2 * ζ := by
  set S := Sys.mk lam π₀ fun _ => Φ with hSdef
  obtain ⟨C, hCb⟩ := h.P_bdd (r := r)
  have hQL := h.hQL
  have hbdd : BddAbove ((fun B => sInf ((fun A => S.P r QR A B) '' KA r QL)) '' KB r QR) :=
    ⟨C, by
      rintro _ ⟨B, hB, rfl⟩
      exact (csInf_le (s := (fun A => S.P r QR A B) '' KA r QL) ⟨-C, by rintro _ ⟨A, hA, rfl⟩; exact neg_le_of_abs_le (hCb A hA B hB)⟩
        ⟨0, zero_KA hQL, rfl⟩).trans (le_of_abs_le (hCb 0 (zero_KA hQL) B hB))⟩
  have key : ∀ κ > 0, S.FF ≤ S.Snr r QL QR + errB n p r QL QR lam ε om + 2 * ζ + 3 * κ := by
    intro κ hκ
    obtain ⟨N, hN, hfol⟩ := follow_R_gen h hr hε hW hκ
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set VA := VAapx S r QL QR That κ with hVAdef
    set VB : State k → ℕ → KM k := fun s => Brho S r QR s with hVBdef
    have hVA : VelOK r VA (trace QL) := VAapx_ok h hr hζ hκ
    have core := hfol VA hVA (fun s hs => (VAapx_spec h hr hζ hκ hs).1.2)
    set Bb := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j with hBbdef
    set Ab := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j with hAbdef
    have hBb : Bb ∈ KB r QR := Bbar_KB h hr hε hN hVA
    have hst : ∀ j ∈ range N, IsState r (eSt VA VB (eps0 r ε) N j) := fun j hj =>
      eSt_state hN hVA (Brho_ok h hr) (eps0_mono hε) (Finset.mem_range.1 hj).le
    have hAj : ∀ j ∈ range N, eVA VA VB (eps0 r ε) N j ∈ KA r QL := fun j hj =>
      (VAapx_spec h hr hζ hκ (hst j hj)).1
    have hw : ∑ j ∈ range N, (N : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN'.ne']
    have hAb : Ab ∈ KA r QL :=
      (convex_KA QL).sum_mem (fun _ _ => inv_nonneg.2 hN'.le) hw hAj
    -- Jensen for `T̂`
    have hJ : That Ab ≤ (N : ℝ)⁻¹ * ∑ j ∈ range N, That (eVA VA VB (eps0 r ε) N j) := by
      have := hC.map_sum_le (t := range N) (w := fun _ => (N : ℝ)⁻¹)
        (p := fun j => eVA VA VB (eps0 r ε) N j) (fun _ _ => inv_nonneg.2 hN'.le) hw hAj
      rw [Finset.mul_sum]
      simpa only [smul_eq_mul] using this
    have hstep : ∀ A' ∈ KA r QL, ∀ j ∈ range N,
        That (eVA VA VB (eps0 r ε) N j) + Bfun lam r QR (eVA VA VB (eps0 r ε) N j) (eVB VA VB (eps0 r ε) N j) ≤
        Tout n lam π₀ r A' + Bfun lam r QR A' (eVB VA VB (eps0 r ε) N j) + ζ + κ := by
      intro A' hA' j hj
      have h1 := (VAapx_spec h hr hζ hκ (hst j hj)).2.2 A' hA'
      have h2 := abs_le.1 (hζ _ (trunc_KA hA'))
      have e : Tout n lam π₀ r (trunc r A') = Tout n lam π₀ r A' := Tout_trunc A'
      have h3 : That (eVA VA VB (eps0 r ε) N j) + Bfun lam r QR (eVA VA VB (eps0 r ε) N j)
          (eVB VA VB (eps0 r ε) N j) ≤ That (trunc r A') + Bfun lam r QR A' (eVB VA VB (eps0 r ε) N j) + κ := h1
      rw [e] at h2
      linarith [h2.1]
    have hfinal : ∀ A' ∈ KA r QL, S.FF - errB n p r QL QR lam ε om - 2 * ζ - 2 * κ ≤ S.P r QR A' Bb := by
      intro A' hA'
      have hsum := Finset.sum_le_sum fun j hj => hstep A' hA' j hj
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
        nsmul_eq_mul] at hsum
      have hBs := Bfun_sum_right (r := r) hN lam QR A' (fun j => eVB VA VB (eps0 r ε) N j)
      have hcore := (abs_le.1 core).2
      have e1 := eq_split h hr hAb.1 hBb.1
      have e2 := eq_split h hr hA'.1 hBb.1
      have hz := abs_le.1 (hζ _ hAb)
      have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN'.le)
      have h2 : (N : ℝ)⁻¹ * ((N : ℝ) * Tout n lam π₀ r A' + ∑ j ∈ range N, Bfun lam r QR A'
          (eVB VA VB (eps0 r ε) N j) + (N : ℝ) * ζ + (N : ℝ) * κ) = Tout n lam π₀ r A' +
          (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun lam r QR A' (eVB VA VB (eps0 r ε) N j) + ζ + κ := by
        field_simp
      rw [h2, mul_add] at h1
      unfold Sys.P
      rw [e2, hBs]
      change S.T r Ab Bb = _ at e1
      rw [e1] at hcore
      linarith
    have hle : S.FF - errB n p r QL QR lam ε om - 2 * ζ - 2 * κ ≤ sInf ((fun A => S.P r QR A Bb) '' KA r QL) :=
      le_csInf ⟨_, ⟨0, zero_KA hQL, rfl⟩⟩ (by rintro _ ⟨A', hA', rfl⟩; exact hfinal A' hA')
    have := le_csSup hbdd ⟨Bb, hBb, rfl⟩
    unfold Sys.Snr
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / 3) (by positivity)
  linarith

end Approx

end GaussianComparison.Cascade
