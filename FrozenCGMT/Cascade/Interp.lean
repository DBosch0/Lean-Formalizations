/-
Paper V, `sec:interp`: the interpolation (`lem:sumrule`, `lem:onesided`, `lem:skew_vanish`).

**Status.** `lem_sumrule_a`, `lem_sumrule_b` and `lem_onesided` are proved. `lem_skew_vanish` and `lem_skew_vanish_theta` are
stubs (`sorry`). See `docs/paper5.md`.

Formulation.
* `Sys.Rem s A B l` is `𝖱_l = E⟨⟨Γ_L¹² − A_l, Γ_R¹² − B_l⟩_F⟩_l` at the state `s`; `Sys.W`, `Sys.Wbr` are `W`, `W_br`.
* *Paths of states* (`lem:sumrule` (a)) are Lipschitz on `[0,1]`, entry by entry, and `A`, `B` are their derivatives at
  almost every `t`. The condition `ḃ_r ≡ Q_R` is `b_r(t) = b_r(0) + tQ_R`.
* `lem:skew_vanish` is stated in the generality of the paper (`eq:genGibbs`): marks `ω_u ∈ M` with laws depending on
  the depth, a function `S(R)` of `R` and of the root mark, and a retained cascade field `y_γ ∈ ℝ^{N×k}` with
  covariance `Σ_{γ∧γ'}` per row, whose marks are the second component of `M × (Fin N × Fin k → ℝ)`.
* `𝔖_ε` is `SEps`, and `θ_p` is `thetaP`.
-/
import FrozenCGMT.Cascade.PathInt

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

variable {n p k r : ℕ}

/-! ### The sum rule -/

/-- `𝖱_l = E⟨⟨Γ_L¹² − A_l, Γ_R¹² − B_l⟩_F⟩_l`. -/
def Sys.Rem (S : Sys n p k) (r : ℕ) (s : State k) (A B : ℕ → KM k) (l : ℕ) : ℝ :=
  S.lev r s l fun x y => frob (S.ovLL s x y - A l) (ovRR x y - B l)

section Rem

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma Sys.Good.Rem_n (h : S.Good QL QR SR) (s : State k) (A B : ℕ → KM k) (l : ℕ) :
    S.Rem r s A B l = Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y =>
      frob (S.GLn SR s x y - A l) (GRn SR x y - B l) :=
  h.lev_n s l fun x y hx hy => by rw [GRn_eq hx hy, S.GLn_eq s hx hy]

/-- `𝖱_l = E⟨⟨Γ_L, Γ_R⟩⟩_l − ⟨ℓ_l, B_l⟩ − ⟨A_l, ρ_l⟩ + ⟨A_l, B_l⟩`. -/
lemma Sys.Good.Rem_expand (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) (A B : ℕ → KM k) {l : ℕ}
    (hl : l ≤ r) : S.Rem r s A B l = (S.lev r s l fun x y => frob (S.ovLL s x y) (ovRR x y)) - frob (S.ell r s l) (B l) -
      frob (A l) (S.rho r s l) + frob (A l) (B l) := by
  have := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  rw [h.Rem_n, hH.lev_frob_expand (expMom_mkL n p k) h.outer.nz hl (hC s) hD, h.rho_eq, h.ell_eq,
    h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y) (GRn SR x y)) fun x y hx hy => by
      rw [GRn_eq hx hy, S.GLn_eq s hx hy]]

end Rem

/-- **`lem:sumrule` (a)** (`eq:sumrule`). Along Lipschitz paths of monotone tuples with `ḃ_r ≡ Q_R`, `A = ȧ`, `B = ḃ`,
`F(0;a(0),b(0)) = 𝖳[a(1),b(1)] + ∫₀¹ ℬ(A,B) dt + (λ/2) ∫₀¹ δ Σ_l 𝖱_l dt`. -/
theorem lem_sumrule_a {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hr : 1 ≤ r)
    {a b A B : ℝ → ℕ → KM k} (ha : LipPath r a A) (hb : LipPath r b B)
    (hbr : ∀ t ∈ Set.Icc (0 : ℝ) 1, b t r = b 0 r + t • QR) :
    S.F r (0, a 0, b 0) = S.T r (a 1) (b 1) + (∫ t in (0 : ℝ)..1, Bfun S.lam r QR (A t) (B t)) +
      S.lam / 2 * ∫ t in (0 : ℝ)..1, dl r * ∑ l ∈ range (r + 1), S.Rem r (t, a t, b t) (A t) (B t) l := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hlam := h.hlam
  obtain ⟨i1, e1⟩ := h.integral_path hr ha hb hbr
  have i2 := Bfun_integrable ha hb S.lam QR
  -- the integrands, at almost every time
  have key : ∀ t ∈ Set.Ioc (0 : ℝ) 1, S.lam / 2 * (dl r * ∑ l ∈ range (r + 1), S.Rem r (t, a t, b t) (A t) (B t) l) =
      (S.lam * n)⁻¹ * S.dval r QR (t, a t, b t) 1 (A t) (B t) - Bfun S.lam r QR (A t) (B t) := fun t ht => by
    have e2 : ∀ l ∈ range (r + 1), S.Rem r (t, a t, b t) (A t) (B t) l = frob (A t l) (B t l) -
        (frob (A t l) (S.rho r (t, a t, b t) l) + frob (B t l) (S.ell r (t, a t, b t) l) - 1 * S.LR r (t, a t, b t) l) :=
      fun l hl => by
        have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
        rw [h.Rem_expand (s := (t, a t, b t)) ⟨ht.1.le, ht.2⟩ (A t) (B t) hlr, Sys.LR, frob_comm (S.ell r _ l)]; ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Sys.dval_eq, Bfun]
    field_simp
    ring
  have i3 : IntegrableOn (fun t => S.lam / 2 * (dl r * ∑ l ∈ range (r + 1), S.Rem r (t, a t, b t) (A t) (B t) l))
      (Set.Ioc 0 1) :=
    ((i1.const_mul _).sub i2).congr ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (key t ht).symm)
  have e3 : S.F r (0, a 0, b 0) - S.T r (a 1) (b 1) = (S.lam * n)⁻¹ * (S.CC r (1, a 1, b 1) - S.CC r (0, a 0, b 0)) := by
    simp only [Sys.T, Sys.F, Sys.CC]; ring
  have e4 : (∫ t in (0 : ℝ)..1, Bfun S.lam r QR (A t) (B t)) +
      S.lam / 2 * ∫ t in (0 : ℝ)..1, dl r * ∑ l ∈ range (r + 1), S.Rem r (t, a t, b t) (A t) (B t) l =
      (S.lam * n)⁻¹ * ∫ t in (0 : ℝ)..1, S.dval r QR (t, a t, b t) 1 (A t) (B t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
    rw [← integral_add i2 i3]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [key t ht]; ring
  rw [e1] at e3
  linarith

/-- **`lem:sumrule` (b)**: for monotone `a`, `b`, `e`, `0 ≤ 𝔽_n(λ) − F(0;e,0) ≤ (λ/2)⟨e_r,Q_R⟩` and
`0 ≤ 𝖳[a,b] − 𝖳[a+e,b] ≤ (λ/2)⟨e_r,Q_R⟩`. -/
theorem lem_sumrule_b {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hr : 1 ≤ r)
    {a b e : ℕ → KM k} (ha : MonoT r a) (hb : MonoT r b) (he : MonoT r e) :
    (0 ≤ S.FF - S.F r (0, e, 0) ∧ S.FF - S.F r (0, e, 0) ≤ S.lam / 2 * frob (e r) QR) ∧
      0 ≤ S.T r a b - S.T r (a + e) b ∧ S.T r a b - S.T r (a + e) b ≤ S.lam / 2 * frob (e r) QR := by
  have h0 : MonoT r (0 : ℕ → KM k) := by
    refine ⟨Matrix.PosSemidef.zero, fun l _ => ?_⟩
    simpa using Matrix.PosSemidef.zero
  have h1 := h.F_cost hr (t := 0) ⟨le_rfl, zero_le_one⟩ h0 h0 he
  have h2 := h.F_cost hr (t := 1) ⟨zero_le_one, le_rfl⟩ ha hb he
  rw [zero_add, h.F_zero] at h1
  exact ⟨h1, h2⟩

/-! ### Velocities that follow one overlap -/

/-- `W = δ Σ_l E⟨‖Γ_R¹² − ρ_l‖_F²⟩_l`. -/
def Sys.W (S : Sys n p k) (r : ℕ) (s : State k) : ℝ :=
  dl r * ∑ l ∈ range (r + 1), S.lev r s l fun x y =>
    frob (ovRR x y - S.rho r s l) (ovRR x y - S.rho r s l)

/-- `W_br = δ Σ_l Ẽ‖S_l − ρ_l‖_F²`. -/
def Sys.Wbr (S : Sys n p k) (r : ℕ) (s : State k) : ℝ :=
  dl r * ∑ l ∈ range (r + 1), S.lev r s l fun x _ =>
    frob (S.Scond r s l x.1 - S.rho r s l) (S.Scond r s l x.1 - S.rho r s l)

/-- `c_l = E⟨⟨Γ_L¹² − ℓ_l, Γ_R¹² − ρ_l⟩_F⟩_l`. -/
def Sys.cl (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) : ℝ := S.Rem r s (S.ell r s) (S.rho r s) l

section OneSided

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma Sys.lev_nonneg (S : Sys n p k) (s : State k) (l : ℕ) {F : Rep n p k r → Rep n p k r → ℝ} (hF : ∀ x y, 0 ≤ F x y) :
    0 ≤ S.lev r s l F := by
  unfold Sys.lev
  exact lev_nonneg_of _ _ l hF

/-- `√` of the average is at least the average of `√`, with the weights `δ`. -/
lemma avg_sqrt_le {f : ℕ → ℝ} (hf : ∀ l ∈ range (r + 1), 0 ≤ f l) :
    dl r * ∑ l ∈ range (r + 1), √(f l) ≤ √(dl r * ∑ l ∈ range (r + 1), f l) := by
  have hd := dl_pos r
  have hd1 : dl r * ((r : ℝ) + 1) = 1 := by unfold dl; field_simp
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := range (r + 1)) (f := fun l => √(f l))
  rw [Finset.card_range, Finset.sum_congr rfl fun l hl => Real.sq_sqrt (hf l hl)] at h1
  push_cast at h1
  calc (dl r * ∑ l ∈ range (r + 1), √(f l)) ^ 2 = dl r ^ 2 * (∑ l ∈ range (r + 1), √(f l)) ^ 2 := by ring
    _ ≤ dl r ^ 2 * (((r : ℝ) + 1) * ∑ l ∈ range (r + 1), f l) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = dl r * ((r : ℝ) + 1) * (dl r * ∑ l ∈ range (r + 1), f l) := by ring
    _ = _ := by rw [hd1, one_mul]

/-- `|c_l| ≤ tr Q_L √E⟨‖Γ_R − ρ_l‖²⟩_l`. -/
lemma Sys.Good.cl_le (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) :
    |S.cl r s l| ≤ trace QL * √(S.lev r s l fun x y => frob (ovRR x y - S.rho r s l) (ovRR x y - S.rho r s l)) := by
  have := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  have hP := expMom_mkL n p k
  set ρ := S.rho r s l
  -- the mean of `Γ_L` may be dropped
  have e1 : S.cl r s l = Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y =>
      frob (S.GLn SR s x y) (GRn SR x y - ρ) := by
    have h1 := hH.lev_frob_expand hP h.outer.nz hl (hC s) hD (S.ell r s l) ρ
    have h2 := hH.lev_frob_expand hP h.outer.nz hl (hC s) hD 0 ρ
    rw [← h.rho_eq, ← h.ell_eq] at h1 h2
    simp only [sub_zero] at h2
    have z : ∀ B : KM k, frob 0 B = 0 := fun B => by simp [frob]
    simp only [z] at h2
    rw [Sys.cl, h.Rem_n, h1, h2]; ring
  have hD' : ∃ D', ∀ i j, PB D' fun x y : Rep n p k r => (GRn SR x y - ρ) i j := by
    refine ⟨D + ∑ i, ∑ j, |ρ i j|, fun i j => ?_⟩
    have h1 := (hD i j).sub_const (ρ i j)
    refine ⟨h1.1, fun x y => (h1.2 x y).trans (add_le_add le_rfl ?_)⟩
    rw [abs_neg]
    exact (Finset.single_le_sum (f := fun j => |ρ i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |ρ i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i))
  obtain ⟨D', hD'⟩ := hD'
  have hu2 := PB.frob hD' hD'
  set E := ∑ _i : Fin k, ∑ _j : Fin k, D' * D'
  have hu : PB √E fun x y : Rep n p k r => √(frob (GRn SR x y - ρ) (GRn SR x y - ρ)) :=
    ⟨hu2.1.sqrt, fun x y => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hu2.2 x y))⟩
  have key := hH.lev_abs_le_sqrt hP h.outer.nz hl (PB.frob (hC s) hD') hu h.trQL fun x y => by
    refine (abs_frob_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact Real.sqrt_le_iff.2 ⟨h.trQL, h.frob_GLn s x y⟩
  simp only [Real.sq_sqrt (frob_self_nonneg _)] at key
  rw [e1, h.lev_n s l (F' := fun x y => frob (GRn SR x y - ρ) (GRn SR x y - ρ)) fun x y hx hy => by rw [GRn_eq hx hy]]
  exact key

lemma frob_zero_left (B : KM k) : frob 0 B = 0 := by simp [frob]
lemma frob_zero_right (B : KM k) : frob B 0 = 0 := by simp [frob]

/-- `cl_le`, with the averages given a name. -/
lemma Sys.Good.cl_le' (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) : ∃ w : ℕ → ℝ,
    (∀ l ∈ range (r + 1), 0 ≤ w l) ∧ (∀ l ∈ range (r + 1), |S.cl r s l| ≤ trace QL * √(w l)) ∧
      S.W r s = dl r * ∑ l ∈ range (r + 1), w l := by
  refine ⟨fun l => S.lev r s l fun x y => frob (ovRR x y - S.rho r s l) (ovRR x y - S.rho r s l), ?_, ?_, ?_⟩
  · intro l _
    exact S.lev_nonneg s l fun x y => frob_self_nonneg _
  · intro l hl
    exact h.cl_le hs (by have := Finset.mem_range.1 hl; omega)
  · unfold Sys.W; rfl

end OneSided

/-- **`lem:onesided`** (following one side), `eq:Rc`: `𝖱_l = c_l + ⟨ℓ_l − A_l, ρ_l − B_l⟩_F` and
`δ Σ_l |c_l| ≤ tr Q_L √W`. If `A_l = ℓ_l` for all `l`, then `δ Σ_l |𝖱_l| ≤ tr Q_L √W`, whatever `B` is. If `B_l = ρ_l`
for `l < r` and `B_r = Q_R`, then `δ Σ_l |𝖱_l| ≤ tr Q_L (√W + δ tr Q_R)`, whatever `A ∈ 𝒦_A` is. -/
theorem lem_onesided {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hr : 1 ≤ r)
    {s : State k} (hs : IsState r s) :
    (∀ A B : ℕ → KM k, ∀ l ≤ r,
      S.Rem r s A B l = S.cl r s l + frob (S.ell r s l - A l) (S.rho r s l - B l)) ∧
    dl r * ∑ l ∈ range (r + 1), |S.cl r s l| ≤ trace QL * √(S.W r s) ∧
    (∀ A B : ℕ → KM k, (∀ l ≤ r, A l = S.ell r s l) →
      dl r * ∑ l ∈ range (r + 1), |S.Rem r s A B l| ≤ trace QL * √(S.W r s)) ∧
    ∀ A ∈ KA r QL, ∀ B : ℕ → KM k, (∀ l < r, B l = S.rho r s l) → B r = QR →
      dl r * ∑ l ∈ range (r + 1), |S.Rem r s A B l| ≤ trace QL * (√(S.W r s) + dl r * trace QR) := by
  have hd := (dl_pos r).le
  have hle : ∀ l ∈ range (r + 1), l ≤ r := fun l hl => by have := Finset.mem_range.1 hl; omega
  have h1 : ∀ A B : ℕ → KM k, ∀ l ≤ r,
      S.Rem r s A B l = S.cl r s l + frob (S.ell r s l - A l) (S.rho r s l - B l) := fun A B l hl => by
    rw [Sys.cl, h.Rem_expand hs.1 A B hl, h.Rem_expand hs.1 _ _ hl]
    simp only [frob_sub_left, frob_sub_right]; ring
  have h2 : dl r * ∑ l ∈ range (r + 1), |S.cl r s l| ≤ trace QL * √(S.W r s) := by
    obtain ⟨w, hw0, hcl, hW⟩ := h.cl_le' (r := r) hs.1
    rw [hW]
    calc dl r * ∑ l ∈ range (r + 1), |S.cl r s l| ≤ dl r * ∑ l ∈ range (r + 1), trace QL * √(w l) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcl) hd
      _ = trace QL * (dl r * ∑ l ∈ range (r + 1), √(w l)) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (avg_sqrt_le hw0) h.trQL
  refine ⟨h1, h2, fun A B hA => ?_, fun A hA B hB hBr => ?_⟩
  · refine le_of_eq_of_le ?_ h2
    have e : ∀ l ∈ range (r + 1), |S.Rem r s A B l| = |S.cl r s l| := fun l hl => by
      rw [h1 A B l (hle l hl), hA l (hle l hl), sub_self, frob_zero_left, add_zero]
    rw [Finset.sum_congr rfl e]
  · obtain ⟨-, hρ, hℓ⟩ := lem_cascade_iii h hr hs
    have hz : ∀ l < r, S.Rem r s A B l = S.cl r s l := fun l hl => by
      rw [h1 A B l hl.le, hB l hl, sub_self, frob_zero_right, add_zero]
    -- the last level
    have b1 : frob (S.ell r s r - A r) (S.ell r s r - A r) ≤ trace QL ^ 2 := by
      refine frob_le_trace ?_ ?_
      · have := hℓ.2.add (hA.1.psd r le_rfl)
        convert this using 1; abel
      · have := hA.2.add (hℓ.1.psd r le_rfl)
        convert this using 1; abel
    have b2 : frob (S.rho r s r - B r) (S.rho r s r - B r) ≤ trace QR ^ 2 := by
      rw [hBr]
      refine frob_le_trace ?_ ?_
      · have := hρ.2.add h.hQR
        convert this using 1; abel
      · convert hρ.1.psd r le_rfl using 1; abel
    have b3 : |S.Rem r s A B r| ≤ |S.cl r s r| + trace QL * trace QR := by
      rw [h1 A B r le_rfl]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_frob_le _ _).trans ?_))
      exact mul_le_mul (Real.sqrt_le_iff.2 ⟨h.trQL, b1⟩) (Real.sqrt_le_iff.2 ⟨h.trQR, b2⟩) (Real.sqrt_nonneg _) h.trQL
    have b4 : ∑ l ∈ range (r + 1), |S.Rem r s A B l| ≤ ∑ l ∈ range (r + 1), |S.cl r s l| + trace QL * trace QR := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl fun l hl => by rw [hz l (Finset.mem_range.1 hl)]]
      linarith
    have := mul_le_mul_of_nonneg_left b4 hd
    rw [mul_add] at this ⊢
    linarith

/-! ### Thermal and skew overlaps -/

section Skew

variable {M Sp : Type*} [MeasurableSpace M] [MeasurableSpace Sp] {N : ℕ}

/-- The marks of `lem:skew_vanish`: the general mark, and a standard Gaussian `N × k` matrix for the retained field. -/
abbrev SkMark (M : Type*) (N k : ℕ) := M × (Fin N × Fin k → ℝ)

/-- The law of these marks at depth `l`. -/
def skLaw (P : ℕ → Measure M) (N k : ℕ) (l : ℕ) : Measure (SkMark M N k) := (P l).prod (gaussV (E := Fin N × Fin k) 1)

/-- The retained field `y_γ ∈ ℝ^{N×k}`, with i.i.d. rows of covariance `Σ_{γ∧γ'}`. -/
def skField (Sg : ℕ → KM k) (ω : Branch (SkMark M N k) r) : Mat N k :=
  ∑ l : Fin (r + 1), Xof (ω l).2 * msq (Sg l - prevM Sg l)

/-- The exponent `H_γ(R) + tr(y_γᵀS(R))` of `eq:genGibbs`. -/
def skH (H : Branch M r → Sp → ℝ) (Sm : M → Sp → Mat N k) (Sg : ℕ → KM k) (ω : Branch (SkMark M N k) r) (R : Sp) : ℝ :=
  H (fun l => (ω l).1) R + trace ((skField Sg ω)ᵀ * Sm (ω 0).1 R)

/-- `Γ¹² = S(R¹)ᵀS(R²)/N`. -/
def skOv (Sm : M → Sp → Mat N k) (x y : Branch (SkMark M N k) r × Sp) : KM k :=
  cg (N : ℝ) (Sm (x.1 0).1 x.2) (Sm (y.1 0).1 y.2)

/-- `S_l = Ẽ[Γ¹² | 𝒢_l]`. -/
def skCond (P : ℕ → Measure M) (π₀ : Measure Sp) (H : Branch M r → Sp → ℝ) (Sm : M → Sp → Mat N k) (Sg : ℕ → KM k)
    (l : ℕ) (ω : Branch (SkMark M N k) r) : KM k :=
  Matrix.of fun i j => condPair (skLaw P N k) π₀ (skH H Sm Sg) l (fun x y => skOv Sm x y i j) ω

/-- **`lem:skew_vanish`** (`eq:skew_vanish`; thermal and skew overlaps). If `‖S(R)‖_F² ≤ N C_S` and
`Σ_l − Σ_{l−1} ⪰ μδ I_k` for `1 ≤ l ≤ r`, `μ > 0`, then
`E⟨‖skw Γ¹²‖²⟩ ≤ δ Σ_l E⟨‖Γ¹² − S_l‖²⟩_l ≤ 5 √k C_S² [(μ N C_S)^{−1/3} + (2δ)^{1/3}]`.
No smoothness, convexity or symmetry is assumed, and no synchronization. -/
theorem lem_skew_vanish (hr : 1 ≤ r) (hN : 0 < N) (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l))
    (π₀ : Measure Sp) [IsFiniteMeasure π₀] (hπ : π₀ ≠ 0) {H : Branch M r → Sp → ℝ}
    (hH : Measurable (Function.uncurry H)) {Sm : M → Sp → Mat N k} (hSm : Measurable (Function.uncurry Sm))
    {CS μ : ℝ} (hCS : 0 < CS) (hμ : 0 < μ) (hS : ∀ m R, frob (Sm m R) (Sm m R) ≤ N * CS)
    {Sg : ℕ → KM k} (hSg : MonoT r Sg) (hinc : ∀ l < r, (Sg (l + 1) - Sg l - (μ * dl r) • (1 : KM k)).PosSemidef)
    (hfin : RecFin (skLaw P N k) π₀ (skH H Sm Sg)) :
    (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun _ x y => frob (skewPart (skOv Sm x y)) (skewPart (skOv Sm x y))) ≤
      (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun l x y =>
        frob (skOv Sm x y - skCond P π₀ H Sm Sg l x.1) (skOv Sm x y - skCond P π₀ H Sm Sg l x.1)) ∧
    (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun l x y =>
        frob (skOv Sm x y - skCond P π₀ H Sm Sg l x.1) (skOv Sm x y - skCond P π₀ H Sm Sg l x.1)) ≤
      5 * √k * CS ^ 2 * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ)) := by
  sorry

end Skew

/-- The class `𝔖_ε` of states: `a_0 ⪰ εI`, `a_l − a_{l−1} ⪰ εδI`, `a_r ⪯ Q_L + 2εI`, `b` monotone, `b_r = tQ_R`. -/
structure SEps (r : ℕ) (QL QR : KM k) (ε : ℝ) (s : State k) : Prop where
  t : s.1 ∈ Set.Icc (0 : ℝ) 1
  a0 : (s.2.1 0 - ε • (1 : KM k)).PosSemidef
  ainc : ∀ l < r, (s.2.1 (l + 1) - s.2.1 l - (ε * dl r) • (1 : KM k)).PosSemidef
  ar : (QL + (2 * ε) • (1 : KM k) - s.2.1 r).PosSemidef
  b : MonoT r s.2.2
  br : s.2.2 r = s.1 • QR

/-- `θ_p = 5 √k (tr Q_R)² [(λ²αεp tr Q_R)^{−1/3} + (2δ)^{1/3}]`, with `α = n/p`. -/
def thetaP (n p r : ℕ) (QR : KM k) (lam ε : ℝ) : ℝ :=
  5 * √k * trace QR ^ 2 *
    ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ))

/-- **`lem:skew_vanish`**, `eq:thetap`: on `𝔖_ε`, at every `λ` and for every landscape, `W_br ≤ W ≤ W_br + θ_p`. -/
theorem lem_skew_vanish_theta {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR)
    (hr : 1 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k} (hs : SEps r QL QR ε s) :
    S.Wbr r s ≤ S.W r s ∧ S.W r s ≤ S.Wbr r s + thetaP n p r QR S.lam ε := by
  sorry

end FrozenCGMT.Cascade
