/-
Paper V, `lem:functionals` (a) for `ψ_f`: the extension from step paths to `𝒬`.

* `psiStep_dist`: for monotone tuples of any depths `R, R'`, `|ψ_f(a) − ψ_f(b)| ≤ ∫₀¹ ‖a(s) − b(s)‖_F ds` for the
  step paths. Both depths are refined to `N + 1 = (R+1)(R'+1)` (`psiStep_refine`) and compared there
  (`psiStep_lip`); for step paths of depth dividing `N + 1` the integral is the Riemann sum (`integral_floor`).
* Approximation by samples: for a monotone path with `tr q ≤ T`, the left samples `q(lδ)` satisfy
  `‖q(s) − q(lδ)‖_F ≤ k tr(q(s) − q(lδ))`, and the trace increments telescope, so the error is `≤ k δ (T − tr q(0))`.
  No continuity of `q` is used for this, only monotonicity.
* Hence `ψ_f(q_r)` is Cauchy (limit `psiF`), depth-independent on step paths, and `1`-Lipschitz in `∫‖·‖_F`
  (`lem_functionals_a_psi`); measurability of `s ↦ ‖q(s) − q'(s)‖_F` comes from monotonicity of the quadratic
  forms `vᵀq(s)v` and polarisation.
-/
import GaussianComparison.Cascade.PsiLip

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-! ### Matrix facts -/

lemma nF_nonneg' (A : KM k) : 0 ≤ nF A := Real.sqrt_nonneg _

lemma nF_sq' (A : KM k) : nF A ^ 2 = frob A A := Real.sq_sqrt (frob_self_nonneg A)

lemma nF_add' (A B : KM k) : nF (A + B) ≤ nF A + nF B := by
  have hab : |frob A B| ≤ nF A * nF B := by
    unfold nF
    rw [← Real.sqrt_mul (frob_self_nonneg A)]
    refine Real.abs_le_sqrt ?_
    simp only [frob, ← Finset.sum_product', ← pow_two]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg (nF_nonneg' _) (nF_nonneg' _)) |>.2
  have h := (abs_le.1 hab).2
  rw [nF_sq']
  have e : frob (A + B) (A + B) = frob A A + frob B B + 2 * frob A B := by
    simp only [frob, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, add_sq, nF_sq', nF_sq']; linarith

/-- The trace. -/
def trK (A : KM k) : ℝ := ∑ i, A i i

lemma nF_le_sumabs (A : KM k) : nF A ≤ ∑ i, ∑ j, |A i j| := by
  unfold nF frob
  rw [Real.sqrt_le_left]
  · have h0 : ∀ i, 0 ≤ ∑ j, |A i j| := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ∑ i, ∑ a, A i a * A i a = ∑ i, ∑ a, |A i a| ^ 2 := by
          simp only [sq_abs, ← pow_two]
      _ ≤ ∑ i, (∑ a, |A i a|) ^ 2 := Finset.sum_le_sum fun i _ =>
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      _ ≤ (∑ i, ∑ j, |A i j|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => h0 i
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma psd_symm {A : KM k} (h : A.PosSemidef) (i j : Fin k) : A i j = A j i := by
  have := congrFun (congrFun h.isHermitian.eq j) i
  simpa [Matrix.conjTranspose_apply] using this

lemma psd_diag_nonneg {A : KM k} (h : A.PosSemidef) (i : Fin k) : 0 ≤ A i i := by
  have := h.dotProduct_mulVec_nonneg (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this

lemma quad_two (A : KM k) {i j : Fin k} (hij : i ≠ j) (c d : ℝ) :
    star (Pi.single i c + Pi.single j d : Fin k → ℝ) ⬝ᵥ (A *ᵥ (Pi.single i c + Pi.single j d)) =
      c * c * A i i + c * d * A i j + d * c * A j i + d * d * A j j := by
  simp only [star_trivial, dotProduct_add, add_dotProduct, Matrix.mulVec_add, Matrix.mulVec_single,
    single_dotProduct, dotProduct_single, Pi.single_apply]
  simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- `|A_ij| ≤ (A_ii + A_jj)/2` for `A ⪰ 0`. -/
lemma psd_abs_le {A : KM k} (h : A.PosSemidef) (i j : Fin k) : |A i j| ≤ (A i i + A j j) / 2 := by
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (psd_diag_nonneg h i)]; ring_nf; rfl
  have hs := psd_symm h i j
  have h1 := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := h.dotProduct_mulVec_nonneg (Pi.single i (-1) + Pi.single j 1)
  rw [quad_two A hij] at h1 h2
  rw [abs_le]; constructor <;> nlinarith

lemma nF_le_tr {A : KM k} (h : A.PosSemidef) : nF A ≤ k * trK A := by
  refine (nF_le_sumabs A).trans ?_
  calc ∑ i, ∑ j, |A i j| ≤ ∑ i : Fin k, ∑ j : Fin k, (A i i + A j j) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => psd_abs_le h i j
    _ = k * trK A := by
        simp only [trK, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
        ring

/-- `‖A − B‖_F ≤ k (tr A + tr B)` for `A, B ⪰ 0`. -/
lemma nF_sub_le_tr {A B : KM k} (hA : A.PosSemidef) (hB : B.PosSemidef) : nF (A - B) ≤ k * (trK A + trK B) := by
  have h := nF_add' A (-B)
  rw [← sub_eq_add_neg] at h
  have hn : nF (-B) = nF B := by unfold nF frob; simp
  rw [hn] at h
  have := nF_le_tr hA
  have := nF_le_tr hB
  nlinarith

lemma trK_sub (A B : KM k) : trK (A - B) = trK A - trK B := by
  simp only [trK, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma trK_nonneg {A : KM k} (h : A.PosSemidef) : 0 ≤ trK A := Finset.sum_nonneg fun i _ => psd_diag_nonneg h i

/-! ### Integrals of step functions -/

lemma zt_succ_sub (N l : ℕ) : zt N (l + 1) - zt N l = dl N := by simp only [zt]; push_cast; ring

lemma zt_le_succ (N l : ℕ) : zt N l ≤ zt N (l + 1) := by linarith [zt_succ_sub N l, dl_pos N]

lemma zt_last (N : ℕ) : zt N (N + 1) = 1 := by
  simp only [zt, dl]; push_cast; field_simp

lemma floor_piece {N l : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (zt N l) (zt N (l + 1))) : ⌊s * (N + 1)⌋₊ = l := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have e : ∀ j : ℕ, zt N j * (N + 1) = j := fun j => by simp only [zt, dl]; field_simp
  have h1 := mul_lt_mul_of_pos_right hs.1 hN
  have h2 := mul_lt_mul_of_pos_right hs.2 hN
  rw [e] at h1 h2
  rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])]
  push_cast at h2
  exact ⟨h1.le, h2⟩

lemma ii_piece (g : ℕ → ℝ) (N l : ℕ) :
    IntervalIntegrable (fun s : ℝ => g ⌊s * (N + 1)⌋₊) volume (zt N l) (zt N (l + 1)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (zt_le_succ N l)]
  exact (integrableOn_const (C := g l) measure_Ioo_lt_top.ne).congr_fun (fun s hs => by rw [floor_piece hs]) measurableSet_Ioo

lemma integral_piece (g : ℕ → ℝ) (N l : ℕ) :
    ∫ s in zt N l..zt N (l + 1), g ⌊s * (N + 1)⌋₊ = dl N * g l := by
  rw [intervalIntegral.integral_of_le (zt_le_succ N l), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => g l) (fun s hs => by rw [floor_piece hs]),
    setIntegral_const, Real.volume_real_Ioo_of_le (zt_le_succ N l), smul_eq_mul, zt_succ_sub]

lemma ii_floor (g : ℕ → ℝ) (N : ℕ) : IntervalIntegrable (fun s : ℝ => g ⌊s * (N + 1)⌋₊) volume 0 1 := by
  have := IntervalIntegrable.trans_iterate (a := zt N) (n := N + 1) fun l _ => ii_piece g N l
  rwa [zt_last, show zt N 0 = 0 by simp [zt]] at this

/-- The integral of a step function of mesh `δ = 1/(N+1)` is its Riemann sum. -/
lemma integral_floor (g : ℕ → ℝ) (N : ℕ) :
    ∫ s in (0 : ℝ)..1, g ⌊s * (N + 1)⌋₊ = dl N * ∑ l ∈ range (N + 1), g l := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := zt N) (n := N + 1)
    (f := fun s : ℝ => g ⌊s * (N + 1)⌋₊) (μ := volume) fun l _ => ii_piece g N l
  rw [zt_last, show zt N 0 = 0 by simp [zt]] at this
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => integral_piece g N l

/-! ### Step paths of different depths -/

lemma MonoT.sub_psd {r : ℕ} {a : ℕ → KM k} (h : MonoT r a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) :
    (a j - a i).PosSemidef :=
  MonoT.le_last (r := j) ⟨h.zero, fun l hl => h.step l (by omega)⟩ hij

lemma MonoT.rfq {R N M : ℕ} {a : ℕ → KM k} (h : MonoT R a) (hM : 1 ≤ M) (hN : N + 1 = (R + 1) * M) :
    MonoT N (rfq M a) := by
  refine ⟨by simpa [GaussianComparison.Cascade.rfq] using h.zero, fun l hl => ?_⟩
  simp only [GaussianComparison.Cascade.rfq]
  refine h.sub_psd (Nat.div_le_div_right (by omega)) ?_
  have : (l + 1) / M < R + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [← hN]; omega)
  omega

lemma floor_refine {R R' N : ℕ} (hN : N + 1 = (R + 1) * (R' + 1)) {s : ℝ} :
    ⌊s * (R + 1)⌋₊ = ⌊s * (N + 1)⌋₊ / (R' + 1) := by
  have hc : ((N : ℝ) + 1) = ((R : ℝ) + 1) * ((R' : ℝ) + 1) := by exact_mod_cast hN
  have e : s * (R + 1) = s * (N + 1) / ((R' + 1 : ℕ) : ℝ) := by
    rw [hc]; push_cast; field_simp
  rw [e, Nat.floor_div_natCast]

lemma stp_refine {R R' N : ℕ} (hN : N + 1 = (R + 1) * (R' + 1)) (a : ℕ → KM k) (s : ℝ) :
    stp R a s = rfq (R' + 1) a ⌊s * (N + 1)⌋₊ := by
  simp only [stp, GaussianComparison.Cascade.rfq, floor_refine hN]

/-- `∫‖a − b‖_F` for step paths of depths `R, R'` is the Riemann sum on the common refinement. -/
lemma L1d_stp {R R' N : ℕ} (hN : N + 1 = (R + 1) * (R' + 1)) (a b : ℕ → KM k) :
    L1d (stp R a) (stp R' b) = dl N * ∑ l ∈ range (N + 1), nF (rfq (R' + 1) a l - rfq (R + 1) b l) := by
  have hN' : N + 1 = (R' + 1) * (R + 1) := by rw [hN]; ring
  unfold L1d
  rw [← integral_floor (fun l => nF (rfq (R' + 1) a l - rfq (R + 1) b l)) N]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [stp_refine hN a s, stp_refine hN' b s]

/-- **`ψ_f` is `1`-Lipschitz across depths**: `|ψ_f(a) − ψ_f(b)| ≤ ∫₀¹ ‖a(s) − b(s)‖_F ds` for the step paths of
monotone tuples of any depths. -/
theorem psiStep_dist {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {R R' : ℕ} {a b : ℕ → KM k} (ha : MonoT R a) (hb : MonoT R' b) :
    |psiStep V μ f R a - psiStep V μ f R' b| ≤ L1d (stp R a) (stp R' b) := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = (R + 1) * (R' + 1) := ⟨(R + 1) * (R' + 1) - 1, by
    have : 1 ≤ (R + 1) * (R' + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega⟩
  have hN' : N + 1 = (R' + 1) * (R + 1) := by rw [hN]; ring
  rw [← psiStep_refine hV hU f a (by omega) hN, ← psiStep_refine hV hU f b (by omega) hN', L1d_stp hN]
  exact psiStep_lip hV hU f (ha.rfq (by omega) hN) (hb.rfq (by omega) hN')

/-! ### Approximation by samples -/

/-- A monotone path in `𝕊_k^+` on `[0,1)` with `tr q ≤ T`. -/
structure WPath (q : ℝ → KM k) (T : ℝ) : Prop where
  psd : ∀ s ∈ Set.Ico (0 : ℝ) 1, (q s).PosSemidef
  mono : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, s ≤ t → (q t - q s).PosSemidef
  tr : ∀ s ∈ Set.Ico (0 : ℝ) 1, trK (q s) ≤ T

/-- The trace, set to `T` at `s ≥ 1`. -/
def psT (q : ℝ → KM k) (T s : ℝ) : ℝ := if s < 1 then trK (q s) else T

/-- The trace increment on the `l`-th cell of mesh `δ = 1/(R+1)`. -/
def gR (q : ℝ → KM k) (T : ℝ) (R l : ℕ) : ℝ := psT q T (zt R (l + 1)) - psT q T (zt R l)

lemma zt_mem {R l : ℕ} (hl : l ≤ R) : zt R l ∈ Set.Ico (0 : ℝ) 1 := by
  have hR : (0 : ℝ) < R + 1 := by positivity
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (dl_pos R).le, ?_⟩
  simp only [zt, dl]
  rw [← div_eq_mul_inv, div_lt_one hR]
  exact_mod_cast Nat.lt_succ_of_le hl

lemma floor_cell {R : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ⌊s * (R + 1)⌋₊ ≤ R ∧ zt R ⌊s * (R + 1)⌋₊ ≤ s ∧ s < zt R (⌊s * (R + 1)⌋₊ + 1) := by
  have hR : (0 : ℝ) < R + 1 := by positivity
  have h0 : 0 ≤ s * (R + 1) := mul_nonneg hs.1 hR.le
  have e : ∀ j : ℕ, zt R j = j / (R + 1) := fun j => by simp only [zt, dl, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · have : ⌊s * (R + 1)⌋₊ < R + 1 := by
      rw [Nat.floor_lt h0]; push_cast; nlinarith [hs.2]
    omega
  · rw [e, div_le_iff₀ hR]; exact Nat.floor_le h0
  · rw [e, lt_div_iff₀ hR]; push_cast; exact Nat.lt_floor_add_one _

lemma WPath.monoT {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (R : ℕ) : MonoT R (smp R q) :=
  ⟨hq.psd _ (zt_mem (Nat.zero_le R)), fun l hl =>
    hq.mono _ (zt_mem hl.le) _ (zt_mem hl) (zt_le_succ R l)⟩

/-- `tr(q(s) − q(lδ)) ≤ g_l` on the `l`-th cell. -/
lemma WPath.cell {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (R : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    trK (q s - stp R (smp R q) s) ≤ gR q T R ⌊s * (R + 1)⌋₊ := by
  obtain ⟨h1, h2, h3⟩ := floor_cell (R := R) hs
  set l := ⌊s * (R + 1)⌋₊
  have hl := zt_mem h1
  have e0 : psT q T (zt R l) = trK (q (zt R l)) := by simp [psT, hl.2]
  simp only [stp, smp, gR, trK_sub, e0]
  have : trK (q s) ≤ psT q T (zt R (l + 1)) := by
    unfold psT
    split_ifs with h
    · have := trK_nonneg (hq.mono s hs _ ⟨hs.1.trans h3.le, h⟩ h3.le)
      rw [trK_sub] at this; linarith
    · exact hq.tr s hs
  linarith

lemma WPath.sum_gR {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (R : ℕ) :
    ∑ l ∈ range (R + 1), gR q T R l = T - trK (q 0) := by
  unfold gR
  rw [Finset.sum_range_sub (fun l => psT q T (zt R l)), zt_last]
  simp [psT, zt]

lemma WPath.C_nonneg {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) : 0 ≤ T - trK (q 0) := by
  linarith [hq.tr 0 ⟨le_rfl, zero_lt_one⟩]

lemma integral_le_of_Ioo {F G : ℝ → ℝ} (h0 : ∀ s, 0 ≤ F s) (hG : IntervalIntegrable G volume 0 1)
    (h : ∀ s ∈ Set.Ioo (0 : ℝ) 1, F s ≤ G s) : ∫ s in (0 : ℝ)..1, F s ≤ ∫ s in (0 : ℝ)..1, G s := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_mono_of_nonneg (Eventually.of_forall h0) (hG.1.mono_set Set.Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h))

/-- Two sample paths of the same monotone path are close: `∫‖q_R − q_{R'}‖_F ≤ k(T − tr q(0))(δ_R + δ_{R'})`. -/
lemma WPath.L1d_smp {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (R R' : ℕ) :
    L1d (stp R (smp R q)) (stp R' (smp R' q)) ≤ k * (T - trK (q 0)) * (dl R + dl R') := by
  unfold L1d
  have hG := ((ii_floor (gR q T R) R).add (ii_floor (gR q T R') R')).const_mul (k : ℝ)
  refine (integral_le_of_Ioo (fun s => nF_nonneg' _) hG fun s hs => ?_).trans_eq ?_
  · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    obtain ⟨a1, a2, -⟩ := floor_cell (R := R) hs'
    obtain ⟨b1, b2, -⟩ := floor_cell (R := R') hs'
    have hA := hq.mono _ (zt_mem b1) s hs' b2
    have hB := hq.mono _ (zt_mem a1) s hs' a2
    have := nF_sub_le_tr hA hB
    rw [show q s - q (zt R' ⌊s * (R' + 1)⌋₊) - (q s - q (zt R ⌊s * (R + 1)⌋₊)) =
      q (zt R ⌊s * (R + 1)⌋₊) - q (zt R' ⌊s * (R' + 1)⌋₊) by abel] at this
    have c1 := hq.cell R hs'
    have c2 := hq.cell R' hs'
    simp only [stp, smp] at c1 c2 this ⊢
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ii_floor _ R) (ii_floor _ R'),
      integral_floor, integral_floor, hq.sum_gR, hq.sum_gR]
    ring

/-- A sample path is close to a second path in `∫‖·‖_F`, up to the sampling error. -/
lemma WPath.L1d_smp_two {q q' : ℝ → KM k} {T T' : ℝ} (hq : WPath q T) (hq' : WPath q' T') (R : ℕ)
    (hint : IntervalIntegrable (fun s => nF (q s - q' s)) volume 0 1) :
    L1d (stp R (smp R q)) (stp R (smp R q')) ≤
      L1d q q' + k * dl R * ((T - trK (q 0)) + (T' - trK (q' 0))) := by
  unfold L1d
  have hG := (hint.add (((ii_floor (gR q T R) R).add (ii_floor (gR q' T' R) R)).const_mul (k : ℝ)))
  refine (integral_le_of_Ioo (fun s => nF_nonneg' _) hG fun s hs => ?_).trans_eq ?_
  · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    obtain ⟨a1, a2, -⟩ := floor_cell (R := R) hs'
    have hA := nF_le_tr (hq.mono _ (zt_mem a1) s hs' a2)
    have hB := nF_le_tr (hq'.mono _ (zt_mem a1) s hs' a2)
    have c1 := hq.cell R hs'
    have c2 := hq'.cell R hs'
    simp only [stp, smp] at c1 c2 ⊢
    set t := zt R ⌊s * (R + 1)⌋₊
    have tri : nF (q t - q' t) ≤ nF (q s - q t) + nF (q s - q' s) + nF (q' s - q' t) := by
      have e : q t - q' t = -(q s - q t) + ((q s - q' s) + (q' s - q' t)) := by abel
      rw [e]
      refine (nF_add' _ _).trans ?_
      rw [neg_sub, nF_sub_comm]
      linarith [nF_add' (q s - q' s) (q' s - q' t)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  · rw [intervalIntegral.integral_add hint
      (((ii_floor _ R).add (ii_floor _ R)).const_mul (k : ℝ)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ii_floor _ R) (ii_floor _ R), integral_floor, integral_floor,
      hq.sum_gR, hq'.sum_gR]
    ring

/-! ### Measurability of `‖q − q'‖_F` -/

lemma WPath.quad_mono {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (v : Fin k → ℝ) :
    MonotoneOn (fun s => star v ⬝ᵥ (q s *ᵥ v)) (Set.Ico 0 1) := fun s hs t ht hst => by
  have := (hq.mono s hs t ht hst).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub] at this
  dsimp only
  linarith

lemma quad_single (A : KM k) (i : Fin k) :
    star (Pi.single i 1 : Fin k → ℝ) ⬝ᵥ (A *ᵥ Pi.single i 1) = A i i := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

lemma WPath.entry_aemeas {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (i j : Fin k) :
    AEMeasurable (fun s => q s i j) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hφ := fun v => aemeasurable_restrict_of_monotoneOn (μ := volume) measurableSet_Ico (hq.quad_mono v)
  by_cases hij : i = j
  · subst hij
    exact (hφ (Pi.single i 1)).congr (Eventually.of_forall fun s => quad_single (q s) i)
  · refine ((((hφ (Pi.single i 1 + Pi.single j 1)).sub (hφ (Pi.single i 1))).sub
      (hφ (Pi.single j 1))).div_const 2).congr ?_
    refine (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun s hs => ?_)
    simp only [Pi.sub_apply, Pi.div_apply]
    rw [quad_two _ hij 1 1, quad_single, quad_single, psd_symm (hq.psd s hs) j i]
    ring

lemma WPath.nF_intg {q q' : ℝ → KM k} {T T' : ℝ} (hq : WPath q T) (hq' : WPath q' T') :
    IntervalIntegrable (fun s => nF (q s - q' s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
  have hm : AEMeasurable (fun s => nF (q s - q' s)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    unfold nF frob
    simp only [Matrix.sub_apply]
    refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aemeasurable_fun_sum _ fun a _ => ?_
    exact ((hq.entry_aemeas i a).sub (hq'.entry_aemeas i a)).mul ((hq.entry_aemeas i a).sub (hq'.entry_aemeas i a))
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
  refine Integrable.of_bound hm.aestronglyMeasurable (k * (T + T'))
    ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun s hs => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (nF_nonneg' _)]
  refine (nF_sub_le_tr (hq.psd s hs) (hq'.psd s hs)).trans ?_
  have := hq.tr s hs
  have := hq'.tr s hs
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

/-! ### The extension of `ψ_f` -/

lemma dl_tendsto : Tendsto dl atTop (𝓝 0) := by
  have e : dl = fun n : ℕ => 1 / ((n : ℝ) + 1) := funext fun n => by simp [dl]
  rw [e]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma dl_anti {a b : ℕ} (h : a ≤ b) : dl b ≤ dl a := by
  unfold dl
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  exact inv_anti₀ (by positivity) (by linarith)

lemma QP.wpath {q : ℝ → KM k} (hq : q ∈ QP k) : ∃ T, WPath q T := by
  obtain ⟨h1, h2, -, M, hM⟩ := hq
  refine ⟨k * M, ⟨h1, h2, fun s hs => ?_⟩⟩
  have := trK_nonneg (hM s hs)
  rw [trK_sub] at this
  have e : trK (M • (1 : KM k)) = k * M := by simp [trK, Matrix.smul_apply, Matrix.one_apply_eq]
  linarith

lemma WPath.stp {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) : WPath (stp r q) (trK (q r)) where
  psd s hs := hq.psd _ (floor_cell (R := r) hs).1
  mono s hs t ht hst := hq.sub_psd (Nat.floor_le_floor (by gcongr)) (floor_cell (R := r) ht).1
  tr s hs := by
    have := trK_nonneg (hq.le_last (floor_cell (R := r) hs).1)
    rw [trK_sub] at this
    simp only [GaussianComparison.Cascade.stp]
    linarith

lemma smp_stp {r M R : ℕ} (hR : R + 1 = (r + 1) * (M + 1)) (q : ℕ → KM k) : smp R (stp r q) = rfq (M + 1) q := by
  funext l
  have hc : ((R : ℝ) + 1) = ((r : ℝ) + 1) * ((M : ℝ) + 1) := by exact_mod_cast hR
  have e : zt R l * (r + 1) = (l : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    simp only [zt, dl, hc]; push_cast; field_simp
  simp only [smp, stp, rfq, e, Nat.floor_div_eq_div]

section Ext

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)

include hV hU in
/-- The samples of a monotone path converge at rate `δ`: `|ψ_f(q_r) − ψ_f(q)| ≤ k(T − tr q(0)) δ_r`. -/
theorem WPath.psi_tendsto {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) :
    Tendsto (fun r => psiStep V μ f r (smp r q)) atTop (𝓝 (psiF V μ f q)) ∧
      ∀ r, |psiStep V μ f r (smp r q) - psiF V μ f q| ≤ k * (T - trK (q 0)) * dl r := by
  set u := fun r => psiStep V μ f r (smp r q) with hu
  set C := (k : ℝ) * (T - trK (q 0))
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hq.C_nonneg
  have hcl : ∀ R R', |u R - u R'| ≤ C * (dl R + dl R') := fun R R' =>
    (psiStep_dist hV hU f (hq.monoT R) (hq.monoT R')).trans (hq.L1d_smp R R')
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hcl n N
    have h2 := dl_anti hn
    have h3 : 2 * C * dl N < ε := by
      unfold dl
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have ht : Tendsto u atTop (𝓝 (psiF V μ f q)) := tendsto_nhds_limUnder ⟨L, hL⟩
  refine ⟨ht, fun r => ?_⟩
  have h1 : Tendsto (fun R' => |u r - u R'|) atTop (𝓝 |u r - psiF V μ f q|) := (tendsto_const_nhds.sub ht).abs
  have h2 : Tendsto (fun R' => C * (dl r + dl R')) atTop (𝓝 (C * dl r)) := by
    simpa using (tendsto_const_nhds.add dl_tendsto).const_mul C
  exact le_of_tendsto_of_tendsto' h1 h2 fun R' => hcl r R'

include hV hU in
/-- On step paths the value does not depend on the depth. -/
theorem psiF_stp {r : ℕ} {q : ℕ → KM k} (hq : MonoT r q) : psiF V μ f (stp r q) = psiStep V μ f r q := by
  have ht := ((WPath.stp hq).psi_tendsto hV hU f).1
  have hg : Tendsto (fun M : ℕ => (r + 1) * (M + 1) - 1) atTop atTop :=
    tendsto_atTop_mono (fun M => by
      have : M + 1 ≤ (r + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
      show M ≤ _; omega) tendsto_id
  have hc : ∀ M : ℕ, psiStep V μ f ((r + 1) * (M + 1) - 1) (smp ((r + 1) * (M + 1) - 1) (stp r q)) =
      psiStep V μ f r q := fun M => by
    have hR : (r + 1) * (M + 1) - 1 + 1 = (r + 1) * (M + 1) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
    rw [smp_stp hR, psiStep_refine hV hU f q (by omega) hR]
  exact tendsto_nhds_unique ((ht.comp hg).congr hc) tendsto_const_nhds

end Ext

/-- **`lem:functionals` (a)**, for `ψ_f`: on step paths the value does not depend on the depth, the extension to `𝒬` is
well defined, and it is `1`-Lipschitz in `∫‖·‖_F`. (Moved here from `Types.lean`.) Neither right-continuity nor
boundedness beyond `tr q ≤ T` is used for the first two items. -/
theorem lem_functionals_a_psi {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)
    (f : Fin m → ℝ) :
    (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → psiF V μ f (stp r q) = psiStep V μ f r q) ∧
    (∀ q ∈ QP k, Tendsto (fun r => psiStep V μ f r (smp r q)) atTop (𝓝 (psiF V μ f q))) ∧
    ∀ q ∈ QP k, ∀ q' ∈ QP k, |psiF V μ f q - psiF V μ f q'| ≤ L1d q q' := by
  refine ⟨fun r q hq => psiF_stp hV hU f hq, fun q hq => ?_, fun q hq q' hq' => ?_⟩
  · obtain ⟨T, hT⟩ := QP.wpath hq
    exact (hT.psi_tendsto hV hU f).1
  · obtain ⟨T, hT⟩ := QP.wpath hq
    obtain ⟨T', hT'⟩ := QP.wpath hq'
    have hlim := (((hT.psi_tendsto hV hU f).1).sub (hT'.psi_tendsto hV hU f).1).abs
    have hb : Tendsto (fun R => L1d q q' + k * dl R * ((T - trK (q 0)) + (T' - trK (q' 0)))) atTop
        (𝓝 (L1d q q')) := by
      simpa using tendsto_const_nhds.add ((dl_tendsto.const_mul (k : ℝ)).mul_const ((T - trK (q 0)) + (T' - trK (q' 0))))
    exact le_of_tendsto_of_tendsto' hlim hb fun R =>
      (psiStep_dist hV hU f (hT.monoT R) (hT'.monoT R)).trans (hT.L1d_smp_two hT' R (hT.nF_intg hT'))

end GaussianComparison.Cascade
