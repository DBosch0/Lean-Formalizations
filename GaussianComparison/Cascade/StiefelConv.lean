/-
Paper V, `prop:stiefel_cvx` (a): the matrix Crisanti–Sommers formula, `G_p → G` uniformly on bounded sets.

* `gset_half`: `XᵀX/p` is within `κ` of `I` with probability at least `1/2` for large `p`.
* `gp_upper`: `G_p((1−kκ)q) ≤ I(q,L) + κ|M|₁/2 + log 2/p`, at every size with the previous property.
* `split_tree`: on the tree, `𝒵(M) ≤ 𝒵_G + Σ_E e^{−sp(tr E+κ)/2} 𝒵(M − sE)` (exponential Chebyshev in finitely many directions).
* `gp_lower`: at a minimiser `L` of `I(q,·)` the second sum is negligible, so `𝒵_G` carries the value.
* `prop_stiefel_cvx_a`: the statement, by the Lipschitz bound `gp_lip` and a finite net.
-/
import GaussianComparison.Cascade.ConcMain
import GaussianComparison.Cascade.StiefelPolar

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k p r : ℕ}

/-! ### Elementary limits -/

lemma ev_sqrt_le (a b : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ p : ℕ in atTop, a + b * √(p : ℝ) ≤ η * p := by
  have h1 : Tendsto (fun p : ℕ => √(p : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (max 1 ((|a| + |b|) / η))] with p hp
  have h2 : 1 ≤ √(p : ℝ) := (le_max_left _ _).trans hp
  have h3 : (|a| + |b|) ≤ η * √(p : ℝ) := by
    have := (le_max_right _ _).trans hp
    rw [div_le_iff₀ hη] at this; linarith
  have h4 : (p : ℝ) = √(p : ℝ) * √(p : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
  have h5 : a ≤ |a| * √(p : ℝ) := (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg a) h2)
  have h6 : b * √(p : ℝ) ≤ |b| * √(p : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)
  have h7 : (|a| + |b|) * √(p : ℝ) ≤ η * √(p : ℝ) * √(p : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)
  nlinarith

lemma gram_entry (z : Fin p × Fin k → ℝ) (a b : Fin k) :
    ((Xof z)ᵀ * Xof z) a b = ∑ i, (Xof z i) ⬝ᵥ (Matrix.single a b (1 : ℝ) *ᵥ Xof z i) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dotProduct, mulVec, Matrix.single_apply, transpose_apply, ite_and, Finset.sum_ite_eq]

/-- `XᵀX/p` concentrates at `I`. -/
theorem gset_half (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p : ℕ in atTop, 1 / 2 ≤ (gaussV (E := Fin p × Fin k) 1).real (Gset p k κ) := by
  classical
  set V : Fin k → Fin k → ℝ := fun a b =>
    Var[fun y : Fin k → ℝ => y ⬝ᵥ (Matrix.single a b (1 : ℝ) *ᵥ y); gaussV (E := Fin k) 1]
  set B := ∑ a, ∑ b, √(V a b)
  have hB0 : 0 ≤ B := by positivity
  filter_upwards [ev_sqrt_le 0 (2 * B) hκ, Filter.eventually_gt_atTop 0] with p hp hp0
  set γ := gaussV (E := Fin p × Fin k) 1
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  set bad : Fin k → Fin k → Set (Fin p × Fin k → ℝ) := fun a b =>
    {z | p * κ ≤ |((Xof z)ᵀ * Xof z) a b - p * (1 : KM k) a b|}
  have h1 : ∀ a b, p * κ * γ.real (bad a b) ≤ √p * √(V a b) := fun a b => by
    obtain ⟨hI, -, hd⟩ := row_sum_dev (memLp_quad (Matrix.single a b (1 : ℝ))) p
    rw [integral_quad_gaussV] at hd
    have ht : trace (Matrix.single a b (1 : ℝ) : KM k) = (1 : KM k) a b := by
      by_cases h : a = b
      · subst h; simp
      · rw [Matrix.trace_single_eq_of_ne _ _ _ h, Matrix.one_apply_ne h]
    rw [ht] at hd
    have hI2 := (hI.sub (integrable_const (p * (1 : KM k) a b))).abs
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hI2 (p * κ)
    refine le_trans ?_ (hd.trans_eq (Real.sqrt_mul hp'.le _))
    refine le_trans (le_of_eq ?_) hm
    simp only [bad, gram_entry]; rfl
  have h2 : (Gset p k κ)ᶜ ⊆ ⋃ a, ⋃ b, bad a b := fun z hz => by
    simp only [Gset, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hz
    obtain ⟨a, b, h⟩ := hz
    exact Set.mem_iUnion₂.2 ⟨a, b, h.le⟩
  have h3 : γ.real (Gset p k κ)ᶜ ≤ ∑ a, ∑ b, γ.real (bad a b) := by
    refine (measureReal_mono h2).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    exact Finset.sum_le_sum fun a _ => measureReal_iUnion_fintype_le _
  have h4 : p * κ * γ.real (Gset p k κ)ᶜ ≤ √p * B := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    simp only [B, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
  have h5 : p * κ * γ.real (Gset p k κ)ᶜ ≤ p * κ * (1 / 2) := by
    rw [zero_add] at hp; nlinarith
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  rw [probReal_compl_eq_one_sub (measurableSet_Gset κ)] at h6
  linarith

/-! ### The upper bound -/

/-- The recursion is monotone when all the exponential integrals are finite. -/
lemma xrec_mono_int {M : Type*} [MeasurableSpace M] {P : ℕ → Measure M} (hP : ∀ l, IsProbabilityMeasure (P l))
    {L₁ L₂ : Branch M r → ℝ} {D : ℝ}
    (h₁ : ∀ m < r, ∀ ω, Integrable (fun z => exp (zt r (r - m) *
      Xrec P L₁ m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z))) (P (r - m)))
    (h₂ : ∀ m < r, ∀ ω, Integrable (fun z => exp (zt r (r - m) *
      Xrec P L₂ m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z))) (P (r - m)))
    (h : ∀ ω, L₁ ω ≤ L₂ ω + D) : ∀ m ≤ r, ∀ ω, Xrec P L₁ m ω ≤ Xrec P L₂ m ω + D
  | 0, _, ω => h ω
  | m + 1, hm, ω => by
      have ih := xrec_mono_int hP h₁ h₂ h m (by omega)
      have hζ : 0 < zt r (r - m) := zt_pos (by omega)
      have i1 := h₁ m (by omega) ω
      have i2 := h₂ m (by omega) ω
      show (zt r (r - m))⁻¹ * log (∫ z, _ ∂P (r - m)) ≤ (zt r (r - m))⁻¹ * log (∫ z, _ ∂P (r - m)) + D
      have hle := integral_mono i1 (i2.mul_const (exp (zt r (r - m) * D))) fun z => by
        simp only; rw [← exp_add, ← mul_add]
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (ih _) hζ.le)
      rw [integral_mul_const] at hle
      have hl := Real.log_le_log (integral_exp_pos i1) hle
      rw [Real.log_mul (integral_exp_pos i2).ne' (exp_pos _).ne', Real.log_exp] at hl
      have := mul_le_mul_of_nonneg_left hl (inv_nonneg.2 hζ.le)
      rw [mul_add, inv_mul_cancel_left₀ hζ.ne'] at this
      exact this

lemma gs_step_int {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) : ∀ m < r, ∀ ω,
    Integrable (fun z => exp (zt r (r - m) * Xrec (gPK p k) (lfE (gaussV (E := Fin p × Fin k) 1)
      (Hgs (Mst r q L) fun l => (2 : ℝ) • q l)) m
        (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z))) (gPK p k (r - m)) := fun m hm ω => by
  have hζ : 0 < zt r (r - m) := zt_pos (by omega)
  have hD := Cst_step (r := r) q L (show 1 ≤ r - m by omega)
  simp_rw [xrec_gs hq hL m hm.le, SpW_update _ hm ω]
  have hinc : (incr (fun l => (2 : ℝ) • q l) (r - m)).PosSemidef := (two_mono hq).incr_psd (by omega)
  exact integrable_of_exp (level_rows (p := p) (C := Cst r q L (r - m + 1)) (Cst_pd hq hL (by omega)) hinc hζ.le
    (by rw [hD]; exact Cst_pd hq hL (by omega)) (SpW (fun l => (2 : ℝ) • q l) r (m + 1) ω) (p * Kc r q L m))

lemma gs_int {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) (ω : Branch (Fin p × Fin k → ℝ) r) :
    Integrable (fun z => exp (Hgs (Mst r q L) (fun l => (2 : ℝ) • q l) ω z)) (gaussV (E := Fin p × Fin k) 1) :=
  integrable_of_exp (lfE_gs (by rw [one_add_Mst]; exact Cst_pd hq hL le_rfl) _ ω)

/-- **The upper bound**, at every size at which `XᵀX/p ≈ I` has probability at least `1/2`. -/
theorem gp_upper (hr : 1 ≤ r) (hp : 0 < p) (hkp : k ≤ p) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : k * κ ≤ 1) (hG : 1 / 2 ≤ (gaussV (E := Fin p × Fin k) 1).real (Gset p k κ)) :
    GpSt p r ((1 - k * κ) • q) ≤ Ist r q L + 1 / 2 * (κ * ∑ a, ∑ b, |Mst r q L a b|) + log 2 / p := by
  set γ := gaussV (E := Fin p × Fin k) 1
  set M := Mst r q L
  set m1 := ∑ a, ∑ b, |M a b|
  set u : ℕ → KM k := fun l => (2 : ℝ) • q l
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set D := 1 / 2 * (p * (trace M + κ * m1)) + log 2 with hD
  have ht : 0 ≤ 1 - k * κ := by linarith
  obtain ⟨K, hK, hLip⟩ := lipB_GpLeaf (r := r) (p := p) (fun l => (2 : ℝ) • ((1 - k * κ) • q) l)
  have hP := expMom_gPK p k
  have hleaf : ∀ ω : Branch (Fin p × Fin k → ℝ) r,
      lfE (stiefM p (1 : KM k)) (fun (ω : Branch (Fin p × Fin k → ℝ) r) R =>
        trace ((wF (fun l => (2 : ℝ) • ((1 - k * κ) • q) l) ω)ᵀ * R)) ω ≤ lfE γ (Hgs M u) ω + D := fun ω => by
    rw [leaf_scale ht hq ω]
    have h1 := good_ge hkp hκ hκ1 (wF u ω) M
    have h2 : ∫⁻ z in Gset p k κ, ENNReal.ofReal (exp (trace ((wF u ω)ᵀ * Xof z) - 1 / 2 * trace (M * ((Xof z)ᵀ * Xof z)))) ∂γ ≤
        ENNReal.ofReal (∫ z, exp (Hgs M u ω z) ∂γ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (gs_int hq hL ω) (Eventually.of_forall fun _ => (exp_pos _).le)]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    have h3 := h1.trans h2
    set φ := phiS (wF u ω) (√(p * (1 - k * κ)) • (1 : KM k))
    have hφ : 0 < φ := phiS_pos _ _
    have hZ : 0 < ∫ z, exp (Hgs M u ω z) ∂γ := integral_exp_pos (gs_int hq hL ω)
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hZ.le] at h3
    have h4 : exp (-(1 / 2) * (p * (trace M + κ * m1))) * φ * (1 / 2) ≤ ∫ z, exp (Hgs M u ω z) ∂γ :=
      (mul_le_mul_of_nonneg_left hG (by positivity)).trans h3
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) hφ.ne', Real.log_exp,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h5
    show log φ ≤ log (∫ z, exp (Hgs M u ω z) ∂γ) + D
    rw [hD]; norm_num at h5 ⊢; linarith
  have hX := xrec_mono_int hP.prob (fun m hm ω => (hLip.xrec hK hP m hm.le).integrable_exp_update hK hP _ ω _ _)
    (gs_step_int (p := p) hq hL) hleaf r le_rfl
  have hc : casc (r := r) (gPK p k) (lfE (stiefM p (1 : KM k)) fun ω R =>
      trace ((wF (fun l => (2 : ℝ) • ((1 - k * κ) • q) l) ω)ᵀ * R)) ≤ casc (r := r) (gPK p k) (lfE γ (Hgs M u)) + D := by
    have := brLaw_prob (r := r) hP
    unfold casc
    have h := integral_mono ((hLip.xrec hK hP r le_rfl).integrable hP) ((recFin_gs (p := p) hq hL).root.add (integrable_const D)) hX
    refine h.trans (le_of_eq ?_)
    rw [integral_add' (recFin_gs (p := p) hq hL).root (integrable_const D)]; simp; rfl
  rw [casc_gs hr hq hL] at hc
  unfold GpSt
  rw [inv_mul_le_iff₀ hp']
  refine hc.trans (le_of_eq ?_)
  rw [hD]; field_simp; ring

/-! ### The Lipschitz bound -/

/-- `G_p` is Lipschitz in `q`, uniformly in `p`. -/
theorem gp_lip (hr : 1 ≤ r) (hp : 0 < p) (hkp : k ≤ p) {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ l ≤ r, ∀ i j, |q l i j - q' l i j| ≤ δ) :
    |GpSt p r q - GpSt p r q'| ≤ (k * k + 2 * k * (r + 1)) * k * δ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hz : (Sys.mk √2 (stiefM p (1 : KM k)) fun _ (_ : Mat p k) => (0 : ℝ)).Good 0 (1 : KM k) (stiefSet p 1) :=
    ⟨hp, hp, h2, Matrix.PosSemidef.zero, Matrix.PosSemidef.one,
      ⟨stiefSet_compact 1, stiefSet_nonempty hkp 1, fun R hR => stiefSet_shell Matrix.PosSemidef.one hR,
        inferInstance, IsProbabilityMeasure.ne_zero _, stiefM_compl hkp 1⟩, inferInstance,
      landscape_zero Matrix.PosSemidef.zero _⟩
  have hl := hz.F_lipA hr ⟨zero_le_one, le_rfl⟩ hq hq' monoT_zero hδ0 hδ
  have key : ∀ {q : ℕ → KM k}, MonoT r q → GpSt p r q =
      -√2 * (Sys.mk √2 (stiefM p (1 : KM k)) fun _ (_ : Mat p k) => (0 : ℝ)).F r (1, q, 0) := fun {q} hq => by
    have h := Tout_stief (n := p) (r := r) hp (lam := √2) hq (Matrix.PosSemidef.one (n := Fin k))
    have e : qS (√2 ^ 2 * ((p : ℝ) / p) / 2) (1 : KM k) q = q := by
      funext l
      rw [qS, msq_one', Matrix.one_mul, Matrix.mul_one, div_self hp'.ne', pow_two, h22]; norm_num
    rw [e] at h
    have hF := Tout_eq_F0 (n := p) (r := r) √2 (stiefM p (1 : KM k)) q 0
    rw [← hF, h]
    field_simp
  rw [key hq, key hq', ← mul_sub, abs_mul, abs_neg, abs_of_pos h2]
  refine (mul_le_mul_of_nonneg_left hl h2.le).trans (le_of_eq ?_)
  simp only [trace_one, Fintype.card_fin]
  linear_combination ((k * k + 2 * k * (r + 1)) * k * δ / 2) * h22

/-! ### The good part of the relaxation -/

/-- The exponent of the relaxation, cut off to `XᵀX/p ≈ I`. -/
def HG (κ : ℝ) (M : KM k) (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) (z : Fin p × Fin k → ℝ) : ℝ :=
  (Gset p k κ).indicator (fun z => Hgs M u ω z) z

lemma Gset_frob {κ : ℝ} {z : Fin p × Fin k → ℝ} (hz : z ∈ Gset p k κ) :
    frob (Xof z) (Xof z) ≤ p * (k * (1 + κ)) := by
  have h1 : frob (Xof z) (Xof z) = ∑ a, ((Xof z)ᵀ * Xof z) a a := by
    simp only [frob, Matrix.mul_apply, transpose_apply]; exact Finset.sum_comm
  rw [h1]
  calc ∑ a, ((Xof z)ᵀ * Xof z) a a ≤ ∑ _a : Fin k, (p * (1 + κ)) := Finset.sum_le_sum fun a _ => by
        have := (abs_le.1 (hz a a)).2
        rw [Matrix.one_apply_eq] at this; linarith
    _ = _ := by simp; ring

lemma frob_entry {a b : ℕ} {X : Matrix (Fin a) (Fin b) ℝ} {c : ℝ} (h : frob X X ≤ c) (i : Fin a) (j : Fin b) :
    |X i j| ≤ √c := by
  refine Real.abs_le_sqrt (le_trans ?_ h)
  unfold frob
  refine le_trans (le_of_eq (pow_two _)) ?_
  exact (Finset.single_le_sum (f := fun j => X i j * X i j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

lemma wF_trace_lip (u : ℕ → KM k) {B : ℝ} (hB : 0 ≤ B) : ∃ K, 0 ≤ K ∧ ∀ (ω ω' : Branch (Fin p × Fin k → ℝ) r)
    (X : Mat p k), (∀ i j, |X i j| ≤ B) → trace ((wF u ω)ᵀ * X) ≤ trace ((wF u ω')ᵀ * X) + K * ∑ l, ‖ω l - ω' l‖ := by
  set M : Fin (r + 1) → KM k := fun l => msq (u l - prevM u l)
  set K := ∑ l : Fin (r + 1), ∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k, B * |M l a b|
  refine ⟨K, by positivity, fun ω ω' X hX => ?_⟩
  have h1 : trace ((wF u ω)ᵀ * X) - trace ((wF u ω')ᵀ * X) = ∑ l, trace ((Xof (ω l - ω' l) * M l)ᵀ * X) := by
    unfold wF
    rw [← trace_sub, ← Matrix.sub_mul, ← transpose_sub, ← Finset.sum_sub_distrib]
    simp only [Xof_sub, Matrix.sub_mul, transpose_sum]
    rw [Matrix.sum_mul, trace_sum]
  have h2 : ∑ l, trace ((Xof (ω l - ω' l) * M l)ᵀ * X) ≤ K * ∑ l, ‖ω l - ω' l‖ := by
    refine (Finset.sum_le_sum fun l _ => (le_abs_self _).trans (trace_Xof_le _ (M l) X hX)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact Finset.single_le_sum (f := fun l : Fin (r + 1) => ∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k, B * |M l a b|)
      (fun _ _ => by positivity) (Finset.mem_univ l)
  linarith

lemma measurable_HG (κ : ℝ) (M : KM k) (u : ℕ → KM k) : Measurable (Function.uncurry (HG (p := p) (r := r) κ M u)) := by
  have e : Function.uncurry (HG (p := p) (r := r) κ M u) =
      (Prod.snd ⁻¹' Gset p k κ).indicator (Function.uncurry (Hgs (p := p) (r := r) M u)) := by
    funext x; simp only [Function.uncurry, HG, Set.indicator, Set.mem_preimage]; rfl
  rw [e]
  exact (measurable_Hgs M u).indicator (measurable_snd (measurableSet_Gset κ))

lemma HG_OK {κ : ℝ} (hκ : 0 ≤ κ) (M : KM k) (u : ℕ → KM k) :
    ∃ K C, HOK (HG (p := p) (r := r) κ M u) K C := by
  obtain ⟨K, hK, hL⟩ := wF_trace_lip (p := p) (r := r) u (Real.sqrt_nonneg (p * (k * (1 + κ))))
  refine ⟨K, 1 / 2 * (p * |trace M| + p * κ * ∑ a, ∑ b, |M a b|), hK, measurable_HG κ M u, fun z ω ω' => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ Gset p k κ
    · simp only [HG, Set.indicator_of_mem hz, Hgs_eq]
      have := hL ω ω' (Xof z) (frob_entry (Gset_frob hz))
      linarith
    · simp only [HG, Set.indicator_of_notMem hz]; positivity
  · by_cases hz : z ∈ Gset p k κ
    · have h0 : wF u (0 : Branch (Fin p × Fin k → ℝ) r) = 0 := by
        have : Xof (0 : Fin p × Fin k → ℝ) = 0 := by ext; simp [Xof]
        simp [wF, this]
      simp only [HG, Set.indicator_of_mem hz, Hgs_eq, h0, transpose_zero, Matrix.zero_mul, trace_zero, zero_sub, abs_neg]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1 := Gset_trace hz M
      have h2 := abs_sub_abs_le_abs_sub (trace (M * ((Xof z)ᵀ * Xof z))) (p * trace M)
      rw [abs_mul (p : ℝ), abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)] at h2
      linarith
    · simp only [HG, Set.indicator_of_notMem hz, abs_zero]; positivity

lemma HG_root {κ : ℝ} (hκ : 0 ≤ κ) (M : KM k) {u : ℕ → KM k} (hu : (u 0).PosSemidef) (ω : Branch (Fin p × Fin k → ℝ) r)
    (s z z' : Fin p × Fin k → ℝ) :
    |HG κ M u (Function.update ω 0 z) s - HG κ M u (Function.update ω 0 z') s| ≤
      √(trace (u 0)) * √(k * (1 + κ)) * √(p : ℝ) * √(∑ e, (z e - z' e) ^ 2) := by
  by_cases hs : s ∈ Gset p k κ
  · simp only [HG, Set.indicator_of_mem hs, Hgs_eq]
    have e : wF u (Function.update ω 0 z) - wF u (Function.update ω 0 z') = Xof (z - z') * msq (u 0) := by
      unfold wF
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
      · simp [prevM, Xof_sub, Matrix.sub_mul]
      · intro l _ hl; simp [Function.update_of_ne hl]
      · simp
    have e2 : trace ((wF u (Function.update ω 0 z))ᵀ * Xof s) - 1 / 2 * trace (M * ((Xof s)ᵀ * Xof s)) -
        (trace ((wF u (Function.update ω 0 z'))ᵀ * Xof s) - 1 / 2 * trace (M * ((Xof s)ᵀ * Xof s))) =
        frob (Xof (z - z') * msq (u 0)) (Xof s) := by
      rw [← e]
      simp only [frob, trace_rows, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e2]
    refine (abs_frob_le_nF _ _).trans ?_
    have h1 := sqrt_frob_mul_le (Xof (z - z')) (msq (u 0))
    rw [nF_msq hu] at h1
    have h2 : √(frob (Xof (z - z')) (Xof (z - z'))) = √(∑ e, (z e - z' e) ^ 2) := by
      congr 1
      simp only [frob, Xof, Matrix.of_apply, Fintype.sum_prod_type, Pi.sub_apply, pow_two]
    rw [h2] at h1
    have h3 : √(frob (Xof s) (Xof s)) ≤ √(p : ℝ) * √(k * (1 + κ)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg p)]; exact Real.sqrt_le_sqrt (Gset_frob hs)
    calc _ ≤ √(∑ e, (z e - z' e) ^ 2) * √(trace (u 0)) * (√(p : ℝ) * √(k * (1 + κ))) :=
          mul_le_mul h1 h3 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  · simp only [HG, Set.indicator_of_notMem hs, sub_self, abs_zero]; positivity

/-! ### The Chebyshev directions -/

/-- `±½(e_a e_bᵀ + e_b e_aᵀ)`. -/
def Edir (i : Fin k × Fin k × Bool) : KM k :=
  (if i.2.2 then (1 / 2 : ℝ) else -(1 / 2)) • (Matrix.single i.1 i.2.1 1 + Matrix.single i.2.1 i.1 1)

lemma Edir_symm (i : Fin k × Fin k × Bool) : (Edir i).IsHermitian := by
  unfold Edir Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single]
  simp only [star_trivial]
  rw [add_comm]

lemma Edir_trace (i : Fin k × Fin k × Bool) {S : KM k} (hS : Sᵀ = S) :
    trace (Edir i * S) = (if i.2.2 then (1 : ℝ) else -1) * S i.1 i.2.1 := by
  have hs : S i.2.1 i.1 = S i.1 i.2.1 := congrFun (congrFun hS i.1) i.2.1
  unfold Edir
  rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul, hs]
  split_ifs <;> simp <;> ring

lemma Gset_compl {κ : ℝ} {z : Fin p × Fin k → ℝ} (hz : z ∉ Gset p k κ) :
    ∃ i : Fin k × Fin k × Bool, p * (trace (Edir i) + κ) ≤ trace (Edir i * ((Xof z)ᵀ * Xof z)) := by
  simp only [Gset, Set.mem_setOf_eq, not_forall, not_le] at hz
  obtain ⟨a, b, h⟩ := hz
  have hS : ((Xof z)ᵀ * Xof z)ᵀ = (Xof z)ᵀ * Xof z := by rw [transpose_mul, transpose_transpose]
  have h1 : ∀ σ, trace (Edir (a, b, σ)) = (if σ then (1 : ℝ) else -1) * (1 : KM k) a b := fun σ => by
    have := Edir_trace (a, b, σ) (S := (1 : KM k)) (by simp)
    rwa [Matrix.mul_one] at this
  rcases lt_abs.1 h with h | h
  · refine ⟨(a, b, true), ?_⟩
    rw [Edir_trace _ hS, h1]; simp only [if_true, one_mul]; linarith
  · refine ⟨(a, b, false), ?_⟩
    rw [Edir_trace _ hS, h1]; simp only [Bool.false_eq_true, if_false]; linarith

/-! ### The splitting on the tree -/

lemma Mst_sub (q : ℕ → KM k) (L E : KM k) : Mst r q (L - E) = Mst r q L - E := by unfold Mst Cst; abel

lemma Hgs_sub (M E : KM k) (s : ℝ) (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) (z : Fin p × Fin k → ℝ) :
    Hgs (M - s • E) u ω z = Hgs M u ω z + 1 / 2 * s * trace (E * ((Xof z)ᵀ * Xof z)) := by
  simp only [Hgs_eq, Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul]; ring

/-- Pointwise splitting. -/
lemma split_pt {κ s : ℝ} (hs : 0 ≤ s) (M : KM k) (u : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) (z : Fin p × Fin k → ℝ) :
    exp (Hgs M u ω z) ≤ (Gset p k κ).indicator (fun z => exp (HG κ M u ω z)) z +
      ∑ i, exp (-(1 / 2) * s * (p * (trace (Edir i) + κ))) * exp (Hgs (M - s • Edir i) u ω z) := by
  by_cases hz : z ∈ Gset p k κ
  · rw [Set.indicator_of_mem hz, HG, Set.indicator_of_mem hz]
    exact le_add_of_nonneg_right (by positivity)
  · rw [Set.indicator_of_notMem hz, zero_add]
    obtain ⟨i, hi⟩ := Gset_compl hz
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => exp (-(1 / 2) * s * (p * (trace (Edir i) + κ))) *
      exp (Hgs (M - s • Edir i) u ω z)) (fun _ _ => by positivity) (Finset.mem_univ i))
    rw [← exp_add, Hgs_sub]
    refine exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hi hs]

lemma log_split {ι : Type*} [Fintype ι] {A a0 T D : ℝ} {a : ι → ℝ} (h : exp A ≤ exp a0 + ∑ i, exp (a i))
    (h0 : a0 ≤ T + D) (hi : ∀ i, a i ≤ T + D) : A ≤ T + D + log (1 + Fintype.card ι) := by
  have h1 : exp A ≤ exp (T + D) * (1 + Fintype.card ι) := by
    refine h.trans ?_
    calc _ ≤ exp (T + D) + ∑ _i : ι, exp (T + D) :=
          add_le_add (exp_le_exp.2 h0) (Finset.sum_le_sum fun i _ => exp_le_exp.2 (hi i))
      _ = _ := by simp; ring
  have h2 := Real.log_le_log (exp_pos _) h1
  rwa [Real.log_exp, Real.log_mul (exp_pos _).ne' (by positivity), Real.log_exp] at h2

lemma treeMeas_restrict {M S : Type} [MeasurableSpace M] [MeasurableSpace S] (e : List ℕ → ℝ) (π₀ : Measure S)
    [SFinite π₀] (G : Set S) :
    treeMeas r e (π₀.restrict G) = (treeMeas r e π₀).restrict (Prod.snd ⁻¹' G) := by
  unfold treeMeas
  conv_lhs => rw [← Measure.restrict_univ (μ := Measure.sum _)]
  rw [Measure.prod_restrict]
  congr 1
  ext x; simp

/-- **The splitting of the random partition function.** -/
theorem split_tree (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hLs : ∀ i, (L - s • Edir i).PosDef) (hG : gaussV (E := Fin p × Fin k) 1 (Gset p k κ) ≠ 0) :
    ∀ᵐ x ∂treeLaw (gPK p k),
      exp (logZT (gaussV (E := Fin p × Fin k) 1) (Hgs (r := r) (Mst r q L) fun l => (2 : ℝ) • q l) x) ≤
      exp (logZT ((gaussV (E := Fin p × Fin k) 1).restrict (Gset p k κ)) (HG (r := r) κ (Mst r q L) fun l => (2 : ℝ) • q l) x) +
      ∑ i, exp (logZT (gaussV (E := Fin p × Fin k) 1) (Hgs (r := r) (Mst r q (L - s • Edir i)) fun l => (2 : ℝ) • q l) x -
        1 / 2 * s * (p * (trace (Edir i) + κ))) := by
  set γ := gaussV (E := Fin p × Fin k) 1
  set u : ℕ → KM k := fun l => (2 : ℝ) • q l
  set P := gPK p k
  have hPp : ∀ l, IsProbabilityMeasure (P l) := fun l => inferInstance
  have hγ : γ ≠ 0 := IsProbabilityMeasure.ne_zero _
  have hG' : γ.restrict (Gset p k κ) ≠ 0 := fun h => hG (Measure.restrict_eq_zero.1 h)
  obtain ⟨K, C, hOK⟩ := HG_OK (p := p) (r := r) hκ (Mst r q L) u
  have hfinG : RecFin P (γ.restrict (Gset p k κ)) (HG (r := r) κ (Mst r q L) u) :=
    recFin_of_lip hOK.hK (expMom_gPK p k) hG' (fun ω => hOK.int ω) (Eventually.of_forall hOK.lip)
  have a0 := (treeMeas_good_ae hr P γ hγ (measurable_Hgs _ _) (recFin_gs (p := p) hq hL)).2
  have a1 := (treeMeas_good_ae hr P _ hG' (measurable_HG _ _ _) hfinG).2
  have a2 : ∀ᵐ x ∂treeLaw P, ∀ i, _ := ae_all_iff.2 fun i =>
    (treeMeas_good_ae hr P γ hγ (measurable_Hgs _ _) (recFin_gs (p := p) hq (hLs i))).2
  filter_upwards [a0, a1, a2] with x h0 h1 h2
  obtain ⟨i0, p0, -⟩ := h0
  obtain ⟨i1, p1, -⟩ := h1
  have hm : MeasurableSet (Prod.snd ⁻¹' Gset p k κ : Set (Leaf r × (Fin p × Fin k → ℝ))) :=
    measurable_snd (measurableSet_Gset κ)
  have e1 := treeMeas_restrict (M := Fin p × Fin k → ℝ) (r := r) x.1 γ (Gset p k κ)
  rw [e1] at i1
  have i1' := (integrable_indicator_iff hm).2 i1
  have hsum : Integrable (fun c : Leaf r × (Fin p × Fin k → ℝ) =>
      ∑ i, exp (-(1 / 2) * s * (p * (trace (Edir i) + κ))) * exp (Hgs (Mst r q (L - s • Edir i)) u (br x.2 c.1) c.2))
      (treeMeas r x.1 γ) := integrable_finsetSum _ fun i _ => (h2 i).1.const_mul _
  have hle := integral_mono i0 (i1'.add hsum) fun c => by
    have := split_pt (κ := κ) hs (Mst r q L) u (br x.2 c.1) c.2
    simp only [Pi.add_apply]
    refine this.trans (le_of_eq ?_)
    simp only [Mst_sub]
    congr 1
  rw [integral_add' i1' hsum, integral_indicator hm, ← e1, integral_finsetSum _ fun i _ => (h2 i).1.const_mul _] at hle
  simp only [integral_const_mul] at hle
  unfold logZT
  rw [Real.exp_log p0, Real.exp_log p1]
  refine hle.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
  rw [Real.exp_sub, Real.exp_log (h2 i).2.1, le_div_iff₀ (exp_pos _), mul_right_comm, ← exp_add]
  refine le_of_eq ?_
  rw [show -(1 / 2) * s * (p * (trace (Edir i) + κ)) + 1 / 2 * s * (p * (trace (Edir i) + κ)) = 0 by ring, exp_zero, one_mul]

/-! ### The first-order condition -/

lemma diff_det {f : ℝ → KM k} (h : ∀ i j, Differentiable ℝ fun s => f s i j) : Differentiable ℝ fun s => (f s).det := by
  simp_rw [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ => (Differentiable.fun_finsetProd fun i _ => h _ _).const_mul _

lemma diff_ray (C E : KM k) (i j : Fin k) : Differentiable ℝ fun s : ℝ => (C - s • E) i j := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

lemma diff_adj (C E : KM k) (i j : Fin k) : Differentiable ℝ fun s : ℝ => (C - s • E).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine diff_det fun a b => ?_
  by_cases h : a = j
  · subst h; simp only [Matrix.updateRow_self]; fun_prop
  · simp only [Matrix.updateRow_ne h]; exact diff_ray C E a b

lemma Cst_ray (q : ℕ → KM k) (L E : KM k) (l : ℕ) : Cst r q (L - E) l = Cst r q L l - E := by unfold Cst; abel

lemma Ist_ray_diff {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) (E : KM k) :
    DifferentiableAt ℝ (fun s : ℝ => Ist r q (L - s • E)) 0 := by
  have hlog : ∀ l ≤ r + 1, DifferentiableAt ℝ (fun s : ℝ => log (Cst r q (L - s • E) l).det) 0 := fun l hl => by
    simp_rw [Cst_ray]
    refine (diff_det (diff_ray _ E) 0).log ?_
    simpa using (Cst_pd hq hL hl).det_pos.ne'
  have hinv : DifferentiableAt ℝ (fun s : ℝ => trace ((L - s • E)⁻¹ * q 0)) 0 := by
    have e : (fun s : ℝ => trace ((L - s • E)⁻¹ * q 0)) = fun s =>
        ∑ i, ∑ j, ((L - s • E).det)⁻¹ * (L - s • E).adjugate i j * q 0 j i := by
      funext s
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rw [e]
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul_const ?_ _
    exact ((diff_det (diff_ray L E) 0).fun_inv (by simpa using hL.det_pos.ne')).fun_mul (diff_adj L E i j 0)
  have htr : DifferentiableAt ℝ (fun s : ℝ => trace (L - s • E)) 0 := by
    simp only [trace_sub, trace_smul, smul_eq_mul]; fun_prop
  have hsum : DifferentiableAt ℝ (fun s : ℝ =>
      ∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q (L - s • E) l).det) 0 :=
    DifferentiableAt.fun_sum fun l hl => (hlog l (by have := (Finset.mem_Icc.1 hl).2; omega)).const_mul _
  unfold Ist
  exact ((((((htr.add_const _).sub_const _).fun_add (hinv.const_mul _)).fun_sub ((hlog 1 (by omega)).const_mul _)).fun_add hsum).fun_add
    ((hlog (r + 1) le_rfl).const_mul _)).const_mul _

lemma pd_ray {L E : KM k} (hL : L.PosDef) (hE : E.IsHermitian) : ∀ᶠ s in 𝓝 (0 : ℝ), (L - s • E).PosDef := by
  have hherm : ∀ s : ℝ, (L - s • E).IsHermitian := fun s => by
    refine hL.isHermitian.sub ?_
    unfold Matrix.IsHermitian; rw [conjTranspose_smul, hE.eq, star_trivial]
  -- `L ⪰ c I` with `c > 0`
  obtain ⟨c, hc, hLc⟩ : ∃ c : ℝ, 0 < c ∧ (L - c • (1 : KM k)).PosSemidef := by
    obtain ⟨V, d, hV, hV', hd, he⟩ := spec_psd hL.posSemidef
    have hd' : ∀ i, 0 < d i := fun i => by
      have h1 := hL.det_pos
      rw [he, det_spec hV'] at h1
      exact lt_of_le_of_ne (hd i) fun h => h1.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h.symm)
    obtain ⟨c, hc, hcd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ d i := by
      rcases isEmpty_or_nonempty (Fin k) with h | h
      · exact ⟨1, one_pos, fun i => h.elim i⟩
      · obtain ⟨i0, hi0⟩ := Finite.exists_min d
        exact ⟨d i0, hd' i0, hi0⟩
    refine ⟨c, hc, ?_⟩
    rw [smul_one_spec hV c]
    nth_rw 1 [he]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    exact conj_diag_psd hV hV' fun i => sub_nonneg.2 (hcd i)
  set B := ∑ i, ∑ j, |E i j|
  have hB : 0 ≤ B := by positivity
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * (k * B) < c := by
    have : Tendsto (fun s : ℝ => |s| * (k * B)) (𝓝 0) (𝓝 (|0| * (k * B))) := (continuous_abs.mul continuous_const).tendsto 0
    rw [abs_zero, zero_mul] at this
    exact this.eventually (gt_mem_nhds hc)
  filter_upwards [hev] with s hs
  have h1 : (-(s • E)).IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_neg, conjTranspose_smul, hE.eq, star_trivial]
  have h2 := psd_add_entry h1 (δ := |s| * B) (by positivity) fun i j => by
    rw [Matrix.neg_apply, abs_neg, Matrix.smul_apply, smul_eq_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun j => |E i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |E i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  have e : L - s • E = (c - k * (|s| * B)) • (1 : KM k) + ((L - c • (1 : KM k)) + (-(s • E) + (k * (|s| * B)) • (1 : KM k))) := by
    rw [sub_smul]; abel
  rw [e]
  exact (PosDef.one.smul (by nlinarith)).add_posSemidef (hLc.add h2)

/-- At a minimiser of `I(q,·)`, a small step in every Chebyshev direction costs less than `sκ/4`. -/
lemma first_order (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) (hmin : Ist r q L = Gst r q)
    {κ : ℝ} (hκ : 0 < κ) : ∃ s > 0, ∀ i, (L - s • Edir i).PosDef ∧ Ist r q (L - s • Edir i) ≤ Ist r q L + s * κ / 4 := by
  have hev : ∀ i : Fin k × Fin k × Bool, ∀ᶠ s in 𝓝 (0 : ℝ), (L - s • Edir i).PosDef ∧
      |Ist r q (L - s • Edir i) - Ist r q L| ≤ κ / 4 * |s| := fun i => by
    have hpd := pd_ray hL (Edir_symm i)
    set f : ℝ → ℝ := fun s => Ist r q (L - s • Edir i)
    have hf0 : f 0 = Ist r q L := by simp [f]
    have hd : DifferentiableAt ℝ f 0 := Ist_ray_diff hq hL (Edir i)
    have hloc : IsLocalMin f 0 := by
      filter_upwards [hpd] with s hs
      rw [hf0, hmin]
      exact csInf_le (Gst_bdd hr hq) ⟨_, hs, rfl⟩
    have h0 : HasDerivAt f 0 0 := by
      have := hd.hasDerivAt; rwa [hloc.deriv_eq_zero] at this
    have ho := h0.isLittleO
    have h1 := ho.def (show (0 : ℝ) < κ / 4 by positivity)
    filter_upwards [hpd, h1] with s hs h
    refine ⟨hs, ?_⟩
    simpa [hf0, f, Real.norm_eq_abs] using h
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin k × Fin k × Bool, (L - s • Edir i).PosDef ∧
      |Ist r q (L - s • Edir i) - Ist r q L| ≤ κ / 4 * |s| := Filter.eventually_all.2 hev
  obtain ⟨s, hs, hs0⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hs0 : 0 < s := hs0
  refine ⟨s, hs0, fun i => ⟨(hs i).1, ?_⟩⟩
  have := (abs_le.1 (hs i).2).2
  rw [abs_of_pos hs0] at this
  linarith

/-! ### The lower bound -/

lemma treeLaw_prob_gPK (P : ℕ → Measure (Fin p × Fin k → ℝ)) (hPp : ∀ l, IsProbabilityMeasure (P l)) :
    IsProbabilityMeasure (treeLaw P) := by
  have hu : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => hPp _
  have hmk : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have hex : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  unfold treeLaw; infer_instance

/-- The good part, through the Stiefel integral. -/
lemma good_casc (hkp : k ≤ p) {q : ℕ → KM k} (hq : MonoT r q) (M : KM k) {κ : ℝ} (hκ : 0 ≤ κ)
    (hG : gaussV (E := Fin p × Fin k) 1 (Gset p k κ) ≠ 0) :
    casc (r := r) (gPK p k) (lfE ((gaussV (E := Fin p × Fin k) 1).restrict (Gset p k κ)) (HG κ M fun l => (2 : ℝ) • q l)) ≤
      casc (r := r) (gPK p k) (lfE (stiefM p (1 : KM k)) fun ω R =>
        trace ((wF (fun l => (2 : ℝ) • ((1 + k * κ) • q) l) ω)ᵀ * R)) +
        -(1 / 2) * (p * (trace M - κ * ∑ a, ∑ b, |M a b|)) := by
  set γ := gaussV (E := Fin p × Fin k) 1
  set u : ℕ → KM k := fun l => (2 : ℝ) • q l
  have hG' : γ.restrict (Gset p k κ) ≠ 0 := fun h => hG (Measure.restrict_eq_zero.1 h)
  obtain ⟨K, C, hOK⟩ := HG_OK (p := p) (r := r) hκ M u
  obtain ⟨K', hK', hLip⟩ := lipB_GpLeaf (r := r) (p := p) (fun l => (2 : ℝ) • ((1 + k * κ) • q) l)
  have ht : 0 ≤ 1 + k * κ := by positivity
  refine casc_le_add (expMom_gPK p k) (add_nonneg hOK.hK hK') ((hOK.lfE_lip hG').mono (by linarith))
    (hLip.mono (by linarith [hOK.hK])) fun ω => ?_
  have hls := leaf_scale (p := p) ht hq ω
  refine le_trans ?_ (add_le_add (le_of_eq hls.symm) le_rfl)
  have h1 := good_le hkp hκ (wF u ω) M
  have hZ := hOK.Z_pos hG' ω
  have e : ENNReal.ofReal (∫ z, exp (HG κ M u ω z) ∂γ.restrict (Gset p k κ)) =
      ∫⁻ z in Gset p k κ, ENNReal.ofReal (exp (trace ((wF u ω)ᵀ * Xof z) - 1 / 2 * trace (M * ((Xof z)ᵀ * Xof z)))) ∂γ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hOK.int ω) (Eventually.of_forall fun _ => (exp_pos _).le)]
    refine setLIntegral_congr_fun (measurableSet_Gset κ) fun z hz => ?_
    simp only [HG, Set.indicator_of_mem hz, Hgs_eq]
  rw [← e] at h1
  have hφ := phiS_pos (wF u ω) (√(p * (1 + k * κ)) • (1 : KM k))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := Real.log_le_log hZ h1
  rw [Real.log_mul (exp_pos _).ne' hφ.ne', Real.log_exp] at h2
  show log _ ≤ _
  linarith

set_option maxHeartbeats 1000000 in
/-- **The lower bound.** -/
theorem gp_lower (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) (hmin : Ist r q L = Gst r q)
    {κ : ℝ} (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, Gst r q - 1 / 2 * (κ * ∑ a, ∑ b, |Mst r q L a b|) - ε ≤ GpSt p r ((1 + k * κ) • q) := by
  classical
  obtain ⟨s, hs, hsE⟩ := first_order hr hq hL hmin hκ
  obtain ⟨c, hc0, hc⟩ := gs_dev
  obtain ⟨c', hc0', hc'⟩ := logZT_dev
  have hV : ∀ i : Fin k × Fin k × Bool, _ := fun i => hc hr hq (hsE i).1
  choose V hV0 hV using hV
  set u : ℕ → KM k := fun l => (2 : ℝ) • q l
  set K1 := √(trace (u 0)) * √(k * (1 + κ))
  set N := Fintype.card (Fin k × Fin k × Bool)
  set η := min ε (s * κ / 8)
  have hη : 0 < η := lt_min hε (by positivity)
  filter_upwards [gset_half k hκ, Filter.eventually_ge_atTop k, Filter.eventually_gt_atTop 0,
    ev_sqrt_le (log (1 + N) + c' r + ∑ _i : Fin k × Fin k × Bool, c r) (4 * K1 + ∑ i, V i) hη] with p hG hkp hp hpη
  set γ := gaussV (E := Fin p × Fin k) 1
  set P := gPK p k
  set M := Mst r q L
  set m1 := ∑ a, ∑ b, |M a b|
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hPp : ∀ l, IsProbabilityMeasure (P l) := fun l => inferInstance
  have := treeLaw_prob_gPK P hPp
  have hGne : γ (Gset p k κ) ≠ 0 := fun h => by
    rw [measureReal_def, h] at hG; norm_num at hG
  have hG' : γ.restrict (Gset p k κ) ≠ 0 := fun h => hGne (Measure.restrict_eq_zero.1 h)
  obtain ⟨K, C, hOK⟩ := HG_OK (p := p) (r := r) hκ.le M u
  obtain ⟨-, hI0, hd0⟩ := hc' hr (expMom_gPK p k) hG' hOK (φ := id) measurable_id Measure.map_id
    (K := K1 * √(p : ℝ)) (by positivity) fun ω s' z z' => HG_root hκ.le M (two_mono hq).zero ω s' z z'
  set μ0 := casc P (lfE (γ.restrict (Gset p k κ)) (HG (r := r) κ M u))
  set A := logZT γ (Hgs (r := r) M u)
  set a0 := logZT (γ.restrict (Gset p k κ)) (HG (r := r) κ M u)
  set a : Fin k × Fin k × Bool → (List ℕ → ℝ) × (List ℕ → Fin p × Fin k → ℝ) → ℝ := fun i =>
    logZT γ (Hgs (r := r) (Mst r q (L - s • Edir i)) u)
  set b : Fin k × Fin k × Bool → ℝ := fun i =>
    p * (Ist r q (L - s • Edir i) - 1 / 2 * trace (Mst r q (L - s • Edir i)))
  set J := Ist r q L - 1 / 2 * trace M
  set T := max μ0 (p * (J - s * κ / 4))
  have hsplit := split_tree (p := p) hr hq hL hκ.le hs.le (fun i => (hsE i).1) hGne
  have hb : ∀ i, b i - 1 / 2 * s * (p * (trace (Edir i) + κ)) ≤ T := fun i => by
    refine le_trans ?_ (le_max_right _ _)
    have h1 := (hsE i).2
    have h2 : trace (Mst r q (L - s • Edir i)) = trace M - s * trace (Edir i) := by
      rw [Mst_sub, trace_sub, trace_smul, smul_eq_mul]
    simp only [b, h2, J]
    have := mul_le_mul_of_nonneg_left h1 hp'.le
    linear_combination this
  set D : (List ℕ → ℝ) × (List ℕ → Fin p × Fin k → ℝ) → ℝ := fun x => |a0 x - μ0| + ∑ i, |a i x - b i|
  have hDi : Integrable D (treeLaw P) := hI0.add (integrable_finsetSum _ fun i _ => (hV i p).1)
  have hDle : ∫ x, D x ∂treeLaw P ≤ (c' r + 4 * (K1 * √(p : ℝ))) + ∑ i, (c r + V i * √(p : ℝ)) := by
    simp only [D]
    rw [integral_add hI0 (integrable_finsetSum _ fun i _ => (hV i p).1), integral_finsetSum _ fun i _ => (hV i p).1]
    exact add_le_add hd0 (Finset.sum_le_sum fun i _ => (hV i p).2)
  have hpt : ∀ᵐ x ∂treeLaw P, A x ≤ T + D x + log (1 + N) := hsplit.mono fun x hx => by
    refine log_split hx ?_ fun i => ?_
    · have h1 : a0 x - μ0 ≤ |a0 x - μ0| := le_abs_self _
      have h2 : 0 ≤ ∑ i, |a i x - b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : μ0 ≤ T := le_max_left _ _
      show a0 x ≤ T + D x
      simp only [D]; linarith
    · have h1 : a i x - b i ≤ |a i x - b i| := le_abs_self _
      have h2 := Finset.single_le_sum (f := fun i => |a i x - b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 := hb i
      have h4 := abs_nonneg (a0 x - μ0)
      show a i x - 1 / 2 * s * (p * (trace (Edir i) + κ)) ≤ T + D x
      simp only [D]; linarith
  have hfin := recFin_gs (p := p) hq hL
  have hAi : Integrable A (treeLaw P) :=
    (treeMeas_good_ae hr P γ (IsProbabilityMeasure.ne_zero _) (measurable_Hgs _ _) hfin).1
  have hAm : ∫ x, A x ∂treeLaw P = p * J := by
    rw [show J = Ist r q L - 1 / 2 * trace (Mst r q L) from rfl, ← casc_gs hr hq hL]
    exact ruelle_log hr P hPp γ (IsProbabilityMeasure.ne_zero _) _ (measurable_Hgs _ _) hfin
  have hint := integral_mono_ae hAi (((integrable_const T).add hDi).add (integrable_const (log (1 + (N : ℝ))))) hpt
  have hrhs : ∫ x, (((fun _ => T) + D + fun _ => log (1 + (N : ℝ)) : (List ℕ → ℝ) × (List ℕ → Fin p × Fin k → ℝ) → ℝ)) x ∂treeLaw P = T + ∫ x, D x ∂treeLaw P + log (1 + N) := by
    rw [integral_add' ((integrable_const T).add hDi) (integrable_const _), integral_add' (integrable_const T) hDi]
    simp
  rw [hAm, hrhs] at hint
  have herr : p * J ≤ T + η * p := by
    refine hint.trans ?_
    have e1 : ∑ i, (c r + V i * √(p : ℝ)) = (∑ _i : Fin k × Fin k × Bool, c r) + (∑ i, V i) * √(p : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    rw [e1] at hDle
    linarith
  have hT : T = μ0 := by
    refine max_eq_left ?_
    by_contra hcon
    push Not at hcon
    have h1 : T = p * (J - s * κ / 4) := max_eq_right hcon.le
    rw [h1] at herr
    have h2 : η * p ≤ s * κ / 8 * p := mul_le_mul_of_nonneg_right (min_le_right _ _) hp'.le
    have h3 : 0 < s * κ * p := by positivity
    linarith
  rw [hT] at herr
  have hgc := good_casc (r := r) hkp hq M hκ.le hGne
  have hfinal : p * J ≤ p * GpSt p r ((1 + k * κ) • q) + -(1 / 2) * (p * (trace M - κ * m1)) + ε * p := by
    have e1 : p * GpSt p r ((1 + k * κ) • q) = casc (r := r) (gPK p k) (lfE (stiefM p (1 : KM k)) fun ω R =>
        trace ((wF (fun l => (2 : ℝ) • ((1 + k * κ) • q) l) ω)ᵀ * R)) := by
      unfold GpSt; rw [mul_inv_cancel_left₀ hp'.ne']
    rw [e1]
    have h2 : η * p ≤ ε * p := mul_le_mul_of_nonneg_right (min_le_left _ _) hp'.le
    linarith
  rw [← hmin]
  have h3 : p * (Ist r q L - 1 / 2 * (κ * m1) - ε) ≤ p * GpSt p r ((1 + k * κ) • q) := by
    simp only [J] at hfinal
    linear_combination hfinal
  exact le_of_mul_le_mul_left h3 hp'

/-! ### The statement -/

/-- Pointwise convergence. -/
theorem gp_tendsto (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) : Tendsto (fun p => GpSt p r q) atTop (𝓝 (Gst r q)) := by
  obtain ⟨L, hL, hmin⟩ := stiefel_attain hr hq
  set m1 := ∑ a, ∑ b, |Mst r q L a b|
  have hm1 : 0 ≤ m1 := by positivity
  set Q := ∑ l ∈ range (r + 1), ∑ i, ∑ j, |q l i j|
  have hQ : 0 ≤ Q := by positivity
  have hQle : ∀ l ≤ r, ∀ i j, |q l i j| ≤ Q := fun l hl i j =>
    ((Finset.single_le_sum (f := fun j => |q l i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |q l i j|) (fun _ _ => by positivity) (Finset.mem_univ i))).trans
      (Finset.single_le_sum (f := fun l => ∑ i, ∑ j, |q l i j|) (fun _ _ => by positivity)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
  set CL := (k * k + 2 * k * (r + 1) : ℝ) * k
  have hCL : 0 ≤ CL := by positivity
  rw [Metric.tendsto_atTop']
  intro ε hε
  set κ := min (1 / (k + 1 : ℝ)) (ε / (4 * (m1 + CL * (k * Q) + 1)))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : k * κ ≤ 1 := by
    have h1 : κ ≤ 1 / (k + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hκ2 : κ * (m1 + CL * (k * Q) + 1) ≤ ε / 4 := by
    have h1 : κ ≤ ε / (4 * (m1 + CL * (k * Q) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hev := ((gp_lower hr hq hL hmin hκ (show 0 < ε / 4 by positivity)).and (gset_half k hκ)).and
    (((Filter.eventually_ge_atTop k).and (Filter.eventually_gt_atTop 0)).and
      (ev_sqrt_le (log 2) 0 (show 0 < ε / 4 by positivity)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun p hp => ?_⟩
  obtain ⟨⟨hlow, hG⟩, ⟨hkp, hp0⟩, hlog⟩ := hN p hp.le
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hup := gp_upper hr hp0 hkp hq hL hκ.le hκ1 hG
  have hlog2 : log 2 / p ≤ ε / 4 := by
    rw [div_le_iff₀ hp']; linarith
  have hscale : ∀ t : ℝ, 0 ≤ t → |t - 1| ≤ k * κ → |GpSt p r (t • q) - GpSt p r q| ≤ CL * (k * κ * Q) := fun t ht h => by
    refine gp_lip hr hp0 hkp (monoT_smul hq ht) hq (by positivity) fun l hl i j => ?_
    have e : (t • q) l i j - q l i j = (t - 1) * q l i j := by
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e, abs_mul]
    exact mul_le_mul h (hQle l hl i j) (abs_nonneg _) (by positivity)
  have h1 := abs_le.1 (hscale (1 - k * κ) (by linarith) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]))
  have h2 := abs_le.1 (hscale (1 + k * κ) (by positivity) (by rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]))
  rw [hmin] at hup
  rw [Real.dist_eq, abs_lt]
  have h3 : 0 ≤ κ * m1 := by positivity
  have h4 : κ * m1 + CL * (k * κ * Q) ≤ ε / 4 := by nlinarith
  have h5 : 0 ≤ CL * (k * κ * Q) := by positivity
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `G` is Lipschitz. -/
lemma gst_lip (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ l ≤ r, ∀ i j, |q l i j - q' l i j| ≤ δ) :
    |Gst r q - Gst r q'| ≤ (k * k + 2 * k * (r + 1)) * k * δ := by
  refine le_of_tendsto ((gp_tendsto hr hq).sub (gp_tendsto hr hq')).abs ?_
  filter_upwards [Filter.eventually_ge_atTop k, Filter.eventually_gt_atTop 0] with p hkp hp
  exact gp_lip hr hp hkp hq hq' hδ0 hδ

/-- **`prop:stiefel_cvx` (a)** (matrix Crisanti–Sommers formula): the minimum in `G(q)` is attained, and `G_p → G`
uniformly on bounded sets of monotone `q`. -/
theorem prop_stiefel_cvx_a (hr : 1 ≤ r) :
    (∀ q : ℕ → KM k, MonoT r q → ∃ L : KM k, L.PosDef ∧ Ist r q L = Gst r q) ∧
    ∀ M : ℝ, ∀ ε > 0, ∀ᶠ p in atTop, ∀ q : ℕ → KM k, MonoT r q → (M • (1 : KM k) - q r).PosSemidef →
      |GpSt p r q - Gst r q| ≤ ε := by
  refine ⟨fun q hq => stiefel_attain hr hq, fun M ε hε => ?_⟩
  set Q : Set (ℕ → KM k) := {q | MonoT r q ∧ (M • (1 : KM k) - q r).PosSemidef}
  have hQb : ∀ q ∈ Q, ∀ l ≤ r, ∀ i j, |q l i j| ≤ 2 * (|M| * k) := fun q hq l hl i j => by
    have h0 : (q l).PosSemidef := hq.1.psd l hl
    have h1 : (q r - q l).PosSemidef := hq.1.sub_psd hl le_rfl
    have h2 : (M • (1 : KM k) - q l).PosSemidef := by
      have := hq.2.add h1; rwa [sub_add_sub_cancel] at this
    have h3 := h2.trace_nonneg
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h3
    have h4 := psd_entry_le h0 i j
    have h5 : M * k ≤ |M| * k := mul_le_mul_of_nonneg_right (le_abs_self M) (Nat.cast_nonneg _)
    linarith
  set CL := (k * k + 2 * k * (r + 1) : ℝ) * k
  have hCL : 0 ≤ CL := by positivity
  set δ := ε / (3 * (CL + 1))
  have hδ : 0 < δ := by positivity
  have hCδ : CL * δ ≤ ε / 3 := by
    have : CL * δ = ε / 3 * (CL / (CL + 1)) := by simp only [δ]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  obtain ⟨T, hTQ, hTn⟩ := exists_net r hδ Q hQb
  have hev : ∀ᶠ p in atTop, ∀ t ∈ T, |GpSt p r t - Gst r t| ≤ ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro t ht
    have h := (gp_tendsto hr (hTQ t ht).1)
    have := (Metric.tendsto_nhds.1 h) (ε / 3) (by positivity)
    exact this.mono fun p hp => (by rw [← Real.dist_eq]; exact hp.le)
  filter_upwards [hev, Filter.eventually_ge_atTop k, Filter.eventually_gt_atTop 0] with p hpT hkp hp q hq hqM
  obtain ⟨t, ht, hqt⟩ := hTn q ⟨hq, hqM⟩
  have h1 := gp_lip hr hp hkp hq (hTQ t ht).1 hδ.le hqt
  have h2 := gst_lip hr hq (hTQ t ht).1 hδ.le hqt
  have h3 := hpT t ht
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **`thm:highT` (b)** (Stiefel manifolds, any `k`), and the outer term
`𝖳_out[A] + (λ/2)⟨A_r,Q_R⟩ = ψ^St(q)/(αλ) + o(1)` uniformly on `𝒦_A`, `q_l = (λ²α/2) Q_R^{1/2} A_l Q_R^{1/2}`. -/
theorem thm_highT_b (hk : 1 ≤ k) : ∃ C > 0, ∀ {α lam K : ℝ} {QL QR : KM k} {n p : ℕ → ℕ}
    {Φ : ∀ j, Mat (n j) k → ℝ}, 0 < α → Sizes α n p → 0 < lam → QL.PosSemidef → QR.PosSemidef →
    (∀ j, HighPhi QL K (Φ j)) → (1 - (lam * K) • QR).PosSemidef → ∀ r ≥ 1,
      HighTConcl C r QL QR lam (fun j => stiefM (p j) QR) Φ ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ A ∈ KA r QL,
        |Tout (n j) lam (stiefM (p j) QR) r A + lam / 2 * frob (A r) QR -
          (α * lam)⁻¹ * psiSt r fun l => (lam ^ 2 * α / 2) • (msq QR * A l * msq QR)| ≤ ε := by
  obtain ⟨Cc, hCc, hconc⟩ := thm_conc_k k
  refine ⟨(√(Cc + 10 * √k) + 1) / 2, by positivity, fun hα hs hlam hQL hQR hΦ hK r hr => ?_⟩
  exact thm_highT_b_of hCc.le (fun hG hr hε hcv hK0 hH hK' hS s hs' =>
    let h := hconc hG hr hε hcv hK0 hH hK' hS s hs'; h.1.trans h.2)
    (fun r hr => (prop_stiefel_cvx_a (k := k) hr).2) hα hs hlam hQL hQR hΦ hK hr


end GaussianComparison.Cascade
