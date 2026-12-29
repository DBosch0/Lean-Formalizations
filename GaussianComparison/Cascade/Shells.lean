/-
Paper V, `app:shells`: the proof of `lem:compact_shells` (a) (nets and smoothing) and (b) (reduction to shells). The
definitions `MinNet`, `PhiB`, `BallSets`, `EV1ext`, `topB` are in `NoSync.lean`; the proofs are here because they use
tools from `NucRed.lean`.

* *Nets* (`minNet_card`, `log_minNet_le`): a greedy net inside the set (Paper II's `net_of_bounded`) has at most
  `(1 + 2√C/η)^{mk}` points, so a minimal net has at most as many.
* *The soft maximum* `Φ_{R,β}` is convex (`PhiB_convex`, Hölder's inequality for `log Σ exp`) and smooth
  (`PhiB_contDiff`); its gradient is the Gibbs average `Σ_i w_i L_i` of the net points (`gradM_PhiB`, computed along
  lines), so `n Q_L − ∇Φᵀ∇Φ = Σ_i w_i (L_i − ∇Φ)ᵀ(L_i − ∇Φ) ⪰ 0` on a shell (`gram_jensen`).
* *The error* (`pt_bound`): pointwise in the noise, the soft maximum is within `β⁻¹ log|𝒩_L|` of the maximum over the
  net, and the min–max over the nets is within `η√n(√C_L + √C_R)‖W‖ + nϖ(η)` of the one over the sets (Paper II's
  `mmSet_net_le`). Then `E‖W‖ ≤ √(c₀(n+p))` (Paper II's `noise_expect`).
* *Part (b)* (`shells_b_fixed` at one size, then `lem_compact_shells_b`): the points of a net of `I_R` are sorted by the
  cell of `RᵀR/p` in a grid of mesh `η/(k+1)` on the entries `(i ≤ j)`, indexed by `Sym2 (Fin k)`, so there are at most
  `(C/η)^{k(k+1)/2}` classes (`classes_exist`). In a class with representative `R_m`, `Q_m = R_mᵀR_m/p + ηI` and the
  appended rows are `(pQ_m − RᵀR)^{1/2}` (`appR`), of squared norm `≤ 2pkη`. The first `p` columns of the larger
  matrix have the law of `X` (`iotaN`, `integral_iotaN`), and the last `k` columns change the value by
  `√(nC_L)√(2kη)‖X'‖_F` (`class_cmp`). Each class value is Lipschitz in the noise with constant `O(√n)` (`V_lip`), so
  `E min = min E` up to `m(4K + 1)` (`iInf_integral_le`, `abs_dev_le`), which is `o(n)` since `m` does not depend on
  `n`. The rate `η(√C_L + √C_R)√(c₀(1 + p/n))` is compared with its limit at `p/n → α⁻¹`; the difference goes into `ρ`.

Everything here is proved.
-/
import GaussianComparison.Cascade.NucRed

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k : ℕ}

/-! ### Cardinality of minimal nets -/

lemma minNet_card {m : ℕ} (hm : 0 < m) {S : Set (Mat m k)} {C : ℝ} (hS : ∀ L ∈ S, frob L L ≤ m * C)
    {η : ℝ} (hη : 0 < η) {a : ℕ} {N : Fin a → Mat m k} (hN : MinNet m S N η) :
    (a : ℝ) ≤ (1 + 2 * √C / η) ^ (m * k) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm := Real.sqrt_pos.2 hm'
  obtain ⟨T, hTS, hTc, hTcov⟩ := net_of_bounded (E := EuclideanSpace ℝ (Fin m × Fin k)) (S := vecE '' S)
    (R := √(m : ℝ) * √C) (s := η * √(m : ℝ)) (by positivity) (by positivity) (by
      rintro _ ⟨L, hL, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg (vecE L)), norm_vecE_sq, ← Real.sqrt_mul hm'.le]
      exact Real.sqrt_le_sqrt (by simpa [frob] using hS L hL))
  set T' := T.image unvecE
  let N' : Fin T'.card → Mat m k := fun i => (T'.equivFin.symm i : Mat m k)
  have hnet : IsNet (m : ℝ) S N' η := by
    refine ⟨fun i => ?_, fun L hL => ?_⟩
    · obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 (T'.equivFin.symm i).2
      obtain ⟨L', hL', rfl⟩ := hTS hc
      simp only [N']; rw [← hce]; exact hL'
    · obtain ⟨c, hc, hd⟩ := hTcov (vecE L) ⟨L, hL, rfl⟩
      obtain ⟨L', hL', rfl⟩ := hTS hc
      have hmem : L' ∈ T' := Finset.mem_image.2 ⟨vecE L', hc, rfl⟩
      refine ⟨T'.equivFin ⟨L', hmem⟩, ?_⟩
      simp only [N', Equiv.symm_apply_apply]
      rw [dist_vecE] at hd
      rw [div_le_iff₀ hsm]
      simpa [frob] using hd
  have h1 : (a : ℝ) ≤ T'.card := by exact_mod_cast hN.2 _ N' hnet
  have h2 : (T'.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_image_le
  have h3 : (1 + 2 * (√(m : ℝ) * √C) / (η * √(m : ℝ))) = 1 + 2 * √C / η := by
    field_simp
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h3] at hTc
  linarith

lemma log_minNet_le {m : ℕ} (hm : 0 < m) {S : Set (Mat m k)} {C : ℝ} (hS : ∀ L ∈ S, frob L L ≤ m * C)
    {η : ℝ} (hη : 0 < η) {a : ℕ} {N : Fin a → Mat m k} (hN : MinNet m S N η) :
    log a ≤ m * k * log (1 + 2 * √C / η) := by
  have h := minNet_card hm hS hη hN
  have h1 : 1 ≤ 1 + 2 * √C / η := by have : 0 ≤ 2 * √C / η := by positivity
                                     linarith
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  · have := Real.log_le_log (by exact_mod_cast h0) h
    rw [Real.log_pow] at this
    push_cast at this; linarith

/-! ### Log-sum-exp -/

lemma lse_convex {a : ℕ} (ha : 0 < a) (x y : Fin a → ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    log (∑ i, exp (θ * x i + (1 - θ) * y i)) ≤ θ * log (∑ i, exp (x i)) + (1 - θ) * log (∑ i, exp (y i)) := by
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hSx : 0 < ∑ i, exp (x i) := Finset.sum_pos (fun i _ => exp_pos _) hne
  have hSy : 0 < ∑ i, exp (y i) := Finset.sum_pos (fun i _ => exp_pos _) hne
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  rcases h1.eq_or_lt with rfl | h1'
  · simp
  have hq : 0 < 1 - θ := by linarith
  have hH := Real.holderConjugate_one_div h0' hq (by ring)
  have hol := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun i => exp (θ * x i))
    (g := fun i => exp ((1 - θ) * y i)) hH (fun i _ => (exp_pos _).le) (fun i _ => (exp_pos _).le)
  have ex : ∀ (c z : ℝ), 0 < c → exp (c * z) ^ (1 / c) = exp z := fun c z hc => by
    rw [← Real.exp_mul]; congr 1; field_simp
  simp only [ex θ _ h0', ex (1 - θ) _ hq, one_div_one_div, ← Real.exp_add] at hol
  have hpos : 0 < ∑ i, exp (θ * x i + (1 - θ) * y i) := Finset.sum_pos (fun i _ => exp_pos _) hne
  have := Real.log_le_log hpos hol
  rwa [Real.log_mul (Real.rpow_pos_of_pos hSx _).ne' (Real.rpow_pos_of_pos hSy _).ne', Real.log_rpow hSx,
    Real.log_rpow hSy] at this

/-- `Y ↦ ⟨A, Y⟩_F` as a continuous linear map. -/
def frobL (A : Mat n k) : Mat n k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => frob A Y
      map_add' := fun Y Y' => by simp only [frob, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y => by
        simp only [frob, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }

lemma frobL_apply (A Y : Mat n k) : frobL A Y = frob A Y := rfl

lemma frobL_single (A : Mat n k) (i : Fin n) (j : Fin k) : frobL A (Matrix.single i j 1) = A i j := by
  rw [frobL_apply, frob, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
  · simp
  · intro b _ hb; refine Finset.sum_eq_zero fun c _ => ?_; simp [Matrix.single_apply, Ne.symm hb]
  · simp

lemma PhiB_eq {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (R : Mat p k) :
    PhiB NL f β R = fun Y => β⁻¹ * log ((a : ℝ)⁻¹ * ∑ i, exp (β * (frobL (NL i) Y + f (NL i) R))) := by
  funext Y; simp only [PhiB, frobL_apply, frob_eq_trace]

lemma PhiB_convex {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) {β : ℝ} (hβ : 0 < β) (R : Mat p k) :
    ConvexOn ℝ Set.univ (PhiB NL f β R) := by
  rcases Nat.eq_zero_or_pos a with h0 | ha
  · subst h0
    have : PhiB NL f β R = fun _ => 0 := by funext Y; simp [PhiB]
    rw [this]; exact convexOn_const 0 convex_univ
  rw [PhiB_eq]
  refine ⟨convex_univ, fun Y _ Y' _ s t hs ht hst => ?_⟩
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have ha' : (0 : ℝ) < (a : ℝ)⁻¹ := by positivity
  have hS : ∀ Z : Mat n k, 0 < ∑ i, exp (β * (frobL (NL i) Z + f (NL i) R)) := fun Z =>
    Finset.sum_pos (fun i _ => exp_pos _) hne
  simp only [smul_eq_mul]
  rw [Real.log_mul ha'.ne' (hS _).ne', Real.log_mul ha'.ne' (hS _).ne', Real.log_mul ha'.ne' (hS _).ne']
  have ht' : t = 1 - s := by linarith
  have key := lse_convex ha (fun i => β * (frobL (NL i) Y + f (NL i) R))
    (fun i => β * (frobL (NL i) Y' + f (NL i) R)) hs (by linarith)
  have e : ∀ i, β * (frobL (NL i) (s • Y + t • Y') + f (NL i) R) =
      s * (β * (frobL (NL i) Y + f (NL i) R)) + (1 - s) * (β * (frobL (NL i) Y' + f (NL i) R)) := fun i => by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ht']; ring
  simp only [e]
  subst ht'
  have hb : 0 < β⁻¹ := inv_pos.2 hβ
  have := mul_le_mul_of_nonneg_left key hb.le
  nlinarith

lemma PhiB_contDiff {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (R : Mat p k) :
    ContDiff ℝ (⊤ : ℕ∞) (PhiB NL f β R) := by
  rcases Nat.eq_zero_or_pos a with h0 | ha
  · subst h0
    have : PhiB NL f β R = fun _ => 0 := by funext Y; simp [PhiB]
    rw [this]; exact contDiff_const
  rw [PhiB_eq]
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have ha' : (0 : ℝ) < (a : ℝ)⁻¹ := by positivity
  refine contDiff_const.mul (ContDiff.log (contDiff_const.mul (ContDiff.sum fun i _ =>
    (contDiff_const.mul ((frobL (NL i)).contDiff.add contDiff_const)).exp)) fun Y => ?_)
  exact (mul_pos ha' (Finset.sum_pos (fun i _ => exp_pos _) hne)).ne'

/-- The Gibbs weights of the soft maximum. -/
def wB {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (R : Mat p k) (Y : Mat n k)
    (i : Fin a) : ℝ :=
  exp (β * (frobL (NL i) Y + f (NL i) R)) / ∑ j, exp (β * (frobL (NL j) Y + f (NL j) R))

lemma PhiB_line {a : ℕ} (ha : 0 < a) (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) {β : ℝ}
    (hβ : 0 < β) (R : Mat p k) (Y H : Mat n k) :
    HasDerivAt (fun t : ℝ => PhiB NL f β R (Y + t • H)) (∑ i, wB NL f β R Y i * frob (NL i) H) 0 := by
  rw [PhiB_eq]
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have ha' : (0 : ℝ) < (a : ℝ)⁻¹ := by positivity
  set S := ∑ j, exp (β * (frobL (NL j) Y + f (NL j) R))
  have hS : 0 < S := Finset.sum_pos (fun i _ => exp_pos _) hne
  have e : ∀ (i : Fin a) (t : ℝ), β * (frobL (NL i) (Y + t • H) + f (NL i) R) =
      β * (frobL (NL i) Y + f (NL i) R) + t * (β * frob (NL i) H) := fun i t => by
    rw [map_add, map_smul, smul_eq_mul, frobL_apply (NL i) H]; ring
  simp only [e]
  have hi : ∀ i : Fin a, HasDerivAt (fun t : ℝ => exp (β * (frobL (NL i) Y + f (NL i) R) + t * (β * frob (NL i) H)))
      (exp (β * (frobL (NL i) Y + f (NL i) R)) * (β * frob (NL i) H)) 0 := fun i => by
    have h1 : HasDerivAt (fun t : ℝ => β * (frobL (NL i) Y + f (NL i) R) + t * (β * frob (NL i) H))
        (β * frob (NL i) H) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (β * frob (NL i) H)).const_add (β * (frobL (NL i) Y + f (NL i) R))
    simpa using h1.exp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i
  have hg := hsum.const_mul ((a : ℝ)⁻¹)
  have hv : (a : ℝ)⁻¹ * ∑ i, exp (β * (frobL (NL i) Y + f (NL i) R) + (0 : ℝ) * (β * frob (NL i) H)) ≠ 0 := by
    simp only [zero_mul, add_zero]; exact (mul_pos ha' hS).ne'
  have h := (hg.log hv).const_mul β⁻¹
  convert h using 1
  simp only [zero_mul, add_zero, wB]
  have e1 : ∑ i, exp (β * (frobL (NL i) Y + f (NL i) R)) / S * frob (NL i) H =
      (∑ i, exp (β * (frobL (NL i) Y + f (NL i) R)) * frob (NL i) H) / S := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, exp (β * (frobL (NL i) Y + f (NL i) R)) * (β * frob (NL i) H) =
      β * ∑ i, exp (β * (frobL (NL i) Y + f (NL i) R)) * frob (NL i) H := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  field_simp
  rfl

lemma wB_nonneg {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (R : Mat p k) (Y : Mat n k)
    (i : Fin a) : 0 ≤ wB NL f β R Y i :=
  div_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ => (exp_pos _).le)

lemma wB_sum {a : ℕ} (ha : 0 < a) (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (R : Mat p k)
    (Y : Mat n k) : ∑ i, wB NL f β R Y i = 1 := by
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ j, exp (β * (frobL (NL j) Y + f (NL j) R)) := Finset.sum_pos (fun i _ => exp_pos _) hne
  simp only [wB, ← Finset.sum_div]; exact div_self hS.ne'

lemma gradM_PhiB {a : ℕ} (ha : 0 < a) (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) {β : ℝ}
    (hβ : 0 < β) (R : Mat p k) (Y : Mat n k) :
    gradM (PhiB NL f β R) Y = ∑ i, wB NL f β R Y i • NL i := by
  have hd : DifferentiableAt ℝ (PhiB NL f β R) Y :=
    ((PhiB_contDiff NL f β R).differentiable (by simp)) Y
  ext r c
  have hl := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single r c (1 : ℝ))).const_add Y
  simp only [id, one_smul] at hl
  have h1 := (by simpa using hd.hasFDerivAt : HasFDerivAt (PhiB NL f β R) (fderiv ℝ (PhiB NL f β R) Y)
    (Y + (0 : ℝ) • Matrix.single r c (1 : ℝ))).comp_hasDerivAt (0 : ℝ) hl
  have h2 := PhiB_line ha NL f hβ R Y (Matrix.single r c 1)
  have := h1.unique h2
  show fderiv ℝ (PhiB NL f β R) Y (Matrix.single r c 1) = _
  refine this.trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, ← frobL_apply, frobL_single]

/-- Jensen for Gram matrices: `Σ wᵢ AᵢᵀAᵢ − ḡᵀḡ ⪰ 0` for probability weights. -/
lemma gram_jensen {a : ℕ} (A : Fin a → Mat n k) (w : Fin a → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i • ((A i)ᵀ * A i) - (∑ i, w i • A i)ᵀ * (∑ i, w i • A i)).PosSemidef := by
  set g := ∑ i, w i • A i
  have e : ∑ i, w i • ((A i)ᵀ * A i) - gᵀ * g = ∑ i, w i • ((A i - g)ᵀ * (A i - g)) := by
    have h1 : ∀ i, w i • ((A i - g)ᵀ * (A i - g)) =
        w i • ((A i)ᵀ * A i) - (w i • A i)ᵀ * g - gᵀ * (w i • A i) + w i • (gᵀ * g) := fun i => by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub]
      abel
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum]
    abel
  rw [e]
  exact posSemidef_sum _ fun i _ => by
    have := (posSemidef_conjTranspose_mul_self (A i - g)).smul (hw i)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this


/-! ### Soft maximum versus maximum -/

lemma PhiB_bounds {a : ℕ} (ha : 0 < a) (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) {β : ℝ}
    (hβ : 0 < β) (R : Mat p k) (Y : Mat n k) :
    PhiB NL f β R Y ≤ ⨆ i, (frob (NL i) Y + f (NL i) R) ∧
      (⨆ i, (frob (NL i) Y + f (NL i) R)) - β⁻¹ * log a ≤ PhiB NL f β R Y := by
  haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  set h : Fin a → ℝ := fun i => frob (NL i) Y + f (NL i) R
  set M := ⨆ i, h i
  have hle : ∀ i, h i ≤ M := fun i => le_ciSup (Set.finite_range h).bddAbove i
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := h)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ i, exp (β * h i) := Finset.sum_pos (fun i _ => exp_pos _) hne
  have eP : PhiB NL f β R Y = β⁻¹ * log ((a : ℝ)⁻¹ * ∑ i, exp (β * h i)) := by
    simp only [PhiB, h, frob_eq_trace]
  have hb : 0 < β⁻¹ := inv_pos.2 hβ
  rw [eP, Real.log_mul (inv_pos.2 ha').ne' hS.ne', Real.log_inv]
  constructor
  · have h1 : ∑ i, exp (β * h i) ≤ a * exp (β * M) := by
      calc ∑ i, exp (β * h i) ≤ ∑ _i : Fin a, exp (β * M) :=
            Finset.sum_le_sum fun i _ => exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle i) hβ.le)
        _ = a * exp (β * M) := by simp
    have h2 : log (∑ i, exp (β * h i)) ≤ log a + β * M := by
      rw [← Real.log_exp (β * M), ← Real.log_mul ha'.ne' (exp_pos _).ne']
      exact Real.log_le_log hS h1
    have : β⁻¹ * (-log a + log (∑ i, exp (β * h i))) ≤ β⁻¹ * (β * M) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at this
  · have h1 : exp (β * M) ≤ ∑ i, exp (β * h i) := by
      rw [show M = h i₀ from hi₀.symm]; exact Finset.single_le_sum (f := fun i => exp (β * h i)) (fun i _ => (exp_pos _).le)
        (Finset.mem_univ i₀)
    have h2 : β * M ≤ log (∑ i, exp (β * h i)) := by
      rw [← Real.log_exp (β * M)]; exact Real.log_le_log (exp_pos _) h1
    have : β⁻¹ * (β * M) ≤ β⁻¹ * (log (∑ i, exp (β * h i))) := mul_le_mul_of_nonneg_left h2 hb.le
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at this
    nlinarith

lemma abs_ciInf_sub_le {b : ℕ} (hb : 0 < b) (g h : Fin b → ℝ) {ε : ℝ} (hg : ∀ j, |g j - h j| ≤ ε) :
    |(⨅ j, g j) - ⨅ j, h j| ≤ ε := by
  haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have bg : BddBelow (Set.range g) := (Set.finite_range g).bddBelow
  have bh : BddBelow (Set.range h) := (Set.finite_range h).bddBelow
  rw [abs_le]; constructor
  · have : (⨅ j, h j) - ε ≤ ⨅ j, g j := le_ciInf fun j => by
      linarith [ciInf_le bh j, (abs_le.1 (hg j)).1]
    linarith
  · have : (⨅ j, g j) - ε ≤ ⨅ j, h j := le_ciInf fun j => by
      linarith [ciInf_le bg j, (abs_le.1 (hg j)).2]
    linarith

lemma mmSet_range {a b : ℕ} (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (H : Mat n k → Mat p k → ℝ) :
    mmSet (Set.range NL) (Set.range NR) H = ⨅ j, ⨆ i, H (NL i) (NR j) := by
  simp only [mmSet]
  rw [← Set.range_comp]
  have : supSet (Set.range NL) H ∘ NR = fun j => ⨆ i, H (NL i) (NR j) := funext fun j => by
    simp only [Function.comp_apply, supSet]; rw [← Set.range_comp]; rfl
  rw [this]; rfl

/-! ### The modulus of the min–max field -/

/-- `‖W‖` for the Gaussian block of the noise. -/
abbrev Wop (ω : Noise n p k → ℝ) : ℝ := GaussianComparison.Static.opn (Xof fun e => ω (Sum.inl e))

lemma sqrt_frob_le_of {m : ℕ} {L : Mat m k} {C : ℝ} (h : frob L L ≤ m * C) : √(frob L L) ≤ √(m : ℝ) * √C := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt h

lemma Zc_mod (hn : 0 < n) (hp : 0 < p) {CL CR : ℝ} {L L' : Mat n k} {R R' : Mat p k}
    (hL' : frob L' L' ≤ n * CL) (hR : frob R R ≤ p * CR) {δ : ℝ} (hd : dLR L L' R R' ≤ δ) (ω : Noise n p k → ℝ) :
    |Zc L R ω - Zc L' R' ω| ≤ δ * √(n : ℝ) * (√CL + √CR) * Wop ω := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsp := Real.sqrt_pos.2 hpr
  set W : Matrix (Fin n) (Fin p) ℝ := Xof fun e => ω (Sum.inl e)
  have hW : 0 ≤ GaussianComparison.Static.opn W := norm_nonneg _
  have e : Zc L R ω - Zc L' R' ω = (√(p : ℝ))⁻¹ * (trace ((L - L')ᵀ * W * R) + trace (L'ᵀ * W * (R - R'))) := by
    simp only [Zc, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]; ring
  have h1 := abs_trace_le_opn (L - L') W R
  have h2 := abs_trace_le_opn L' W (R - R')
  have hdL := dLR_left_le hd hn
  have hdR := dLR_right_le hd hp
  have hR' := sqrt_frob_le_of hR
  have hL'' := sqrt_frob_le_of hL'
  have hδ : 0 ≤ δ := le_trans (by unfold dLR; positivity) hd
  rw [e, abs_mul, abs_inv, abs_of_pos hsp]
  have h3 : |trace ((L - L')ᵀ * W * R) + trace (L'ᵀ * W * (R - R'))| ≤
      GaussianComparison.Static.opn W * (δ * √(n : ℝ)) * (√(p : ℝ) * √CR) +
        GaussianComparison.Static.opn W * (√(n : ℝ) * √CL) * (δ * √(p : ℝ)) := by
    refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) (h2.trans ?_))
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hdL hW) hR' (Real.sqrt_nonneg _) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hL'' hW) hdR (Real.sqrt_nonneg _) (by positivity)
  rw [inv_mul_le_iff₀ hsp]
  refine h3.trans (le_of_eq ?_)
  show _ = √(p : ℝ) * (δ * √(n : ℝ) * (√CL + √CR) * GaussianComparison.Static.opn W)
  ring

lemma H_mod (hn : 0 < n) (hp : 0 < p) {CL CR : ℝ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ}
    {f : Mat n k → Mat p k → ℝ} (hB : BallSets n p k CL CR SL SR ϖ f) {L L' : Mat n k} {R R' : Mat p k}
    (hL : L ∈ SL) (hL' : L' ∈ SL) (hR : R ∈ SR) (hR' : R' ∈ SR) {δ : ℝ} (hd : dLR L L' R R' ≤ δ)
    (ω : Noise n p k → ℝ) :
    |(Zc L R ω + f L R) - (Zc L' R' ω + f L' R')| ≤ δ * √(n : ℝ) * (√CL + √CR) * Wop ω + n * ϖ δ := by
  have h1 := Zc_mod hn hp (hB.bdL L' hL') (hB.bdR R hR) hd ω
  have h2 : |f L R - f L' R'| ≤ n * ϖ δ :=
    (hB.cont L hL L' hL' R hR R' hR').trans (mul_le_mul_of_nonneg_left (hB.modu.mono hd) (Nat.cast_nonneg _))
  have : (Zc L R ω + f L R) - (Zc L' R' ω + f L' R') = (Zc L R ω - Zc L' R' ω) + (f L R - f L' R') := by ring
  rw [this]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma dLR_le_diam {CL CR : ℝ} {L L' : Mat n k} {R R' : Mat p k} (hL : frob L L ≤ n * CL) (hL' : frob L' L' ≤ n * CL)
    (hR : frob R R ≤ p * CR) (hR' : frob R' R' ≤ p * CR) (hn : 0 < n) (hp : 0 < p) :
    dLR L L' R R' ≤ 2 * √CL + 2 * √CR := by
  have hsn := Real.sqrt_pos.2 (show (0 : ℝ) < n by exact_mod_cast hn)
  have hsp := Real.sqrt_pos.2 (show (0 : ℝ) < p by exact_mod_cast hp)
  have tL : √(frob (L - L') (L - L')) ≤ √(n : ℝ) * (2 * √CL) := by
    have := sqrt_frob_add_le' L (-L')
    rw [← sub_eq_add_neg] at this
    have e : frob (-L') (-L') = frob L' L' := by simp [frob]
    rw [e] at this
    linarith [sqrt_frob_le_of hL, sqrt_frob_le_of hL']
  have tR : √(frob (R - R') (R - R')) ≤ √(p : ℝ) * (2 * √CR) := by
    have := sqrt_frob_add_le' R (-R')
    rw [← sub_eq_add_neg] at this
    have e : frob (-R') (-R') = frob R' R' := by simp [frob]
    rw [e] at this
    linarith [sqrt_frob_le_of hR, sqrt_frob_le_of hR']
  unfold dLR
  have a1 : √(frob (L - L') (L - L')) / √(n : ℝ) ≤ 2 * √CL := by
    rw [div_le_iff₀ hsn]; linarith
  have a2 : √(frob (R - R') (R - R')) / √(p : ℝ) ≤ 2 * √CR := by
    rw [div_le_iff₀ hsp]; linarith
  linarith

/-- The pointwise comparison: soft min–max over the nets against the min–max over the sets. -/
lemma pt_bound {CL CR : ℝ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ} {f : Mat n k → Mat p k → ℝ}
    (hB : BallSets n p k CL CR SL SR ϖ f) {η : ℝ} {a b : ℕ} {NL : Fin a → Mat n k} {NR : Fin b → Mat p k}
    (hNL : IsNet n SL NL η) (hNR : IsNet p SR NR η) (ha : 0 < a) (hb : 0 < b) {β : ℝ} (hβ : 0 < β)
    (ω : Noise n p k → ℝ) :
    |sInf (Set.range fun j => PhiB NL f β (NR j) (Xc ω * NR j)) - mmSet SL SR (fun L R => Zc L R ω + f L R)| ≤
      β⁻¹ * log a + (η * √(n : ℝ) * (√CL + √CR) * Wop ω + n * ϖ η) := by
  have hn := hB.hn
  have hp := hB.hp
  set H : Mat n k → Mat p k → ℝ := fun L R => Zc L R ω + f L R
  -- soft max against max over the net
  have e1 : ∀ i j, frob (NL i) (Xc ω * NR j) + f (NL i) (NR j) = H (NL i) (NR j) := fun i j => by
    simp only [H, frob_eq_trace, Zc_eq]
  have s1 : |sInf (Set.range fun j => PhiB NL f β (NR j) (Xc ω * NR j)) - mmSet (Set.range NL) (Set.range NR) H| ≤
      β⁻¹ * log a := by
    rw [mmSet_range]
    refine abs_ciInf_sub_le hb _ _ fun j => ?_
    obtain ⟨u, l⟩ := PhiB_bounds ha NL f hβ (NR j) (Xc ω * NR j)
    simp only [e1] at u l
    have : 0 ≤ β⁻¹ * log a := mul_nonneg (inv_pos.2 hβ).le (Real.log_natCast_nonneg a)
    rw [abs_le]; constructor <;> linarith
  -- net against set
  obtain ⟨L₀, hL₀⟩ := hB.neL
  obtain ⟨R₀, hR₀⟩ := hB.neR
  have s2 : |mmSet SL SR H - mmSet (Set.range NL) (Set.range NR) H| ≤
      η * √(n : ℝ) * (√CL + √CR) * Wop ω + n * ϖ η := by
    refine mmSet_net_le (δ := η) (w := η * √(n : ℝ) * (√CL + √CR) * Wop ω + n * ϖ η) (Set.range_subset_iff.2 hNL.1) (Set.range_subset_iff.2 hNR.1) ⟨NL ⟨0, ha⟩, ⟨_, rfl⟩⟩
      ⟨NR ⟨0, hb⟩, ⟨_, rfl⟩⟩ (fun L hL => ?_) (fun R hR => ?_)
      ⟨|H L₀ R₀| + ((2 * √CL + 2 * √CR) * √(n : ℝ) * (√CL + √CR) * Wop ω + n * ϖ (2 * √CL + 2 * √CR)),
        fun L hL R hR => ?_⟩
      (fun L hL L' hL' R hR R' hR' hd => H_mod hn hp hB hL hL' hR hR' hd ω)
    · obtain ⟨i, hi⟩ := hNL.2 L hL; exact ⟨NL i, ⟨i, rfl⟩, hi⟩
    · obtain ⟨i, hi⟩ := hNR.2 R hR; exact ⟨NR i, ⟨i, rfl⟩, hi⟩
    · have hd := dLR_le_diam (hB.bdL L hL) (hB.bdL L₀ hL₀) (hB.bdR R hR) (hB.bdR R₀ hR₀) hn hp
      have := H_mod hn hp hB hL hL₀ hR hR₀ hd ω
      have h0 := abs_sub_abs_le_abs_sub (H L R) (H L₀ R₀)
      change |H L R| ≤ |H L₀ R₀| + ((2 * √CL + 2 * √CR) * √(n : ℝ) * (√CL + √CR) * Wop ω +
        n * ϖ (2 * √CL + 2 * √CR))
      linarith
  rw [abs_sub_comm] at s2
  calc _ = |(sInf (Set.range fun j => PhiB NL f β (NR j) (Xc ω * NR j)) - mmSet (Set.range NL) (Set.range NR) H) +
        (mmSet (Set.range NL) (Set.range NR) H - mmSet SL SR H)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add s1 s2)


/-! ### Integrability -/

lemma Zc_lip {CL CR : ℝ} (hp : 0 < p) {L : Mat n k} {R : Mat p k} (hL : frob L L ≤ n * CL)
    (hR : frob R R ≤ p * CR) (x y : Noise n p k → ℝ) :
    |Zc L R x - Zc L R y| ≤ (√(n : ℝ) * √CL) * √CR * √(∑ e, (x e - y e) ^ 2) := by
  rw [Zc_eq, Zc_eq, ← trace_sub, ← Matrix.mul_sub, ← Matrix.sub_mul, ← frob_eq_trace]
  refine (abs_frob_le_nF _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (sqrt_frob_le_of hL) (nF_XcR_sub_le hp hR x y) (Real.sqrt_nonneg _) (by positivity)

lemma H_bdd {CL CR : ℝ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ} {f : Mat n k → Mat p k → ℝ}
    (hB : BallSets n p k CL CR SL SR ϖ f) (ω : Noise n p k → ℝ) :
    ∃ M, ∀ L ∈ SL, ∀ R ∈ SR, |Zc L R ω + f L R| ≤ M := by
  obtain ⟨L₀, hL₀⟩ := hB.neL
  obtain ⟨R₀, hR₀⟩ := hB.neR
  refine ⟨|Zc L₀ R₀ ω + f L₀ R₀| + ((2 * √CL + 2 * √CR) * √(n : ℝ) * (√CL + √CR) * Wop ω +
    n * ϖ (2 * √CL + 2 * √CR)), fun L hL R hR => ?_⟩
  have hd := dLR_le_diam (hB.bdL L hL) (hB.bdL L₀ hL₀) (hB.bdR R hR) (hB.bdR R₀ hR₀) hB.hn hB.hp
  have := H_mod hB.hn hB.hp hB hL hL₀ hR hR₀ hd ω
  have h0 := abs_sub_abs_le_abs_sub (Zc L R ω + f L R) (Zc L₀ R₀ ω + f L₀ R₀)
  linarith

lemma G_integrable {CL CR : ℝ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ}
    {f : Mat n k → Mat p k → ℝ} (hB : BallSets n p k CL CR SL SR ϖ f) :
    Integrable (fun ω => mmSet SL SR (fun L R => Zc L R ω + f L R)) (gam n p k) := by
  have hK : 0 ≤ (√(n : ℝ) * √CL) * √CR := by positivity
  refine (conc_pack (F := fun ω => mmSet SL SR (fun L R => Zc L R ω + f L R)) hK fun x y => ?_).1
  refine mmSet_euclid_lip hB.neL hB.neR (H := fun L R ω => Zc L R ω + f L R) (H_bdd hB) (fun L hL R hR x y => ?_) x y
  have := Zc_lip hB.hp (hB.bdL L hL) (hB.bdR R hR) x y
  simpa using this

/-! ### `lem:compact_shells` (a) -/

/-- **`lem:compact_shells` (a)** (nets and smoothing). -/
theorem lem_compact_shells_a (k : ℕ) (ab CL CR : ℝ) : ∃ C > 0, ∀ (n p : ℕ) (SL : Set (Mat n k)) (SR : Set (Mat p k))
    (ϖ : ℝ → ℝ) (f : Mat n k → Mat p k → ℝ), BallSets n p k CL CR SL SR ϖ f →
    (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → ∀ η ∈ Set.Ioc (0 : ℝ) 1,
    ∀ (a b : ℕ) (NL : Fin a → Mat n k) (NR : Fin b → Mat p k), MinNet n SL NL η → MinNet p SR NR η →
      log b ≤ p * k * log (1 + 2 * √CR / η) ∧ log a ≤ n * k * log (1 + 2 * √CL / η) ∧
      ∀ β > 0,
        (∀ R, ConvexOn ℝ Set.univ (PhiB NL f β R) ∧ ContDiff ℝ (⊤ : ℕ∞) (PhiB NL f β R)) ∧
        (∀ QL : KM k, SL ⊆ shell n QL →
          ∀ R Y, ((n : ℝ) • QL - (gradM (PhiB NL f β R) Y)ᵀ * gradM (PhiB NL f β R) Y).PosSemidef) ∧
        |(∫ ω, sInf (Set.range fun i => PhiB NL f β (NR i) (Xc ω * NR i)) ∂gam n p k) / n - EV1 SL SR f / n| ≤
          C * (η + ϖ η + 1 / β * log (C / η)) := by
  set c₀ : ℝ := 32 * GaussianComparison.Gauss.gm 1 + 1
  have hc₀ : 0 < c₀ := by have := GaussianComparison.Gauss.gm_nonneg 1; positivity
  set D : ℝ := (√CL + √CR) * √(c₀ * (1 + |ab|))
  have hD : 0 ≤ D := by positivity
  refine ⟨1 + k + 2 * √CL + D, by positivity, fun n p SL SR ϖ f hB hab1 hab2 η hη a b NL NR hNL hNR => ?_⟩
  set C : ℝ := 1 + k + 2 * √CL + D
  have hn := hB.hn
  have hp := hB.hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨L₀, hL₀⟩ := hB.neL
  obtain ⟨R₀, hR₀⟩ := hB.neR
  have ha : 0 < a := (hNL.1.2 L₀ hL₀).choose.pos
  have hb : 0 < b := (hNR.1.2 R₀ hR₀).choose.pos
  have hlogA := log_minNet_le hn hB.bdL hη.1 hNL
  refine ⟨log_minNet_le hp hB.bdR hη.1 hNR, hlogA, fun β hβ => ⟨fun R => ⟨PhiB_convex NL f hβ R,
    PhiB_contDiff NL f β R⟩, fun QL hQL R Y => ?_, ?_⟩⟩
  · rw [gradM_PhiB ha NL f hβ R Y]
    have J := gram_jensen NL (wB NL f β R Y) (wB_nonneg NL f β R Y) (wB_sum ha NL f β R Y)
    have hsh : ∀ i, (NL i)ᵀ * NL i = (n : ℝ) • QL := fun i => hQL (hNL.1.1 i)
    have e : ∑ i, wB NL f β R Y i • ((NL i)ᵀ * NL i) = (n : ℝ) • QL := by
      simp_rw [hsh]; rw [← Finset.sum_smul, wB_sum ha, one_smul]
    rwa [e] at J
  · set F : (Noise n p k → ℝ) → ℝ := fun ω => sInf (Set.range fun i => PhiB NL f β (NR i) (Xc ω * NR i))
    set G : (Noise n p k → ℝ) → ℝ := fun ω => mmSet SL SR (fun L R => Zc L R ω + f L R)
    obtain ⟨⟨hWi, hWe⟩, -, -⟩ := noise_expect (k := k) hn hp
    have hGi : Integrable G (gam n p k) := G_integrable hB
    set c₁ : ℝ := η * √(n : ℝ) * (√CL + √CR)
    have hη0 := hη.1
    have hc₁ : 0 ≤ c₁ := by positivity
    have hbd : Integrable (fun ω => β⁻¹ * log a + (c₁ * Wop ω + n * ϖ η)) (gam n p k) :=
      (integrable_const _).add ((hWi.const_mul c₁).add (integrable_const _))
    have hpt : ∀ ω, |F ω - G ω| ≤ β⁻¹ * log a + (c₁ * Wop ω + n * ϖ η) := fun ω =>
      pt_bound hB hNL.1 hNR.1 ha hb hβ ω
    have hFm : Measurable F := by
      show Measurable fun ω => ⨅ i, PhiB NL f β (NR i) (Xc ω * NR i)
      refine Measurable.iInf fun i => ?_
      exact ((PhiB_contDiff NL f β (NR i)).continuous.comp (continuous_Xc.matrix_mul continuous_const)).measurable
    have hFi : Integrable F (gam n p k) := by
      refine (hGi.abs.add hbd).mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      have := hpt ω
      have h2 := abs_sub_abs_le_abs_sub (F ω) (G ω)
      simp only [Pi.add_apply]; linarith
    have hI : |∫ ω, F ω ∂gam n p k - ∫ ω, G ω ∂gam n p k| ≤
        β⁻¹ * log a + (c₁ * √(c₀ * (n + p)) + n * ϖ η) := by
      rw [← integral_sub hFi hGi]
      refine (abs_integral_le_integral_abs).trans ((integral_mono (hFi.sub hGi).abs hbd hpt).trans ?_)
      have hWi' : Integrable (fun ω => c₁ * Wop ω + n * ϖ η) (gam n p k) :=
        (hWi.const_mul c₁).add (integrable_const _)
      rw [integral_add (f := fun _ => β⁻¹ * log a) (g := fun ω => c₁ * Wop ω + n * ϖ η) (integrable_const _) hWi',
        integral_add (f := fun ω => c₁ * Wop ω) (g := fun _ => (n : ℝ) * ϖ η) (hWi.const_mul c₁)
          (integrable_const _), integral_const_mul, integral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      have : c₁ * ∫ ω, Wop ω ∂gam n p k ≤ c₁ * √(c₀ * (n + p)) := by
        refine mul_le_mul_of_nonneg_left (hWe.trans (le_of_eq ?_)) hc₁
        rw [mul_comm]
      have e3 : ∫ ω, c₁ * Wop ω ∂gam n p k = c₁ * ∫ ω, Wop ω ∂gam n p k := integral_const_mul _ _
      linarith
    -- constants
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsCL : 0 ≤ √CL := Real.sqrt_nonneg _
    have hC1 : 1 ≤ C := by simp only [C]; linarith
    have hkC : (k : ℝ) ≤ C := by simp only [C]; linarith
    have hDC : D ≤ C := by simp only [C]; linarith
    have hCpos : 0 < C := by linarith
    have hCη : 1 ≤ C / η := by rw [le_div_iff₀ hη0]; linarith [hη.2]
    have hlogC : 0 ≤ log (C / η) := Real.log_nonneg hCη
    have hϖ : 0 ≤ ϖ η := hB.modu.nonneg η
    -- (i) the entropy term
    have i1 : 1 + 2 * √CL / η ≤ C / η := by
      rw [le_div_iff₀ hη0, add_mul, div_mul_cancel₀ _ hη0.ne']
      simp only [C]; nlinarith [hη.2]
    have i2 : log a ≤ n * C * log (C / η) := by
      have h1 : log (1 + 2 * √CL / η) ≤ log (C / η) := Real.log_le_log (by positivity) i1
      have h2 : 0 ≤ log (1 + 2 * √CL / η) := Real.log_nonneg (by have : 0 ≤ 2 * √CL / η := by positivity
                                                                 linarith)
      calc log a ≤ n * k * log (1 + 2 * √CL / η) := hlogA
        _ ≤ n * k * log (C / η) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ n * C * log (C / η) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkC hnr.le) hlogC
    -- (ii) the noise term
    have ii1 : √(c₀ * (n + p)) ≤ √(n : ℝ) * √(c₀ * (1 + |ab|)) := by
      rw [← Real.sqrt_mul hnr.le]
      refine Real.sqrt_le_sqrt ?_
      have : (p : ℝ) ≤ n * |ab| := by
        have h := (div_le_iff₀ hnr).1 hab2
        nlinarith [le_abs_self ab]
      nlinarith
    have ii2 : c₁ * √(c₀ * (n + p)) ≤ n * (C * η) := by
      have hsn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnr.le
      calc c₁ * √(c₀ * (n + p)) ≤ c₁ * (√(n : ℝ) * √(c₀ * (1 + |ab|))) := mul_le_mul_of_nonneg_left ii1 hc₁
        _ = n * (η * D) := by
          simp only [c₁, D]; linear_combination (η * (√CL + √CR) * √(c₀ * (1 + |ab|))) * hsn
        _ ≤ n * (C * η) := by
          rw [mul_comm η D]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDC hη0.le) hnr.le
    have e : (∫ ω, F ω ∂gam n p k) / n - EV1 SL SR f / n = (∫ ω, F ω ∂gam n p k - ∫ ω, G ω ∂gam n p k) / n := by
      rw [sub_div]; rfl
    show |(∫ ω, F ω ∂gam n p k) / n - EV1 SL SR f / n| ≤ _
    rw [e, abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
    have hb' : 0 < β⁻¹ := inv_pos.2 hβ
    have t1 : β⁻¹ * log a ≤ β⁻¹ * (n * C * log (C / η)) := mul_le_mul_of_nonneg_left i2 hb'.le
    have t3 : n * ϖ η ≤ n * (C * ϖ η) := mul_le_mul_of_nonneg_left (by nlinarith) hnr.le
    have : C * (η + ϖ η + 1 / β * log (C / η)) * n =
        n * (C * η) + n * (C * ϖ η) + β⁻¹ * (n * C * log (C / η)) := by ring
    rw [this]
    linarith

/-! ### Appending `k` rows -/

/-- `R` with the `k` rows of `A` appended. -/
def appR (R : Mat p k) (A : KM k) : Mat (p + k) k := Matrix.of fun r c => Fin.addCases (fun i => R i c) (fun i => A i c) r

lemma topB_appR (R : Mat p k) (A : KM k) : topB (appR R A) = R := by
  ext i c; simp [topB, appR]

lemma appR_gram (R : Mat p k) (A : KM k) : (appR R A)ᵀ * appR R A = Rᵀ * R + Aᵀ * A := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, appR, Matrix.of_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

lemma frob_appR (R : Mat p k) (A : KM k) : frob (appR R A) (appR R A) = frob R R + frob A A := by
  simp only [frob, appR, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-! ### Gram matrices -/

/-- `RᵀR/p`. -/
def gramP (p : ℕ) (R : Mat p k) : KM k := (p : ℝ)⁻¹ • (Rᵀ * R)

lemma gramP_symm (R : Mat p k) (i j : Fin k) : gramP p R i j = gramP p R j i := by
  simp only [gramP, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma abs_gramP_le (hp : 0 < p) {CR : ℝ} {R : Mat p k} (hR : frob R R ≤ p * CR) (i j : Fin k) :
    |gramP p R i j| ≤ CR := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [gramP, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hpr]
  rw [inv_mul_le_iff₀ hpr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ r, |R r i * R r j| ≤ ∑ r, (R r i ^ 2 + R r j ^ 2) / 2 := Finset.sum_le_sum fun r _ => by
    rw [abs_mul]; nlinarith [sq_abs (R r i), sq_abs (R r j), sq_nonneg (|R r i| - |R r j|)]
  have h2 : ∑ r, (R r i ^ 2 + R r j ^ 2) / 2 ≤ frob R R := by
    have hi : ∑ r, R r i ^ 2 ≤ frob R R := by
      unfold frob
      exact Finset.sum_le_sum fun r _ => by
        have := Finset.single_le_sum (f := fun c => R r c * R r c) (fun c _ => mul_self_nonneg _) (Finset.mem_univ i)
        simpa [pow_two] using this
    have hj : ∑ r, R r j ^ 2 ≤ frob R R := by
      unfold frob
      exact Finset.sum_le_sum fun r _ => by
        have := Finset.single_le_sum (f := fun c => R r c * R r c) (fun c _ => mul_self_nonneg _) (Finset.mem_univ j)
        simpa [pow_two] using this
    rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith
  linarith

/-- The cell of a Gram matrix in a grid of mesh `s`, indexed by unordered pairs. -/
def gcell (s : ℝ) (R : Mat p k) : Sym2 (Fin k) → ℤ :=
  Sym2.lift ⟨fun i j => ⌊gramP p R i j / s⌋, fun i j => by
    show ⌊gramP p R i j / s⌋ = ⌊gramP p R j i / s⌋
    rw [gramP_symm R i j]⟩

lemma gcell_mk (s : ℝ) (R : Mat p k) (i j : Fin k) : gcell s R s(i, j) = ⌊gramP p R i j / s⌋ := by
  simp [gcell]

lemma abs_sub_lt_of_floor_eq {s x y : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊y / s⌋) : |x - y| < s := by
  have a1 := Int.floor_le (x / s); have a2 := Int.lt_floor_add_one (x / s)
  have b1 := Int.floor_le (y / s); have b2 := Int.lt_floor_add_one (y / s)
  rw [h] at a1 a2
  have : |x / s - y / s| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

lemma gcell_close {s : ℝ} (hs : 0 < s) {R R' : Mat p k} (h : gcell s R = gcell s R') (i j : Fin k) :
    |gramP p R i j - gramP p R' i j| < s := by
  have := congrFun h s(i, j)
  rw [gcell_mk, gcell_mk] at this
  exact abs_sub_lt_of_floor_eq hs this

lemma gcell_mem (hp : 0 < p) {CR s : ℝ} (hs : 0 < s) {R : Mat p k} (hR : frob R R ≤ p * CR) :
    gcell s R ∈ Fintype.piFinset fun _ : Sym2 (Fin k) => Finset.Icc (-(⌈CR / s⌉₊ : ℤ) - 1) ⌈CR / s⌉₊ := by
  rw [Fintype.mem_piFinset]
  intro z
  induction z using Sym2.ind with
  | _ i j =>
    rw [gcell_mk, Finset.mem_Icc]
    have hb := abs_gramP_le hp hR i j
    have hc : CR / s ≤ (⌈CR / s⌉₊ : ℝ) := Nat.le_ceil _
    constructor
    · have : -(CR / s) ≤ gramP p R i j / s := by
        rw [neg_div', div_le_div_iff_of_pos_right hs]; linarith [neg_abs_le (gramP p R i j)]
      have h2 := Int.lt_floor_add_one (gramP p R i j / s)
      have h3 : ((-(⌈CR / s⌉₊ : ℤ) - 1 : ℤ) : ℝ) < ⌊gramP p R i j / s⌋ := by push_cast; linarith
      exact_mod_cast h3.le
    · have : gramP p R i j / s ≤ CR / s := div_le_div_of_nonneg_right (le_of_abs_le hb) hs.le
      have := Int.floor_mono (this.trans hc)
      rwa [Int.floor_natCast] at this


lemma frob_gram_close {s : ℝ} (hs : 0 < s) {R R' : Mat p k} (h : gcell s R = gcell s R') :
    frob (gramP p R - gramP p R') (gramP p R - gramP p R') ≤ (k * s) ^ 2 := by
  have h1 : ∀ i j, (gramP p R - gramP p R') i j * (gramP p R - gramP p R') i j ≤ s ^ 2 := fun i j => by
    have := gcell_close hs h i j
    rw [Matrix.sub_apply, ← pow_two, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this.le 2
  calc frob (gramP p R - gramP p R') (gramP p R - gramP p R') ≤ ∑ _i : Fin k, ∑ _j : Fin k, s ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (k * s) ^ 2 := by simp; ring

lemma abs_trace_gram_close {s : ℝ} (hs : 0 < s) {R R' : Mat p k} (h : gcell s R = gcell s R') :
    |trace (gramP p R - gramP p R')| ≤ k * s := by
  rw [trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |Matrix.diag (gramP p R - gramP p R') i| ≤ ∑ _i : Fin k, s :=
        Finset.sum_le_sum fun i _ => (gcell_close hs h i i).le
    _ = k * s := by simp

lemma dot_mulVec_eq_frob (D : KM k) (v : Fin k → ℝ) : v ⬝ᵥ (D *ᵥ v) = frob D (Matrix.vecMulVec v v) := by
  simp only [frob, dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frob_vecMulVec (v : Fin k → ℝ) :
    frob (Matrix.vecMulVec v v) (Matrix.vecMulVec v v) = (v ⬝ᵥ v) ^ 2 := by
  simp only [frob, Matrix.vecMulVec_apply, dotProduct, pow_two, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma psd_of_frob_le {D : KM k} (hD : Dᵀ = D) {η : ℝ} (hη : 0 ≤ η) (h : frob D D ≤ η ^ 2) :
    (η • (1 : KM k) - D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [show D j i = Dᵀ i j from rfl, hD]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp only [star_trivial]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dot_mulVec_eq_frob]
    have h1 := abs_frob_le_nF D (Matrix.vecMulVec v v)
    rw [frob_vecMulVec, Real.sqrt_sq (dotProduct_self_star_nonneg v |> fun h => by simpa using h)] at h1
    have h2 : √(frob D D) ≤ η := Real.sqrt_le_iff.2 ⟨hη, h⟩
    have h3 : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_self_star_nonneg v
    nlinarith [le_abs_self (frob D (Matrix.vecMulVec v v)), mul_le_mul_of_nonneg_right h2 h3]

lemma gramP_smul (hp : 0 < p) (R : Mat p k) : (p : ℝ) • gramP p R = Rᵀ * R := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [gramP, smul_smul, mul_inv_cancel₀ hpr, one_smul]

lemma gramP_transpose (R : Mat p k) : (gramP p R)ᵀ = gramP p R := by
  ext i j; exact gramP_symm R j i

lemma gramP_psd (R : Mat p k) : (gramP p R).PosSemidef := by
  have := (posSemidef_conjTranspose_mul_self R).smul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) p))
  simpa [gramP, Matrix.conjTranspose_eq_transpose_of_trivial] using this

/-! ### Embedding the noise -/

/-- The noise of the problem of size `p` inside the noise of size `p + k`: the first `p` columns of `X` and of `g`. -/
def iotaN : Noise n p k → Noise n (p + k) k
  | Sum.inl x => Sum.inl (x.1, Fin.castAdd k x.2)
  | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl (Fin.castAdd k x.1, x.2))
  | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)

lemma iotaN_injective : Function.Injective (iotaN (n := n) (p := p) (k := k)) := by
  rintro (⟨i, j⟩ | ⟨j, c⟩ | x) (⟨i', j'⟩ | ⟨j', c'⟩ | x') h <;> simp_all [iotaN, Fin.castAdd_inj]

/-- The last `k` columns of `X`. -/
def eW2 (x : Fin n × Fin k) : Noise n (p + k) k := Sum.inl (x.1, Fin.natAdd p x.2)

/-- The block `X'` of the last `k` columns, unscaled. -/
def W2 (ω : Noise n (p + k) k → ℝ) : Matrix (Fin n) (Fin k) ℝ := Xof fun x => ω (eW2 x)

lemma trace_LXB {m : ℕ} (L : Mat n k) (X : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    trace (Lᵀ * X * B) = ∑ c, ∑ i, ∑ r, L i c * X i r * B r c := by
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

lemma Zc_appR (hp : 0 < p) (L : Mat n k) (R : Mat p k) (A : KM k) (ω : Noise n (p + k) k → ℝ) :
    √(((p + k : ℕ) : ℝ) / p) * Zc L (appR R A) ω =
      Zc L R (fun e => ω (iotaN e)) + (√(p : ℝ))⁻¹ * frob L (W2 ω * A) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hpk : (0 : ℝ) < ((p + k : ℕ) : ℝ) := by positivity
  have hs : √(((p + k : ℕ) : ℝ) / p) * (√((p + k : ℕ) : ℝ))⁻¹ = (√(p : ℝ))⁻¹ := by
    rw [Real.sqrt_div hpk.le]; field_simp
  simp only [Zc]
  rw [← mul_assoc, hs, ← mul_add]
  congr 1
  rw [trace_LXB, trace_LXB, frob]
  simp only [Xof, Matrix.of_apply, appR, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Matrix.mul_apply,
    W2, eW2, iotaN, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring


/-! ### Probabilistic tools -/

lemma integral_iotaN {F : (Noise n p k → ℝ) → ℝ} (hF : AEStronglyMeasurable F (gam n p k)) :
    ∫ ω, F (fun e => ω (iotaN e)) ∂gam n (p + k) k = ∫ ω, F ω ∂gam n p k := by
  have hmp := mp_sel' (σ := Noise n (p + k) k) (τ := Noise n p k) (e := iotaN) iotaN_injective
  have := integral_map (μ := gam n (p + k) k) hmp.measurable.aemeasurable (f := F) (by rw [hmp.map_eq]; exact hF)
  rw [hmp.map_eq] at this
  exact this.symm

lemma W2_expect (hn : 0 < n) :
    Integrable (fun ω : Noise n (p + k) k → ℝ => √(frob (W2 ω) (W2 ω))) (gam n (p + k) k) ∧
      ∫ ω, √(frob (W2 ω) (W2 ω)) ∂gam n (p + k) k ≤ √(n * k + 1) := by
  obtain ⟨hi, hI⟩ := sumsq_noise (n := n) (p := p + k) (k := k) (eW2 (n := n) (p := p) (k := k))
  have e : ∀ ω : Noise n (p + k) k → ℝ, frob (W2 ω) (W2 ω) = ∑ t, ω (eW2 t) * ω (eW2 t) := fun ω => by
    rw [frob_eq_sum_prod]; rfl
  have hc : Continuous fun ω : Noise n (p + k) k → ℝ => √(frob (W2 ω) (W2 ω)) := by
    simp only [e]; fun_prop
  refine integral_le_sqrt (fun ω => Real.sqrt_nonneg _) hc.aestronglyMeasurable ?_ (by positivity) ?_
  · refine hi.congr (Eventually.of_forall fun ω => ?_)
    simp only [e, Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_self_nonneg _)]
  · simp only [e, Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_self_nonneg (_ : ℝ))]
    rw [show ∫ ω, ∑ t, ω (eW2 t) * ω (eW2 t) ∂gam n (p + k) k = Fintype.card (Fin n × Fin k) from hI]
    simp

lemma abs_dev_le {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i, (x i - y i) ^ 2)) :
    Integrable (fun x => |F x - ∫ y, F y ∂(gaussV (E := ι) 1)|) (gaussV 1) ∧
      ∫ x, |F x - ∫ y, F y ∂(gaussV (E := ι) 1)| ∂(gaussV 1) ≤ 4 * K + 1 := by
  obtain ⟨hI2, hv⟩ := GaussianComparison.Gauss.gaussian_var_le_gaussV hK hF
  obtain ⟨hI, -⟩ := conc_pack hK hF
  set c := ∫ y, F y ∂(gaussV (E := ι) 1)
  have hX := (hI.sub (integrable_const c)).abs
  have he : exp (1 / 2 : ℝ) ≤ 4 := by
    have := Real.exp_one_lt_d9
    have h2 : exp (1 / 2 : ℝ) ≤ exp 1 := exp_le_exp.2 (by norm_num)
    linarith
  obtain ⟨-, h⟩ := integral_le_sqrt (μ := gaussV (E := ι) 1) (X := fun x => |F x - c|) (fun x => abs_nonneg _)
    hX.aestronglyMeasurable (hI2.congr (Eventually.of_forall fun x => by
      show (F x - c) ^ 2 = |F x - c| ^ 2
      rw [sq_abs]))
    (M := 4 * K ^ 2 * exp (1 / 2) + 1) (by positivity) (by
      have e2 : ∫ x, |F x - c| ^ 2 ∂(gaussV (E := ι) 1) = ∫ x, (F x - c) ^ 2 ∂(gaussV (E := ι) 1) :=
        integral_congr_ae (Eventually.of_forall fun x => by simp only [sq_abs])
      rw [e2]; exact hv.trans (by linarith))
  refine ⟨hX, h.trans ?_⟩
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg K]


lemma iInf_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {V : Fin m → Ω → ℝ} (hV : ∀ t, Integrable (V t) μ) (hVm : ∀ t, Measurable (V t)) :
    Integrable (fun ω => ⨅ t, V t ω) μ ∧
      |∫ ω, (⨅ t, V t ω) ∂μ - ⨅ t, ∫ ω, V t ω ∂μ| ≤ ∑ t, ∫ ω, |V t ω - ∫ ω', V t ω' ∂μ| ∂μ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have bdd : ∀ ω, BddBelow (Set.range fun t => V t ω) := fun ω => (Set.finite_range _).bddBelow
  have hmeas : Measurable fun ω => ⨅ t, V t ω := Measurable.iInf hVm
  have hS : Integrable (fun ω => ∑ t, |V t ω|) μ := integrable_finsetSum _ fun t _ => (hV t).abs
  have habs : ∀ ω, |⨅ t, V t ω| ≤ ∑ t, |V t ω| := fun ω => by
    rw [abs_le]; constructor
    · refine le_ciInf fun t => ?_
      have := Finset.single_le_sum (f := fun t => |V t ω|) (fun t _ => abs_nonneg _) (Finset.mem_univ t)
      linarith [neg_abs_le (V t ω)]
    · have := Finset.single_le_sum (f := fun t => |V t ω|) (fun t _ => abs_nonneg _) (Finset.mem_univ ⟨0, hm⟩)
      linarith [ciInf_le (bdd ω) ⟨0, hm⟩, le_abs_self (V ⟨0, hm⟩ ω)]
  have hI : Integrable (fun ω => ⨅ t, V t ω) μ :=
    hS.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact habs ω)
  refine ⟨hI, ?_⟩
  have bddI : BddBelow (Set.range fun t => ∫ ω, V t ω ∂μ) := (Set.finite_range _).bddBelow
  have hD : ∀ t, Integrable (fun ω => |V t ω - ∫ ω', V t ω' ∂μ|) μ := fun t => ((hV t).sub (integrable_const _)).abs
  rw [abs_le]; constructor
  · have hpt : ∀ ω, (⨅ t, ∫ ω, V t ω ∂μ) - ∑ t, |V t ω - ∫ ω', V t ω' ∂μ| ≤ ⨅ t, V t ω := fun ω =>
      le_ciInf fun t => by
        have h1 := ciInf_le bddI t
        have h2 := Finset.single_le_sum (f := fun t => |V t ω - ∫ ω', V t ω' ∂μ|) (fun t _ => abs_nonneg _)
          (Finset.mem_univ t)
        linarith [neg_abs_le (V t ω - ∫ ω', V t ω' ∂μ)]
    have hsum := integrable_finsetSum (μ := μ) Finset.univ fun t _ => hD t
    have := integral_mono (μ := μ) (f := fun ω => (⨅ t, ∫ ω, V t ω ∂μ) - ∑ t, |V t ω - ∫ ω', V t ω' ∂μ|)
      ((integrable_const _).sub hsum) hI hpt
    rw [integral_sub (integrable_const _) hsum, integral_const,
      integral_finsetSum _ fun t _ => hD t] at this
    simp only [probReal_univ, smul_eq_mul, one_mul] at this
    linarith
  · have : ∫ ω, (⨅ t, V t ω) ∂μ ≤ ⨅ t, ∫ ω, V t ω ∂μ :=
      le_ciInf fun t => integral_mono hI (hV t) fun ω => ciInf_le (bdd ω) t
    have : 0 ≤ ∑ t, ∫ ω, |V t ω - ∫ ω', V t ω' ∂μ| ∂μ :=
      Finset.sum_nonneg fun t _ => integral_nonneg fun ω => abs_nonneg _
    linarith

lemma mmSet_partition {m : ℕ} (hm : 0 < m) {SL : Set (Mat n k)} {N : Finset (Mat p k)} {Cl : Fin m → Finset (Mat p k)}
    (hsub : ∀ t, Cl t ⊆ N) (hne : ∀ t, (Cl t).Nonempty) (hcov : ∀ R ∈ N, ∃ t, R ∈ Cl t)
    (H : Mat n k → Mat p k → ℝ) :
    mmSet SL (↑N : Set (Mat p k)) H = ⨅ t, mmSet SL (↑(Cl t) : Set (Mat p k)) H := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have bN : BddBelow (supSet SL H '' (↑N : Set (Mat p k))) := (N.finite_toSet.image _).bddBelow
  have bC : ∀ t, BddBelow (supSet SL H '' (↑(Cl t) : Set (Mat p k))) := fun t => ((Cl t).finite_toSet.image _).bddBelow
  have bI : BddBelow (Set.range fun t => mmSet SL (↑(Cl t) : Set (Mat p k)) H) := (Set.finite_range _).bddBelow
  refine le_antisymm (le_ciInf fun t => ?_) ?_
  · obtain ⟨R, hR⟩ := hne t
    exact csInf_le_csInf bN ⟨_, R, hR, rfl⟩ (Set.image_mono (by exact_mod_cast hsub t))
  · obtain ⟨R₀, hR₀⟩ := (hne ⟨0, hm⟩)
    refine le_csInf ⟨_, R₀, by exact_mod_cast hsub _ hR₀, rfl⟩ ?_
    rintro _ ⟨R, hR, rfl⟩
    obtain ⟨t, ht⟩ := hcov R hR
    exact (ciInf_le bI t).trans (csInf_le (bC t) ⟨R, ht, rfl⟩)

lemma ciInf_div {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) {c : ℝ} (hc : 0 < c) :
    ⨅ t, x t / c = (⨅ t, x t) / c := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have b1 : BddBelow (Set.range x) := (Set.finite_range _).bddBelow
  have b2 : BddBelow (Set.range fun t => x t / c) := (Set.finite_range _).bddBelow
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hc]
    refine le_ciInf fun t => ?_
    have := ciInf_le b2 t
    rwa [le_div_iff₀ hc] at this
  · exact le_ciInf fun t => div_le_div_of_nonneg_right (ciInf_le b1 t) hc.le


/-! ### Classes of Gram matrices -/

lemma classes_exist (hp : 0 < p) {CR η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {N : Finset (Mat p k)} (hN : N.Nonempty)
    (hbd : ∀ R ∈ N, frob R R ≤ p * CR) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ ((2 * |CR| * (k + 1) + 4) / η) ^ (Nat.choose (k + 1) 2) ∧
      ∃ (Cl : Fin m → Finset (Mat p k)) (Q : Fin m → KM k) (A : Fin m → Mat p k → KM k),
        (∀ t, Cl t ⊆ N) ∧ (∀ t, (Cl t).Nonempty) ∧ (∀ R ∈ N, ∃ t, R ∈ Cl t) ∧ (∀ t, (Q t).PosSemidef) ∧
        ∀ t, ∀ R ∈ Cl t, OnShell (p : ℝ) (Q t) (appR R (A t R)) ∧ frob (A t R) (A t R) ≤ p * (2 * k * η) := by
  classical
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set s : ℝ := η / (k + 1)
  have hs : 0 < s := by positivity
  have hks : k * s ≤ η := by
    simp only [s]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set I := N.image (gcell s)
  set m := I.card
  have hm : 0 < m := Finset.card_pos.2 (hN.image _)
  let cell : Fin m → Sym2 (Fin k) → ℤ := fun t => (I.equivFin.symm t).1
  let Cl : Fin m → Finset (Mat p k) := fun t => N.filter fun R => gcell s R = cell t
  have hne : ∀ t, (Cl t).Nonempty := fun t => by
    obtain ⟨R, hR, he⟩ := Finset.mem_image.1 (I.equivFin.symm t).2
    exact ⟨R, Finset.mem_filter.2 ⟨hR, he⟩⟩
  let rep : Fin m → Mat p k := fun t => (hne t).choose
  have hrep : ∀ t, rep t ∈ Cl t := fun t => (hne t).choose_spec
  let Q : Fin m → KM k := fun t => gramP p (rep t) + η • (1 : KM k)
  let A : Fin m → Mat p k → KM k := fun t R => msq ((p : ℝ) • Q t - Rᵀ * R)
  -- counting
  set N' : ℕ := ⌈CR / s⌉₊
  have hcount : (m : ℝ) ≤ ((2 * |CR| * (k + 1) + 4) / η) ^ (Nat.choose (k + 1) 2) := by
    have hsub : I ⊆ Fintype.piFinset fun _ : Sym2 (Fin k) => Finset.Icc (-(N' : ℤ) - 1) N' := by
      intro c hc
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hc
      exact gcell_mem hp hs (hbd R hR)
    have h1 := Finset.card_le_card hsub
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Sym2.card, Fintype.card_fin] at h1
    have h2 : ((N' : ℤ) + 1 - (-(N' : ℤ) - 1)).toNat = 2 * N' + 2 := by omega
    rw [h2] at h1
    have h3 : ((2 * N' + 2 : ℕ) : ℝ) ≤ (2 * |CR| * (k + 1) + 4) / η := by
      have hc1 : (N' : ℝ) ≤ |CR| / s + 1 := by
        have := Nat.ceil_mono (le_abs_self CR |> fun h => div_le_div_of_nonneg_right h hs.le)
        exact (Nat.cast_le.2 this).trans (Nat.ceil_lt_add_one (by positivity)).le
      have hc2 : |CR| / s = |CR| * (k + 1) / η := by simp only [s]; field_simp
      rw [le_div_iff₀ hη]
      push_cast
      have h4 : (2 * (N' : ℝ) + 2) * η ≤ (2 * (|CR| * (k + 1) / η + 1) + 2) * η :=
        mul_le_mul_of_nonneg_right (by rw [← hc2]; linarith) hη.le
      have h5 : (2 * (|CR| * (k + 1) / η + 1) + 2) * η = 2 * |CR| * (k + 1) + 4 * η := by
        field_simp; ring
      nlinarith [abs_nonneg CR]
    calc (m : ℝ) ≤ ((2 * N' + 2) ^ Nat.choose (k + 1) 2 : ℕ) := by exact_mod_cast h1
      _ = ((2 * N' + 2 : ℕ) : ℝ) ^ Nat.choose (k + 1) 2 := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 _
  refine ⟨m, hm, hcount, Cl, Q, A, fun t => Finset.filter_subset _ _, hne, fun R hR => ?_, fun t => ?_,
    fun t R hR => ?_⟩
  · have hmem : gcell s R ∈ I := Finset.mem_image_of_mem _ hR
    refine ⟨I.equivFin ⟨gcell s R, hmem⟩, Finset.mem_filter.2 ⟨hR, ?_⟩⟩
    simp only [cell, Equiv.symm_apply_apply]
  · exact (gramP_psd _).add (Matrix.PosSemidef.one.smul hη.le)
  · have hc : gcell s R = gcell s (rep t) := by
      rw [(Finset.mem_filter.1 hR).2, (Finset.mem_filter.1 (hrep t)).2]
    set D := gramP p R - gramP p (rep t)
    have hD : Dᵀ = D := by simp only [D, Matrix.transpose_sub, gramP_transpose]
    have hfD : frob D D ≤ η ^ 2 := (frob_gram_close hs hc).trans (pow_le_pow_left₀ (by positivity) hks 2)
    have eM : (p : ℝ) • Q t - Rᵀ * R = (p : ℝ) • (η • (1 : KM k) - D) := by
      simp only [Q, D, ← gramP_smul hp R, smul_sub, smul_add]; abel
    have hM : ((p : ℝ) • Q t - Rᵀ * R).PosSemidef := by
      rw [eM]; exact (psd_of_frob_le hD hη.le hfD).smul hpr.le
    have hA : (A t R)ᵀ * A t R = (p : ℝ) • Q t - Rᵀ * R := by
      simp only [A]; rw [msq_symm, msq_mul_self hM]
    refine ⟨?_, ?_⟩
    · show (appR R (A t R))ᵀ * appR R (A t R) = (p : ℝ) • Q t
      rw [appR_gram, hA]; abel
    · rw [frob_eq_trace, hA, eM, trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
        smul_eq_mul]
      have ht := abs_trace_gram_close hs hc
      have : -trace D ≤ k * s := by linarith [neg_abs_le (trace D)]
      have hsη : s ≤ η := div_le_self hη.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have : (k : ℝ) * s ≤ k * η := mul_le_mul_of_nonneg_left hsη (Nat.cast_nonneg k)
      exact mul_le_mul_of_nonneg_left (by linarith) hpr.le


/-! ### One class -/

lemma continuous_of_lip {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i, (x i - y i) ^ 2)) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (K * √(Fintype.card ι))) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), mul_assoc]
  refine (hF x y).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, (x i - y i) ^ 2 ≤ ∑ _i : ι, dist x y ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by
          rw [← Real.dist_eq]; exact dist_le_pi_dist x y i) 2
    _ = _ := by simp

lemma exists_finset_net (hp : 0 < p) {S : Set (Mat p k)} {C : ℝ} (hS : ∀ R ∈ S, frob R R ≤ p * C) {η : ℝ}
    (hη : 0 < η) : ∃ N : Finset (Mat p k), ↑N ⊆ S ∧
      ∀ R ∈ S, ∃ R' ∈ N, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ η := by
  classical
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsp := Real.sqrt_pos.2 hp'
  obtain ⟨T, hTS, -, hTcov⟩ := net_of_bounded (E := EuclideanSpace ℝ (Fin p × Fin k)) (S := vecE '' S)
    (R := √(p : ℝ) * √C) (s := η * √(p : ℝ)) (by positivity) (by positivity) (by
      rintro _ ⟨L, hL, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg (vecE L)), norm_vecE_sq, ← Real.sqrt_mul hp'.le]
      exact Real.sqrt_le_sqrt (by simpa [frob] using hS L hL))
  refine ⟨T.image unvecE, fun R hR => ?_, fun R hR => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨L', hL', rfl⟩ := hTS hc
    exact hL'
  · obtain ⟨c, hc, hd⟩ := hTcov (vecE R) ⟨R, hR, rfl⟩
    obtain ⟨L', hL', rfl⟩ := hTS hc
    refine ⟨L', Finset.mem_image.2 ⟨vecE L', hc, rfl⟩, ?_⟩
    rw [dist_vecE] at hd
    rw [div_le_iff₀ hsp]
    simpa [frob] using hd

/-- `ω ↦ ω ∘ ι`: the noise of size `p` read off the noise of size `p + k`. -/
def selN (ω : Noise n (p + k) k → ℝ) : Noise n p k → ℝ := fun e => ω (iotaN e)

lemma class_cmp {CL CR : ℝ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ} {f : Mat n k → Mat p k → ℝ}
    (hB : BallSets n p k CL CR SL SR ϖ f) {Cl : Finset (Mat p k)} (hC : ↑Cl ⊆ SR) (hCne : Cl.Nonempty)
    {A : Mat p k → KM k} {η : ℝ} (hA : ∀ R ∈ Cl, frob (A R) (A R) ≤ p * (2 * k * η)) (ω : Noise n (p + k) k → ℝ) :
    |mmSet SL ↑Cl (fun L R => Zc L R (selN ω) + f L R) -
      mmSet SL ((fun R => appR R (A R)) '' ↑Cl) (fun L R => √(((p + k : ℕ) : ℝ) / p) * Zc L R ω + f L (topB R))| ≤
      √(n * CL) * √(2 * k * η) * √(frob (W2 ω) (W2 ω)) := by
  have hp := hB.hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsp := Real.sqrt_pos.2 hpr
  obtain ⟨M, hM⟩ := H_bdd hB (selN ω)
  have := abs_mmSet_image_le (SL := SL) (SR := ↑Cl) id (fun R => appR R (A R)) hB.neL (by exact_mod_cast hCne)
    (H := fun L R => Zc L R (selN ω) + f L R)
    (H' := fun L R => √(((p + k : ℕ) : ℝ) / p) * Zc L R ω + f L (topB R)) (M := M)
    (Δ := √(n * CL) * √(2 * k * η) * √(frob (W2 ω) (W2 ω)))
    (fun u hu v hv => hM u hu v (hC hv)) (fun u hu v hv => ?_)
  · simpa only [Set.image_id] using this
  · show |(Zc u v (selN ω) + f u v) - (√(((p + k : ℕ) : ℝ) / p) * Zc u (appR v (A v)) ω +
      f u (topB (appR v (A v))))| ≤ _
    rw [Zc_appR hp, topB_appR]
    have e : Zc u v (selN ω) + f u v - (Zc u v (fun e => ω (iotaN e)) + (√(p : ℝ))⁻¹ * frob u (W2 ω * A v) + f u v) =
        -((√(p : ℝ))⁻¹ * frob u (W2 ω * A v)) := by
      show Zc u v (fun e => ω (iotaN e)) + f u v - _ = _
      ring
    rw [e, abs_neg, abs_mul, abs_inv, abs_of_pos hsp, inv_mul_le_iff₀ hsp]
    refine (abs_frob_le_nF _ _).trans ?_
    have h1 := sqrt_frob_le_of (hB.bdL u hu)
    have h2 := sqrt_frob_mul_le (W2 ω) (A v)
    have h3 : √(frob (A v) (A v)) ≤ √(p : ℝ) * √(2 * k * η) := by
      rw [← Real.sqrt_mul hpr.le]; exact Real.sqrt_le_sqrt (hA v hv)
    have h4 : √(frob u u) ≤ √(n * CL) := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; exact h1
    calc √(frob u u) * √(frob (W2 ω * A v) (W2 ω * A v))
        ≤ √(n * CL) * (√(frob (W2 ω) (W2 ω)) * (√(p : ℝ) * √(2 * k * η))) :=
          mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = _ := by ring


lemma Zc_zero (L : Mat n k) (R : Mat p k) : Zc L R (0 : Noise n p k → ℝ) = 0 := by
  have : Xc (0 : Noise n p k → ℝ) = 0 := by ext i j; simp [Xc, Xof]
  rw [Zc_eq, this]; simp

lemma V_lip {CL CR : ℝ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ} {f : Mat n k → Mat p k → ℝ}
    (hB : BallSets n p k CL CR SL SR ϖ f) {Cl : Finset (Mat p k)} (hC : ↑Cl ⊆ SR) (hCne : Cl.Nonempty)
    {A : Mat p k → KM k} {η : ℝ} (hη1 : η ≤ 1) (hA : ∀ R ∈ Cl, frob (A R) (A R) ≤ p * (2 * k * η))
    (x y : Noise n (p + k) k → ℝ) :
    |mmSet SL ((fun R => appR R (A R)) '' ↑Cl) (fun L R => √(((p + k : ℕ) : ℝ) / p) * Zc L R x + f L (topB R)) -
      mmSet SL ((fun R => appR R (A R)) '' ↑Cl) (fun L R => √(((p + k : ℕ) : ℝ) / p) * Zc L R y + f L (topB R))| ≤
      (√(1 + k) * (√(n : ℝ) * √CL) * √(|CR| + 2 * k)) * √(∑ e, (x e - y e) ^ 2) := by
  have hp := hB.hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hpk : 0 < p + k := by omega
  have hsq : √(((p + k : ℕ) : ℝ) / p) ≤ √(1 + k) := by
    refine Real.sqrt_le_sqrt ?_
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [div_le_iff₀ hpr]; push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set K := √(1 + k) * (√(n : ℝ) * √CL) * √(|CR| + 2 * k)
  have hK : 0 ≤ K := by positivity
  have hv : ∀ v ∈ (fun R => appR R (A R)) '' (↑Cl : Set (Mat p k)), frob v v ≤ ((p + k : ℕ) : ℝ) * (|CR| + 2 * k) := by
    rintro _ ⟨R, hR, rfl⟩
    rw [frob_appR]
    have h1 := hB.bdR R (hC hR)
    have h2 := hA R hR
    push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hη0 : η ≤ 1 := hη1
    nlinarith [le_abs_self CR, abs_nonneg CR, mul_le_mul_of_nonneg_left hη1 (mul_nonneg hpr.le hk0)]
  have hlip : ∀ u ∈ SL, ∀ v ∈ (fun R => appR R (A R)) '' (↑Cl : Set (Mat p k)), ∀ x y : Noise n (p + k) k → ℝ,
      |(√(((p + k : ℕ) : ℝ) / p) * Zc u v x + f u (topB v)) - (√(((p + k : ℕ) : ℝ) / p) * Zc u v y + f u (topB v))| ≤
        K * √(∑ e, (x e - y e) ^ 2) := fun u hu v hv' x y => by
    have := Zc_lip hpk (hB.bdL u hu) (hv v hv') x y
    have e : (√(((p + k : ℕ) : ℝ) / p) * Zc u v x + f u (topB v)) - (√(((p + k : ℕ) : ℝ) / p) * Zc u v y + f u (topB v)) =
        √(((p + k : ℕ) : ℝ) / p) * (Zc u v x - Zc u v y) := by ring
    rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √(((p + k : ℕ) : ℝ) / p) * |Zc u v x - Zc u v y| ≤
        √(1 + k) * ((√(n : ℝ) * √CL) * √(|CR| + 2 * k) * √(∑ e, (x e - y e) ^ 2)) :=
          mul_le_mul hsq this (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  obtain ⟨M0, hM0⟩ := H_bdd hB (0 : Noise n p k → ℝ)
  refine mmSet_euclid_lip (H := fun u v ω => √(((p + k : ℕ) : ℝ) / p) * Zc u v ω + f u (topB v)) hB.neL
    ((by exact_mod_cast hCne : (↑Cl : Set (Mat p k)).Nonempty).image _) (fun ω => ⟨M0 + K * √(∑ e, (ω e - 0) ^ 2),
      fun u hu v hv' => ?_⟩) hlip x y
  have h0 := hlip u hu v hv' ω 0
  obtain ⟨R, hR, rfl⟩ := hv'
  have hz : √(((p + k : ℕ) : ℝ) / p) * Zc u (appR R (A R)) (0 : Noise n (p + k) k → ℝ) + f u (topB (appR R (A R))) =
      f u R := by rw [Zc_zero, topB_appR]; ring
  have hf := hM0 u hu R (hC hR)
  rw [Zc_zero, zero_add] at hf
  rw [hz] at h0
  simp only [Pi.zero_apply] at h0
  have := abs_sub_abs_le_abs_sub (√(((p + k : ℕ) : ℝ) / p) * Zc u (appR R (A R)) ω + f u (topB (appR R (A R)))) (f u R)
  show |√(((p + k : ℕ) : ℝ) / p) * Zc u (appR R (A R)) ω + f u (topB (appR R (A R)))| ≤ _
  linarith


/-! ### `lem:compact_shells` (b) at a fixed size -/

lemma shells_b_fixed {CL CR : ℝ} {SL : Set (Mat n k)} {SR : Set (Mat p k)} {ϖ : ℝ → ℝ}
    {f : Mat n k → Mat p k → ℝ} (hB : BallSets n p k CL CR SL SR ϖ f) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ ((2 * |CR| * (k + 1) + 4) / η) ^ (Nat.choose (k + 1) 2) ∧
      ∃ (Q : Fin m → KM k) (SR' : Fin m → Set (Mat (p + k) k)),
        (∀ i, (Q i).PosSemidef ∧ (SR' i).Finite ∧ (SR' i).Nonempty ∧
          ∀ R ∈ SR' i, OnShell (p : ℝ) (Q i) R ∧ topB R ∈ SR) ∧
        |EV1 SL SR f / n - sInf (Set.range fun i => EV1ext SL (SR' i) f / n)| ≤
          η * ((√CL + √CR) * √((32 * GaussianComparison.Gauss.gm 1 + 1) * (1 + p / n))) + ϖ η +
            √CL * √(2 * k * (k + 1)) * √η +
            m * (4 * (√(1 + k) * √CL * √(|CR| + 2 * k)) * (√(n : ℝ))⁻¹ + (n : ℝ)⁻¹) := by
  classical
  obtain ⟨hη0, hη1⟩ := hη
  have hn := hB.hn
  have hp := hB.hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hCL : 0 ≤ CL := by
    obtain ⟨L, hL⟩ := hB.neL
    have := (frob_nonneg' L).trans (hB.bdL L hL)
    exact nonneg_of_mul_nonneg_right (by linarith) hnr
  set c₀ : ℝ := 32 * GaussianComparison.Gauss.gm 1 + 1
  have hc₀ : 0 < c₀ := by have := GaussianComparison.Gauss.gm_nonneg 1; positivity
  -- the net and the classes
  obtain ⟨N, hNS, hNcov⟩ := exists_finset_net hp hB.bdR hη0
  have hNne : N.Nonempty := by
    obtain ⟨R, hR⟩ := hB.neR
    obtain ⟨R', hR', -⟩ := hNcov R hR
    exact ⟨R', hR'⟩
  obtain ⟨m, hm, hmc, Cl, Q, A, hClN, hClne, hcov, hQ, hsh⟩ :=
    classes_exist hp hη0 hη1 hNne (fun R hR => hB.bdR R (hNS hR))
  have hClS : ∀ t, (↑(Cl t) : Set (Mat p k)) ⊆ SR := fun t R hR => hNS (hClN t hR)
  set SR' : Fin m → Set (Mat (p + k) k) := fun t => (fun R => appR R (A t R)) '' ↑(Cl t)
  refine ⟨m, hm, hmc, Q, SR', fun t => ⟨hQ t, (Cl t).finite_toSet.image _,
    (Finset.coe_nonempty.2 (hClne t)).image _, ?_⟩, ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact ⟨(hsh t R hR).1, by rw [topB_appR]; exact hClS t hR⟩
  -- the values
  set H : (Noise n p k → ℝ) → Mat n k → Mat p k → ℝ := fun ω L R => Zc L R ω + f L R
  set G0 : (Noise n p k → ℝ) → ℝ := fun ω => mmSet SL SR (H ω)
  set G1 : (Noise n p k → ℝ) → ℝ := fun ω => mmSet SL (↑N : Set (Mat p k)) (H ω)
  have hBN : BallSets n p k CL CR SL (↑N : Set (Mat p k)) ϖ f :=
    { hn := hn, hp := hp, cptL := hB.cptL, cptR := N.finite_toSet.isCompact, neL := hB.neL,
      neR := Finset.coe_nonempty.2 hNne, bdL := hB.bdL, bdR := fun R hR => hB.bdR R (hNS hR), modu := hB.modu,
      cont := fun L hL L' hL' R hR R' hR' => hB.cont L hL L' hL' R (hNS hR) R' (hNS hR') }
  have hG0i : Integrable G0 (gam n p k) := G_integrable hB
  have hG1i : Integrable G1 (gam n p k) := G_integrable hBN
  set K1 : ℝ := (√(n : ℝ) * √CL) * √CR
  have hK1 : 0 ≤ K1 := by positivity
  have hG1lip : ∀ x y, |G1 x - G1 y| ≤ K1 * √(∑ e, (x e - y e) ^ 2) := fun x y =>
    mmSet_euclid_lip hBN.neL hBN.neR (H := fun L R ω => Zc L R ω + f L R) (H_bdd hBN)
      (fun L hL R hR x y => by simpa using Zc_lip hp (hB.bdL L hL) (hBN.bdR R hR) x y) x y
  have hG1c : Continuous G1 := continuous_of_lip hK1 hG1lip
  -- (a) the net
  set c₁ : ℝ := η * √(n : ℝ) * (√CL + √CR)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hptA : ∀ ω, |G0 ω - G1 ω| ≤ c₁ * Wop ω + n * ϖ η := fun ω => by
    refine mmSet_net_le (δ := η) (w := c₁ * Wop ω + n * ϖ η) subset_rfl hNS hB.neL (Finset.coe_nonempty.2 hNne)
      (fun L hL => ⟨L, hL, by simp [frob, hη0.le]⟩) hNcov (H_bdd hB ω)
      (fun L hL L' hL' R hR R' hR' hd => H_mod hn hp hB hL hL' hR hR' hd ω)
  obtain ⟨⟨hWi, hWe⟩, -, -⟩ := noise_expect (k := k) hn hp
  have hT1 : |∫ ω, G0 ω ∂gam n p k - ∫ ω, G1 ω ∂gam n p k| ≤ c₁ * √(c₀ * (n + p)) + n * ϖ η := by
    have hbd : Integrable (fun ω => c₁ * Wop ω + n * ϖ η) (gam n p k) := (hWi.const_mul c₁).add (integrable_const _)
    rw [← integral_sub hG0i hG1i]
    refine (abs_integral_le_integral_abs).trans ((integral_mono (hG0i.sub hG1i).abs hbd hptA).trans ?_)
    rw [integral_add (f := fun ω => c₁ * Wop ω) (g := fun _ => (n : ℝ) * ϖ η) (hWi.const_mul c₁)
      (integrable_const _), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have e3 : ∫ ω, c₁ * Wop ω ∂gam n p k = c₁ * ∫ ω, Wop ω ∂gam n p k := integral_const_mul _ _
    have : c₁ * ∫ ω, Wop ω ∂gam n p k ≤ c₁ * √(c₀ * (n + p)) := by
      refine mul_le_mul_of_nonneg_left (hWe.trans (le_of_eq ?_)) hc₁
      rw [mul_comm]
    linarith
  -- (b) the classes
  set V : Fin m → (Noise n (p + k) k → ℝ) → ℝ := fun t ω =>
    mmSet SL (SR' t) (fun L R => √(((p + k : ℕ) : ℝ) / p) * Zc L R ω + f L (topB R))
  set K' : ℝ := √(1 + k) * (√(n : ℝ) * √CL) * √(|CR| + 2 * k)
  have hK' : 0 ≤ K' := by positivity
  have hVlip : ∀ t, ∀ x y, |V t x - V t y| ≤ K' * √(∑ e, (x e - y e) ^ 2) := fun t x y =>
    V_lip hB (hClS t) (hClne t) hη1 (fun R hR => (hsh t R hR).2) x y
  have hVc : ∀ t, Continuous (V t) := fun t => continuous_of_lip hK' (hVlip t)
  have hVi : ∀ t, Integrable (V t) (gam n (p + k) k) := fun t => (conc_pack hK' (hVlip t)).1
  set Δ : (Noise n (p + k) k → ℝ) → ℝ := fun ω => √(n * CL) * √(2 * k * η) * √(frob (W2 ω) (W2 ω))
  have hptB : ∀ ω, |G1 (selN ω) - ⨅ t, V t ω| ≤ Δ ω := fun ω => by
    have e : G1 (selN ω) = ⨅ t, mmSet SL (↑(Cl t) : Set (Mat p k)) (H (selN ω)) :=
      mmSet_partition hm hClN hClne hcov (H (selN ω))
    rw [e]
    exact abs_ciInf_sub_le hm _ _ fun t =>
      class_cmp hB (hClS t) (hClne t) (fun R hR => (hsh t R hR).2) ω
  obtain ⟨hW2i, hW2e⟩ := W2_expect (p := p) (k := k) hn
  obtain ⟨hIi, hIb⟩ := iInf_integral_le hm hVi (fun t => (hVc t).measurable)
  have hselc : Continuous (selN (n := n) (p := p) (k := k)) := continuous_pi fun e => continuous_apply _
  have hG1s : Integrable (fun ω => G1 (selN ω)) (gam n (p + k) k) := by
    have hΔi : Integrable Δ (gam n (p + k) k) := hW2i.const_mul _
    refine (hIi.abs.add hΔi).mono' (hG1c.comp hselc).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have := hptB ω
    have h2 := abs_sub_abs_le_abs_sub (G1 (selN ω)) (⨅ t, V t ω)
    simp only [Pi.add_apply]; linarith
  have hT2 : |∫ ω, G1 (selN ω) ∂gam n (p + k) k - ∫ ω, (⨅ t, V t ω) ∂gam n (p + k) k| ≤
      √(n * CL) * √(2 * k * η) * √(n * k + 1) := by
    rw [← integral_sub hG1s hIi]
    refine (abs_integral_le_integral_abs).trans ((integral_mono (hG1s.sub hIi).abs (hW2i.const_mul _) hptB).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hW2e (by positivity)
  have hT3 : |∫ ω, (⨅ t, V t ω) ∂gam n (p + k) k - ⨅ t, ∫ ω, V t ω ∂gam n (p + k) k| ≤ m * (4 * K' + 1) := by
    refine hIb.trans ?_
    calc ∑ t, ∫ ω, |V t ω - ∫ ω', V t ω' ∂gam n (p + k) k| ∂gam n (p + k) k ≤ ∑ _t : Fin m, (4 * K' + 1) :=
          Finset.sum_le_sum fun t _ => (abs_dev_le hK' (hVlip t)).2
      _ = m * (4 * K' + 1) := by simp; ring
  have hsel : ∫ ω, G1 ω ∂gam n p k = ∫ ω, G1 (selN ω) ∂gam n (p + k) k :=
    (integral_iotaN hG1c.aestronglyMeasurable).symm
  have hEV : EV1 SL SR f = ∫ ω, G0 ω ∂gam n p k := rfl
  have hEX : ∀ t, EV1ext SL (SR' t) f = ∫ ω, V t ω ∂gam n (p + k) k := fun t => rfl
  have hinf : sInf (Set.range fun i => EV1ext SL (SR' i) f / n) = (⨅ t, ∫ ω, V t ω ∂gam n (p + k) k) / n := by
    show (⨅ i, EV1ext SL (SR' i) f / n) = _
    simp only [hEX]; exact ciInf_div hm _ hnr
  rw [hinf, hEV, ← sub_div, abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
  have htot : |∫ ω, G0 ω ∂gam n p k - ⨅ t, ∫ ω, V t ω ∂gam n (p + k) k| ≤
      (c₁ * √(c₀ * (n + p)) + n * ϖ η) + √(n * CL) * √(2 * k * η) * √(n * k + 1) + m * (4 * K' + 1) := by
    have e : ∫ ω, G0 ω ∂gam n p k - ⨅ t, ∫ ω, V t ω ∂gam n (p + k) k =
        (∫ ω, G0 ω ∂gam n p k - ∫ ω, G1 ω ∂gam n p k) +
        (∫ ω, G1 (selN ω) ∂gam n (p + k) k - ∫ ω, (⨅ t, V t ω) ∂gam n (p + k) k) +
        (∫ ω, (⨅ t, V t ω) ∂gam n (p + k) k - ⨅ t, ∫ ω, V t ω ∂gam n (p + k) k) := by rw [hsel]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3)
  refine htot.trans ?_
  have hsn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnr.le
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have P1 : c₁ * √(c₀ * (n + p)) = η * ((√CL + √CR) * √(c₀ * (1 + p / n))) * n := by
    have e : c₀ * (n + p) = n * (c₀ * (1 + p / n)) := by field_simp
    rw [e, Real.sqrt_mul hnr.le]
    simp only [c₁]
    linear_combination (η * (√CL + √CR) * √(c₀ * (1 + p / n))) * hsn
  have P2 : √(n * CL) * √(2 * k * η) * √(n * k + 1) ≤ √CL * √(2 * k * (k + 1)) * √η * n := by
    have h1 : √(n * k + 1 : ℝ) ≤ √(n : ℝ) * √(k + 1 : ℝ) := by
      rw [← Real.sqrt_mul hnr.le]
      refine Real.sqrt_le_sqrt ?_
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have e1 : √(n * CL : ℝ) = √(n : ℝ) * √CL := Real.sqrt_mul hnr.le _
    have e2 : √(2 * k * η : ℝ) = √(2 * k : ℝ) * √η := Real.sqrt_mul (by positivity) _
    have e3 : √(2 * k * (k + 1) : ℝ) = √(2 * k : ℝ) * √(k + 1 : ℝ) := Real.sqrt_mul (by positivity) _
    rw [e1, e2, e3]
    calc √(n : ℝ) * √CL * (√(2 * k : ℝ) * √η) * √(n * k + 1 : ℝ) ≤
        √(n : ℝ) * √CL * (√(2 * k : ℝ) * √η) * (√(n : ℝ) * √(k + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = √CL * (√(2 * k : ℝ) * √(k + 1 : ℝ)) * √η * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ = _ := by rw [hsn]
  have P3 : (m : ℝ) * (4 * K' + 1) =
      m * (4 * (√(1 + k) * √CL * √(|CR| + 2 * k)) * (√(n : ℝ))⁻¹ + (n : ℝ)⁻¹) * n := by
    have i1 : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
      calc (√(n : ℝ))⁻¹ * n = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) := by rw [hsn]
        _ = √(n : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hsn0.ne', one_mul]
    have i2 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hnr.ne'
    calc (m : ℝ) * (4 * K' + 1) = m * (4 * (√(1 + k) * √CL * √(|CR| + 2 * k)) * ((√(n : ℝ))⁻¹ * n) +
        (n : ℝ)⁻¹ * n) := by rw [i1, i2]; simp only [K']; ring
      _ = _ := by ring
  have e : (η * ((√CL + √CR) * √(c₀ * (1 + p / n))) + ϖ η + √CL * √(2 * k * (k + 1)) * √η +
      m * (4 * (√(1 + k) * √CL * √(|CR| + 2 * k)) * (√(n : ℝ))⁻¹ + (n : ℝ)⁻¹)) * n =
      η * ((√CL + √CR) * √(c₀ * (1 + p / n))) * n + n * ϖ η + √CL * √(2 * k * (k + 1)) * √η * n +
      m * (4 * (√(1 + k) * √CL * √(|CR| + 2 * k)) * (√(n : ℝ))⁻¹ + (n : ℝ)⁻¹) * n := by ring
  rw [e]
  linarith


/-- **`lem:compact_shells` (b)** (reduction to shells). -/
theorem lem_compact_shells_b (k : ℕ) {α : ℝ} (hα : 0 < α) (CL CR : ℝ) : ∃ C > 0, ∀ (n p : ℕ → ℕ),
    Sizes α n p → ∀ (SL : ∀ j, Set (Mat (n j) k)) (SR : ∀ j, Set (Mat (p j) k)) (ϖ : ℝ → ℝ)
    (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ), (∀ j, BallSets (n j) (p j) k CL CR (SL j) (SR j) ϖ (f j)) →
    ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ ∀ j,
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (C / η) ^ ((k : ℝ) * (k + 1) / 2) ∧
        ∃ (Q : Fin m → KM k) (SR' : Fin m → Set (Mat (p j + k) k)),
          (∀ i, (Q i).PosSemidef ∧ (SR' i).Finite ∧ (SR' i).Nonempty ∧
            ∀ R ∈ SR' i, OnShell (p j : ℝ) (Q i) R ∧ topB R ∈ SR j) ∧
          |EV1 (SL j) (SR j) (f j) / n j - sInf (Set.range fun i => EV1ext (SL j) (SR' i) (f j) / n j)| ≤
            C * √η + ϖ η + ρ j := by
  set c₀ : ℝ := 32 * GaussianComparison.Gauss.gm 1 + 1
  set Dfun : ℝ → ℝ := fun x => (√CL + √CR) * √(c₀ * (1 + x))
  set Dinf := Dfun α⁻¹
  set Cc : ℝ := 2 * |CR| * (k + 1) + 4
  have hDinf : 0 ≤ Dinf := by positivity
  set C : ℝ := Dinf + √CL * √(2 * k * (k + 1)) + Cc
  have hCc : 0 < Cc := by positivity
  have hCcC : Cc ≤ C := by have : 0 ≤ √CL * √(2 * k * (k + 1)) := by positivity
                           simp only [C]; linarith
  refine ⟨C, by linarith, fun n p hs SL SR ϖ f hB η hη => ?_⟩
  obtain ⟨hη0, hη1⟩ := hη
  set cK : ℝ := √(1 + k) * √CL * √(|CR| + 2 * k)
  set Mr : ℝ := (C / η) ^ (Nat.choose (k + 1) 2)
  refine ⟨fun j => η * |Dfun ((p j : ℝ) / n j) - Dinf| + Mr * (4 * cK * (√(n j : ℝ))⁻¹ + (n j : ℝ)⁻¹), ?_,
    fun j => ?_⟩
  · have hpn : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
      have := hs.ratio.inv₀ hα.ne'
      refine this.congr fun j => ?_
      simp only [inv_div]
    have hDc : Continuous Dfun := by simp only [Dfun]; fun_prop
    have h1 : Tendsto (fun j => |Dfun ((p j : ℝ) / n j) - Dinf|) atTop (𝓝 0) := by
      have := (((hDc.tendsto α⁻¹).comp hpn).sub_const Dinf).abs
      rwa [show Dfun α⁻¹ - Dinf = 0 from sub_self _, abs_zero] at this
    have hn := tendsto_n_atTop hα hs
    have h2 : Tendsto (fun j => (n j : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
    have h3 : Tendsto (fun j => (√(n j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
    have := (h1.const_mul η).add (((h3.const_mul (4 * cK)).add h2).const_mul Mr)
    simpa using this
  · obtain ⟨m, hm, hmc, Q, SR', hprop, hbd⟩ := shells_b_fixed (hB j) ⟨hη0, hη1⟩
    have hMr : (m : ℝ) ≤ Mr := by
      refine hmc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      exact div_le_div_of_nonneg_right hCcC hη0.le
    refine ⟨m, hm, ?_, Q, SR', hprop, hbd.trans ?_⟩
    · have e : ((Nat.choose (k + 1) 2 : ℕ) : ℝ) = (k : ℝ) * (k + 1) / 2 := by
        rw [Nat.cast_choose_two]; push_cast; ring
      rw [← e, Real.rpow_natCast]; exact hMr
    · have hsη : η ≤ √η := by
        have := Real.sqrt_le_sqrt (show η * η ≤ η by nlinarith)
        rwa [Real.sqrt_mul_self hη0.le] at this
      have hdev : Dfun ((p j : ℝ) / n j) ≤ Dinf + |Dfun ((p j : ℝ) / n j) - Dinf| := by
        linarith [le_abs_self (Dfun ((p j : ℝ) / n j) - Dinf)]
      have t1 : η * Dfun ((p j : ℝ) / n j) ≤ Dinf * √η + η * |Dfun ((p j : ℝ) / n j) - Dinf| := by
        have := mul_le_mul_of_nonneg_left hdev hη0.le
        have h2 : η * Dinf ≤ Dinf * √η := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsη hDinf
        linarith
      have hX : 0 ≤ 4 * cK * (√(n j : ℝ))⁻¹ + (n j : ℝ)⁻¹ := by positivity
      have t2 : (m : ℝ) * (4 * cK * (√(n j : ℝ))⁻¹ + (n j : ℝ)⁻¹) ≤ Mr * (4 * cK * (√(n j : ℝ))⁻¹ + (n j : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hMr hX
      have t3 : (Dinf + √CL * √(2 * k * (k + 1))) * √η ≤ C * √η :=
        mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (Real.sqrt_nonneg _)
      show η * Dfun ((p j : ℝ) / n j) + ϖ η + √CL * √(2 * k * (k + 1)) * √η +
          m * (4 * cK * (√(n j : ℝ))⁻¹ + (n j : ℝ)⁻¹) ≤ _
      nlinarith

end GaussianComparison.Cascade
