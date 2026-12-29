/-
Paper V, `thm:sympath_nosync`: the transport identity without synchronization.

The proof follows the paper. The landscape is the soft maximum `Φ_{R,β}` over a net `𝒩^L` of the inner set, and the
outer measure is the uniform probability on a net `𝒩^R` of the outer set. Along the states `trSt`
(`eq:transportpath`) `lem:sumrule`(a) gives the identity with the kernel `⟨Γ_L¹² − Λ(1−t), Γ_R¹² − Q_R⟩_F`; the skew part
of this kernel is bounded by Cauchy–Schwarz and `eq:thetap`; the endpoints are identified with the soft versions of
`E V₁` and `E V₀^{A(0)}` by `lem:sumrule`(b), `lem:exchange` and `lem:compact_shells`(a).

Formulation.
* The landscape `f` is not assumed measurable. The cascade only sees `f` on the outer net, so we use the measurable
  function `fNet NR f`, equal to `f` on the net and to `0` elsewhere, and transfer the result (`sysN_H`, `sysN_pairB`).
-/
import GaussianComparison.Cascade.Shells
import GaussianComparison.Cascade.SkewTheta
import GaussianComparison.Limit.SymPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r a b : ℕ}

/-! ### The uniform measure on a net -/

lemma unifNet_apply (NR : Fin b → Mat p k) (s : Set (Mat p k)) :
    unifNet NR s = (b : ENNReal)⁻¹ * ∑ i, Measure.dirac (NR i) s := by
  simp only [unifNet, Measure.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]

lemma unifNet_prob (hb : 0 < b) (NR : Fin b → Mat p k) : IsProbabilityMeasure (unifNet NR) := by
  constructor
  rw [unifNet_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hb.ne') (ENNReal.natCast_ne_top b)

lemma unifNet_compl (NR : Fin b → Mat p k) : unifNet NR (Set.range NR)ᶜ = 0 := by
  rw [unifNet_apply]
  have : ∀ i, Measure.dirac (NR i) (Set.range NR)ᶜ = 0 := fun i => by
    rw [Measure.dirac_apply]; simp
  simp [this]

lemma integral_unifNet (hb : 0 < b) (NR : Fin b → Mat p k) (g : Mat p k → ℝ) :
    ∫ R, g R ∂unifNet NR = (b : ℝ)⁻¹ * ∑ i, g (NR i) := by
  rw [unifNet, integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac eNorm_lt_top]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

lemma unifNet_singleton_ge (hb : 0 < b) (NR : Fin b → Mat p k) (j : Fin b) :
    (b : ℝ)⁻¹ ≤ (unifNet NR).real {NR j} := by
  rw [measureReal_def, unifNet_apply]
  have h1 : (1 : ENNReal) ≤ ∑ i, Measure.dirac (NR i) {NR j} :=
    le_trans (by rw [Measure.dirac_apply_of_mem rfl]) (Finset.single_le_sum (f := fun i => Measure.dirac (NR i) {NR j})
      (fun _ _ => zero_le) (Finset.mem_univ j))
  have hfin : ∑ i, Measure.dirac (NR i) {NR j} ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (measure_lt_top _ _).ne
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have h2 : (1 : ℝ) ≤ (∑ i, Measure.dirac (NR i) {NR j}).toReal := by
    have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin).2 h1
    simpa using this
  have : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  nlinarith

/-! ### A measurable version of the landscape -/

open Classical in
/-- `f` on the outer net, `0` elsewhere. -/
def fNet (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (L : Mat n k) (R : Mat p k) : ℝ :=
  if R ∈ Set.range NR then f L R else 0

lemma fNet_eq {NR : Fin b → Mat p k} (f : Mat n k → Mat p k → ℝ) (L : Mat n k) {R : Mat p k}
    (hR : R ∈ Set.range NR) : fNet NR f L R = f L R := by
  classical
  simp only [fNet, hR, ite_true]

lemma measurable_fNet (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (L : Mat n k) :
    Measurable (fNet NR f L) := by
  classical
  have e : fNet NR f L = fun R => ∑ R₀ ∈ (Set.finite_range NR).toFinset, if R = R₀ then f L R₀ else 0 := by
    funext R
    rw [Finset.sum_ite_eq]
    simp [fNet]
  rw [e]
  exact Finset.measurable_sum _ fun R₀ _ => Measurable.ite (measurableSet_singleton R₀) measurable_const
    measurable_const

lemma PhiB_fNet {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} (f : Mat n k → Mat p k → ℝ) (β : ℝ) {R : Mat p k}
    (hR : R ∈ Set.range NR) : PhiB NL (fNet NR f) β R = PhiB NL f β R := by
  funext Y; simp only [PhiB, fNet_eq f _ hR]

lemma measurable_PhiB_fNet (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) :
    Measurable (Function.uncurry (PhiB NL (fNet NR f) β)) := by
  have hY : ∀ i, Measurable fun x : Mat p k × Mat n k => trace ((NL i)ᵀ * x.2) :=
    fun i => (continuous_const.matrix_mul continuous_snd).matrix_trace.measurable
  have hf : ∀ i, Measurable fun x : Mat p k × Mat n k => fNet NR f (NL i) x.1 :=
    fun i => (measurable_fNet NR f (NL i)).comp measurable_fst
  show Measurable fun x : Mat p k × Mat n k => β⁻¹ * log ((a : ℝ)⁻¹ *
    ∑ i, exp (β * (trace ((NL i)ᵀ * x.2) + fNet NR f (NL i) x.1)))
  refine measurable_const.mul (Real.measurable_log.comp (measurable_const.mul ?_))
  have hs : Measurable fun x : Mat p k × Mat n k => ∑ i, exp (β * (trace ((NL i)ᵀ * x.2) + fNet NR f (NL i) x.1)) :=
    Finset.measurable_sum _ fun i _ => Real.measurable_exp.comp (measurable_const.mul ((hY i).add (hf i)))
  exact hs

/-! ### Bounds on the derivatives of the soft maximum -/

lemma PhiB_eq_Fnest (ha : 0 < a) (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) {β : ℝ} (hβ : 0 < β)
    (R : Mat p k) (Y : Mat n k) :
    PhiB NL f β R Y = Fnest β 1 ((ContinuousLinearMap.pi fun x : Fin a × Unit => frobL (NL x.1)) Y +
      fun x => f (NL x.1) R) + -(β⁻¹ * log a) := by
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ i, exp (β * (frobL (NL i) Y + f (NL i) R)) := Finset.sum_pos (fun i _ => exp_pos _) hne
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [PhiB_eq]
  simp only [Fnest, lo, lz, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
    ContinuousLinearMap.pi_apply, Pi.add_apply, mul_one, neg_mul, one_mul, Real.exp_neg, Real.exp_log hS]
  rw [Real.log_inv, Real.log_mul (inv_pos.2 ha').ne' hS.ne', Real.log_inv]
  ring

lemma PhiB_deriv_bdd (ha : 0 < a) (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) {β : ℝ} (hβ : 0 < β)
    (R : Mat p k) :
    ∃ C, ∀ Y, ‖iteratedFDeriv ℝ 1 (PhiB NL f β R) Y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (PhiB NL f β R) Y‖ ≤ C := by
  haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  set c : Fin a × Unit → ℝ := fun x => f (NL x.1) R
  let M : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Mat n k)
      (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _ Matrix.seminormedAddCommGroup))) _
      (Fin a × Unit → ℝ) _ _ _ _ := ContinuousLinearMap.pi fun x : Fin a × Unit => frobL (NL x.1)
  set G : (Fin a × Unit → ℝ) → ℝ := fun ζ => Fnest β 1 (ζ + c)
  obtain ⟨hG_cd, hG1, ⟨B2, hB2⟩, -⟩ := Fnest_shift_props (IL := Fin a) (IR := Unit) c hβ one_pos
  have e : PhiB NL f β R = (G ∘ M) + fun _ => -(β⁻¹ * log a) := by
    funext Y; exact PhiB_eq_Fnest ha NL f hβ R Y
  have hGM : ContDiff ℝ 2 (G ∘ M) := hG_cd.comp M.contDiff
  have hder : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ Y,
      iteratedFDeriv ℝ i (PhiB NL f β R) Y = iteratedFDeriv ℝ i (G ∘ M) Y := fun i h1 h2 Y => by
    rw [e, iteratedFDeriv_add_apply ((hGM.of_le (by exact_mod_cast h2)).contDiffAt) contDiff_const.contDiffAt,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  set cM : ℝ := ‖M‖ with hcM
  have hcM0 : 0 ≤ cM := norm_nonneg _
  have hcomp : ∀ i : ℕ, i ≤ 2 → ∀ Y, ‖iteratedFDeriv ℝ i (G ∘ M) Y‖ ≤ ‖iteratedFDeriv ℝ i G (M Y)‖ * cM ^ i :=
    fun i hi Y => by
      have hGcd : ContDiff ℝ 2 G := hG_cd
      rw [M.iteratedFDeriv_comp_right hGcd Y (by exact_mod_cast hi)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
  have hB2' : 0 ≤ B2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ G) 0)) (hB2 0)
  refine ⟨cM + B2 * cM ^ 2, fun Y => ⟨?_, ?_⟩⟩
  · rw [hder 1 le_rfl (by norm_num)]
    refine (hcomp 1 (by norm_num) Y).trans ?_
    rw [norm_iteratedFDeriv_one, pow_one]
    have := hG1 (M Y)
    nlinarith [sq_nonneg cM]
  · rw [hder 2 (by norm_num) le_rfl]
    refine (hcomp 2 le_rfl Y).trans ?_
    have e2 : ‖iteratedFDeriv ℝ 2 G (M Y)‖ = ‖fderiv ℝ (fderiv ℝ G) (M Y)‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    rw [e2]
    have := mul_le_mul_of_nonneg_right (hB2 (M Y)) (sq_nonneg cM)
    nlinarith


/-! ### The transport path `eq:transportpath` -/

section TrPath

variable {Λ : ℝ → KM k}

lemma _root_.GaussianComparison.Limit.PathLam.meas_entry (hΛ : PathLam Λ) (a b : Fin k) : Measurable fun s => Λ s a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hΛ.meas)

lemma _root_.GaussianComparison.Limit.PathLam.bdd' (hΛ : PathLam Λ) : ∃ B, 0 ≤ B ∧ ∀ s a b, |Λ s a b| ≤ B := by
  obtain ⟨B, hB⟩ := hΛ.bdd
  exact ⟨max B 0, le_max_right _ _, fun s a b => (hB s a b).trans (le_max_left _ _)⟩

lemma _root_.GaussianComparison.Limit.PathLam.intInt (hΛ : PathLam Λ) (a b : Fin k) (u v : ℝ) :
    IntervalIntegrable (fun s => Λ s a b) volume u v := by
  obtain ⟨B, -, hB⟩ := hΛ.bdd'
  exact (intervalIntegrable_const (c := B)).mono_fun' (hΛ.meas_entry a b).aestronglyMeasurable
    (Eventually.of_forall fun s => by simp only [Real.norm_eq_abs]; exact hB s a b)

lemma _root_.GaussianComparison.Limit.PathLam.locInt (hΛ : PathLam Λ) (a b : Fin k) : LocallyIntegrable (fun s => Λ s a b) volume := by
  obtain ⟨B, hB0, hB⟩ := hΛ.bdd'
  refine (locallyIntegrable_const B).mono (hΛ.meas_entry a b).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB0]; exact hB s a b

lemma Apath_sub (hΛ : PathLam Λ) (u v : ℝ) (a b : Fin k) :
    Apath Λ v a b - Apath Λ u a b = -∫ s in u..v, Λ s a b := by
  simp only [Apath, Matrix.of_apply]
  have := intervalIntegral.integral_add_adjacent_intervals (hΛ.intInt a b u v) (hΛ.intInt a b v 1)
  linarith

lemma Apath_one : Apath Λ 1 = 0 := by ext a b; simp [Apath]

/-- `a_l(t) = ε(1 + lδ)I + ∫_{1−t}^1 Λ`. -/
def trA (r : ℕ) (Λ : ℝ → KM k) (ε t : ℝ) : ℕ → KM k := fun l => (ε * (1 + l * dl r)) • (1 : KM k) + Apath Λ (1 - t)

/-- `b_l(t) = tQ_R`. -/
def trB (QR : KM k) (t : ℝ) : ℕ → KM k := fun _ => t • QR

lemma trSt_eq (r : ℕ) (Λ : ℝ → KM k) (QR : KM k) (ε t : ℝ) : trSt r Λ QR ε t = (t, trA r Λ ε t, trB QR t) := rfl

/-- The retained field `e_l = ε(1 + lδ)I`. -/
def eRet (r : ℕ) (ε : ℝ) : ℕ → KM k := fun l => (ε * (1 + l * dl r)) • (1 : KM k)

lemma trA_zero : trA r Λ ε 0 = eRet r ε := by
  funext l; simp [trA, eRet, Apath_one]

lemma trA_one : trA r Λ ε 1 = eRet r ε + fun _ => Apath Λ 0 := by
  funext l; simp [trA, eRet]

lemma trB_zero (QR : KM k) : trB QR 0 = 0 := by funext l; simp [trB]

lemma trB_one (QR : KM k) : trB QR 1 = fun _ => QR := by funext l; simp [trB]

lemma eRet_step (r : ℕ) (ε : ℝ) (l : ℕ) : eRet (k := k) r ε (l + 1) - eRet r ε l = (ε * dl r) • (1 : KM k) := by
  simp only [eRet, ← sub_smul]; congr 1; push_cast; ring

lemma monoT_eRet {ε : ℝ} (hε : 0 ≤ ε) : MonoT r (eRet (k := k) r ε) where
  zero := by
    simp only [eRet, Nat.cast_zero, zero_mul, add_zero, mul_one]
    exact Matrix.PosSemidef.one.smul hε
  step l _ := by rw [eRet_step]; exact Matrix.PosSemidef.one.smul (mul_nonneg hε (dl_pos r).le)

lemma trA_step (r : ℕ) (Λ : ℝ → KM k) (ε t : ℝ) (l : ℕ) :
    trA r Λ ε t (l + 1) - trA r Λ ε t l = (ε * dl r) • (1 : KM k) := by
  have := eRet_step (k := k) r ε l
  simp only [eRet] at this
  simp only [trA, add_sub_add_right_eq_sub, this]

lemma lipPath_trA (hΛ : PathLam Λ) {ε : ℝ} (hε : 0 ≤ ε) :
    LipPath r (trA r Λ ε) fun t _ => Λ (1 - t) where
  lip := by
    obtain ⟨B, hB0, hB⟩ := hΛ.bdd'
    refine ⟨B, fun s _ t _ l _ i j => ?_⟩
    have e : trA r Λ ε s l i j - trA r Λ ε t l i j = Apath Λ (1 - s) i j - Apath Λ (1 - t) i j := by
      simp only [trA, Matrix.add_apply]; ring
    rw [e, Apath_sub hΛ, abs_neg, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun x _ => ?_).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact hB x i j
    · congr 1; rw [abs_sub_comm]; congr 1; ring
  deriv := by
    have hall : ∀ᵐ x, ∀ i j : Fin k, ∀ c, HasDerivAt (fun x => ∫ u in c..x, Λ u i j) (Λ x i j) x := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      exact _root_.LocallyIntegrable.ae_hasDerivAt_integral (hΛ.locInt i j)
    have h1 := (quasiMeasurePreserving_sub_left_of_right_invariant volume (1 : ℝ)).ae hall
    refine ae_restrict_of_ae (h1.mono fun t ht l _ i j => ?_)
    set c : ℝ := ((ε * (1 + l * dl r)) • (1 : KM k) : KM k) i j
    have h3 := (((ht i j 1).comp t ((hasDerivAt_id t).const_sub 1)).neg).const_add c
    have e : (fun s => trA r Λ ε s l i j) = fun s => c + -(∫ u in (1 : ℝ)..(1 - s), Λ u i j) := by
      funext s
      simp only [c, trA, Matrix.add_apply, Apath, Matrix.of_apply,
        intervalIntegral.integral_symm (1 - s) 1, neg_neg]
    rw [e]
    convert h3 using 1 <;> simp [Function.comp_def]
  mono t ht := by
    refine ⟨?_, fun l _ => by rw [trA_step]; exact Matrix.PosSemidef.one.smul (mul_nonneg hε (dl_pos r).le)⟩
    simp only [trA, Nat.cast_zero, zero_mul, add_zero, mul_one]
    exact (Matrix.PosSemidef.one.smul hε).add (hΛ.psd _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)

lemma lipPath_trB {QR : KM k} (hQR : QR.PosSemidef) : LipPath r (trB QR) fun _ _ => QR where
  lip := by
    refine ⟨∑ i, ∑ j, |QR i j|, fun s _ t _ l _ i j => ?_⟩
    simp only [trB, Matrix.smul_apply, smul_eq_mul, ← sub_mul, abs_mul]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun j => |QR i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |QR i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i))
  deriv := Eventually.of_forall fun t l _ i j => by
    simpa [trB] using (hasDerivAt_id t).mul_const (QR i j)
  mono t ht := ⟨by simpa [trB] using hQR.smul ht.1, fun l _ => by simpa [trB] using Matrix.PosSemidef.zero⟩

lemma trB_r (QR : KM k) (t : ℝ) : trB QR t r = trB QR 0 r + t • QR := by simp [trB]

lemma Bfun_tr (lam : ℝ) (r : ℕ) (QR M : KM k) : Bfun lam r QR (fun _ => M) (fun _ => QR) = 0 := by
  simp only [Bfun, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : dl r * ((r + 1 : ℕ) : ℝ) = 1 := by unfold dl; push_cast; field_simp
  rw [← mul_assoc, this, one_mul, sub_self, mul_zero]

end TrPath

/-! ### Symmetric and skew kernels -/

lemma frob_split_sym {X Y Λ Q : KM k} (hΛ : Λᵀ = Λ) (hQ : Qᵀ = Q) :
    frob (X - Λ) (Y - Q) = frob (symPart X - Λ) (symPart Y - Q) + frob (skewPart X) (skewPart Y) := by
  have dec : ∀ (A Q : KM k), A - Q = (symPart A - Q) + skewPart A := fun A Q => by
    conv_lhs => rw [← symPart_add_skewPart A]
    abel
  have symm : ∀ (A Q : KM k), Qᵀ = Q → (symPart A - Q)ᵀ = symPart A - Q := fun A Q hQ => by
    rw [transpose_sub, symPart_transpose, hQ]
  rw [dec X Λ, dec Y Q, frob_add_left, frob_add_right, frob_add_right,
    frob_skew_of_symm (symm _ _ hΛ), frob_comm (skewPart _) (symPart _ - _),
    frob_skew_of_symm (symm _ _ hQ)]
  ring

/-- `⟨sym X − Λ, sym Y − Q⟩ = ½⟨X − Λ, Y − Q⟩ + ½⟨X − Λ, Yᵀ − Q⟩`. -/
lemma frob_sym_half {X Y Λ Q : KM k} (hΛ : Λᵀ = Λ) (hQ : Qᵀ = Q) :
    frob (symPart X - Λ) (symPart Y - Q) = 1 / 2 * frob (X - Λ) (Y - Q) + 1 / 2 * frob (X - Λ) (Yᵀ - Q) := by
  have e1 : frob (X - Λ) (symPart Y - Q) = 1 / 2 * frob (X - Λ) (Y - Q) + 1 / 2 * frob (X - Λ) (Yᵀ - Q) := by
    have : symPart Y - Q = (1 / 2 : ℝ) • (Y - Q) + (1 / 2 : ℝ) • (Yᵀ - Q) := by
      simp only [symPart, smul_add, smul_sub]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [this, frob_add_right, frob_smul_right, frob_smul_right]
  have dec : X - Λ = (symPart X - Λ) + skewPart X := by
    conv_lhs => rw [← symPart_add_skewPart X]
    abel
  have hsy : (symPart Y - Q)ᵀ = symPart Y - Q := by rw [transpose_sub, symPart_transpose, hQ]
  have e2 : frob (X - Λ) (symPart Y - Q) = frob (symPart X - Λ) (symPart Y - Q) := by
    rw [dec, frob_add_left, frob_comm (skewPart X), frob_skew_of_symm hsy, add_zero]
  rw [← e2, e1]

lemma skewPart_sub_of_symm {Y S : KM k} (hS : Sᵀ = S) : skewPart (Y - S) = skewPart Y := by
  ext i j
  have h := congrFun (congrFun hS i) j
  simp only [Matrix.transpose_apply] at h
  simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, h]
  ring

lemma abs_frob_skew_le {X Y S : KM k} (hS : Sᵀ = S) :
    |frob (skewPart X) (skewPart Y)| ≤ √(frob X X) * √(frob (Y - S) (Y - S)) := by
  have h1 := abs_frob_le (skewPart X) (skewPart Y)
  have h2 : √(frob (skewPart X) (skewPart X)) ≤ √(frob X X) := Real.sqrt_le_sqrt (frob_skewPart_le X)
  have h3 : √(frob (skewPart Y) (skewPart Y)) ≤ √(frob (Y - S) (Y - S)) := by
    have := Real.sqrt_le_sqrt (frob_skewPart_le (Y - S))
    rwa [skewPart_sub_of_symm hS] at this
  exact h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### The smoothed system on the nets -/

section NetSys

/-- The system of the proof: uniform outer measure on `𝒩^R`, landscape `Φ_{R,β}`, with `f` made measurable. -/
def sysN (lam β : ℝ) (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) : Sys n p k :=
  ⟨lam, unifNet NR, PhiB NL (fNet NR f) β⟩

/-- The same system with the original `f`. -/
def sysO (lam β : ℝ) (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) : Sys n p k :=
  ⟨lam, unifNet NR, PhiB NL f β⟩

variable {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {f : Mat n k → Mat p k → ℝ}

lemma sysN_good (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {QL QR : KM k} (hQL : QL.PosSemidef) (hQR : QR.PosSemidef)
    (hNL : ∀ i, OnShell (n : ℝ) QL (NL i)) (hNR : ∀ j, OnShell (p : ℝ) QR (NR j)) :
    (sysN lam β NL NR f).Good QL QR (Set.range NR) := by
  have hP : IsProbabilityMeasure (unifNet NR) := unifNet_prob hb NR
  refine ⟨hn, hp, hlam, hQL, hQR, ⟨(Set.finite_range NR).isCompact, ⟨NR ⟨0, hb⟩, ⟨0, hb⟩, rfl⟩,
    by rintro _ ⟨j, rfl⟩; exact hNR j, (inferInstance : IsFiniteMeasure (unifNet NR)),
    IsProbabilityMeasure.ne_zero (unifNet NR), unifNet_compl NR⟩,
    hP, ⟨measurable_PhiB_fNet NL NR f β, fun R _ => (PhiB_contDiff NL _ β R).of_le
      (WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)), ?_, ?_, ?_⟩⟩
  · choose C hC using fun j => PhiB_deriv_bdd ha NL (fNet NR f) hβ (NR j)
    refine ⟨∑ j, |C j|, ?_⟩
    rintro _ ⟨j, rfl⟩ Y
    have hj : |C j| ≤ ∑ j, |C j| := Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (mem_univ j)
    exact ⟨((hC j Y).1.trans (le_abs_self _)).trans hj, ((hC j Y).2.trans (le_abs_self _)).trans hj⟩
  · refine ⟨∑ j, |PhiB NL (fNet NR f) β (NR j) 0|, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact Finset.single_le_sum (f := fun j => |PhiB NL (fNet NR f) β (NR j) 0|) (fun _ _ => abs_nonneg _)
      (mem_univ j)
  · intro R _ Y
    show PosSemidef ((n : ℝ) • QL - (gradM (PhiB NL (fNet NR f) β R) Y)ᵀ * gradM (PhiB NL (fNet NR f) β R) Y)
    rw [gradM_PhiB ha NL _ hβ R Y]
    have J := gram_jensen NL (wB NL (fNet NR f) β R Y) (wB_nonneg NL _ β R Y) (wB_sum ha NL _ β R Y)
    have e : ∑ i, wB NL (fNet NR f) β R Y i • ((NL i)ᵀ * NL i) = (n : ℝ) • QL := by
      simp_rw [show ∀ i, (NL i)ᵀ * NL i = (n : ℝ) • QL from hNL]
      rw [← Finset.sum_smul, wB_sum ha, one_smul]
    rwa [e] at J

lemma sysN_H (lam β : ℝ) (s : State k) (ω : Branch (Noise n p k → ℝ) r) {R : Mat p k} (hR : R ∈ Set.range NR) :
    (sysN lam β NL NR f).H s ω R = (sysO lam β NL NR f).H s ω R := by
  simp only [Sys.H, sysN, sysO, PhiB_fNet f β hR]

lemma sysN_H_ae (hb : 0 < b) (lam β : ℝ) (s : State k) :
    ∀ᵐ R ∂unifNet NR, ∀ ω : Branch (Noise n p k → ℝ) r, (sysN lam β NL NR f).H s ω R = (sysO lam β NL NR f).H s ω R := by
  have : ∀ᵐ R ∂unifNet NR, R ∈ Set.range NR := by
    rw [ae_iff]; simpa only [Set.compl_def] using unifNet_compl NR
  exact this.mono fun R hR ω => sysN_H lam β s ω hR

lemma sysN_ovLL (lam β : ℝ) (s : State k) {x y : Rep n p k r} (hx : x.2 ∈ Set.range NR) (hy : y.2 ∈ Set.range NR) :
    (sysN lam β NL NR f).ovLL s x y = (sysO lam β NL NR f).ovLL s x y := by
  simp only [Sys.ovLL, Sys.gr, sysN, sysO, PhiB_fNet f β hx, PhiB_fNet f β hy]

end NetSys

/-! ### The skew part of the kernel -/

section SkewBound

lemma PB.congr' {X : Type*} [MeasurableSpace X] {C : ℝ} {F G : X → X → ℝ} (hF : PB C F)
    (e : ∀ x y, F x y = G x y) : PB C G := by
  have : F = G := funext fun x => funext fun y => e x y
  rwa [← this]

lemma PB.le {X : Type*} [MeasurableSpace X] {C C' : ℝ} {F : X → X → ℝ} (hF : PB C F) (hC : C ≤ C') : PB C' F :=
  ⟨hF.1, fun x y => (hF.2 x y).trans hC⟩

lemma abs_entry_le_sum (Q : KM k) (a b : Fin k) : |Q a b| ≤ ∑ i, ∑ j, |Q i j| :=
  (Finset.single_le_sum (f := fun j => |Q a j|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |Q i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ a))

lemma PB_sub_mat {X : Type*} [MeasurableSpace X] {D : ℝ} {F : X → X → KM k} (hF : ∀ a b, PB D fun x y => F x y a b)
    (Q : KM k) (a b : Fin k) : PB (D + ∑ i, ∑ j, |Q i j|) fun x y => (F x y - Q) a b :=
  (((hF a b).sub_const (Q a b)).le (by rw [abs_neg]; linarith [abs_entry_le_sum Q a b])).congr' fun _ _ => rfl

lemma PB_skew {X : Type*} [MeasurableSpace X] {D : ℝ} {F : X → X → KM k} (hF : ∀ a b, PB D fun x y => F x y a b)
    (a b : Fin k) : PB (|(1 / 2 : ℝ)| * (D + |(-1 : ℝ)| * D)) fun x y => skewPart (F x y) a b :=
  (((hF a b).add ((hF b a).const_mul (-1))).const_mul (1 / 2)).congr' fun x y => by
    simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]; ring

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

/-- The skew part of the kernel at one level: `|E⟨⟨skw Γ_L, skw Γ_R⟩⟩_l| ≤ tr Q_L √E⟨‖Γ_R − S_l‖²⟩_l`. -/
lemma skew_lev_le (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) :
    |S.lev r s l (fun x y => frob (skewPart (S.ovLL s x y)) (skewPart (ovRR x y)))| ≤
      trace QL * √(Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y =>
        frob (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)
          (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)) := by
  haveI := h.prob
  have hπ₀ : S.π₀ ≠ 0 := h.outer.nz
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  have hP : ExpMom (mkL n p k) := expMom_gauss
  have hB : (0 : ℝ) ≤ p * trace QR := mul_nonneg (Nat.cast_nonneg _) h.trQR
  set Sl' := Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l with hSl'
  rw [h.lev_n s l (F' := fun x y => frob (skewPart (S.GLn SR s x y)) (skewPart (GmS (thSv SR) x y)))
    fun x y hx hy => by rw [S.GLn_eq s hx hy, GRn_eq hx hy, GRn_eq_GmS]]
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  have hM := fun a b => Gm_PB hH hP hπ₀ hB (th_hsm h) (th_hsB h) (r := r) a b
  have hSl : ∀ a b, PB _ fun x y : Rep n p k r => Sl' x.1 a b := fun a b =>
    ⟨(Sl_OB hH hP hπ₀ hB (th_hsm h) (th_hsB h) hl a b).1.comp (measurable_fst.comp measurable_fst),
      fun x _ => (Sl_OB hH hP hπ₀ hB (th_hsm h) (th_hsB h) hl a b).2 x.1⟩
  have hF := PB.frob (PB_skew (hC s)) (PB_skew hM)
  have hD : ∀ a b, PB _ fun x y : Rep n p k r => (GmS (thSv SR) x y - Sl' x.1) a b := fun a b =>
    ((hM a b).add ((hSl a b).const_mul (-1))).congr' fun x y => by simp only [Matrix.sub_apply]; ring
  obtain ⟨E, hu2⟩ : ∃ E, PB E fun x y : Rep n p k r =>
      frob (GmS (thSv SR) x y - Sl' x.1) (GmS (thSv SR) x y - Sl' x.1) := ⟨_, PB.frob hD hD⟩
  have hu : PB √E fun x y : Rep n p k r => √(frob (GmS (thSv SR) x y - Sl' x.1) (GmS (thSv SR) x y - Sl' x.1)) :=
    ⟨hu2.1.sqrt, fun x y => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hu2.2 x y))⟩
  have key := hH.lev_abs_le_sqrt hP hπ₀ hl hF hu h.trQL fun x y => by
    refine (abs_frob_skew_le (Sl_symm hH hP hπ₀ hB (th_hsm h) (th_hsB h) l x.1)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact Real.sqrt_le_iff.2 ⟨h.trQL, h.frob_GLn s x y⟩
  simp only [Real.sq_sqrt (frob_self_nonneg _)] at key
  exact key

/-- Symmetrising the kernel of `lem:sumrule` costs at most `tr Q_L √θ_p` (`lem:skew_vanish`). -/
lemma pairB_sym_dev (h : S.Good QL QR SR) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k}
    (ht : s.1 ∈ Set.Icc (0 : ℝ) 1)
    (hainc : ∀ l < r, (s.2.1 (l + 1) - s.2.1 l - (ε * dl r) • (1 : KM k)).PosSemidef)
    {Λ Q : KM k} (hΛ : Λᵀ = Λ) (hQ : Qᵀ = Q) :
    |pairB (r := r) (mkL n p k) S.π₀ (S.H s) (fun _ x y => frob (S.ovLL s x y - Λ) (ovRR x y - Q)) -
      pairB (r := r) (mkL n p k) S.π₀ (S.H s) (fun _ x y => frob (symPart (S.ovLL s x y) - Λ) (symPart (ovRR x y) - Q))| ≤
      trace QL * √(thetaP n p r QR S.lam ε) := by
  haveI := h.prob
  have hπ₀ : S.π₀ ≠ 0 := h.outer.nz
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) ht
  have hP : ExpMom (mkL n p k) := expMom_gauss
  have hB : (0 : ℝ) ≤ p * trace QR := mul_nonneg (Nat.cast_nonneg _) h.trQR
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  -- level by level, the difference is the skew kernel
  have hlev : ∀ l ≤ r, S.lev r s l (fun x y => frob (S.ovLL s x y - Λ) (ovRR x y - Q)) -
      S.lev r s l (fun x y => frob (symPart (S.ovLL s x y) - Λ) (symPart (ovRR x y) - Q)) =
      S.lev r s l (fun x y => frob (skewPart (S.ovLL s x y)) (skewPart (ovRR x y))) := fun l hl => by
    have hF := PB.frob (F := fun x y : Rep n p k r => S.GLn SR s x y - Λ) (G := fun x y : Rep n p k r => GRn SR x y - Q)
      (PB_sub_mat (hC s) Λ) (PB_sub_mat hD Q)
    have hK := PB.frob (PB_skew (hC s)) (PB_skew hD)
    rw [h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y - Λ) (GRn SR x y - Q))
        fun x y hx hy => by rw [S.GLn_eq s hx hy, GRn_eq hx hy],
      h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y - Λ) (GRn SR x y - Q) -
          frob (skewPart (S.GLn SR s x y)) (skewPart (GRn SR x y)))
        fun x y hx hy => by
          rw [S.GLn_eq s hx hy, GRn_eq hx hy, frob_split_sym (X := S.GLn SR s x y) (Y := GRn SR x y) hΛ hQ]; ring,
      h.lev_n s l (F' := fun x y => frob (skewPart (S.GLn SR s x y)) (skewPart (GRn SR x y)))
        fun x y hx hy => by rw [S.GLn_eq s hx hy, GRn_eq hx hy],
      hH.lev_sub hP hπ₀ hl hF hK]
    ring
  have hw := fun l (hl : l ≤ r) => skew_lev_le h ht hl
  have e : pairB (r := r) (mkL n p k) S.π₀ (S.H s) (fun _ x y => frob (S.ovLL s x y - Λ) (ovRR x y - Q)) -
      pairB (r := r) (mkL n p k) S.π₀ (S.H s) (fun _ x y => frob (symPart (S.ovLL s x y) - Λ) (symPart (ovRR x y) - Q)) =
      dl r * ∑ l ∈ range (r + 1), S.lev r s l (fun x y => frob (skewPart (S.ovLL s x y)) (skewPart (ovRR x y))) := by
    simp only [pairB, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l hl => hlev l (by have := Finset.mem_range.1 hl; omega)
  rw [e]
  set w : ℕ → ℝ := fun l => Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y =>
    frob (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)
      (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)
  have hw0 : ∀ l ∈ range (r + 1), 0 ≤ w l := fun l _ => lev_nonneg_of _ _ l fun x y => frob_self_nonneg _
  have hd := (dl_pos r).le
  have hWth : dl r * ∑ l ∈ range (r + 1), w l ≤ thetaP n p r QR S.lam ε := by
    have := th_thermal_of h hε ht hainc
    rwa [th_pairB h s] at this
  calc |dl r * ∑ l ∈ range (r + 1), S.lev r s l (fun x y => frob (skewPart (S.ovLL s x y)) (skewPart (ovRR x y)))|
      ≤ dl r * ∑ l ∈ range (r + 1), trace QL * √(w l) := by
        rw [abs_mul, abs_of_nonneg hd]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)) hd
        exact hw l (by have := Finset.mem_range.1 hl; omega)
    _ = trace QL * (dl r * ∑ l ∈ range (r + 1), √(w l)) := by rw [← Finset.mul_sum]; ring
    _ ≤ trace QL * √(dl r * ∑ l ∈ range (r + 1), w l) := mul_le_mul_of_nonneg_left (avg_sqrt_le hw0) h.trQL
    _ ≤ trace QL * √(thetaP n p r QR S.lam ε) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWth) h.trQL

end SkewBound

/-! ### Continuity of the transposed overlap -/

section LRt

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

/-- The index set `(i, j, u, v)` of `⟨Γ_L¹², (Γ_R¹²)ᵀ⟩_F`. -/
abbrev IxT (n p k : ℕ) := Fin k × Fin k × Fin n × Fin p

/-- The two columns `(G_{ui}R_{vj})` and `(G_{uj}R_{vi})`. -/
def Sys.GRt (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (x : Rep n p k r) :
    Mat (Fintype.card (IxT n p k)) 2 :=
  Matrix.of fun w c =>
    let q := (Fintype.equivFin (IxT n p k)).symm w
    if (c : ℕ) = 0 then S.Gn SR s x q.2.2.1 q.1 * Rn SR x q.2.2.2 q.2.1
    else S.Gn SR s x q.2.2.1 q.2.1 * Rn SR x q.2.2.2 q.1

/-- `E⟨⟨Γ_L¹², (Γ_R¹²)ᵀ⟩⟩_l`. -/
def Sys.LRt (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) : ℝ :=
  S.lev r s l fun x y => frob (S.ovLL s x y) (ovRR x y)ᵀ

lemma Sys.Good.LRt_eq (h : S.Good QL QR SR) (s : State k) (l : ℕ) :
    S.LRt r s l = Cascade.lev (r := r) (mkL n p k) S.π₀ (S.H s) l fun x y =>
      ((n : ℝ) * p)⁻¹ * ∑ w, S.GRt SR s x w 0 * S.GRt SR s y w 1 := by
  refine lev_congr (Eventually.of_forall fun _ _ => rfl) h.outer.ae_mem (fun x y hx hy => ?_) l
  rw [S.GLn_eq s hx hy, GRn_eq hx hy]
  simp only [Sys.GRt, Matrix.of_apply]
  rw [Equiv.sum_comp (Fintype.equivFin (IxT n p k)).symm (fun q =>
    (if ((0 : Fin 2) : ℕ) = 0 then S.Gn SR s x q.2.2.1 q.1 * Rn SR x q.2.2.2 q.2.1
      else S.Gn SR s x q.2.2.1 q.2.1 * Rn SR x q.2.2.2 q.1) *
    (if ((1 : Fin 2) : ℕ) = 0 then S.Gn SR s y q.2.2.1 q.1 * Rn SR y q.2.2.2 q.2.1
      else S.Gn SR s y q.2.2.1 q.2.1 * Rn SR y q.2.2.2 q.1))]
  simp only [Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, Fintype.sum_prod_type]
  simp only [Sys.GLn, GRn, cg, frob, Matrix.smul_apply, Matrix.transpose_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_inv]; ring

lemma Sys.Good.GRt_nice (h : S.Good QL QR SR) :
    ∃ C, ∀ s : State k, IsState r s → ∀ w c, Nice (r := r) S.π₀ (S.H s) C fun x => S.GRt SR s x w c := by
  have := h.prob
  obtain ⟨C, hC⟩ := h.Gn_OB (r := r)
  obtain ⟨D, hD⟩ := h.Rn_OB (r := r)
  refine ⟨C * D, fun s hs w c => ?_⟩
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs.1
  have h1 : OB (C * D) fun x : Rep n p k r => S.GRt SR s x w c := by
    simp only [Sys.GRt, Matrix.of_apply]
    split_ifs
    · exact (hC s _ _).mul (hD _ _)
    · exact (hC s _ _).mul (hD _ _)
  have h2 := h1.nice (π₀ := S.π₀) hH
  exact ⟨h2.sm, h2.bd, by
    have := h2.meas
    rwa [← av_congr (h.Hn_ae s) (Eventually.of_forall fun _ _ => rfl)] at this⟩

lemma Sys.Good.LRt_tendsto (h : S.Good QL QR SR) {A : Type*} {F : Filter A} [F.IsCountablyGenerated] {s : A → State k}
    {s₀ : State k} (hs : Tendsto s F (𝓝 s₀)) (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀) {l : ℕ} (hl : l ≤ r) :
    Tendsto (fun x => S.LRt r (s x) l) F (𝓝 (S.LRt r s₀ l)) := by
  obtain ⟨C, hC⟩ := h.GRt_nice (r := r)
  simp only [h.LRt_eq]
  refine h.lev_tendsto hs hm h₀ ((n : ℝ) * p) (f := fun s x => S.GRt SR s x) hC (fun w c ω R hR => ?_) hl 0 1
  have hG : ∀ u i, Tendsto (fun x => S.Gn SR (s x) (ω, R) u i) F (𝓝 (S.Gn SR s₀ (ω, R) u i)) := fun u i => by
    simp only [Sys.Gn, hR, ite_true]
    have hc : Continuous fun Y => fderiv ℝ (S.Φ R) Y (Matrix.single u i 1) :=
      ((h.land.smooth R hR).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hc.tendsto _).comp (Yst_tendsto hs hm h₀ ω R)
  simp only [Sys.GRt, Matrix.of_apply]
  split_ifs
  · exact (hG _ _).mul_const _
  · exact (hG _ _).mul_const _

/-- The skew kernel is half the difference of the two overlaps. -/
lemma Sys.Good.lev_skew (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) :
    S.lev r s l (fun x y => frob (skewPart (S.ovLL s x y)) (skewPart (ovRR x y))) =
      1 / 2 * (S.LR r s l - S.LRt r s l) := by
  haveI := h.prob
  have hπ₀ : S.π₀ ≠ 0 := h.outer.nz
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  have hP : ExpMom (mkL n p k) := expMom_gauss
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  have hDt : ∀ a b, PB D fun x y : Rep n p k r => (GRn SR x y)ᵀ a b := fun a b => hD b a
  have h1 := PB.frob (hC s) hD
  have h2 := PB.frob (hC s) hDt
  have e : ∀ X Y : KM k, frob (skewPart X) (skewPart Y) = 1 / 2 * (frob X Y - frob X Yᵀ) := fun X Y => by
    have e1 : ∑ i, ∑ j, X j i * Y j i = ∑ i, ∑ j, X i j * Y i j := Finset.sum_comm
    have e2 : ∑ i, ∑ j, X j i * Y i j = ∑ i, ∑ j, X i j * Y j i := Finset.sum_comm
    simp only [skewPart, frob, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    have key : ∀ i j, 1 / 2 * (X i j - X j i) * (1 / 2 * (Y i j - Y j i)) = 1 / 4 * (X i j * Y i j) -
        1 / 4 * (X j i * Y i j) - 1 / 4 * (X i j * Y j i) + 1 / 4 * (X j i * Y j i) := fun i j => by ring
    simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e1, e2]; ring
  rw [Sys.LR, Sys.LRt,
    h.lev_n s l (F' := fun x y => 1 / 2 * (frob (S.GLn SR s x y) (GRn SR x y) -
      frob (S.GLn SR s x y) (GRn SR x y)ᵀ)) fun x y hx hy => by rw [S.GLn_eq s hx hy, GRn_eq hx hy, e],
    h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y) (GRn SR x y)) fun x y hx hy => by
      rw [S.GLn_eq s hx hy, GRn_eq hx hy],
    h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y) (GRn SR x y)ᵀ) fun x y hx hy => by
      rw [S.GLn_eq s hx hy, GRn_eq hx hy]]
  rw [show (fun x y : Rep n p k r => 1 / 2 * (frob (S.GLn SR s x y) (GRn SR x y) -
      frob (S.GLn SR s x y) (GRn SR x y)ᵀ)) =
      fun x y => 1 / 2 * (frob (S.GLn SR s x y) (GRn SR x y) + -1 * frob (S.GLn SR s x y) (GRn SR x y)ᵀ) by
        funext x y; ring,
    hH.lev_const_mul hP hπ₀ hl (h1.add (h2.const_mul (-1))), hH.lev_add hP hπ₀ hl h1 (h2.const_mul (-1)),
    hH.lev_const_mul hP hπ₀ hl h2]
  ring

end LRt

/-! ### Integrability of the symmetrised integrand -/

section SymInt

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {Λ : ℝ → KM k}

lemma continuous_trSt (hΛ : PathLam Λ) (QR : KM k) (ε : ℝ) : Continuous fun t => trSt r Λ QR ε t := by
  refine continuous_id.prodMk (Continuous.prodMk (continuous_pi fun l => ?_) (continuous_pi fun l => ?_))
  · exact continuous_const.add ((continuous_Apath hΛ).comp (continuous_const.sub continuous_id))
  · exact continuous_id.smul continuous_const

lemma isState_trSt (hΛ : PathLam Λ) {QR : KM k} (hQR : QR.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsState r (trSt r Λ QR ε t) :=
  ⟨ht, (lipPath_trA hΛ hε).mono t ht, (lipPath_trB hQR).mono t ht⟩

lemma contOn_state {g : State k → ℝ} (hΛ : PathLam Λ) {QR : KM k} (hQR : QR.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ s₀, IsState r s₀ → ∀ (s : ℝ → State k) (t₀ : ℝ), Tendsto s (𝓝[Set.Icc 0 1] t₀) (𝓝 s₀) →
      (∀ᶠ x in 𝓝[Set.Icc 0 1] t₀, IsState r (s x)) →
        Tendsto (fun x => g (s x)) (𝓝[Set.Icc 0 1] t₀) (𝓝 (g s₀))) :
    ContinuousOn (fun t => g (trSt r Λ QR ε t)) (Set.Icc 0 1) := fun t₀ ht₀ =>
  hg _ (isState_trSt hΛ hQR hε ht₀) (fun t => trSt r Λ QR ε t) t₀
    (((continuous_trSt hΛ QR ε).tendsto t₀).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t ht => isState_trSt hΛ hQR hε ht)

lemma Sys.Good.full_sub_sym (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1)
    {L Q : KM k} (hL : Lᵀ = L) (hQ : Qᵀ = Q) :
    pairB (r := r) (mkL n p k) S.π₀ (S.H s) (fun _ x y => frob (S.ovLL s x y - L) (ovRR x y - Q)) -
      pairB (r := r) (mkL n p k) S.π₀ (S.H s) (fun _ x y => frob (symPart (S.ovLL s x y) - L) (symPart (ovRR x y) - Q)) =
      dl r * ∑ l ∈ range (r + 1), 1 / 2 * (S.LR r s l - S.LRt r s l) := by
  haveI := h.prob
  have hπ₀ : S.π₀ ≠ 0 := h.outer.nz
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  have hP : ExpMom (mkL n p k) := expMom_gauss
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  simp only [pairB, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl : l ≤ r := by have := Finset.mem_range.1 hl; omega
  rw [← h.lev_skew hs hl]
  have hF := PB.frob (F := fun x y : Rep n p k r => S.GLn SR s x y - L) (G := fun x y : Rep n p k r => GRn SR x y - Q)
    (PB_sub_mat (hC s) L) (PB_sub_mat hD Q)
  have hK := PB.frob (PB_skew (hC s)) (PB_skew hD)
  show S.lev r s l _ - S.lev r s l _ = S.lev r s l _
  rw [h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y - L) (GRn SR x y - Q))
      fun x y hx hy => by rw [S.GLn_eq s hx hy, GRn_eq hx hy],
    h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y - L) (GRn SR x y - Q) -
        frob (skewPart (S.GLn SR s x y)) (skewPart (GRn SR x y)))
      fun x y hx hy => by
        rw [S.GLn_eq s hx hy, GRn_eq hx hy, frob_split_sym (X := S.GLn SR s x y) (Y := GRn SR x y) hL hQ]; ring,
    h.lev_n s l (F' := fun x y => frob (skewPart (S.GLn SR s x y)) (skewPart (GRn SR x y)))
      fun x y hx hy => by rw [S.GLn_eq s hx hy, GRn_eq hx hy],
    hH.lev_sub hP hπ₀ hl hF hK]
  ring

/-- The symmetrised integrand of `eq:sympath_nosync` is integrable. -/
lemma sym_integrable (h : S.Good QL QR SR) (hr : 1 ≤ r) (hΛ : PathLam Λ) {ε : ℝ} (hε : 0 ≤ ε) :
    IntervalIntegrable (fun t => pairB (r := r) (mkL n p k) S.π₀ (S.H (trSt r Λ QR ε t)) fun _ x y =>
      frob (symPart (S.ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t)) (symPart (ovRR x y) - QR)) volume 0 1 := by
  have hQRs : QRᵀ = QR := h.hQR.isHermitian.eq
  have hfull := lem_sumrule_a_int h hr (lipPath_trA hΛ hε) (lipPath_trB h.hQR) (fun t _ => trB_r QR t)
  have hLR : ∀ l ≤ r, ContinuousOn (fun t => S.LR r (trSt r Λ QR ε t) l) (Set.Icc 0 1) := fun l hl =>
    contOn_state (g := fun s => S.LR r s l) hΛ h.hQR hε fun s₀ h₀ s t₀ hs hm => h.LR_tendsto hs hm h₀ hl
  have hLRt : ∀ l ≤ r, ContinuousOn (fun t => S.LRt r (trSt r Λ QR ε t) l) (Set.Icc 0 1) := fun l hl =>
    contOn_state (g := fun s => S.LRt r s l) hΛ h.hQR hε fun s₀ h₀ s t₀ hs hm => h.LRt_tendsto hs hm h₀ hl
  have hskew : ContinuousOn (fun t => dl r * ∑ l ∈ range (r + 1),
      1 / 2 * (S.LR r (trSt r Λ QR ε t) l - S.LRt r (trSt r Λ QR ε t) l)) (Set.Icc 0 1) := by
    have hsum : ContinuousOn (fun t => ∑ l ∈ range (r + 1),
        1 / 2 * (S.LR r (trSt r Λ QR ε t) l - S.LRt r (trSt r Λ QR ε t) l)) (Set.Icc 0 1) :=
      continuousOn_finsetSum (f := fun l t => 1 / 2 * (S.LR r (trSt r Λ QR ε t) l - S.LRt r (trSt r Λ QR ε t) l)) _
        fun l hl => continuousOn_const.mul ((hLR l (by have := Finset.mem_range.1 hl; omega)).sub
          (hLRt l (by have := Finset.mem_range.1 hl; omega)))
    exact continuousOn_const.mul hsum
  have hsk := (hskew.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (hfull.sub hsk).congr ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  have hΛs : (Λ (1 - t))ᵀ = Λ (1 - t) := hΛ.symm (1 - t)
  have := h.full_sub_sym (r := r) (s := trSt r Λ QR ε t) ⟨ht.1.le, ht.2⟩ hΛs hQRs
  simp only [Pi.sub_apply]
  rw [← this]
  simp only [pairB, Sys.Rem, Sys.lev, trSt_eq]
  ring

end SymInt

/-! ### The auxiliary endpoint -/

section V0end

lemma ciSup_add_const' (ha : 0 < a) (u : Fin a → ℝ) (c : ℝ) : (⨆ i, (u i + c)) = (⨆ i, u i) + c := by
  haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hb : BddAbove (Set.range u) := (Set.finite_range u).bddAbove
  have hb' : BddAbove (Set.range fun i => u i + c) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · exact ciSup_le fun i => by linarith [le_ciSup hb i]
  · have : (⨆ i, u i) ≤ (⨆ i, (u i + c)) - c := ciSup_le fun i => by linarith [le_ciSup hb' i]
    linarith

/-- `−λ min y − log b ≤ log(b⁻¹ Σ e^{−λy}) ≤ −λ min y`. -/
lemma log_mean_exp_bounds (hb : 0 < b) {lam : ℝ} (hlam : 0 < lam) (y : Fin b → ℝ) :
    -lam * (⨅ j, y j) - log b ≤ log ((b : ℝ)⁻¹ * ∑ j, exp (-lam * y j)) ∧
      log ((b : ℝ)⁻¹ * ∑ j, exp (-lam * y j)) ≤ -lam * ⨅ j, y j := by
  haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hbd : BddBelow (Set.range y) := (Set.finite_range y).bddBelow
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := y)
  have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ j, exp (-lam * y j) := Finset.sum_pos (fun j _ => exp_pos _) hne
  rw [Real.log_mul (inv_pos.2 hbr).ne' hS.ne', Real.log_inv]
  constructor
  · have h1 : exp (-lam * ⨅ j, y j) ≤ ∑ j, exp (-lam * y j) := by
      rw [← hj₀]; exact Finset.single_le_sum (f := fun j => exp (-lam * y j)) (fun _ _ => (exp_pos _).le)
        (Finset.mem_univ j₀)
    have := Real.log_le_log (exp_pos _) h1
    rw [Real.log_exp] at this
    linarith
  · have h1 : ∑ j, exp (-lam * y j) ≤ b * exp (-lam * ⨅ j, y j) := by
      calc ∑ j, exp (-lam * y j) ≤ ∑ _j : Fin b, exp (-lam * ⨅ j, y j) :=
            Finset.sum_le_sum fun j _ => exp_le_exp.2 (by nlinarith [ciInf_le hbd j])
        _ = b * exp (-lam * ⨅ j, y j) := by simp
    have := Real.log_le_log hS h1
    rw [Real.log_mul hbr.ne' (exp_pos _).ne', Real.log_exp] at this
    linarith

lemma gF_const (A : KM k) (ω : Branch (Noise n p k → ℝ) r) : gF (fun _ => A) ω = gc (ω 0) * msq A := by
  unfold gF
  rw [Fin.sum_univ_succ]
  have : ∀ i : Fin r, gc (ω i.succ) * msq ((fun _ => A) (i.succ : ℕ) - prevM (fun _ => A) (i.succ : ℕ)) = 0 :=
    fun i => by
      simp only [prevM, Fin.val_succ, Nat.add_one_ne_zero, ite_false, sub_self]
      rw [show msq (0 : KM k) = 0 from CFC.sqrt_zero, Matrix.mul_zero]
  rw [Finset.sum_eq_zero fun i _ => this i, add_zero]
  simp [prevM]

lemma hF_const (B : KM k) (ω : Branch (Noise n p k → ℝ) r) : hF (fun _ => B) ω = hc (ω 0) * msq B := by
  unfold hF
  rw [Fin.sum_univ_succ]
  have : ∀ i : Fin r, hc (ω i.succ) * msq ((fun _ => B) (i.succ : ℕ) - prevM (fun _ => B) (i.succ : ℕ)) = 0 :=
    fun i => by
      simp only [prevM, Fin.val_succ, Nat.add_one_ne_zero, ite_false, sub_self]
      rw [show msq (0 : KM k) = 0 from CFC.sqrt_zero, Matrix.mul_zero]
  rw [Finset.sum_eq_zero fun i _ => this i, add_zero]
  simp [prevM]

lemma continuous_hc' : Continuous (hc (n := n) (p := p) (k := k)) := by
  unfold hc Xof
  exact continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

lemma continuous_gc' : Continuous (gc (n := n) (p := p) (k := k)) := by
  unfold gc Xof
  exact continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

/-- The auxiliary min–max value on the nets, for one realisation of `(g, h)`. -/
def Vaux (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (A B : KM k)
    (z : Noise n p k → ℝ) : ℝ :=
  ⨅ j, ⨆ i, (frob (NL i) (hc z * msq B) + f (NL i) (NR j) + √((n : ℝ) / p) * trace ((gc z * msq A)ᵀ * NR j))

lemma measurable_Vaux (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (A B : KM k) :
    Measurable (Vaux NL NR f A B) := by
  refine Measurable.iInf fun j => Measurable.iSup fun i => ?_
  have h1 : Continuous fun z : Noise n p k → ℝ => frob (NL i) (hc z * msq B) := by
    unfold Static.frob
    exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun c _ => continuous_const.mul
      ((continuous_apply c).comp ((continuous_apply u).comp (continuous_hc'.matrix_mul continuous_const)))
  have h2 : Continuous fun z : Noise n p k → ℝ => trace ((gc z * msq A)ᵀ * NR j) :=
    ((continuous_gc'.matrix_mul continuous_const).matrix_transpose.matrix_mul continuous_const).matrix_trace
  exact ((h1.add continuous_const).add (continuous_const.mul h2)).measurable

variable {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {f : Mat n k → Mat p k → ℝ}

/-- The outer energies at the auxiliary endpoint. -/
def xAux (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (A B : KM k)
    (z : Noise n p k → ℝ) (j : Fin b) : ℝ :=
  PhiB NL f β (NR j) (hc z * msq B) + √((n : ℝ) / p) * trace ((gc z * msq A)ᵀ * NR j)

lemma lfE_const (hb : 0 < b) (lam β : ℝ) (A B : KM k) (ω : Branch (Noise n p k → ℝ) r) :
    lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω =
      log ((b : ℝ)⁻¹ * ∑ j, exp (-lam * xAux NL NR f β A B (ω 0) j)) := by
  unfold lfE
  rw [integral_unifNet hb]
  refine congrArg Real.log (congrArg (fun t => (b : ℝ)⁻¹ * t) (Finset.sum_congr rfl fun j _ =>
    congrArg Real.exp ?_))
  show -lam * (PhiB NL (fNet NR f) β (NR j) (Yst (1, fun _ => A, fun _ => B) ω (NR j)) +
    √((n : ℝ) / p) * trace ((gF (fun _ => A) ω)ᵀ * NR j)) = _
  rw [PhiB_fNet f β (⟨j, rfl⟩ : NR j ∈ Set.range NR), gF_const, Yst, hF_const]
  simp [xAux]

lemma xAux_close (ha : 0 < a) (hb : 0 < b) {β : ℝ} (hβ : 0 < β) (A B : KM k) (z : Noise n p k → ℝ) :
    |(⨅ j, xAux NL NR f β A B z j) - Vaux NL NR f A B z| ≤ β⁻¹ * log a := by
  refine abs_ciInf_sub_le hb _ _ fun j => ?_
  have hB := PhiB_bounds ha NL f hβ (NR j) (hc z * msq B)
  have e := ciSup_add_const' ha (fun i => frob (NL i) (hc z * msq B) + f (NL i) (NR j))
    (√((n : ℝ) / p) * trace ((gc z * msq A)ᵀ * NR j))
  simp only [xAux]
  rw [e, abs_le]
  constructor <;> linarith [hB.1, hB.2]

/-- The endpoint `𝖳` at constant tuples is the soft version of the auxiliary value. -/
lemma T_const_bounds (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {QL QR : KM k} (hQL : QL.PosSemidef) (hQR : QR.PosSemidef)
    (hNL : ∀ i, OnShell (n : ℝ) QL (NL i)) (hNR : ∀ j, OnShell (p : ℝ) QR (NR j)) (A B : KM k) :
    |(sysN lam β NL NR f).T r (fun _ => A) (fun _ => B) - (∫ z, Vaux NL NR f A B z ∂gam n p k) / n| ≤
      (log b / lam + log a / β) / n := by
  have h := sysN_good (f := f) hn hp ha hb hlam hβ hQL hQR hNL hNR
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := expMom_mkL n p k
  have := hP.prob
  haveI := brLaw_prob (r := r) hP
  have hL := lfE_const (NL := NL) (NR := NR) (f := f) (r := r) hb lam β A B
  have hpt : ∀ ω : Branch (Noise n p k → ℝ) r,
      |lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω + lam * Vaux NL NR f A B (ω 0)| ≤
        log b + lam * (β⁻¹ * log a) := fun ω => by
    rw [hL]
    obtain ⟨l1, l2⟩ := log_mean_exp_bounds hb hlam (xAux NL NR f β A B (ω 0))
    have := xAux_close (NL := NL) (NR := NR) (f := f) ha hb hβ A B (ω 0)
    rw [abs_le] at this ⊢
    constructor <;> nlinarith [this.1, this.2]
  have hroot : ∀ ω ω' : Branch (Noise n p k → ℝ) r, ω 0 = ω' 0 →
      lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω =
        lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω' :=
    fun ω ω' h0 => by rw [hL, hL, h0]
  have hT : (sysN lam β NL NR f).T r (fun _ => A) (fun _ => B) = -(lam * n)⁻¹ *
      ∫ ω, lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω ∂brLaw (mkL n p k) r := by
    show -(lam * n)⁻¹ * casc (r := r) (mkL n p k) _ = _
    congr 1
    unfold casc
    exact integral_congr_ae (Eventually.of_forall fun ω => xrec_root hP.prob hroot r le_rfl ω)
  obtain ⟨K, hK, hLip⟩ := h.lfE_lip (r := r) (s := (1, fun _ => A, fun _ => B)) ⟨zero_le_one, le_rfl⟩
  have hI1 : Integrable (lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)))
      (brLaw (mkL n p k) r) := hLip.integrable hP
  have hev : MeasurePreserving (Function.eval (0 : Fin (r + 1))) (brLaw (mkL n p k) r) (gam n p k) :=
    measurePreserving_eval (fun l : Fin (r + 1) => mkL n p k l) 0
  have hVm := measurable_Vaux NL NR f A B
  have hI2 : Integrable (fun ω : Branch (Noise n p k → ℝ) r => lam * Vaux NL NR f A B (ω 0))
      (brLaw (mkL n p k) r) := by
    refine (hI1.norm.add (integrable_const (log b + lam * (β⁻¹ * log a)))).mono'
      ((hVm.comp (measurable_pi_apply 0)).const_mul lam).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h1 := hpt ω
    have h2 := abs_sub_abs_le_abs_sub (lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω +
      lam * Vaux NL NR f A B (ω 0)) (lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω)
    rw [add_sub_cancel_left] at h2
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h3 := abs_add_le (lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω +
      lam * Vaux NL NR f A B (ω 0)) (-lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω)
    rw [abs_neg, add_neg_cancel_comm] at h3
    linarith
  have hV : ∫ ω, lam * Vaux NL NR f A B (ω 0) ∂brLaw (mkL n p k) r = lam * ∫ z, Vaux NL NR f A B z ∂gam n p k := by
    rw [integral_const_mul, ← hev.map_eq, integral_map hev.measurable.aemeasurable hVm.aestronglyMeasurable]
  set I1 := ∫ ω, lfE (unifNet NR) ((sysN lam β NL NR f).H (1, fun _ => A, fun _ => B)) ω ∂brLaw (mkL n p k) r
  set I2 := ∫ z, Vaux NL NR f A B z ∂gam n p k
  have hdiff : |I1 + lam * I2| ≤ log b + lam * (β⁻¹ * log a) := by
    rw [← hV, ← integral_add hI1 hI2]
    refine (abs_integral_le_integral_abs).trans ?_
    have := integral_mono (hI1.add hI2).abs (integrable_const (log b + lam * (β⁻¹ * log a))) fun ω => hpt ω
    simpa using this
  rw [hT]
  have e : -(lam * n)⁻¹ * I1 - I2 / n = -(lam * n)⁻¹ * (I1 + lam * I2) := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_inv, abs_of_pos (mul_pos hlam hnr)]
  calc (lam * n)⁻¹ * |I1 + lam * I2| ≤ (lam * n)⁻¹ * (log b + lam * (β⁻¹ * log a)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 (mul_pos hlam hnr).le)
    _ = (log b / lam + log a / β) / n := by field_simp

end V0end

/-! ### Identifying the auxiliary value -/

section V0id

lemma frob_mul_symm {m l : ℕ} (X L : Mat m l) {M : KM l} (hM : Mᵀ = M) : frob X (L * M) = frob L (X * M) := by
  rw [frob_eq_trace, frob_eq_trace, ← trace_transpose (Xᵀ * (L * M))]
  simp only [transpose_mul, transpose_transpose, hM]
  rw [Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma sum_Xof_eq_frob {m l : ℕ} (x : Fin m × Fin l → ℝ) (M : Mat m l) :
    ∑ e : Fin m × Fin l, x e * M e.1 e.2 = frob (Xof x) M := by
  rw [frob_eq_sum_prod]; rfl

lemma Hc_zero_eq (f : Mat n k → Mat p k → ℝ) (A B : KM k) (ω : Noise n p k → ℝ) (L : Mat n k) (R : Mat p k) :
    Hc (msq A) (msq B) f 0 ω L R = frob L (hc ω * msq B) + f L R + √((n : ℝ) / p) * trace ((gc ω * msq A)ᵀ * R) := by
  simp only [Hc, PsiC, PsiQ, Real.sqrt_zero, zero_mul, zero_add, sub_zero, Real.sqrt_one, one_mul]
  rw [sum_Xof_eq_frob (fun e => ω (Sum.inr (Sum.inl e))), sum_Xof_eq_frob (fun e => ω (Sum.inr (Sum.inr e))),
    frob_mul_symm _ _ (msq_transpose A), frob_mul_symm _ _ (msq_transpose B), ← frob_eq_trace, frob_comm R]
  show √((n : ℝ) / p) * frob (gc ω * msq A) R + frob L (hc ω * msq B) + f L R = _
  ring

lemma integral_Vaux (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (A B : KM k) :
    ∫ z, Vaux NL NR f A B z ∂gam n p k = EVc (msq A) (msq B) (Set.range NL) (Set.range NR) f 0 := by
  unfold EVc
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show Vaux NL NR f A B z = mmSet (Set.range NL) (Set.range NR) (Hc (msq A) (msq B) f 0 z)
  rw [mmSet_range]
  simp only [Vaux, Hc_zero_eq]

lemma EVc_nets_factor (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) {A QR Ah Bh : KM k}
    (hA : A.PosSemidef) (hQR : QR.PosSemidef) (hAh : Ah * Ahᵀ = A) (hBh : Bh * Bhᵀ = QR)
    (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) :
    EVc (msq A) (msq QR) (Set.range NL) (Set.range NR) f 0 = EVc Ah Bh (Set.range NL) (Set.range NR) f 0 := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  have h1 := (EVc_range_eq hn hp (At := msq A) (Bh := msq QR) (by rw [msq_transpose, msq_mul_self hQR]) NL NR f).2
  have h2 := (EVc_range_eq hn hp (At := Ah) hBh NL NR f).2
  rw [h1, h2, msq_transpose, msq_mul_self hA, hAh]

end V0id

/-! ### Assembly of `thm:sympath_nosync` -/

section Assembly

variable {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {f : Mat n k → Mat p k → ℝ}

lemma pairB_sysN_sysO (hb : 0 < b) (lam β : ℝ) (s : State k) (G : KM k → KM k → ℝ) :
    pairB (r := r) (mkL n p k) (unifNet NR) ((sysN lam β NL NR f).H s)
        (fun _ x y => G ((sysN lam β NL NR f).ovLL s x y) (ovRR x y)) =
      pairB (r := r) (mkL n p k) (unifNet NR) ((sysO lam β NL NR f).H s)
        (fun _ x y => G ((sysO lam β NL NR f).ovLL s x y) (ovRR x y)) := by
  have hT : ∀ᵐ R ∂unifNet NR, R ∈ Set.range NR := by
    rw [ae_iff]; simpa only [Set.compl_def] using unifNet_compl NR
  refine congrArg (fun z => dl r * z) (Finset.sum_congr rfl fun l _ => ?_)
  exact lev_congr (P := mkL n p k) (sysN_H_ae hb lam β s) hT
    (F := fun x y : Rep n p k r => G ((sysN lam β NL NR f).ovLL s x y) (ovRR x y))
    (F' := fun x y : Rep n p k r => G ((sysO lam β NL NR f).ovLL s x y) (ovRR x y))
    (fun x y hx hy => by simp only [sysN_ovLL lam β s hx hy]) l

lemma FF_sysN (hb : 0 < b) (lam β : ℝ) : (sysN lam β NL NR f).FF = (sysO lam β NL NR f).FF := by
  have e : ∀ ω : Noise n p k → ℝ, (∫ R, exp (-lam * PhiB NL (fNet NR f) β R (Xc ω * R)) ∂unifNet NR) =
      ∫ R, exp (-lam * PhiB NL f β R (Xc ω * R)) ∂unifNet NR := fun ω => by
    rw [integral_unifNet hb, integral_unifNet hb]
    refine congrArg (fun z => (b : ℝ)⁻¹ * z) (Finset.sum_congr rfl fun j _ => ?_)
    rw [PhiB_fNet f β (⟨j, rfl⟩ : NR j ∈ Set.range NR)]
  unfold Sys.FF
  exact congrArg (fun z => -(lam * n)⁻¹ * z) (integral_congr_ae (Eventually.of_forall fun ω =>
    congrArg Real.log (e ω)))

lemma integrable_Zc (hn : 0 < n) (hp : 0 < p) (L : Mat n k) (R : Mat p k) : Integrable (Zc L R) (gam n p k) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : frob L L ≤ n * (frob L L / n) := le_of_eq (by field_simp)
  have h2 : frob R R ≤ p * (frob R R / p) := le_of_eq (by field_simp)
  exact (conc_pack (F := Zc L R) (by positivity : (0 : ℝ) ≤ (√(n : ℝ) * √(frob L L / n)) * √(frob R R / p))
    fun x y => Zc_lip hp h1 h2 x y).1

lemma integrable_PhiB_Xc (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ)
    {β : ℝ} (hβ : 0 < β) (R : Mat p k) : Integrable (fun ω => PhiB NL f β R (Xc ω * R)) (gam n p k) := by
  haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hZ : ∀ i, Integrable (fun ω => |Zc (NL i) R ω| + |f (NL i) R|) (gam n p k) := fun i =>
    (integrable_Zc hn hp _ _).abs.add (integrable_const _)
  refine ((integrable_finsetSum Finset.univ fun i _ => hZ i).add (integrable_const (β⁻¹ * log a))).mono'
    ((PhiB_contDiff NL f β R).continuous.comp (continuous_Xc.matrix_mul continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨h1, h2⟩ := PhiB_bounds ha NL f hβ R (Xc ω * R)
  set h : Fin a → ℝ := fun i => frob (NL i) (Xc ω * R) + f (NL i) R with hh
  set T := ∑ j, (|Zc (NL j) R ω| + |f (NL j) R|)
  have hz : ∀ i, |h i| ≤ |Zc (NL i) R ω| + |f (NL i) R| := fun i => by
    simp only [h]; rw [Zc_eq, ← frob_eq_trace]; exact abs_add_le _ _
  have hS : ∀ i, |h i| ≤ T := fun i =>
    (hz i).trans (Finset.single_le_sum (f := fun j => |Zc (NL j) R ω| + |f (NL j) R|) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  have hbdd : BddAbove (Set.range h) := (Set.finite_range h).bddAbove
  have hup : (⨆ i, h i) ≤ T := ciSup_le fun i => (le_abs_self _).trans (hS i)
  have hlo : -T ≤ ⨆ i, h i := (neg_le_of_abs_le (hS ⟨0, ha⟩)).trans (le_ciSup hbdd _)
  have hla : 0 ≤ β⁻¹ * log a := mul_nonneg (inv_nonneg.2 hβ.le) (Real.log_nonneg (by exact_mod_cast ha))
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  constructor <;> linarith

lemma finOuter_sysO (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) {β : ℝ} (hβ : 0 < β) :
    FinOuter (Set.range NR) (unifNet NR) (PhiB NL f β) (log b / n) where
  hn := hn
  fin := Set.finite_range NR
  ne := ⟨NR ⟨0, hb⟩, ⟨0, hb⟩, rfl⟩
  prob := unifNet_prob hb NR
  supp := unifNet_compl NR
  mass := by
    rintro _ ⟨j, rfl⟩
    have hnr : (n : ℝ) ≠ 0 := by have : (0 : ℝ) < n := by exact_mod_cast hn
                                 exact this.ne'
    rw [show -(log b / n) * n = -log b by field_simp, Real.exp_neg, Real.exp_log (by exact_mod_cast hb)]
    exact unifNet_singleton_ge hb NR j
  int := by rintro _ ⟨j, rfl⟩; exact integrable_PhiB_Xc hn hp ha NL f hβ (NR j)

lemma FF_V1 (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    0 ≤ (sysO lam β NL NR f).FF - (∫ ω, sInf (Set.range fun i => PhiB NL f β (NR i) (Xc ω * NR i)) ∂gam n p k) / n ∧
      (sysO lam β NL NR f).FF - (∫ ω, sInf (Set.range fun i => PhiB NL f β (NR i) (Xc ω * NR i)) ∂gam n p k) / n ≤
        log b / n / lam := by
  have h := (lem_exchange (finOuter_sysO (NL := NL) (NR := NR) (f := f) hn hp ha hb hβ)).1 lam hlam
  have e : ∀ ω, groundV (Set.range NR) (PhiB NL f β) ω =
      sInf (Set.range fun i => PhiB NL f β (NR i) (Xc ω * NR i)) := fun ω => by
    rw [groundV, ← Set.range_comp]; rfl
  simp only [e] at h
  exact h

variable {Λ : ℝ → KM k} {QL QR : KM k} {lam β ε : ℝ}

lemma path_identity (h : (sysN lam β NL NR f).Good QL QR (Set.range NR)) (hr : 1 ≤ r) (hΛ : PathLam Λ)
    (hε : 0 ≤ ε) :
    (sysN lam β NL NR f).F r (0, eRet r ε, 0) =
      (sysN lam β NL NR f).T r (eRet r ε + fun _ => Apath Λ 0) (fun _ => QR) +
        lam / 2 * ∫ t in (0 : ℝ)..1, pairB (r := r) (mkL n p k) (unifNet NR)
          ((sysN lam β NL NR f).H (trSt r Λ QR ε t)) fun _ x y =>
            frob ((sysN lam β NL NR f).ovLL (trSt r Λ QR ε t) x y - Λ (1 - t)) (ovRR x y - QR) := by
  have := lem_sumrule_a h hr (lipPath_trA hΛ hε) (lipPath_trB h.hQR) (fun t _ => trB_r QR t)
  rw [trA_zero, trB_zero, trA_one, trB_one] at this
  simp only [Bfun_tr, intervalIntegral.integral_zero, add_zero] at this
  rw [this]
  rfl

lemma frob_eRet_le (hε : 0 ≤ ε) (hQR : QR.PosSemidef) : frob (eRet (k := k) r ε r) QR ≤ 2 * ε * trace QR := by
  have hr : (r : ℝ) * dl r ≤ 1 := by
    unfold dl; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have htr : 0 ≤ trace QR := hQR.trace_nonneg
  rw [eRet, frob_eq_trace, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  have : ε * (1 + r * dl r) ≤ 2 * ε := by nlinarith
  nlinarith

lemma monoT_const {A : KM k} (hA : A.PosSemidef) : MonoT r fun _ => A where
  zero := hA
  step _ _ := by simpa using Matrix.PosSemidef.zero

end Assembly

/-! ### Constants -/

section Consts

lemma sqrt_add_sq_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : √(u ^ 2 + v ^ 2) ≤ u + v :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

lemma rpow_sixth_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (-(1 / 6) : ℝ)) ^ 2 = x ^ (-(1 / 3) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `√θ_p ≤ M_θ((λ²εp)^{-1/6} + (r+1)^{-1/6})`. -/
lemma sqrt_thetaP_le {ab lam ε : ℝ} {QR : KM k} (hn : 0 < n) (hp : 0 < p) (hab : (p : ℝ) / n ≤ ab)
    (hQR : QR.PosSemidef) (hx : 0 < lam ^ 2 * ε * p) :
    √(thetaP n p r QR lam ε) ≤ √(5 * √k * (trace QR ^ (5 / 3 : ℝ) * ab ^ (1 / 3 : ℝ) + 2 ^ (1 / 3 : ℝ) * trace QR ^ 2)) *
      ((lam ^ 2 * ε * p) ^ (-(1 / 6) : ℝ) + ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set τ := trace QR with hτdef
  have hτ : 0 ≤ τ := hQR.trace_nonneg
  set x := lam ^ 2 * ε * p
  have hab0 : 0 ≤ ab := (div_nonneg hpr.le hnr.le).trans hab
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set M := 5 * √(k : ℝ) * (τ ^ (5 / 3 : ℝ) * ab ^ (1 / 3 : ℝ) + 2 ^ (1 / 3 : ℝ) * τ ^ 2)
  have hM : 0 ≤ M := by positivity
  set u := x ^ (-(1 / 6) : ℝ)
  set v := ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hθ : thetaP n p r QR lam ε ≤ M * (u ^ 2 + v ^ 2) := by
    rw [rpow_sixth_sq hx.le, rpow_sixth_sq hr1.le]
    rcases hτ.eq_or_lt with h0 | hτp
    · simp only [thetaP, ← hτdef, ← h0]; norm_num
      exact mul_nonneg hM (by positivity)
    have h1 : (lam ^ 2 * ((n : ℝ) / p) * ε * p * τ) ^ (-(1 / 3) : ℝ) =
        x ^ (-(1 / 3) : ℝ) * ((n : ℝ) / p) ^ (-(1 / 3) : ℝ) * τ ^ (-(1 / 3) : ℝ) := by
      rw [show lam ^ 2 * ((n : ℝ) / p) * ε * p * τ = x * ((n : ℝ) / p) * τ by ring,
        Real.mul_rpow (by positivity) hτ, Real.mul_rpow hx.le (by positivity)]
    have h2 : ((n : ℝ) / p) ^ (-(1 / 3) : ℝ) ≤ ab ^ (1 / 3 : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      exact Real.rpow_le_rpow (by positivity) hab (by norm_num)
    have h3 : τ ^ 2 * τ ^ (-(1 / 3) : ℝ) = τ ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hτp]; norm_num
    have h4 : (2 * dl r) ^ (1 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) * ((r : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
      rw [dl, Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hr1.le, ← Real.rpow_neg hr1.le]
    simp only [thetaP, ← hτdef]
    rw [h1, h4]
    have hx3 : 0 ≤ x ^ (-(1 / 3) : ℝ) := by positivity
    have hr3 : 0 ≤ ((r : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by positivity
    have hτ3 : 0 ≤ τ ^ (-(1 / 3) : ℝ) := by positivity
    have hτ53 : 0 ≤ τ ^ (5 / 3 : ℝ) := by positivity
    have hab3 : 0 ≤ ab ^ (1 / 3 : ℝ) := by positivity
    have h23 : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hk : 0 ≤ 5 * √(k : ℝ) := by positivity
    have e : 5 * √(k : ℝ) * τ ^ 2 * (x ^ (-(1 / 3) : ℝ) * ((n : ℝ) / p) ^ (-(1 / 3) : ℝ) * τ ^ (-(1 / 3) : ℝ) +
        2 ^ (1 / 3 : ℝ) * ((r : ℝ) + 1) ^ (-(1 / 3) : ℝ)) =
        5 * √(k : ℝ) * ((τ ^ 2 * τ ^ (-(1 / 3) : ℝ)) * ((n : ℝ) / p) ^ (-(1 / 3) : ℝ) * x ^ (-(1 / 3) : ℝ) +
          2 ^ (1 / 3 : ℝ) * τ ^ 2 * ((r : ℝ) + 1) ^ (-(1 / 3) : ℝ)) := by ring
    rw [e, h3]
    have a1 : τ ^ (5 / 3 : ℝ) * ((n : ℝ) / p) ^ (-(1 / 3) : ℝ) * x ^ (-(1 / 3) : ℝ) ≤
        (τ ^ (5 / 3 : ℝ) * ab ^ (1 / 3 : ℝ) + 2 ^ (1 / 3 : ℝ) * τ ^ 2) * x ^ (-(1 / 3) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hx3
      have := mul_le_mul_of_nonneg_left h2 hτ53
      nlinarith [mul_nonneg h23 (sq_nonneg τ)]
    have a2 : 2 ^ (1 / 3 : ℝ) * τ ^ 2 * ((r : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤
        (τ ^ (5 / 3 : ℝ) * ab ^ (1 / 3 : ℝ) + 2 ^ (1 / 3 : ℝ) * τ ^ 2) * ((r : ℝ) + 1) ^ (-(1 / 3) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hr3
      nlinarith [mul_nonneg hτ53 hab3]
    have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hk
    simp only [M]
    linarith
  calc √(thetaP n p r QR lam ε) ≤ √(M * (u ^ 2 + v ^ 2)) := Real.sqrt_le_sqrt hθ
    _ = √M * √(u ^ 2 + v ^ 2) := Real.sqrt_mul hM _
    _ ≤ √M * (u + v) := mul_le_mul_of_nonneg_left (sqrt_add_sq_le hu hv) (Real.sqrt_nonneg _)

lemma frob_Ah0_le' {lam0 : ℝ} {Λ : ℝ → KM k} (hΛ : PathLam Λ)
    (hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, (lam0 • (1 : KM k) - Λ t).PosSemidef) {Ah0 : KM k} (hAh0 : Ah0 * Ah0ᵀ = Apath Λ 0) :
    frob Ah0 Ah0 ≤ k * |lam0| := by
  rw [frob_eq_trace, Matrix.trace_mul_comm, hAh0, Matrix.trace]
  calc ∑ a, Apath Λ 0 a a ≤ ∑ _a : Fin k, lam0 := Finset.sum_le_sum fun a _ => by
        simp only [Apath, Matrix.of_apply]
        have := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one (hΛ.intInt a a 0 1)
          (intervalIntegrable_const (c := lam0)) fun s hs => by
            have := (hl s hs).diag_nonneg (i := a)
            simpa [Matrix.sub_apply, Matrix.smul_apply] using this
        simpa using this
    _ ≤ ∑ _a : Fin k, |lam0| := Finset.sum_le_sum fun _ _ => le_abs_self _
    _ = k * |lam0| := by simp

end Consts

/-! ### The theorem -/

lemma sqrt_mul_le_of {m x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (h : x ≤ m * y) : √m * √x ≤ m * √y := by
  have hy : 0 ≤ m * y := hx.trans h
  rw [← Real.sqrt_mul hm]
  calc √(m * x) ≤ √(m * (m * y)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hm)
    _ = m * √y := by
      rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg m), Real.sqrt_mul_self hm]

lemma frob_of_shell {m : ℕ} {Q : KM k} {L : Mat m k} (h : OnShell (m : ℝ) Q L) : frob L L = m * trace Q := by
  rw [frob_eq_trace, h, trace_smul, smul_eq_mul]

lemma frob_hat {B Q : KM k} (h : B * Bᵀ = Q) : frob B B = trace Q := by
  rw [frob_eq_trace, Matrix.trace_mul_comm, h]

lemma En_le {n p : ℕ} {ab lam0 : ℝ} {QL QR Ah0 Bh : KM k} {Λ : ℝ → KM k} (hnr : (0 : ℝ) < n)
    (hpab : (p : ℝ) ≤ n * |ab|) (hΛ : PathLam Λ)
    (hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, (lam0 • (1 : KM k) - Λ t).PosSemidef) (hAh0 : Ah0 * Ah0ᵀ = Apath Λ 0)
    (hBh : Bh * Bhᵀ = QR) :
    √(n : ℝ) * (√((32 * GaussianComparison.Gauss.gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
      √(p * k + 1) * √(frob Ah0 Ah0) + √(n * k + 1) * √(frob Bh Bh)) ≤
      n * (√((32 * GaussianComparison.Gauss.gm 1 + 1) * (1 + |ab|)) * (√(trace QR) + √(trace QL)) +
        √(|ab| * k + 1) * √(k * |lam0|) + √((k : ℝ) + 1) * √(trace QR)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn1 : (0 : ℝ) ≤ n := hnr.le
  have hgm := GaussianComparison.Gauss.gm_nonneg 1
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hn1' : (1 : ℝ) ≤ n := by
    have : (0 : ℕ) < n := by exact_mod_cast hnr
    exact_mod_cast this
  have e1 : √(n : ℝ) * √((32 * GaussianComparison.Gauss.gm 1 + 1) * (n + p)) ≤
      n * √((32 * GaussianComparison.Gauss.gm 1 + 1) * (1 + |ab|)) :=
    sqrt_mul_le_of hn1 (by positivity) (by nlinarith)
  have e2 : √(n : ℝ) * √(p * k + 1) ≤ n * √(|ab| * k + 1) :=
    sqrt_mul_le_of hn1 (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hpab hk0])
  have e3 : √(n : ℝ) * √(n * k + 1) ≤ n * √((k : ℝ) + 1) :=
    sqrt_mul_le_of hn1 (by positivity) (by nlinarith)
  have e4 : √(frob Ah0 Ah0) ≤ √(k * |lam0|) := Real.sqrt_le_sqrt (frob_Ah0_le' hΛ hl hAh0)
  rw [frob_hat hBh]
  have hs1 : 0 ≤ √(trace QR) + √(trace QL) := by positivity
  have f1 := mul_le_mul_of_nonneg_right e1 hs1
  have f2a := mul_le_mul_of_nonneg_right e2 (Real.sqrt_nonneg (frob Ah0 Ah0))
  have f2b := mul_le_mul_of_nonneg_left e4 (mul_nonneg hn1 (Real.sqrt_nonneg (|ab| * k + 1)))
  have f3 := mul_le_mul_of_nonneg_right e3 (Real.sqrt_nonneg (trace QR))
  have e : √(n : ℝ) * (√((32 * GaussianComparison.Gauss.gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
      √(p * k + 1) * √(frob Ah0 Ah0) + √(n * k + 1) * √(trace QR)) =
      √(n : ℝ) * √((32 * GaussianComparison.Gauss.gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
      √(n : ℝ) * √(p * k + 1) * √(frob Ah0 Ah0) + √(n : ℝ) * √(n * k + 1) * √(trace QR) := by ring
  rw [e]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **`thm:sympath_nosync`** (transport identity, `eq:sympath_nosync`). For `Λ : [0,1] → 𝕊_k` measurable with
`‖Λ‖_op ≤ λ₀` and `A(t) = ∫_t^1 Λ ⪰ 0`, the difference `(E V₁ − E V₀^{A(0)})/n` is
`(λ/2) ∫₀¹ E⟨⟨sym Γ_L¹² − Λ(1−t), sym Γ_R¹² − Q_R⟩_F⟩_t dt` up to an explicit error. No synchronization is used. -/
theorem thm_sympath_nosync {k : ℕ} (ab lam0 : ℝ) (QL QR : KM k) : ∃ C > 0, ∀ (n p : ℕ) (SL : Set (Mat n k))
    (SR : Set (Mat p k)) (ϖ : ℝ → ℝ) (f : Mat n k → Mat p k → ℝ), ShellSets n p QL QR SL SR ϖ f →
    (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab →
    ∀ (Λ : ℝ → KM k), PathLam Λ →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (lam0 • (1 : KM k) - Λ t).PosSemidef ∧ (lam0 • (1 : KM k) + Λ t).PosSemidef) →
    ∀ (Ah0 Bh : KM k), Ah0 * Ah0ᵀ = Apath Λ 0 → Bh * Bhᵀ = QR →
    ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ β ≥ (1 : ℝ), ∀ lam ≥ (1 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ r ≥ 1,
    ∀ (a b : ℕ) (NL : Fin a → Mat n k) (NR : Fin b → Mat p k), MinNet n SL NL η → MinNet p SR NR η →
      |(EV1 SL SR f - EVc Ah0 Bh SL SR f 0) / n -
        lam / 2 * ∫ t in (0 : ℝ)..1, pairB (r := r) (mkL n p k) (unifNet NR)
          ((Sys.mk lam (unifNet NR) (PhiB NL f β)).H (trSt r Λ QR ε t)) fun _ x y =>
            frob (symPart ((Sys.mk lam (unifNet NR) (PhiB NL f β)).ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t))
              (symPart (ovRR x y) - QR)| ≤
        C * (η + ϖ η + (1 / β + 1 / lam) * log (C / η) + lam * ε +
          lam * ((lam ^ 2 * ε * p) ^ (-(1 / 6) : ℝ) + ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))) := by
  obtain ⟨C1, hC1, hsh⟩ := lem_compact_shells_a k ab (trace QL) (trace QR)
  set τL := trace QL with hτL
  set τR := trace QR with hτR
  set Mθ := √(5 * √(k : ℝ) * (τR ^ (5 / 3 : ℝ) * |ab| ^ (1 / 3 : ℝ) + 2 ^ (1 / 3 : ℝ) * τR ^ 2)) with hMθ
  set c₀ : ℝ := 32 * GaussianComparison.Gauss.gm 1 + 1 with hc₀
  set Es : ℝ := √(c₀ * (1 + |ab|)) * (√τR + √τL) + √(|ab| * k + 1) * √(k * |lam0|) + √((k : ℝ) + 1) * √τR
    with hEs
  set C : ℝ := C1 + 2 * |ab| * k + k + 2 * |τR| + Es + |τL| * Mθ + 2 * √|τR| + 2 * √|τL| + 3 with hCdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hMθ0 : 0 ≤ Mθ := Real.sqrt_nonneg _
  have hEs0 : 0 ≤ Es := by positivity
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, ?_⟩
  intro n p SL SR ϖ f hS hnp hpn Λ hΛ hl Ah0 Bh hAh0 hBh η hη β hβ lam hlam ε hε r hr a b NL NR hNL hNR
  -- basic facts
  have hn := hS.hn
  have hp := hS.hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQL := hS.hQL
  have hQR := hS.hQR
  have hτL0 : 0 ≤ τL := hQL.trace_nonneg
  have hτR0 : 0 ≤ τR := hQR.trace_nonneg
  have hab : (p : ℝ) / n ≤ |ab| := hpn.trans (le_abs_self _)
  have hpab : (p : ℝ) ≤ n * |ab| := by rwa [div_le_iff₀ hnr, mul_comm] at hab
  have hη0 := hη.1
  have hϖ0 : 0 ≤ ϖ η := hS.modu.nonneg η
  have hlam0 : 0 < lam := by linarith
  have hβ0 : 0 < β := by linarith
  have hε0 := hε.1
  have ha : 0 < a := (hNL.1.2 _ hS.neL.some_mem).choose.pos
  have hb : 0 < b := (hNR.1.2 _ hS.neR.some_mem).choose.pos
  have hNLs : ∀ i, OnShell (n : ℝ) QL (NL i) := fun i => hS.shL _ (hNL.1.1 i)
  have hNRs : ∀ j, OnShell (p : ℝ) QR (NR j) := fun j => hS.shR _ (hNR.1.1 j)
  have hB : BallSets n p k τL τR SL SR ϖ f :=
    ⟨hn, hp, hS.cptL, hS.cptR, hS.neL, hS.neR, fun L hL => (frob_of_shell (hS.shL L hL)).le,
      fun R hR => (frob_of_shell (hS.shR R hR)).le, hS.modu, hS.cont⟩
  obtain ⟨hlogb, hloga, hrest⟩ := hsh n p SL SR ϖ f hB hnp hpn η hη a b NL NR hNL hNR
  have hV1 := (hrest β hβ0).2.2
  -- the constant
  have hsR : √τR = √|τR| := by rw [abs_of_nonneg hτR0]
  have hsL : √τL = √|τL| := by rw [abs_of_nonneg hτL0]
  have hT1 : 0 ≤ 2 * |ab| * k := by positivity
  have hT2 : 0 ≤ |τL| * Mθ := by positivity
  have hT3 : 0 ≤ √|τR| := Real.sqrt_nonneg _
  have hT4 : 0 ≤ √|τL| := Real.sqrt_nonneg _
  have hT5 : 0 ≤ |τR| := abs_nonneg _
  have hC_R : 1 + 2 * √τR ≤ C := by rw [hsR, hCdef]; linarith
  have hC_L : 1 + 2 * √τL ≤ C := by rw [hsL, hCdef]; linarith
  have hC_C1 : C1 ≤ C := by rw [hCdef]; linarith
  have hC_1 : 1 ≤ C := by rw [hCdef]; linarith
  -- the logarithms
  set Lη := log (C / η) with hLη
  have hCη : 1 ≤ C / η := by rw [le_div_iff₀ hη0]; linarith [hη.2]
  have hLη0 : 0 ≤ Lη := Real.log_nonneg hCη
  have hlogR : log (1 + 2 * √τR / η) ≤ Lη := by
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hη0, add_mul, div_mul_cancel₀ _ hη0.ne']
    nlinarith [hη.2, Real.sqrt_nonneg τR]
  have hlogL : log (1 + 2 * √τL / η) ≤ Lη := by
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hη0, add_mul, div_mul_cancel₀ _ hη0.ne']
    nlinarith [hη.2, Real.sqrt_nonneg τL]
  have hlogC1 : log (C1 / η) ≤ Lη :=
    Real.log_le_log (div_pos hC1 hη0) (div_le_div_of_nonneg_right hC_C1 hη0.le)
  have hlb : log b / n ≤ |ab| * k * Lη := by
    rw [div_le_iff₀ hnr]
    have h1 : log b ≤ p * k * Lη := hlogb.trans (mul_le_mul_of_nonneg_left hlogR (by positivity))
    have h2 : (p : ℝ) * k * Lη ≤ n * |ab| * k * Lη := by
      have := mul_le_mul_of_nonneg_right hpab (mul_nonneg hk0 hLη0)
      linarith
    linarith
  have hla : log a / n ≤ k * Lη := by
    rw [div_le_iff₀ hnr]
    have := hloga.trans (mul_le_mul_of_nonneg_left hlogL (by positivity))
    linarith
  -- the system
  have h := sysN_good (f := f) hn hp ha hb hlam0 hβ0 hQL hQR hNLs hNRs
  have hA0 : (Apath Λ 0).PosSemidef := hΛ.psd 0 ⟨le_rfl, zero_le_one⟩
  have hQRs : QRᵀ = QR := hQR.isHermitian.eq
  -- (1) `E V₁` against the soft minimum
  obtain ⟨hFF1, hFF2⟩ := FF_V1 (NL := NL) (NR := NR) (f := f) hn hp ha hb hlam0 hβ0
  have hFFeq := FF_sysN (NL := NL) (NR := NR) (f := f) hb lam β
  -- (2) the endpoints of the path
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := lem_sumrule_b h hr (a := fun _ => Apath Λ 0) (b := fun _ => QR) (e := eRet r ε)
    (monoT_const hA0) (monoT_const hQR) (monoT_eRet hε0.le)
  have hfe := frob_eRet_le (r := r) hε0.le hQR
  have hpath := path_identity (f := f) h hr hΛ hε0.le
  rw [add_comm (eRet r ε)] at hpath
  -- (3) the auxiliary endpoint
  have hTc := T_const_bounds (r := r) (NL := NL) (NR := NR) (f := f) hn hp ha hb hlam0 hβ0 hQL hQR hNLs hNRs
    (Apath Λ 0) QR
  rw [integral_Vaux, EVc_nets_factor hn hp ha hb hA0 hQR hAh0 hBh] at hTc
  -- (4) nets of the index sets
  classical
  set FL : Finset (Mat n k) := Finset.univ.image NL
  set FR : Finset (Mat p k) := Finset.univ.image NR
  have hFL : (FL : Set (Mat n k)) = Set.range NL := coe_image_univ NL
  have hFR : (FR : Set (Mat p k)) = Set.range NR := coe_image_univ NR
  have hFLs : ↑FL ⊆ SL := by rw [hFL]; rintro _ ⟨i, rfl⟩; exact hNL.1.1 i
  have hFRs : ↑FR ⊆ SR := by rw [hFR]; rintro _ ⟨i, rfl⟩; exact hNR.1.1 i
  have hFL0 : (FL : Set (Mat n k)).Nonempty := by rw [hFL]; exact ⟨NL ⟨0, ha⟩, ⟨0, ha⟩, rfl⟩
  have hFR0 : (FR : Set (Mat p k)).Nonempty := by rw [hFR]; exact ⟨NR ⟨0, hb⟩, ⟨0, hb⟩, rfl⟩
  have hFLc : ∀ L ∈ SL, ∃ L' ∈ FL, √(frob (L - L') (L - L')) / √(n : ℝ) ≤ η := fun L hL' => by
    obtain ⟨i, hi⟩ := hNL.1.2 L hL'
    exact ⟨NL i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  have hFRc : ∀ R ∈ SR, ∃ R' ∈ FR, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ η := fun R hR' => by
    obtain ⟨i, hi⟩ := hNR.1.2 R hR'
    exact ⟨NR i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  have hBf := f_bdd_net hS.modu.mono hS.cont hFLs hFRs hFLc hFRc
  have hnet := EVc_net_le (Ah := Ah0) (Bh := Bh) hn hp hS.shL hS.shR hS.neL hS.neR hBf hS.modu.mono hS.cont
    hFLs hFRs hFL0 hFR0 hFLc hFRc hη0.le (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [hFL, hFR] at hnet
  have hEn := En_le (n := n) (p := p) (QL := QL) hnr hpab hΛ (fun t ht => (hl t ht).1) hAh0 hBh
  -- (5) the kernel: integrability and the skew part
  have hxpos : 0 < lam ^ 2 * ε * p := by positivity
  have hθ := sqrt_thetaP_le (r := r) (ab := |ab|) (lam := lam) (ε := ε) hn hp hab hQR hxpos
  set u := (lam ^ 2 * ε * p) ^ (-(1 / 6) : ℝ) with hu
  set v := ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  set full : ℝ → ℝ := fun t => pairB (r := r) (mkL n p k) (unifNet NR) ((sysN lam β NL NR f).H (trSt r Λ QR ε t))
    fun _ x y => frob ((sysN lam β NL NR f).ovLL (trSt r Λ QR ε t) x y - Λ (1 - t)) (ovRR x y - QR) with hfull
  set symN : ℝ → ℝ := fun t => pairB (r := r) (mkL n p k) (unifNet NR) ((sysN lam β NL NR f).H (trSt r Λ QR ε t))
    fun _ x y => frob (symPart ((sysN lam β NL NR f).ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t))
      (symPart (ovRR x y) - QR) with hsymN
  have hfullI : IntervalIntegrable full volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact lem_sumrule_a_int h hr (lipPath_trA hΛ hε0.le) (lipPath_trB hQR) (fun t _ => trB_r (r := r) QR t)
  have hsymI : IntervalIntegrable symN volume 0 1 := sym_integrable h hr hΛ hε0.le
  have hdev : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖full t - symN t‖ ≤ τL * (Mθ * (u + v)) := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hΛs : (Λ (1 - t))ᵀ = Λ (1 - t) := hΛ.symm (1 - t)
    have := pairB_sym_dev (r := r) h hε (s := trSt r Λ QR ε t) ⟨ht.1.le, ht.2⟩
      (fun l _ => by
        show (trA r Λ ε t (l + 1) - trA r Λ ε t l - (ε * dl r) • (1 : KM k)).PosSemidef
        rw [trA_step, sub_self]; exact PosSemidef.zero) hΛs hQRs
    rw [Real.norm_eq_abs]
    exact this.trans (mul_le_mul_of_nonneg_left hθ hτL0)
  have hJ : |(∫ t in (0 : ℝ)..1, full t) - ∫ t in (0 : ℝ)..1, symN t| ≤ τL * (Mθ * (u + v)) := by
    rw [← intervalIntegral.integral_sub hfullI hsymI, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hdev
    simpa using this
  -- (6) the kernel of the system with `f`
  have hJO : (∫ t in (0 : ℝ)..1, pairB (r := r) (mkL n p k) (unifNet NR)
          ((Sys.mk lam (unifNet NR) (PhiB NL f β)).H (trSt r Λ QR ε t)) fun _ x y =>
            frob (symPart ((Sys.mk lam (unifNet NR) (PhiB NL f β)).ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t))
              (symPart (ovRR x y) - QR)) = ∫ t in (0 : ℝ)..1, symN t :=
    intervalIntegral.integral_congr fun t _ => (pairB_sysN_sysO hb lam β (trSt r Λ QR ε t)
      (fun X Y => frob (symPart X - Λ (1 - t)) (symPart Y - QR))).symm
  rw [hJO]
  -- (7) assembly
  have hSl : (sysN lam β NL NR f).lam = lam := rfl
  rw [hSl] at hb2 hb4
  have hfe' : lam / 2 * frob (eRet r ε r) QR ≤ lam * ε * τR := by
    have := mul_le_mul_of_nonneg_left hfe (by positivity : (0 : ℝ) ≤ lam / 2)
    linarith
  set V1 := EV1 SL SR f
  set Ec := EVc Ah0 Bh SL SR f 0
  set Er := EVc Ah0 Bh (Set.range NL) (Set.range NR) f 0
  set I := ∫ ω, sInf (Set.range fun i => PhiB NL f β (NR i) (Xc ω * NR i)) ∂gam n p k
  set JF := ∫ t in (0 : ℝ)..1, full t
  set JS := ∫ t in (0 : ℝ)..1, symN t
  -- the individual errors
  have d1 : |V1 / n - I / n| ≤ C1 * η + C1 * ϖ η + C1 * (1 / β * Lη) := by
    rw [abs_sub_comm]
    refine hV1.trans ?_
    have : C1 * (1 / β * log (C1 / η)) ≤ C1 * (1 / β * Lη) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogC1 (by positivity)) hC1.le
    linarith
  have hlbl : log b / n / lam ≤ |ab| * k * (1 / lam * Lη) := by
    calc log b / n / lam = (log b / n) * (1 / lam) := by ring
      _ ≤ (|ab| * k * Lη) * (1 / lam) := mul_le_mul_of_nonneg_right hlb (by positivity)
      _ = _ := by ring
  have hlal : log a / n / β ≤ k * (1 / β * Lη) := by
    calc log a / n / β = (log a / n) * (1 / β) := by ring
      _ ≤ (k * Lη) * (1 / β) := mul_le_mul_of_nonneg_right hla (by positivity)
      _ = _ := by ring
  have d6 : |(sysN lam β NL NR f).T r (fun _ => Apath Λ 0) (fun _ => QR) - Er / n| ≤
      |ab| * k * (1 / lam * Lη) + k * (1 / β * Lη) := by
    refine hTc.trans (le_of_eq_of_le ?_ (add_le_add hlbl hlal))
    field_simp
  have d7 : |Er / n - Ec / n| ≤ η * Es + ϖ η := by
    rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
    have := mul_le_mul_of_nonneg_left hEn hη0.le
    linarith
  have d8 : |lam / 2 * (JF - JS)| ≤ lam * (τL * Mθ * (u + v)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < lam / 2)]
    have := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ lam / 2)
    have hpos : 0 ≤ lam * (τL * Mθ * (u + v)) := by positivity
    nlinarith
  -- the constant
  have g1 : (C1 + Es) * η ≤ C * η := mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) hη0.le
  have g2 : (C1 + 1) * ϖ η ≤ C * ϖ η := mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) hϖ0
  have g3 : (C1 + k) * (1 / β * Lη) ≤ C * (1 / β * Lη) :=
    mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) (by positivity)
  have g4 : (2 * |ab| * k) * (1 / lam * Lη) ≤ C * (1 / lam * Lη) :=
    mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) (by positivity)
  have g5 : (2 * τR) * (lam * ε) ≤ C * (lam * ε) :=
    mul_le_mul_of_nonneg_right (by rw [hCdef]; have := le_abs_self τR; linarith) (by positivity)
  have g6 : (τL * Mθ) * (lam * (u + v)) ≤ C * (lam * (u + v)) :=
    mul_le_mul_of_nonneg_right (by
      rw [hCdef]
      have : τL * Mθ ≤ |τL| * Mθ := mul_le_mul_of_nonneg_right (le_abs_self _) hMθ0
      linarith) (by positivity)
  have e : (V1 - Ec) / n - lam / 2 * JS = (V1 / n - I / n) + (I / n - (sysO lam β NL NR f).FF) +
      ((sysN lam β NL NR f).FF - (sysN lam β NL NR f).F r (0, eRet r ε, 0)) +
      ((sysN lam β NL NR f).T r ((fun _ => Apath Λ 0) + eRet r ε) (fun _ => QR) -
        (sysN lam β NL NR f).T r (fun _ => Apath Λ 0) (fun _ => QR)) +
      ((sysN lam β NL NR f).T r (fun _ => Apath Λ 0) (fun _ => QR) - Er / n) + (Er / n - Ec / n) +
      lam / 2 * (JF - JS) := by
    rw [hFFeq, hpath]; ring
  rw [e]
  rw [abs_le] at d1 d6 d7 d8 ⊢
  have hmain : C * (η + ϖ η + (1 / β + 1 / lam) * Lη + lam * ε + lam * (u + v)) =
      C * η + C * ϖ η + C * (1 / β * Lη) + C * (1 / lam * Lη) + C * (lam * ε) + C * (lam * (u + v)) := by ring
  rw [hmain]
  constructor <;> linarith [hFF1, hFF2, hb1, hb2, hb3, hb4, hfe', d1.1, d1.2, d6.1, d6.2, d7.1, d7.2, d8.1, d8.2,
    g1, g2, g3, g4, g5, g6, hlbl]

end GaussianComparison.Cascade
