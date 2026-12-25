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
import FrozenCGMT.Cascade.NoSync

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static FrozenCGMT.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Cascade

variable {n p k r a b : ℕ}

/-! ### The uniform measure on a net -/

lemma unifNet_apply (NR : Fin b → Mat p k) (s : Set (Mat p k)) :
    unifNet NR s = (b : ENNReal)⁻¹ * ∑ i, Measure.dirac (NR i) s := by
  simp only [unifNet, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]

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
  rw [unifNet, integral_smul_measure, integral_finset_sum_measure fun i _ => integrable_dirac enorm_lt_top]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

lemma unifNet_singleton_ge (hb : 0 < b) (NR : Fin b → Mat p k) (j : Fin b) :
    (b : ℝ)⁻¹ ≤ (unifNet NR).real {NR j} := by
  rw [measureReal_def, unifNet_apply]
  have h1 : (1 : ENNReal) ≤ ∑ i, Measure.dirac (NR i) {NR j} :=
    le_trans (by rw [Measure.dirac_apply_of_mem rfl]) (Finset.single_le_sum (f := fun i => Measure.dirac (NR i) {NR j})
      (fun _ _ => zero_le _) (Finset.mem_univ j))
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
    rw [Finset.sum_ite_eq']
    by_cases hR : R ∈ Set.range NR
    · simp [fNet, hR]
    · simp [fNet, hR]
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
  exact Finset.measurable_sum _ fun i _ => Real.measurable_exp.comp (measurable_const.mul ((hY i).add (hf i)))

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
  set M : Mat n k →L[ℝ] (Fin a × Unit → ℝ) := ContinuousLinearMap.pi fun x : Fin a × Unit => frobL (NL x.1)
  set G : (Fin a × Unit → ℝ) → ℝ := fun ζ => Fnest β 1 (ζ + c)
  obtain ⟨hG_cd, hG1, ⟨B2, hB2⟩, -⟩ := Fnest_shift_props (IL := Fin a) (IR := Unit) c hβ one_pos
  have e : PhiB NL f β R = (G ∘ M) + fun _ => -(β⁻¹ * log a) := by
    funext Y; exact PhiB_eq_Fnest ha NL f hβ R Y
  have hGM : ContDiff ℝ 2 (G ∘ M) := hG_cd.comp M.contDiff
  have hder : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ Y,
      iteratedFDeriv ℝ i (PhiB NL f β R) Y = iteratedFDeriv ℝ i (G ∘ M) Y := fun i h1 h2 Y => by
    rw [e, iteratedFDeriv_add_apply (hGM.of_le (by exact_mod_cast h2)) contDiff_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  have hcomp : ∀ i : ℕ, i ≤ 2 → ∀ Y, ‖iteratedFDeriv ℝ i (G ∘ M) Y‖ ≤ ‖iteratedFDeriv ℝ i G (M Y)‖ * ‖M‖ ^ i :=
    fun i hi Y => by
      rw [M.iteratedFDeriv_comp_right hG_cd Y (by exact_mod_cast hi)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp
  have hB2' : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  refine ⟨‖M‖ + B2 * ‖M‖ ^ 2, fun Y => ⟨?_, ?_⟩⟩
  · rw [hder 1 le_rfl (by norm_num)]
    refine (hcomp 1 (by norm_num) Y).trans ?_
    rw [norm_iteratedFDeriv_one, pow_one]
    have := hG1 (M Y)
    nlinarith [norm_nonneg M, sq_nonneg ‖M‖]
  · rw [hder 2 (by norm_num) le_rfl]
    refine (hcomp 2 le_rfl Y).trans ?_
    have e2 : ‖iteratedFDeriv ℝ 2 G (M Y)‖ = ‖fderiv ℝ (fderiv ℝ G) (M Y)‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    rw [e2]
    have := mul_le_mul_of_nonneg_right (hB2 (M Y)) (sq_nonneg ‖M‖)
    nlinarith [norm_nonneg M]

end FrozenCGMT.Cascade
