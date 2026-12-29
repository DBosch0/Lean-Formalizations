/-
Paper V, `sec:cubelimit`, `thm:cubelimit`: the ground state on the hypercube.

Route:
* `psiStep Vpm mupm 0 r q = psiCube r (fun l => q l 0 0)` via `casc_map` onto `g1`, so `CubeConvFact` gives
  `ConvexOn ℝ (QP 1) (psiF Vpm mupm 0)`.
* By sign symmetry `ω ↦ -ω` and uniqueness in `lem:gtype` (b), `nuStar Vpm mupm 0 q = numean 0`, hence
  `gnu Vpm mupm (numean 0) q = psiF Vpm mupm 0 q`.
* `Qty Vpm ν = 1` for every `ν ∈ stdSimplex ℝ (Fin 2)` and `psiF 0 ≤ gnu ν`, so with `lem:tinquad_k` (scalar,
  `lem_tinquad_scalar`), `Snu ... (numean 0) = Scube α lam ≤ Snu ... ν`.
* Soft minimum limit: lower bound from `lower_types` + `thm:matrix_typeall` (a); upper bound from `upper_interior`
  at `ν = numean 0` using only convexity of `g_{numean 0} = ψ°` (from `cubeConvFact`).
* Zero temperature: exchange bound `FFG_exchange` + `EgsV_ge` + Cauchy in `λ` gives `L₀ ≥ 0` with
  `Scube α lam → L₀` and `EgsV → L₀`.
* Concentration of `vcube`: `gsV / n = ½ vcube²`, `vcube` is `n^{-1/2}`-Lipschitz in the standard Gaussian matrix
  `√p X`, so `gaussian_var_le_gaussV` bounds `Var(vcube) ≤ 4 e^{1/2} / n → 0`, giving `E vcube → √(2 L₀)` and
  convergence in probability by Chebyshev's inequality.
-/
import GaussianComparison.Cascade.CubeLim
import GaussianComparison.Cascade.ProductCor
import GaussianComparison.Cascade.TinQuad

open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Symmetry and identification of `Scube` -/

private lemma numean0_int : IntType (numean 0) := by
  refine ⟨⟨fun x => by fin_cases x <;> norm_num [numean], by simp [numean]; norm_num⟩,
    fun x => by fin_cases x <;> norm_num [numean]⟩

private lemma Qty_Vpm {ν : Fin 2 → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin 2)) : Qty Vpm ν = (1 : KM 1) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hsum : ν 0 + ν 1 = 1 := by simpa [Fin.sum_univ_two] using hν.2
  simp [Qty, Vpm, vecMulVec_apply, Fin.sum_univ_two]
  linarith

private lemma gK1_map_eval0 (l : ℕ) : (gK 1 l).map (fun v : Fin 1 → ℝ => v 0) = g1 l :=
  (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq

private lemma gK1_map_neg (l : ℕ) : (gK 1 l).map (fun v : Fin 1 → ℝ => -v) = gK 1 l := by
  have h1 : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) (-1 : ℝ)
  have hmp : MeasurePreserving (fun (v : Fin 1 → ℝ) (i : Fin 1) => -(v i))
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_pi _ _ (fun _ => ⟨measurable_neg, h1⟩)
  exact hmp.map_eq

private lemma integral_muM_pm (f : Fin 2 → ℝ) : ∫ x, f x ∂muM mupm = 1 / 2 * f 0 + 1 / 2 * f 1 := by
  unfold muM
  rw [Fin.sum_univ_two]
  have h0 : IsFiniteMeasure (ENNReal.ofReal (mupm 0) • Measure.dirac (0 : Fin 2)) :=
    ⟨by simp [mupm]⟩
  have h1 : IsFiniteMeasure (ENNReal.ofReal (mupm 1) • Measure.dirac (1 : Fin 2)) :=
    ⟨by simp [mupm]⟩
  rw [MeasureTheory.integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  simp [mupm]

/-- `psiStep Vpm mupm 0 r q = psiCube r (fun l => q l 0 0)`. -/
private lemma psiStep_Vpm_zero {r : ℕ} {q : ℕ → KM 1} (hq : MonoT r q) :
    psiStep Vpm mupm 0 r q = psiCube r (fun l => q l 0 0) := by
  have hleaf : ∀ ω : Branch (Fin 1 → ℝ) r,
      lfE (muM mupm) (Hq Vpm 0 q) ω =
        log (cosh (zF (fun l => 2 * q l 0 0) (fun l => ω l 0))) + (-(q r 0 0)) := fun ω => by
    unfold lfE
    have hsum : ∫ x, exp (Hq Vpm 0 q ω x) ∂muM mupm =
        exp (-(q r 0 0)) * cosh (√2 * wq q ω 0) := by
      rw [integral_muM_pm]
      have h0 : Hq Vpm 0 q ω 0 = -(√2 * wq q ω 0) - q r 0 0 := by
        simp [Hq, Vpm, dotProduct, mulVec]
      have h1 : Hq Vpm 0 q ω 1 = √2 * wq q ω 0 - q r 0 0 := by
        simp [Hq, Vpm, dotProduct, mulVec]
      rw [h0, h1, Real.cosh_eq, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      ring
    rw [hsum, Real.log_mul (exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
    have hz : √2 * wq q ω 0 = zF (fun l => 2 * q l 0 0) (fun l => ω l 0) := by
      rw [wq_one hq, Finset.mul_sum]
      unfold zF
      refine Finset.sum_congr rfl fun l _ => ?_
      have hd : 0 ≤ dq q l := dq_nonneg hq (Nat.lt_succ_iff.1 l.2)
      have hmul : 2 * q l 0 0 - (if (l : ℕ) = 0 then 0 else 2 * q (l - 1) 0 0) = 2 * dq q l := by
        unfold dq qs; split_ifs <;> ring
      rw [hmul, Real.sqrt_mul zero_le_two, mul_assoc]
    rw [hz]; ring
  have hlip : LipB (∑ l : Fin (r + 1), |√(2 * q l 0 0 - if (l : ℕ) = 0 then 0 else 2 * q (l - 1) 0 0)|)
      fun ω : Branch ℝ r => log (cosh (zF (fun l => 2 * q l 0 0) ω)) := lipB_zF (fun l => 2 * q l 0 0)
  have hK0 : 0 ≤ ∑ l : Fin (r + 1), |√(2 * q l 0 0 - if (l : ℕ) = 0 then 0 else 2 * q (l - 1) 0 0)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlip' := hlip.add_const (-(q r 0 0))
  have hmap := casc_map ExpMom.g1 (φ := fun v : Fin 1 → ℝ => v 0) (measurable_pi_apply 0) gK1_map_eval0 hK0 hlip'
  have hconst := casc_add_const ExpMom.g1 hK0 hlip (-(q r 0 0))
  unfold psiStep psiCube
  rw [funext hleaf, hmap, hconst]
  ring

private def swap2 (f : Fin 2 → ℝ) : Fin 2 → ℝ := fun x => f (1 - x)

private lemma psiStep_Vpm_swap (f : Fin 2 → ℝ) (r : ℕ) (q : ℕ → KM 1) :
    psiStep Vpm mupm (swap2 f) r q = psiStep Vpm mupm f r q := by
  have hleaf : ∀ ω : Branch (Fin 1 → ℝ) r,
      lfE (muM mupm) (Hq Vpm (swap2 f) q) ω = lfE (muM mupm) (Hq Vpm f q) (fun l => -(ω l)) := fun ω => by
    unfold lfE
    rw [integral_muM_pm, integral_muM_pm]
    have hw : wq q (fun l => -(ω l)) = -wq q ω := by
      unfold wq
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mulVec_neg]
    have h0 : Hq Vpm (swap2 f) q ω 0 = Hq Vpm f q (fun l => -(ω l)) 1 := by
      simp [Hq, Vpm, swap2, hw, dotProduct, mulVec]
    have h1 : Hq Vpm (swap2 f) q ω 1 = Hq Vpm f q (fun l => -(ω l)) 0 := by
      simp [Hq, Vpm, swap2, hw, dotProduct, mulVec]
    rw [h0, h1, add_comm]
  have hlip := lfE_Hq_lip (r := r) finSet_pm unitV_pm f q
  have hK0 : 0 ≤ (Fintype.card (E2 1) : ℝ) * Bc r q q :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => add_nonneg (by unfold Aal; positivity) (by unfold Aal; positivity))
  unfold psiStep
  rw [funext hleaf]
  have hmap := casc_map (r := r) (P := gK 1) (P' := gK 1) expMom_gauss measurable_neg gK1_map_neg hK0 hlip
  rw [hmap]

private lemma psiF_Vpm_swap (f : Fin 2 → ℝ) {q : ℝ → KM 1} (hq : q ∈ QP 1) :
    psiF Vpm mupm (swap2 f) q = psiF Vpm mupm f q := by
  have h1 := (lem_functionals_a_psi finSet_pm unitV_pm (swap2 f)).2.1 q hq
  have h2 := (lem_functionals_a_psi finSet_pm unitV_pm f).2.1 q hq
  simp_rw [psiStep_Vpm_swap] at h1
  exact tendsto_nhds_unique h1 h2

private lemma gnu_Vpm_swap {ν : Fin 2 → ℝ} (q : ℝ → KM 1) (hq : q ∈ QP 1) :
    gnu Vpm mupm (swap2 ν) q = gnu Vpm mupm ν q := by
  unfold gnu
  congr 1
  ext y
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨swap2 f, ?_⟩
    dsimp only
    rw [psiF_Vpm_swap f hq]
    simp [swap2, Fin.sum_univ_two]; ring
  · rintro ⟨f, rfl⟩
    refine ⟨swap2 f, ?_⟩
    dsimp only
    rw [psiF_Vpm_swap f hq]
    simp [swap2, Fin.sum_univ_two]; ring

/-- At the symmetric type `numean 0 = ![1/2, 1/2]`, `g_{numean 0}(q) = ψ°(q)`. -/
private lemma gnu_numean0 {q : ℝ → KM 1} (hq : q ∈ QP 1) :
    gnu Vpm mupm (numean 0) q = psiF Vpm mupm 0 q := by
  obtain ⟨hmem, hgb⟩ := lem_gtype_b finSet_pm unitV_pm 0 hq
  set νs := nuStar Vpm mupm 0 q
  have hsw : swap2 νs ∈ stdSimplex ℝ (Fin 2) :=
    ⟨fun x => by fin_cases x <;> simp [swap2, hmem.1 0, hmem.1 1],
      by simp [swap2, Fin.sum_univ_two]; linarith [show νs 0 + νs 1 = 1 by simpa [Fin.sum_univ_two] using hmem.2]⟩
  have h1 : psiF Vpm mupm 0 q = gnu Vpm mupm νs q := by
    have := (hgb νs hmem).2.2 rfl
    simpa using this
  have h2 : psiF Vpm mupm 0 q = gnu Vpm mupm (swap2 νs) q := by
    rw [gnu_Vpm_swap q hq, h1]
  have heq : swap2 νs = νs := (hgb (swap2 νs) hsw).2.1 (by simpa using h2)
  have h01 : νs 0 = νs 1 := by
    have := congrFun heq 0; simpa [swap2] using this.symm
  have hsum : νs 0 + νs 1 = 1 := by simpa [Fin.sum_univ_two] using hmem.2
  have hν0 : νs = numean 0 := by
    funext x; fin_cases x <;> simp [numean] <;> linarith
  rw [← hν0, h1]

/-- The all-type Ising convexity input suffices for every scalar grid.
Lift each scalar to a one-by-one matrix and specialize to the symmetric type. -/
theorem cubeConvFact : CubeConvFact := by
  intro r _
  let liftQ : (ℕ → ℝ) → ℕ → KM 1 := fun q l => Matrix.of fun _ _ => q l
  have psd : ∀ M : KM 1, 0 ≤ M 0 0 → M.PosSemidef := by
    intro M h
    have e : M = diagonal fun _ => M 0 0 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp
    rw [e]
    exact Matrix.PosSemidef.diagonal fun _ => h
  have hm : ∀ q ∈ Mono1 r, MonoT r (liftQ q) := fun q hq =>
    ⟨psd _ hq.1, fun l hl => psd _ (sub_nonneg.mpr (hq.2 l hl))⟩
  have eq : ∀ q ∈ Mono1 r, gnu Vpm mupm (numean 0) (stp r (liftQ q)) = psiCube r q := by
    intro q hq
    rw [gnu_numean0 (stp_QP (hm q hq)), psiF_stp finSet_pm unitV_pm 0 (hm q hq),
      psiStep_Vpm_zero (hm q hq)]
    rfl
  have hc : Convex ℝ (Mono1 r) := by
    intro q hq u hu a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hq.1) (mul_nonneg hb hu.1), fun l hl =>
      add_le_add (mul_le_mul_of_nonneg_left (hq.2 l hl) ha)
        (mul_le_mul_of_nonneg_left (hu.2 l hl) hb)⟩
  refine ⟨hc, fun q hq u hu a b ha hb hab => ?_⟩
  rw [← eq _ (hc hq hu ha hb hab), ← eq q hq, ← eq u hu]
  exact (bmConvFact _ numean0_int).2 (stp_QP (hm q hq)) (stp_QP (hm u hu)) ha hb hab

/-- `CubeConvFact` implies convexity of `psiF Vpm mupm 0` on `QP 1`. -/
private lemma psiF_Vpm_zero_convex : ConvexOn ℝ (QP 1) (psiF Vpm mupm 0) := by
  refine ⟨fun q hq q' hq' a b ha hb _ => QP_add' (QP_smul ha hq) (QP_smul hb hq'),
    fun q hq q' hq' a b ha hb hab => ?_⟩
  set qm := a • q + b • q'
  have hqm : qm ∈ QP 1 := QP_add' (QP_smul ha hq) (QP_smul hb hq')
  have hlim := (lem_functionals_a_psi finSet_pm unitV_pm 0).2.1
  refine le_of_tendsto_of_tendsto (hlim qm hqm) (((hlim q hq).const_mul a).add ((hlim q' hq').const_mul b)) ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hzm : ∀ l, zt r l ≤ zt r (l + 1) := fun l => by
    unfold zt; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ l) (dl_pos r).le
  have hmq : MonoT r (smp r q) := ⟨hq.1 _ (zt_mem (Nat.zero_le r)), fun l hl =>
    hq.2.1 _ (zt_mem hl.le) _ (zt_mem hl) (hzm l)⟩
  have hmq' : MonoT r (smp r q') := ⟨hq'.1 _ (zt_mem (Nat.zero_le r)), fun l hl =>
    hq'.2.1 _ (zt_mem hl.le) _ (zt_mem hl) (hzm l)⟩
  have hmqm : MonoT r (smp r qm) := ⟨hqm.1 _ (zt_mem (Nat.zero_le r)), fun l hl =>
    hqm.2.1 _ (zt_mem hl.le) _ (zt_mem hl) (hzm l)⟩
  rw [psiStep_Vpm_zero hmq, psiStep_Vpm_zero hmq', psiStep_Vpm_zero hmqm]
  have h1 : (fun l => smp r q l 0 0) ∈ Mono1 r :=
    ⟨psd_diag_nonneg hmq.1 0, fun l hl => by
      have := psd_diag_nonneg (hmq.2 l hl) 0
      simp only [Matrix.sub_apply] at this; linarith⟩
  have h2 : (fun l => smp r q' l 0 0) ∈ Mono1 r :=
    ⟨psd_diag_nonneg hmq'.1 0, fun l hl => by
      have := psd_diag_nonneg (hmq'.2 l hl) 0
      simp only [Matrix.sub_apply] at this; linarith⟩
  have hcv := (cubeConvFact r hr).2 h1 h2 ha hb hab
  have heq : (fun l => smp r qm l 0 0) = a • (fun l => smp r q l 0 0) + b • (fun l => smp r q' l 0 0) := by
    funext l; simp [qm, smp]
  rw [heq]; simpa [smul_eq_mul] using hcv

private lemma Pnu_numean0_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {A B : ℝ → KM 1}
    (hA : A ∈ QP 1) (hB : B ∈ QLe (1 : KM 1)) :
    Pnu α lam Vpm mupm (.quad 1) (numean 0) A B =
      (α * lam)⁻¹ * psiF Vpm mupm 0 ((lam ^ 2 * α / 2) • A) - lam / 2 * ipP A B +
        1 / 2 * ∫ x in (0 : ℝ)..1, (1 + lam * ∫ s in (0 : ℝ)..1, (1 - max x (B s 0 0)))⁻¹ := by
  unfold Pnu ToutNu Loss.u
  rw [Qty_Vpm numean0_int.1, gnu_numean0 (QP_smul (by positivity) hA), lem_tinquad_scalar hlam hB]

private lemma Snu_numean0_eq_Scube {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Snu α lam Vpm mupm (.quad 1) (numean 0) = Scube α lam := by
  unfold Snu Scube
  rw [Qty_Vpm numean0_int.1]
  refine iSup_congr fun B => iSup_congr fun hB => iInf_congr fun A => iInf_congr fun hA => ?_
  rw [Pnu_numean0_eq hα hlam hA hB]

private lemma Scube_le_Snu {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {ν : Fin 2 → ℝ}
    (hν : ν ∈ stdSimplex ℝ (Fin 2)) :
    Scube α lam ≤ Snu α lam Vpm mupm (.quad 1) ν := by
  rw [← Snu_numean0_eq_Scube hα hlam]
  unfold Snu
  rw [Qty_Vpm numean0_int.1, Qty_Vpm hν]
  refine iSup₂_mono fun B hB => iInf₂_mono fun A hA => EReal.coe_le_coe_iff.2 ?_
  have hq : (lam ^ 2 * α / 2) • A ∈ QP 1 := QP_smul (by positivity) hA
  have hle : gnu Vpm mupm (numean 0) ((lam ^ 2 * α / 2) • A) ≤ gnu Vpm mupm ν ((lam ^ 2 * α / 2) • A) := by
    rw [gnu_numean0 hq]
    have := le_gnu finSet_pm unitV_pm hν hq 0
    simpa using this
  have hinv : 0 ≤ (α * lam)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hinv
  unfold Pnu ToutNu
  rw [Qty_Vpm numean0_int.1, Qty_Vpm hν]
  linarith

/-! ### `cubeM` equals `prodMG` at `G = 0` -/

private lemma cubeM_eq_prodMG (p : ℕ) (lam : ℝ) :
    cubeM p = prodMG p lam Vpm mupm 0 := by
  classical
  let e : (Fin p → Bool) ≃ (Fin p → Fin 2) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => i = 1
        left_inv := fun b => by cases b <;> simp
        right_inv := fun i => by fin_cases i <;> simp }
  have hrow : ∀ s : Fin p → Bool, rowsV Vpm (e s) = cubeCode p (Fintype.equivFin (Fin p → Bool) s) := by
    intro s; ext i j
    rw [Subsingleton.elim j 0]
    simp only [rowsV, cubeCode, Matrix.of_apply, Equiv.symm_apply_apply, e, Equiv.piCongrRight_apply]
    cases h : s i <;> simp [h, Vpm]
  have hprod : ∀ c : Fin p → Fin 2, ∏ _i : Fin p, mupm (c _i) = ((2 : ℝ) ^ p)⁻¹ := fun c => by
    simp [mupm]
  unfold cubeM unifNet prodMG
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one, hprod]
  rw [Finset.smul_sum]
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin p → Bool))]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hrow s]
  congr 1
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  norm_cast

/-! ### Relating `gsV` and `vcube`, and concentration of `vcube` -/

private lemma gsV_eq_half_vcube_sq {n p : ℕ} (hn : 0 < n) (ω : Noise n p 1 → ℝ) :
    gsV n p Vpm (quadU 1) 0 ω / n = 1 / 2 * vcube (Xc ω) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let e : (Fin p → Bool) ≃ (Fin p → Fin 2) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => i = 1
        left_inv := fun b => by cases b <;> simp
        right_inv := fun i => by fin_cases i <;> simp }
  set f : (Fin p → Bool) → ℝ := fun s =>
    √(∑ i, (Xc ω *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ)
  have hval : ∀ s : Fin p → Bool,
      (sepPhi n (quadU 1) (Xc ω * rowsV Vpm (e s)) + p * (0 : (Fin 2 → ℝ) → ℝ) (typ (e s))) / n =
        1 / 2 * f s ^ 2 := fun s => by
    have hmul : ∀ i : Fin n, (Xc ω * rowsV Vpm (e s)) i 0 =
        (Xc ω *ᵥ fun j => if s j then (1 : ℝ) else -1) i := fun i => by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, rowsV, Matrix.of_apply, e, Equiv.piCongrRight_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases h : s j <;> simp [h, Vpm]
    have hsep : sepPhi n (quadU 1) (Xc ω * rowsV Vpm (e s)) =
        1 / 2 * ∑ i : Fin n, (Xc ω *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2 := by
      simp only [sepPhi, quadU, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, hmul, ← Finset.mul_sum, pow_two]
    have hnn : 0 ≤ ∑ i : Fin n, (Xc ω *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [f, hsep, div_pow, Real.sq_sqrt hnn, Real.sq_sqrt hn'.le]
    simp; ring
  obtain ⟨s0c, -, hs0⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hv0 : vcube (Xc ω) = f s0c := by
    refine IsLeast.csInf_eq ⟨⟨s0c, rfl⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hs0 s (Finset.mem_univ s)
  have hgs : gsV n p Vpm (quadU 1) 0 ω / n =
      (sepPhi n (quadU 1) (Xc ω * rowsV Vpm (e s0c)) + p * (0 : (Fin 2 → ℝ) → ℝ) (typ (e s0c))) / n := by
    unfold gsV
    congr 1
    refine IsLeast.csInf_eq ⟨⟨e s0c, rfl⟩, ?_⟩
    rintro _ ⟨c, rfl⟩
    have hsc : c = e (e.symm c) := (e.apply_symm_apply c).symm
    rw [hsc]
    have hle : f s0c ≤ f (e.symm c) := hs0 (e.symm c) (Finset.mem_univ _)
    have hnn1 : 0 ≤ f s0c := by simp only [f]; positivity
    have hsq : f s0c ^ 2 ≤ f (e.symm c) ^ 2 := pow_le_pow_left₀ hnn1 hle 2
    have h1 := hval s0c
    have h2 := hval (e.symm c)
    rw [div_eq_iff hn'.ne'] at h1 h2
    nlinarith
  rw [hgs, hval s0c, hv0]

private lemma Xof_scale_cont {n p : ℕ} (c : ℝ) :
    Continuous (fun x : Fin n × Fin p → ℝ => c • Xof x) :=
  continuous_matrix fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply]
    exact continuous_const.mul (continuous_apply (i, j))

private lemma Xc_law (n p : ℕ) : (gam n p 1).map (Xc (n := n) (p := p) (k := 1)) = Xlaw n p := by
  have hm_inl : Measurable (fun (ω : Noise n p 1 → ℝ) (e : Fin n × Fin p) => ω (Sum.inl e)) :=
    Measurable.of_eval fun e => measurable_pi_apply (Sum.inl e)
  have hmp : MeasurePreserving (fun (ω : Noise n p 1 → ℝ) (e : Fin n × Fin p) => ω (Sum.inl e))
      (gam n p 1) (gaussV (E := Fin n × Fin p) 1) := by
    refine ⟨hm_inl, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hm_inl (MeasurableSet.univ_pi hs)]
    have hpre : (fun (ω : Noise n p 1 → ℝ) (e : Fin n × Fin p) => ω (Sum.inl e)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun e : Noise n p 1 => match e with | Sum.inl ij => s ij | Sum.inr _ => Set.univ) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h e => by cases e with | inl ij => exact h ij | inr _ => trivial, fun h ij => h (Sum.inl ij)⟩
    rw [hpre, gam, gaussV, Measure.pi_pi]
    rw [Fintype.prod_sum_type]
    simp [measure_univ]
  unfold Xlaw
  have hcomp : (Xc (n := n) (p := p) (k := 1)) =
      (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) ∘ (fun ω e => ω (Sum.inl e)) := rfl
  rw [hcomp, ← Measure.map_map (Xof_scale_cont _).measurable hmp.measurable, hmp.map_eq]

private lemma vcube_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ vcube X := by
  unfold vcube
  exact Real.sInf_nonneg fun y ⟨s, hs⟩ => hs ▸ by positivity

private lemma vcube_lip {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x y : Fin n × Fin p → ℝ) :
    |vcube ((√(p : ℝ))⁻¹ • Xof x) - vcube ((√(p : ℝ))⁻¹ • Xof y)| ≤
      (√(n : ℝ))⁻¹ * √(∑ e : Fin n × Fin p, (x e - y e) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set X := (√(p : ℝ))⁻¹ • Xof x
  set Y := (√(p : ℝ))⁻¹ • Xof y
  set D := (√(n : ℝ))⁻¹ * √(∑ e : Fin n × Fin p, (x e - y e) ^ 2)
  have hstep : ∀ s : Fin p → Bool,
      |√(∑ i, (X *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ) -
       √(∑ i, (Y *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ)| ≤ D := fun s => by
    set v : Fin p → ℝ := fun j => if s j then 1 else -1
    have hv : ∑ j : Fin p, v j ^ 2 = p := by
      have : ∀ j : Fin p, v j ^ 2 = 1 := fun j => by simp only [v]; cases s j <;> norm_num
      simp [this]
    have htri : |√(∑ i, (X *ᵥ v) i ^ 2) - √(∑ i, (Y *ᵥ v) i ^ 2)| ≤ √(∑ i, ((X - Y) *ᵥ v) i ^ 2) := by
      let u1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ v)
      let u2 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Y *ᵥ v)
      have h1 : ‖u1‖ = √(∑ i, (X *ᵥ v) i ^ 2) := by simp [u1, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      have h2 : ‖u2‖ = √(∑ i, (Y *ᵥ v) i ^ 2) := by simp [u2, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      have h3 : ‖u1 - u2‖ = √(∑ i, ((X - Y) *ᵥ v) i ^ 2) := by
        simp [u1, u2, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Matrix.sub_mulVec]
      rw [← h1, ← h2, ← h3]
      exact abs_norm_sub_norm_le u1 u2
    have hcs : ∑ i, ((X - Y) *ᵥ v) i ^ 2 ≤ ∑ e : Fin n × Fin p, (x e - y e) ^ 2 := by
      have hrow : ∀ i : Fin n, ((X - Y) *ᵥ v) i ^ 2 ≤ ∑ j : Fin p, (x (i, j) - y (i, j)) ^ 2 := fun i => by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => (X - Y) i j) v
        rw [hv] at h1
        have h2 : ((X - Y) *ᵥ v) i ^ 2 = (∑ j, (X - Y) i j * v j) ^ 2 := rfl
        rw [h2]
        refine h1.trans (le_of_eq ?_)
        have h3 : ∀ j : Fin p, (X - Y) i j ^ 2 = (p : ℝ)⁻¹ * (x (i, j) - y (i, j)) ^ 2 := fun j => by
          simp only [X, Y, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply]
          rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt hp'.le]
        simp_rw [h3, ← Finset.mul_sum]
        field_simp [hp'.ne']
      calc ∑ i, ((X - Y) *ᵥ v) i ^ 2 ≤ ∑ i, ∑ j, (x (i, j) - y (i, j)) ^ 2 :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = ∑ e : Fin n × Fin p, (x e - y e) ^ 2 :=
            (Fintype.sum_prod_type (fun e : Fin n × Fin p => (x e - y e) ^ 2)).symm
    rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.2 hn'), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (htri.trans (Real.sqrt_le_sqrt hcs)) (by positivity)
  have h1 : ∀ A B : Matrix (Fin n) (Fin p) ℝ,
      (∀ s : Fin p → Bool, √(∑ i, (A *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ) ≤
        √(∑ i, (B *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ) + D) →
      vcube A ≤ vcube B + D := fun A B hAB => by
    obtain ⟨s, -, hs⟩ := Finset.exists_min_image Finset.univ
      (fun s : Fin p → Bool => √(∑ i, (B *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ))
      Finset.univ_nonempty
    have hB : vcube B = √(∑ i, (B *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ) :=
      IsLeast.csInf_eq ⟨⟨s, rfl⟩, by rintro _ ⟨s', rfl⟩; exact hs s' (Finset.mem_univ _)⟩
    rw [hB]
    exact (csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨s, rfl⟩).trans (hAB s)
  rw [abs_le]
  exact ⟨by linarith [h1 Y X fun s => by linarith [(abs_le.1 (hstep s)).1]],
    by linarith [h1 X Y fun s => by linarith [(abs_le.1 (hstep s)).2]]⟩

private lemma vcube_eq_inf' {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    vcube X = Finset.univ.inf' Finset.univ_nonempty fun s : Fin p → Bool =>
      √(∑ i, (X *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ) := by
  set f : (Fin p → Bool) → ℝ := fun s =>
    √(∑ i, (X *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ)
  obtain ⟨s0, -, hs0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · rw [hs0]; exact ⟨s0, rfl⟩
  · rintro _ ⟨s, rfl⟩; exact Finset.inf'_le f (Finset.mem_univ s)

private lemma continuous_vcube {n p : ℕ} : Continuous (vcube (n := n) (p := p)) := by
  have heq : (vcube (n := n) (p := p)) = fun X =>
      Finset.univ.inf' Finset.univ_nonempty fun s : Fin p → Bool =>
        √(∑ i, (X *ᵥ fun j => if s j then (1 : ℝ) else -1) i ^ 2) / √(n : ℝ) :=
    funext vcube_eq_inf'
  rw [heq]
  refine Continuous.finset_inf'_apply _ fun s _ => ?_
  refine Continuous.div_const ?_ _
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.pow ?_ 2
  have hrow : (fun X : Matrix (Fin n) (Fin p) ℝ => (X *ᵥ fun j => if s j then (1 : ℝ) else -1) i) =
      fun X => ∑ j : Fin p, X i j * (if s j then (1 : ℝ) else -1) := funext fun X => rfl
  rw [hrow]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i : Continuous fun X : Matrix (Fin n) (Fin p) ℝ => X i)).mul continuous_const

private lemma isProb_Xlaw (n p : ℕ) : IsProbabilityMeasure (Xlaw n p) := by
  unfold Xlaw
  exact (Measure.isProbabilityMeasure_map_iff (Xof_scale_cont _).measurable.aemeasurable).2 inferInstance

private lemma vcube_var_and_sq {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    Integrable (fun X => vcube X) (Xlaw n p) ∧
    Integrable (fun X => vcube X ^ 2) (Xlaw n p) ∧
    ∫ X, vcube X ^ 2 ∂Xlaw n p = 2 * EgsV n p Vpm (quadU 1) 0 ∧
    ∫ X, (vcube X - ∫ Y, vcube Y ∂Xlaw n p) ^ 2 ∂Xlaw n p ≤ 4 * (n : ℝ)⁻¹ * exp (1 / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set F : (Fin n × Fin p → ℝ) → ℝ := fun x => vcube ((√(p : ℝ))⁻¹ • Xof x)
  have hF_lip : ∀ x y, |F x - F y| ≤ (√(n : ℝ))⁻¹ * √(∑ e : Fin n × Fin p, (x e - y e) ^ 2) :=
    vcube_lip hn hp
  have hvar := GaussianComparison.Gauss.gaussian_var_le_gaussV (K := (√(n : ℝ))⁻¹) (by positivity) hF_lip
  set γ : Measure (Fin n × Fin p → ℝ) := gaussV (E := Fin n × Fin p) 1
  have hmap_cont : Continuous (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := Xof_scale_cont _
  have hmap_meas : Measurable (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := hmap_cont.measurable
  have hFc : Continuous F := continuous_vcube.comp hmap_cont
  have hF_int : Integrable F γ := by
    have h1 := hvar.1
    have h2 : Integrable (fun x => |F x - ∫ y, F y ∂γ|) γ := by
      refine (h1.add (integrable_const (1 : ℝ))).mono' ((hFc.sub continuous_const).abs).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      show |F x - ∫ y, F y ∂γ| ≤ (F x - ∫ y, F y ∂γ) ^ 2 + 1
      nlinarith [sq_nonneg (|F x - ∫ y, F y ∂γ| - 1), sq_abs (F x - ∫ y, F y ∂γ)]
    have h3 : Integrable (fun x => F x - ∫ y, F y ∂γ) γ :=
      h2.mono' (hFc.sub continuous_const).aestronglyMeasurable (Eventually.of_forall fun x => by simp)
    exact (h3.add (integrable_const (∫ y, F y ∂γ))).congr (Eventually.of_forall fun x => sub_add_cancel _ _)
  have hF2_int : Integrable (fun x => F x ^ 2) γ := by
    set m0 := ∫ y, F y ∂γ
    have e : (fun x => F x ^ 2) = fun x => (F x - m0) ^ 2 + 2 * m0 * F x - m0 ^ 2 := by
      funext x; ring
    rw [e]
    exact (hvar.1.add (hF_int.const_mul _)).sub (integrable_const _)
  have hX1 : Integrable (fun X => vcube X) (Xlaw n p) :=
    (integrable_map_measure continuous_vcube.aestronglyMeasurable hmap_meas.aemeasurable).2 hF_int
  have hX2 : Integrable (fun X => vcube X ^ 2) (Xlaw n p) :=
    (integrable_map_measure (continuous_vcube.pow 2).aestronglyMeasurable hmap_meas.aemeasurable).2 hF2_int
  have hmean : ∫ X, vcube X ∂Xlaw n p = ∫ x, F x ∂γ := by
    unfold Xlaw
    exact integral_map hmap_meas.aemeasurable continuous_vcube.aestronglyMeasurable
  have hsq : ∫ X, vcube X ^ 2 ∂Xlaw n p = 2 * EgsV n p Vpm (quadU 1) 0 := by
    unfold EgsV
    rw [← Xc_law n p]
    have hXc_meas : Measurable (Xc (n := n) (p := p) (k := 1)) := by
      have hc : Continuous (Xc (n := n) (p := p) (k := 1)) :=
        (Xof_scale_cont (n := n) (p := p) (√(p : ℝ))⁻¹).comp
          (continuous_pi fun e => continuous_apply (Sum.inl e))
      exact hc.measurable
    rw [integral_map (f := fun X => vcube X ^ 2) hXc_meas.aemeasurable
      (continuous_vcube.pow 2).aestronglyMeasurable]
    have e : ∀ ω, vcube (Xc ω) ^ 2 = 2 * (gsV n p Vpm (quadU 1) 0 ω / n) := fun ω => by
      rw [gsV_eq_half_vcube_sq hn ω]; ring
    simp_rw [e, integral_const_mul, integral_div]
  have hvarX : ∫ X, (vcube X - ∫ Y, vcube Y ∂Xlaw n p) ^ 2 ∂Xlaw n p ≤ 4 * (n : ℝ)⁻¹ * exp (1 / 2) := by
    rw [hmean]
    have hmapv : ∫ X, (vcube X - ∫ y, F y ∂γ) ^ 2 ∂Xlaw n p = ∫ x, (F x - ∫ y, F y ∂γ) ^ 2 ∂γ := by
      unfold Xlaw
      exact integral_map hmap_meas.aemeasurable ((continuous_vcube.sub continuous_const).pow 2).aestronglyMeasurable
    rw [hmapv]
    refine hvar.2.trans (le_of_eq ?_)
    rw [inv_pow, Real.sq_sqrt hn'.le]
  exact ⟨hX1, hX2, hsq, hvarX⟩

/-! ### `thm:cubelimit` -/

/-- **`thm:cubelimit`** (sorry-free form, taking `TypeAllB α (.quad (1 : KM 1)) C` as a hypothesis). -/
theorem thm_cubelimit_of {α : ℝ} (hα : 0 < α)
    {C : ℝ} (hb : TypeAllB α (.quad (1 : KM 1)) C) :
    (∀ lam > 0, Scube α lam ≠ ⊤ ∧ Scube α lam ≠ ⊥ ∧ ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => (Sys.mk lam (cubeM (p j)) fun _ => sepPhi (n j) (quadU 1)).FF) atTop
        (𝓝 (Scube α lam).toReal)) ∧
    ∃ L : ℝ, Tendsto (fun lam => √(2 * (Scube α lam).toReal)) atTop (𝓝 L) ∧ ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => ∫ X, vcube X ∂Xlaw (n j) (p j)) atTop (𝓝 L) ∧
      Tendsto (fun j => ∫ X, (vcube X - L) ^ 2 ∂Xlaw (n j) (p j)) atTop (𝓝 0) ∧
      ConvProb (fun j => Xlaw (n j) (p j)) (fun _ X => vcube X) L := by
  have hV := finSet_pm
  have hU := unitV_pm
  have hℓ : (Loss.quad (1 : KM 1)).OK := Matrix.PosDef.one
  have hcv0 : ConvexOn ℝ (QP 1) (gnu Vpm mupm (numean 0)) := by
    have hcv := psiF_Vpm_zero_convex
    refine ⟨hcv.1, fun q hq q' hq' a b ha hb hab => ?_⟩
    have hqm : a • q + b • q' ∈ QP 1 := hcv.1 hq hq' ha hb hab
    rw [gnu_numean0 hqm, gnu_numean0 hq, gnu_numean0 hq']
    exact hcv.2 hq hq' ha hb hab
  -- Soft-minimum limit at every `lam > 0`
  have hsoft : ∀ lam > 0, Scube α lam ≠ ⊤ ∧ Scube α lam ≠ ⊥ ∧ ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => (Sys.mk lam (cubeM (p j)) fun _ => sepPhi (n j) (quadU 1)).FF) atTop
        (𝓝 (Scube α lam).toReal) := by
    intro lam hlam
    have hUsc := lem_usc hV hU hα hlam hℓ
    obtain ⟨h1, h2⟩ := hUsc.1 (numean 0) numean0_int.1
    rw [Snu_numean0_eq_Scube hα hlam] at h1 h2
    refine ⟨h1, h2, fun {n p} hs => ?_⟩
    set r := (Scube α lam).toReal
    have hr : Scube α lam = (r : EReal) := (EReal.coe_toReal h1 h2).symm
    have hF_eq : ∀ j, (Sys.mk lam (cubeM (p j)) fun _ => sepPhi (n j) (quadU 1)).FF =
        (Sys.mk lam (prodMG (p j) lam Vpm mupm 0) fun _ => sepPhi (n j) (Loss.quad 1).u).FF := fun j => by
      rw [cubeM_eq_prodMG (p j) lam]; rfl
    simp_rw [hF_eq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Upper bound from `upper_interior` at `numean 0`
    have hup := upper_interior hα hV hU hℓ hlam hs hb
      (fun ℓ' h => thm_matrix_typeall_a hV hU hα h hlam hs)
      (fun ℓ' h => lem_usc hV hU hα hlam h)
      (fun H hH => lem_huber hH hlam)
      numean0_int (gder_of_gtype hV hU numean0_int) hcv0
      (G := 0) continuousOn_const (Gb := 0) (fun _ _ => by simp) hε
    simp only [Pi.zero_apply, zero_div, add_zero, Snu_numean0_eq_Scube hα hlam] at hup
    -- Lower bound from `lower_types` + `thm_matrix_typeall_a` + `Scube ≤ Snu`
    have hlo1 := lower_types hα hV hU hℓ hlam (fun H hH => lem_huber hH hlam)
      (G := 0) (Gb := 0) (fun _ _ => by simp) hs (by linarith : 0 < ε / 3)
    have hlo2 := thm_matrix_typeall_a hV hU hα hℓ hlam hs (ε / 3) (by linarith)
    have hlo : ∀ᶠ j in atTop, r - ε <
        (Sys.mk lam (prodMG (p j) lam Vpm mupm 0) fun _ => sepPhi (n j) (Loss.quad 1).u).FF := by
      filter_upwards [hlo1, hlo2] with j ⟨ν, hν, hle⟩ hA'
      have hS := hA' ν hν
      have hSc : (r : EReal) ≤ Snu α lam Vpm mupm (.quad 1) ν := hr ▸ Scube_le_Snu hα hlam (hν.mem (hs.pos j).2)
      have htot := hSc.trans hS
      have htot' := EReal.coe_le_coe_iff.1 htot
      simp only [Pi.zero_apply, mul_zero, add_zero] at hle
      linarith
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hup.and hlo)
    exact ⟨J, fun j hj => by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hJ j hj).2], by linarith [(hJ j hj).1]⟩⟩
  -- Zero-temperature limit of `Scube α lam` and `EgsV`
  have hzero : ∃ L0 : ℝ, 0 ≤ L0 ∧ Tendsto (fun lam => (Scube α lam).toReal) atTop (𝓝 L0) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) Vpm (quadU 1) 0) atTop (𝓝 L0) := by
    obtain ⟨a, b, ha, hb', hcont, hab⟩ := Loss.bound hℓ
    have hSB : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ j, SBSet (n j) (p j) Vpm mupm (quadU 1) a b := fun hs j =>
      ⟨(hs.pos j).1, (hs.pos j).2, hV, ha, hb', hcont, hab _⟩
    set K0 := 2 / α * log 2
    have hK0 : 0 ≤ K0 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    have hX : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ lam > 0, ∀ᶠ j in atTop,
        EgsV (n j) (p j) Vpm (quadU 1) 0 ≤ (Sys.mk lam (cubeM (p j)) fun _ => sepPhi (n j) (quadU 1)).FF ∧
        (Sys.mk lam (cubeM (p j)) fun _ => sepPhi (n j) (quadU 1)).FF ≤ EgsV (n j) (p j) Vpm (quadU 1) 0 + K0 / lam := by
      intro n p hs lam hlam
      filter_upwards [p_div_n_le hα hs] with j hj
      obtain ⟨e1, e2⟩ := FFG_exchange (hSB hs j) hlam (G := 0) (Gb := 0) (fun _ _ => by simp)
      have hmin : (univ.inf' (univ_nonempty_iff.2 ⟨⟨0, hV.ne⟩⟩) mupm) = 1 / 2 := by
        refine le_antisymm (Finset.inf'_le mupm (mem_univ 0)) ?_
        refine Finset.le_inf' _ _ fun x _ => by simp [mupm]
      have hlog : -log (1 / 2 : ℝ) = log 2 := by rw [one_div, Real.log_inv, neg_neg]
      rw [hmin, hlog] at e2
      rw [cubeM_eq_prodMG (p j) lam]
      refine ⟨e1, e2.trans ?_⟩
      have hlog0 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj hlog0) hlam.le
      linarith
    set sv : ℝ → ℝ := fun lam => (Scube α lam).toReal
    have hkey : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ lam > 0, ∀ η > 0, ∀ᶠ j in atTop,
        |EgsV (n j) (p j) Vpm (quadU 1) 0 - sv lam| ≤ K0 / lam + η := by
      intro n p hs lam hlam η hη
      filter_upwards [hX hs lam hlam, (Metric.tendsto_nhds.1 ((hsoft lam hlam).2.2 hs)) η hη] with j hj hj'
      rw [Real.dist_eq, abs_lt] at hj'
      rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
    obtain ⟨n₀, p₀, hs₀⟩ := exists_sizes hα
    have hcl : ∀ lam > 0, ∀ lam' > 0, |sv lam - sv lam'| ≤ K0 / lam + K0 / lam' := by
      intro lam hlam lam' hlam'
      refine le_of_forall_pos_lt_add fun η hη => ?_
      obtain ⟨j, hj1, hj2⟩ := ((hkey hs₀ lam hlam (η / 3) (by linarith)).and
        (hkey hs₀ lam' hlam' (η / 3) (by linarith))).exists
      have := abs_sub_le (sv lam) (EgsV (n₀ j) (p₀ j) Vpm (quadU 1) 0) (sv lam')
      rw [abs_sub_comm] at hj1
      linarith
    have hcau : CauchySeq fun N : ℕ => sv (N + 1) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * K0 / ε)
      refine ⟨N, fun N' hN' => ?_⟩
      rw [Real.dist_eq]
      have hpos : (0 : ℝ) < N + 1 := by positivity
      have hpos' : (0 : ℝ) < N' + 1 := by positivity
      have h := hcl (N' + 1) hpos' (N + 1) hpos
      have hle : (N : ℝ) + 1 ≤ N' + 1 := by exact_mod_cast Nat.add_le_add_right hN' 1
      have h1 : K0 / ((N' : ℝ) + 1) ≤ K0 / ((N : ℝ) + 1) := div_le_div_of_nonneg_left hK0 hpos hle
      have h2 : K0 / ((N : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ hpos]
        have : 2 * K0 / ε < N + 1 := by linarith
        rw [div_lt_iff₀ hε] at this; linarith
      push_cast at h
      linarith
    obtain ⟨L0, hL0⟩ := cauchySeq_tendsto_of_complete hcau
    have hsvL : ∀ lam > 0, |sv lam - L0| ≤ K0 / lam := by
      intro lam hlam
      have hlim : Tendsto (fun N : ℕ => |sv lam - sv ((N : ℝ) + 1)|) atTop (𝓝 |sv lam - L0|) :=
        (tendsto_const_nhds.sub hL0).abs
      have hb2 : Tendsto (fun N : ℕ => K0 / lam + K0 / ((N : ℝ) + 1)) atTop (𝓝 (K0 / lam + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      rw [add_zero] at hb2
      exact le_of_tendsto_of_tendsto' hlim hb2 fun N => hcl lam hlam _ (by positivity)
    have hEgs : ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) Vpm (quadU 1) 0) atTop (𝓝 L0) := by
      intro n p hs
      rw [Metric.tendsto_atTop]
      intro ε hε
      set lam := 4 * K0 / ε + 1
      have hl0 : 0 < lam := by positivity
      have hKl : K0 / lam < ε / 4 := by
        rw [div_lt_iff₀ hl0]
        have : 4 * K0 / ε * ε = 4 * K0 := by field_simp
        nlinarith
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hkey hs lam hl0 (ε / 4) (by linarith))
      refine ⟨J, fun j hj => ?_⟩
      rw [Real.dist_eq]
      have := abs_sub_le (EgsV (n j) (p j) Vpm (quadU 1) 0) (sv lam) L0
      linarith [hJ j hj, hsvL lam hl0]
    have hL0_nn : 0 ≤ L0 := by
      refine ge_of_tendsto (hEgs hs₀) (Eventually.of_forall fun j => ?_)
      have h1 := (vcube_var_and_sq (hs₀.pos j).1 (hs₀.pos j).2).2.2.1
      have h2 : 0 ≤ ∫ X, vcube X ^ 2 ∂Xlaw (n₀ j) (p₀ j) := integral_nonneg fun _ => sq_nonneg _
      linarith
    have hsvT : Tendsto sv atTop (𝓝 L0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨2 * K0 / ε + 1, fun lam hlam => ?_⟩
      have hl0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (hsvL lam hl0) ?_
      rw [div_lt_iff₀ hl0]
      have : 2 * K0 / ε < lam := by linarith
      rw [div_lt_iff₀ hε] at this; nlinarith
    exact ⟨L0, hL0_nn, hsvT, hEgs⟩
  obtain ⟨L0, hL0_nn, hSc_lim, hEgs_lim⟩ := hzero
  set L := √(2 * L0)
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨hsoft, L, (Real.continuous_sqrt.tendsto (2 * L0)).comp (hSc_lim.const_mul 2), fun {n p} hs => ?_⟩
  have hn_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
    have h2 : ∀ᶠ j in atTop, α / 2 * (p j : ℝ) ≤ (n j : ℝ) := by
      filter_upwards [hs.ratio.eventually (lt_mem_nhds (half_lt_self hα))] with j hj
      have hp' : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
      rw [lt_div_iff₀ hp'] at hj; linarith
    have h3 : Tendsto (fun j => α / 2 * (p j : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hs.tend).const_mul_atTop (half_pos hα)
    exact tendsto_atTop_mono' atTop h2 h3
  have hvar0 : Tendsto (fun j => ∫ X, (vcube X - ∫ Y, vcube Y ∂Xlaw (n j) (p j)) ^ 2 ∂Xlaw (n j) (p j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _)
      (fun j => (vcube_var_and_sq (hs.pos j).1 (hs.pos j).2).2.2.2) ?_
    have := ((tendsto_inv_atTop_zero.comp hn_top).const_mul 4).mul_const (exp (1 / 2))
    simpa using this
  have hsq_lim : Tendsto (fun j => ∫ X, vcube X ^ 2 ∂Xlaw (n j) (p j)) atTop (𝓝 (2 * L0)) := by
    have heq : ∀ j, ∫ X, vcube X ^ 2 ∂Xlaw (n j) (p j) = 2 * EgsV (n j) (p j) Vpm (quadU 1) 0 := fun j =>
      (vcube_var_and_sq (hs.pos j).1 (hs.pos j).2).2.2.1
    simp_rw [heq]
    exact (hEgs_lim hs).const_mul 2
  have hmean_sq : ∀ j, (∫ X, vcube X ∂Xlaw (n j) (p j)) ^ 2 =
      ∫ X, vcube X ^ 2 ∂Xlaw (n j) (p j) - ∫ X, (vcube X - ∫ Y, vcube Y ∂Xlaw (n j) (p j)) ^ 2 ∂Xlaw (n j) (p j) := by
    intro j
    obtain ⟨h1, h2, -, -⟩ := vcube_var_and_sq (hs.pos j).1 (hs.pos j).2
    have hprob := isProb_Xlaw (n j) (p j)
    set m0 := ∫ Y, vcube Y ∂Xlaw (n j) (p j)
    have e : (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => (vcube X - m0) ^ 2) =
        fun X => vcube X ^ 2 - 2 * m0 * vcube X + m0 ^ 2 := by
      funext X; ring
    have h12 : Integrable (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => vcube X ^ 2 - 2 * m0 * vcube X) (Xlaw (n j) (p j)) :=
      h2.sub (h1.const_mul (2 * m0))
    have hvar_eq : ∫ X, (vcube X - m0) ^ 2 ∂Xlaw (n j) (p j) =
        ∫ X, vcube X ^ 2 ∂Xlaw (n j) (p j) - 2 * m0 * ∫ X, vcube X ∂Xlaw (n j) (p j) + m0 ^ 2 := by
      rw [e, integral_add h12 (integrable_const (m0 ^ 2)), integral_sub h2 (h1.const_mul (2 * m0)),
        integral_const_mul, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [hvar_eq]
    simp only [m0]; ring
  have hmean_lim : Tendsto (fun j => ∫ X, vcube X ∂Xlaw (n j) (p j)) atTop (𝓝 L) := by
    have hms : Tendsto (fun j => (∫ X, vcube X ∂Xlaw (n j) (p j)) ^ 2) atTop (𝓝 (2 * L0)) := by
      simp_rw [hmean_sq]
      simpa using hsq_lim.sub hvar0
    have hrt := (Real.continuous_sqrt.tendsto (2 * L0)).comp hms
    refine hrt.congr fun j => ?_
    exact Real.sqrt_sq (integral_nonneg fun X => vcube_nonneg X)
  -- `L²` convergence gives convergence in probability by Chebyshev
  have hL2 : Tendsto (fun j => ∫ X, (vcube X - L) ^ 2 ∂Xlaw (n j) (p j)) atTop (𝓝 0) := by
    have heq : ∀ j, ∫ X, (vcube X - L) ^ 2 ∂Xlaw (n j) (p j) =
        ∫ X, (vcube X - ∫ Y, vcube Y ∂Xlaw (n j) (p j)) ^ 2 ∂Xlaw (n j) (p j) +
        (∫ Y, vcube Y ∂Xlaw (n j) (p j) - L) ^ 2 := by
      intro j
      obtain ⟨h1, h2, -, -⟩ := vcube_var_and_sq (hs.pos j).1 (hs.pos j).2
      have hprob := isProb_Xlaw (n j) (p j)
      set m0 := ∫ Y, vcube Y ∂Xlaw (n j) (p j)
      have e1 : (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => (vcube X - L) ^ 2) =
          fun X => (vcube X - m0) ^ 2 + 2 * (m0 - L) * (vcube X - m0) + (m0 - L) ^ 2 := by
        funext X; ring
      have hv_int : Integrable (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => (vcube X - m0) ^ 2) (Xlaw (n j) (p j)) := by
        have e2 : (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => (vcube X - m0) ^ 2) =
            fun X => vcube X ^ 2 - 2 * m0 * vcube X + m0 ^ 2 := by
          funext X; ring
        rw [e2]; exact (h2.sub (h1.const_mul (2 * m0))).add (integrable_const _)
      have hlin : ∫ X, (vcube X - m0) ∂Xlaw (n j) (p j) = 0 := by
        rw [integral_sub h1 (integrable_const _), integral_const]
        simp [m0]
      have hsub : Integrable (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => vcube X - m0) (Xlaw (n j) (p j)) :=
        h1.sub (integrable_const m0)
      have hmid : Integrable (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ =>
          (vcube X - m0) ^ 2 + 2 * (m0 - L) * (vcube X - m0)) (Xlaw (n j) (p j)) :=
        hv_int.add (hsub.const_mul (2 * (m0 - L)))
      rw [e1, integral_add hmid (integrable_const ((m0 - L) ^ 2)),
        integral_add hv_int (hsub.const_mul (2 * (m0 - L))),
        integral_const_mul, hlin, mul_zero, add_zero, integral_const]
      simp [m0]
    simp_rw [heq]
    have hdiff : Tendsto (fun j => (∫ Y, vcube Y ∂Xlaw (n j) (p j) - L) ^ 2) atTop (𝓝 0) := by
      have h1 := (hmean_lim.sub (tendsto_const_nhds (x := L))).pow 2
      simpa using h1
    simpa using hvar0.add hdiff
  refine ⟨hmean_lim, hL2, fun η hη => ?_⟩
  refine squeeze_zero (fun j => measureReal_nonneg) (fun j => ?_) (by simpa using hL2.const_mul (η ^ 2)⁻¹)
  obtain ⟨h1, h2, -, -⟩ := vcube_var_and_sq (hs.pos j).1 (hs.pos j).2
  have hprob := isProb_Xlaw (n j) (p j)
  have hint : Integrable (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => (vcube X - L) ^ 2) (Xlaw (n j) (p j)) := by
    have e : (fun X : Matrix (Fin (n j)) (Fin (p j)) ℝ => (vcube X - L) ^ 2) =
        fun X => vcube X ^ 2 - 2 * L * vcube X + L ^ 2 := by
      funext X; ring
    rw [e]; exact (h2.sub (h1.const_mul (2 * L))).add (integrable_const _)
  set S : Set (Matrix (Fin (n j)) (Fin (p j)) ℝ) := {X | η < |vcube X - L|}
  have hms : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_vcube.sub continuous_const).abs.measurable
  have hmark : η ^ 2 * (Xlaw (n j) (p j)).real S ≤ ∫ X, (vcube X - L) ^ 2 ∂Xlaw (n j) (p j) := by
    calc η ^ 2 * (Xlaw (n j) (p j)).real S
        = ∫ X, (S.indicator fun _ => η ^ 2) X ∂Xlaw (n j) (p j) := by
          rw [MeasureTheory.integral_indicator hms, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ X, (vcube X - L) ^ 2 ∂Xlaw (n j) (p j) := by
          refine integral_mono ((integrable_const _).indicator hms) hint fun X => ?_
          by_cases hX : X ∈ S
          · rw [Set.indicator_of_mem hX, ← sq_abs (vcube X - L)]
            exact pow_le_pow_left₀ hη.le hX.le 2
          · rw [Set.indicator_of_notMem hX]
            exact sq_nonneg _
  rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hη), mul_comm]
  exact hmark

/-- **`thm:cubelimit`** (ground state on the hypercube):
`lim E V₁/n = lim_{λ→∞} √(2𝒮^cube(λ))`, `V₁/n` converges to the same limit in mean square and in probability, and at finite `λ` the soft
minimum of `½|Xσ|²` converges to `𝒮^cube(λ)`. -/
theorem thm_cubelimit {α : ℝ} (hα : 0 < α) :
    (∀ lam > 0, Scube α lam ≠ ⊤ ∧ Scube α lam ≠ ⊥ ∧ ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => (Sys.mk lam (cubeM (p j)) fun _ => sepPhi (n j) (quadU 1)).FF) atTop
        (𝓝 (Scube α lam).toReal)) ∧
    ∃ L : ℝ, Tendsto (fun lam => √(2 * (Scube α lam).toReal)) atTop (𝓝 L) ∧ ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => ∫ X, vcube X ∂Xlaw (n j) (p j)) atTop (𝓝 L) ∧
      Tendsto (fun j => ∫ X, (vcube X - L) ^ 2 ∂Xlaw (n j) (p j)) atTop (𝓝 0) ∧
      ConvProb (fun j => Xlaw (n j) (p j)) (fun _ X => vcube X) L := by
  obtain ⟨C, hb⟩ := thm_matrix_typeall_b hα (ℓ := .quad (1 : KM 1)) Matrix.PosDef.one
  exact thm_cubelimit_of hα (C := C) (fun {m V μ} => hb)

end GaussianComparison.Cascade
