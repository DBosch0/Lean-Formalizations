/-
Paper V, `sec:cav-end` (Steps 1–2): `z`-averaging, telescoping `p → ∞`, and passing `r → ∞`
for the perturbed cavity model (`B : CavB k m` with `U3` loss and positive `c`).

* Section 1: Exact identities for `vInc`, `nuStar`, and `IsDPsi` on step paths (`neg_vInc_div_le`,
  `nuStar_stp`, `isFstar_stp_nuR`, `L1d_dpsiF_stp`).
* Section 2: `z`-averaging on `[1, 2]^{ZI}`, uniform increment bound `|Fe(p+1) - Fe(p)| ≤ C_inc`,
  and telescoping `p → ∞` to extract step-`r` objects (`extract_step_r`).
* Section 3: Passing `r → ∞` via Helly (`helly_QP`), Bolzano–Weierstrass on the simplex, and
  `grad_max_tendsto` (`cav_limit_c`).
-/
import GaussianComparison.Cascade.CavLoc
import GaussianComparison.Cascade.GTypeC
import GaussianComparison.Cascade.Usc

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter Topology
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m r p t : ℕ} {B : CavB k m}

/-! ### Section 1: Exact algebraic identities on step paths -/

section StepIdent

lemma sum_nu_Ux {νb : Fin m → ℝ} (hν : νb ∈ stdSimplex ℝ (Fin m)) :
    ∑ x : Fin m, νb x * Ux B νb x = B.Ups νb := by
  unfold Ux CavB.Ups
  simp_rw [mul_left_comm (νb _) B.vk, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : ∀ x : Fin m, νb x * ((νb a - B.ν a) ^ 2 + 2 * (νb a - B.ν a) * (ix x a - νb a)) =
      νb x * (νb a - B.ν a) ^ 2 + 2 * (νb a - B.ν a) * (νb x * ix x a - νb x * νb a) := fun x => by ring
  simp_rw [e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hν.2, one_mul]
  have eix : ∑ x : Fin m, νb x * ix x a = νb a := by
    rw [Finset.sum_eq_single a]
    · simp [ix]
    · intro x _ hx; simp [ix, hx]
    · intro h; exact (h (mem_univ _)).elim
  rw [eix, sub_self, mul_zero, add_zero]

lemma fE_simp (Sb Hb' : KM k) (νb : Fin m → ℝ) (x : Fin m) :
    fE B r Sb Hb' νb x = -(B.lam / 2) * (B.α * (B.V x ⬝ᵥ (Hb' *ᵥ B.V x))) +
      1 / 2 * (B.lam ^ 2 * B.α * (B.V x ⬝ᵥ (Sb *ᵥ B.V x))) - Ux B νb x := by
  unfold fE fN bdN
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  ring

lemma sum_nu_quad (M : KM k) (νb : Fin m → ℝ) :
    ∑ x : Fin m, νb x * (B.V x ⬝ᵥ (M *ᵥ B.V x)) = frob M (Qty B.V νb) := by
  calc ∑ x : Fin m, νb x * (B.V x ⬝ᵥ (M *ᵥ B.V x))
      = ∑ x : Fin m, ∑ a : Fin k, ∑ b : Fin k, νb x * (B.V x a * (M a b * B.V x b)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [dotProduct, mulVec, Finset.mul_sum]
    _ = ∑ a : Fin k, ∑ x : Fin m, ∑ b : Fin k, νb x * (B.V x a * (M a b * B.V x b)) := Finset.sum_comm
    _ = ∑ a : Fin k, ∑ b : Fin k, ∑ x : Fin m, νb x * (B.V x a * (M a b * B.V x b)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = frob M (Qty B.V νb) := by
          unfold frob Qty
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring

lemma sum_nu_fE {νb : Fin m → ℝ} (hν : νb ∈ stdSimplex ℝ (Fin m)) (Sb Hb' : KM k) :
    ∑ x : Fin m, νb x * fE B r Sb Hb' νb x =
      -(B.lam / 2) * (B.α * frob Hb' (Qty B.V νb)) +
      1 / 2 * (B.lam ^ 2 * B.α * frob Sb (Qty B.V νb)) - B.Ups νb := by
  simp_rw [fE_simp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ x : Fin m, νb x * (-(B.lam / 2) * (B.α * (B.V x ⬝ᵥ (Hb' *ᵥ B.V x)))) =
      -(B.lam / 2) * (B.α * frob Hb' (Qty B.V νb)) := by
    rw [← sum_nu_quad, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x : Fin m, νb x * (1 / 2 * (B.lam ^ 2 * B.α * (B.V x ⬝ᵥ (Sb *ᵥ B.V x)))) =
      1 / 2 * (B.lam ^ 2 * B.α * frob Sb (Qty B.V νb)) := by
    rw [← sum_nu_quad, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, sum_nu_Ux hν]

lemma vOld_eq_sum_fE {νb : Fin m → ℝ} (hν : νb ∈ stdSimplex ℝ (Fin m)) (ℓ : ℕ → KM k) (Sb Hb' : KM k)
    (ρ : ℕ → KM k) :
    vOld B r ℓ Sb Hb' ρ (Qty B.V νb) =
      ∑ x : Fin m, νb x * fE B r Sb Hb' νb x + B.Ups νb -
      (B.lam ^ 2 * B.α / 2) * ipP (stp r ℓ) (stp r ρ) := by
  have hip : ipP (stp r ℓ) (stp r ρ) = dl r * ∑ l ∈ range (r + 1), frob (ℓ l) (ρ l) :=
    integral_floor (fun l => frob (ℓ l) (ρ l)) r
  rw [sum_nu_fE hν, hip]
  unfold vOld
  rw [← Finset.mul_sum]
  ring

/-- Upper bound on `-(λ α)⁻¹ vInc` in terms of `gnu`, `ipP`, and `TinQ` on step paths. -/
theorem neg_vInc_div_le (hB : B.OK) (hr : 1 ≤ r) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb')
    {νb : Fin m → ℝ} (hν : νb ∈ stdSimplex ℝ (Fin m)) {ρ : ℕ → KM k} (hρ : MonoT r ρ)
    (hρQ : (Qty B.V νb - ρ r).PosSemidef) :
    -(B.lam * B.α)⁻¹ * vInc B r ℓ Sb Hb' νb ρ (Qty B.V νb) ≤
      (B.α * B.lam)⁻¹ * (gnu B.V B.μ νb (stp r (qN B r ℓ)) + B.Ups νb) -
      B.lam / 2 * ipP (stp r ℓ) (stp r ρ) + TinQ B.lam B.u (Qty B.V νb) (stp r ρ) := by
  have hlam := hB.hlam
  have hα := hB.hα
  have hqM : MonoT r (qN B r ℓ) := qN_mono hB hR
  have hpsi_eq : psiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) =
      psiF B.V B.μ (fE B r Sb Hb' νb) (stp r (qN B r ℓ)) :=
    ((lem_functionals_a_psi hB.hV hB.hU (fE B r Sb Hb' νb)).1 r (qN B r ℓ) hqM).symm
  have hpsi_le : psiF B.V B.μ (fE B r Sb Hb' νb) (stp r (qN B r ℓ)) + ∑ x, νb x * fE B r Sb Hb' νb x ≤
      gnu B.V B.μ νb (stp r (qN B r ℓ)) := by
    have := ((lem_gtype_b hB.hV hB.hU (fE B r Sb Hb' νb) (stp_QP hqM)).2 νb hν).1
    linarith
  have htin_eq : TinStep B.lam B.u (Qty B.V νb) r ρ = TinQ B.lam B.u (Qty B.V νb) (stp r ρ) :=
    (TinExt.tinQ_stp hB.hu.lipschitzWith hlam hρ hρQ).symm
  have hvO := vOld_eq_sum_fE (B := B) (r := r) hν ℓ Sb Hb' ρ
  have hv : -(B.lam * B.α)⁻¹ * vInc B r ℓ Sb Hb' νb ρ (Qty B.V νb) =
      (B.α * B.lam)⁻¹ * (psiF B.V B.μ (fE B r Sb Hb' νb) (stp r (qN B r ℓ)) +
        ∑ x, νb x * fE B r Sb Hb' νb x + B.Ups νb) -
      B.lam / 2 * ipP (stp r ℓ) (stp r ρ) + TinQ B.lam B.u (Qty B.V νb) (stp r ρ) := by
    unfold vInc
    rw [hpsi_eq, htin_eq, hvO]
    field_simp [hlam.ne', hα.ne']; ring
  rw [hv]
  have hpos : 0 ≤ (B.α * B.lam)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add_right hpsi_le (B.Ups νb)) hpos
  linarith

/-- On a step path `stp r q`, `nuStar V μ f (stp r q)` agrees identically with `nuR V μ r q f`. -/
lemma nuStar_stp {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q : ℕ → KM k} (hq : MonoT r q) (x : Fin m) :
    nuStar V μ f (stp r q) x = nuR V μ r q f (ind x) := by
  have hqP : stp r q ∈ QP k := stp_QP hq
  have hpsi : ∀ f', psiF V μ f' (stp r q) = -phR V μ r q f' := fun f' => by
    rw [(lem_functionals_a_psi hV hU f').1 r q hq]; rfl
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ ε > 0,
      s * (nuR V μ r q f (ind x) - nuStar V μ f (stp r q) x) ≤ exp (2 * ε) - 1 := by
    intro s hs ε hε
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    set h : Fin m → ℝ := fun y => s * ε * ind x y
    have hc : ∀ y, |h y| ≤ ε := fun y => (abs_ind_le x (s * ε) y).trans
      (by rw [abs_mul, habs, one_mul, abs_of_pos hε])
    have b1 := phR_bracket hV hU q f h hc (r := r)
    have b2 := psiF_bracket hV hU hqP f h hc
    rw [hpsi f, hpsi (f + h)] at b2
    have e1 : ∑ y, h y * nuR V μ r q f (ind y) = s * ε * nuR V μ r q f (ind x) := by
      simpa [h, mul_comm] using sum_ind_mul x (s * ε) (fun y => nuR V μ r q f (ind y))
    have e2 : ∑ y, h y * nuStar V μ f (stp r q) y = s * ε * nuStar V μ f (stp r q) x := by
      simpa [h, mul_comm] using sum_ind_mul x (s * ε) (nuStar V μ f (stp r q))
    have e3 : ∑ y, |h y| = ε := by
      simpa [h, abs_mul, habs, abs_of_pos hε] using sum_abs_ind x (s * ε)
    have hdiff : -phR V μ r q f - -phR V μ r q (f + h) = phR V μ r q (f + h) - phR V μ r q f := by ring
    rw [hdiff, e2, e3] at b2
    have hbr1 : s * ε * nuR V μ r q f (ind x) ≤ phR V μ r q (f + h) - phR V μ r q f := by
      have := b1.1; rwa [e1] at this
    have h4 : ε * (s * (nuR V μ r q f (ind x) - nuStar V μ f (stp r q) x)) ≤ ε * (exp (2 * ε) - 1) := by
      nlinarith [hbr1, b2.2]
    exact le_of_mul_le_mul_left h4 hε
  have hle : ∀ s : ℝ, s = 1 ∨ s = -1 → s * (nuR V μ r q f (ind x) - nuStar V μ f (stp r q) x) ≤ 0 := fun s hs => by
    by_contra hcon; push Not at hcon
    obtain ⟨ε, hε, heε⟩ := exp_small _ hcon
    linarith [key s hs ε hε]
  linarith [hle 1 (Or.inl rfl), hle (-1) (Or.inr rfl)]

/-- On a step path, `f` is a maximiser (`IsFstar`) for `nuR V μ r q f`. -/
lemma isFstar_stp_nuR {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q : ℕ → KM k} (hq : MonoT r q) :
    IsFstar V μ (fun x => nuR V μ r q f (ind x)) (stp r q) f := by
  have hqP : stp r q ∈ QP k := stp_QP hq
  have hnu : (fun x => nuR V μ r q f (ind x)) = nuStar V μ f (stp r q) :=
    funext fun x => (nuStar_stp hV hU f hq x).symm
  rw [hnu]
  obtain ⟨hmem, hopt⟩ := lem_gtype_b hV hU f hqP
  have heq : psiF V μ f (stp r q) + ∑ x, nuStar V μ f (stp r q) x * f x = gnu V μ (nuStar V μ f (stp r q)) (stp r q) := by
    have := (hopt (nuStar V μ f (stp r q)) hmem).2.2 rfl
    linarith
  refine isMaxOn_univ_iff.2 fun f' => ?_
  have hle := le_gnu hV hU hmem hqP f'
  linarith

/-- On a step path, `dpsiF` agrees with `stp r (dpsiStep ...)` in `L¹`. -/
lemma L1d_dpsiF_stp {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q : ℕ → KM k} (hq : MonoT r q) :
    L1d (stp r (dpsiStep V μ f r q)) (dpsiF V μ f (stp r q)) = 0 := by
  have h1 := isDPsi_stp hV hU f hq
  have h2 := isDPsi_dpsiF hV hU f (stp_QP hq)
  have hW1 := QLe.wpath h1.1
  have hW2 := QLe.wpath h2.1
  have hle : L1d (stp r (dpsiStep V μ f r q)) (dpsiF V μ f (stp r q)) ≤ 0 := by
    have htri : ∀ R : ℕ, L1d (stp r (dpsiStep V μ f r q)) (dpsiF V μ f (stp r q)) ≤
        L1d (stp R (dpsiStep V μ f R (smp R (stp r q)))) (stp r (dpsiStep V μ f r q)) +
        L1d (stp R (dpsiStep V μ f R (smp R (stp r q)))) (dpsiF V μ f (stp r q)) := fun R => by
      have htr : trK (dpsiStep V μ f R (smp R (stp r q)) R) ≤ trK (1 : KM k) := by
        have h := (dpsiStep_mono (r := R) hV hU f (smp R (stp r q))).2.trace_nonneg
        rw [Matrix.trace_sub] at h
        simp only [trK, Matrix.trace, Matrix.diag] at h ⊢; linarith
      have hWR : WPath (stp R (dpsiStep V μ f R (smp R (stp r q)))) (trK (1 : KM k)) :=
        (WPath.stp (dpsiStep_mono (r := R) hV hU f (smp R (stp r q))).1).mono_T htr
      have := hW1.L1d_tri hWR hW2
      rwa [L1d_comm (stp r (dpsiStep V μ f r q)) (stp R (dpsiStep V μ f R (smp R (stp r q))))] at this
    have ht : Tendsto (fun R => L1d (stp R (dpsiStep V μ f R (smp R (stp r q)))) (stp r (dpsiStep V μ f r q)) +
        L1d (stp R (dpsiStep V μ f R (smp R (stp r q)))) (dpsiF V μ f (stp r q))) atTop (𝓝 (0 + 0)) :=
      h1.2.add h2.2
    rw [add_zero] at ht
    exact ge_of_tendsto' ht htri
  exact le_antisymm hle (L1d_nonneg _ _)

end StepIdent

/-! ### Section 2: `z`-averaging, uniform increment bound, and telescoping `p → ∞` -/

section ZAvg

/-- 1D uniform probability measure on `[1, 2]`. -/
def μ12 : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)

instance : IsProbabilityMeasure μ12 := ⟨by
  simp [μ12, Real.volume_Icc]⟩

/-- Product uniform probability measure on `[1, 2]^{ZI k m t}`. -/
def μZ (k m t : ℕ) : Measure (ZPar k m t) := Measure.pi fun _ : ZI k m t => μ12

instance : IsProbabilityMeasure (μZ k m t) := by unfold μZ; infer_instance

lemma ae_μZ_Icc : ∀ᵐ z ∂μZ k m t, ∀ i : ZI k m t, z i ∈ Set.Icc (1 : ℝ) 2 := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (μZ k m t) μ12 :=
    measurePreserving_eval (fun _ : ZI k m t => μ12) i
  have h1 : ∀ᵐ x ∂μ12, x ∈ Set.Icc (1 : ℝ) 2 := ae_restrict_mem measurableSet_Icc
  exact hmp.quasiMeasurePreserving.ae h1

lemma Z3_of_Icc {z : ZPar k m t} (hz : ∀ i, z i ∈ Set.Icc (1 : ℝ) 2) : Z3 z := fun i =>
  abs_le.2 ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩

lemma Z3_upd_of_Icc {z : ZPar k m t} (hz : ∀ i, z i ∈ Set.Icc (1 : ℝ) 2) (i : ZI k m t)
    {v : ℝ} (hv0 : 0 ≤ v) (hv3 : v ≤ 3) : Z3 (Function.update z i v) := fun j => by
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [Function.update_of_ne hj]; exact Z3_of_Icc hz j

/-- Re-sampling coordinate `i` preserves `μZ`. -/
private lemma mp_update_μZ (i : ZI k m t) :
    MeasurePreserving (fun q : ℝ × ZPar k m t => Function.update q.2 i q.1)
      (μ12.prod (μZ k m t)) (μZ k m t) := by
  have hn : 0 < Fintype.card (ZI k m t) := Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set σ : Fin (N + 1) ≃ ZI k m t := (Fintype.equivFinOfCardEq hN).symm
  set j₀ : Fin (N + 1) := σ.symm i
  set e1 := MeasurableEquiv.piCongrLeft (fun _ : ZI k m t => ℝ) σ
  have mp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin (N + 1) => μ12) (μZ k m t) :=
    measurePreserving_piCongrLeft (fun _ : ZI k m t => μ12) σ
  set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) j₀
  have mp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin (N + 1) => μ12)
      (μ12.prod (Measure.pi fun _ : Fin N => μ12)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ12) j₀
  have mpf := (MeasurePreserving.id μ12).prod (mp2.comp mp1.symm)
  have mpt : MeasurePreserving (fun q : ℝ × (ℝ × (Fin N → ℝ)) => (q.1, q.2.2))
      (μ12.prod (μ12.prod (Measure.pi fun _ : Fin N => μ12)))
      (μ12.prod (Measure.pi fun _ : Fin N => μ12)) :=
    (MeasurePreserving.id μ12).prod measurePreserving_snd
  have hcomp := (mp1.comp mp2.symm).comp (mpt.comp mpf)
  have heq : (e1 ∘ e2.symm) ∘ (fun q : ℝ × (ℝ × (Fin N → ℝ)) => (q.1, q.2.2)) ∘
      Prod.map id (e2 ∘ e1.symm) = (fun q : ℝ × ZPar k m t => Function.update q.2 i q.1) := by
    funext q j
    simp only [Function.comp_apply, Prod.map_apply, id_eq, e1, e2, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.piFinSuccAbove_symm_apply,
      MeasurableEquiv.piFinSuccAbove_apply]
    by_cases hj : j = i
    · subst hj; simp [Function.update_self, j₀]
    · rw [Function.update_of_ne hj]
      have hne : σ.symm j ≠ j₀ := fun h => hj (σ.symm.injective h)
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
      have h1 : σ (j₀.succAbove l) = j := by rw [hl, σ.apply_symm_apply]
      simp [← hl, MeasurableEquiv.piCongrLeft, Fin.removeNth, Equiv.piCongrLeft_symm_apply, h1]
  rwa [← heq]

/-- 1D averaged second difference of a Lipschitz function on `[0, 3]` is `≤ 2 L y²`. -/
lemma avg_second_diff_le {g : ℝ → ℝ} {L y : ℝ} (hL : 0 ≤ L) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 3, ∀ b ∈ Set.Icc (0 : ℝ) 3, |g a - g b| ≤ L * |a - b|) :
    ∫ u, (g (u + y) + g (u - y) - 2 * g u) ∂μ12 ≤ 2 * L * y ^ 2 := by
  have hc : ContinuousOn g (Set.Icc (0 : ℝ) 3) := by
    rw [Metric.continuousOn_iff]
    intro a ha ε hε
    refine ⟨ε / (L + 1), by positivity, fun b hb hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    refine (hg b hb a ha).trans_lt ?_
    have : L * |b - a| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hab.le hL
    have hlt : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hi_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 → IntervalIntegrable g volume a b := fun a b ha hab hb =>
    (hc.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have h12 : ∀ f : ℝ → ℝ, ∫ u, f u ∂μ12 = ∫ u in (1 : ℝ)..2, f u := fun f => by
    unfold μ12
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [h12]
  have hp_int : IntervalIntegrable (fun u => g (u + y)) volume 1 2 := by
    simpa using (hi_sub (1 + y) (2 + y) (by linarith) (by linarith) (by linarith)).comp_add_right y
  have hm_int : IntervalIntegrable (fun u => g (u - y)) volume 1 2 := by
    have := (hi_sub (1 - y) (2 - y) (by linarith) (by linarith) (by linarith)).comp_add_right (-y)
    simpa [sub_eq_add_neg] using this
  have h0_int : IntervalIntegrable g volume 1 2 := hi_sub 1 2 (by norm_num) (by norm_num) (by norm_num)
  have e_split : ∫ u in (1 : ℝ)..2, (g (u + y) + g (u - y) - 2 * g u) =
      ((∫ u in (1 : ℝ)..2, g (u + y)) - ∫ u in (1 : ℝ)..2, g u) +
      ((∫ u in (1 : ℝ)..2, g (u - y)) - ∫ u in (1 : ℝ)..2, g u) := by
    rw [intervalIntegral.integral_sub (hp_int.add hm_int) (h0_int.const_mul 2),
      intervalIntegral.integral_add hp_int hm_int, intervalIntegral.integral_const_mul]
    ring
  rw [e_split]
  have e_p : (∫ u in (1 : ℝ)..2, g (u + y)) - ∫ u in (1 : ℝ)..2, g u =
      (∫ u in (2 : ℝ)..(2 + y), g u) - ∫ u in (1 : ℝ)..(1 + y), g u := by
    rw [intervalIntegral.integral_comp_add_right g y]
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub (1 + y) 2 (by linarith) (by linarith) (by norm_num))
      (hi_sub 2 (2 + y) (by norm_num) (by linarith) (by linarith))
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub 1 (1 + y) (by norm_num) (by linarith) (by linarith))
      (hi_sub (1 + y) 2 (by linarith) (by linarith) (by norm_num))
    linarith
  have e_m : (∫ u in (1 : ℝ)..2, g (u - y)) - ∫ u in (1 : ℝ)..2, g u =
      (∫ u in (1 - y)..(1 : ℝ), g u) - ∫ u in (2 - y)..(2 : ℝ), g u := by
    have : ∫ u in (1 : ℝ)..2, g (u - y) = ∫ u in (1 - y)..(2 - y), g u := by
      simpa [sub_eq_add_neg] using intervalIntegral.integral_comp_add_right g (-y) (a := 1) (b := 2)
    rw [this]
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub (1 - y) 1 (by linarith) (by linarith) (by norm_num))
      (hi_sub 1 (2 - y) (by norm_num) (by linarith) (by linarith))
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_sub 1 (2 - y) (by norm_num) (by linarith) (by linarith))
      (hi_sub (2 - y) 2 (by linarith) (by linarith) (by norm_num))
    linarith
  rw [e_p, e_m]
  have hi_2 : IntervalIntegrable (fun u => g (u + 2)) volume 0 y := by
    simpa [add_comm] using (hi_sub 2 (2 + y) (by norm_num) (by linarith) (by linarith)).comp_add_right 2
  have hi_2m : IntervalIntegrable (fun u => g (u + (2 - y))) volume 0 y := by
    simpa [show y + (2 - y) = 2 by ring] using
      (hi_sub (2 - y) 2 (by linarith) (by linarith) (by norm_num)).comp_add_right (2 - y)
  have hi_1m : IntervalIntegrable (fun u => g (u + (1 - y))) volume 0 y := by
    simpa [show y + (1 - y) = 1 by ring] using
      (hi_sub (1 - y) 1 (by linarith) (by linarith) (by norm_num)).comp_add_right (1 - y)
  have hi_1 : IntervalIntegrable (fun u => g (u + 1)) volume 0 y := by
    simpa [add_comm] using (hi_sub 1 (1 + y) (by norm_num) (by linarith) (by linarith)).comp_add_right 1
  have e_s1 : (∫ u in (2 : ℝ)..(2 + y), g u) - ∫ u in (2 - y)..(2 : ℝ), g u =
      ∫ u in (0 : ℝ)..y, (g (u + 2) - g (u + (2 - y))) := by
    have s1 := intervalIntegral.integral_comp_add_right g 2 (a := 0) (b := y)
    have s2 := intervalIntegral.integral_comp_add_right g (2 - y) (a := 0) (b := y)
    simp only [zero_add, add_comm y 2, show y + (2 - y) = 2 by ring] at s1 s2
    rw [← s1, ← s2, intervalIntegral.integral_sub hi_2 hi_2m]
  have e_s2 : (∫ u in (1 - y)..(1 : ℝ), g u) - ∫ u in (1 : ℝ)..(1 + y), g u =
      ∫ u in (0 : ℝ)..y, (g (u + (1 - y)) - g (u + 1)) := by
    have s1 := intervalIntegral.integral_comp_add_right g (1 - y) (a := 0) (b := y)
    have s2 := intervalIntegral.integral_comp_add_right g 1 (a := 0) (b := y)
    simp only [zero_add, add_comm y 1, show y + (1 - y) = 1 by ring] at s1 s2
    rw [← s1, ← s2, intervalIntegral.integral_sub hi_1m hi_1]
  have hsum_eq : ((∫ u in (2 : ℝ)..(2 + y), g u) - ∫ u in (1 : ℝ)..(1 + y), g u) +
      ((∫ u in (1 - y)..(1 : ℝ), g u) - ∫ u in (2 - y)..(2 : ℝ), g u) =
      (∫ u in (0 : ℝ)..y, (g (u + 2) - g (u + (2 - y)))) +
      ∫ u in (0 : ℝ)..y, (g (u + (1 - y)) - g (u + 1)) := by
    rw [← e_s1, ← e_s2]; ring
  rw [hsum_eq]
  have hb1 : ∫ u in (0 : ℝ)..y, (g (u + 2) - g (u + (2 - y))) ≤ L * y ^ 2 := by
    calc ∫ u in (0 : ℝ)..y, (g (u + 2) - g (u + (2 - y)))
        ≤ ∫ _u in (0 : ℝ)..y, (L * y) := intervalIntegral.integral_mono_on hy0.le (hi_2.sub hi_2m) intervalIntegrable_const fun u hu => by
          have := (abs_le.1 (hg (u + 2) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (u + (2 - y)) ⟨by linarith [hu.1], by linarith [hu.2]⟩)).2
          rwa [show u + 2 - (u + (2 - y)) = y by ring, abs_of_pos hy0] at this
      _ = L * y ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hb2 : ∫ u in (0 : ℝ)..y, (g (u + (1 - y)) - g (u + 1)) ≤ L * y ^ 2 := by
    calc ∫ u in (0 : ℝ)..y, (g (u + (1 - y)) - g (u + 1))
        ≤ ∫ _u in (0 : ℝ)..y, (L * y) := intervalIntegral.integral_mono_on hy0.le (hi_1m.sub hi_1) intervalIntegrable_const fun u hu => by
          have := (abs_le.1 (hg (u + (1 - y)) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (u + 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩)).2
          rwa [show u + (1 - y) - (u + 1) = -y by ring, abs_neg, abs_of_pos hy0] at this
      _ = L * y ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  linarith

/-- Continuity of `z ↦ Fe B r T z s p` on `{z | Z3 z}` (from `Fe_lip`). -/
lemma Fe_lip_all [hB : Fact B.OK] (hr : 1 ≤ r) (hp : 0 < p) (hs : SOK s p)
    {z z' : ZPar k m t} (hz : Z3 z) (hz' : Z3 z') :
    |Fe B r T z' s p - Fe B r T z s p| ≤ 6 * (p : ℝ) ^ (3 / 4 : ℝ) * ∑ i : ZI k m t, |z' i - z i| := by
  have hFx : ∀ {w : ZPar k m t}, Z3 w → Integrable (Fx B r T w s p) (B.Q p) := fun {_} _ =>
    (Fx_Q_int (B := B) hr hs).1
  -- Telescope one coordinate at a time over `Finset.univ : Finset (ZI k m t)`
  suffices h : ∀ S : Finset (ZI k m t),
      |Fe B r T (fun i => if i ∈ S then z' i else z i) s p - Fe B r T z s p| ≤
        6 * (p : ℝ) ^ (3 / 4 : ℝ) * ∑ i ∈ S, |z' i - z i| by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    set w : ZPar k m t := fun i => if i ∈ S then z' i else z i
    have hw : Z3 w := fun i => by dsimp only [w]; split_ifs; exact hz' i; exact hz i
    have heq : (fun i => if i ∈ insert a S then z' i else z i) = Function.update w a (z' a) := by
      funext i; by_cases hi : i = a
      · subst hi; simp
      · simp [w, hi]
    have hw' : Z3 (Function.update w a (z' a)) := fun i => by
      by_cases hi : i = a
      · subst hi; rw [Function.update_self]; exact hz' i
      · rw [Function.update_of_ne hi]; exact hw i
    have hstep := Fe_lip (B := B) (r := r) (T := T) (z := w) (s := s) (C := 0) hr hp hs hFx a hw (z' a) hw'
    have hwa : w a = z a := by simp [w, ha]
    rw [hwa] at hstep
    rw [heq, Finset.sum_insert ha, mul_add]
    have := abs_sub_le (Fe B r T (Function.update w a (z' a)) s p) (Fe B r T w s p) (Fe B r T z s p)
    linarith

lemma Fe_continuousOn_Icc [hB : Fact B.OK] (hr : 1 ≤ r) (hp : 0 < p) (hs : SOK s p) :
    ContinuousOn (fun z : ZPar k m t => Fe B r T z s p) (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 3) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  set L : ℝ := 6 * (p : ℝ) ^ (3 / 4 : ℝ) * Fintype.card (ZI k m t) + 1
  have hL : 0 < L := by positivity
  refine ⟨ε / L, by positivity, fun z' hz' hdist => ?_⟩
  have hZ : Z3 z := fun i => abs_le.2 ⟨by linarith [(hz i (Set.mem_univ _)).1], by linarith [(hz i (Set.mem_univ _)).2]⟩
  have hZ' : Z3 z' := fun i => abs_le.2 ⟨by linarith [(hz' i (Set.mem_univ _)).1], by linarith [(hz' i (Set.mem_univ _)).2]⟩
  rw [Real.dist_eq]
  refine (Fe_lip_all hr hp hs hZ hZ').trans_lt ?_
  have hsum : ∑ i : ZI k m t, |z' i - z i| ≤ Fintype.card (ZI k m t) * dist z' z := by
    calc ∑ i : ZI k m t, |z' i - z i|
        ≤ ∑ _i : ZI k m t, dist z' z := Finset.sum_le_sum fun i _ => by
          simpa [Real.dist_eq] using dist_le_pi_dist z' z i
      _ = Fintype.card (ZI k m t) * dist z' z := by simp
  have h1 : 6 * (p : ℝ) ^ (3 / 4 : ℝ) * ∑ i : ZI k m t, |z' i - z i| ≤
      (6 * (p : ℝ) ^ (3 / 4 : ℝ) * Fintype.card (ZI k m t)) * dist z' z := by
    have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 6 * (p : ℝ) ^ (3 / 4 : ℝ) by positivity)
    linarith
  have h2 : (6 * (p : ℝ) ^ (3 / 4 : ℝ) * Fintype.card (ZI k m t)) * dist z' z < L * (ε / L) := by
    have hlt1 : 6 * (p : ℝ) ^ (3 / 4 : ℝ) * Fintype.card (ZI k m t) < L := by linarith
    have hd0 : 0 ≤ dist z' z := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_left hdist hL]
  rw [mul_div_cancel₀ _ hL.ne'] at h2
  exact lt_of_le_of_lt h1 h2

lemma Fe_integrable_μZ [hB : Fact B.OK] (hr : 1 ≤ r) (hp : 0 < p) (hs : SOK s p) :
    Integrable (fun z : ZPar k m t => Fe B r T z s p) (μZ k m t) := by
  have h0 : Z3 (0 : ZPar k m t) := fun _ => by simp
  have hm : AEStronglyMeasurable (fun z : ZPar k m t => Fe B r T z s p) (μZ k m t) := by
    have hsub : Set.pi Set.univ (fun _ : ZI k m t => Set.Icc (1 : ℝ) 2) ⊆
        Set.pi Set.univ (fun _ : ZI k m t => Set.Icc (0 : ℝ) 3) :=
      Set.pi_mono fun _ _ _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc := (Fe_continuousOn_Icc (B := B) (r := r) (T := T) hr hp hs).mono hsub
    have hme : ∀ᵐ z ∂μZ k m t, z ∈ Set.pi Set.univ (fun _ : ZI k m t => Set.Icc (1 : ℝ) 2) :=
      ae_μZ_Icc.mono fun z hz i _ => hz i
    have hmeas_set : MeasurableSet (Set.pi Set.univ fun _ : ZI k m t => Set.Icc (1 : ℝ) 2) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    exact (hc.aestronglyMeasurable hmeas_set).mono_measure (by
      rw [Measure.restrict_eq_self_of_ae_mem hme])
  refine (integrable_const (|Fe B r T 0 s p| + 6 * (p : ℝ) ^ (3 / 4 : ℝ) * (3 * Fintype.card (ZI k m t)))).mono' hm ?_
  filter_upwards [ae_μZ_Icc] with z hz
  rw [Real.norm_eq_abs]
  have h1 := Fe_lip_all (B := B) (r := r) (T := T) hr hp hs h0 (Z3_of_Icc hz)
  simp only [Pi.zero_apply] at h1
  have h2 : ∑ i : ZI k m t, |z i - 0| ≤ 3 * Fintype.card (ZI k m t) := by
    calc ∑ i : ZI k m t, |z i - 0|
        ≤ ∑ _i : ZI k m t, (3 : ℝ) := Finset.sum_le_sum fun i _ => by
          simpa using Z3_of_Icc hz i
      _ = 3 * Fintype.card (ZI k m t) := by simp [mul_comm]
  have h3 := abs_sub_abs_le_abs_sub (Fe B r T z s p) (Fe B r T 0 s p)
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * (p : ℝ) ^ (3 / 4 : ℝ) by positivity)
  linarith

/-- Averaged second difference of `Fe` along coordinate `i` over `μZ`. -/
lemma integral_Fe_second_diff_le [hB : Fact B.OK] (hr : 1 ≤ r) (hp : 0 < p) (hs : SOK s p)
    (i : ZI k m t) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Integrable (fun z : ZPar k m t =>
      Fe B r T (Function.update z i (z i + y)) s p +
      Fe B r T (Function.update z i (z i - y)) s p - 2 * Fe B r T z s p) (μZ k m t) ∧
    ∫ z : ZPar k m t, (Fe B r T (Function.update z i (z i + y)) s p +
      Fe B r T (Function.update z i (z i - y)) s p - 2 * Fe B r T z s p) ∂μZ k m t ≤
      12 * (p : ℝ) ^ (3 / 4 : ℝ) * y ^ 2 := by
  have hFx : ∀ {w : ZPar k m t}, Z3 w → Integrable (Fx B r T w s p) (B.Q p) := fun {_} _ =>
    (Fx_Q_int (B := B) hr hs).1
  set F : ZPar k m t → ℝ := fun z =>
    Fe B r T (Function.update z i (z i + y)) s p +
    Fe B r T (Function.update z i (z i - y)) s p - 2 * Fe B r T z s p
  have hF_cont : ContinuousOn F (Set.pi Set.univ fun _ => Set.Icc (1 : ℝ) 2) := by
    have hsub : Set.pi Set.univ (fun _ : ZI k m t => Set.Icc (1 : ℝ) 2) ⊆
        Set.pi Set.univ (fun _ : ZI k m t => Set.Icc (0 : ℝ) 3) :=
      Set.pi_mono fun _ _ _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc0 := (Fe_continuousOn_Icc (B := B) (r := r) (T := T) hr hp hs)
    have hupd_c : ∀ d : ℝ, Continuous fun z : ZPar k m t => Function.update z i (z i + d) := fun d =>
      continuous_pi fun j => by
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact (continuous_apply j).add continuous_const
        · simp only [Function.update_of_ne hj]; exact continuous_apply j
    have hm_p : Set.MapsTo (fun z : ZPar k m t => Function.update z i (z i + y))
        (Set.pi Set.univ fun _ => Set.Icc (1 : ℝ) 2) (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 3) := fun z hz j _ => by
      dsimp only
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ⟨by linarith [(hz j (Set.mem_univ _)).1], by linarith [(hz j (Set.mem_univ _)).2]⟩
      · rw [Function.update_of_ne hj]; exact ⟨by linarith [(hz j (Set.mem_univ _)).1], by linarith [(hz j (Set.mem_univ _)).2]⟩
    have hm_m : Set.MapsTo (fun z : ZPar k m t => Function.update z i (z i + (-y)))
        (Set.pi Set.univ fun _ => Set.Icc (1 : ℝ) 2) (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 3) := fun z hz j _ => by
      dsimp only
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ⟨by linarith [(hz j (Set.mem_univ _)).1], by linarith [(hz j (Set.mem_univ _)).2]⟩
      · rw [Function.update_of_ne hj]; exact ⟨by linarith [(hz j (Set.mem_univ _)).1], by linarith [(hz j (Set.mem_univ _)).2]⟩
    have hp_c := hc0.comp (hupd_c y).continuousOn hm_p
    have hm_c : ContinuousOn (fun z => Fe B r T (Function.update z i (z i - y)) s p)
        (Set.pi Set.univ fun _ => Set.Icc (1 : ℝ) 2) :=
      (hc0.comp (hupd_c (-y)).continuousOn hm_m).congr fun z _ => by simp [sub_eq_add_neg]
    exact (hp_c.add hm_c).sub (continuousOn_const.mul (hc0.mono hsub))
  have hF_bd : ∀ z : ZPar k m t, (∀ j, z j ∈ Set.Icc (1 : ℝ) 2) → |F z| ≤ 12 * (p : ℝ) ^ (3 / 4 : ℝ) * y := fun z hz => by
    have hZ := Z3_of_Icc hz
    have hZp := Z3_upd_of_Icc hz i (v := z i + y) (by linarith [(hz i).1]) (by linarith [(hz i).2])
    have hZm := Z3_upd_of_Icc hz i (v := z i - y) (by linarith [(hz i).1]) (by linarith [(hz i).2])
    have hp1 := Fe_lip (B := B) (r := r) (T := T) (z := z) (s := s) (C := 0) hr hp hs hFx i hZ (z i + y) hZp
    have hm1 := Fe_lip (B := B) (r := r) (T := T) (z := z) (s := s) (C := 0) hr hp hs hFx i hZ (z i - y) hZm
    simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hy0] at hp1 hm1
    have e : F z = (Fe B r T (Function.update z i (z i + y)) s p - Fe B r T z s p) +
        (Fe B r T (Function.update z i (z i - y)) s p - Fe B r T z s p) := by simp only [F]; ring
    rw [e]; linarith [abs_add_le (Fe B r T (Function.update z i (z i + y)) s p - Fe B r T z s p)
      (Fe B r T (Function.update z i (z i - y)) s p - Fe B r T z s p)]
  have hF_int : Integrable F (μZ k m t) := by
    have hme : ∀ᵐ z ∂μZ k m t, z ∈ Set.pi Set.univ (fun _ : ZI k m t => Set.Icc (1 : ℝ) 2) :=
      ae_μZ_Icc.mono fun z hz j _ => hz j
    have hm : AEStronglyMeasurable F (μZ k m t) :=
      (hF_cont.aestronglyMeasurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).mono_measure
        (by rw [Measure.restrict_eq_self_of_ae_mem hme])
    exact (integrable_const (12 * (p : ℝ) ^ (3 / 4 : ℝ) * y)).mono' hm
      (ae_μZ_Icc.mono fun z hz => by rw [Real.norm_eq_abs]; exact hF_bd z hz)
  refine ⟨hF_int, ?_⟩
  have hmp := mp_update_μZ (k := k) (m := m) (t := t) i
  have hF_prod : Integrable (fun q : ℝ × ZPar k m t => F (Function.update q.2 i q.1)) (μ12.prod (μZ k m t)) :=
    (hmp.integrable_comp hF_int.aestronglyMeasurable).2 hF_int
  have e_fub : ∫ z, F z ∂μZ k m t = ∫ z, ∫ u, F (Function.update z i u) ∂μ12 ∂μZ k m t := by
    rw [← mp_int hmp hF_int.aestronglyMeasurable, integral_prod_symm _ hF_prod]
  rw [e_fub]
  have hle_z : ∀ᵐ z ∂μZ k m t, ∫ u, F (Function.update z i u) ∂μ12 ≤ 12 * (p : ℝ) ^ (3 / 4 : ℝ) * y ^ 2 := by
    filter_upwards [ae_μZ_Icc] with z hz
    set g : ℝ → ℝ := fun u => Fe B r T (Function.update z i u) s p
    have hg : ∀ a ∈ Set.Icc (0 : ℝ) 3, ∀ b ∈ Set.Icc (0 : ℝ) 3,
        |g a - g b| ≤ (6 * (p : ℝ) ^ (3 / 4 : ℝ)) * |a - b| := fun a ha b hb => by
      have hZa := Z3_upd_of_Icc hz i (v := a) ha.1 ha.2
      have hZb := Z3_upd_of_Icc hz i (v := b) hb.1 hb.2
      have h1 := Fe_lip (B := B) (r := r) (T := T) (z := Function.update z i b) (s := s) (C := 0) hr hp hs hFx i hZb a
        (by simpa [Function.update_idem] using hZa)
      simpa [g, Function.update_idem, Function.update_self] using h1
    have heq_F : ∀ u : ℝ, F (Function.update z i u) = g (u + y) + g (u - y) - 2 * g u := fun u => by
      simp [F, g, Function.update_idem, Function.update_self]
    simp_rw [heq_F]
    have havg := avg_second_diff_le (by positivity) hy0 hy1 hg
    linarith
  have := integral_mono_ae hF_prod.integral_prod_right (integrable_const _) hle_z
  simpa using this

/-- Combined field-deviation upper bound `U_tot`: bounds BOTH `∫ eTI` and `(tp p)⁻¹ ∫ |Dz (.inr e) - E Dz|`,
and its `μZ`-average tends to `0` as `p → ∞`. -/
def Uterm (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (C : ℝ) (p : ℕ) (i : ZI k m t) (z : ZPar k m t) : ℝ :=
  let y : ℝ := (p : ℝ) ^ (-(1 / 8 : ℝ))
  let s : ℝ := scP (p + 1)
  2 * (((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ *
    (log 2 + (Fe B r T (Function.update z i (z i + y)) s p +
      Fe B r T (Function.update z i (z i - y)) s p - 2 * Fe B r T z s p) / 2 + 4 * (C * √(p : ℝ))))

def Utot (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (C : ℝ) (p : ℕ) (z : ZPar k m t) : ℝ :=
  ∑ i : ZI k m t, Uterm B r T C p i z

lemma Uterm_bounds [hB : Fact B.OK] (hr : 1 ≤ r) {C : ℝ}
    (hC : ∀ {p : ℕ} {s : ℝ} {z : ZPar k m t}, 0 < p → SOK s p → Z3 z →
      Integrable (Fx B r T z s p) (B.Q p) ∧
      Integrable (fun q : OX k p T => |logZT (muP p B.μ) (B.H r T z s q.1) q.2 - Fe B r T z s p|) (PO B T p) ∧
      ∫ q : OX k p T, |logZT (muP p B.μ) (B.H r T z s q.1) q.2 - Fe B r T z s p| ∂PO B T p ≤ C * √(p : ℝ))
    {p : ℕ} (hp : 0 < p) {z : ZPar k m t} (hz : ∀ i, z i ∈ Set.Icc (1 : ℝ) 2) :
    (∀ i : ZI k m t, 0 ≤ Uterm B r T C p i z) ∧
    (∫ ω, eTI B r T z (scP (p + 1)) p (nuB B r T z (scP (p + 1)) p) ω ∂PO B T p ≤ Utot B r T C p z) ∧
    (∀ e : Dir k × Fin t, (CavB.tp p)⁻¹ *
      ∫ x, ∫ c, |Dz B T (.inr e) x c - ∫ x, ∫ c, Dz B T (.inr e) x c ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p|
        ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p ≤ Utot B r T C p z) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : SOK (scP (p + 1)) p := (scale_facts (scP_facts hp).1).1
  set y : ℝ := (p : ℝ) ^ (-(1 / 8 : ℝ))
  have hy0 : 0 < y := Real.rpow_pos_of_pos hp' _
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
  have hZ : Z3 z := Z3_of_Icc hz
  have hZp : ∀ i, Z3 (Function.update z i (z i + y)) := fun i =>
    Z3_upd_of_Icc hz i (by linarith [(hz i).1]) (by linarith [(hz i).2])
  have hZm : ∀ i, Z3 (Function.update z i (z i - y)) := fun i =>
    Z3_upd_of_Icc hz i (by linarith [(hz i).1]) (by linarith [(hz i).2])
  have hC_p : ∀ {w : ZPar k m t}, Z3 w → Integrable (Fx B r T w (scP (p + 1)) p) (B.Q p) ∧
      Integrable (fun q : OX k p T => |logZT (muP p B.μ) (B.H r T w (scP (p + 1)) q.1) q.2 - Fe B r T w (scP (p + 1)) p|) (PO B T p) ∧
      ∫ q : OX k p T, |logZT (muP p B.μ) (B.H r T w (scP (p + 1)) q.1) q.2 - Fe B r T w (scP (p + 1)) p| ∂PO B T p ≤ C * √(p : ℝ) :=
    fun hw => hC hp hs hw
  have h_inl : ∀ a : Fin m,
      ∫ x, ∫ c, |typ c.2 a - nuB B r T z (scP (p + 1)) p a| ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p ≤
        Uterm B r T C p (.inl a) z := fun a => by
    have hfd := field_dev (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) hr hp hs hC_p (.inl a) hy0 hZ (hZp _) (hZm _)
    have hmean : ∫ x, ∫ c, Dz B T (.inl a) x c ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p = nuB B r T z (scP (p + 1)) p a := by
      have h1 := nuB_P2 (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hr a
      have h2 := PP_int (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hr
        (F := fun c _ => typ c.2 a) (A := 1) fun c _ => typ_abs c.2 a
      rw [h1, h2]
      refine integral_congr_ae ?_
      filter_upwards [Gs_prob (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hr] with ω hω
      unfold av2; simp [Dz, integral_const]
    rw [hmean] at hfd
    simpa [Dz, cf, Uterm, y] using hfd
  have h_inr : ∀ e : Dir k × Fin t,
      (CavB.tp p)⁻¹ * ∫ x, ∫ c, |Dz B T (.inr e) x c - ∫ x, ∫ c, Dz B T (.inr e) x c ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p|
        ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p ≤ Uterm B r T C p (.inr e) z := fun e => by
    have hfd := field_dev (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) hr hp hs hC_p (.inr e) hy0 hZ (hZp _) (hZm _)
    have htp : 0 < CavB.tp p := by unfold CavB.tp; positivity
    have h1 := mul_le_mul_of_nonneg_left hfd (inv_pos.2 htp).le
    refine h1.trans (le_of_eq ?_)
    have hcf : cf k m t p (.inr e) = CavB.tp p := rfl
    rw [hcf]; unfold Uterm
    have hsq : CavB.tp p * (CavB.tp p * y) = (p : ℝ) ^ (3 / 4 : ℝ) * y := by
      rw [← mul_assoc, ← pow_two, tp_sq]
    have hinv : (CavB.tp p)⁻¹ * (CavB.tp p * y)⁻¹ = ((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ := by
      rw [← mul_inv, hsq]
    set X : ℝ := log 2 + (Fe B r T (Function.update z (Sum.inr e) (z (Sum.inr e) + y)) (scP (p + 1)) p +
        Fe B r T (Function.update z (Sum.inr e) (z (Sum.inr e) - y)) (scP (p + 1)) p -
        2 * Fe B r T z (scP (p + 1)) p) / 2 + 4 * (C * √(p : ℝ))
    calc (CavB.tp p)⁻¹ * (2 * ((CavB.tp p * y)⁻¹ * X))
        = 2 * (((CavB.tp p)⁻¹ * (CavB.tp p * y)⁻¹) * X) := by ring
      _ = 2 * ((((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹) * X) := by rw [hinv]
  have hnn : ∀ i : ZI k m t, 0 ≤ Uterm B r T C p i z := fun i => by
    cases i with
    | inl a => exact le_trans (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _) (h_inl a)
    | inr e =>
      have htp : 0 ≤ (CavB.tp p)⁻¹ := by unfold CavB.tp; positivity
      exact le_trans (mul_nonneg htp (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)) (h_inr e)
  refine ⟨hnn, ?_, fun e => (h_inr e).trans (Finset.single_le_sum (fun i _ => hnn i) (mem_univ (Sum.inr e)))⟩
  -- `∫ eTI = ∑ a, ∫ ∫ |typ a - nuB a| ≤ ∑ a, Uterm (.inl a) ≤ Utot`
  have heTI_eq : ∫ ω, eTI B r T z (scP (p + 1)) p (nuB B r T z (scP (p + 1)) p) ω ∂PO B T p =
      ∑ a : Fin m, ∫ x, ∫ c, |typ c.2 a - nuB B r T z (scP (p + 1)) p a| ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p := by
    have hi_a : ∀ a : Fin m, Integrable (fun x : OX k p T => ∫ c, |typ c.2 a - nuB B r T z (scP (p + 1)) p a|
        ∂Gs B r T z (scP (p + 1)) p x) (PO B T p) := fun a =>
      (integrable_const (2 : ℝ)).mono'
        (meas_avg (F := fun (_ : OX k p T) (c : Cf r p m) => |typ c.2 a - nuB B r T z (scP (p + 1)) p a|) meas_Gs
          fun _ => measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; refine avg_le zero_le_two fun c => ?_
          rw [abs_abs]; have h1 := typ_abs c.2 a
          have h2 := simplex_01 (nuB_simplex (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hr hp) a
          have h3 : |nuB B r T z (scP (p + 1)) p a| ≤ 1 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
          linarith [abs_sub (typ c.2 a) (nuB B r T z (scP (p + 1)) p a)])
    rw [← integral_finsetSum Finset.univ fun a _ => hi_a a]
    refine integral_congr_ae ?_
    filter_upwards [Gs_prob (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hr] with ω hω
    unfold eTI
    exact integral_finsetSum Finset.univ fun a _ => av1_int (A := 2) fun c => by
      rw [abs_abs]; have h1 := typ_abs c.2 a
      have h2 := simplex_01 (nuB_simplex (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hr hp) a
      have h3 : |nuB B r T z (scP (p + 1)) p a| ≤ 1 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
      linarith [abs_sub (typ c.2 a) (nuB B r T z (scP (p + 1)) p a)]
  rw [heTI_eq]
  calc ∑ a : Fin m, ∫ x, ∫ c, |typ c.2 a - nuB B r T z (scP (p + 1)) p a| ∂Gs B r T z (scP (p + 1)) p x ∂PO B T p
      ≤ ∑ a : Fin m, Uterm B r T C p (.inl a) z := Finset.sum_le_sum fun a _ => h_inl a
    _ ≤ Utot B r T C p z := by
        unfold Utot; rw [Fintype.sum_sum_type]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hnn (.inr e))

/-- `∫ Utot ∂μZ` becomes arbitrarily small for large `p`. -/
lemma Utot_int_small [hB : Fact B.OK] (hr : 1 ≤ r) (C : ℝ) :
    (∀ p : ℕ, 0 < p → Integrable (Utot B r T C p) (μZ k m t)) ∧
    ∀ {ε : ℝ}, 0 < ε → ∃ P : ℕ, ∀ p ≥ P, 0 < p → ∫ z, Utot B r T C p z ∂μZ k m t ≤ ε := by
  have hint_term : ∀ (p : ℕ) (hp : 0 < p) (i : ZI k m t),
      Integrable (Uterm B r T C p i) (μZ k m t) ∧
      ∫ z, Uterm B r T C p i z ∂μZ k m t ≤
        2 * (log 2 * (p : ℝ) ^ (-(5 / 8 : ℝ)) + (6 + 4 * |C|) * (p : ℝ) ^ (-(1 / 8 : ℝ))) := fun p hp i => by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hs : SOK (scP (p + 1)) p := (scale_facts (scP_facts hp).1).1
    set y : ℝ := (p : ℝ) ^ (-(1 / 8 : ℝ))
    have hy0 : 0 < y := Real.rpow_pos_of_pos hp' _
    have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
    obtain ⟨hi_d, hle_d⟩ := integral_Fe_second_diff_le (B := B) (r := r) (T := T) (s := scP (p + 1)) hr hp hs i hy0 hy1
    have hi : Integrable (Uterm B r T C p i) (μZ k m t) :=
      ((((integrable_const _).add (hi_d.div_const 2)).add (integrable_const _)).const_mul _).const_mul 2
    refine ⟨hi, ?_⟩
    unfold Uterm
    have hadd1 := MeasureTheory.integral_add (μ := μZ k m t)
      (f := fun z => log 2 + (Fe B r T (Function.update z i (z i + y)) (scP (p + 1)) p +
          Fe B r T (Function.update z i (z i - y)) (scP (p + 1)) p - 2 * Fe B r T z (scP (p + 1)) p) / 2)
      (g := fun _ => 4 * (C * √(p : ℝ)))
      ((integrable_const _).add (hi_d.div_const 2)) (integrable_const _)
    have hadd2 := MeasureTheory.integral_add (μ := μZ k m t)
      (f := fun _ => log 2)
      (g := fun z => (Fe B r T (Function.update z i (z i + y)) (scP (p + 1)) p +
          Fe B r T (Function.update z i (z i - y)) (scP (p + 1)) p - 2 * Fe B r T z (scP (p + 1)) p) / 2)
      (integrable_const _) (hi_d.div_const 2)
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hadd1, hadd2,
      integral_div, integral_const, integral_const]
    simp only [probReal_univ, one_smul]
    have hcoeff : 0 ≤ ((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ := by positivity
    have h1 : log 2 + (∫ z, (Fe B r T (Function.update z i (z i + y)) (scP (p + 1)) p +
          Fe B r T (Function.update z i (z i - y)) (scP (p + 1)) p - 2 * Fe B r T z (scP (p + 1)) p) ∂μZ k m t) / 2 +
        4 * (C * √(p : ℝ)) ≤ log 2 + 6 * (p : ℝ) ^ (3 / 4 : ℝ) * y ^ 2 + 4 * (|C| * √(p : ℝ)) := by
      have hC_le : C * √(p : ℝ) ≤ |C| * √(p : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
      linarith
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hcoeff).trans (le_of_eq ?_)) zero_le_two
    have he1 : ((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ = (p : ℝ) ^ (-(5 / 8 : ℝ)) := by
      dsimp only [y]; rw [← Real.rpow_add hp', ← Real.rpow_neg hp'.le]; norm_num
    have he2 : ((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ * ((p : ℝ) ^ (3 / 4 : ℝ) * y ^ 2) = (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
      have hp34 : (p : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp' _).ne'
      dsimp only [y] at hy0 ⊢; field_simp [hp34, hy0.ne']
    have he3 : ((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ * √(p : ℝ) = (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [he1, Real.sqrt_eq_rpow, ← Real.rpow_add hp']; norm_num
    calc ((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ * (log 2 + 6 * (p : ℝ) ^ (3 / 4 : ℝ) * y ^ 2 + 4 * (|C| * √(p : ℝ)))
        = log 2 * ((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ + 6 * (((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ * ((p : ℝ) ^ (3 / 4 : ℝ) * y ^ 2)) +
          4 * |C| * (((p : ℝ) ^ (3 / 4 : ℝ) * y)⁻¹ * √(p : ℝ)) := by ring
      _ = _ := by rw [he2, he3, he1]; ring
  refine ⟨fun p hp => integrable_finsetSum Finset.univ fun i _ => (hint_term p hp i).1, fun {ε} hε => ?_⟩
  have hp_top : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(5 / 8 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp hp_top
  have t2 : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hp_top
  have h0 : Tendsto (fun p : ℕ => (Fintype.card (ZI k m t) : ℝ) *
      (2 * (log 2 * (p : ℝ) ^ (-(5 / 8 : ℝ)) + (6 + 4 * |C|) * (p : ℝ) ^ (-(1 / 8 : ℝ))))) atTop (𝓝 0) := by
    simpa using (((t1.const_mul (log 2)).add (t2.const_mul (6 + 4 * |C|))).const_mul 2).const_mul (Fintype.card (ZI k m t) : ℝ)
  obtain ⟨P, hP⟩ := eventually_atTop.1 (h0.eventually_lt_const hε)
  refine ⟨P, fun p hpP hp => ?_⟩
  unfold Utot
  rw [integral_finsetSum Finset.univ fun i _ => (hint_term p hp i).1]
  calc ∑ i : ZI k m t, ∫ z, Uterm B r T C p i z ∂μZ k m t
      ≤ ∑ _i : ZI k m t, (2 * (log 2 * (p : ℝ) ^ (-(5 / 8 : ℝ)) + (6 + 4 * |C|) * (p : ℝ) ^ (-(1 / 8 : ℝ)))) :=
        Finset.sum_le_sum fun i _ => (hint_term p hp i).2
    _ = (Fintype.card (ZI k m t) : ℝ) * (2 * (log 2 * (p : ℝ) ^ (-(5 / 8 : ℝ)) + (6 + 4 * |C|) * (p : ℝ) ^ (-(1 / 8 : ℝ)))) := by simp
    _ ≤ ε := (hP p hpP).le

private lemma abs_vInc_zero_le (B : CavB k m) [hB : Fact B.OK] {r : ℕ} (hr : 1 ≤ r) :
    |vInc B r (ℓB B r 0 0) (SbB B r 0 0) (HbB B r 0 0) 0 0 0| ≤
      (B.lam / 2 * B.α * ((k : ℝ) ^ 2 * B.L) + 1 / 2 * (B.lam ^ 2 * B.α * ((k : ℝ) ^ 2 * B.L ^ 2)) + B.vk * (3 * m)) +
      (k : ℝ) ^ 2 * (B.lam ^ 2 * B.α / 2 * (B.L ^ 2 + 2 * B.c)) + B.α * B.lam * |B.u 0| := by
  have hα := hB.out.hα
  have hlam := hB.out.hlam
  have hL := hB.out.hu.L0
  have hc0 := hB.out.hc.1
  have hvk := hB.out.hvk
  have hR0 := rowLim_B (B := B) (r := r) (ρ := 0) (Qd := 0) hr
  have hvO : vOld B r (ℓB B r 0 0) (SbB B r 0 0) (HbB B r 0 0) 0 0 = 0 := by simp [vOld, frob]
  have htin : TinStep B.lam B.u 0 r 0 = B.u 0 := by
    unfold TinStep
    have hlf : lfE (gaussV (E := Fin k) 1) (fun (ω : Branch (Fin k → ℝ) r) (ξ : Fin k → ℝ) =>
        -B.lam * B.u (wq (0 : ℕ → KM k) ω + msq (0 - (0 : ℕ → KM k) r) *ᵥ ξ)) = fun _ => -B.lam * B.u 0 := by
      funext ω; unfold lfE
      have hw : wq (0 : ℕ → KM k) ω = 0 := by
        unfold wq prevM; refine Finset.sum_eq_zero fun l _ => ?_
        split_ifs <;> simp [show msq (0 : KM k) = 0 from CFC.sqrt_zero]
      have hm0 : msq ((0 : KM k) - (0 : ℕ → KM k) r) = 0 := by simp [show msq (0 : KM k) = 0 from CFC.sqrt_zero]
      have hm0' : msq (0 : KM k) = 0 := CFC.sqrt_zero
      simp only [hw, hm0, hm0', Matrix.zero_mulVec, add_zero, neg_mul, integral_const, probReal_univ, one_smul, Real.log_exp]
    rw [hlf, casc_const expMom_gauss]
    field_simp [hlam.ne']
  set Mf : ℝ := B.lam / 2 * B.α * ((k : ℝ) ^ 2 * B.L) + 1 / 2 * (B.lam ^ 2 * B.α * ((k : ℝ) ^ 2 * B.L ^ 2)) + B.vk * (3 * m)
  have hfE_bd : ∀ x : Fin m, |fE B r (SbB B r 0 0) (HbB B r 0 0) 0 x| ≤ Mf := fun x => by
    rw [fE_simp]
    have h1 : |B.V x ⬝ᵥ (HbB B r 0 0 *ᵥ B.V x)| ≤ (k : ℝ) ^ 2 * B.L :=
      (quad_n1 (B := B) _ x).trans ((n1_le fun a b => hR0.bH a b).trans (le_of_eq (by ring)))
    have h2 : |B.V x ⬝ᵥ (SbB B r 0 0 *ᵥ B.V x)| ≤ (k : ℝ) ^ 2 * B.L ^ 2 :=
      (quad_n1 (B := B) _ x).trans ((n1_le fun a b => hR0.bS a b).trans (le_of_eq (by ring)))
    have h3 : |Ux B 0 x| ≤ B.vk * (3 * m) := by
      unfold Ux; rw [abs_mul, abs_of_nonneg hvk]
      refine mul_le_mul_of_nonneg_left ?_ hvk
      calc |∑ a : Fin m, ((0 - B.ν a) ^ 2 + 2 * (0 - B.ν a) * (ix x a - 0))|
          ≤ ∑ a : Fin m, |(0 - B.ν a) ^ 2 + 2 * (0 - B.ν a) * (ix x a - 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin m, (3 : ℝ) := Finset.sum_le_sum fun a _ => by
            have hν01 := simplex_01 hB.out.hν a
            have hix : ix x a = 0 ∨ ix x a = 1 := by unfold ix; split_ifs <;> simp
            rcases hix with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;> nlinarith
        _ = 3 * m := by simp [mul_comm]
    have ha1 : |-(B.lam / 2) * (B.α * (B.V x ⬝ᵥ (HbB B r 0 0 *ᵥ B.V x)))| ≤ B.lam / 2 * B.α * ((k : ℝ) ^ 2 * B.L) := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul, abs_of_pos hα]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hα.le) (show 0 ≤ B.lam / 2 by positivity)
      linarith
    have ha2 : |1 / 2 * (B.lam ^ 2 * B.α * (B.V x ⬝ᵥ (SbB B r 0 0 *ᵥ B.V x)))| ≤ 1 / 2 * (B.lam ^ 2 * B.α * ((k : ℝ) ^ 2 * B.L ^ 2)) := by
      rw [abs_mul, abs_of_pos (by positivity), abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    have h4 := abs_sub (-(B.lam / 2) * (B.α * (B.V x ⬝ᵥ (HbB B r 0 0 *ᵥ B.V x))) +
      1 / 2 * (B.lam ^ 2 * B.α * (B.V x ⬝ᵥ (SbB B r 0 0 *ᵥ B.V x)))) (Ux B 0 x)
    have h5 := abs_add_le (-(B.lam / 2) * (B.α * (B.V x ⬝ᵥ (HbB B r 0 0 *ᵥ B.V x))))
      (1 / 2 * (B.lam ^ 2 * B.α * (B.V x ⬝ᵥ (SbB B r 0 0 *ᵥ B.V x))))
    dsimp only [Mf]; linarith only [ha1, ha2, h3, h4, h5]
  have hpsi0 : |psiF B.V B.μ (fE B r (SbB B r 0 0) (HbB B r 0 0) 0) 0| ≤ Mf := by
    rw [psiF_zero hB.out.hV hB.out.hU, abs_neg]
    have hlo : exp (-Mf) ≤ ∑ x : Fin m, B.μ x * exp (fE B r (SbB B r 0 0) (HbB B r 0 0) 0 x) := by
      calc exp (-Mf) = ∑ x : Fin m, B.μ x * exp (-Mf) := by rw [← Finset.sum_mul, hB.out.hV.sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (exp_le_exp.2 (abs_le.1 (hfE_bd x)).1) (hB.out.hV.pos x).le
    have hhi : ∑ x : Fin m, B.μ x * exp (fE B r (SbB B r 0 0) (HbB B r 0 0) 0 x) ≤ exp Mf := by
      calc ∑ x : Fin m, B.μ x * exp (fE B r (SbB B r 0 0) (HbB B r 0 0) 0 x)
          ≤ ∑ x : Fin m, B.μ x * exp Mf := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (exp_le_exp.2 (abs_le.1 (hfE_bd x)).2) (hB.out.hV.pos x).le
        _ = exp Mf := by rw [← Finset.sum_mul, hB.out.hV.sum, one_mul]
    rw [abs_le]
    exact ⟨by rw [← Real.log_exp (-Mf)]; exact Real.log_le_log (exp_pos _) hlo,
      by rw [← Real.log_exp Mf]; exact Real.log_le_log (lt_of_lt_of_le (exp_pos _) hlo) hhi⟩
  have hq_mono := qN_mono hB.out hR0
  have hL1q : L1d (stp r (qN B r (ℓB B r 0 0))) 0 ≤ (k : ℝ) ^ 2 * (B.lam ^ 2 * B.α / 2 * (B.L ^ 2 + 2 * B.c)) := by
    have htr : trK (qN B r (ℓB B r 0 0) r) ≤ (k : ℝ) * (B.lam ^ 2 * B.α / 2 * (B.L ^ 2 + 2 * B.c)) := by
      simp only [trK, qN, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
      calc ∑ a : Fin k, B.lam ^ 2 * B.α / 2 * (ℓB B r 0 0 r a a + B.c * (1 + ↑r * dl r) * 1)
          ≤ ∑ _a : Fin k, (B.lam ^ 2 * B.α / 2 * (B.L ^ 2 + 2 * B.c)) := Finset.sum_le_sum fun a _ => by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 := (abs_le.1 (hR0.bℓ r le_rfl a a)).2
            have h2 : (r : ℝ) * dl r ≤ 1 := by unfold dl; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
            nlinarith
        _ = _ := by simp
    have h0le := L1d_zero_le (Q := qN B r (ℓB B r 0 0) r) ⟨stp_QP hq_mono, TinExt.stp_le hq_mono (by simp [Matrix.PosSemidef.zero])⟩
    have := mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg k)
    linarith
  have hpsi_eq := (lem_functionals_a_psi hB.out.hV hB.out.hU (fE B r (SbB B r 0 0) (HbB B r 0 0) 0)).1 r _ hq_mono
  have hpsi_lip := (lem_functionals_a_psi hB.out.hV hB.out.hU (fE B r (SbB B r 0 0) (HbB B r 0 0) 0)).2.2 _ (stp_QP hq_mono) 0 zero_mem_QP
  have hpsi_bd : |psiStep B.V B.μ (fE B r (SbB B r 0 0) (HbB B r 0 0) 0) r (qN B r (ℓB B r 0 0))| ≤
      Mf + (k : ℝ) ^ 2 * (B.lam ^ 2 * B.α / 2 * (B.L ^ 2 + 2 * B.c)) := by
    rw [← hpsi_eq]
    have := abs_sub_abs_le_abs_sub (psiF B.V B.μ (fE B r (SbB B r 0 0) (HbB B r 0 0) 0) (stp r (qN B r (ℓB B r 0 0))))
      (psiF B.V B.μ (fE B r (SbB B r 0 0) (HbB B r 0 0) 0) 0)
    linarith only [this, hpsi0, hpsi_lip, hL1q]
  unfold vInc; rw [hvO, htin, sub_zero]
  have ha : |-(psiStep B.V B.μ (fE B r (SbB B r 0 0) (HbB B r 0 0) 0) r (qN B r (ℓB B r 0 0))) - B.α * (B.lam * B.u 0)| ≤
      |psiStep B.V B.μ (fE B r (SbB B r 0 0) (HbB B r 0 0) 0) r (qN B r (ℓB B r 0 0))| + B.α * B.lam * |B.u 0| := by
    have := abs_sub (-psiStep B.V B.μ (fE B r (SbB B r 0 0) (HbB B r 0 0) 0) r (qN B r (ℓB B r 0 0))) (B.α * (B.lam * B.u 0))
    rw [abs_neg, abs_mul, abs_of_pos hα, abs_mul, abs_of_pos hlam] at this
    linarith only [this, show B.α * (B.lam * |B.u 0|) = B.α * B.lam * |B.u 0| by ring]
  linarith only [ha, hpsi_bd]

/-- Uniform increment bound `|Fe(p + 1, z) - Fe(p, z)| ≤ C_inc` via `main_inc` + `eCI_of_epsO` at `(ρ, Qd, νb) = (0, 0, 0)`. -/
lemma Fe_succ_abs_le (B : CavB k m) [hB : Fact B.OK] :
    ∃ C_inc : ℝ, 0 ≤ C_inc ∧ ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx), ∃ P_inc : ℕ,
      ∀ (z : ZPar k m t) {p : ℕ}, Z3 z → 0 < p → P_inc ≤ p →
        |Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p| ≤ C_inc := by
  have hα := hB.out.hα
  have hlam := hB.out.hlam
  have hL := hB.out.hu.L0
  have hc0 := hB.out.hc.1
  have hvk := hB.out.hvk
  obtain ⟨K1, hK1, hmi⟩ := main_inc B (ε := 1) one_pos
  obtain ⟨K2, hK2, P_e, heCI⟩ := eCI_of_epsO B (ε := 1) one_pos
  set Dt : ℝ := max (2 * (k : ℝ) ^ 2) (1 + K2 * (2 * (k : ℝ) ^ 2 + 1) + (m : ℝ))
  have hDt : 0 ≤ Dt := le_trans (by positivity) (le_max_left _ _)
  set C_v : ℝ := (B.lam / 2 * B.α * ((k : ℝ) ^ 2 * B.L) + 1 / 2 * (B.lam ^ 2 * B.α * ((k : ℝ) ^ 2 * B.L ^ 2)) + B.vk * (3 * m)) +
      (k : ℝ) ^ 2 * (B.lam ^ 2 * B.α / 2 * (B.L ^ 2 + 2 * B.c)) + B.α * B.lam * |B.u 0|
  have hCv : 0 ≤ C_v := by positivity
  refine ⟨1 + K1 * Dt + C_v, by positivity, fun {t r} hr T => ?_⟩
  obtain ⟨P0, hP0⟩ := hmi hr T
  refine ⟨max P0 P_e, fun z {p} hz hp hP => ?_⟩
  have hlim0 : LimOK r 1 (fun _ : Unit => (0 : ℝ)) (0 : ℕ → KM k) (0 : KM k) := by
    refine ⟨fun _ => by simp, monoT_zero, by simp [Matrix.PosSemidef.zero], fun _ _ _ _ => by simp, fun _ _ => by simp⟩
  have hR0 := rowLim_B (B := B) (r := r) (ρ := 0) (Qd := 0) hr
  have hs : SOK (scP (p + 1)) p := (scale_facts (scP_facts hp).1).1
  have hs1 : (scP (p + 1)) ^ 2 ≤ 1 := by
    have h1 := (scP_facts hp).1
    have h2 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    nlinarith [sq_nonneg (scP (p + 1))]
  have hepsO : epsO B r T z (scP (p + 1)) p 0 0 ≤ 2 * (k : ℝ) ^ 2 := by
    have hint := epsI_int (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hp
      (ρ := 0) (Qd := 0) (fun _ _ _ _ => by simp) (fun _ _ => by simp)
    have hpt : ∀ᵐ ω ∂PO B T p, epsI B r T z (scP (p + 1)) p 0 0 ω ≤ 2 * (k : ℝ) ^ 2 := by
      filter_upwards [Gs_prob (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) hr] with ω hω
      unfold epsI
      simp only [Pi.zero_apply, sub_zero]
      have hG : ∀ c c' : Cf r p m, |n1 (Gam B c.2 c'.2)| ≤ (k : ℝ) ^ 2 := fun c c' => by
        rw [abs_of_nonneg (n1_nonneg _)]
        refine (n1_le fun a b => Gam_abs hp c.2 c'.2 a b).trans (le_of_eq (by ring))
      have h1 : av2 (Gs B r T z (scP (p + 1)) p ω) (fun c c' => n1 (Gam B c.2 c'.2)) ≤ (k : ℝ) ^ 2 := by
        have hle := av2_le (G := Gs B r T z (scP (p + 1)) p ω) (A := (k : ℝ) ^ 2) (by positivity)
          hG (fun _ _ => by rw [abs_of_nonneg (by positivity)]) (fun c c' => (abs_le.1 (hG c c')).2)
        refine hle.trans (le_of_eq ?_)
        unfold av2; simp [integral_const]
      have h2 := (abs_le.1 (avg_le (G := Gs B r T z (scP (p + 1)) p ω) (A := (k : ℝ) ^ 2) (by positivity) fun c => hG c c)).2
      linarith only [h1, h2]
    rw [epsO]
    calc ∫ ω, epsI B r T z (scP (p + 1)) p 0 0 ω ∂PO B T p
        ≤ ∫ _ω, (2 * (k : ℝ) ^ 2) ∂PO B T p := integral_mono_ae hint (integrable_const _) hpt
      _ = 2 * (k : ℝ) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have heCI_b := heCI hr T z hz hp ((le_max_right _ _).trans hP) hlim0 (by positivity : (0 : ℝ) ≤ 2 * k ^ 2) hepsO
  have heTI_b : ∫ ω, eTI B r T z (scP (p + 1)) p 0 ω ∂PO B T p ≤ m := by
    have hi := eTI_int (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) (p := p) (νb := 0) fun _ => ⟨le_rfl, zero_le_one⟩
    have hpt : ∀ ω, eTI B r T z (scP (p + 1)) p 0 ω ≤ m := fun ω => by
      unfold eTI
      exact (abs_le.1 (avg_le (Nat.cast_nonneg m) fun c => by
        exact eTI_bd (νb := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) c.2)).2
    calc ∫ ω, eTI B r T z (scP (p + 1)) p 0 ω ∂PO B T p
        ≤ ∫ _ω, (m : ℝ) ∂PO B T p := integral_mono hi (integrable_const _) hpt
      _ = m := by rw [integral_const, probReal_univ, one_smul]
  have hi_CI : Integrable (eCI B r T z (scP (p + 1)) p (ℓB B r 0 0) (SbB B r 0 0) (HbB B r 0 0)) (PO B T p) :=
    eCI_int (B := B) hR0 hs hs1
  have hi_TI : Integrable (eTI B r T z (scP (p + 1)) p 0) (PO B T p) :=
    eTI_int (B := B) (νb := 0) fun _ => ⟨le_rfl, zero_le_one⟩
  have hD : ∫ ω, (eCI B r T z (scP (p + 1)) p (ℓB B r 0 0) (SbB B r 0 0) (HbB B r 0 0) ω +
      eTI B r T z (scP (p + 1)) p 0 ω) ∂PO B T p ≤ Dt := by
    rw [MeasureTheory.integral_add hi_CI hi_TI]
    have hp1 : ((p : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ p by positivity])
    have hle1 : 1 + K2 * (2 * (k : ℝ) ^ 2 + ((p : ℝ) + 1)⁻¹) + (m : ℝ) ≤ 1 + K2 * (2 * (k : ℝ) ^ 2 + 1) + (m : ℝ) := by
      nlinarith
    exact ((add_le_add heCI_b heTI_b).trans hle1).trans (le_max_right _ _)
  have hmain := (hP0 z hz hp ((le_max_left _ _).trans hP) hR0 (fun _ => ⟨le_rfl, zero_le_one⟩) hlim0 hDt hD
    (hepsO.trans (le_max_left _ _))).1
  rw [show (fun _ : Fin m => (0 : ℝ)) = 0 from rfl] at hmain
  have hv_bd : |vInc B r (ℓB B r 0 0) (SbB B r 0 0) (HbB B r 0 0) 0 0 0| ≤ C_v := abs_vInc_zero_le B hr
  have htri := abs_sub_abs_le_abs_sub (Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p)
    (vInc B r (ℓB B r 0 0) (SbB B r 0 0) (HbB B r 0 0) 0 0 0)
  linarith only [hmain, hv_bd, htri]

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ Finset.Ico a b, (f (p + 1) - f p) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ q hq ih => rw [Finset.sum_Ico_succ_top hq, ih]; ring

/-- Auxiliary telescoping selection lemma: given a nonneg integrable `U(p, z)` whose `μZ`-average is small
and an upper bound on the telescoped sum `Fe(p_hi, z) - Fe(P₁, z)`, find `(p, z)` with BOTH `U(p, z) ≤ η`
and `Fe(p + 1, z) - Fe(p, z) ≤ target + target_err`. -/
private lemma telescope_pick [hB : Fact B.OK] (hr : 1 ≤ r) {t : ℕ} (T : Fin t → DIdx)
    {C : ℝ} {P₁ p_hi : ℕ} (hP₁ : 0 < P₁) (hPlt : P₁ < p_hi)
    {target target_err C_inc M_tel η : ℝ} (hM : 0 < M_tel) (hη : 0 < η)
    (hUtot_nn : ∀ p, P₁ ≤ p → p < p_hi → ∀ z, (∀ i, z i ∈ Set.Icc (1 : ℝ) 2) → 0 ≤ Utot B r T C p z)
    (hUtot_int : ∀ p, P₁ ≤ p → p < p_hi → Integrable (Utot B r T C p) (μZ k m t))
    (hUtot_avg : ∀ p, P₁ ≤ p → p < p_hi → M_tel * ∫ z, Utot B r T C p z ∂μZ k m t ≤ target_err)
    (hInc_lo : ∀ p, P₁ ≤ p → p < p_hi → ∀ z, (∀ i, z i ∈ Set.Icc (1 : ℝ) 2) →
      -C_inc ≤ Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p)
    (hTel : ∀ z, (∀ i, z i ∈ Set.Icc (1 : ℝ) 2) →
      Fe B r T z (scP p_hi) p_hi - Fe B r T z (scP P₁) P₁ ≤ ((p_hi - P₁ : ℕ) : ℝ) * target)
    (hM_big : C_inc + (target + target_err) ≤ M_tel * η) :
    ∃ p : ℕ, P₁ ≤ p ∧ p < p_hi ∧ ∃ z : ZPar k m t, (∀ i, z i ∈ Set.Icc (1 : ℝ) 2) ∧
      Utot B r T C p z ≤ η ∧
      Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p ≤ target + target_err := by
  have hFe_int : ∀ p, 0 < p → Integrable (fun z : ZPar k m t => Fe B r T z (scP p) p) (μZ k m t) :=
    fun p hp => Fe_integrable_μZ hr hp (by unfold SOK; rw [(scP_facts hp).2])
  have hsum_Fe : ∀ z : ZPar k m t,
      ∑ p ∈ Finset.Ico P₁ p_hi, (Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) =
        Fe B r T z (scP p_hi) p_hi - Fe B r T z (scP P₁) P₁ := fun z =>
    sum_Ico_sub_eq (fun p => Fe B r T z (scP p) p) hPlt.le
  have hi_step : ∀ p ∈ Finset.Ico P₁ p_hi,
      Integrable (fun z : ZPar k m t =>
        (Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) + M_tel * Utot B r T C p z) (μZ k m t) := fun p hp => by
    have h1 := (Finset.mem_Ico.1 hp).1
    have h2 := (Finset.mem_Ico.1 hp).2
    exact ((hFe_int (p + 1) (Nat.succ_pos p)).sub (hFe_int p (lt_of_lt_of_le hP₁ h1))).add ((hUtot_int p h1 h2).const_mul M_tel)
  have havg_sum : ∑ p ∈ Finset.Ico P₁ p_hi,
      ∫ z, ((Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) + M_tel * Utot B r T C p z) ∂μZ k m t ≤
      ((p_hi - P₁ : ℕ) : ℝ) * (target + target_err) := by
    have he1 : ∀ p ∈ Finset.Ico P₁ p_hi,
        ∫ z, ((Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) + M_tel * Utot B r T C p z) ∂μZ k m t =
        (∫ z, (Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) ∂μZ k m t) +
        M_tel * ∫ z, Utot B r T C p z ∂μZ k m t := fun p hp => by
      have h1 := (Finset.mem_Ico.1 hp).1
      have h2 := (Finset.mem_Ico.1 hp).2
      rw [MeasureTheory.integral_add
            (f := fun z => Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p)
            (g := fun z => M_tel * Utot B r T C p z)
            ((hFe_int (p + 1) (Nat.succ_pos p)).sub (hFe_int p (lt_of_lt_of_le hP₁ h1)))
            ((hUtot_int p h1 h2).const_mul M_tel), MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl he1, Finset.sum_add_distrib]
    have hFe_part : ∑ p ∈ Finset.Ico P₁ p_hi,
        ∫ z, (Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) ∂μZ k m t ≤
        ((p_hi - P₁ : ℕ) : ℝ) * target := by
      rw [← integral_finsetSum (f := fun p z => Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p)
        (Finset.Ico P₁ p_hi) fun p hp =>
        (hFe_int (p + 1) (Nat.succ_pos p)).sub (hFe_int p (lt_of_lt_of_le hP₁ (Finset.mem_Ico.1 hp).1))]
      simp_rw [hsum_Fe]
      have := integral_mono_ae ((hFe_int p_hi (lt_trans hP₁ hPlt)).sub (hFe_int P₁ hP₁))
        (integrable_const (((p_hi - P₁ : ℕ) : ℝ) * target)) (ae_μZ_Icc.mono hTel)
      simpa using this
    have hU_part : ∑ p ∈ Finset.Ico P₁ p_hi, M_tel * ∫ z, Utot B r T C p z ∂μZ k m t ≤
        ((p_hi - P₁ : ℕ) : ℝ) * target_err := by
      calc ∑ p ∈ Finset.Ico P₁ p_hi, M_tel * ∫ z, Utot B r T C p z ∂μZ k m t
          ≤ ∑ _p ∈ Finset.Ico P₁ p_hi, target_err := Finset.sum_le_sum fun p hp =>
            hUtot_avg p (Finset.mem_Ico.1 hp).1 (Finset.mem_Ico.1 hp).2
        _ = ((p_hi - P₁ : ℕ) : ℝ) * target_err := by simp
    linarith
  have hne : (Finset.Ico P₁ p_hi).Nonempty := Finset.nonempty_Ico.2 hPlt
  have hex_p : ∃ p ∈ Finset.Ico P₁ p_hi,
      ∫ z, ((Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) + M_tel * Utot B r T C p z) ∂μZ k m t ≤
        target + target_err := by
    by_contra hcon; push Not at hcon
    have hgt : ((p_hi - P₁ : ℕ) : ℝ) * (target + target_err) <
        ∑ p ∈ Finset.Ico P₁ p_hi,
          ∫ z, ((Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) + M_tel * Utot B r T C p z) ∂μZ k m t := by
      have h1 := Finset.sum_lt_sum_of_nonempty hne fun p hp => hcon p hp
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      exact h1
    linarith
  obtain ⟨p, hp_mem, hp_int⟩ := hex_p
  obtain ⟨hP₁p, hp_hi⟩ := Finset.mem_Ico.1 hp_mem
  have hex_z : ∃ z : ZPar k m t, (∀ i, z i ∈ Set.Icc (1 : ℝ) 2) ∧
      (Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) + M_tel * Utot B r T C p z ≤ target + target_err := by
    by_contra hcon; push Not at hcon
    set G : ZPar k m t → ℝ := fun z =>
      (Fe B r T z (scP (p + 1)) (p + 1) - Fe B r T z (scP p) p) + M_tel * Utot B r T C p z - (target + target_err)
    have hG_pos : ∀ᵐ z ∂μZ k m t, 0 < G z := ae_μZ_Icc.mono fun z hz => sub_pos.2 (hcon z hz)
    have hG_int : Integrable G (μZ k m t) := (hi_step p hp_mem).sub (integrable_const _)
    have hG_int_le : ∫ z, G z ∂μZ k m t ≤ 0 := by
      have hsub := MeasureTheory.integral_sub (hi_step p hp_mem) (integrable_const (target + target_err))
      simp only [integral_const, probReal_univ, one_smul] at hsub
      dsimp only [G]; linarith
    have hG_int_ge : 0 ≤ ∫ z, G z ∂μZ k m t := integral_nonneg_of_ae (hG_pos.mono fun _ h => h.le)
    have hG_zero : G =ᵐ[μZ k m t] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hG_pos.mono fun _ h => h.le) hG_int).1 (le_antisymm hG_int_le hG_int_ge)
    have hfalse : ∀ᵐ z ∂μZ k m t, False := (hG_pos.and hG_zero).mono fun z ⟨h1, h2⟩ => by
      simp only [Pi.zero_apply] at h2; linarith
    have hmeas0 : μZ k m t Set.univ = 0 := by
      rw [ae_iff] at hfalse
      simpa using hfalse
    have : μZ k m t Set.univ = 1 := measure_univ
    rw [hmeas0] at this; exact zero_ne_one this
  obtain ⟨z, hz, hz_le⟩ := hex_z
  refine ⟨p, hP₁p, hp_hi, z, hz, ?_, ?_⟩
  · have hlo := hInc_lo p hP₁p hp_hi z hz
    have : M_tel * Utot B r T C p z ≤ M_tel * η := by linarith
    exact le_of_mul_le_mul_left this hM
  · have hnn := hUtot_nn p hP₁p hp_hi z hz
    have : 0 ≤ M_tel * Utot B r T C p z := mul_nonneg hM.le hnn
    linarith

/-- Helper for `extract_step_r`: along `Sizes α nseq pseq` with `νp → B.ν`, eventually
`Fnu(n_j, p_j, νp_j)` is bounded above by the telescoped `Fe` increment plus `5 λ c + δ + ε / 8`. -/
private lemma extract_Fnu_tel [hB : Fact B.OK] {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx)
    {η_pen δ ε : ℝ} (hη_pen0 : 0 < η_pen) (hε : 0 < ε)
    {nseq pseq : ℕ → ℕ} (hSz : Sizes B.α nseq pseq)
    {νp : ℕ → Fin m → ℝ} (hνp : ∀ j, IsType (pseq j) (νp j)) (hνpt : Tendsto νp atTop (𝓝 B.ν))
    (hFnu_le : ∀ {z : ZPar k m t}, Z3 z → ∀ {n p : ℕ}, 0 < n → 0 < p →
      B.α / 2 ≤ (n : ℝ) / p → (n : ℝ) / p ≤ 2 * B.α → ∀ {ν' : Fin m → ℝ}, IsType p ν' →
      1 / 2 * ∑ x, |ν' x - B.ν x| ≤ η_pen / 2 →
      Fnu n p B.lam B.V B.μ B.u ν' ≤
        -(B.lam * (n : ℝ))⁻¹ * Fe B r T z (scP p) p +
        (5 * B.lam ^ 2 * B.α * B.c * (p : ℝ) +
          (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) +
          Crow B * (√(B.α * (p : ℝ)) + |(n : ℝ) - B.α * (p : ℝ)|)) / (B.lam * (n : ℝ)) +
        ((1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * (n : ℝ)) +
          (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) + δ)
    {P₁ : ℕ} (hP₁_pos : 0 < P₁) :
    ∀ᶠ j in atTop, P₁ < pseq j ∧
      ∀ z : ZPar k m t, (∀ i, z i ∈ Set.Icc (1 : ℝ) 2) →
        Fnu (nseq j) (pseq j) B.lam B.V B.μ B.u (νp j) ≤
          -((B.lam * B.α) * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ * (Fe B r T z (scP (pseq j)) (pseq j) - Fe B r T z (scP P₁) P₁) +
          5 * B.lam * B.c + δ + ε / 8 := by
  have hα := hB.out.hα
  have hlam := hB.out.hlam
  have hL := hB.out.hu.L0
  have hc0 := hB.out.hc.1
  have hvk := hB.out.hvk
  have hp_top : Tendsto pseq atTop atTop := hSz.tend
  have hnp_lim : Tendsto (fun j => (nseq j : ℝ) / (pseq j : ℝ)) atTop (𝓝 B.α) := hSz.ratio
  set C_Fe : ℝ := Crow B * B.α + Crow B * √B.α + 5 * B.lam ^ 2 * B.α + 3 + B.vk * m +
      18 * Fintype.card (Dir k × Fin t)
  set C_P₁ : ℝ := C_Fe * (P₁ : ℝ)
  have hFe_P₁_bd : ∀ z : ZPar k m t, Z3 z → |Fe B r T z (scP P₁) P₁| ≤ C_P₁ := fun z hz =>
    abs_Fe_div_p_le hr hz hP₁_pos
  have e1 : ∀ᶠ j in atTop, P₁ < pseq j := hp_top.eventually_gt_atTop P₁
  have e2 : ∀ᶠ j in atTop, B.α / 2 ≤ (nseq j : ℝ) / (pseq j : ℝ) ∧ (nseq j : ℝ) / (pseq j : ℝ) ≤ 2 * B.α :=
    (hnp_lim.eventually (Icc_mem_nhds (by linarith : B.α / 2 < B.α) (by linarith : B.α < 2 * B.α)))
  have e3 : ∀ᶠ j in atTop, 1 / 2 * ∑ x, |νp j x - B.ν x| ≤ η_pen / 2 := by
    have h0 : Tendsto (fun j => 1 / 2 * ∑ x : Fin m, |νp j x - B.ν x|) atTop (𝓝 0) := by
      have hs : Tendsto (fun j => ∑ x : Fin m, |νp j x - B.ν x|) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun x _ =>
          ((tendsto_pi_nhds.1 hνpt x).sub_const (B.ν x)).abs
      simpa using hs.const_mul (1 / 2 : ℝ)
    exact (h0.eventually_lt_const (half_pos hη_pen0)).mono fun j hj => hj.le
  have hp_real : Tendsto (fun j => (pseq j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp_top
  have h_diff_ratio : Tendsto (fun j => |(nseq j : ℝ) - B.α * (pseq j : ℝ)| / (pseq j : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j => |(nseq j : ℝ) / (pseq j : ℝ) - B.α|) atTop (𝓝 0) := by
      simpa using (hnp_lim.sub_const B.α).abs
    refine h0.congr' ?_
    filter_upwards [e1] with j hj
    have hp' : (0 : ℝ) < pseq j := by exact_mod_cast (lt_trans hP₁_pos hj)
    calc |(nseq j : ℝ) / (pseq j : ℝ) - B.α|
        = |((nseq j : ℝ) - B.α * (pseq j : ℝ)) / (pseq j : ℝ)| := by rw [sub_div, mul_div_cancel_right₀ _ hp'.ne']
      _ = |(nseq j : ℝ) - B.α * (pseq j : ℝ)| / (pseq j : ℝ) := by rw [abs_div, abs_of_pos hp']
  have h_apn : Tendsto (fun j => B.α * (pseq j : ℝ) / (nseq j : ℝ)) atTop (𝓝 1) := by
    have := (hnp_lim.inv₀ hα.ne').const_mul B.α
    rw [mul_inv_cancel₀ hα.ne'] at this
    refine this.congr' ?_
    filter_upwards [e1, e2] with j hj1 hj2
    have hp' : (0 : ℝ) < pseq j := by exact_mod_cast (lt_trans hP₁_pos hj1)
    have hn' : (0 : ℝ) < nseq j := by
      have := (le_div_iff₀ hp').1 hj2.1; linarith [mul_pos (show 0 < B.α / 2 by positivity) hp']
    field_simp [hp'.ne', hn'.ne']
  have t_a : Tendsto (fun j => 5 * B.lam * B.c * |B.α * (pseq j : ℝ) / (nseq j : ℝ) - 1|) atTop (𝓝 0) := by
    simpa using (h_apn.sub_const 1).abs.const_mul (5 * B.lam * B.c)
  have t_m14 : Tendsto (fun j => (pseq j : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hp_real
  have t_m12 : Tendsto (fun j => (pseq j : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_real
  have t_b : Tendsto (fun j => ((3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (3 / 4 : ℝ) +
      Crow B * (√(B.α * (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)|)) / (B.lam * (nseq j : ℝ))) atTop (𝓝 0) := by
    have hCr0 : 0 ≤ Crow B := by unfold Crow; positivity
    have hdom : Tendsto (fun j => (2 / (B.lam * B.α)) *
        ((3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (-(1 / 4 : ℝ)) +
          Crow B * (√B.α * (pseq j : ℝ) ^ (-(1 / 2 : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)| / (pseq j : ℝ)))) atTop (𝓝 0) := by
      simpa using ((t_m14.const_mul _).add (((t_m12.const_mul √B.α).add h_diff_ratio).const_mul (Crow B))).const_mul (2 / (B.lam * B.α))
    refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ hdom
    filter_upwards [e1, e2] with j hj1 hj2
    have hp' : (0 : ℝ) < pseq j := by exact_mod_cast (lt_trans hP₁_pos hj1)
    have hn_lo : B.α / 2 * (pseq j : ℝ) ≤ (nseq j : ℝ) := (le_div_iff₀ hp').1 hj2.1
    have hnum0 : 0 ≤ (3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (3 / 4 : ℝ) +
        Crow B * (√(B.α * (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)|) := by positivity
    have hdiv : ((3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (3 / 4 : ℝ) +
        Crow B * (√(B.α * (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)|)) / (B.lam * (nseq j : ℝ)) ≤
        ((3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (3 / 4 : ℝ) +
          Crow B * (√(B.α * (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)|)) / (B.lam * (B.α / 2 * (pseq j : ℝ))) :=
      div_le_div_of_nonneg_left hnum0 (by positivity) (mul_le_mul_of_nonneg_left hn_lo hlam.le)
    refine hdiv.trans (le_of_eq ?_)
    have hr1 : (pseq j : ℝ) ^ (3 / 4 : ℝ) / (pseq j : ℝ) = (pseq j : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp']; norm_num
    have hr2 : √(pseq j : ℝ) / (pseq j : ℝ) = (pseq j : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp']; norm_num
    rw [Real.sqrt_mul hα.le]
    calc _ = (2 / (B.lam * B.α)) * ((3 + 18 * Fintype.card (Dir k × Fin t)) * ((pseq j : ℝ) ^ (3 / 4 : ℝ) / (pseq j : ℝ)) +
          Crow B * (√B.α * (√(pseq j : ℝ) / (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)| / (pseq j : ℝ))) := by
            field_simp [hlam.ne', hα.ne', hp'.ne']
      _ = _ := by rw [hr1, hr2]
  have t_c : Tendsto (fun j => (1 + (pseq j : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((pseq j : ℝ) + 1)) / (B.lam * (nseq j : ℝ)) +
      (pseq j : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ => log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hlog' : Tendsto (fun j => (8 * m / (B.lam * B.α)) * (log ((pseq j : ℝ) + 1) / ((pseq j : ℝ) + 1) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (hlog.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) hp_real)).const_mul (8 * m / (B.lam * B.α))
    have tc1 : Tendsto (fun j => (1 + (pseq j : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((pseq j : ℝ) + 1)) / (B.lam * (nseq j : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun j => by
        have : 0 ≤ log ((pseq j : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (pseq j)])
        positivity) ?_ hlog'
      filter_upwards [e1, e2] with j hj1 hj2
      have hp1 : (1 : ℝ) ≤ pseq j := by exact_mod_cast (lt_trans hP₁_pos hj1)
      have hp' : (0 : ℝ) < pseq j := by linarith
      have hn_lo : B.α / 2 * (pseq j : ℝ) ≤ (nseq j : ℝ) := (le_div_iff₀ hp').1 hj2.1
      have hlog0 : 0 ≤ log ((pseq j : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h1 : 1 + (pseq j : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (pseq j : ℝ) ^ (1 / 2 : ℝ) := by
        linarith [Real.one_le_rpow hp1 (show (0 : ℝ) ≤ 1 / 2 by norm_num),
          Real.rpow_le_rpow_of_exponent_le hp1 (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)]
      have h2 : ((pseq j : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * (pseq j : ℝ) ^ (1 / 2 : ℝ) := by
        calc ((pseq j : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (4 * (pseq j : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (pseq j : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
          _ = 2 * (pseq j : ℝ) ^ (1 / 2 : ℝ) := by rw [show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by rw [← Real.sqrt_eq_rpow]; norm_num]
      have hsq : ((pseq j : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = pseq j := by
        rw [pow_two, ← Real.rpow_add hp']; norm_num
      calc (1 + (pseq j : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((pseq j : ℝ) + 1)) / (B.lam * (nseq j : ℝ))
          ≤ (2 * (pseq j : ℝ) ^ (1 / 2 : ℝ)) * (m * log ((pseq j : ℝ) + 1)) / (B.lam * (nseq j : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
        _ ≤ (2 * (pseq j : ℝ) ^ (1 / 2 : ℝ)) * (m * log ((pseq j : ℝ) + 1)) / (B.lam * (B.α / 2 * (pseq j : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hn_lo hlam.le)
        _ = (4 * m / (B.lam * B.α)) * (log ((pseq j : ℝ) + 1) / (pseq j : ℝ) ^ (1 / 2 : ℝ)) := by
            have hrt0 : (pseq j : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp' _).ne'
            field_simp [hlam.ne', hα.ne', hp'.ne', hrt0]; rw [hsq]; ring
        _ ≤ (4 * m / (B.lam * B.α)) * (2 * (log ((pseq j : ℝ) + 1) / ((pseq j : ℝ) + 1) ^ (1 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hp' _) (Real.rpow_pos_of_pos (by positivity) _)]
            nlinarith
        _ = _ := by ring
    have tc2 : Tendsto (fun j => (pseq j : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) atTop (𝓝 0) := by
      simpa using (t_m14.mul_const (B.lam * B.L ^ 2 * s2V B.V)).div_const 2
    simpa using tc1.add tc2
  have h_sub_top : Tendsto (fun j => ((pseq j - P₁ : ℕ) : ℝ)) atTop atTop := by
    have h1 := tendsto_atTop_add_const_right atTop (-(P₁ : ℝ)) hp_real
    refine h1.congr' ?_
    filter_upwards [e1] with j hj
    rw [Nat.cast_sub hj.le]; ring
  have h_p_sub : Tendsto (fun j => (pseq j : ℝ) / ((pseq j - P₁ : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun j => (P₁ : ℝ) / (pseq j : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hp_real).const_mul (P₁ : ℝ)
    have hden : Tendsto (fun j => 1 - (P₁ : ℝ) / (pseq j : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hden_inv : Tendsto (fun j => (1 - (P₁ : ℝ) / (pseq j : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using hden.inv₀ one_ne_zero
    refine hden_inv.congr' ?_
    filter_upwards [e1] with j hj
    have hp' : (0 : ℝ) < pseq j := by exact_mod_cast (lt_trans hP₁_pos hj)
    have hsub : (0 : ℝ) < ((pseq j - P₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hj)
    rw [Nat.cast_sub hj.le] at hsub ⊢
    field_simp [hp'.ne', hsub.ne']
  have t_d : Tendsto (fun j => C_Fe * |(pseq j : ℝ) / (B.lam * (nseq j : ℝ)) -
      (pseq j : ℝ) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (pseq j : ℝ) / (B.lam * (nseq j : ℝ))) atTop (𝓝 (B.lam * B.α)⁻¹) := by
      have := (hnp_lim.const_mul B.lam).inv₀ (by positivity)
      refine this.congr' ?_
      filter_upwards [e1, e2] with j hj1 hj2
      have hp' : (0 : ℝ) < pseq j := by exact_mod_cast (lt_trans hP₁_pos hj1)
      have hn' : (0 : ℝ) < nseq j := by
        have := (le_div_iff₀ hp').1 hj2.1; linarith [mul_pos (show 0 < B.α / 2 by positivity) hp']
      field_simp [hlam.ne', hp'.ne', hn'.ne']
    have h2 : Tendsto (fun j => (pseq j : ℝ) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))) atTop (𝓝 (B.lam * B.α)⁻¹) := by
      have := h_p_sub.const_mul (B.lam * B.α)⁻¹
      rw [mul_one] at this
      exact this.congr' (Eventually.of_forall fun j => by simp only [div_eq_mul_inv]; ring)
    have := (h1.sub h2).abs.const_mul C_Fe
    simpa using this
  have t_e : Tendsto (fun j => C_P₁ / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp h_sub_top).const_mul (C_P₁ / (B.lam * B.α))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have h_res_0 : Tendsto (fun j =>
      5 * B.lam * B.c * |B.α * (pseq j : ℝ) / (nseq j : ℝ) - 1| +
      ((3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (3 / 4 : ℝ) +
        Crow B * (√(B.α * (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)|)) / (B.lam * (nseq j : ℝ)) +
      ((1 + (pseq j : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((pseq j : ℝ) + 1)) / (B.lam * (nseq j : ℝ)) +
        (pseq j : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) +
      C_Fe * |(pseq j : ℝ) / (B.lam * (nseq j : ℝ)) - (pseq j : ℝ) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))| +
      C_P₁ / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (((t_a.add t_b).add t_c).add t_d).add t_e
  filter_upwards [e1, e2, e3, h_res_0.eventually_lt_const (show 0 < ε / 8 by positivity)] with j hj1 hj2 hj3 hj4
  have hp_pos : 0 < pseq j := lt_trans hP₁_pos hj1
  have hp' : (0 : ℝ) < pseq j := by exact_mod_cast hp_pos
  have hn_lo : B.α / 2 * (pseq j : ℝ) ≤ (nseq j : ℝ) := (le_div_iff₀ hp').1 hj2.1
  have hn_pos : 0 < nseq j := by exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < B.α / 2 * pseq j) hn_lo
  have hn' : (0 : ℝ) < nseq j := by exact_mod_cast hn_pos
  refine ⟨hj1, fun z hz => ?_⟩
  have hZ := Z3_of_Icc hz
  have hfl := hFnu_le hZ hn_pos hp_pos hj2.1 hj2.2 (hνp j) hj3
  have hFe_bd : |Fe B r T z (scP (pseq j)) (pseq j)| ≤ C_Fe * (pseq j : ℝ) := abs_Fe_div_p_le hr hZ hp_pos
  have hP1_bd : |Fe B r T z (scP P₁) P₁| ≤ C_P₁ := hFe_P₁_bd z hZ
  have hsub_pos : (0 : ℝ) < ((pseq j - P₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hj1)
  have hdiff_Fe : -(B.lam * (nseq j : ℝ))⁻¹ * Fe B r T z (scP (pseq j)) (pseq j) ≤
      -((B.lam * B.α) * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ * (Fe B r T z (scP (pseq j)) (pseq j) - Fe B r T z (scP P₁) P₁) +
      C_Fe * |(pseq j : ℝ) / (B.lam * (nseq j : ℝ)) - (pseq j : ℝ) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))| +
      C_P₁ / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ)) := by
    have e_id : -(B.lam * (nseq j : ℝ))⁻¹ * Fe B r T z (scP (pseq j)) (pseq j) -
        (-((B.lam * B.α) * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ * (Fe B r T z (scP (pseq j)) (pseq j) - Fe B r T z (scP P₁) P₁)) =
        ((B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ - (B.lam * (nseq j : ℝ))⁻¹) * Fe B r T z (scP (pseq j)) (pseq j) +
        (-Fe B r T z (scP P₁) P₁) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ)) := by
      field_simp [hlam.ne', hα.ne', hn'.ne', hsub_pos.ne']; ring
    have hb1 : ((B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ - (B.lam * (nseq j : ℝ))⁻¹) * Fe B r T z (scP (pseq j)) (pseq j) ≤
        C_Fe * |(pseq j : ℝ) / (B.lam * (nseq j : ℝ)) - (pseq j : ℝ) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))| := by
      have hle1 : |((B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ - (B.lam * (nseq j : ℝ))⁻¹) * Fe B r T z (scP (pseq j)) (pseq j)| ≤
          |(B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ - (B.lam * (nseq j : ℝ))⁻¹| * (C_Fe * (pseq j : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hFe_bd (abs_nonneg _)
      have heq1 : |(B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ - (B.lam * (nseq j : ℝ))⁻¹| * (C_Fe * (pseq j : ℝ)) =
          C_Fe * |(pseq j : ℝ) / (B.lam * (nseq j : ℝ)) - (pseq j : ℝ) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))| := by
        calc |(B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ - (B.lam * (nseq j : ℝ))⁻¹| * (C_Fe * (pseq j : ℝ))
            = C_Fe * (|(B.lam * (nseq j : ℝ))⁻¹ - (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹| * |(pseq j : ℝ)|) := by
                rw [abs_sub_comm, abs_of_pos hp']; ring
          _ = C_Fe * |((B.lam * (nseq j : ℝ))⁻¹ - (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))⁻¹) * (pseq j : ℝ)| := by
                rw [← abs_mul]
          _ = C_Fe * |(pseq j : ℝ) / (B.lam * (nseq j : ℝ)) - (pseq j : ℝ) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ))| := by
                congr 2; simp only [div_eq_mul_inv]; ring
      exact (le_abs_self _).trans (hle1.trans (le_of_eq heq1))
    have hb2 : (-Fe B r T z (scP P₁) P₁) / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ)) ≤
        C_P₁ / (B.lam * B.α * ((pseq j - P₁ : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.1 hP1_bd).1]) (by positivity)
    linarith only [e_id, hb1, hb2]
  have h5c : (5 * B.lam ^ 2 * B.α * B.c * (pseq j : ℝ)) / (B.lam * (nseq j : ℝ)) ≤
      5 * B.lam * B.c + 5 * B.lam * B.c * |B.α * (pseq j : ℝ) / (nseq j : ℝ) - 1| := by
    have e5 : (5 * B.lam ^ 2 * B.α * B.c * (pseq j : ℝ)) / (B.lam * (nseq j : ℝ)) =
        5 * B.lam * B.c * (B.α * (pseq j : ℝ) / (nseq j : ℝ)) := by field_simp [hlam.ne', hn'.ne']
    rw [e5]
    have h1 : B.α * (pseq j : ℝ) / (nseq j : ℝ) ≤ 1 + |B.α * (pseq j : ℝ) / (nseq j : ℝ) - 1| := by
      linarith [le_abs_self (B.α * (pseq j : ℝ) / (nseq j : ℝ) - 1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5 * B.lam * B.c by positivity)
    linarith only [h2]
  have hsplit : (5 * B.lam ^ 2 * B.α * B.c * (pseq j : ℝ) + (3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (3 / 4 : ℝ) +
        Crow B * (√(B.α * (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)|)) / (B.lam * (nseq j : ℝ)) =
      (5 * B.lam ^ 2 * B.α * B.c * (pseq j : ℝ)) / (B.lam * (nseq j : ℝ)) +
      ((3 + 18 * Fintype.card (Dir k × Fin t)) * (pseq j : ℝ) ^ (3 / 4 : ℝ) +
        Crow B * (√(B.α * (pseq j : ℝ)) + |(nseq j : ℝ) - B.α * (pseq j : ℝ)|)) / (B.lam * (nseq j : ℝ)) := by ring
  rw [hsplit] at hfl
  linarith only [hfl, hdiff_Fe, h5c, hj4]

/-- **Step 1 (telescoping `p → ∞`)**: for every `ε > 0`, there exists `R₀ ≥ 1` such that for all `r ≥ R₀`,
we can extract step-`r` objects `(ℓ, Sb, Hb', νb, ρ)` with all errors `≤ ε` and `B.Ups νb ≤ 4 λ α δ + 20 λ² α c`. -/
theorem extract_step_r (hB_ok : B.OK)
    {G_mod : ℝ → ℝ}
    (hG_mod : ∀ n p : ℕ, 0 < n → 0 < p → ∀ ν ν' : Fin m → ℝ, IsType p ν → IsType p ν' →
      ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
        |Fnu n p B.lam B.V B.μ B.u ν - Fnu n p B.lam B.V B.μ B.u ν'| ≤ G_mod ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ)))
    {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (hG_bd : ∀ x ∈ Set.Icc ((2 * B.α)⁻¹) (2 * B.α⁻¹), G_mod x ≤ G₀)
    {δ : ℝ} (hδ : 0 < δ)
    {nseq pseq : ℕ → ℕ} (hSz : Sizes B.α nseq pseq)
    {νp : ℕ → Fin m → ℝ} (hνp : ∀ j, IsType (pseq j) (νp j)) (hνpt : Tendsto νp atTop (𝓝 B.ν))
    {L_val : ℝ} (hL_val : ∀ ε > 0, ∃ᶠ j in atTop, L_val - ε ≤ Fnu (nseq j) (pseq j) B.lam B.V B.μ B.u (νp j)) :
    ∀ {η_pen VK₀ : ℝ}, PenCond m G₀ B.lam ((2 * B.α)⁻¹) δ η_pen VK₀ → (VK₀ ≤ B.vk / 2 →
      ∀ {ε : ℝ}, 0 < ε → ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ (r : ℕ), R₀ ≤ r →
        ∃ (ℓ : ℕ → KM k) (Sb Hb' : KM k) (νb : Fin m → ℝ) (ρ : ℕ → KM k),
          RowLim B r ℓ Sb Hb' ∧
          νb ∈ stdSimplex ℝ (Fin m) ∧
          MonoT r ρ ∧ (Qty B.V νb - ρ r).PosSemidef ∧
          ℓ = ℓB B r ρ (Qty B.V νb) ∧ Sb = SbB B r ρ (Qty B.V νb) ∧ Hb' = HbB B r ρ (Qty B.V νb) ∧
          B.Ups νb ≤ 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c ∧
          L_val - 5 * B.lam * B.c - δ - ε ≤
            (B.α * B.lam)⁻¹ * (gnu B.V B.μ νb (stp r (qN B r ℓ)) + B.Ups νb) -
            B.lam / 2 * ipP (stp r ℓ) (stp r ρ) + TinQ B.lam B.u (Qty B.V νb) (stp r ρ) ∧
          (∀ a b, dl r * ∑ l ∈ range (r + 1), |ρ l a b - dpsiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) l a b| ≤ ε) ∧
          (∀ x₀, |νb x₀ - nuR B.V B.μ r (qN B r ℓ) (fE B r Sb Hb' νb) (ind x₀)| ≤ ε)) := by
  have : Fact B.OK := ⟨hB_ok⟩
  have hα := hB_ok.hα
  have hlam := hB_ok.hlam
  have hL := hB_ok.hu.L0
  have hc0 := hB_ok.hc.1
  have hvk := hB_ok.hvk
  have hCK0 := hB_ok.CK0
  intro η_pen VK₀ hPen hvk_half
  have hη_pen0 := hPen.1
  have hvk1 : VK₀ ≤ B.vk := hvk_half.trans (by linarith)
  intro ε hε
  obtain ⟨C_inc, hC_inc, hFe_inc⟩ := Fe_succ_abs_le B
  set ε_m : ℝ := min (ε / 4) (B.lam * B.α * ε / 4)
  have hε_m : 0 < ε_m := lt_min (by positivity) (by positivity)
  obtain ⟨K₁, hK₁, hmi⟩ := main_inc B (ε := ε_m) hε_m
  set ε_e : ℝ := ε_m / (2 * (K₁ + 1))
  have hε_e : 0 < ε_e := by positivity
  obtain ⟨K₂, hK₂, P_e, heCI⟩ := eCI_of_epsO B (ε := ε_e) hε_e
  set δ_O : ℝ := min (ε_m / (4 * (K₁ + 1))) (ε_m / (8 * (K₁ + 1) * (K₂ + 1)))
  have hδ_O : 0 < δ_O := lt_min (by positivity) (by positivity)
  have hR_t1 : Tendsto (fun r : ℕ => (k : ℝ) ^ 2 * 4 * B.CK * √(dl r / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℕ => √(dl r / 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun r : ℕ => dl r / 2) atTop (𝓝 0) := by simpa using dl_tendsto.div_const 2
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
    simpa using h0.const_mul ((k : ℝ) ^ 2 * 4 * B.CK)
  have hR_t2 : Tendsto (fun r : ℕ => (k : ℝ) ^ 2 * 2 * √(5 * √(k : ℝ) * (2 * (2 * dl r) ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℕ => (2 * dl r) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun r : ℕ => 2 * dl r) atTop (𝓝 0) := by simpa using dl_tendsto.const_mul 2
      have hc := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0).comp hmul
      rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hc
      exact hc
    have h1 : Tendsto (fun r : ℕ => √(5 * √(k : ℝ) * (2 * (2 * dl r) ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
      have hmul2 : Tendsto (fun r : ℕ => 5 * √(k : ℝ) * (2 * (2 * dl r) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa using (h0.const_mul 2).const_mul (5 * √(k : ℝ))
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul2
    simpa using h1.const_mul ((k : ℝ) ^ 2 * 2)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hR_t1.eventually_lt_const (show 0 < δ_O / 3 by positivity))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (hR_t2.eventually_lt_const (show 0 < δ_O / 3 by positivity))
  refine ⟨max 1 (max R₁ R₂), le_max_left _ _, fun r hr_ge => ?_⟩
  have hr : 1 ≤ r := (le_max_left _ _).trans hr_ge
  have hR1r : (k : ℝ) ^ 2 * 4 * B.CK * √(dl r / 2) ≤ δ_O / 3 :=
    (hR₁ r ((le_max_left _ _).trans ((le_max_right _ _).trans hr_ge))).le
  have hR2r : (k : ℝ) ^ 2 * 2 * √(5 * √(k : ℝ) * (2 * (2 * dl r) ^ (1 / 3 : ℝ))) ≤ δ_O / 3 :=
    (hR₂ r ((le_max_right _ _).trans ((le_max_right _ _).trans hr_ge))).le
  obtain ⟨t, T, ε₁, hε₁, hsync_r⟩ := sync_B r hr (η := dl r / 4) (by have := dl_pos r; positivity)
  obtain ⟨C_H, -, hC_H⟩ := H_dev B hr T
  obtain ⟨P₀, hP₀⟩ := hmi hr T
  obtain ⟨P_loc, hP_loc⟩ := Ups_nuB_le hB_ok hG_mod hG₀ hG_bd hδ hPen hvk_half T
  obtain ⟨P_inc, hP_inc⟩ := hFe_inc hr T
  set η_u : ℝ := min ε₁ (min (ε_m / (4 * (K₁ + 1))) (δ_O / (3 * ((k : ℝ) ^ 2 * (8 * B.CK + 1) + 1))))
  have hη_u : 0 < η_u := lt_min hε₁ (lt_min (by positivity) (by positivity))
  have h_th_0 : Tendsto (fun p : ℕ => (B.lam ^ 2 * B.α * B.c * (p : ℝ)) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  obtain ⟨P_th, hP_th⟩ := eventually_atTop.1
    (h_th_0.eventually_lt_const (Real.rpow_pos_of_pos (mul_pos two_pos (dl_pos r)) (1 / 3 : ℝ)))
  obtain ⟨P_inv, hP_inv⟩ := eventually_atTop.1
    ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).eventually_lt_const hδ_O)
  set target : ℝ := -(B.lam * B.α) * (L_val - 5 * B.lam * B.c - δ - ε / 4)
  set target_err : ℝ := B.lam * B.α * (ε / 4)
  have hte_pos : 0 < target_err := by positivity
  set M_tel : ℝ := (C_inc + |target + target_err| + 1) / η_u
  have hM_tel : 0 < M_tel := by positivity
  obtain ⟨hUtot_int, hUtot_sm⟩ := Utot_int_small (B := B) (r := r) (T := T) hr C_H
  obtain ⟨P_u, hP_u⟩ := hUtot_sm (ε := target_err / M_tel) (by positivity)
  set P₁ : ℕ := max 1 (max P_e (max P₀ (max P_loc (max P_inc (max P_th (max P_inv P_u))))))
  have hP₁_pos : 0 < P₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hev_j := extract_Fnu_tel (B := B) hr T hη_pen0 hε hSz hνp hνpt
    (fun {_} hZ {_ _} hn hp hlo hhi {_} hν' hsum => Fnu_le_neg_Fe_div_n hB_ok hG_mod hG₀ hG_bd hδ hPen hvk1 hr T _ hZ hn hp hlo hhi hν' hsum) hP₁_pos
  have hfreq := (hL_val (ε / 8) (by positivity)).and_eventually hev_j
  obtain ⟨j, hF_ge, hPlt, hF_le⟩ := hfreq.exists
  have hTel : ∀ z : ZPar k m t, (∀ i, z i ∈ Set.Icc (1 : ℝ) 2) →
      Fe B r T z (scP (pseq j)) (pseq j) - Fe B r T z (scP P₁) P₁ ≤ ((pseq j - P₁ : ℕ) : ℝ) * target := fun z hz => by
    have h1 := hF_le z hz
    have hsub_pos : (0 : ℝ) < ((pseq j - P₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hPlt)
    have h2 : L_val - 5 * B.lam * B.c - δ - ε / 4 ≤
        -((B.lam * B.α) * ((pseq j - P₁ : ℕ) : ℝ))⁻¹ * (Fe B r T z (scP (pseq j)) (pseq j) - Fe B r T z (scP P₁) P₁) := by
      linarith only [hF_ge, h1]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (B.lam * B.α) * ((pseq j - P₁ : ℕ) : ℝ) by positivity)
    have hne : (B.lam * B.α) * ((pseq j - P₁ : ℕ) : ℝ) ≠ 0 := by positivity
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h3
    dsimp only [target]; linarith only [h3]
  obtain ⟨p, hP₁p, hp_hi, z, hz, hU_le, hInc_le⟩ :=
    telescope_pick (B := B) (r := r) hr T (C := C_H) (P₁ := P₁) (p_hi := pseq j) hP₁_pos hPlt
      (target := target) (target_err := target_err) (C_inc := C_inc) (M_tel := M_tel) (η := η_u)
      hM_tel hη_u
      (fun p h1 _ z hz => Finset.sum_nonneg fun i _ =>
        (Uterm_bounds hr hC_H (lt_of_lt_of_le hP₁_pos h1) hz).1 i)
      (fun p h1 _ => hUtot_int p (lt_of_lt_of_le hP₁_pos h1))
      (fun p h1 _ => by
        have hpu : P_u ≤ p := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans h1
        have := hP_u p hpu (lt_of_lt_of_le hP₁_pos h1)
        calc M_tel * ∫ z, Utot B r T C_H p z ∂μZ k m t ≤ M_tel * (target_err / M_tel) :=
              mul_le_mul_of_nonneg_left this hM_tel.le
          _ = target_err := mul_div_cancel₀ _ hM_tel.ne')
      (fun p h1 _ z hz => by
        have hpinc : P_inc ≤ p := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))).trans h1
        exact (abs_le.1 (hP_inc z (Z3_of_Icc hz) (lt_of_lt_of_le hP₁_pos h1) hpinc)).1)
      hTel
      (by
        dsimp only [M_tel]
        rw [div_mul_cancel₀ _ hη_u.ne']
        linarith [le_abs_self (target + target_err)])
  have hp : 0 < p := lt_of_lt_of_le hP₁_pos hP₁p
  have hZ : Z3 z := Z3_of_Icc hz
  have hPe_p : P_e ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hP₁p
  have hP0_p : P₀ ≤ p := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hP₁p
  have hPloc_p : P_loc ≤ p := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hP₁p
  have hPth_p : P_th ≤ p := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hP₁p
  have hPinv_p : P_inv ≤ p := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hP₁p
  set νb := nuB B r T z (scP (p + 1)) p
  set ρ := rhB B r T z (scP (p + 1)) p
  set Qd := Qty B.V νb
  set ℓ := ℓB B r ρ Qd
  set Sb := SbB B r ρ Qd
  set Hb' := HbB B r ρ Qd
  have hνb_mem : νb ∈ stdSimplex ℝ (Fin m) := nuB_simplex hr hp
  have hL_ok : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd := limOK_rhB hr hp
  have hR_ok : RowLim B r ℓ Sb Hb' := rowLim_B hr
  obtain ⟨-, heTI_le, hDz_le⟩ := Uterm_bounds hr hC_H hp hz
  have hη1 : η_u ≤ ε₁ := min_le_left _ _
  have hη2 : η_u ≤ ε_m / (4 * (K₁ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η_u ≤ δ_O / (3 * ((k : ℝ) ^ 2 * (8 * B.CK + 1) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have heTI_u : ∫ ω, eTI B r T z (scP (p + 1)) p νb ω ∂PO B T p ≤ η_u := heTI_le.trans hU_le
  have hsync_out : ∀ d : Dir k, dl r * ∑ l ∈ range (r + 1), condVarK (PO B T p) (Gs B r T z (scP (p + 1)) p) (fun _ => B.Kr d) l ≤ dl r / 2 := fun d => by
    have h1 := hsync_r hp (fun e => (hz (.inr e)).1) (fun e => (hDz_le e).trans (hU_le.trans hη1)) d
    linarith only [h1]
  have hepsO_le : epsO B r T z (scP (p + 1)) p ρ Qd ≤ δ_O := by
    have h1 := epsO_of_dev (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) hr hp hsync_out heTI_u
    have hth_le : thB B r p ≤ 5 * √(k : ℝ) * (2 * (2 * dl r) ^ (1 / 3 : ℝ)) := by
      unfold thB
      have hthp := (hP_th p hPth_p).le
      exact mul_le_mul_of_nonneg_left (show (B.lam ^ 2 * B.α * B.c * (p : ℝ)) ^ (-(1 / 3 : ℝ)) + (2 * dl r) ^ (1 / 3 : ℝ) ≤
          2 * (2 * dl r) ^ (1 / 3 : ℝ) by linarith only [hthp]) (show 0 ≤ 5 * √(k : ℝ) by positivity)
    have hterm2 : (k : ℝ) ^ 2 * 2 * √(thB B r p) ≤ δ_O / 3 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hth_le) (by positivity)).trans hR2r
    have hterm3 : (k : ℝ) ^ 2 * (8 * B.CK + 1) * η_u ≤ δ_O / 3 := by
      calc (k : ℝ) ^ 2 * (8 * B.CK + 1) * η_u
          ≤ ((k : ℝ) ^ 2 * (8 * B.CK + 1) + 1) * (δ_O / (3 * ((k : ℝ) ^ 2 * (8 * B.CK + 1) + 1))) :=
            mul_le_mul (by linarith) hη3 hη_u.le (by positivity)
        _ = δ_O / 3 := by field_simp [show (k : ℝ) ^ 2 * (8 * B.CK + 1) + 1 ≠ 0 by positivity]
    linarith only [h1, hR1r, hterm2, hterm3]
  have heCI_le : ∫ ω, eCI B r T z (scP (p + 1)) p ℓ Sb Hb' ω ∂PO B T p ≤ ε_e + K₂ * (2 * δ_O) := by
    have h1 := heCI hr T z hZ hp hPe_p hL_ok hδ_O.le hepsO_le
    have h2 : ((p : ℝ) + 1)⁻¹ ≤ δ_O := (hP_inv p hPinv_p).le
    have h3 : K₂ * (δ_O + ((p : ℝ) + 1)⁻¹) ≤ K₂ * (2 * δ_O) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2]) hK₂
    linarith only [h1, h3]
  set Dt : ℝ := max δ_O (ε_e + K₂ * (2 * δ_O) + η_u)
  have hDt0 : 0 ≤ Dt := le_trans hδ_O.le (le_max_left _ _)
  have hs : SOK (scP (p + 1)) p := (scale_facts (scP_facts hp).1).1
  have hs1 : (scP (p + 1)) ^ 2 ≤ 1 := by
    have h1 := (scP_facts hp).1
    have h2 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    nlinarith [sq_nonneg (scP (p + 1))]
  have hD_le : ∫ ω, (eCI B r T z (scP (p + 1)) p ℓ Sb Hb' ω + eTI B r T z (scP (p + 1)) p νb ω) ∂PO B T p ≤ Dt := by
    rw [MeasureTheory.integral_add (eCI_int hR_ok hs hs1) (eTI_int fun a => simplex_01 hνb_mem a)]
    exact (add_le_add heCI_le heTI_u).trans (le_max_right _ _)
  have hK1_Dt : K₁ * Dt ≤ ε_m := by
    have h1 : K₁ * δ_O ≤ ε_m := by
      have hd1 : δ_O ≤ ε_m / (4 * (K₁ + 1)) := min_le_left _ _
      calc K₁ * δ_O ≤ (K₁ + 1) * (ε_m / (4 * (K₁ + 1))) := mul_le_mul (by linarith) hd1 hδ_O.le (by positivity)
        _ = ε_m / 4 := by field_simp [show K₁ + 1 ≠ 0 by positivity]
        _ ≤ ε_m := by linarith
    have h2 : K₁ * (ε_e + K₂ * (2 * δ_O) + η_u) ≤ ε_m := by
      have hd2 : δ_O ≤ ε_m / (8 * (K₁ + 1) * (K₂ + 1)) := min_le_right _ _
      have ha : K₁ * ε_e ≤ ε_m / 2 := by
        dsimp only [ε_e]
        calc K₁ * (ε_m / (2 * (K₁ + 1))) ≤ (K₁ + 1) * (ε_m / (2 * (K₁ + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε_m / 2 := by field_simp [show K₁ + 1 ≠ 0 by positivity]
      have hb : K₁ * (K₂ * (2 * δ_O)) ≤ ε_m / 4 := by
        calc K₁ * (K₂ * (2 * δ_O)) ≤ (K₁ + 1) * ((K₂ + 1) * (2 * (ε_m / (8 * (K₁ + 1) * (K₂ + 1))))) :=
              mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith only [hd2]) (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = ε_m / 4 := by field_simp [show K₁ + 1 ≠ 0 by positivity, show K₂ + 1 ≠ 0 by positivity]; ring
      have hc : K₁ * η_u ≤ ε_m / 4 := by
        calc K₁ * η_u ≤ (K₁ + 1) * (ε_m / (4 * (K₁ + 1))) := mul_le_mul (by linarith) hη2 hη_u.le (by positivity)
          _ = ε_m / 4 := by field_simp [show K₁ + 1 ≠ 0 by positivity]
      linarith only [ha, hb, hc]
    have hm : K₁ * max δ_O (ε_e + K₂ * (2 * δ_O) + η_u) = max (K₁ * δ_O) (K₁ * (ε_e + K₂ * (2 * δ_O) + η_u)) :=
      mul_max_of_nonneg _ _ hK₁
    dsimp only [Dt]; rw [hm]; exact max_le h1 h2
  obtain ⟨hmain_val, hmain_stat, hmain_nu⟩ :=
    hP₀ z hZ hp hP0_p hR_ok (fun a => simplex_01 hνb_mem a) hL_ok hDt0 hD_le (hepsO_le.trans (le_max_left _ _))
  have h2εm : ε_m + K₁ * Dt ≤ min (ε / 2) (B.lam * B.α * ε / 2) := by
    have a1 : ε_m ≤ ε / 4 := min_le_left _ _
    have a2 : ε_m ≤ B.lam * B.α * ε / 4 := min_le_right _ _
    exact le_min (by linarith only [a1, hK1_Dt]) (by linarith only [a2, hK1_Dt])
  have hUps_b : B.Ups νb ≤ 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c :=
    hP_loc hr z hZ hPloc_p
  refine ⟨ℓ, Sb, Hb', νb, ρ, hR_ok, hνb_mem, hL_ok.mono, hL_ok.psd, rfl, rfl, rfl, hUps_b, ?_, ?_, ?_⟩
  · have hv_le : vInc B r ℓ Sb Hb' νb ρ Qd ≤ -(B.lam * B.α) * (L_val - 5 * B.lam * B.c - δ - ε) := by
      have h1 := (abs_le.1 hmain_val).1
      have h2 : ε_m + K₁ * Dt ≤ B.lam * B.α * ε / 2 := h2εm.trans (min_le_right _ _)
      dsimp only [target, target_err] at hInc_le
      linarith only [h1, h2, hInc_le]
    have hdiv := mul_le_mul_of_nonneg_left hv_le (show 0 ≤ (B.lam * B.α)⁻¹ by positivity)
    have hlhs : (B.lam * B.α)⁻¹ * (-(B.lam * B.α) * (L_val - 5 * B.lam * B.c - δ - ε)) =
        -(L_val - 5 * B.lam * B.c - δ - ε) := by
      have hne : B.lam * B.α ≠ 0 := by positivity
      field_simp [hne]
    rw [hlhs] at hdiv
    have hneg : L_val - 5 * B.lam * B.c - δ - ε ≤ -(B.lam * B.α)⁻¹ * vInc B r ℓ Sb Hb' νb ρ Qd := by linarith only [hdiv]
    exact hneg.trans (neg_vInc_div_le hB_ok hr hR_ok hνb_mem hL_ok.mono hL_ok.psd)
  · intro a b
    exact (hmain_stat a b).trans ((h2εm.trans (min_le_left _ _)).trans (by linarith))
  · intro x₀
    exact (hmain_nu x₀).trans ((h2εm.trans (min_le_left _ _)).trans (by linarith))

end ZAvg

/-! ### Section 3: Passing `r → ∞` (`cav_limit_c`) -/

section LimitR

/-- The linear perturbation path `a_c(s) = c (1 + s) I`. -/
def acPath (c : ℝ) (s : ℝ) : KM k := (c * (1 + s)) • (1 : KM k)

lemma acPath_mem_QP {c : ℝ} (hc : 0 ≤ c) : acPath (k := k) c ∈ QP k := by
  refine ⟨fun s hs => Matrix.PosSemidef.one.smul (mul_nonneg hc (by linarith [hs.1])),
    fun s hs t ht hst => ?_, fun s _ => ?_, 2 * c, fun s hs => ?_⟩
  · have e : acPath (k := k) c t - acPath (k := k) c s = (c * (t - s)) • (1 : KM k) := by
      unfold acPath; rw [← sub_smul]; congr 1; ring
    rw [e]; exact Matrix.PosSemidef.one.smul (mul_nonneg hc (sub_nonneg.2 hst))
  · refine continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => ?_
    simp only [acPath, Matrix.smul_apply, smul_eq_mul]
    exact ((continuous_const.mul (continuous_const.add continuous_id)).mul continuous_const).continuousWithinAt
  · have e : (2 * c) • (1 : KM k) - acPath (k := k) c s = (c * (1 - s)) • (1 : KM k) := by
      unfold acPath; rw [← sub_smul]; congr 1; ring
    rw [e]; exact Matrix.PosSemidef.one.smul (mul_nonneg hc (by linarith [hs.2]))

lemma L1d_qN_ac (hB_ok : B.OK) (r : ℕ) {ℓ : ℕ → KM k} (hℓ : MonoT r ℓ) {A : ℝ → KM k} (hA : A ∈ QP k) :
    L1d (stp r (qN B r ℓ)) ((B.lam ^ 2 * B.α / 2) • (A + acPath B.c)) ≤
      (B.lam ^ 2 * B.α / 2) * (L1d (stp r ℓ) A + B.c * √(k : ℝ) * dl r) := by
  have hα := hB_ok.hα
  have hlam := hB_ok.hlam
  have hc0 := hB_ok.hc.1
  have hsc : 0 ≤ B.lam ^ 2 * B.α / 2 := by positivity
  have hdl0 : 0 ≤ dl r := (dl_pos r).le
  have hqM : MonoT r (qN B r ℓ) := by
    refine ⟨(hℓ.1.add (Matrix.PosSemidef.one.smul (by positivity))).smul hsc, fun l hl => ?_⟩
    have e : qN B r ℓ (l + 1) - qN B r ℓ l = (B.lam ^ 2 * B.α / 2) • ((ℓ (l + 1) - ℓ l) + (B.c * dl r) • (1 : KM k)) := by
      unfold qN; ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]; exact ((hℓ.2 l hl).add (Matrix.PosSemidef.one.smul (mul_nonneg hc0.le hdl0))).smul hsc
  set q_c : ℝ → KM k := (B.lam ^ 2 * B.α / 2) • (A + acPath B.c)
  have hAc_QP : q_c ∈ QP k :=
    QP_smul_nonneg hsc (QP_add' hA (acPath_mem_QP hc0.le))
  obtain ⟨TA, hTA⟩ := QP.wpath hA
  obtain ⟨T2, hT2⟩ := QP.wpath hAc_QP
  have hW1 : WPath (stp r (qN B r ℓ)) (trK (qN B r ℓ r)) := WPath.stp hqM
  have hWℓ : WPath (stp r ℓ) (trK (ℓ r)) := WPath.stp hℓ
  have hint_lhs : IntervalIntegrable (fun s => nF (stp r (qN B r ℓ) s - q_c s)) volume 0 1 :=
    hW1.nF_intg hT2
  have hint_rhs : IntervalIntegrable (fun s => (B.lam ^ 2 * B.α / 2) * (nF (stp r ℓ s - A s) + B.c * √(k : ℝ) * dl r)) volume 0 1 :=
    ((hWℓ.nF_intg hTA).add intervalIntegrable_const).const_mul _
  have hpt : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      nF (stp r (qN B r ℓ) s - q_c s) ≤
        (B.lam ^ 2 * B.α / 2) * (nF (stp r ℓ s - A s) + B.c * √(k : ℝ) * dl r) := fun s hs => by
    have ed : stp r (qN B r ℓ) s - q_c s =
        (B.lam ^ 2 * B.α / 2) • ((stp r ℓ s - A s) + (B.c * ((⌊s * (r + 1)⌋₊ : ℝ) * dl r - s)) • (1 : KM k)) := by
      simp only [q_c, stp, qN, Pi.smul_apply, Pi.add_apply, acPath]
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [ed, nF_smul' hsc]
    refine mul_le_mul_of_nonneg_left ((nF_add' _ _).trans (add_le_add le_rfl ?_)) hsc
    have hfl : |(⌊s * (r + 1)⌋₊ : ℝ) * dl r - s| ≤ dl r := by
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have h1 : (⌊s * ((r : ℝ) + 1)⌋₊ : ℝ) ≤ s * ((r : ℝ) + 1) := Nat.floor_le (mul_nonneg hs.1 hr1.le)
      have h2 : s * ((r : ℝ) + 1) < (⌊s * ((r : ℝ) + 1)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hd : dl r = ((r : ℝ) + 1)⁻¹ := rfl
      rw [hd, abs_le]
      constructor
      · have := mul_le_mul_of_nonneg_right (show s * ((r : ℝ) + 1) - 1 ≤ (⌊s * ((r : ℝ) + 1)⌋₊ : ℝ) by linarith) (inv_pos.2 hr1).le
        rw [sub_mul, mul_inv_cancel_right₀ hr1.ne', one_mul] at this; linarith
      · have := mul_le_mul_of_nonneg_right h1 (inv_pos.2 hr1).le
        rw [mul_inv_cancel_right₀ hr1.ne'] at this; linarith [inv_pos.2 hr1]
    have hn1 : nF ((B.c * ((⌊s * (r + 1)⌋₊ : ℝ) * dl r - s)) • (1 : KM k)) =
        |B.c * ((⌊s * (r + 1)⌋₊ : ℝ) * dl r - s)| * √(k : ℝ) := by
      unfold nF frob
      have hrow : ∀ a : Fin k, ∑ b : Fin k, ((B.c * ((⌊s * (r + 1)⌋₊ : ℝ) * dl r - s)) • (1 : KM k)) a b *
          ((B.c * ((⌊s * (r + 1)⌋₊ : ℝ) * dl r - s)) • (1 : KM k)) a b =
          (B.c * ((⌊s * (r + 1)⌋₊ : ℝ) * dl r - s)) ^ 2 := fun a => by
        rw [Finset.sum_eq_single a]
        · simp [pow_two]
        · intro b _ hb; simp [Matrix.one_apply_ne (Ne.symm hb)]
        · intro h; exact (h (mem_univ _)).elim
      simp_rw [hrow]; simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm (k : ℝ), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hn1, abs_mul, abs_of_pos hc0]
    have := mul_le_mul_of_nonneg_left hfl hc0.le
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  unfold L1d
  calc ∫ s in (0 : ℝ)..1, nF (stp r (qN B r ℓ) s - q_c s)
      ≤ ∫ s in (0 : ℝ)..1, (B.lam ^ 2 * B.α / 2) * (nF (stp r ℓ s - A s) + B.c * √(k : ℝ) * dl r) :=
        integral_le_of_Ico hint_lhs hint_rhs hpt
    _ = (B.lam ^ 2 * B.α / 2) * ((∫ s in (0 : ℝ)..1, nF (stp r ℓ s - A s)) + B.c * √(k : ℝ) * dl r) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hWℓ.nF_intg hTA) intervalIntegrable_const]
        simp [intervalIntegral.integral_const]

/-- If `L1d p q = 0` for two `WPath`s, then `p = q` a.e. on `[0, 1)`. -/
lemma ae_eq_of_L1d_zero {p q : ℝ → KM k} {Tp Tq : ℝ} (hp : WPath p Tp) (hq : WPath q Tq) (h0 : L1d p q = 0) :
    ∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1), p s = q s := by
  have hint : IntegrableOn (fun s => nF (p s - q s)) (Set.Ico (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).1 (hp.nF_intg hq)
  have hzero : ∫ s in Set.Ico (0 : ℝ) 1, nF (p s - q s) = 0 := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact h0
  have hae : (fun s => nF (p s - q s)) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => nF_nonneg' _) hint).1 hzero
  filter_upwards [hae] with s hs
  have h1 : frob (p s - q s) (p s - q s) = 0 := by
    have := Real.sqrt_eq_zero (frob_self_nonneg (p s - q s)) |>.1 hs
    exact this
  ext a b
  have h2 : (p s - q s) a b ^ 2 = 0 := by
    have hnn : ∀ i j : Fin k, 0 ≤ (p s - q s) i j ^ 2 := fun _ _ => sq_nonneg _
    have hsum : ∑ i : Fin k, ∑ j : Fin k, (p s - q s) i j ^ 2 = 0 := by
      simpa [frob, pow_two] using h1
    have hrow : ∑ j : Fin k, (p s - q s) a j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j).1 hsum a (mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn a j).1 hrow b (mem_univ b)
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 h2)

/-- `L1d` bound for two step paths from entrywise `L¹` bounds. -/
lemma L1d_stp_le_sum (r : ℕ) (a b : ℕ → KM k) {ε : ℝ}
    (h : ∀ i j : Fin k, dl r * ∑ l ∈ range (r + 1), |a l i j - b l i j| ≤ ε) :
    L1d (stp r a) (stp r b) ≤ (k : ℝ) ^ 2 * ε := by
  have hpt : ∀ l, nF (a l - b l) ≤ ∑ i : Fin k, ∑ j : Fin k, |a l i j - b l i j| := fun l => by
    unfold nF frob
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    have h1 : ∑ i : Fin k, ∑ j : Fin k, (a l - b l) i j * (a l - b l) i j =
        ∑ q : Fin k × Fin k, |a l q.1 q.2 - b l q.1 q.2| ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.sub_apply, sq_abs, pow_two]
    rw [h1]
    have h2 : ∑ i : Fin k, ∑ j : Fin k, |a l i j - b l i j| = ∑ q : Fin k × Fin k, |a l q.1 q.2 - b l q.1 q.2| :=
      (Fintype.sum_prod_type (fun q : Fin k × Fin k => |a l q.1 q.2 - b l q.1 q.2|)).symm
    rw [h2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have heq : L1d (stp r a) (stp r b) = dl r * ∑ l ∈ range (r + 1), nF (a l - b l) :=
    integral_floor (fun l => nF (a l - b l)) r
  rw [heq]
  calc dl r * ∑ l ∈ range (r + 1), nF (a l - b l)
      ≤ dl r * ∑ l ∈ range (r + 1), ∑ i : Fin k, ∑ j : Fin k, |a l i j - b l i j| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hpt l) (dl_pos r).le
    _ = ∑ i : Fin k, ∑ j : Fin k, (dl r * ∑ l ∈ range (r + 1), |a l i j - b l i j|) := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := range (r + 1)), Finset.mul_sum]
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ε := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (k : ℝ) ^ 2 * ε := by simp; ring

/-- **Steps 1–2 (`r → ∞`)**: for a fixed `CavB` with `B.vk / 2 ≥ VK₀(δ)` and `4 λ α δ + 20 λ² α c < vk · (ν x)²`
for all `x`, extract a stationary perturbed triple `(A_c, B_c, ν_c)` with `ν_c ∈ IntType`, `B_c ∈ QLe (Qty V ν_c)`,
`A_c ∈ QP k`, `A_c s ∈ F` for any closed invariant set `F`, and the perturbed value bound. -/
theorem cav_limit_c (hB_ok : B.OK)
    {G_mod : ℝ → ℝ}
    (hG_mod : ∀ n p : ℕ, 0 < n → 0 < p → ∀ ν ν' : Fin m → ℝ, IsType p ν → IsType p ν' →
      ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
        |Fnu n p B.lam B.V B.μ B.u ν - Fnu n p B.lam B.V B.μ B.u ν'| ≤ G_mod ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ)))
    {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (hG_bd : ∀ x ∈ Set.Icc ((2 * B.α)⁻¹) (2 * B.α⁻¹), G_mod x ≤ G₀)
    {δ : ℝ} (hδ : 0 < δ)
    {nseq pseq : ℕ → ℕ} (hSz : Sizes B.α nseq pseq)
    {νp : ℕ → Fin m → ℝ} (hνp : ∀ j, IsType (pseq j) (νp j)) (hνpt : Tendsto νp atTop (𝓝 B.ν))
    {L_val : ℝ} (hL_val : ∀ ε > 0, ∃ᶠ j in atTop, L_val - ε ≤ Fnu (nseq j) (pseq j) B.lam B.V B.μ B.u (νp j))
    {F : Set (KM k)} (hF : IsClosed F)
    (hF_ℓ : ∀ {r : ℕ} (hr : 1 ≤ r) {ρ : ℕ → KM k} {νb : Fin m → ℝ},
      MonoT r ρ → νb ∈ stdSimplex ℝ (Fin m) → (Qty B.V νb - ρ r).PosSemidef →
      ∀ l ≤ r, ℓB B r ρ (Qty B.V νb) l ∈ F) :
    ∀ {η_pen VK₀ : ℝ}, PenCond m G₀ B.lam ((2 * B.α)⁻¹) δ η_pen VK₀ → (VK₀ ≤ B.vk / 2 →
      (∀ x : Fin m, 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c < B.vk * B.ν x ^ 2) →
      ∃ (A_c B_c : ℝ → KM k) (ν_c : Fin m → ℝ),
        A_c ∈ QP k ∧ (∀ s ∈ Set.Ico (0 : ℝ) 1, A_c s ∈ F) ∧
        B_c ∈ QLe (Qty B.V ν_c) ∧
        IntType ν_c ∧
        B.Ups ν_c ≤ 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c ∧
        (∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1),
          dgnu B.V B.μ ν_c ((B.lam ^ 2 * B.α / 2) • (A_c + acPath B.c)) s = B_c s) ∧
        L_val - 5 * B.lam * B.c - δ ≤
          (B.α * B.lam)⁻¹ * (gnu B.V B.μ ν_c ((B.lam ^ 2 * B.α / 2) • (A_c + acPath B.c)) + B.Ups ν_c) -
          B.lam / 2 * ipP A_c B_c + TinQ B.lam B.u (Qty B.V ν_c) B_c) := by
  have : Fact B.OK := ⟨hB_ok⟩
  have hα := hB_ok.hα
  have hlam := hB_ok.hlam
  have hL := hB_ok.hu.L0
  have hc0 := hB_ok.hc.1
  have hvk := hB_ok.hvk
  intro η_pen VK₀ hPen hvk_half hint_cond
  -- For each `j : ℕ`, extract depth `r j ≥ max (j + 1) (R₀ (1 / (j + 1)))` and step-`r j` objects
  have hseq : ∀ j : ℕ, ∃ (r : ℕ), j + 1 ≤ r ∧
      ∃ (ℓ : ℕ → KM k) (Sb Hb' : KM k) (νb : Fin m → ℝ) (ρ : ℕ → KM k),
        RowLim B r ℓ Sb Hb' ∧ νb ∈ stdSimplex ℝ (Fin m) ∧
        MonoT r ρ ∧ (Qty B.V νb - ρ r).PosSemidef ∧
        ℓ = ℓB B r ρ (Qty B.V νb) ∧ Sb = SbB B r ρ (Qty B.V νb) ∧ Hb' = HbB B r ρ (Qty B.V νb) ∧
        B.Ups νb ≤ 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c ∧
        L_val - 5 * B.lam * B.c - δ - ((j : ℝ) + 1)⁻¹ ≤
          (B.α * B.lam)⁻¹ * (gnu B.V B.μ νb (stp r (qN B r ℓ)) + B.Ups νb) -
          B.lam / 2 * ipP (stp r ℓ) (stp r ρ) + TinQ B.lam B.u (Qty B.V νb) (stp r ρ) ∧
        (∀ a b, dl r * ∑ l ∈ range (r + 1), |ρ l a b - dpsiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) l a b| ≤ ((j : ℝ) + 1)⁻¹) ∧
        (∀ x₀, |νb x₀ - nuR B.V B.μ r (qN B r ℓ) (fE B r Sb Hb' νb) (ind x₀)| ≤ ((j : ℝ) + 1)⁻¹) := fun j => by
    obtain ⟨R₀, hR₀, hstep⟩ := extract_step_r hB_ok hG_mod hG₀ hG_bd hδ hSz hνp hνpt hL_val hPen hvk_half (ε := ((j : ℝ) + 1)⁻¹) (by positivity)
    obtain ⟨ℓ, Sb, Hb', νb, ρ, hrest⟩ := hstep (max (j + 1) R₀) (le_max_right _ _)
    exact ⟨max (j + 1) R₀, le_max_left _ _, ℓ, Sb, Hb', νb, ρ, hrest⟩
  choose rseq hrseq ℓs Sbs Hbs νbs ρs hRs hνs hρMs hρQs hℓeq hSbeq hHbeq hUpss hvals hstats hnus using hseq
  -- Uniform `WPath` bounds on `stp (rseq j) (ℓs j)` and `stp (rseq j) (ρs j)`
  have hW_ℓ : ∀ j, WPath (stp (rseq j) (ℓs j)) ((k : ℝ) * B.L ^ 2) := fun j =>
    (WPath.stp (hRs j).mono).mono_T (by
      simp only [trK, Matrix.trace, Matrix.diag]
      calc ∑ a : Fin k, ℓs j (rseq j) a a ≤ ∑ _a : Fin k, B.L ^ 2 :=
            Finset.sum_le_sum fun a _ => (abs_le.1 ((hRs j).bℓ (rseq j) le_rfl a a)).2
        _ = (k : ℝ) * B.L ^ 2 := by simp)
  have hW_ρ : ∀ j, WPath (stp (rseq j) (ρs j)) 1 := fun j =>
    (WPath.stp (hρMs j)).mono_T (by
      have h1 : trK (ρs j (rseq j)) ≤ trK (Qty B.V (νbs j)) := by
        have h := (hρQs j).trace_nonneg
        rw [Matrix.trace_sub] at h
        simp only [trK, Matrix.trace, Matrix.diag] at h ⊢; linarith
      exact h1.trans (trK_Qty hB_ok.hU (hνs j)))
  -- Pass to a common subsequence: Bolzano–Weierstrass on `νbs`, then Helly on `ρs`, then Helly on `ℓs`
  have hcmp : IsCompact (stdSimplex ℝ (Fin m)) := isCompact_stdSimplex ℝ (Fin m)
  obtain ⟨ν_c, hν_c_mem, φ₁, hφ₁, hν_tend1⟩ := hcmp.tendsto_subseq hνs
  obtain ⟨φ₂, hφ₂, B_c, hB_QP, hB_W, hB_L1, hB_cl⟩ := helly_QP (fun j => hW_ρ (φ₁ j))
  obtain ⟨φ₃, hφ₃, A_c, hA_QP, hA_W, hA_L1, hA_cl⟩ := helly_QP (fun j => hW_ℓ (φ₁ (φ₂ j)))
  set ψ : ℕ → ℕ := fun j => φ₁ (φ₂ (φ₃ j))
  have hψ_mono : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hν_tend : Tendsto (fun j => νbs (ψ j)) atTop (𝓝 ν_c) :=
    hν_tend1.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hB_L1' : Tendsto (fun j => L1d (stp (rseq (ψ j)) (ρs (ψ j))) B_c) atTop (𝓝 0) :=
    hB_L1.comp hφ₃.tendsto_atTop
  have hr_top : Tendsto (fun j => rseq (ψ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (Nat.le_succ _) (hrseq (ψ j))) hψ_top
  -- 1. `A_c s ∈ F` for all `s ∈ [0, 1)`
  have hA_F : ∀ s ∈ Set.Ico (0 : ℝ) 1, A_c s ∈ F := hA_cl F hF (Eventually.of_forall fun j s hs => by
    have hfl : ⌊s * ((rseq (φ₁ (φ₂ j)) : ℝ) + 1)⌋₊ ≤ rseq (φ₁ (φ₂ j)) := (floor_cell (R := rseq (φ₁ (φ₂ j))) hs).1
    have h1 : 1 ≤ rseq (φ₁ (φ₂ j)) := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hrseq (φ₁ (φ₂ j)))
    simpa [stp, hℓeq (φ₁ (φ₂ j))] using hF_ℓ h1 (hρMs (φ₁ (φ₂ j))) (hνs (φ₁ (φ₂ j))) (hρQs (φ₁ (φ₂ j))) _ hfl)
  -- 2. `B_c ∈ QLe (Qty B.V ν_c)`
  have hB_QLe : B_c ∈ QLe (Qty B.V ν_c) := ⟨hB_QP, fun s hs =>
    le_of_closure (Qs := fun j => Qty B.V (νbs (φ₁ j)))
      (fun j => Qty_psd (hνs (φ₁ j)).1) (Qty_psd hν_c_mem.1) (tendsto_Qty hν_tend1)
      (fun j s' hs' => TinExt.stp_le (hρMs (φ₁ j)) (hρQs (φ₁ j)) s' hs') (fun F' hF' hev => hB_cl F' hF' hev s hs)⟩
  -- 3. `B.Ups ν_c ≤ 4 λ α δ + 20 λ² α c` and `IntType ν_c`
  have hUps_cont : Continuous B.Ups := by
    unfold CavB.Ups
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun a _ =>
      ((continuous_apply a).sub continuous_const).pow 2)
  have hUps_tend : Tendsto (fun j => B.Ups (νbs (ψ j))) atTop (𝓝 (B.Ups ν_c)) :=
    (hUps_cont.tendsto ν_c).comp hν_tend
  have hUps_c : B.Ups ν_c ≤ 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c :=
    le_of_tendsto' hUps_tend fun j => hUpss (ψ j)
  have hν_int : IntType ν_c := by
    refine ⟨hν_c_mem, fun x => ?_⟩
    have h1 : B.vk * (ν_c x - B.ν x) ^ 2 ≤ B.Ups ν_c := by
      unfold CavB.Ups
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun a => (ν_c a - B.ν a) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)) hvk
    have h2 : B.vk * (ν_c x - B.ν x) ^ 2 < B.vk * B.ν x ^ 2 := lt_of_le_of_lt (h1.trans hUps_c) (hint_cond x)
    have hvk_pos : 0 < B.vk := by
      by_contra hcon; push Not at hcon
      have hvk0 : B.vk = 0 := le_antisymm hcon hvk
      have := hint_cond x; rw [hvk0, zero_mul] at this
      have : 0 < 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c := by positivity
      linarith
    have hsq : (ν_c x - B.ν x) ^ 2 < B.ν x ^ 2 := lt_of_mul_lt_mul_left h2 hvk_pos.le
    have habs : |ν_c x - B.ν x| < B.ν x := by
      have hνx0 : 0 ≤ B.ν x := hB_ok.hν.1 x
      nlinarith [sq_abs (ν_c x - B.ν x), abs_nonneg (ν_c x - B.ν x)]
    linarith [(abs_lt.1 habs).1]
  -- 4. Convergence of `q_j := stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j)))` to `q_c := (λ²α/2) • (A_c + acPath c)`
  set q_c : ℝ → KM k := (B.lam ^ 2 * B.α / 2) • (A_c + acPath B.c)
  have hq_c_QP : q_c ∈ QP k := QP_smul_nonneg (by positivity) (QP_add' hA_QP (acPath_mem_QP hc0.le))
  have hq_L1 : Tendsto (fun j => L1d (stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j)))) q_c) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => L1d_nonneg _ _)
      (fun j => L1d_qN_ac hB_ok (rseq (ψ j)) (hRs (ψ j)).mono hA_QP) ?_
    have hdl : Tendsto (fun j => dl (rseq (ψ j))) atTop (𝓝 0) := dl_tendsto.comp hr_top
    have hdl2 : Tendsto (fun j => B.c * √(k : ℝ) * dl (rseq (ψ j))) atTop (𝓝 0) := by
      simpa [mul_assoc] using hdl.const_mul (B.c * √(k : ℝ))
    simpa [ψ] using (hA_L1.add hdl2).const_mul (B.lam ^ 2 * B.α / 2)
  -- 5. Stationarity: `dgnu B.V B.μ ν_c q_c = B_c` a.e. via `grad_max_tendsto`
  have hstat_ae : ∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1), dgnu B.V B.μ ν_c q_c s = B_c s := by
    set νstar : ℕ → Fin m → ℝ := fun j x =>
      nuR B.V B.μ (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j)))
        (fE B (rseq (ψ j)) (Sbs (ψ j)) (Hbs (ψ j)) (νbs (ψ j))) (ind x)
    have hνstar_mem : ∀ j, νstar j ∈ stdSimplex ℝ (Fin m) := fun j =>
      ⟨fun x => nuR_ind_nonneg hB_ok.hV hB_ok.hU _ _ x, sum_nuR_ind hB_ok.hV hB_ok.hU _ _⟩
    have hνstar_tend : Tendsto νstar atTop (𝓝 ν_c) := by
      rw [tendsto_pi_nhds]
      intro x
      have hdiff0 : Tendsto (fun j => νstar j x - νbs (ψ j) x) atTop (𝓝 0) := by
        have hinv : Tendsto (fun j => ((ψ j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hψ_top).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        refine squeeze_zero_norm (fun j => ?_) hinv
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hnus (ψ j) x
      have := hdiff0.add (tendsto_pi_nhds.1 hν_tend x)
      simpa using this
    have hq_QP : ∀ j, stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j))) ∈ QP k := fun j =>
      stp_QP (qN_mono hB_ok (hRs (ψ j)))
    have hfs : ∀ j, IsFstar B.V B.μ (νstar j) (stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j))))
        (fE B (rseq (ψ j)) (Sbs (ψ j)) (Hbs (ψ j)) (νbs (ψ j))) := fun j =>
      isFstar_stp_nuR hB_ok.hV hB_ok.hU _ (qN_mono hB_ok (hRs (ψ j)))
    have hgrad_lim := grad_max_tendsto hB_ok.hV hB_ok.hU hq_c_QP hν_int hνstar_mem hq_QP
      hνstar_tend hq_L1 (Eventually.of_forall hfs) hq_QP hq_L1
    have hL1_zero : L1d (dgnu B.V B.μ ν_c q_c) B_c = 0 := by
      have hW_dg : WPath (dgnu B.V B.μ ν_c q_c) (trK (1 : KM k)) :=
        QLe.wpath (isDPsi_dpsiF hB_ok.hV hB_ok.hU _ hq_c_QP).1
      have hle0 : L1d (dgnu B.V B.μ ν_c q_c) B_c ≤ 0 := by
        have htri : ∀ j, L1d (dgnu B.V B.μ ν_c q_c) B_c ≤
            L1d (dpsiF B.V B.μ (fE B (rseq (ψ j)) (Sbs (ψ j)) (Hbs (ψ j)) (νbs (ψ j)))
              (stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j))))) (dgnu B.V B.μ ν_c q_c) +
            (k : ℝ) ^ 2 * ((ψ j : ℝ) + 1)⁻¹ +
            L1d (stp (rseq (ψ j)) (ρs (ψ j))) B_c := fun j => by
          set D_step := stp (rseq (ψ j)) (dpsiStep B.V B.μ (fE B (rseq (ψ j)) (Sbs (ψ j)) (Hbs (ψ j)) (νbs (ψ j)))
            (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j))))
          set D_f := dpsiF B.V B.μ (fE B (rseq (ψ j)) (Sbs (ψ j)) (Hbs (ψ j)) (νbs (ψ j)))
            (stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j))))
          have hWDf : WPath D_f (trK (1 : KM k)) := QLe.wpath (isDPsi_dpsiF hB_ok.hV hB_ok.hU _ (hq_QP j)).1
          have hWDs : WPath D_step (trK (1 : KM k)) :=
            QLe.wpath (isDPsi_stp hB_ok.hV hB_ok.hU _ (qN_mono hB_ok (hRs (ψ j)))).1
          have h1 := hW_dg.L1d_tri hWDf hB_W
          have h2 := hWDf.L1d_tri hWDs hB_W
          have h3 := hWDs.L1d_tri (hW_ρ (ψ j)) hB_W
          have h_eq0 : L1d D_f D_step = 0 := by
            rw [L1d_comm]; exact L1d_dpsiF_stp hB_ok.hV hB_ok.hU _ (qN_mono hB_ok (hRs (ψ j)))
          have h_st : L1d D_step (stp (rseq (ψ j)) (ρs (ψ j))) ≤ (k : ℝ) ^ 2 * ((ψ j : ℝ) + 1)⁻¹ := by
            rw [L1d_comm]
            exact L1d_stp_le_sum (rseq (ψ j)) (ρs (ψ j)) _ (hstats (ψ j))
          rw [L1d_comm (dgnu B.V B.μ ν_c q_c) D_f] at h1
          linarith
        have ht : Tendsto (fun j =>
            L1d (dpsiF B.V B.μ (fE B (rseq (ψ j)) (Sbs (ψ j)) (Hbs (ψ j)) (νbs (ψ j)))
              (stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j))))) (dgnu B.V B.μ ν_c q_c) +
            (k : ℝ) ^ 2 * ((ψ j : ℝ) + 1)⁻¹ +
            L1d (stp (rseq (ψ j)) (ρs (ψ j))) B_c) atTop (𝓝 0) := by
          have hinv : Tendsto (fun j => (k : ℝ) ^ 2 * ((ψ j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hψ_top).atTop_add tendsto_const_nhds)).const_mul ((k : ℝ) ^ 2)
          simpa using (hgrad_lim.add hinv).add hB_L1'
        exact ge_of_tendsto' ht htri
      exact le_antisymm hle0 (L1d_nonneg _ _)
    exact ae_eq_of_L1d_zero (QLe.wpath (isDPsi_dpsiF hB_ok.hV hB_ok.hU _ hq_c_QP).1) hB_W hL1_zero
  -- 6. Value bound: pass `j → ∞` in `hvals (ψ j)`
  have hval_c : L_val - 5 * B.lam * B.c - δ ≤
      (B.α * B.lam)⁻¹ * (gnu B.V B.μ ν_c q_c + B.Ups ν_c) - B.lam / 2 * ipP A_c B_c + TinQ B.lam B.u (Qty B.V ν_c) B_c := by
    have h_lhs : Tendsto (fun j => L_val - 5 * B.lam * B.c - δ - ((ψ j : ℝ) + 1)⁻¹) atTop (𝓝 (L_val - 5 * B.lam * B.c - δ)) := by
      have hinv : Tendsto (fun j => ((ψ j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hψ_top).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    have h_gnu : Tendsto (fun j => gnu B.V B.μ (νbs (ψ j)) (stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j))))) atTop
        (𝓝 (gnu B.V B.μ ν_c q_c)) :=
      (lem_gtype_a hB_ok.hV hB_ok.hU).2 _ _ _ _ (fun j => hνs (ψ j))
        (fun j => stp_QP (qN_mono hB_ok (hRs (ψ j)))) hq_c_QP hν_tend hq_L1
    have h_ip : Tendsto (fun j => ipP (stp (rseq (ψ j)) (ℓs (ψ j))) (stp (rseq (ψ j)) (ρs (ψ j)))) atTop (𝓝 (ipP A_c B_c)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
        (by simpa [ψ] using (hA_L1.const_mul (k : ℝ)).add (hB_L1'.const_mul ((k : ℝ) * ((k : ℝ) * B.L ^ 2))))
      rw [Real.norm_eq_abs]
      simpa [mul_one] using ipP_sub_le (hW_ℓ (ψ j)) hA_W (hW_ρ (ψ j)) hB_W
    have h_tin : Tendsto (fun j => TinQ B.lam B.u (Qty B.V (νbs (ψ j))) (stp (rseq (ψ j)) (ρs (ψ j)))) atTop
        (𝓝 (TinQ B.lam B.u (Qty B.V ν_c) B_c)) :=
      (TinExt.lem_functionals_a_in_lip hlam hB_ok.hu.lipschitzWith).2 _ _ _ _
        (fun j => Qty_psd (hνs (ψ j)).1) (Qty_psd hν_c_mem.1)
        (fun j => ⟨stp_QP (hρMs (ψ j)), TinExt.stp_le (hρMs (ψ j)) (hρQs (ψ j))⟩)
        hB_QLe (tendsto_Qty hν_tend) hB_L1'
    have h_rhs : Tendsto (fun j =>
        (B.α * B.lam)⁻¹ * (gnu B.V B.μ (νbs (ψ j)) (stp (rseq (ψ j)) (qN B (rseq (ψ j)) (ℓs (ψ j)))) + B.Ups (νbs (ψ j))) -
          B.lam / 2 * ipP (stp (rseq (ψ j)) (ℓs (ψ j))) (stp (rseq (ψ j)) (ρs (ψ j))) +
          TinQ B.lam B.u (Qty B.V (νbs (ψ j))) (stp (rseq (ψ j)) (ρs (ψ j)))) atTop
        (𝓝 ((B.α * B.lam)⁻¹ * (gnu B.V B.μ ν_c q_c + B.Ups ν_c) - B.lam / 2 * ipP A_c B_c + TinQ B.lam B.u (Qty B.V ν_c) B_c)) :=
      (((h_gnu.add hUps_tend).const_mul _).sub (h_ip.const_mul _)).add h_tin
    exact le_of_tendsto_of_tendsto' h_lhs h_rhs fun j => hvals (ψ j)
  exact ⟨A_c, B_c, ν_c, hA_QP, hA_F, hB_QLe, hν_int, hUps_c, hstat_ae, hval_c⟩

end LimitR

end GaussianComparison.Cascade.Cav
