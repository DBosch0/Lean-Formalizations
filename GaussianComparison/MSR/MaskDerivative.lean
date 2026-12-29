import GaussianComparison.MSR.ObsVarLamPoincare
import GaussianComparison.MSR.MaskUniformObs

open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory
open GaussianComparison.Bridge GaussianComparison.Annealed
open GaussianComparison.Est (Consts)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000

namespace GaussianComparison.MSR


variable {M : ℕ} {ι κ K τ : Type*} [Fintype ι] [Fintype κ] [Fintype K] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {S : Cols K} (P : PopProb S τ (Inp M) (Inp M)) (V : KP S)

def RowFam.restrictInput {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {Y : Lay K} (F : RowFam B Y τ) (f : A → B) (hf : Continuous f) : RowFam A Y τ where
  R x := F.R (f x)
  ok x := F.ok (f x)
  cB := F.cB
  c₁ := F.c₁
  c₂ := F.c₂
  c₃ := F.c₃
  hcB := F.hcB
  hc₁ := F.hc₁
  hB x := F.hB (f x)
  hbd x := F.hbd (f x)
  cont_gr := by
    have h := F.cont_gr.comp (show Continuous (fun q : A × EuclideanSpace ℝ K => (f q.1,q.2)) from (hf.comp continuous_fst).prodMk continuous_snd)
    exact h
  cont_d := by
    have h := F.cont_d.comp (show Continuous (fun q : A × EuclideanSpace ℝ K => (f q.1,q.2)) from (hf.comp continuous_fst).prodMk continuous_snd)
    exact h

def RowFam.slice {Y : Lay K} (F : RowFam (Inp M) Y τ) (p : Pat M) : RowFam ℝ Y τ :=
  F.restrictInput (fun x => (x,p)) (continuous_id.prodMk continuous_const)

variable (sL : ι → Pat M) (sR : κ → Pat M)
noncomputable def PopProb.instAt (x : ι → ℝ) (y : κ → ℝ) :=
  P.inst V (fun i => (x i,sL i)) (fun j => (y j,sR j))

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "EK" => EuclideanSpace ℝ K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "θs" => Frozen.Core.thS
lemma PopProb.maskedDerivative [Nonempty ι] [Nonempty κ] {Q : Consts ι κ} (H : P.QHyps Q)
    {CL CR : ℝ} (hCL : ∀ p, RowFamC1 (P.FL.slice p) CL) (hCR : ∀ p, RowFamC1 (P.FR.slice p) CR)
    (o : Frozen.Obs Sp) {Cζ : ℝ} (hC : 0 ≤ Cζ) (q : ℕ)
    (h1 : ∀ z, ‖o.gΦ z‖ ≤ Cζ / Q.s * (1 + ‖z‖ / Q.s) ^ q)
    (g : Fin (NC ι κ K + 1) → ℝ) :
    ContDiff ℝ 1 (fun w : (ι → ℝ) × (κ → ℝ) => (P.instAt V sL sR w.1 w.2).core.X (θs 0 g)) ∧
    ContDiff ℝ 1 (fun w : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w.1 w.2).core.X (θs 0 g))) ∧
    ∀ w : (ι → ℝ) × (κ → ℝ),
      rowNormSq (fderiv ℝ (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w) ≤
        (max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)) ^ 2 * Cζ ^ 2 / nR *
          Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by
  have hα : (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) = P.α := by
    rw [np_ratio Q, H.hα]
  -- Noise vectors at `s = 0` depend only on `(V, g)`, NOT on `w`!
  let w₀ : (ι → ℝ) × (κ → ℝ) := (fun _ => 0, fun _ => 0)
  let zL : ι → EK := fun i => noiseMap ((P.instAt V sL sR w₀.1 w₀.2).ur (Sum.inl i)) g
  let zR : κ → EK := fun j => noiseMap ((P.instAt V sL sR w₀.1 w₀.2).ur (Sum.inr j)) g
  have hX0 : ∀ w : (ι → ℝ) × (κ → ℝ),
      (P.instAt V sL sR w.1 w.2).core.X (θs 0 g) =
        (∑ i : ι, embL (Sum.inl i) ((P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i))) +
        (∑ j : κ, embL (Sum.inr j) ((P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j))) := fun w => by
    have hsum : ∀ x : Sp, x = (∑ i : ι, embL (Sum.inl i) (rowL (Sum.inl i) x)) +
        (∑ j : κ, embL (Sum.inr j) (rowL (Sum.inr j) x)) := fun x => by
      have h := sum_embL_rowL x
      rw [Fintype.sum_sum_type] at h
      exact h.symm
    rw [hsum ((P.instAt V sL sR w.1 w.2).core.X (θs 0 g))]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      unfold PopProb.instAt
      rw [P.xL_eq V _ _ i g]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold PopProb.instAt
      rw [P.xR_eq V _ _ hα j g]; rfl
  -- `w ↦ X_0(w, g)` is `C¹`
  have hX0_cd : ContDiff ℝ 1 (fun w : (ι → ℝ) × (κ → ℝ) => (P.instAt V sL sR w.1 w.2).core.X (θs 0 g)) := by
    simp_rw [hX0]
    have hL : ContDiff ℝ 1 fun w : (ι → ℝ) × (κ → ℝ) =>
        (∑ i : ι, embL (Sum.inl i) ((P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i)) : Sp) := by
      refine contDiff_finsetSum fun i _ => ?_
      have ha : ContDiff ℝ 1 fun w : (ι → ℝ) × (κ → ℝ) => w.1 i :=
        (contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_fst
      have hs := ((P.FL.slice (sL i)).contDiff_sol (hCL (sL i)) (-V.χR) (zL i)).comp ha
      exact (embL (K := K) (Sum.inl i : ι ⊕ κ)).contDiff.comp hs
    have hR : ContDiff ℝ 1 fun w : (ι → ℝ) × (κ → ℝ) =>
        (∑ j : κ, embL (Sum.inr j) ((P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j)) : Sp) := by
      refine contDiff_finsetSum fun j _ => ?_
      have ha : ContDiff ℝ 1 fun w : (ι → ℝ) × (κ → ℝ) => w.2 j :=
        (contDiff_apply ℝ (fun _ : κ => ℝ) j).comp contDiff_snd
      have hs := ((P.FR.slice (sR j)).contDiff_sol (hCR (sR j)) (-(P.α • V.χL)) (zR j)).comp ha
      exact (embL (K := K) (Sum.inr j : ι ⊕ κ)).contDiff.comp hs
    exact hL.add hR
  -- `o.Φ` is `C¹`
  have hΦ_cd : ContDiff ℝ 1 o.Φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z => (o.hΦ z).differentiableAt, ?_⟩
    have e : fderiv ℝ o.Φ = fun z => innerSL ℝ (o.gΦ z) := funext fun z => (o.hΦ z).fderiv
    rw [e]
    exact (InnerProductSpace.toDual ℝ Sp).continuous.comp (o.hgΦ.continuous)
  refine ⟨hX0_cd, hΦ_cd.comp hX0_cd, fun w => ?_⟩
  set x := (P.instAt V sL sR w.1 w.2).core.X (θs 0 g)
  set KC : ℝ := max (P.FL.κr (-V.χR) * CL) (P.FR.κr (-(P.α • V.χL)) * CR)
  have hKC_L : P.FL.κr (-V.χR) * CL ≤ KC := le_max_left _ _
  have hKC_R : P.FR.κr (-(P.α • V.χL)) * CR ≤ KC := le_max_right _ _
  have hKC0 : 0 ≤ KC := (mul_nonneg (P.FL.κr_nonneg _) (hCL (sL (Classical.arbitrary ι))).hC).trans hKC_L
  -- Bound each `L`-row partial derivative
  have hpartL : ∀ i : ι,
      ‖fderiv ℝ (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w ∘L
        incL κ ℝ i‖ ≤ KC * ‖rowL (Sum.inl i) (o.gΦ x)‖ := fun i => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKC0 (norm_nonneg _)) fun η => ?_
    have hcomp : HasFDerivAt
        (fun ξ' : ℝ => o.Φ ((P.instAt V sL sR (Function.update w.1 i ξ') w.2).core.X (θs 0 g)))
        ((fderiv ℝ (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w) ∘L
          incL κ ℝ i) (w.1 i) := by
      have hupd : HasFDerivAt (fun ξ' : ℝ => (Function.update w.1 i ξ', w.2)) (incL κ ℝ i) (w.1 i) := by
        have h1 : (fun ξ' : ℝ => (Function.update w.1 i ξ', w.2)) =
            fun ξ' => w + incL κ ℝ i (ξ' - w.1 i) := by
          funext ξ'; ext k
          · simp only [incL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
              ContinuousLinearMap.single_apply, Prod.fst_add, Pi.add_apply]
            by_cases hk : k = i
            · subst hk; simp
            · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
          · simp [incL]
        rw [h1]
        have := ((hasFDerivAt_id (𝕜 := ℝ) (w.1 i)).sub_const (w.1 i))
        have h2 := (incL κ ℝ i).hasFDerivAt.comp (w.1 i) this |>.const_add w
        simpa using h2
      have hF : HasFDerivAt (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g)))
          (fderiv ℝ (fun w' => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w) (Function.update w.1 i (w.1 i), w.2) := by
        rw [Function.update_eq_self]
        exact ((hΦ_cd.comp hX0_cd).differentiable one_ne_zero w).hasFDerivAt
      exact hF.comp (w.1 i) hupd
    have hupd_eq : ∀ ξ' : ℝ,
        (P.instAt V sL sR (Function.update w.1 i ξ') w.2).core.X (θs 0 g) =
          x + embL (Sum.inl i) ((P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i) - (P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i)) := fun ξ' => by
      have h1' := hX0 (Function.update w.1 i ξ', w.2)
      dsimp only at h1'
      have h2' := hX0 w
      have hdiff : (∑ i' : ι, embL (Sum.inl i') ((P.FL.slice (sL i')).sol (Function.update w.1 i ξ' i') (-V.χR) (zL i')) : Sp) -
          (∑ i' : ι, embL (Sum.inl i') ((P.FL.slice (sL i')).sol (w.1 i') (-V.χR) (zL i'))) =
          embL (Sum.inl i) ((P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i) - (P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun i' _ hi' => by
          rw [Function.update_of_ne hi', sub_self]) (by simp)]
        rw [Function.update_self, map_sub]
      rw [h1', show x = _ from h2', ← hdiff]
      abel
    have hcomp2 : HasFDerivAt
        (fun ξ' : ℝ => o.Φ ((P.instAt V sL sR (Function.update w.1 i ξ') w.2).core.X (θs 0 g)))
        ((innerSL ℝ (o.gΦ x)) ∘L (embL (Sum.inl i) ∘L fderiv ℝ (fun ξ' => (P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i)) (w.1 i)))
        (w.1 i) := by
      simp_rw [hupd_eq]
      have hd_sol : HasFDerivAt (fun ξ' : ℝ => (P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i) - (P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i))
          (fderiv ℝ (fun ξ' => (P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i)) (w.1 i)) (w.1 i) :=
        (((P.FL.slice (sL i)).contDiff_sol (hCL (sL i)) (-V.χR) (zL i)).differentiable one_ne_zero (w.1 i)).hasFDerivAt.sub_const _
      have hd_x : HasFDerivAt
          (fun ξ' : ℝ => x + embL (Sum.inl i) ((P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i) - (P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i)))
          (embL (Sum.inl i) ∘L fderiv ℝ (fun ξ' => (P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i)) (w.1 i)) (w.1 i) :=
        ((embL (Sum.inl i)).hasFDerivAt.comp (w.1 i) hd_sol).const_add x
      have hΦx : HasFDerivAt o.Φ (innerSL ℝ (o.gΦ x))
          (x + embL (Sum.inl i) ((P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i) - (P.FL.slice (sL i)).sol (w.1 i) (-V.χR) (zL i))) := by
        simpa using o.hΦ x
      exact hΦx.comp (w.1 i) hd_x
    have hu := hcomp.unique hcomp2
    rw [hu]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm, inner_embL, Real.norm_eq_abs]
    have h1' := abs_real_inner_le_norm (fderiv ℝ (fun ξ' => (P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i)) (w.1 i) η)
      (rowL (Sum.inl i) (o.gΦ x))
    have h2' := (ContinuousLinearMap.le_opNorm _ η).trans
      (mul_le_mul_of_nonneg_right (((P.FL.slice (sL i)).norm_fderiv_sol_le (hCL (sL i)) V.sokL (zL i) (w.1 i)).trans hKC_L) (norm_nonneg η))
    calc |⟪fderiv ℝ (fun ξ' => (P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i)) (w.1 i) η, rowL (Sum.inl i) (o.gΦ x)⟫|
        ≤ ‖fderiv ℝ (fun ξ' => (P.FL.slice (sL i)).sol ξ' (-V.χR) (zL i)) (w.1 i) η‖ * ‖rowL (Sum.inl i) (o.gΦ x)‖ := h1'
      _ ≤ (KC * ‖η‖) * ‖rowL (Sum.inl i) (o.gΦ x)‖ := mul_le_mul_of_nonneg_right h2' (norm_nonneg _)
      _ = KC * ‖rowL (Sum.inl i) (o.gΦ x)‖ * ‖η‖ := by ring
  -- Bound each `R`-row partial derivative
  have hpartR : ∀ j : κ,
      ‖fderiv ℝ (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w ∘L
        incR ι ℝ j‖ ≤ KC * ‖rowL (Sum.inr j) (o.gΦ x)‖ := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKC0 (norm_nonneg _)) fun η => ?_
    have hcomp : HasFDerivAt
        (fun ς' : ℝ => o.Φ ((P.instAt V sL sR w.1 (Function.update w.2 j ς')).core.X (θs 0 g)))
        ((fderiv ℝ (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w) ∘L
          incR ι ℝ j) (w.2 j) := by
      have hupd : HasFDerivAt (fun ς' : ℝ => (w.1, Function.update w.2 j ς')) (incR ι ℝ j) (w.2 j) := by
        have h1' : (fun ς' : ℝ => (w.1, Function.update w.2 j ς')) =
            fun ς' => w + incR ι ℝ j (ς' - w.2 j) := by
          funext ς'; ext k
          · simp [incR]
          · simp only [incR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
              ContinuousLinearMap.single_apply, Prod.snd_add, Pi.add_apply]
            by_cases hk : k = j
            · subst hk; simp
            · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
        rw [h1']
        have := ((hasFDerivAt_id (𝕜 := ℝ) (w.2 j)).sub_const (w.2 j))
        have h2' := ((incR ι ℝ j).hasFDerivAt.comp (w.2 j) this).const_add w
        simpa using h2'
      have hF : HasFDerivAt (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g)))
          (fderiv ℝ (fun w' => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w) (w.1, Function.update w.2 j (w.2 j)) := by
        rw [Function.update_eq_self]
        exact ((hΦ_cd.comp hX0_cd).differentiable one_ne_zero w).hasFDerivAt
      exact hF.comp (w.2 j) hupd
    have hupd_eq : ∀ ς' : ℝ,
        (P.instAt V sL sR w.1 (Function.update w.2 j ς')).core.X (θs 0 g) =
          x + embL (Sum.inr j) ((P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j) - (P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j)) := fun ς' => by
      have h1' := hX0 (w.1, Function.update w.2 j ς')
      dsimp only at h1'
      have h2' := hX0 w
      have hdiff : (∑ j' : κ, embL (Sum.inr j') ((P.FR.slice (sR j')).sol (Function.update w.2 j ς' j') (-(P.α • V.χL)) (zR j')) : Sp) -
          (∑ j' : κ, embL (Sum.inr j') ((P.FR.slice (sR j')).sol (w.2 j') (-(P.α • V.χL)) (zR j'))) =
          embL (Sum.inr j) ((P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j) - (P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j (fun j' _ hj' => by
          rw [Function.update_of_ne hj', sub_self]) (by simp)]
        rw [Function.update_self, map_sub]
      rw [h1', show x = _ from h2', ← hdiff]
      abel
    have hcomp2 : HasFDerivAt
        (fun ς' : ℝ => o.Φ ((P.instAt V sL sR w.1 (Function.update w.2 j ς')).core.X (θs 0 g)))
        ((innerSL ℝ (o.gΦ x)) ∘L (embL (Sum.inr j) ∘L fderiv ℝ (fun ς' => (P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j)))
        (w.2 j) := by
      simp_rw [hupd_eq]
      have hd_sol : HasFDerivAt
          (fun ς' : ℝ => (P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j) - (P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j))
          (fderiv ℝ (fun ς' => (P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j)) (w.2 j) :=
        (((P.FR.slice (sR j)).contDiff_sol (hCR (sR j)) (-(P.α • V.χL)) (zR j)).differentiable one_ne_zero (w.2 j)).hasFDerivAt.sub_const _
      have hd_x : HasFDerivAt
          (fun ς' : ℝ => x + embL (Sum.inr j) ((P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j) - (P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j)))
          (embL (Sum.inr j) ∘L fderiv ℝ (fun ς' => (P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j)) (w.2 j) :=
        ((embL (Sum.inr j)).hasFDerivAt.comp (w.2 j) hd_sol).const_add x
      have hΦx : HasFDerivAt o.Φ (innerSL ℝ (o.gΦ x))
          (x + embL (Sum.inr j) ((P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j) - (P.FR.slice (sR j)).sol (w.2 j) (-(P.α • V.χL)) (zR j))) := by
        simpa using o.hΦ x
      exact hΦx.comp (w.2 j) hd_x
    have hu := hcomp.unique hcomp2
    rw [hu]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm, inner_embL, Real.norm_eq_abs]
    have h1' := abs_real_inner_le_norm (fderiv ℝ (fun ς' => (P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j) η)
      (rowL (Sum.inr j) (o.gΦ x))
    have h2' := (ContinuousLinearMap.le_opNorm _ η).trans
      (mul_le_mul_of_nonneg_right (((P.FR.slice (sR j)).norm_fderiv_sol_le (hCR (sR j)) (V.sokR P.α) (zR j) (w.2 j)).trans hKC_R) (norm_nonneg η))
    calc |⟪fderiv ℝ (fun ς' => (P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j) η, rowL (Sum.inr j) (o.gΦ x)⟫|
        ≤ ‖fderiv ℝ (fun ς' => (P.FR.slice (sR j)).sol ς' (-(P.α • V.χL)) (zR j)) (w.2 j) η‖ * ‖rowL (Sum.inr j) (o.gΦ x)‖ := h1'
      _ ≤ (KC * ‖η‖) * ‖rowL (Sum.inr j) (o.gΦ x)‖ := mul_le_mul_of_nonneg_right h2' (norm_nonneg _)
      _ = KC * ‖rowL (Sum.inr j) (o.gΦ x)‖ * ‖η‖ := by ring
  -- Sum squares over all rows
  have hsum_norm : (∑ i : ι, ‖rowL (Sum.inl i) (o.gΦ x)‖ ^ 2) + (∑ j : κ, ‖rowL (Sum.inr j) (o.gΦ x)‖ ^ 2) =
      ‖o.gΦ x‖ ^ 2 := by
    rw [← Fintype.sum_sum_type (f := fun r : ι ⊕ κ => ‖rowL r (o.gΦ x)‖ ^ 2)]
    have e : ∀ r : ι ⊕ κ, ‖rowL r (o.gΦ x)‖ ^ 2 = ∑ a : K, (o.gΦ x (r, a)) ^ 2 := fun r => by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    simp_rw [e]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
  have hrns : rowNormSq (fderiv ℝ (fun w' : (ι → ℝ) × (κ → ℝ) => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w) ≤
      KC ^ 2 * ‖o.gΦ x‖ ^ 2 := by
    unfold rowNormSq
    have sumL : ∑ i : ι, ‖fderiv ℝ (fun w' => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w ∘L incL κ ℝ i‖ ^ 2 ≤
        ∑ i : ι, KC ^ 2 * ‖rowL (Sum.inl i) (o.gΦ x)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpartL i) 2
    have sumR : ∑ j : κ, ‖fderiv ℝ (fun w' => o.Φ ((P.instAt V sL sR w'.1 w'.2).core.X (θs 0 g))) w ∘L incR ι ℝ j‖ ^ 2 ≤
        ∑ j : κ, KC ^ 2 * ‖rowL (Sum.inr j) (o.gΦ x)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpartR j) 2
    rw [← Finset.mul_sum] at sumL sumR
    rw [← hsum_norm, mul_add]
    exact add_le_add sumL sumR
  -- Bound `‖o.gΦ x‖^2 ≤ Cζ^2 / nR * Wt^(4*(q+1))`
  have hB := (P.instAt V sL sR w.1 w.2).bhyps H.h3 H.h4 H.hQ
  have hW1 := Mask.one_le_Wt hB (θs 0 g)
  have hk : 1 ≤ (P.instAt V sL sR w.1 w.2).core.κb (θs 0 g) ^ 5 := one_le_pow₀ (hB.hκ _)
  have hZ0 : 0 ≤ 1 + ‖x‖ / Q.s := by have := Q.s_pos; positivity
  have hZ : 1 + ‖x‖ / Q.s ≤ Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) := le_mul_of_one_le_left hZ0 hk
  have hg2 : ‖o.gΦ x‖ ^ 2 ≤ Cζ ^ 2 / nR * Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by
    have h1sq : ‖o.gΦ x‖ ^ 2 ≤ (Cζ / Q.s) ^ 2 * ((1 + ‖x‖ / Q.s) ^ q) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2
    rw [div_pow, Q.s_sq, ← pow_mul] at h1sq
    have hpow : (1 + ‖x‖ / Q.s) ^ (q * 2) ≤ Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) :=
      (pow_le_pow_left₀ hZ0 hZ _).trans (pow_le_pow_right₀ hW1 (by omega))
    exact h1sq.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg (sq_nonneg Cζ) (nR_pos Q).le))
  calc rowNormSq _ ≤ KC ^ 2 * ‖o.gΦ x‖ ^ 2 := hrns
    _ ≤ KC ^ 2 * (Cζ ^ 2 / nR * Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) ^ (4 * (q + 1))) :=
        mul_le_mul_of_nonneg_left hg2 (sq_nonneg KC)
    _ = KC ^ 2 * Cζ ^ 2 / nR * Mask.Wt (P.instAt V sL sR w.1 w.2).core (θs 0 g) ^ (4 * (q + 1)) := by ring

end GaussianComparison.MSR
