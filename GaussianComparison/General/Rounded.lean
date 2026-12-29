import GaussianComparison.General.AnnealedGaps
/-! The aspect ratio used in the finite identities is n/p. We encode a fixed
limiting ratio in the left reference blocks instead. This moves the whole
rounding error to the initial condition for the comparison. -/
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory
open GaussianComparison.Bridge
open GaussianComparison.Est (Consts fro)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3

namespace GaussianComparison.Annealed

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
  {N : ℕ} {Λ : Type*} [Fintype Λ]
  {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL] [MeasurableSpace ΞR]
  [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]
  {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K}

local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
local notation "W" => (ι → ΞL) × (κ → ΞR)
local notation "θs" => Frozen.Core.thS

variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
variable (B : ℝ)

/-- Error of the four population equations in units of 1/√n. -/
structure StartError (F : IIDFam Q FL FR Λ N) : Prop where
  pos : 0 ≤ B
  q : ∀ a b, |(∫ x, YQ FL F.C₀.QR a b x ∂PL) - F.C₀.QL a b| ≤ B * Q.s⁻¹
  c : ∀ a b, |(∫ x, Yχ FL F.C₀.QR a b x ∂PL) - F.C₀.χ0L a b| ≤ B * Q.s⁻¹
  qr : ∀ a b, ∫ x, YQ FR (Q.α • F.C₀.QL) a b x ∂PR = F.C₀.QR a b
  cr : ∀ a b, ∫ x, Yχ FR (Q.α • F.C₀.QL) a b x ∂PR = F.C₀.χ0R a b

theorem rounded_start (F : IIDFam Q FL FR Λ N) (fp : StartError PL PR B F) (w : W) :
    ‖βv (F.C w) 0‖ ≤ Sβ F PL PR w + B * Q.s⁻¹ := by
  have hB := fp.pos
  have hs := Q.s_pos
  have he : 0 ≤ B * Q.s⁻¹ := by positivity
  have RI := F.RI w
  have hr := np_ratio Q
  have hle : ∀ a b, tβ F PL PR w a b ≤ Sβ F PL PR w := fun a b =>
    (Finset.single_le_sum (f := fun b => tβ F PL PR w a b) (fun b _ => tβ_nonneg F PL PR w a b)
      (mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, tβ F PL PR w a b)
        (fun a _ => sum_nonneg fun b _ => tβ_nonneg F PL PR w a b) (mem_univ a))
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (Sβ_nonneg F PL PR w) he)).2 fun ⟨k, a, b⟩ => ?_
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (add_le_add (hle a b) (le_refl _))
  have x0 := devLi_nonneg PL (YQ FL F.C₀.QR a b) w.1
  have x1 := devLi_nonneg PL (Yχ FL F.C₀.QR a b) w.1
  have x2 := devRi_nonneg PR (YQ FR (Q.α • F.C₀.QL) a b) w.2
  have x3 := devRi_nonneg PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2
  fin_cases k
  · simp only [Fin.zero_eta]; rw [beta0_QL RI, F.hQR w, F.hQL w]
    refine (abs_sub_le _ (∫ x, YQ FL F.C₀.QR a b x ∂PL) _).trans (add_le_add ?_ (fp.q a b))
    show devLi PL (YQ FL F.C₀.QR a b) w.1 ≤ _
    unfold tβ; linarith
  · simp only [Fin.mk_one]; rw [beta0_QR RI, hr, F.hQL w, F.hQR w, ← fp.qr a b]
    show devRi PR (YQ FR (Q.α • F.C₀.QL) a b) w.2 ≤ _
    unfold tβ; linarith
  · simp only [Fin.reduceFinMk]; rw [beta0_χL RI, F.hQR w, F.hχL w]
    refine (abs_sub_le _ (∫ x, Yχ FL F.C₀.QR a b x ∂PL) _).trans (add_le_add ?_ (fp.c a b))
    show devLi PL (Yχ FL F.C₀.QR a b) w.1 ≤ _
    unfold tβ; linarith
  · simp only [Fin.reduceFinMk]; rw [beta0_χR RI, hr, F.hQL w, F.hχR w, ← fp.cr a b]
    show devRi PR (Yχ FR (Q.α • F.C₀.QL) a b) w.2 ≤ _
    unfold tβ; linarith

/-- **The bound for every row input** by integrable quantities of size `1/n`. -/
theorem rounded_quenched [Nonempty K] (F : IIDFam Q FL FR Λ N) (fp : StartError PL PR B F)
    (i : Fin 4 × K × K) (w : W) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫ g, (ent (F.m w) i (θs s g) - tgt F.C₀ i) ^ 2 ∂(gaussPi (N + 1)) ≤
      Vc F.C₀ Q (cT PL PR Q FL FR) / nR +
        2 * Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR)) ^ 2 * (Sβ F PL PR w ^ 2 + (1+B)^2 * nR⁻¹) +
        4 * cD F i * (Sg FL FR w - mS PL PR Q FL FR) ^ 2 := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hm := mS_nonneg (FL := FL) (FR := FR) PL PR Q
  have hc₀ : 0 ≤ cT PL PR Q FL FR := Real.sqrt_nonneg _
  have hV := Vc_nonneg F.C₀ Q hc₀
  have hD := cD_nonneg F i
  have hS := Sg_nonneg (FL := FL) (FR := FR) w
  have hBp := fp.pos
  have hβ0 := Sβ_nonneg F PL PR w
  rcases le_or_gt (Sg FL FR w) (2 * mS PL PR Q FL FR + 1) with hg | hb
  · have hf0 := gf0_Sg F w hg
    have hstart : ‖βv (F.C w) 0‖ ≤ ((Sβ F PL PR w + B * Q.s⁻¹) * Q.s) * Q.s⁻¹ := by
      rw [mul_inv_cancel_right₀ hs0.ne']; exact rounded_start PL PR B F fp w
    have hB := hB_of_start (F.H w) hc₀ hf0 (by positivity) hstart s hs
    rw [F.Kbc_eq] at hB
    have hv := var_ent (F.H w) (g4_of_coords (F.H w)) hc₀ hf0 hs i
    have hv' : ∫ g, ent (F.m w) i (θs s g) ^ 2 ∂(gaussPi (N + 1)) -
        (∫ g, ent (F.m w) i (θs s g) ∂(gaussPi (N + 1))) ^ 2 ≤ Vc F.C₀ Q (cT PL PR Q FL FR) / nR := by
      rw [← F.Vc_eq w]; exact hv
    rw [sq_dev (int_ent s i) (int_ent_sq' s i), ← F.tgt_eq w, ← βv_ent]
    set e := Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR))
    have he : 0 < e := Real.exp_pos _
    have hsi : 0 < Q.s⁻¹ := inv_pos.2 hs0
    have hβ : |βv (F.C w) s i| ≤ e * (Sβ F PL PR w + (1+B)*Q.s⁻¹) := by
      have h1 := norm_le_pi_norm (βv (F.C w) s) i
      rw [Real.norm_eq_abs] at h1
      have e1 : (1 + (Sβ F PL PR w + B * Q.s⁻¹) * Q.s) * e * Q.s⁻¹ = e * (Sβ F PL PR w + (1+B)*Q.s⁻¹) := by field_simp; ring
      rw [e1] at hB
      linarith
    have hβ2 : βv (F.C w) s i ^ 2 ≤ 2 * e ^ 2 * (Sβ F PL PR w ^ 2 + (1+B)^2 * nR⁻¹) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hβ 2).trans ?_
      rw [← sq_s_inv Q, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg (Sβ F PL PR w - (1+B)*Q.s⁻¹))]
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hD) (sq_nonneg (Sg FL FR w - mS PL PR Q FL FR))
    linarith
  · refine (dev_crude F i w hs).trans ?_
    have h1 : 1 + Sg FL FR w ≤ 2 * (Sg FL FR w - mS PL PR Q FL FR) := by linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hD
    have h4 : 0 ≤ Vc F.C₀ Q (cT PL PR Q FL FR) / nR := by positivity
    have h5 : 0 ≤ 2 * Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR)) ^ 2 * (Sβ F PL PR w ^ 2 + (1+B)^2 * nR⁻¹) := by
      positivity
    nlinarith
/-- The constant of `rounded_dev`. -/
noncomputable def roundedCE (F : IIDFam Q FL FR Λ N) (i : Fin 4 × K × K) : ℝ :=
  Vc F.C₀ Q (cT PL PR Q FL FR) + 2 * Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR)) ^ 2 * (VB PL PR F + (1+B)^2) +
    4 * cD F i * (2 * (variance (g0sq FL) PL + Q.α⁻¹ * variance (g0sq FR) PR))

/-- **`thm:main`, first display, annealed and in `L²`**: each entry of `Γ_{L,R}(x_s)`, `χ_{L,R}(H_s⁻¹)` satisfies
`E (entry − target)² ≤ C/n`, for every `s ∈ [0,1]`, with `E` over the row inputs and the Gaussian variables. -/
theorem rounded_dev [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2)
        (PA ι κ PL PR N) ∧
      ∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2 ∂(PA ι κ PL PR N) ≤ roundedCE PL PR B F i / nR := by
  have hn := nR_pos Q
  obtain ⟨i1, e1⟩ := Sβ_sq PL PR F hg4L hg4R
  obtain ⟨i2, e2⟩ := RS_var (ι := ι) (κ := κ) PL PR Q (memLp_gsq FL PL hg4L) (memLp_gsq FR PR hg4R)
  set e := Real.exp (Kbc F.C₀ Q K (cT PL PR Q FL FR))
  have j1 : Integrable (fun w => 2 * e ^ 2 * (Sβ F PL PR w ^ 2 + (1+B)^2 * nR⁻¹)) (PW ι κ PL PR) :=
    (i1.add (integrable_const _)).const_mul _
  have j2 : Integrable (fun w => 4 * cD F i * (Sg FL FR w - mS PL PR Q FL FR) ^ 2) (PW ι κ PL PR) :=
    i2.const_mul _
  have j0 : Integrable (fun w => Vc F.C₀ Q (cT PL PR Q FL FR) / nR + 2 * e ^ 2 * (Sβ F PL PR w ^ 2 + (1+B)^2 * nR⁻¹))
      (PW ι κ PL PR) := (integrable_const _).add j1
  obtain ⟨h1, h2⟩ := prod_bound (P := PW ι κ PL PR) (ν := gaussPi (N + 1))
    (((cont_entS F i s).sub continuous_const).pow 2).aestronglyMeasurable (fun p => sq_nonneg _)
    (fun w => int_ent_sq (m := F.m w) s i _) (j0.add j2) (fun w => rounded_quenched PL PR B F fp i w hs)
  refine ⟨h1, h2.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add j0 j2, integral_add (integrable_const _) j1, integral_const_mul, integral_const_mul,
    integral_add i1 (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have hD := cD_nonneg F i
  have k1 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * e ^ 2)
  have k2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 4 * cD F i)
  have hfin : roundedCE PL PR B F i / nR = Vc F.C₀ Q (cT PL PR Q FL FR) / nR +
      2 * e ^ 2 * (VB PL PR F / nR + (1+B)^2 * nR⁻¹) +
      4 * cD F i * (2 * (variance (g0sq FL) PL + Q.α⁻¹ * variance (g0sq FR) PR) / nR) := by
    unfold roundedCE; ring
  rw [hfin]
  have k2' : 4 * cD F i * ∫ w, (Sg FL FR w - mS PL PR Q FL FR) ^ 2 ∂(PW ι κ PL PR) ≤
    4 * cD F i * (2 * (variance (g0sq FL) PL + Q.α⁻¹ * variance (g0sq FR) PR) / nR) := k2
  linarith

end GaussianComparison.Annealed
