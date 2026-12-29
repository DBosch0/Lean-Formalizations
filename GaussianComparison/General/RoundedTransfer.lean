import GaussianComparison.General.RoundedFamily
import GaussianComparison.General.ValueCubic

/-! Transfer of the rounded initial condition to order parameters, observables and values. -/
open scoped ENNReal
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

local notation "kR" => (Fintype.card K : ℝ)
variable (PL : Measure ΞL) (PR : Measure ΞR) [IsProbabilityMeasure PL] [IsProbabilityMeasure PR]
variable (B : ℝ)
/-- The constant of `rounded_eχ_ann`, `rounded_eΔ_ann`. -/
noncomputable def roundedCD (F : IIDFam Q FL FR Λ N) : ℝ := 2 * (1 + Q.α ^ 2) * ∑ i, roundedCE PL PR B F i

lemma rounded_dev_D [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (j₁ j₂ : Fin 4) {D : W × (Fin (N + 1) → ℝ) → ℝ}
    (hD : ∀ p, D p = fro (fun a b => ent (F.m p.1) (j₁, a, b) (θs s p.2) - tgt F.C₀ (j₁, a, b)) +
      nR / pR * fro (fun a b => ent (F.m p.1) (j₂, a, b) (θs s p.2) - tgt F.C₀ (j₂, a, b)))
    (hDc : Continuous D) :
    Integrable (fun p => D p ^ 2) (PA ι κ PL PR N) ∧ ∫ p, D p ^ 2 ∂(PA ι κ PL PR N) ≤ roundedCD PL PR B F / nR := by
  set dv : Fin 4 × K × K → W × (Fin (N + 1) → ℝ) → ℝ := fun i p =>
    (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2 with hdv
  have hi := fun i => rounded_dev PL PR B F fp hg4L hg4R i hs
  have hpt : ∀ p, D p ^ 2 ≤ 2 * (1 + Q.α ^ 2) * ∑ i, dv i p := fun p => by
    rw [hD, np_eq Q]
    set A := fro (fun a b => ent (F.m p.1) (j₁, a, b) (θs s p.2) - tgt F.C₀ (j₁, a, b))
    set B := fro (fun a b => ent (F.m p.1) (j₂, a, b) (θs s p.2) - tgt F.C₀ (j₂, a, b))
    have hsum : ∀ j : Fin 4, ∑ a, ∑ b, dv (j, a, b) p ≤ ∑ i, dv i p := fun j => by
      rw [Fintype.sum_prod_type (f := fun i => dv i p)]
      simp only [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j => ∑ a, ∑ b, dv (j, a, b) p)
        (fun j _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
    have hA : A ^ 2 ≤ ∑ i, dv i p := by
      refine le_trans (le_of_eq ?_) (hsum j₁)
      simp only [A, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    have hB : B ^ 2 ≤ ∑ i, dv i p := by
      refine le_trans (le_of_eq ?_) (hsum j₂)
      simp only [B, fro, Est.froSq, dv]; exact Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (A - Q.α * B), mul_le_mul_of_nonneg_left hB (sq_nonneg Q.α)]
  have hs' : Integrable (fun p => 2 * (1 + Q.α ^ 2) * ∑ i, dv i p) (PA ι κ PL PR N) :=
    (integrable_finsetSum _ fun i _ => (hi i).1).const_mul _
  have hDi : Integrable (fun p => D p ^ 2) (PA ι κ PL PR N) :=
    hs'.mono' (hDc.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨hDi, (integral_mono hDi hs' hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).1, roundedCD, mul_div_assoc, Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hi i).2) (by positivity)

theorem rounded_eχ_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2) (PA ι κ PL PR N) ∧
      ∫ p, eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2 ∂(PA ι κ PL PR N) ≤ roundedCD PL PR B F / nR :=
  rounded_dev_D PL PR B F fp hg4L hg4R hs 3 2 (fun p => rfl) ((continuous_eχ F.C₀).comp (cont_GS F s))

theorem rounded_eΔ_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun p : W × (Fin (N + 1) → ℝ) => eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2)
        (PA ι κ PL PR N) ∧
      ∫ p, eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2 ∂(PA ι κ PL PR N) ≤ roundedCD PL PR B F / nR :=
  rounded_dev_D PL PR B F fp hg4L hg4R hs 1 0 (fun p => rfl)
    ((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp (cont_XS F s)))
theorem rounded_mean_ent_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ p, ent (F.m p.1) i (θs s p.2) ∂(PA ι κ PL PR N) - tgt F.C₀ i| ≤
      Real.sqrt (roundedCE PL PR B F i) / Q.s := by
  have hn := nR_pos Q
  obtain ⟨hi2, hbd⟩ := rounded_dev PL PR B F fp hg4L hg4R i hs
  have hm : MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) 2
      (PA ι κ PL PR N) :=
    (memLp_two_iff_integrable_sq ((cont_entS F i s).sub continuous_const).aestronglyMeasurable).2 hi2
  have hi1 : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i)
      (PA ι κ PL PR N) := hm.integrable one_le_two
  have hsub : ∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ∂(PA ι κ PL PR N) =
      ∫ p, ent (F.m p.1) i (θs s p.2) ∂(PA ι κ PL PR N) - tgt F.C₀ i := by
    have hX : Integrable (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2)) (PA ι κ PL PR N) :=
      (hi1.add (integrable_const (tgt F.C₀ i))).congr (Filter.Eventually.of_forall fun p => by simp)
    rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul]
  have hCE : 0 ≤ roundedCE PL PR B F i := by
    have hnn : 0 ≤ roundedCE PL PR B F i / nR := (integral_nonneg fun _ => sq_nonneg _).trans hbd
    exact (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => by linarith)
  rw [← hsub]
  calc |∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ∂(PA ι κ PL PR N)|
      ≤ Real.sqrt (∫ p, (ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) ^ 2 ∂(PA ι κ PL PR N)) :=
        abs_integral_le_sqrt_integral_sq (PA ι κ PL PR N) hi1 hi2
    _ ≤ Real.sqrt (roundedCE PL PR B F i / nR) := Real.sqrt_le_sqrt hbd
    _ = Real.sqrt (roundedCE PL PR B F i) / Q.s := by rw [Real.sqrt_div hCE]; rfl

/-- **`lem:var`, annealed variance of entries of `Γ_{L,R}` and `χ_{L,R}`**:
`Var(entry(s)) ≤ roundedCE i / n` for all `s ∈ [0,1]`. -/
theorem rounded_var_ent_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (i : Fin 4 × K × K) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    variance (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2)) (PA ι κ PL PR N) ≤
      roundedCE PL PR B F i / nR := by
  obtain ⟨hi2, hbd⟩ := rounded_dev PL PR B F fp hg4L hg4R i hs
  have hm : MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2) - tgt F.C₀ i) 2
      (PA ι κ PL PR N) :=
    (memLp_two_iff_integrable_sq ((cont_entS F i s).sub continuous_const).aestronglyMeasurable).2 hi2
  have hX : MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) i (θs s p.2)) 2 (PA ι κ PL PR N) :=
    (hm.add (memLp_const (tgt F.C₀ i))).ae_eq (Filter.Eventually.of_forall fun p => by simp)
  exact (variance_le_integral_sq_sub (PA ι κ PL PR N) hX (tgt F.C₀ i)).trans hbd

private lemma memLp_sum {α β : Type*} [MeasurableSpace β] (μ : Measure β) (t : Finset α)
    (f : α → β → ℝ) (hf : ∀ a ∈ t, MemLp (f a) 2 μ) :
    MemLp (fun p => ∑ a ∈ t, f a p) 2 μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [memLp_const]
  | insert a t ha ih =>
    have e : (fun p => ∑ x ∈ insert a t, f x p) = fun p => f a p + ∑ x ∈ t, f x p :=
      funext fun p => Finset.sum_insert ha
    rw [e]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- **`lem:var`, annealed variance of general linear functionals `tr(Θᵀ Γ_{L,R})` and `tr(Θᵀ χ_{L,R})`**:
for any `j : Fin 4` and `Θ : Matrix K K ℝ`,
`Var(∑_{a,b} Θ_{ab} entry_{j,a,b}(s)) ≤ ‖Θ‖_F² (∑_{a,b} roundedCE(j,a,b)) / n`. -/
theorem rounded_var_lin_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (j : Fin 4) (Θ : Matrix K K ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    variance (fun p : W × (Fin (N + 1) → ℝ) => ∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2))
        (PA ι κ PL PR N) ≤
      (∑ a : K, ∑ b : K, Θ a b ^ 2) * (∑ a : K, ∑ b : K, roundedCE PL PR B F (j, a, b)) / nR := by
  have hi := fun a b => rounded_dev PL PR B F fp hg4L hg4R (j, a, b) hs
  have hXm : ∀ a b, MemLp (fun p : W × (Fin (N + 1) → ℝ) => ent (F.m p.1) (j, a, b) (θs s p.2)) 2
      (PA ι κ PL PR N) := fun a b => by
    have hm := (memLp_two_iff_integrable_sq
      ((cont_entS F (j, a, b) s).sub continuous_const).aestronglyMeasurable).2 (hi a b).1
    exact (hm.add (memLp_const (tgt F.C₀ (j, a, b)))).ae_eq (Filter.Eventually.of_forall fun p => by simp)
  have hsumM : MemLp (fun p : W × (Fin (N + 1) → ℝ) =>
      ∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2)) 2 (PA ι κ PL PR N) :=
    memLp_sum (PA ι κ PL PR N) Finset.univ
      (fun a (p : W × (Fin (N + 1) → ℝ)) => ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2))
      fun a _ => memLp_sum (PA ι κ PL PR N) Finset.univ
        (fun b (p : W × (Fin (N + 1) → ℝ)) => Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2))
        fun b _ => (hXm a b).const_mul (Θ a b)
  set c : ℝ := ∑ a : K, ∑ b : K, Θ a b * tgt F.C₀ (j, a, b)
  refine (variance_le_integral_sq_sub (PA ι κ PL PR N) hsumM c).trans ?_
  have hpt : ∀ p : W × (Fin (N + 1) → ℝ),
      (∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2) - c) ^ 2 ≤
        (∑ a : K, ∑ b : K, Θ a b ^ 2) *
          ∑ a : K, ∑ b : K, (ent (F.m p.1) (j, a, b) (θs s p.2) - tgt F.C₀ (j, a, b)) ^ 2 := fun p => by
    have hsub : ∑ a : K, ∑ b : K, Θ a b * ent (F.m p.1) (j, a, b) (θs s p.2) - c =
        ∑ q : K × K, Θ q.1 q.2 * (ent (F.m p.1) (j, q.1, q.2) (θs s p.2) - tgt F.C₀ (j, q.1, q.2)) := by
      simp only [c, Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q : K × K => Θ q.1 q.2)
      (fun q : K × K => ent (F.m p.1) (j, q.1, q.2) (θs s p.2) - tgt F.C₀ (j, q.1, q.2))
    simpa only [Fintype.sum_prod_type] using hcs
  have hint_rhs : Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      (∑ a : K, ∑ b : K, Θ a b ^ 2) *
        ∑ a : K, ∑ b : K, (ent (F.m p.1) (j, a, b) (θs s p.2) - tgt F.C₀ (j, a, b)) ^ 2)
      (PA ι κ PL PR N) :=
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).1).const_mul _
  refine (integral_mono ((hsumM.sub (memLp_const c)).integrable_sq) hint_rhs hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).1]
  simp_rw [integral_finsetSum _ fun b _ => (hi _ b).1]
  rw [mul_div_assoc, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun b _ => (hi a b).2
/-- The constant of `rounded_obs_ann`. It depends only on the scalars of `Q`, the order parameters and the row laws. -/
noncomputable def rounded_cObsA (F : IIDFam Q FL FR Λ N) : ℝ :=
  cObs F.C₀ Q K (Real.sqrt (Real.sqrt (MZ PL PR F 2))) (Real.sqrt (roundedCD PL PR B F))

/-- **`thm:obs`**, in the paper's form: the expectations are over the row inputs, `X` and `ψ`, and `s ∈ [0,1]` is
arbitrary. The hypotheses `i4`, `i2`, `iΦ` say that the moments exist (polynomial growth in the paper). -/
theorem rounded_obs_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {o : W → Frozen.Obs Sp} (ho : MeasObs o) {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (iΦ : ∀ s ∈ Set.Icc (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      (o p.1).Φ ((F.m p.1).X (θs s p.2))) (PA ι κ PL PR N))
    (i4 : ∀ s ∈ Set.Ioo (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      ‖(o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 4) (PA ι κ PL PR N))
    (h4 : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∫ p, ‖(o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 4 ∂(PA ι κ PL PR N) ≤ M₁ ^ 4)
    (i2 : ∀ s ∈ Set.Ioo (0:ℝ) 1, Integrable (fun p : W × (Fin (N + 1) → ℝ) =>
      ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 2) (PA ι κ PL PR N))
    (h2 : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      ∫ p, ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs s p.2))‖ ^ 2 ∂(PA ι κ PL PR N) ≤ M₂ ^ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ p, (o p.1).Φ ((F.m p.1).X (θs s p.2)) ∂(PA ι κ PL PR N) -
        ∫ p, (o p.1).Φ ((F.m p.1).X (θs 0 p.2)) ∂(PA ι κ PL PR N)| ≤
      rounded_cObsA PL PR B F * (M₁ + Q.s * M₂) := by
  have hn := nR_pos Q
  have hs0 := Q.s_pos
  have hsq : ∀ (Y : ℝ), 0 ≤ Y → (Real.sqrt Y * Q.s⁻¹) ^ 2 = Y / nR := fun Y hY => by
    rw [mul_pow, Real.sq_sqrt hY, sq_s_inv]; rfl
  have e2L : Integrable (fun ξ => g0sq FL ξ ^ 2) PL := by
    refine hg4L.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [g0sq]; ring
  have e2R : Integrable (fun ς => g0sq FR ς ^ 2) PR := by
    refine hg4R.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [g0sq]; ring
  have hZ := fun t (ht : t ∈ Set.Icc (0:ℝ) 1) => Zk_ann PL PR F 2 e2L e2R ht
  have hMZ : 0 ≤ MZ PL PR F 2 := (integral_nonneg fun p => by positivity).trans (hZ 0 ⟨le_rfl, zero_le_one⟩).2
  have hCD : 0 ≤ roundedCD PL PR B F := by
    have h := (integral_nonneg fun p => sq_nonneg _).trans (rounded_eχ_ann PL PR B F fp hg4L hg4R ⟨le_rfl, zero_le_one⟩).2
    rw [le_div_iff₀ hn, zero_mul] at h; exact h
  set M := Real.sqrt (Real.sqrt (MZ PL PR F 2)) with hMd
  have hM4 : M ^ 4 = MZ PL PR F 2 := by
    rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, hMd, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hMZ]
  set Ct := rounded_cObsA PL PR B F * (M₁ + Q.s * M₂) with hCt
  -- the bound at each time
  have hb : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∫⁻ p, ENNReal.ofReal (bnd F o t p) ∂(PA ι κ PL PR N) ≤ ENNReal.ofReal Ct := by
    intro t ht
    have ht' := Set.Ioo_subset_Icc_self ht
    have sec : Measurable fun p : W × (Fin (N + 1) → ℝ) => (t, p) := measurable_prodMk_left
    obtain ⟨iχ, eχ'⟩ := rounded_eχ_ann PL PR B F fp hg4L hg4R ht'
    obtain ⟨iΔ, eΔ'⟩ := rounded_eΔ_ann PL PR B F fp hg4L hg4R ht'
    rw [← hsq _ hCD] at eχ' eΔ'
    obtain ⟨iz, ez⟩ := hZ t ht'
    obtain ⟨hI, hE⟩ := holder_ann (μ := PA ι κ PL PR N)
      (gg := fun p => ‖(o p.1).gΦ ((F.m p.1).X (θs t p.2))‖)
      (hh := fun p => ‖fderiv ℝ (o p.1).gΦ ((F.m p.1).X (θs t p.2))‖)
      (Z := fun p => 1 + ‖(F.m p.1).X (θs t p.2)‖ / Q.s)
      (a := fun p => eχ F.C₀ (Gm (F.m p.1) (θs t p.2)))
      (b := fun p => eΔ F.C₀ (ofLp ((F.m p.1).X (θs t p.2))))
      ((meas_gg ho F).comp sec).aestronglyMeasurable ((meas_hh ho F).comp sec).aestronglyMeasurable
      (continuous_const.add ((cont_XS F t).norm.div_const _)).aestronglyMeasurable
      ((continuous_eχ F.C₀).comp (cont_GS F t)).aestronglyMeasurable
      ((continuous_eΔ F.C₀).comp ((PiLp.continuous_ofLp 2 _).comp (cont_XS F t))).aestronglyMeasurable
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun _ => add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hs0.le))
      (fun _ => eχ_nonneg' F _) (fun _ => eΔ_nonneg' F _) hM1 hM2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (cO1_nonneg (K := K) Q) (cO2_nonneg (K := K) Q) Q.s_one (i4 t ht) (h4 t ht) (i2 t ht) (h2 t ht)
      iz (ez.trans_eq hM4.symm) iχ eχ' iΔ eΔ'
    have h0 : ∀ p, 0 ≤ bnd F o t p := fun p => (abs_nonneg _).trans (abs_RHS_le F o t p)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := bnd F o t) hI (Filter.Eventually.of_forall h0)]
    exact ENNReal.ofReal_le_ofReal hE
  have hCt0 : 0 ≤ Ct := by
    have : 0 ≤ rounded_cObsA PL PR B F := by
      unfold rounded_cObsA cObs
      have := cO1_nonneg (K := K) Q; have := cO2_nonneg (K := K) Q
      positivity
    positivity
  -- conditionally on `w`
  set f : W → ℝ → ℝ := fun w t => ∫ g, (o w).Φ ((F.m w).X (θs t g)) ∂(gaussPi (N + 1)) with hf
  have hw : ∀ w, ‖f w s - f w 0‖ₑ ≤
      ∫⁻ t in Set.Ioo 0 s, ∫⁻ g, ENNReal.ofReal (bnd F o t (w, g)) ∂(gaussPi (N + 1)) := fun w => by
    have hc : ContinuousOn (f w) (Set.Icc 0 s) :=
      (contOn_Φ (F.m w) (o w)).mono (Set.Icc_subset_Icc_right hs.2)
    refine (ftc_lint hs.1 hc fun t ht => (F.m w).prop_O1 (o w) ht.1 (ht.2.trans_le hs.2)).trans
      (lintegral_mono fun t => ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun g => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_RHS_le F o t (w, g))
  have hI : ∀ t ∈ Set.Icc (0:ℝ) 1, Integrable (fun w => f w t) (PW ι κ PL PR) ∧
      ∫ p, (o p.1).Φ ((F.m p.1).X (θs t p.2)) ∂(PA ι κ PL PR N) = ∫ w, f w t ∂(PW ι κ PL PR) := fun t ht =>
    ⟨(iΦ t ht).integral_prod_left, integral_prod _ (iΦ t ht)⟩
  obtain ⟨j1, k1⟩ := hI s hs
  obtain ⟨j0, k0⟩ := hI 0 ⟨le_rfl, zero_le_one⟩
  rw [k1, k0, ← integral_sub j1 j0]
  have hmb : Measurable fun q : ℝ × (W × (Fin (N + 1) → ℝ)) => ENNReal.ofReal (bnd F o q.1 q.2) :=
    (meas_bnd ho F).ennreal_ofReal
  exact tonelli_step (PW ι κ PL PR) (gaussPi (N + 1)) (d := fun w => f w s - f w 0)
    (b := fun t p => ENNReal.ofReal (bnd F o t p)) hmb hs.2 hCt0 hw hb

/-- The constant of `rounded_value_ann`. -/
noncomputable def roundedCVa (F : IIDFam Q FL FR Λ N) : ℝ :=
  roundedCD PL PR B F / Q.α + Q.μ⁻¹ * kR * Q.α * MZ PL PR F 2

/-- `E Bv(s) ≤ C_D/α + (kα/μ) M_Z` (real form). -/
lemma rounded_int_Bv_real [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Integrable (Bv F s) (PA ι κ PL PR N) ∧ ∫ p, Bv F s p ∂(PA ι κ PL PR N) ≤ roundedCVa PL PR B F := by
  have hn := nR_pos Q
  have hp := pR_pos Q
  have hα := Q.hα
  have hμ := Q.hμ
  obtain ⟨i1, e1⟩ := rounded_eχ_ann PL PR B F fp hg4L hg4R hs
  obtain ⟨i2, e2⟩ := rounded_eΔ_ann PL PR B F fp hg4L hg4R hs
  have hL2 : Integrable (fun ξ => g0sq FL ξ ^ 2) PL :=
    hg4L.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring)
  have hR2 : Integrable (fun ς => g0sq FR ς ^ 2) PR :=
    hg4R.congr (Filter.Eventually.of_forall fun ξ => by simp only [g0sq]; ring)
  obtain ⟨i3, e3⟩ := Zk_ann PL PR F 2 hL2 hR2 hs
  have hA : Integrable (fun p => pR / 2 * (eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2 +
      eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2)) (PA ι κ PL PR N) := (i1.add i2).const_mul (pR / 2)
  have hB : Integrable (fun p => Q.μ⁻¹ * kR * Q.α * (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * 2))
      (PA ι κ PL PR N) := i3.const_mul (Q.μ⁻¹ * kR * Q.α)
  have hint : Integrable (Bv F s) (PA ι κ PL PR N) := hA.add hB
  refine ⟨hint, ?_⟩
  have e : ∫ p, Bv F s p ∂(PA ι κ PL PR N) =
      pR / 2 * (∫ p, eχ F.C₀ (Gm (F.m p.1) (θs s p.2)) ^ 2 ∂(PA ι κ PL PR N) +
        ∫ p, eΔ F.C₀ (ofLp ((F.m p.1).X (θs s p.2))) ^ 2 ∂(PA ι κ PL PR N)) +
      Q.μ⁻¹ * kR * Q.α * ∫ p, (1 + ‖(F.m p.1).X (θs s p.2)‖ / Q.s) ^ (2 * 2) ∂(PA ι κ PL PR N) := by
    rw [← integral_add i1 i2, ← integral_const_mul, ← integral_const_mul, ← integral_add hA hB]
    rfl
  rw [e, roundedCVa]
  have hpn : pR / 2 * (roundedCD PL PR B F / nR + roundedCD PL PR B F / nR) = roundedCD PL PR B F / Q.α := by
    rw [Q.hnp]; field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity : 0 ≤ pR / 2)
  have h2 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ Q.μ⁻¹ * kR * Q.α)
  linarith

lemma rounded_int_Bv_le [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∫⁻ p, ENNReal.ofReal (Bv F s p) ∂(PA ι κ PL PR N) ≤ ENNReal.ofReal (roundedCVa PL PR B F) := by
  obtain ⟨hint, h⟩ := rounded_int_Bv_real PL PR B F fp hg4L hg4R hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (Bv_nonneg F s))]
  exact ENNReal.ofReal_le_ofReal h
theorem rounded_value_ann [Nonempty K] [Nonempty ι] [Nonempty κ] (F : IIDFam Q FL FR Λ N)
    (fp : StartError PL PR B F)
    (hg4L : Integrable (fun ξ => ‖FL.g ξ 0‖ ^ 4) PL) (hg4R : Integrable (fun ς => ‖FR.g ς 0‖ ^ 4) PR)
    (hV1 : Integrable (Vs F 1) (PA ι κ PL PR N)) (hV0 : Integrable (Vs F 0) (PA ι κ PL PR N)) :
    |∫ p, Vs F 1 p ∂(PA ι κ PL PR N) - ∫ p, Vs F 0 p ∂(PA ι κ PL PR N) - nR * cstar F.C₀| ≤ roundedCVa PL PR B F := by
  set γ := gaussPi (N + 1)
  set PW' := PW ι κ PL PR
  set D : W → ℝ := fun w => (∫ g, Vs F 1 (w, g) ∂γ - ∫ g, Vs F 0 (w, g) ∂γ) - nR * cstar F.C₀
  have hD : Integrable D PW' :=
    (hV1.integral_prod_left.sub hV0.integral_prod_left).sub (integrable_const _)
  have e : ∫ p, Vs F 1 p ∂(PA ι κ PL PR N) - ∫ p, Vs F 0 p ∂(PA ι κ PL PR N) - nR * cstar F.C₀ =
      ∫ w, D w ∂PW' := by
    have h1 := hV1.integral_prod_left
    have h0 := hV0.integral_prod_left
    have h10 : Integrable (fun w => ∫ g, Vs F 1 (w, g) ∂γ - ∫ g, Vs F 0 (w, g) ∂γ) PW' := h1.sub h0
    rw [integral_prod _ hV1, integral_prod _ hV0]
    simp only [D]
    rw [integral_sub h10 (integrable_const _), integral_sub h1 h0, integral_const]
    simp
  -- Tonelli
  have hmB : Measurable fun q : (W × ℝ) × (Fin (N + 1) → ℝ) => ENNReal.ofReal (Bv F q.1.2 (q.1.1, q.2)) :=
    ((continuous_Bv F).comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).measurable.ennreal_ofReal
  have hmI : Measurable fun x : W × ℝ => ∫⁻ g, ENNReal.ofReal (Bv F x.2 (x.1, g)) ∂γ :=
    hmB.lintegral_prod_right'
  have key : ∫⁻ w, ‖D w‖ₑ ∂PW' ≤ ENNReal.ofReal (roundedCVa PL PR B F) := by
    calc ∫⁻ w, ‖D w‖ₑ ∂PW'
        ≤ ∫⁻ w, (∫⁻ s in Set.Ioo (0:ℝ) 1, ∫⁻ g, ENNReal.ofReal (Bv F s (w, g)) ∂γ) ∂PW' :=
          lintegral_mono fun w => quenched_incr F w
      _ = ∫⁻ s in Set.Ioo (0:ℝ) 1, (∫⁻ w, ∫⁻ g, ENNReal.ofReal (Bv F s (w, g)) ∂γ ∂PW') :=
          lintegral_lintegral_swap hmI.aemeasurable
      _ = ∫⁻ s in Set.Ioo (0:ℝ) 1, ∫⁻ p, ENNReal.ofReal (Bv F s p) ∂(PA ι κ PL PR N) := by
          refine lintegral_congr fun s => ?_
          have hc := continuous_Bv_s F s
          have := lintegral_prod (μ := PW ι κ PL PR) (ν := gaussPi (N + 1))
            (fun p => ENNReal.ofReal (Bv F s p)) hc.measurable.ennreal_ofReal.aemeasurable
          exact this.symm
      _ ≤ ∫⁻ s in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (roundedCVa PL PR B F) := by
          refine setLIntegral_mono measurable_const fun s hs => ?_
          have hs' : s ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hs
          exact rounded_int_Bv_le PL PR B F fp hg4L hg4R hs'
      _ = ENNReal.ofReal (roundedCVa PL PR B F) := by simp
  have hC : 0 ≤ roundedCVa PL PR B F :=
    (integral_nonneg fun p => Bv_nonneg F 0 p).trans
      (rounded_int_Bv_real PL PR B F fp hg4L hg4R (s := 0) ⟨le_rfl, zero_le_one⟩).2
  rw [e]
  have h := (eNorm_integral_le_lintegral_eNorm D).trans key
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC] at h
  exact h

end GaussianComparison.Annealed
