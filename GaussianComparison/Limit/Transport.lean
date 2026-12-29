/-
Paper III, `sec:transport`: a transport identity and inner positivity (`lem:interp`, `prop:deriv`, `cor:monotone`,
`thm:path`, `def:c`, `cor:bounds`, `thm:char`, `prop:fourpoint`, `prop:inner`, `thm:sympath`, `cor:kbounds`,
`prop:cone`).

**Status: complete.** Proved: `lem_interp`, `prop_deriv`, `cor_monotone`, `cor_monotone_compact`, `thm_path`,
`def_c_wellposed`, `cor_bounds`, `thm_char`, `prop_fourpoint`, `prop_inner`.
`thm_sympath`, `cor_kbounds`, `prop_cone` are proved in `Limit/SymPath.lean`.

Formulation.
* *Gaussian laws with a given covariance.* `gaussCov C` is the law of `U D^{1/2} g` for the spectral decomposition
  `C = U D Uᵀ` of a symmetric `C` and `g` standard (`0` if `C` is not symmetric). For `C ⪰ 0` it is `N(0, C)`.
* *Finite index sets on the shells* are index types `I_L`, `I_R` with maps `Lf : I_L → 𝕊_L`, `Rf : I_R → 𝕊_R`.
  `F(t,A) = E G(ζ_{t,A} + f)` with `G` the nested free energy `Fnest` of Paper II and `ζ_{t,A} ~ N(0, C_{t,A})`
  (`eq:CtA`). Expected values are taken in law: `E V₁ = E Vmm(ζ_{1,0} + f)` and `E V₀^A = E Vmm(ζ_{0,A} + f)`, which
  are the values of `eq:auxA` by `eq:covs` (Paper II, `lem:cov` and `gaussRep_concrete`).
* *Two-replica averages* are Paper II's `avgPair` (`⟨·⟩`) and `avgSame` (`⟨·⟩_same`), integrated over `ζ`.
* *Outer perturbations* (`thm:sympath`): a factor `e^{τY(R)}` in `π(R)` is the same as the shift
  `H ↦ H − τY(R)/(βm)` of the field, which leaves the inner measures unchanged; the perturbed averages are
  `avgPair` of the shifted field.
-/
import GaussianComparison.Limit.Spectral

open Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-- `N(0, C)` for symmetric `C ⪰ 0`, as the law of `U D^{1/2} g`. -/
def gaussCov {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  if h : C.IsHermitian then
    (gaussV (E := ι) 1).map fun g =>
      (h.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ (diagonal (fun i => √(h.eigenvalues i)) *ᵥ g)
  else 0

/-- The second partial derivative `∂_x∂_y G(z)`. -/
def d2 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : (ι → ℝ) → ℝ) (z : ι → ℝ) (x y : ι) : ℝ :=
  fderiv ℝ (fderiv ℝ G) z (Pi.single x 1) (Pi.single y 1)

/-- The canonical square root `U D^{1/2}` of a PSD matrix `C`. -/
def psdFactor {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    Matrix ι ι ℝ :=
  (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (fun i => √(hC.isHermitian.eigenvalues i))

lemma psdFactor_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) : psdFactor hC * (psdFactor hC)ᵀ = C := by
  have hH := hC.isHermitian
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hspec : C = U * diagonal hH.eigenvalues * Uᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [psdFactor, Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  have hsq : (fun i => √(hH.eigenvalues i) * √(hH.eigenvalues i)) = hH.eigenvalues :=
    funext fun i => mul_self_sqrt (hC.eigenvalues_nonneg i)
  rw [hsq, ← Matrix.mul_assoc, ← hspec]

lemma gaussCov_eq_map_psdFactor {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) :
    gaussCov C = (gaussV (E := ι) 1).map (fun g => psdFactor hC *ᵥ g) := by
  simp only [gaussCov, hC.isHermitian, ↓reduceDIte]
  refine congrArg (fun f => (gaussV (E := ι) 1).map f) (funext fun g => ?_)
  rw [psdFactor, Matrix.mulVec_mulVec]

lemma gaussCov_eq_map_of_mul_transpose {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (A : Matrix ι E ℝ) (hA : A * Aᵀ = C) :
    (gaussV (E := E) 1).map (fun g => A *ᵥ g) = gaussCov C := by
  rw [gaussCov_eq_map_psdFactor hC]
  set B := psdFactor hC
  have hB : B * Bᵀ = C := psdFactor_mul_transpose hC
  have hA_cont : Continuous (fun g : E → ℝ => A *ᵥ g) := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hB_cont : Continuous (fun g : ι → ℝ => B *ᵥ g) := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have : IsProbabilityMeasure ((gaussV (E := E) 1).map (fun g => A *ᵥ g)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hA_cont.aemeasurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((gaussV (E := ι) 1).map (fun g => B *ᵥ g)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hB_cont.aemeasurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hA_cont.aemeasurable (by fun_prop),
    integral_map hB_cont.aemeasurable (by fun_prop)]
  set w : ι → ℝ := fun x => L (Pi.single x 1)
  have hL : ∀ v : ι → ℝ, L v = ∑ x, w x * v x := fun v => by
    have hv : v = ∑ x, v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hLA : ∀ g : E → ℝ, L (A *ᵥ g) = ∑ e, (Aᵀ *ᵥ w) e * g e := fun g => by
    rw [hL]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => by ring
  have hLB : ∀ g : ι → ℝ, L (B *ᵥ g) = ∑ i, (Bᵀ *ᵥ w) i * g i := fun g => by
    rw [hL]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hLA, hLB, GaussianComparison.Static.integral_exp_lin_gaussV]
  congr 3
  have hsqA : ∑ e, (Aᵀ *ᵥ w) e ^ 2 = w ⬝ᵥ (C *ᵥ w) := by
    rw [← hA, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    have hv : w ᵥ* A = Aᵀ *ᵥ w := by
      ext e; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [hv]; simp only [dotProduct, pow_two]
  have hsqB : ∑ i, (Bᵀ *ᵥ w) i ^ 2 = w ⬝ᵥ (C *ᵥ w) := by
    rw [← hB, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    have hv : w ᵥ* B = Bᵀ *ᵥ w := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [hv]; simp only [dotProduct, pow_two]
  rw [hsqA, hsqB]

lemma continuousOn_integral_gaussCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hFc : Continuous F) {M : ℝ} (hFb : ∀ z, |F z| ≤ M) :
    ContinuousOn (fun C : Matrix ι ι ℝ => ∫ z, F z ∂gaussCov C) {C | C.PosSemidef} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : FirstCountableTopology (Matrix ι ι ℝ) := inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  refine SeqContinuous.continuous ?_
  intro u a hu
  have hu' : Tendsto (fun k => (u k : Matrix ι ι ℝ)) atTop (𝓝 (a : Matrix ι ι ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hu
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have htrace : Tendsto (fun k => trace (u (φ k) : Matrix ι ι ℝ)) atTop (𝓝 (trace (a : Matrix ι ι ℝ))) := by
    have hc : Continuous (fun X : Matrix ι ι ℝ => trace X) := by
      simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
    exact hc.continuousAt.tendsto.comp (hu'.comp hφ)
  obtain ⟨R0, hR0⟩ := htrace.isBoundedUnder_le
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hR0
  set R : ℝ := √(max (max R0 0) (Finset.sup' (Finset.range (N0 + 1)) (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero N0))
    fun k => trace (u (φ k) : Matrix ι ι ℝ)))
  have hR_nn : 0 ≤ R := sqrt_nonneg _
  set Aseq : ℕ → Matrix ι ι ℝ := fun k => psdFactor (u (φ k)).2
  have hA_mem : ∀ k, Aseq k ∈ Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Set.Icc (-R) R := by
    intro k i _ j _
    have htr_eq : ∑ i', ∑ j', (Aseq k i' j') ^ 2 = trace (u (φ k) : Matrix ι ι ℝ) := by
      have hmul := psdFactor_mul_transpose (u (φ k)).2
      rw [← hmul, Matrix.trace]
      refine Finset.sum_congr rfl fun i' _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun j' _ => pow_two (Aseq k i' j')
    have hsq_le : (Aseq k i j) ^ 2 ≤ trace (u (φ k) : Matrix ι ι ℝ) := by
      rw [← htr_eq]
      have h1 : (Aseq k i j) ^ 2 ≤ ∑ j', (Aseq k i j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j', (Aseq k i j') ^ 2 ≤ ∑ i', ∑ j', (Aseq k i' j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact le_trans h1 h2
    have htr_le : trace (u (φ k) : Matrix ι ι ℝ) ≤ R ^ 2 := by
      rw [sq_sqrt (by positivity)]
      by_cases hk : N0 ≤ k
      · exact le_trans (hN0 k hk) (le_trans (le_max_left _ _) (le_max_left _ _))
      · push Not at hk
        have hmem : k ∈ Finset.range (N0 + 1) := Finset.mem_range.2 (by omega)
        exact le_trans (Finset.le_sup' (fun m => trace (u (φ m) : Matrix ι ι ℝ)) hmem) (le_max_right _ _)
    have habs : |Aseq k i j| ≤ R := by
      rw [← sqrt_sq_eq_abs, ← sqrt_sq hR_nn]
      exact sqrt_le_sqrt (le_trans hsq_le htr_le)
    exact abs_le.1 habs
  have hcomp : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Set.Icc (-R) R : Set (ι → ι → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hA_mem' : ∀ k, (fun i j => Aseq k i j) ∈
      (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Set.Icc (-R) R : Set (ι → ι → ℝ)) := hA_mem
  obtain ⟨A', _, ψ, hψ, hA_lim⟩ := hcomp.tendsto_subseq hA_mem'
  let A : Matrix ι ι ℝ := Matrix.of A'
  have hA_cov : A * Aᵀ = (a : Matrix ι ι ℝ) := by
    have hc_mul : Continuous (fun X : ι → ι → ℝ => Matrix.of X * (Matrix.of X)ᵀ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]; fun_prop
    have h1 : Tendsto (fun m => Matrix.of (Aseq (ψ m) : ι → ι → ℝ) * (Matrix.of (Aseq (ψ m) : ι → ι → ℝ))ᵀ)
        atTop (𝓝 (A * Aᵀ)) :=
      hc_mul.continuousAt.tendsto.comp hA_lim
    have h2 : Tendsto (fun m => (u (φ (ψ m)) : Matrix ι ι ℝ)) atTop (𝓝 (a : Matrix ι ι ℝ)) :=
      (hu'.comp hφ).comp hψ.tendsto_atTop
    have heq : (fun m => Matrix.of (Aseq (ψ m) : ι → ι → ℝ) * (Matrix.of (Aseq (ψ m) : ι → ι → ℝ))ᵀ) =
        fun m => (u (φ (ψ m)) : Matrix ι ι ℝ) :=
      funext fun m => psdFactor_mul_transpose (u (φ (ψ m))).2
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨ψ, ?_⟩
  have hlaw_a : gaussCov (a : Matrix ι ι ℝ) = (gaussV (E := ι) 1).map (fun g => A *ᵥ g) :=
    (gaussCov_eq_map_of_mul_transpose a.2 A hA_cov).symm
  have hcont_mv : ∀ X : Matrix ι ι ℝ, Continuous (fun g : ι → ℝ => X *ᵥ g) := fun X => by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hlim_int : Tendsto (fun m => ∫ g, F (Aseq (ψ m) *ᵥ g) ∂gaussV (E := ι) 1) atTop
      (𝓝 (∫ g, F (A *ᵥ g) ∂gaussV (E := ι) 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun m => (hFc.comp (hcont_mv _)).aestronglyMeasurable) (integrable_const M)
      (fun m => Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hFb _)
      (Eventually.of_forall fun g => ?_)
    have hmv : Continuous (fun X : Matrix ι ι ℝ => X *ᵥ g) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact (hFc.comp hmv).continuousAt.tendsto.comp hA_lim
  have hrhs : ∫ z, F z ∂gaussCov (a : Matrix ι ι ℝ) = ∫ g, F (A *ᵥ g) ∂gaussV (E := ι) 1 := by
    rw [hlaw_a, integral_map (hcont_mv A).aemeasurable hFc.aestronglyMeasurable]
  change Tendsto (fun m => ∫ z, F z ∂gaussCov (u (φ (ψ m)) : Matrix ι ι ℝ)) atTop
    (𝓝 (∫ z, F z ∂gaussCov (a : Matrix ι ι ℝ)))
  rw [hrhs]
  refine hlim_int.congr fun m => ?_
  rw [gaussCov_eq_map_psdFactor (u (φ (ψ m))).2,
    integral_map (hcont_mv _).aemeasurable hFc.aestronglyMeasurable]

private lemma continuousOn_finset_sum' {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {S : Set α} {f : β → α → ℝ} (hf : ∀ b ∈ s, ContinuousOn (f b) S) :
    ContinuousOn (fun a => ∑ b ∈ s, f b a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun b' hb' => hf b' (Finset.mem_insert_of_mem hb'))

private lemma norm_pi_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    ‖(Pi.single x (1 : ℝ) : ι → ℝ)‖ = 1 := by
  simp [Pi.norm_single]

lemma d2_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (ι → ℝ) → ℝ}
    (hG : ContDiff ℝ 2 G) (x y : ι) : Continuous (fun z => d2 G z x y) := by
  have h1 : Continuous (fun z => fderiv ℝ (fderiv ℝ G) z (Pi.single x 1)) :=
    ((hG.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const
  exact h1.clm_apply continuous_const

private lemma d2_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (ι → ℝ) → ℝ}
    {B2 : ℝ} (hB2 : ∀ z, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ B2) (x y : ι) (z : ι → ℝ) :
    |d2 G z x y| ≤ B2 := by
  rw [d2, ← Real.norm_eq_abs]
  have h1 : ‖(fderiv ℝ (fderiv ℝ G) z (Pi.single x 1)) (Pi.single y 1)‖ ≤
      ‖fderiv ℝ (fderiv ℝ G) z (Pi.single x 1)‖ * ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ :=
    (fderiv ℝ (fderiv ℝ G) z (Pi.single x 1)).le_opNorm (Pi.single y (1 : ℝ))
  have h2 : ‖fderiv ℝ (fderiv ℝ G) z (Pi.single x 1)‖ ≤
      ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖(Pi.single x (1 : ℝ) : ι → ℝ)‖ :=
    (fderiv ℝ (fderiv ℝ G) z).le_opNorm (Pi.single x (1 : ℝ))
  rw [norm_pi_single_one, mul_one] at h1 h2
  exact (h1.trans h2).trans (hB2 z)

private lemma contDiff_fderiv_single {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (ι → ℝ) → ℝ}
    (hG : ContDiff ℝ 2 G) (x : ι) : ContDiff ℝ 1 (fun z => fderiv ℝ G z (Pi.single x 1)) :=
  (hG.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

private lemma fderiv_fderiv_single {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (ι → ℝ) → ℝ}
    (hG : ContDiff ℝ 2 G) (x y : ι) (z : ι → ℝ) :
    fderiv ℝ (fun z => fderiv ℝ G z (Pi.single x 1)) z (Pi.single y 1) = d2 G z y x := by
  have hd : HasFDerivAt (fun z => fderiv ℝ G z) (fderiv ℝ (fderiv ℝ G) z) z :=
    ((hG.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun z => fderiv ℝ G z (Pi.single x 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single x (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ G) z)) z := by
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ (Pi.single x (1 : ℝ))).hasFDerivAt.comp z hd
  rw [h1.fderiv]; rfl

private lemma fderiv_single_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (ι → ℝ) → ℝ}
    {B1 : ℝ} (hB1 : ∀ z, ‖fderiv ℝ G z‖ ≤ B1) (x : ι) (z : ι → ℝ) :
    |fderiv ℝ G z (Pi.single x 1)| ≤ B1 := by
  rw [← Real.norm_eq_abs]
  have h1 : ‖fderiv ℝ G z (Pi.single x 1)‖ ≤ ‖fderiv ℝ G z‖ * ‖(Pi.single x (1 : ℝ) : ι → ℝ)‖ :=
    (fderiv ℝ G z).le_opNorm (Pi.single x (1 : ℝ))
  rw [norm_pi_single_one, mul_one] at h1
  exact h1.trans (hB1 z)

lemma gaussCov_interp_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → ℝ) → ℝ) (hG : ContDiff ℝ 2 G)
    (hG1 : ∃ B, ∀ z, ‖fderiv ℝ G z‖ ≤ B) (hG2 : ∃ B, ∀ z, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ B)
    {C C' : Matrix ι ι ℝ} (hC : C.PosSemidef) (hC' : C'.PosSemidef) :
    (∫ z, G z ∂gaussCov C') - (∫ z, G z ∂gaussCov C) =
      (1 / 2) * ∫ u in (0 : ℝ)..1,
        ∑ x, ∑ y, (C' - C) x y * ∫ z, d2 G z x y ∂gaussCov (u • C' + (1 - u) • C) := by
  obtain ⟨B1, hB1⟩ := hG1
  obtain ⟨B2, hB2⟩ := hG2
  by_cases hι : IsEmpty ι
  · have hGconst : ∀ z1 z2 : ι → ℝ, G z1 = G z2 := fun z1 z2 => congrArg G (Subsingleton.elim z1 z2)
    have h1 : ∫ z, G z ∂gaussCov C' = G 0 := by
      rw [gaussCov_eq_map_psdFactor hC', integral_map (by fun_prop) (hG.continuous.aestronglyMeasurable)]
      simp_rw [hGconst _ 0, integral_const, probReal_univ, one_smul]
    have h2 : ∫ z, G z ∂gaussCov C = G 0 := by
      rw [gaussCov_eq_map_psdFactor hC, integral_map (by fun_prop) (hG.continuous.aestronglyMeasurable)]
      simp_rw [hGconst _ 0, integral_const, probReal_univ, one_smul]
    rw [h1, h2, sub_self]
    simp [Finset.univ_eq_empty]
  · rw [not_isEmpty_iff] at hι
    set m := Fintype.card ι
    have hm : 0 < m := Fintype.card_pos
    set N := 2 * m - 1
    have hN1 : N + 1 = 2 * m := by omega
    let e : ι ≃ Fin m := Fintype.equivFin ι
    let A0 := psdFactor hC'
    let B0 := psdFactor hC
    let A : Matrix ι (Fin (N + 1)) ℝ := Matrix.of fun x j =>
      if h : (j : ℕ) < m then A0 x (e.symm ⟨j, h⟩) else 0
    let B : Matrix ι (Fin (N + 1)) ℝ := Matrix.of fun x j =>
      if h : m ≤ (j : ℕ) then B0 x (e.symm ⟨(j : ℕ) - m, by omega⟩) else 0
    have hAA : A * Aᵀ = C' := by
      rw [← psdFactor_mul_transpose hC']
      ext x y
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply]
      rw [← Equiv.sum_comp e.symm]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (N + 1) => (j : ℕ) < m) (by
        intro j _ hne; by_contra hj; exact hne (by simp [hj]))]
      refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 _ j2 _ h; exact Fin.ext (congrArg (fun x : Fin m => x.1) h)
      · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      · intro j hj; simp only [(Finset.mem_filter.1 hj).2, ↓reduceDIte]; rfl
    have hBB : B * Bᵀ = C := by
      rw [← psdFactor_mul_transpose hC]
      ext x y
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
      rw [← Equiv.sum_comp e.symm]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (N + 1) => m ≤ (j : ℕ)) (by
        intro j _ hne; by_contra hj; exact hne (by simp [hj]))]
      refine Finset.sum_bij (fun j hj => (⟨(j : ℕ) - m, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 hj1 j2 hj2 h
        have h1 : m ≤ (j1 : ℕ) := (Finset.mem_filter.1 hj1).2
        have h2 : m ≤ (j2 : ℕ) := (Finset.mem_filter.1 hj2).2
        have hv : (j1 : ℕ) - m = (j2 : ℕ) - m := congrArg (fun x : Fin m => x.1) h
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨k.1 + m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · show m ≤ k.1 + m; omega
        · ext; simp
      · intro j hj; simp only [(Finset.mem_filter.1 hj).2, ↓reduceDIte]; rfl
    have hAB : A * Bᵀ = 0 := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, A, B, Matrix.of_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : (j : ℕ) < m
      · have : ¬ m ≤ (j : ℕ) := by omega
        simp [hj, this]
      · simp [hj]
    have hBA : B * Aᵀ = 0 := by
      rw [← Matrix.transpose_transpose (B * Aᵀ), Matrix.transpose_mul, Matrix.transpose_transpose, hAB,
        Matrix.transpose_zero]
    let Z : ℝ → (Fin (N + 1) → ℝ) → (ι → ℝ) := fun u g => (√u • A + √(1 - u) • B) *ᵥ g
    let dZ : ℝ → (Fin (N + 1) → ℝ) → (ι → ℝ) := fun u g =>
      (1 / (2 * √u)) • (A *ᵥ g) - (1 / (2 * √(1 - u))) • (B *ᵥ g)
    have hZ_law : ∀ u ∈ Icc (0 : ℝ) 1,
        (GaussianComparison.Gauss.gaussPi (N + 1)).map (Z u) = gaussCov (u • C' + (1 - u) • C) := fun u hu => by
      have hu1 : 0 ≤ u := hu.1
      have hu2 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
      have hpsd_u : (u • C' + (1 - u) • C).PosSemidef :=
        (hC'.smul hu1).add (hC.smul hu2)
      refine gaussCov_eq_map_of_mul_transpose hpsd_u (√u • A + √(1 - u) • B) ?_
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, hAA, hBB, hAB, hBA, smul_zero, add_zero, zero_add,
        smul_smul, mul_self_sqrt hu1, mul_self_sqrt hu2]
    have hG_lip : ∀ z1 z2 : ι → ℝ, |G z1 - G z2| ≤ B1 * ‖z1 - z2‖ := fun z1 z2 => by
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := G) (s := Set.univ) (C := B1)
        (fun z _ => (hG.differentiable (by norm_num)).differentiableAt)
        (fun z _ => hB1 z) convex_univ (Set.mem_univ z2) (Set.mem_univ z1)
      simpa [Real.norm_eq_abs] using h
    have hnorm : Integrable (fun g : Fin (N + 1) → ℝ => 1 + ‖g‖) (GaussianComparison.Gauss.gaussPi (N + 1)) := by
      simpa using GaussianComparison.Gauss.integrable_one_add_norm_pow (N + 1) 1
    have hB1_nn : 0 ≤ B1 := le_trans (norm_nonneg (fderiv ℝ G 0)) (hB1 0)
    have hB2_nn : 0 ≤ B2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ G) 0)) (hB2 0)
    let cM : Matrix ι (Fin (N + 1)) ℝ → ℝ := fun M => ∑ x, ∑ c, |M x c|
    have hcM_nn : ∀ M, 0 ≤ cM M := fun M => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hcA_nn : 0 ≤ cM A := hcM_nn A
    have hcB_nn : 0 ≤ cM B := hcM_nn B
    have hmv_cont : ∀ M : Matrix ι (Fin (N + 1)) ℝ, Continuous (fun g : Fin (N + 1) → ℝ => M *ᵥ g) := fun M => by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hZ_cont_g : ∀ u : ℝ, Continuous (Z u) := fun u => hmv_cont (√u • A + √(1 - u) • B)
    have hZ_cont_u : ∀ g : Fin (N + 1) → ℝ, Continuous (fun u => Z u g) := fun g => by
      have heq : (fun u : ℝ => Z u g) = fun u => √u • (A *ᵥ g) + √(1 - u) • (B *ᵥ g) := by
        ext u x; simp [Z, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [heq]; fun_prop
    have hZ_deriv : ∀ g : Fin (N + 1) → ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => Z s g) (dZ u g) u := by
      intro g u hu
      have heq : (fun s : ℝ => Z s g) = fun s => √s • (A *ᵥ g) + √(1 - s) • (B *ᵥ g) := by
        ext s x; simp [Z, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => √s • (A *ᵥ g)) ((1 / (2 * √u)) • (A *ᵥ g)) u :=
        (hasDerivAt_sqrt hu.1.ne').smul_const (A *ᵥ g)
      have h2 : HasDerivAt (fun s : ℝ => √(1 - s) • (B *ᵥ g)) ((-(1 / (2 * √(1 - u)))) • (B *ᵥ g)) u := by
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
        have hsq := hsub.sqrt (by linarith [hu.2])
        rw [show -1 / (2 * √(1 - u)) = -(1 / (2 * √(1 - u))) by ring] at hsq
        exact hsq.smul_const (B *ᵥ g)
      have htot := h1.add h2
      rwa [neg_smul, ← sub_eq_add_neg] at htot
    set φu : ℝ → ℝ := fun u => ∫ g, G (Z u g) ∂GaussianComparison.Gauss.gaussPi (N + 1)
    set ψu : ℝ → ℝ := fun u => (1 / 2) * ∑ x, ∑ y, (C' - C) x y *
      ∫ z, d2 G z x y ∂gaussCov (u • C' + (1 - u) • C)
    have hφ_cont : ContinuousOn φu (Icc 0 1) := by
      refine continuousOn_of_dominated (bound := fun g => |G 0| + B1 * (cM A + cM B) * (1 + ‖g‖))
        (fun u _ => (hG.continuous.comp (hZ_cont_g u)).aestronglyMeasurable)
        (fun u hu => Eventually.of_forall fun g => ?_)
        ((integrable_const _).add (hnorm.const_mul _))
        (Eventually.of_forall fun g => (hG.continuous.comp (hZ_cont_u g)).continuousOn)
      rw [Real.norm_eq_abs]
      have hst : √u ≤ 1 := sqrt_le_one.2 hu.2
      have hsu : √(1 - u) ≤ 1 := sqrt_le_one.2 (by linarith [hu.1])
      have hZn : ‖Z u g‖ ≤ (cM A + cM B) * ‖g‖ := by
        have heq : Z u g = √u • (A *ᵥ g) + √(1 - u) • (B *ᵥ g) := by
          ext x; simp [Z, Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [heq]
        have ha : ‖A *ᵥ g‖ ≤ cM A * ‖g‖ := norm_mulVec_le A g
        have hb : ‖B *ᵥ g‖ ≤ cM B * ‖g‖ := norm_mulVec_le B g
        calc ‖√u • (A *ᵥ g) + √(1 - u) • (B *ᵥ g)‖
            ≤ √u * ‖A *ᵥ g‖ + √(1 - u) * ‖B *ᵥ g‖ := by
              refine (norm_add_le _ _).trans (le_of_eq ?_)
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _)]
          _ ≤ 1 * (cM A * ‖g‖) + 1 * (cM B * ‖g‖) := by
              have := norm_nonneg (A *ᵥ g); have := norm_nonneg (B *ᵥ g); nlinarith
          _ = (cM A + cM B) * ‖g‖ := by ring
      have hdiff := hG_lip (Z u g) 0
      rw [sub_zero] at hdiff
      have := abs_sub_abs_le_abs_sub (G (Z u g)) (G 0)
      have := norm_nonneg g
      nlinarith
    have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt φu (ψu u) u := by
      intro u hu
      set K := 1 / (2 * √(u / 2)) + 1 / (2 * √((1 - u) / 2))
      have hs : Ioo (u / 2) ((1 + u) / 2) ∈ 𝓝 u := Ioo_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])
      have hd_pt : ∀ τ ∈ Ioo (u / 2) ((1 + u) / 2), ∀ g,
          HasDerivAt (fun s => G (Z s g)) (fderiv ℝ G (Z τ g) (dZ τ g)) τ := fun τ hτ g =>
        ((hG.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt τ
          (hZ_deriv g τ ⟨by linarith [hτ.1, hu.1], by linarith [hτ.2, hu.2]⟩)
      have hbd : ∀ τ ∈ Ioo (u / 2) ((1 + u) / 2), ∀ g,
          ‖fderiv ℝ G (Z τ g) (dZ τ g)‖ ≤ B1 * K * ((cM A + cM B) * (1 + ‖g‖)) := fun τ hτ g => by
        have hτ0 : 0 < τ := by linarith [hτ.1, hu.1]
        have hτ1 : τ < 1 := by linarith [hτ.2, hu.2]
        have hK : 1 / (2 * √τ) + 1 / (2 * √(1 - τ)) ≤ K := by
          have p1 : 0 < √(u / 2) := sqrt_pos.2 (by linarith [hu.1])
          have p2 : 0 < √((1 - u) / 2) := sqrt_pos.2 (by linarith [hu.2])
          have a1 : √(u / 2) ≤ √τ := sqrt_le_sqrt hτ.1.le
          have a2 : √((1 - u) / 2) ≤ √(1 - τ) := sqrt_le_sqrt (by linarith [hτ.2])
          have d1 : 1 / (2 * √τ) ≤ 1 / (2 * √(u / 2)) := one_div_le_one_div_of_le (by positivity) (by linarith)
          have d2 : 1 / (2 * √(1 - τ)) ≤ 1 / (2 * √((1 - u) / 2)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        have hdZn : ‖dZ τ g‖ ≤ K * ((cM A + cM B) * (1 + ‖g‖)) := by
          have ha : ‖A *ᵥ g‖ ≤ cM A * ‖g‖ := norm_mulVec_le A g
          have hb : ‖B *ᵥ g‖ ≤ cM B * ‖g‖ := norm_mulVec_le B g
          have h0 : 0 ≤ 1 / (2 * √τ) := by positivity
          have h1 : 0 ≤ 1 / (2 * √(1 - τ)) := by positivity
          have h2 : ‖dZ τ g‖ ≤ (1 / (2 * √τ) + 1 / (2 * √(1 - τ))) * ((cM A + cM B) * ‖g‖) := by
            calc ‖dZ τ g‖ ≤ 1 / (2 * √τ) * ‖A *ᵥ g‖ + 1 / (2 * √(1 - τ)) * ‖B *ᵥ g‖ := by
                  refine (norm_sub_le _ _).trans (le_of_eq ?_)
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
              _ ≤ 1 / (2 * √τ) * (cM A * ‖g‖) + 1 / (2 * √(1 - τ)) * (cM B * ‖g‖) := by gcongr
              _ ≤ _ := by
                  have := norm_nonneg g
                  nlinarith [mul_nonneg h0 (mul_nonneg hcB_nn this), mul_nonneg h1 (mul_nonneg hcA_nn this)]
          have hg : 0 ≤ ‖g‖ := norm_nonneg g
          have hK0 : 0 ≤ K := by positivity
          have hcAB : 0 ≤ cM A + cM B := add_nonneg hcA_nn hcB_nn
          calc ‖dZ τ g‖ ≤ (1 / (2 * √τ) + 1 / (2 * √(1 - τ))) * ((cM A + cM B) * ‖g‖) := h2
            _ ≤ K * ((cM A + cM B) * ‖g‖) := mul_le_mul_of_nonneg_right hK (mul_nonneg hcAB hg)
            _ ≤ K * ((cM A + cM B) * (1 + ‖g‖)) := by nlinarith [mul_nonneg hK0 hcAB]
        calc ‖fderiv ℝ G (Z τ g) (dZ τ g)‖ ≤ ‖fderiv ℝ G (Z τ g)‖ * ‖dZ τ g‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ B1 * (K * ((cM A + cM B) * (1 + ‖g‖))) :=
              mul_le_mul (hB1 _) hdZn (norm_nonneg _) hB1_nn
          _ = B1 * K * ((cM A + cM B) * (1 + ‖g‖)) := by ring
      have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := GaussianComparison.Gauss.gaussPi (N + 1))
        (F := fun s g => G (Z s g)) (F' := fun s g => fderiv ℝ G (Z s g) (dZ s g))
        (bound := fun g => B1 * K * ((cM A + cM B) * (1 + ‖g‖)))
        hs
        (Eventually.of_forall fun s => (hG.continuous.comp (hZ_cont_g s)).aestronglyMeasurable)
        (by
          have hdom : ∀ g, ‖G (Z u g)‖ ≤ |G 0| + B1 * (cM A + cM B) * (1 + ‖g‖) := fun g => by
            rw [Real.norm_eq_abs]
            have hst : √u ≤ 1 := sqrt_le_one.2 hu.2.le
            have hsu : √(1 - u) ≤ 1 := sqrt_le_one.2 (by linarith [hu.1])
            have hZn : ‖Z u g‖ ≤ (cM A + cM B) * ‖g‖ := by
              have heq : Z u g = √u • (A *ᵥ g) + √(1 - u) • (B *ᵥ g) := by
                ext x; simp [Z, Matrix.add_mulVec, Matrix.smul_mulVec]
              rw [heq]
              have ha : ‖A *ᵥ g‖ ≤ cM A * ‖g‖ := norm_mulVec_le A g
              have hb : ‖B *ᵥ g‖ ≤ cM B * ‖g‖ := norm_mulVec_le B g
              calc ‖√u • (A *ᵥ g) + √(1 - u) • (B *ᵥ g)‖
                  ≤ √u * ‖A *ᵥ g‖ + √(1 - u) * ‖B *ᵥ g‖ := by
                    refine (norm_add_le _ _).trans (le_of_eq ?_)
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _)]
                _ ≤ 1 * (cM A * ‖g‖) + 1 * (cM B * ‖g‖) := by
                    have := norm_nonneg (A *ᵥ g); have := norm_nonneg (B *ᵥ g); nlinarith
                _ = (cM A + cM B) * ‖g‖ := by ring
            have hdiff := hG_lip (Z u g) 0; rw [sub_zero] at hdiff
            have := abs_sub_abs_le_abs_sub (G (Z u g)) (G 0); have := norm_nonneg g; nlinarith
          exact ((integrable_const _).add (hnorm.const_mul _)).mono'
            (hG.continuous.comp (hZ_cont_g u)).aestronglyMeasurable (Eventually.of_forall hdom))
        (by
          have hc1 : Continuous (fun g => fderiv ℝ G (Z u g)) :=
            (hG.continuous_fderiv (by norm_num)).comp (hZ_cont_g u)
          have hc2 : Continuous (dZ u) := by
            refine continuous_pi fun i => ?_
            simp only [dZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]; fun_prop
          exact (hc1.clm_apply hc2).aestronglyMeasurable)
        (Eventually.of_forall fun g τ hτ => hbd τ hτ g)
        ((hnorm.const_mul _).const_mul _)
        (Eventually.of_forall fun g τ hτ => hd_pt τ hτ g)).2
      -- Now evaluate the integral of fderiv ℝ G (Z u g) (dZ u g) via ibp_cross
      have heval : ∫ g, fderiv ℝ G (Z u g) (dZ u g) ∂GaussianComparison.Gauss.gaussPi (N + 1) = ψu u := by
        have hdecomp : ∀ g, fderiv ℝ G (Z u g) (dZ u g) =
            ∑ x : ι, (1 / (2 * √u) * ((A *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1)) -
              1 / (2 * √(1 - u)) * ((B *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1))) := fun g => by
          have hv : dZ u g = ∑ x : ι, dZ u g x • Pi.single x (1 : ℝ) := by
            ext y; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_smul, smul_eq_mul]; simp only [dZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hdecomp]
        have hGx_cd : ∀ x : ι, ContDiff ℝ 1 (fun z => fderiv ℝ G z (Pi.single x 1)) :=
          fun x => contDiff_fderiv_single hG x
        have hGx_fd : ∀ x y : ι, ∀ z,
            fderiv ℝ (fun z => fderiv ℝ G z (Pi.single x 1)) z (Pi.single y 1) = d2 G z y x :=
          fun x y z => fderiv_fderiv_single hG x y z
        have hGx_bd0 : ∀ x z, |fderiv ℝ G z (Pi.single x 1)| ≤ B1 :=
          fun x z => fderiv_single_abs_le hB1 x z
        have hGx_bd1 : ∀ x y z, |fderiv ℝ (fun z => fderiv ℝ G z (Pi.single x 1)) z (Pi.single y 1)| ≤ B2 :=
          fun x y z => by rw [hGx_fd]; exact d2_abs_le hB2 y x z
        have hint_term : ∀ (M : Matrix ι (Fin (N + 1)) ℝ) (x : ι),
            Integrable (fun g => (M *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1)) (GaussianComparison.Gauss.gaussPi (N + 1)) :=
          fun M x => by
            have hcont : Continuous (fun g => (M *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1)) :=
              ((continuous_apply x).comp (hmv_cont M)).mul
                ((hGx_cd x).continuous.comp (hZ_cont_g u))
            refine (hnorm.const_mul (cM M * B1)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have hm1 : |(M *ᵥ g) x| ≤ cM M * ‖g‖ := by
              have := (norm_le_pi_norm (M *ᵥ g) x).trans (norm_mulVec_le M g)
              rwa [Real.norm_eq_abs] at this
            calc |(M *ᵥ g) x| * |fderiv ℝ G (Z u g) (Pi.single x 1)|
                ≤ (cM M * ‖g‖) * B1 := mul_le_mul hm1 (hGx_bd0 x (Z u g)) (abs_nonneg _)
                    (mul_nonneg (hcM_nn M) (norm_nonneg g))
              _ ≤ cM M * B1 * (1 + ‖g‖) := by nlinarith [mul_nonneg (hcM_nn M) hB1_nn]
        have hint_sub : ∀ x : ι, Integrable (fun g =>
            1 / (2 * √u) * ((A *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1)) -
            1 / (2 * √(1 - u)) * ((B *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1)))
            (GaussianComparison.Gauss.gaussPi (N + 1)) :=
          fun x => ((hint_term A x).const_mul _).sub ((hint_term B x).const_mul _)
        rw [integral_finsetSum Finset.univ fun x _ => hint_sub x]
        have hM_u : ∀ M : Matrix ι (Fin (N + 1)) ℝ,
            M * (√u • A + √(1 - u) • B)ᵀ = √u • (M * Aᵀ) + √(1 - u) • (M * Bᵀ) := fun M => by
          rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
            Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
        have hstep : ∑ x : ι, ∫ g, (1 / (2 * √u) * ((A *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1)) -
              1 / (2 * √(1 - u)) * ((B *ᵥ g) x * fderiv ℝ G (Z u g) (Pi.single x 1))) ∂GaussianComparison.Gauss.gaussPi (N + 1) =
            (1 / 2) * ∑ x : ι, ∑ y : ι, (C' - C) x y * ∫ g, d2 G (Z u g) y x ∂GaussianComparison.Gauss.gaussPi (N + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_sub ((hint_term A x).const_mul _) ((hint_term B x).const_mul _),
            integral_const_mul, integral_const_mul]
          have eA := ibp_cross A (√u • A + √(1 - u) • B) 0 (hGx_cd x) (hGx_bd0 x) (fun z y => hGx_bd1 x y z) x
          have eB := ibp_cross B (√u • A + √(1 - u) • B) 0 (hGx_cd x) (hGx_bd0 x) (fun z y => hGx_bd1 x y z) x
          simp only [add_zero, hM_u, hAA, hBB, hAB, hBA, smul_zero, add_zero, zero_add, hGx_fd] at eA eB
          change 1 / (2 * √u) * ∫ g, (A *ᵥ g) x * fderiv ℝ G ((√u • A + √(1 - u) • B) *ᵥ g) (Pi.single x 1) ∂GaussianComparison.Gauss.gaussPi (N + 1) -
              1 / (2 * √(1 - u)) * ∫ g, (B *ᵥ g) x * fderiv ℝ G ((√u • A + √(1 - u) • B) *ᵥ g) (Pi.single x 1) ∂GaussianComparison.Gauss.gaussPi (N + 1) = _
          rw [eA, eB, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
          have hsu : 0 < √u := sqrt_pos.2 hu.1
          have hsu1 : 0 < √(1 - u) := sqrt_pos.2 (sub_pos.2 hu.2)
          field_simp [hsu.ne', hsu1.ne']; exact mul_comm _ _
        rw [hstep]
        dsimp only [ψu]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        have hsym : (C' - C) x y = (C' - C) y x := by
          have h1 : C' x y = C' y x := by simpa using congrFun (congrFun hC'.isHermitian.eq y) x
          have h2 : C x y = C y x := by simpa using congrFun (congrFun hC.isHermitian.eq y) x
          simp [Matrix.sub_apply, h1, h2]
        rw [hsym]
        congr 1
        rw [← hZ_law u ⟨hu.1.le, hu.2.le⟩,
          integral_map (hZ_cont_g u).aemeasurable (d2_continuous hG y x).aestronglyMeasurable]
      rwa [heval] at hdiff_int
    have hψ_cont : ContinuousOn ψu (Icc 0 1) := by
      refine ContinuousOn.mul continuousOn_const (continuousOn_finset_sum' fun x _ =>
        continuousOn_finset_sum' fun y _ => ContinuousOn.mul continuousOn_const ?_)
      have hpath_cont : Continuous (fun u : ℝ => u • C' + (1 - u) • C) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
      exact (continuousOn_integral_gaussCov (d2_continuous hG x y) (d2_abs_le hB2 x y)).comp hpath_cont.continuousOn
        fun u hu => (hC'.smul hu.1).add (hC.smul (sub_nonneg.2 hu.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
      hφ_cont (fun u hu => hφ_deriv u hu) (hψ_cont.intervalIntegrable_of_Icc zero_le_one)
    have hφ1 : φu 1 = ∫ z, G z ∂gaussCov C' := by
      have h1 := hZ_law 1 ⟨zero_le_one, le_rfl⟩
      simp only [one_smul, sub_self, zero_smul, add_zero] at h1
      rw [← h1, integral_map (hZ_cont_g 1).aemeasurable hG.continuous.aestronglyMeasurable]
    have hφ0 : φu 0 = ∫ z, G z ∂gaussCov C := by
      have h0 := hZ_law 0 ⟨le_rfl, zero_le_one⟩
      simp only [zero_smul, sub_zero, one_smul, zero_add] at h0
      rw [← h0, integral_map (hZ_cont_g 0).aemeasurable hG.continuous.aestronglyMeasurable]
    rw [hφ1, hφ0] at hftc
    rw [← hftc, ← intervalIntegral.integral_const_mul]

/-- **`lem:interp`** (Gaussian interpolation along an affine family). For finite `𝒳`, `G ∈ C²` with bounded first
and second derivatives, `K ⊆ ℝ^d` convex and `C` affine from `K` to positive semi-definite matrices,
`φ(θ) = E G(ζ_θ)`, `ζ_θ ~ N(0, C(θ))`: for every `θ ∈ K` and every direction `v` pointing into `K`
(`θ + sv ∈ K` for small `s ≥ 0`), `s ↦ φ(θ + sv)` has right derivative `½ Σ_{x,y} (DC[v])_{xy} E ∂_x∂_yG(ζ_θ)` at
`0`, and this derivative is continuous in `θ ∈ K`. -/
theorem lem_interp {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (G : (ι → ℝ) → ℝ) (hG : ContDiff ℝ 2 G)
    (hG1 : ∃ B, ∀ z, ‖fderiv ℝ G z‖ ≤ B) (hG2 : ∃ B, ∀ z, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ B)
    (K : Set (Fin d → ℝ)) (hK : Convex ℝ K) (C₀ : Matrix ι ι ℝ) (Clin : (Fin d → ℝ) →ₗ[ℝ] Matrix ι ι ℝ)
    (hpsd : ∀ θ ∈ K, (C₀ + Clin θ).PosSemidef) :
    let φ := fun θ => ∫ z, G z ∂gaussCov (C₀ + Clin θ)
    let Dφ := fun θ v => (1 / 2) * ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin θ)
    (∀ θ ∈ K, ∀ v, (∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Icc 0 s₀, θ + s • v ∈ K) →
      HasDerivWithinAt (fun s : ℝ => φ (θ + s • v)) (Dφ θ v) (Ici 0) 0) ∧
    ∀ v, ContinuousOn (fun θ => Dφ θ v) K := by
  obtain ⟨B2, hB2⟩ := hG2
  have hB2_nn : 0 ≤ B2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ G) 0)) (hB2 0)
  have hd2_cont : ∀ x y : ι, Continuous (fun z => d2 G z x y) := fun x y => d2_continuous hG x y
  have hd2_bd : ∀ x y : ι, ∀ z, |d2 G z x y| ≤ B2 := fun x y z => d2_abs_le hB2 x y z
  have hC_cont : Continuous (fun θ : Fin d → ℝ => C₀ + Clin θ) := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    have hlin : ∀ θ : Fin d → ℝ, (C₀ + Clin θ) x y = C₀ x y + ∑ i : Fin d, θ i * Clin (Pi.single i 1) x y := fun θ => by
      have hθ : θ = ∑ i : Fin d, θ i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hθ, map_sum]
      simp only [Matrix.add_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hlin]; fun_prop
  have hDφ_cont : ∀ v, ContinuousOn
      (fun θ => (1 / 2) * ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin θ)) K := fun v =>
    ContinuousOn.mul continuousOn_const (continuousOn_finset_sum' fun x _ =>
      continuousOn_finset_sum' fun y _ => ContinuousOn.mul continuousOn_const
        ((continuousOn_integral_gaussCov (hd2_cont x y) (hd2_bd x y)).comp hC_cont.continuousOn hpsd))
  refine ⟨?_, hDφ_cont⟩
  intro θ hθ v ⟨s₀, hs₀, hs_mem⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ s ∈ Ioc 0 s₀,
      slope (fun s : ℝ => ∫ z, G z ∂gaussCov (C₀ + Clin (θ + s • v))) 0 s =
        ∫ u in (0 : ℝ)..1, (1 / 2) * ∑ x, ∑ y, Clin v x y *
          ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin (θ + (u * s) • v)) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    have hsub := gaussCov_interp_sub G hG hG1 ⟨B2, hB2⟩ (hpsd θ hθ) (hpsd (θ + s • v) (hs_mem s ⟨hs.1.le, hs.2⟩))
    have hdiff : (C₀ + Clin (θ + s • v)) - (C₀ + Clin θ) = s • Clin v := by
      rw [map_add, map_smul]; abel
    have hconv : ∀ u : ℝ, u • (C₀ + Clin (θ + s • v)) + (1 - u) • (C₀ + Clin θ) =
        C₀ + Clin (θ + (u * s) • v) := fun u => by
      simp only [map_add, map_smul]
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hdiff, hconv] at hsub
    rw [hsub]
    have hpull : (1 / 2) * ∫ u in (0 : ℝ)..1,
        ∑ x, ∑ y, (s • Clin v) x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin (θ + (u * s) • v)) =
        s * ∫ u in (0 : ℝ)..1, (1 / 2) *
          ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin (θ + (u * s) • v)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, mul_div_cancel_left₀ _ hs_pos.ne']
  have hcont_line : ContinuousOn
      (fun r : ℝ => (1 / 2) * ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin (θ + r • v)))
      (Icc 0 s₀) :=
    (hDφ_cont v).comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hs_mem
  have hlim_rhs : Tendsto
      (fun s : ℝ => ∫ u in (0 : ℝ)..1, (1 / 2) * ∑ x, ∑ y, Clin v x y *
        ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin (θ + (u * s) • v)))
      (𝓝[>] 0)
      (𝓝 ((1 / 2) * ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin θ))) := by
    have htarget : (1 / 2) * ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin θ) =
        ∫ _ in (0 : ℝ)..1, (1 / 2) * ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin θ) := by
      simp
    rw [htarget]
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1 / 2) * ∑ x, ∑ y, |Clin v x y| * B2) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
      have hc : ContinuousOn
          (fun u : ℝ => (1 / 2) * ∑ x, ∑ y, Clin v x y * ∫ z, d2 G z x y ∂gaussCov (C₀ + Clin (θ + (u * s) • v)))
          (Icc 0 1) :=
        hcont_line.comp (continuous_id.mul continuous_const).continuousOn fun u hu =>
          ⟨mul_nonneg hu.1 hs.1.le, by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hpsd_us : (C₀ + Clin (θ + (u * s) • v)).PosSemidef :=
        hpsd _ (hs_mem (u * s) ⟨mul_nonneg hu.1.le hs.1.le, by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩)
      have : IsProbabilityMeasure (gaussCov (C₀ + Clin (θ + (u * s) • v))) := by
        rw [gaussCov_eq_map_psdFactor hpsd_us]
        have hcont_f : Continuous (fun g : ι → ℝ => psdFactor hpsd_us *ᵥ g) := by
          refine continuous_pi fun i => ?_
          simp only [Matrix.mulVec, dotProduct]; fun_prop
        exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      calc |∫ z, d2 G z x y ∂gaussCov (C₀ + Clin (θ + (u * s) • v))|
          ≤ ∫ z, |d2 G z x y| ∂gaussCov (C₀ + Clin (θ + (u * s) • v)) := abs_integral_le_integral_abs
        _ ≤ ∫ _, B2 ∂gaussCov (C₀ + Clin (θ + (u * s) • v)) :=
            integral_mono ((integrable_const B2).mono' (hd2_cont x y).abs.aestronglyMeasurable
              (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hd2_bd x y z))
              (integrable_const B2) (hd2_bd x y)
        _ = B2 := by rw [integral_const, probReal_univ, one_smul]
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      have h1 : Tendsto (fun s : ℝ => u * s) (𝓝[>] 0) (𝓝[Icc 0 s₀] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : Tendsto (fun s : ℝ => u * s) (𝓝 0) (𝓝 (u * 0)) :=
            (continuous_const.mul continuous_id).continuousAt
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
          exact ⟨mul_nonneg hu.1.le hs.1.le, by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩
      have h2 := (hcont_line 0 ⟨le_rfl, hs₀.le⟩).tendsto.comp h1
      simpa only [Function.comp_def, zero_smul, add_zero] using h2
  have hmem_gt : Ioc (0 : ℝ) s₀ ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hs₀
  have hdiff_s : Set.Ici (0 : ℝ) \ {(0 : ℝ)} = Set.Ioi (0 : ℝ) := by
    ext s; simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff_s]
  exact hlim_rhs.congr' (by filter_upwards [hmem_gt] with s hs; exact (hslope_eq s hs).symm)

section Finite

variable {n p k : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR]

/-- `Γ_L^{xy} = L_xᵀL_y/n`. -/
def ovL (Lf : IL → Mat n k) (x y : IL × IR) : Matrix (Fin k) (Fin k) ℝ := cg (n : ℝ) (Lf x.1) (Lf y.1)

/-- `Γ_R^{xy} = R_xᵀR_y/p`. -/
def ovR (Rf : IR → Mat p k) (x y : IL × IR) : Matrix (Fin k) (Fin k) ℝ := cg (p : ℝ) (Rf x.2) (Rf y.2)

/-- The covariance `C_{t,A}(x,y) = n(t⟨Γ_L,Γ_R⟩_F + ⟨A,Γ_R⟩_F + (1−t)⟨Γ_L,Q_R⟩_F)` of `eq:CtA`. -/
def CtA (Lf : IL → Mat n k) (Rf : IR → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (t : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (IL × IR) (IL × IR) ℝ :=
  Matrix.of fun x y => (n : ℝ) * (t * frob (ovL Lf x y) (ovR Rf x y) + frob A (ovR Rf x y) +
    (1 - t) * frob (ovL Lf x y) QR)

/-- `F(t,A) = E G(ζ_{t,A} + f)`. -/
def Ft (Lf : IL → Mat n k) (Rf : IR → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (f : IL × IR → ℝ) (β m t : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (CtA Lf Rf QR t A)

/-- `E⟨D(x¹,x²)⟩_{t,A}`. -/
def pairE (Lf : IL → Mat n k) (Rf : IR → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (f : IL × IR → ℝ) (β m t : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (D : IL × IR → IL × IR → ℝ) : ℝ :=
  ∫ ζ, avgPair β m (ζ + f) D ∂gaussCov (CtA Lf Rf QR t A)

/-- `E⟨D(x¹,x¹′)⟩_{same,t,A}`. -/
def sameE (Lf : IL → Mat n k) (Rf : IR → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (f : IL × IR → ℝ) (β m t : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (D : IL × IR → IL × IR → ℝ) : ℝ :=
  ∫ ζ, avgSame β m (ζ + f) D ∂gaussCov (CtA Lf Rf QR t A)

/-- `E V₁` (in law). -/
def EV1f (Lf : IL → Mat n k) (Rf : IR → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (f : IL × IR → ℝ) : ℝ :=
  ∫ ζ, Vmm (ζ + f) ∂gaussCov (CtA Lf Rf QR 1 0)

/-- `E V₀^A` (in law). -/
def EV0f (Lf : IL → Mat n k) (Rf : IR → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (f : IL × IR → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∫ ζ, Vmm (ζ + f) ∂gaussCov (CtA Lf Rf QR 0 A)

/-- Finite index sets on the shells: `Lf` on `𝕊_L(Q_L)`, `Rf` on `𝕊_R(Q_R)`, `Q_L, Q_R ≻ 0`, `n, p > 0`. -/
structure OnShells (Lf : IL → Mat n k) (Rf : IR → Mat p k) (QL QR : Matrix (Fin k) (Fin k) ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  hQL : QL.PosDef
  hQR : QR.PosDef
  hL : ∀ L, OnShell (n : ℝ) QL (Lf L)
  hR : ∀ R, OnShell (p : ℝ) QR (Rf R)

private lemma hasDerivAt_of_right_left {f : ℝ → ℝ} {x d : ℝ}
    (hr : HasDerivWithinAt f d (Ici x) x) (hl : HasDerivWithinAt (fun s => f (x - s)) (-d) (Ici 0) 0) :
    HasDerivAt f d x := by
  have hleft : HasDerivWithinAt f d (Iic x) x := by
    have hl' : HasDerivWithinAt (fun s => f (x - s)) (-d) (Ici 0) (x - id x) := by
      simpa only [id_eq, sub_self] using hl
    have hcomp := hl'.comp x ((hasDerivAt_const x x).fun_sub (hasDerivAt_id x)).hasDerivWithinAt
      (fun y hy => Set.mem_Ici.2 (sub_nonneg.2 (Set.mem_Iic.1 hy)))
    have hsimp : (fun y => f (x - (x - y))) = f := funext fun y => by rw [sub_sub_cancel]
    have hval : -d * (0 - 1) = d := by ring
    simpa only [Function.comp_def, hsimp, hval] using hcomp
  have hunion := hr.union hleft
  rw [Set.Ici_union_Iic] at hunion
  exact hunion.hasDerivAt Filter.univ_mem

private lemma posDef_add_smul_posSemidef {k : ℕ} {A E : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (hE : E.IsSymm) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Icc (-s₀) s₀, (A + s • E).PosSemidef := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, fun s _ => ⟨?_, fun v => ?_⟩⟩
    · ext i; exact Fin.elim0 i
    · have hv : v = 0 := by ext i; exact Fin.elim0 i
      subst hv; simp
  · have hkn : 0 < k := Nat.pos_of_ne_zero hk
    have : Nonempty (Fin k) := ⟨⟨0, hkn⟩⟩
    set lam := Finset.univ.inf' Finset.univ_nonempty (fun i => hA.isHermitian.eigenvalues i)
    have hlam : 0 < lam := by
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => hA.isHermitian.eigenvalues i)
        Finset.univ_nonempty
      have hge : hA.isHermitian.eigenvalues i ≤ lam :=
        Finset.le_inf' Finset.univ_nonempty _ fun j _ => hi j (Finset.mem_univ j)
      exact lt_of_lt_of_le (hA.eigenvalues_pos i) hge
    set M := ∑ i : Fin k, ∑ j : Fin k, |E i j|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨lam / (M + 1), by positivity, fun s hs => ?_⟩
    have hH : (A + s • E).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : A j i = A i j := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian.eq i) j
      have h2 : E j i = E i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hE.eq i) j
      rw [h1, h2]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun v => ?_⟩
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hAv : lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
      have hspec : A = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) *
          diagonal hA.isHermitian.eigenvalues *
          (hA.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)ᵀ := by
        conv_lhs => rw [hA.isHermitian.spectral_theorem]
        simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        rfl
      set U : Matrix (Fin k) (Fin k) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      set w := Uᵀ *ᵥ v
      have hUU : U * Uᵀ = 1 := by
        have := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
        simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using this
      have hww : w ⬝ᵥ w = v ⬝ᵥ v := by
        have hv : v ᵥ* U = w := by
          ext i; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        calc w ⬝ᵥ w = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) := by rw [hv]
          _ = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by rw [← dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = v ⬝ᵥ v := by rw [hUU, Matrix.one_mulVec]
      have hquad : v ⬝ᵥ (A *ᵥ v) = ∑ i, hA.isHermitian.eigenvalues i * w i ^ 2 := by
        conv_lhs => rw [hspec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hv : v ᵥ* U = w := by
          ext i; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        rw [dotProduct_mulVec, hv]
        simp only [dotProduct, Matrix.mulVec_diagonal, pow_two]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hquad, ← hww]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (mul_self_nonneg _)
    have hEv : |v ⬝ᵥ (E *ᵥ v)| ≤ M * (v ⬝ᵥ v) := by
      have hsum : v ⬝ᵥ (E *ᵥ v) = ∑ i, ∑ j, E i j * (v i * v j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      calc |∑ i, ∑ j, E i j * (v i * v j)|
          ≤ ∑ i, ∑ j, |E i j| * (|v i| * |v j|) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_mul]
        _ ≤ ∑ i, ∑ j, |E i j| * (v ⬝ᵥ v) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1 : v i ^ 2 ≤ v ⬝ᵥ v := by
              simpa only [dotProduct, pow_two] using
                Finset.single_le_sum (f := fun l => v l * v l) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
            have h2 : v j ^ 2 ≤ v ⬝ᵥ v := by
              simpa only [dotProduct, pow_two] using
                Finset.single_le_sum (f := fun l => v l * v l) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
            have h3 : 2 * (|v i| * |v j|) ≤ v i ^ 2 + v j ^ 2 := by
              have : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
              nlinarith [sq_abs (v i), sq_abs (v j)]
            linarith
        _ = M * (v ⬝ᵥ v) := by simp only [M, Finset.sum_mul]
    have habs_s : |s| ≤ lam / (M + 1) := abs_le.2 hs
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h1 : |s| * M ≤ lam := by
      have hM1 : 0 < M + 1 := by linarith
      calc |s| * M ≤ (lam / (M + 1)) * M := mul_le_mul_of_nonneg_right habs_s hM_nn
        _ = lam * (M / (M + 1)) := by ring
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM1).2 (by linarith)) hlam.le
        _ = lam := mul_one lam
    have h2 : -(s * (v ⬝ᵥ (E *ᵥ v))) ≤ |s| * |v ⬝ᵥ (E *ᵥ v)| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h3 : |s| * |v ⬝ᵥ (E *ᵥ v)| ≤ |s| * (M * (v ⬝ᵥ v)) :=
      mul_le_mul_of_nonneg_left hEv (abs_nonneg s)
    have h4 : |s| * (M * (v ⬝ᵥ v)) ≤ lam * (v ⬝ᵥ v) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hvv
    linarith

lemma Fnest_shift_props (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    ContDiff ℝ 2 (fun ζ : IL × IR → ℝ => Fnest β m (ζ + f)) ∧
    (∀ ζ, ‖fderiv ℝ (fun ζ => Fnest β m (ζ + f)) ζ‖ ≤ 1) ∧
    (∃ B2, ∀ ζ, ‖fderiv ℝ (fderiv ℝ (fun ζ => Fnest β m (ζ + f))) ζ‖ ≤ B2) ∧
    ∀ ζ x y, d2 (fun ζ => Fnest β m (ζ + f)) ζ x y = dw β m (ζ + f) x y := by
  set G : (IL × IR → ℝ) → ℝ := fun ζ => Fnest β m (ζ + f)
  have hfderiv : ∀ ζ, HasFDerivAt G (∑ x, wt β m (ζ + f) x • ContinuousLinearMap.proj (R := ℝ) x) ζ := fun ζ => by
    have htr : HasFDerivAt (fun z : IL × IR → ℝ => z + f) (ContinuousLinearMap.id ℝ (IL × IR → ℝ)) ζ :=
      (hasFDerivAt_id ζ).add_const f
    have h1 := (hasFDerivAt_Fnest β m (ζ + f) hβ.ne' hm.ne').comp ζ htr
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1
  have hfderiv_eq : fderiv ℝ G = fun ζ => ∑ x, wt β m (ζ + f) x • ContinuousLinearMap.proj (R := ℝ) x :=
    funext fun ζ => (hfderiv ζ).fderiv
  have hwt_cd : ∀ x, ContDiff ℝ 1 (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
    (contDiff_wt β m x).comp (contDiff_id.add contDiff_const)
  have hG_cd : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun ζ => (hfderiv ζ).differentiableAt, by norm_num, ?_⟩
    rw [hfderiv_eq]
    exact ContDiff.sum fun x _ => (hwt_cd x).smul contDiff_const
  have hG1 : ∀ ζ, ‖fderiv ℝ G ζ‖ ≤ 1 := fun ζ => by
    rw [hfderiv_eq]; exact norm_DFnest_le β m (ζ + f)
  have hd2_eq : ∀ ζ x y, d2 G ζ x y = dw β m (ζ + f) x y := fun ζ x y => by
    rw [d2, hfderiv_eq]
    have htr : HasFDerivAt (fun z : IL × IR → ℝ => z + f) (ContinuousLinearMap.id ℝ (IL × IR → ℝ)) ζ :=
      (hasFDerivAt_id ζ).add_const f
    have hsum : HasFDerivAt
        (fun z : IL × IR → ℝ => ∑ u : IL × IR, wt β m (z + f) u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IL × IR => ℝ) u)
        (∑ u : IL × IR, ((Dwt β m (ζ + f) u).comp (ContinuousLinearMap.id ℝ (IL × IR → ℝ))).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IL × IR => ℝ) u)) ζ := by
      refine HasFDerivAt.fun_sum fun u _ => ?_
      have hwu : HasFDerivAt (fun z : IL × IR → ℝ => wt β m (z + f) u)
          ((Dwt β m (ζ + f) u).comp (ContinuousLinearMap.id ℝ (IL × IR → ℝ))) ζ := by
        simpa only [Function.comp_def] using (hasFDerivAt_wt β m (ζ + f) u).comp ζ htr
      exact hwu.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IL × IR => ℝ) u)
    rw [hsum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_id, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Dwt_single]
    by_cases h2 : x.2 = y.2
    · by_cases h1 : x.1 = y.1
      · simp only [dw, ind, h1, h2, ↓reduceIte]
      · have h1' : y.1 ≠ x.1 := Ne.symm h1
        simp only [dw, ind, h1, h1', h2, ↓reduceIte]; ring
    · have h2' : y.2 ≠ x.2 := Ne.symm h2
      simp only [dw, ind, h2, h2', ↓reduceIte]; ring
  have hG2 : ∃ B2, ∀ ζ, ‖fderiv ℝ (fderiv ℝ G) ζ‖ ≤ B2 := by
    refine ⟨Fintype.card (IL × IR) * (Fintype.card (IL × IR) * (|β| * (1 + |m|))), fun ζ => ?_⟩
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro v
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro w
    have hv : v = ∑ x, v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    have hw : w = ∑ y, w y • Pi.single y (1 : ℝ) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    calc ‖∑ x, v x * (fderiv ℝ (fderiv ℝ G) ζ (Pi.single x 1)) w‖
        ≤ ∑ x, |v x| * ‖(fderiv ℝ (fderiv ℝ G) ζ (Pi.single x 1)) w‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [norm_mul, Real.norm_eq_abs]
      _ ≤ ∑ x, ‖v‖ * (∑ y, |w y| * |d2 G ζ x y|) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul (by
            rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v x) ?_ (norm_nonneg _) (norm_nonneg _)
          conv_lhs => rw [hw, map_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; rfl
      _ ≤ ∑ _x : IL × IR, ‖v‖ * (∑ _y : IL × IR, ‖w‖ * (|β| * (1 + |m|))) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ => mul_le_mul (by
              rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w y)
              (by rw [hd2_eq]; exact abs_dw_le β m (ζ + f) x y) (abs_nonneg _) (norm_nonneg _))
            (norm_nonneg _)
      _ = Fintype.card (IL × IR) * (Fintype.card (IL × IR) * (|β| * (1 + |m|))) * ‖v‖ * ‖w‖ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact ⟨hG_cd, hG1, hG2, hd2_eq⟩

lemma gram_mul_transpose_psd {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    (M : Matrix α γ ℝ) : (M * Mᵀ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2
    ⟨by ext x y; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm], fun v => ?_⟩
  simp only [star_trivial]
  have hv : v ⬝ᵥ (M * Mᵀ) *ᵥ v = (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
    congr 1; ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hv]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma CtAB_term1_eq {Lf : IL → Mat n k} {Rf : IR → Mat p k} (hn : 0 < n) (hp : 0 < p) (t : ℝ) :
    let M1 : Matrix (IL × IR) (Fin n × Fin p) ℝ := Matrix.of fun x e => (Lf x.1 * (Rf x.2)ᵀ) e.1 e.2
    (Matrix.of fun x y : IL × IR => (n : ℝ) * (t * frob (ovL Lf x y) (ovR Rf x y))) =
      (t / p) • (M1 * M1ᵀ) := by
  intro M1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    M1, Fintype.sum_prod_type, frob, ovL, ovR, cg]
  have htr : ∑ a : Fin k, ∑ b : Fin k,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, Lf x.1 i a * Lf y.1 i b) *
      ((p : ℝ)⁻¹ * ∑ j : Fin p, Rf x.2 j a * Rf y.2 j b) =
      (n : ℝ)⁻¹ * (p : ℝ)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin p, (∑ a : Fin k, Lf x.1 i a * Rf x.2 j a) *
        (∑ b : Fin k, Lf y.1 i b * Rf y.2 j b) := by
    have hfactor : ∑ a : Fin k, ∑ b : Fin k,
        ((n : ℝ)⁻¹ * ∑ i : Fin n, Lf x.1 i a * Lf y.1 i b) *
        ((p : ℝ)⁻¹ * ∑ j : Fin p, Rf x.2 j a * Rf y.2 j b) =
        (n : ℝ)⁻¹ * (p : ℝ)⁻¹ * ∑ a : Fin k, ∑ b : Fin k,
          (∑ i : Fin n, Lf x.1 i a * Lf y.1 i b) * (∑ j : Fin p, Rf x.2 j a * Rf y.2 j b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin n, ∑ j : Fin p, Lf x.1 i a * Lf y.1 i b * (Rf x.2 j a * Rf y.2 j b)
        = ∑ a : Fin k, ∑ i : Fin n, ∑ b : Fin k, ∑ j : Fin p, Lf x.1 i a * Lf y.1 i b * (Rf x.2 j a * Rf y.2 j b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a : Fin k, ∑ b : Fin k, ∑ j : Fin p, Lf x.1 i a * Lf y.1 i b * (Rf x.2 j a * Rf y.2 j b) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin p, ∑ b : Fin k, Lf x.1 i a * Lf y.1 i b * (Rf x.2 j a * Rf y.2 j b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin p, ∑ a : Fin k, ∑ b : Fin k, Lf x.1 i a * Rf x.2 j a * (Lf y.1 i b * Rf y.2 j b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [htr]; field_simp [hn'.ne', hp'.ne']

lemma CtAB_term2_eq {Rf : IR → Mat p k} (hp : 0 < p) {A Ah : Matrix (Fin k) (Fin k) ℝ} (hAh : Ah * Ahᵀ = A) :
    let M2 : Matrix (IL × IR) (Fin p × Fin k) ℝ := Matrix.of fun x e => (Rf x.2 * Ah) e.1 e.2
    (Matrix.of fun x y : IL × IR => (n : ℝ) * frob A (ovR Rf x y)) =
      ((n : ℝ) / p) • (M2 * M2ᵀ) := by
  intro M2
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    M2, Fintype.sum_prod_type, frob, ovR, cg, ← hAh]
  have htr : ∑ a : Fin k, ∑ b : Fin k, (∑ c : Fin k, Ah a c * Ah b c) *
      ((p : ℝ)⁻¹ * ∑ j : Fin p, Rf x.2 j a * Rf y.2 j b) =
      (p : ℝ)⁻¹ * ∑ j : Fin p, ∑ c : Fin k, (∑ a : Fin k, Rf x.2 j a * Ah a c) *
        (∑ b : Fin k, Rf y.2 j b * Ah b c) := by
    have hfactor : ∑ a : Fin k, ∑ b : Fin k, (∑ c : Fin k, Ah a c * Ah b c) *
        ((p : ℝ)⁻¹ * ∑ j : Fin p, Rf x.2 j a * Rf y.2 j b) =
        (p : ℝ)⁻¹ * ∑ a : Fin k, ∑ b : Fin k, (∑ c : Fin k, Ah a c * Ah b c) *
          (∑ j : Fin p, Rf x.2 j a * Rf y.2 j b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ j : Fin p, Ah a c * Ah b c * (Rf x.2 j a * Rf y.2 j b)
        = ∑ a : Fin k, ∑ b : Fin k, ∑ j : Fin p, ∑ c : Fin k, Ah a c * Ah b c * (Rf x.2 j a * Rf y.2 j b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin k, ∑ j : Fin p, ∑ b : Fin k, ∑ c : Fin k, Ah a c * Ah b c * (Rf x.2 j a * Rf y.2 j b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin p, ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, Ah a c * Ah b c * (Rf x.2 j a * Rf y.2 j b) :=
          Finset.sum_comm
      _ = ∑ j : Fin p, ∑ a : Fin k, ∑ c : Fin k, ∑ b : Fin k, Ah a c * Ah b c * (Rf x.2 j a * Rf y.2 j b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin p, ∑ c : Fin k, ∑ a : Fin k, ∑ b : Fin k, Rf x.2 j a * Ah a c * (Rf y.2 j b * Ah b c) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [htr]; field_simp [hp'.ne']

lemma CtAB_term3_eq {Lf : IL → Mat n k} (hn : 0 < n) {B Bh : Matrix (Fin k) (Fin k) ℝ} (hBh : Bh * Bhᵀ = B) :
    let M3 : Matrix (IL × IR) (Fin n × Fin k) ℝ := Matrix.of fun x e => (Lf x.1 * Bh) e.1 e.2
    (Matrix.of fun x y : IL × IR => (n : ℝ) * frob (ovL Lf x y) B) = M3 * M3ᵀ := by
  intro M3
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  ext x y
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M3, Fintype.sum_prod_type,
    frob, ovL, cg, Matrix.smul_apply, smul_eq_mul, ← hBh]
  have htr : ∑ a : Fin k, ∑ b : Fin k, ((n : ℝ)⁻¹ * ∑ i : Fin n, Lf x.1 i a * Lf y.1 i b) *
      (∑ c : Fin k, Bh a c * Bh b c) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ c : Fin k, (∑ a : Fin k, Lf x.1 i a * Bh a c) *
        (∑ b : Fin k, Lf y.1 i b * Bh b c) := by
    have hfactor : ∑ a : Fin k, ∑ b : Fin k, ((n : ℝ)⁻¹ * ∑ i : Fin n, Lf x.1 i a * Lf y.1 i b) *
        (∑ c : Fin k, Bh a c * Bh b c) =
        (n : ℝ)⁻¹ * ∑ a : Fin k, ∑ b : Fin k, (∑ i : Fin n, Lf x.1 i a * Lf y.1 i b) *
          (∑ c : Fin k, Bh a c * Bh b c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin n, ∑ c : Fin k, Lf x.1 i a * Lf y.1 i b * (Bh a c * Bh b c)
        = ∑ a : Fin k, ∑ i : Fin n, ∑ b : Fin k, ∑ c : Fin k, Lf x.1 i a * Lf y.1 i b * (Bh a c * Bh b c) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, Lf x.1 i a * Lf y.1 i b * (Bh a c * Bh b c) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ a : Fin k, ∑ c : Fin k, ∑ b : Fin k, Lf x.1 i a * Lf y.1 i b * (Bh a c * Bh b c) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ c : Fin k, ∑ a : Fin k, ∑ b : Fin k, Lf x.1 i a * Bh a c * (Lf y.1 i b * Bh b c) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [htr]; field_simp [hn'.ne']

lemma CtAB_posSemidef {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) {t : ℝ} (ht : 0 ≤ t) {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun x y : IL × IR =>
      (n : ℝ) * (t * frob (ovL Lf x y) (ovR Rf x y) + frob A (ovR Rf x y) + frob (ovL Lf x y) B)).PosSemidef := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hS.hn
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hS.hp
  let M1 : Matrix (IL × IR) (Fin n × Fin p) ℝ := Matrix.of fun x e => (Lf x.1 * (Rf x.2)ᵀ) e.1 e.2
  let M2 : Matrix (IL × IR) (Fin p × Fin k) ℝ := Matrix.of fun x e => (Rf x.2 * psdFactor hA) e.1 e.2
  let M3 : Matrix (IL × IR) (Fin n × Fin k) ℝ := Matrix.of fun x e => (Lf x.1 * psdFactor hB) e.1 e.2
  have h1 := CtAB_term1_eq (Lf := Lf) (Rf := Rf) hS.hn hS.hp t
  have h2 := CtAB_term2_eq (IL := IL) (n := n) (Rf := Rf) hS.hp (psdFactor_mul_transpose hA)
  have h3 := CtAB_term3_eq (IR := IR) (Lf := Lf) hS.hn (psdFactor_mul_transpose hB)
  have hsum : (Matrix.of fun x y : IL × IR =>
        (n : ℝ) * (t * frob (ovL Lf x y) (ovR Rf x y) + frob A (ovR Rf x y) + frob (ovL Lf x y) B)) =
      (t / p) • (M1 * M1ᵀ) + ((n : ℝ) / p) • (M2 * M2ᵀ) + M3 * M3ᵀ := by
    rw [← h1, ← h2, ← h3]; ext x y; simp only [Matrix.of_apply, Matrix.add_apply]; ring
  rw [hsum]
  exact (((gram_mul_transpose_psd M1).smul (div_nonneg ht hp.le)).add
    ((gram_mul_transpose_psd M2).smul (div_nonneg hn.le hp.le))).add (gram_mul_transpose_psd M3)

lemma CtA_posSemidef {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) : (CtA Lf Rf QR t A).PosSemidef := by
  have heq : CtA Lf Rf QR t A = Matrix.of fun x y : IL × IR =>
      (n : ℝ) * (t * frob (ovL Lf x y) (ovR Rf x y) + frob A (ovR Rf x y) +
        frob (ovL Lf x y) ((1 - t) • QR)) := by
    ext x y; simp only [CtA, Matrix.of_apply, frob_smul_right]
  rw [heq]
  exact CtAB_posSemidef hS ht.1 hA (hS.hQR.posSemidef.smul (sub_nonneg.2 ht.2))

lemma frob_psd_ovR_sub_QR_eq {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.PosSemidef) (x y : IL × IR) :
    frob E (ovR Rf x y - QR) =
      -(1 / (2 * (p : ℝ))) * frob ((Rf x.2 - Rf y.2) * psdFactor hE) ((Rf x.2 - Rf y.2) * psdFactor hE) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hS.hp
  set Eh := psdFactor hE
  have hEh : Eh * Ehᵀ = E := psdFactor_mul_transpose hE
  have hEsym : Eᵀ = E := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
  have hRx : (Rf x.2)ᵀ * Rf x.2 = (p : ℝ) • QR := hS.hR x.2
  have hRy : (Rf y.2)ᵀ * Rf y.2 = (p : ℝ) • QR := hS.hR y.2
  have hnorm_sq : frob ((Rf x.2 - Rf y.2) * Eh) ((Rf x.2 - Rf y.2) * Eh) =
      trace (E * ((2 * (p : ℝ)) • QR - (Rf x.2)ᵀ * Rf y.2 - (Rf y.2)ᵀ * Rf x.2)) := by
    rw [frob_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Ehᵀ, Matrix.trace_mul_comm,
      Matrix.mul_assoc ((Rf x.2 - Rf y.2)ᵀ) ((Rf x.2 - Rf y.2) * Eh),
      Matrix.mul_assoc (Rf x.2 - Rf y.2) Eh Ehᵀ, hEh,
      ← Matrix.mul_assoc ((Rf x.2 - Rf y.2)ᵀ) (Rf x.2 - Rf y.2) E, Matrix.trace_mul_comm,
      Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub (Rf x.2)ᵀ, Matrix.mul_sub (Rf y.2)ᵀ, hRx, hRy]
    congr 2
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr_sym : trace (E * ((Rf y.2)ᵀ * Rf x.2)) = trace (E * ((Rf x.2)ᵀ * Rf y.2)) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hEsym, Matrix.trace_mul_comm]
  rw [hnorm_sq, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, htr_sym,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [frob_eq_trace, hEsym, Matrix.mul_sub, Matrix.trace_sub, ovR, cg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  field_simp [hp.ne']
  ring

lemma frob_psd_ovR_sub_QR_nonpos {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.PosSemidef) (x y : IL × IR) :
    frob E (ovR Rf x y - QR) ≤ 0 := by
  rw [frob_psd_ovR_sub_QR_eq hS hE x y]
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hS.hp
  have hf_nn : 0 ≤ frob ((Rf x.2 - Rf y.2) * psdFactor hE) ((Rf x.2 - Rf y.2) * psdFactor hE) :=
    frob_self_nonneg _
  nlinarith [div_nonneg one_pos.le (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))]

/-- **`prop:deriv`** (derivatives of the nested free energy). On the shells, for `β, m > 0`,
`∂_tF(t,A) = (βmn/2) E⟨⟨Γ_L¹², Γ_R¹² − Q_R⟩_F⟩_{t,A}` for `t ∈ (0,1)`, `A ⪰ 0`, and
`D_AF(t,A)[E] = (βmn/2) E⟨⟨E, Γ_R¹² − Q_R⟩_F⟩_{t,A}` for symmetric `E` (two-sided at `A ≻ 0`; one-sided, for
`E ⪰ 0`, at every `A ⪰ 0`). -/
theorem prop_deriv {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    (∀ t ∈ Ioo (0 : ℝ) 1, ∀ A : Matrix (Fin k) (Fin k) ℝ, A.PosSemidef →
      HasDerivAt (fun s => Ft Lf Rf QR f β m s A)
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ A E : Matrix (Fin k) (Fin k) ℝ, A.PosDef → E.IsSymm →
      HasDerivAt (fun s : ℝ => Ft Lf Rf QR f β m t (A + s • E))
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR)) 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ A E : Matrix (Fin k) (Fin k) ℝ, A.PosSemidef → E.PosSemidef →
      HasDerivWithinAt (fun s : ℝ => Ft Lf Rf QR f β m t (A + s • E))
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR)) (Ici 0) 0) := by
  obtain ⟨hG_cd, hG1, hG2, hd2_eq⟩ := Fnest_shift_props f hβ hm
  set G : (IL × IR → ℝ) → ℝ := fun ζ => Fnest β m (ζ + f)
  have hpair_int : ∀ (C : Matrix (IL × IR) (IL × IR) ℝ) (hC : C.PosSemidef)
      (P : IL × IR → IL × IR → ℝ),
      (1 / 2) * ∑ x, ∑ y, P x y * ∫ ζ, d2 G ζ x y ∂gaussCov C =
        ∫ ζ, (1 / 2) * ∑ x, ∑ y, P x y * dw β m (ζ + f) x y ∂gaussCov C := fun C hC P => by
    have : IsProbabilityMeasure (gaussCov C) := by
      rw [gaussCov_eq_map_psdFactor hC]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hint_dw : ∀ x y, Integrable (fun ζ => dw β m (ζ + f) x y) (gaussCov C) := fun x y => by
      have hcont : Continuous (fun ζ => dw β m (ζ + f) x y) := by
        simp_rw [← hd2_eq]; exact d2_continuous hG_cd x y
      exact (integrable_const (|β| * (1 + |m|))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact abs_dw_le β m (ζ + f) x y)
    simp_rw [hd2_eq, integral_const_mul]
    congr 1
    rw [integral_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul (P x y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul (P x y)]
    exact Finset.sum_congr rfl fun y _ => (integral_const_mul (P x y) _).symm
  -- Helper: right derivative along any 1D affine PSD line C₀ + s • D
  have hright_line : ∀ (C₀ D : Matrix (IL × IR) (IL × IR) ℝ) (s₀ : ℝ), 0 < s₀ →
      (∀ s ∈ Icc (0 : ℝ) s₀, (C₀ + s • D).PosSemidef) →
      HasDerivWithinAt (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C₀ + s • D))
        (∫ ζ, (1 / 2) * ∑ x, ∑ y, D x y * dw β m (ζ + f) x y ∂gaussCov C₀) (Ici 0) 0 := by
    intro C₀ D s₀ hs₀ hpsd
    let Clin : (Fin 1 → ℝ) →ₗ[ℝ] Matrix (IL × IR) (IL × IR) ℝ :=
      { toFun := fun v => v 0 • D
        map_add' := fun u v => by simp [add_smul]
        map_smul' := fun r v => by simp [mul_smul] }
    have hK : Convex ℝ {v : Fin 1 → ℝ | v 0 ∈ Icc 0 s₀} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hu hv ⊢
      exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
    have hlem := (lem_interp G hG_cd ⟨1, hG1⟩ hG2 {v : Fin 1 → ℝ | v 0 ∈ Icc 0 s₀} hK C₀ Clin
      (fun v hv => hpsd (v 0) hv)).1
    have hd := hlem (fun _ => 0) ⟨le_rfl, hs₀.le⟩ (fun _ => 1)
      ⟨s₀, hs₀, fun s hs => by simpa using hs⟩
    dsimp only at hd
    have hC0 : C₀ + Clin (fun _ => 0) = C₀ := by simp [Clin]
    have hD : Clin (fun _ => 1) = D := by simp [Clin]
    have hfn : (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C₀ + Clin ((fun _ => 0) + s • fun _ => 1))) =
        fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C₀ + s • D) := funext fun s => by simp [Clin]
    rw [hfn, hC0, hD, hpair_int C₀ (by simpa using hpsd 0 ⟨le_rfl, hs₀.le⟩) D] at hd
    exact hd
  -- Shell identity for ovR
  have hovR_same : ∀ x y : IL × IR, x.2 = y.2 → ovR Rf x y = QR := fun x y hxy => by
    rw [ovR, cg, hxy, hS.hR y.2, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.2 hS.hp).ne', one_smul]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ∂_t F(t, A) for t ∈ (0, 1), A ⪰ 0
    intro t ht A hA
    let Dt : Matrix (IL × IR) (IL × IR) ℝ := Matrix.of fun x y => (n : ℝ) * frob (ovL Lf x y) (ovR Rf x y - QR)
    have hCt_shift : ∀ s : ℝ, CtA Lf Rf QR (t + s) A = CtA Lf Rf QR t A + s • Dt := fun s => by
      ext x y
      simp only [CtA, Dt, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, frob_sub_right]
      ring
    have hval : ∫ ζ, (1 / 2) * ∑ x, ∑ y, Dt x y * dw β m (ζ + f) x y ∂gaussCov (CtA Lf Rf QR t A) =
        β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR) := by
      rw [pairE, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      have hcol := collect_shell β m (ζ + f) (n : ℝ) 0 (fun x y => frob (ovL Lf x y) (ovR Rf x y - QR))
        (fun x y hxy => by rw [hovR_same x y hxy, sub_self, frob_eq_trace, Matrix.mul_zero, Matrix.trace_zero])
      simp only [sub_zero] at hcol
      change (1 / 2) * ∑ x, ∑ y, ((n : ℝ) * frob (ovL Lf x y) (ovR Rf x y - QR)) * dw β m (ζ + f) x y = _
      rw [hcol]; ring
    have hr0 := hright_line (CtA Lf Rf QR t A) Dt (1 - t) (sub_pos.2 ht.2) (fun s hs => by
      rw [← hCt_shift s]; exact CtA_posSemidef hS ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩ hA)
    have hl0 := hright_line (CtA Lf Rf QR t A) (-Dt) t ht.1 (fun s hs => by
      have hneg : CtA Lf Rf QR t A + s • (-Dt) = CtA Lf Rf QR (t - s) A := by
        rw [show t - s = t + (-s) by ring, hCt_shift (-s), neg_smul, smul_neg]
      rw [hneg]; exact CtA_posSemidef hS ⟨by linarith [hs.2], by linarith [ht.2, hs.1]⟩ hA)
    have hneg_val : ∫ ζ, (1 / 2) * ∑ x, ∑ y, (-Dt) x y * dw β m (ζ + f) x y ∂gaussCov (CtA Lf Rf QR t A) =
        -(β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR)) := by
      rw [← hval, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [hval] at hr0; rw [hneg_val] at hl0
    have hr : HasDerivWithinAt (fun s => Ft Lf Rf QR f β m s A)
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR)) (Ici t) t := by
      let g : ℝ → ℝ := fun s => s - t
      have hsub_t : HasDerivAt g 1 t := (hasDerivAt_id t).sub_const t
      have hr0' : HasDerivWithinAt (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (CtA Lf Rf QR t A + s • Dt))
          (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR))
          (Ici 0) (g t) := by simpa only [g, sub_self] using hr0
      have hcomp := hr0'.comp t hsub_t.hasDerivWithinAt
        (fun s hs => Set.mem_Ici.2 (sub_nonneg.2 (Set.mem_Ici.1 hs)))
      have hfn : (fun s => ∫ ζ, G ζ ∂gaussCov (CtA Lf Rf QR t A + (s - t) • Dt)) =
          fun s => Ft Lf Rf QR f β m s A := funext fun s => by
        rw [← hCt_shift (s - t), add_sub_cancel]; rfl
      simpa only [Function.comp_def, g, mul_one, hfn] using hcomp
    have hl : HasDerivWithinAt (fun s => Ft Lf Rf QR f β m (t - s) A)
        (-(β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR))) (Ici 0) 0 := by
      have hfn : (fun s => ∫ ζ, G ζ ∂gaussCov (CtA Lf Rf QR t A + s • (-Dt))) =
          fun s => Ft Lf Rf QR f β m (t - s) A := funext fun s => by
        rw [show CtA Lf Rf QR t A + s • (-Dt) = CtA Lf Rf QR (t - s) A by
          rw [show t - s = t + (-s) by ring, hCt_shift (-s), neg_smul, smul_neg]]; rfl
      rwa [hfn] at hl0
    exact hasDerivAt_of_right_left hr hl
  · -- Part 2: D_A F(t, A)[E] for A ≻ 0, E symmetric
    intro t ht A E hA hE
    let DE : Matrix (IL × IR) (IL × IR) ℝ := Matrix.of fun x y => (n : ℝ) * frob E (ovR Rf x y)
    have hCA_shift : ∀ s : ℝ, CtA Lf Rf QR t (A + s • E) = CtA Lf Rf QR t A + s • DE := fun s => by
      ext x y
      simp only [CtA, DE, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        frob_add_left, frob_smul_left]
      ring
    have hval : ∫ ζ, (1 / 2) * ∑ x, ∑ y, DE x y * dw β m (ζ + f) x y ∂gaussCov (CtA Lf Rf QR t A) =
        β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR) := by
      rw [pairE, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      have hcol := collect_shell β m (ζ + f) (n : ℝ) (-((n : ℝ) * frob E QR))
        (fun x y => frob E (ovR Rf x y - QR))
        (fun x y hxy => by rw [hovR_same x y hxy, sub_self, frob_eq_trace, Matrix.mul_zero, Matrix.trace_zero])
      have hDE_eq : ∀ x y, DE x y = (n : ℝ) * frob E (ovR Rf x y - QR) - (-((n : ℝ) * frob E QR)) := fun x y => by
        simp only [DE, Matrix.of_apply, frob_sub_right]; ring
      simp_rw [hDE_eq]
      rw [hcol]; ring
    obtain ⟨s₀, hs₀, hs_psd⟩ := posDef_add_smul_posSemidef hA hE
    have hr0 := hright_line (CtA Lf Rf QR t A) DE s₀ hs₀ (fun s hs => by
      rw [← hCA_shift s]; exact CtA_posSemidef hS ht (hs_psd s ⟨by linarith [hs.1], hs.2⟩))
    have hl0 := hright_line (CtA Lf Rf QR t A) (-DE) s₀ hs₀ (fun s hs => by
      have hneg : CtA Lf Rf QR t A + s • (-DE) = CtA Lf Rf QR t (A + (-s) • E) := by
        rw [hCA_shift (-s), neg_smul, smul_neg]
      rw [hneg]; exact CtA_posSemidef hS ht (hs_psd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    have hneg_val : ∫ ζ, (1 / 2) * ∑ x, ∑ y, (-DE) x y * dw β m (ζ + f) x y ∂gaussCov (CtA Lf Rf QR t A) =
        -(β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR)) := by
      rw [← hval, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [hval] at hr0; rw [hneg_val] at hl0
    have hr : HasDerivWithinAt (fun s : ℝ => Ft Lf Rf QR f β m t (A + s • E))
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR)) (Ici 0) 0 := by
      have hfn : (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (CtA Lf Rf QR t A + s • DE)) =
          fun s : ℝ => Ft Lf Rf QR f β m t (A + s • E) := funext fun s => by rw [← hCA_shift s]; rfl
      rwa [hfn] at hr0
    have hl : HasDerivWithinAt (fun s : ℝ => Ft Lf Rf QR f β m t (A + (0 - s) • E))
        (-(β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR))) (Ici 0) 0 := by
      have hfn : (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (CtA Lf Rf QR t A + s • (-DE))) =
          fun s : ℝ => Ft Lf Rf QR f β m t (A + (0 - s) • E) := funext fun s => by
        have hneg : CtA Lf Rf QR t A + s • (-DE) = CtA Lf Rf QR t (A + (0 - s) • E) := by
          rw [zero_sub, hCA_shift (-s), neg_smul, smul_neg]
        rw [hneg]; rfl
      rwa [hfn] at hl0
    exact hasDerivAt_of_right_left hr hl
  · -- Part 3: one-sided D_A F(t, A)[E] for A ⪰ 0, E ⪰ 0
    intro t ht A E hA hE
    let DE : Matrix (IL × IR) (IL × IR) ℝ := Matrix.of fun x y => (n : ℝ) * frob E (ovR Rf x y)
    have hCA_shift : ∀ s : ℝ, CtA Lf Rf QR t (A + s • E) = CtA Lf Rf QR t A + s • DE := fun s => by
      ext x y
      simp only [CtA, DE, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        frob_add_left, frob_smul_left]
      ring
    have hval : ∫ ζ, (1 / 2) * ∑ x, ∑ y, DE x y * dw β m (ζ + f) x y ∂gaussCov (CtA Lf Rf QR t A) =
        β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR) := by
      rw [pairE, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      have hcol := collect_shell β m (ζ + f) (n : ℝ) (-((n : ℝ) * frob E QR))
        (fun x y => frob E (ovR Rf x y - QR))
        (fun x y hxy => by rw [hovR_same x y hxy, sub_self, frob_eq_trace, Matrix.mul_zero, Matrix.trace_zero])
      have hDE_eq : ∀ x y, DE x y = (n : ℝ) * frob E (ovR Rf x y - QR) - (-((n : ℝ) * frob E QR)) := fun x y => by
        simp only [DE, Matrix.of_apply, frob_sub_right]; ring
      simp_rw [hDE_eq]
      rw [hcol]; ring
    have hr0 := hright_line (CtA Lf Rf QR t A) DE 1 one_pos (fun s hs => by
      rw [← hCA_shift s]; exact CtA_posSemidef hS ht (hA.add (hE.smul hs.1)))
    rw [hval] at hr0
    have hfn : (fun s => ∫ ζ, G ζ ∂gaussCov (CtA Lf Rf QR t A + s • DE)) =
        fun s => Ft Lf Rf QR f β m t (A + s • E) := funext fun s => by rw [← hCA_shift s]; rfl
    rwa [hfn] at hr0

lemma integrable_norm_gaussV {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Integrable (fun g : ι → ℝ => ‖g‖) (gaussV (E := ι) 1) := by
  have hcoord : ∀ x : ι, Integrable (fun g : ι → ℝ => |g x|) (gaussV (E := ι) 1) := fun x => by
    have hmp : MeasurePreserving (Function.eval x) (gaussV (E := ι) 1) (ProbabilityTheory.gaussianReal 0 1) :=
      MeasureTheory.measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) x
    have hid : Integrable (fun t : ℝ => |t|) (ProbabilityTheory.gaussianReal 0 1) :=
      ((ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable one_le_two).abs
    exact hmp.integrable_comp_of_integrable hid
  have hsum : Integrable (fun g : ι → ℝ => ∑ x : ι, |g x|) (gaussV (E := ι) 1) :=
    integrable_finsetSum Finset.univ fun x _ => hcoord x
  refine hsum.mono' continuous_norm.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g)]
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  intro x
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun y : ι => |g y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

lemma integrable_Vmm_gaussCov (f : IL × IR → ℝ) {C : Matrix (IL × IR) (IL × IR) ℝ} (hC : C.PosSemidef) :
    Integrable (fun ζ => Vmm (ζ + f)) (gaussCov C) := by
  have hVmm_cont : Continuous (fun ζ : IL × IR → ℝ => Vmm (ζ + f)) := by
    have hsup : ∀ R : IR, Continuous (fun ζ : IL × IR → ℝ =>
        Finset.univ.sup' Finset.univ_nonempty fun L : IL => (ζ + f) (L, R)) := fun R => by
      have h1 : ∀ s : Finset IL, (hs : s.Nonempty) →
          Continuous (fun ζ : IL × IR → ℝ => s.sup' hs fun L => (ζ + f) (L, R)) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
          simp only [Finset.sup'_singleton, Pi.add_apply]
          exact (continuous_apply (a, R)).add continuous_const
        | cons a s ha hs' ih =>
          simp_rw [Finset.sup'_cons hs', Pi.add_apply]
          exact ((continuous_apply (a, R)).add continuous_const).max ih
      exact h1 Finset.univ Finset.univ_nonempty
    have hinf : ∀ s : Finset IR, (hs : s.Nonempty) →
        Continuous (fun ζ : IL × IR → ℝ =>
          s.inf' hs fun R => Finset.univ.sup' Finset.univ_nonempty fun L : IL => (ζ + f) (L, R)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hsup a
      | cons a s ha hs' ih =>
        simp_rw [Finset.inf'_cons hs']
        exact (hsup a).min ih
    exact hinf Finset.univ Finset.univ_nonempty
  have hVmm_bd : ∀ ζ : IL × IR → ℝ, |Vmm (ζ + f)| ≤ (∑ x, |f x|) + Fintype.card (IL × IR) * ‖ζ‖ := fun ζ => by
    obtain ⟨R, _, hR⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun R : IR => Finset.univ.sup' Finset.univ_nonempty fun L : IL => (ζ + f) (L, R))
    obtain ⟨L, _, hL⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun L : IL => (ζ + f) (L, R))
    have heq : Vmm (ζ + f) = ζ (L, R) + f (L, R) := by rw [Vmm, hR, hL]; rfl
    rw [heq]
    have h1 : |ζ (L, R)| ≤ ‖ζ‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ζ (L, R)
    have h2 : |f (L, R)| ≤ ∑ x : IL × IR, |f x| :=
      Finset.single_le_sum (f := fun x : IL × IR => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (L, R))
    have hcard : (1 : ℝ) ≤ Fintype.card (IL × IR) := by exact_mod_cast Fintype.card_pos (α := IL × IR)
    have := norm_nonneg ζ
    calc |ζ (L, R) + f (L, R)| ≤ |ζ (L, R)| + |f (L, R)| := abs_add_le _ _
      _ ≤ ‖ζ‖ + ∑ x, |f x| := add_le_add h1 h2
      _ ≤ (∑ x, |f x|) + Fintype.card (IL × IR) * ‖ζ‖ := by nlinarith
  rw [gaussCov_eq_map_psdFactor hC]
  have hcont_mv : Continuous (fun g : IL × IR → ℝ => psdFactor hC *ᵥ g) := by
    refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  rw [integrable_map_measure hVmm_cont.aestronglyMeasurable hcont_mv.aemeasurable]
  set M := ∑ x, ∑ y, |psdFactor hC x y|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdom : Integrable (fun g : IL × IR → ℝ => (∑ x, |f x|) + Fintype.card (IL × IR) * (M * ‖g‖))
      (gaussV (E := IL × IR) 1) :=
    (integrable_const _).add ((integrable_norm_gaussV.const_mul M).const_mul _)
  refine hdom.mono' (hVmm_cont.comp hcont_mv).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs]
  have hmv_bd : ‖psdFactor hC *ᵥ g‖ ≤ M * ‖g‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM_nn (norm_nonneg g))]
    intro x
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ y, psdFactor hC x y * g y|
        ≤ ∑ y, |psdFactor hC x y| * |g y| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => by rw [abs_mul])
      _ ≤ ∑ y, |psdFactor hC x y| * ‖g‖ :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm g y) (abs_nonneg _)
      _ = (∑ y, |psdFactor hC x y|) * ‖g‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M * ‖g‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun x' : IL × IR => ∑ y : IL × IR, |psdFactor hC x' y|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
          (norm_nonneg g)
  calc |Vmm (psdFactor hC *ᵥ g + f)|
      ≤ (∑ x, |f x|) + Fintype.card (IL × IR) * ‖psdFactor hC *ᵥ g‖ := hVmm_bd _
    _ ≤ (∑ x, |f x|) + Fintype.card (IL × IR) * (M * ‖g‖) := by gcongr

private lemma cor_monotone_aux {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QR : Matrix (Fin k) (Fin k) ℝ}
    (hn : 0 < n) (hp : 0 < p) (hQR : QR.PosSemidef) (hR : ∀ R, OnShell (p : ℝ) QR (Rf R))
    (f : IL × IR → ℝ) {A A' : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (hAA' : (A' - A).PosSemidef) : EV0f Lf Rf QR f A' ≤ EV0f Lf Rf QR f A := by
  have hCtA0_psd : ∀ (B : Matrix (Fin k) (Fin k) ℝ), B.PosSemidef → (CtA Lf Rf QR 0 B).PosSemidef := fun B hB => by
    have h2 : (Matrix.of fun x y : IL × IR => (n : ℝ) * frob B (ovR Rf x y)).PosSemidef := by
      have heq := CtAB_term2_eq (IL := IL) (Rf := Rf) (n := n) hp (psdFactor_mul_transpose hB)
      rw [heq]
      exact (gram_mul_transpose_psd _).smul (by positivity : (0 : ℝ) ≤ (n : ℝ) / (p : ℝ))
    have h3 : (Matrix.of fun x y : IL × IR => (n : ℝ) * frob (ovL Lf x y) QR).PosSemidef := by
      have heq := CtAB_term3_eq (IR := IR) (Lf := Lf) hn (psdFactor_mul_transpose hQR)
      rw [heq]
      exact gram_mul_transpose_psd _
    have hsum : CtA Lf Rf QR 0 B =
        (Matrix.of fun x y : IL × IR => (n : ℝ) * frob B (ovR Rf x y)) +
        (Matrix.of fun x y : IL × IR => (n : ℝ) * frob (ovL Lf x y) QR) := by
      ext x y; simp only [CtA, Matrix.of_apply, Matrix.add_apply]; ring
    rw [hsum]
    exact h2.add h3
  have hfrob_np : ∀ {E : Matrix (Fin k) (Fin k) ℝ}, E.PosSemidef → ∀ x y : IL × IR,
      frob E (ovR Rf x y - QR) ≤ 0 := fun {E} hE x y => by
    have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
    set Eh := psdFactor hE
    have hEh : Eh * Ehᵀ = E := psdFactor_mul_transpose hE
    have hEsym : Eᵀ = E := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
    have hRx : (Rf x.2)ᵀ * Rf x.2 = (p : ℝ) • QR := hR x.2
    have hRy : (Rf y.2)ᵀ * Rf y.2 = (p : ℝ) • QR := hR y.2
    have hnorm_sq : frob ((Rf x.2 - Rf y.2) * Eh) ((Rf x.2 - Rf y.2) * Eh) =
        trace (E * ((2 * (p : ℝ)) • QR - (Rf x.2)ᵀ * Rf y.2 - (Rf y.2)ᵀ * Rf x.2)) := by
      rw [frob_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Ehᵀ, Matrix.trace_mul_comm,
        Matrix.mul_assoc ((Rf x.2 - Rf y.2)ᵀ) ((Rf x.2 - Rf y.2) * Eh),
        Matrix.mul_assoc (Rf x.2 - Rf y.2) Eh Ehᵀ, hEh,
        ← Matrix.mul_assoc ((Rf x.2 - Rf y.2)ᵀ) (Rf x.2 - Rf y.2) E, Matrix.trace_mul_comm,
        Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub (Rf x.2)ᵀ, Matrix.mul_sub (Rf y.2)ᵀ, hRx, hRy]
      congr 2
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have htr_sym : trace (E * ((Rf y.2)ᵀ * Rf x.2)) = trace (E * ((Rf x.2)ᵀ * Rf y.2)) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hEsym, Matrix.trace_mul_comm]
    have heq : frob E (ovR Rf x y - QR) =
        -(1 / (2 * (p : ℝ))) * frob ((Rf x.2 - Rf y.2) * Eh) ((Rf x.2 - Rf y.2) * Eh) := by
      rw [hnorm_sq, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, htr_sym,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [frob_eq_trace, hEsym, Matrix.mul_sub, Matrix.trace_sub, ovR, cg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      field_simp [hp'.ne']
      ring
    rw [heq]
    have hf_nn : 0 ≤ frob ((Rf x.2 - Rf y.2) * Eh) ((Rf x.2 - Rf y.2) * Eh) := frob_self_nonneg _
    nlinarith [div_nonneg one_pos.le (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))]
  set E := A' - A
  have hA_eq : A + (1 : ℝ) • E = A' := by simp [E]
  have hA' : A'.PosSemidef := by rw [← hA_eq]; exact hA.add (hAA'.smul zero_le_one)
  have hF_le : ∀ β > 0, Ft Lf Rf QR f β 1 0 A' ≤ Ft Lf Rf QR f β 1 0 A := by
    intro β hβ
    obtain ⟨hG_cd, hG1, hG2, hd2_eq⟩ := Fnest_shift_props f hβ one_pos
    have hsub := gaussCov_interp_sub (fun ζ => Fnest β 1 (ζ + f)) hG_cd ⟨1, hG1⟩ hG2
      (hCtA0_psd A hA) (hCtA0_psd A' hA')
    have hdiff : CtA Lf Rf QR 0 A' - CtA Lf Rf QR 0 A =
        Matrix.of fun x y : IL × IR => (n : ℝ) * frob E (ovR Rf x y) := by
      ext x y
      simp only [CtA, E, Matrix.sub_apply, Matrix.of_apply, frob_sub_left]
      ring
    have hconv : ∀ u : ℝ, u • CtA Lf Rf QR 0 A' + (1 - u) • CtA Lf Rf QR 0 A =
        CtA Lf Rf QR 0 (A + u • E) := fun u => by
      ext x y
      simp only [CtA, E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        frob_add_left, frob_smul_left, frob_sub_left]
      ring
    have hovR_same : ∀ x y : IL × IR, x.2 = y.2 → ovR Rf x y = QR := fun x y hxy => by
      rw [ovR, cg, hxy, hR y.2, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.2 hp).ne', one_smul]
    have hint_np : ∫ u in (0 : ℝ)..1, ∑ x, ∑ y, (CtA Lf Rf QR 0 A' - CtA Lf Rf QR 0 A) x y *
        ∫ ζ, d2 (fun ζ => Fnest β 1 (ζ + f)) ζ x y ∂gaussCov (u • CtA Lf Rf QR 0 A' + (1 - u) • CtA Lf Rf QR 0 A) ≤ 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonpos measurableSet_Ioc fun u hu => ?_
      rw [hdiff, hconv u]
      have hCu : (CtA Lf Rf QR 0 (A + u • E)).PosSemidef :=
        hCtA0_psd (A + u • E) (hA.add (hAA'.smul hu.1.le))
      have : IsProbabilityMeasure (gaussCov (CtA Lf Rf QR 0 (A + u • E))) := by
        rw [gaussCov_eq_map_psdFactor hCu]
        have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hCu *ᵥ g) := by
          refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
        exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hint_dw : ∀ x y, Integrable (fun ζ => dw β 1 (ζ + f) x y) (gaussCov (CtA Lf Rf QR 0 (A + u • E))) :=
        fun x y => by
          have hcont : Continuous (fun ζ => dw β 1 (ζ + f) x y) := by
            simp_rw [← hd2_eq]; exact d2_continuous hG_cd x y
          exact (integrable_const (|β| * (1 + |(1 : ℝ)|))).mono' hcont.aestronglyMeasurable
            (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact abs_dw_le β 1 (ζ + f) x y)
      simp_rw [hd2_eq]
      have heq_int : ∑ x, ∑ y, ((n : ℝ) * frob E (ovR Rf x y)) *
            ∫ ζ, dw β 1 (ζ + f) x y ∂gaussCov (CtA Lf Rf QR 0 (A + u • E)) =
          ∫ ζ, ∑ x, ∑ y, ((n : ℝ) * frob E (ovR Rf x y)) * dw β 1 (ζ + f) x y
            ∂gaussCov (CtA Lf Rf QR 0 (A + u • E)) := by
        rw [integral_finsetSum Finset.univ fun x _ =>
          integrable_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul _]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul _]
        exact Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).symm
      change ∑ x, ∑ y, ((n : ℝ) * frob E (ovR Rf x y)) *
        ∫ ζ, dw β 1 (ζ + f) x y ∂gaussCov (CtA Lf Rf QR 0 (A + u • E)) ≤ 0
      rw [heq_int]
      refine integral_nonpos fun ζ => ?_
      have hcol := collect_shell β 1 (ζ + f) (n : ℝ) (-((n : ℝ) * frob E QR))
        (fun x y => frob E (ovR Rf x y - QR))
        (fun x y hxy => by rw [hovR_same x y hxy, sub_self, frob_eq_trace, Matrix.mul_zero, Matrix.trace_zero])
      have hDE_eq : ∀ x y : IL × IR, (n : ℝ) * frob E (ovR Rf x y) =
          (n : ℝ) * frob E (ovR Rf x y - QR) - (-((n : ℝ) * frob E QR)) :=
        fun x y => by simp only [frob_sub_right]; ring
      have hsum_eq : ∑ x, ∑ y, ((n : ℝ) * frob E (ovR Rf x y)) * dw β 1 (ζ + f) x y =
          β * (n : ℝ) * 1 * avgPair β 1 (ζ + f) (fun x y => frob E (ovR Rf x y - QR)) := by
        simp_rw [hDE_eq]
        linarith [hcol]
      rw [hsum_eq]
      have hpair_np : avgPair β 1 (ζ + f) (fun x y => frob E (ovR Rf x y - QR)) ≤ 0 := by
        rw [avgPair]
        exact Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ =>
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (wt_nonneg β 1 (ζ + f) x) (wt_nonneg β 1 (ζ + f) y))
            (hfrob_np hAA' x y)
      change β * (n : ℝ) * 1 * avgPair β 1 (ζ + f) (fun x y => frob E (ovR Rf x y - QR)) ≤ 0
      nlinarith [mul_nonneg hβ.le (Nat.cast_nonneg n)]
    change (∫ ζ, Fnest β 1 (ζ + f) ∂gaussCov (CtA Lf Rf QR 0 A')) -
      (∫ ζ, Fnest β 1 (ζ + f) ∂gaussCov (CtA Lf Rf QR 0 A)) = _ at hsub
    change ∫ ζ, Fnest β 1 (ζ + f) ∂gaussCov (CtA Lf Rf QR 0 A') ≤
      ∫ ζ, Fnest β 1 (ζ + f) ∂gaussCov (CtA Lf Rf QR 0 A)
    linarith
  have hEV_bound : ∀ β > 0, EV0f Lf Rf QR f A' ≤ EV0f Lf Rf QR f A + (log (Fintype.card IL) + log (Fintype.card IR)) / β := by
    intro β hβ
    have hprob : ∀ (B : Matrix (Fin k) (Fin k) ℝ) (hB : B.PosSemidef),
        IsProbabilityMeasure (gaussCov (CtA Lf Rf QR 0 B)) := fun B hB => by
      have hC := hCtA0_psd B hB
      rw [gaussCov_eq_map_psdFactor hC]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hint_F : ∀ (B : Matrix (Fin k) (Fin k) ℝ) (hB : B.PosSemidef),
        Integrable (fun ζ => Fnest β 1 (ζ + f)) (gaussCov (CtA Lf Rf QR 0 B)) := fun B hB => by
      have : IsProbabilityMeasure (gaussCov (CtA Lf Rf QR 0 B)) := hprob B hB
      have hV := integrable_Vmm_gaussCov f (hCtA0_psd B hB)
      have hFc : Continuous (fun ζ : IL × IR → ℝ => Fnest β 1 (ζ + f)) :=
        (Fnest_shift_props f hβ one_pos).1.continuous
      have hdom : Integrable (fun ζ => |Vmm (ζ + f)| + (|log (Fintype.card IL) / β| + |log (Fintype.card IR) / (β * 1)|))
          (gaussCov (CtA Lf Rf QR 0 B)) := hV.abs.add (integrable_const _)
      refine hdom.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      have hb := Fnest_bounds (IL := IL) (IR := IR) hβ one_pos (ζ + f)
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hb.1; have h2 := hb.2
      have h3 := le_abs_self (Vmm (ζ + f)); have h4 := neg_le_abs (Vmm (ζ + f))
      have h5 := le_abs_self (log (Fintype.card IL) / β); have h6 := neg_le_abs (log (Fintype.card IL) / β)
      have h7 := le_abs_self (log (Fintype.card IR) / (β * 1)); have h8 := neg_le_abs (log (Fintype.card IR) / (β * 1))
      constructor <;> linarith
    have h1 : EV0f Lf Rf QR f A' - log (Fintype.card IR) / β ≤ Ft Lf Rf QR f β 1 0 A' := by
      have : IsProbabilityMeasure (gaussCov (CtA Lf Rf QR 0 A')) := hprob A' hA'
      have hV := integrable_Vmm_gaussCov f (hCtA0_psd A' hA')
      have hm : ∫ ζ, (Vmm (ζ + f) - log (Fintype.card IR) / β) ∂gaussCov (CtA Lf Rf QR 0 A') ≤
          ∫ ζ, Fnest β 1 (ζ + f) ∂gaussCov (CtA Lf Rf QR 0 A') :=
        integral_mono (hV.sub (integrable_const (log (Fintype.card IR) / β))) (hint_F A' hA')
          fun ζ => by
            have hb := (Fnest_bounds (IL := IL) (IR := IR) hβ one_pos (ζ + f)).1
            rwa [mul_one] at hb
      rw [integral_sub hV (integrable_const _), integral_const, probReal_univ, one_smul] at hm
      exact hm
    have h2 : Ft Lf Rf QR f β 1 0 A ≤ EV0f Lf Rf QR f A + log (Fintype.card IL) / β := by
      have : IsProbabilityMeasure (gaussCov (CtA Lf Rf QR 0 A)) := hprob A hA
      have hV := integrable_Vmm_gaussCov f (hCtA0_psd A hA)
      have hm : ∫ ζ, Fnest β 1 (ζ + f) ∂gaussCov (CtA Lf Rf QR 0 A) ≤
          ∫ ζ, (Vmm (ζ + f) + log (Fintype.card IL) / β) ∂gaussCov (CtA Lf Rf QR 0 A) :=
        integral_mono (hint_F A hA) (hV.add (integrable_const (log (Fintype.card IL) / β)))
          fun ζ => (Fnest_bounds (IL := IL) (IR := IR) hβ one_pos (ζ + f)).2
      rw [integral_add hV (integrable_const _), integral_const, probReal_univ, one_smul] at hm
      exact hm
    have h3 := hF_le β hβ
    have hadd : log (Fintype.card IL) / β + log (Fintype.card IR) / β =
        (log (Fintype.card IL) + log (Fintype.card IR)) / β := (add_div _ _ _).symm
    linarith
  have hlim : Tendsto (fun β : ℝ => EV0f Lf Rf QR f A + (log (Fintype.card IL) + log (Fintype.card IR)) / β)
      atTop (𝓝 (EV0f Lf Rf QR f A + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ; exact hEV_bound β hβ)

/-- **`cor:monotone`** (monotonicity in `A`), finite index sets: for `0 ⪯ A ⪯ A'`, `E V₀^{A'} ≤ E V₀^A`. -/
theorem cor_monotone {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {A A' : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (hAA' : (A' - A).PosSemidef) : EV0f Lf Rf QR f A' ≤ EV0f Lf Rf QR f A :=
  cor_monotone_aux hS.hn hS.hp hS.hQR.posSemidef hS.hR f hA hAA'

private lemma exists_finite_net {α : Type*} [PseudoMetricSpace α] (S : Set α) (hS : IsCompact S)
    (hne : S.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : ℕ) (_ : NeZero a) (N : Fin a → α),
      (∀ i, N i ∈ S) ∧ ∀ x ∈ S, ∃ i, dist x (N i) < δ := by
  obtain ⟨t, ht_sub, ht_cov⟩ := hS.elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ)
  have ht_ne : t.Nonempty := by
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.1 (ht_cov hx0)
    exact ⟨y, hy⟩
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have hcard : 0 < t.card := Finset.card_pos.2 ht_ne
  refine ⟨t.card, ⟨hcard.ne'⟩, fun i => (e i).1, fun i => ht_sub (e i).1 (e i).2, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht_cov hx)
  refine ⟨e.symm ⟨y, hy⟩, ?_⟩
  simpa [Equiv.apply_symm_apply] using Metric.mem_ball.1 hxy

lemma continuous_Vmm_of_continuous {α IL IR : Type*} [TopologicalSpace α]
    [Fintype IL] [Fintype IR] [Nonempty IL] [Nonempty IR]
    {F : α → IL × IR → ℝ} (hF : ∀ x, Continuous (fun a => F a x)) :
    Continuous (fun a => Vmm (F a)) := by
  have hsup : ∀ R : IR, Continuous (fun a => Finset.univ.sup' Finset.univ_nonempty fun L : IL => F a (L, R)) := fun R => by
    have h1 : ∀ s : Finset IL, (hs : s.Nonempty) → Continuous (fun a => s.sup' hs fun L => F a (L, R)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton L => simpa using hF (L, R)
      | cons L s _ hs' ih => simp_rw [Finset.sup'_cons hs']; exact (hF (L, R)).max ih
    exact h1 Finset.univ Finset.univ_nonempty
  have hinf : ∀ s : Finset IR, (hs : s.Nonempty) →
      Continuous (fun a => s.inf' hs fun R => Finset.univ.sup' Finset.univ_nonempty fun L : IL => F a (L, R)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton R => simpa using hsup R
    | cons R s _ hs' ih => simp_rw [Finset.inf'_cons hs']; exact (hsup R).min ih
  exact hinf Finset.univ Finset.univ_nonempty

set_option maxHeartbeats 800000 in
/-- **`cor:monotone`**, compact index sets on the shells and continuous `f`: `E V₀^{A'} ≤ E V₀^A` for
`0 ⪯ A ⪯ A'` (concrete model; `Â`, `Â'` factors of `A`, `A'`, `B̂` a factor of `Q_R`). -/
theorem cor_monotone_compact {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {QL QR Ah Ah' Bh : Matrix (Fin k) (Fin k) ℝ}
    (hBh : Bh * Bhᵀ = QR) (hA : (Ah * Ahᵀ).PosSemidef) (hAA' : (Ah' * Ah'ᵀ - Ah * Ahᵀ).PosSemidef)
    {SL : Set (Mat n k)} {SR : Set (Mat p k)} (hSL : IsCompact SL) (hSR : IsCompact SR) (hneL : SL.Nonempty)
    (hneR : SR.Nonempty) (hsubL : SL ⊆ shell n QL) (hsubR : SR ⊆ shell p QR) {f : Mat n k → Mat p k → ℝ}
    (hf : Continuous fun x : Mat n k × Mat p k => f x.1 x.2) :
    EVc Ah' Bh SL SR f 0 ≤ EVc Ah Bh SL SR f 0 := by
  have hQR_psd : QR.PosSemidef := by rw [← hBh]; exact gram_mul_transpose_psd Bh
  -- Helper: `EVc` on finite ranges equals `EV0f`
  have hEVc_eq_EV0f : ∀ {a b : ℕ} [NeZero a] [NeZero b] (NL : Fin a → Mat n k) (NR : Fin b → Mat p k)
      (At : Matrix (Fin k) (Fin k) ℝ),
      EVc At Bh (Set.range NL) (Set.range NR) f 0 =
        EV0f NL NR QR (fun x => f (NL x.1) (NR x.2)) (At * Atᵀ) := by
    intro a b _ _ NL NR At
    have hmm_eq : ∀ ω : Noise n p k → ℝ,
        mmSet (Set.range NL) (Set.range NR) (Hc At Bh f 0 ω) =
          Vmm (fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω + f (NL x.1) (NR x.2)) := fun ω => by
      have hHc0 : ∀ L R, Hc At Bh f 0 ω L R = PsiC At Bh L R ω + f L R := fun L R => by
        simp [Hc]
      have hsup : ∀ j : Fin b,
          sSup ((fun L => Hc At Bh f 0 ω L (NR j)) '' Set.range NL) =
            Finset.univ.sup' Finset.univ_nonempty fun i : Fin a =>
              PsiC At Bh (NL i) (NR j) ω + f (NL i) (NR j) := fun j => by
        apply le_antisymm
        · refine csSup_le ((Set.range_nonempty NL).image _) ?_
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          dsimp only; rw [hHc0]
          exact Finset.le_sup' (fun i : Fin a => PsiC At Bh (NL i) (NR j) ω + f (NL i) (NR j)) (Finset.mem_univ i)
        · refine Finset.sup'_le _ _ fun i _ => ?_
          rw [← hHc0]
          exact le_csSup (Set.Finite.bddAbove ((Set.finite_range NL).image _)) ⟨NL i, ⟨i, rfl⟩, rfl⟩
      rw [mmSet, Vmm]
      simp only [supSet]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun j _ => ?_
        rw [← hsup j]
        exact csInf_le (Set.Finite.bddBelow ((Set.finite_range NR).image _)) ⟨NR j, ⟨j, rfl⟩, rfl⟩
      · refine le_csInf ((Set.range_nonempty NR).image _) ?_
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        change _ ≤ sSup ((fun L => Hc At Bh f 0 ω L (NR j)) '' Set.range NL)
        rw [hsup j]
        exact Finset.inf'_le (fun j : Fin b => Finset.univ.sup' Finset.univ_nonempty fun i : Fin a =>
          PsiC At Bh (NL i) (NR j) ω + f (NL i) (NR j)) (Finset.mem_univ j)
    -- Identify the law of `ω ↦ (fun x => PsiC At Bh (NL x.1) (NR x.2) ω)` with `gaussCov (CtA NL NR QR 0 (At * Atᵀ))`
    obtain ⟨N, A_mat, B_mat, hGR, hlaw⟩ := gaussRep_concrete hn hp rfl hBh NL NR
    have hBBt : B_mat * B_matᵀ = CtA NL NR QR 0 (At * Atᵀ) := by
      ext x y
      have h1 := hGR.covPsi x y
      have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
      have hpr : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
      have h2 : frob (At * Atᵀ) (ovR NR x y) = (p : ℝ)⁻¹ * frob (At * Atᵀ) ((NR x.2)ᵀ * NR y.2) := by
        simp only [ovR, cg, frob_smul_right]
      have h3 : frob (ovL NL x y) QR = (n : ℝ)⁻¹ * frob QR ((NL x.1)ᵀ * NL y.1) := by
        rw [frob_comm]; simp only [ovL, cg, frob_smul_right]
      simp only [CtA, Matrix.of_apply, zero_mul, zero_add, sub_zero, one_mul]
      rw [h1, h2, h3]
      field_simp [hnr, hpr]
    have hlaw_psi : (gaussV (E := Noise n p k) 1).map (fun ω => fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω) =
        gaussCov (CtA NL NR QR 0 (At * Atᵀ)) := by
      have hmap_snd : (gaussV (E := Noise n p k) 1).map (fun ω => fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω) =
          (gaussV (E := Fin (N + 1)) 1).map (fun g => B_mat *ᵥ g) := by
        have hcont_Z : Measurable (fun ω : Noise n p k → ℝ =>
            ((fun x : Fin a × Fin b => Zc (NL x.1) (NR x.2) ω),
             (fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω))) := by
          refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun x => ?_)
          · simp only [Zc, trace_eq_linform]
            exact (Finset.measurable_sum _ fun e _ =>
              measurable_const.mul (measurable_pi_apply (Sum.inl e))).const_mul _
          · simp only [PsiC, PsiQ_eq]
            exact Finset.measurable_sum _ fun v _ => measurable_const.mul (measurable_pi_apply (Sum.inr v))
        have hcont_AB : Measurable (fun g : Fin (N + 1) → ℝ => (A_mat *ᵥ g, B_mat *ᵥ g)) := by
          refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun x => ?_)
          · simp only [Matrix.mulVec, dotProduct]
            exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
          · simp only [Matrix.mulVec, dotProduct]
            exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
        have hsnd := congrArg (Measure.map Prod.snd) hlaw.symm
        rw [Measure.map_map measurable_snd hcont_Z, Measure.map_map measurable_snd hcont_AB] at hsnd
        exact hsnd
      rw [hmap_snd]
      have hC_psd : (CtA NL NR QR 0 (At * Atᵀ)).PosSemidef := by
        rw [← hBBt]; exact gram_mul_transpose_psd B_mat
      exact gaussCov_eq_map_of_mul_transpose hC_psd B_mat hBBt
    have hV_cont : Continuous (fun ζ : Fin a × Fin b → ℝ => Vmm (ζ + fun x => f (NL x.1) (NR x.2))) :=
      (continuous_Vmm_of_continuous (F := fun H : Fin a × Fin b → ℝ => H) continuous_apply).comp
        (continuous_id.add continuous_const)
    have hpsi_meas : Measurable (fun ω : Noise n p k → ℝ => fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω) :=
      measurable_pi_iff.2 fun x => by
        simp only [PsiC, PsiQ_eq]
        exact Finset.measurable_sum _ fun v _ => measurable_const.mul (measurable_pi_apply (Sum.inr v))
    rw [EVc, EV0f, ← hlaw_psi, integral_map hpsi_meas.aemeasurable hV_cont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact hmm_eq ω
  -- Build finite `1/(m+1)`-nets of `SL` and `SR` (using the product metric on `Fin n → Fin k → ℝ`)
  have hSL_pi : IsCompact (SL : Set (Fin n → Fin k → ℝ)) := hSL
  have hSR_pi : IsCompact (SR : Set (Fin p → Fin k → ℝ)) := hSR
  choose aL haL NL_pi hNL_mem hNL_cov using fun m : ℕ =>
    exists_finite_net (α := Fin n → Fin k → ℝ) SL hSL_pi hneL (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
  choose aR haR NR_pi hNR_mem hNR_cov using fun m : ℕ =>
    exists_finite_net (α := Fin p → Fin k → ℝ) SR hSR_pi hneR (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
  let NL : ∀ m, Fin (aL m) → Mat n k := fun m i => NL_pi m i
  let NR : ∀ m, Fin (aR m) → Mat p k := fun m j => NR_pi m j
  -- Convergence `EVc At Bh (range (NL m)) (range (NR m)) f 0 → EVc At Bh SL SR f 0`
  have hEVc_tend : ∀ At : Matrix (Fin k) (Fin k) ℝ,
      Tendsto (fun m => EVc At Bh (Set.range (NL m)) (Set.range (NR m)) f 0) atTop
        (𝓝 (EVc At Bh SL SR f 0)) := by
    intro At
    -- Dominating bound for `|Hc At Bh f 0 ω L R|` on `SL × SR`
    have hcomp_prod : IsCompact (SL ×ˢ SR) := hSL.prod hSR
    obtain ⟨Mf, hMf⟩ : ∃ Mf ≥ 0, ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf := by
      obtain ⟨⟨L0, R0⟩, _, hmax⟩ := hcomp_prod.exists_isMaxOn (hneL.prod hneR) (hf.abs.continuousOn)
      exact ⟨|f L0 R0|, abs_nonneg _, fun L hL R hR => hmax (⟨hL, hR⟩ : (L, R) ∈ SL ×ˢ SR)⟩
    obtain ⟨Mp, hMp⟩ : ∃ Mp ≥ 0, ∀ L ∈ SL, ∀ R ∈ SR, ∀ ω : Noise n p k → ℝ,
        |PsiC At Bh L R ω| ≤ Mp * ‖ω‖ := by
      obtain ⟨BL0, hBL0⟩ := hSL_pi.isBounded.subset_closedBall (0 : Fin n → Fin k → ℝ)
      obtain ⟨BR0, hBR0⟩ := hSR_pi.isBounded.subset_closedBall (0 : Fin p → Fin k → ℝ)
      set BL := max BL0 0
      set BR := max BR0 0
      set MA : ℝ := ∑ i : Fin k, ∑ j : Fin k, |At i j|
      set MB : ℝ := ∑ i : Fin k, ∑ j : Fin k, |Bh i j|
      have hBL_nn : 0 ≤ BL := le_max_right _ _
      have hBR_nn : 0 ≤ BR := le_max_right _ _
      have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hMB_nn : 0 ≤ MB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hL_ent : ∀ L ∈ SL, ∀ i j, |L i j| ≤ BL := fun L hL i j => by
        let L_pi : Fin n → Fin k → ℝ := L
        have hmem : dist L_pi 0 ≤ BL0 := Metric.mem_closedBall.1 (hBL0 hL)
        rw [dist_zero_right] at hmem
        have h1 : |L_pi i j| ≤ ‖L_pi i‖ := norm_le_pi_norm (L_pi i) j
        have h2 : ‖L_pi i‖ ≤ ‖L_pi‖ := norm_le_pi_norm L_pi i
        exact le_trans (le_trans h1 h2) (le_trans hmem (le_max_left _ _))
      have hR_ent : ∀ R ∈ SR, ∀ i j, |R i j| ≤ BR := fun R hR i j => by
        let R_pi : Fin p → Fin k → ℝ := R
        have hmem : dist R_pi 0 ≤ BR0 := Metric.mem_closedBall.1 (hBR0 hR)
        rw [dist_zero_right] at hmem
        have h1 : |R_pi i j| ≤ ‖R_pi i‖ := norm_le_pi_norm (R_pi i) j
        have h2 : ‖R_pi i‖ ≤ ‖R_pi‖ := norm_le_pi_norm R_pi i
        exact le_trans (le_trans h1 h2) (le_trans hmem (le_max_left _ _))
      set C0 : ℝ := √((n : ℝ) / p) * BR * MA + BL * MB
      have hC0_nn : 0 ≤ C0 := by positivity
      refine ⟨(Fintype.card ((Fin p × Fin k) ⊕ (Fin n × Fin k)) : ℝ) * C0, by positivity, fun L hL R hR ω => ?_⟩
      rw [PsiC, PsiQ_eq]
      have hcoef : ∀ v : (Fin p × Fin k) ⊕ (Fin n × Fin k), |psiCoef (√((n : ℝ) / p)) At Bh L R v| ≤ C0 := fun v => by
        cases v with
        | inl e =>
          simp only [psiCoef, Matrix.mul_apply, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          have hsum : |∑ j : Fin k, R e.1 j * At j e.2| ≤ BR * MA := by
            calc |∑ j : Fin k, R e.1 j * At j e.2|
                ≤ ∑ j : Fin k, |R e.1 j * At j e.2| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin k, BR * |At j e.2| := Finset.sum_le_sum fun j _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hR_ent R hR e.1 j) (abs_nonneg _)
              _ = BR * ∑ j : Fin k, |At j e.2| := (Finset.mul_sum _ _ _).symm
              _ ≤ BR * MA := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
                  Finset.single_le_sum (fun c _ => abs_nonneg (At j c)) (Finset.mem_univ e.2)) hBR_nn
          have h1 : √((n : ℝ) / p) * |∑ j : Fin k, R e.1 j * At j e.2| ≤ √((n : ℝ) / p) * (BR * MA) :=
            mul_le_mul_of_nonneg_left hsum (sqrt_nonneg _)
          linarith [mul_nonneg hBL_nn hMB_nn]
        | inr e =>
          simp only [psiCoef, Matrix.mul_apply]
          have hsum : |∑ j : Fin k, L e.1 j * Bh j e.2| ≤ BL * MB := by
            calc |∑ j : Fin k, L e.1 j * Bh j e.2|
                ≤ ∑ j : Fin k, |L e.1 j * Bh j e.2| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin k, BL * |Bh j e.2| := Finset.sum_le_sum fun j _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hL_ent L hL e.1 j) (abs_nonneg _)
              _ = BL * ∑ j : Fin k, |Bh j e.2| := (Finset.mul_sum _ _ _).symm
              _ ≤ BL * MB := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
                  Finset.single_le_sum (fun c _ => abs_nonneg (Bh j c)) (Finset.mem_univ e.2)) hBL_nn
          have h1 : 0 ≤ √((n : ℝ) / p) * BR * MA := by positivity
          linarith
      calc |∑ v, psiCoef (√((n : ℝ) / p)) At Bh L R v * ω (Sum.inr v)|
          ≤ ∑ v, |psiCoef (√((n : ℝ) / p)) At Bh L R v * ω (Sum.inr v)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : (Fin p × Fin k) ⊕ (Fin n × Fin k), C0 * ‖ω‖ := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hcoef v) (norm_le_pi_norm ω (Sum.inr v)) (abs_nonneg _) hC0_nn
        _ = (Fintype.card ((Fin p × Fin k) ⊕ (Fin n × Fin k)) : ℝ) * C0 * ‖ω‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hH_le : ∀ ω L R, L ∈ SL → R ∈ SR → |Hc At Bh f 0 ω L R| ≤ Mf + Mp * ‖ω‖ := fun ω L R hL hR => by
      have h0 : Hc At Bh f 0 ω L R = PsiC At Bh L R ω + f L R := by simp [Hc]
      rw [h0]
      linarith [abs_add_le (PsiC At Bh L R ω) (f L R), hMf.2 L hL R hR, hMp.2 L hL R hR ω]
    have hdom_int : Integrable (fun ω : Noise n p k → ℝ => Mf + Mp * ‖ω‖) (gaussV 1) :=
      (integrable_const Mf).add (integrable_norm_gaussV.const_mul Mp)
    refine tendsto_integral_of_dominated_convergence (fun ω => Mf + Mp * ‖ω‖) ?_ hdom_int ?_ ?_
    · intro m
      have hcont : Continuous (fun ω : Noise n p k → ℝ =>
          mmSet (Set.range (NL m)) (Set.range (NR m)) (Hc At Bh f 0 ω)) := by
        have h1_psi : ∀ x : Fin (aL m) × Fin (aR m),
            Continuous (fun ω : Noise n p k → ℝ => PsiC At Bh (NL m x.1) (NR m x.2) ω) := fun x => by
          have hpsi : (fun ω : Noise n p k → ℝ => PsiC At Bh (NL m x.1) (NR m x.2) ω) =
              fun ω => ∑ v : (Fin p × Fin k) ⊕ (Fin n × Fin k),
                psiCoef (√((n : ℝ) / p)) At Bh (NL m x.1) (NR m x.2) v * ω (Sum.inr v) :=
            funext fun ω => by rw [PsiC, PsiQ_eq]
          rw [hpsi]
          exact continuous_finsetSum Finset.univ fun v _ => continuous_const.mul (continuous_apply (Sum.inr v))
        have h1 : Continuous (fun ω : Noise n p k → ℝ =>
            Vmm (fun x : Fin (aL m) × Fin (aR m) => PsiC At Bh (NL m x.1) (NR m x.2) ω + f (NL m x.1) (NR m x.2))) :=
          continuous_Vmm_of_continuous fun x => (h1_psi x).add continuous_const
        have heq : (fun ω : Noise n p k → ℝ => mmSet (Set.range (NL m)) (Set.range (NR m)) (Hc At Bh f 0 ω)) =
            fun ω => Vmm (fun x : Fin (aL m) × Fin (aR m) =>
              PsiC At Bh (NL m x.1) (NR m x.2) ω + f (NL m x.1) (NR m x.2)) := funext fun ω => by
          have hHc0 : ∀ L R, Hc At Bh f 0 ω L R = PsiC At Bh L R ω + f L R := fun L R => by simp [Hc]
          have hsup : ∀ j : Fin (aR m),
              sSup ((fun L => Hc At Bh f 0 ω L (NR m j)) '' Set.range (NL m)) =
                Finset.univ.sup' Finset.univ_nonempty fun i : Fin (aL m) =>
                  PsiC At Bh (NL m i) (NR m j) ω + f (NL m i) (NR m j) := fun j => by
            apply le_antisymm
            · refine csSup_le ((Set.range_nonempty (NL m)).image _) ?_
              rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
              dsimp only; rw [hHc0]
              exact Finset.le_sup' (fun i : Fin (aL m) => PsiC At Bh (NL m i) (NR m j) ω + f (NL m i) (NR m j))
                (Finset.mem_univ i)
            · refine Finset.sup'_le _ _ fun i _ => ?_
              rw [← hHc0]
              exact le_csSup (Set.Finite.bddAbove ((Set.finite_range (NL m)).image _)) ⟨NL m i, ⟨i, rfl⟩, rfl⟩
          rw [mmSet, Vmm]
          simp only [supSet]
          apply le_antisymm
          · refine Finset.le_inf' _ _ fun j _ => ?_
            rw [← hsup j]
            exact csInf_le (Set.Finite.bddBelow ((Set.finite_range (NR m)).image _)) ⟨NR m j, ⟨j, rfl⟩, rfl⟩
          · refine le_csInf ((Set.range_nonempty (NR m)).image _) ?_
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            change _ ≤ sSup ((fun L => Hc At Bh f 0 ω L (NR m j)) '' Set.range (NL m))
            rw [hsup j]
            exact Finset.inf'_le (fun j : Fin (aR m) => Finset.univ.sup' Finset.univ_nonempty fun i : Fin (aL m) =>
              PsiC At Bh (NL m i) (NR m j) ω + f (NL m i) (NR m j)) (Finset.mem_univ j)
        rw [heq]; exact h1
      exact hcont.aestronglyMeasurable
    · intro m
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_le]
      have hbd := fun i j => abs_le.1 (hH_le ω (NL m i) (NR m j) (hNL_mem m i) (hNR_mem m j))
      have hsup_lo : ∀ j, -(Mf + Mp * ‖ω‖) ≤ sSup ((fun L => Hc At Bh f 0 ω L (NR m j)) '' Set.range (NL m)) := fun j =>
        le_trans (hbd 0 j).1 (le_csSup (Set.Finite.bddAbove ((Set.finite_range (NL m)).image _))
          ⟨NL m 0, ⟨0, rfl⟩, rfl⟩)
      have hsup_hi : ∀ j, sSup ((fun L => Hc At Bh f 0 ω L (NR m j)) '' Set.range (NL m)) ≤ Mf + Mp * ‖ω‖ := fun j =>
        csSup_le ((Set.range_nonempty (NL m)).image _) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact (hbd i j).2)
      rw [mmSet]
      constructor
      · refine le_csInf ((Set.range_nonempty (NR m)).image _) ?_
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact hsup_lo j
      · exact le_trans (csInf_le (Set.Finite.bddBelow ((Set.finite_range (NR m)).image _))
          ⟨NR m 0, ⟨0, rfl⟩, rfl⟩) (hsup_hi 0)
    · filter_upwards with ω
      -- Uniform continuity of `(L, R) ↦ Hc At Bh f 0 ω L R` on `SL × SR`
      have hH_cont : Continuous (fun x : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) => Hc At Bh f 0 ω x.1 x.2) := by
        have h1 : Continuous (fun x : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) =>
            PsiC At Bh (Matrix.of x.1) (Matrix.of x.2) ω) := by
          have hpsi : (fun x : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) =>
              PsiC At Bh (Matrix.of x.1) (Matrix.of x.2) ω) =
              fun x => ∑ v : (Fin p × Fin k) ⊕ (Fin n × Fin k),
                psiCoef (√((n : ℝ) / p)) At Bh (Matrix.of x.1) (Matrix.of x.2) v * ω (Sum.inr v) :=
            funext fun x => by rw [PsiC, PsiQ_eq]
          rw [hpsi]
          refine continuous_finsetSum Finset.univ fun v _ => Continuous.mul ?_ continuous_const
          cases v with
          | inl e =>
            dsimp only
            simp_rw [Matrix.mul_apply, Matrix.of_apply]
            refine Continuous.mul continuous_const ?_
            refine continuous_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => Continuous.mul ?_ continuous_const
            exact (continuous_apply j).comp ((continuous_apply e.1).comp continuous_snd)
          | inr e =>
            dsimp only
            simp_rw [Matrix.mul_apply, Matrix.of_apply]
            refine continuous_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => Continuous.mul ?_ continuous_const
            exact (continuous_apply j).comp ((continuous_apply e.1).comp continuous_fst)
        have heq : (fun x : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) => Hc At Bh f 0 ω x.1 x.2) =
            fun x => PsiC At Bh (Matrix.of x.1) (Matrix.of x.2) ω + f x.1 x.2 :=
          funext fun x => by simp [Hc]; rfl
        rw [heq]; exact h1.add hf
      let SL_pi : Set (Fin n → Fin k → ℝ) := SL
      let SR_pi : Set (Fin p → Fin k → ℝ) := SR
      have hcomp_pi : IsCompact (SL_pi ×ˢ SR_pi) := hSL_pi.prod hSR_pi
      have huc := Metric.uniformContinuousOn_iff.1 (hcomp_pi.uniformContinuousOn_of_continuous hH_cont.continuousOn)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (by positivity)
      obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / δ)
      refine ⟨M0, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hstep : 1 / ((m : ℝ) + 1) < δ := by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have hm' : (M0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hlt : 1 / δ < (m : ℝ) + 1 := by linarith
        rwa [div_lt_iff₀ hδ, mul_comm] at hlt
      have hbd_S : ∀ R ∈ SR, BddAbove ((fun L => Hc At Bh f 0 ω L R) '' SL) := fun R hR =>
        ⟨Mf + Mp * ‖ω‖, by rintro _ ⟨L, hL, rfl⟩; exact (abs_le.1 (hH_le ω L R hL hR)).2⟩
      have hbd_inf_S : BddBelow ((fun R => sSup ((fun L => Hc At Bh f 0 ω L R) '' SL)) '' SR) := by
        refine ⟨-(Mf + Mp * ‖ω‖), ?_⟩
        rintro _ ⟨R, hR, rfl⟩
        obtain ⟨L0, hL0⟩ := hneL
        exact le_trans (abs_le.1 (hH_le ω L0 R hL0 hR)).1 (le_csSup (hbd_S R hR) ⟨L0, hL0, rfl⟩)
      have hbd_N : ∀ j, BddAbove ((fun L => Hc At Bh f 0 ω L (NR m j)) '' Set.range (NL m)) := fun j =>
        Set.Finite.bddAbove ((Set.finite_range (NL m)).image _)
      have hbd_inf_N : BddBelow ((fun R => sSup ((fun L => Hc At Bh f 0 ω L R) '' Set.range (NL m))) '' Set.range (NR m)) :=
        Set.Finite.bddBelow ((Set.finite_range (NR m)).image _)
      have hle1 : mmSet (Set.range (NL m)) (Set.range (NR m)) (Hc At Bh f 0 ω) ≤
          mmSet SL SR (Hc At Bh f 0 ω) + ε / 2 := by
        unfold mmSet supSet
        have hR_le : ∀ R ∈ SR, ∃ j, sSup ((fun L => Hc At Bh f 0 ω L (NR m j)) '' Set.range (NL m)) ≤
            sSup ((fun L => Hc At Bh f 0 ω L R) '' SL) + ε / 2 := fun R hR => by
          obtain ⟨j, hj⟩ := hNR_cov m R hR
          refine ⟨j, csSup_le ((Set.range_nonempty (NL m)).image _) ?_⟩
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          let p1 : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) := (NL_pi m i, NR_pi m j)
          let p2 : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) := (NL_pi m i, R)
          have hdist : dist p1 p2 < δ := by
            rw [Prod.dist_eq, dist_self, dist_comm]; exact max_lt hδ (lt_trans hj hstep)
          have hdiff := hδ_uc p1 ⟨hNL_mem m i, hNR_mem m j⟩ p2 ⟨hNL_mem m i, hR⟩ hdist
          rw [Real.dist_eq, abs_lt] at hdiff
          have hle_sup := le_csSup (hbd_S R hR) ⟨NL m i, hNL_mem m i, rfl⟩
          linarith
        have hinf_le : ∀ R ∈ SR,
            sInf ((fun R' => sSup ((fun L => Hc At Bh f 0 ω L R') '' Set.range (NL m))) '' Set.range (NR m)) ≤
              sSup ((fun L => Hc At Bh f 0 ω L R) '' SL) + ε / 2 := fun R hR => by
          obtain ⟨j, hj⟩ := hR_le R hR
          exact le_trans (csInf_le hbd_inf_N ⟨NR m j, ⟨j, rfl⟩, rfl⟩) hj
        have hsub_le : sInf ((fun R' => sSup ((fun L => Hc At Bh f 0 ω L R') '' Set.range (NL m))) '' Set.range (NR m)) - ε / 2 ≤
            sInf ((fun R => sSup ((fun L => Hc At Bh f 0 ω L R) '' SL)) '' SR) := by
          refine le_csInf (hneR.image _) ?_
          rintro _ ⟨R, hR, rfl⟩; linarith [hinf_le R hR]
        linarith
      have hle2 : mmSet SL SR (Hc At Bh f 0 ω) ≤
          mmSet (Set.range (NL m)) (Set.range (NR m)) (Hc At Bh f 0 ω) + ε / 2 := by
        unfold mmSet supSet
        have hsub_le : sInf ((fun R => sSup ((fun L => Hc At Bh f 0 ω L R) '' SL)) '' SR) - ε / 2 ≤
            sInf ((fun R' => sSup ((fun L => Hc At Bh f 0 ω L R') '' Set.range (NL m))) '' Set.range (NR m)) := by
          refine le_csInf ((Set.range_nonempty (NR m)).image _) ?_
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          have hsup_le : sSup ((fun L => Hc At Bh f 0 ω L (NR m j)) '' SL) ≤
              sSup ((fun L => Hc At Bh f 0 ω L (NR m j)) '' Set.range (NL m)) + ε / 2 := by
            refine csSup_le (hneL.image _) ?_
            rintro _ ⟨L, hL, rfl⟩
            obtain ⟨i, hi⟩ := hNL_cov m L hL
            let p1 : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) := (L, NR_pi m j)
            let p2 : (Fin n → Fin k → ℝ) × (Fin p → Fin k → ℝ) := (NL_pi m i, NR_pi m j)
            have hdist : dist p1 p2 < δ := by
              rw [Prod.dist_eq, dist_self]; exact max_lt (lt_trans hi hstep) hδ
            have hdiff := hδ_uc p1 ⟨hL, hNR_mem m j⟩ p2 ⟨hNL_mem m i, hNR_mem m j⟩ hdist
            rw [Real.dist_eq, abs_lt] at hdiff
            have hle_sup := le_csSup (hbd_N j) ⟨NL m i, ⟨i, rfl⟩, rfl⟩
            linarith
          have h1 := csInf_le hbd_inf_S ⟨NR m j, hNR_mem m j, rfl⟩
          linarith
        linarith
      rw [abs_lt]; constructor <;> linarith
  refine le_of_tendsto_of_tendsto (hEVc_tend Ah') (hEVc_tend Ah) (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [hEVc_eq_EV0f (NL m) (NR m) Ah', hEVc_eq_EV0f (NL m) (NR m) Ah]
  exact cor_monotone_aux hn hp hQR_psd (fun j => hsubR (hNR_mem m j)) _ hA hAA'

/-- A path `Λ` of `thm:path`: bounded, measurable, symmetric, with `A(t) = ∫_t^1 Λ ⪰ 0`. -/
structure PathLam (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ) : Prop where
  meas : Measurable Λ
  bdd : ∃ B, ∀ t a b, |Λ t a b| ≤ B
  symm : ∀ t, (Λ t).IsSymm
  psd : ∀ t ∈ Icc (0 : ℝ) 1, (Matrix.of fun a b => ∫ s in t..1, Λ s a b).PosSemidef

/-- `A(t) = ∫_t^1 Λ(s) ds`. -/
def Apath (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ) (t : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => ∫ s in t..1, Λ s a b

set_option maxHeartbeats 800000 in
/-- Exact free-energy path identity (`thm:path` before taking `β → ∞`):
`F(1, 0) − F(0, A(0)) = (βmn/2) ∫₀¹ E⟨⟨Γ_L¹² − Λ(t), Γ_R¹² − Q_R⟩_F⟩_{t,A(t)} dt`. -/
private lemma thm_path_F {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    Ft Lf Rf QR f β m 1 0 - Ft Lf Rf QR f β m 0 (Apath Λ 0) =
      β * m * n / 2 * (∫ t in (0 : ℝ)..1, pairE Lf Rf QR f β m t (Apath Λ t)
        fun x y => frob (ovL Lf x y - Λ t) (ovR Rf x y - QR)) := by
  obtain ⟨hG_cd, hG1, hG2, hd2_eq⟩ := Fnest_shift_props f hβ hm
  obtain ⟨B2, hB2⟩ := hG2
  have hB2_nn : 0 ≤ B2 := le_trans (ContinuousLinearMap.opNorm_nonneg _) (hB2 0)
  obtain ⟨BΛ, hBΛ⟩ := hΛ.bdd
  set B0 : ℝ := max BΛ 0
  have hB0_nn : 0 ≤ B0 := le_max_right _ _
  have hΛ_le : ∀ s a b, |Λ s a b| ≤ B0 := fun s a b => le_trans (hBΛ s a b) (le_max_left _ _)
  have hΛ_meas : ∀ a b, Measurable (fun s => Λ s a b) := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hΛ.meas)
  have hΛ_int : ∀ a b (u v : ℝ), IntervalIntegrable (fun s => Λ s a b) volume u v := fun a b u v =>
    (intervalIntegrable_const (c := B0)).mono_fun' (hΛ_meas a b).aestronglyMeasurable
      (Eventually.of_forall fun s => by dsimp only; rw [Real.norm_eq_abs]; exact hΛ_le s a b)
  have hApath_sub : ∀ u v a b, Apath Λ v a b - Apath Λ u a b = - ∫ s in u..v, Λ s a b := fun u v a b => by
    simp only [Apath, Matrix.of_apply]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hΛ_int a b u v) (hΛ_int a b v 1)
    linarith
  have hApath_one : Apath Λ 1 = 0 := by
    ext a b; simp [Apath]
  have hApath_cont : Continuous (Apath Λ) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε / (B0 + 1), div_pos hε (by linarith), fun s hs => ?_⟩
    rw [Real.dist_eq, hApath_sub t s a b, abs_neg]
    have hle : |∫ r in t..s, Λ r a b| ≤ B0 * |s - t| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (C := B0)
        fun r _ => by rw [Real.norm_eq_abs]; exact hΛ_le r a b
    rw [Real.dist_eq] at hs
    have hlt : B0 * |s - t| < (B0 + 1) * (ε / (B0 + 1)) := by nlinarith [abs_nonneg (s - t), hB0_nn, hs]
    have heq : (B0 + 1) * (ε / (B0 + 1)) = ε := mul_div_cancel₀ ε (by linarith)
    linarith
  set G : (IL × IR → ℝ) → ℝ := fun ζ => Fnest β m (ζ + f)
  set C : ℝ → Matrix (IL × IR) (IL × IR) ℝ := fun t => CtA Lf Rf QR t (Apath Λ t)
  have hC_cont : Continuous C := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    simp only [C, CtA, Matrix.of_apply, frob]
    have hA_ent : ∀ a b, Continuous (fun t => Apath Λ t a b) := fun a b =>
      (continuous_apply b).comp ((continuous_apply a).comp hApath_cont)
    fun_prop
  have hC_psd : ∀ t ∈ Icc (0 : ℝ) 1, (C t).PosSemidef := fun t ht =>
    CtA_posSemidef hS ht (hΛ.psd t ht)
  set dotC : ℝ → IL × IR → IL × IR → ℝ := fun s x y =>
    (n : ℝ) * (frob (ovL Lf x y) (ovR Rf x y - QR) - frob (Λ s) (ovR Rf x y))
  have hdotC_meas : ∀ x y, Measurable (fun s => dotC s x y) := fun x y => by
    have h1 : Measurable (fun s => frob (Λ s) (ovR Rf x y)) := by
      simp only [frob]
      exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        (hΛ_meas a b).mul_const _
    exact (measurable_const.sub h1).const_mul _
  have hdotC_bdd : ∃ BD ≥ 0, ∀ s x y, |dotC s x y| ≤ BD := by
    set Mf : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : (IL × IR) × (IL × IR) =>
      |frob (ovL Lf p.1 p.2) (ovR Rf p.1 p.2 - QR)|
    set Mr : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : (IL × IR) × (IL × IR) =>
      ∑ a : Fin k, ∑ b : Fin k, |ovR Rf p.1 p.2 a b|
    refine ⟨(n : ℝ) * (Mf + B0 * Mr), mul_nonneg (Nat.cast_nonneg n) (add_nonneg
      (le_trans (abs_nonneg _) (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) =>
        |frob (ovL Lf p.1 p.2) (ovR Rf p.1 p.2 - QR)|) (Finset.mem_univ ((Classical.arbitrary _, Classical.arbitrary _)))))
      (mul_nonneg hB0_nn (le_trans (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
        (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) =>
          ∑ a : Fin k, ∑ b : Fin k, |ovR Rf p.1 p.2 a b|)
          (Finset.mem_univ ((Classical.arbitrary _, Classical.arbitrary _))))))), fun s x y => ?_⟩
    simp only [dotC, abs_mul, Nat.abs_cast]
    gcongr
    have h1 : |frob (ovL Lf x y) (ovR Rf x y - QR)| ≤ Mf :=
      Finset.le_sup' (fun p : (IL × IR) × (IL × IR) =>
        |frob (ovL Lf p.1 p.2) (ovR Rf p.1 p.2 - QR)|) (Finset.mem_univ (x, y))
    have h2 : |frob (Λ s) (ovR Rf x y)| ≤ B0 * Mr := by
      calc |frob (Λ s) (ovR Rf x y)|
          ≤ ∑ a : Fin k, |∑ b : Fin k, Λ s a b * ovR Rf x y a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin k, ∑ b : Fin k, |Λ s a b * ovR Rf x y a b| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin k, ∑ b : Fin k, B0 * |ovR Rf x y a b| :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [abs_mul]; gcongr; exact hΛ_le s a b
        _ = B0 * ∑ a : Fin k, ∑ b : Fin k, |ovR Rf x y a b| := by
            simp_rw [← Finset.mul_sum]
        _ ≤ B0 * Mr := mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) =>
              ∑ a : Fin k, ∑ b : Fin k, |ovR Rf p.1 p.2 a b|) (Finset.mem_univ (x, y))) hB0_nn
    exact le_trans (abs_sub _ _) (add_le_add h1 h2)
  obtain ⟨BD, hBD_nn, hBD⟩ := hdotC_bdd
  have hdotC_int : ∀ x y (u v : ℝ), IntervalIntegrable (fun s => dotC s x y) volume u v := fun x y u v =>
    (intervalIntegrable_const (c := BD)).mono_fun' (hdotC_meas x y).aestronglyMeasurable
      (Eventually.of_forall fun s => by dsimp only; rw [Real.norm_eq_abs]; exact hBD s x y)
  have hC_sub_eq : ∀ u v x y, (C v - C u) x y = ∫ s in u..v, dotC s x y := fun u v x y => by
    have h1 : (C v - C u) x y =
        (n : ℝ) * ((v - u) * frob (ovL Lf x y) (ovR Rf x y - QR) +
          frob (Apath Λ v - Apath Λ u) (ovR Rf x y)) := by
      simp only [C, CtA, Matrix.sub_apply, Matrix.of_apply, frob_sub_left, frob_sub_right]
      ring
    rw [h1]
    have h2 : frob (Apath Λ v - Apath Λ u) (ovR Rf x y) = - ∫ s in u..v, frob (Λ s) (ovR Rf x y) := by
      simp only [frob, Matrix.sub_apply, hApath_sub u v]
      have hsum_int : ∀ a : Fin k,
          ∑ b : Fin k, (- ∫ s in u..v, Λ s a b) * ovR Rf x y a b =
            - ∫ s in u..v, ∑ b : Fin k, Λ s a b * ovR Rf x y a b := fun a => by
        rw [intervalIntegral.integral_finsetSum fun b _ => (hΛ_int a b u v).mul_const _,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [intervalIntegral.integral_mul_const]; ring
      simp_rw [hsum_int]
      have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin k)),
          IntervalIntegrable (fun s => ∑ b : Fin k, Λ s a b * ovR Rf x y a b) volume u v := fun a _ =>
        ⟨integrable_finsetSum Finset.univ fun b _ => ((hΛ_int a b u v).mul_const _).1,
         integrable_finsetSum Finset.univ fun b _ => ((hΛ_int a b u v).mul_const _).2⟩
      rw [Finset.sum_neg_distrib, ← intervalIntegral.integral_finsetSum hint_a]
    have h3 : (v - u) * frob (ovL Lf x y) (ovR Rf x y - QR) =
        ∫ _ in u..v, frob (ovL Lf x y) (ovR Rf x y - QR) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hfrob_int : IntervalIntegrable (fun s => frob (Λ s) (ovR Rf x y)) volume u v := by
      simp only [frob]
      exact ⟨integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => ((hΛ_int a b u v).mul_const _).1,
        integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun b _ => ((hΛ_int a b u v).mul_const _).2⟩
    rw [h2, h3, ← sub_eq_add_neg, ← intervalIntegral.integral_sub intervalIntegrable_const hfrob_int,
      ← intervalIntegral.integral_const_mul]
  -- Continuity and boundedness of `D ↦ ∫ ζ, d2 G ζ x y ∂gaussCov D` on PSD matrices
  set d2E : Matrix (IL × IR) (IL × IR) ℝ → IL × IR → IL × IR → ℝ :=
    fun D x y => ∫ ζ, d2 G ζ x y ∂gaussCov D
  have hd2E_cont : ∀ x y, ContinuousOn (fun D => d2E D x y) {D | D.PosSemidef} := fun x y =>
    continuousOn_integral_gaussCov (d2_continuous hG_cd x y) (fun ζ => d2_abs_le hB2 x y ζ)
  have hd2E_le : ∀ D, D.PosSemidef → ∀ x y, |d2E D x y| ≤ B2 := fun D hD x y => by
    have : IsProbabilityMeasure (gaussCov D) := by
      rw [gaussCov_eq_map_psdFactor hD]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hD *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    calc |d2E D x y|
        ≤ ∫ ζ, |d2 G ζ x y| ∂gaussCov D := abs_integral_le_integral_abs
      _ ≤ ∫ _ : IL × IR → ℝ, B2 ∂gaussCov D :=
          integral_mono ((integrable_const B2).mono' (d2_continuous hG_cd x y).abs.aestronglyMeasurable
              (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs, abs_abs]; exact d2_abs_le hB2 x y ζ))
            (integrable_const B2) (fun ζ => d2_abs_le hB2 x y ζ)
      _ = B2 := by rw [integral_const, probReal_univ, one_smul]
  -- Partition approximation for `N : ℕ` with `N + 1` equal intervals
  set tN : ℕ → ℕ → ℝ := fun N j => (j : ℝ) / ((N : ℝ) + 1)
  have htN_mem : ∀ N j, j ≤ N + 1 → tN N j ∈ Icc (0 : ℝ) 1 := fun N j hj => by
    refine ⟨div_nonneg (Nat.cast_nonneg j) (by positivity), (div_le_one (by positivity)).2 ?_⟩
    exact_mod_cast hj
  set IN : ℕ → ℕ → IL × IR → IL × IR → ℝ := fun N j x y =>
    ∫ u in (0 : ℝ)..1, d2E (u • C (tN N (j + 1)) + (1 - u) • C (tN N j)) x y
  have hIN_le : ∀ N j, j < N + 1 → ∀ x y, |IN N j x y| ≤ B2 := fun N j hj x y => by
    have hpsd_u : ∀ u ∈ uIcc (0 : ℝ) 1, (u • C (tN N (j + 1)) + (1 - u) • C (tN N j)).PosSemidef := fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact ((hC_psd _ (htN_mem N (j + 1) hj)).smul hu.1).add
        ((hC_psd _ (htN_mem N j (Nat.le_of_lt hj))).smul (sub_nonneg.2 hu.2))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B2)
      fun u hu => by
        rw [Real.norm_eq_abs]
        exact hd2E_le _ (hpsd_u u (Set.uIoc_subset_uIcc hu)) x y
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hle
  set jIdx : ℕ → ℝ → ℕ := fun N s => min N ⌊((N : ℝ) + 1) * s⌋₊
  set hN : ℕ → ℝ → ℝ := fun N s =>
    (1 / 2) * ∑ x : IL × IR, ∑ y : IL × IR, dotC s x y * IN N (jIdx N s) x y
  have hN_eq : ∀ N, Ft Lf Rf QR f β m 1 0 - Ft Lf Rf QR f β m 0 (Apath Λ 0) =
      ∫ s in (0 : ℝ)..1, hN N s := fun N => by
    have ht0 : tN N 0 = 0 := by simp [tN]
    have ht1 : tN N (N + 1) = 1 := by
      simp only [tN, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    have htele : Ft Lf Rf QR f β m 1 0 - Ft Lf Rf QR f β m 0 (Apath Λ 0) =
        ∑ j ∈ Finset.range (N + 1),
          (Ft Lf Rf QR f β m (tN N (j + 1)) (Apath Λ (tN N (j + 1))) -
           Ft Lf Rf QR f β m (tN N j) (Apath Λ (tN N j))) := by
      rw [Finset.sum_range_sub (fun j => Ft Lf Rf QR f β m (tN N j) (Apath Λ (tN N j))) (N + 1),
        ht1, ht0, hApath_one]
    rw [htele]
    have hpiece : ∀ j ∈ Finset.range (N + 1),
        Ft Lf Rf QR f β m (tN N (j + 1)) (Apath Λ (tN N (j + 1))) -
          Ft Lf Rf QR f β m (tN N j) (Apath Λ (tN N j)) =
        ∫ s in tN N j..tN N (j + 1), hN N s := fun j hj => by
      have hj' : j < N + 1 := Finset.mem_range.1 hj
      have hsub := gaussCov_interp_sub G hG_cd ⟨1, hG1⟩ ⟨B2, hB2⟩
        (hC_psd _ (htN_mem N j (Nat.le_of_lt hj'))) (hC_psd _ (htN_mem N (j + 1) hj'))
      have hint_u : ∀ x y, IntervalIntegrable
          (fun u : ℝ => d2E (u • C (tN N (j + 1)) + (1 - u) • C (tN N j)) x y) volume 0 1 := fun x y => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        refine (hd2E_cont x y).comp (by fun_prop : Continuous fun u : ℝ =>
            u • C (tN N (j + 1)) + (1 - u) • C (tN N j)).continuousOn fun u hu => ?_
        exact ((hC_psd _ (htN_mem N (j + 1) hj')).smul hu.1).add
          ((hC_psd _ (htN_mem N j (Nat.le_of_lt hj'))).smul (sub_nonneg.2 hu.2))
      have hswap : ∫ u in (0 : ℝ)..1, ∑ x : IL × IR, ∑ y : IL × IR,
            (C (tN N (j + 1)) - C (tN N j)) x y *
              d2E (u • C (tN N (j + 1)) + (1 - u) • C (tN N j)) x y =
          ∑ x : IL × IR, ∑ y : IL × IR, (C (tN N (j + 1)) - C (tN N j)) x y * IN N j x y := by
        have hint_x : ∀ x ∈ (Finset.univ : Finset (IL × IR)),
            IntervalIntegrable (fun u : ℝ => ∑ y : IL × IR, (C (tN N (j + 1)) - C (tN N j)) x y *
              d2E (u • C (tN N (j + 1)) + (1 - u) • C (tN N j)) x y) volume 0 1 := fun x _ =>
          ⟨integrable_finsetSum Finset.univ fun y _ => ((hint_u x y).const_mul _).1,
           integrable_finsetSum Finset.univ fun y _ => ((hint_u x y).const_mul _).2⟩
        rw [intervalIntegral.integral_finsetSum hint_x]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [intervalIntegral.integral_finsetSum fun y _ => (hint_u x y).const_mul _]
        exact Finset.sum_congr rfl fun y _ => intervalIntegral.integral_const_mul _ _
      change (∫ ζ, G ζ ∂gaussCov (C (tN N (j + 1)))) - (∫ ζ, G ζ ∂gaussCov (C (tN N j))) = _
      rw [hsub, hswap]
      have hpull : (1 / 2) * ∑ x : IL × IR, ∑ y : IL × IR,
            (C (tN N (j + 1)) - C (tN N j)) x y * IN N j x y =
          ∫ s in tN N j..tN N (j + 1),
            (1 / 2) * ∑ x : IL × IR, ∑ y : IL × IR, dotC s x y * IN N j x y := by
        have hint_dx : ∀ x ∈ (Finset.univ : Finset (IL × IR)),
            IntervalIntegrable (fun s => ∑ y : IL × IR, dotC s x y * IN N j x y)
              volume (tN N j) (tN N (j + 1)) := fun x _ =>
          ⟨integrable_finsetSum Finset.univ fun y _ => ((hdotC_int x y _ _).mul_const _).1,
           integrable_finsetSum Finset.univ fun y _ => ((hdotC_int x y _ _).mul_const _).2⟩
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_dx]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [intervalIntegral.integral_finsetSum fun y _ => (hdotC_int x y _ _).mul_const _]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [intervalIntegral.integral_mul_const, hC_sub_eq]
      rw [hpull]
      have hle_t : tN N j ≤ tN N (j + 1) := by
        simp only [tN]; gcongr; exact_mod_cast Nat.le_succ j
      rw [intervalIntegral.integral_of_le hle_t, intervalIntegral.integral_of_le hle_t]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne_end : ∀ᵐ s ∂volume, s ≠ tN N (j + 1) := by
        rw [ae_iff]; simp
      filter_upwards [hne_end] with s hs_ne hs_mem
      have hs_lt : s < tN N (j + 1) := lt_of_le_of_ne hs_mem.2 hs_ne
      have hfl : ⌊((N : ℝ) + 1) * s⌋₊ = j := by
        rw [Nat.floor_eq_iff (mul_nonneg (by positivity) (le_trans (htN_mem N j (Nat.le_of_lt hj')).1 hs_mem.1.le))]
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        constructor
        · have := (div_lt_iff₀ hpos).1 hs_mem.1; linarith
        · have := (lt_div_iff₀ hpos).1 hs_lt
          push_cast at this; linarith
      have hjIdx : jIdx N s = j := by
        simp only [jIdx, hfl]; omega
      simp only [hN, hjIdx]
    rw [Finset.sum_congr rfl hpiece]
    have hhN_int : ∀ j < N + 1, IntervalIntegrable (hN N) volume (tN N j) (tN N (j + 1)) := fun j hj => by
      have hle_t : tN N j ≤ tN N (j + 1) := by
        simp only [tN]; gcongr; exact_mod_cast Nat.le_succ j
      have hconst_int : IntervalIntegrable
          (fun s => (1 / 2) * ∑ x : IL × IR, ∑ y : IL × IR, dotC s x y * IN N j x y)
          volume (tN N j) (tN N (j + 1)) :=
        IntervalIntegrable.const_mul
          ⟨integrable_finsetSum Finset.univ fun x _ =>
              integrable_finsetSum Finset.univ fun y _ => ((hdotC_int x y _ _).mul_const _).1,
           integrable_finsetSum Finset.univ fun x _ =>
              integrable_finsetSum Finset.univ fun y _ => ((hdotC_int x y _ _).mul_const _).2⟩ _
      refine hconst_int.congr_ae ?_
      rw [Set.uIoc_of_le hle_t]
      have hne_end : ∀ᵐ s ∂volume, s ≠ tN N (j + 1) := by rw [ae_iff]; simp
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne_end] with s hs_ne hs_mem
      have hs_lt : s < tN N (j + 1) := lt_of_le_of_ne hs_mem.2 hs_ne
      have hfl : ⌊((N : ℝ) + 1) * s⌋₊ = j := by
        rw [Nat.floor_eq_iff (mul_nonneg (by positivity) (le_trans (htN_mem N j (Nat.le_of_lt hj)).1 hs_mem.1.le))]
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        constructor
        · have := (div_lt_iff₀ hpos).1 hs_mem.1; linarith
        · have := (lt_div_iff₀ hpos).1 hs_lt
          push_cast at this; linarith
      have hjIdx : jIdx N s = j := by simp only [jIdx, hfl]; omega
      simp only [hN, hjIdx]
    rw [intervalIntegral.sum_integral_adjacent_intervals hhN_int, ht0, ht1]
  -- Dominated convergence as `N → ∞`
  set hLim : ℝ → ℝ := fun s =>
    (1 / 2) * ∑ x : IL × IR, ∑ y : IL × IR, dotC s x y * d2E (C s) x y
  have hlim_tendsto : Tendsto (fun N => ∫ s in (0 : ℝ)..1, hN N s) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, hLim s)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    set Btot : ℝ := (1 / 2) * (Fintype.card (IL × IR) : ℝ) * (Fintype.card (IL × IR) : ℝ) * (BD * B2)
    refine tendsto_integral_of_dominated_convergence (fun _ => Btot) ?_ (integrable_const Btot) ?_ ?_
    · intro N
      have hj_meas : Measurable (jIdx N) :=
        measurable_const.min (Nat.measurable_floor.comp (measurable_id.const_mul _))
      have hterm : ∀ x y, Measurable (fun s => dotC s x y * IN N (jIdx N s) x y) := fun x y =>
        (hdotC_meas x y).mul ((measurable_of_countable (fun j => IN N j x y)).comp hj_meas)
      exact ((Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => hterm x y).const_mul _).aestronglyMeasurable
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs]
      have hj_lt : jIdx N s < N + 1 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
      calc |hN N s|
          = (1 / 2) * |∑ x : IL × IR, ∑ y : IL × IR, dotC s x y * IN N (jIdx N s) x y| := by
              simp only [hN, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ (1 / 2) * ∑ x : IL × IR, ∑ y : IL × IR, |dotC s x y * IN N (jIdx N s) x y| := by
              gcongr
              exact le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (1 / 2) * ∑ _ : IL × IR, ∑ _ : IL × IR, (BD * B2) := by
              gcongr with x _ y _
              rw [abs_mul]
              exact mul_le_mul (hBD s x y) (hIN_le N (jIdx N s) hj_lt x y) (abs_nonneg _) hBD_nn
        _ = Btot := by simp [Btot]; ring
    · have hne1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ≠ 1 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with s hs hs1
      have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have ht_tend : Tendsto (fun N => tN N (jIdx N s)) atTop (𝓝 s) ∧
          Tendsto (fun N => tN N (jIdx N s + 1)) atTop (𝓝 s) := by
        have hfl_le : ∀ N, jIdx N s = ⌊((N : ℝ) + 1) * s⌋₊ := fun N => by
          simp only [jIdx]
          have hlt : ((N : ℝ) + 1) * s < (N : ℝ) + 1 := by nlinarith [hs_oo.2]
          have hfl_lt : ⌊((N : ℝ) + 1) * s⌋₊ < N + 1 :=
            (Nat.floor_lt (mul_nonneg (by positivity) hs.1.le)).2 (by exact_mod_cast hlt)
          omega
        have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun N => tN N (jIdx N s)) atTop (𝓝 s) := by
          have h0 : Tendsto (fun N : ℕ => tN N (jIdx N s) - s) atTop (𝓝 0) :=
            squeeze_zero_norm' (a := fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1))
              (Eventually.of_forall fun N => by
                rw [Real.norm_eq_abs, hfl_le N]
                have hle1 : (⌊((N : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((N : ℝ) + 1) * s :=
                  Nat.floor_le (mul_nonneg (by positivity) hs.1.le)
                have hlt2 : ((N : ℝ) + 1) * s < (⌊((N : ℝ) + 1) * s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
                have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
                rw [abs_le]
                simp only [tN]
                constructor
                · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
                  have heq : (-(1 / ((N : ℝ) + 1)) + s) * ((N : ℝ) + 1) = ((N : ℝ) + 1) * s - 1 := by
                    field_simp [hpos.ne']; ring
                  linarith
                · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
                  have heq : (1 / ((N : ℝ) + 1) + s) * ((N : ℝ) + 1) = ((N : ℝ) + 1) * s + 1 := by
                    field_simp [hpos.ne']; ring
                  linarith)
              hinv
          exact tendsto_sub_nhds_zero_iff.1 h0
        have h2 : Tendsto (fun N => tN N (jIdx N s + 1)) atTop (𝓝 s) := by
          have heq : ∀ N, tN N (jIdx N s + 1) = tN N (jIdx N s) + 1 / ((N : ℝ) + 1) := fun N => by
            simp only [tN, Nat.cast_add, Nat.cast_one, add_div]
          simp_rw [heq]
          simpa using h1.add hinv
        exact ⟨h1, h2⟩
      have hIN_tend : ∀ x y, Tendsto (fun N => IN N (jIdx N s) x y) atTop (𝓝 (d2E (C s) x y)) := fun x y => by
        have hconst : d2E (C s) x y = ∫ _ in (0 : ℝ)..1, d2E (C s) x y := by
          simp [intervalIntegral.integral_const]
        rw [hconst]
        simp_rw [IN, intervalIntegral.integral_of_le zero_le_one]
        refine tendsto_integral_of_dominated_convergence (fun _ => B2) ?_ (integrable_const B2) ?_ ?_
        · intro N
          have hj_lt : jIdx N s < N + 1 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
          have hcont_u : ContinuousOn
              (fun u : ℝ => d2E (u • C (tN N (jIdx N s + 1)) + (1 - u) • C (tN N (jIdx N s))) x y)
              (Ioc 0 1) := by
            refine (hd2E_cont x y).comp (by fun_prop : Continuous fun u : ℝ =>
                u • C (tN N (jIdx N s + 1)) + (1 - u) • C (tN N (jIdx N s))).continuousOn fun u hu => ?_
            exact ((hC_psd _ (htN_mem N (jIdx N s + 1) hj_lt)).smul hu.1.le).add
              ((hC_psd _ (htN_mem N (jIdx N s) (Nat.le_of_lt hj_lt))).smul (sub_nonneg.2 hu.2))
          exact hcont_u.aestronglyMeasurable measurableSet_Ioc
        · intro N
          have hj_lt : jIdx N s < N + 1 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs]
          exact hd2E_le _ (((hC_psd _ (htN_mem N (jIdx N s + 1) hj_lt)).smul hu.1.le).add
            ((hC_psd _ (htN_mem N (jIdx N s) (Nat.le_of_lt hj_lt))).smul (sub_nonneg.2 hu.2))) x y
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hD_tend : Tendsto (fun N => u • C (tN N (jIdx N s + 1)) + (1 - u) • C (tN N (jIdx N s)))
              atTop (𝓝 (C s)) := by
            have h1 := (hC_cont.continuousAt.tendsto.comp ht_tend.2).const_smul u
            have h2 := (hC_cont.continuousAt.tendsto.comp ht_tend.1).const_smul (1 - u)
            have hadd := h1.add h2
            have heq : u • C s + (1 - u) • C s = C s := by
              rw [← add_smul]; norm_num
            rwa [heq] at hadd
          have hD_psd : ∀ N, (u • C (tN N (jIdx N s + 1)) + (1 - u) • C (tN N (jIdx N s))) ∈
              {D : Matrix (IL × IR) (IL × IR) ℝ | D.PosSemidef} := fun N => by
            have hj_lt : jIdx N s < N + 1 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
            exact ((hC_psd _ (htN_mem N (jIdx N s + 1) hj_lt)).smul hu.1.le).add
              ((hC_psd _ (htN_mem N (jIdx N s) (Nat.le_of_lt hj_lt))).smul (sub_nonneg.2 hu.2))
          exact (hd2E_cont x y (C s) (hC_psd s hs_cc)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD_tend (Eventually.of_forall hD_psd))
      exact (tendsto_finsetSum Finset.univ fun x _ =>
        tendsto_finsetSum Finset.univ fun y _ => (hIN_tend x y).const_mul (dotC s x y)).const_mul (1 / 2)
  have hconst_tend : Tendsto (fun N => ∫ s in (0 : ℝ)..1, hN N s) atTop
      (𝓝 (Ft Lf Rf QR f β m 1 0 - Ft Lf Rf QR f β m 0 (Apath Λ 0))) := by
    simp_rw [← hN_eq]; exact tendsto_const_nhds
  have hEq : Ft Lf Rf QR f β m 1 0 - Ft Lf Rf QR f β m 0 (Apath Λ 0) = ∫ s in (0 : ℝ)..1, hLim s :=
    tendsto_nhds_unique hconst_tend hlim_tendsto
  rw [hEq, ← intervalIntegral.integral_const_mul]
  -- Pointwise identification of `hLim s` via `collect_shell`
  have hovR_same : ∀ x y : IL × IR, x.2 = y.2 → ovR Rf x y = QR := fun x y hxy => by
    rw [ovR, cg, hxy, hS.hR y.2, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.2 hS.hp).ne', one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hCs : (C s).PosSemidef := hC_psd s ⟨hs.1.le, hs.2⟩
  have : IsProbabilityMeasure (gaussCov (C s)) := by
    rw [gaussCov_eq_map_psdFactor hCs]
    have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hCs *ᵥ g) := by
      refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hint_dw : ∀ x y, Integrable (fun ζ => dw β m (ζ + f) x y) (gaussCov (C s)) := fun x y => by
    have hcont : Continuous (fun ζ => dw β m (ζ + f) x y) := by
      simp_rw [← hd2_eq]; exact d2_continuous hG_cd x y
    exact (integrable_const (|β| * (1 + |m|))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact abs_dw_le β m (ζ + f) x y)
  have hlim_eq : hLim s = ∫ ζ, (1 / 2) * ∑ x, ∑ y, dotC s x y * dw β m (ζ + f) x y ∂gaussCov (C s) := by
    simp only [hLim, d2E, hd2_eq]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).symm
  rw [hlim_eq, pairE, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  have hcol := collect_shell β m (ζ + f) (n : ℝ) ((n : ℝ) * frob (Λ s) QR)
    (fun x y => frob (ovL Lf x y - Λ s) (ovR Rf x y - QR))
    (fun x y hxy => by rw [hovR_same x y hxy, sub_self, frob_eq_trace, Matrix.mul_zero, Matrix.trace_zero])
  have hdot_eq : ∀ x y : IL × IR, dotC s x y =
      (n : ℝ) * frob (ovL Lf x y - Λ s) (ovR Rf x y - QR) - (n : ℝ) * frob (Λ s) QR := fun x y => by
    simp only [dotC, frob_sub_left, frob_sub_right]; ring
  simp_rw [hdot_eq]
  linarith [hcol]

/-- **`thm:path`** (path identity). For every path `Λ`, all `β, m > 0` and every `k`,
`E V₁ − E V₀^{A(0)} = (βmn/2) ∫₀¹ E⟨⟨Γ_L¹² − Λ(t), Γ_R¹² − Q_R⟩_F⟩_{t,A(t)} dt + r`, `|r| ≤ ε_{β,m}`. -/
theorem thm_path {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    ∃ r, |r| ≤ epsBM IL IR β m ∧
      EV1f Lf Rf QR f - EV0f Lf Rf QR f (Apath Λ 0) =
        β * m * n / 2 * (∫ t in (0 : ℝ)..1, pairE Lf Rf QR f β m t (Apath Λ t)
          fun x y => frob (ovL Lf x y - Λ t) (ovR Rf x y - QR)) + r := by
  have hF := thm_path_F hS f hΛ hβ hm
  have hbounds : ∀ (t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ), t ∈ Icc (0 : ℝ) 1 → A.PosSemidef →
      (∫ ζ, Vmm (ζ + f) ∂gaussCov (CtA Lf Rf QR t A)) - log (Fintype.card IR) / (β * m) ≤
        Ft Lf Rf QR f β m t A ∧
      Ft Lf Rf QR f β m t A ≤
        (∫ ζ, Vmm (ζ + f) ∂gaussCov (CtA Lf Rf QR t A)) + log (Fintype.card IL) / β := by
    intro t A ht hA
    have hC := CtA_posSemidef hS ht hA
    have : IsProbabilityMeasure (gaussCov (CtA Lf Rf QR t A)) := by
      rw [gaussCov_eq_map_psdFactor hC]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hV := integrable_Vmm_gaussCov f hC
    have hFc : Continuous (fun ζ : IL × IR → ℝ => Fnest β m (ζ + f)) :=
      (Fnest_shift_props f hβ hm).1.continuous
    have hint_F : Integrable (fun ζ => Fnest β m (ζ + f)) (gaussCov (CtA Lf Rf QR t A)) := by
      have hdom : Integrable (fun ζ => |Vmm (ζ + f)| +
          (|log (Fintype.card IL) / β| + |log (Fintype.card IR) / (β * m)|))
          (gaussCov (CtA Lf Rf QR t A)) := hV.abs.add (integrable_const _)
      refine hdom.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      have hb := Fnest_bounds (IL := IL) (IR := IR) hβ hm (ζ + f)
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hb.1; have h2 := hb.2
      have h3 := le_abs_self (Vmm (ζ + f)); have h4 := neg_le_abs (Vmm (ζ + f))
      have h5 := le_abs_self (log (Fintype.card IL) / β); have h6 := neg_le_abs (log (Fintype.card IL) / β)
      have h7 := le_abs_self (log (Fintype.card IR) / (β * m)); have h8 := neg_le_abs (log (Fintype.card IR) / (β * m))
      constructor <;> linarith
    constructor
    · have hm1 : ∫ ζ, (Vmm (ζ + f) - log (Fintype.card IR) / (β * m)) ∂gaussCov (CtA Lf Rf QR t A) ≤
          ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (CtA Lf Rf QR t A) :=
        integral_mono (hV.sub (integrable_const _)) hint_F fun ζ => (Fnest_bounds hβ hm (ζ + f)).1
      rwa [integral_sub hV (integrable_const _), integral_const, probReal_univ, one_smul] at hm1
    · have hm2 : ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (CtA Lf Rf QR t A) ≤
          ∫ ζ, (Vmm (ζ + f) + log (Fintype.card IL) / β) ∂gaussCov (CtA Lf Rf QR t A) :=
        integral_mono hint_F (hV.add (integrable_const _)) fun ζ => (Fnest_bounds hβ hm (ζ + f)).2
      rwa [integral_add hV (integrable_const _), integral_const, probReal_univ, one_smul] at hm2
  have hb1 := hbounds 1 0 ⟨zero_le_one, le_rfl⟩ Matrix.PosSemidef.zero
  have hb0 := hbounds 0 (Apath Λ 0) ⟨le_rfl, zero_le_one⟩ (hΛ.psd 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨(EV1f Lf Rf QR f - EV0f Lf Rf QR f (Apath Λ 0)) -
      (Ft Lf Rf QR f β m 1 0 - Ft Lf Rf QR f β m 0 (Apath Λ 0)), ?_, by linarith⟩
  rw [abs_le, epsBM]
  change EV1f Lf Rf QR f - log (Fintype.card IR) / (β * m) ≤ Ft Lf Rf QR f β m 1 0 ∧
    Ft Lf Rf QR f β m 1 0 ≤ EV1f Lf Rf QR f + log (Fintype.card IL) / β at hb1
  change EV0f Lf Rf QR f (Apath Λ 0) - log (Fintype.card IR) / (β * m) ≤ Ft Lf Rf QR f β m 0 (Apath Λ 0) ∧
    Ft Lf Rf QR f β m 0 (Apath Λ 0) ≤ EV0f Lf Rf QR f (Apath Λ 0) + log (Fintype.card IL) / β at hb0
  constructor <;> linarith

/-! ### The scalar case (`k = 1`) -/

/-- The scalar `a` as a `1 × 1` matrix. -/
abbrev sc (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := a • 1

/-- **`def:c`**: `w(t,a) = (βmn/2) E⟨Q_R − Γ_R¹²⟩_{t,a}`. -/
def wta {n p : ℕ} (Lf : IL → Mat n 1) (Rf : IR → Mat p 1) (qR : ℝ) (f : IL × IR → ℝ) (β m t a : ℝ) : ℝ :=
  β * m * n / 2 * pairE Lf Rf (sc qR) f β m t (sc a) fun x y => qR - ovR Rf x y 0 0

/-- **`def:c`**: `c(t,a) = E⟨Γ_L¹²(Q_R − Γ_R¹²)⟩_{t,a} / E⟨Q_R − Γ_R¹²⟩_{t,a}`. -/
def cta {n p : ℕ} (Lf : IL → Mat n 1) (Rf : IR → Mat p 1) (qR : ℝ) (f : IL × IR → ℝ) (β m t a : ℝ) : ℝ :=
  pairE Lf Rf (sc qR) f β m t (sc a) (fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0)) /
    pairE Lf Rf (sc qR) f β m t (sc a) fun x y => qR - ovR Rf x y 0 0

/-- The setting of `sec:scalar`: `k = 1`, distinct outer points (`|I_R| ≥ 2`, `Rf` injective). -/
structure Scalar {n p : ℕ} (Lf : IL → Mat n 1) (Rf : IR → Mat p 1) (qL qR : ℝ) : Prop where
  shells : OnShells Lf Rf (sc qL) (sc qR)
  two : 2 ≤ Fintype.card IR
  inj : Function.Injective Rf

/-- **`def:c`**, well-definedness: `w(t,a) > 0` and `c(t,a) ∈ [−Q_L, Q_L]`, and the transport equation
`∂_aF = −w`, `∂_tF = −wc = c ∂_aF` (`eq:transport`), for `t ∈ (0,1)`, `a > 0`. -/
theorem def_c_wellposed {n p : ℕ} {Lf : IL → Mat n 1} {Rf : IR → Mat p 1} {qL qR : ℝ} (h : Scalar Lf Rf qL qR)
    (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (t a : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    0 < wta Lf Rf qR f β m t a ∧ cta Lf Rf qR f β m t a ∈ Icc (-qL) qL ∧
      HasDerivAt (fun b => Ft Lf Rf (sc qR) f β m t (sc b)) (-wta Lf Rf qR f β m t a) a ∧
      HasDerivAt (fun s => Ft Lf Rf (sc qR) f β m s (sc a))
        (-wta Lf Rf qR f β m t a * cta Lf Rf qR f β m t a) t := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.shells.hn
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.shells.hp
  have hsc_pd : ∀ r : ℝ, 0 < r → (sc r).PosDef := fun r hr => by
    refine Matrix.posDef_iff_dotProduct_mulVec.2
      ⟨by ext i j; simp [sc, Matrix.one_apply, eq_comm], fun v hv => ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
    simp only [star_trivial, sc, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_one]
    have hmul : v 0 * (r * v 0) = r * (v 0 * v 0) := by ring
    rw [hmul]
    exact mul_pos hr (mul_self_pos.2 hv0)
  have hC_psd : (CtA Lf Rf (sc qR) t (sc a)).PosSemidef :=
    CtA_posSemidef h.shells ⟨ht.1.le, ht.2.le⟩ (hsc_pd a ha).posSemidef
  have hqR_sub_eq : ∀ x y : IL × IR, qR - ovR Rf x y 0 0 =
      (1 / (2 * (p : ℝ))) * ∑ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 := fun x y => by
    have hRx : ∑ j : Fin p, Rf x.2 j 0 ^ 2 = (p : ℝ) * qR := by
      have := congrFun (congrFun (h.shells.hR x.2) 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, sc,
        Matrix.one_apply_eq, mul_one, pow_two] using this
    have hRy : ∑ j : Fin p, Rf y.2 j 0 ^ 2 = (p : ℝ) * qR := by
      have := congrFun (congrFun (h.shells.hR y.2) 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, sc,
        Matrix.one_apply_eq, mul_one, pow_two] using this
    have hRxy : ovR Rf x y 0 0 = (p : ℝ)⁻¹ * ∑ j : Fin p, Rf x.2 j 0 * Rf y.2 j 0 := by
      simp [ovR, cg, Matrix.mul_apply, Matrix.transpose_apply]
    have hsq : ∑ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 =
        (∑ j : Fin p, Rf x.2 j 0 ^ 2) + (∑ j : Fin p, Rf y.2 j 0 ^ 2) -
          2 * ∑ j : Fin p, Rf x.2 j 0 * Rf y.2 j 0 := by
      have hterm : ∑ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 =
          ∑ j : Fin p, (Rf x.2 j 0 ^ 2 + Rf y.2 j 0 ^ 2 - 2 * (Rf x.2 j 0 * Rf y.2 j 0)) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq, hRx, hRy, hRxy]
    field_simp [hp.ne']
    ring
  have hqR_nn : ∀ x y : IL × IR, 0 ≤ qR - ovR Rf x y 0 0 := fun x y => by
    rw [hqR_sub_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hovL_abs : ∀ x y : IL × IR, |ovL Lf x y 0 0| ≤ qL := fun x y => by
    have hLx : ∑ i : Fin n, Lf x.1 i 0 ^ 2 = (n : ℝ) * qL := by
      have := congrFun (congrFun (h.shells.hL x.1) 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, sc,
        Matrix.one_apply_eq, mul_one, pow_two] using this
    have hLy : ∑ i : Fin n, Lf y.1 i 0 ^ 2 = (n : ℝ) * qL := by
      have := congrFun (congrFun (h.shells.hL y.1) 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, sc,
        Matrix.one_apply_eq, mul_one, pow_two] using this
    have hLxy : ovL Lf x y 0 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0 := by
      simp [ovL, cg, Matrix.mul_apply, Matrix.transpose_apply]
    have hcs : |∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0| ≤ (n : ℝ) * qL := by
      have h1 : ∀ i : Fin n, |Lf x.1 i 0 * Lf y.1 i 0| ≤ (Lf x.1 i 0 ^ 2 + Lf y.1 i 0 ^ 2) / 2 := fun i => by
        rw [abs_mul]; have : 0 ≤ (|Lf x.1 i 0| - |Lf y.1 i 0|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (Lf x.1 i 0), sq_abs (Lf y.1 i 0)]
      have h2 : |∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0| ≤ ∑ i : Fin n, (Lf x.1 i 0 ^ 2 + Lf y.1 i 0 ^ 2) / 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 i)
      rw [← Finset.sum_div, Finset.sum_add_distrib, hLx, hLy] at h2
      linarith
    rw [hLxy, abs_mul, abs_of_pos (inv_pos.2 hn)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * qL) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hn.le)
      _ = qL := inv_mul_cancel_left₀ hn.ne' qL
  -- 1. Show pairE (qR - ovR) > 0
  have hpair_pos : 0 < pairE Lf Rf (sc qR) f β m t (sc a) fun x y => qR - ovR Rf x y 0 0 := by
    have h1lt : 1 < Fintype.card IR := by have := h.two; omega
    obtain ⟨R1, R2, hR12⟩ := Fintype.exists_pair_of_one_lt_card h1lt
    have hne : Rf R1 ≠ Rf R2 := fun heq => hR12 (h.inj heq)
    obtain ⟨L0⟩ := ‹Nonempty IL›
    have hpos_pair : 0 < qR - ovR Rf (L0, R1) (L0, R2) 0 0 := by
      rw [hqR_sub_eq]
      have hsum_pos : 0 < ∑ j : Fin p, (Rf R1 j 0 - Rf R2 j 0) ^ 2 := by
        have hex : ∃ j : Fin p, Rf R1 j 0 ≠ Rf R2 j 0 := by
          by_contra hall; push Not at hall
          exact hne (by ext j c; fin_cases c; exact hall j)
        obtain ⟨j0, hj0⟩ := hex
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.2 hj0)⟩
      exact mul_pos (by positivity) hsum_pos
    have hpt_pos : ∀ ζ : IL × IR → ℝ, 0 < avgPair β m (ζ + f) fun x y => qR - ovR Rf x y 0 0 := fun ζ => by
      rw [avgPair]
      have hterm : 0 < wt β m (ζ + f) (L0, R1) * wt β m (ζ + f) (L0, R2) * (qR - ovR Rf (L0, R1) (L0, R2) 0 0) :=
        mul_pos (mul_pos (mul_pos (pw_pos β m _ _) (om_pos β _ _ _)) (mul_pos (pw_pos β m _ _) (om_pos β _ _ _)))
          hpos_pair
      refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (wt_nonneg β m _ x) (wt_nonneg β m _ y)) (hqR_nn x y)) ?_
      refine ⟨(L0, R1), Finset.mem_univ _, ?_⟩
      exact Finset.sum_pos' (fun y _ =>
        mul_nonneg (mul_nonneg (wt_nonneg β m _ _) (wt_nonneg β m _ y)) (hqR_nn _ y))
        ⟨(L0, R2), Finset.mem_univ _, hterm⟩
    have havg_cont : Continuous (fun ζ : IL × IR → ℝ => avgPair β m (ζ + f) fun x y => qR - ovR Rf x y 0 0) := by
      have hwt_c : ∀ x, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
        (contDiff_wt β m x).continuous.comp (continuous_id.add continuous_const)
      refine continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ =>
        ((hwt_c x).mul (hwt_c y)).mul continuous_const
    have havg_bd : ∀ ζ, avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0) ≤
        ∑ x : IL × IR, ∑ y : IL × IR, (qR - ovR Rf x y 0 0) := fun ζ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_left (hqR_nn x y)
          ((mul_le_of_le_one_left (wt_nonneg β m _ y) (wt_le_one β m _ x)).trans (wt_le_one β m _ y))
    rw [pairE, gaussCov_eq_map_psdFactor hC_psd]
    have hcont_mv : Continuous (fun g : IL × IR → ℝ => psdFactor hC_psd *ᵥ g) := by
      refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
    rw [integral_map hcont_mv.aemeasurable havg_cont.aestronglyMeasurable]
    set Fg : (IL × IR → ℝ) → ℝ := fun g => avgPair β m (psdFactor hC_psd *ᵥ g + f) fun x y => qR - ovR Rf x y 0 0
    have hFg_pos : ∀ g, 0 < Fg g := fun g => hpt_pos _
    have hFg_int : Integrable Fg (gaussV (E := IL × IR) 1) := by
      refine Integrable.of_bound (havg_cont.comp hcont_mv).aestronglyMeasurable
        (∑ x : IL × IR, ∑ y : IL × IR, (qR - ovR Rf x y 0 0)) (Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hFg_pos g)]
      exact havg_bd _
    -- Since Fg is continuous and > 0 at 0, it is ≥ Fg 0 / 2 on a box [-δ, δ]^(IL×IR) of positive Gaussian measure!
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (havg_cont.comp hcont_mv).continuousAt (Fg 0 / 2)
      (half_pos (hFg_pos 0))
    set S : Set (IL × IR → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (-δ) δ
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hS_pos : 0 < (gaussV (E := IL × IR) 1).real S := by
      rw [Measure.real, gaussV, Measure.pi_pi]
      have h1d : 0 < (ProbabilityTheory.gaussianReal 0 1) (Set.Ioo (-δ) δ) := by
        rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
        have hpdf_pos : ∀ r, 0 < ProbabilityTheory.gaussianPDFReal 0 1 r := fun r =>
          ProbabilityTheory.gaussianPDFReal_pos 0 1 r one_ne_zero
        have hpdf : ∀ r, ProbabilityTheory.gaussianPDF 0 1 r =
            ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 r) := fun _ => rfl
        simp_rw [hpdf]
        rw [← ofReal_integral_eq_lintegral_ofReal (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
          (Eventually.of_forall fun r => (hpdf_pos r).le), ENNReal.ofReal_pos,
          setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun r => (hpdf_pos r).le)
            (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn,
          Function.support_eq_univ (fun r => (hpdf_pos r).ne'), Set.univ_inter, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.2 (by linarith)
      have hprod_pos : 0 < ∏ _x : IL × IR, (ProbabilityTheory.gaussianReal 0 1) (Set.Ioo (-δ) δ) :=
        pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => h1d.ne')
      have hprod_lt_top : (∏ _x : IL × IR, (ProbabilityTheory.gaussianReal 0 1) (Set.Ioo (-δ) δ)) ≠ ⊤ :=
        ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _
      exact ENNReal.toReal_pos hprod_pos.ne' hprod_lt_top
    have hS_lower : ∀ g ∈ S, Fg 0 / 2 ≤ Fg g := fun g hg => by
      have hdist : dist g 0 < δ := by
        rw [dist_zero_right, pi_norm_lt_iff hδ_pos]
        intro x; rw [Real.norm_eq_abs, abs_lt]; exact hg x (Set.mem_univ x)
      have hclose := hδ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      change -(Fg 0 / 2) < Fg g - Fg 0 ∧ Fg g - Fg 0 < Fg 0 / 2 at hclose
      linarith
    have hS_le : (Fg 0 / 2) * (gaussV (E := IL × IR) 1).real S ≤ ∫ g, Fg g ∂gaussV (E := IL × IR) 1 := by
      have hconst_int : IntegrableOn (fun _ : IL × IR → ℝ => Fg 0 / 2) S (gaussV (E := IL × IR) 1) :=
        integrableOn_const (hs := measure_ne_top _ _)
      have h1 : (Fg 0 / 2) * (gaussV (E := IL × IR) 1).real S = ∫ _ in S, (Fg 0 / 2) ∂gaussV (E := IL × IR) 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in S, (Fg 0 / 2) ∂gaussV (E := IL × IR) 1 ≤ ∫ g in S, Fg g ∂gaussV (E := IL × IR) 1 :=
        setIntegral_mono_on hconst_int hFg_int.integrableOn hS_meas hS_lower
      have h3 : ∫ g in S, Fg g ∂gaussV (E := IL × IR) 1 ≤ ∫ g, Fg g ∂gaussV (E := IL × IR) 1 :=
        setIntegral_le_integral hFg_int (Eventually.of_forall fun g => (hFg_pos g).le)
      linarith
    exact lt_of_lt_of_le (mul_pos (half_pos (hFg_pos 0)) hS_pos) hS_le
  have hw_pos : 0 < wta Lf Rf qR f β m t a := mul_pos (by positivity) hpair_pos
  -- 2. cta ∈ [-qL, qL]
  have hc_mem : cta Lf Rf qR f β m t a ∈ Icc (-qL) qL := by
    rw [cta, Set.mem_Icc, le_div_iff₀ hpair_pos, div_le_iff₀ hpair_pos]
    have hint_D : ∀ D : IL × IR → IL × IR → ℝ,
        Integrable (fun ζ => avgPair β m (ζ + f) D) (gaussCov (CtA Lf Rf (sc qR) t (sc a))) := fun D => by
      have : IsProbabilityMeasure (gaussCov (CtA Lf Rf (sc qR) t (sc a))) := by
        rw [gaussCov_eq_map_psdFactor hC_psd]
        have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC_psd *ᵥ g) := by
          refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
        exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hc : Continuous (fun ζ : IL × IR → ℝ => avgPair β m (ζ + f) D) := by
        have hwt_c : ∀ x, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
          (contDiff_wt β m x).continuous.comp (continuous_id.add continuous_const)
        exact continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ =>
          ((hwt_c x).mul (hwt_c y)).mul continuous_const
      refine Integrable.of_bound hc.aestronglyMeasurable (∑ x, ∑ y, |D x y|) (Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs, avgPair]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg β m _ x), abs_of_nonneg (wt_nonneg β m _ y)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (wt_nonneg β m _ y) (wt_le_one β m _ x)).trans (wt_le_one β m _ y))
    rw [pairE, pairE, ← integral_const_mul, ← integral_const_mul]
    constructor
    · refine integral_mono ((hint_D _).const_mul (-qL)) (hint_D _) fun ζ => ?_
      rw [avgPair, avgPair, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hlo : -qL ≤ ovL Lf x y 0 0 := (abs_le.1 (hovL_abs x y)).1
      have hnn : 0 ≤ wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0) :=
        mul_nonneg (mul_nonneg (wt_nonneg β m _ x) (wt_nonneg β m _ y)) (hqR_nn x y)
      nlinarith
    · refine integral_mono (hint_D _) ((hint_D _).const_mul qL) fun ζ => ?_
      rw [avgPair, avgPair, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hhi : ovL Lf x y 0 0 ≤ qL := (abs_le.1 (hovL_abs x y)).2
      have hnn : 0 ≤ wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0) :=
        mul_nonneg (mul_nonneg (wt_nonneg β m _ x) (wt_nonneg β m _ y)) (hqR_nn x y)
      nlinarith
  -- 3. ∂_a F = -w
  have hd_a : HasDerivAt (fun b => Ft Lf Rf (sc qR) f β m t (sc b)) (-wta Lf Rf qR f β m t a) a := by
    have hd0 := (prop_deriv h.shells f hβ hm).2.1 t ⟨ht.1.le, ht.2.le⟩ (sc a) (sc 1)
      (hsc_pd a ha) (by ext i j; simp [sc, Matrix.one_apply, eq_comm])
    let g : ℝ → ℝ := fun b => b - a
    have hsub_a : HasDerivAt g 1 a := (hasDerivAt_id a).sub_const a
    have hd0' : HasDerivAt (fun s : ℝ => Ft Lf Rf (sc qR) f β m t (sc a + s • sc 1))
        (β * m * n / 2 * pairE Lf Rf (sc qR) f β m t (sc a) fun x y => frob (sc 1) (ovR Rf x y - sc qR))
        (g a) := by simpa only [g, sub_self] using hd0
    have hcomp := hd0'.comp a hsub_a
    have hfn : (fun b : ℝ => Ft Lf Rf (sc qR) f β m t (sc a + (b - a) • sc 1)) =
        fun b => Ft Lf Rf (sc qR) f β m t (sc b) := funext fun b => by
      congr 1; ext i j; simp only [sc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; split_ifs <;> ring
    have hval : β * m * n / 2 * pairE Lf Rf (sc qR) f β m t (sc a) (fun x y => frob (sc 1) (ovR Rf x y - sc qR)) * 1 =
        -wta Lf Rf qR f β m t a := by
      rw [mul_one, wta, pairE, pairE, ← mul_neg, ← integral_neg]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      dsimp only
      rw [avgPair, avgPair, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfrob : frob (sc 1) (ovR Rf x y - sc qR) = -(qR - ovR Rf x y 0 0) := by
        simp [frob, sc]
      rw [hfrob]; ring
    simpa only [Function.comp_def, g, hfn, hval] using hcomp
  -- 4. ∂_t F = -w * c
  have hd_t : HasDerivAt (fun s => Ft Lf Rf (sc qR) f β m s (sc a))
      (-wta Lf Rf qR f β m t a * cta Lf Rf qR f β m t a) t := by
    have hd0 := (prop_deriv h.shells f hβ hm).1 t ht (sc a) (hsc_pd a ha).posSemidef
    have hval : β * m * n / 2 * pairE Lf Rf (sc qR) f β m t (sc a) (fun x y => frob (ovL Lf x y) (ovR Rf x y - sc qR)) =
        -wta Lf Rf qR f β m t a * cta Lf Rf qR f β m t a := by
      rw [wta, cta]
      have hcancel : -(β * m * n / 2 * pairE Lf Rf (sc qR) f β m t (sc a) fun x y => qR - ovR Rf x y 0 0) *
          (pairE Lf Rf (sc qR) f β m t (sc a) (fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0)) /
            pairE Lf Rf (sc qR) f β m t (sc a) fun x y => qR - ovR Rf x y 0 0) =
          -(β * m * n / 2 * pairE Lf Rf (sc qR) f β m t (sc a)
            fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0)) := by
        field_simp [hpair_pos.ne']
      rw [hcancel, pairE, pairE, ← mul_neg, ← integral_neg]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      dsimp only
      rw [avgPair, avgPair, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfrob : frob (ovL Lf x y) (ovR Rf x y - sc qR) = -(ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0)) := by
        simp only [frob, sc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Fin.sum_univ_one]
        ring
      rw [hfrob]; ring
    rwa [hval] at hd0
  exact ⟨hw_pos, hc_mem, hd_a, hd_t⟩

/-- **`cor:bounds`** (upper and lower bounds from the speed), `k = 1`, `|I_R| ≥ 2`, `β, m > 0`:
(a) `E V₁ ≥ E V₀^{Q_L} − ε_{β,m}`;
(b) for `0 ≤ a ≤ Q_L`, if `c(t, (1−t)a) ≥ a` for a.e. `t ∈ [0,1]`, then `E V₁ ≤ E V₀^a + ε_{β,m}`;
(c) if `c(t,0) ≥ 0` for a.e. `t`, then `E V₁ ≤ E V₀⁰ + ε_{β,m}`. -/
theorem cor_bounds {n p : ℕ} {Lf : IL → Mat n 1} {Rf : IR → Mat p 1} {qL qR : ℝ} (h : Scalar Lf Rf qL qR)
    (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    EV0f Lf Rf (sc qR) f (sc qL) - epsBM IL IR β m ≤ EV1f Lf Rf (sc qR) f ∧
    (∀ a ∈ Icc 0 qL, ((∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), a ≤ cta Lf Rf qR f β m t ((1 - t) * a)) ∨
      (∫ t in (0 : ℝ)..1, pairE Lf Rf (sc qR) f β m t (Apath (fun _ => sc a) t)
        (fun x y => frob (ovL Lf x y - sc a) (ovR Rf x y - sc qR))) ≤ 0) →
      EV1f Lf Rf (sc qR) f ≤ EV0f Lf Rf (sc qR) f (sc a) + epsBM IL IR β m) ∧
    ((∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ cta Lf Rf qR f β m t 0) →
      EV1f Lf Rf (sc qR) f ≤ EV0f Lf Rf (sc qR) f (sc 0) + epsBM IL IR β m) := by
  have hsc_psd : ∀ r : ℝ, 0 ≤ r → (sc r).PosSemidef := fun r hr => by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2
      ⟨by ext i j; simp [sc, Matrix.one_apply, eq_comm], fun v => ?_⟩
    simp only [star_trivial, sc, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_one]
    have hmul : v 0 * (r * v 0) = r * (v 0 * v 0) := by ring
    rw [hmul]
    exact mul_nonneg hr (mul_self_nonneg _)
  have hqL_pos : 0 < qL := by
    have hne : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h0 => by simpa using congr_fun h0 0
    have hpd := (Matrix.posDef_iff_dotProduct_mulVec.1 h.shells.hQL).2 hne
    simpa [sc, dotProduct, Matrix.mulVec] using hpd
  have hconst_path : ∀ a : ℝ, 0 ≤ a → PathLam (fun _ : ℝ => sc a) := fun a ha =>
    { meas := measurable_const
      bdd := ⟨|a|, fun _ i j => by fin_cases i; fin_cases j; simp [sc]⟩
      symm := fun _ => by ext i j; simp [sc, Matrix.one_apply, eq_comm]
      psd := fun t ht => by
        have heq : (Matrix.of fun i j : Fin 1 => ∫ _ in t..1, sc a i j) = sc ((1 - t) * a) := by
          ext i j; fin_cases i; fin_cases j
          simp only [Matrix.of_apply, sc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
            mul_one, intervalIntegral.integral_const]
        rw [heq]
        exact hsc_psd _ (mul_nonneg (sub_nonneg.2 ht.2) ha) }
  have hApath_const : ∀ a t : ℝ, Apath (fun _ : ℝ => sc a) t = sc ((1 - t) * a) := fun a t => by
    ext i j; fin_cases i; fin_cases j
    simp only [Apath, Matrix.of_apply, sc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      mul_one, intervalIntegral.integral_const]
  have hqR_sub_nn : ∀ x y : IL × IR, 0 ≤ qR - ovR Rf x y 0 0 := fun x y => by
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.shells.hp
    have heq : qR - ovR Rf x y 0 0 = (1 / (2 * (p : ℝ))) * ∑ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 := by
      have hx : ∑ j : Fin p, (Rf x.2 j 0) ^ 2 = p * qR := by
        have hRx := congr_fun (congr_fun (h.shells.hR x.2) 0) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          sc, Matrix.one_apply_eq, mul_one] at hRx
        simpa only [pow_two] using hRx
      have hy : ∑ j : Fin p, (Rf y.2 j 0) ^ 2 = p * qR := by
        have hRy := congr_fun (congr_fun (h.shells.hR y.2) 0) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          sc, Matrix.one_apply_eq, mul_one] at hRy
        simpa only [pow_two] using hRy
      have hxy : ovR Rf x y 0 0 = (p : ℝ)⁻¹ * ∑ j : Fin p, Rf x.2 j 0 * Rf y.2 j 0 := by
        rw [ovR, cg, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        simp only [Matrix.transpose_apply]
      have hsum : ∑ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 =
          (∑ j : Fin p, (Rf x.2 j 0) ^ 2) + (∑ j : Fin p, (Rf y.2 j 0) ^ 2) -
            2 * ∑ j : Fin p, Rf x.2 j 0 * Rf y.2 j 0 := by
        have hterm : ∀ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 =
            (Rf x.2 j 0) ^ 2 + (Rf y.2 j 0) ^ 2 - 2 * (Rf x.2 j 0 * Rf y.2 j 0) := fun j => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum, hx, hy, hxy]
      field_simp [hp.ne']
      ring
    rw [heq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hovL_abs_le : ∀ x y : IL × IR, |ovL Lf x y 0 0| ≤ qL := fun x y => by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.shells.hn
    have hx : ∑ i : Fin n, (Lf x.1 i 0) ^ 2 = n * qL := by
      have hLx := congr_fun (congr_fun (h.shells.hL x.1) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        sc, Matrix.one_apply_eq, mul_one] at hLx
      simpa only [pow_two] using hLx
    have hy : ∑ i : Fin n, (Lf y.1 i 0) ^ 2 = n * qL := by
      have hLy := congr_fun (congr_fun (h.shells.hL y.1) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        sc, Matrix.one_apply_eq, mul_one] at hLy
      simpa only [pow_two] using hLy
    have hxy : ovL Lf x y 0 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0 := by
      rw [ovL, cg, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => Lf x.1 i 0) (fun i => Lf y.1 i 0)
    rw [hx, hy] at hcs
    have hsq : (ovL Lf x y 0 0) ^ 2 ≤ qL ^ 2 := by
      rw [hxy, mul_pow, inv_pow]
      have h1 : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * qL * ((n : ℝ) * qL)) = qL ^ 2 := by
        field_simp [hn.ne']
      calc ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0) ^ 2
          ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * qL * ((n : ℝ) * qL)) := by gcongr
        _ = qL ^ 2 := h1
    exact abs_le_of_sq_le_sq hsq hqL_pos.le
  have hpart_b : ∀ a ∈ Icc 0 qL,
      ((∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), a ≤ cta Lf Rf qR f β m t ((1 - t) * a)) ∨
      (∫ t in (0 : ℝ)..1, pairE Lf Rf (sc qR) f β m t (Apath (fun _ => sc a) t)
        (fun x y => frob (ovL Lf x y - sc a) (ovR Rf x y - sc qR))) ≤ 0) →
      EV1f Lf Rf (sc qR) f ≤ EV0f Lf Rf (sc qR) f (sc a) + epsBM IL IR β m := fun a ha hca => by
    obtain ⟨r, hr, heq⟩ := thm_path h.shells f (hconst_path a ha.1) hβ hm
    rw [hApath_const a 0, sub_zero, one_mul] at heq
    have hint_np : ∫ t in (0 : ℝ)..1, pairE Lf Rf (sc qR) f β m t (Apath (fun _ => sc a) t)
        (fun x y => frob (ovL Lf x y - sc a) (ovR Rf x y - sc qR)) ≤ 0 := by
      rcases hca with hca | hav
      case inr => exact hav
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hca_ioc : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), a ≤ cta Lf Rf qR f β m t ((1 - t) * a) :=
        ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hca
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hca_ioc] with t ht hct
      simp only [Pi.zero_apply]
      rw [hApath_const a t]
      have hC_psd : (CtA Lf Rf (sc qR) t (sc ((1 - t) * a))).PosSemidef :=
        CtA_posSemidef h.shells ⟨ht.1.le, ht.2⟩ (hsc_psd _ (mul_nonneg (sub_nonneg.2 ht.2) ha.1))
      have : IsProbabilityMeasure (gaussCov (CtA Lf Rf (sc qR) t (sc ((1 - t) * a)))) := by
        rw [gaussCov_eq_map_psdFactor hC_psd]
        have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC_psd *ᵥ g) := by
          refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
        exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hint_avg : ∀ D : IL × IR → IL × IR → ℝ,
          Integrable (fun ζ => avgPair β m (ζ + f) D) (gaussCov (CtA Lf Rf (sc qR) t (sc ((1 - t) * a)))) := by
        intro D
        set MD : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|
        have hcont_w : ∀ x : IL × IR, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
          (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt).comp
            (continuous_id.add continuous_const)
        have hcont : Continuous (fun ζ : IL × IR → ℝ => avgPair β m (ζ + f) D) := by
          simp only [avgPair]
          exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            ((hcont_w x).mul (hcont_w y)).mul continuous_const
        refine (integrable_const MD).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
        rw [Real.norm_eq_abs]
        calc |avgPair β m (ζ + f) D|
            ≤ ∑ x, ∑ y, |wt β m (ζ + f) x * wt β m (ζ + f) y * D x y| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg β m (ζ + f) x),
                abs_of_nonneg (wt_nonneg β m (ζ + f) y)]
              exact mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|) (Finset.mem_univ (x, y)))
                (mul_nonneg (wt_nonneg β m (ζ + f) x) (wt_nonneg β m (ζ + f) y))
          _ = MD := by
              have hws : ∑ x : IL × IR, wt β m (ζ + f) x = 1 := wt_sum β m (ζ + f)
              calc ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD
                  = (∑ x, wt β m (ζ + f) x) * (∑ y, wt β m (ζ + f) y) * MD := by
                    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
                _ = MD := by rw [hws, mul_one, one_mul]
      have hpair_eq : pairE Lf Rf (sc qR) f β m t (sc ((1 - t) * a))
            (fun x y => frob (ovL Lf x y - sc a) (ovR Rf x y - sc qR)) =
          a * pairE Lf Rf (sc qR) f β m t (sc ((1 - t) * a)) (fun x y => qR - ovR Rf x y 0 0) -
          pairE Lf Rf (sc qR) f β m t (sc ((1 - t) * a)) (fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0)) := by
        simp only [pairE, ← integral_const_mul, ← integral_sub ((hint_avg _).const_mul a) (hint_avg _)]
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        simp only [avgPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hfrob : frob (ovL Lf x y - sc a) (ovR Rf x y - sc qR) =
            a * (qR - ovR Rf x y 0 0) - ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0) := by
          simp only [frob, sc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
            Fin.sum_univ_one]
          ring
        rw [hfrob]; ring
      rw [hpair_eq]
      set den := pairE Lf Rf (sc qR) f β m t (sc ((1 - t) * a)) (fun x y => qR - ovR Rf x y 0 0)
      set num := pairE Lf Rf (sc qR) f β m t (sc ((1 - t) * a)) (fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0))
      have hden_nn : 0 ≤ den :=
        integral_nonneg fun ζ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _)) (hqR_sub_nn x y)
      rcases hden_nn.eq_or_lt with hden0 | hden_pos
      · have hnum0 : num = 0 := by
          have habs : |num| ≤ qL * den := by
            calc |num|
                ≤ ∫ ζ, |avgPair β m (ζ + f) (fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0))|
                    ∂gaussCov (CtA Lf Rf (sc qR) t (sc ((1 - t) * a))) := abs_integral_le_integral_abs
              _ ≤ ∫ ζ, qL * avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0)
                    ∂gaussCov (CtA Lf Rf (sc qR) t (sc ((1 - t) * a))) := by
                  refine integral_mono (hint_avg _).abs ((hint_avg _).const_mul qL) fun ζ => ?_
                  calc |avgPair β m (ζ + f) (fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0))|
                      ≤ ∑ x, ∑ y, |wt β m (ζ + f) x * wt β m (ζ + f) y * (ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0))| :=
                        le_trans (Finset.abs_sum_le_sum_abs _ _)
                          (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
                    _ ≤ ∑ x, ∑ y, qL * (wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0)) := by
                        gcongr with x _ y _
                        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _),
                          abs_of_nonneg (wt_nonneg _ _ _ _), abs_of_nonneg (hqR_sub_nn x y)]
                        have := hovL_abs_le x y
                        have hwq : 0 ≤ wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0) :=
                          mul_nonneg (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _)) (hqR_sub_nn x y)
                        calc wt β m (ζ + f) x * wt β m (ζ + f) y * (|ovL Lf x y 0 0| * (qR - ovR Rf x y 0 0))
                            = |ovL Lf x y 0 0| * (wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0)) := by ring
                          _ ≤ qL * (wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0)) :=
                            mul_le_mul_of_nonneg_right this hwq
                    _ = qL * avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0) := by
                        simp only [avgPair, Finset.mul_sum]
              _ = qL * den := integral_const_mul qL _
          rw [← hden0, mul_zero] at habs
          exact abs_nonpos_iff.1 habs
        rw [← hden0, hnum0]; simp
      · have hct' : a * den ≤ num := (le_div_iff₀ hden_pos).1 hct
        linarith
    have hcoeff_nn : 0 ≤ β * m * (n : ℝ) / 2 := by positivity
    have hmul_np : β * m * (n : ℝ) / 2 *
        (∫ t in (0 : ℝ)..1, pairE Lf Rf (sc qR) f β m t (Apath (fun _ => sc a) t)
          (fun x y => frob (ovL Lf x y - sc a) (ovR Rf x y - sc qR))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hint_np
    have hr_le : r ≤ epsBM IL IR β m := (abs_le.1 hr).2
    linarith
  refine ⟨?_, hpart_b, fun hc0 => ?_⟩
  · -- Part (a)
    obtain ⟨r, hr, heq⟩ := thm_path h.shells f (hconst_path qL hqL_pos.le) hβ hm
    rw [hApath_const qL 0, sub_zero, one_mul] at heq
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, pairE Lf Rf (sc qR) f β m t (Apath (fun _ => sc qL) t)
        (fun x y => frob (ovL Lf x y - sc qL) (ovR Rf x y - sc qR)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonneg measurableSet_Ioc fun t _ => ?_
      refine integral_nonneg fun ζ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      refine mul_nonneg (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _)) ?_
      have hfrob : frob (ovL Lf x y - sc qL) (ovR Rf x y - sc qR) =
          (qL - ovL Lf x y 0 0) * (qR - ovR Rf x y 0 0) := by
        simp only [frob, sc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Fin.sum_univ_one]
        ring
      dsimp only
      rw [hfrob]
      exact mul_nonneg (sub_nonneg.2 (le_trans (le_abs_self _) (hovL_abs_le x y))) (hqR_sub_nn x y)
    have hcoeff_nn : 0 ≤ β * m * (n : ℝ) / 2 := by positivity
    have hmul_nn : 0 ≤ β * m * (n : ℝ) / 2 *
        (∫ t in (0 : ℝ)..1, pairE Lf Rf (sc qR) f β m t (Apath (fun _ => sc qL) t)
          (fun x y => frob (ovL Lf x y - sc qL) (ovR Rf x y - sc qR))) :=
      mul_nonneg hcoeff_nn hint_nn
    have hr_ge : -epsBM IL IR β m ≤ r := (abs_le.1 hr).1
    linarith
  · -- Part (c)
    refine hpart_b 0 ⟨le_rfl, hqL_pos.le⟩ (Or.inl ?_)
    simpa only [mul_zero] using hc0

/-- Peano's existence theorem on `[0, 1]` for a continuous bounded vector field `φ : ℝ → ℝ → ℝ` with
`φ(t, y) ∈ [0, M]`, proved via Tonelli's delayed integral approximation and a diagonal subsequence on `ℚ`. -/
private lemma peano_Icc {M : ℝ} (hM : 0 ≤ M) {φ : ℝ → ℝ → ℝ}
    (hφ_cont : Continuous (fun p : ℝ × ℝ => φ p.1 p.2))
    (hφ_mem : ∀ t y, φ t y ∈ Icc 0 M) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ u ∈ Icc (0 : ℝ) 1, b u ∈ Icc 0 M) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, b u = ∫ s in (0 : ℝ)..u, φ s (b s)) := by
  let iter : ℕ → ℕ → ℝ → ℝ := fun N =>
    Nat.rec (fun _ => 0) fun _ prev u =>
      if 0 ≤ u then ∫ s in (0 : ℝ)..u, φ s (prev (s - 1 / ((N : ℝ) + 1))) else 0
  have hiter_props : ∀ N k,
      (∀ u ≤ 0, iter N k u = 0) ∧
      (∀ u v, |iter N k u - iter N k v| ≤ M * |u - v|) ∧
      Continuous (iter N k) := by
    intro N k
    induction k with
    | zero =>
      refine ⟨fun _ _ => rfl, fun u v => ?_, continuous_const⟩
      change |(0 : ℝ) - 0| ≤ M * |u - v|
      rw [sub_self, abs_zero]
      exact mul_nonneg hM (abs_nonneg _)
    | succ k ih =>
      obtain ⟨hneg, hlip, hcont⟩ := ih
      have hφ_c : Continuous (fun s : ℝ => φ s (iter N k (s - 1 / ((N : ℝ) + 1)))) :=
        hφ_cont.comp (continuous_id.prodMk (hcont.comp (continuous_id.sub continuous_const)))
      have hφ_abs : ∀ s, |φ s (iter N k (s - 1 / ((N : ℝ) + 1)))| ≤ M := fun s => by
        rw [abs_of_nonneg (hφ_mem _ _).1]; exact (hφ_mem _ _).2
      have hneg' : ∀ u ≤ 0, iter N (k + 1) u = 0 := fun u hu => by
        rcases hu.eq_or_lt with rfl | hlt
        · simp [iter]
        · simp [iter, not_le.2 hlt]
      have hlip_nn : ∀ u v, 0 ≤ u → 0 ≤ v → |iter N (k + 1) u - iter N (k + 1) v| ≤ M * |u - v| :=
        fun u v hu hv => by
          simp only [iter, hu, hv, ↓reduceIte]
          have hsub : (∫ s in (0 : ℝ)..u, φ s (iter N k (s - 1 / ((N : ℝ) + 1)))) -
              (∫ s in (0 : ℝ)..v, φ s (iter N k (s - 1 / ((N : ℝ) + 1)))) =
              ∫ s in v..u, φ s (iter N k (s - 1 / ((N : ℝ) + 1))) := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (hφ_c.intervalIntegrable (μ := volume) 0 v) (hφ_c.intervalIntegrable (μ := volume) v u)
            linarith
          rw [hsub, ← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => by
            rw [Real.norm_eq_abs]; exact hφ_abs s
      have hlip' : ∀ u v, |iter N (k + 1) u - iter N (k + 1) v| ≤ M * |u - v| := fun u v => by
        by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
        · exact hlip_nn u v hu hv
        · rw [hneg' v (not_le.1 hv).le, sub_zero]
          have h1 := hlip_nn u 0 hu le_rfl
          rw [hneg' 0 le_rfl, sub_zero, sub_zero] at h1
          have h2 : |u| ≤ |u - v| := by
            rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]; linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hM)
        · rw [hneg' u (not_le.1 hu).le, zero_sub, abs_neg]
          have h1 := hlip_nn v 0 hv le_rfl
          rw [hneg' 0 le_rfl, sub_zero, sub_zero] at h1
          have h2 : |v| ≤ |u - v| := by
            rw [abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hM)
        · rw [hneg' u (not_le.1 hu).le, hneg' v (not_le.1 hv).le, sub_self, abs_zero]
          exact mul_nonneg hM (abs_nonneg _)
      have hcont' : Continuous (iter N (k + 1)) := by
        rw [Metric.continuous_iff]
        intro u ε hε
        refine ⟨ε / (M + 1), div_pos hε (by linarith), fun v hv => ?_⟩
        rw [Real.dist_eq] at hv ⊢
        calc |iter N (k + 1) v - iter N (k + 1) u|
            ≤ M * |v - u| := hlip' v u
          _ < (M + 1) * (ε / (M + 1)) := by nlinarith [abs_nonneg (v - u)]
          _ = ε := mul_div_cancel₀ ε (by linarith)
      exact ⟨hneg', hlip', hcont'⟩
  have hiter_agree : ∀ (N k : ℕ) (u : ℝ), u ≤ (k : ℝ) / ((N : ℝ) + 1) → iter N (k + 1) u = iter N k u := by
    intro N k
    induction k with
    | zero =>
      intro u hu
      simp only [Nat.cast_zero, zero_div] at hu
      rw [(hiter_props N (0 + 1)).1 u hu, (hiter_props N 0).1 u hu]
    | succ k ih =>
      intro u hu
      by_cases hu0 : 0 ≤ u
      · simp only [iter, hu0, ↓reduceIte]
        rw [intervalIntegral.integral_of_le hu0, intervalIntegral.integral_of_le hu0]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        congr 1
        refine ih (s - 1 / ((N : ℝ) + 1)) ?_
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hsub : ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1) = (k : ℝ) / ((N : ℝ) + 1) := by
          push_cast; field_simp [hpos.ne']; ring
        linarith [hs.2]
      · rw [(hiter_props N (k + 2)).1 u (not_le.1 hu0).le, (hiter_props N (k + 1)).1 u (not_le.1 hu0).le]
  let bN : ℕ → ℝ → ℝ := fun N => iter N (N + 1)
  have hbN_lip : ∀ N u v, |bN N u - bN N v| ≤ M * |u - v| := fun N => (hiter_props N (N + 1)).2.1
  have hbN_mem : ∀ N u, u ∈ Icc (0 : ℝ) 1 → bN N u ∈ Icc 0 M := fun N u hu => by
    simp only [bN, iter, hu.1, ↓reduceIte, Set.mem_Icc]
    rw [intervalIntegral.integral_of_le hu.1]
    constructor
    · exact setIntegral_nonneg measurableSet_Ioc fun s _ => (hφ_mem _ _).1
    · calc ∫ s in Ioc 0 u, φ s (iter N N (s - 1 / ((N : ℝ) + 1)))
          ≤ ∫ _ in Ioc 0 u, M := by
            have hφ_c : Continuous (fun s : ℝ => φ s (iter N N (s - 1 / ((N : ℝ) + 1)))) :=
              hφ_cont.comp (continuous_id.prodMk ((hiter_props N N).2.2.comp (continuous_id.sub continuous_const)))
            exact setIntegral_mono_on (hφ_c.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc fun s _ => (hφ_mem _ _).2
        _ = M * u := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.2 hu.1), sub_zero, mul_comm]
        _ ≤ M := by nlinarith [hu.2]
  have hbN_eq : ∀ N u, u ∈ Icc (0 : ℝ) 1 →
      bN N u = ∫ s in (0 : ℝ)..u, φ s (bN N (s - 1 / ((N : ℝ) + 1))) := fun N u hu => by
    simp only [bN, iter, hu.1, ↓reduceIte]
    rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    congr 1
    symm
    refine hiter_agree N N (s - 1 / ((N : ℝ) + 1)) ?_
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : (1 : ℝ) - 1 / ((N : ℝ) + 1) = (N : ℝ) / ((N : ℝ) + 1) := by
      field_simp [hpos.ne']; ring
    linarith [hs.2, hu.2]
  -- Extract a subsequence converging at every rational in `[0, 1]`
  let Q01 := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}
  have hcompQ : IsCompact (Set.pi Set.univ fun _ : Q01 => Icc (0 : ℝ) M) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  let gQ : ℕ → (Q01 → ℝ) := fun N q => bN N (q.1 : ℝ)
  have hgQ_mem : ∀ N, gQ N ∈ Set.pi Set.univ fun _ : Q01 => Icc (0 : ℝ) M :=
    fun N q _ => hbN_mem N (q.1 : ℝ) q.2
  obtain ⟨bQ, _, ψ, hψ_mono, hψ_tend⟩ := hcompQ.tendsto_subseq hgQ_mem
  have hψ_ptQ : ∀ q : Q01, Tendsto (fun k => bN (ψ k) (q.1 : ℝ)) atTop (𝓝 (bQ q)) := fun q =>
    (continuous_apply q).continuousAt.tendsto.comp hψ_tend
  -- Extend to pointwise convergence everywhere on `[0, 1]` via `M`-Lipschitzness and density of `ℚ`
  have hCauchy : ∀ u ∈ Icc (0 : ℝ) 1, CauchySeq (fun k => bN (ψ k) u) := fun u hu => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hq_lo, hq_hi⟩ : ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧ |(q : ℝ) - u| < ε / (3 * (M + 1)) := by
      set δ := min (ε / (3 * (M + 1))) (1 / 2)
      have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
      by_cases hu1 : u < 1
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right u hδ) hu1)
        refine ⟨q, ⟨le_trans hu.1 hq1.le, le_trans hq2.le (min_le_right _ _)⟩, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.2 hq1.le)]
        exact lt_of_lt_of_le (sub_lt_iff_lt_add'.2 (lt_of_lt_of_le hq2 (min_le_left _ _))) (min_le_left _ _)
      · have hu_eq : u = 1 := le_antisymm hu.2 (not_lt.1 hu1)
        refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [hu_eq]; simp [div_pos hε (by linarith : 0 < 3 * (M + 1))]
    have hqC := (hψ_ptQ ⟨q, hq_lo⟩).cauchySeq
    rw [Metric.cauchySeq_iff] at hqC
    obtain ⟨K, hK⟩ := hqC (ε / 3) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hq_mn := hK m hm n hn
    rw [Real.dist_eq] at hq_mn
    have h1 := hbN_lip (ψ m) u (q : ℝ)
    have h2 := hbN_lip (ψ n) (q : ℝ) u
    rw [abs_sub_comm u (q : ℝ)] at h1
    have hM_mul : M * |(q : ℝ) - u| < ε / 3 := by
      have hlt : M * |(q : ℝ) - u| < (M + 1) * (ε / (3 * (M + 1))) := by nlinarith [abs_nonneg ((q : ℝ) - u)]
      have heq : (M + 1) * (ε / (3 * (M + 1))) = ε / 3 := by field_simp [(by positivity : M + 1 ≠ 0)]
      linarith
    calc |bN (ψ m) u - bN (ψ n) u|
        = |(bN (ψ m) u - bN (ψ m) (q : ℝ)) + (bN (ψ m) (q : ℝ) - bN (ψ n) (q : ℝ)) +
            (bN (ψ n) (q : ℝ) - bN (ψ n) u)| := by ring_nf
      _ ≤ |bN (ψ m) u - bN (ψ m) (q : ℝ)| + |bN (ψ m) (q : ℝ) - bN (ψ n) (q : ℝ)| +
            |bN (ψ n) (q : ℝ) - bN (ψ n) u| := by
          linarith [abs_add_le (bN (ψ m) u - bN (ψ m) (q : ℝ)) (bN (ψ m) (q : ℝ) - bN (ψ n) (q : ℝ)),
            abs_add_le (bN (ψ m) u - bN (ψ m) (q : ℝ) + (bN (ψ m) (q : ℝ) - bN (ψ n) (q : ℝ)))
              (bN (ψ n) (q : ℝ) - bN (ψ n) u)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let b : ℝ → ℝ := fun u => limUnder atTop (fun k => bN (ψ k) (max 0 (min 1 u)))
  have hb_tend : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun k => bN (ψ k) u) atTop (𝓝 (b u)) := fun u hu => by
    have hclamp : max 0 (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    simp only [b, hclamp]
    exact (cauchySeq_tendsto_of_complete (hCauchy u hu)).choose_spec |> fun hL =>
      tendsto_nhds_limUnder ⟨_, hL⟩
  have hb_lip : ∀ u v, |b u - b v| ≤ M * |u - v| := fun u v => by
    set u' := max 0 (min 1 u)
    set v' := max 0 (min 1 v)
    have hu' : u' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hv' : v' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hbu : b u = b u' := by simp [b, u']
    have hbv : b v = b v' := by simp [b, v']
    rw [hbu, hbv]
    have htend : Tendsto (fun k => |bN (ψ k) u' - bN (ψ k) v'|) atTop (𝓝 |b u' - b v'|) :=
      ((hb_tend u' hu').sub (hb_tend v' hv')).abs
    have hle1 : |b u' - b v'| ≤ M * |u' - v'| :=
      le_of_tendsto htend (Eventually.of_forall fun k => hbN_lip (ψ k) u' v')
    have hle2 : |u' - v'| ≤ |u - v| := by
      simp only [u', v']
      rw [abs_le]
      have h1 : min 1 u - min 1 v ≤ |u - v| := by
        rcases le_total 1 u with h1u | hu1 <;> rcases le_total 1 v with h1v | hv1
        · simp [min_eq_left h1u, min_eq_left h1v, abs_nonneg]
        · simp [min_eq_left h1u, min_eq_right hv1]; linarith [le_abs_self (u - v)]
        · simp [min_eq_right hu1, min_eq_left h1v]; linarith [abs_nonneg (u - v)]
        · simp [min_eq_right hu1, min_eq_right hv1]; linarith [le_abs_self (u - v)]
      have h2 : min 1 v - min 1 u ≤ |u - v| := by
        rw [abs_sub_comm]
        rcases le_total 1 v with h1v | hv1 <;> rcases le_total 1 u with h1u | hu1
        · simp [min_eq_left h1v, min_eq_left h1u, abs_nonneg]
        · simp [min_eq_left h1v, min_eq_right hu1]; linarith [le_abs_self (v - u)]
        · simp [min_eq_right hv1, min_eq_left h1u]; linarith [abs_nonneg (v - u)]
        · simp [min_eq_right hv1, min_eq_right hu1]; linarith [le_abs_self (v - u)]
      constructor
      · rcases le_total 0 (min 1 u) with h0u | hu0 <;> rcases le_total 0 (min 1 v) with h0v | hv0
        · rw [max_eq_right h0u, max_eq_right h0v]; linarith
        · rw [max_eq_right h0u, max_eq_left hv0]; linarith [abs_nonneg (u - v)]
        · rw [max_eq_left hu0, max_eq_right h0v]; linarith
        · rw [max_eq_left hu0, max_eq_left hv0]; linarith [abs_nonneg (u - v)]
      · rcases le_total 0 (min 1 u) with h0u | hu0 <;> rcases le_total 0 (min 1 v) with h0v | hv0
        · rw [max_eq_right h0u, max_eq_right h0v]; linarith
        · rw [max_eq_right h0u, max_eq_left hv0]; linarith
        · rw [max_eq_left hu0, max_eq_right h0v]; linarith [abs_nonneg (u - v)]
        · rw [max_eq_left hu0, max_eq_left hv0]; linarith [abs_nonneg (u - v)]
    exact le_trans hle1 (mul_le_mul_of_nonneg_left hle2 hM)
  have hb_cont : Continuous b := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    calc |b v - b u| ≤ M * |v - u| := hb_lip v u
      _ < (M + 1) * (ε / (M + 1)) := by nlinarith [abs_nonneg (v - u)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hb_mem : ∀ u ∈ Icc (0 : ℝ) 1, b u ∈ Icc 0 M := fun u hu =>
    ⟨ge_of_tendsto (hb_tend u hu) (Eventually.of_forall fun k => (hbN_mem (ψ k) u hu).1),
     le_of_tendsto (hb_tend u hu) (Eventually.of_forall fun k => (hbN_mem (ψ k) u hu).2)⟩
  refine ⟨b, hb_cont, hb_mem, fun u hu => ?_⟩
  have hlim_rhs : Tendsto (fun k => ∫ s in (0 : ℝ)..u, φ s (bN (ψ k) (s - 1 / ((ψ k : ℝ) + 1))))
      atTop (𝓝 (∫ s in (0 : ℝ)..u, φ s (b s))) := by
    simp_rw [intervalIntegral.integral_of_le hu.1]
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
    · intro k
      exact (hφ_cont.comp (continuous_id.prodMk ((hiter_props (ψ k) (ψ k + 1)).2.2.comp
        (continuous_id.sub continuous_const)))).aestronglyMeasurable
    · intro k
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_mem _ _).1]
      exact (hφ_mem _ _).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, le_trans hs.2 hu.2⟩
      have hshift_tend : Tendsto (fun k => bN (ψ k) (s - 1 / ((ψ k : ℝ) + 1))) atTop (𝓝 (b s)) := by
        have hdiff : Tendsto (fun k => bN (ψ k) (s - 1 / ((ψ k : ℝ) + 1)) - bN (ψ k) s) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k : ℕ => M * (1 / ((ψ k : ℝ) + 1))) atTop (𝓝 0) := by
            have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
            simpa using h1.const_mul M
          refine squeeze_zero_norm' (a := fun k : ℕ => M * (1 / ((ψ k : ℝ) + 1)))
            (Eventually.of_forall fun k => ?_) hinv
          rw [Real.norm_eq_abs]
          calc |bN (ψ k) (s - 1 / ((ψ k : ℝ) + 1)) - bN (ψ k) s|
              ≤ M * |(s - 1 / ((ψ k : ℝ) + 1)) - s| := hbN_lip (ψ k) _ _
            _ = M * (1 / ((ψ k : ℝ) + 1)) := by
                rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
        simpa using hdiff.add (hb_tend s hs_cc)
      exact (hφ_cont.continuousAt (x := (s, b s))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hshift_tend)
  have hlim_lhs : Tendsto (fun k => ∫ s in (0 : ℝ)..u, φ s (bN (ψ k) (s - 1 / ((ψ k : ℝ) + 1))))
      atTop (𝓝 (b u)) := by
    have heq : ∀ k, (∫ s in (0 : ℝ)..u, φ s (bN (ψ k) (s - 1 / ((ψ k : ℝ) + 1)))) = bN (ψ k) u :=
      fun k => (hbN_eq (ψ k) u hu).symm
    simp_rw [heq]
    exact hb_tend u hu
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma peano_boundary {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) {φ : ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => φ p.1 p.2))
    (hl : ∀ t y, -R ≤ φ t y) (hu : ∀ t y, φ t y ≤ M)
    (hz : ∀ t y, y ≤ 0 → 0 ≤ φ t y) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ u ∈ Icc (0 : ℝ) 1, b u ∈ Icc 0 M) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, b u = ∫ s in (0 : ℝ)..u, φ s (b s)) := by
  let ψ := fun t y => φ t (y - R*t) + R
  have hp : Continuous (fun p : ℝ × ℝ => ψ p.1 p.2) :=
    (hc.comp (continuous_fst.prodMk (continuous_snd.sub (continuous_const.mul continuous_fst)))).add
      continuous_const
  obtain ⟨z,hzc,_,he⟩ := peano_Icc (add_nonneg hM hR) hp
    (fun t y => ⟨by unfold ψ; linarith [hl t (y-R*t)],add_le_add_left (hu _ _) _⟩)
  let b := fun t => z t - R*t
  have hb : Continuous b := hzc.sub (continuous_const.mul continuous_id)
  have hi : Continuous (fun t => φ t (b t)) := hc.comp (continuous_id.prodMk hb)
  have eq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : b u = ∫ s in (0 : ℝ)..u, φ s (b s) := by
    have h := he u hu
    change z u = ∫ s in (0 : ℝ)..u, φ s (b s) + R at h
    rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul] at h
    change z u - R*u = _
    linarith
  refine ⟨b,hb,?_,eq⟩
  intro u h
  constructor
  · by_contra! hneg
    have hb0 : b 0 = 0 := by simpa using eq 0 ⟨le_rfl,zero_le_one⟩
    obtain ⟨v,hv,hmax⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hb)).exists_isMaxOn
      (show (Icc 0 u ∩ {t | 0 ≤ b t}).Nonempty from ⟨0,⟨le_rfl,h.1⟩,hb0.ge⟩) continuous_id.continuousOn
    have hv0 : 0 ≤ b v := hv.2
    have hn : 0 ≤ ∫ s in v..u, φ s (b s) := by
      rw [intervalIntegral.integral_of_le hv.1.2]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs => hz _ _ ?_
      by_contra! hs'
      exact hs.1.not_ge (hmax (show s ∈ Icc 0 u ∩ {t | 0 ≤ b t} from
        ⟨⟨hv.1.1.trans hs.1.le,hs.2⟩,hs'.le⟩))
    have ht := intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (μ := volume) 0 v) (hi.intervalIntegrable v u)
    rw [← eq u h,← eq v ⟨hv.1.1,hv.1.2.trans h.2⟩] at ht
    linarith
  · rw [eq u h]
    refine le_trans (intervalIntegral.integral_mono_on h.1 (hi.intervalIntegrable _ _)
      intervalIntegrable_const (fun t _ => hu t (b t))) ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact mul_le_of_le_one_left hM h.2

set_option maxHeartbeats 2400000 in
theorem scalar_strip {n p : ℕ} {Lf : IL → Mat n 1} {Rf : IR → Mat p 1} {qL qR : ℝ} (h : Scalar Lf Rf qL qR)
    (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    : (∀ r : ℝ, 0 ≤ r → (sc r).PosSemidef) ∧
      (0 < qL) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0,
      0 < pairE Lf Rf (sc qR) f β m t (sc a) (fun x y => qR - ovR Rf x y 0 0)) ∧
      (∀ D : IL × IR → IL × IR → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => pairE Lf Rf (sc qR) f β m p.1 (sc p.2) D)
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 qL)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => cta Lf Rf qR f β m p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 qL)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc 0 qL, cta Lf Rf qR f β m t a ≤ qL) := by
  have hsc_psd : ∀ r : ℝ, 0 ≤ r → (sc r).PosSemidef := fun r hr => by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2
      ⟨by ext i j; simp [sc, Matrix.one_apply, eq_comm], fun v => ?_⟩
    simp only [star_trivial, sc, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_one]
    have hmul : v 0 * (r * v 0) = r * (v 0 * v 0) := by ring
    rw [hmul]
    exact mul_nonneg hr (mul_self_nonneg _)
  have hqL_pos : 0 < qL := by
    have hne : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h0 => by simpa using congr_fun h0 0
    have hpd := (Matrix.posDef_iff_dotProduct_mulVec.1 h.shells.hQL).2 hne
    simpa [sc, dotProduct, Matrix.mulVec] using hpd
  -- Positivity of `den(t, a) = pairE (qR - ovR)` on `[0, 1] × [0, qL]`
  have hqR_sub_eq : ∀ x y : IL × IR, qR - ovR Rf x y 0 0 =
      (1 / (2 * (p : ℝ))) * ∑ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 := fun x y => by
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.shells.hp
    have hx : ∑ j : Fin p, (Rf x.2 j 0) ^ 2 = p * qR := by
      have hRx := congr_fun (congr_fun (h.shells.hR x.2) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        sc, Matrix.one_apply_eq, mul_one] at hRx
      simpa only [pow_two] using hRx
    have hy : ∑ j : Fin p, (Rf y.2 j 0) ^ 2 = p * qR := by
      have hRy := congr_fun (congr_fun (h.shells.hR y.2) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        sc, Matrix.one_apply_eq, mul_one] at hRy
      simpa only [pow_two] using hRy
    have hxy : ovR Rf x y 0 0 = (p : ℝ)⁻¹ * ∑ j : Fin p, Rf x.2 j 0 * Rf y.2 j 0 := by
      rw [ovR, cg, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    have hsum : ∑ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 =
        (∑ j : Fin p, (Rf x.2 j 0) ^ 2) + (∑ j : Fin p, (Rf y.2 j 0) ^ 2) -
          2 * ∑ j : Fin p, Rf x.2 j 0 * Rf y.2 j 0 := by
      have hterm : ∀ j : Fin p, (Rf x.2 j 0 - Rf y.2 j 0) ^ 2 =
          (Rf x.2 j 0) ^ 2 + (Rf y.2 j 0) ^ 2 - 2 * (Rf x.2 j 0 * Rf y.2 j 0) := fun j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, hx, hy, hxy]
    field_simp [hp.ne']
    ring
  have hqR_sub_nn : ∀ x y : IL × IR, 0 ≤ qR - ovR Rf x y 0 0 := fun x y => by
    rw [hqR_sub_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hovL_abs_le : ∀ x y : IL × IR, |ovL Lf x y 0 0| ≤ qL := fun x y => by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.shells.hn
    have hx : ∑ i : Fin n, (Lf x.1 i 0) ^ 2 = n * qL := by
      have hLx := congr_fun (congr_fun (h.shells.hL x.1) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        sc, Matrix.one_apply_eq, mul_one] at hLx
      simpa only [pow_two] using hLx
    have hy : ∑ i : Fin n, (Lf y.1 i 0) ^ 2 = n * qL := by
      have hLy := congr_fun (congr_fun (h.shells.hL y.1) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        sc, Matrix.one_apply_eq, mul_one] at hLy
      simpa only [pow_two] using hLy
    have hxy : ovL Lf x y 0 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0 := by
      rw [ovL, cg, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => Lf x.1 i 0) (fun i => Lf y.1 i 0)
    rw [hx, hy] at hcs
    have hsq : (ovL Lf x y 0 0) ^ 2 ≤ qL ^ 2 := by
      rw [hxy, mul_pow, inv_pow]
      have h1 : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * qL * ((n : ℝ) * qL)) = qL ^ 2 := by
        field_simp [hn.ne']
      calc ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, Lf x.1 i 0 * Lf y.1 i 0) ^ 2
          ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * qL * ((n : ℝ) * qL)) := by gcongr
        _ = qL ^ 2 := h1
    exact abs_le_of_sq_le_sq hsq hqL_pos.le
  have hden_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0,
      0 < pairE Lf Rf (sc qR) f β m t (sc a) (fun x y => qR - ovR Rf x y 0 0) := fun t ht a ha => by
    have hC_psd : (CtA Lf Rf (sc qR) t (sc a)).PosSemidef := CtA_posSemidef h.shells ht (hsc_psd a ha)
    have hprob : IsProbabilityMeasure (gaussCov (CtA Lf Rf (sc qR) t (sc a))) := by
      rw [gaussCov_eq_map_psdFactor hC_psd]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC_psd *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    obtain ⟨R₁, R₂, hRne⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_lt_of_le (by norm_num) h.two)
    have hRdiff : Rf R₁ ≠ Rf R₂ := fun heq => hRne (h.inj heq)
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin p, Rf R₁ j 0 ≠ Rf R₂ j 0 := by
      by_contra hall; push Not at hall
      exact hRdiff (Matrix.ext fun j i => by fin_cases i; exact hall j)
    let L₀ : IL := Classical.arbitrary IL
    have hqR_pos : 0 < qR - ovR Rf (L₀, R₁) (L₀, R₂) 0 0 := by
      rw [hqR_sub_eq]
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.shells.hp
      have hsum_pos : 0 < ∑ j : Fin p, (Rf R₁ j 0 - Rf R₂ j 0) ^ 2 :=
        Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (sub_ne_zero.2 hj₀)⟩
      exact mul_pos (by positivity) hsum_pos
    have havg_pos : ∀ ζ : IL × IR → ℝ, 0 < avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0) := fun ζ => by
      have hwt_pos : ∀ x : IL × IR, 0 < wt β m (ζ + f) x := fun x => by
        simp only [wt, pw, om]; positivity
      rw [avgPair]
      refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hwt_pos x).le (hwt_pos y).le) (hqR_sub_nn x y))
        ⟨(L₀, R₁), Finset.mem_univ _, Finset.sum_pos' (fun y _ =>
          mul_nonneg (mul_nonneg (hwt_pos _).le (hwt_pos y).le) (hqR_sub_nn _ y))
          ⟨(L₀, R₂), Finset.mem_univ _, mul_pos (mul_pos (hwt_pos _) (hwt_pos _)) hqR_pos⟩⟩
    have hcont_w : ∀ x : IL × IR, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
      (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt).comp
        (continuous_id.add continuous_const)
    have hcont_avg : Continuous (fun ζ : IL × IR → ℝ => avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0)) := by
      simp only [avgPair]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        ((hcont_w x).mul (hcont_w y)).mul continuous_const
    have hint_avg : Integrable (fun ζ => avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0))
        (gaussCov (CtA Lf Rf (sc qR) t (sc a))) := by
      set MD : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : (IL × IR) × (IL × IR) => |qR - ovR Rf p.1 p.2 0 0|
      refine (integrable_const MD).mono' hcont_avg.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (havg_pos ζ)]
      calc avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0)
          ≤ ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            exact mul_le_mul_of_nonneg_left
              (le_trans (le_abs_self _) (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) => |qR - ovR Rf p.1 p.2 0 0|)
                (Finset.mem_univ (x, y))))
              (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _))
        _ = MD := by
            have hws : ∑ x : IL × IR, wt β m (ζ + f) x = 1 := wt_sum β m (ζ + f)
            calc ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD
                = (∑ x, wt β m (ζ + f) x) * (∑ y, wt β m (ζ + f) y) * MD := by
                  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
              _ = MD := by rw [hws, mul_one, one_mul]
    rw [pairE, integral_pos_iff_support_of_nonneg (fun ζ => (havg_pos ζ).le) hint_avg]
    have hsupp : Function.support (fun ζ => avgPair β m (ζ + f) (fun x y => qR - ovR Rf x y 0 0)) = Set.univ :=
      Set.eq_univ_iff_forall.2 fun ζ => (havg_pos ζ).ne'
    rw [hsupp, measure_univ]; exact one_pos
  -- Continuity of `cta` on `[0, 1] × [0, qL]`
  have hpairE_cont : ∀ D : IL × IR → IL × IR → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => pairE Lf Rf (sc qR) f β m p.1 (sc p.2) D)
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 qL) := fun D => by
    set MD : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|
    have hcont_w : ∀ x : IL × IR, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
      (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt).comp
        (continuous_id.add continuous_const)
    have hcont_avg : Continuous (fun ζ : IL × IR → ℝ => avgPair β m (ζ + f) D) := by
      simp only [avgPair]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        ((hcont_w x).mul (hcont_w y)).mul continuous_const
    have hbdd_avg : ∀ ζ, |avgPair β m (ζ + f) D| ≤ MD := fun ζ => by
      calc |avgPair β m (ζ + f) D|
          ≤ ∑ x, ∑ y, |wt β m (ζ + f) x * wt β m (ζ + f) y * D x y| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _)]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|) (Finset.mem_univ (x, y)))
              (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _))
        _ = MD := by
            have hws : ∑ x : IL × IR, wt β m (ζ + f) x = 1 := wt_sum β m (ζ + f)
            calc ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD
                = (∑ x, wt β m (ζ + f) x) * (∑ y, wt β m (ζ + f) y) * MD := by
                  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
              _ = MD := by rw [hws, mul_one, one_mul]
    have hC_cont : Continuous (fun p : ℝ × ℝ => CtA Lf Rf (sc qR) p.1 (sc p.2)) := by
      refine continuous_pi fun x => continuous_pi fun y => ?_
      simp only [CtA, Matrix.of_apply, frob, sc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        Fin.sum_univ_one]
      fun_prop
    exact (continuousOn_integral_gaussCov hcont_avg hbdd_avg).comp hC_cont.continuousOn fun p hp =>
      CtA_posSemidef h.shells hp.1 (hsc_psd p.2 hp.2.1)
  have hcta_cont : ContinuousOn (fun p : ℝ × ℝ => cta Lf Rf qR f β m p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 qL) :=
    (hpairE_cont _).div (hpairE_cont _) fun p hp => (hden_pos p.1 hp.1 p.2 hp.2.1).ne'
  have hcta_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc 0 qL, cta Lf Rf qR f β m t a ≤ qL := fun t ht a ha => by
    have hdp := hden_pos t ht a ha.1
    rw [cta, div_le_iff₀ hdp]
    have hC_psd : (CtA Lf Rf (sc qR) t (sc a)).PosSemidef := CtA_posSemidef h.shells ht (hsc_psd a ha.1)
    have : IsProbabilityMeasure (gaussCov (CtA Lf Rf (sc qR) t (sc a))) := by
      rw [gaussCov_eq_map_psdFactor hC_psd]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC_psd *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hint_avg : ∀ D : IL × IR → IL × IR → ℝ,
        Integrable (fun ζ => avgPair β m (ζ + f) D) (gaussCov (CtA Lf Rf (sc qR) t (sc a))) := fun D => by
      set MD : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|
      have hcont_w : ∀ x : IL × IR, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
        (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt).comp
          (continuous_id.add continuous_const)
      have hcont_avg : Continuous (fun ζ : IL × IR → ℝ => avgPair β m (ζ + f) D) := by
        simp only [avgPair]
        exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          ((hcont_w x).mul (hcont_w y)).mul continuous_const
      refine (integrable_const MD).mono' hcont_avg.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs]
      calc |avgPair β m (ζ + f) D|
          ≤ ∑ x, ∑ y, |wt β m (ζ + f) x * wt β m (ζ + f) y * D x y| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _)]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|) (Finset.mem_univ (x, y)))
              (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _))
        _ = MD := by
            have hws : ∑ x : IL × IR, wt β m (ζ + f) x = 1 := wt_sum β m (ζ + f)
            calc ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD
                = (∑ x, wt β m (ζ + f) x) * (∑ y, wt β m (ζ + f) y) * MD := by
                  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
              _ = MD := by rw [hws, mul_one, one_mul]
    rw [pairE, pairE, ← integral_const_mul]
    refine integral_mono (hint_avg _) ((hint_avg _).const_mul qL) fun ζ => ?_
    simp only [avgPair, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hleL : ovL Lf x y 0 0 ≤ qL := le_trans (le_abs_self _) (hovL_abs_le x y)
    have hwq : 0 ≤ wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0) :=
      mul_nonneg (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _)) (hqR_sub_nn x y)
    calc wt β m (ζ + f) x * wt β m (ζ + f) y * (ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0))
        = ovL Lf x y 0 0 * (wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0)) := by ring
      _ ≤ qL * (wt β m (ζ + f) x * wt β m (ζ + f) y * (qR - ovR Rf x y 0 0)) :=
        mul_le_mul_of_nonneg_right hleL hwq
  exact ⟨hsc_psd, hqL_pos, hden_pos, hpairE_cont, hcta_cont, hcta_le⟩

set_option maxHeartbeats 2400000 in
theorem char_of_solution {n p : ℕ} {Lf : IL → Mat n 1} {Rf : IR → Mat p 1} {qL qR : ℝ} (h : Scalar Lf Rf qL qR)
    (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (a : ℝ → ℝ) (ac : Continuous a) (ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc 0 qL)
    (ha_eq : ∀ t ∈ Icc (0 : ℝ) 1, a t = ∫ s in t..1, cta Lf Rf qR f β m s (a s)) :
      Ft Lf Rf (sc qR) f β m 1 (sc 0) = Ft Lf Rf (sc qR) f β m 0 (sc (a 0)) ∧
      |EV1f Lf Rf (sc qR) f - EV0f Lf Rf (sc qR) f (sc (a 0))| ≤ 2 * epsBM IL IR β m ∧
      EV0f Lf Rf (sc qR) f (sc qL) ≤ EV0f Lf Rf (sc qR) f (sc (a 0)) ∧
      EV0f Lf Rf (sc qR) f (sc (a 0)) ≤ EV0f Lf Rf (sc qR) f (sc 0) := by
  obtain ⟨hsc_psd, hqL_pos, hden_pos, hpairE_cont, hcta_cont, hcta_le⟩ := scalar_strip h f hβ hm
  let clamp1 : ℝ → ℝ := fun t => max 0 (min 1 t)
  let clampQ : ℝ → ℝ := fun y => max 0 (min qL y)
  have hclamp1_mem : ∀ t, clamp1 t ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclampQ_mem : ∀ y, clampQ y ∈ Icc 0 qL := fun y => ⟨le_max_left _ _, max_le hqL_pos.le (min_le_left _ _)⟩
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcta_cont.abs
  have hbd (u y : ℝ) : |cta Lf Rf qR f β m (clamp1 u) (clampQ y)| ≤ R :=
    hR ⟨(clamp1 u,clampQ y),⟨hclamp1_mem _,hclampQ_mem _⟩,rfl⟩
  -- Apply `thm_path_F` and `thm_path` to `Λ(s) = sc (cta(s, a(s)))` on `[0, 1]`
  let Λ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s =>
    sc (cta Lf Rf qR f β m (clamp1 s) (clampQ (a s)))
  have hΛ_cont : Continuous Λ := by
    have hscalar : Continuous (fun s => cta Lf Rf qR f β m (clamp1 s) (clampQ (a s))) := by
      have hmap : Continuous (fun s : ℝ => (clamp1 s, clampQ (a s))) :=
        (continuous_const.max (continuous_const.min continuous_id)).prodMk
          (continuous_const.max (continuous_const.min ac))
      change Continuous ((fun p : ℝ × ℝ => cta Lf Rf qR f β m p.1 p.2) ∘
        fun s : ℝ => (clamp1 s, clampQ (a s)))
      exact hcta_cont.comp_continuous hmap fun s => ⟨hclamp1_mem s, hclampQ_mem _⟩
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i; fin_cases j
    simpa [Λ, sc] using hscalar
  have hApath_eq : ∀ t ∈ Icc (0 : ℝ) 1, Apath Λ t = sc (a t) := fun t ht => by
    ext i j; fin_cases i; fin_cases j
    simp only [Apath, Matrix.of_apply, Λ, sc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
    rw [ha_eq t ht, intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht.1 hs.1.le, hs.2⟩
    have has_cc : a s ∈ Icc 0 qL := ha_mem s hs_cc
    simp only [clamp1, clampQ, min_eq_right hs_cc.2, max_eq_right hs_cc.1,
      min_eq_right has_cc.2, max_eq_right has_cc.1]
  have hΛ : PathLam Λ :=
    { meas := hΛ_cont.measurable
      bdd := ⟨R, fun t i j => by
        fin_cases i; fin_cases j
        simp only [Λ, sc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
        exact hbd t (a t)⟩
      symm := fun t => by ext i j; simp [Λ, sc, Matrix.one_apply, eq_comm]
      psd := fun t ht => by
        change (Apath Λ t).PosSemidef
        rw [hApath_eq t ht]
        exact hsc_psd _ (ha_mem t ht).1 }
  have hint_zero : ∫ t in (0 : ℝ)..1, pairE Lf Rf (sc qR) f β m t (Apath Λ t)
      (fun x y => frob (ovL Lf x y - Λ t) (ovR Rf x y - sc qR)) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hat_cc : a t ∈ Icc 0 qL := ha_mem t ht_cc
    rw [hApath_eq t ht_cc]
    have hΛt : Λ t = sc (cta Lf Rf qR f β m t (a t)) := by
      simp only [Λ, clamp1, clampQ, min_eq_right ht_cc.2, max_eq_right ht_cc.1,
        min_eq_right hat_cc.2, max_eq_right hat_cc.1]
    rw [hΛt]
    have hC_psd : (CtA Lf Rf (sc qR) t (sc (a t))).PosSemidef := CtA_posSemidef h.shells ht_cc (hsc_psd _ hat_cc.1)
    have : IsProbabilityMeasure (gaussCov (CtA Lf Rf (sc qR) t (sc (a t)))) := by
      rw [gaussCov_eq_map_psdFactor hC_psd]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC_psd *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hint_avg : ∀ D : IL × IR → IL × IR → ℝ,
        Integrable (fun ζ => avgPair β m (ζ + f) D) (gaussCov (CtA Lf Rf (sc qR) t (sc (a t)))) := fun D => by
      set MD : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|
      have hcont_w : ∀ x : IL × IR, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
        (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt).comp
          (continuous_id.add continuous_const)
      have hcont_avg : Continuous (fun ζ : IL × IR → ℝ => avgPair β m (ζ + f) D) := by
        simp only [avgPair]
        exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          ((hcont_w x).mul (hcont_w y)).mul continuous_const
      refine (integrable_const MD).mono' hcont_avg.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs]
      calc |avgPair β m (ζ + f) D|
          ≤ ∑ x, ∑ y, |wt β m (ζ + f) x * wt β m (ζ + f) y * D x y| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _)]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun p : (IL × IR) × (IL × IR) => |D p.1 p.2|) (Finset.mem_univ (x, y)))
              (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _))
        _ = MD := by
            have hws : ∑ x : IL × IR, wt β m (ζ + f) x = 1 := wt_sum β m (ζ + f)
            calc ∑ x, ∑ y, wt β m (ζ + f) x * wt β m (ζ + f) y * MD
                = (∑ x, wt β m (ζ + f) x) * (∑ y, wt β m (ζ + f) y) * MD := by
                  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
              _ = MD := by rw [hws, mul_one, one_mul]
    set c0 := cta Lf Rf qR f β m t (a t)
    have hsplit : pairE Lf Rf (sc qR) f β m t (sc (a t))
          (fun x y => frob (ovL Lf x y - sc c0) (ovR Rf x y - sc qR)) =
        c0 * pairE Lf Rf (sc qR) f β m t (sc (a t)) (fun x y => qR - ovR Rf x y 0 0) -
        pairE Lf Rf (sc qR) f β m t (sc (a t)) (fun x y => ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0)) := by
      simp only [pairE, ← integral_const_mul, ← integral_sub ((hint_avg _).const_mul c0) (hint_avg _)]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [avgPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hfrob : frob (ovL Lf x y - sc c0) (ovR Rf x y - sc qR) =
          c0 * (qR - ovR Rf x y 0 0) - ovL Lf x y 0 0 * (qR - ovR Rf x y 0 0) := by
        simp only [frob, sc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Fin.sum_univ_one]
        ring
      rw [hfrob]; ring
    rw [hsplit]
    have hdp := hden_pos t ht_cc (a t) hat_cc.1
    simp only [c0, cta]
    rw [div_mul_cancel₀ _ hdp.ne', sub_self]
  have hF_eq : Ft Lf Rf (sc qR) f β m 1 (sc 0) = Ft Lf Rf (sc qR) f β m 0 (sc (a 0)) := by
    have hpathF := thm_path_F h.shells f hΛ hβ hm
    rw [hApath_eq 0 ⟨le_rfl, zero_le_one⟩, hint_zero, mul_zero] at hpathF
    have hsc0 : sc (0 : ℝ) = (0 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [sc]
    rw [hsc0]
    linarith
  have hEV_diff : |EV1f Lf Rf (sc qR) f - EV0f Lf Rf (sc qR) f (sc (a 0))| ≤ 2 * epsBM IL IR β m := by
    obtain ⟨r, hr, heq⟩ := thm_path h.shells f hΛ hβ hm
    rw [hApath_eq 0 ⟨le_rfl, zero_le_one⟩, hint_zero, mul_zero, zero_add] at heq
    rw [heq]
    have heps_nn : 0 ≤ epsBM IL IR β m := le_trans (abs_nonneg r) hr
    linarith
  have ha0 : a 0 ∈ Icc 0 qL := ha_mem 0 ⟨le_rfl, zero_le_one⟩
  have hmono1 : EV0f Lf Rf (sc qR) f (sc qL) ≤ EV0f Lf Rf (sc qR) f (sc (a 0)) := by
    refine cor_monotone h.shells f (hsc_psd _ ha0.1) ?_
    have hsub : sc qL - sc (a 0) = sc (qL - a 0) := by
      ext i j; fin_cases i; fin_cases j; simp [sc]
    rw [hsub]
    exact hsc_psd _ (sub_nonneg.2 ha0.2)
  have hmono2 : EV0f Lf Rf (sc qR) f (sc (a 0)) ≤ EV0f Lf Rf (sc qR) f (sc 0) := by
    refine cor_monotone h.shells f (hsc_psd 0 le_rfl) ?_
    have hsub : sc (a 0) - sc 0 = sc (a 0) := by
      ext i j; fin_cases i; fin_cases j; simp [sc]
    rw [hsub]
    exact hsc_psd _ ha0.1
  exact ⟨hF_eq, hEV_diff, hmono1, hmono2⟩

set_option maxHeartbeats 2400000 in
/-- **`thm:char`** (characteristic representation, `k = 1`). If `c(t,0) ≥ 0` on `[0,1]`, there is
`a : [0,1] → [0, Q_L]` with `a(t) = ∫_t^1 c(s, a(s)) ds` (so `a` is absolutely continuous, `a(1) = 0`,
`a' = −c(t, a(t))` a.e.), and with `a* = a(0)`: `F(1,0) = F(0,a*)`, `|E V₁ − E V₀^{a*}| ≤ 2ε_{β,m}` and
`E V₀^{Q_L} ≤ E V₀^{a*} ≤ E V₀⁰`. -/
theorem thm_char {n p : ℕ} {Lf : IL → Mat n 1} {Rf : IR → Mat p 1} {qL qR : ℝ} (h : Scalar Lf Rf qL qR)
    (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ cta Lf Rf qR f β m t 0) :
    ∃ a : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc 0 qL) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t = ∫ s in t..1, cta Lf Rf qR f β m s (a s)) ∧
      Ft Lf Rf (sc qR) f β m 1 (sc 0) = Ft Lf Rf (sc qR) f β m 0 (sc (a 0)) ∧
      |EV1f Lf Rf (sc qR) f - EV0f Lf Rf (sc qR) f (sc (a 0))| ≤ 2 * epsBM IL IR β m ∧
      EV0f Lf Rf (sc qR) f (sc qL) ≤ EV0f Lf Rf (sc qR) f (sc (a 0)) ∧
      EV0f Lf Rf (sc qR) f (sc (a 0)) ≤ EV0f Lf Rf (sc qR) f (sc 0) := by
  obtain ⟨hsc_psd, hqL_pos, hden_pos, hpairE_cont, hcta_cont, hcta_le⟩ := scalar_strip h f hβ hm
  -- Solve `b(u) = ∫_0^u φ(s, b(s)) ds` with `φ(u, y) = cta(clamp(1-u), clamp(y))`
  let clamp1 : ℝ → ℝ := fun t => max 0 (min 1 t)
  let clampQ : ℝ → ℝ := fun y => max 0 (min qL y)
  have hclamp1_mem : ∀ t, clamp1 t ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclampQ_mem : ∀ y, clampQ y ∈ Icc 0 qL := fun y => ⟨le_max_left _ _, max_le hqL_pos.le (min_le_left _ _)⟩
  have hφ_cont : Continuous (fun p : ℝ × ℝ => cta Lf Rf qR f β m (clamp1 (1 - p.1)) (clampQ p.2)) := by
    have hmap : Continuous (fun p : ℝ × ℝ => (clamp1 (1 - p.1), clampQ p.2)) :=
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_fst))).prodMk
        (continuous_const.max (continuous_const.min continuous_snd))
    change Continuous ((fun p : ℝ × ℝ => cta Lf Rf qR f β m p.1 p.2) ∘
      fun p : ℝ × ℝ => (clamp1 (1 - p.1), clampQ p.2))
    exact hcta_cont.comp_continuous hmap fun p => ⟨hclamp1_mem _, hclampQ_mem _⟩
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcta_cont.abs
  have hbd (u y : ℝ) : |cta Lf Rf qR f β m (clamp1 u) (clampQ y)| ≤ R :=
    hR ⟨(clamp1 u,clampQ y),⟨hclamp1_mem _,hclampQ_mem _⟩,rfl⟩
  obtain ⟨b,hb_cont,hb_mem,hb_eq⟩ := peano_boundary hqL_pos.le
    ((abs_nonneg _).trans (hbd 0 0)) hφ_cont (fun u y => (abs_le.mp (hbd (1-u) y)).1)
    (fun u y => hcta_le _ (hclamp1_mem (1-u)) _ (hclampQ_mem y)) (fun u y hy => by
      rw [show clampQ y = 0 from max_eq_left ((min_le_right _ _).trans hy)]
      exact hc _ (hclamp1_mem _))
  let a : ℝ → ℝ := fun t => b (1 - t)
  have ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc 0 qL := fun t ht =>
    hb_mem (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  have ha_eq : ∀ t ∈ Icc (0 : ℝ) 1, a t = ∫ s in t..1, cta Lf Rf qR f β m s (a s) := fun t ht => by
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    have hbe := hb_eq (1 - t) h1t
    change a t = ∫ s in (0 : ℝ)..(1 - t), cta Lf Rf qR f β m (clamp1 (1 - s)) (clampQ (b s)) at hbe
    rw [hbe]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r => cta Lf Rf qR f β m (clamp1 (1 - (1 - r))) (clampQ (b (1 - r)))) (1 : ℝ) (a := (0 : ℝ)) (b := 1 - t)
    simp only [sub_zero, sub_sub_cancel] at hsub
    rw [hsub]
    rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht.1 hs.1.le, hs.2⟩
    have has_cc : a s ∈ Icc 0 qL := ha_mem s hs_cc
    have hc1 : clamp1 s = s := by
      simp only [clamp1, min_eq_right hs_cc.2, max_eq_right hs_cc.1]
    have hcQ : clampQ (b (1 - s)) = a s := by
      simp only [clampQ, a, min_eq_right has_cc.2, max_eq_right has_cc.1]
    rw [hc1, hcQ]
  exact ⟨a,ha_mem,ha_eq,char_of_solution h f hβ hm a (hb_cont.comp (continuous_const.sub continuous_id)) ha_mem ha_eq⟩

/-- On the boundary take a right derivative along a feasible ray.
Two-sided feasibility gives the ordinary derivative. -/
theorem prop_inner_feasible {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    (A B E : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hpos : ∀ s ∈ Icc (0:ℝ) s₀, (B + s • E).PosSemidef) :
    let C := fun B' : Matrix (Fin k) (Fin k) ℝ => Matrix.of fun x y : IL × IR =>
      (n : ℝ) * (t * frob (ovL Lf x y) (ovR Rf x y) + frob A (ovR Rf x y) + frob (ovL Lf x y) B')
    HasDerivWithinAt (fun s : ℝ => ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (C (B + s • E)))
      (β * n / 2 * ((1 + m) * (∫ ζ, avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) -
        m * ∫ ζ, avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B))) (Ici 0) 0 ∧
    ((∀ s ∈ Icc (-s₀) s₀, (B + s • E).PosSemidef) →

    HasDerivAt (fun s : ℝ => ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (C (B + s • E)))
      (β * n / 2 * ((1 + m) * (∫ ζ, avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) -
        m * ∫ ζ, avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B))) 0) := by
  intro C
  obtain ⟨hG_cd, hG1, hG2, hd2_eq⟩ := Fnest_shift_props f hβ hm
  set G : (IL × IR → ℝ) → ℝ := fun ζ => Fnest β m (ζ + f)
  let DE : Matrix (IL × IR) (IL × IR) ℝ := Matrix.of fun x y => (n : ℝ) * frob (ovL Lf x y) E
  have hC_shift : ∀ s : ℝ, C (B + s • E) = C B + s • DE := fun s => by
    ext x y
    simp only [C, DE, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      frob_add_right, frob_smul_right]
    ring
  have hCB_psd : (C B).PosSemidef := CtAB_posSemidef hS ht hA hB
  have : IsProbabilityMeasure (gaussCov (C B)) := by
    rw [gaussCov_eq_map_psdFactor hCB_psd]
    have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hCB_psd *ᵥ g) := by
      refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hright_line : ∀ (D : Matrix (IL × IR) (IL × IR) ℝ) (s₀ : ℝ), 0 < s₀ →
      (∀ s ∈ Icc (0 : ℝ) s₀, (C B + s • D).PosSemidef) →
      HasDerivWithinAt (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C B + s • D))
        (∫ ζ, (1 / 2) * ∑ x, ∑ y, D x y * dw β m (ζ + f) x y ∂gaussCov (C B)) (Ici 0) 0 := by
    intro D s₀ hs₀ hpsd
    let Clin : (Fin 1 → ℝ) →ₗ[ℝ] Matrix (IL × IR) (IL × IR) ℝ :=
      { toFun := fun v => v 0 • D
        map_add' := fun u v => by simp [add_smul]
        map_smul' := fun r v => by simp [mul_smul] }
    have hK : Convex ℝ {v : Fin 1 → ℝ | v 0 ∈ Icc 0 s₀} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hu hv ⊢
      exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
    have hd := (lem_interp G hG_cd ⟨1, hG1⟩ hG2 {v : Fin 1 → ℝ | v 0 ∈ Icc 0 s₀} hK (C B) Clin
      (fun v hv => hpsd (v 0) hv)).1 (fun _ => 0) ⟨le_rfl, hs₀.le⟩ (fun _ => 1)
      ⟨s₀, hs₀, fun s hs => by simpa using hs⟩
    dsimp only at hd
    have hfn : (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C B + Clin ((fun _ => 0) + s • fun _ => 1))) =
        fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C B + s • D) := funext fun s => by simp [Clin]
    have hC0 : C B + Clin (fun _ => 0) = C B := by simp [Clin]
    have hD : Clin (fun _ => 1) = D := by simp [Clin]
    rw [hfn, hC0, hD] at hd
    have hint_dw : ∀ x y, Integrable (fun ζ => dw β m (ζ + f) x y) (gaussCov (C B)) := fun x y => by
      have hcont : Continuous (fun ζ => dw β m (ζ + f) x y) := by
        simp_rw [← hd2_eq]; exact d2_continuous hG_cd x y
      exact (integrable_const (|β| * (1 + |m|))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact abs_dw_le β m (ζ + f) x y)
    have hEq : (1 / 2) * ∑ x, ∑ y, D x y * ∫ ζ, d2 G ζ x y ∂gaussCov (C B) =
        ∫ ζ, (1 / 2) * ∑ x, ∑ y, D x y * dw β m (ζ + f) x y ∂gaussCov (C B) := by
      simp_rw [hd2_eq, integral_const_mul]
      congr 1
      rw [integral_finsetSum Finset.univ fun x _ =>
        integrable_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul (D x y)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul (D x y)]
      exact Finset.sum_congr rfl fun y _ => (integral_const_mul (D x y) _).symm
    rwa [hEq] at hd
  have hval : ∫ ζ, (1 / 2) * ∑ x, ∑ y, DE x y * dw β m (ζ + f) x y ∂gaussCov (C B) =
      β * n / 2 * ((1 + m) * (∫ ζ, avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) -
        m * ∫ ζ, avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) := by
    have hwt_c : ∀ x, Continuous (fun ζ : IL × IR → ℝ => wt β m (ζ + f) x) := fun x =>
      (contDiff_wt β m x).continuous.comp (continuous_id.add continuous_const)
    have hpw_c : ∀ R, Continuous (fun ζ : IL × IR → ℝ => pw β m (ζ + f) R) := fun R =>
      (contDiff_pw β m R).continuous.comp (continuous_id.add continuous_const)
    have hom_c : ∀ R L, Continuous (fun ζ : IL × IR → ℝ => om β (ζ + f) R L) := fun R L =>
      (contDiff_om β R L).continuous.comp (continuous_id.add continuous_const)
    have hint_same : Integrable (fun ζ => avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E)) (gaussCov (C B)) := by
      have hc : Continuous (fun ζ => avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E)) :=
        continuous_finsetSum Finset.univ fun R _ => (hpw_c R).mul
          (continuous_finsetSum Finset.univ fun L1 _ => continuous_finsetSum Finset.univ fun L2 _ =>
            ((hom_c R L1).mul (hom_c R L2)).mul continuous_const)
      refine Integrable.of_bound hc.aestronglyMeasurable
        (∑ R : IR, ∑ L1 : IL, ∑ L2 : IL, |frob (QL - ovL Lf (L1, R) (L2, R)) E|) (Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs, avgSame]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => ?_)
      rw [abs_mul, abs_of_nonneg (pw_pos β m _ R).le]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pw_le_one β m _ R)).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L1 _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L2 _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (om_pos β _ R L1).le, abs_of_nonneg (om_pos β _ R L2).le]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (om_pos β _ R L2).le (om_le_one β _ R L1)).trans (om_le_one β _ R L2))
    have hint_pair : Integrable (fun ζ => avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E)) (gaussCov (C B)) := by
      have hc : Continuous (fun ζ => avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E)) :=
        continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ =>
          ((hwt_c x).mul (hwt_c y)).mul continuous_const
      refine Integrable.of_bound hc.aestronglyMeasurable
        (∑ x : IL × IR, ∑ y : IL × IR, |frob (QL - ovL Lf x y) E|) (Eventually.of_forall fun ζ => ?_)
      rw [Real.norm_eq_abs, avgPair]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg β m _ x), abs_of_nonneg (wt_nonneg β m _ y)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (wt_nonneg β m _ y) (wt_le_one β m _ x)).trans (wt_le_one β m _ y))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hint_same.const_mul _) (hint_pair.const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    have hcol := collect β m (ζ + f) (fun x y => DE x y)
    have hdiag : avgDiag β m (ζ + f) (fun x y => DE x y) = (n : ℝ) * frob QL E := by
      rw [avgDiag]
      have h1 : ∀ x : IL × IR, DE x x = (n : ℝ) * frob QL E := fun x => by
        have hov : ovL Lf x x = QL := by
          rw [ovL, cg, hS.hL x.1, smul_smul, inv_mul_cancel₀ (Nat.cast_pos (α := ℝ).2 hS.hn).ne', one_smul]
        simp only [DE, Matrix.of_apply, hov]
      simp_rw [h1, ← Finset.sum_mul, wt_sum, one_mul]
    have hsame : avgSame β m (ζ + f) (fun x y => DE x y) =
        (n : ℝ) * frob QL E - (n : ℝ) * avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) := by
      have hconst : avgSame β m (ζ + f) (fun _ _ => (n : ℝ) * frob QL E) = (n : ℝ) * frob QL E := by
        rw [avgSame]
        have hinner : ∀ R : IR, ∑ L1 : IL, ∑ L2 : IL,
            om β (ζ + f) R L1 * om β (ζ + f) R L2 * ((n : ℝ) * frob QL E) = (n : ℝ) * frob QL E := fun R => by
          have h1 : ∀ L1 : IL, ∑ L2 : IL, om β (ζ + f) R L1 * om β (ζ + f) R L2 * ((n : ℝ) * frob QL E) =
              om β (ζ + f) R L1 * ((n : ℝ) * frob QL E) := fun L1 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, om_sum, mul_one]
          simp_rw [h1, ← Finset.sum_mul, om_sum, one_mul]
        simp_rw [hinner, ← Finset.sum_mul, pw_sum, one_mul]
      rw [← hconst, avgSame, avgSame, avgSame, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [show (n : ℝ) * (pw β m (ζ + f) R * ∑ L, ∑ L', om β (ζ + f) R L * om β (ζ + f) R L' *
            frob (QL - ovL Lf (L, R) (L', R)) E) =
          pw β m (ζ + f) R * ((n : ℝ) * ∑ L, ∑ L', om β (ζ + f) R L * om β (ζ + f) R L' *
            frob (QL - ovL Lf (L, R) (L', R)) E) by ring, ← mul_sub]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L1 _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L2 _ => ?_
      simp only [DE, Matrix.of_apply, frob_sub_left]; ring
    have hpair : avgPair β m (ζ + f) (fun x y => DE x y) =
        (n : ℝ) * frob QL E - (n : ℝ) * avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) := by
      have hconst : avgPair β m (ζ + f) (fun _ _ => (n : ℝ) * frob QL E) = (n : ℝ) * frob QL E := by
        rw [avgPair]
        have h1 : ∀ x : IL × IR, ∑ y : IL × IR, wt β m (ζ + f) x * wt β m (ζ + f) y * ((n : ℝ) * frob QL E) =
            wt β m (ζ + f) x * ((n : ℝ) * frob QL E) := fun x => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, wt_sum, mul_one]
        simp_rw [h1, ← Finset.sum_mul, wt_sum, one_mul]
      rw [← hconst, avgPair, avgPair, avgPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [DE, Matrix.of_apply, frob_sub_left]; ring
    dsimp only
    rw [hcol, hdiag, hsame, hpair]; ring
  have hr0 := hright_line DE s₀ hs₀ (fun s hs => by
    rw [← hC_shift s]; exact CtAB_posSemidef hS ht hA (hpos s hs))
  rw [hval] at hr0
  have hr : HasDerivWithinAt (fun s : ℝ => ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (C (B + s • E)))
      (β * n / 2 * ((1 + m) * (∫ ζ, avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) -
        m * ∫ ζ, avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B))) (Ici 0) 0 := by
    have hfn : (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C B + s • DE)) =
        fun s : ℝ => ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (C (B + s • E)) := funext fun s => by rw [← hC_shift s]
    rwa [hfn] at hr0
  refine ⟨hr, ?_⟩
  intro hs_psd
  have hl0 := hright_line (-DE) s₀ hs₀ (fun s hs => by
    have hneg : C B + s • (-DE) = C (B + (-s) • E) := by rw [hC_shift (-s), neg_smul, smul_neg]
    rw [hneg]; exact CtAB_posSemidef hS ht hA (hs_psd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  have hneg_val : ∫ ζ, (1 / 2) * ∑ x, ∑ y, (-DE) x y * dw β m (ζ + f) x y ∂gaussCov (C B) =
      -(β * n / 2 * ((1 + m) * (∫ ζ, avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) -
        m * ∫ ζ, avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B))) := by
    rw [← hval, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [hneg_val] at hl0
  have hl : HasDerivWithinAt (fun s : ℝ => ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (C (B + (0 - s) • E)))
      (-(β * n / 2 * ((1 + m) * (∫ ζ, avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) -
        m * ∫ ζ, avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)))) (Ici 0) 0 := by
    have hfn : (fun s : ℝ => ∫ ζ, G ζ ∂gaussCov (C B + s • (-DE))) =
        fun s : ℝ => ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (C (B + (0 - s) • E)) := funext fun s => by
      have hneg : C B + s • (-DE) = C (B + (0 - s) • E) := by
        rw [zero_sub, hC_shift (-s), neg_smul, smul_neg]
      rw [hneg]
    rwa [hfn] at hl0
  exact hasDerivAt_of_right_left hr hl

/-- **`prop:inner`** (the `L`-side enrichment carries an inner term). With `C_{t,A,B} = n(t⟨Γ_L,Γ_R⟩_F +
⟨A,Γ_R⟩_F + ⟨Γ_L,B⟩_F)` and `F(t,A,B) = E G(ζ_{t,A,B} + f)`, for `t ≥ 0`, symmetric `E` and `B ≻ 0`:
`D_BF[E] = (βn/2)((1+m) E⟨⟨Q_L − Γ_L^{11'}, E⟩_F⟩_same − m E⟨⟨Q_L − Γ_L¹², E⟩_F⟩)`. -/
theorem prop_inner {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    (A B E : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosSemidef) (hB : B.PosDef) (hE : E.IsSymm) :
    let C := fun B' : Matrix (Fin k) (Fin k) ℝ => Matrix.of fun x y : IL × IR =>
      (n : ℝ) * (t * frob (ovL Lf x y) (ovR Rf x y) + frob A (ovR Rf x y) + frob (ovL Lf x y) B')
    HasDerivAt (fun s : ℝ => ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (C (B + s • E)))
      (β * n / 2 * ((1 + m) * (∫ ζ, avgSame β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B)) -
        m * ∫ ζ, avgPair β m (ζ + f) (fun x y => frob (QL - ovL Lf x y) E) ∂gaussCov (C B))) 0 := by
  obtain ⟨s₀, hs₀, hs_psd⟩ := posDef_add_smul_posSemidef hB hE
  exact (prop_inner_feasible hS f hβ hm ht A B E hA hB.posSemidef hs₀
    (fun s hs => hs_psd s ⟨by linarith [hs.1], hs.2⟩)).2 hs_psd

end Finite

private lemma integral_abs_gaussianReal_std :
    ∫ x : ℝ, |x| ∂ProbabilityTheory.gaussianReal 0 1 = √(2 / π) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have hpdf : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x • |x| =
      (√(2 * π))⁻¹ * (|x| * exp (-(x ^ 2) / 2)) := fun x => by
    simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    ring
  simp_rw [hpdf, integral_const_mul]
  have hint_pos : ∫ x in Ioi (0 : ℝ), x * exp (-(x ^ 2) / 2) = 1 := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -exp (-(t ^ 2) / 2)) (x * exp (-(x ^ 2) / 2)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have hsq := (hasDerivAt_pow 2 x).neg.div_const 2
        convert hsq using 1; ring
      have h2 := (h1.exp).neg
      convert h2 using 1; ring
    have htend : Tendsto (fun t : ℝ => -exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
        have hsq : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
        have hneg : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot := tendsto_neg_atTop_atBot.comp hsq
        convert hneg using 1; ext t; ring
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * exp (-(x ^ 2) / 2) := fun x hx =>
      mul_nonneg hx.le (exp_pos _).le
    have hcont : ContinuousOn (fun x : ℝ => x * exp (-(x ^ 2) / 2)) (Ioi 0) := (by fun_prop : Continuous _).continuousOn
    have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
    simpa using hI
  have hint_full : ∫ x : ℝ, |x| * exp (-(x ^ 2) / 2) = 2 := by
    have hIoi_eq : ∫ x in Ioi (0 : ℝ), |x| * exp (-(x ^ 2) / 2) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]]
      exact hint_pos
    have hIic_eq : ∫ x in (Ioi (0 : ℝ))ᶜ, |x| * exp (-(x ^ 2) / 2) = 1 := by
      have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := Set.compl_Ioi
      rw [hcompl, integral_Iic_eq_integral_Iio, ← MeasureTheory.integral_indicator measurableSet_Iio]
      have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hneg_eq : ∫ x : ℝ, (Iio (0 : ℝ)).indicator (fun y => |y| * exp (-(y ^ 2) / 2)) (-x) =
          ∫ x : ℝ, (Iio (0 : ℝ)).indicator (fun y => |y| * exp (-(y ^ 2) / 2)) x :=
        hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding _
      rw [← hneg_eq]
      have hind : (fun x : ℝ => (Iio (0 : ℝ)).indicator (fun y => |y| * exp (-(y ^ 2) / 2)) (-x)) =
          (Ioi (0 : ℝ)).indicator (fun x => |x| * exp (-(x ^ 2) / 2)) := funext fun x => by
        by_cases hx : 0 < x
        · have hx' : -x ∈ Iio (0 : ℝ) := by simp [Set.mem_Iio, hx]
          simp [Set.indicator_of_mem hx', Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
        · have hx' : -x ∉ Iio (0 : ℝ) := by simp [Set.mem_Iio, hx]
          simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi]
      exact hIoi_eq
    have hint_f : Integrable (fun x : ℝ => |x| * exp (-(x ^ 2) / 2)) volume := by
      have hIoi_int : IntegrableOn (fun x : ℝ => |x| * exp (-(x ^ 2) / 2)) (Ioi 0) volume := by
        have h1 : IntegrableOn (fun x : ℝ => x * exp (-(x ^ 2) / 2)) (Ioi 0) volume := by
          have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -exp (-(t ^ 2) / 2)) (x * exp (-(x ^ 2) / 2)) x := fun x _ => by
            have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
              have hsq := (hasDerivAt_pow 2 x).neg.div_const 2
              convert hsq using 1; ring
            have h2 := (h1.exp).neg
            convert h2 using 1; ring
          have htend : Tendsto (fun t : ℝ => -exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
              have hsq : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
                (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
              have hneg : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot := tendsto_neg_atTop_atBot.comp hsq
              convert hneg using 1; ext t; ring
            simpa using (Real.tendsto_exp_atBot.comp h1).neg
          exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx => mul_nonneg hx.le (exp_pos _).le) htend
        exact h1.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
      have hIio_int : IntegrableOn (fun x : ℝ => |x| * exp (-(x ^ 2) / 2)) (Ioi 0)ᶜ volume := by
        rw [Set.compl_Ioi, integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
        have h1 : Integrable ((Ioi (0 : ℝ)).indicator (fun x => |x| * exp (-(x ^ 2) / 2))) volume :=
          (integrable_indicator_iff measurableSet_Ioi).2 hIoi_int
        have h2 := h1.comp_neg
        have hind : (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun y => |y| * exp (-(y ^ 2) / 2)) (-x)) =
            (Iio (0 : ℝ)).indicator (fun x => |x| * exp (-(x ^ 2) / 2)) := funext fun x => by
          by_cases hx : x < 0
          · have hx' : -x ∈ Ioi (0 : ℝ) := by simp [Set.mem_Ioi, hx]
            simp [Set.indicator_of_mem hx', Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx)]
          · have hx' : -x ∉ Ioi (0 : ℝ) := by simp [Set.mem_Ioi, hx]
            simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hx)]
        rwa [hind] at h2
      rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
      exact hIoi_int.union hIio_int
    rw [← integral_add_compl measurableSet_Ioi hint_f, hIoi_eq, hIic_eq]
    norm_num
  rw [hint_full]
  have hpi : 0 < π := Real.pi_pos
  have hsq : ((√(2 * π))⁻¹ * 2) ^ 2 = (√(2 / π)) ^ 2 := by
    rw [mul_pow, inv_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp [hpi.ne']
  have h1 : 0 ≤ (√(2 * π))⁻¹ * 2 := by positivity
  have h2 : 0 ≤ √(2 / π) := sqrt_nonneg _
  nlinarith

private lemma integral_lincomb_gaussV {d : ℕ} (c : Fin d → ℝ) :
    ∫ g : Fin d → ℝ, (∑ i, c i * g i) ∂gaussV 1 = 0 := by
  have hint : ∀ i : Fin d, Integrable (fun g : Fin d → ℝ => c i * g i) (gaussV 1) := fun i => by
    have h1 : Integrable (fun g : Fin d → ℝ => g i) (gaussV 1) :=
      integrable_norm_gaussV.mono' (continuous_apply i).aestronglyMeasurable
        (Eventually.of_forall fun g => norm_le_pi_norm g i)
    exact h1.const_mul (c i)
  rw [integral_finsetSum Finset.univ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  have hmp : MeasurePreserving (fun g : Fin d → ℝ => g i) (gaussV 1) (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) i
  have h0 : ∫ g : Fin d → ℝ, g i ∂gaussV 1 = ∫ x : ℝ, x ∂ProbabilityTheory.gaussianReal 0 1 := by
    have h1 := integral_map (μ := gaussV (E := Fin d) 1) (φ := fun g : Fin d → ℝ => g i)
      (f := fun x : ℝ => x) (measurable_pi_apply i).aemeasurable continuous_id.aestronglyMeasurable
    rw [hmp.map_eq] at h1
    exact h1.symm
  rw [h0, ProbabilityTheory.integral_id_gaussianReal, mul_zero]

private lemma integral_abs_lincomb_gaussV {d : ℕ} (c : Fin d → ℝ) :
    ∫ g : Fin d → ℝ, |∑ i, c i * g i| ∂gaussV 1 = √(2 * (∑ i, (c i) ^ 2) / π) := by
  set s := √(∑ i, (c i) ^ 2)
  have hs_nn : 0 ≤ s := sqrt_nonneg _
  let M : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ i => c i
  let S : Matrix (Fin 1) (Fin 1) ℝ := sc s
  have hMMt : M * Mᵀ = sc (∑ i, (c i) ^ 2) := by
    ext a b; fin_cases a; fin_cases b
    simp only [M, sc, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, mul_one, pow_two]
  have hSSt : S * Sᵀ = sc (∑ i, (c i) ^ 2) := by
    ext a b; fin_cases a; fin_cases b
    simp only [S, sc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_one]
    change s * 1 * (s * 1) = (∑ i, (c i) ^ 2) * 1
    rw [mul_one, mul_one, ← pow_two, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hC_psd : (sc (∑ i, (c i) ^ 2)).PosSemidef := by
    rw [← hMMt]; exact gram_mul_transpose_psd M
  have hlaw : (gaussV (E := Fin d) 1).map (fun g => M *ᵥ g) = (gaussV (E := Fin 1) 1).map (fun z => S *ᵥ z) := by
    rw [gaussCov_eq_map_of_mul_transpose hC_psd M hMMt, ← gaussCov_eq_map_of_mul_transpose hC_psd S hSSt]
  have hM_meas : Measurable (fun g : Fin d → ℝ => M *ᵥ g) :=
    measurable_pi_iff.2 fun _ => by simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hS_meas : Measurable (fun z : Fin 1 → ℝ => S *ᵥ z) :=
    measurable_pi_iff.2 fun _ => by simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hcont : Continuous (fun v : Fin 1 → ℝ => |v 0|) := (continuous_apply 0).abs
  have heq : ∫ g : Fin d → ℝ, |(M *ᵥ g) 0| ∂gaussV 1 = ∫ z : Fin 1 → ℝ, |(S *ᵥ z) 0| ∂gaussV 1 := by
    rw [← integral_map hM_meas.aemeasurable hcont.aestronglyMeasurable, hlaw,
      integral_map hS_meas.aemeasurable hcont.aestronglyMeasurable]
  have hL : ∀ g : Fin d → ℝ, (M *ᵥ g) 0 = ∑ i, c i * g i := fun g => by
    simp [M, Matrix.mulVec, dotProduct]
  have hR : ∀ z : Fin 1 → ℝ, |(S *ᵥ z) 0| = s * |z 0| := fun z => by
    simp [S, sc, Matrix.mulVec, dotProduct, abs_mul, abs_of_nonneg hs_nn]
  simp_rw [hL, hR] at heq
  rw [heq, integral_const_mul]
  have hmp : MeasurePreserving (fun z : Fin 1 → ℝ => z 0) (gaussV 1) (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1) 0
  have hstd : ∫ z : Fin 1 → ℝ, |z 0| ∂gaussV 1 = ∫ x : ℝ, |x| ∂ProbabilityTheory.gaussianReal 0 1 := by
    have h1 := integral_map (μ := gaussV (E := Fin 1) 1) (φ := fun z : Fin 1 → ℝ => z 0)
      (f := abs) (measurable_pi_apply 0).aemeasurable continuous_abs.aestronglyMeasurable
    rw [hmp.map_eq] at h1
    exact h1.symm
  rw [hstd, integral_abs_gaussianReal_std]
  rw [← sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1; ring

set_option maxHeartbeats 800000 in
/-- **`prop:fourpoint`** (a four-point example). `k = 1`, `Q_L = Q_R = 1`, `I_L = {±L₀}`, `I_R = {R₁, R₂}` with
`ρ = Γ_R^{R₁R₂} ∈ (−1,1)`, `f(±L₀,R₁) = ±B`, `f(±L₀,R₂) = ∓B`. As `B → ∞`, for every `a ≥ 0`:
`E V₁ = B − √(n(1+ρ)/π) + o(1)`, `E V₀^a = B − √(n(2 + a(1−ρ))/π) + o(1)`, and `c(t,a) → −1` for all `t`, `a`,
`β`, `m`. (`I_L` and `I_R` are indexed by `Bool`.) -/
theorem prop_fourpoint {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (L₀ : Mat n 1) (hL₀ : OnShell (n : ℝ) 1 L₀)
    (R₁ R₂ : Mat p 1) (hR₁ : OnShell (p : ℝ) 1 R₁) (hR₂ : OnShell (p : ℝ) 1 R₂)
    (hρ : cg (p : ℝ) R₁ R₂ 0 0 ∈ Ioo (-1 : ℝ) 1) :
    let ρ := cg (p : ℝ) R₁ R₂ 0 0
    let Lf : Bool → Mat n 1 := fun s => if s then L₀ else -L₀
    let Rf : Bool → Mat p 1 := fun r => if r then R₁ else R₂
    let fB : ℝ → Bool × Bool → ℝ := fun B x => (if x.1 then B else -B) * (if x.2 then 1 else -1)
    Tendsto (fun B => EV1f Lf Rf (sc 1) (fB B) - (B - √(n * (1 + ρ) / π))) atTop (𝓝 0) ∧
    (∀ a ≥ 0, Tendsto (fun B => EV0f Lf Rf (sc 1) (fB B) (sc a) - (B - √(n * (2 + a * (1 - ρ)) / π)))
      atTop (𝓝 0)) ∧
    (∀ a ≥ 0, √(n / π) * (√(2 + a * (1 - ρ)) - √(1 + ρ)) > 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ a ≥ 0, ∀ β > 0, ∀ m > 0,
      Tendsto (fun B => cta Lf Rf 1 (fB B) β m t a) atTop (𝓝 (-1))) := by
  intro ρ Lf Rf fB
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hρ_sq : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hovL_eq : ∀ x y : Bool × Bool, ovL Lf x y 0 0 = if x.1 = y.1 then 1 else -1 := fun x y => by
    have hL0 : cg (n : ℝ) L₀ L₀ 0 0 = 1 := by
      rw [cg, hL₀, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.one_apply_eq]
      simp [inv_mul_cancel₀ hn_pos.ne']
    have hL0_neg1 : cg (n : ℝ) L₀ (-L₀) 0 0 = -1 := by
      rw [cg, Matrix.mul_neg, smul_neg, Matrix.neg_apply]; exact congrArg Neg.neg hL0
    have hL0_neg2 : cg (n : ℝ) (-L₀) L₀ 0 0 = -1 := by
      rw [cg, Matrix.transpose_neg, Matrix.neg_mul, smul_neg, Matrix.neg_apply]; exact congrArg Neg.neg hL0
    have hL0_neg3 : cg (n : ℝ) (-L₀) (-L₀) 0 0 = 1 := by
      rw [cg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hL0
    rcases x with ⟨s1, r1⟩; rcases y with ⟨s2, r2⟩
    cases s1 <;> cases s2 <;> simp [ovL, Lf, hL0, hL0_neg1, hL0_neg2, hL0_neg3]
  have hovR_eq : ∀ x y : Bool × Bool, ovR Rf x y 0 0 = if x.2 = y.2 then 1 else ρ := fun x y => by
    have hsym : cg (p : ℝ) R₂ R₁ 0 0 = ρ := by
      simp only [ρ, cg, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hR1 : cg (p : ℝ) R₁ R₁ 0 0 = 1 := by
      rw [cg, hR₁, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.one_apply_eq]
      simp [inv_mul_cancel₀ hp_pos.ne']
    have hR2 : cg (p : ℝ) R₂ R₂ 0 0 = 1 := by
      rw [cg, hR₂, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.one_apply_eq]
      simp [inv_mul_cancel₀ hp_pos.ne']
    rcases x with ⟨s1, r1⟩; rcases y with ⟨s2, r2⟩
    cases r1 <;> cases r2 <;> simp [ovR, Rf, hR1, hR2, ρ, hsym]
  have hVmm_bool : ∀ H : Bool × Bool → ℝ,
      Vmm H = min (max (H (true, true)) (H (false, true))) (max (H (true, false)) (H (false, false))) := fun H => by
    simp only [Vmm]
    have hsup : ∀ r : Bool, Finset.univ.sup' Finset.univ_nonempty (fun s : Bool => H (s, r)) =
        max (H (true, r)) (H (false, r)) := fun r => by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun s _ => by cases s <;> simp
      · exact max_le (Finset.le_sup' (fun s : Bool => H (s, r)) (Finset.mem_univ true))
          (Finset.le_sup' (fun s : Bool => H (s, r)) (Finset.mem_univ false))
    simp_rw [hsup]
    apply le_antisymm
    · exact le_min (Finset.inf'_le (fun r : Bool => max (H (true, r)) (H (false, r))) (Finset.mem_univ true))
        (Finset.inf'_le (fun r : Bool => max (H (true, r)) (H (false, r))) (Finset.mem_univ false))
    · refine Finset.le_inf' _ _ fun r _ => by cases r <;> simp
  have hmax_abs : ∀ u : ℝ, max u (-u) = |u| := fun _ => abs_eq_max_neg.symm
  have hmin_eq : ∀ u v : ℝ, min u v = (u + v) / 2 - |u - v| / 2 := fun u v => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `EV1f Lf Rf (sc 1) (fB B) - (B - √(n * (1 + ρ) / π)) → 0`
    let M1 : Matrix (Bool × Bool) (Fin 2) ℝ := Matrix.of fun x j =>
      (if x.1 then (1 : ℝ) else -1) * √(n : ℝ) *
        if x.2 then (if j = 0 then 1 else 0) else (if j = 0 then ρ else √(1 - ρ ^ 2))
    have hM1M1t : M1 * M1ᵀ = CtA Lf Rf (sc 1) 1 0 := by
      ext ⟨s1, r1⟩ ⟨s2, r2⟩
      simp only [M1, CtA, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        frob, Fin.sum_univ_one, Matrix.zero_apply, sub_self, zero_mul, add_zero, one_mul,
        hovL_eq, hovR_eq]
      cases s1 <;> cases s2 <;> cases r1 <;> cases r2 <;>
        simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Fin.isValue, Fin.reduceEq,
          mul_one, mul_zero, add_zero, neg_mul, one_mul, mul_neg, neg_neg] <;>
        ((try ring_nf); simp only [sq_sqrt hn_pos.le, sq_sqrt hρ_sq]; try ring)
    have hC1_psd : (CtA Lf Rf (sc 1) 1 0).PosSemidef := by
      rw [← hM1M1t]; exact gram_mul_transpose_psd M1
    have hlaw1 : gaussCov (CtA Lf Rf (sc 1) 1 0) = (gaussV (E := Fin 2) 1).map (fun g => M1 *ᵥ g) :=
      (gaussCov_eq_map_of_mul_transpose hC1_psd M1 hM1M1t).symm
    have hM1_meas : Measurable (fun g : Fin 2 → ℝ => M1 *ᵥ g) :=
      measurable_pi_iff.2 fun _ => by simp only [Matrix.mulVec, dotProduct]; fun_prop
    set a1 : (Fin 2 → ℝ) → ℝ := fun g => √(n : ℝ) * g 0
    set a2 : (Fin 2 → ℝ) → ℝ := fun g => √(n : ℝ) * (ρ * g 0 + √(1 - ρ ^ 2) * g 1)
    have hV1_eq : ∀ B : ℝ, EV1f Lf Rf (sc 1) (fB B) - (B - √(n * (1 + ρ) / π)) =
        ∫ g : Fin 2 → ℝ, (min |a1 g + B| |a2 g - B| - (B + min (a1 g) (-a2 g))) ∂gaussV 1 := by
      intro B
      have hEV1 : EV1f Lf Rf (sc 1) (fB B) = ∫ g : Fin 2 → ℝ, min |a1 g + B| |a2 g - B| ∂gaussV 1 := by
        rw [EV1f, hlaw1, integral_map hM1_meas.aemeasurable
          (continuous_Vmm_of_continuous (F := fun ζ => ζ + fB B) fun x => (continuous_apply x).add continuous_const).aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        dsimp only; rw [hVmm_bool]
        have hTT : (M1 *ᵥ g + fB B) (true, true) = a1 g + B := by
          simp [M1, fB, a1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hFT : (M1 *ᵥ g + fB B) (false, true) = -(a1 g + B) := by
          simp [M1, fB, a1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hTF : (M1 *ᵥ g + fB B) (true, false) = a2 g - B := by
          simp [M1, fB, a2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hFF : (M1 *ᵥ g + fB B) (false, false) = -(a2 g - B) := by
          simp [M1, fB, a2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [hTT, hFT, hTF, hFF, hmax_abs, hmax_abs]
      have hmin_int : ∫ g : Fin 2 → ℝ, (B + min (a1 g) (-a2 g)) ∂gaussV 1 = B - √(n * (1 + ρ) / π) := by
        let c1 : Fin 2 → ℝ := fun i => if i = 0 then √(n : ℝ) * (1 - ρ) / 2 else -√(n : ℝ) * √(1 - ρ ^ 2) / 2
        let c2 : Fin 2 → ℝ := fun i => if i = 0 then √(n : ℝ) * (1 + ρ) else √(n : ℝ) * √(1 - ρ ^ 2)
        have hsplit : ∀ g : Fin 2 → ℝ, B + min (a1 g) (-a2 g) =
            B + (∑ i : Fin 2, c1 i * g i) - (1 / 2) * |∑ i : Fin 2, c2 i * g i| := fun g => by
          rw [hmin_eq]
          simp only [c1, c2, a1, a2, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq]
          have h1 : √(n : ℝ) * g 0 - -(√(n : ℝ) * (ρ * g 0 + √(1 - ρ ^ 2) * g 1)) =
              √(n : ℝ) * (1 + ρ) * g 0 + √(n : ℝ) * √(1 - ρ ^ 2) * g 1 := by ring
          rw [h1]; ring
        simp_rw [hsplit]
        have hint1 : Integrable (fun g : Fin 2 → ℝ => ∑ i : Fin 2, c1 i * g i) (gaussV 1) :=
          integrable_finsetSum Finset.univ fun i _ =>
            (integrable_norm_gaussV.mono' (continuous_apply i).aestronglyMeasurable
              (Eventually.of_forall fun g => norm_le_pi_norm g i)).const_mul _
        have hint2 : Integrable (fun g : Fin 2 → ℝ => (1 / 2) * |∑ i : Fin 2, c2 i * g i|) (gaussV 1) :=
          ((integrable_finsetSum Finset.univ fun i _ =>
            (integrable_norm_gaussV.mono' (continuous_apply i).aestronglyMeasurable
              (Eventually.of_forall fun g => norm_le_pi_norm g i)).const_mul _).abs).const_mul _
        have hint_add : Integrable (fun g : Fin 2 → ℝ => B + ∑ i : Fin 2, c1 i * g i) (gaussV 1) :=
          (integrable_const B).add hint1
        rw [integral_sub hint_add hint2, integral_add (integrable_const B) hint1,
          integral_const, probReal_univ, one_smul, integral_lincomb_gaussV c1, add_zero, integral_const_mul,
          integral_abs_lincomb_gaussV c2]
        have hsum_sq : ∑ i : Fin 2, (c2 i) ^ 2 = 2 * n * (1 + ρ) := by
          simp only [c2, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_pow,
            sq_sqrt hn_pos.le, sq_sqrt hρ_sq]
          ring
        rw [hsum_sq]
        have hrt : (1 / 2) * √(2 * (2 * (n : ℝ) * (1 + ρ)) / π) = √((n : ℝ) * (1 + ρ) / π) := by
          have h1 : 2 * (2 * (n : ℝ) * (1 + ρ)) / π = 4 * ((n : ℝ) * (1 + ρ) / π) := by ring
          rw [h1, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num]; ring
        rw [hrt]
      have hint_V1 : Integrable (fun g : Fin 2 → ℝ => min |a1 g + B| |a2 g - B|) (gaussV 1) := by
        have hcont : Continuous (fun g : Fin 2 → ℝ => min |a1 g + B| |a2 g - B|) := by
          simp only [a1, a2]; fun_prop
        have hdom : Integrable (fun g : Fin 2 → ℝ => √(n : ℝ) * ‖g‖ + |B|) (gaussV 1) :=
          (integrable_norm_gaussV.const_mul _).add (integrable_const _)
        refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))]
        calc min |a1 g + B| |a2 g - B|
            ≤ |a1 g + B| := min_le_left _ _
          _ ≤ |a1 g| + |B| := abs_add_le _ _
          _ ≤ √(n : ℝ) * ‖g‖ + |B| := by
              simp only [a1, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
              gcongr; exact norm_le_pi_norm g 0
      have hint_min : Integrable (fun g : Fin 2 → ℝ => B + min (a1 g) (-a2 g)) (gaussV 1) := by
        have hcont : Continuous (fun g : Fin 2 → ℝ => B + min (a1 g) (-a2 g)) := by
          simp only [a1, a2]; fun_prop
        have hdom : Integrable (fun g : Fin 2 → ℝ => |B| + √(n : ℝ) * ‖g‖ + √(n : ℝ) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖) (gaussV 1) :=
          ((integrable_const _).add (integrable_norm_gaussV.const_mul _)).add (integrable_norm_gaussV.const_mul _)
        refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs]
        have ha1 : |a1 g| ≤ √(n : ℝ) * ‖g‖ := by
          simp only [a1, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g 0) (sqrt_nonneg _)
        have ha2 : |a2 g| ≤ √(n : ℝ) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
          simp only [a2, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          calc √(n : ℝ) * |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
              ≤ √(n : ℝ) * (|ρ| * |g 0| + √(1 - ρ ^ 2) * |g 1|) := by
                gcongr
                calc |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
                    ≤ |ρ * g 0| + |√(1 - ρ ^ 2) * g 1| := abs_add_le _ _
                  _ = |ρ| * |g 0| + √(1 - ρ ^ 2) * |g 1| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
            _ ≤ √(n : ℝ) * (|ρ| * ‖g‖ + √(1 - ρ ^ 2) * ‖g‖) := by
                gcongr
                · exact norm_le_pi_norm g 0
                · exact norm_le_pi_norm g 1
            _ = √(n : ℝ) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by ring
        have hmin_abs : |min (a1 g) (-a2 g)| ≤ |a1 g| + |a2 g| := by
          rcases le_total (a1 g) (-a2 g) with h | h
          · rw [min_eq_left h]; linarith [abs_nonneg (a2 g)]
          · rw [min_eq_right h, abs_neg]; linarith [abs_nonneg (a1 g)]
        linarith [abs_add_le B (min (a1 g) (-a2 g))]
      rw [hEV1, ← hmin_int, integral_sub hint_V1 hint_min]
    simp_rw [hV1_eq]
    have hzero : (0 : ℝ) = ∫ _ : Fin 2 → ℝ, (0 : ℝ) ∂gaussV 1 := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun g : Fin 2 → ℝ => 2 * √(n : ℝ) * (1 + |ρ| + √(1 - ρ ^ 2)) * ‖g‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun B => (by simp only [a1, a2]; fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with B hB
      filter_upwards with g
      rw [Real.norm_eq_abs]
      have h1 : |(|a1 g + B| - (a1 g + B))| ≤ 2 * |a1 g| := by
        rcases le_total 0 (a1 g + B) with h | h
        · rw [abs_of_nonneg h, sub_self, abs_zero]; positivity
        · rw [abs_of_nonpos h]; rw [show -(a1 g + B) - (a1 g + B) = -2 * (a1 g + B) by ring,
            abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonpos h]
          linarith [neg_le_abs (a1 g)]
      have h2 : |(|a2 g - B| - (-a2 g + B))| ≤ 2 * |a2 g| := by
        rcases le_total 0 (B - a2 g) with h | h
        · rw [abs_sub_comm (a2 g) B, abs_of_nonneg h]; rw [show B - a2 g - (-a2 g + B) = 0 by ring, abs_zero]; positivity
        · rw [abs_sub_comm (a2 g) B, abs_of_nonpos h]; rw [show -(B - a2 g) - (-a2 g + B) = 2 * (a2 g - B) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith)]
          linarith [le_abs_self (a2 g)]
      have hmin_diff : |min |a1 g + B| |a2 g - B| - (B + min (a1 g) (-a2 g))| ≤ 2 * |a1 g| + 2 * |a2 g| := by
        have hBm : B + min (a1 g) (-a2 g) = min (a1 g + B) (-a2 g + B) := by
          rw [add_min]; congr 1 <;> ring
        rw [hBm]
        have hlip : ∀ x1 y1 x2 y2 : ℝ, |min x1 y1 - min x2 y2| ≤ |x1 - x2| + |y1 - y2| := fun x1 y1 x2 y2 => by
          rw [abs_le]
          constructor
          · rcases le_total x1 y1 with h | h
            · rw [min_eq_left h]; linarith [min_le_left x2 y2, neg_le_abs (x1 - x2), abs_nonneg (y1 - y2)]
            · rw [min_eq_right h]; linarith [min_le_right x2 y2, neg_le_abs (y1 - y2), abs_nonneg (x1 - x2)]
          · rcases le_total x2 y2 with h | h
            · rw [min_eq_left h]; linarith [min_le_left x1 y1, le_abs_self (x1 - x2), abs_nonneg (y1 - y2)]
            · rw [min_eq_right h]; linarith [min_le_right x1 y1, le_abs_self (y1 - y2), abs_nonneg (x1 - x2)]
        exact le_trans (hlip _ _ _ _) (add_le_add h1 h2)
      have ha1 : |a1 g| ≤ √(n : ℝ) * ‖g‖ := by
        simp only [a1, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g 0) (sqrt_nonneg _)
      have ha2 : |a2 g| ≤ √(n : ℝ) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
        simp only [a2, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        calc √(n : ℝ) * |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
            ≤ √(n : ℝ) * (|ρ| * ‖g‖ + √(1 - ρ ^ 2) * ‖g‖) := by
              gcongr
              calc |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
                  ≤ |ρ * g 0| + |√(1 - ρ ^ 2) * g 1| := abs_add_le _ _
                _ = |ρ| * |g 0| + √(1 - ρ ^ 2) * |g 1| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
                _ ≤ |ρ| * ‖g‖ + √(1 - ρ ^ 2) * ‖g‖ := by
                    gcongr
                    · exact norm_le_pi_norm g 0
                    · exact norm_le_pi_norm g 1
          _ = √(n : ℝ) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by ring
      linarith
    · exact integrable_norm_gaussV.const_mul _
    · filter_upwards with g
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max |a1 g| |a2 g|)] with B hB
      have hB1 : 0 ≤ a1 g + B := by linarith [neg_le_abs (a1 g), le_max_left |a1 g| |a2 g|]
      have hB2 : a2 g - B ≤ 0 := by linarith [le_abs_self (a2 g), le_max_right |a1 g| |a2 g|]
      rw [abs_of_nonneg hB1, abs_of_nonpos hB2, add_min]
      have h1 : B + a1 g = a1 g + B := add_comm _ _
      have h2 : B + -a2 g = -(a2 g - B) := by ring
      rw [h1, h2, sub_self]
  · -- Part 2: `EV0f Lf Rf (sc 1) (fB B) (sc a) - (B - √(n * (2 + a * (1 - ρ)) / π)) → 0`
    intro a ha
    let M0 : Matrix (Bool × Bool) (Fin 3) ℝ := Matrix.of fun x j =>
      if j = 2 then (if x.1 then √(n : ℝ) else -√(n : ℝ))
      else √((n : ℝ) * a) *
        if x.2 then (if j = 0 then 1 else 0) else (if j = 0 then ρ else √(1 - ρ ^ 2))
    have hM0M0t : M0 * M0ᵀ = CtA Lf Rf (sc 1) 0 (sc a) := by
      ext ⟨s1, r1⟩ ⟨s2, r2⟩
      simp only [M0, CtA, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        frob, Fin.sum_univ_one, sc, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        zero_mul, zero_add, sub_zero, one_mul, hovL_eq, hovR_eq]
      cases s1 <;> cases s2 <;> cases r1 <;> cases r2 <;>
        simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Fin.isValue, Fin.zero_eta,
          Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add, neg_mul, one_mul, mul_neg, neg_neg] <;>
        (ring_nf; simp only [sq_sqrt hn_pos.le, sq_sqrt (mul_nonneg hn_pos.le ha), sq_sqrt hρ_sq]; ring)
    have hC0_psd : (CtA Lf Rf (sc 1) 0 (sc a)).PosSemidef := by
      rw [← hM0M0t]; exact gram_mul_transpose_psd M0
    have hlaw0 : gaussCov (CtA Lf Rf (sc 1) 0 (sc a)) = (gaussV (E := Fin 3) 1).map (fun g => M0 *ᵥ g) :=
      (gaussCov_eq_map_of_mul_transpose hC0_psd M0 hM0M0t).symm
    have hM0_meas : Measurable (fun g : Fin 3 → ℝ => M0 *ᵥ g) :=
      measurable_pi_iff.2 fun _ => by simp only [Matrix.mulVec, dotProduct]; fun_prop
    set G1 : (Fin 3 → ℝ) → ℝ := fun g => √((n : ℝ) * a) * g 0
    set G2 : (Fin 3 → ℝ) → ℝ := fun g => √((n : ℝ) * a) * (ρ * g 0 + √(1 - ρ ^ 2) * g 1)
    set b0 : (Fin 3 → ℝ) → ℝ := fun g => √(n : ℝ) * g 2
    have hV0_eq : ∀ B : ℝ, EV0f Lf Rf (sc 1) (fB B) (sc a) - (B - √(n * (2 + a * (1 - ρ)) / π)) =
        ∫ g : Fin 3 → ℝ, (min (G1 g + |b0 g + B|) (G2 g + |b0 g - B|) -
          (B + min (G1 g + b0 g) (G2 g - b0 g))) ∂gaussV 1 := by
      intro B
      have hEV0 : EV0f Lf Rf (sc 1) (fB B) (sc a) =
          ∫ g : Fin 3 → ℝ, min (G1 g + |b0 g + B|) (G2 g + |b0 g - B|) ∂gaussV 1 := by
        rw [EV0f, hlaw0, integral_map hM0_meas.aemeasurable
          (continuous_Vmm_of_continuous (F := fun ζ => ζ + fB B) fun x => (continuous_apply x).add continuous_const).aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        dsimp only; rw [hVmm_bool]
        have hTT : (M0 *ᵥ g + fB B) (true, true) = G1 g + (b0 g + B) := by
          simp [M0, fB, G1, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        have hFT : (M0 *ᵥ g + fB B) (false, true) = G1 g + -(b0 g + B) := by
          simp [M0, fB, G1, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        have hTF : (M0 *ᵥ g + fB B) (true, false) = G2 g + (b0 g - B) := by
          simp [M0, fB, G2, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        have hFF : (M0 *ᵥ g + fB B) (false, false) = G2 g + -(b0 g - B) := by
          simp [M0, fB, G2, b0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        rw [hTT, hFT, hTF, hFF, ← add_max, ← add_max, hmax_abs, hmax_abs]
      have hmin_int : ∫ g : Fin 3 → ℝ, (B + min (G1 g + b0 g) (G2 g - b0 g)) ∂gaussV 1 =
          B - √(n * (2 + a * (1 - ρ)) / π) := by
        let cL : Fin 3 → ℝ := fun i =>
          if i = 0 then √((n : ℝ) * a) * (1 + ρ) / 2
          else if i = 1 then √((n : ℝ) * a) * √(1 - ρ ^ 2) / 2 else 0
        let cD : Fin 3 → ℝ := fun i =>
          if i = 0 then √((n : ℝ) * a) * (1 - ρ)
          else if i = 1 then -√((n : ℝ) * a) * √(1 - ρ ^ 2) else 2 * √(n : ℝ)
        have hsplit : ∀ g : Fin 3 → ℝ, B + min (G1 g + b0 g) (G2 g - b0 g) =
            B + (∑ i : Fin 3, cL i * g i) - (1 / 2) * |∑ i : Fin 3, cD i * g i| := fun g => by
          rw [hmin_eq]
          simp only [cL, cD, G1, G2, b0, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq]
          have h1 : G1 g + b0 g - (G2 g - b0 g) =
              √((n : ℝ) * a) * (1 - ρ) * g 0 + -(√((n : ℝ) * a) * √(1 - ρ ^ 2)) * g 1 + 2 * √(n : ℝ) * g 2 := by
            simp only [G1, G2, b0]; ring
          have h2 : √((n : ℝ) * a) * g 0 + √(n : ℝ) * g 2 -
              (√((n : ℝ) * a) * (ρ * g 0 + √(1 - ρ ^ 2) * g 1) - √(n : ℝ) * g 2) =
              √((n : ℝ) * a) * (1 - ρ) * g 0 + -(√((n : ℝ) * a) * √(1 - ρ ^ 2)) * g 1 + 2 * √(n : ℝ) * g 2 := by
            ring
          rw [h2]; ring
        simp_rw [hsplit]
        have hint1 : Integrable (fun g : Fin 3 → ℝ => ∑ i : Fin 3, cL i * g i) (gaussV 1) :=
          integrable_finsetSum Finset.univ fun i _ =>
            (integrable_norm_gaussV.mono' (continuous_apply i).aestronglyMeasurable
              (Eventually.of_forall fun g => norm_le_pi_norm g i)).const_mul _
        have hint2 : Integrable (fun g : Fin 3 → ℝ => (1 / 2) * |∑ i : Fin 3, cD i * g i|) (gaussV 1) :=
          ((integrable_finsetSum Finset.univ fun i _ =>
            (integrable_norm_gaussV.mono' (continuous_apply i).aestronglyMeasurable
              (Eventually.of_forall fun g => norm_le_pi_norm g i)).const_mul _).abs).const_mul _
        have hint_add : Integrable (fun g : Fin 3 → ℝ => B + ∑ i : Fin 3, cL i * g i) (gaussV 1) :=
          (integrable_const B).add hint1
        rw [integral_sub hint_add hint2, integral_add (integrable_const B) hint1,
          integral_const, probReal_univ, one_smul, integral_lincomb_gaussV cL, add_zero, integral_const_mul,
          integral_abs_lincomb_gaussV cD]
        have hsum_sq : ∑ i : Fin 3, (cD i) ^ 2 = 2 * n * (2 + a * (1 - ρ)) := by
          simp only [cD, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq, neg_mul, neg_sq, mul_pow,
            sq_sqrt hn_pos.le, sq_sqrt (mul_nonneg hn_pos.le ha), sq_sqrt hρ_sq]
          ring
        rw [hsum_sq]
        have hrt : (1 / 2) * √(2 * (2 * (n : ℝ) * (2 + a * (1 - ρ))) / π) =
            √((n : ℝ) * (2 + a * (1 - ρ)) / π) := by
          have h1 : 2 * (2 * (n : ℝ) * (2 + a * (1 - ρ))) / π = 4 * ((n : ℝ) * (2 + a * (1 - ρ)) / π) := by ring
          rw [h1, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by norm_num]; ring
        rw [hrt]
      have hint_V0 : Integrable (fun g : Fin 3 → ℝ => min (G1 g + |b0 g + B|) (G2 g + |b0 g - B|)) (gaussV 1) := by
        have hcont : Continuous (fun g : Fin 3 → ℝ => min (G1 g + |b0 g + B|) (G2 g + |b0 g - B|)) := by
          simp only [G1, G2, b0]; fun_prop
        have hdom : Integrable (fun g : Fin 3 → ℝ =>
            (√((n : ℝ) * a) * (1 + |ρ| + √(1 - ρ ^ 2)) + √(n : ℝ)) * ‖g‖ + |B|) (gaussV 1) :=
          (integrable_norm_gaussV.const_mul _).add (integrable_const _)
        refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs]
        have hG1 : |G1 g| ≤ √((n : ℝ) * a) * ‖g‖ := by
          simp only [G1, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g 0) (sqrt_nonneg _)
        have hG2 : |G2 g| ≤ √((n : ℝ) * a) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
          simp only [G2, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          calc √((n : ℝ) * a) * |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
              ≤ √((n : ℝ) * a) * (|ρ| * ‖g‖ + √(1 - ρ ^ 2) * ‖g‖) := by
                gcongr
                calc |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
                    ≤ |ρ * g 0| + |√(1 - ρ ^ 2) * g 1| := abs_add_le _ _
                  _ = |ρ| * |g 0| + √(1 - ρ ^ 2) * |g 1| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
                  _ ≤ |ρ| * ‖g‖ + √(1 - ρ ^ 2) * ‖g‖ := by
                      gcongr
                      · exact norm_le_pi_norm g 0
                      · exact norm_le_pi_norm g 1
            _ = √((n : ℝ) * a) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by ring
        have hb0 : |b0 g| ≤ √(n : ℝ) * ‖g‖ := by
          simp only [b0, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g 2) (sqrt_nonneg _)
        have hbd1 : abs (G1 g + |b0 g + B|) ≤ |G1 g| + |b0 g| + |B| := by
          calc abs (G1 g + |b0 g + B|) ≤ |G1 g| + abs |b0 g + B| := abs_add_le _ _
            _ = |G1 g| + |b0 g + B| := by rw [abs_abs]
            _ ≤ |G1 g| + (|b0 g| + |B|) := by linarith [abs_add_le (b0 g) B]
            _ = |G1 g| + |b0 g| + |B| := by ring
        have hbd2 : abs (G2 g + |b0 g - B|) ≤ |G2 g| + |b0 g| + |B| := by
          calc abs (G2 g + |b0 g - B|) ≤ |G2 g| + abs |b0 g - B| := abs_add_le _ _
            _ = |G2 g| + |b0 g - B| := by rw [abs_abs]
            _ ≤ |G2 g| + (|b0 g| + |B|) := by linarith [abs_sub (b0 g) B]
            _ = |G2 g| + |b0 g| + |B| := by ring
        have hG1_le : |G1 g| ≤ √((n : ℝ) * a) * (1 + |ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
          have : 0 ≤ √((n : ℝ) * a) * ‖g‖ := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
          nlinarith [abs_nonneg ρ, sqrt_nonneg (1 - ρ ^ 2)]
        have hG2_le : |G2 g| ≤ √((n : ℝ) * a) * (1 + |ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
          have : 0 ≤ √((n : ℝ) * a) * ‖g‖ := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
          nlinarith [abs_nonneg ρ, sqrt_nonneg (1 - ρ ^ 2)]
        rcases le_total (G1 g + |b0 g + B|) (G2 g + |b0 g - B|) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      have hint_min : Integrable (fun g : Fin 3 → ℝ => B + min (G1 g + b0 g) (G2 g - b0 g)) (gaussV 1) := by
        have hcont : Continuous (fun g : Fin 3 → ℝ => B + min (G1 g + b0 g) (G2 g - b0 g)) := by
          simp only [G1, G2, b0]; fun_prop
        have hdom : Integrable (fun g : Fin 3 → ℝ =>
            |B| + (√((n : ℝ) * a) * (1 + |ρ| + √(1 - ρ ^ 2)) + √(n : ℝ)) * ‖g‖) (gaussV 1) :=
          (integrable_const _).add (integrable_norm_gaussV.const_mul _)
        refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs]
        have hG1 : |G1 g| ≤ √((n : ℝ) * a) * ‖g‖ := by
          simp only [G1, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g 0) (sqrt_nonneg _)
        have hG2 : |G2 g| ≤ √((n : ℝ) * a) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
          simp only [G2, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          calc √((n : ℝ) * a) * |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
              ≤ √((n : ℝ) * a) * (|ρ| * ‖g‖ + √(1 - ρ ^ 2) * ‖g‖) := by
                gcongr
                calc |ρ * g 0 + √(1 - ρ ^ 2) * g 1|
                    ≤ |ρ * g 0| + |√(1 - ρ ^ 2) * g 1| := abs_add_le _ _
                  _ = |ρ| * |g 0| + √(1 - ρ ^ 2) * |g 1| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
                  _ ≤ |ρ| * ‖g‖ + √(1 - ρ ^ 2) * ‖g‖ := by
                      gcongr
                      · exact norm_le_pi_norm g 0
                      · exact norm_le_pi_norm g 1
            _ = √((n : ℝ) * a) * (|ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by ring
        have hb0 : |b0 g| ≤ √(n : ℝ) * ‖g‖ := by
          simp only [b0, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g 2) (sqrt_nonneg _)
        have h1 : |min (G1 g + b0 g) (G2 g - b0 g)| ≤ max (|G1 g| + |b0 g|) (|G2 g| + |b0 g|) := by
          rcases le_total (G1 g + b0 g) (G2 g - b0 g) with h | h
          · rw [min_eq_left h]; exact le_trans (abs_add_le _ _) (le_max_left _ _)
          · rw [min_eq_right h]; exact le_trans (abs_sub _ _) (le_max_right _ _)
        have hG1_le : |G1 g| ≤ √((n : ℝ) * a) * (1 + |ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
          have : 0 ≤ √((n : ℝ) * a) * ‖g‖ := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
          nlinarith [abs_nonneg ρ, sqrt_nonneg (1 - ρ ^ 2)]
        have hG2_le : |G2 g| ≤ √((n : ℝ) * a) * (1 + |ρ| + √(1 - ρ ^ 2)) * ‖g‖ := by
          have : 0 ≤ √((n : ℝ) * a) * ‖g‖ := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
          nlinarith [abs_nonneg ρ, sqrt_nonneg (1 - ρ ^ 2)]
        have h2 : max (|G1 g| + |b0 g|) (|G2 g| + |b0 g|) ≤
            (√((n : ℝ) * a) * (1 + |ρ| + √(1 - ρ ^ 2)) + √(n : ℝ)) * ‖g‖ := by
          refine max_le ?_ ?_ <;> linarith
        linarith [abs_add_le B (min (G1 g + b0 g) (G2 g - b0 g))]
      rw [hEV0, ← hmin_int, integral_sub hint_V0 hint_min]
    simp_rw [hV0_eq]
    have hzero : (0 : ℝ) = ∫ _ : Fin 3 → ℝ, (0 : ℝ) ∂gaussV 1 := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun g : Fin 3 → ℝ => 4 * √(n : ℝ) * ‖g‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun B => (by simp only [G1, G2, b0]; fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with B hB
      filter_upwards with g
      rw [Real.norm_eq_abs]
      have h1 : |(|b0 g + B| - (b0 g + B))| ≤ 2 * |b0 g| := by
        rcases le_total 0 (b0 g + B) with h | h
        · rw [abs_of_nonneg h, sub_self, abs_zero]; positivity
        · rw [abs_of_nonpos h]; rw [show -(b0 g + B) - (b0 g + B) = -2 * (b0 g + B) by ring,
            abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonpos h]
          linarith [neg_le_abs (b0 g)]
      have h2 : |(|b0 g - B| - (-b0 g + B))| ≤ 2 * |b0 g| := by
        rcases le_total 0 (B - b0 g) with h | h
        · rw [abs_sub_comm (b0 g) B, abs_of_nonneg h]; rw [show B - b0 g - (-b0 g + B) = 0 by ring, abs_zero]; positivity
        · rw [abs_sub_comm (b0 g) B, abs_of_nonpos h]; rw [show -(B - b0 g) - (-b0 g + B) = 2 * (b0 g - B) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith)]
          linarith [le_abs_self (b0 g)]
      have hBm : B + min (G1 g + b0 g) (G2 g - b0 g) =
          min (G1 g + (b0 g + B)) (G2 g + (-b0 g + B)) := by
        rw [add_min]; congr 1 <;> ring
      rw [hBm]
      have hlip : ∀ x1 y1 x2 y2 : ℝ, |min x1 y1 - min x2 y2| ≤ |x1 - x2| + |y1 - y2| := fun x1 y1 x2 y2 => by
        rw [abs_le]
        constructor
        · rcases le_total x1 y1 with h | h
          · rw [min_eq_left h]; linarith [min_le_left x2 y2, neg_le_abs (x1 - x2), abs_nonneg (y1 - y2)]
          · rw [min_eq_right h]; linarith [min_le_right x2 y2, neg_le_abs (y1 - y2), abs_nonneg (x1 - x2)]
        · rcases le_total x2 y2 with h | h
          · rw [min_eq_left h]; linarith [min_le_left x1 y1, le_abs_self (x1 - x2), abs_nonneg (y1 - y2)]
          · rw [min_eq_right h]; linarith [min_le_right x1 y1, le_abs_self (y1 - y2), abs_nonneg (x1 - x2)]
      have hb0 : |b0 g| ≤ √(n : ℝ) * ‖g‖ := by
        simp only [b0, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm g 2) (sqrt_nonneg _)
      have hsub1 : (G1 g + |b0 g + B|) - (G1 g + (b0 g + B)) = |b0 g + B| - (b0 g + B) := by ring
      have hsub2 : (G2 g + |b0 g - B|) - (G2 g + (-b0 g + B)) = |b0 g - B| - (-b0 g + B) := by ring
      have := hlip (G1 g + |b0 g + B|) (G2 g + |b0 g - B|) (G1 g + (b0 g + B)) (G2 g + (-b0 g + B))
      rw [hsub1, hsub2] at this
      linarith
    · exact integrable_norm_gaussV.const_mul _
    · filter_upwards with g
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop |b0 g|] with B hB
      have hB1 : 0 ≤ b0 g + B := by linarith [neg_le_abs (b0 g)]
      have hB2 : b0 g - B ≤ 0 := by linarith [le_abs_self (b0 g)]
      rw [abs_of_nonneg hB1, abs_of_nonpos hB2, add_min]
      have h1 : B + (G1 g + b0 g) = G1 g + (b0 g + B) := by ring
      have h2 : B + (G2 g - b0 g) = G2 g + -(b0 g - B) := by ring
      rw [h1, h2, sub_self]
  · -- Part 3: `√(n / π) * (√(2 + a * (1 - ρ)) - √(1 + ρ)) > 0`
    intro a ha
    have h1 : 0 < √((n : ℝ) / π) := sqrt_pos.2 (div_pos hn_pos Real.pi_pos)
    have h2 : 1 + ρ < 2 + a * (1 - ρ) := by nlinarith [hρ.2]
    have h3 : √(1 + ρ) < √(2 + a * (1 - ρ)) := sqrt_lt_sqrt (by linarith [hρ.1]) h2
    exact mul_pos h1 (sub_pos.2 h3)
  · -- Part 4: `cta Lf Rf 1 (fB B) β m t a → -1` as `B → ∞`
    intro t ht a ha β hβ m hm
    have hC_psd : (CtA Lf Rf (sc 1) t (sc a)).PosSemidef := by
      have hS : OnShells Lf Rf (sc 1) (sc 1) :=
        { hn := hn, hp := hp
          hQL := by
            refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨by ext i j; fin_cases i; fin_cases j; simp [sc], fun v hv => ?_⟩
            have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
            simp only [star_trivial, sc, one_smul, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
            exact mul_self_pos.2 hv0
          hQR := by
            refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨by ext i j; fin_cases i; fin_cases j; simp [sc], fun v hv => ?_⟩
            have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
            simp only [star_trivial, sc, one_smul, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
            exact mul_self_pos.2 hv0
          hL := fun s => by
            cases s
            · simp only [Lf, OnShell, sc, one_smul, Bool.false_eq_true, ↓reduceIte,
                Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hL₀
            · simp only [Lf, OnShell, sc, one_smul, ↓reduceIte]; exact hL₀
          hR := fun r => by
            cases r
            · simp only [Rf, OnShell, sc, one_smul, Bool.false_eq_true, ↓reduceIte]; exact hR₂
            · simp only [Rf, OnShell, sc, one_smul, ↓reduceIte]; exact hR₁ }
      have hsc_a : (sc a).PosSemidef := by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨by ext i j; fin_cases i; fin_cases j; simp [sc], fun v => ?_⟩
        simp only [star_trivial, sc, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
          dotProduct, Fin.sum_univ_one]
        have : v 0 * (a * v 0) = a * (v 0 * v 0) := by ring
        rw [this]; exact mul_nonneg ha (mul_self_nonneg _)
      exact CtA_posSemidef hS ht hsc_a
    have hprob : IsProbabilityMeasure (gaussCov (CtA Lf Rf (sc 1) t (sc a))) := by
      rw [gaussCov_eq_map_psdFactor hC_psd]
      have hcont_f : Continuous (fun g : Bool × Bool → ℝ => psdFactor hC_psd *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    -- Pointwise limit of `om` and `pw` as `B → ∞`
    let pT : (Bool × Bool → ℝ) → ℝ := fun ζ =>
      exp (-m * β * ζ (true, true)) / (exp (-m * β * ζ (true, true)) + exp (-m * β * ζ (false, false)))
    let pF : (Bool × Bool → ℝ) → ℝ := fun ζ =>
      exp (-m * β * ζ (false, false)) / (exp (-m * β * ζ (true, true)) + exp (-m * β * ζ (false, false)))
    have hlim_pt : ∀ ζ : Bool × Bool → ℝ,
        Tendsto (fun B => avgPair β m (ζ + fB B) (fun x y => 1 - ovR Rf x y 0 0)) atTop
          (𝓝 ((1 - ρ) * (2 * pT ζ * pF ζ))) ∧
        Tendsto (fun B => avgPair β m (ζ + fB B) (fun x y => ovL Lf x y 0 0 * (1 - ovR Rf x y 0 0))) atTop
          (𝓝 (-((1 - ρ) * (2 * pT ζ * pF ζ)))) := by
      intro ζ
      have hexp0 : Tendsto (fun B : ℝ => exp (-(2 * β * B))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun B : ℝ => -(2 * β * B)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * β))
        exact Real.tendsto_exp_atBot.comp h1
      -- `om` limits
      have hom_TT : Tendsto (fun B => om β (ζ + fB B) true true) atTop (𝓝 1) := by
        have heq : ∀ B : ℝ, om β (ζ + fB B) true true =
            1 / (1 + exp (β * (ζ (false, true) - ζ (true, true))) * exp (-(2 * β * B))) := fun B => by
          simp only [om, lz, Fintype.sum_bool, Pi.add_apply, fB, ↓reduceIte, Bool.false_eq_true, mul_one]
          rw [exp_sub, exp_log (by positivity)]
          have h1 : exp (β * (ζ (false, true) + -B)) =
              exp (β * (ζ (true, true) + B)) * (exp (β * (ζ (false, true) - ζ (true, true))) * exp (-(2 * β * B))) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
          rw [h1]
          have hp1 : 0 < exp (β * (ζ (true, true) + B)) := exp_pos _
          field_simp [hp1.ne']
        simp_rw [heq]
        have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).add
          (hexp0.const_mul (exp (β * (ζ (false, true) - ζ (true, true)))))).inv₀ (by norm_num)
        simpa [one_div] using hinv
      have hom_FT : Tendsto (fun B => om β (ζ + fB B) true false) atTop (𝓝 0) := by
        have hsum : ∀ B, om β (ζ + fB B) true true + om β (ζ + fB B) true false = 1 := fun B => by
          simpa [Fintype.sum_bool] using om_sum β (ζ + fB B) true
        have heq : ∀ B, om β (ζ + fB B) true false = 1 - om β (ζ + fB B) true true := fun B => by linarith [hsum B]
        simp_rw [heq]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hom_TT
      have hom_FF : Tendsto (fun B => om β (ζ + fB B) false false) atTop (𝓝 1) := by
        have heq : ∀ B : ℝ, om β (ζ + fB B) false false =
            1 / (1 + exp (β * (ζ (true, false) - ζ (false, false))) * exp (-(2 * β * B))) := fun B => by
          simp only [om, lz, Fintype.sum_bool, Pi.add_apply, fB, ↓reduceIte, Bool.false_eq_true, mul_neg, mul_one, neg_neg]
          rw [exp_sub, exp_log (by positivity)]
          have h1 : exp (β * (ζ (true, false) + -B)) =
              exp (β * (ζ (false, false) + B)) * (exp (β * (ζ (true, false) - ζ (false, false))) * exp (-(2 * β * B))) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
          rw [h1]
          have hp1 : 0 < exp (β * (ζ (false, false) + B)) := exp_pos _
          field_simp [hp1.ne']; ring
        simp_rw [heq]
        have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).add
          (hexp0.const_mul (exp (β * (ζ (true, false) - ζ (false, false)))))).inv₀ (by norm_num)
        simpa [one_div] using hinv
      have hom_TF : Tendsto (fun B => om β (ζ + fB B) false true) atTop (𝓝 0) := by
        have hsum : ∀ B, om β (ζ + fB B) false true + om β (ζ + fB B) false false = 1 := fun B => by
          simpa [Fintype.sum_bool] using om_sum β (ζ + fB B) false
        have heq : ∀ B, om β (ζ + fB B) false true = 1 - om β (ζ + fB B) false false := fun B => by linarith [hsum B]
        simp_rw [heq]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hom_FF
      -- `pw` limits: factor out `exp (-m * β * B)` from `exp (-m * lz)`
      have hqT : Tendsto (fun B => exp (-m * (lz β (ζ + fB B) true - β * B))) atTop
          (𝓝 (exp (-m * β * ζ (true, true)))) := by
        have harg : ∀ B, lz β (ζ + fB B) true - β * B =
            log (exp (β * ζ (true, true)) + exp (β * ζ (false, true)) * exp (-(2 * β * B))) := fun B => by
          simp only [lz, Fintype.sum_bool, Pi.add_apply, fB, ↓reduceIte, Bool.false_eq_true, mul_one]
          have hfac : exp (β * (ζ (true, true) + B)) + exp (β * (ζ (false, true) + -B)) =
              exp (β * B) * (exp (β * ζ (true, true)) + exp (β * ζ (false, true)) * exp (-(2 * β * B))) := by
            have hdist : exp (β * B) * (exp (β * ζ (true, true)) + exp (β * ζ (false, true)) * exp (-(2 * β * B))) =
                exp (β * B) * exp (β * ζ (true, true)) + exp (β * B) * exp (β * ζ (false, true)) * exp (-(2 * β * B)) := by ring
            rw [hdist, ← exp_add, ← exp_add, ← exp_add]
            congr 1 <;> (congr 1; ring)
          rw [hfac, log_mul (exp_pos _).ne' (by positivity), log_exp]; ring
        simp_rw [harg]
        have hlim_log : Tendsto (fun B => log (exp (β * ζ (true, true)) + exp (β * ζ (false, true)) * exp (-(2 * β * B))))
            atTop (𝓝 (β * ζ (true, true))) := by
          have h1 : Tendsto (fun B => exp (β * ζ (true, true)) + exp (β * ζ (false, true)) * exp (-(2 * β * B)))
              atTop (𝓝 (exp (β * ζ (true, true)))) := by
            simpa using tendsto_const_nhds.add (hexp0.const_mul (exp (β * ζ (false, true))))
          have h2 := (Real.continuousAt_log (exp_pos (β * ζ (true, true))).ne').tendsto.comp h1
          simpa only [Function.comp_def, log_exp] using h2
        have h2 := Real.continuous_exp.continuousAt.tendsto.comp (hlim_log.const_mul (-m))
        simpa only [Function.comp_def, mul_assoc] using h2
      have hqF : Tendsto (fun B => exp (-m * (lz β (ζ + fB B) false - β * B))) atTop
          (𝓝 (exp (-m * β * ζ (false, false)))) := by
        have harg : ∀ B, lz β (ζ + fB B) false - β * B =
            log (exp (β * ζ (false, false)) + exp (β * ζ (true, false)) * exp (-(2 * β * B))) := fun B => by
          simp only [lz, Fintype.sum_bool, Pi.add_apply, fB, ↓reduceIte, Bool.false_eq_true, mul_neg, mul_one, neg_neg]
          have hfac : exp (β * (ζ (true, false) + -B)) + exp (β * (ζ (false, false) + B)) =
              exp (β * B) * (exp (β * ζ (false, false)) + exp (β * ζ (true, false)) * exp (-(2 * β * B))) := by
            have hdist : exp (β * B) * (exp (β * ζ (false, false)) + exp (β * ζ (true, false)) * exp (-(2 * β * B))) =
                exp (β * B) * exp (β * ζ (false, false)) + exp (β * B) * exp (β * ζ (true, false)) * exp (-(2 * β * B)) := by ring
            rw [hdist, ← exp_add, ← exp_add, ← exp_add, add_comm]
            congr 1 <;> (congr 1; ring)
          rw [hfac, log_mul (exp_pos _).ne' (by positivity), log_exp]; ring
        simp_rw [harg]
        have hlim_log : Tendsto (fun B => log (exp (β * ζ (false, false)) + exp (β * ζ (true, false)) * exp (-(2 * β * B))))
            atTop (𝓝 (β * ζ (false, false))) := by
          have h1 : Tendsto (fun B => exp (β * ζ (false, false)) + exp (β * ζ (true, false)) * exp (-(2 * β * B)))
              atTop (𝓝 (exp (β * ζ (false, false)))) := by
            simpa using tendsto_const_nhds.add (hexp0.const_mul (exp (β * ζ (true, false))))
          have h2 := (Real.continuousAt_log (exp_pos (β * ζ (false, false))).ne').tendsto.comp h1
          simpa only [Function.comp_def, log_exp] using h2
        have h2 := Real.continuous_exp.continuousAt.tendsto.comp (hlim_log.const_mul (-m))
        simpa only [Function.comp_def, mul_assoc] using h2
      have hpw_eq : ∀ (B : ℝ) (r : Bool), pw β m (ζ + fB B) r =
          exp (-m * (lz β (ζ + fB B) r - β * B)) /
            (exp (-m * (lz β (ζ + fB B) true - β * B)) + exp (-m * (lz β (ζ + fB B) false - β * B))) := fun B r => by
        simp only [pw, lo, Fintype.sum_bool]
        rw [exp_sub, exp_log (by positivity)]
        have hfac : ∀ r' : Bool, exp (-m * lz β (ζ + fB B) r') =
            exp (-m * β * B) * exp (-m * (lz β (ζ + fB B) r' - β * B)) := fun r' => by
          rw [← exp_add]; congr 1; ring
        rw [hfac r, hfac true, hfac false, ← mul_add]
        have hp1 : 0 < exp (-m * β * B) := exp_pos _
        field_simp [hp1.ne']
      have hpw_T : Tendsto (fun B => pw β m (ζ + fB B) true) atTop (𝓝 (pT ζ)) := by
        simp_rw [hpw_eq _ true]
        exact hqT.div (hqT.add hqF) (by positivity)
      have hpw_F : Tendsto (fun B => pw β m (ζ + fB B) false) atTop (𝓝 (pF ζ)) := by
        simp_rw [hpw_eq _ false]
        exact hqF.div (hqT.add hqF) (by positivity)
      have hwt_lim : ∀ x : Bool × Bool,
          Tendsto (fun B => wt β m (ζ + fB B) x) atTop
            (𝓝 (match x with
              | (true, true) => pT ζ
              | (false, true) => 0
              | (true, false) => 0
              | (false, false) => pF ζ)) := by
        rintro ⟨s, r⟩
        simp only [wt]
        cases s <;> cases r
        · simpa using hpw_F.mul hom_FF
        · simpa using hpw_T.mul hom_FT
        · simpa using hpw_F.mul hom_TF
        · simpa using hpw_T.mul hom_TT
      constructor
      · have h1 := tendsto_finsetSum Finset.univ fun x _ => tendsto_finsetSum Finset.univ fun y _ =>
          ((hwt_lim x).mul (hwt_lim y)).mul_const (1 - ovR Rf x y 0 0)
        have hsum_eq : ∑ x : Bool × Bool, ∑ y : Bool × Bool,
            (match x with | (true, true) => pT ζ | (false, true) => 0 | (true, false) => 0 | (false, false) => pF ζ) *
            (match y with | (true, true) => pT ζ | (false, true) => 0 | (true, false) => 0 | (false, false) => pF ζ) *
            (1 - ovR Rf x y 0 0) = (1 - ρ) * (2 * pT ζ * pF ζ) := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, hovR_eq, ↓reduceIte, Bool.true_eq_false,
            Bool.false_eq_true, sub_self, mul_zero, add_zero, zero_add]
          ring
        rw [← hsum_eq]; exact h1
      · have h1 := tendsto_finsetSum Finset.univ fun x _ => tendsto_finsetSum Finset.univ fun y _ =>
          ((hwt_lim x).mul (hwt_lim y)).mul_const (ovL Lf x y 0 0 * (1 - ovR Rf x y 0 0))
        have hsum_eq : ∑ x : Bool × Bool, ∑ y : Bool × Bool,
            (match x with | (true, true) => pT ζ | (false, true) => 0 | (true, false) => 0 | (false, false) => pF ζ) *
            (match y with | (true, true) => pT ζ | (false, true) => 0 | (true, false) => 0 | (false, false) => pF ζ) *
            (ovL Lf x y 0 0 * (1 - ovR Rf x y 0 0)) = -((1 - ρ) * (2 * pT ζ * pF ζ)) := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, hovL_eq, hovR_eq, ↓reduceIte, Bool.true_eq_false,
            Bool.false_eq_true, sub_self, mul_zero, add_zero, zero_add]
          ring
        rw [← hsum_eq]; exact h1
    -- Dominated convergence for numerator and denominator of `cta`
    have hden_tend : Tendsto (fun B => pairE Lf Rf (sc 1) (fB B) β m t (sc a) (fun x y => 1 - ovR Rf x y 0 0))
        atTop (𝓝 (∫ ζ, (1 - ρ) * (2 * pT ζ * pF ζ) ∂gaussCov (CtA Lf Rf (sc 1) t (sc a)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 2 * (1 - ρ)) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun B => by
          have hcont_w : ∀ x : Bool × Bool, Continuous (fun ζ : Bool × Bool → ℝ => wt β m (ζ + fB B) x) := fun x =>
            (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt).comp
              (continuous_id.add continuous_const)
          exact (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            ((hcont_w x).mul (hcont_w y)).mul continuous_const).aestronglyMeasurable
      · exact Eventually.of_forall fun B => Eventually.of_forall fun ζ => by
          rw [Real.norm_eq_abs]
          have h1ρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
          calc |avgPair β m (ζ + fB B) (fun x y => 1 - ovR Rf x y 0 0)|
              ≤ ∑ x, ∑ y, wt β m (ζ + fB B) x * wt β m (ζ + fB B) y * (2 * (1 - ρ)) := by
                refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)) ?_
                refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _)]
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _))
                dsimp only; rw [hovR_eq]
                split_ifs <;> simp [abs_of_nonneg h1ρ] <;> linarith
            _ = 2 * (1 - ρ) := by
                have hws : ∑ x : Bool × Bool, wt β m (ζ + fB B) x = 1 := wt_sum β m (ζ + fB B)
                calc ∑ x, ∑ y, wt β m (ζ + fB B) x * wt β m (ζ + fB B) y * (2 * (1 - ρ))
                    = (∑ x, wt β m (ζ + fB B) x) * (∑ y, wt β m (ζ + fB B) y) * (2 * (1 - ρ)) := by
                      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
                  _ = 2 * (1 - ρ) := by rw [hws, mul_one, one_mul]
      · exact Eventually.of_forall fun ζ => (hlim_pt ζ).1
    have hnum_tend : Tendsto (fun B => pairE Lf Rf (sc 1) (fB B) β m t (sc a)
          (fun x y => ovL Lf x y 0 0 * (1 - ovR Rf x y 0 0)))
        atTop (𝓝 (-(∫ ζ, (1 - ρ) * (2 * pT ζ * pF ζ) ∂gaussCov (CtA Lf Rf (sc 1) t (sc a))))) := by
      rw [← integral_neg]
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 2 * (1 - ρ)) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun B => by
          have hcont_w : ∀ x : Bool × Bool, Continuous (fun ζ : Bool × Bool → ℝ => wt β m (ζ + fB B) x) := fun x =>
            (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt).comp
              (continuous_id.add continuous_const)
          exact (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            ((hcont_w x).mul (hcont_w y)).mul continuous_const).aestronglyMeasurable
      · exact Eventually.of_forall fun B => Eventually.of_forall fun ζ => by
          rw [Real.norm_eq_abs]
          have h1ρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
          calc |avgPair β m (ζ + fB B) (fun x y => ovL Lf x y 0 0 * (1 - ovR Rf x y 0 0))|
              ≤ ∑ x, ∑ y, wt β m (ζ + fB B) x * wt β m (ζ + fB B) y * (2 * (1 - ρ)) := by
                refine le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)) ?_
                refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (wt_nonneg _ _ _ _), abs_of_nonneg (wt_nonneg _ _ _ _)]
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wt_nonneg _ _ _ _) (wt_nonneg _ _ _ _))
                dsimp only; rw [hovL_eq, hovR_eq]
                split_ifs <;> simp only [mul_one, mul_neg, one_mul, neg_mul, sub_self, abs_zero, abs_neg]
                · linarith
                · rw [abs_of_nonneg h1ρ]; linarith
                · linarith
                · rw [abs_of_nonneg h1ρ]; linarith
            _ = 2 * (1 - ρ) := by
                have hws : ∑ x : Bool × Bool, wt β m (ζ + fB B) x = 1 := wt_sum β m (ζ + fB B)
                calc ∑ x, ∑ y, wt β m (ζ + fB B) x * wt β m (ζ + fB B) y * (2 * (1 - ρ))
                    = (∑ x, wt β m (ζ + fB B) x) * (∑ y, wt β m (ζ + fB B) y) * (2 * (1 - ρ)) := by
                      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
                  _ = 2 * (1 - ρ) := by rw [hws, mul_one, one_mul]
      · exact Eventually.of_forall fun ζ => (hlim_pt ζ).2
    have hD_pos : 0 < ∫ ζ, (1 - ρ) * (2 * pT ζ * pF ζ) ∂gaussCov (CtA Lf Rf (sc 1) t (sc a)) := by
      have hpos_pt : ∀ ζ, 0 < (1 - ρ) * (2 * pT ζ * pF ζ) := fun ζ => by
        have h1 : 0 < 1 - ρ := by linarith [hρ.2]
        have h2 : 0 < pT ζ := div_pos (exp_pos _) (by positivity)
        have h3 : 0 < pF ζ := div_pos (exp_pos _) (by positivity)
        positivity
      have hcont : Continuous (fun ζ : Bool × Bool → ℝ => (1 - ρ) * (2 * pT ζ * pF ζ)) := by
        have hden_ne : ∀ ζ : Bool × Bool → ℝ,
            exp (-m * β * ζ (true, true)) + exp (-m * β * ζ (false, false)) ≠ 0 := fun ζ => by positivity
        simp only [pT, pF]
        refine Continuous.mul continuous_const (Continuous.mul (Continuous.mul continuous_const ?_) ?_)
        · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).div
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).add
              (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _)))) hden_ne
        · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).div
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).add
              (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _)))) hden_ne
      have hint : Integrable (fun ζ => (1 - ρ) * (2 * pT ζ * pF ζ)) (gaussCov (CtA Lf Rf (sc 1) t (sc a))) := by
        refine (integrable_const (2 * (1 - ρ))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (hpos_pt ζ)]
        have hpT_le : pT ζ ≤ 1 := (div_le_one (by positivity)).2 (by linarith [exp_pos (-m * β * ζ (false, false))])
        have hpF_le : pF ζ ≤ 1 := (div_le_one (by positivity)).2 (by linarith [exp_pos (-m * β * ζ (true, true))])
        have hpT_nn : 0 ≤ pT ζ := div_nonneg (exp_pos _).le (by positivity)
        have hpF_nn : 0 ≤ pF ζ := div_nonneg (exp_pos _).le (by positivity)
        have hprod_le : pT ζ * pF ζ ≤ 1 := by
          have := mul_le_mul hpT_le hpF_le hpF_nn zero_le_one; linarith
        have h1ρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
        nlinarith
      rw [integral_pos_iff_support_of_nonneg (fun ζ => (hpos_pt ζ).le) hint]
      have hsupp : Function.support (fun ζ => (1 - ρ) * (2 * pT ζ * pF ζ)) = Set.univ :=
        Set.eq_univ_iff_forall.2 fun ζ => (hpos_pt ζ).ne'
      rw [hsupp, measure_univ]; exact one_pos
    have hdiv := hnum_tend.div hden_tend hD_pos.ne'
    have hneg1 : -(∫ ζ, (1 - ρ) * (2 * pT ζ * pF ζ) ∂gaussCov (CtA Lf Rf (sc 1) t (sc a))) /
        (∫ ζ, (1 - ρ) * (2 * pT ζ * pF ζ) ∂gaussCov (CtA Lf Rf (sc 1) t (sc a))) = -1 := by
      rw [neg_div, div_self hD_pos.ne']
    rwa [hneg1] at hdiv

/-! ### The matrix case (`sec:matrix`) -/

/-- The nested two-replica average of `D` over finite nets `N_L`, `N_R` (indexed by `Fin` types), for the field
`ζ + f − τY(R)/(βm)` with `ζ ~ N(0, C_{t,A})`: the nested average of `sec:setting` with the outer weight `π(R)`
multiplied by `e^{τY(R)}`. -/
def pertPairE {n p k a b : ℕ} [NeZero a] [NeZero b] (NL : Fin a → Mat n k) (NR : Fin b → Mat p k)
    (QR : Matrix (Fin k) (Fin k) ℝ) (f : Mat n k → Mat p k → ℝ) (β m τ t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (Y : Mat p k → ℝ) (D : Fin a × Fin b → Fin a × Fin b → ℝ) : ℝ :=
  ∫ ζ, avgPair β m (fun x => ζ x + f (NL x.1) (NR x.2) - τ * Y (NR x.2) / (β * m)) D ∂gaussCov (CtA NL NR QR t A)

/-- `N` is a `δ`-net of `S` in the metric `|·|_F/√c`, with points in `S`. -/
def IsNet {m k a : ℕ} (c : ℝ) (S : Set (Mat m k)) (N : Fin a → Mat m k) (δ : ℝ) : Prop :=
  (∀ i, N i ∈ S) ∧ ∀ L ∈ S, ∃ i, √(frob (L - N i) (L - N i)) / √c ≤ δ

/- `thm:sympath`, `cor:kbounds` and `prop:cone` are stated and proved in `Limit/SymPath.lean`. -/

/-- The inner Gibbs mean `σ_R = ⟨L⟩_{ω_R}` of a field `H` on finite nets. -/
def sigmaR {n k a b : ℕ} [NeZero a] [NeZero b] (NL : Fin a → Mat n k) (β : ℝ) (H : Fin a × Fin b → ℝ)
    (R : Fin b) : Mat n k :=
  ∑ L, om β H R L • NL L

end GaussianComparison.Limit
