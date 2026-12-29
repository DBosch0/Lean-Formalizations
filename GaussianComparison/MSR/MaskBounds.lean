import GaussianComparison.MSR.MaskCaps
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace GaussianComparison.MSR

open GaussianComparison.Bridge
open GaussianComparison.Est (Consts fro froSq)

variable {M : ℕ}
open scoped MatrixOrder

namespace MaskPop

private def B {I : Type*} (f : I → ℝ) := ∃ C : ℝ, ∀ i, |f i| ≤ C
section
variable {I : Type*} {f g : I → ℝ}
private lemma constB (x : ℝ) : B (fun _ : I => x) := ⟨_, fun _ => le_rfl⟩
private lemma addB (a : B f) (b : B g) : B (fun i => f i + g i) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c+d, fun i => (abs_add_le _ _).trans (add_le_add (h i) (k i))⟩
private lemma mulB (a : B f) (b : B g) : B (fun i => f i * g i) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c*d, fun i => (abs_mul _ _).le.trans (mul_le_mul (h i) (k i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))⟩
private lemma powB (n : ℕ) (a : B f) : B (fun i => f i ^ n) := by
  obtain ⟨c,h⟩ := a
  exact ⟨c^n, fun i => (abs_pow _ _).le.trans (pow_le_pow_left₀ (abs_nonneg _) (h i) _)⟩
private lemma sqrtB (a : B f) : B (fun i => Real.sqrt (f i)) := by
  obtain ⟨c,h⟩ := a
  exact ⟨Real.sqrt c, fun i => (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans
    (Real.sqrt_le_sqrt ((le_abs_self _).trans (h i)))⟩
private lemma divB (d : ℝ) (a : B f) : B (fun i => f i / d) := by
  simp only [div_eq_mul_inv]
  exact mulB a (constB _)
private lemma sumB {J : Type*} [Fintype J] {u : I → J → ℝ}
    (a : ∀ j, B (fun i => u i j)) : B (fun i => ∑ j, u i j) := by
  unfold B at a
  choose c h using a
  exact ⟨∑ j, c j, fun i => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h j i)⟩
private lemma mixB (μ : Measure ℝ) [IsProbabilityMeasure μ] (π : I → Measure (Pat M))
    [∀ i, IsProbabilityMeasure (π i)] (u : Inp M → ℝ) : B (fun i => ∫ x, u x ∂(μ.prod (π i))) := by
  refine ⟨∑ p, |∫ y, u (y,p) ∂μ|, fun i => ?_⟩
  change |∫ x, u x ∂(μ.prod (π i))| ≤ _
  by_cases hi : Integrable u (μ.prod (π i))
  · rw [integral_prod_symm u hi, integral_fintype Integrable.of_finite]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [smul_eq_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one
  · rw [integral_undef hi, abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _

private lemma mixMoment (μ : Measure ℝ) [IsProbabilityMeasure μ] (π : I → Measure (Pat M))
    [∀ i, IsProbabilityMeasure (π i)] (v : I → Inp M → ℝ) (u : Inp M → ℝ)
    (e : ∀ i, v i = u) (ν : I → Measure (Inp M)) (hν : ν = fun i => μ.prod (π i)) (m : ℕ) :
    B (fun i => ∫ x, v i x ^ m ∂(ν i)) := by
  rw [hν, show v = fun _ => u from funext e]
  exact mixB μ π (fun x => u x ^ m)

private lemma gaussB {K : Type*} [Fintype K] [DecidableEq K] (n : ℕ)
    (S : I → Matrix K K ℝ) (ps : ∀ i, (S i).PosSemidef)
    (h : ∀ a b, B (fun i => S i a b)) :
    B (fun i => ∫ z, ‖z‖ ^ n ∂(multivariateGaussian (0 : EuclideanSpace ℝ K) (S i))) := by
  have hM : B (fun i => e1 (CFC.sqrt (S i))) := by
    apply sumB
    intro a
    apply sumB
    intro b
    obtain ⟨C,hC⟩ := h a a
    refine ⟨Real.sqrt C, fun i => ?_⟩
    set A := CFC.sqrt (S i)
    have ht : Aᵀ = A := by
      have ha : A.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using ha.1
    have he : ∑ j, A a j ^ 2 = S i a a := by
      have hm : A * Aᵀ = S i := by rw [ht]; exact CFC.sqrt_mul_sqrt_self _ (ps i).nonneg
      simpa only [Matrix.mul_apply, transpose_apply, sq] using congrArg (fun T => T a a) hm
    rw [abs_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((single_le_sum (f := fun j => A a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)).trans
      (he.le.trans ((le_abs_self _).trans (hC i))))
  obtain ⟨C,hC⟩ := hM
  let γ := stdGaussian (EuclideanSpace ℝ K)
  have hi : Integrable (fun z => ‖z‖ ^ n) γ := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact (IsGaussian.memLp_id _ (n : ENNReal) (by simp)).integrable_norm_pow (by omega)
  refine ⟨∫ z, C ^ n * ‖z‖ ^ n ∂γ, fun i => ?_⟩
  rw [abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  change rE (S i) (fun (_ : Unit) z => ‖z‖ ^ n) () ≤ _
  rw [rE_eq_std _ _ _ (by fun_prop)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (hi.const_mul _) (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((mclm (CFC.sqrt (S i))).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right ((norm_mclm_le_e1 _).trans ((le_abs_self _).trans (hC i))) (norm_nonneg _))) _
end

open PopProb
variable {D : MaskPop} {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
set_option maxHeartbeats 350000
private lemma sameBase {K τ : Type*} [Fintype K] [DecidableEq K] [Fintype τ] {S : Cols K}
    {A B : PopProb S τ (Inp M) (Inp M)} (L : A.FL.R = B.FL.R) (R : A.FR.R = B.FR.R) :
    g0sq A.FL = g0sq B.FL ∧ g0sq A.FR = g0sq B.FR ∧ A.c00 = B.c00 := by
  let f := fun R : Inp M → RowN K τ => fun x => ‖(R x).gr 0‖ ^ 2
  let g := fun R : Inp M → RowN K τ => ‖(R A.bL).gr 0‖
  exact ⟨congrArg f L, congrArg f R, congrArg₂ (· + ·) (congrArg g L) (congrArg g R)⟩

local notation "I" => ProbabilityMeasure (Pat M) × ProbabilityMeasure (Pat M)

private lemma sameSGD {A B : SGDPop M} (hg : A.G = B.G) (hb : A.b = B.b) :
    g0sq A.pop.FL = g0sq B.pop.FL ∧ g0sq A.pop.FR = g0sq B.pop.FR ∧ A.pop.c00 = B.pop.c00 :=
  sameBase (A := A.pop) (B := B.pop)
    (funext fun x => (rows_congr hg hb x).1)
    (funext fun x => (rows_congr hg hb x).2)


private lemma combineB {a b c d C₁ C₂ C₃ C₄ : ℝ}
    (h₁ : |a| ≤ C₁) (h₂ : |b| ≤ C₂) (h₃ : |c| ≤ C₃) (h₄ : |d| ≤ C₄) :
    let C := max (max C₁ (2*C₂+2*C₃)) (max C₂ C₄)
    a ≤ C ∧ 2*b + 2*c ≤ C ∧ b ≤ C ∧ d ≤ C := by
  exact ⟨(le_abs_self _).trans (h₁.trans ((le_max_left _ _).trans (le_max_left _ _))),
    (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₃) (by norm_num : (0:ℝ) ≤ 2))).trans
        ((le_max_right _ _).trans (le_max_left _ _)),
    (le_abs_self _).trans (h₂.trans ((le_max_left _ _).trans (le_max_right _ _))),
    (le_abs_self _).trans (h₄.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

private lemma transferDim (Z : SGDPop.Grow D.α ι κ) (n : ℕ)
    (A : PopProb (sgdCols M) (Fin M × Fin 3) (Inp M) (Inp M))
    (l r Cζ Cξ G H C : ℝ) (q : ℕ)
    (h : let Q := Qs M Z 0;
      A.CObsGenNI A.fp Q l r ≤ C ∧
      2 * A.CObsL2N A.fp Q Cζ q l r + 2 * A.V0BXN A.fp Q Cζ Cξ q G H ≤ C ∧
      A.CObsL2N A.fp Q Cζ q l r ≤ C ∧ A.MwAnn A.fp Q q ≤ C) :
    let Q := Qs M Z n;
      A.CObsGenNI A.fp Q l r ≤ C ∧
      2 * A.CObsL2N A.fp Q Cζ q l r + 2 * A.V0BXN A.fp Q Cζ Cξ q G H ≤ C ∧
      A.CObsL2N A.fp Q Cζ q l r ≤ C ∧ A.MwAnn A.fp Q q ≤ C := by
  exact h

set_option maxHeartbeats 750000 in
private lemma combineObs (Z : SGDPop.Grow D.α ι κ) (q : ℕ) (Cζ Cξ L R G H : ℝ)
    (P : I → PopProb (sgdCols M) (Fin M × Fin 3) (Inp M) (Inp M))
    (i₀ : I)
    (ht : ∀ j, B (fun i : I => tgtV (P i).fp j))
    (hk : B (fun i : I => (P i).Kb (P i).fp))
    (ha : B (fun i : I => (P i).A0 (P i).fp))
    (hg : B (fun i : I => (P i).G0 (P i).fp))
    (hc : B (fun i : I => (P i).c0 1))
    (hv : B (fun i : I => vS2 (P i).FL (P i).PL (P i).fp.QR (-(P i).fp.χR)))
    (hw : B (fun i : I => vS2 (P i).FR (P i).PR (D.α • (P i).fp.QL) (-(D.α • (P i).fp.χL))))
    (hα : ∀ i : I, (P i).α = D.α)
    (h00 : ∀ i : I, (P i).c00 = (P i₀).c00)
    (hmL : ∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FL x ^ m ∂(P i).PL))
    (hmR : ∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FR x ^ m ∂(P i).PR))
    (he : B (fun i : I => Real.exp ((P i).Ko (P i).fp (Qs M Z 0) 1)))
    :
    ∃ C : ℝ, ∀ (n : ℕ) (i : I),
      let A := P i
      let Q := Qs M Z n
      let l := L + 8 * (∫ y, g0sq A.FL y ∂A.PL) ^ 4
      let r := R + 8 * (∫ y, g0sq A.FR y ∂A.PR) ^ 4
      A.CObsGenNI A.fp Q l r ≤ C ∧
      2 * A.CObsL2N A.fp Q Cζ q l r + 2 * A.V0BXN A.fp Q Cζ Cξ q G H ≤ C ∧
      A.CObsL2N A.fp Q Cζ q l r ≤ C ∧ A.MwAnn A.fp Q q ≤ C := by
  let Q := Qs M Z 0
  let V := fun i : I => (P i).fp
  let l := fun i : I => L + 8 * (∫ y, g0sq (P i).FL y ∂(P i).PL) ^ 4
  let r := fun i : I => R + 8 * (∫ y, g0sq (P i).FR y ∂(P i).PR) ^ 4
  have hm1 := hmL 1
  have hm2 := hmR 1
  simp only [pow_one] at hm1 hm2
  have hl : B l := by
    have h := hmL 1
    simp only [pow_one] at h
    exact addB (constB L) (mulB (constB 8) (powB 4 h))
  have hr : B r := by
    have h := hmR 1
    simp only [pow_one] at h
    exact addB (constB R) (mulB (constB 8) (powB 4 h))
  have hzL := gaussB (2 * (2 * q + 4)) (fun i : I => (V i).QR) (fun i => (V i).psdR)
    (fun a b => ht (1,a,b))
  have hzR := gaussB (2 * (2 * q + 4)) (fun i : I => (D.α • (V i).QL : Matrix (SK M) (SK M) ℝ))
    (fun i => (V i).psdL.smul Z.hα.le) (fun a b => by change B (fun i : I => D.α * tgtV (V i) (0,a,b)); exact mulB (constB D.α) (ht (0,a,b)))
  have hmo  : B (fun i : I => (P i).Mo (V i) 1) := by
    simp only [Mo, momC, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB
      | assumption
  have hmr (m : ℕ) : B (fun i : I => (P i).MoR (V i) 1 m) := by
    simp only [MoR, MSR.momR, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB
      | assumption
  have ham (m : ℕ) : B (fun i : I => (P i).aM (V i) m) := by
    simp only [aM, MSR.momR, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB
      | assumption
  have hvb  : B (fun i : I => (P i).Vb (V i) Q 1) := by
    simp only [Vb, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB
      | assumption
  have hmw  : B (fun i : I => (P i).MwAnn (V i) Q q) := by
    simp only [MwAnn, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply hmL | apply hmR | apply ham
  have hmi  : B (fun i : I => (P i).MiBN (V i) q G H) := by
    simp only [MiBN, h00, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB
      | assumption
  have hbx  : B (fun i : I => (P i).V0BXN (V i) Q Cζ Cξ q G H) := by
    simp only [V0BXN, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply powB | apply divB
      | assumption
  have hcl (j : Fin 4 × SK M × SK M) : B (fun i : I => (P i).CL2N (V i) Q j (l i) (r i)) := by
    simp only [CL2N, DCB, a1, momC, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB
      | assumption | apply ht | apply hmL | apply hmR
  have hcw  : B (fun i : I => (P i).CWBN (V i) Q (l i) (r i)) := by
    simp only [CWBN, DWB, AWB, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB | (apply sumB; intro)
      | assumption | apply ht | apply hmL | apply hmR | apply hmr | apply ham
  have hgen  : B (fun i : I => (P i).CObsGenNI (V i) Q (l i) (r i)) := by
    simp only [CObsGenNI, Cχ2N, CΔ2N, MW4, momC, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB | (apply sumB; intro)
      | assumption | apply hmL | apply hmR | apply hcl
  have hvar  : B (fun i : I => (P i).CObsL2N (V i) Q Cζ q (l i) (r i)) := by
    simp only [CObsL2N, L0E, L1E, TE, PopProb.CvE, L0c, L1c, KVar, Cvar, DCO2, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB
      | assumption | apply hmL | apply hmR | apply hmr | apply ham

  obtain ⟨C₁,h₁⟩ := hgen
  obtain ⟨C₂,h₂⟩ := hvar
  obtain ⟨C₃,h₃⟩ := hbx
  obtain ⟨C₄,h₄⟩ := hmw
  refine ⟨max (max C₁ (2*C₂+2*C₃)) (max C₂ C₄), ?_⟩
  intro n i
  refine transferDim Z n (P i) (l i) (r i) Cζ Cξ G H _ q ?_
  exact combineB (h₁ i) (h₂ i) (h₃ i) (h₄ i)

private lemma startB (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)  :
    let P := fun i : I => (D.sgd (M := M) i.1 i.2).pop
    (∀ j, B (fun i : I => tgtV (P i).fp j)) ∧
    (B (fun i : I => (P i).Kb (P i).fp)) ∧
    (B (fun i : I => (P i).A0 (P i).fp)) ∧
    (B (fun i : I => (P i).G0 (P i).fp)) ∧
    (B (fun i : I => (P i).c0 1)) ∧
    (B (fun i : I => vS2 (P i).FL (P i).PL (P i).fp.QR (-(P i).fp.χR))) ∧
    (B (fun i : I => vS2 (P i).FR (P i).PR (D.α • (P i).fp.QL) (-(D.α • (P i).fp.χL)))) := by
  intro P
  obtain ⟨T,k,U,X,Y,bb⟩ := uniformStart Z hM
  have ht : ∀ j, B (fun i : I => tgtV (P i).fp j) := fun j => ⟨T, fun i => (bb i.1 i.2).1 j⟩
  have hk : B (fun i : I => (P i).Kb (P i).fp) := ⟨k, fun i => (bb i.1 i.2).2.1⟩
  have ha : B (fun i : I => (P i).A0 (P i).fp) := ⟨U, fun i => (bb i.1 i.2).2.2.1⟩
  have hg : B (fun i : I => (P i).G0 (P i).fp) := ⟨U, fun i => (bb i.1 i.2).2.2.2.1⟩
  have hc : B (fun i : I => (P i).c0 1) := ⟨U, fun i => (bb i.1 i.2).2.2.2.2.1⟩
  have hv : B (fun i : I => vS2 (P i).FL (P i).PL (P i).fp.QR (-(P i).fp.χR)) :=
    ⟨X, fun i => (bb i.1 i.2).2.2.2.2.2.1⟩
  have hw : B (fun i : I => vS2 (P i).FR (P i).PR (D.α • (P i).fp.QL) (-(D.α • (P i).fp.χL))) :=
    ⟨Y, fun i => (bb i.1 i.2).2.2.2.2.2.2⟩
  exact ⟨ht, hk, ha, hg, hc, hv, hw⟩

private lemma baseB (D : MaskPop) (i₀ : I)
    (P : I → PopProb (sgdCols M) (Fin M × Fin 3) (Inp M) (Inp M))
    (eL : (fun i => (P i).PL) = fun i => D.μy.prod i.1)
    (eR : (fun i => (P i).PR) = fun i => D.μw.prod i.2)
    (base : ∀ i, g0sq (P i).FL = g0sq (P i₀).FL ∧ g0sq (P i).FR = g0sq (P i₀).FR ∧
       (P i).c00 = (P i₀).c00) :
    (∀ i : I, (P i).c00 = (P i₀).c00) ∧
    (∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FL x ^ m ∂(P i).PL)) ∧
    (∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FR x ^ m ∂(P i).PR)) := by
  have := D.py
  have := D.pw
  have gL : ∀ i : I, g0sq (P i).FL = g0sq (P i₀).FL := fun i => (base i).1
  have gR : ∀ i : I, g0sq (P i).FR = g0sq (P i₀).FR := fun i => (base i).2.1
  have h00 : ∀ i : I, (P i).c00 = (P i₀).c00 := fun i => (base i).2.2
  have hmL : ∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FL x ^ m ∂(P i).PL) :=
    mixMoment (M := M) D.μy (fun i : I => i.1) (fun i => g0sq (P i).FL) (g0sq (P i₀).FL) gL (fun i => (P i).PL) eL
  have hmR : ∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FR x ^ m ∂(P i).PR) :=
    mixMoment (M := M) D.μw (fun i : I => i.2) (fun i => g0sq (P i).FR) (g0sq (P i₀).FR) gR (fun i => (P i).PR) eR
  exact ⟨h00, hmL, hmR⟩

set_option Elab.async false
set_option maxHeartbeats 40000
private noncomputable def atLaw (D : MaskPop) (i : I) := D.sgd (M := M) i.1 i.2

private lemma lawL (D : MaskPop) (i : I) : (atLaw D i).pop.PL = D.μy.prod i.1 := rfl
private lemma lawR (D : MaskPop) (i : I) : (atLaw D i).pop.PR = D.μw.prod i.2 := rfl

private lemma lawEq (D : MaskPop) (i j : I) :
    g0sq (atLaw D i).pop.FL = g0sq (atLaw D j).pop.FL ∧
    g0sq (atLaw D i).pop.FR = g0sq (atLaw D j).pop.FR ∧
    (atLaw D i).pop.c00 = (atLaw D j).pop.c00 :=
  sameSGD (A := atLaw D i) (B := atLaw D j) rfl rfl

private lemma atB (D : MaskPop) (i₀ : I) :
    let P := fun i : I => (atLaw D i).pop
    (∀ i : I, (P i).c00 = (P i₀).c00) ∧
    (∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FL x ^ m ∂(P i).PL)) ∧
    (∀ m : ℕ, B (fun i : I => ∫ x, g0sq (P i).FR x ^ m ∂(P i).PR)) :=
  baseB D i₀ (fun i => (atLaw D i).pop) (funext (lawL D)) (funext (lawR D)) (fun i => lawEq D i i₀)

set_option maxHeartbeats 180000 in
/-- One bound for every dimension and pair of pattern laws. The fourth moments
are centred at the pooled mean, even for a row with a fixed pattern. -/
theorem uniformObs (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (q : ℕ) (Cζ Cξ L R G H : ℝ) :
    let P := fun i : I => (D.sgd (M := M) i.1 i.2).pop
    ∃ C : ℝ, ∀ (n : ℕ) (i : I),
      let A := P i
      let Q := Qs M Z n
      let l := L + 8 * (∫ y, g0sq A.FL y ∂A.PL) ^ 4
      let r := R + 8 * (∫ y, g0sq A.FR y ∂A.PR) ^ 4
      A.CObsGenNI A.fp Q l r ≤ C ∧
      2 * A.CObsL2N A.fp Q Cζ q l r + 2 * A.V0BXN A.fp Q Cζ Cξ q G H ≤ C ∧
      A.CObsL2N A.fp Q Cζ q l r ≤ C ∧ A.MwAnn A.fp Q q ≤ C := by
  intro P
  let i₀ : I := default
  obtain ⟨ht,hk,ha,hg,hc,hv,hw⟩ := startB Z hM
  obtain ⟨h00,hmL,hmR⟩ := atB D i₀
  have hα : ∀ i : I, (P i).α = D.α := fun _ => rfl
  obtain ⟨E,_,hE⟩ := unif Z hM
  have he : B (fun i : I => Real.exp ((P i).Ko (P i).fp (Qs M Z 0) 1)) :=
    ⟨Real.exp E, fun i => (abs_of_pos (Real.exp_pos _)).le.trans
      (Real.exp_le_exp.mpr (hE i.1 i.2).2.2.2.2)⟩
  exact combineObs Z q Cζ Cξ L R G H P i₀ ht hk ha hg hc hv hw hα h00 hmL hmR he


/-- Uniform second moment for the crude observable bound. -/
theorem uniformDCO (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (q : ℕ) (z : ℝ) :
    let P := fun i : I => (D.sgd (M := M) i.1 i.2).pop
    ∃ C : ℝ, ∀ (n : ℕ) (i : I), (P i).DCO2 (P i).fp (Qs M Z n) zeroObs z q ≤ C := by
  intro P
  let i₀ : I := default
  obtain ⟨ht,hk,ha,hg,hc,hv,hw⟩ := startB Z hM
  obtain ⟨h00,hmL,hmR⟩ := atB D i₀
  have hα : ∀ i : I, (P i).α = D.α := fun _ => rfl
  let V := fun i : I => (P i).fp
  have ham : B (fun i : I => (P i).aM (V i) q) := by
    simp only [aM, MSR.momR, hα]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply sqrtB | apply powB
      | assumption
  have h : B (fun i : I => (P i).DCO2 (V i) (Qs M Z 0) zeroObs z q) := by
    simp only [DCO2]
    with_reducible repeat' first
      | apply constB | apply addB | apply mulB | apply powB | apply ham
    · exact hmL _
    · exact hmR _
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun _ i => (le_abs_self _).trans (hC i)⟩


set_option maxHeartbeats 450000

private lemma maxZeroB {J : Type*} {u : J → ℝ} (h : B u) : B (fun j => max (u j) 0) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun i => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hC i)) ((abs_nonneg _).trans (hC i))

private lemma startRate {K τ Ξ : Type*} [Fintype K] [DecidableEq K] [Fintype τ]
    [TopologicalSpace Ξ] [MeasurableSpace Ξ] {Y : Lay K} (F : RowFam Ξ Y τ)
    (μ : Measure Ξ) (A T : Matrix K K ℝ) :
    variance (g0sq F) μ ≤ vS2 F μ A T ∧
    vS F μ A T ≤ (Fintype.card (K × K) : ℝ) + 1 + vS2 F μ A T := by
  let u := fun j : K × K => variance (F.yQ A T j.1 j.2) μ + variance (F.yχ A T j.1 j.2) μ
  have hu : 0 ≤ ∑ j, u j := sum_nonneg fun _ _ => add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  have hv := variance_nonneg (g0sq F) μ
  have h : ∑ j, u j ≤ 4 * (Fintype.card K : ℝ)^2 * ∑ j, u j := by
    cases isEmpty_or_nonempty K with
    | inl h => simp
    | inr h =>
      have hk : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
      exact le_mul_of_one_le_left hu (by nlinarith)
  have sq : ∀ a : ℝ, 0 ≤ a → Real.sqrt a ≤ a + 1/2 := fun a ha => by
    nlinarith [Real.sq_sqrt ha,sq_nonneg (Real.sqrt a - 1)]
  have hs : ∑ j : K × K, (Real.sqrt (variance (F.yQ A T j.1 j.2) μ) + Real.sqrt (variance (F.yχ A T j.1 j.2) μ)) ≤
      ∑ j, (u j + 1) := sum_le_sum fun j _ => by
    unfold u
    linarith only [sq _ (variance_nonneg (F.yQ A T j.1 j.2) μ),sq _ (variance_nonneg (F.yχ A T j.1 j.2) μ)]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,mul_one] at hs
  unfold vS vS2
  unfold u at hu h hs
  constructor
  · linarith
  · rw [sum_add_distrib]
    linarith [sq _ hv]

private lemma rateB {J : Type*} {u v : J → ℝ} (h : B u) (c : ℝ) (hv : ∀ i, 0 ≤ v i)
    (e : ∀ i, v i ≤ c + u i) : B v := by
  obtain ⟨C,hC⟩ := h
  exact ⟨c+C,fun i => (abs_of_nonneg (hv i)).le.trans ((e i).trans
    (add_le_add_right ((le_abs_self _).trans (hC i)) _))⟩

/-- The moment and variance terms for a fixed test under arbitrary pattern laws. -/
theorem testMoments (μ : Measure ℝ) [IsProbabilityMeasure μ] (f g : Inp M → ℝ) (mg : Measurable g) :
    ∃ C : ℝ, ∀ π : ProbabilityMeasure (Pat M), |∫ x, f x ∂(μ.prod π)| ≤ C ∧ variance g (μ.prod π) ≤ C := by
  obtain ⟨c,hc⟩ := mixB μ (fun π : ProbabilityMeasure (Pat M) => π) f
  obtain ⟨d,hd⟩ := mixB μ (fun π : ProbabilityMeasure (Pat M) => π) (fun x => g x ^ 2)
  exact ⟨max c d, fun π => ⟨(hc π).trans (le_max_left _ _), (variance_le_expectation_sq
    mg.aestronglyMeasurable).trans ((le_abs_self _).trans ((hd π).trans (le_max_right _ _)))⟩⟩

open Est.Frozen in
private lemma rateExpr {J : Type*} {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Consts ι κ)
    (M : ℕ) {g v m e a b : J → ℝ} (hg : B g) (hv : B v) (hm : B m) (he : B e)
    (ha : B a) (hb : B b) (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i) :
    B (fun i => Mask.EFam2 Q (SK M) (g i) (v i) (m i) (e i) (pa i) (pb i)) := by
  simp only [Mask.EFam2,Mask.KM2,Mask.KT2,Cvar,A1,B1,C1',K1,K2,K3,K11,K12,K13,Consts.β,Consts.base,Consts.atK,wObs]
  with_reducible repeat' first
    | apply constB | apply addB | apply mulB | apply sqrtB | apply powB | apply maxZeroB | apply divB
    | assumption

/-- The model-dependent terms in both row-test rates have simultaneous
bounds for every size and every pair of empirical pattern laws. -/
theorem uniformRates (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) {a b : I → ℝ}
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    {A B' : ℝ} (ba : ∀ i, a i ≤ A) (bb : ∀ i, b i ≤ B') :
    let P := fun i : I => (D.sgd (M := M) i.1 i.2).pop
    ∃ C : ℝ, ∀ (n : ℕ) (i : I),
      let F := P i
      let V := F.fp
      let Q := Qs M Z n
      Mask.EFam2 Q (SK M) (F.G0 V) (F.Vb V Q 1) (F.Mo V 1) (F.Eb_mean V Q) (pa i) (pb i) ≤ C ∧
      F.Mo V 1 ≤ C ∧ F.MG_msr V Q ≤ C ∧ variance (g0sq F.FL) F.PL ≤ C ∧ variance (g0sq F.FR) F.PR ≤ C := by
  intro P
  let V := fun i : I => (P i).fp
  let Q := Qs M Z 0
  let i₀ : I := default
  obtain ⟨ht,hk,ha,hg,hc,hv,hw⟩ := startB Z hM
  obtain ⟨h00,hmL,hmR⟩ := atB D i₀
  have hα : ∀ i : I, (P i).α = D.α := fun _ => rfl
  obtain ⟨E,_,hE⟩ := unif Z hM
  have he : B (fun i : I => Real.exp ((P i).Ko (P i).fp Q 1)) :=
    ⟨Real.exp E, fun i => (abs_of_pos (Real.exp_pos _)).le.trans
      (Real.exp_le_exp.mpr (hE i.1 i.2).2.2.2.2)⟩
  have hmo : B (fun i : I => (P i).Mo (V i) 1) := by
    simp only [Mo, momC, hα]
    with_reducible repeat' first | apply constB | apply addB | apply mulB | apply sqrtB | apply powB | assumption
  have hvb : B (fun i : I => (P i).Vb (V i) Q 1) := by
    simp only [Vb, hα]
    with_reducible repeat' first | apply constB | apply addB | apply mulB | assumption
  have hmg : B (fun i : I => (P i).MG_msr (V i) Q) := by
    simp only [MG_msr,aM, MSR.momR, hα]
    with_reducible repeat' first | apply constB | apply addB | apply mulB | apply sqrtB | apply powB | assumption
    · exact hmL _
    · exact hmR _
  let c := (Fintype.card (SK M × SK M) : ℝ) + 1
  have hL := fun i : I => startRate (P i).FL (P i).PL (V i).QR (-(V i).χR)
  have hR := fun i : I => startRate (P i).FR (P i).PR (D.α • (V i).QL) (-(D.α • (V i).χL))
  have hEL := rateB hv c (fun i => vS_nonneg (P i).FL (P i).PL (V i).QR (-(V i).χR)) (fun i => (hL i).2)
  have hER := rateB hw c (fun i => vS_nonneg (P i).FR (P i).PR (D.α • (V i).QL) (-(D.α • (V i).χL))) (fun i => (hR i).2)
  have heb : B (fun i : I => (P i).Eb_mean (V i) Q) := by
    simp only [Eb_mean,hα]
    exact mulB (addB (addB hEL (mulB (constB _) hER)) (constB _)) (addB he (constB _))
  obtain ⟨C,hC⟩ := rateExpr Q M hg hvb hmo heb
    ⟨A,fun i => (abs_of_nonneg (pa i)).le.trans (ba i)⟩ ⟨B',fun i => (abs_of_nonneg (pb i)).le.trans (bb i)⟩ pa pb
  obtain ⟨U,hU⟩ := hmo
  obtain ⟨W,hW⟩ := hmg
  obtain ⟨L,hl⟩ := hv
  obtain ⟨R,hr⟩ := hw
  refine ⟨max C (max U (max W (max L R))),fun n i => ?_⟩
  have l := (hL i).1.trans ((le_abs_self _).trans (hl i))
  have r := (hR i).1.trans ((le_abs_self _).trans (hr i))
  exact ⟨le_max_of_le_left ((le_abs_self _).trans (hC i)),
    le_max_of_le_right (le_max_of_le_left ((le_abs_self _).trans (hU i))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ((le_abs_self _).trans (hW i)))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left l))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right r)))⟩

end MaskPop
end GaussianComparison.MSR
