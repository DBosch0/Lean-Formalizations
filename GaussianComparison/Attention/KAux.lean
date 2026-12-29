/-
Paper IV, `app:lbk`, Step 5: the lower bound for the auxiliary problem near a point `(Θ₀, Q₀)`, given the laws of large
numbers for finitely many multipliers `Λ`.

**Status: proved.**
-/
import GaussianComparison.Attention.KPrim

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss Explore

namespace KLin

lemma entry_le_trace {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (i j : Fin k) : |S i j| ≤ trace S := by
  set s := CFC.sqrt S
  have hss : s * s = S := sq_sqrt' hS
  have e : frob s s = trace S := by rw [frob_eq_trace, sqrtT, hss]
  have h1 : S i j = ∑ l, s i l * s l j := by rw [← hss, Matrix.mul_apply]
  have h2 : (S i j) ^ 2 ≤ frob s s ^ 2 := by
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [pow_two (frob s s)]
    refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (frob_nonneg' s)
    · simp only [frob, ← pow_two]
      exact Finset.single_le_sum (f := fun i => ∑ l, s i l ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    · simp only [frob, ← pow_two]
      rw [Finset.sum_comm]
      exact Finset.single_le_sum (f := fun j => ∑ l, s l j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
  rw [← e]
  exact abs_le_of_sq_le_sq h2 (frob_nonneg' s)

/-- Entrywise neighbourhoods. -/
lemma nhds_entry {k : ℕ} {Q0 : Matrix (Fin k) (Fin k) ℝ} {S : Set (Matrix (Fin k) (Fin k) ℝ)} {T : Set (Matrix (Fin k) (Fin k) ℝ)} (h : T ∈ 𝓝[S] Q0) :
    ∃ r > 0, ∀ Q ∈ S, (∀ i j, |Q i j - Q0 i j| ≤ r) → Q ∈ T := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at h
  obtain ⟨u, hu, hut⟩ := h
  have hu' : u ∈ 𝓝 (Q0 : Fin k → Fin k → ℝ) := hu
  obtain ⟨r, hr, hb⟩ := (Metric.mem_nhds_iff (α := Fin k → Fin k → ℝ) (s := u) (x := Q0)).1 hu'
  refine ⟨r / 2, by positivity, fun Q hQ hd => hut ⟨hb ?_, hQ⟩⟩
  refine (Metric.mem_ball (α := Fin k → Fin k → ℝ) (x := Q0) (y := Q)).2 ?_
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ r / 2)).2 fun i => (dist_pi_le_iff (by positivity)).2 fun j => ?_) (half_lt_self hr)
  rw [Real.dist_eq]; exact hd i j

variable (M : GenModel)

/-- `inf_Λ [(L/4) tr(ΞΛ⁻¹) + M_Λ]`. -/
def I0 (Ξ : Matrix (Fin M.k) (Fin M.k) ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) : ℝ :=
  sInf ((fun Λ => (M.L : ℝ) / 4 * trace (Ξ * Λ⁻¹) + MenvK M Λ Θ Q) '' {Λ | Λ.PosDef})

lemma MenvK_eq (Λ : Matrix (Fin M.k) (Fin M.k) ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) :
    MenvK M Λ Θ Q = ∫ zζ, envK M Λ (HsK M zζ.1) (Wbar M Θ Q zζ.1 zζ.2) ∂zkLaw M := rfl

lemma MenvK_nonneg {Λ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΛ : Λ.PosSemidef) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) : 0 ≤ MenvK M Λ Θ Q := by
  rw [MenvK_eq]; exact integral_nonneg fun _ => envK_nonneg hΛ _ _

lemma I0_terms {Ξ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) {Λ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΛ : Λ.PosDef) :
    0 ≤ (M.L : ℝ) / 4 * trace (Ξ * Λ⁻¹) + MenvK M Λ Θ Q :=
  add_nonneg (mul_nonneg (by positivity) (trace_mul_nonneg hΞ.posSemidef hΛ.inv.posSemidef)) (MenvK_nonneg M hΛ.posSemidef Θ Q)

lemma I0_le {Ξ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) {Λ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΛ : Λ.PosDef) :
    I0 M Ξ Θ Q ≤ (M.L : ℝ) / 4 * trace (Ξ * Λ⁻¹) + MenvK M Λ Θ Q :=
  csInf_le ⟨0, by rintro _ ⟨Λ', h, rfl⟩; exact I0_terms M hΞ Θ Q h⟩ ⟨Λ, hΛ, rfl⟩

lemma I0_nonneg {Ξ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) : 0 ≤ I0 M Ξ Θ Q :=
  le_csInf (Set.Nonempty.image _ ⟨1, PosDef.one⟩) (by rintro _ ⟨Λ', h, rfl⟩; exact I0_terms M hΞ Θ Q h)

/-- The matrices `γ` and `h` of the Gordon process. -/
def gam {N p k : ℕ} (ω : Noise N p k → ℝ) : Matrix (Fin p) (Fin k) ℝ := fun i a => ω (Sum.inr (Sum.inl (i, a)))
def hh {N p k : ℕ} (ω : Noise N p k → ℝ) : Matrix (Fin N) (Fin k) ℝ := fun i a => ω (Sum.inr (Sum.inr (i, a)))

lemma PsiGor_Sh {N p k : ℕ} (hN : 0 < N) {Ξ : Matrix (Fin k) (Fin k) ℝ} {Y : Mat N k} (hY : Y ∈ Sh N Ξ) (R : Mat p k) (ω : Noise N p k → ℝ) :
    PsiGor Y R ω = √((N : ℝ) / p) * trace ((gam ω * CFC.sqrt Ξ)ᵀ * R) + trace (Yᵀ * (hh ω * CFC.sqrt (cg (p : ℝ) R R))) := by
  unfold PsiGor PsiQ
  rw [cg_Sh hN hY]
  congr 1
  · congr 1
    rw [Fintype.sum_prod_type, transpose_mul, sqrtT, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, frob_eq_tr]
    rfl
  · rw [Fintype.sum_prod_type, show Yᵀ * (hh ω * CFC.sqrt (cg (p : ℝ) R R)) = (Yᵀ * hh ω) * CFC.sqrt (cg (p : ℝ) R R) by rw [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have : CFC.sqrt (cg (p : ℝ) R R) * Yᵀ = (Y * CFC.sqrt (cg (p : ℝ) R R))ᵀ := by rw [transpose_mul, sqrtT]
    rw [this, frob_eq_tr, frob_comm]; rfl

/-- The noise of the sample `μ`. -/
def zet {n L p k : ℕ} (ω : Noise (n * L) p k → ℝ) (μ : Fin n) : Fin L × Fin k → ℝ := fun q => ω (Sum.inr (Sum.inr (finProdFinEquiv (μ, q.1), q.2)))

lemma aux_env {n p : ℕ} {z : Fin n → Fin M.L × Fin M.s → ℝ} {Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ} {Λ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΛ : Λ.PosDef)
    (ω : Noise (n * M.L) p M.k → ℝ) (U : Matrix (Fin (n * M.L)) (Fin M.k) ℝ) (Q0 Q : Matrix (Fin M.k) (Fin M.k) ℝ) {d tb : ℝ} (hd1 : d ≤ 1)
    (hd : nF (CFC.sqrt Q - CFC.sqrt Q0) ≤ d) (hb : nF (hh ω) ≤ tb * √((n * M.L : ℕ) : ℝ)) :
    ∑ μ, envK M Λ (HsK M (z μ)) (Wbar M Θ0 Q0 (z μ) (zet ω μ)) - n * (cE M Λ * (d * (1 + 2 * (tb ^ 2 * M.L)))) ≤
      GS M z (CS M z Θ0 + U) + trace ((hh ω * CFC.sqrt Q - U) * Λ * (hh ω * CFC.sqrt Q - U)ᵀ) := by
  set X := hh ω * CFC.sqrt Q - U
  set D := hh ω * (CFC.sqrt Q - CFC.sqrt Q0) with hD
  have hd0 : 0 ≤ d := (nF_nonneg _).trans hd
  have hblk : ∀ μ, blk (hh ω) μ = Matrix.of fun l b => zet ω μ (l, b) := fun μ => rfl
  have hX : trace (X * Λ * Xᵀ) = ∑ μ, trace (blk X μ * Λ * (blk X μ)ᵀ) := by
    rw [quad_eq hΛ.posSemidef, nF_sq, frob_stack]
    exact Finset.sum_congr rfl fun μ _ => by rw [quad_eq hΛ.posSemidef, nF_sq, blk_mul]
  have h1 : ∀ μ, envK M Λ (HsK M (z μ)) (Wbar M Θ0 Q0 (z μ) (zet ω μ)) ≤
      M.g (blk (CS M z Θ0 + U) μ) (HsK M (z μ)) + trace (blk X μ * Λ * (blk X μ)ᵀ) + cE M Λ * (nF (blk D μ) + nF (blk D μ) ^ 2) := fun μ => by
    have e := envK_mod hΛ.posSemidef (HsK M (z μ)) (Wbar M Θ0 Q0 (z μ) (zet ω μ)) (Wbar M Θ0 Q (z μ) (zet ω μ))
    have e1 : Wbar M Θ0 Q (z μ) (zet ω μ) - Wbar M Θ0 Q0 (z μ) (zet ω μ) = blk D μ := by
      unfold Wbar; rw [add_sub_add_left_eq_sub, ← Matrix.mul_sub, hD, blk_mul, hblk]
    have e2 := envK_le hΛ.posSemidef (HsK M (z μ)) (Wbar M Θ0 Q (z μ) (zet ω μ)) (blk (CS M z Θ0 + U) μ)
    have e3 : blk (CS M z Θ0 + U) μ - Wbar M Θ0 Q (z μ) (zet ω μ) = -blk X μ := by
      have : blk X μ = blk (hh ω) μ * CFC.sqrt Q - blk U μ := by rw [← blk_mul]; rfl
      rw [this, blk_add, CS, blk_stk, hblk]; unfold Wbar; abel
    rw [e3, transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at e2
    rw [e1] at e
    linarith
  have h2 := Finset.sum_le_sum fun μ (_ : μ ∈ (univ : Finset (Fin n))) => h1 μ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hX, ← Finset.mul_sum] at h2
  have hh2 : ∑ μ, nF (blk (hh ω) μ) ^ 2 ≤ n * (tb ^ 2 * M.L) := by
    have : ∑ μ, nF (blk (hh ω) μ) ^ 2 = nF (hh ω) ^ 2 := by rw [nF_sq, frob_stack]; exact Finset.sum_congr rfl fun μ _ => nF_sq _
    rw [this]
    refine (pow_le_pow_left₀ (nF_nonneg _) hb 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have h3 : ∑ μ, (nF (blk D μ) + nF (blk D μ) ^ 2) ≤ n * (d * (1 + 2 * (tb ^ 2 * M.L))) := by
    have a : ∀ μ, nF (blk D μ) + nF (blk D μ) ^ 2 ≤ d * (1 + 2 * nF (blk (hh ω) μ) ^ 2) := fun μ => by
      have b1 : nF (blk D μ) ≤ nF (blk (hh ω) μ) * d := by rw [hD, blk_mul]; exact (nF_mul _ _).trans (mul_le_mul_of_nonneg_left hd (nF_nonneg _))
      have b0 := nF_nonneg (blk (hh ω) μ)
      have b2 := pow_le_pow_left₀ (nF_nonneg _) b1 2
      have b3 : (nF (blk (hh ω) μ) * d) ^ 2 ≤ nF (blk (hh ω) μ) ^ 2 * d := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      have b4 : nF (blk (hh ω) μ) * d ≤ (1 + nF (blk (hh ω) μ) ^ 2) * d := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (nF (blk (hh ω) μ) - 1)]) hd0
      linarith
    refine (Finset.sum_le_sum fun μ _ => a μ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have : (∑ _μ : Fin n, (1 : ℝ)) = n := by simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hh2 hd0]
  have h4 := mul_le_mul_of_nonneg_left h3 (cE_nonneg (M := M) (Λ := Λ))
  have e5 : (n : ℝ) * (cE M Λ * (d * (1 + 2 * (tb ^ 2 * M.L)))) = cE M Λ * (n * (d * (1 + 2 * (tb ^ 2 * M.L)))) := by ring
  rw [e5]
  unfold GS
  linarith

lemma inner_ge {N k : ℕ} (hN : 0 < N) {Ξ P : Matrix (Fin k) (Fin k) ℝ} {X Y : Matrix (Fin N) (Fin k) ℝ} {ε0 : ℝ} (hε0 : 0 ≤ ε0)
    (hY : √(N : ℝ) * tS Ξ (((√(N : ℝ))⁻¹ • X)ᵀ * ((√(N : ℝ))⁻¹ • X)) - ε0 ≤ trace (Yᵀ * ((√(N : ℝ))⁻¹ • X)))
    (hP : vS Ξ P (((√(N : ℝ))⁻¹ • X)ᵀ * ((√(N : ℝ))⁻¹ • X)) ≤ tS Ξ (((√(N : ℝ))⁻¹ • X)ᵀ * ((√(N : ℝ))⁻¹ • X)) + ε0) :
    (N : ℝ) * (trace (P * Ξ) / 2) + trace (X * ((2 : ℝ)⁻¹ • P⁻¹) * Xᵀ) - 2 * (N : ℝ) * ε0 ≤ trace (Yᵀ * X) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set sN := √(N : ℝ)
  have hsN : 0 < sN := Real.sqrt_pos.2 hNr
  have hs2 : sN * sN = N := Real.mul_self_sqrt hNr.le
  have h1 : trace (Yᵀ * X) = sN * trace (Yᵀ * (sN⁻¹ • X)) := by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsN.ne', one_mul]
  have h2 : sN ≤ N := by
    have : (1 : ℝ) ≤ sN := Real.one_le_sqrt.2 (by exact_mod_cast hN)
    nlinarith
  have hq : trace (X * ((2 : ℝ)⁻¹ • P⁻¹) * Xᵀ) = trace (P⁻¹ * (Xᵀ * X)) / 2 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]; ring
  have hX2 : (sN⁻¹ • X)ᵀ * (sN⁻¹ • X) = (N : ℝ)⁻¹ • (Xᵀ * X) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, hs2]
  have h3 : trace (X * ((2 : ℝ)⁻¹ • P⁻¹) * Xᵀ) = N * (trace (P⁻¹ * ((sN⁻¹ • X)ᵀ * (sN⁻¹ • X))) / 2) := by
    rw [hq, hX2, Matrix.mul_smul, trace_smul, smul_eq_mul]; field_simp
  rw [h1, h3]
  unfold vS at hP
  generalize tS Ξ ((sN⁻¹ • X)ᵀ * (sN⁻¹ • X)) = T at *
  generalize trace (P⁻¹ * ((sN⁻¹ • X)ᵀ * (sN⁻¹ • X))) = V at *
  generalize trace (Yᵀ * (sN⁻¹ • X)) = W at *
  have h5 := mul_le_mul_of_nonneg_left hY hsN.le
  have h6 := mul_le_mul_of_nonneg_left hP hNr.le
  have h7 := mul_le_mul_of_nonneg_right h2 hε0
  have h8 : sN * (sN * T - ε0) = N * T - sN * ε0 := by rw [← hs2]; ring
  rw [h8] at h5
  linarith

/-- **The local lower bound for the auxiliary problem.** -/
lemma aux_ge {α : ℝ} {Ξ Q0 : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) (hQ0 : Q0.PosSemidef) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ)
    {ε0 tb Cu : ℝ} (hε0 : 0 < ε0) (htb : 0 ≤ tb) (hCu : 0 ≤ Cu) :
    ∃ F : Finset (Matrix (Fin M.k) (Fin M.k) ℝ), (∀ Λ ∈ F, Λ.PosDef) ∧ ∃ r > 0, ∀ {ε δ : ℝ}, 0 < ε → ε + δ ≤ r → ∀ {n p : ℕ}, 0 < n → 0 < p → M.k ≤ n * M.L →
      √(((n * M.L : ℕ) : ℝ) * p) ≤ n * (√((M.L : ℝ) / α) + r) →
      ∀ (z : Fin n → Fin M.L × Fin M.s → ℝ) (ω : Noise (n * M.L) p M.k → ℝ), (∀ i j, |(cg (p : ℝ) (gam ω) (gam ω)) i j - (1 : Matrix (Fin M.k) (Fin M.k) ℝ) i j| ≤ r) →
      nF (hh ω) ≤ tb * √((n * M.L : ℕ) : ℝ) →
      (∀ Λ ∈ F, n * (MenvK M Λ Θ0 Q0 - ε0) ≤ ∑ μ, envK M Λ (HsK M (z μ)) (Wbar M Θ0 Q0 (z μ) (zet ω μ))) →
      ∀ Ru ∈ SRs M.k (n * M.L) p Q0 ε δ Cu, ∃ Y ∈ Sh (n * M.L) Ξ,
        n * (-√((M.L : ℝ) / α) * tS Ξ Q0 + I0 M Ξ Θ0 Q0 - (2 * √((M.L : ℝ) / α) + 3 + 2 * M.L) * ε0) ≤ PsiGor Y Ru.1 ω + fL M z Θ0 Y Ru := by
  classical
  set κ := √((M.L : ℝ) / α) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  set q := nF (CFC.sqrt Q0) + 1
  have hq0 : 0 ≤ q := by have := nF_nonneg (CFC.sqrt Q0); positivity
  set B := (tb * q + Cu) ^ 2
  have hKScl : IsClosed {S : Matrix (Fin M.k) (Fin M.k) ℝ | S.PosSemidef ∧ trace S ≤ B} := by
    have hc : Continuous fun S : Matrix (Fin M.k) (Fin M.k) ℝ => trace S := by fun_prop
    exact (isClosed_psd M.k).inter (isClosed_le hc continuous_const)
  have hKS : IsCompact {S : Matrix (Fin M.k) (Fin M.k) ℝ | S.PosSemidef ∧ trace S ≤ B} :=
    compact_mat (B := B) hKScl fun S hS i j => (entry_le_trace hS.1 i j).trans hS.2
  obtain ⟨F0, hF0, hF0b⟩ := finite_P hΞ hKS (fun S hS => hS.1) hε0
  set F := F0.image fun P => (2 : ℝ)⁻¹ • P⁻¹
  have hF : ∀ Λ ∈ F, Λ.PosDef := fun Λ hΛ => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hΛ
    exact (hF0 P hP).inv.smul (by norm_num)
  set cm := ∑ Λ ∈ F, cE M Λ
  have hcm : ∀ Λ ∈ F, cE M Λ ≤ cm := fun Λ h => Finset.single_le_sum (f := fun Λ => cE M Λ) (fun _ _ => cE_nonneg) h
  have hcm0 : 0 ≤ cm := Finset.sum_nonneg fun _ _ => cE_nonneg
  set w := 1 + 2 * (tb ^ 2 * M.L)
  have hw : 0 < w := by positivity
  set d := min 1 (ε0 / ((cm + 1) * w))
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdw : cm * (d * w) ≤ ε0 := by
    have h1 : d ≤ ε0 / ((cm + 1) * w) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < (cm + 1) * w)).1 h1
    nlinarith [mul_pos hd0 hw]
  -- the square root near `Q₀`
  obtain ⟨r1, hr1, hr1b⟩ := nhds_entry (Q0 := Q0) (S := {S | S.PosSemidef}) (T := {Q | nF (CFC.sqrt Q - CFC.sqrt Q0) < d}) (by
    have h1 := (GaussianComparison.Bridge.cont_sqrt_psd (K := Fin M.k)) Q0 hQ0
    have h2 : Continuous fun A : Matrix (Fin M.k) (Fin M.k) ℝ => nF (A - CFC.sqrt Q0) := by unfold nF frob; simp only [Matrix.sub_apply]; fun_prop
    have h3 := h2.continuousAt.comp_continuousWithinAt h1
    exact h3.eventually (gt_mem_nhds (by simpa [nF, frob] using hd0)))
  -- the multiplier of the outer term
  obtain ⟨P0, hP0, hP0b⟩ := exists_P hΞ hQ0 hε0
  set v : Matrix (Fin M.k) (Fin M.k) ℝ → Matrix (Fin M.k) (Fin M.k) ℝ → ℝ := fun G Q => (trace (P0 * (CFC.sqrt Ξ * G * CFC.sqrt Ξ)) + trace (P0⁻¹ * Q)) / 2 with hv
  have hsΞ : CFC.sqrt Ξ * (1 : Matrix (Fin M.k) (Fin M.k) ℝ) * CFC.sqrt Ξ = Ξ := by rw [Matrix.mul_one, sq_sqrt' hΞ.posSemidef]
  obtain ⟨r2, hr2, hr2b⟩ := nhds_entry (Q0 := (1 : Matrix (Fin M.k) (Fin M.k) ℝ)) (S := Set.univ) (T := {G | trace (P0 * (CFC.sqrt Ξ * G * CFC.sqrt Ξ)) < trace (P0 * Ξ) + ε0}) (by
    rw [nhdsWithin_univ]
    have h2 : Continuous fun G : Matrix (Fin M.k) (Fin M.k) ℝ => trace (P0 * (CFC.sqrt Ξ * G * CFC.sqrt Ξ)) := by fun_prop
    exact h2.continuousAt.eventually (gt_mem_nhds (by show trace (P0 * (CFC.sqrt Ξ * (1 : Matrix (Fin M.k) (Fin M.k) ℝ) * CFC.sqrt Ξ)) < _; rw [hsΞ]; linarith)))
  obtain ⟨r3, hr3, hr3b⟩ := nhds_entry (Q0 := Q0) (S := Set.univ) (T := {Q | trace (P0⁻¹ * Q) < trace (P0⁻¹ * Q0) + ε0}) (by
    rw [nhdsWithin_univ]
    have h2 : Continuous fun Q : Matrix (Fin M.k) (Fin M.k) ℝ => trace (P0⁻¹ * Q) := by fun_prop
    exact h2.continuousAt.eventually (gt_mem_nhds (by linarith)))
  have htS0 : 0 ≤ tS Ξ Q0 := (sqrt_psd _).trace_nonneg
  set r4 := ε0 / (tS Ξ Q0 + 2 * ε0 + 1)
  have hr4 : 0 < r4 := by positivity
  refine ⟨F, hF, min (min r1 r2) (min r3 r4), lt_min (lt_min hr1 hr2) (lt_min hr3 hr4), ?_⟩
  intro ε δ hε hεδ n p hn hp hkN hratio z ω hG hb hLLN Ru hRu
  obtain ⟨⟨hQpsd, hQe⟩, hUu⟩ := hRu
  set Q := cg (p : ℝ) Ru.1 Ru.1 with hQ
  have hNpos : 0 < n * M.L := Nat.mul_pos hn M.hL
  have hNr : (0 : ℝ) < ((n * M.L : ℕ) : ℝ) := Nat.cast_pos.2 hNpos
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hQp : Q.PosSemidef := (KRs_pd hε Q ⟨hQpsd, hQe⟩).posSemidef
  have hQd : ∀ i j, |Q i j - Q0 i j| ≤ ε + δ := fun i j => by
    have h1 := hQe i j
    have h2 : Q i j - Q0 i j = (Q i j - (Q0 + ε • (1 : Matrix (Fin M.k) (Fin M.k) ℝ)) i j) + ε * (1 : Matrix (Fin M.k) (Fin M.k) ℝ) i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h3 : |ε * (1 : Matrix (Fin M.k) (Fin M.k) ℝ) i j| ≤ ε := by
      rw [abs_mul, abs_of_pos hε, Matrix.one_apply]; split_ifs <;> simp [hε.le]
    rw [h2]; linarith [abs_add_le (Q i j - (Q0 + ε • (1 : Matrix (Fin M.k) (Fin M.k) ℝ)) i j) (ε * (1 : Matrix (Fin M.k) (Fin M.k) ℝ) i j)]
  have hrle : ∀ {x}, x ≤ min (min r1 r2) (min r3 r4) → x ≤ r1 ∧ x ≤ r2 ∧ x ≤ r3 ∧ x ≤ r4 := fun h => by
    simp only [le_min_iff] at h; exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  have hsq := hr1b Q hQp fun i j => (hQd i j).trans (hrle hεδ).1
  have hsqd : nF (CFC.sqrt Q - CFC.sqrt Q0) ≤ d := le_of_lt hsq
  set G := cg (p : ℝ) (gam ω) (gam ω) with hGdef
  have hGp : G.PosSemidef := (gram_psd (gam ω)).smul (inv_nonneg.2 hpr.le)
  have hv1 := hr2b G (Set.mem_univ _) fun i j => (hG i j).trans (min_le_left _ _ |>.trans (min_le_right _ _))
  have hv2 := hr3b Q (Set.mem_univ _) fun i j => (hQd i j).trans (hrle hεδ).2.2.1
  have hvle : v G Q ≤ tS Ξ Q0 + 2 * ε0 := by
    have : vS Ξ P0 Q0 = (trace (P0 * Ξ) + trace (P0⁻¹ * Q0)) / 2 := rfl
    simp only [hv]; simp only [Set.mem_ofPred_eq] at hv1 hv2; linarith
  have hv0 : 0 ≤ v G Q := by
    simp only [hv]
    have := trace_mul_nonneg hP0.posSemidef (D_psd Ξ hGp)
    have := trace_mul_nonneg hP0.inv.posSemidef hQp
    positivity
  -- the outer term
  have hout : -(n * (κ * tS Ξ Q0 + (2 * κ + 1) * ε0)) ≤ √(((n * M.L : ℕ) : ℝ) / p) * trace ((gam ω * CFC.sqrt Ξ)ᵀ * Ru.1) := by
    have h1 := abs_trace_le_P hP0 (gam ω * CFC.sqrt Ξ) Ru.1
    have h2 : (gam ω * CFC.sqrt Ξ)ᵀ * (gam ω * CFC.sqrt Ξ) = (p : ℝ) • (CFC.sqrt Ξ * G * CFC.sqrt Ξ) := by
      rw [transpose_mul, sqrtT, hGdef, cg, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hpr.ne', one_smul]; simp only [Matrix.mul_assoc]
    have h3 : Ru.1ᵀ * Ru.1 = (p : ℝ) • Q := by rw [hQ, cg, smul_smul, mul_inv_cancel₀ hpr.ne', one_smul]
    rw [h2, h3, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ← mul_add, mul_div_assoc] at h1
    change _ ≤ (p : ℝ) * v G Q at h1
    have h4 : √(((n * M.L : ℕ) : ℝ) / p) * p = √(((n * M.L : ℕ) : ℝ) * p) := by
      rw [Real.sqrt_div hNr.le, Real.sqrt_mul hNr.le]
      have hs := Real.sqrt_pos.2 hpr
      have := Real.mul_self_sqrt hpr.le
      field_simp; nlinarith
    have h5 : √(((n * M.L : ℕ) : ℝ) / p) * (p * v G Q) ≤ n * (κ * tS Ξ Q0 + (2 * κ + 1) * ε0) := by
      rw [← mul_assoc, h4]
      refine (mul_le_mul_of_nonneg_right hratio hv0).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hnr.le
      set rr := min (min r1 r2) (min r3 r4)
      have a1 : rr ≤ r4 := (hrle le_rfl).2.2.2
      have a0 : 0 < rr := lt_min (lt_min hr1 hr2) (lt_min hr3 hr4)
      have a2 : r4 * (tS Ξ Q0 + 2 * ε0) ≤ ε0 := by
        have : r4 * (tS Ξ Q0 + 2 * ε0 + 1) = ε0 := by simp only [r4]; field_simp
        nlinarith
      calc (κ + rr) * v G Q ≤ (κ + rr) * (tS Ξ Q0 + 2 * ε0) := mul_le_mul_of_nonneg_left hvle (by positivity)
        _ = κ * (tS Ξ Q0 + 2 * ε0) + rr * (tS Ξ Q0 + 2 * ε0) := by ring
        _ ≤ κ * (tS Ξ Q0 + 2 * ε0) + r4 * (tS Ξ Q0 + 2 * ε0) := by gcongr
        _ ≤ _ := by linarith
    have h6 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (((n * M.L : ℕ) : ℝ) / p))
    have h7 := mul_le_mul_of_nonneg_left (neg_abs_le (trace ((gam ω * CFC.sqrt Ξ)ᵀ * Ru.1))) (Real.sqrt_nonneg (((n * M.L : ℕ) : ℝ) / p))
    linarith
  -- the inner term
  set U := uM Ru.2
  set X := hh ω * CFC.sqrt Q - U with hX
  set sN := √((n * M.L : ℕ) : ℝ)
  have hsN : 0 < sN := Real.sqrt_pos.2 hNr
  have hs2 : sN * sN = ((n * M.L : ℕ) : ℝ) := Real.mul_self_sqrt hNr.le
  have hUn : nF U ≤ Cu * sN := by
    unfold nF; rw [← sum_uM]
    refine Real.sqrt_le_iff.2 ⟨by positivity, hUu.trans (le_of_eq ?_)⟩
    rw [mul_pow, pow_two sN, hs2]
  have hXn : nF X ≤ (tb * q + Cu) * sN := by
    have h1 : nF X ≤ nF (hh ω * CFC.sqrt Q) + nF U := by rw [hX, sub_eq_add_neg, ← nF_neg U]; exact nF_add _ _
    have h2 : nF (CFC.sqrt Q) ≤ q := by
      have := nF_add (CFC.sqrt Q - CFC.sqrt Q0) (CFC.sqrt Q0)
      rw [sub_add_cancel] at this; simp only [q]; linarith
    have h3 : nF (hh ω * CFC.sqrt Q) ≤ tb * sN * q := (nF_mul _ _).trans (mul_le_mul hb h2 (nF_nonneg _) (by positivity))
    linarith
  set X' := sN⁻¹ • X
  have hX'2 : X'ᵀ * X' = ((n * M.L : ℕ) : ℝ)⁻¹ • (Xᵀ * X) := by
    simp only [X']; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, hs2]
  have hSmem : X'ᵀ * X' ∈ {S : Matrix (Fin M.k) (Fin M.k) ℝ | S.PosSemidef ∧ trace S ≤ B} := by
    refine ⟨gram_psd _, ?_⟩
    rw [← frob_eq_trace, ← nF_sq]
    refine pow_le_pow_left₀ (nF_nonneg _) ?_ 2
    simp only [X']
    rw [nF_smul, abs_of_pos (inv_pos.2 hsN), inv_mul_le_iff₀ hsN]; linarith
  obtain ⟨P, hPF, hPb⟩ := hF0b _ hSmem
  obtain ⟨Y, hY, hYb⟩ := exists_Y hkN hΞ X' hε0
  refine ⟨Y, hY, ?_⟩
  set Λ := (2 : ℝ)⁻¹ • P⁻¹ with hΛdef
  have hΛF : Λ ∈ F := Finset.mem_image_of_mem _ hPF
  have hΛ := hF Λ hΛF
  have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 (hF0 P hPF).isUnit
  have hΛi : Λ⁻¹ = (2 : ℝ) • P := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hΛdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hPu]; norm_num
  have hin : ((n * M.L : ℕ) : ℝ) * (trace (P * Ξ) / 2) + trace (X * Λ * Xᵀ) - 2 * ((n * M.L : ℕ) : ℝ) * ε0 ≤ trace (Yᵀ * X) :=
    inner_ge hNpos hε0.le hYb hPb
  have henv := aux_env M (z := z) (Θ0 := Θ0) hΛ ω U Q0 Q hd1 hsqd hb
  have hL := hLLN Λ hΛF
  have hcd : cE M Λ * (d * w) ≤ ε0 := (mul_le_mul_of_nonneg_right (hcm Λ hΛF) (by positivity)).trans hdw
  have hI := I0_le M hΞ Θ0 Q0 hΛ
  have hΛt : (M.L : ℝ) / 4 * trace (Ξ * Λ⁻¹) = M.L * (trace (P * Ξ) / 2) := by
    rw [hΛi, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.trace_mul_comm]; ring
  rw [hΛt] at hI
  have hPsi := PsiGor_Sh hNpos hY Ru.1 ω
  have hfL : trace (Yᵀ * (hh ω * CFC.sqrt Q)) + fL M z Θ0 Y Ru = trace (Yᵀ * X) + GS M z (CS M z Θ0 + U) := by
    unfold fL; rw [hX, Matrix.mul_sub, trace_sub]; ring
  rw [hPsi, add_assoc (√(((n * M.L : ℕ) : ℝ) / p) * trace ((gam ω * CFC.sqrt Ξ)ᵀ * Ru.1)), hfL]
  have hNe : ((n * M.L : ℕ) : ℝ) = n * M.L := by push_cast; ring
  rw [hNe] at hin
  have k1 := mul_le_mul_of_nonneg_left hcd hnr.le
  have k2 := mul_le_mul_of_nonneg_left hI hnr.le
  have e : (n : ℝ) * (-κ * tS Ξ Q0 + I0 M Ξ Θ0 Q0 - (2 * κ + 3 + 2 * M.L) * ε0) =
      -(n * (κ * tS Ξ Q0 + (2 * κ + 1) * ε0)) + (n * I0 M Ξ Θ0 Q0 - 2 * (n * M.L) * ε0 - 2 * (n * ε0)) := by ring
  rw [e]
  refine add_le_add hout ?_
  linarith

end KLin

end GaussianComparison.Attention
