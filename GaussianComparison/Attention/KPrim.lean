/-
Paper IV, `app:lbk`, Steps 2–4: the landscape `f(Y,(R,U)) = −tr(YᵀU) + Σ_μ g(C_μ(Θ₀)+U_μ, H*_μ)`, its modulus, and the
comparison of the risk with the primary min–max value.

**Status: proved.**
-/
import GaussianComparison.Attention.KPoint

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss Explore

namespace KLin

/-! ### Stacking -/

section Stack

variable {n L k p : ℕ}

/-- The block `μ` of a stacked matrix. -/
def blk (A : Matrix (Fin (n * L)) (Fin k) ℝ) (μ : Fin n) : Matrix (Fin L) (Fin k) ℝ := fun l b => A (finProdFinEquiv (μ, l)) b

/-- Stacking. -/
def stk (B : Fin n → Matrix (Fin L) (Fin k) ℝ) : Matrix (Fin (n * L)) (Fin k) ℝ := fun i b => B (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 b

@[simp] lemma blk_stk (B : Fin n → Matrix (Fin L) (Fin k) ℝ) (μ : Fin n) : blk (stk B) μ = B μ := by
  ext l b; simp [blk, stk]

@[simp] lemma stk_blk (A : Matrix (Fin (n * L)) (Fin k) ℝ) : stk (blk A) = A := by
  ext i b; simp only [blk, stk]
  rw [show ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) = finProdFinEquiv.symm i from rfl, Equiv.apply_symm_apply]

lemma sum_stack (F : Fin (n * L) → ℝ) : ∑ i, F i = ∑ μ, ∑ l, F (finProdFinEquiv (μ, l)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

lemma frob_stack (A B : Matrix (Fin (n * L)) (Fin k) ℝ) : frob A B = ∑ μ, frob (blk A μ) (blk B μ) := sum_stack _

lemma blk_add (A B : Matrix (Fin (n * L)) (Fin k) ℝ) (μ : Fin n) : blk (A + B) μ = blk A μ + blk B μ := rfl
lemma blk_sub (A B : Matrix (Fin (n * L)) (Fin k) ℝ) (μ : Fin n) : blk (A - B) μ = blk A μ - blk B μ := rfl
lemma blk_mul (A : Matrix (Fin (n * L)) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ) (μ : Fin n) : blk (A * T) μ = blk A μ * T := rfl

/-- The vector form of `U`. -/
def uM {N : ℕ} (u : Fin (N * k) → ℝ) : Matrix (Fin N) (Fin k) ℝ := fun i b => u (finProdFinEquiv (i, b))
def uV {N : ℕ} (U : Matrix (Fin N) (Fin k) ℝ) : Fin (N * k) → ℝ := fun i => U (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] lemma uM_uV {N : ℕ} (U : Matrix (Fin N) (Fin k) ℝ) : uM (uV U) = U := by ext i b; simp [uM, uV]

lemma sum_uM {N : ℕ} (u : Fin (N * k) → ℝ) : ∑ i, u i ^ 2 = frob (uM u) (uM u) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [frob, uM, pow_two]

lemma uM_sub {N : ℕ} (u u' : Fin (N * k) → ℝ) : uM u - uM u' = uM (fun i => u i - u' i) := rfl

end Stack

variable (M : GenModel) {n p : ℕ}

/-- The stacked low-dimensional fields. -/
def CS (z : Fin n → Fin M.L × Fin M.s → ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) : Matrix (Fin (n * M.L)) (Fin M.k) ℝ := stk fun μ => Cz M (z μ) Θ

/-- The total loss of stacked fields. -/
def GS (z : Fin n → Fin M.L × Fin M.s → ℝ) (H : Matrix (Fin (n * M.L)) (Fin M.k) ℝ) : ℝ := ∑ μ, M.g (blk H μ) (HsK M (z μ))

/-- The landscape. -/
def fL (z : Fin n → Fin M.L × Fin M.s → ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Y : Mat (n * M.L) M.k) (Ru : Mat p M.k × (Fin (n * M.L * M.k) → ℝ)) : ℝ :=
  -trace (Yᵀ * uM Ru.2) + GS M z (CS M z Θ + uM Ru.2)

lemma GS_bd (z : Fin n → Fin M.L × Fin M.s → ℝ) (H : Matrix (Fin (n * M.L)) (Fin M.k) ℝ) : 0 ≤ GS M z H ∧ GS M z H ≤ n * M.G := by
  refine ⟨Finset.sum_nonneg fun μ _ => (M.gbd _ _).1, (Finset.sum_le_sum fun μ _ => (M.gbd _ _).2).trans ?_⟩
  simp

lemma GS_lip (z : Fin n → Fin M.L × Fin M.s → ℝ) (H H' : Matrix (Fin (n * M.L)) (Fin M.k) ℝ) :
    |GS M z H - GS M z H'| ≤ |M.Kc| * √(3 * (n + frob H H + frob H' H')) * nF (H - H') := by
  have hs : ∀ (A : Matrix (Fin (n * M.L)) (Fin M.k) ℝ), ∑ μ, √(fro2 (blk A μ)) ^ 2 = frob A A := fun A => by
    rw [frob_stack]; exact Finset.sum_congr rfl fun μ _ => by rw [fro2_eq]; exact nF_sq _
  calc |GS M z H - GS M z H'| ≤ ∑ μ, |M.g (blk H μ) (HsK M (z μ)) - M.g (blk H' μ) (HsK M (z μ))| := by
        unfold GS; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ μ, |M.Kc| * ((1 + √(fro2 (blk H μ)) + √(fro2 (blk H' μ))) * √(fro2 (blk (H - H') μ))) := Finset.sum_le_sum fun μ _ => by
        refine (M.glip _ _ _).trans ?_
        rw [mul_assoc, blk_sub]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = |M.Kc| * ∑ μ, (1 + √(fro2 (blk H μ)) + √(fro2 (blk H' μ))) * √(fro2 (blk (H - H') μ)) := by rw [Finset.mul_sum]
    _ ≤ |M.Kc| * (√(3 * (n + frob H H + frob H' H')) * nF (H - H')) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun μ => 1 + √(fro2 (blk H μ)) + √(fro2 (blk H' μ))) (fun μ => √(fro2 (blk (H - H') μ)))
        have h1 : ∑ μ : Fin n, (1 + √(fro2 (blk H μ)) + √(fro2 (blk H' μ))) ^ 2 ≤ 3 * (n + frob H H + frob H' H') := by
          rw [← hs H, ← hs H']
          have e : (n : ℝ) = ∑ _μ : Fin n, (1 : ℝ) := by simp
          rw [e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun μ _ => ?_
          nlinarith [sq_nonneg (1 - √(fro2 (blk H μ))), sq_nonneg (1 - √(fro2 (blk H' μ))), sq_nonneg (√(fro2 (blk H μ)) - √(fro2 (blk H' μ)))]
        rw [hs (H - H')] at cs
        unfold nF
        rw [← Real.sqrt_mul (by have := frob_nonneg' H; have := frob_nonneg' H'; positivity)]
        exact Real.le_sqrt_of_sq_le (cs.trans (mul_le_mul_of_nonneg_right h1 (frob_nonneg' _)))
    _ = _ := by ring

/-- The outer index set. -/
def KRs (k : ℕ) (Q0 : Matrix (Fin k) (Fin k) ℝ) (ε δ : ℝ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {Q | (Q - ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef ∧ ∀ i j, |Q i j - (Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j| ≤ δ}

def SRs (k : ℕ) (N p : ℕ) (Q0 : Matrix (Fin k) (Fin k) ℝ) (ε δ Cu : ℝ) : Set (Mat p k × (Fin (N * k) → ℝ)) :=
  {Ru | cg (p : ℝ) Ru.1 Ru.1 ∈ KRs k Q0 ε δ ∧ ∑ i, Ru.2 i ^ 2 ≤ Cu ^ 2 * N}

lemma isClosed_psd (k : ℕ) : IsClosed {S : Matrix (Fin k) (Fin k) ℝ | S.PosSemidef} := by
  have : {S : Matrix (Fin k) (Fin k) ℝ | S.PosSemidef} = {S | Sᵀ = S} ∩ ⋂ w : Fin k → ℝ, {S | 0 ≤ w ⬝ᵥ (S *ᵥ w)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [posSemidef_iff_dotProduct_mulVec]
    simp only [star_trivial, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [this]
  exact (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun w => isClosed_le continuous_const (by fun_prop))

lemma KRs_closed (k : ℕ) (Q0 : Matrix (Fin k) (Fin k) ℝ) (ε δ : ℝ) : IsClosed (KRs k Q0 ε δ) := by
  have h1 : IsClosed {Q : Matrix (Fin k) (Fin k) ℝ | (Q - ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef} :=
    (isClosed_psd k).preimage (f := fun Q : Matrix (Fin k) (Fin k) ℝ => Q - ε • (1 : Matrix (Fin k) (Fin k) ℝ)) (by fun_prop)
  have h2 : IsClosed {Q : Matrix (Fin k) (Fin k) ℝ | ∀ i j, |Q i j - (Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j| ≤ δ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (((continuous_id.matrix_elem i j).sub continuous_const).abs) continuous_const
  exact h1.inter h2

lemma KRs_compact (k : ℕ) (Q0 : Matrix (Fin k) (Fin k) ℝ) (ε δ : ℝ) : IsCompact (KRs k Q0 ε δ) := by
  refine compact_mat (KRs_closed k Q0 ε δ) (B := δ + ∑ i, ∑ j, |(Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j|) fun A hA i j => ?_
  have h1 := hA.2 i j
  have h2 : |(Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j| ≤ ∑ i, ∑ j, |(Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j| :=
    (Finset.single_le_sum (f := fun j => |(Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |(Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  have h3 := abs_sub_abs_le_abs_sub (A i j) ((Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)) i j)
  linarith

lemma KRs_pd {k : ℕ} {Q0 : Matrix (Fin k) (Fin k) ℝ} {ε δ : ℝ} (hε : 0 < ε) : ∀ Q ∈ KRs k Q0 ε δ, Q.PosDef := fun Q hQ => by
  have := PosDef.posSemidef_add hQ.1 (PosDef.one.smul hε)
  rwa [sub_add_cancel] at this

lemma SRs_compact (k N p : ℕ) (hp : 0 < p) (Q0 : Matrix (Fin k) (Fin k) ℝ) (ε δ Cu : ℝ) :
    IsCompact (X := Matrix (Fin p) (Fin k) ℝ × (Fin (N * k) → ℝ)) (SRs k N p Q0 ε δ Cu) := by
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  obtain ⟨B, hB⟩ := ((KRs_compact k Q0 ε δ).image (f := fun Q => trace Q) (by fun_prop)).bddAbove
  have hcl : IsClosed (X := Matrix (Fin p) (Fin k) ℝ) {R | cg (p : ℝ) R R ∈ KRs k Q0 ε δ} :=
    (KRs_closed k Q0 ε δ).preimage (f := fun R : Matrix (Fin p) (Fin k) ℝ => cg (p : ℝ) R R) (by unfold cg; fun_prop)
  have h1 : IsCompact (X := Matrix (Fin p) (Fin k) ℝ) {R | cg (p : ℝ) R R ∈ KRs k Q0 ε δ} := by
    refine compact_mat hcl (B := √(p * B)) fun R hR i j => Real.abs_le_sqrt ((entry_sq_le_frob R i j).trans ?_)
    have h2 : trace (cg (p : ℝ) R R) ≤ B := hB ⟨_, hR, rfl⟩
    have h3 : frob R R = p * trace (cg (p : ℝ) R R) := by
      rw [frob_eq_trace, cg, trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpr.ne', one_mul]
    rw [h3]; exact mul_le_mul_of_nonneg_left h2 hpr.le
  have h2 : IsCompact {u : Fin (N * k) → ℝ | ∑ i, u i ^ 2 ≤ Cu ^ 2 * N} := by
    have h : IsCompact (Set.univ.pi fun _ : Fin (N * k) => Set.Icc (-√(Cu ^ 2 * N)) (√(Cu ^ 2 * N))) := isCompact_univ_pi fun _ => isCompact_Icc
    refine h.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun u hu i _ => abs_le.1 (Real.abs_le_sqrt ?_)
    exact (Finset.single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hu
  exact h1.prod h2

/-- The outer index set is non-empty: `k` rows carry the Gram matrix. -/
lemma SRs_nonempty (k N p : ℕ) {Q0 : Matrix (Fin k) (Fin k) ℝ} (hQ0 : Q0.PosSemidef) {ε δ Cu : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hkp : k ≤ p) (hp : 0 < p) :
    (SRs k N p Q0 ε δ Cu).Nonempty := by
  have hQ : (Q0 + ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := hQ0.add (PosDef.one.smul hε).posSemidef
  obtain ⟨R, hR⟩ := Sh_nonempty hkp hQ
  refine ⟨(R, 0), ?_, ?_⟩
  · show cg (p : ℝ) R R ∈ _
    rw [cg_Sh hp hR]
    exact ⟨by rw [add_sub_cancel_right]; exact hQ0, fun i j => by simpa using hδ⟩
  · simp; positivity

/-- The modulus of the landscape. -/
lemma fL_mod (hn : 0 < n) {z : Fin n → Fin M.L × Fin M.s → ℝ} {Θ : Matrix (Fin M.s) (Fin M.k) ℝ} {Ξ : Matrix (Fin M.k) (Fin M.k) ℝ} {S : Set (Mat p M.k × (Fin (n * M.L * M.k) → ℝ))}
    {Cu Cc : ℝ} (hCu : 0 ≤ Cu) (hCc : 0 ≤ Cc) (hS : ∀ Ru ∈ S, ∑ i, Ru.2 i ^ 2 ≤ Cu ^ 2 * (n * M.L : ℕ)) (hz : frob (CS M z Θ) (CS M z Θ) ≤ Cc * (n * M.L : ℕ)) :
    ModContU (linM (Cu + √(trace Ξ) + |M.Kc| * √(3 * (1 + 4 * Cc + 4 * Cu ^ 2)))) (Sh (n * M.L) Ξ) S (fL M z Θ) := by
  intro Y hY Y' hY' Ru hRu Ru' hRu'
  have hN : 0 < n * M.L := Nat.mul_pos hn M.hL
  have hNr : (0 : ℝ) < ((n * M.L : ℕ) : ℝ) := Nat.cast_pos.2 hN
  have hnN : (n : ℝ) ≤ ((n * M.L : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n M.hL
  set N : ℝ := ((n * M.L : ℕ) : ℝ)
  set U := uM Ru.2
  set U' := uM Ru'.2
  set sN := √N
  have hs2 : sN * sN = N := Real.mul_self_sqrt hNr.le
  have hs0 : 0 < sN := Real.sqrt_pos.2 hNr
  have hU : nF U ≤ Cu * sN := by
    unfold nF; rw [← sum_uM]
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hS Ru hRu).trans (le_of_eq ?_)⟩
    rw [mul_pow, pow_two sN, hs2]
  have hUf : ∀ Ru ∈ S, frob (uM Ru.2) (uM Ru.2) ≤ Cu ^ 2 * N := fun Ru h => by rw [← sum_uM]; exact hS Ru h
  have hY'n : nF Y' = sN * √(trace Ξ) := by unfold nF; rw [Sh_frob hY', Real.sqrt_mul hNr.le]
  have hd : √(∑ i, (Ru.2 i - Ru'.2 i) ^ 2) = nF (U - U') := by unfold nF; rw [uM_sub, ← sum_uM]
  have hsum : ∀ A B : Matrix (Fin (n * M.L)) (Fin M.k) ℝ, frob (A + B) (A + B) ≤ 2 * frob A A + 2 * frob B B := fun A B => by
    simp only [frob, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by nlinarith [sq_nonneg (A ‹_› ‹_› - B ‹_› ‹_›)]
  have t1 : |trace (Yᵀ * U) - trace (Y'ᵀ * U')| ≤ nF (Y - Y') * (Cu * sN) + sN * √(trace Ξ) * nF (U - U') := by
    have e : trace (Yᵀ * U) - trace (Y'ᵀ * U') = frob (Y - Y') U + frob Y' (U - U') := by
      rw [← frob_eq_tr, ← frob_eq_tr, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_frob_le _ _).trans (mul_le_mul_of_nonneg_left hU (nF_nonneg _))) ?_)
    rw [← hY'n]; exact abs_frob_le _ _
  have t2 : |GS M z (CS M z Θ + U) - GS M z (CS M z Θ + U')| ≤ |M.Kc| * √(3 * (1 + 4 * Cc + 4 * Cu ^ 2)) * sN * nF (U - U') := by
    refine (GS_lip M z _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
    refine mul_le_mul_of_nonneg_right ?_ (nF_nonneg _)
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
    have a1 := hsum (CS M z Θ) U
    have a2 := hsum (CS M z Θ) U'
    have a3 := hUf Ru hRu
    have a4 := hUf Ru' hRu'
    change frob U U ≤ _ at a3
    change frob U' U' ≤ _ at a4
    nlinarith
  have hdY : 0 ≤ nF (Y - Y') / sN := div_nonneg (nF_nonneg _) hs0.le
  have hdU : 0 ≤ nF (U - U') / sN := div_nonneg (nF_nonneg _) hs0.le
  have hdR : 0 ≤ √(frob (Ru.1 - Ru'.1) (Ru.1 - Ru'.1)) / √(p : ℝ) := by positivity
  have e1 : nF (Y - Y') = nF (Y - Y') / sN * sN := by field_simp
  have e2 : nF (U - U') = nF (U - U') / sN * sN := by field_simp
  have hdL : dLR Y Y' Ru.1 Ru'.1 + √(∑ i, (Ru.2 i - Ru'.2 i) ^ 2) / √N = nF (Y - Y') / sN + √(frob (Ru.1 - Ru'.1) (Ru.1 - Ru'.1)) / √(p : ℝ) + nF (U - U') / sN := by
    rw [hd]; rfl
  rw [hdL, linM, max_eq_left (by positivity)]
  have t3 : |fL M z Θ Y Ru - fL M z Θ Y' Ru'| ≤ nF (Y - Y') * (Cu * sN) + sN * √(trace Ξ) * nF (U - U') + |M.Kc| * √(3 * (1 + 4 * Cc + 4 * Cu ^ 2)) * sN * nF (U - U') := by
    have e : fL M z Θ Y Ru - fL M z Θ Y' Ru' = -(trace (Yᵀ * U) - trace (Y'ᵀ * U')) + (GS M z (CS M z Θ + U) - GS M z (CS M z Θ + U')) := by unfold fL; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ t2)
    rw [abs_neg]; exact t1
  refine t3.trans ?_
  set y := nF (Y - Y') / sN
  set v := nF (U - U') / sN
  set r := √(frob (Ru.1 - Ru'.1) (Ru.1 - Ru'.1)) / √(p : ℝ)
  rw [e1, e2]
  set A := √(trace Ξ)
  set B := |M.Kc| * √(3 * (1 + 4 * Cc + 4 * Cu ^ 2))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by positivity
  have e3 : y * sN * (Cu * sN) + sN * A * (v * sN) + B * sN * (v * sN) = N * (Cu * y + A * v + B * v) := by rw [← hs2]; ring
  rw [e3]
  refine mul_le_mul_of_nonneg_left ?_ hNr.le
  have : 0 ≤ Cu * r + Cu * v + A * y + A * r + B * y + B * r := by positivity
  nlinarith

/-! ### The primary bound -/

/-- The Gaussian matrix of the original problem: the first `p` columns. -/
def GT {N p k : ℕ} (ω : Noise N (p + k) k → ℝ) : Matrix (Fin N) (Fin p) ℝ := fun i j => ω (Sum.inl (i, Fin.castAdd k j))
/-- The extra columns. -/
def GB {N p k : ℕ} (ω : Noise N (p + k) k → ℝ) : Matrix (Fin N) (Fin k) ℝ := fun i j => ω (Sum.inl (i, Fin.natAdd p j))

/-- The extended outer matrix `√(p+k) [R; √ε I]`. -/
def Rx {p k : ℕ} (ε : ℝ) (R : Matrix (Fin p) (Fin k) ℝ) : Mat (p + k) k := fun i b =>
  Fin.addCases (fun i' => √((p + k : ℕ) : ℝ) * R i' b) (fun a => √((p + k : ℕ) : ℝ) * (√ε * (1 : Matrix (Fin k) (Fin k) ℝ) a b)) i

lemma cg_Rx {p k : ℕ} (hp : 0 < p + k) {ε : ℝ} (hε : 0 ≤ ε) (R : Matrix (Fin p) (Fin k) ℝ) :
    cg ((p + k : ℕ) : ℝ) (Rx ε R) (Rx ε R) = Rᵀ * R + ε • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hpr : (0 : ℝ) < ((p + k : ℕ) : ℝ) := Nat.cast_pos.2 hp
  have h2 := Real.mul_self_sqrt hpr.le
  have h3 := Real.mul_self_sqrt hε
  ext a b
  simp only [cg, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul]
  rw [Fin.sum_univ_add]
  have e1 : ∑ i : Fin p, Rx ε R (Fin.castAdd k i) a * Rx ε R (Fin.castAdd k i) b = ((p + k : ℕ) : ℝ) * ∑ i, R i a * R i b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Rx, Fin.addCases_left]
    linear_combination (R i a * R i b) * h2
  have e2 : ∑ i : Fin k, Rx ε R (Fin.natAdd p i) a * Rx ε R (Fin.natAdd p i) b = ((p + k : ℕ) : ℝ) * (ε * (1 : Matrix (Fin k) (Fin k) ℝ) a b) := by
    have : ∀ i : Fin k, Rx ε R (Fin.natAdd p i) a * Rx ε R (Fin.natAdd p i) b = ((p + k : ℕ) : ℝ) * ε * ((1 : Matrix (Fin k) (Fin k) ℝ) i a * (1 : Matrix (Fin k) (Fin k) ℝ) i b) := fun i => by
      simp only [Rx, Fin.addCases_right]
      calc √((p + k : ℕ) : ℝ) * (√ε * (1 : Matrix (Fin k) (Fin k) ℝ) i a) * (√((p + k : ℕ) : ℝ) * (√ε * (1 : Matrix (Fin k) (Fin k) ℝ) i b))
          = (√((p + k : ℕ) : ℝ) * √((p + k : ℕ) : ℝ)) * (√ε * √ε) * ((1 : Matrix (Fin k) (Fin k) ℝ) i a * (1 : Matrix (Fin k) (Fin k) ℝ) i b) := by ring
        _ = _ := by rw [h2, h3]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, mul_assoc]
    congr 2
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [Matrix.one_apply, hi]
    · simp
  rw [e1, e2]; field_simp

lemma Zc_Rx {N p k : ℕ} (hp : 0 < p + k) (ε : ℝ) (Y : Mat N k) (R : Matrix (Fin p) (Fin k) ℝ) (ω : Noise N (p + k) k → ℝ) :
    Zc Y (Rx ε R) ω = trace (Yᵀ * (GT ω * R)) + √ε * trace (Yᵀ * GB ω) := by
  have hpr : (0 : ℝ) < ((p + k : ℕ) : ℝ) := Nat.cast_pos.2 hp
  have hs := Real.sqrt_pos.2 hpr
  have e : Xof (fun e => ω (Sum.inl e)) * Rx ε R = √((p + k : ℕ) : ℝ) • (GT ω * R + √ε • GB ω) := by
    ext i b
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Xof, Matrix.of_apply]
    rw [Fin.sum_univ_add, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by simp only [Rx, Fin.addCases_left, GT]; ring
    · rw [Finset.sum_eq_single b]
      · simp only [Rx, Fin.addCases_right, GB, Matrix.one_apply_eq]; ring
      · intro j _ hj; simp [Rx, Matrix.one_apply, hj]
      · simp
  unfold Zc
  rw [Matrix.mul_assoc, e, Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul]

lemma opn_GT_le {N p k : ℕ} (ω : Noise N (p + k) k → ℝ) (R : Matrix (Fin p) (Fin k) ℝ) :
    nF (GT ω * R) ≤ opn (Xof fun e => ω (Sum.inl e)) * nF R := by
  -- column by column, extending the columns of `R` by zeros
  set X := Xof fun e => ω (Sum.inl e)
  have h1 : ∀ b, ∑ i, (GT ω * R) i b ^ 2 ≤ opn X ^ 2 * ∑ j, R j b ^ 2 := fun b => by
    let v : Fin (p + k) → ℝ := fun i => Fin.addCases (fun i' => R i' b) (fun _ => 0) i
    have e1 : ∀ i, (X *ᵥ v) i = (GT ω * R) i b := fun i => by
      simp only [mulVec, dotProduct, Matrix.mul_apply]
      rw [Fin.sum_univ_add]
      simp only [v, Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, add_zero]; rfl
    have e2 : ∑ j, v j ^ 2 = ∑ j, R j b ^ 2 := by
      rw [Fin.sum_univ_add]; simp [v]
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (GaussianComparison.Static.norm_mulVec_le_opn X v) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), e2] at h
    simpa only [e1] using h
  have h0 : 0 ≤ opn X := norm_nonneg _
  unfold nF
  rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  simp only [frob, ← pow_two]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i a => R i a ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => h1 b

/-- **The primary bound.** -/
lemma prim_le (hn : 0 < n) (hp : 0 < p) {z : Fin n → Fin M.L × Fin M.s → ℝ} {Θ0 Θ : Matrix (Fin M.s) (Fin M.k) ℝ} {Ξ Q0 : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosSemidef)
    {ε δ Cu t tb τ rQ : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (ω : Noise (n * M.L) (p + M.k) M.k → ℝ) (R : Matrix (Fin p) (Fin M.k) ℝ)
    (hR : ∀ i j, |(Rᵀ * R) i j - Q0 i j| ≤ δ) (hRn : nF R ≤ rQ)
    (hΘ : nF (CS M z Θ - CS M z Θ0) ≤ τ * √((n * M.L : ℕ) : ℝ))
    (hop : opn (Xof fun e => ω (Sum.inl e)) ≤ t * √((n * M.L : ℕ) : ℝ)) (hB : nF (GB ω) ≤ tb * √((n * M.L : ℕ) : ℝ))
    (hCu : t * rQ + τ ≤ Cu) (hSh : (Sh (n * M.L) Ξ).Nonempty)
    (hM : ∃ Mb, ∀ Y ∈ Sh (n * M.L) Ξ, ∀ Ru ∈ SRs M.k (n * M.L) (p + M.k) Q0 ε δ Cu, |Zc Y Ru.1 ω + fL M z Θ0 Y Ru| ≤ Mb) :
    mmSet (Sh (n * M.L) Ξ) (SRs M.k (n * M.L) (p + M.k) Q0 ε δ Cu) (fun Y Ru => Zc Y Ru.1 ω + fL M z Θ0 Y Ru) ≤
      GS M z (CS M z Θ + GT ω * R) + (n * M.L : ℕ) * (√(trace Ξ) * (√ε * tb + τ)) := by
  have hpk : 0 < p + M.k := by omega
  have hNr : (0 : ℝ) ≤ ((n * M.L : ℕ) : ℝ) := Nat.cast_nonneg _
  set N : ℝ := ((n * M.L : ℕ) : ℝ)
  set sN := √N
  have hs2 : sN * sN = N := Real.mul_self_sqrt hNr
  have hs0 : 0 ≤ sN := Real.sqrt_nonneg _
  set U : Matrix (Fin (n * M.L)) (Fin M.k) ℝ := GT ω * R + (CS M z Θ - CS M z Θ0) with hU
  have hRn0 : 0 ≤ rQ := (nF_nonneg R).trans hRn
  have hUn : nF U ≤ Cu * sN := by
    refine (nF_add _ _).trans ?_
    have h1 : nF (GT ω * R) ≤ t * sN * rQ := (opn_GT_le ω R).trans (mul_le_mul hop hRn (nF_nonneg _) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right hCu hs0]
  set Ru : Mat (p + M.k) M.k × (Fin (n * M.L * M.k) → ℝ) := (Rx ε R, uV U) with hRu
  have hmem : Ru ∈ SRs M.k (n * M.L) (p + M.k) Q0 ε δ Cu := by
    refine ⟨?_, ?_⟩
    · show cg ((p + M.k : ℕ) : ℝ) (Rx ε R) (Rx ε R) ∈ _
      rw [cg_Rx hpk hε]
      exact ⟨by rw [add_sub_cancel_right]; exact gram_psd R, fun i j => by simp only [Matrix.add_apply, add_sub_add_right_eq_sub]; exact hR i j⟩
    · rw [sum_uM]; simp only [hRu, uM_uV]
      have := pow_le_pow_left₀ (nF_nonneg _) hUn 2
      rw [nF_sq, mul_pow, pow_two sN, hs2] at this
      exact this
  obtain ⟨Mb, hMb⟩ := hM
  obtain ⟨Y0, hY0⟩ := hSh
  have hbddA : ∀ Ru ∈ SRs M.k (n * M.L) (p + M.k) Q0 ε δ Cu, BddAbove ((fun Y => Zc Y Ru.1 ω + fL M z Θ0 Y Ru) '' Sh (n * M.L) Ξ) := fun Ru h =>
    ⟨Mb, by rintro _ ⟨Y, hY, rfl⟩; exact (abs_le.1 (hMb Y hY Ru h)).2⟩
  have hbb : BddBelow (supSet (Sh (n * M.L) Ξ) (fun Y Ru => Zc Y Ru.1 ω + fL M z Θ0 Y Ru) '' SRs M.k (n * M.L) (p + M.k) Q0 ε δ Cu) := by
    refine ⟨-Mb, ?_⟩
    rintro _ ⟨Ru', h, rfl⟩
    exact (abs_le.1 (hMb Y0 hY0 Ru' h)).1.trans (le_csSup (hbddA Ru' h) ⟨Y0, hY0, rfl⟩)
  refine le_trans (csInf_le hbb (Set.mem_image_of_mem _ hmem)) ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨Y0, hY0⟩) ?_
    rintro _ ⟨Y, hY, rfl⟩
    show Zc Y (Rx ε R) ω + fL M z Θ0 Y Ru ≤ _
    rw [Zc_Rx hpk]
    unfold fL
    simp only [hRu, uM_uV]
    have e1 : CS M z Θ0 + U = CS M z Θ + GT ω * R := by rw [hU]; abel
    have hYn : nF Y = sN * √(trace Ξ) := by unfold nF; rw [Sh_frob hY, Real.sqrt_mul hNr]
    have hYn0 : 0 ≤ nF Y := nF_nonneg _
    have e2 : trace (Yᵀ * U) = trace (Yᵀ * (GT ω * R)) + trace (Yᵀ * (CS M z Θ - CS M z Θ0)) := by rw [hU, Matrix.mul_add, trace_add]
    rw [e1, e2]
    have h1 : trace (Yᵀ * GB ω) ≤ nF Y * (tb * sN) := by
      rw [frob_eq_tr]; exact (le_abs_self _).trans ((abs_frob_le _ _).trans (mul_le_mul_of_nonneg_left hB hYn0))
    have h2 : -trace (Yᵀ * (CS M z Θ - CS M z Θ0)) ≤ nF Y * (τ * sN) := by
      rw [frob_eq_tr]; exact (neg_le_abs _).trans ((abs_frob_le _ _).trans (mul_le_mul_of_nonneg_left hΘ hYn0))
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ε)
    have e3 : N * (√(trace Ξ) * (√ε * tb + τ)) = √ε * (nF Y * (tb * sN)) + nF Y * (τ * sN) := by rw [hYn, ← hs2]; ring
    rw [e3]
    linarith

end KLin

end GaussianComparison.Attention
