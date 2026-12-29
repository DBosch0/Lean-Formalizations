/-
Paper IV, `app:lbk`, Steps 2, 3 and 5: the pathwise estimates for the primary and the auxiliary problem.

**Status: proved.** The `N = nL` rows of the inner variable are indexed by `(μ, l)` through `finProdFinEquiv`; the auxiliary
fields `U ∈ ℝ^{N×k}` are stored as a vector. The outer matrix is extended by `k` rows `√(ε(p+k)) I`, which meet fresh noise, so
that its Gram matrix is at least `εI`.
-/
import GaussianComparison.Attention.KShell
import GaussianComparison.Attention.AchGen

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss Explore

namespace KLin

/-! ### Frobenius norms -/

lemma frob_nonneg' {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frob A A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma fro2_eq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : fro2 A = frob A A := by simp only [fro2, frob, pow_two]

/-- The Frobenius norm. -/
def nF {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ := √(frob A A)

lemma nF_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ nF A := Real.sqrt_nonneg _
lemma nF_sq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : nF A ^ 2 = frob A A := Real.sq_sqrt (frob_nonneg' A)

lemma abs_frob_le {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) : |frob A B| ≤ nF A * nF B := by
  unfold nF
  rw [← Real.sqrt_mul (frob_nonneg' A)]
  refine Real.abs_le_sqrt ?_
  simp only [frob, ← Finset.sum_product', ← pow_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma nF_add {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) : nF (A + B) ≤ nF A + nF B := by
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg (nF_nonneg _) (nF_nonneg _)) |>.2
  have h := (abs_le.1 (abs_frob_le A B)).2
  rw [nF_sq]
  have e : frob (A + B) (A + B) = frob A A + frob B B + 2 * frob A B := by
    simp only [frob, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, add_sq, nF_sq, nF_sq]; linarith

lemma nF_smul {a b : ℕ} (c : ℝ) (A : Matrix (Fin a) (Fin b) ℝ) : nF (c • A) = |c| * nF A := by
  unfold nF
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma nF_neg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : nF (-A) = nF A := by
  unfold nF frob; simp

lemma nF_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) : nF (A * B) ≤ nF A * nF B := by
  unfold nF
  rw [← Real.sqrt_mul (frob_nonneg' A)]
  refine Real.sqrt_le_sqrt ?_
  simp only [frob, Matrix.mul_apply, ← pow_two]
  calc ∑ i, ∑ j, (∑ l, A i l * B l j) ^ 2 ≤ ∑ i, ∑ j, (∑ l, A i l ^ 2) * ∑ l, B l j ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ l, A i l ^ 2) * ∑ l, ∑ j, B l j ^ 2 := by
        rw [Finset.sum_comm (f := fun l j => B l j ^ 2), Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

lemma frob_eq_tr {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) : trace (Aᵀ * B) = frob A B := (frob_eq_trace A B).symm

variable (M : GenModel)

/-! ### The envelope -/

/-- `min_H [g(H,H*) + tr((H − W)Λ(H − W)ᵀ)]`. -/
def envK (Λ : Matrix (Fin M.k) (Fin M.k) ℝ) (Hs : Matrix (Fin M.L) (Fin M.ks) ℝ) (W : Matrix (Fin M.L) (Fin M.k) ℝ) : ℝ :=
  sInf (Set.range fun H : Matrix (Fin M.L) (Fin M.k) ℝ => M.g H Hs + trace ((H - W) * Λ * (H - W)ᵀ))

lemma quad_eq {a k : ℕ} {Λ : Matrix (Fin k) (Fin k) ℝ} (hΛ : Λ.PosSemidef) (D : Matrix (Fin a) (Fin k) ℝ) : trace (D * Λ * Dᵀ) = nF (D * CFC.sqrt Λ) ^ 2 := by
  rw [nF_sq, frob_mul_right, sqrtT, sq_sqrt' hΛ, frob_eq_trace, psdT hΛ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

lemma quad_nonneg {a k : ℕ} {Λ : Matrix (Fin k) (Fin k) ℝ} (hΛ : Λ.PosSemidef) (D : Matrix (Fin a) (Fin k) ℝ) : 0 ≤ trace (D * Λ * Dᵀ) := by
  rw [quad_eq hΛ]; positivity

variable {M} {Λ : Matrix (Fin M.k) (Fin M.k) ℝ}

lemma envK_le (hΛ : Λ.PosSemidef) (Hs : Matrix (Fin M.L) (Fin M.ks) ℝ) (W H : Matrix (Fin M.L) (Fin M.k) ℝ) : envK M Λ Hs W ≤ M.g H Hs + trace ((H - W) * Λ * (H - W)ᵀ) :=
  csInf_le ⟨0, by rintro _ ⟨H', rfl⟩; exact add_nonneg (M.gbd _ _).1 (quad_nonneg hΛ _)⟩ ⟨H, rfl⟩

lemma envK_nonneg (hΛ : Λ.PosSemidef) (Hs : Matrix (Fin M.L) (Fin M.ks) ℝ) (W : Matrix (Fin M.L) (Fin M.k) ℝ) : 0 ≤ envK M Λ Hs W :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨H', rfl⟩; exact add_nonneg (M.gbd _ _).1 (quad_nonneg hΛ _))

lemma envK_le_G (hΛ : Λ.PosSemidef) (Hs : Matrix (Fin M.L) (Fin M.ks) ℝ) (W : Matrix (Fin M.L) (Fin M.k) ℝ) : envK M Λ Hs W ≤ M.G := by
  refine (envK_le hΛ Hs W W).trans ?_
  simp [(M.gbd W Hs).2]

lemma G_nonneg : 0 ≤ M.G := ((M.gbd 0 0).1).trans (M.gbd 0 0).2

/-- The constant of the modulus of the envelope. -/
def cE (M : GenModel) (Λ : Matrix (Fin M.k) (Fin M.k) ℝ) : ℝ := 2 * √(M.G + 1) * nF (CFC.sqrt Λ) + nF (CFC.sqrt Λ) ^ 2

lemma cE_nonneg : 0 ≤ cE M Λ := by unfold cE; have := nF_nonneg (CFC.sqrt Λ); positivity

/-- The envelope is uniformly continuous in its centre. -/
lemma envK_mod (hΛ : Λ.PosSemidef) (Hs : Matrix (Fin M.L) (Fin M.ks) ℝ) (W W' : Matrix (Fin M.L) (Fin M.k) ℝ) :
    envK M Λ Hs W ≤ envK M Λ Hs W' + cE M Λ * (nF (W' - W) + nF (W' - W) ^ 2) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨_, ⟨H, rfl⟩, hH⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) (show envK M Λ Hs W' < envK M Λ Hs W' + min η 1 from lt_add_of_pos_right _ (lt_min hη one_pos))
  simp only at hH
  have h1 := (M.gbd H Hs).1
  have hq : trace ((H - W') * Λ * (H - W')ᵀ) ≤ M.G + 1 := by
    have := envK_le_G hΛ Hs W'; have := min_le_right η 1; linarith
  rw [quad_eq hΛ] at hH hq
  refine (envK_le hΛ Hs W H).trans ?_
  rw [quad_eq hΛ]
  set A := nF ((H - W') * CFC.sqrt Λ)
  set r := nF (CFC.sqrt Λ)
  set t := nF (W' - W)
  have hA : A ≤ √(M.G + 1) := Real.le_sqrt_of_sq_le hq
  have h2 : nF ((H - W) * CFC.sqrt Λ) ≤ A + t * r := by
    have e : (H - W) * CFC.sqrt Λ = (H - W') * CFC.sqrt Λ + (W' - W) * CFC.sqrt Λ := by rw [← Matrix.add_mul]; congr 1; abel
    rw [e]; exact (nF_add _ _).trans (by linarith [nF_mul (W' - W) (CFC.sqrt Λ)])
  have hA0 : 0 ≤ A := nF_nonneg _
  have hr0 : 0 ≤ r := nF_nonneg _
  have ht0 : 0 ≤ t := nF_nonneg _
  have h3 : nF ((H - W) * CFC.sqrt Λ) ^ 2 ≤ (A + t * r) ^ 2 := pow_le_pow_left₀ (nF_nonneg _) h2 2
  have h4 : (A + t * r) ^ 2 ≤ A ^ 2 + cE M Λ * (t + t ^ 2) := by
    unfold cE
    have a1 : A * (t * r) ≤ √(M.G + 1) * (t * r) := mul_le_mul_of_nonneg_right hA (by positivity)
    have a2 : 0 ≤ 2 * √(M.G + 1) * r * t ^ 2 := by positivity
    have a3 : 0 ≤ r ^ 2 * t := by positivity
    nlinarith
  have := min_le_left η 1
  linarith

lemma measurable_envK (hΛ : Λ.PosSemidef) : Measurable fun q : Matrix (Fin M.L) (Fin M.ks) ℝ × Matrix (Fin M.L) (Fin M.k) ℝ => envK M Λ q.1 q.2 := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Matrix (Fin M.L) (Fin M.k) ℝ)
  have hDne : D.Nonempty := hDd.nonempty
  have hcont : ∀ Hs : Matrix (Fin M.L) (Fin M.ks) ℝ, Continuous fun H : Matrix (Fin M.L) (Fin M.k) ℝ => M.g H Hs := fun Hs => by
    rw [continuous_iff_continuousAt]
    intro H0
    have h1 : Tendsto (fun H => M.Kc * (1 + √(fro2 H) + √(fro2 H0)) * √(fro2 (H - H0))) (𝓝 H0) (𝓝 0) := by
      have : Continuous fun H : Matrix (Fin M.L) (Fin M.k) ℝ => M.Kc * (1 + √(fro2 H) + √(fro2 H0)) * √(fro2 (H - H0)) := by
        unfold fro2; simp only [Matrix.sub_apply]; fun_prop
      have h := this.tendsto H0
      simpa [fro2] using h
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun H => ?_) h1)
    rw [Real.dist_eq]; exact M.glip H H0 Hs
  have heq : (fun q : Matrix (Fin M.L) (Fin M.ks) ℝ × Matrix (Fin M.L) (Fin M.k) ℝ => envK M Λ q.1 q.2) =
      fun q => ⨅ H : D, (M.g H.1 q.1 + trace ((H.1 - q.2) * Λ * (H.1 - q.2)ᵀ)) := by
    funext q
    have : Nonempty D := hDne.to_subtype
    have hb : BddBelow (Set.range fun H : D => (M.g H.1 q.1 + trace ((H.1 - q.2) * Λ * (H.1 - q.2)ᵀ))) :=
      ⟨0, by rintro _ ⟨H', rfl⟩; exact add_nonneg (M.gbd _ _).1 (quad_nonneg hΛ _)⟩
    refine le_antisymm (le_ciInf fun H => envK_le hΛ _ _ _) (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨H, rfl⟩
    have hc : Continuous fun H : Matrix (Fin M.L) (Fin M.k) ℝ => M.g H q.1 + trace ((H - q.2) * Λ * (H - q.2)ᵀ) := (hcont q.1).add (by fun_prop)
    have hcl : IsClosed {H : Matrix (Fin M.L) (Fin M.k) ℝ | (⨅ H : D, (M.g H.1 q.1 + trace ((H.1 - q.2) * Λ * (H.1 - q.2)ᵀ))) ≤ M.g H q.1 + trace ((H - q.2) * Λ * (H - q.2)ᵀ)} :=
      isClosed_le continuous_const hc
    exact hcl.closure_subset_iff.2 (fun H hH => ciInf_le hb ⟨H, hH⟩) (hDd H)
  rw [heq]
  have := hDc.to_subtype
  refine Measurable.iInf fun H => ?_
  refine (M.gmeas.comp (measurable_const.prodMk measurable_fst)).add ?_
  have : Continuous fun q : Matrix (Fin M.L) (Fin M.ks) ℝ × Matrix (Fin M.L) (Fin M.k) ℝ => trace ((H.1 - q.2) * Λ * (H.1 - q.2)ᵀ) := by fun_prop
  exact this.measurable

end KLin

end GaussianComparison.Attention
