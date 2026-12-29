/-
Paper IV, `prop:ampubk`: the `k`-column upper bound from finitely many message-passing steps.

**Status: proved.** The proof is self-contained: it uses the adaptive exploration of the Gaussian matrix (`explore_ach`) in place
of a cited state-evolution theorem. It needs the output maps to be measurable and bounded only.
-/
import GaussianComparison.Attention.SELaw

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

noncomputable section

namespace GaussianComparison.Attention

variable (M : GenModel)

open Explore in
/-- **`prop:ampubk`** (upper bound from finitely many GAMP steps, `k` columns), for measurable bounded output maps. -/
theorem prop_ampubk_bdd {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ} (hS : GenSeq M α n d E)
    (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (T : ℕ) (hT : 0 < T) (a : ℕ → Matrix (Fin M.k) (Fin M.k) ℝ)
    (s : ℕ → Matrix (Fin M.L) (Fin M.k) ℝ → (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ)
    (hsm : ∀ t < T, Measurable (fun q : (Fin M.L → Fin M.k → ℝ) × (Fin M.L × Fin M.s → ℝ) => fun l b => s t (Matrix.of q.1) q.2 l b))
    (hsb : ∀ t < T, ∃ B, ∀ Pm z l b, |s t Pm z l b| ≤ B) (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin M.k) (Fin M.k) ℝ)
    (hK : IsSEk M α T K a s) :
    ∀ ε > 0, ProbTo1 (fun j => dataLawK M (n j) (d j))
      fun j => {x | minRiskK M (E j) x Set.univ ≤ UampK M α Θ T hT K a s + ε} := by
  intro ε hε
  haveI hPs : IsProbabilityMeasure (seLawK M T K) := by unfold seLawK; infer_instance
  let s' : ℕ → (Fin M.L × Fin M.s → ℝ) → (Fin M.L → Fin M.k → ℝ) → Fin M.L → Fin M.k → ℝ := fun t z P l b => s t (Matrix.of P) z l b
  let a' : ℕ → Fin M.k → Fin M.k → ℝ := fun t c b => a t c b
  have hs' : ∀ t < T, Measurable fun q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) => s' t q.1 q.2 := fun t ht =>
    (hsm t ht).comp measurable_swap
  have hB : ∀ t < T, ∃ B, ∀ z P l b, |s' t z P l b| ≤ B := fun t ht => by
    obtain ⟨B, hB⟩ := hsb t ht
    exact ⟨B, fun z P l b => hB _ _ _ _⟩
  have hPm : ∀ t : Fin (T + 1), Measurable fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
      (fun l b => ω.2 l (t, b) : Fin M.L → Fin M.k → ℝ) := fun t => by fun_prop
  have hrec : ∀ (t r : Fin T) b b', bigCov K (t.succ, b) (r.succ, b') =
      α * ∫ ω, ∑ l, sa s' a' t ω.1 (fun l b => ω.2 l (t.castSucc, b)) l b * sa s' a' r ω.1 (fun l b => ω.2 l (r.castSucc, b)) l b'
        ∂((gaussV (E := Fin M.L × Fin M.s) 1).prod (Measure.pi fun _ : Fin M.L => multivariateGaussian 0 (bigCov K))) := fun t r b b' => by
    have hm : ∀ (t : Fin T) l c, Measurable fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
        s t (PatK M ω.2 t.castSucc) ω.1 l c := fun t l c =>
      (measurable_pi_apply c).comp ((measurable_pi_apply l).comp ((hs' t t.2).comp (measurable_fst.prodMk (hPm t.castSucc))))
    have hi : ∀ l c c', Integrable (fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
        s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c') (seLawK M T K) := fun l c c' => by
      obtain ⟨B, hB⟩ := hsb t t.2
      obtain ⟨B', hB'⟩ := hsb r r.2
      refine Integrable.of_bound ((hm t l c).mul (hm r l c')).aestronglyMeasurable (B * B') (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB _ _ _ _) (hB' _ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hB (PatK M ω.2 t.castSucc) ω.1 l c))
    have h1 := congrFun (congrFun (hK.2 t r) b) b'
    change K t.succ r.succ b b' = _
    rw [h1, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    have h2 : ∀ ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)),
        ∑ l, sa s' a' t ω.1 (fun l b => ω.2 l (t.castSucc, b)) l b * sa s' a' r ω.1 (fun l b => ω.2 l (r.castSucc, b)) l b' =
        ∑ c', ∑ c, (a t c b * a r c' b') * ∑ l, s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c' := fun ω => by
      have h4 : ∀ l, sa s' a' t ω.1 (fun l b => ω.2 l (t.castSucc, b)) l b * sa s' a' r ω.1 (fun l b => ω.2 l (r.castSucc, b)) l b' =
          ∑ c', ∑ c, (a t c b * a r c' b') * (s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c') := fun l => by
        unfold sa
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
        change s t (PatK M ω.2 t.castSucc) ω.1 l c * a t c b * (s r (PatK M ω.2 r.castSucc) ω.1 l c' * a r c' b') = _; ring
      rw [Finset.sum_congr rfl fun l _ => h4 l, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    simp_rw [h2]
    have h3 : ∀ c' c, Integrable (fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
        (a t c b * a r c' b') * ∑ l, s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c') (seLawK M T K) := fun c' c =>
      (integrable_finsetSum _ fun l _ => hi l c c').const_mul _
    change _ = ∫ ω, _ ∂seLawK M T K
    rw [integral_finsetSum _ fun c' _ => integrable_finsetSum _ fun c _ => h3 c' c]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [integral_finsetSum _ fun c _ => h3 c' c, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, Matrix.transpose_apply, Matrix.of_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    ring
  obtain ⟨J, V, e, C, hV, hφ, hC⟩ := se_ach (ζ := gaussV (E := Fin M.L × Fin M.s) 1) a' hT hs' hB hS.hα (S := bigCov K) (fun t b => (t, b))
    (fun i => ⟨i.1, i.2, rfl⟩) (fun b i => ⟨by simp [bigCov, (hK.1 i.1).1], by simp [bigCov, (hK.1 i.1).2]⟩) hrec
  have h := ach_riskK M hS Θ hV C ε hε
  have hU : ∫ ω, M.g (Cz M ω.1 Θ + Matrix.of (idealF V (√α)⁻¹ C ω)) (HsK M ω.1) ∂sampLaw (gaussV (E := Fin M.L × Fin M.s) 1) M.L J +
        M.lam / (2 * α) * (fro2 Θ + (∑ b, ∑ j, C b j ^ 2) / M.σ ^ 2) = UampK M α Θ T hT K a s := by
    have h1 := hφ (fun q => phiK M Θ q.1 q.2) (testFn_phiK M Θ).meas
    simp only [phiK] at h1
    rw [h1, hC, UampK]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    congr 1
    rw [add_assoc]
    congr 1
    ext l b
    exact add_comm (sa s' a' (T - 1) ω.1 (fun l b => ω.2 l (⟨T - 1, by omega⟩, b)) l b) (ω.2 l (Fin.last T, b))
  rw [hU] at h
  exact h

/-- **`prop:ampubk`** as in the paper, with output maps admissible in the sense of `AdmOutK`. -/
theorem prop_ampubk {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ} (hS : GenSeq M α n d E)
    (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (T : ℕ) (hT : 0 < T) (a : ℕ → Matrix (Fin M.k) (Fin M.k) ℝ)
    (s : ℕ → Matrix (Fin M.L) (Fin M.k) ℝ → (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ)
    (hs : ∀ t < T, AdmOutK M (s t)) (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin M.k) (Fin M.k) ℝ)
    (hK : IsSEk M α T K a s) :
    ∀ ε > 0, ProbTo1 (fun j => dataLawK M (n j) (d j))
      fun j => {x | minRiskK M (E j) x Set.univ ≤ UampK M α Θ T hT K a s + ε} :=
  prop_ampubk_bdd M hS Θ T hT a s (fun t ht => (hs t ht).1) (fun t ht => by obtain ⟨B, hB, -⟩ := (hs t ht).2; exact ⟨B, hB⟩) K hK

end GaussianComparison.Attention
