/-
Paper IV, `prop:ampub`: the upper bound from finitely many message-passing steps.

**Status: proved.** Self-contained: no cited state-evolution theorem. The output maps need only be measurable and bounded.
-/
import GaussianComparison.Attention.SELaw
import GaussianComparison.Attention.AchAttn

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

noncomputable section

namespace GaussianComparison.Attention

attribute [local irreducible] gLoss

set_option maxHeartbeats 1600000 in
open Explore in
/-- **`prop:ampub`** for measurable bounded output maps. -/
theorem prop_ampub_bdd (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (th m : ℝ) (T : ℕ) (hT : 0 < T) (a : ℕ → ℝ) (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hsm : ∀ t < T, Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => s t q.1 q.2)) (hsb : ∀ t < T, ∃ B, ∀ p z l, |s t p z l| ≤ B)
    (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) (hK : IsSE α T K a s) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Uamp P α th m T hT K a s + ε} := by
  intro ε hε
  let s' : ℕ → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t z P l _ => s t (fun l => P l 0) z l
  let a' : ℕ → Fin 1 → Fin 1 → ℝ := fun t _ _ => a t
  have hs' : ∀ t < T, Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) => s' t q.1 q.2 := fun t ht => by
    have h1 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) => ((fun l => q.2 l 0 : Fin 2 → ℝ), q.1) := by fun_prop
    exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun _ => (measurable_pi_apply l).comp ((hsm t ht).comp h1)
  have hB : ∀ t < T, ∃ B, ∀ z P l b, |s' t z P l b| ≤ B := fun t ht => by
    obtain ⟨B, hB⟩ := hsb t ht
    exact ⟨B, fun z P l b => hB _ _ _⟩
  have hsa : ∀ t z (Q : Fin 2 → Fin 1 → ℝ) l b, sa s' a' t z Q l b = s t (fun l => Q l 0) z l * a t := fun t z Q l b => by
    simp [sa, s', a']
  have hrec : ∀ (t r : Fin T) (b b' : Fin 1), K t.succ r.succ =
      α * ∫ ω, ∑ l, sa s' a' t ω.1 (fun l _ => ω.2 l t.castSucc) l b * sa s' a' r ω.1 (fun l _ => ω.2 l r.castSucc) l b'
        ∂(zLaw.prod (Measure.pi fun _ : Fin 2 => multivariateGaussian 0 K)) := fun t r b b' => by
    rw [hK.2 t r]
    simp only [hsa]
    have h1 : ∀ ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))),
        ∑ l, s t (fun l => ω.2 l t.castSucc) ω.1 l * a t * (s r (fun l => ω.2 l r.castSucc) ω.1 l * a r) =
          (a t * a r) * ∑ l, s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l := fun ω => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change s t (Pat ω.2 t.castSucc) ω.1 l * a t * (s r (Pat ω.2 r.castSucc) ω.1 l * a r) = _; ring
    simp_rw [h1]
    rw [integral_const_mul]
    unfold seLaw; ring
  obtain ⟨J, V, e, C, hV, hφ, hC⟩ := se_ach (ζ := zLaw) (L := 2) (k := 1) a' hT hs' hB hS.hα (S := K) (fun t _ => t)
    (fun i => ⟨i, 0, rfl⟩) (fun b i => ⟨(hK.1 i).1, (hK.1 i).2⟩) hrec
  have h := ach_risk P hS th m hV C ε hε
  have hU : ∫ ω, phiA P th m ω.1 (idealF V (√α)⁻¹ C ω) ∂sampLaw zLaw 2 J +
        P.lam / (2 * α) * ((th ^ 2 + m ^ 2) + (∑ b, ∑ j, C b j ^ 2) / P.σ ^ 2) = Uamp P α th m T hT K a s := by
    have h1 := hφ (fun q => phiA P th m q.1 q.2) (testFn_phiA P th m).meas
    have h2 : ∀ ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))),
        phiA P th m ω.1 (fun l b => sa s' a' (T - 1) ω.1 (fun l _ => ω.2 l ⟨T - 1, by omega⟩) l b + ω.2 l (Fin.last T)) =
          gLoss P (fun l => bvec P th m ω.1 l + Pat ω.2 (Fin.last T) l + a (T - 1) * s (T - 1) (Pat ω.2 ⟨T - 1, by omega⟩) ω.1 l) (hstar P ω.1) := fun ω => by
      unfold phiA
      refine congrArg (fun v => gLoss P v (hstar P ω.1)) (funext fun l => ?_)
      change bvec P th m ω.1 l + (sa s' a' (T - 1) ω.1 (fun l _ => ω.2 l ⟨T - 1, by omega⟩) l 0 + ω.2 l (Fin.last T)) = _
      rw [hsa]
      change _ = bvec P th m ω.1 l + ω.2 l (Fin.last T) + a (T - 1) * s (T - 1) (fun l => ω.2 l ⟨T - 1, by omega⟩) ω.1 l
      ring
    have h3 := h1.trans (integral_congr_ae (ae_of_all _ h2))
    rw [hC, Fin.sum_univ_one]
    unfold Uamp ridgeT
    exact congrArg₂ (· + ·) h3 rfl
  rw [hU] at h
  exact h

/-- **`prop:ampub`** (upper bound from finitely many GAMP steps). For `θ', m`, `T ≥ 1`, coefficients `a_t` and
admissible output maps `s_t` (`t < T`), with `K` the state-evolution array:
`ℙ(min_Q 𝓛_n(Q) ≤ U_amp + ε) → 1` for every `ε > 0`. -/
theorem prop_ampub (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (th m : ℝ) (T : ℕ) (hT : 0 < T) (a : ℕ → ℝ) (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hs : ∀ t < T, AdmOut (s t)) (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) (hK : IsSE α T K a s) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Uamp P α th m T hT K a s + ε} :=
  prop_ampub_bdd P hS th m T hT a s (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2.1) K hK

end GaussianComparison.Attention
