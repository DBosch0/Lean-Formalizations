import GaussianComparison.Cascade.HighTA
import GaussianComparison.Cascade.CubeLimThm

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

noncomputable section
namespace GaussianComparison.Cascade

section Cube
variable {n p : ℕ}

/-- **`hyp:Cjoint` on the hypercube**, from `cubeConvFact` and `eq:cubeTout`. -/
lemma cube_Cjoint (hn : 0 < n) (hp : 0 < p) {lam K : ℝ} (hlam : 0 < lam) {QL : KM 1}
    (hQL : QL.PosSemidef) {Φ : Mat n 1 → ℝ} (hΦ : HighPhi QL K Φ) {r : ℕ} (hr : 1 ≤ r) :
    HypCjoint (Sys.mk lam (cubeM p) fun _ => Φ) r QL 1 := by
  intro B hB
  have hG := cube_good hn hp hlam hQL hΦ
  set c : ℝ := ((n : ℝ) / p * lam)⁻¹
  have hc : 0 ≤ c := by positivity
  set q := qLin (lam ^ 2 * ((n : ℝ) / p) / 2)
  -- convexity of `A ↦ c ψ(q A) − (λ/2) A_r + 𝖳_in[B]`
  have hsub : KA r QL ⊆ q ⁻¹' Mono1 r := fun A hA => by
    have hq0 : 0 ≤ lam ^ 2 * ((n : ℝ) / p) / 2 := by positivity
    refine ⟨mul_nonneg hq0 hA.1.zero.diag_nonneg, fun l hl => ?_⟩
    have := (hA.1.step l hl).diag_nonneg (i := 0)
    simp only [Matrix.sub_apply] at this
    simp only [q, qLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact mul_le_mul_of_nonneg_left (by linarith) hq0
  have h1 : ConvexOn ℝ (KA r QL) fun A => c * psiCube r (q A) :=
    (((cubeConvFact r hr).comp_linearMap q).subset hsub (convex_KA QL)).smul hc
  have hlin : ConvexOn ℝ (KA r QL) fun A : ℕ → KM 1 => -(lam / 2) * A r 0 0 + Tin p lam Φ r B := by
    refine ⟨convex_KA QL, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring
  refine (h1.add hlin).congr fun A hA => ?_
  have e1 := eq_split hG hr hA.1 hB.1
  have e2 := eq_cubeTout hn hp hr hlam hA.1 (lam := lam)
  simp only [q, qLin, LinearMap.coe_mk, AddHom.coe_mk] at *
  rw [e1]
  change c * psiCube r (fun l => lam ^ 2 * ((n : ℝ) / p) / 2 * A l 0 0) + _ = _
  linarith

/-- **`thm:highT` (a)**, given the bound of `thm:conc_k` (as `hconc`). -/
theorem thm_highT_a_of {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hconc : ∀ {n p r : ℕ} {lam K ε : ℝ} {QL : KM 1} {Φ : Mat n 1 → ℝ},
      (Sys.mk lam (cubeM p) fun _ => Φ).Good QL 1 (Set.range (cubeCode p)) → 1 ≤ r → ε ∈ Set.Ioc (0 : ℝ) 1 →
      ConvexOn ℝ Set.univ Φ → 0 ≤ K → HessLe K Φ → (1 - (lam * K) • (1 : KM 1)).PosSemidef →
      SymSet (Set.range (cubeCode p)) (cubeM p) (symGrp (Set.range (cubeCode p)) (cubeM p)) →
      ∀ s : State 1, SEps r QL 1 ε s →
        (Sys.mk lam (cubeM p) fun _ => Φ).Wbr r s ≤ Cc * trace (1 : KM 1) ^ 2 *
          ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace (1 : KM 1)) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)))
    {α lam K : ℝ} {QL : KM 1} {n p : ℕ → ℕ} {Φ : ∀ j, Mat (n j) 1 → ℝ} (hα : 0 < α) (hs : Sizes α n p)
    (hlam : 0 < lam) (hQL : QL.PosSemidef) (hΦ : ∀ j, HighPhi QL K (Φ j)) (hK : lam * K ≤ 1) {r : ℕ} (hr : 1 ≤ r) :
    HighTConcl ((√(Cc + 10 * √1) + 1) / 2) r QL 1 lam (fun j => cubeM (p j)) Φ := by
  have hpsd : (1 - (lam * K) • (1 : KM 1)).PosSemidef := by
    rw [← one_smul ℝ (1 : KM 1), smul_smul, mul_one, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (by linarith)
  refine highT_assembly hCc hα hs hr (SR := fun j => Set.range (cubeCode (p j)))
    (fun j => cube_good (hs.pos j).1 (hs.pos j).2 hlam hQL (hΦ j)) (fun j ε hε s hs' => ?_)
    (fun j => cube_Cjoint (hs.pos j).1 (hs.pos j).2 hlam hQL (hΦ j) hr)
  exact hconc (cube_good (hs.pos j).1 (hs.pos j).2 hlam hQL (hΦ j)) hr hε (hΦ j).conv (hΦ j).hK (hΦ j).hess
    hpsd cube_symSet s hs'

end Cube

/-- **`thm:highT` (a)** (shared-cascade formula at high temperature, hypercube).
It follows from `thm_highT_a_of` and `thm_conc_k`. -/
theorem thm_highT_a : ∃ C > 0, ∀ {α lam K : ℝ} {QL : KM 1} {n p : ℕ → ℕ}
    {Φ : ∀ j, Mat (n j) 1 → ℝ}, 0 < α → Sizes α n p → 0 < lam → QL.PosSemidef → (∀ j, HighPhi QL K (Φ j)) →
    lam * K ≤ 1 → ∀ r ≥ 1, HighTConcl C r QL 1 lam (fun j => cubeM (p j)) Φ := by
  obtain ⟨Cc, hCc, hconc⟩ := thm_conc_k 1
  refine ⟨(√(Cc + 10 * √1) + 1) / 2, by positivity, fun hα hs hlam hQL hΦ hK r hr => ?_⟩
  exact thm_highT_a_of hCc.le (fun hG hr hε hc hK hH hpsd hsym s hs => (hconc hG hr hε hc hK hH hpsd hsym s hs).1.trans
    (hconc hG hr hε hc hK hH hpsd hsym s hs).2) hα hs hlam hQL hΦ hK hr

end GaussianComparison.Cascade
