/-
Paper IV, `prop:linub` and `prop:linubk`: the upper bounds from ridge regression.

**Status: proved.** The constants `κ_s, κ_Q` of ridge regression are the limits of the linear recursion of `lin_ach` with
`b = −𝗆₁(c)` (`kap_eq`), so the bounds follow from the exploration theorem. No rotation invariance is used.
-/
import GaussianComparison.Attention.LinAch
import GaussianComparison.Attention.MPRatio
import GaussianComparison.Attention.AchAttn
import GaussianComparison.Gaussian.GordonAux

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

variable {𝒵 : Type} [MeasurableSpace 𝒵] {L k : ℕ} {ζ : Measure 𝒵} [IsProbabilityMeasure ζ]

/-- The recursion at the ridge parameters. -/
theorem ridge_ach (hL : 0 < L) {α : ℝ} (hα : 0 < α) {Δ : 𝒵 → Fin L → Fin k → ℝ} (hΔm : Measurable Δ) (hΔ2 : ∀ l b, MemLp (fun z => Δ z l b) 2 ζ)
    {Sig : Fin k → Fin k → ℝ} (hSig : ∀ b b', ∑ l, ∫ z, Δ z l b * Δ z l b' ∂ζ = L * Sig b b') {γ c : ℝ} (hγ : γ = 1 / (L * α)) (hc : 0 < c)
    {R : Fin k → Fin k → ℝ} (hR : ∀ b b', ∑ j, R b j * R b' j = kapS γ c * Sig b b')
    {φ : 𝒵 × (Fin L → Fin k → ℝ) → ℝ} (hφm : Measurable φ) {G : ℝ} (hφb : ∀ q, |φ q| ≤ G) (hφc : ∀ z, Continuous fun P => φ (z, P)) :
    ∀ ε > 0, ∃ (J : ℕ) (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (e : Fin J → ℝ) (C : Fin k → Fin J → ℝ), OrthoFam ζ V e ∧
      ∫ ω, φ (ω.1, idealF V (√α)⁻¹ C ω) ∂sampLaw ζ L J ≤ ∫ ω, φ (ω.1, fun l b => Δ ω.1 l b + Pf R ω l b) ∂sampLaw ζ L k + ε ∧
      ∑ b, ∑ j, C b j ^ 2 ≤ kapQ γ c * ∑ b, Sig b b + ε := by
  have hγ0 : 0 < γ := by rw [hγ]; have : (0 : ℝ) < L := Nat.cast_pos.2 hL; positivity
  obtain ⟨u0, u1, u2, hQ, hS⟩ := kap_eq hγ0 hc
  have h := lin_ach hL hα hΔm hΔ2 hSig hγ (β := -mp1 γ c) (by rwa [neg_sq]) (by linarith) (R := R) (fun b b' => by
    rw [hR, hS, neg_sq]; ring) hφm hφb hφc
  rwa [neg_sq, ← hQ] at h

/-- The integral over `g ∈ ℝ^{k × L}` as one over a Gaussian family indexed by pairs. -/
lemma int_pair {φ : 𝒵 × (Fin L → Fin k → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (ω.1, fun l b => ω.2 b l) ∂sampLaw ζ L k = ∫ ω, φ (ω.1, fun l b => ω.2 (l, b)) ∂(ζ.prod (gaussV (E := Fin L × Fin k) 1)) := by
  have m1 := (MeasurePreserving.id ζ).prod (mp_transp (A := Fin k) (B := Fin L))
  have m2 := (MeasurePreserving.id ζ).prod (mp_curry (A := Fin L) (B := Fin k))
  have i1 := integral_map (μ := sampLaw ζ L k) m1.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
  have i2 := integral_map (μ := ζ.prod (gaussV (E := Fin L × Fin k) 1)) m2.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
  rw [m1.map_eq] at i1
  rw [m2.map_eq] at i2
  exact i1.symm.trans i2

end Explore

open Explore

lemma sqrt_mul_sqrt' {K : Type} [Fintype K] [DecidableEq K] {A : Matrix K K ℝ} (hA : A.PosSemidef) (b b' : K) :
    ∑ j, CFC.sqrt A b j * CFC.sqrt A b' j = A b b' := by
  have h1 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.2 hA)
  have h2 : ∀ j, CFC.sqrt A b' j = CFC.sqrt A j b' := fun j => congrFun (congrFun (Gauss.transpose_sqrt A) j) b'
  conv_rhs => rw [← h1, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [h2]

/-- **`prop:linubk`** (upper bound from ridge regression, `k` columns). For `Θ`, `c > 0` and admissible `Δ`,
`ℙ(min_W 𝓛̃_n(W) ≤ U^{(k)}_lin + ε) → 1` for every `ε > 0`. -/
theorem prop_linubk (M : GenModel) {α : ℝ} {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (d j)) (Fin M.s) ℝ} (hS : GenSeq M α n d E)
    (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (c : ℝ) (hc : 0 < c)
    {Δ : (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ} (hΔ : AdmDeltaK M Δ) :
    ∀ ε > 0, ProbTo1 (fun j => dataLawK M (n j) (d j))
      fun j => {x | minRiskK M (E j) x Set.univ ≤ UlinK M α Θ c Δ + ε} := by
  intro ε hε
  have hα := hS.hα
  have hL := M.hL
  have hL' : (0 : ℝ) < M.L := Nat.cast_pos.2 hL
  have hlam := M.hlam
  have hσ := M.hσ
  set γ := 1 / (M.L * α) with hγ
  have hγ0 : 0 < γ := by positivity
  obtain ⟨u0, u1, u2, hQ, hkS⟩ := kap_eq hγ0 hc
  have hkS0 : 0 ≤ kapS γ c := by rw [hkS]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (by linarith))
  let Δ' : (Fin M.L × Fin M.s → ℝ) → Fin M.L → Fin M.k → ℝ := fun z l b => Δ z l b
  have hΔlb : ∀ l b, Measurable fun z => Δ' z l b := fun l b => (measurable_pi_apply b).comp ((measurable_pi_apply l).comp hΔ.1)
  have hΔ2 : ∀ l b, MemLp (fun z => Δ' z l b) 2 (gaussV (E := Fin M.L × Fin M.s) 1) := fun l b => by
    rw [memLp_two_iff_integrable_sq (hΔlb l b).aestronglyMeasurable]
    refine hΔ.2.mono' ((hΔlb l b).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := Finset.single_le_sum (f := fun b => Δ z l b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 := Finset.single_le_sum (f := fun l => ∑ b, Δ z l b ^ 2) (fun l _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ l)
    exact h1.trans h2
  have hSig : ∀ b b', ∑ l, ∫ z, Δ' z l b * Δ' z l b' ∂(gaussV (E := Fin M.L × Fin M.s) 1) = M.L * SigDelta M Δ b b' := fun b b' => by
    have h1 : ∀ z, ((Δ z)ᵀ * Δ z) b b' = ∑ l, Δ' z l b * Δ' z l b' := fun z => by rw [Matrix.mul_apply]; rfl
    unfold SigDelta
    simp_rw [h1]
    have hi : ∀ l, Integrable (fun z => Δ' z l b * Δ' z l b') (gaussV (E := Fin M.L × Fin M.s) 1) := fun l => (hΔ2 l b).integrable_mul (hΔ2 l b')
    rw [integral_finsetSum _ fun l _ => hi l, ← mul_assoc, mul_inv_cancel₀ hL'.ne', one_mul]
  have hPS : (SigDelta M Δ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun b b' => ?_) fun v => ?_
    · have h1 := hSig b b'
      have h2 := hSig b' b
      have h3 : ∑ l, ∫ z, Δ' z l b * Δ' z l b' ∂(gaussV (E := Fin M.L × Fin M.s) 1) = ∑ l, ∫ z, Δ' z l b' * Δ' z l b ∂(gaussV (E := Fin M.L × Fin M.s) 1) :=
        Finset.sum_congr rfl fun l _ => by simp_rw [mul_comm]
      rw [h1, h2] at h3
      rw [star_trivial]
      exact (mul_left_cancel₀ hL'.ne' h3).symm
    · have h1 : (M.L : ℝ) * (star v ⬝ᵥ (SigDelta M Δ *ᵥ v)) = ∑ l, ∫ z, (∑ b, v b * Δ' z l b) ^ 2 ∂(gaussV (E := Fin M.L × Fin M.s) 1) := by
        have h2 : ∀ l z, (∑ b, v b * Δ' z l b) ^ 2 = ∑ b, ∑ b', (v b * v b') * (Δ' z l b * Δ' z l b') := fun l z => by
          rw [pow_two, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hi : ∀ l b b', Integrable (fun z => (v b * v b') * (Δ' z l b * Δ' z l b')) (gaussV (E := Fin M.L × Fin M.s) 1) := fun l b b' =>
          ((hΔ2 l b).integrable_mul (hΔ2 l b')).const_mul _
        simp_rw [h2]
        rw [Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => hi l b b',
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun b' _ => hi l b b']
        simp_rw [integral_const_mul]
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [← Finset.mul_sum, hSig]; ring
      have h3 : 0 ≤ (M.L : ℝ) * (star v ⬝ᵥ (SigDelta M Δ *ᵥ v)) := by
        rw [h1]; exact Finset.sum_nonneg fun l _ => integral_nonneg fun z => sq_nonneg _
      exact nonneg_of_mul_nonneg_right h3 hL'
  have hPS' : (kapS γ c • SigDelta M Δ).PosSemidef := hPS.smul hkS0
  let φ : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) → ℝ := fun q => phiK M Θ q.1 q.2
  have hT := testFn_phiK M Θ
  obtain ⟨G, hG⟩ := hT.bdd
  have hcont : ∀ z, Continuous fun P => φ (z, P) := fun z => by
    obtain ⟨Kc, ψ, hKc, hψm, hψ2, hψ0, hlip⟩ := hT.lip
    have hns : Continuous fun H : Fin M.L → Fin M.k → ℝ => nsq H := by unfold nsq; fun_prop
    refine continuous_iff_continuousAt.2 fun P => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun P' => hlip z P' P) ?_)
    have h1 : Continuous fun P' : Fin M.L → Fin M.k → ℝ => Kc * (ψ z + √(nsq P') + √(nsq P)) * √(nsq (P' - P)) := by
      have : Continuous fun P' : Fin M.L → Fin M.k → ℝ => nsq (P' - P) := hns.comp (continuous_id.sub continuous_const)
      fun_prop
    have h2 := h1.tendsto P
    simpa [nsq] using h2
  have hpos : 0 < M.lam / (2 * α) / M.σ ^ 2 := by positivity
  set η := min (ε / 3) (ε / 3 / (M.lam / (2 * α) / M.σ ^ 2)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨J, V, e, C, hV, h1, h2⟩ := ridge_ach (ζ := gaussV (E := Fin M.L × Fin M.s) 1) hL hα (Δ := Δ') hΔ.1 hΔ2 hSig hγ hc
    (R := fun b j => CFC.sqrt (kapS γ c • SigDelta M Δ) b j) (fun b b' => by
      rw [sqrt_mul_sqrt' hPS']; rfl) (φ := φ) hT.meas (fun q => hG _ _) hcont η hη0
  have h := ach_riskK M hS Θ hV C (ε / 3) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun j => measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)) fun j => measureReal_le_one
  simp only [Set.mem_ofPred_eq] at hx ⊢
  refine le_trans hx ?_
  have e1 : ∫ ω, φ (ω.1, fun l b => Δ' ω.1 l b + Pf (fun b j => CFC.sqrt (kapS γ c • SigDelta M Δ) b j) ω l b) ∂sampLaw (gaussV (E := Fin M.L × Fin M.s) 1) M.L M.k =
      ∫ zζ, M.g (Cz M zζ.1 Θ + Δ zζ.1 + Matrix.of (fun l b => zζ.2 (l, b)) * CFC.sqrt (kapS γ c • SigDelta M Δ)) (HsK M zζ.1) ∂zkLaw M := by
    have hm : Measurable fun q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) =>
        φ (q.1, fun l b => Δ' q.1 l b + ∑ j, CFC.sqrt (kapS γ c • SigDelta M Δ) b j * q.2 l j) :=
      hT.meas.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ((hΔlb l b).comp measurable_fst).add (by fun_prop)))
    refine (int_pair hm).trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    simp only [φ, phiK]
    congr 1
    ext l b
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Δ', add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← congrFun (congrFun (Gauss.transpose_sqrt (kapS γ c • SigDelta M Δ)) j) b]; rfl
  rw [e1] at h1
  have e2 : ∑ b, SigDelta M Δ b b = trace (SigDelta M Δ) := rfl
  rw [e2] at h2
  have h3 : M.lam / (2 * α) * ((∑ b, ∑ j, C b j ^ 2) / M.σ ^ 2) ≤ M.lam / (2 * α) * (kapQ γ c * trace (SigDelta M Δ) / M.σ ^ 2) + ε / 3 := by
    have a1 := mul_le_mul_of_nonneg_left h2 hpos.le
    have a2 : (M.lam / (2 * α) / M.σ ^ 2) * η ≤ ε / 3 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (ε / 3) (ε / 3 / (M.lam / (2 * α) / M.σ ^ 2))) hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    have a3 : M.lam / (2 * α) * ((∑ b, ∑ j, C b j ^ 2) / M.σ ^ 2) = M.lam / (2 * α) / M.σ ^ 2 * (∑ b, ∑ j, C b j ^ 2) := by ring
    have a4 : M.lam / (2 * α) * (kapQ γ c * trace (SigDelta M Δ) / M.σ ^ 2) = M.lam / (2 * α) / M.σ ^ 2 * (kapQ γ c * trace (SigDelta M Δ)) := by ring
    rw [a3, a4]; linarith
  have h4 : η ≤ ε / 3 := min_le_left _ _
  have h5 : UlinK M α Θ c Δ = (∫ zζ, M.g (Cz M zζ.1 Θ + Δ zζ.1 + Matrix.of (fun l b => zζ.2 (l, b)) * CFC.sqrt (kapS γ c • SigDelta M Δ)) (HsK M zζ.1) ∂zkLaw M) +
      M.lam / (2 * α) * (fro2 Θ + kapQ γ c * trace (SigDelta M Δ) / M.σ ^ 2) := rfl
  have h6 : ∫ ω, M.g (Cz M ω.1 Θ + Matrix.of (idealF V (√α)⁻¹ C ω)) (HsK M ω.1) ∂sampLaw (gaussV (E := Fin M.L × Fin M.s) 1) M.L J ≤ _ := h1
  rw [h5, mul_add (M.lam / (2 * α)), mul_add (M.lam / (2 * α))]
  linarith

attribute [local irreducible] gLoss

/-- **`prop:linub`** (upper bound from a linear estimator). For `θ', m ∈ ℝ`, `c > 0` and admissible `δ`:
`ℙ(min_Q 𝓛_n(Q) ≤ U_lin + ε) → 1` for every `ε > 0`. -/
theorem prop_linub (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (th m c : ℝ) (hc : 0 < c) {δ : (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hδ : AdmDelta δ) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Ulin P α th m c δ + ε} := by
  intro ε hε
  have hα := hS.hα
  have hlam := P.hlam
  have hσ := P.hσ
  set γ := 1 / (2 * α) with hγ
  have hγ0 : 0 < γ := by positivity
  obtain ⟨u0, u1, u2, hQ, hkS⟩ := kap_eq hγ0 hc
  have hkS0 : 0 ≤ kapS γ c := by rw [hkS]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (by linarith))
  let Δ' : (Fin 2 × Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ := fun z l _ => δ z l
  have hδl : ∀ l, Measurable fun z => δ z l := fun l => (measurable_pi_apply l).comp hδ.1
  have hΔ2' : ∀ l, MemLp (fun z => δ z l) 2 zLaw := fun l => by
    rw [memLp_two_iff_integrable_sq (hδl l).aestronglyMeasurable]
    refine hδ.2.mono' ((hδl l).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun l => δ z l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
  have hSig : ∀ b b' : Fin 1, ∑ l, ∫ z, Δ' z l b * Δ' z l b' ∂zLaw = ((2 : ℕ) : ℝ) * D2 δ := fun b b' => by
    unfold D2
    rw [integral_finsetSum _ fun l _ => (hΔ2' l).integrable_sq]
    simp only [Δ', ← pow_two]; push_cast; ring
  have hD2 : 0 ≤ D2 δ := by unfold D2; exact mul_nonneg (by norm_num) (integral_nonneg fun z => Finset.sum_nonneg fun l _ => sq_nonneg _)
  set s := √(kapS γ c * D2 δ) with hs
  have hss : s * s = kapS γ c * D2 δ := Real.mul_self_sqrt (mul_nonneg hkS0 hD2)
  let φ : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) → ℝ := fun q => phiA P th m q.1 q.2
  have hT := testFn_phiA P th m
  obtain ⟨G, hG⟩ := hT.bdd
  have hcont : ∀ z, Continuous fun Pm => φ (z, Pm) := fun z => by
    have h1 : Continuous fun Pm : Fin 2 → Fin 1 → ℝ => ((fun l => bvec P th m z l + Pm l 0 : Fin 2 → ℝ), hstar P z) := by fun_prop
    exact (continuous_gLoss P).comp h1
  have hpos : 0 < P.lam / (2 * α) / P.σ ^ 2 := by positivity
  set η := min (ε / 3) (ε / 3 / (P.lam / (2 * α) / P.σ ^ 2)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨J, V, e, C, hV, h1, h2⟩ := ridge_ach (ζ := zLaw) (L := 2) (k := 1) (γ := γ) two_pos hα (Δ := Δ')
    (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun _ => hδl l) (fun l _ => hΔ2' l) hSig (by rw [hγ]; push_cast; rfl) hc
    (R := fun _ _ => s) (fun b b' => by rw [Fin.sum_univ_one]; exact hss) (φ := φ) hT.meas (fun q => hG _ _) hcont η hη0
  have h := ach_risk P hS th m hV C (ε / 3) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun j => measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)) fun j => measureReal_le_one
  simp only [Set.mem_ofPred_eq] at hx ⊢
  refine le_trans hx ?_
  have e1 : ∫ ω, φ (ω.1, fun l b => Δ' ω.1 l b + Pf (fun _ _ => s) ω l b) ∂sampLaw zLaw 2 1 =
      ∫ zZ, gLoss P (fun l => bvec P th m zZ.1 l + δ zZ.1 l + s * zZ.2 l) (hstar P zZ.1) ∂zZLaw := by
    have m1 := (MeasurePreserving.id zLaw).prod (measurePreserving_eval (fun _ : Fin 1 => gaussV (E := Fin 2) 1) 0)
    have hgm : Measurable fun zZ : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P (fun l => bvec P th m zZ.1 l + δ zZ.1 l + s * zZ.2 l) (hstar P zZ.1) := by
      have a1 : Measurable fun zZ : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => (fun l => bvec P th m zZ.1 l + δ zZ.1 l + s * zZ.2 l : Fin 2 → ℝ) :=
        measurable_pi_iff.2 fun l => (((measurable_pi_apply l).comp ((continuous_bvec P th m).measurable.comp measurable_fst)).add ((hδl l).comp measurable_fst)).add (by fun_prop)
      have a2 : Measurable fun zZ : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => hstar P zZ.1 := measurable_pi_iff.2 fun l => by unfold hstar; fun_prop
      exact (continuous_gLoss P).measurable.comp (a1.prodMk a2)
    have i1 := integral_map (μ := sampLaw zLaw 2 1) m1.measurable.aemeasurable (f := fun zZ => gLoss P (fun l => bvec P th m zZ.1 l + δ zZ.1 l + s * zZ.2 l) (hstar P zZ.1))
      hgm.aestronglyMeasurable
    rw [m1.map_eq] at i1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) i1.symm
    change gLoss P (fun l => bvec P th m ω.1 l + (δ ω.1 l + ∑ j : Fin 1, s * ω.2 j l)) (hstar P ω.1) = gLoss P (fun l => bvec P th m ω.1 l + δ ω.1 l + s * ω.2 0 l) (hstar P ω.1)
    refine congrArg (fun v => gLoss P v (hstar P ω.1)) (funext fun l => ?_)
    rw [Fin.sum_univ_one, add_assoc]
  rw [e1] at h1
  rw [Fin.sum_univ_one (f := fun _ => D2 δ)] at h2
  have h3 : P.lam / (2 * α) * ((∑ b, ∑ j, C b j ^ 2) / P.σ ^ 2) ≤ P.lam / (2 * α) * (kapQ γ c * D2 δ / P.σ ^ 2) + ε / 3 := by
    have a1 := mul_le_mul_of_nonneg_left h2 hpos.le
    have a2 : (P.lam / (2 * α) / P.σ ^ 2) * η ≤ ε / 3 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (ε / 3) (ε / 3 / (P.lam / (2 * α) / P.σ ^ 2))) hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    have a3 : P.lam / (2 * α) * ((∑ b, ∑ j, C b j ^ 2) / P.σ ^ 2) = P.lam / (2 * α) / P.σ ^ 2 * (∑ b, ∑ j, C b j ^ 2) := by ring
    have a4 : P.lam / (2 * α) * (kapQ γ c * D2 δ / P.σ ^ 2) = P.lam / (2 * α) / P.σ ^ 2 * (kapQ γ c * D2 δ) := by ring
    rw [a3, a4]; linarith
  have h4 : η ≤ ε / 3 := min_le_left _ _
  have h5 : Ulin P α th m c δ = (∫ zZ, gLoss P (fun l => bvec P th m zZ.1 l + δ zZ.1 l + s * zZ.2 l) (hstar P zZ.1) ∂zZLaw) +
      P.lam / (2 * α) * (th ^ 2 + m ^ 2 + kapQ γ c * D2 δ / P.σ ^ 2) := rfl
  have h6 : ∫ ω, phiA P th m ω.1 (idealF V (√α)⁻¹ C ω) ∂sampLaw zLaw 2 J ≤ _ := h1
  rw [h5, mul_add (P.lam / (2 * α)), mul_add (P.lam / (2 * α))]
  linarith

end GaussianComparison.Attention
