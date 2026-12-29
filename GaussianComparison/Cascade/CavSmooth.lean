import GaussianComparison.Cascade.CavLimit

open Real MeasureTheory Matrix Filter Topology Finset
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Cascade.Cav

variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ}
  {α lam L : ℝ} {u : (Fin k → ℝ) → ℝ} {G : (Fin k → ℝ) → Fin k → ℝ}
  {Hs : (Fin k → ℝ) → KM k} {D : ℝ} {Q : KM k}

private lemma shift_dist (A : ℝ → KM k) {c : ℝ} (hc : 0 ≤ c) :
    L1d (A + acPath c) A = c * L1d (acPath (k := k) 1) 0 := by
  rw [← L1d_smul hc, smul_zero]
  unfold L1d
  congr 1
  funext s
  simp [acPath, smul_smul]

set_option maxHeartbeats 1500000 in
/-- Removing the type penalty and the perturbing field for a smooth loss. -/
theorem smooth_level (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    (hα : 0 < α) (hl : 0 < lam) (hu : U3 u G Hs D) (hQ : Q.PosSemidef)
    (hG : ∀ (P : CavB k m) [Fact P.OK], P.u = u → P.G = G →
      ∀ {r : ℕ}, 1 ≤ r → ∀ {ρ : ℕ → KM k} {v : Fin m → ℝ}, MonoT r ρ →
      v ∈ stdSimplex ℝ (Fin m) → (Qty P.V v - ρ r).PosSemidef →
      (Q - SbB P r ρ (Qty P.V v)).PosSemidef)
    {n p : ℕ → ℕ} (hSz : Sizes α n p) {νp : ℕ → Fin m → ℝ}
    (hνp : ∀ j, IsType (p j) (νp j)) (hνpt : Tendsto νp atTop (𝓝 ν))
    (hf : ∀ ε > 0, ∃ᶠ j in atTop, L - ε ≤ Fnu (n j) (p j) lam V μ u (νp j)) :
    ∃ a b, StatPair α lam V μ (.lip u Q) ν 0 a b ∧ L ≤ Pnu α lam V μ (.lip u Q) ν a b := by
  obtain ⟨M, hM, -, hm⟩ := lem_typemod_fixed hV hl (u := u) (.inl ⟨_, hu.lipschitzWith⟩)
  obtain ⟨K, hK⟩ := (isCompact_Icc.image hM : IsCompact (M '' Set.Icc ((2 * α)⁻¹) (2 * α⁻¹))).bddAbove
  have hb : ∀ x ∈ Set.Icc ((2 * α)⁻¹) (2 * α⁻¹), M x ≤ max K 0 :=
    fun x hx => (hK (Set.mem_image_of_mem M hx)).trans (le_max_left _ _)
  let R (c : ℝ) := 4 * lam * α * c + 20 * lam ^ 2 * α * c
  let c (j : ℕ) := ((j : ℝ) + 1)⁻¹
  have hc (j) : c j ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by unfold c; positivity, inv_le_one_of_one_le₀ (by simp)⟩
  have ht : Tendsto c atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr : Tendsto (fun j => R (c j)) atTop (𝓝 0) := by
    simpa [R] using (ht.const_mul (4 * lam * α)).add (ht.const_mul (20 * lam ^ 2 * α))
  obtain ⟨CK, hCK⟩ := Set.finite_range (fun z : Fin m × Dir k => 2 * (V z.1 ⬝ᵥ dirV z.2) ^ 2) |>.bddAbove
  have step (j : ℕ) : ∃ (a b : ℝ → KM k) (v : Fin m → ℝ),
      a ∈ QLe Q ∧ b ∈ QLe (Qty V v) ∧ IntType v ∧ (∀ x, (v x - ν x)^2 ≤ R (c j)) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1), dgnu V μ v ((lam ^ 2 * α / 2) • (a + acPath (c j))) s = b s) ∧
      L ≤ (α * lam)⁻¹ * gnu V μ v ((lam ^ 2 * α / 2) • (a + acPath (c j))) - lam / 2 * ipP a b +
        TinQ lam u (Qty V v) b + ((α * lam)⁻¹ * R (c j) + 5 * lam * c j + c j) := by
    obtain ⟨η, W, hpen⟩ := typemod_penalty (le_max_right K 0) hl (show 0 < (2 * α)⁻¹ by positivity) (hc j).1 hV.ne
    obtain ⟨T, hT⟩ := (Set.finite_range fun x => R (c j) / (ν x)^2).bddAbove
    let w := max 1 (max (2 * W) (T + 1))
    have hw : 1 ≤ w := le_max_left _ _
    have hw' : W ≤ w / 2 := by linarith [show 2 * W ≤ w from (le_max_left _ _).trans (le_max_right _ _)]
    let P : CavB k m := ⟨α, lam, c j, w, max 1 CK, V, μ, ν, u, G, Hs, D⟩
    have hp : P.OK := ⟨hα, hl, hc j, zero_le_one.trans hw, hV, hU, hν.1, hu,
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x d => (hCK ⟨(x,d), rfl⟩).trans (le_max_right _ _)⟩
    have : Fact P.OK := ⟨hp⟩
    have hF : IsClosed {X : KM k | (Q - X).PosSemidef} :=
      TinExt.isClosed_psdK.preimage (continuous_const.sub continuous_id)
    obtain ⟨a,b,v,ha,hA,hB,hv,hR,hs,hval⟩ := cav_limit_c hp hm (le_max_right K 0) hb (hc j).1
      hSz hνp hνpt hf hF (by
        intro r h ρ v hρ hv hq l hl'
        have hv' := rowLim_B (B := P) (ρ := ρ) (Qd := Qty V v) h
        have h1 := hG P rfl rfl h hρ hv hq
        change (Q - SbB P r ρ (Qty V v)).PosSemidef at h1
        change (Q - ℓB P r ρ (Qty V v) l).PosSemidef
        simpa using (h1.add hv'.psd).add (hv'.mono.le_last hl')) hpen hw' (by
          intro x
          change R (c j) < w * ν x ^ 2
          apply (div_lt_iff₀ (sq_pos_of_pos (hν.2 x))).mp
          exact lt_of_le_of_lt (hT ⟨x, rfl⟩) (by linarith [show T + 1 ≤ w from (le_max_right _ _).trans (le_max_right _ _)]))
    refine ⟨a,b,v,⟨ha,hA⟩,hB,hv,fun x => ?_,hs,?_⟩
    · exact le_trans (Finset.single_le_sum (f := fun y => (v y - ν y)^2) (fun _ _ => sq_nonneg _) (mem_univ x))
        ((le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) hw).trans hR)
    · change L - 5 * lam * c j - c j ≤ (α * lam)⁻¹ * (gnu V μ v ((lam ^ 2 * α / 2) • (a + acPath (c j))) + P.Ups v) -
        lam / 2 * ipP a b + TinQ lam u (Qty V v) b at hval
      change P.Ups v ≤ R (c j) at hR
      linarith only [hval, mul_le_mul_of_nonneg_left hR (show 0 ≤ (α * lam)⁻¹ by positivity)]
  choose A B v ha hb' hv hd hs hval using step
  have hvt : Tendsto v atTop (𝓝 ν) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (Real.continuous_sqrt.tendsto 0).comp hr
    rw [Real.sqrt_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hd j x)) h
  have hsc : 0 ≤ lam ^ 2 * α / 2 := by positivity
  refine stationary_limit hV hU hν hα hl (ℓ := .lip u Q) (.inl ⟨_,hu.lipschitzWith⟩) hQ rfl hv hvt ha hb'
    (fun j => QP_smul_nonneg hsc (QP_add' (ha j).1 (acPath_mem_QP (hc j).1.le))) ?_ hs ?_ hval
  · simp_rw [L1d_smul hsc, shift_dist _ (hc _).1.le]
    simpa using (ht.mul_const (L1d (acPath (k := k) 1) 0)).const_mul (lam ^ 2 * α / 2)
  · simpa using ((hr.const_mul (α * lam)⁻¹).add (ht.const_mul (5 * lam))).add ht

end GaussianComparison.Cascade.Cav
