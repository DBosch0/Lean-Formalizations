import GaussianComparison.Limit.Transport
open Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
variable {n p k : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR]

private lemma left_deriv {f : ℝ → ℝ} {x d : ℝ}
    (hl : HasDerivWithinAt (fun s => f (x - s)) (-d) (Ici 0) 0) :
    HasDerivWithinAt f d (Iic x) x := by
  have hl' : HasDerivWithinAt (fun s => f (x - s)) (-d) (Ici 0) (x - id x) := by
    simpa only [id_eq, sub_self] using hl
  have hcomp := hl'.comp x ((hasDerivAt_const x x).fun_sub (hasDerivAt_id x)).hasDerivWithinAt
    (fun y hy => Set.mem_Ici.2 (sub_nonneg.2 (Set.mem_Iic.1 hy)))
  have hsimp : (fun y => f (x - (x - y))) = f := funext fun y => by rw [sub_sub_cancel]
  have hval : -d * (0 - 1) = d := by ring
  simpa only [Function.comp_def, hsimp, hval] using hcomp

set_option maxHeartbeats 1400000 in
/-- Continuous partial derivatives on the closed domain, with one-sided
derivatives in time at both ends and along PSD rays at a singular matrix. -/
theorem prop_deriv_closed {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    let K := Icc (0 : ℝ) 1 ×ˢ {A : Matrix (Fin k) (Fin k) ℝ | A.PosSemidef}
    (∀ D : IL × IR → IL × IR → ℝ, ContinuousOn
      (fun z => β * m * n / 2 * pairE Lf Rf QR f β m z.1 z.2 D) K) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ A : Matrix (Fin k) (Fin k) ℝ, A.PosSemidef →
      HasDerivWithinAt (fun s => Ft Lf Rf QR f β m s A)
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR)) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ A E : Matrix (Fin k) (Fin k) ℝ, A.PosDef → E.IsSymm →
      HasDerivAt (fun s : ℝ => Ft Lf Rf QR f β m t (A + s • E))
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR)) 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ A E : Matrix (Fin k) (Fin k) ℝ, A.PosSemidef → E.PosSemidef →
      HasDerivWithinAt (fun s : ℝ => Ft Lf Rf QR f β m t (A + s • E))
        (β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob E (ovR Rf x y - QR)) (Ici 0) 0) := by
  intro K
  refine ⟨?_, ?_, (prop_deriv hS f hβ hm).2⟩
  · intro D
    apply continuousOn_const.mul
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
    have hC_cont : Continuous (fun z : ℝ × Matrix (Fin k) (Fin k) ℝ => CtA Lf Rf QR z.1 z.2) := by
      refine continuous_pi fun x => continuous_pi fun y => ?_
      simp only [CtA, Matrix.of_apply, frob]
      fun_prop
    exact (continuousOn_integral_gaussCov hcont_avg hbdd_avg).comp hC_cont.continuousOn fun z hz =>
      CtA_posSemidef hS hz.1 hz.2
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
  intro t ht A hA
  by_cases hi : t ∈ Ioo (0:ℝ) 1
  · exact ((prop_deriv hS f hβ hm).1 t hi A hA).hasDerivWithinAt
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
  rcases ht.1.eq_or_lt with h0 | hpos
  · have ht' : t < 1 := by linarith
    have hr0 := hright_line (CtA Lf Rf QR t A) Dt (1 - t) (sub_pos.2 ht') (fun s hs => by
      rw [← hCt_shift s]; exact CtA_posSemidef hS ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩ hA)
    rw [hval] at hr0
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
    exact hr.mono (fun _ hx => h0.symm.le.trans hx.1)
  · have h1 : t = 1 := ht.2.antisymm (le_of_not_gt fun h => hi ⟨hpos,h⟩)
    have hl0 := hright_line (CtA Lf Rf QR t A) (-Dt) t hpos (fun s hs => by
      have hneg : CtA Lf Rf QR t A + s • (-Dt) = CtA Lf Rf QR (t - s) A := by
        rw [show t - s = t + (-s) by ring, hCt_shift (-s), neg_smul, smul_neg]
      rw [hneg]; exact CtA_posSemidef hS ⟨by linarith [hs.2], by linarith [ht.2, hs.1]⟩ hA)
    have hneg_val : ∫ ζ, (1 / 2) * ∑ x, ∑ y, (-Dt) x y * dw β m (ζ + f) x y ∂gaussCov (CtA Lf Rf QR t A) =
        -(β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR)) := by
      rw [← hval, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [hneg_val] at hl0
    have hl : HasDerivWithinAt (fun s => Ft Lf Rf QR f β m (t - s) A)
        (-(β * m * n / 2 * pairE Lf Rf QR f β m t A fun x y => frob (ovL Lf x y) (ovR Rf x y - QR))) (Ici 0) 0 := by
      have hfn : (fun s => ∫ ζ, G ζ ∂gaussCov (CtA Lf Rf QR t A + s • (-Dt))) =
          fun s => Ft Lf Rf QR f β m (t - s) A := funext fun s => by
        rw [show CtA Lf Rf QR t A + s • (-Dt) = CtA Lf Rf QR (t - s) A by
          rw [show t - s = t + (-s) by ring, hCt_shift (-s), neg_smul, smul_neg]]; rfl
      rwa [hfn] at hl0
    exact (left_deriv (f := fun s => Ft Lf Rf QR f β m s A) hl).mono (fun _ hx => hx.2.trans h1.ge)

end GaussianComparison.Limit

namespace GaussianComparison.Limit
open scoped Matrix.Norms.Elementwise

private theorem segment_C1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {D : E → E →L[ℝ] ℝ} {F : E → ℝ} (hS : Convex ℝ S) (dc : ContinuousOn D S)
    (step : ∀ C ∈ S, ∀ B ∈ S, F B - F C =
      ∫ u in (0:ℝ)..1, D (u • B + (1-u) • C) (B-C)) :
    ContDiffOn ℝ 1 F S := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro X hX
  refine ⟨S, by rw [insert_eq_of_mem hX]; exact self_mem_nhdsWithin, by simp, D, ?_, contDiffOn_zero.mpr dc⟩
  intro C hC
  refine hasFDerivWithinAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
  intro ε he
  obtain ⟨δ,hδ,hclose⟩ := (Metric.continuousWithinAt_iff (f := D) (s := S) (a := C)).mp (dc C hC) ε he
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds C hδ)] with B hB hb
  let P := fun u : ℝ => u • B + (1-u) • C
  have ps : MapsTo P (Icc 0 1) S := fun u hu =>
    hS hB hC hu.1 (sub_nonneg.mpr hu.2) (by ring)
  have pc : Continuous P := by unfold P; fun_prop
  have ci : ContinuousOn (fun u => D (P u) (B-C)) (Icc (0:ℝ) 1) :=
    (dc.comp pc.continuousOn ps).clm_apply continuousOn_const
  have eq := step C hC B hB
  change F B - F C = ∫ u in (0:ℝ)..1, D (P u) (B-C) at eq
  rw [eq]
  have sub : (∫ u in (0:ℝ)..1, D (P u) (B-C)) - D C (B-C) =
      ∫ u in (0:ℝ)..1, D (P u) (B-C) - D C (B-C) := by
    rw [intervalIntegral.integral_sub (ci.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const]
    simp
  rw [sub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε*‖B-C‖) ?_).trans (by simp)
  intro u hu
  rw [uIoc_of_le zero_le_one] at hu
  have hdist : dist (P u) C < δ := by
    rw [dist_eq_norm,show P u - C = u • (B-C) by unfold P; module, norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hu.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hb)
  have h := hclose (ps ⟨hu.1.le,hu.2⟩) hdist
  rw [dist_eq_norm] at h
  exact ((D (P u) - D C).le_opNorm (B-C)).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

-- Gaussian interpolation gives a uniform first-order remainder on every
-- segment of the PSD cone. No invertibility of the covariance is needed.
private theorem covariance_C1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → ℝ) → ℝ) (hG : ContDiff ℝ 2 G)
    (h1 : ∃ B, ∀ z, ‖fderiv ℝ G z‖ ≤ B) (h2 : ∃ B, ∀ z, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ B)
    (hd : ∀ i j, ∃ M, ∀ z, |d2 G z i j| ≤ M) :
    ContDiffOn ℝ 1 (fun C => ∫ z, G z ∂gaussCov C) {C : Matrix ι ι ℝ | C.PosSemidef} := by
  let S := {C : Matrix ι ι ℝ | C.PosSemidef}
  let L (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun C => C i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let D (C : Matrix ι ι ℝ) := (1/2 : ℝ) • ∑ i, ∑ j, (∫ z, d2 G z i j ∂gaussCov C) • L i j
  have dc : ContinuousOn D S := by
    unfold D
    refine ContinuousOn.const_smul (g := fun C => ∑ i, ∑ j, (∫ z, d2 G z i j ∂gaussCov C) • L i j) ?_ (1/2 : ℝ)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    obtain ⟨M,hM⟩ := hd i j
    exact (continuousOn_integral_gaussCov (d2_continuous hG i j) hM).smul continuousOn_const
  have ev (C H : Matrix ι ι ℝ) : D C H =
      1/2 * ∑ i, ∑ j, H i j * ∫ z, d2 G z i j ∂gaussCov C := by
    simp only [D,_root_.smul_apply,_root_.sum_apply,smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm _ _
  refine segment_C1 (S := S) ?_ dc ?_
  · intro C hC B hB u v hu hv _
    exact (Matrix.PosSemidef.smul (show C.PosSemidef from hC) hu).add
      (Matrix.PosSemidef.smul (show B.PosSemidef from hB) hv)
  intro C hC B hB
  refine (gaussCov_interp_sub G hG h1 h2 (show C.PosSemidef from hC) (show B.PosSemidef from hB)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => (ev (u • B + (1-u) • C) (B-C)).symm

/-- Joint C¹ regularity on the time interval times the full PSD cone. -/
theorem prop_deriv_C1 {n p k : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR]
    [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]
    {Lf : IL → Mat n k} {Rf : IR → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells Lf Rf QL QR) (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    ContDiffOn ℝ 1 (fun z => Ft Lf Rf QR f β m z.1 z.2)
      (Icc (0 : ℝ) 1 ×ˢ {A : Matrix (Fin k) (Fin k) ℝ | A.PosSemidef}) := by
  obtain ⟨hc,h1,h2,he⟩ := Fnest_shift_props f hβ hm
  have h := covariance_C1 _ hc ⟨1,h1⟩ h2 (fun i j => ⟨|β| * (1+|m|),fun z => by
    rw [he]; exact abs_dw_le ..⟩)
  have fz (B : Matrix (Fin k) (Fin k) ℝ) : frob 0 B = 0 := by simp [frob]
  let C := fun z : ℝ × Matrix (Fin k) (Fin k) ℝ => CtA Lf Rf QR z.1 z.2
  let L : (ℝ × Matrix (Fin k) (Fin k) ℝ) →ₗ[ℝ] Matrix (IL × IR) (IL × IR) ℝ :=
    { toFun := fun z => C z - C 0
      map_add' := by
        intro a b
        ext i j
        simp [C,CtA,frob_add_left,fz]
        ring
      map_smul' := by
        intro r a
        ext i j
        simp [C,CtA,frob_smul_left,fz]
        ring }
  have cc : ContDiff ℝ 1 C := by
    rw [show C = fun z => L.toContinuousLinearMap z + C 0 from funext fun z => (sub_add_cancel (C z) (C 0)).symm]
    exact L.toContinuousLinearMap.contDiff.add contDiff_const
  exact h.comp cc.contDiffOn (fun z hz => CtA_posSemidef hS hz.1 hz.2)

end GaussianComparison.Limit
