import GaussianComparison.Cascade.CavG

open Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

noncomputable section
namespace GaussianComparison.Cascade.Cav

variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ}
  {α lam C L : ℝ} {ℓ : Loss k}

/-- Step 4 of the cavity argument. The loss in the value comparison is fixed,
but both the type and the field entering the stationarity equation may vary. -/
theorem stationary_limit (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    (hα : 0 < α) (hl : 0 < lam) (hℓ : LipOrQuad ℓ.u)
    {Q : KM k} (hQ : Q.PosSemidef) (hbd : ℓ.bd C = QLe Q)
    {A B q : ℕ → ℝ → KM k} {v : ℕ → Fin m → ℝ} {e : ℕ → ℝ}
    (hv : ∀ j, IntType (v j)) (ht : Tendsto v atTop (𝓝 ν))
    (ha : ∀ j, A j ∈ QLe Q) (hb : ∀ j, B j ∈ QLe (Qty V (v j)))
    (hq : ∀ j, q j ∈ QP k)
    (hd : Tendsto (fun j => L1d (q j) ((lam ^ 2 * α / 2) • A j)) atTop (𝓝 0))
    (hs : ∀ j, ∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1), dgnu V μ (v j) (q j) s = B j s)
    (he : Tendsto e atTop (𝓝 0))
    (hval : ∀ j, L ≤ (α * lam)⁻¹ * gnu V μ (v j) (q j) - lam / 2 * ipP (A j) (B j) +
      TinQ lam ℓ.u (Qty V (v j)) (B j) + e j) :
    ∃ a b, StatPair α lam V μ ℓ ν C a b ∧ L ≤ Pnu α lam V μ ℓ ν a b := by
  have hw j := QLe.wpath (ha j)
  have hz (j : ℕ) : WPath (B j) 1 := (QLe.wpath (hb j)).mono_T (trK_Qty hU (hv j).1)
  obtain ⟨f, hf, a, hap, haw, hat, hac⟩ := helly_QP hw
  obtain ⟨g, hg, b, hbp, hbw, hbt, hbc⟩ := helly_QP (fun j => hz (f j))
  let u := f ∘ g
  have hu : Tendsto u atTop atTop := (hf.comp hg).tendsto_atTop
  have ht' : Tendsto (v ∘ u) atTop (𝓝 ν) := ht.comp hu
  have ha' : a ∈ QLe Q := ⟨hap, fun s h =>
    le_of_closure (fun _ => hQ) hQ tendsto_const_nhds (fun j => (ha j).2)
      (fun F hF hE => hac F hF hE s h)⟩
  have hb' : b ∈ QLe (Qty V ν) := ⟨hbp, fun s h =>
    le_of_closure (Qs := fun j => Qty V (v (f j)))
      (fun j => Qty_psd (hv (f j)).1.1) (Qty_psd hν.1.1) (tendsto_Qty (ht.comp hf.tendsto_atTop))
      (fun j => (hb (f j)).2) (fun F hF hE => hbc F hF hE s h)⟩
  let c := lam ^ 2 * α / 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hp := QP_smul_nonneg hc hap
  have hat' : Tendsto (fun j => L1d (A (u j)) a) atTop (𝓝 0) := hat.comp hg.tendsto_atTop
  have hqt : Tendsto (fun j => L1d (q (u j)) (c • a)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => L1d_nonneg _ _) (fun j => ?_)
      (by simpa only [mul_zero, add_zero] using (hd.comp hu).add (hat'.const_mul c))
    obtain ⟨_, hx⟩ := QP.wpath (hq (u j))
    obtain ⟨_, hy⟩ := QP.wpath (QP_smul_nonneg hc (ha (u j)).1)
    obtain ⟨_, hz'⟩ := QP.wpath hp
    have h := hx.L1d_tri hy hz'
    rw [L1d_smul hc] at h
    exact h
  have hv' j := (hv (u j)).1
  have hq' j := hq (u j)
  have hdg := dgnu_tendsto_L1 hV hU hp hν hv' hq' ht' hqt
  have hwb : WPath (dgnu V μ ν (c • a)) (trK (1 : KM k)) :=
    QLe.wpath (isDPsi_dpsiF hV hU _ hp).1
  have hstat : L1d (dgnu V μ ν (c • a)) b = 0 := by
    refine le_antisymm ?_ (L1d_nonneg _ _)
    apply ge_of_tendsto' (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa using hdg.add hbt)
    intro j
    have eq : L1d (dgnu V μ (v (u j)) (q (u j))) (dgnu V μ ν (c • a)) =
        L1d (B (u j)) (dgnu V μ ν (c • a)) := by
      unfold L1d
      simp only [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Ico_eq_integral_Ioo]
      exact integral_congr_ae ((hs (u j)).mono fun s h => by simp only [h])
    have h := hwb.L1d_tri (hz (u j)) hbw
    rw [L1d_comm _ (B (u j)), ← eq] at h
    exact h
  refine ⟨a, b, ⟨hbd.symm ▸ ha', hb', ae_eq_of_L1d_zero hwb hbw hstat⟩, ?_⟩
  have hip : Tendsto (fun j => ipP (A (u j)) (B (u j))) atTop (𝓝 (ipP a b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using (hat'.const_mul (k : ℝ)).add (hbt.const_mul ((k : ℝ) * trK Q)))
    simpa [Real.norm_eq_abs, u] using ipP_sub_le (hw (u j)) haw (hz (u j)) hbw
  have hg' := (lem_gtype_a hV hU).2 _ _ _ _ hv' hq' hp ht' hqt
  have hi := (lem_functionals_a_in hl hℓ).2 _ _ _ _
    (fun j => Qty_psd (hv' j).1) (Qty_psd hν.1.1) (fun j => hb (u j)) hb' (tendsto_Qty ht') hbt
  have ht'' := (((hg'.const_mul (α * lam)⁻¹).sub (hip.const_mul (lam / 2))).add hi).add (he.comp hu)
  rw [add_zero] at ht''
  exact ge_of_tendsto' ht'' fun j => hval (u j)

end GaussianComparison.Cascade.Cav
