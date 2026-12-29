import GaussianComparison.BEN.RowCt

/-! Control of the initial forcing in the normalised Galerkin rate. -/
open MeasureTheory Set GaussianComparison.BENP GaussianComparison.Legendre
namespace GaussianComparison.BENRow
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℝ}

/-- Trace at zero from the two terms of the H¹ norm. -/
theorem source_trace_zero (hT : 0 < T) {h d : ℝ → ℝ} (hc : Continuous h)
    (hd : MemLp d 2 (μT T)) (he : ∀ t ∈ Icc 0 T, h t = h 0 + ∫ u in (0:ℝ)..t, d u) :
    h 0 ^ 2 ≤ 2 / T * (∫ t in (0:ℝ)..T, h t ^ 2) + 2*T * ∫ t in (0:ℝ)..T, d t ^ 2 := by
  let E := ∫ t in (0:ℝ)..T, d t ^ 2
  have h1 : ∀ t ∈ Icc 0 T, h 0 ^ 2 - 2*T*E ≤ 2*h t ^ 2 := by
    intro t ht
    have h2 : (h t - h 0) ^ 2 ≤ T*E := by rw [he t ht, add_sub_cancel_left]; exact cs_L2 hT hd ht
    nlinarith [sq_nonneg (2*h t - h 0)]
  have h3 := intervalIntegral.integral_mono_on (μ := volume) hT.le
    (intervalIntegrable_const (c := h 0 ^ 2 - 2*T*E))
    ((hc.pow 2).intervalIntegrable 0 T |>.const_mul (2:ℝ)) h1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul] at h3
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ hT, mul_comm]
  exact h3

noncomputable def traceBudget (T : ℝ) (h d : ι → ℝ → ℝ) :=
  ∑ i, (2 / T * (∫ t in (0:ℝ)..T, h i t ^ 2) + 2*T * ∫ t in (0:ℝ)..T, d i t ^ 2)

private lemma traceSum (hT : 0 < T) {h d : ι → ℝ → ℝ} (hc : ∀ i, Continuous (h i))
    (hd : ∀ i, MemLp (d i) 2 (μT T))
    (he : ∀ i, ∀ t ∈ Icc 0 T, h i t = h i 0 + ∫ u in (0:ℝ)..t, d i u) :
    ∑ i, h i 0 ^ 2 ≤ traceBudget T h d :=
  Finset.sum_le_sum fun i _ => source_trace_zero hT (hc i) (hd i) (he i)

variable [Nonempty ι]

/-- This is a bound on the squared initial speed divided by the feature count. -/
noncomputable def speedBudget (T s A : ℝ) (lp : ι → ℝ → ℝ) (r' : ℝ → ℝ) (ξ : ι → ℝ)
    (hsL dhL : ι → ℝ → ℝ) (hsR dhR : κ → ℝ → ℝ) :=
  (4*s^2*(2 * ∑ i, lp i (-ξ i) ^ 2 + 2*A^2 * traceBudget T hsL dhL) +
    4*r' 0 ^ 2 * Fintype.card κ + 2*traceBudget T hsR dhR) / Fintype.card κ

theorem initial_speed_rows {X : ι → κ → ℝ} {s A κ' B₃ B₄ T α : ℝ}
    {ψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ}
    (H : ∀ i, PsiHyp (ψ i) A κ' B₃ B₄) (hlp : ∀ i u, iteratedDeriv 1 (ψ i) (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s)
    {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hp : 0 < Fintype.card κ) (hα : 0 < α)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ) :
    ‖GsRows X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ speedBudget T s A lp r' ξ hsL dhL hsR dhR * Fintype.card κ := by
  have hp' : (0:ℝ) < Fintype.card κ := Nat.cast_pos.mpr hp
  have hn : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htL := traceSum hT cL mL eL
  have htR := traceSum hT cR mR eR
  let B := 2 * ∑ i, lp i (-ξ i) ^ 2 + 2*A^2 * traceBudget T hsL dhL
  have hb : ∑ i, lp i (-xiT ξ hsL 0 i) ^ 2 ≤ B := by
    have hi : ∀ i, lp i (-xiT ξ hsL 0 i) ^ 2 ≤ 2 * lp i (-ξ i) ^ 2 + 2*A^2 * hsL i 0 ^ 2 := by
      intro i
      have hu := (H i).lp_lip (hlp i) (-xiT ξ hsL 0 i) (-ξ i)
      rw [show -xiT ξ hsL 0 i - -ξ i = hsL i 0 by unfold xiT; ring] at hu
      have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs, mul_pow, sq_abs] at hv
      nlinarith [sq_nonneg (lp i (-xiT ξ hsL 0 i) - 2 * lp i (-ξ i))]
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htL (by positivity))
  have hg := gradF0_leRows (r' := r') H hlp (xiT ξ hsL 0) hs hX hnp
    (m := B / Fintype.card ι) (hb.trans_eq (div_mul_cancel₀ _ hn.ne').symm)
  have he : (2*s^2*(α*(B / Fintype.card ι))+2*r' 0 ^ 2)*Fintype.card κ =
      2*s^2*B + 2*r' 0 ^ 2*Fintype.card κ := by rw [hnp]; field_simp
  rw [he] at hg
  let u := gradFRows X lp r' (xiT ξ hsL 0) 0
  let v : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j => hsR j 0
  have hv : ‖v‖ ^ 2 ≤ traceBudget T hsR dhR := by rw [nsq]; exact htR
  unfold speedBudget
  rw [div_mul_cancel₀ _ hp'.ne']
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  change ‖u‖ ^ 2 ≤ _ at hg
  change _ ≤ 4*s^2*B + _ + _
  nlinarith only [hg,hv,sq_nonneg (‖u‖ - ‖v‖)]

set_option maxHeartbeats 800000 in
/-- Paper I, general regulariser. The two errors use only the initial loss
derivatives, the regulariser derivative at zero and the H¹ input data. -/
theorem galerkin_rows_H1 {Kg : ℕ} {X : ι → κ → ℝ} {s A κ' B₃ B₄ μ L T α : ℝ}
    {ψ lp : ι → ℝ → ℝ} {r' : ℝ → ℝ}
    (H : ∀ i, PsiHyp (ψ i) A κ' B₃ B₄) (hlp : ∀ i u, iteratedDeriv 1 (ψ i) (lp i u) = u) (ξ : ι → ℝ) (hs : 0 ≤ s)
    (hX : OpB X s) (hμ : 0 < μ) (hL : 0 < L) (hψ : ∀ i, ML (iteratedDeriv 1 (ψ i)) μ L) (hr : ML r' μ L)
    (hr1 : ContDiff ℝ 1 r') {hsL dhL : ι → ℝ → ℝ} {hsR dhR : κ → ℝ → ℝ}
    (cL : ∀ i, Continuous (hsL i)) (cR : ∀ j, Continuous (hsR j))
    (mL : ∀ i, MemLp (dhL i) 2 (μT T)) (mR : ∀ j, MemLp (dhR j) 2 (μT T))
    (eL : ∀ i, ∀ t ∈ Icc 0 T, hsL i t = hsL i 0 + ∫ u in (0:ℝ)..t, dhL i u)
    (eR : ∀ j, ∀ t ∈ Icc 0 T, hsR j t = hsR j 0 + ∫ u in (0:ℝ)..t, dhR j u)
    (hT : 0 < T) (hK : 1 ≤ Kg) (hp : 0 < Fintype.card κ) (hα : 0 < α)
    (hnp : (Fintype.card ι : ℝ) = α * Fintype.card κ)
    {gR : EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg) → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} (hR : RPair T gR r')
    {yL : ι → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)} {yR : κ → EuclideanSpace ℝ (Fin Kg ⊕ Fin Kg)}
    (hcL : ∀ i, (∑ j, X i j • yR j) + gL (ψ i) T (ξ i) (yL i) + bLs T (hsL i) (cL i) = 0)
    (hcR : ∀ j, (∑ i, X i j • yL i) + gR (yR j) + bRs hT (hsR j) (cR j) = 0) :
    let G0 := speedBudget T s A lp r' ξ hsL dhL hsR dhR
    let dL := (∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2) / (Fintype.card κ : ℝ)
    let dR := (∑ j, ∫ t in (0:ℝ)..T, dhR j t ^ 2) / (Fintype.card κ : ℝ)
    ∃ γ : ℝ → EuclideanSpace ℝ κ, γ 0 = 0 ∧ (∀ t, HasDerivAt γ (-GsRows X lp r' ξ hsL hsR t (γ t)) t) ∧
      let Cp := α⁻¹ * ((2 * ((L + s) ^ 2 / μ ^ 2) + 2) * (T ^ 2 * C1norm G0 dL dR A s L T))
      let Ce := α⁻¹ * ((L + s) ^ 2 / (2 * μ) * (T ^ 2 * C1norm G0 dL dR A s L T))
      (Fintype.card ι : ℝ)⁻¹ * (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPathRows X lp r' ξ hsL hsR γ)).sq t) ≤
          Cp / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
        (Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2) ≤ Ce / ((2 * Kg - 1) * (2 * Kg + 1)) ∧
        Real.sqrt ((Fintype.card ι : ℝ)⁻¹ *
            (∫ t in (0:ℝ)..T, ((cpath T yL yR).sub (gsPathRows X lp r' ξ hsL hsR γ)).sq t)) ≤ Real.sqrt Cp / Kg ∧
        Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * (∑ j, ((cpath T yL yR).w j T - γ T j) ^ 2)) ≤ Real.sqrt Ce / Kg := by
  let G0 := speedBudget T s A lp r' ξ hsL dhL hsR dhR
  have hp' : (0:ℝ) < Fintype.card κ := Nat.cast_pos.mpr hp
  have hg : ‖GsRows X lp r' ξ hsL hsR 0 0‖ ^ 2 ≤ G0 * Fintype.card κ := initial_speed_rows (r' := r') H hlp ξ hs hX cL cR mL mR eL eR hT hp hα hnp
  have hg0 : 0 ≤ G0 := le_of_mul_le_mul_right (by rw [zero_mul]; exact (sq_nonneg _).trans hg) hp'
  have hL0 : 0 ≤ (∑ i, ∫ t in (0:ℝ)..T, dhL i t ^ 2) / (Fintype.card κ : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _) hp'.le
  have hR0 : 0 ≤ (∑ i, ∫ t in (0:ℝ)..T, dhR i t ^ 2) / (Fintype.card κ : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _) hp'.le
  have result := galerkin_rate_H1_norm_existsRows (G0 := G0) (Kg := Kg) H hlp ξ hs hX hμ hL hψ hr hr1 cL cR mL mR eL eR
    hT hK hp hα hnp hg0 hL0 hR0 hg (div_mul_cancel₀ _ hp'.ne').symm.le
    (div_mul_cancel₀ _ hp'.ne').symm.le hR hcL hcR

  exact result

end GaussianComparison.BENRow
