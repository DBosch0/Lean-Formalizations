import GaussianComparison.Cascade.IsingAligned

/-! A negative minimum of the call-price difference would give matched
quantiles with reversed conditional means. -/
open MeasureTheory Real Filter Set Topology
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {c : ℝ} {P Q : Density c}

lemma Density.low (P : Density c) {k : ℝ} (hk : k ≤ -1) :
    P.price k = (∫ s, P.m s * P.p s) - k := by
  have E (s) : call k (P.m s) * P.p s = P.m s * P.p s - k * P.p s := by
    have B : P.m s ∈ interior := by rw [← P.range_m]; exact mem_range_self _
    rw [call,max_eq_left (sub_nonneg.mpr (hk.trans B.1.le)),sub_mul]
  unfold Density.price
  simp_rw [E]
  rw [integral_sub P.mean_int (P.mass.const_mul k),integral_const_mul,P.prob,mul_one]

lemma Density.high (P : Density c) {k : ℝ} (hk : 1 ≤ k) : P.price k = 0 := by
  have E (s) : call k (P.m s) = 0 := by
    have B : P.m s ∈ interior := by rw [← P.range_m]; exact mem_range_self _
    exact max_eq_right (sub_nonpos.mpr (B.2.le.trans hk))
  simp [Density.price,E]

theorem Spread.prices (h : Spread P Q) (hc : 0 ≤ c)
    (he : (∫ s, P.m s*P.p s) = ∫ s, Q.m s*Q.p s) (t : ℝ) :
    Q.price t ≤ P.price t := by
  rcases le_or_gt t (-1) with l|l
  · rw [P.low l,Q.low l,he]
  rcases le_or_gt 1 t with u|u
  · rw [P.high u,Q.high u]
  obtain ⟨k,hk,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨t,l.le,u.le⟩)
    (P.cont_price.sub Q.cont_price).continuousOn
  suffices 0 ≤ (P.price-Q.price) k from sub_nonneg.mp (this.trans (hm (show t ∈ Icc (-1) 1 from ⟨l.le,u.le⟩)))
  simp only [Pi.sub_apply]
  rcases hk.1.eq_or_lt with e|a
  · rw [P.low e.ge,Q.low e.ge,he,sub_self]
  rcases hk.2.eq_or_lt with e|b
  · rw [P.high e.ge,Q.high e.ge,sub_self]
  have K : k ∈ interior := ⟨a,b⟩
  obtain ⟨x,hx⟩ : k ∈ range P.m := by rwa [P.range_m]
  obtain ⟨y,hy⟩ : k ∈ range Q.m := by rwa [Q.range_m]
  have H := (hm.isLocalMin (Icc_mem_nhds a b)).hasDerivAt_eq_zero
    ((P.price_deriv hx).sub (Q.price_deriv hy))
  have ht : Ising.tail P.p x = Ising.tail Q.p y := by linarith only [H]
  have hw := h.matched hc he (hx.trans hy.symm) ht
  rw [P.price_tail hx,Q.price_tail hy,ht]
  linarith only [hw]

end GaussianComparison.Cascade.Ising
