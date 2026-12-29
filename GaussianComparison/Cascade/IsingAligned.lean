import GaussianComparison.Cascade.IsingTail

/-! Compare the two distributions on one side of matched thresholds.
The shift decides which side has a monotone likelihood ratio. -/
open MeasureTheory Real Filter Set
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {c : ℝ} {P Q : Density c}

lemma Spread.spacing (h : Spread P Q) {x y t w : ℝ} (a : P.m x = Q.m y)
    (b : P.m t = Q.m w) (ht : x < t) : t+(y-x) ≤ w := by
  by_contra! hbad
  obtain ⟨e,he,hf⟩ := exists_between (show w-t < y-x by linarith)
  exact ht.asymm (h x t e ((Q.strict (show x+e < y by linarith)).trans_eq a.symm)
    (b.trans_lt (Q.strict (by linarith))))

private lemma compare {S : Set ℝ} (hS : MeasurableSet S) {p q f g : ℝ → ℝ}
    (ip : Integrable p) (iq : Integrable q) (ifp : Integrable fun t => f t*p t)
    (igq : Integrable fun t => g t*q t) (hp : ∀ t, 0 < p t)
    (hb : ∀ t, g t ∈ interior) (he : ∫ t in S, p t = ∫ t in S, q t)
    (hfg : ∀ t ∈ S, g t ≤ f t)
    (h : ∀ t ∈ S, ∀ s ∈ S, p t < q t → q s < p s → g t ≤ g s) :
    (∫ t in S, g t*q t) ≤ ∫ t in S, f t*p t := by
  let T := insert (-1:ℝ) {a | ∃ t ∈ S, p t < q t ∧ a = g t}
  have bd : BddAbove T := by
    refine ⟨1,fun a ha => ?_⟩
    rcases ha with rfl|⟨t,_,_,rfl⟩
    · norm_num
    exact (hb t).2.le
  let k := sSup T
  have H (s) (hs : s ∈ S) : (g s-k)*(p s-q s) ≥ 0 := by
    rcases lt_trichotomy (p s) (q s) with l|l|l
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (le_csSup bd (mem_insert_of_mem _ ⟨s,hs,l,rfl⟩))) (sub_nonpos.mpr l.le)
    · simp [l]
    refine mul_nonneg (sub_nonneg.mpr (csSup_le ⟨-1,mem_insert _ _⟩ ?_)) (sub_nonneg.mpr l.le)
    rintro a (rfl|⟨t,ht,ht',rfl⟩)
    · exact (hb s).1.le
    exact h t ht s hs ht' l
  have B := integral_mono_ae (igq.integrableOn.sub ((iq.const_mul k).integrableOn (s := S)))
    (ifp.integrableOn.sub (ip.const_mul k).integrableOn) (by
      filter_upwards [ae_restrict_mem hS] with s hs
      simp only [Pi.sub_apply]
      linarith only [H s hs,mul_le_mul_of_nonneg_right (hfg s hs) (hp s).le])
  simp only [Pi.sub_apply] at B
  rw [integral_sub igq.integrableOn (iq.const_mul k).integrableOn,
    integral_sub ifp.integrableOn (ip.const_mul k).integrableOn,integral_const_mul,
    integral_const_mul,he,sub_le_sub_iff_right] at B
  exact B

private lemma translate (g : ℝ → ℝ) (x y : ℝ) :
    (∫ t in Ioi x, g (t+(y-x))) = tail g y := by
  unfold tail
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi y).indicator g) (y-x)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [indicator,mem_Ioi]; split_ifs <;> first | rfl | linarith

private lemma lower (g : ℝ → ℝ) (hg : Integrable g) (x y : ℝ) :
    (∫ t in Iic x, g (t+(y-x))) = (∫ t, g t) - tail g y := by
  have H := hg.comp_add_right (y-x)
  have e := intervalIntegral.integral_Iic_add_Ioi (b := x) H.integrableOn H.integrableOn
  rw [translate g x y,integral_add_right_eq_self (μ := volume)] at e
  exact eq_sub_of_add_eq e

theorem Spread.matched (h : Spread P Q) (hc : 0 ≤ c)
    (he : (∫ s, P.m s*P.p s) = ∫ s, Q.m s*Q.p s)
    {x y : ℝ} (hm : P.m x = Q.m y) (ht : tail P.p x = tail Q.p y) :
    tail (fun s => Q.m s*Q.p s) y ≤ tail (fun s => P.m s*P.p s) x := by
  let d := y-x
  let f := fun t => log (P.p t) - log (Q.p (t+d))
  have D (t) : HasDerivAt f (c*(P.m t-Q.m (t+d))+d) t := by
    have H := ((P.score t).log (P.pos t).ne').sub
      (((Q.score (t+d)).log (Q.pos _).ne').comp t ((hasDerivAt_id' t).add_const d))
    rw [mul_div_cancel_right₀ _ (P.pos t).ne',mul_div_cancel_right₀ _ (Q.pos _).ne'] at H
    convert H using 1 <;> first | rfl | ring
  have C : Continuous f := continuous_iff_continuousAt.mpr fun t => (D t).continuousAt
  have B : Differentiable ℝ f := fun t => (D t).differentiableAt
  have E (t) : f t < 0 ↔ P.p t < Q.p (t+d) := by
    unfold f; rw [sub_neg,log_lt_log_iff (P.pos t) (Q.pos _)]
  have F (t) : 0 < f t ↔ Q.p (t+d) < P.p t := by
    unfold f; rw [sub_pos,log_lt_log_iff (Q.pos _) (P.pos _)]
  have A (s) : P.m s ∈ interior := by rw [← P.range_m]; exact mem_range_self _
  have G (s) : Q.m s ∈ interior := by rw [← Q.range_m]; exact mem_range_self _
  have W (s) : ∃ t, P.m s = Q.m t := by
    obtain ⟨t,ht'⟩ : P.m s ∈ range Q.m := by rw [Q.range_m]; exact A _
    exact ⟨t,ht'.symm⟩
  rcases le_total 0 d with hd|hd
  · have R (s) (hs : x < s) : Q.m (s+d) ≤ P.m s := by
      obtain ⟨t,e⟩ := W s
      exact (Q.strict.monotone (h.spacing hm e hs)).trans_eq e.symm
    have M : MonotoneOn f (Ioi x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi _) C.continuousOn B.differentiableOn fun t ht' => ?_
      rw [(D t).deriv]
      exact add_nonneg (mul_nonneg hc (sub_nonneg.mpr (R t (interior_subset ht')))) hd
    rw [← translate _ x y]
    refine compare measurableSet_Ioi P.mass (Q.mass.comp_add_right d) P.mean_int
      (Q.mean_int.comp_add_right d) P.pos (fun t => G _) ?_ R ?_
    · exact ht.trans (translate Q.p x y).symm
    intro t ht' s hs l m
    have a := ((E t).mpr l).trans ((F s).mpr m)
    have ts : t ≤ s := le_of_not_gt fun e => a.not_ge (M hs ht' e.le)
    exact Q.strict.monotone (add_le_add_left ts d)
  have L (s) (hs : s ≤ x) : P.m s ≤ Q.m (s+d) := by
    rcases hs.eq_or_lt with rfl|l
    · simp [d,hm]
    obtain ⟨t,e⟩ := W s
    have a := h.spacing e hm l
    exact e.trans_le (Q.strict.monotone (by unfold d; linarith))
  have M : AntitoneOn f (Iic x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic _) C.continuousOn B.differentiableOn fun t ht' => ?_
    rw [(D t).deriv]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (L t (interior_subset ht')))) hd
  have T (g : ℝ → ℝ) (hg : Integrable g) :
      (∫ t in Iic x, g t) = (∫ t, g t) - tail g x :=
    eq_sub_of_add_eq (intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn)
  have U : (∫ t in Iic x, Q.p (t+d)) = ∫ t in Iic x, P.p t := by
    rw [lower Q.p Q.mass x y,T _ P.mass,Q.prob,P.prob,ht]
  have V := compare measurableSet_Iic (Q.mass.comp_add_right d) P.mass
    (Q.mean_int.comp_add_right d) P.mean_int (fun t => Q.pos _) A U L (by
      intro t ht' s hs l m
      have a := ((E s).mpr m).trans ((F t).mpr l)
      exact P.strict.monotone (le_of_not_gt fun e => a.not_ge (M hs ht' e.le)))
  rw [T _ P.mean_int,lower _ Q.mean_int x y,he] at V
  linarith only [V]

end GaussianComparison.Cascade.Ising
