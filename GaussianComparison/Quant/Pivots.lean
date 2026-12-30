import GaussianComparison.Quant.Menu

namespace GaussianComparison.Quant.Pivots
open MeasureTheory ProbabilityTheory GaussianComparison.Gauss Chi
noncomputable section

abbrev Pair (k l : ℕ) := (Fin k → ℝ) × (Fin l → ℝ)
abbrev law (k l : ℕ) := (gaussPi k).prod (gaussPi l)
def ratio {k l : ℕ} (z : Pair k l) := stat z.1 / stat z.2

theorem sum (k l : ℕ) :
    IdentDistrib (fun z : Pair k l => stat z.1 + stat z.2) stat (law k l) (gaussPi (k+l)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => ℝ)).symm
  let f := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finSumFinEquiv (m:=k) (n:=l))
  have mp : MeasurePreserving (f ∘ e) (law k l) (gaussPi (k+l)) :=
    (measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ => gaussianReal 0 1))
  have he : (fun z : Pair k l => stat z.1 + stat z.2) = stat ∘ (f ∘ e) := by
    funext z
    simp only [Function.comp_apply,stat]
    rw [← Equiv.sum_comp finSumFinEquiv (fun i => (f (e z) i)^2), Fintype.sum_sum_type]
    have aux (i : Fin k ⊕ Fin l) : f (e z) (finSumFinEquiv i) = e z i :=
      Equiv.piCongrLeft_apply_apply _ _ _ _
    simp only [aux]
    rfl
  rw [he]
  have hm : Measurable (stat (m:=k+l)) := by unfold stat; fun_prop
  exact ⟨(hm.comp mp.measurable).aemeasurable, hm.aemeasurable,
    by rw [← Measure.map_map hm mp.measurable, mp.map_eq]⟩

theorem positive {l : ℕ} (hl : 0 < l) : ∀ᵐ z ∂gaussPi l, 0 < stat z := by
  let i : Fin l := ⟨0,hl⟩
  have mp : MeasurePreserving (fun z => z i) (gaussPi l) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) i
  have hz : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (by norm_num : (1:NNReal) ≠ 0)
    simp [ae_iff]
  filter_upwards [mp.quasiMeasurePreserving.ae hz] with z hz'
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hz')
    (Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem mean_ratio (k l : ℕ) (hl : 2 < l) :
    Integrable ratio (law k l) ∧ (∫ z, ratio z ∂law k l) = k/((l:ℝ)-2) := by
  simp only [ratio,law,div_eq_mul_inv]
  exact ⟨(mean k).1.mul_prod (reciprocal l hl).1, by
    rw [integral_prod_mul stat (fun z => (stat z)⁻¹), (mean k).2, (reciprocal l hl).2, one_div]⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem per_fit {k r n h : ℕ} (hh : 1 < h) (hr : h ≤ r) (hn : k+r = n)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) {X Y : Ω → ℝ}
    (hx : IdentDistrib X stat μ (gaussPi r))
    (hy : IdentDistrib Y ratio μ (law k (r+1))) :
    μ.real {w | ¬Menu.good n r h u (X w) (1+Y w)} ≤ 6*Real.exp (-(h*u^2/8)) := by
  have mp : MeasurePreserving Prod.snd (law k (r+1)) (gaussPi (r+1)) := measurePreserving_snd
  have hm : Measurable (stat (m:=r+1)) := by unfold stat; fun_prop
  have hb : IdentDistrib (fun z : Pair k (r+1) => stat z.2) stat (law k (r+1)) (gaussPi (r+1)) :=
    ⟨(hm.comp mp.measurable).aemeasurable, hm.aemeasurable,
      by change Measure.map (stat ∘ Prod.snd) (law k (r+1)) = _; rw [← Measure.map_map hm mp.measurable, mp.map_eq]⟩
  have ha := sum k (r+1)
  rw [← Nat.add_assoc,hn] at ha
  refine Menu.fit hh hr (by omega) hu hu' hx ?_ ha hb
  have hy' := hy.comp (u := fun x => 1+x) (by fun_prop)
  refine hy'.trans (IdentDistrib.of_ae_eq hy'.aemeasurable_snd ?_)
  filter_upwards [mp.quasiMeasurePreserving.ae (positive (Nat.succ_pos r))] with z hz
  change 0 < stat z.2 at hz
  simp only [Function.comp_apply, ratio, add_div, div_self hz.ne', add_comm]

/-- Each fit can have its own pair of degrees of freedom. The data draw is shared. -/
theorem selection_bound {I : Type*} [Fintype I] {k r : I → ℕ} {n h : ℕ}
    (hh : 1 < h) (hr : ∀ i, h ≤ r i) (hn : ∀ i, k i + r i = n)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) {X Y : I → Ω → ℝ}
    (hx : ∀ i, IdentDistrib (X i) stat μ (gaussPi (r i)))
    (hy : ∀ i, IdentDistrib (Y i) ratio μ (law (k i) (r i+1)))
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hn' : h ≤ n) :
    μ.real {w | ∃ P Q : Finset I,
      (∑ i ∈ P, d i*((n-1:ℝ)/(r i-1))*(X i w/r i)) ≤
      (∑ i ∈ Q, d i*((n-1:ℝ)/(r i-1))*(X i w/r i)) ∧
      ((1+u)/(1-u))^3*((h+1:ℝ)/(h-1))*(∑ i ∈ Q, d i*(1+Y i w)) <
      ∑ i ∈ P, d i*(1+Y i w)} ≤ 6*Fintype.card I*Real.exp (-(h*u^2/8)) := by
  let bad := fun i => {w | ¬Menu.good n (r i) h u (X i w) (1+Y i w)}
  refine (measureReal_mono (μ := μ) (s₂ := ⋃ i, bad i) ?_).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => per_fit hh (hr i) (hn i) hu hu' (hx i) (hy i))).trans_eq ?_))
  · rintro w ⟨P,Q,hsel,hfail⟩
    by_contra hw
    have ok : ∀ i, Menu.good n (r i) h u (X i w) (1+Y i w) :=
      fun i => by_contradiction fun hi => hw (Set.mem_iUnion.mpr ⟨i,hi⟩)
    exact hfail.not_ge (Menu.choose (by exact_mod_cast hh) (fun i => by exact_mod_cast hr i)
      hd (by exact_mod_cast hn') hu hu' ok P Q hsel)
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

theorem calibration {I : Type*} [Fintype I] {k r : I → ℕ} {n : ℕ}
    (hr : ∀ i, 1 < r i) (hn : ∀ i, k i + r i = n) (hn' : 0 < n)
    {X Y : I → Ω → ℝ}
    (hx : ∀ i, IdentDistrib (X i) stat μ (gaussPi (r i)))
    (hy : ∀ i, IdentDistrib (Y i) ratio μ (law (k i) (r i+1)))
    (d : I → ℝ) (scale : ℝ) :
    (∫ w, scale * ∑ i, (d i + d i * Y i w) ∂μ) =
      scale * ∑ i, d i * (n-1) / (n-k i-1) ∧
    (∫ w, scale * ∑ i, (n / (n-k i) * ((n-1) / (n-k i-1))) * (d i / n * X i w) ∂μ) =
      scale * ∑ i, d i * (n-1) / (n-k i-1) := by
  have he (i : I) : (n:ℝ) = k i + (r i:ℝ) := by exact_mod_cast (hn i).symm
  have hl (i : I) : 2 < r i + 1 := Nat.succ_lt_succ (hr i)
  refine finite_calibration n scale d (fun i => k i) (fun i w => d i * Y i w)
    (fun i w => d i / n * X i w) (fun i => ?_) (by positivity) ?_ ?_ ?_ ?_
  · exact_mod_cast (show k i + 1 < n by rw [← hn i]; exact Nat.add_lt_add_left (hr i) _)
  · exact fun i => ((hy i).integrable_iff.mpr (mean_ratio _ _ (hl i)).1).const_mul _
  · exact fun i => ((hx i).integrable_iff.mpr (mean _).1).const_mul _
  · intro i
    rw [integral_const_mul, (hy i).integral_eq, (mean_ratio _ _ (hl i)).2,
      Nat.cast_add, Nat.cast_one, he, ← mul_div_assoc]
    congr 1
    ring
  · intro i
    rw [integral_const_mul, (hx i).integral_eq, (mean _).2, he]
    ring

end
end GaussianComparison.Quant.Pivots
