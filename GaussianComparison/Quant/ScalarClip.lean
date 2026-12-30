import GaussianComparison.Quant.Clipped

/-! The joint scalar recursion for an arbitrary measurable rounding rule. -/
namespace GaussianComparison.Quant.ScalarClip
open MeasureTheory ProbabilityTheory Matrix GaussianComparison.Gauss GaussianComparison.Cascade
open GaussianComparison.Limit Clipped
noncomputable section
variable {d p : ℕ} {rd : ℝ → ℝ}

theorem scalar (y : Fin p → ℝ) :
    IdentDistrib (fun z => z ⬝ᵥ y) (fun t => Real.sqrt (Chi.stat y) * t)
      (gaussPi p) (gaussianReal 0 1) := by
  by_cases hz : y = 0
  · simp [hz,Chi.stat]
    exact ⟨measurable_const.aemeasurable,measurable_const.aemeasurable,by simp⟩
  have hp : 0 < Chi.stat y := by
    rw [show Chi.stat y = y ⬝ᵥ y by simp [Chi.stat,dotProduct,pow_two]]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
      (fun h => hz (dotProduct_self_eq_zero.mp h.symm))
  let a := Real.sqrt (Chi.stat y)
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  let T := Matrix.of (fun _ : Fin 1 => fun j => y j / a)
  have ht : T * Tᵀ = 1 := by
    ext i j
    have h : i = j := Subsingleton.elim _ _
    simp only [Matrix.mul_apply,T,transpose_apply,of_apply,div_pow,← Finset.sum_div,
      ← pow_two,Matrix.one_apply,ite_eq_left h,show a^2 = Chi.stat y from Real.sq_sqrt hp.le]
    exact div_self hp.ne'
  have mp := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).comp
    (measurePreserving_lin T ht)
  have he : (fun z => z ⬝ᵥ y) = (fun t => a*t) ∘
      ((fun x : Fin 1 → ℝ => x 0) ∘ fun z => T *ᵥ z) := by
    funext z
    simp only [Function.comp_apply,mulVec,T,of_apply,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [he]
  have hm : Measurable fun t : ℝ => a*t := by fun_prop
  exact ⟨(hm.comp mp.measurable).aemeasurable,hm.aemeasurable,
    by rw [← Measure.map_map hm mp.measurable,mp.map_eq]⟩

theorem push_meas (hr : Measurable rd) (A : KM (p+1)) (w : Fin (p+1) → ℝ) :
    Measurable (fun v : Out p × ℝ × ℝ => push rd A w v.1 v.2.1 v.2.2) := by
  unfold push dotProduct
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) ?_
  · cases i using Fin.lastCases <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc] <;> fun_prop
  · fun_prop

theorem run_meas (hr : Measurable rd) (A : KM p) (w : Fin p → ℝ) :
    Measurable (run rd A w) := by
  induction p with
  | zero => exact measurable_const (a:=(0,0,0))
  | succ p ih =>
    have hl : Measurable (lead (p:=p)) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      exact (measurable_pi_apply j.castSucc).comp (measurable_pi_apply i.castSucc)
    have ho := (ih (lead A) (w ∘ Fin.castSucc)).comp hl
    let o := run rd (lead A) (w ∘ Fin.castSucc) ∘ lead
    have hm : Measurable o := ho
    have hv : Measurable fun R : KM (p+1) =>
        (o R,diagEnd R ^ 2,(last R ⬝ᵥ ((lead A)ᵀ *ᵥ (o R).1)) / diagEnd R) := by
      unfold diagEnd last mulVec dotProduct
      fun_prop
    rw [show run rd A w = fun R => push rd A w (o R) (diagEnd R ^ 2) ((last R ⬝ᵥ ((lead A)ᵀ *ᵥ (o R).1)) / diagEnd R) from funext fun R => by rw [run]; rfl]
    have h := (push_meas hr A w).comp hv
    simp only [Function.comp_def] at h
    exact h

def nextStep (rd : ℝ → ℝ) (A : KM (p+1)) (w : Fin (p+1) → ℝ)
    (v : (Fin (d+p+1) → ℝ) × Out p × ℝ) :=
  push rd A w v.2.1 (Chi.stat v.1) (Real.sqrt (v.2.1.2.1 / Chi.stat v.1) * v.2.2)

theorem next_meas (hr : Measurable rd) (A : KM (p+1)) (w : Fin (p+1) → ℝ) :
    Measurable (nextStep (d:=d) rd A w) := by
  have h : Measurable (fun v : (Fin (d+p+1) → ℝ) × Out p × ℝ =>
      (v.2.1,Chi.stat v.1,Real.sqrt (v.2.1.2.1 / Chi.stat v.1) * v.2.2)) := by
    unfold Chi.stat; fun_prop
  have he := (push_meas hr A w).comp h
  simp only [Function.comp_def] at he
  exact he

def recursion (rd : ℝ → ℝ) (d : ℕ) : {p : ℕ} → KM p → (Fin p → ℝ) → Measure (Out p)
  | 0, _, _ => Measure.dirac (0,0,0)
  | p+1, A, w => ((gaussPi (d+p+1)).prod
      ((recursion rd d (lead A) (w ∘ Fin.castSucc)).prod (gaussianReal 0 1))).map
        (nextStep rd A w)

private theorem append_eq (A : KM (p+1)) (w : Fin (p+1) → ℝ)
    (R : KM p) (z : Fin p → ℝ) (v : Fin (d+p+1) → ℝ) :
    let o := run rd (lead A) (w ∘ Fin.castSucc) R
    run rd A w (Bartlett.draw (v,z,R)) = push rd A w o (Chi.stat v)
      ((z ⬝ᵥ ((lead A)ᵀ *ᵥ o.1)) / Real.sqrt (Chi.stat v)) := by
  have hl : lead (Bartlett.draw (v,z,R)) = R := by
    ext i j; simp [lead,Bartlett.draw,Bartlett.append]
  have he : last (Bartlett.draw (v,z,R)) = z := by
    funext i; simp [last,Bartlett.draw,Bartlett.append]
  have hd : diagEnd (Bartlett.draw (v,z,R)) = Real.sqrt (Chi.stat v) := by
    simp [diagEnd,Bartlett.draw,Bartlett.append]
  rw [run,hl,hd,he,Real.sq_sqrt (show 0 ≤ Chi.stat v from
    Finset.sum_nonneg fun i _ => sq_nonneg _)]

theorem one_step {A : KM (p+1)} (ha : Bartlett.triangular A) (hr : Measurable rd)
    (w : Fin (p+1) → ℝ) (R : KM p) (v : Fin (d+p+1) → ℝ) :
    IdentDistrib (fun z => run rd A w (Bartlett.draw (v,z,R)))
      (fun t => nextStep rd A w (v,run rd (lead A) (w ∘ Fin.castSucc) R,t))
      (gaussPi p) (gaussianReal 0 1) := by
  let o := run rd (lead A) (w ∘ Fin.castSucc) R
  let y := (lead A)ᵀ *ᵥ o.1
  have hm : Measurable (fun t : ℝ => (o,Chi.stat v,t/Real.sqrt (Chi.stat v))) := by fun_prop
  have h := (scalar y).comp ((push_meas hr A w).comp hm)
  have he : o.2.1 = Chi.stat y := energy rd (lead_tri ha) _ _
  have hp : 0 ≤ Chi.stat y := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [Function.comp_def] at h
  simp_rw [append_eq]
  change IdentDistrib _ (fun t => push rd A w o (Chi.stat v)
    (Real.sqrt (o.2.1 / Chi.stat v) * t)) _ _
  rw [he,Real.sqrt_div hp]
  simp_rw [div_mul_eq_mul_div]
  exact h

theorem joint {A : KM p} (ha : Bartlett.triangular A) (hr : Measurable rd)
    (w : Fin p → ℝ) (d : ℕ) :
    (Bartlett.law d p).map (run rd A w) = recursion rd d A w := by
  induction p with
  | zero =>
    simp [Bartlett.law,recursion,run]
  | succ p ih =>
    have eq := ih (lead_tri ha) (w ∘ Fin.castSucc)
    have hm := run_meas hr (lead A) (w ∘ Fin.castSucc)
    have hn := next_meas (d:=d) hr A w
    have hx := (run_meas hr A w).comp (Bartlett.draw_meas (n:=d+p) (p:=p))
    rw [Bartlett.law,recursion,Measure.map_map (run_meas hr A w) Bartlett.draw_meas,← eq]
    ext S hs
    rw [Measure.map_apply hx hs,Measure.map_apply hn hs,Measure.prod_apply (hx hs),
      Measure.prod_apply (hn hs)]
    apply lintegral_congr_ae
    refine ae_of_all _ fun v => ?_
    have hl := measurable_prodMk_left (x:=v) (hx hs)
    have ht := measurable_prodMk_left (x:=v) (hn hs)
    dsimp only
    rw [Measure.prod_apply_symm hl,Measure.prod_apply ht,
      lintegral_map (measurable_measure_prodMk_left ht) hm]
    exact lintegral_congr_ae (ae_of_all _ fun R => (one_step ha hr w R v).measure_mem_eq hs)

end
end GaussianComparison.Quant.ScalarClip
