import GaussianComparison.Quant.ClipMoments
import GaussianComparison.Quant.ScalarClip
import GaussianComparison.Quant.VarianceDrift

namespace GaussianComparison.Quant.ClipDrift
open MeasureTheory ProbabilityTheory Real Matrix GaussianComparison.Gauss
open GaussianComparison.Cascade GaussianComparison.Limit ClipMoments
open scoped NNReal
noncomputable section

def rotate (t s : ℝ) (x : ℝ × ℝ) :=
  ((x.1-t*x.2)/s,(t*x.1+x.2)/s)

theorem rotation {t s : ℝ} (hs : s^2 = 1+t^2) :
    MeasurePreserving (rotate t s) law law := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1/s,-t/s;t/s,1/s]
  have hp : s ≠ 0 := by intro h; rw [h] at hs; nlinarith
  have ht : A*Aᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp <;> nlinarith
  have h : MeasurePreserving MeasurableEquiv.finTwoArrow (gaussPi 2) law :=
    measurePreserving_finTwoArrow _
  have he : rotate t s = MeasurableEquiv.finTwoArrow ∘ (fun x => A *ᵥ x) ∘
      MeasurableEquiv.finTwoArrow.symm := by
    ext x
    · change (x.1-t*x.2)/s = (A *ᵥ MeasurableEquiv.finTwoArrow.symm x) 0
      simp [mulVec,dotProduct,Fin.sum_univ_two,A]; ring
    · change (t*x.1+x.2)/s = (A *ᵥ MeasurableEquiv.finTwoArrow.symm x) 1
      simp [mulVec,dotProduct,Fin.sum_univ_two,A]; ring
  rw [he]
  exact h.comp ((measurePreserving_lin A ht).comp h.symm)

def residual (rd : ℝ → ℝ) (a y : ℝ) := (rd y - y/a)^2 + (a-1)/a

theorem normal (u v : ℝ) :
    (∫ x, (u + v*x)^2 ∂gaussianReal 0 1) = u^2 + v^2 := by
  have hm : MemLp id 2 (gaussianReal 0 1) := by simpa using
    (memLp_id_gaussianReal (μ:=0) (v:=1) 2)
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := hm.integrable (by norm_num)
  have h2 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := hm.integrable_sq
  have hv := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] at hv
  have hi : Integrable (fun x : ℝ => u^2 + (2*u*v)*x) (gaussianReal 0 1) :=
    (integrable_const _).add (h1.const_mul _)
  simp_rw [show ∀ x : ℝ, (u+v*x)^2 = u^2 + (2*u*v)*x + v^2*x^2 from fun x => by ring]
  rw [integral_add hi (h2.const_mul _),integral_add (integrable_const _) (h1.const_mul _),
    integral_const_mul,integral_const_mul,hv]
  simp

theorem reduce {v : ℝ≥0} {rd : ℝ → ℝ} (hr : Measurable rd) {B : ℝ}
    (hb : ∀ y, |rd y| ≤ B) (test : Bool) :
    (∫ x, loss rd v (if test then 0 else √(v:ℝ)) 1 x ∂law) =
    ∫ y, (if test then residual rd (1+v) y else (rd y-y)^2) ∂gaussianReal 0 (1+v) := by
  let t := √(v:ℝ)
  let s := √(1+(v:ℝ))
  have ht : t^2 = v := sq_sqrt v.coe_nonneg
  have hs : s^2 = 1+(v:ℝ) := sq_sqrt (by positivity)
  have hp : 0 < s := by unfold s; positivity
  have hrot := rotation (t:=t) (s:=s) (by rw [hs,ht])
  let f := loss rd v (if test then 0 else t) 1
  have hf : Measurable f := by unfold f loss; fun_prop
  have hi : Integrable f law := (moments hr hb (le_refl _) (le_refl _) v).1
  have hm : (gaussianReal 0 1).map (fun x => s*x) = gaussianReal 0 (1+v) := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    simpa using hs
  change (∫ x, f x ∂law) = _
  conv_lhs => rw [← hrot.map_eq,integral_map hrot.measurable.aemeasurable hf.aestronglyMeasurable]
  have hj : Integrable (fun x => f (rotate t s x)) law := (hrot.integrable_comp hf.aestronglyMeasurable).mpr hi
  unfold law at hj ⊢
  rw [← hm, integral_map (by fun_prop) (by cases test <;> simp [residual] <;> fun_prop), integral_prod _ hj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hxy (z : ℝ) : (x-t*z)/s + t*((t*x+z)/s) = s*x := by
    field_simp
    linear_combination x * ht - x * hs
  unfold f loss rotate
  change (∫ z, 1*(rd ((x-t*z)/s+t*((t*x+z)/s))-(x-t*z)/s-
    (if test then 0 else t)*((t*x+z)/s))^2 ∂gaussianReal 0 1) = _
  simp only [hxy,one_mul]
  cases test
  · simp [← sub_add_eq_sub_sub,hxy]
  · simp only [ite_eq_left,zero_mul,sub_zero,residual]
    simp_rw [show ∀ z : ℝ, rd (s*x)-(x-t*z)/s = (rd (s*x)-x/s)+t/s*z from fun z => by ring]
    rw [normal,div_pow,← hs,show s*x/s^2 = x/s by field_simp,ht,hs]
    ring
open VarianceDrift

def mean (rd : ℝ → ℝ) (test : Bool) (v : ℝ) :=
  ∫ x, loss rd v (if test then 0 else √v) 1 x ∂law

theorem formula (v : ℝ≥0) {rd : ℝ → ℝ} (hr : Measurable rd) {B : ℝ}
    (hb : ∀ y, |rd y| ≤ B) (test : Bool) :
    let a := 1+v
    mean rd test v = (if test then 1 else (a:ℝ)) +
      (∫ y, (rd y)^2 ∂gaussianReal 0 a) -
      (if test then 2/(a:ℝ) else 2)*(∫ y, y*rd y ∂gaussianReal 0 a) := by
  intro a
  have hp : 0 < (a:ℝ) := by unfold a; positivity
  have hq (y) : (rd y)^2 ≤ B^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
  have hi : Integrable (fun y => (rd y)^2) (gaussianReal 0 a) :=
    (integrable_const (B^2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hq y)
  have hj : Integrable (fun y => y*rd y) (gaussianReal 0 a) := by
    refine (control (C:=B^2+1) (by fun_prop) (fun y => ?_) a).1
    rw [abs_le]
    constructor <;> nlinarith [hq y,sq_nonneg (y-rd y),sq_nonneg (y+rd y),sq_nonneg (B*y)]
  have hm : MemLp id 2 (gaussianReal 0 a) := by simpa using
    (memLp_id_gaussianReal (μ:=0) (v:=a) 2)
  have h2 : Integrable (fun y => y^2) (gaussianReal 0 a) := hm.integrable_sq
  have hv := variance_fun_id_gaussianReal (μ:=0) (v:=a)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal,sub_zero] at hv
  let c := if test then 2/(a:ℝ) else 2
  let d := if test then 1/(a:ℝ)^2 else 1
  let e := if test then ((a:ℝ)-1)/a else 0
  have he (y : ℝ) : (if test then residual rd (1+v) y else (rd y-y)^2) =
      (rd y)^2 - c*(y*rd y) + d*y^2 + e := by
    rw [show 1+(v:ℝ) = a by simp [a]]
    cases test <;> simp [residual,c,d,e] <;> ring
  unfold mean
  rw [reduce hr hb test]
  simp_rw [he]
  have h3 : Integrable (fun y => (rd y)^2 - c*(y*rd y)) (gaussianReal 0 a) :=
    hi.sub (hj.const_mul _)
  have h4 : Integrable (fun y => (rd y)^2 - c*(y*rd y) + d*y^2) (gaussianReal 0 a) :=
    h3.add (h2.const_mul _)
  change (∫ y, (rd y)^2 - c*(y*rd y) + d*y^2 + e ∂gaussianReal 0 a) = _
  rw [integral_add h4 (integrable_const _),integral_add h3 (h2.const_mul _),
    integral_sub hi (hj.const_mul _),integral_const_mul,integral_const_mul,hv,
    integral_const,probReal_univ,one_smul]
  cases test <;> simp [c,d,e] <;> field_simp <;> ring
private theorem ratio {x y a b C : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ C)
    (hx : |x| ≤ C*(1+a)) (hy : |y-x| ≤ 5*C*|b-a|) :
    |2/b*y-2/a*x| ≤ 14*C*|b-a| := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have h1 : |x/a| ≤ 2*C := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith
  rw [show 2/b*y-2/a*x = (2/b)*((y-x)-(b-a)*(x/a)) by field_simp; ring,
    abs_mul,abs_of_pos (by positivity : 0 < 2/b)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 2/b))
  rw [abs_mul]
  have h2 : 2/b ≤ 2 := by rw [div_le_iff₀ hq]; linarith
  refine (mul_le_mul h2 (add_le_add hy (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
    (by positivity) (by norm_num)).trans_eq ?_
  ring

theorem regular {rd : ℝ → ℝ} (hr : Measurable rd) {B : ℝ}
    (hb : ∀ y, |rd y| ≤ B) (test : Bool) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |mean rd test w - mean rd test v| ≤ 20*(B^2+1)*|w-v| := by
  let a : ℝ≥0 := 1+⟨v,hv⟩
  let b : ℝ≥0 := 1+⟨w,hw⟩
  have ha : 1 ≤ a := le_add_of_nonneg_right bot_le
  have hb' : 1 ≤ b := le_add_of_nonneg_right bot_le
  let C := B^2+1
  have hc : 0 ≤ C := by unfold C; positivity
  have hq (y) : (rd y)^2 ≤ B^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
  have h1 (y : ℝ) : |(rd y)^2| ≤ C*(1+y^2) := by
    rw [abs_of_nonneg (sq_nonneg _)]
    unfold C
    nlinarith [hq y,sq_nonneg (B*y)]
  have h2 (y : ℝ) : |y*rd y| ≤ C*(1+y^2) := by
    rw [abs_le]
    unfold C
    constructor <;> nlinarith [hq y,sq_nonneg (y-rd y),sq_nonneg (y+rd y),sq_nonneg (B*y)]
  have h3 := VarianceDrift.lipschitz ha hb' hc (f:=fun y => (rd y)^2) (by fun_prop) h1
  have h4 := VarianceDrift.lipschitz ha hb' hc (f:=fun y => y*rd y) (by fun_prop) h2
  have h5 := ratio (a:=a) (b:=b) (by exact_mod_cast ha) (by exact_mod_cast hb') hc
    (control (f:=fun y => y*rd y) (by fun_prop) h2 a).2 h4
  have h6 : |(b:ℝ)-a| = |w-v| := by change |(1+w)-(1+v)| = _; ring_nf
  have h7 : |(b:ℝ)-a| ≤ C*|(b:ℝ)-a| := le_mul_of_one_le_left (abs_nonneg _)
    (by unfold C; nlinarith)
  erw [← h6,formula ⟨w,hw⟩ hr hb test,formula ⟨v,hv⟩ hr hb test]
  change |((if test then 1 else (b:ℝ)) + _ - _) -
    ((if test then 1 else (a:ℝ)) + _ - _)| ≤ 20*C*|(b:ℝ)-a|
  cases test <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rw [abs_le] <;>
    constructor <;> linarith [(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,
      (abs_le.mp h4).2,(abs_le.mp h5).1,(abs_le.mp h5).2,(abs_le.mp h7).1,(abs_le.mp h7).2]
end
end GaussianComparison.Quant.ClipDrift
