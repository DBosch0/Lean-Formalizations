import GaussianComparison.Quant.VarianceDrift

/-! Control of Gaussian rounding coefficients above a positive cutoff. -/
namespace GaussianComparison.Quant.CutoffMoments
open ProbabilityTheory MeasureTheory Real VarianceDrift
open scoped NNReal
noncomputable section
variable {a b k : ℝ≥0} {C B : ℝ} {f : ℝ → ℝ}

theorem scaled (hk : 0 < k) (hm : Measurable f) (a : ℝ≥0) :
    (∫ x, f (√(k:ℝ)*x) ∂gaussianReal 0 (a/k)) = ∫ x, f x ∂gaussianReal 0 a := by
  have he : (gaussianReal 0 (a/k)).map (fun x => √(k:ℝ)*x) = gaussianReal 0 a := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_div,sq_sqrt k.coe_nonneg]
    exact mul_div_cancel₀ _ (by exact_mod_cast hk.ne')
  rw [← he,integral_map (by fun_prop) hm.aestronglyMeasurable]

theorem lipschitz (hk : 0 < k) (hk' : k ≤ 1) (ha : k ≤ a) (hb : k ≤ b)
    (hc : 0 ≤ C) (hm : Measurable f) (hf : ∀ x, |f x| ≤ C*(1+x^2)) :
    |(∫ x, f x ∂gaussianReal 0 b) - (∫ x, f x ∂gaussianReal 0 a)| ≤
      (5*C/k)*|(b:ℝ)-a| := by
  have hv (x : ℝ) : |f (√(k:ℝ)*x)| ≤ C*(1+x^2) := by
    apply (hf _).trans
    rw [mul_pow,sq_sqrt k.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by
      have h1 : (k:ℝ) ≤ 1 := hk'
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]) hc
  have h := VarianceDrift.lipschitz ((one_le_div hk).mpr ha) ((one_le_div hk).mpr hb)
    hc (f:=fun x => f (√(k:ℝ)*x)) (by fun_prop) hv
  rw [scaled hk hm,scaled hk hm,NNReal.coe_div,NNReal.coe_div,← sub_div,abs_div,
    abs_of_pos (show 0 < (k:ℝ) from hk)] at h
  exact h.trans_eq (by ring)

def A (f : ℝ → ℝ) (a : ℝ≥0) := ∫ x, f x ^ 2 ∂gaussianReal 0 a
def slope (f : ℝ → ℝ) (a : ℝ≥0) := (∫ x, x*f x ∂gaussianReal 0 a)/(a:ℝ)

theorem regular (hk : 0 < k) (hk' : k ≤ 1) (ha : k ≤ a) (hb : k ≤ b)
    (hm : Measurable f) (hf : ∀ x, |f x| ≤ B) :
    |A f b-A f a| ≤ (5*B^2/k)*|(b:ℝ)-a| ∧
    |slope f a| ≤ 2*(B^2+1)/k ∧
    |slope f b-slope f a| ≤ (7*(B^2+1)/(k:ℝ)^2)*|(b:ℝ)-a| := by
  have h1 (x) : (f x)^2 ≤ B^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  have h2 (x) : |x*f x| ≤ (B^2+1)*(1+x^2) := by
    rw [abs_le]
    constructor <;> nlinarith [h1 x,sq_nonneg (x-f x),sq_nonneg (x+f x),sq_nonneg (B*x)]
  refine ⟨lipschitz hk hk' ha hb (sq_nonneg _) (f:=fun x => f x^2) (by fun_prop)
    (fun x => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h1 x,sq_nonneg (B*x)]),?_⟩
  have hd := lipschitz hk hk' ha hb (by positivity : 0 ≤ B^2+1)
    (f:=fun x => x*f x) (by fun_prop) h2
  have hp : (0:ℝ) < k := hk
  have hq : (0:ℝ) < a := hk.trans_le ha
  have hr : (0:ℝ) < b := hk.trans_le hb
  have hx : |slope f a| ≤ 2*(B^2+1)/k := by
    unfold slope
    rw [abs_div,abs_of_pos hq,div_le_div_iff₀ hq hp]
    refine (mul_le_mul_of_nonneg_right (control (by fun_prop) h2 a).2 hp.le).trans ?_
    have ht : (1+(a:ℝ))*k ≤ 2*a := by
      have h3 : (k:ℝ) ≤ 1 := hk'
      have h4 : (k:ℝ) ≤ a := ha
      nlinarith
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ B^2+1 by positivity)]
  refine ⟨hx,?_⟩
  let g := fun u => ∫ x, x*f x ∂gaussianReal 0 u
  rw [show slope f b-slope f a = ((g b-g a)-((b:ℝ)-a)*slope f a)/b by
        unfold slope g; field_simp; ring,abs_div,abs_of_pos hr]
  refine (div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add hd
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))))) hp
    (show (k:ℝ) ≤ b from hb)).trans_eq ?_
  ring
end
end GaussianComparison.Quant.CutoffMoments
