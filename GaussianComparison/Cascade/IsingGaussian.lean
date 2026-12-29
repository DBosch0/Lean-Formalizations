import GaussianComparison.Cascade.IsingKernel
import GaussianComparison.Limit.CubeSMPhi

/-! Convexity in the conditional mean is preserved by a scalar Gaussian
transition with an arbitrary common positive tilt. -/
open MeasureTheory Real
noncomputable section
namespace GaussianComparison.Cascade.Ising

abbrev Mark := Fin 1 → ℝ
abbrev normal : Measure Mark := gaussV 1

private lemma exp_conv (a : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => exp (a*x)) := by
  refine ⟨convex_univ,fun x _ y _ s t hs ht he => ?_⟩
  have h := convexOn_exp.2 (Set.mem_univ (a*x)) (Set.mem_univ (a*y)) hs ht he
  simp only [smul_eq_mul] at h ⊢
  exact le_trans (le_of_eq (congrArg exp (by ring))) h

private lemma exp_turn {a b c d x y z : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 < c) (hd : 0 < d)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    0 ≤ area (exp (a*x)*c, exp (b*x)*d) (exp (a*y)*c, exp (b*y)*d) (exp (a*z)*c, exp (b*z)*d) := by
  rcases hxy.eq_or_lt with rfl|e
  · simp [area]
  rcases hyz.eq_or_lt with rfl|f
  · simp [area]
  have h1 := (exp_conv a).slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) e f
  have h2 := (exp_conv b).slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) e f
  have nn : 0 ≤ (exp (a*y)-exp (a*x))/(y-x) :=
    div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))) (by linarith)
  have np : (exp (b*y)-exp (b*x))/(y-x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (exp_le_exp.mpr (by nlinarith))) (by linarith)
  have hh := (mul_le_mul_of_nonpos_left h1 np).trans (mul_le_mul_of_nonneg_right h2 nn)
  have hx := sub_pos.mpr e
  have hz := sub_pos.mpr f
  field_simp at hh
  rw [mul_comm y a,mul_comm x a] at hh
  simp only [area]
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (mul_pos hc hd).le]

def tilt (σ : ℝ) (L f : ℝ → ℝ) (x : ℝ) :=
  ∫ z : Mark, f (x+σ*z 0) ∂normal.tilted (fun z => L (x+σ*z 0))

private def normC (σ : ℝ) (L : ℝ → ℝ) (x : ℝ) :=
  exp ((x/σ)^2/2) * ∫ z : Mark, exp (L (x+σ*z 0)) ∂normal
private def dens (σ : ℝ) (L : ℝ → ℝ) (x : ℝ) (z : Mark) :=
  exp ((x/σ)*z 0) * exp (L (σ*z 0)) / normC σ L x

variable {σ : ℝ} {L : ℝ → ℝ}
private lemma density_formula (hs : 0 < σ) (L f : ℝ → ℝ) (x : ℝ) :
    ∫ z, dens σ L x z * f (σ*z 0) ∂normal = tilt σ L f x := by
  have he := Limit.CubeSM.gauss_shift (fun _ : Fin 1 => x/σ)
    (fun z => exp (L (σ*z 0)) * f (σ*z 0))
  simp only [dotProduct,Fintype.sum_unique,Fin.default_eq_zero,Pi.add_apply,
    show ∀ z : ℝ, σ * (z+x/σ) = x+σ*z from fun z => by field_simp; ring] at he
  unfold tilt dens normC
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,MeasureTheory.integral_div,mul_assoc]
  simp only [div_mul_eq_mul_div] at he
  rw [he,mul_div_mul_left _ _ (exp_pos _).ne']

private lemma density_average (hs : 0 < σ)
    (hL : ∀ x, Integrable (fun z : Mark => exp (L (x+σ*z 0))) normal)
    {g : ℝ → Point} {B : ℝ} (hm : Measurable g)
    (hb : ∀ x, |(g x).1| ≤ B ∧ |(g x).2| ≤ B) (x : ℝ) :
    Average normal (fun z => g (σ*z 0)) (dens σ L x)
      (tilt σ L (fun t => (g t).1) x,tilt σ L (fun t => (g t).2) x) := by
  have hc : 0 < normC σ L x := mul_pos (exp_pos _) (integral_exp_pos (hL x))
  have h1 := density_formula hs L (fun _ => 1) x
  have hprob := isProbabilityMeasure_tilted (hL x)
  simp only [mul_one,tilt, integral_const,probReal_univ,one_smul] at h1
  have hi : Integrable (dens σ L x) normal := by
    by_contra hn
    rw [integral_undef hn] at h1
    exact zero_ne_one h1
  refine ⟨fun z => div_pos (mul_pos (exp_pos _) (exp_pos _)) hc,hi,h1,?_,
    density_formula hs L (fun t => (g t).1) x,?_,density_formula hs L (fun t => (g t).2) x⟩
  · simp_rw [mul_comm (dens _ _ _ _)]
    exact hi.bdd_mul (hm.fst.comp (measurable_const.mul (measurable_pi_apply 0))).aestronglyMeasurable (ae_of_all _ fun z => (hb _).1)
  · simp_rw [mul_comm (dens _ _ _ _)]
    exact hi.bdd_mul (hm.snd.comp (measurable_const.mul (measurable_pi_apply 0))).aestronglyMeasurable (ae_of_all _ fun z => (hb _).2)

private lemma ratio (σ : ℝ) (L : ℝ → ℝ) (x y : ℝ) (z : Mark) :
    dens σ L x z / dens σ L y z =
      exp ((x/σ-y/σ)*z 0) * (normC σ L y / normC σ L x) := by
  rw [sub_mul,exp_sub,dens,dens]
  rw [div_div_div_comm,mul_div_mul_right _ _ (exp_pos _).ne',div_eq_mul_inv _ (normC _ _ _ / _), inv_div]

theorem Shape.gaussian {g : ℝ → Point} (h : Shape g) (hs : 0 ≤ σ)
    (hL : ∀ x, Integrable (fun z : Mark => exp (L (x+σ*z 0))) normal)
    {B : ℝ} (hm : Measurable g) (hb : ∀ x, |(g x).1| ≤ B ∧ |(g x).2| ≤ B) :
    Shape fun x => (tilt σ L (fun t => (g t).1) x,tilt σ L (fun t => (g t).2) x) := by
  rcases hs.eq_or_lt with e|e
  · have eq (f : ℝ → ℝ) (x) : tilt σ L f x = f x := by
      have := isProbabilityMeasure_tilted (hL x)
      unfold tilt
      simp only [← e,zero_mul,add_zero] at *
      simp
    simp only [eq]; exact h
  have hc (x) : 0 < normC σ L x := mul_pos (exp_pos _) (integral_exp_pos (hL x))
  have hh := density_average e hL hm hb
  constructor
  · intro x y he
    refine Average.inc (Z := fun z => z 0) (hh x) (hh y)
      (fun z w l => h.inc _ _ (mul_le_mul_of_nonneg_left l hs)) ?_
    intro z w l
    rw [ratio,ratio]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left l
      (sub_nonneg.mpr (div_le_div_of_nonneg_right he hs)))) (div_pos (hc _) (hc _)).le
  intro x y z hxy hyz
  refine Average.turn (Z := fun z => z 0) (hh x) (hh y) (hh z)
    (fun _ _ _ a b => h.turn _ _ _ (mul_le_mul_of_nonneg_left a hs) (mul_le_mul_of_nonneg_left b hs)) ?_
  intro u v w l k
  simp only [ratio]
  exact exp_turn (sub_nonneg.mpr (div_le_div_of_nonneg_right hyz hs))
    (sub_nonpos.mpr (div_le_div_of_nonneg_right hxy hs)) (div_pos (hc _) (hc _)) (div_pos (hc _) (hc _)) l k

end GaussianComparison.Cascade.Ising
