import GaussianComparison.Attention.ShortcutAxisLaw
import GaussianComparison.Attention.ShortcutReturnMeans

/-! Paper VII, Theorem 6.3. Identification of the raw moments with powers of D. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
open scoped NNReal
noncomputable section

def blockIter (z : FieldPair) (k : ℕ) (x : FieldPair) := (blockMul z)^[k] x

def blockTrace (z : FieldPair) (k : ℕ) :=
  (blockIter z k (1,0)).1 + (blockIter z k (0,1)).2

theorem probe_iter {Ω : Type} (q x : Ω → FieldPair) (k : ℕ) (w : Ω) :
    probePower q x k w = blockIter (q w) k (x w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [probePower,probe,ih,blockIter,blockIter,Function.iterate_succ_apply']

theorem iter_columns (z x : FieldPair) (k : ℕ) :
    blockIter z k x = x.1 • blockIter z k (1,0) + x.2 • blockIter z k (0,1) := by
  induction k with
  | zero => simp [blockIter]
  | succ k ih =>
    have he (u : FieldPair) : blockIter z (k+1) u = blockMul z (blockIter z k u) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,he,he,ih]
    ext <;> simp [blockMul] <;> ring

theorem iter_trace (z : FieldPair) (k : ℕ) :
    (∫ x, pairDot (blockIter z k x) x ∂zLaw) = blockTrace z k / 4 := by
  let a := blockIter z k (1,0)
  let b := blockIter z k (0,1)
  have he (x : FieldPair) : pairDot (blockIter z k x) x =
      a.1*x.1^2 + b.2*x.2^2 + (a.2+b.1)*(x.1*x.2) := by
    rw [iter_columns]
    simp [pairDot,a,b]
    ring
  have hi : Integrable (fun x : ℝ => x) teacherLaw := by
    simpa only [pow_one] using gaussian_powers 0 (1/4) 1
  have h1 := ((gaussian_powers 0 (1/4) 2).comp_fst teacherLaw).const_mul a.1
  have h2 := ((gaussian_powers 0 (1/4) 2).comp_snd teacherLaw).const_mul b.2
  have h3 := (hi.mul_prod hi).const_mul (a.2+b.1)
  simp_rw [he]
  erw [integral_add (h1.add h2) h3,integral_add h1 h2, integral_const_mul,integral_const_mul,
    integral_const_mul, integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun x : ℝ => x^2),
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
  simp [teacherLaw,(gaussian_moments 0 _).1,integral_id_gaussianReal,blockTrace,a,b]
  ring

theorem rawU_trace (k : ℕ) : rawU k = (∫ z, blockTrace z k ∂zLaw) / 4 := by
  have hi := ((fresh_mom zLaw).power (q := Prod.fst) continuous_fst k).dot (fresh_mom zLaw)
  unfold rawU blockMoment starDot
  erw [integral_prod _ hi,← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [probe_iter]; exact iter_trace z k

theorem rawU_one : rawU 1 = tau teacherLaw/4 := noise_form_mean

theorem rawC_one : rawC 1 = beta teacherLaw := by
  refine Eq.trans ?_ paired_moments.2
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [probePower,probe,id_eq,pairDot,blockMul,pairedScore,teacherScore,teacherLogit,
      Prod.fst_swap,Prod.snd_swap]
    ring

theorem rawG_one : rawG 1 = 2*tau teacherLaw := by
  have he (z : FieldPair) : pairDot (probePower id contrast 1 z) (contrast z) =
      2*blockTrace z 1 := by
    simp [contrast,pairDot,probePower,probe,blockTrace,blockIter,blockMul]
    ring
  unfold rawG blockMoment starDot
  simp_rw [he,integral_const_mul]
  linarith [rawU_trace 1,rawU_one]


def blockSum (z : FieldPair) := (teacherField z + teacherField z.swap)/2
def blockDiff (z : FieldPair) := (teacherField z - teacherField z.swap)/4

theorem blockSum_pos (z : FieldPair) : 0 < blockSum z := by
  have h := sigmoid_le (show -teacherLogit z ≤ teacherLogit z.swap by
    simp only [teacherLogit,Prod.fst_swap,Prod.snd_swap]
    nlinarith [sq_nonneg (z.1-z.2)])
  rw [sigmoid_neg] at h
  unfold blockSum teacherField deviationAt
  linarith

theorem blockDiff_sign (z : FieldPair) : 0 ≤ blockDiff z * ((z.1+z.2)*(z.1-z.2)) := by
  rw [show (z.1+z.2)*(z.1-z.2) = teacherLogit z - teacherLogit z.swap by
    simp only [teacherLogit,Prod.fst_swap,Prod.snd_swap]; ring]
  unfold blockDiff teacherField deviationAt
  rcases le_total (teacherLogit z) (teacherLogit z.swap) with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [sigmoid_le h]) (sub_nonpos.mpr h)
  · exact mul_nonneg (by linarith [sigmoid_le h]) (sub_nonneg.mpr h)

theorem cubic_identity (z x : FieldPair) :
    pairDot (blockIter z 3 x) x =
      blockSum z * blockDiff z ^ 2 * (x.1+x.2)^2 / 2 +
      (blockDiff z ^ 2 + blockSum z ^ 2) * (blockDiff z * ((x.1+x.2)*(x.1-x.2))) +
      (blockSum z ^ 3 + 2*blockSum z*blockDiff z ^ 2) * (x.1-x.2)^2 / 2 := by
  change pairDot (blockMul z (blockMul z (blockMul z x))) x = _
  simp only [pairDot,blockMul,blockSum,blockDiff]
  ring

theorem cubic_bound (z x : FieldPair) (h : 0 ≤ blockDiff z * ((x.1+x.2)*(x.1-x.2))) :
    blockSum z ^ 3 * (x.1-x.2)^2 / 2 ≤ pairDot (blockIter z 3 x) x := by
  rw [cubic_identity]
  have ht := blockSum_pos z
  linarith only [show 0 ≤ blockSum z * blockDiff z ^ 2 * (x.1+x.2)^2 / 2 by positivity,
    mul_nonneg (add_nonneg (sq_nonneg (blockDiff z)) (sq_nonneg (blockSum z))) h,
    show 0 ≤ 2*blockSum z*blockDiff z ^ 2 * (x.1-x.2)^2 / 2 by positivity]

theorem rawU_three : 0 < rawU 3 := by
  have he (z : FieldPair) : blockTrace z 3 = blockSum z ^ 3 + 3 * blockSum z * blockDiff z ^ 2 := by
    simp only [blockTrace,blockIter,show (3:ℕ) = 2+1 by rfl,Function.iterate_succ_apply',
      Function.iterate_zero_apply,blockSum,blockDiff]
    simp only [blockMul]
    ring
  have hp (z : FieldPair) : 0 < blockTrace z 3 := by
    rw [he]
    have := blockSum_pos z
    positivity
  have : (gaussianReal 0 (1/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).isOpenPosMeasure
  have hi := ((fresh_mom zLaw).power (q := Prod.fst) continuous_fst 3).dot (fresh_mom zLaw)
  have hi' : Integrable (fun z => blockTrace z 3 / 4) zLaw := by
    have ht := hi.integral_prod_left
    simp only [probe_iter,iter_trace] at ht
    exact ht
  rw [rawU_trace,← integral_div]
  refine integral_pos_of_integrable_nonneg_ne_zero ?_ hi' (fun z => by have := hp z; positivity)
    (x := (0,0)) (by have := hp (0,0); positivity)
  simp_rw [he]
  unfold blockSum blockDiff teacherField deviationAt teacherLogit
  fun_prop

theorem cubic_positive {x : FieldPair → FieldPair} (hx : PairMom zLaw x)
    (h : ∀ z, 0 ≤ blockDiff z * (((x z).1+(x z).2)*((x z).1-(x z).2)))
    (hne : (x (1,0)).1 ≠ (x (1,0)).2) : 0 < blockMoment zLaw id x x 3 := by
  have : (gaussianReal 0 (1/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).isOpenPosMeasure
  have hp := hx.power continuous_id 3
  refine integral_pos_of_integrable_nonneg_ne_zero ?_ (hp.dot hx) ?_ (x := (1,0)) ?_
  · exact ((hp.cont.fst.mul hx.cont.fst).add (hp.cont.snd.mul hx.cont.snd))
  · intro z
    simp only [Pi.zero_apply,probe_iter,id_eq]
    have := blockSum_pos z
    exact le_trans (by positivity) (cubic_bound z (x z) (h z))
  · rw [probe_iter,id_eq]
    have := blockSum_pos (1,0)
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact (lt_of_lt_of_le (by positivity) (cubic_bound (1,0) _ (h (1,0)))).ne'

theorem rawG_three : 0 < rawG 3 :=
  cubic_positive contrast_mom (by intro z; norm_num [contrast]) (by norm_num [contrast])

theorem rawC_three : 0 < rawC 3 :=
  cubic_positive z_mom blockDiff_sign (by norm_num)

theorem moment_two_nonneg {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (q x : Ω → FieldPair) : 0 ≤ blockMoment μ q x x 2 := by
  change 0 ≤ starDot μ (probe q (probe q x)) x
  rw [← probe_swap]
  exact integral_nonneg (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem raw_second : 0 ≤ rawU 2 ∧ 0 ≤ rawG 2 ∧ 0 ≤ rawC 2 :=
  ⟨moment_two_nonneg _ _ _,moment_two_nonneg _ _ _,moment_two_nonneg _ _ _⟩
end
end GaussianComparison.Attention.Shortcut
