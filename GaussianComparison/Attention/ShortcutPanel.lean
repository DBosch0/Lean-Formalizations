import GaussianComparison.Attention.ShortcutTeacherStrip
import Mathlib.Analysis.Complex.TaylorSeries

/-! Paper VII, Appendix A. From the complex bounds to real polynomial approximations. -/
namespace GaussianComparison.Attention.Shortcut
open Real Metric MeasureTheory
noncomputable section

def TeacherIndex.integrand (k : TeacherIndex) (x y : ℝ) :=
  density2 (1/4) (x,y) * k.realFn (x,y)

def TeacherIndex.line (k : TeacherIndex) (flip : Bool) (b x : ℝ) :=
  if flip then k.integrand b x else k.integrand x b

theorem TeacherIndex.line_real (k : TeacherIndex) (flip : Bool) (b x : ℝ) :
    k.slice flip b x = (k.line flip b x : ℂ) := by
  cases flip <;> simp only [slice,line,integrand,extension_real] <;> rfl

def localCoeff (f : ℂ → ℂ) (a : ℝ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f (a:ℂ)

def localPoly (c : ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range N, c n * t^n

theorem TeacherIndex.coeff_bound (k : TeacherIndex) (flip : Bool) {a b : ℝ}
    (ha : |a| ≤ 4) (hb : |b| ≤ 4) (n : ℕ) :
    ‖localCoeff (k.slice flip b) a n‖ ≤ 10 * (8:ℝ)^n := by
  rw [localCoeff,norm_mul,norm_inv,Complex.norm_natCast]
  have hp : 0 < (n.factorial:ℝ) := by positivity
  rw [inv_mul_le_iff₀ hp,← mul_assoc]
  exact k.cauchy flip ha hb n

theorem TeacherIndex.line_series (k : TeacherIndex) (flip : Bool) {a b x : ℝ}
    (ha : |a| ≤ 4) (hb : |b| ≤ 4) (hx : |x-a| < 1/8) :
    HasSum (fun n => localCoeff (k.slice flip b) a n * ((x-a:ℝ) : ℂ)^n)
      (k.line flip b x : ℂ) := by
  obtain ⟨hd,_⟩ := k.disc flip ha hb
  have hz : (x:ℂ) ∈ ball (a:ℂ) (1/8) := by
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hx
  rw [← k.line_real]
  convert Complex.hasSum_taylorSeries_on_ball (hd.mono ball_subset_closedBall) hz using 1
  funext n
  simp only [localCoeff,Complex.ofReal_sub,smul_eq_mul]
  ring

theorem TeacherIndex.line_remainder (k : TeacherIndex) (flip : Bool) {a b x : ℝ}
    (ha : |a| ≤ 4) (hb : |b| ≤ 4) (hx : |x-a| < 1/8) (N : ℕ) :
    |k.line flip b x-localPoly (fun i => (localCoeff (k.slice flip b) a i).re) N (x-a)| ≤
      10*(8*|x-a|)^N/(1-8*|x-a|) := by
  let c := localCoeff (k.slice flip b) a
  let t := 8*|x-a|
  let f := fun n => c n * ((x-a:ℝ):ℂ)^n
  have hh : HasSum f (k.line flip b x : ℂ) := k.line_series flip ha hb hx
  have h₀ : 0 ≤ t := by unfold t; positivity
  have h₁ : t < 1 := by unfold t; linarith
  have hg := (summable_geometric_of_lt_one h₀ h₁).mul_left (10*t^N)
  have hu (n : ℕ) : ‖f (n+N)‖ ≤ 10*t^N*t^n := by
    unfold f
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (k.coeff_bound flip ha hb _) (by positivity)).trans ?_
    unfold t
    rw [pow_add,pow_add]
    exact le_of_eq (by ring)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu hg
  have ht := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hu hg)
  rw [tsum_mul_left,tsum_geometric_of_lt_one h₀ h₁,← div_eq_mul_inv] at ht
  have he := hh.summable.sum_add_tsum_nat_add N
  rw [hh.tsum_eq,add_comm] at he
  rw [← sub_eq_of_eq_add he.symm] at ht
  refine (le_of_eq ?_).trans ((Complex.abs_re_le_norm _).trans ht)
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.re_sum,f,c,localPoly,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero]


def booleMean (h : ℝ) (f : ℝ → ℝ) :=
  (7*f (-2*h)+32*f (-h)+12*f 0+32*f h+7*f (2*h))/90

theorem boole_exact (h : ℝ) (c : ℕ → ℝ) :
    (∫ t in (-2*h)..(2*h), localPoly c 6 t) = 4*h*booleMean h (localPoly c 6) := by
  have hi (i : ℕ) (_ : i ∈ Finset.range 6) :
      IntervalIntegrable (fun t => c i * t^i) volume (-2*h) (2*h) :=
    (show Continuous (fun t : ℝ => c i*t^i) by fun_prop).intervalIntegrable _ _
  unfold booleMean localPoly
  rw [intervalIntegral.integral_finsetSum (f := fun i t => c i*t^i) hi]
  simp only [intervalIntegral.integral_const_mul,integral_pow,Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  ring

theorem boole_mono {h : ℝ} (hh : 0 ≤ h) {f g : ℝ → ℝ}
    (he : ∀ t ∈ Set.Icc (-2*h) (2*h), f t ≤ g t) :
    booleMean h f ≤ booleMean h g := by
  unfold booleMean
  have hb (x : ℝ) (hl : -2*h ≤ x) (hu : x ≤ 2*h) := he x ⟨hl,hu⟩
  linarith [hb (-2*h) le_rfl (by linarith),hb (-h) (by linarith) (by linarith),
    hb 0 (by linarith) (by linarith),hb h (by linarith) (by linarith),
    hb (2*h) (by linarith) le_rfl]

theorem boole_distance {h : ℝ} (hh : 0 ≤ h) {f g : ℝ → ℝ} {K : ℝ}
    (he : ∀ t ∈ Set.Icc (-2*h) (2*h), |f t-g t| ≤ K*t^6) :
    |booleMean h f - booleMean h g| ≤ K*(32/3)*h^6 := by
  have hp := boole_mono (f := fun t => f t-g t) (g := fun t => K*t^6) hh
    (fun t ht => (abs_le.mp (he t ht)).2)
  have hn := boole_mono (f := fun t => g t-f t) (g := fun t => K*t^6) hh
    (fun t ht => by linarith [(abs_le.mp (he t ht)).1])
  unfold booleMean at hp hn ⊢
  rw [abs_le]
  constructor <;> linarith

theorem boole_error {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ} (hf : Continuous f)
    (c : ℕ → ℝ) {K : ℝ}
    (he : ∀ t ∈ Set.Icc (-2*h) (2*h), |f t-localPoly c 6 t| ≤ K*t^6) :
    |(∫ t in (-2*h)..(2*h), f t)-4*h*booleMean h f| ≤
      4*h*K*(416/21)*h^6 := by
  have hc : Continuous (localPoly c 6) := by unfold localPoly; fun_prop
  have hd : -2*h ≤ 2*h := by linarith
  have hq := (intervalIntegral.abs_integral_le_integral_abs
    (f := fun t => f t-localPoly c 6 t) (μ := volume) hd).trans
    (intervalIntegral.integral_mono_on hd ((hf.sub hc).abs.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => K*t^6) by fun_prop).intervalIntegrable _ _) he)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    boole_exact,intervalIntegral.integral_const_mul,integral_pow] at hq
  norm_num at hq
  rw [neg_mul]
  have hb := boole_distance hh he
  rw [abs_le] at hq hb ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hh,
    mul_le_mul_of_nonneg_left hb.2 hh]


theorem TeacherIndex.continuous_integrand (k : TeacherIndex) :
    Continuous (fun p : Fields => k.integrand p.1 p.2) := by
  have hd : Continuous (density2 (1/4)) := by unfold density2; fun_prop
  apply hd.mul
  cases k
  · unfold realFn teacherField deviationAt teacherLogit
    fun_prop
  · unfold realFn teacherScore teacherField deviationAt teacherLogit
    fun_prop
  · exact block_energy_moments.cont
  · unfold realFn thirdForm blockForm blockMul pairDot teacherField deviationAt teacherLogit
    fun_prop

theorem TeacherIndex.panel_bound (k : TeacherIndex) (flip : Bool) {a b h : ℝ}
    (ha : |a| ≤ 4) (hb : |b| ≤ 4) (hh : 0 ≤ h) (hu : h ≤ 1/384) :
    |(∫ x in (a-2*h)..(a+2*h), k.line flip b x) -
      4*h*booleMean h (fun t => k.line flip b (a+t))| ≤
      4*h*(11*8^6)*(416/21)*h^6 := by
  have hc : Continuous (fun t => k.line flip b (a+t)) := by
    have h₁ := k.continuous_integrand.comp (show Continuous (fun t : ℝ => (a+t,b)) by fun_prop)
    have h₂ := k.continuous_integrand.comp (show Continuous (fun t : ℝ => (b,a+t)) by fun_prop)
    cases flip
    · simpa [line,Function.comp_def] using h₁
    · simpa [line,Function.comp_def] using h₂
  rw [show a-2*h = a+(-2*h) by ring,← intervalIntegral.integral_comp_add_left]
  apply boole_error hh hc (fun i => (localCoeff (k.slice flip b) a i).re)
  intro t ht
  have hx : |a+t-a| < 1/8 := by
    rw [abs_lt]; constructor <;> linarith [ht.1,ht.2]
  have he := k.line_remainder flip ha hb hx 6
  rw [add_sub_cancel_left] at he
  refine he.trans ?_
  have hs : |t| ≤ 1/192 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [mul_pow,show |t|^6 = t^6 by rw [show 6 = 2*3 from rfl,pow_mul,sq_abs,← pow_mul]]
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [pow_nonneg (abs_nonneg t) 6,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ t^6 by positivity),show 0 ≤ t^6 by positivity]

end
end GaussianComparison.Attention.Shortcut
