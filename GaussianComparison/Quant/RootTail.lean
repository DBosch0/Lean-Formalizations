import GaussianComparison.Quant.Terminal

/-! A square-root recurrence preserves the full ellipticity ratio. -/
namespace GaussianComparison.Quant.RootTail
open Real MeasureTheory
noncomputable section

/-- x and y are the square roots of successive expected gaps. The next
decrease is at least r/m times the square of the positive part of x-b√m. -/
theorem step {r m b x y c : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hm : 1 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hc : c = 2*r*b/(1-r))
    (inc : r/m * (max 0 (x-b*√m))^2 ≤ x^2-y^2) :
    y+c*√(m-1) ≤ (1-(r/2)/m)*(x+c*√m) := by
  have hp : 0 < m := by linarith
  have hc' : 0 ≤ c := by rw [hc]; exact div_nonneg (by positivity) (by linarith)
  have h0 : x^2-2*x*(b*√m) ≤ (max 0 (x-b*√m))^2 := by
    rcases le_total 0 (x-b*√m) with h|h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (b*√m)]
    rw [max_eq_left h]; nlinarith
  have h1 : y ≤ (1-(r/2)/m)*x + r/m*b*√m := by
    have h := (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ r/m)).trans inc
    by_cases hz : x = 0
    · rw [hz] at h ⊢
      have : y = 0 := by nlinarith
      rw [this,mul_zero,zero_add]; positivity
    apply le_of_mul_le_mul_left _ (show 0 < 2*x by positivity)
    rw [show r/2/m = r/m/2 by ring]
    nlinarith [sq_nonneg (x-y)]
  have h2 : √(m-1) ≤ (1-1/(2*m))*√m := by
    have hh := sq_nonneg (√m-√(m-1))
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hp)
    rw [← mul_assoc,mul_right_comm,← pow_two,sq_sqrt hp.le]
    rw [show m * (1-1/(2*m)) = m-1/2 by field_simp]
    nlinarith [sq_sqrt hp.le,sq_sqrt (sub_nonneg.mpr hm)]
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc')).trans_eq ?_
  rw [hc]
  have : 0 < 1-r := by linarith
  field_simp
  ring

theorem iterate (U : ℕ → ℝ) {p m : ℕ} (hm : m ≤ p) {r b c : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hb : 0 ≤ b)
    (hc : c = 2*r*b/(1-r)) (hu : ∀ k ≤ p, 0 ≤ U k)
    (inc : ∀ k : ℕ, k < p →
      r/(k+1:ℝ) * (max 0 (√(U (k+1))-b*√(k+1:ℝ)))^2 ≤ U (k+1)-U k) :
    U m ≤ (√(U p)+c*√(p:ℝ))^2 * (((m : ℝ)+1)/(p+1:ℝ))^r := by
  have hc' : 0 ≤ c := by rw [hc]; exact div_nonneg (by positivity) (by linarith)
  let V := fun k : ℕ => √(U k)+c*√(k:ℝ)
  have hs (k : ℕ) (hk : k < p) : V k ≤ (1-(r/2)/(k+1:ℝ))*V (k+1)+0*(1-r/2) := by
    have h := step hr hr' (by simp : 1 ≤ (k:ℝ)+1)
      (sqrt_nonneg (U (k+1))) (sqrt_nonneg (U k)) hb hc (by
        rw [sq_sqrt (hu _ hk),sq_sqrt (hu k hk.le)]
        exact inc k hk)
    simpa [V] using h
  have h := tail_iterate V hm (by positivity : 0 ≤ r/2) (by linarith) le_rfl
    (fun _ _ => by unfold V; positivity) hs
  simp only [zero_mul,add_zero] at h
  have he : √(U m) ≤ V m := le_add_of_nonneg_right (by positivity)
  have ht := pow_le_pow_left₀ (sqrt_nonneg _) (he.trans h) 2
  rw [sq_sqrt (hu _ hm),mul_pow,← Real.rpow_mul_natCast (by positivity),
    show r/2 * ((2:ℕ):ℝ) = r by norm_num] at ht
  exact ht

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rms {f g : Ω → ℝ} {M : ℝ} (hm : 0 ≤ M) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ᵐ ω ∂μ, |f ω| ≤ |g ω| + M) :
    √(∫ ω, f ω ^ 2 ∂μ) ≤ √(∫ ω, g ω ^ 2 ∂μ) + M := by
  have hga : MemLp (fun ω => |g ω|) 2 μ := hg.abs
  have hi := hga.integrable (by norm_num)
  have hv := variance_nonneg (fun ω => |g ω|) μ
  rw [variance_eq_sub hga] at hv
  simp only [Pi.pow_apply,sq_abs] at hv
  have h1 : (∫ ω, |g ω| ∂μ) ≤ √(∫ ω, g ω ^ 2 ∂μ) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : Integrable (fun ω => g ω ^ 2 + 2*M*|g ω|) μ :=
    hg.integrable_sq.add (hi.const_mul _)
  have h3 := integral_mono_ae hf.integrable_sq (h2.add (integrable_const (M^2)))
    (by
      filter_upwards [h] with ω hω
      change f ω ^ 2 ≤ g ω ^ 2 + 2*M*|g ω| + M^2
      nlinarith [sq_abs (g ω),sq_abs (f ω),pow_le_pow_left₀ (abs_nonneg _) hω 2])
  simp only [Pi.add_apply,integral_add h2 (integrable_const _),integral_const,
    probReal_univ,one_smul] at h3
  rw [integral_add hg.integrable_sq (hi.const_mul _),integral_const_mul] at h3
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_sqrt (show 0 ≤ ∫ ω, g ω^2 ∂μ from integral_nonneg fun _ => sq_nonneg _)]

theorem increment {a h p m M U W : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hp : 0 < p) (hm : 0 < m) (hM : 0 ≤ M)
    {X Y Z : Ω → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ)
    (hxy : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω| + M)
    (hproj : (∫ ω, Y ω ^ 2 ∂μ) = ∫ ω, Z ω ^ 2 ∂μ)
    {R : Ω → ℝ} (hr : MemLp R 2 μ) (hzr : ∀ᵐ ω ∂μ, |Z ω| ≤ |R ω| + M)
    (gap : U ≤ h*m/p*(∫ ω, X ω ^ 2 ∂μ))
    (inc : a/p*(∫ ω, R ω ^ 2 ∂μ) ≤ U-W) :
    (a/h)/m * (max 0 (√U-(2*M*√(h/p))*√m))^2 ≤ U-W := by
  have h1 := rms hM hx hy hxy
  rw [hproj] at h1
  have h2 := rms hM hz hr hzr
  have h3 := sqrt_le_sqrt gap
  rw [show h*m/p = h/p*m by ring,sqrt_mul (by positivity),sqrt_mul (by positivity)] at h3
  have h4 : max 0 (√U-(2*M*√(h/p))*√m) ≤ √(h/p)*√m*√(∫ ω, R ω ^ 2 ∂μ) := by
    refine max_le (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left (show √(∫ ω, X ω^2 ∂μ) ≤
      √(∫ ω, R ω^2 ∂μ)+2*M by linarith) (show 0 ≤ √(h/p)*√m by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_left _ _) h4 2) (by positivity)) (le_trans (le_of_eq ?_) inc)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hm.le,sq_sqrt
    (integral_nonneg fun _ => sq_nonneg _)]
  field_simp
end
end GaussianComparison.Quant.RootTail
