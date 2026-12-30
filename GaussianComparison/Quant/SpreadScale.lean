import GaussianComparison.Quant.Compression

namespace GaussianComparison.Quant.SpreadScale
open Compression LinearMap MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

def scale (m : ℝ) := (m-1)*(m+2)/m

theorem bounds {m : ℝ} (hm : 2 ≤ m) : m ≤ scale m ∧ scale m ≤ m+1 := by
  have h : 0 < m := by linarith
  rw [scale,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith

theorem ratio {m : ℝ} (hm : 3 ≤ m) :
    m*(m-2)*(m+1)/((m-1)^2*(m+2)) = scale (m-1)/scale m := by
  have h : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  unfold scale
  field_simp
  ring

theorem step {m : ℝ} (hm : 3 ≤ m) :
    0 ≤ scale m - scale (m-1) ∧ scale m - scale (m-1) ≤ 2 := by
  obtain ⟨h1,h2⟩ := bounds (by linarith : 2 ≤ m-1)
  obtain ⟨h3,h4⟩ := bounds (by linarith : 2 ≤ m)
  constructor <;> linarith

theorem shift {m x y H : ℝ} (hm : 3 ≤ m) (hh : 0 < H) (hx : |x| ≤ H)
    (hy : |y| ≤ H) :
    |(m*x-y)/(m-1)-x| ≤ 2*H/(m-1) ∧ |(m*x-y)/(m-1)| ≤ 2*H := by
  have h : 0 < m-1 := by linarith
  have h1 : |(m*x-y)/(m-1)-x| ≤ 2*H/(m-1) := by
    rw [show (m*x-y)/(m-1)-x = (x-y)/(m-1) by field_simp; ring,abs_div,abs_of_pos h]
    exact div_le_div_of_nonneg_right ((abs_sub x y).trans (by linarith)) h.le
  have h2 : 2*H/(m-1) ≤ H := (div_le_iff₀ h).mpr (by nlinarith)
  exact ⟨h1,by linarith [abs_sub_abs_le_abs_sub ((m*x-y)/(m-1)) x]⟩

theorem diff {m H x y : ℝ} (hm : 3 ≤ m) (hh : 0 < H)
    (hx : |x| ≤ 2*H^2) (he : |y-x| ≤ 10*H^2/(m-1)) :
    |y/scale (m-1) - x/scale m| ≤ 14*H^2/(m-1)^2 := by
  have h : 0 < m-1 := by linarith
  have h1 := (bounds (by linarith : 2 ≤ m-1)).1
  have h2 := (bounds (by linarith : 2 ≤ m)).1
  have ha := h.trans_le h1
  have hb : 0 < scale m := by linarith
  have h3 := step hm
  rw [show y/scale (m-1) - x/scale m = (y-x)/scale (m-1) +
      x*(scale m-scale (m-1))/(scale (m-1)*scale m) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_of_pos ha,abs_of_pos (mul_pos ha hb),abs_of_nonneg h3.1]
  refine (add_le_add (div_le_div₀ (by positivity) he h h1)
    (div_le_div₀ (by positivity) (mul_le_mul hx h3.2 h3.1 (by positivity))
      (sq_pos_of_pos h) (by rw [sq]; gcongr; linarith))).trans_eq ?_
  field_simp; ring

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {F : G →ₗ[ℝ] G} {m : ℕ} {H : ℝ}

omit [FiniteDimensional ℝ G] in
theorem quad (hf : ∀ x, ‖F x‖ ≤ H*‖x‖) (x : G) (hx : ‖x‖ = 1) : |⟪x,F x⟫| ≤ H :=
  (abs_real_inner_le_norm _ _).trans (by simpa [hx] using hf x)

theorem average (hd : Module.finrank ℝ G = m) (hp : 0 < m)
    (hf : ∀ x, ‖F x‖ ≤ H*‖x‖) : |trace ℝ G F/m| ≤ H := by
  let b := (stdOrthonormalBasis ℝ G).reindex (finCongr hd)
  rw [TraceStep.trace_sum b,abs_div,abs_of_pos (by positivity : (0:ℝ) < m),
    div_le_iff₀ (by positivity : (0:ℝ) < m)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    quad hf _ (b.orthonormal.1 i)).trans_eq (by simp [mul_comm]))

omit [FiniteDimensional ℝ G] in
theorem square (hh : 0 < H) (hf : ∀ x, ‖F x‖ ≤ H*‖x‖) (x : G) :
    ‖(F^2) x‖ ≤ H^2*‖x‖ := by
  rw [sq,mul_apply_eq_comp,sq H,mul_assoc]
  exact (hf _).trans (mul_le_mul_of_nonneg_left (hf _) hh.le)

theorem size (hd : Module.finrank ℝ G = m) (hp : 0 < m) (hh : 0 < H)
    (hf : ∀ x, ‖F x‖ ≤ H*‖x‖) : |spread F m| ≤ 2*H^2 := by
  apply (abs_sub _ _).trans
  rw [abs_pow,two_mul]
  exact add_le_add (average hd hp (square hh hf)) (pow_le_pow_left₀
    (abs_nonneg _) (average hd hp hf) 2)

theorem increment (hd : Module.finrank ℝ G = m) (hm : 3 ≤ m) (hh : 0 < H)
    (hf : ∀ x, ‖F x‖ ≤ H*‖x‖) (hs : F.IsSymmetric) (x : G) (hx : ‖x‖ = 1) :
    |spread (shrink x F) ((m:ℝ)-1)/scale ((m:ℝ)-1) - spread F m/scale m| ≤
      14*H^2/((m:ℝ)-1)^2 := by
  have hp : 0 < m := by omega
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < (m:ℝ)-1 := by linarith
  have hp' : 0 < (m:ℝ) := by positivity
  refine diff hm' hh (size hd hp hh hf) ?_
  let a := trace ℝ G F/m
  let b := trace ℝ G (F^2)/m
  let y := ⟪x,F x⟫
  let z := ⟪x,(F^2) x⟫
  have ha : |a| ≤ H := average hd hp hf
  have hb : |b| ≤ H^2 := average hd hp (square hh hf)
  have hy : |y| ≤ H := quad hf x hx
  have hz : |z| ≤ H^2 := quad (square hh hf) x hx
  have hz' : 0 ≤ z := by
    unfold z
    rw [sq,mul_apply_eq_comp,← hs x (F x),real_inner_self_eq_norm_sq]
    positivity
  have h2 : |2*z-y^2| ≤ 2*H^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at h
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self z]
  let u := (trace ℝ G F-y)/((m:ℝ)-1)
  let v := (trace ℝ G (F^2)-(2*z-y^2))/((m:ℝ)-1)
  have h3 := shift hm' hh ha hy
  rw [show (m:ℝ)*a = trace ℝ G F from mul_div_cancel₀ _ hp'.ne'] at h3
  have h4 : |v-b| ≤ 4*H^2/((m:ℝ)-1) := by
    unfold v
    rw [← show (m:ℝ)*b = trace ℝ G (F^2) from mul_div_cancel₀ _ hp'.ne',
      show ((m:ℝ)*b-(2*z-y^2))/((m:ℝ)-1)-b = (b-(2*z-y^2))/((m:ℝ)-1) by field_simp; ring,
      abs_div,abs_of_pos h1]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by nlinarith)) h1.le
  have h5 : |u^2-a^2| ≤ 6*H^2/((m:ℝ)-1) := by
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add h3.2 ha)) h3.1
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [spread,spread,Compression.first x F hx,Compression.second x F hx,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h4 h5).trans_eq (by ring))

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

theorem centered (h : Spherical.Uniform μ) (hd : Module.finrank ℝ G = m)
    (hm : 3 ≤ m) (hs : F.IsSymmetric) :
    (∫ x, spread (shrink x F) ((m:ℝ)-1)/scale ((m:ℝ)-1) ∂μ) = spread F m/scale m := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hu := (bounds (m:=(m:ℝ)-1) (by linarith)).1
  have hv : 0 < scale ((m:ℝ)-1) := by linarith
  rw [integral_div,contraction F h hd (by omega) hs,ratio hm']
  field_simp

end
end GaussianComparison.Quant.SpreadScale
