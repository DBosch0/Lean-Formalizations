import GaussianComparison.Quant.FeatureLimit

namespace GaussianComparison.Quant.FeatureLinear
open Variational ShiftSpectrum ShiftFeature FeatureLimit
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : MetricData E} {p : ℕ} (D : Spectrum m p)

def point (i : Fin p) : Interval m.a := ⟨D.l i,D.low i,D.high i⟩

theorem realValue {z : ℝ} (hz : 0 ≤ z) (i : Fin p) :
    resolvent m.a z (point D i) = ((1+D.l i*z)⁻¹ : ℝ) := by
  have h : (z:ℂ) ∈ region m.a := by
    change -m.a/2 < z
    linarith [m.pos]
  rw [value m.pos h]
  push_cast
  rfl

def scalar (c : ℝ) (w u : Fin p → ℝ) (x : Space m.a) :=
  c*x.1 + ∑ i, ((w i:ℂ)*x.2.1 (point D i) + (u i:ℂ)*x.2.2 (point D i))

def linForm (c : ℝ) (w u : Fin p → ℝ) : FeatureLimit.Form m.a :=
  LinearMap.mk₂ ℂ (fun x y : Space m.a => scalar D c w u x*y.1)
    (by
      intro x y z
      rw [← add_mul]
      congr 1
      simp only [scalar,Prod.fst_add,Prod.snd_add,ContinuousMap.add_apply,mul_add]
      rw [add_add_add_comm ((c:ℂ)*x.1) (∑ i, _) ((c:ℂ)*y.1),← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro d x y
      have h : scalar D c w u (d • x) = d * scalar D c w u x := by
        simp only [scalar,Prod.smul_fst,Prod.smul_snd,ContinuousMap.smul_apply,smul_eq_mul,
          mul_add,Finset.mul_sum]
        congr 1
        · ring
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h,smul_eq_mul,mul_assoc])
    (by intro x y z; exact mul_add _ _ _)
    (by intro d x y; simp; ring)

theorem coordinates (x : Space m.a) :
    ‖x.1‖ ≤ ‖x‖ ∧ ∀ i, ‖x.2.1 (point D i)‖ ≤ ‖x‖ ∧ ‖x.2.2 (point D i)‖ ≤ ‖x‖ := by
  simp only [Prod.norm_def]
  refine ⟨le_max_left ..,fun i => ⟨?_,?_⟩⟩
  · exact (x.2.1.norm_coe_le_norm _).trans ((le_max_left ..).trans (le_max_right ..))
  exact (x.2.2.norm_coe_le_norm _).trans ((le_max_right ..).trans (le_max_right ..))

theorem bound (c : ℝ) (w u : Fin p → ℝ) {A : ℝ}
    (ha : |c| + ∑ i, (|w i|+|u i|) ≤ A) :
    FeatureLimit.Bounded (linForm D c w u) A := by
  intro x y
  change ‖scalar D c w u x*y.1‖ ≤ _
  rw [norm_mul]
  have h0 : 0 ≤ A := le_trans (by positivity) ha
  refine mul_le_mul ?_ (coordinates D y).1 (norm_nonneg _) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  rw [scalar,add_mul,Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (coordinates D x).1 (abs_nonneg _)
  refine Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((coordinates D x).2 i).1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((coordinates D x).2 i).2 (abs_nonneg _))

theorem evaluate (c : ℝ) (w u : Fin p → ℝ) {z : ℝ} (hz : 0 ≤ z) (y : ℂ) :
    field (linForm D c w u) z y =
      ((c + ∑ i, (w i*(1+D.l i*z)⁻¹ + u i*(z*(1+D.l i*z)⁻¹))) : ℝ) := by
  change scalar D c w u (feature m.a z)*1 = _
  simp only [scalar,feature,ContinuousMap.smul_apply,smul_eq_mul,realValue D hz,mul_one]
  push_cast
  rfl

include D in
theorem loss :
    ∃ A : FeatureLimit.Form m.a,
      FeatureLimit.Bounded A (|energy m p 0|+‖Q m 0‖^2/p) ∧
      ∀ z ≥ (0:ℝ), ∀ y : ℂ, field A z y = energy m p z := by
  let u := fun i => ⟪D.b i,Q m 0⟫^2/(p:ℝ)
  refine ⟨linForm D (energy m p 0) 0 u,bound D _ _ _ ?_,fun z hz y => ?_⟩
  · have h (i) : 0 ≤ u i := by unfold u; positivity
    simp only [Pi.zero_apply,abs_zero,zero_add,abs_of_nonneg (h _),u,← Finset.sum_div]
    have he := D.b.sum_sq_norm_inner_right (Q m 0)
    simp only [Real.norm_eq_abs,sq_abs] at he
    rw [he]
  rw [evaluate D _ _ _ hz,ShiftSpectrum.loss D hz,Finset.mul_sum,Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [u,Pi.zero_apply]
  ring

include D in
theorem trace (T : E →ₗ[ℝ] E) {H : ℝ} (hb : ∀ x, ‖T x‖ ≤ H*‖x‖) (d : ℕ) :
    ∃ A : FeatureLimit.Form m.a,
      FeatureLimit.Bounded A ((p:ℝ)*(1/m.a*H/d)) ∧
      ∀ z ≥ (0:ℝ), ∀ y : ℂ, field A z y = ((TraceStep.total m T z/d):ℝ) := by
  let w := fun i => D.l i*⟪D.b i,T (D.b i)⟫/d
  refine ⟨linForm D 0 w 0,bound D _ _ _ ?_,fun z hz y => ?_⟩
  · simp only [Pi.zero_apply,abs_zero,add_zero,zero_add]
    suffices h : ∀ i, |w i| ≤ 1/m.a*H/d from
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans_eq (by simp)
    intro i
    have h : |⟪D.b i,T (D.b i)⟫| ≤ H :=
      (abs_real_inner_le_norm _ _).trans (by simpa [D.b.orthonormal.1] using hb (D.b i))
    unfold w
    rw [abs_div,abs_mul,abs_of_nonneg (D.low i),abs_of_nonneg
      (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    exact div_le_div_of_nonneg_right (mul_le_mul (D.high i) h (abs_nonneg _)
      ((D.low i).trans (D.high i))) (by positivity)
  rw [evaluate D _ _ _ hz,ShiftSpectrum.trace D hz,Finset.sum_div,zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w,Pi.zero_apply]
  ring
end
end GaussianComparison.Quant.FeatureLinear
