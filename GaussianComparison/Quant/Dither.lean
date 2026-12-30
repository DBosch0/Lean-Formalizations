import GaussianComparison.Quant.Calibration

/-! Adaptive subtractive dither in units of the lattice spacing. -/
namespace GaussianComparison.Quant.Dither
open MeasureTheory Set
noncomputable section

/-- The actual perturbation is δ times this unit uniform. -/
def noise : Measure ℝ := volume.restrict (Ico (-(1/2)) (1/2))

instance : IsProbabilityMeasure noise := by
  constructor
  norm_num [noise, Real.volume_Ico]

def err (x : ℝ) := (round x : ℝ) - x

theorem translated (a : ℝ) (g : ℝ → ℝ) :
    ∫ z, g (err (a+z)) ∂noise = ∫ z, g (-z) ∂noise := by
  have per : Function.Periodic (fun x => g (err x)) 1 := by
    intro x
    simp [err,round_add_one]
  have h := per.intervalIntegral_add_eq (a + -(1/2)) (-(1/2))
  rw [show a + -(1/2) + 1 = a + 1/2 by ring, show -(1/2:ℝ) + 1 = 1/2 by ring,
    ← intervalIntegral.integral_comp_add_left] at h
  have hle : -(1/2:ℝ) ≤ 1/2 := by norm_num
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc] at h
  refine h.trans (setIntegral_congr_fun measurableSet_Ico ?_)
  intro x hx
  simp [err,round_eq_zero_iff.mpr hx]

theorem mean (a δ : ℝ) : ∫ z, δ*err (a+z) ∂noise = 0 := by
  rw [translated a (fun x => δ*x)]
  unfold noise
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,integral_id]
  ring

theorem second (a δ : ℝ) : ∫ z, (δ*err (a+z))^2 ∂noise = δ^2/12 := by
  rw [translated a (fun x => (δ*x)^2)]
  unfold noise
  simp only [mul_pow,even_two.neg_pow]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

variable {n : ℕ}
abbrev Draw (n : ℕ) := Fin (n+1) → ℝ
abbrev law (n : ℕ) := Measure.pi (fun _ : Fin (n+1) => noise)

def Causal (A : Fin (n+1) → Draw n → ℝ) :=
  ∀ i z w, (∀ j, j < i → z j = w j) → A i z = A i w

def innovation (δ : ℝ) (A : Fin (n+1) → Draw n → ℝ) (i : Fin (n+1)) (z : Draw n) :=
  δ * err (A i z / δ + z i)

private theorem bound (δ : ℝ) (A : Fin (n+1) → Draw n → ℝ) (i : Fin (n+1)) (z : Draw n) :
    |innovation δ A i z| ≤ |δ| *(1/2) := by
  rw [innovation,err,abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_sub_round _) (abs_nonneg _)

private theorem measurable {δ : ℝ} {A : Fin (n+1) → Draw n → ℝ}
    (ha : ∀ i, Measurable (A i)) (i : Fin (n+1)) : Measurable (innovation δ A i) := by
  unfold innovation err
  simp_rw [round_eq]
  have := ha i
  fun_prop

private theorem integrable (δ : ℝ) {A : Fin (n+1) → Draw n → ℝ}
    (ha : ∀ i, Measurable (A i)) (i j : Fin (n+1)) :
    Integrable (fun z => innovation δ A i z * innovation δ A j z) (law n) := by
  apply Integrable.mono' (integrable_const ((|δ| *(1/2))*(|δ| *(1/2))))
    ((measurable ha i).mul (measurable ha j)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul (bound _ _ _ _) (bound _ _ _ _) (abs_nonneg _) (by positivity)

private theorem average (j : Fin (n+1)) (f : Draw n → ℝ) (hi : Integrable f (law n)) (c : ℝ)
    (h : ∀ w : Fin n → ℝ, ∫ t, f (j.insertNth (α := fun _ => ℝ) t w) ∂noise = c) :
    ∫ z, f z ∂law n = c := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => noise) j).symm
  rw [← mp.integral_comp']
  refine (integral_prod_symm _ (mp.integrable_comp_of_integrable hi)).trans ?_
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  simp_rw [h]
  simp

private theorem invariant (j : Fin (n+1)) (w : Fin n → ℝ) (t : ℝ)
    (i : Fin (n+1)) (h : i < j) :
    j.insertNth (α := fun _ => ℝ) t w i = j.insertNth (α := fun _ => ℝ) 0 w i := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h.ne
  simp

theorem adaptive (δ : ℝ) {A : Fin (n+1) → Draw n → ℝ} (hc : Causal A)
    (ha : ∀ i, Measurable (A i)) (K : Fin (n+1) → Fin (n+1) → ℝ) :
    let η := innovation δ A
    (∫ z, ∑ i, ∑ j, K i j * (η i z * η j z) ∂law n) = δ^2/12 * ∑ i, K i i := by
  intro η
  have off (i j : Fin (n+1)) (hij : i < j) :
      ∫ z, η i z * η j z ∂law n = 0 := by
    apply average j _ (integrable δ ha i j)
    intro w
    let v := j.insertNth (α := fun _ => ℝ) 0 w
    have he (t : ℝ) : η i (j.insertNth (α := fun _ => ℝ) t w) *
        η j (j.insertNth (α := fun _ => ℝ) t w) = η i v * (δ*err (A j v/δ+t)) := by
      unfold η innovation
      rw [hc i _ v (fun k hk => invariant j w t k (hk.trans hij)),
        invariant j w t i hij, hc j _ v (invariant j w t), Fin.insertNth_apply_same]
    change ∫ t, η i (j.insertNth (α := fun _ => ℝ) t w) * η j (j.insertNth (α := fun _ => ℝ) t w) ∂noise = 0
    simp_rw [he]
    rw [integral_const_mul,mean,mul_zero]
  refine innovation_risk η K _ (integrable δ ha) ?_ ?_
  · intro i
    apply average i _ (integrable δ ha i i)
    intro w
    simp only [innovation, Fin.insertNth_apply_same, ← sq]
    simp_rw [fun t => hc i _ _ (invariant i w t)]
    exact second _ _
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact off i j h
    simp_rw [mul_comm (η i _) (η j _)]
    exact off j i h


/-- Triangular feedback is measurable and uses only earlier dithers. -/
theorem targets (δ : ℝ) (w : Fin (n+1) → ℝ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (A : Fin (n+1) → Draw n → ℝ)
    (step : ∀ i z, A i z = w i + ∑ j ∈ Finset.Iio i, M i j * innovation δ A j z) :
    Causal A ∧ ∀ i, Measurable (A i) := by
  constructor
  · intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro z y hy
      rw [step i z,step i y]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij := Finset.mem_Iio.mp hj
      rw [innovation,innovation,ih j hij z y (fun k hk => hy k (hk.trans hij)),hy j hij]
  · intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [show A i = fun z => w i + ∑ j ∈ Finset.Iio i, M i j * innovation δ A j z
        from funext (step i)]
      refine measurable_const.add (Finset.measurable_sum (Finset.Iio i) (f := fun j z => M i j * innovation δ A j z) (fun j hj => ?_))
      have := ih j (Finset.mem_Iio.mp hj)
      unfold innovation err
      simp_rw [round_eq]
      fun_prop

open Matrix

/-- Conditional risk for the actual subtractively dithered weight error.
The metric can be either the empirical or population Gram. -/
theorem risk (δ : ℝ) (hd : 0 < δ) (w : Fin (n+1) → ℝ)
    (M T : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hdiag : ∀ i, M i i = 1) (htri : ∀ i j, i < j → M i j = 0)
    (A : Fin (n+1) → Draw n → ℝ)
    (step : ∀ i z, A i z = w i + ∑ j ∈ Finset.Iio i, M i j * innovation δ A j z) :
    let e := fun z i => δ * (round ((A i z + δ*z i)/δ) : ℝ) - δ*z i - w i
    (∫ z, (e z) ⬝ᵥ (T *ᵥ e z) ∂law n) = δ^2/12 * (Mᵀ * T * M).trace := by
  intro e
  have he (z : Draw n) : e z = M *ᵥ (fun j => innovation δ A j z) := by
    ext i
    rw [mulVec,dotProduct,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hdiag,one_mul]
    have hs : ∑ j ∈ Finset.univ.erase i, M i j*innovation δ A j z =
        ∑ j ∈ Finset.Iio i, M i j*innovation δ A j z := by
      symm
      refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
        ⟨(Finset.mem_Iio.mp hj).ne,Finset.mem_univ _⟩) ?_
      intro j hj h
      rw [htri i j (lt_of_le_of_ne (le_of_not_gt (mt Finset.mem_Iio.mpr h))
        (Finset.mem_erase.mp hj).1.symm),zero_mul]
    rw [hs]
    unfold e
    rw [add_div, mul_div_cancel_left₀ _ hd.ne',innovation,err]
    have eq := step i z
    rw [mul_sub,mul_add,mul_div_cancel₀ _ hd.ne']
    linarith
  obtain ⟨hc,ha⟩ := targets δ w M A step
  refine Eq.trans ?_ (adaptive δ hc ha (Mᵀ*T*M))
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  rw [he,dotProduct_comm,← dotProduct_transpose_mulVec M,mulVec_mulVec,mulVec_mulVec]
  simp only [dotProduct, mulVec,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end
end GaussianComparison.Quant.Dither
