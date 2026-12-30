import Mathlib

/-! A deterministic comparison for the two normalised loss paths. -/
namespace GaussianComparison.Quant.ScalarPath
open Finset Real

theorem gronwall {p : ℕ} (hp : 0 < p) (e : ℕ → ℝ) {a L : ℝ}
    (ha : 0 ≤ a) (hl : 0 ≤ L)
    (h : ∀ j ≤ p, e j ≤ a + L/p*∑ i ∈ range j, e i) :
    ∀ j ≤ p, e j ≤ a * exp L := by
  have hs (j : ℕ) : a + L/p*∑ i ∈ range j, a*(1+L/p)^i = a*(1+L/p)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ,mul_add,← add_assoc,ih]; ring
  have hb (j : ℕ) (hj : j ≤ p) : e j ≤ a*(1+L/p)^j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rw [← hs]
      exact (h j hj).trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (sum_le_sum fun i hi => ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hj))
        (by positivity)) _)
  intro j hj
  refine (hb j hj).trans (mul_le_mul_of_nonneg_left ?_ ha)
  calc
    _ ≤ exp (L/p)^j := pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (L/p)]) _
    _ ≤ exp L := by
      rw [← exp_natCast_mul,exp_le_exp,← mul_div_assoc,div_le_iff₀ (by positivity)]
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl

noncomputable def drift (p j : ℕ) (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ) :=
  (∑ i ∈ range j, f i (s i))/(p:ℝ)

/-- The last active increment is included. A crossing would contradict the drift cap. -/
theorem no_stop {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ)
    {B M δ : ℝ} (hm : 0 ≤ M) (hb : M+δ < B)
    (hf : ∀ i < p, s i ≤ B → f i (s i) ≤ M)
    (h : ∀ j ≤ p, (∀ i < j, s i ≤ B) → |s j - drift p j f s| ≤ δ) :
    ∀ j ≤ p, s j ≤ B := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have ha := fun i (hi : i < j) => ih i hi (hi.le.trans hj)
    have hd : drift p j f s ≤ M := by
      rw [drift,div_le_iff₀ (by positivity)]
      refine (sum_le_sum fun i hi => hf i (lt_of_lt_of_le (mem_range.mp hi) hj)
        (ha i (mem_range.mp hi))).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul,mul_comm M]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hm
    linarith [(abs_le.mp (h j hj ha)).2]

theorem compare {p : ℕ} (hp : 0 < p) (f g : ℕ → ℝ → ℝ) (s r : ℕ → ℝ)
    {δ L : ℝ} (hd : 0 ≤ δ) (hl : 0 ≤ L)
    (hs : ∀ j ≤ p, |s j - drift p j f s| ≤ δ)
    (hr : ∀ j ≤ p, |r j - drift p j g r| ≤ δ)
    (hfg : ∀ i < p, |f i (s i) - g i (r i)| ≤ δ + L*|s i-r i|) :
    ∀ j ≤ p, |s j-r j| ≤ 3*δ * exp L := by
  apply gronwall hp (fun i => |s i-r i|) (by positivity) hl
  intro j hj
  have hb : |drift p j f s - drift p j g r| ≤
      δ + L/p * ∑ i ∈ range j, |s i-r i| := by
    rw [drift,drift,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : (0:ℝ)<p)]
    refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i hi => hfg i (lt_of_lt_of_le (mem_range.mp hi) hj)))
      (by positivity : (0:ℝ) ≤ p)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,add_div,
      mul_div_right_comm L]
    exact add_le_add_left ((div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd)) _
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (hs j hj)).1,(abs_le.mp (hs j hj)).2,
    (abs_le.mp (hr j hj)).1,(abs_le.mp (hr j hj)).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

open Filter Set

theorem modulus {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |x-y| ≤ 1/p → |f x-f y| ≤ δ := by
  obtain ⟨ε,he,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) δ hd
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
    with p hp x hx y hy hxy
  rw [← Real.dist_eq]
  exact (h x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt hp)).le

theorem riemann {r f : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) (h0 : r 0 = 0)
    (hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r (f x) x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, j ≤ p →
      |r (j/(p:ℝ)) - (∑ i ∈ range j, f (i/(p:ℝ)))/p| ≤ δ := by
  filter_upwards [modulus hf hd,eventually_gt_atTop (0:ℕ)] with p hm hp j hj
  have hp' : (0:ℝ) < p := by positivity
  let t := fun i : ℕ => i/(p:ℝ)
  have hi (i : ℕ) (h : i ∈ range j) :
      |(r (t (i+1))-r (t i))-f (t i)/p| ≤ δ/p := by
    have ha : 0 ≤ t i := by unfold t; positivity
    have hb : t (i+1) ≤ 1 := (div_le_one hp').mpr (by
      exact_mod_cast (mem_range.mp h).trans_le hj)
    have he : t (i+1)-t i = 1/p := by unfold t; push_cast; ring
    have ht : t i < t (i+1) := sub_pos.mp (he.symm ▸ one_div_pos.mpr hp')
    obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope r f ht
      (hr.mono (Icc_subset_Icc ha hb)) (fun x hx => hder x
        ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
    rw [he,div_div_eq_mul_div,div_one] at hx'
    have hh := hm x ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩ (t i) ⟨ha,ht.le.trans hb⟩
      (by rw [abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2])
    rw [hx'] at hh
    rw [← mul_div_cancel_right₀ (r (t (i+1))-r (t i)) hp'.ne',← sub_div,abs_div,
      abs_of_pos hp']
    exact div_le_div_of_nonneg_right hh hp'.le
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hi)
  rw [sum_sub_distrib,sum_range_sub (fun i => r (t i)),← sum_div,sum_const,
    card_range,nsmul_eq_mul,show t 0 = 0 by simp [t],h0,sub_zero] at hs
  refine hs.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hp',mul_comm δ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd.le

theorem interpolate {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 1)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ (s : ℕ → ℝ) (a : ℝ),
      (∀ j ≤ p, |s j-r (j/(p:ℝ))| ≤ a) →
      ∀ t ∈ Icc (0:ℝ) 1, |s ⌊p*t⌋₊ - r t| ≤ a+δ := by
  filter_upwards [modulus hr hd,eventually_gt_atTop (0:ℕ)] with p hm hp s a ha t ht
  have hp' : (0:ℝ) < p := by positivity
  let j := ⌊p*t⌋₊
  have hj : j/(p:ℝ) ≤ t := (div_le_iff₀ hp').mpr (by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hp'.le ht.1))
  have hj' : j ≤ p := by exact_mod_cast (div_le_one hp').mp (hj.trans ht.2)
  refine (abs_sub_le _ (r (j/(p:ℝ))) _).trans (add_le_add (ha j hj') ?_)
  refine hm _ ⟨by positivity,hj.trans ht.2⟩ _ ht ?_
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hj),sub_le_iff_le_add,
    ← add_div,le_div_iff₀ hp']
  linarith [show (p:ℝ)*t < (j:ℝ)+1 from Nat.lt_floor_add_one _]

theorem second {p : ℕ} (hp : 0 < p) (f g : ℕ → ℝ → ℝ) (s r : ℕ → ℝ)
    {δ L a y z : ℝ} (hl : 0 ≤ L)
    (hs : |y - drift p p f s| ≤ δ)
    (hr : |z - drift p p g r| ≤ δ)
    (ha : ∀ i ≤ p, |s i-r i| ≤ a)
    (hfg : ∀ i < p, |f i (s i) - g i (r i)| ≤ δ + L*|s i-r i|) :
    |y-z| ≤ 3*δ + L*a := by
  have hb : |drift p p f s - drift p p g r| ≤ δ + L*a := by
    rw [drift,drift,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : (0:ℝ)<p)]
    refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i hi => (hfg i (mem_range.mp hi)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (ha i (mem_range.mp hi).le) hl) δ)))
      (by positivity : (0:ℝ) ≤ p)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2,
    (abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end GaussianComparison.Quant.ScalarPath
