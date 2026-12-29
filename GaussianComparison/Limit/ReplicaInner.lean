/- A quantitative rate gap for the inner mark, in the coordinates of HierLaplace. -/
import GaussianComparison.Limit.HierLaplace
import GaussianComparison.Limit.HierCode
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode

def hyp (a b : ℝ) := √(a^2+b^2)
def innerCost (κ B r : ℝ) (z : ℝ × ℝ) :=
  κ * hyp (√B*r + √(1-B)*z.1) (√(1-B)*z.2)
def innerRate (κ B : ℝ) (z : ℝ × ℝ) := innerCost κ B 1 z + Rrad z.1 z.2
def delta2 (z w : ℝ × ℝ) := (z.1-w.1)^2+(z.2-w.2)^2

private theorem hyp_sq (a b : ℝ) : hyp a b ^ 2 = a^2+b^2 := sq_sqrt (by positivity)
private theorem hyp_nn (a b : ℝ) : 0 ≤ hyp a b := sqrt_nonneg _

private theorem hyp_tri (a b c d : ℝ) : hyp (a+c) (b+d) ≤ hyp a b + hyp c d := by
  have hh : a*c+b*d ≤ hyp a b*hyp c d := by
    have hu : (a*c+b*d)^2 ≤ (hyp a b*hyp c d)^2 := by
      rw [mul_pow,hyp_sq,hyp_sq]
      nlinarith [sq_nonneg (a*d-b*c)]
    exact le_of_sq_le_sq hu (mul_nonneg (hyp_nn ..) (hyp_nn ..))
  apply le_of_sq_le_sq _ (add_nonneg (hyp_nn ..) (hyp_nn ..))
  rw [hyp_sq,add_sq (hyp a b),hyp_sq,hyp_sq]
  nlinarith

private theorem hyp_mid (a b c d : ℝ) : hyp ((a+c)/2) ((b+d)/2) ≤ (hyp a b+hyp c d)/2 := by
  refine le_trans (b := hyp (a+c) (b+d)/2) ?_ (div_le_div_of_nonneg_right (hyp_tri ..) (by norm_num))
  apply le_of_sq_le_sq _ (div_nonneg (hyp_nn ..) (by norm_num))
  rw [hyp_sq,div_pow (hyp _ _),hyp_sq]
  exact le_of_eq (by ring)

private theorem inner_mid {κ B : ℝ} (hk : 0 < κ) (z w : ℝ × ℝ) (hz : 0 < z.2) (hw : 0 < w.2) :
    innerRate κ B ((z.1+w.1)/2,(z.2+w.2)/2) + delta2 z w / 8 ≤
      (innerRate κ B z + innerRate κ B w)/2 := by
  have hlog : log z.2 + log w.2 ≤ 2 * log ((z.2+w.2)/2) := by
    rw [← log_mul hz.ne' hw.ne', two_mul, ← log_mul (by positivity : (z.2+w.2)/2 ≠ 0) (by positivity : (z.2+w.2)/2 ≠ 0)]
    exact log_le_log (by positivity) (by nlinarith [sq_nonneg (z.2-w.2)])
  have he : innerCost κ B 1 ((z.1+w.1)/2,(z.2+w.2)/2) ≤
      (innerCost κ B 1 z + innerCost κ B 1 w)/2 := by
    unfold innerCost
    simp only [mul_one]
    rw [show √B + √(1-B)*((z.1+w.1)/2) =
      (√B+√(1-B)*z.1+(√B+√(1-B)*w.1))/2 by ring,
      show √(1-B)*((z.2+w.2)/2) = (√(1-B)*z.2+√(1-B)*w.2)/2 by ring,← mul_add κ, mul_div_assoc κ]
    exact mul_le_mul_of_nonneg_left (hyp_mid ..) hk.le
  unfold innerRate Rrad delta2
  dsimp only
  linarith

theorem inner_gap {κ B : ℝ} (hk : 0 < κ) {z : ℝ × ℝ} (hz : 0 < z.2)
    (hmin : ∀ w : ℝ × ℝ, 0 < w.2 → innerRate κ B z ≤ innerRate κ B w)
    (w : ℝ × ℝ) (hw : 0 < w.2) :
    innerRate κ B z + delta2 z w / 4 ≤ innerRate κ B w := by
  linarith [inner_mid (B := B) hk z w hz hw,hmin ((z.1+w.1)/2,(z.2+w.2)/2)
    (by dsimp; positivity)]

theorem cost_stable {κ B r : ℝ} (hk : 0 < κ) (z : ℝ × ℝ) :
    |innerCost κ B r z - innerCost κ B 1 z| ≤ κ * √B * |r-1| := by
  have h (s t : ℝ) : innerCost κ B s z ≤ innerCost κ B t z + κ * √B * |s-t| := by
    unfold innerCost
    rw [mul_assoc κ (√B),← mul_add]
    apply mul_le_mul_of_nonneg_left _ hk.le
    have h := hyp_tri (√B*t+√(1-B)*z.1) (√(1-B)*z.2) (√B*(s-t)) 0
    simpa only [show √B*t+√(1-B)*z.1+√B*(s-t) = √B*s+√(1-B)*z.1 by ring,add_zero,
      show hyp (√B*(s-t)) 0 = √B*|s-t| by rw [hyp,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg B)]] using h
  have ht := h 1 r
  rw [abs_sub_comm] at ht
  exact abs_le.mpr ⟨by linarith,by linarith [h r 1]⟩

theorem inner_rate_eq {κ B : ℝ} (hb : B < 1) (z : ℝ × ℝ) (_hz : 0 < z.2) :
    innerRate κ B z = κ * hyp (√B + √(1-B)*z.1) (√(1-B)*z.2) +
      Rin B (√B + √(1-B)*z.1) ((√(1-B)*z.2)^2) := by
  have ht := sub_pos.mpr hb
  unfold innerRate innerCost Rin Rrad
  rw [mul_one,add_sub_cancel_left,mul_pow,mul_pow,sq_sqrt ht.le,
    mul_div_cancel_left₀ _ ht.ne',log_pow]
  push_cast
  field_simp
  ring

private theorem cost_growth {κ B : ℝ} (hk : 0 < κ) (_hb : B < 1)
    (a x : ℝ) (_hx : 0 ≤ x) :
    κ * √(1-B) / 2 * (|a|+x) - κ * √B ≤ innerCost κ B 1 (a,x) := by
  let c := √B + √(1-B)*a
  let u := √(1-B)*x
  have hc : |c| ≤ hyp c u := by
    apply le_of_sq_le_sq _ (hyp_nn ..)
    rw [sq_abs,hyp_sq]; linarith [sq_nonneg u]
  have hu : u ≤ hyp c u := by
    apply le_of_sq_le_sq _ (hyp_nn ..)
    rw [hyp_sq]; linarith [sq_nonneg c]
  have h : √(1-B)*|a| ≤ |c| + √B := by
    simpa only [c,add_sub_cancel_left,abs_mul,abs_of_nonneg (sqrt_nonneg (1-B)),
      abs_of_nonneg (sqrt_nonneg B)] using abs_sub c (√B)
  simp only [innerCost,mul_one]
  change _ ≤ κ * hyp c u
  unfold u at *
  linarith [mul_le_mul_of_nonneg_left h hk.le,mul_le_mul_of_nonneg_left hc hk.le,
    mul_le_mul_of_nonneg_left hu hk.le,mul_nonneg hk.le (sqrt_nonneg B)]

def penalty (z : ℝ × ℝ) (δ : ℝ) (w : ℝ × ℝ) := max 0 (δ - delta2 z w / 4)

theorem inner_upper_gap {κ B δ : ℝ} (hk : 0 < κ) (hb : B < 1) {z : ℝ × ℝ} (hz : 0 < z.2)
    (hmin : ∀ w : ℝ × ℝ, 0 < w.2 → innerRate κ B z ≤ innerRate κ B w) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      let Ψ := fun w => innerCost κ B 1 w + penalty z δ w
      Integrable (fun y => exp (-(n * Ψ (stR hn y)))) (gaussPi n) ∧
      ∫ y, exp (-(n * Ψ (stR hn y))) ∂gaussPi n ≤
        exp (-(n * (innerRate κ B z + δ - δ/8))) := by
  have ht := sub_pos.mpr hb
  apply radial_laplace (Ψ := fun w => innerCost κ B 1 w + penalty z δ w)
    (g := κ * √(1-B)/2) (C := κ * √B) _ (by positivity) _ _ (by positivity : 0 < δ/8)
  · unfold innerCost hyp penalty delta2; fun_prop
  · intro a x hx
    exact (cost_growth hk hb a x hx).trans (le_add_of_nonneg_right (le_max_left ..))
  intro a x hx
  have h := inner_gap hk hz hmin (a,x) hx
  unfold innerRate at *
  have h' : δ - delta2 z (a,x)/4 ≤ penalty z δ (a,x) := le_max_right ..
  dsimp only at *
  linarith

variable {n : ℕ}

def rootVec (hn : 0 < n) (r : ℝ) (i : Fin n) := if i = ⟨0,hn⟩ then √(n:ℝ)*r else 0
def innerWeight (hn : 0 < n) (κ B r : ℝ) (y : Fin n → ℝ) :=
  exp (-κ * (√n * √(hsq B (rootVec hn r) y)))

theorem weight_cost (hn : 0 < n) (κ B r : ℝ) (y : Fin n → ℝ) :
    innerWeight hn κ B r y = exp (-(n * innerCost κ B r (stR hn y))) := by
  let i : Fin n := ⟨0,hn⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : hsq B (rootVec hn r) y =
      (√B * (√n*r) + √(1-B)*y i)^2 + (√(1-B))^2 * pn2 hn y := by
    unfold hsq pn2
    rw [← add_sum_erase _ _ (Finset.mem_univ i),← add_sum_erase _ (fun j => y j ^ 2)
      (Finset.mem_univ i)]
    change _ = _ + _ * (y i ^ 2 + _ - y i ^ 2)
    rw [add_sub_cancel_left,mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    simp [rootVec,show k ≠ ⟨0,hn⟩ from (mem_erase.mp hk).1,mul_pow]
  let a := √B*r + √(1-B)*(stR hn y).1
  let b := √(1-B)*(stR hn y).2
  have he : hsq B (rootVec hn r) y = (√(n:ℝ))^2 * (a^2+b^2) := by
    have ha : √(n:ℝ)*a = √B * (√n*r) + √(1-B)*y i := by
      unfold a stR i; dsimp; field_simp
    have hb : √(n:ℝ)*b = √(1-B)*√(pn2 hn y) := by
      unfold b stR; dsimp; field_simp
    rw [hs,mul_add,← mul_pow,← mul_pow,ha,hb,mul_pow (√(1-B)),sq_sqrt (pn2_nonneg hn y)]
  unfold innerWeight
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq (sqrt_nonneg _),← mul_assoc (√(n:ℝ)),← pow_two,sq_sqrt hn'.le]
  change exp (-κ * (n * hyp a b)) = exp (-(n * (κ * hyp a b)))
  congr 1; ring

theorem inner_base_lower {κ B ε : ℝ} (hb0 : 0 ≤ B) (hb : B < 1) (hk : 0 < κ)
    (hε : 0 < ε) {z : ℝ × ℝ} (hz : 0 < z.2) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      exp (-(n * (innerRate κ B z + ε))) ≤ Zin κ B (rootVec hn 1) := by
  have ht := sub_pos.mpr hb
  rw [inner_rate_eq hb z hz]
  filter_upwards [inner_lower (c := √B + √(1-B)*z.1) hb0 hb hk hε
    (by positivity : 0 < (√(1-B)*z.2)^2)] with n h hn
  apply h
  simp [rootVec,ite_pow,sq_sqrt (Nat.cast_nonneg n)]

def outside (hn : 0 < n) (z : ℝ × ℝ) (δ : ℝ) :=
  {y | 4*δ ≤ delta2 z (stR hn y)}

theorem inner_tail {κ B δ : ℝ} (hb0 : 0 ≤ B) (hb : B < 1) (hk : 0 < κ)
    {z : ℝ × ℝ} (hz : 0 < z.2)
    (hmin : ∀ w : ℝ × ℝ, 0 < w.2 → innerRate κ B z ≤ innerRate κ B w) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (r : ℝ), κ * √B * |r-1| ≤ δ/8 →
      (∫ y in outside hn z δ, innerWeight hn κ B r y ∂gaussPi n) / Zin κ B (rootVec hn r) ≤
        exp (-(n * (δ/2))) := by
  filter_upwards [inner_upper_gap hk hb hz hmin hδ,
    inner_base_lower hb0 hb hk (by positivity : 0 < δ/8) hz] with n hu hl hn r hr
  have hn' : 0 < (n:ℝ) := by positivity
  have hi (s) : Integrable (innerWeight hn κ B s) (gaussPi n) := Zin_integrable hk _
  have hlow : exp (-(n * (innerRate κ B z + δ/4))) ≤ Zin κ B (rootVec hn r) := by
    calc
      _ = exp (-(n*(δ/8))) * exp (-(n * (innerRate κ B z + δ/8))) := by rw [← exp_add]; ring_nf
      _ ≤ exp (-(n*(δ/8))) * Zin κ B (rootVec hn 1) :=
        mul_le_mul_of_nonneg_left (hl hn) (exp_pos _).le
      _ ≤ _ := by
        change exp _ * (∫ y, innerWeight hn κ B 1 y ∂gaussPi n) ≤ _
        rw [← integral_const_mul]
        apply integral_mono ((hi 1).const_mul _) (hi r)
        intro y
        dsimp only
        rw [weight_cost,weight_cost,← exp_add,exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left
          (abs_le.mp ((cost_stable (r := r) hk (stR hn y)).trans hr)).2 hn'.le]
  have hm : MeasurableSet (outside hn z δ) := by
    have := measurable_stR hn
    unfold outside delta2
    apply measurableSet_le <;> fun_prop
  let Ψ := fun w => innerCost κ B 1 w + penalty z δ w
  rw [div_le_iff₀ ((exp_pos _).trans_le hlow),← integral_indicator hm]
  calc
    _ ≤ exp (n*(δ/8)) * ∫ y, exp (-(n*Ψ (stR hn y))) ∂gaussPi n := by
      rw [← integral_const_mul]
      apply integral_mono ((hi r).indicator hm) ((hu hn).1.const_mul _)
      intro y
      by_cases hy : y ∈ outside hn z δ
      · have ht : penalty z δ (stR hn y) = 0 := by
          change 4*δ ≤ delta2 z (stR hn y) at hy
          exact max_eq_left (by linarith)
        dsimp only
        rw [indicator_of_mem hy,weight_cost,← exp_add,exp_le_exp]
        rw [ht,add_zero]
        linarith [mul_le_mul_of_nonneg_left
          (abs_le.mp ((cost_stable (r := r) hk (stR hn y)).trans hr)).1 hn'.le]
      rw [indicator_of_notMem hy]
      positivity
    _ ≤ exp (n*(δ/8)) * exp (-(n * (innerRate κ B z + δ - δ/8))) :=
      mul_le_mul_of_nonneg_left (hu hn).2 (exp_pos _).le
    _ = exp (-(n*(δ/2))) * exp (-(n*(innerRate κ B z + δ/4))) := by
      rw [← exp_add,← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (exp_pos _).le
end GaussianComparison.Limit.Replica
