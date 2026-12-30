import GaussianComparison.Quant.Pilot

/-! Uniform sampling of columns without replacement. -/
namespace GaussianComparison.Quant.Sampling
open Finset Equiv
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem exchange (f : Perm I → ℝ) (σ : Perm I) :
    (𝔼 π, f π) = 𝔼 π, f (π * σ) :=
  expect_equiv (Equiv.mulRight σ).symm (by simp) (by simp)

theorem single (f : I → ℝ) (i : I) :
    (Fintype.card I : ℝ) * (𝔼 π : Perm I, f (π i)) = ∑ j, f j := by
  have hi (j : I) : (𝔼 π : Perm I, f (π i)) = 𝔼 π : Perm I, f (π j) := by
    simpa using exchange (fun π => f (π i)) (swap i j)
  calc
    _ = ∑ _j : I, 𝔼 π : Perm I, f (π i) := by simp
    _ = ∑ j, 𝔼 π : Perm I, f (π j) := sum_congr rfl fun j _ => hi j
    _ = _ := by rw [← expect_sum_comm]; simp [Equiv.sum_comp]

theorem distinct (f : I → ℝ) (hf : ∑ k, f k = 0) (i j : I) (h : i ≠ j) :
    ((Fintype.card I : ℝ)-1) * (𝔼 π : Perm I, f (π i)*f (π j)) =
      -(𝔼 π : Perm I, f (π i)^2) := by
  have hN : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have he (k : I) (hk : k ∈ univ.erase i) :
      (𝔼 π : Perm I, f (π i)*f (π j)) = 𝔼 π : Perm I, f (π i)*f (π k) := by
    simpa [swap_apply_of_ne_of_ne h (mem_erase.mp hk).1.symm] using
      exchange (fun π => f (π i)*f (π j)) (swap j k)
  have hs (π : Perm I) : ∑ k ∈ univ.erase i, f (π i)*f (π k) = -(f (π i)^2) := by
    rw [← mul_sum, sum_erase_eq_sub (mem_univ _), Equiv.sum_comp π f, hf]
    ring
  have he' := sum_congr (s₁ := univ.erase i) rfl he
  rw [sum_const, ← expect_sum_comm, nsmul_eq_mul, card_erase_of_mem (mem_univ _),
    card_univ, Nat.cast_sub hN, Nat.cast_one] at he'
  simpa only [hs, expect_neg_distrib] using he'

def segment (s : Finset I) (f : I → ℝ) (π : Perm I) := (∑ i ∈ s, f (π i)) / s.card

def factor (s : Finset I) : ℝ :=
  ((Fintype.card I : ℝ)-s.card) / (s.card * ((Fintype.card I : ℝ)-1))

theorem moment (hN : 1 < Fintype.card I) (s : Finset I) (hs : s.Nonempty)
    (f : I → ℝ) (hf : ∑ i, f i = 0) :
    (𝔼 π, segment s f π ^ 2) = factor s * ((∑ i, f i ^ 2) / Fintype.card I) := by
  let N : ℝ := Fintype.card I
  let r : ℝ := s.card
  let v := (∑ i, f i ^ 2) / N
  have h : 1 < N := by unfold N; exact_mod_cast hN
  have hr : 0 < r := by unfold r; exact_mod_cast card_pos.mpr hs
  have hn : 0 < N-1 := by linarith
  have hdiag (i : I) : (𝔼 π : Perm I, f (π i)^2) = v :=
    (eq_div_iff (show N ≠ 0 by linarith)).mpr (by rw [mul_comm]; exact single (fun j => f j^2) i)
  have hrow (i : I) (hi : i ∈ s) :
      (∑ j ∈ s, 𝔼 π : Perm I, f (π i)*f (π j)) = v + (r-1)*(-v/(N-1)) := by
    rw [← add_sum_erase s _ hi]
    simp_rw [← sq, hdiag]
    congr 1
    have hc : ((s.erase i).card : ℝ) = r-1 := by
      rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr hs), Nat.cast_one]
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j hj => ?_
    apply (eq_div_iff hn.ne').mpr
    rw [mul_comm, distinct f hf i j (mem_erase.mp hj).1.symm, hdiag]
  conv_lhs =>
    simp only [segment, div_pow]
    simp only [div_eq_mul_inv, ← expect_mul]
    lhs
    simp only [sq, sum_mul_sum, expect_sum_comm]
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  change r * (v + (r-1)*(-v/(N-1))) * (r^2)⁻¹ = (N-r)/(r*(N-1))*v
  field_simp
  ring

variable {J : Type*} [Fintype J]

/-- Column weights have mean one. Losses are in units of the common cap. -/
def pop (w f : I → ℝ) := (∑ i, w i * f i) / Fintype.card I

def dev (w f : I → ℝ) (i : I) := w i * (f i - pop w f)

def loss (s : Finset I) (w f : I → ℝ) (π : Perm I) :=
  segment s (fun i => w i * f i) π / segment s w π

def energy (w : I → ℝ) := (∑ i, w i^2) / Fintype.card I

def budget (s : Finset I) (w : I → ℝ) (x : J → I → ℝ) (π : Perm I) :=
  (segment s w π - 1)^2 + ∑ j, segment s (dev w (x j)) π ^ 2

omit [DecidableEq I] in
private theorem pop_range (hN : 1 < Fintype.card I) {w f : I → ℝ} (hw : ∀ i, 0 < w i)
    (hm : ∑ i, w i = Fintype.card I) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    pop w f ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card I)
  refine ⟨div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i).le (hf i).1) hn.le,
    (div_le_one hn).mpr ?_⟩
  exact (sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).le (hf i).2).trans_eq hm

theorem mean_budget (hN : 1 < Fintype.card I) (s : Finset I) (hs : s.Nonempty)
    {w : I → ℝ} {x : J → I → ℝ} (hw : ∀ i, 0 < w i)
    (hm : ∑ i, w i = Fintype.card I) (hx : ∀ j i, x j i ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 π, budget s w x π) ≤ (Fintype.card J + 1 : ℝ) * (factor s * energy w) := by
  have hn : 1 < (Fintype.card I : ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (Fintype.card I : ℝ) := by linarith
  have hr : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hf : 0 ≤ factor s := div_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_univ s))
    (mul_nonneg hr.le (by linarith))
  have control (f : I → ℝ) (h0 : ∑ i, f i = 0) (h2 : ∑ i, f i^2 ≤ ∑ i, w i^2) :
      (𝔼 π, segment s f π ^ 2) ≤ factor s * energy w := by
    rw [moment hN s hs f h0]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hn0.le) hf
  have den : (𝔼 π, (segment s w π - 1)^2) ≤ factor s * energy w := by
    have he (π : Perm I) : segment s w π - 1 = segment s (fun i => w i-1) π := by
      simp [segment, sum_sub_distrib, sub_div, hr.ne']
    simp_rw [he]
    refine control _ ?_ ?_
    · simp [sum_sub_distrib, hm]
    · simp only [sub_sq, sum_sub_distrib, sum_add_distrib, ← mul_sum, mul_one, one_pow,
        sum_const, card_univ, nsmul_eq_mul, hm]
      linarith
  have num (j : J) : (𝔼 π, segment s (dev w (x j)) π ^ 2) ≤ factor s * energy w := by
    refine control _ ?_ ?_
    · simp only [dev, mul_sub, sum_sub_distrib, ← sum_mul, hm, pop,
        mul_div_cancel₀ _ hn0.ne', sub_self]
    · apply sum_le_sum
      intro i _
      obtain ⟨h₁,h₂⟩ := pop_range hN hw hm (hx j)
      obtain ⟨h₃,h₄⟩ := hx j i
      rw [dev, mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      nlinarith
  unfold budget
  rw [expect_add_distrib, expect_sum_comm]
  refine (add_le_add den (sum_le_sum (fun j _ => num j))).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring
omit [DecidableEq I] in
private theorem deviation (s : Finset I) (hs : s.Nonempty) (π : Perm I)
    {w : I → ℝ} {x : J → I → ℝ} (hw : ∀ i, 0 < w i)
    (j : J) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (good : budget s w x π ≤ t^2) :
    |loss s w (x j) π - pop w (x j)| ≤ t/(1-t) := by
  have hr : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hd : 0 < segment s w π := div_pos (sum_pos (fun i _ => hw (π i)) hs) hr
  have hden : 1-t ≤ segment s w π := by
    unfold budget at good
    have h := sum_nonneg (s := univ) (fun k _ => sq_nonneg (segment s (dev w (x k)) π))
    nlinarith
  have hnum : |segment s (dev w (x j)) π| ≤ t := by
    unfold budget at good
    have h := single_le_sum (f := fun k => segment s (dev w (x k)) π ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ j)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (segment s w π-1)]
  have h : segment s w π * (loss s w (x j) π - pop w (x j)) =
      segment s (dev w (x j)) π := by
    rw [mul_sub, loss, mul_div_cancel₀ _ hd.ne']
    simp only [segment, dev, mul_sub, sum_sub_distrib, ← sum_mul, sub_div]
    ring
  rw [← h, abs_mul, abs_of_pos hd] at hnum
  rw [le_div_iff₀' (by linarith : 0 < 1-t)]
  exact (mul_le_mul_of_nonneg_right hden (abs_nonneg _)).trans hnum

/-- Probability under a uniform permutation, written as the expectation
of a failure indicator. Scores may depend on the permutation. -/
theorem finite (hN : 1 < Fintype.card I) (s u : Finset I) (hs : s.Nonempty) (hu : u.Nonempty)
    {w : I → ℝ} {x : J → I → ℝ} (hw : ∀ i, 0 < w i)
    (hm : ∑ i, w i = Fintype.card I) (hx : ∀ j i, x j i ∈ Set.Icc (0 : ℝ) 1)
    (score : Perm I → J → ℝ) (pick : Perm I → J) (e : Perm I → ℝ)
    (he : ∀ π j, |score π j - loss s w (x j) π| ≤ e π)
    (hp : ∀ π j, score π (pick π) ≤ score π j)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    let fail := {π | ∃ j, 2*e π + 4*t/(1-t) <
      loss u w (x (pick π)) π - loss u w (x j) π}
    (𝔼 π, fail.indicator (fun _ => (1 : ℝ)) π) ≤
      (Fintype.card J + 1 : ℝ)*(factor s * energy w + factor u * energy w)/t^2 := by
  classical
  intro fail
  rw [le_div_iff₀ (by positivity : 0 < t^2), expect_mul]
  have nonneg (r : Finset I) (π : Perm I) : 0 ≤ budget r w x π :=
    add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have bound (π : Perm I) : fail.indicator (fun _ => (1 : ℝ)) π * t^2 ≤
      budget s w x π + budget u w x π := by
    by_cases h : π ∈ fail
    · rw [Set.indicator_of_mem h, one_mul]
      by_contra! hsmall
      obtain ⟨j,hj⟩ := h
      have a (i : J) := abs_le.mp (deviation s hs π hw (x := x) i ht ht1
        (by linarith [nonneg u π]))
      have b (i : J) := abs_le.mp (deviation u hu π hw (x := x) i ht ht1
        (by linarith [nonneg s π]))
      rw [mul_div_assoc] at hj
      linarith [(a j).2, (a (pick π)).1, (b j).1, (b (pick π)).2,
        (abs_le.mp (he π j)).2, (abs_le.mp (he π (pick π))).1, hp π j]
    rw [Set.indicator_of_notMem h, zero_mul]
    exact add_nonneg (nonneg s π) (nonneg u π)
  refine (expect_le_expect (fun π _ => bound π)).trans ?_
  rw [expect_add_distrib, mul_add]
  exact add_le_add (mean_budget hN s hs hw hm hx) (mean_budget hN u hu hw hm hx)

/-- Restoring the common cap. The weights w are N times the energy shares. -/
theorem pilot (hN : 1 < Fintype.card I) (s u : Finset I) (hs : s.Nonempty) (hu : u.Nonempty)
    {w : I → ℝ} {x : J → I → ℝ} (hw : ∀ i, 0 < w i)
    (hm : ∑ i, w i = Fintype.card I) {B : ℝ} (hB : 0 < B)
    (hx : ∀ j i, x j i ∈ Set.Icc (0 : ℝ) B)
    (score : Perm I → J → ℝ) (pick : Perm I → J) (e : Perm I → ℝ)
    (he : ∀ π j, |score π j - loss s w (x j) π| ≤ e π)
    (hp : ∀ π j, score π (pick π) ≤ score π j)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    let fail := {π | ∃ j, 2*e π + 4*B*t/(1-t) <
      loss u w (x (pick π)) π - loss u w (x j) π}
    (𝔼 π, fail.indicator (fun _ => (1 : ℝ)) π) ≤
      (Fintype.card J + 1 : ℝ)*(factor s * energy w + factor u * energy w)/t^2 := by
  intro fail
  let y := fun j i => x j i / B
  have hy (j : J) (i : I) : y j i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hx j i).1 hB.le, (div_le_one hB).mpr (hx j i).2⟩
  have scale (r : Finset I) (j : J) (π : Perm I) :
      loss r w (y j) π = loss r w (x j) π / B := by
    simp only [loss, segment, y, ← mul_div_assoc, ← sum_div]
    ring
  have err (π : Perm I) (j : J) :
      |score π j/B - loss s w (y j) π| ≤ e π/B := by
    rw [scale, ← sub_div, abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (he π j) hB.le
  refine le_trans ?_ (finite hN s u hs hu hw hm hy (fun π j => score π j/B)
    pick (fun π => e π/B) err (fun π j => div_le_div_of_nonneg_right (hp π j) hB.le) ht ht1)
  apply expect_le_expect
  intro π _
  by_cases h : π ∈ fail
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
    obtain ⟨j,hj⟩ := h
    refine ⟨j, ?_⟩
    rw [scale, scale, ← sub_div, lt_div_iff₀ hB]
    convert hj using 1
    field_simp
  rw [Set.indicator_of_notMem h]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end
end GaussianComparison.Quant.Sampling
