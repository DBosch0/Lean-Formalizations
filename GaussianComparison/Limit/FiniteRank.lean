/-
Paper III, `prop:finiterank` (finite-rank landscapes).

**Status: proved, no sorry.** The angular large deviations are proved directly: the law of `Uᵀ O θ₀` is
rotated to the first `m` coordinates of a uniform unit vector, written in Gaussian coordinates, bounded above
by a Chernoff bound and below by a tilted `χ²` window (`proj_upper`, `proj_lower_gauss`). Parts (b)–(c) follow from
(a), `prop_remclassq_gen` and `prop_remclass` by threshold comparisons (`thresh_chain`, `thresh_countable`).
-/
import GaussianComparison.Limit.RemClassQ
import GaussianComparison.Limit.Haar
import GaussianComparison.Limit.PureCode
import GaussianComparison.Limit.SpectralIII

open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Static GaussianComparison.Gauss
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace FiniteRank

/-! ### Sums over the first `m` coordinates -/

lemma sum_ite_lt {n m : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ) :
    ∑ k : Fin n, (if k.1 < m then f k.1 else 0) = ∑ b : Fin m, f b.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    Fin.sum_univ_eq_sum_range f m, ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma sum_ite_split {n m : ℕ} (hmn : m ≤ n) (A B : ℝ) :
    ∑ k : Fin n, (if k.1 < m then A else B) = m * A + (n - m : ℕ) * B := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : #{k : Fin n | k.1 < m} = m := by
    have := Fin.card_filter_val_lt (n := n) (m := m)
    rw [min_eq_right hmn] at this
    exact this
  have h2 : #{k : Fin n | ¬ k.1 < m} = n - m := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, h1]
  rw [h1, h2]

/-! ### The upper bound (Chernoff) -/

/-- `P(Σ_{k<m} z_k² ≥ ρ² |z|²) ≤ exp(½(n−m) log(1−ρ²) + ½ m log n + 1)`. -/
lemma proj_upper {n m : ℕ} (hmn : m < n) (hn2 : 2 ≤ n) {ρ2 : ℝ} (h0 : 0 ≤ ρ2) (h1 : ρ2 < 1) :
    (gaussPi n).real {z | ρ2 * ∑ k, z k ^ 2 ≤ ∑ k : Fin n, (if k.1 < m then z k ^ 2 else 0)} ≤
      exp ((1 / 2) * ((n - m : ℕ) : ℝ) * log (1 - ρ2) + (1 / 2) * m * log n + 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hw : 0 < 1 - ρ2 := by linarith
  set t := (1 - 1 / (n : ℝ)) / (2 * (1 - ρ2))
  have ht : 0 ≤ t := div_nonneg (by rw [sub_nonneg, div_le_one hn0]; linarith) (by positivity)
  set c : Fin n → ℝ := fun k => ρ2 - (if k.1 < m then 1 else 0)
  have h2t : 2 * t = (1 - 1 / (n : ℝ)) / (1 - ρ2) := by simp only [t]; field_simp
  have hk1 : 1 + 2 * t * (ρ2 - 1) = 1 / n := by
    rw [h2t]; field_simp; ring
  have hk2 : 1 + 2 * t * (ρ2 - 0) = (1 - ρ2 / n) / (1 - ρ2) := by
    rw [h2t]; field_simp; ring
  have hκ : ∀ k, 0 < 1 + 2 * t * c k := fun k => by
    simp only [c]; split_ifs
    · rw [hk1]; positivity
    · rw [hk2]; apply div_pos _ hw
      have : ρ2 / n < 1 := by rw [div_lt_one hn0]; linarith
      linarith
  have hch := chernoff_quad (p := n) hκ
  have hsub : {z : Fin n → ℝ | ρ2 * ∑ k, z k ^ 2 ≤ ∑ k : Fin n, (if k.1 < m then z k ^ 2 else 0)} ⊆
      {z | t * ∑ k, c k * z k ^ 2 ≤ 0} := fun z hz => by
    simp only [Set.mem_setOf_eq] at hz ⊢
    have e : ∑ k, c k * z k ^ 2 = ρ2 * ∑ k, z k ^ 2 - ∑ k : Fin n, (if k.1 < m then z k ^ 2 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c]; split_ifs <;> ring
    rw [e]; exact mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
  refine (measureReal_mono hsub).trans (hch.trans (exp_le_exp.2 ?_))
  have hsum : ∑ k, log (1 + 2 * t * c k) = m * log (1 / n) + ((n - m : ℕ) : ℝ) * log ((1 - ρ2 / n) / (1 - ρ2)) := by
    rw [← sum_ite_split hmn.le]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]; split_ifs
    · rw [hk1]
    · rw [hk2]
  rw [hsum, one_div (n : ℝ), Real.log_inv, Real.log_div (by
      have : ρ2 / n < 1 := by rw [div_lt_one hn0]; linarith
      linarith) hw.ne']
  -- `−(n−m)/2 · log(1 − ρ²/n) ≤ 1`
  have hlog : -(1 / 2 * ((n - m : ℕ) : ℝ) * log (1 - ρ2 / n)) ≤ 1 := by
    have hq : ρ2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    have hq0 : 0 ≤ ρ2 / n := by positivity
    have hl := Real.add_one_le_exp (-(2 * (ρ2 / n)))
    have hlog1 : -(2 * (ρ2 / n)) ≤ log (1 - ρ2 / n) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (x := 1 - ρ2 / n) (by linarith)
      have h4 : -(2 * (ρ2 / n)) ≤ 1 - (1 - ρ2 / n)⁻¹ := by
        rw [show 1 - (1 - ρ2 / n)⁻¹ = -(ρ2 / n) / (1 - ρ2 / n) by
          have : (n : ℝ) - ρ2 ≠ 0 := by
            have : ρ2 < n := by linarith
            linarith
          field_simp
          ring]
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
    have hnm : ((n - m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
    have hnm0 : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_nonneg _
    have : ((n - m : ℕ) : ℝ) * (ρ2 / n) ≤ 1 := by
      calc ((n - m : ℕ) : ℝ) * (ρ2 / n) ≤ n * (ρ2 / n) := mul_le_mul_of_nonneg_right hnm hq0
        _ = ρ2 := by field_simp
        _ ≤ 1 := h1.le
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hnm0]
  nlinarith

/-! ### The lower bound: the deterministic inclusion -/

/-- `(z₀/√N − a)² + S₁/N ≤ 2(32/n + 2η² + η)` on the good event. -/
lemma incl_bound {n : ℕ} (hn : 1 ≤ n) {a η z0 T S1 : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2) (hz0 : z0 ∈ Set.Icc (√n * a) (√n * a + 1))
    (hT : T ∈ Set.Icc (n * (1 - a ^ 2) * (1 - η)) (n * (1 - a ^ 2) * (1 + η))) (hS1 : 0 ≤ S1)
    (hS1T : S1 ≤ T) (hS1η : S1 ≤ η * n) :
    (z0 / √(z0 ^ 2 + T) - a) ^ 2 + S1 / (z0 ^ 2 + T) ≤ 2 * (32 / n + 2 * η ^ 2 + η) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hsn1 : 1 ≤ √(n : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hnR
  set w := 1 - a ^ 2
  have hw0 : 0 < w := by simp only [w]; nlinarith
  have hw1 : w ≤ 1 := by simp only [w]; nlinarith
  set N := z0 ^ 2 + T
  have hz00 : 0 ≤ z0 := le_trans (by positivity) hz0.1
  -- lower bound on `N`
  have hz0sq : n * a ^ 2 ≤ z0 ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hz0.1 2
    rw [mul_pow, hsn2] at this; linarith
  have hN : n * (1 - η) ≤ N := by
    have := hT.1
    simp only [N, w] at *
    nlinarith [mul_le_mul_of_nonneg_left hw1 (mul_nonneg hn0.le hη0)]
  have hN0 : 0 < N := lt_of_lt_of_le (by nlinarith) hN
  have hsN : 0 < √N := Real.sqrt_pos.2 hN0
  have hsN2 : √N ^ 2 = N := Real.sq_sqrt hN0.le
  -- `|n − N|`
  have hz0up : z0 ^ 2 ≤ n * a ^ 2 + 2 * √n * a + 1 := by
    have := pow_le_pow_left₀ hz00 hz0.2 2
    nlinarith [hsn2]
  have hnN : |(n : ℝ) - N| ≤ 2 * √n + 1 + n * η := by
    rw [abs_le]; constructor
    · have := hT.2
      simp only [N, w] at *
      nlinarith [mul_le_mul_of_nonneg_left hw1 (mul_nonneg hn0.le hη0), mul_nonneg hsn.le ha0]
    · have := hT.1
      simp only [N, w] at *
      nlinarith [mul_le_mul_of_nonneg_left hw1 (mul_nonneg hn0.le hη0), mul_nonneg hsn.le ha0]
  -- `|z₀ − a√N| ≤ 4 + √n η`
  have hdiff : |z0 - a * √N| ≤ 4 + √n * η := by
    have h1 : |z0 - a * √n| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hz0.1, hz0.2]
    have h2 : |√(n : ℝ) - √N| ≤ |(n : ℝ) - N| / √n := by
      rw [le_div_iff₀ hsn]
      have e : (n : ℝ) - N = (√n - √N) * (√n + √N) := by nlinarith [hsn2, hsN2]
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < √(n : ℝ) + √N)]
      nlinarith [abs_nonneg (√(n : ℝ) - √N)]
    have h3 : |(n : ℝ) - N| / √n ≤ 2 + 1 / √n + √n * η := by
      rw [div_le_iff₀ hsn]
      have : (2 + 1 / √(n : ℝ) + √n * η) * √n = 2 * √n + 1 + n * η := by
        field_simp; rw [hsn2]; ring
      rw [this]; exact hnN
    have h4 : 1 / √(n : ℝ) ≤ 1 := by rw [div_le_one hsn]; exact hsn1
    calc |z0 - a * √N| = |(z0 - a * √n) + a * (√n - √N)| := by ring_nf
      _ ≤ |z0 - a * √n| + |a * (√n - √N)| := abs_add_le _ _
      _ ≤ 1 + 1 * (2 + 1 + √n * η) := by
          rw [abs_mul, abs_of_nonneg ha0]
          refine add_le_add h1 (mul_le_mul ha1.le (by linarith) (abs_nonneg _) zero_le_one)
      _ = 4 + √n * η := by ring
  have hfirst : (z0 / √N - a) ^ 2 ≤ (32 + 2 * n * η ^ 2) / (n * (1 - η)) := by
    have e : z0 / √N - a = (z0 - a * √N) / √N := by field_simp
    rw [e, div_pow, hsN2]
    have hsq : (z0 - a * √N) ^ 2 ≤ 32 + 2 * n * η ^ 2 := by
      have := sq_le_sq' (abs_le.1 hdiff).1 (abs_le.1 hdiff).2
      nlinarith [sq_nonneg (4 - √(n : ℝ) * η), hsn2]
    calc (z0 - a * √N) ^ 2 / N ≤ (32 + 2 * n * η ^ 2) / N := div_le_div_of_nonneg_right hsq hN0.le
      _ ≤ (32 + 2 * n * η ^ 2) / (n * (1 - η)) :=
          div_le_div_of_nonneg_left (by positivity) (by nlinarith) hN
  have hsecond : S1 / N ≤ η * n / (n * (1 - η)) :=
    (div_le_div_of_nonneg_right hS1η hN0.le).trans (div_le_div_of_nonneg_left (by positivity) (by nlinarith) hN)
  have h1η : (1 : ℝ) / 2 ≤ 1 - η := by linarith
  have hfin : (32 + 2 * n * η ^ 2) / (n * (1 - η)) + η * n / (n * (1 - η)) = (32 / n + 2 * η ^ 2 + η) / (1 - η) := by
    have : (1 : ℝ) - η ≠ 0 := by linarith
    field_simp
  have hle : (32 / n + 2 * η ^ 2 + η) / (1 - η) ≤ 2 * (32 / n + 2 * η ^ 2 + η) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 32 / (n : ℝ) + 2 * η ^ 2 + η := by positivity
    nlinarith
  linarith

/-! ### The lower bound: Chebyshev for sums of squares -/

lemma cheb_finset {n : ℕ} (s : Finset (Fin n)) {c : ℝ} (hc : 0 < c) :
    (gaussPi n).real {y | c < |∑ k ∈ s, (y k ^ 2 - 1)|} ≤ s.card * C4 / c ^ 2 := by
  classical
  set e : Fin s.card → Fin n := fun i => (s.equivFin.symm i : Fin n)
  have he : Function.Injective e := fun i j h => s.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨hint, hval⟩ := pi_sumsq_dev (ι := Fin n) e he
  have hsum : ∀ y : Fin n → ℝ, ∑ r, (y (e r) ^ 2 - 1) = ∑ k ∈ s, (y k ^ 2 - 1) := fun y => by
    rw [← Finset.sum_coe_sort s]
    exact Equiv.sum_comp s.equivFin.symm (fun k : s => y k ^ 2 - 1)
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hint (c ^ 2)
  rw [hval] at hM
  have hsub : {y : Fin n → ℝ | c < |∑ k ∈ s, (y k ^ 2 - 1)|} ⊆
      {y | c ^ 2 ≤ (∑ r, (y (e r) ^ 2 - 1)) ^ 2} := fun y hy => by
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [hsum, ← sq_abs (∑ k ∈ s, (y k ^ 2 - 1))]
    exact pow_le_pow_left₀ hc.le hy.le 2
  rw [le_div_iff₀ (by positivity)]
  have := measureReal_mono (μ := gaussPi n) hsub
  change c ^ 2 * (Measure.pi fun _ : Fin n => gaussianReal 0 1).real _ ≤ _ at hM
  have h2 : (gaussPi n).real {y | c ^ 2 ≤ (∑ r, (y (e r) ^ 2 - 1)) ^ 2} * c ^ 2 ≤ s.card * C4 := by
    rw [mul_comm]; exact hM
  nlinarith [sq_nonneg c]

/-! ### The lower bound: index sets -/

/-- Coordinates `1 ≤ k < m`. -/
def s1 (n m : ℕ) : Finset (Fin n) := univ.filter fun k => 1 ≤ k.1 ∧ k.1 < m
/-- Coordinates `k ≥ m`. -/
def s2 (n m : ℕ) : Finset (Fin n) := univ.filter fun k => m ≤ k.1
/-- Coordinates `k ≠ 0`. -/
def s0 (n : ℕ) : Finset (Fin n) := univ.filter fun k => k.1 ≠ 0

lemma s0_eq {n m : ℕ} (hm : 1 ≤ m) : s0 n = s1 n m ∪ s2 n m := by
  ext k; simp only [s0, s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega

lemma disj_s12 (n m : ℕ) : Disjoint (s1 n m) (s2 n m) := by
  rw [Finset.disjoint_left]; intro k h1 h2
  simp only [s1, s2, Finset.mem_filter] at h1 h2; omega

lemma card_s2 {n m : ℕ} (hmn : m ≤ n) : (s2 n m).card = n - m := by
  have h := sum_ite_split hmn (0 : ℝ) 1
  simp only [mul_zero, zero_add, mul_one] at h
  have h' : ∑ k : Fin n, (if k.1 < m then (0 : ℝ) else 1) = (s2 n m).card := by
    rw [s2, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 < m
    · rw [if_pos hk, if_neg (by omega)]; simp
    · rw [if_neg hk, if_pos (by omega)]; simp
  exact_mod_cast h'.symm.trans h

lemma card_s1_le (n m : ℕ) : (s1 n m).card ≤ m := by
  have : s1 n m ⊆ univ.filter fun k : Fin n => k.1 < m := fun k hk => by
    simp only [s1, Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.2⟩
  refine (Finset.card_le_card this).trans ?_
  have := Fin.card_filter_val_lt (n := n) (m := m)
  exact this ▸ min_le_right _ _

lemma sum_split0 {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : ∑ k, f k = f ⟨0, hn⟩ + ∑ k ∈ s0 n, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k; simp only [s0, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and, ne_eq,
    Fin.ext_iff]

/-! ### The lower bound: the tilted `χ²` window -/

lemma C4_nonneg : 0 ≤ C4 := integral_nonneg fun _ => sq_nonneg _

lemma measurable_sumsq {n : ℕ} (s : Finset (Fin n)) : Measurable fun z : Fin n → ℝ => ∑ k ∈ s, z k ^ 2 :=
  Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2

/-- The `χ²` window of the coordinates `k ≠ 0`, with the coordinates `1 ≤ k < m` small. -/
def Fwin (n m : ℕ) (w η : ℝ) : Set (Fin n → ℝ) :=
  {z | ∑ k ∈ s0 n, z k ^ 2 ∈ Set.Icc (n * w * (1 - η)) (n * w * (1 + η)) ∧ ∑ k ∈ s1 n m, z k ^ 2 ≤ η * n}

lemma measurableSet_Fwin (n m : ℕ) (w η : ℝ) : MeasurableSet (Fwin n m w η) :=
  ((measurable_sumsq _) measurableSet_Icc).inter ((measurable_sumsq _) measurableSet_Iic)

set_option maxHeartbeats 800000 in
lemma F_lower {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {w η : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (hη0 : 0 < η)
    (hη : η ≤ 1 / 2) (hn1 : 4 * m ≤ η * w * n) (hn2 : 64 * C4 / (η ^ 2 * w ^ 2) ≤ n) :
    (1 / 2) * exp (((n - m : ℕ) : ℝ) / 2 * log w + (1 / w - 1) / 2 * (n * w * (1 - η) - η * n)) ≤
      (gaussPi n).real (Fwin n m w η) := by
  classical
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
  set κ : Fin n → ℝ := fun k => if m ≤ k.1 then 1 / w else 1
  have hκ : ∀ k, 0 < κ k := fun k => by simp only [κ]; split_ifs <;> positivity
  set L := exp (((n - m : ℕ) : ℝ) / 2 * log w + (1 / w - 1) / 2 * (n * w * (1 - η) - η * n))
  have hb : 0 ≤ 1 / w - 1 := by rw [sub_nonneg, le_div_iff₀ hw0]; linarith
  have hT := tilt_lower hκ (measurableSet_Fwin n m w η) (L := L) (exp_pos _).le (fun z hz => by
    have hprod : ∏ k, (κ k ^ (-(1 / 2 : ℝ)) * exp ((κ k - 1) / 2 * z k ^ 2)) =
        exp (∑ k, (if m ≤ k.1 then (1 / 2) * log w + (1 / w - 1) / 2 * z k ^ 2 else 0)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [κ]
      split_ifs
      · rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, one_div w, Real.log_inv]; ring_nf
      · simp
    rw [hprod]
    refine exp_le_exp.2 ?_
    have hs : ∑ k : Fin n, (if m ≤ k.1 then (1 / 2) * log w + (1 / w - 1) / 2 * z k ^ 2 else 0) =
        ((n - m : ℕ) : ℝ) / 2 * log w + (1 / w - 1) / 2 * ∑ k ∈ s2 n m, z k ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [show (univ.filter fun k : Fin n => m ≤ k.1) = s2 n m from rfl, card_s2 hmn.le]; ring
    rw [hs]
    have hTz := hz.1.1
    have hS1 := hz.2
    have hsplit : ∑ k ∈ s0 n, z k ^ 2 = ∑ k ∈ s1 n m, z k ^ 2 + ∑ k ∈ s2 n m, z k ^ 2 := by
      rw [s0_eq hm, Finset.sum_union (disj_s12 n m)]
    have : n * w * (1 - η) - η * n ≤ ∑ k ∈ s2 n m, z k ^ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hb])
  -- the tilted probability of the window
  have hmap := tiltPi_eq_map hκ
  have hZm : Measurable fun y : Fin n → ℝ => fun k => (√(κ k))⁻¹ * y k :=
    measurable_pi_iff.2 fun k => measurable_const.mul (measurable_pi_apply k)
  set c1 := η * w * n / 4
  set c2 := η * n / 4
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  set good := {y : Fin n → ℝ | |∑ k ∈ s1 n m, (y k ^ 2 - 1)| ≤ c1 ∧ |∑ k ∈ s2 n m, (y k ^ 2 - 1)| ≤ c2}
  have hgood : good ⊆ (fun y : Fin n → ℝ => fun k => (√(κ k))⁻¹ * y k) ⁻¹' Fwin n m w η := fun y hy => by
    have hZ : ∀ k, ((√(κ k))⁻¹ * y k) ^ 2 = (if m ≤ k.1 then w else 1) * y k ^ 2 := fun k => by
      rw [mul_pow, inv_pow, Real.sq_sqrt (hκ k).le]
      simp only [κ]; split_ifs <;> simp
    have h1 : ∑ k ∈ s1 n m, ((√(κ k))⁻¹ * y k) ^ 2 = ∑ k ∈ s1 n m, y k ^ 2 :=
      Finset.sum_congr rfl fun k hk => by
        rw [hZ]; simp only [s1, Finset.mem_filter] at hk; rw [if_neg (by omega), one_mul]
    have h2 : ∑ k ∈ s2 n m, ((√(κ k))⁻¹ * y k) ^ 2 = w * ∑ k ∈ s2 n m, y k ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by
        rw [hZ]; simp only [s2, Finset.mem_filter] at hk; rw [if_pos hk.2]
    have e1 : ∑ k ∈ s1 n m, y k ^ 2 = ∑ k ∈ s1 n m, (y k ^ 2 - 1) + (s1 n m).card := by
      rw [Finset.sum_sub_distrib]; simp
    have e2 : ∑ k ∈ s2 n m, y k ^ 2 = ∑ k ∈ s2 n m, (y k ^ 2 - 1) + (n - m : ℕ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_s2 hmn.le, nsmul_eq_mul, mul_one]; ring
    have hc1' := (abs_le.1 hy.1)
    have hc2' := (abs_le.1 hy.2)
    have hcard1 : ((s1 n m).card : ℝ) ≤ m := by exact_mod_cast card_s1_le n m
    have hnm : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hmn.le]
    have hS1 : ∑ k ∈ s1 n m, y k ^ 2 ≤ η * w * n / 2 := by
      rw [e1]; simp only [c1] at hc1'; linarith
    have hS1' : 0 ≤ ∑ k ∈ s1 n m, y k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS2 := e2
    rw [hnm] at hS2
    simp only [Set.mem_preimage, Fwin, Set.mem_setOf_eq, Set.mem_Icc]
    rw [s0_eq hm, Finset.sum_union (disj_s12 n m), h1, h2]
    simp only [c2] at hc2'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show n - m - η * n / 4 ≤ ∑ k ∈ s2 n m, y k ^ 2 by linarith) hw0.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show ∑ k ∈ s2 n m, y k ^ 2 ≤ n - m + η * n / 4 by linarith) hw0.le,
        mul_nonneg hw0.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · nlinarith [mul_le_mul_of_nonneg_left hw1 (mul_nonneg hη0.le hnR.le)]
  have hbad1 := cheb_finset (s1 n m) hc1
  have hbad2 := cheb_finset (s2 n m) hc2
  have hgc : goodᶜ ⊆ {y | c1 < |∑ k ∈ s1 n m, (y k ^ 2 - 1)|} ∪ {y | c2 < |∑ k ∈ s2 n m, (y k ^ 2 - 1)|} :=
    fun y hy => by
      simp only [good, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le] at hy
      rcases hy with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hgoodm : MeasurableSet good :=
    (measurableSet_le (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).pow_const 2).sub
      measurable_const).abs measurable_const).inter
    (measurableSet_le (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).pow_const 2).sub
      measurable_const).abs measurable_const)
  have hbad : (gaussPi n).real goodᶜ ≤ 1 / 2 := by
    refine (measureReal_mono hgc).trans ((measureReal_union_le _ _).trans ?_)
    have hcard1 : ((s1 n m).card : ℝ) ≤ n := by
      have := card_s1_le n m; exact_mod_cast this.trans hmn.le
    have hcard2 : ((s2 n m).card : ℝ) ≤ n := by
      rw [card_s2 hmn.le, Nat.cast_sub hmn.le]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hC4 := C4_nonneg
    have k1 : (s1 n m).card * C4 / c1 ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 64 * C4 ≤ n * (η ^ 2 * w ^ 2) := by
        rw [div_le_iff₀ (by positivity)] at hn2; linarith
      simp only [c1]
      nlinarith [mul_le_mul_of_nonneg_right hcard1 hC4]
    have k2 : (s2 n m).card * C4 / c2 ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 64 * C4 ≤ n * (η ^ 2 * w ^ 2) := by
        rw [div_le_iff₀ (by positivity)] at hn2; linarith
      have hw2 : n * (η ^ 2 * w ^ 2) ≤ n * η ^ 2 := by
        have : w ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hnR.le (sq_nonneg η)]
      simp only [c2]
      nlinarith [mul_le_mul_of_nonneg_right hcard2 hC4]
    linarith
  have hgood_p : 1 / 2 ≤ (gaussPi n).real good := by
    have := probReal_compl_eq_one_sub (μ := gaussPi n) hgoodm
    linarith
  have hPt : 1 / 2 ≤ (tiltPi κ).real (Fwin n m w η) := by
    rw [hmap, map_measureReal_apply hZm (measurableSet_Fwin n m w η)]
    exact hgood_p.trans (measureReal_mono hgood)
  calc (1 / 2) * L ≤ L * (tiltPi κ).real (Fwin n m w η) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hPt (exp_pos _).le
    _ ≤ _ := hT

/-! ### The lower bound in Gaussian coordinates -/

lemma gauss_interval {y0 : ℝ} (hy0 : 0 ≤ y0) :
    (√(2 * π))⁻¹ * exp (-(y0 + 1) ^ 2 / 2) ≤ (gaussianReal 0 1).real (Set.Icc y0 (y0 + 1)) := by
  rw [measureReal_def, gaussianReal_apply 0 one_ne_zero]
  have hlow : ∀ x ∈ Set.Icc y0 (y0 + 1), ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(y0 + 1) ^ 2 / 2)) ≤
      gaussianPDF 0 1 x := by
    intro x hx
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    have hx0 : 0 ≤ x := le_trans hy0 hx.1
    have : x ^ 2 ≤ (y0 + 1) ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
    linarith
  have := setLIntegral_mono' (μ := volume) measurableSet_Icc hlow
  rw [setLIntegral_const, Real.volume_Icc, show y0 + 1 - y0 = 1 by ring, ENNReal.ofReal_one, mul_one] at this
  rw [← gaussianReal_apply 0 one_ne_zero] at this ⊢
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) this
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

/-- The target event: the normalised first `m` coordinates are close to `a e₀`. -/
def target {n : ℕ} (hn : 0 < n) (m : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {z | (z ⟨0, hn⟩ / √(∑ k, z k ^ 2) - a) ^ 2 + (∑ k ∈ s1 n m, z k ^ 2) / (∑ k, z k ^ 2) ≤ b}

set_option maxHeartbeats 800000 in
lemma proj_lower_gauss {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {a η : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hn1 : 4 * m ≤ η * (1 - a ^ 2) * n)
    (hn2 : 64 * C4 / (η ^ 2 * (1 - a ^ 2) ^ 2) ≤ n) :
    exp (-(n * (-(1 / 2) * log (1 - a ^ 2) + η / (1 - a ^ 2) + 1 / √n + 3 / n))) ≤
      (gaussPi n).real (target (by omega) m a (2 * (32 / n + 2 * η ^ 2 + η))) := by
  classical
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set w := 1 - a ^ 2
  have hw0 : 0 < w := by simp only [w]; nlinarith
  have hw1 : w ≤ 1 := by simp only [w]; nlinarith
  set i0 : Fin n := ⟨0, hn⟩
  set I := Set.Icc (√(n : ℝ) * a) (√n * a + 1)
  have hF := F_lower hm hmn hw0 hw1 hη0 hη hn1 hn2
  have hI := gauss_interval (y0 := √(n : ℝ) * a) (by positivity)
  have hsplit := pi_split i0 (measurableSet_Icc : MeasurableSet I) (measurableSet_Fwin n m w η) (fun y y' hyy hy => by
    have hs0 : ∀ s : Finset (Fin n), s ⊆ s0 n → ∑ k ∈ s, y k ^ 2 = ∑ k ∈ s, y' k ^ 2 := fun s hs =>
      Finset.sum_congr rfl fun k hk => by
        have := hs hk; simp only [s0, Finset.mem_filter] at this
        rw [hyy k (fun h => this.2 (by rw [h]))]
    have h1 : s1 n m ⊆ s0 n := by rw [s0_eq hm]; exact Finset.subset_union_left
    simp only [Fwin, Set.mem_setOf_eq] at hy ⊢
    rw [← hs0 _ le_rfl, ← hs0 _ h1]; exact hy)
  have hsub : {y : Fin n → ℝ | y i0 ∈ I} ∩ Fwin n m w η ⊆ target hn m a (2 * (32 / n + 2 * η ^ 2 + η)) := by
    intro z hz
    obtain ⟨hz0, hzF⟩ := hz
    simp only [Set.mem_setOf_eq] at hz0
    simp only [target, Set.mem_setOf_eq]
    rw [sum_split0 hn]
    have hS1T : ∑ k ∈ s1 n m, z k ^ 2 ≤ ∑ k ∈ s0 n, z k ^ 2 := by
      rw [s0_eq hm, Finset.sum_union (disj_s12 n m)]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ s2 n m) => sq_nonneg (z k)]
    exact incl_bound (by omega) ha0 ha1 hη0.le hη hz0 hzF.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS1T hzF.2
  refine le_trans ?_ (measureReal_mono hsub)
  rw [hsplit]
  refine le_trans ?_ (mul_le_mul hI hF (by positivity) (measureReal_nonneg))
  -- the exponent
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnR.le
  have hpi : log (√(2 * π)) ≤ 1 := by
    rw [Real.log_sqrt (by positivity)]
    have : log (2 * π) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have := Real.pi_lt_d2
      have := Real.exp_one_gt_d9
      calc 2 * π ≤ 2 * 3.15 := by linarith
        _ ≤ 2.7182818283 ^ 2 := by norm_num
        _ ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) this.le 2
        _ = exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog2 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlogw : log w ≤ 0 := Real.log_nonpos hw0.le hw1
  have hmR : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hmn.le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [show (√(2 * π))⁻¹ * exp (-(√(n : ℝ) * a + 1) ^ 2 / 2) = exp (-(log (√(2 * π))) + -(√(n : ℝ) * a + 1) ^ 2 / 2) by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)],
    show (1 / 2 : ℝ) * exp (((n - m : ℕ) : ℝ) / 2 * log w + (1 / w - 1) / 2 * (n * w * (1 - η) - η * n)) =
      exp (-(log 2) + (((n - m : ℕ) : ℝ) / 2 * log w + (1 / w - 1) / 2 * (n * w * (1 - η) - η * n))) by
      simp only [Real.exp_add, Real.exp_neg, Real.exp_log two_pos]; ring,
    ← Real.exp_add]
  refine exp_le_exp.2 ?_
  have e1 : (1 / w - 1) * w = a ^ 2 := by
    rw [sub_mul, one_div_mul_cancel hw0.ne', one_mul]; simp only [w]; ring
  have e2 : (1 / w - 1) / 2 * (n * w * (1 - η) - η * n) = a ^ 2 * n * (1 - η) / 2 - (1 / w - 1) * η * n / 2 := by
    have : (1 / w - 1) / 2 * (n * w * (1 - η) - η * n) =
      ((1 / w - 1) * w) * n * (1 - η) / 2 - (1 / w - 1) * η * n / 2 := by ring
    rw [this, e1]
  rw [e2, hmR]
  have hsq : -(√(n : ℝ) * a + 1) ^ 2 / 2 = -(n * a ^ 2) / 2 - √n * a - 1 / 2 := by nlinarith [hsn2]
  rw [hsq]
  have ht1 : n * (1 / √(n : ℝ)) = √n := by
    rw [mul_one_div, div_eq_iff hsn.ne']; exact (Real.mul_self_sqrt hnR.le).symm
  have ht2 : n * (3 / (n : ℝ)) = 3 := by field_simp
  have ht3 : n * (η / w) = η * n / w := by ring
  have hkey : a ^ 2 / 2 + (1 / w - 1) / 2 ≤ 1 / w := by
    have : a ^ 2 ≤ 1 := by nlinarith
    have : 0 < 1 / w := by positivity
    linarith
  have F1 : a ^ 2 * n * η / 2 + (1 / w - 1) * η * n / 2 ≤ η * n / w := by
    have h0 : 0 ≤ η * n := by positivity
    have := mul_le_mul_of_nonneg_right hkey h0
    have e : (a ^ 2 / 2 + (1 / w - 1) / 2) * (η * n) = a ^ 2 * n * η / 2 + (1 / w - 1) * η * n / 2 := by ring
    have e' : 1 / w * (η * n) = η * n / w := by ring
    linarith
  have hmlog : 0 ≤ -(m / 2 * log w) := by nlinarith
  have ha1' : √(n : ℝ) * a ≤ √n := by nlinarith
  rw [mul_add, mul_add, mul_add, ht1, ht2, ht3]
  linarith

/-! ### From the uniform law on the sphere to Gaussian coordinates -/

/-- The normalised Gaussian vector. -/
def nrm {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ := fun k => z k / √(∑ i, z i ^ 2)

lemma measurable_nrm {n : ℕ} : Measurable (nrm (n := n)) := by
  unfold nrm; fun_prop

lemma unitUnif_real_eq_gauss {n : ℕ} (hn : 0 < n) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (unitUnif n).real {u | (fun k => u k 0) ∈ A} = (gaussPi n).real (nrm ⁻¹' A) := by
  have hc : Measurable fun u : Mat n 1 => fun k => u k 0 := measurable_pi_iff.2 fun k => measurable_mat_entry k 0
  have hsqn : Measurable (fun g : Fin n × Fin 1 → ℝ => sqn (Xof g)) := by
    have heq : (fun g : Fin n × Fin 1 → ℝ => sqn (Xof g)) =
        fun g => ∑ i : Fin n, ∑ j : Fin 1, g (i, j) * g (i, j) :=
      funext fun g => by simp [sqn, frob, Xof]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
  have hXof : Measurable (fun g : Fin n × Fin 1 → ℝ => Xof g) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
  have hnorm : Measurable (fun g : Fin n × Fin 1 → ℝ => (√(n : ℝ) / √(sqn (Xof g))) • Xof g) :=
    (measurable_const.div hsqn.sqrt).smul hXof
  have hGS : MeasurableSet {u : Mat n 1 | (fun k => u k 0) ∈ A} := hc hA
  rw [unitUnif, shellUnif, measureReal_def, Measure.map_apply (measurable_smul_mat _) hGS,
    Measure.map_apply hnorm ((measurable_smul_mat _) hGS), ← (mp_col0 (p := n)).map_eq,
    measureReal_def, Measure.map_apply (mp_col0 (p := n)).measurable (measurable_nrm hA)]
  congr 2
  ext g
  simp only [Set.mem_preimage, Set.mem_setOf_eq, col0]
  have hp0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : sqn (Xof g) = ∑ k, g (k, 0) ^ 2 := by simp [sqn, frob, Xof, pow_two]
  have e : (fun k => ((√(n : ℝ))⁻¹ • (√(n : ℝ) / √(sqn (Xof g))) • Xof g) k 0) = nrm (fun k => g (k, 0)) := by
    funext k
    have hsp : (√(n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
    simp only [Matrix.smul_apply, smul_eq_mul, nrm, ← hs]
    have hx : Xof g k 0 = g (k, 0) := rfl
    rw [hx]; field_simp
  rw [e]; rfl

/-! ### Rotations -/

/-- The first `m` coordinates as an `n × m` matrix with orthonormal columns. -/
def Efirst (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ := fun i a => if i.1 = a.1 then 1 else 0

lemma haar_real_eq {n : ℕ} {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) (hn : 2 ≤ n)
    {B : Set (Mat n 1)} (hB : MeasurableSet B) :
    η.real {O | O * theta0 n ∈ B} = (unitUnif n).real B := by
  have h := orbit_avg hη hn (c := fun _ => 1) measurable_const (Ψ := B.indicator 1)
    (measurable_one.indicator hB) (theta0 n)
  have := hη.prob
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
  rw [sqn_theta0 (by omega), Real.sqrt_one] at h
  simp only [one_smul] at h
  rw [lintegral_indicator_one hB] at h
  have h2 : ∫⁻ O, B.indicator 1 (O * theta0 n) ∂η = η {O | O * theta0 n ∈ B} := by
    rw [show {O : Matrix (Fin n) (Fin n) ℝ | O * theta0 n ∈ B} = (fun O => O * theta0 n) ⁻¹' B from rfl,
      ← lintegral_indicator_one ((measurable_mulVec_mat (theta0 n)) hB)]
    refine lintegral_congr fun O => ?_
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
    split_ifs <;> simp_all
  rw [h2] at h
  rw [measureReal_def, measureReal_def, h]

lemma sqn_orth_mul_left' {n k : ℕ} (O : Matrix (Fin n) (Fin n) ℝ)
    (hO : Oᵀ * O = 1) (A : Mat n k) : sqn (O * A) = sqn A := by
  simp only [sqn, frob_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Oᵀ O A, hO, Matrix.one_mul]

lemma unitUnif_real_orth {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) {B : Set (Mat n 1)}
    (hB : MeasurableSet B) : (unitUnif n).real B = (unitUnif n).real {u | Q * u ∈ B} := by
  conv_lhs => rw [← unitUnif_map_orth hQ]
  rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_mul_mat Q) hB]
  rfl

lemma Efirst_orth {n m : ℕ} (hmn : m ≤ n) : (Efirst n m)ᵀ * Efirst n m = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Efirst, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨a.1, by omega⟩]
  · simp only [ite_mul, one_mul, zero_mul, Fin.ext_iff]
    by_cases h : a.1 = b.1 <;> simp [h]
  · intro i _ hi
    have : i.1 ≠ a.1 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

/-- `(Eᵀ u)_a = u_a`. -/
lemma Efirst_T_mul_apply {n m : ℕ} (u : Mat n 1) (a : Fin m) (hmn : m ≤ n) :
    ((Efirst n m)ᵀ * u) a 0 = u ⟨a.1, by omega⟩ 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Efirst]
  rw [Finset.sum_eq_single ⟨a.1, by omega⟩]
  · simp
  · intro i _ hi
    have : i.1 ≠ a.1 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

/-- **Rotation.** Given `V` with orthonormal columns there is an orthogonal `Q` with `Vᵀ Q = Eᵀ`. -/
lemma exists_rot {n m : ℕ} (hmn : m ≤ n) (hn : 0 < n) (V : Matrix (Fin n) (Fin m) ℝ) (hV : Vᵀ * V = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ Vᵀ * Q = (Efirst n m)ᵀ := by
  obtain ⟨Q, hQ, hQE⟩ := exists_orth_map_orthonormal_cols hn (Efirst n m) V (Efirst_orth hmn) hV
  have hQo : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).1 hQ
  have hQo' : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hQ
  refine ⟨Q, hQo, ?_⟩
  have : Qᵀ * V = Efirst n m := by rw [← hQE, ← Matrix.mul_assoc, hQo, Matrix.one_mul]
  rw [← this, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma sqn_col {n : ℕ} (u : Mat n 1) : sqn u = ∑ k, u k 0 ^ 2 := by
  simp [sqn, frob, pow_two]

lemma sqn_ET {n m : ℕ} (hmn : m ≤ n) (u : Mat n 1) :
    sqn ((Efirst n m)ᵀ * u) = ∑ k : Fin n, (if k.1 < m then u k 0 ^ 2 else 0) := by
  rw [sqn_col]
  simp_rw [Efirst_T_mul_apply _ _ hmn]
  set f : ℕ → ℝ := fun i => if h : i < n then u ⟨i, h⟩ 0 ^ 2 else 0
  have e : ∑ k : Fin n, (if k.1 < m then u k 0 ^ 2 else 0) = ∑ k : Fin n, (if k.1 < m then f k.1 else 0) :=
    Finset.sum_congr rfl fun k _ => by simp only [f, dif_pos k.2]
  rw [e, sum_ite_lt hmn f]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [f, dif_pos (show a.1 < n by omega)]

lemma sum_ite_le {n m : ℕ} (u : Fin n → ℝ) : ∑ k : Fin n, (if k.1 < m then u k ^ 2 else 0) ≤ ∑ k, u k ^ 2 :=
  Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]

lemma orth_comm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.1 hQ

/-- `|Uᵀ v| ≤ |v|` for `U` with orthonormal columns. -/
lemma sqn_proj_le {n m : ℕ} (hmn : m ≤ n) (hn : 0 < n) {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    (v : Mat n 1) : sqn (Uᵀ * v) ≤ sqn v := by
  obtain ⟨Q, hQ, hUQ⟩ := exists_rot hmn hn U hU
  have : Uᵀ * v = (Efirst n m)ᵀ * (Qᵀ * v) := by
    rw [← hUQ, Matrix.mul_assoc, ← Matrix.mul_assoc Q, orth_comm hQ, Matrix.one_mul]
  rw [this, sqn_ET hmn, ← sqn_orth_mul_left' Qᵀ (by rw [Matrix.transpose_transpose]; exact orth_comm hQ) v,
    sqn_col (Qᵀ * v)]
  exact sum_ite_le (fun k => (Qᵀ * v) k 0)

/-! ### The angular probability of the model -/

/-- `c(O) = Uᵀ O θ₀`. -/
def cO {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (O : Matrix (Fin n) (Fin n) ℝ) : Fin m → ℝ :=
  fun a => (Uᵀ * O * theta0 n) a 0

lemma sqn_smul'' {n k : ℕ} (c : ℝ) (v : Mat n k) : sqn (c • v) = c ^ 2 * sqn v := by
  simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The radial retraction onto the closed unit ball. -/
def rball {m : ℕ} (c : Fin m → ℝ) : Fin m → ℝ := (max 1 √(c ⬝ᵥ c))⁻¹ • c

lemma continuous_rball {m : ℕ} : Continuous (rball (m := m)) := by
  unfold rball
  refine Continuous.smul (Continuous.inv₀ (continuous_const.max
    (Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id))) fun c => ?_) continuous_id
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

lemma rball_mem {m : ℕ} (c : Fin m → ℝ) : rball c ⬝ᵥ rball c ≤ 1 := by
  unfold rball
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have h1 : (1 : ℝ) ≤ max 1 √(c ⬝ᵥ c) := le_max_left _ _
  have hc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)
  have h2 : c ⬝ᵥ c ≤ (max 1 √(c ⬝ᵥ c)) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 √(c ⬝ᵥ c)) 2
    rwa [Real.sq_sqrt hc] at this
  have hM : 0 < max 1 √(c ⬝ᵥ c) := lt_of_lt_of_le one_pos h1
  calc (max 1 √(c ⬝ᵥ c))⁻¹ * (max 1 √(c ⬝ᵥ c))⁻¹ * (c ⬝ᵥ c) = c ⬝ᵥ c / (max 1 √(c ⬝ᵥ c)) ^ 2 := by
        field_simp
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h2

lemma rball_eq {m : ℕ} {c : Fin m → ℝ} (h : c ⬝ᵥ c ≤ 1) : rball c = c := by
  unfold rball
  have : √(c ⬝ᵥ c) ≤ 1 := by rw [Real.sqrt_le_one]; exact h
  rw [max_eq_left this, inv_one, one_smul]

lemma aemeas_F {n m : ℕ} (hmn : m ≤ n) (hn : 0 < n) {φ : ℝ → (Fin m → ℝ) → ℝ}
    (hφ : ∀ r > 0, ContinuousOn (φ r) {c | c ⬝ᵥ c ≤ 1}) {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) (Φ0 : ℝ) :
    AEMeasurable (fun (O : Matrix (Fin n) (Fin n) ℝ) (y : Mat n 1) => if y = 0 then Φ0 else
      (n : ℝ) * φ (sqn y / n) (fun a => (Uᵀ * O * y) a 0 / √(sqn y))) η := by
  refine ⟨fun O y => if y = 0 then Φ0 else
      (n : ℝ) * φ (sqn y / n) (rball fun a => (Uᵀ * O * y) a 0 / √(sqn y)), ?_, ?_⟩
  · refine measurable_pi_iff.2 fun y => ?_
    by_cases hy : y = 0
    · simp only [hy, if_true]; exact measurable_const
    · simp only [hy, if_false]
      have hr : 0 < sqn y / n := by
        have : 0 < sqn y := by
          rcases (sqn_nonneg' y).lt_or_eq with h | h
          · exact h
          · exfalso; apply hy
            ext i j
            have hle := Finset.single_le_sum (f := fun i => ∑ j, y i j * y i j)
              (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
            have hle2 := Finset.single_le_sum (f := fun j => y i j * y i j)
              (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
            simp only [sqn, frob] at h
            have : y i j * y i j = 0 := by linarith [mul_self_nonneg (y i j)]
            simpa using this
        positivity
      have hc : Continuous fun O : Matrix (Fin n) (Fin n) ℝ =>
          rball fun a => (Uᵀ * O * y) a 0 / √(sqn y) :=
        continuous_rball.comp (continuous_pi fun a => by fun_prop)
      have := (hφ _ hr).comp_continuous hc (fun O => rball_mem _)
      exact (continuous_const.mul this).measurable
  · filter_upwards [hη.supp] with O hO
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy, if_false]
      congr 2
      refine (rball_eq ?_).symm
      have hs : 0 ≤ sqn y := sqn_nonneg' y
      have e : (fun a => (Uᵀ * O * y) a 0 / √(sqn y)) ⬝ᵥ (fun a => (Uᵀ * O * y) a 0 / √(sqn y)) =
          sqn (Uᵀ * (O * y)) / sqn y := by
        rw [sqn_col (Uᵀ * (O * y)), ← Matrix.mul_assoc, Finset.sum_div]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← pow_two, div_pow, Real.sq_sqrt hs]
      rw [e]
      have h1 := sqn_proj_le hmn hn hU (O * y)
      rw [sqn_orth_mul_left' O ((mem_orthogonalGroup_iff' _ _).1 hO)] at h1
      rcases hs.lt_or_eq with h | h
      · rw [div_le_one h]; exact h1
      · rw [← h, div_zero]; exact zero_le_one

lemma psi_eq {n m : ℕ} (hn : 0 < n) {φ : ℝ → (Fin m → ℝ) → ℝ} {U : Matrix (Fin n) (Fin m) ℝ}
    {η : Measure (Matrix (Fin n) (Fin n) ℝ)} {Φ0 : ℝ} {ν : Measure (Mat n 1 → ℝ)}
    (hν : ν = η.map fun O y => if y = 0 then Φ0 else
      (n : ℝ) * φ (sqn y / n) (fun a => (Uᵀ * O * y) a 0 / √(sqn y)))
    (hF : AEMeasurable (fun (O : Matrix (Fin n) (Fin n) ℝ) (y : Mat n 1) => if y = 0 then Φ0 else
      (n : ℝ) * φ (sqn y / n) (fun a => (Uᵀ * O * y) a 0 / √(sqn y))) η) {r x : ℝ} (hr : 0 < r) :
    psiN ν x r = η.real {O | φ r (cO U O) ≤ x} := by
  set F : Matrix (Fin n) (Fin n) ℝ → Mat n 1 → ℝ := fun O y => if y = 0 then Φ0 else
      (n : ℝ) * φ (sqn y / n) (fun a => (Uᵀ * O * y) a 0 / √(sqn y))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set y0 : Mat n 1 := √(r * n) • theta0 n
  have hsy : sqn y0 = r * n := by
    rw [sqn_smul'', sqn_theta0 hn, Real.sq_sqrt (by positivity), mul_one]
  have hy0 : y0 ≠ 0 := fun h => by
    have : sqn y0 = 0 := by rw [h]; simp [sqn, frob]
    rw [hsy] at this; have : 0 < r * n := by positivity
    linarith
  rw [psiN, hν, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hF (measurableSet_le (measurable_pi_apply y0) measurable_const)]
  congr 2
  ext O
  simp only [Set.mem_preimage, Set.mem_setOf_eq, F, if_neg hy0]
  have h1 : sqn y0 / n = r := by rw [hsy]; field_simp
  have h2 : (fun a => (Uᵀ * O * y0) a 0 / √(sqn y0)) = cO U O := by
    funext a
    have hs : 0 < √(r * n) := Real.sqrt_pos.2 (by positivity)
    simp only [y0, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hsy, cO]
    field_simp
  rw [h1, h2, mul_comm x]
  exact mul_le_mul_iff_of_pos_left hnR

/-- `|c(O)|² = |Uᵀ O θ₀|²`, at most `1` for orthogonal `O`. -/
lemma cO_dot {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (O : Matrix (Fin n) (Fin n) ℝ) :
    cO U O ⬝ᵥ cO U O = sqn (Uᵀ * (O * theta0 n)) := by
  rw [sqn_col, ← Matrix.mul_assoc]
  simp [cO, dotProduct, pow_two]

lemma cO_ball {n m : ℕ} (hmn : m ≤ n) (hn : 0 < n) {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthogonalGroup (Fin n) ℝ) : cO U O ⬝ᵥ cO U O ≤ 1 := by
  rw [cO_dot]
  refine (sqn_proj_le hmn hn hU _).trans (le_of_eq ?_)
  rw [sqn_orth_mul_left' O ((mem_orthogonalGroup_iff' _ _).1 hO), sqn_theta0 hn]

lemma nrm_sq {n : ℕ} (z : Fin n → ℝ) (k : Fin n) : nrm z k ^ 2 = z k ^ 2 / ∑ i, z i ^ 2 := by
  rw [nrm, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (z i))]

lemma measurable_UT {n m : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) : Measurable fun v : Mat n 1 => Uᵀ * v :=
  (continuous_const.matrix_mul continuous_id).measurable

/-- **Upper bound at fixed `n`.** -/
lemma psi_upper {n m : ℕ} (hn2 : 2 ≤ n) (hmn : m < n) {U : Matrix (Fin n) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) (φ : ℝ → (Fin m → ℝ) → ℝ) (r x : ℝ)
    {ρ2 : ℝ} (h0 : 0 ≤ ρ2) (h1 : ρ2 < 1) (hK : ∀ c : Fin m → ℝ, c ⬝ᵥ c ≤ 1 → φ r c ≤ x → ρ2 ≤ c ⬝ᵥ c) :
    η.real {O | φ r (cO U O) ≤ x} ≤
      exp ((1 / 2) * ((n - m : ℕ) : ℝ) * log (1 - ρ2) + (1 / 2) * m * log n + 1) := by
  have hn : 0 < n := by omega
  have := hη.prob
  set Bup : Set (Mat n 1) := {v | ρ2 * sqn v ≤ sqn (Uᵀ * v)}
  have hBm : MeasurableSet Bup :=
    measurableSet_le (measurable_const.mul measurable_sqn') (measurable_sqn'.comp (measurable_UT U))
  have hae : {O | φ r (cO U O) ≤ x} ≤ᵐ[η] {O | O * theta0 n ∈ Bup} := by
    filter_upwards [hη.supp] with O hO hφ
    have hb := cO_ball hmn.le hn hU hO
    have := hK _ hb hφ
    simp only [Bup, Set.mem_setOf_eq]
    rw [sqn_orth_mul_left' O ((mem_orthogonalGroup_iff' _ _).1 hO), sqn_theta0 hn, mul_one, ← cO_dot]
    exact this
  have s1 : η.real {O | φ r (cO U O) ≤ x} ≤ η.real {O | O * theta0 n ∈ Bup} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  refine s1.trans ?_
  rw [haar_real_eq hη hn2 hBm]
  obtain ⟨Q, hQ, hUQ⟩ := exists_rot hmn.le hn U hU
  rw [unitUnif_real_orth hQ hBm]
  set Aup : Set (Fin n → ℝ) := {w | ρ2 * ∑ k, w k ^ 2 ≤ ∑ k : Fin n, (if k.1 < m then w k ^ 2 else 0)}
  have hAm : MeasurableSet Aup := by
    refine measurableSet_le (by fun_prop) (Finset.measurable_sum _ fun k _ => ?_)
    by_cases h : k.1 < m
    · simp only [h, ite_true]; exact (measurable_pi_apply k).pow_const 2
    · simp only [h, ite_false]; exact measurable_const
  have e : {u : Mat n 1 | Q * u ∈ Bup} = {u | (fun k => u k 0) ∈ Aup} := by
    ext u
    simp only [Bup, Aup, Set.mem_setOf_eq]
    rw [sqn_orth_mul_left' Q hQ, ← Matrix.mul_assoc, hUQ, sqn_ET hmn.le, sqn_col]
  rw [e, unitUnif_real_eq_gauss hn hAm]
  refine le_trans (measureReal_mono fun z hz => ?_) (proj_upper hmn hn2 h0 h1)
  simp only [Set.mem_preimage, Aup, Set.mem_setOf_eq, nrm_sq] at hz
  simp only [Set.mem_setOf_eq]
  set S := ∑ i, z i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  rcases hS.lt_or_eq with hS0 | hS0
  · have e1 : ∑ k, z k ^ 2 / S = 1 := by rw [← Finset.sum_div, div_self hS0.ne']
    have e2 : ∑ k : Fin n, (if k.1 < m then z k ^ 2 / S else 0) =
        (∑ k : Fin n, (if k.1 < m then z k ^ 2 else 0)) / S := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [e1, e2, le_div_iff₀ hS0, mul_one] at hz
    exact hz
  · rw [← hS0, mul_zero]
    exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]

lemma theta0_apply {m : ℕ} (b : Fin m) (j : Fin 1) : theta0 m b j = if b.1 = 0 then 1 else 0 := rfl

lemma sqn_ET_sub {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (u : Mat n 1) (a : ℝ) :
    sqn ((Efirst n m)ᵀ * u - a • theta0 m) = (u ⟨0, by omega⟩ 0 - a) ^ 2 + ∑ k ∈ s1 n m, u k 0 ^ 2 := by
  classical
  have hn : 0 < n := by omega
  rw [sqn_col]
  set g : ℕ → ℝ := fun i => if h : i < n then (u ⟨i, h⟩ 0 - a * (if i = 0 then 1 else 0)) ^ 2 else 0
  have e1 : ∑ b : Fin m, ((Efirst n m)ᵀ * u - a • theta0 m) b 0 ^ 2 = ∑ b : Fin m, g b.1 :=
    Finset.sum_congr rfl fun b _ => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Efirst_T_mul_apply _ _ hmn, theta0_apply, g,
        dif_pos (show b.1 < n by omega)]
  rw [e1, ← sum_ite_lt hmn g, sum_split0 hn]
  have e2 : (if (⟨0, hn⟩ : Fin n).1 < m then g (⟨0, hn⟩ : Fin n).1 else 0) = (u ⟨0, hn⟩ 0 - a) ^ 2 := by
    simp only [show (0 : ℕ) < m by omega, ite_true, g, dif_pos hn, mul_one]
  rw [e2]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun k hk => ?_
  · ext k; simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · simp only [s1, Finset.mem_filter] at hk
    simp only [g, dif_pos k.2, if_neg (show k.1 ≠ 0 by omega), mul_zero, sub_zero]

/-- **Lower bound at fixed `n`.** -/
lemma psi_lower {n m : ℕ} (hn2 : 2 ≤ n) (hm : 1 ≤ m) (hmn : m < n) {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) (φ : ℝ → (Fin m → ℝ) → ℝ)
    (r x' : ℝ) (c0 : Fin m → ℝ) (b : ℝ)
    (hclose : ∀ c : Fin m → ℝ, c ⬝ᵥ c ≤ 1 → ∑ a, (c a - c0 a) ^ 2 ≤ b → φ r c ≤ x') :
    (gaussPi n).real (target (by omega) m √(c0 ⬝ᵥ c0) b) ≤ η.real {O | φ r (cO U O) ≤ x'} := by
  have hn : 0 < n := by omega
  have := hη.prob
  set Blow : Set (Mat n 1) := {v | ∑ a, ((Uᵀ * v) a 0 - c0 a) ^ 2 ≤ b}
  have hBm : MeasurableSet Blow := by
    refine measurableSet_le (Finset.measurable_sum _ fun a _ => ?_) measurable_const
    exact (((measurable_mat_entry a 0).comp (measurable_UT U)).sub measurable_const).pow_const 2
  have hae : {O | O * theta0 n ∈ Blow} ≤ᵐ[η] {O | φ r (cO U O) ≤ x'} := by
    filter_upwards [hη.supp] with O hO hB
    refine hclose _ (cO_ball hmn.le hn hU hO) ?_
    simp only [Blow, Set.mem_setOf_eq, ← Matrix.mul_assoc] at hB
    exact hB
  have s1' : η.real {O | O * theta0 n ∈ Blow} ≤ η.real {O | φ r (cO U O) ≤ x'} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  refine le_trans ?_ s1'
  rw [haar_real_eq hη hn2 hBm]
  -- the rotation `R` of `ℝ^m` with `c₀ = a R e₀`
  set a := √(c0 ⬝ᵥ c0)
  have hc0 : 0 ≤ c0 ⬝ᵥ c0 := Finset.sum_nonneg fun i _ => mul_self_nonneg (c0 i)
  obtain ⟨R, hR, hRc⟩ : ∃ R : Matrix (Fin m) (Fin m) ℝ, Rᵀ * R = 1 ∧ ∀ i, c0 i = a * R i ⟨0, by omega⟩ := by
    rcases hc0.lt_or_eq with hpos | hzero
    · have ha : 0 < a := Real.sqrt_pos.2 hpos
      set C : Mat m 1 := Matrix.of fun i _ => c0 i / a
      have hC : Cᵀ * C = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Matrix.of_apply, Matrix.one_apply,
          Subsingleton.elim i j, ite_true]
        rw [show ∑ x, c0 x / a * (c0 x / a) = (c0 ⬝ᵥ c0) / a ^ 2 by
          simp only [dotProduct]; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by ring]
        rw [Real.sq_sqrt hc0, div_self hpos.ne']
      have hT : (theta0 m)ᵀ * theta0 m = 1 := by
        ext i j
        have := sqn_theta0 (n := m) (by omega)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Subsingleton.elim i j, ite_true]
        rw [sqn_col] at this
        rw [← this]; exact Finset.sum_congr rfl fun x _ => by rw [Subsingleton.elim j 0]; ring
      obtain ⟨R, hRo, hRT⟩ := exists_orth_map_orthonormal_cols (by omega) (theta0 m) C hT hC
      refine ⟨R, (mem_orthogonalGroup_iff' _ _).1 hRo, fun i => ?_⟩
      have := congrFun (congrFun hRT i) 0
      simp only [Matrix.mul_apply, theta0_apply, C, Matrix.of_apply, mul_ite, mul_one, mul_zero] at this
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero] at this
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun x hx hne => by
          simp only [Finset.mem_filter] at hx; exact absurd (Fin.ext hx.2) hne)
        (fun h => absurd (by simp) h)] at this
      field_simp at this
      linarith
    · refine ⟨1, by simp, fun i => ?_⟩
      have h0 : c0 = 0 := by
        funext i
        have hle := Finset.single_le_sum (f := fun i => c0 i * c0 i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ i)
        simp only [dotProduct] at hzero
        simp only [Pi.zero_apply]
        nlinarith [mul_self_nonneg (c0 i)]
      simp [a, h0]
  -- the rotation `Q` of `ℝ^n` with `Uᵀ Q = R Eᵀ`
  have hV : (U * R)ᵀ * (U * R) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hR]
  obtain ⟨Q, hQ, hVQ⟩ := exists_rot hmn.le hn (U * R) hV
  have hUQ : Uᵀ * Q = R * (Efirst n m)ᵀ := by
    rw [← hVQ, Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, orth_comm hR, Matrix.one_mul]
  rw [unitUnif_real_orth hQ hBm]
  set Alow : Set (Fin n → ℝ) := {w | (w ⟨0, hn⟩ - a) ^ 2 + ∑ k ∈ s1 n m, w k ^ 2 ≤ b}
  have hAm : MeasurableSet Alow :=
    measurableSet_le (by
      refine Measurable.add (((measurable_pi_apply _).sub measurable_const).pow_const 2)
        (Finset.measurable_sum (s1 n m) fun k _ => (measurable_pi_apply k).pow_const 2)) measurable_const
  have e : {u : Mat n 1 | Q * u ∈ Blow} = {u | (fun k => u k 0) ∈ Alow} := by
    ext u
    simp only [Blow, Alow, Set.mem_setOf_eq]
    have hW : ∀ i, (Uᵀ * (Q * u)) i 0 - c0 i = (R * ((Efirst n m)ᵀ * u - a • theta0 m)) i 0 := by
      intro i
      rw [← Matrix.mul_assoc, hUQ, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_smul,
        Matrix.smul_apply, hRc i, smul_eq_mul]
      congr 2
      simp only [Matrix.mul_apply, theta0_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_eq_single ⟨0, by omega⟩ (fun x hx hne => by
          simp only [Finset.mem_filter] at hx; exact absurd (Fin.ext hx.2) hne) (fun h => absurd (by simp) h)]
    simp_rw [hW]
    rw [← sqn_col (R * ((Efirst n m)ᵀ * u - a • theta0 m)), sqn_orth_mul_left' R hR, sqn_ET_sub hm hmn.le]
  rw [e, unitUnif_real_eq_gauss hn hAm]
  refine measureReal_mono fun z hz => ?_
  simp only [target, Set.mem_setOf_eq] at hz
  simp only [Set.mem_preimage, Alow, Set.mem_setOf_eq, nrm_sq]
  rw [← Finset.sum_div]
  exact hz

/-! ### Asymptotics -/

lemma ereal_div_lt {α z : ℝ} (hα : 0 < α) {I : EReal} (h : (z : EReal) < (α : EReal) * I) :
    ((z / α : ℝ) : EReal) < I := by
  induction I using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hα] at h; exact absurd h (not_lt_bot)
  | top => exact EReal.coe_lt_top _
  | coe i =>
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at h
    exact EReal.coe_lt_coe_iff.2 (by rw [div_lt_iff₀ hα]; linarith)

lemma ereal_lt_div {α z : ℝ} (hα : 0 < α) {I : EReal} (h : (α : EReal) * I < (z : EReal)) :
    I < ((z / α : ℝ) : EReal) := by
  induction I using EReal.rec with
  | bot => exact EReal.bot_lt_coe _
  | top => rw [EReal.coe_mul_top_of_pos hα] at h; exact absurd h (not_lt.2 le_top)
  | coe i =>
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at h
    exact EReal.coe_lt_coe_iff.2 (by rw [lt_div_iff₀ hα]; linarith)

variable {α : ℝ} {n p : ℕ → ℕ}

lemma tendsto_p_real (hs : Sizes α n p) : Tendsto (fun j => (p j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hs.tend

lemma log_n_div_p (hα : 0 < α) (hs : Sizes α n p) : Tendsto (fun j => log (n j) / p j) atTop (𝓝 0) := by
  have hpR := tendsto_p_real hs
  have hup : Tendsto (fun j => 2 * √((n j : ℝ) / p j) / √(p j : ℝ)) atTop (𝓝 0) :=
    (hs.ratio.sqrt.const_mul 2).div_atTop (tendsto_sqrt_atTop.comp hpR)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun j => ?_) (fun j => ?_)
  · have h1 : (1 : ℝ) ≤ n j := by exact_mod_cast (hs.pos j).1
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
  · have hn : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
    have hp : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
    have hl : log (n j) ≤ 2 * √(n j : ℝ) := by
      have := Real.log_le_rpow_div hn (by norm_num : (0 : ℝ) < 1 / 2)
      rwa [← Real.sqrt_eq_rpow, div_div_eq_mul_div, div_one, mul_comm] at this
    have e : 2 * √((n j : ℝ) / p j) / √(p j : ℝ) = 2 * √(n j : ℝ) / p j := by
      rw [Real.sqrt_div' _ hp.le, mul_div_assoc, div_div, Real.mul_self_sqrt hp.le, mul_div_assoc]
    rw [e]
    exact div_le_div_of_nonneg_right hl hp.le

lemma rate_tend (hα : 0 < α) (hs : Sizes α n p) {m : ℕ} (hnm : ∀ j, m ≤ n j) (L : ℝ) :
    Tendsto (fun j => ((((n j - m : ℕ) : ℝ)) * L - m / 2 * log (n j) - 1) / p j) atTop (𝓝 (α * L)) := by
  have hpR := tendsto_p_real hs
  have e : (fun j => ((((n j - m : ℕ) : ℝ)) * L - m / 2 * log (n j) - 1) / p j) =
      fun j => ((n j : ℝ) / p j) * L - (m * L + 1) / p j - m / 2 * (log (n j) / p j) := by
    funext j
    have hp : (p j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).2).ne'
    rw [Nat.cast_sub (hnm j)]
    field_simp
    ring
  rw [e]
  have h1 := hs.ratio.mul_const L
  have h2 : Tendsto (fun j => ((m : ℝ) * L + 1) / p j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpR
  have h3 := (log_n_div_p hα hs).const_mul ((m : ℝ) / 2)
  have := (h1.sub h2).sub h3
  simpa using this

lemma negLogRate_ge {q : ℝ} {pp : ℕ} (hp : 0 < pp) {B : ℝ} (hq : q ≤ exp (-B)) :
    ((B / pp : ℝ) : EReal) ≤ negLogRate q pp := by
  unfold negLogRate
  split_ifs with h
  · exact le_top
  · push Not at h
    refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have := Real.log_le_log h hq
    rw [Real.log_exp] at this
    linarith

lemma negLogRate_le {q : ℝ} {pp : ℕ} (hp : 0 < pp) {B : ℝ} (hq : exp (-B) ≤ q) :
    negLogRate q pp ≤ ((B / pp : ℝ) : EReal) := by
  unfold negLogRate
  have hq0 : 0 < q := lt_of_lt_of_le (exp_pos _) hq
  rw [if_neg (not_le.2 hq0)]
  refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have := Real.log_le_log (exp_pos _) hq
  rw [Real.log_exp] at this
  linarith

/-! ### Part (a) -/

lemma Cball_of_lt {m : ℕ} {c : Fin m → ℝ} {L : ℝ} (hL : 0 < L) (h : (L : EReal) < Cball c) :
    1 - exp (-2 * L) < c ⬝ᵥ c := by
  unfold Cball at h
  split_ifs at h with hc
  · rw [EReal.coe_lt_coe_iff] at h
    have h1 : 0 < 1 - c ⬝ᵥ c := by linarith
    have : log (1 - c ⬝ᵥ c) < -2 * L := by linarith
    have := (Real.log_lt_iff_lt_exp h1).1 this
    linarith
  · push Not at hc
    have := exp_pos (-2 * L)
    linarith

/-- `j(x, r) ≤ J⁻(x, r)`. -/
lemma fr_upper (hα : 0 < α) (hs : Sizes α n p) {m : ℕ} (hnm : ∀ j, m + 3 ≤ n j)
    {U : ∀ j, Matrix (Fin (n j)) (Fin m) ℝ} (hU : ∀ j, (U j)ᵀ * U j = 1)
    {η : ∀ j, Measure (Matrix (Fin (n j)) (Fin (n j)) ℝ)} (hη : ∀ j, IsHaarO (n j) (η j))
    (φ : ℝ → (Fin m → ℝ) → ℝ) {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)} (r x : ℝ)
    (hψ : ∀ j, psiN (ν j) x r = (η j).real {O | φ r (cO (U j) O) ≤ x}) :
    jfr α φ x r ≤ Jm p ν x r := by
  have hψ1 : ∀ j, psiN (ν j) x r ≤ 1 := fun j => by
    have := (hη j).prob; rw [hψ j]; exact measureReal_le_one
  unfold jfr Jm
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  by_cases hz0 : z ≤ 0
  · refine le_trans (EReal.coe_le_coe_iff.2 hz0) ?_
    exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun j => by
      simpa using negLogRate_nonneg (p := p j) (hψ1 j))
  push Not at hz0
  have hI := ereal_div_lt hα hz
  obtain ⟨L, hL1, hL2⟩ := EReal.lt_iff_exists_real_btwn.1 hI
  rw [EReal.coe_lt_coe_iff] at hL1
  have hzL : z < α * L := by rwa [div_lt_iff₀ hα, mul_comm] at hL1
  have hL0 : 0 < L := lt_trans (div_pos hz0 hα) hL1
  set ρ2 := 1 - exp (-2 * L)
  have hρ0 : 0 ≤ ρ2 := by
    have : exp (-2 * L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simp only [ρ2]; linarith
  have hρ1 : ρ2 < 1 := by have := exp_pos (-2 * L); simp only [ρ2]; linarith
  have hK : ∀ c : Fin m → ℝ, c ⬝ᵥ c ≤ 1 → φ r c ≤ x → ρ2 ≤ c ⬝ᵥ c := fun c hc hφc =>
    (Cball_of_lt hL0 (lt_of_lt_of_le hL2 (iInf₂_le (f := fun c (_ : c ∈ {c : Fin m → ℝ | c ⬝ᵥ c ≤ 1 ∧ φ r c ≤ x}) =>
      Cball c) c ⟨hc, hφc⟩))).le
  have hlogρ : log (1 - ρ2) = -2 * L := by simp only [ρ2, sub_sub_cancel, Real.log_exp]
  have hev := (rate_tend hα hs (m := m) (fun j => by have := hnm j; omega) L).eventually (lt_mem_nhds hzL)
  refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun j hj => ?_)
  have hp : 0 < p j := (hs.pos j).2
  have hup := psi_upper (by have := hnm j; omega) (by have := hnm j; omega) (hU j) (hη j) φ r x hρ0 hρ1 hK
  rw [← hψ j, hlogρ] at hup
  have hB := negLogRate_ge (q := psiN (ν j) x r) hp (B := (((n j - m : ℕ) : ℝ)) * L - m / 2 * log (n j) - 1)
    (le_trans hup (le_of_eq (by congr 1; ring)))
  exact le_trans (EReal.coe_le_coe_iff.2 hj.le) hB

lemma target_mono {n : ℕ} (hn : 0 < n) (m : ℕ) (a : ℝ) {b b' : ℝ} (h : b ≤ b') :
    target hn m a b ⊆ target hn m a b' := fun z hz => le_trans hz h

/-- `J⁺(x', r) ≤ j(x, r)` for `x < x'`. -/
lemma fr_lower (hα : 0 < α) (hs : Sizes α n p) {m : ℕ} (hnm : ∀ j, m + 3 ≤ n j)
    {U : ∀ j, Matrix (Fin (n j)) (Fin m) ℝ} (hU : ∀ j, (U j)ᵀ * U j = 1)
    {η : ∀ j, Measure (Matrix (Fin (n j)) (Fin (n j)) ℝ)} (hη : ∀ j, IsHaarO (n j) (η j))
    (φ : ℝ → (Fin m → ℝ) → ℝ) {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)} {r x x' : ℝ} (hr : 0 < r)
    (hφ : ContinuousOn (φ r) {c | c ⬝ᵥ c ≤ 1}) (hxx : x < x')
    (hψ : ∀ j, psiN (ν j) x' r = (η j).real {O | φ r (cO (U j) O) ≤ x'}) :
    Jp p ν x' r ≤ jfr α φ x r := by
  unfold jfr Jp
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hI := ereal_lt_div hα hz
  obtain ⟨c0, hc0⟩ := iInf_lt_iff.1 hI
  obtain ⟨⟨hc0b, hc0φ⟩, hc0'⟩ := iInf_lt_iff.1 hc0
  have hc1 : c0 ⬝ᵥ c0 < 1 := by
    by_contra h
    simp only [Cball, if_neg h] at hc0'
    exact not_top_lt hc0'
  set C0 := -(1 / 2) * log (1 - c0 ⬝ᵥ c0)
  have hC0 : C0 < z / α := by
    simp only [Cball, if_pos hc1] at hc0'
    exact EReal.coe_lt_coe_iff.1 hc0'
  have hw : 0 < 1 - c0 ⬝ᵥ c0 := by linarith
  have hC00 : 0 ≤ C0 := by
    have : log (1 - c0 ⬝ᵥ c0) ≤ 0 := Real.log_nonpos hw.le (by
      have : 0 ≤ c0 ⬝ᵥ c0 := Finset.sum_nonneg fun i _ => mul_self_nonneg (c0 i)
      linarith)
    simp only [C0]; linarith
  have hz0 : 0 < z := by
    have := lt_of_le_of_lt hC00 hC0
    rwa [lt_div_iff₀ hα, zero_mul] at this
  refine limsup_le_of_le (by isBoundedDefault) ?_
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · -- `m = 0`: the event is sure
    subst hm0
    refine Eventually.of_forall fun j => ?_
    have h1 : psiN (ν j) x' r = 1 := by
      have := (hη j).prob
      rw [hψ j]
      have : {O | φ r (cO (U j) O) ≤ x'} = Set.univ := by
        ext O
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [show cO (U j) O = c0 from funext fun a => a.elim0]
        linarith
      rw [this, probReal_univ]
    have := negLogRate_le (q := psiN (ν j) x' r) (hs.pos j).2 (B := 0) (by rw [h1, neg_zero, exp_zero])
    rw [zero_div] at this
    exact le_trans this (EReal.coe_le_coe_iff.2 hz0.le)
  -- `m ≥ 1`
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousOn_iff.1 hφ c0 hc0b (x' - x) (by linarith)
  set b0 := δ ^ 2 / 4
  have hb0 : 0 < b0 := by positivity
  have hclose : ∀ c : Fin m → ℝ, c ⬝ᵥ c ≤ 1 → ∑ a, (c a - c0 a) ^ 2 ≤ b0 → φ r c ≤ x' := by
    intro c hc hcl
    have hd : dist c c0 < δ := by
      refine (dist_pi_lt_iff hδ).2 fun a => ?_
      rw [Real.dist_eq]
      have h1 : (c a - c0 a) ^ 2 ≤ b0 :=
        le_trans (Finset.single_le_sum (f := fun a => (c a - c0 a) ^ 2) (fun a _ => sq_nonneg _)
          (Finset.mem_univ a)) hcl
      have h2 : (c a - c0 a) ^ 2 < δ ^ 2 := by simp only [b0] at h1; nlinarith
      exact abs_lt_of_sq_lt_sq h2 hδ.le
    have := hδφ c hc hd
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    linarith
  set w := 1 - c0 ⬝ᵥ c0
  set ηε := min (1 / 2) (min (b0 / 12) (w * (z / α - C0) / 2))
  have hηε0 : 0 < ηε := lt_min (by norm_num) (lt_min (by positivity) (by
    have : 0 < z / α - C0 := by linarith
    positivity))
  have hηε1 : ηε ≤ 1 / 2 := min_le_left _ _
  have hηε2 : ηε ≤ b0 / 12 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηε3 : ηε ≤ w * (z / α - C0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hlim : C0 + ηε / w < z / α := by
    have : ηε / w ≤ (z / α - C0) / 2 := by
      rw [div_le_iff₀ hw]; linarith
    have : 0 < z / α - C0 := by linarith
    linarith
  have hnR := tendsto_n_atTop hα hs
  have hg : Tendsto (fun j => ((n j : ℝ) / p j) * (C0 + ηε / w + 1 / √(n j : ℝ) + 3 / n j)) atTop
      (𝓝 (α * (C0 + ηε / w))) := by
    have h1 : Tendsto (fun j => 1 / √(n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hnR)
    have h2 : Tendsto (fun j => 3 / (n j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnR
    have := hs.ratio.mul ((tendsto_const_nhds (x := C0 + ηε / w)).add h1 |>.add h2)
    simpa using this
  have hzlim : α * (C0 + ηε / w) < z := by
    have := mul_lt_mul_of_pos_left hlim hα
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  have e1 := hg.eventually (gt_mem_nhds hzlim)
  have e2 := hnR.eventually_ge_atTop (4 * m / (ηε * w))
  have e3 := hnR.eventually_ge_atTop (64 * C4 / (ηε ^ 2 * w ^ 2))
  have e4 := hnR.eventually_ge_atTop (128 / b0)
  filter_upwards [e1, e2, e3, e4] with j h1 h2 h3 h4
  have hnj := hnm j
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (by omega)
  have hp : 0 < p j := (hs.pos j).2
  set a := √(c0 ⬝ᵥ c0)
  have hc00 : 0 ≤ c0 ⬝ᵥ c0 := Finset.sum_nonneg fun i _ => mul_self_nonneg (c0 i)
  have ha2 : a ^ 2 = c0 ⬝ᵥ c0 := Real.sq_sqrt hc00
  have ha1 : a < 1 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hc00 hc1
  have hw' : 1 - a ^ 2 = w := by rw [ha2]
  have hn1 : 4 * m ≤ ηε * (1 - a ^ 2) * n j := by
    rw [hw']; rw [div_le_iff₀ (by positivity)] at h2; linarith
  have hn2 : 64 * C4 / (ηε ^ 2 * (1 - a ^ 2) ^ 2) ≤ n j := by rw [hw']; exact h3
  have hlow := proj_lower_gauss (n := n j) hm (by omega) (Real.sqrt_nonneg _) ha1 hηε0 hηε1 hn1 hn2
  have hb : 2 * (32 / (n j : ℝ) + 2 * ηε ^ 2 + ηε) ≤ b0 := by
    have : 64 / (n j : ℝ) ≤ b0 / 2 := by
      rw [div_le_iff₀ hn0]; rw [div_le_iff₀ hb0] at h4; linarith
    have : 2 * ηε ^ 2 ≤ ηε := by nlinarith
    have : 2 * (32 / (n j : ℝ) + 2 * ηε ^ 2 + ηε) = 64 / (n j : ℝ) + 2 * (2 * ηε ^ 2) + 2 * ηε := by ring
    linarith
  have hmono := measureReal_mono (μ := gaussPi (n j)) (target_mono (by omega) m a hb)
  have hpl := psi_lower (by omega) hm (by omega) (hU j) (hη j) φ r x' c0 b0 hclose
  rw [← hψ j] at hpl
  have hq := hlow.trans (hmono.trans hpl)
  refine le_trans (negLogRate_le hp hq) (EReal.coe_le_coe_iff.2 ?_)
  rw [hw']
  have e : (n j : ℝ) * (-(1 / 2) * log w + ηε / w + 1 / √(n j : ℝ) + 3 / n j) / p j =
      ((n j : ℝ) / p j) * (C0 + ηε / w + 1 / √(n j : ℝ) + 3 / n j) := by ring
  rw [e]; exact h1.le

/-! ### Thresholds -/

section Thresh

variable {f fm fp : ℝ → EReal} {γ : ℝ}

lemma lt_of_S_T (hf : Antitone f) {x y : ℝ} (hx : (γ : EReal) < f x) (hy : f y < γ) : x < y := by
  by_contra h; push Not at h
  exact absurd (lt_trans hx (lt_of_le_of_lt (hf h) hy)) (lt_irrefl _)

lemma S_bdd (hf : Antitone f) (hT : ∃ x, f x < γ) : BddAbove {x | (γ : EReal) < f x} := by
  obtain ⟨y, hy⟩ := hT
  exact ⟨y, fun x hx => (lt_of_S_T hf hx hy).le⟩

lemma T_bdd (hf : Antitone f) (hS : ∃ x, (γ : EReal) < f x) : BddBelow {x | f x < (γ : EReal)} := by
  obtain ⟨y, hy⟩ := hS
  exact ⟨y, fun x hx => (lt_of_S_T hf hy hx).le⟩

lemma sSup_le_sInf (hf : Antitone f) (hS : ∃ x, (γ : EReal) < f x) (hT : ∃ x, f x < γ) :
    sSup {x | (γ : EReal) < f x} ≤ sInf {x | f x < (γ : EReal)} :=
  csSup_le hS fun x hx => le_csInf hT fun y hy => (lt_of_S_T hf hx hy).le

lemma thresh_chain (h1 : ∀ x, f x ≤ fm x) (h2 : ∀ x x', x < x' → fp x' ≤ f x) (h3 : ∀ x, fm x ≤ fp x)
    (hm : Antitone fm) (hS : ∃ x, (γ : EReal) < f x) (hT : ∃ x, f x < γ) :
    sSup {x | (γ : EReal) < f x} ≤ sSup {x | (γ : EReal) < fm x} ∧
    sSup {x | (γ : EReal) < fm x} ≤ sInf {x | fp x < (γ : EReal)} ∧
    sInf {x | fp x < (γ : EReal)} ≤ sInf {x | f x < (γ : EReal)} := by
  obtain ⟨x0, hx0⟩ := hS
  obtain ⟨x1, hx1⟩ := hT
  have hSm : ∃ x, (γ : EReal) < fm x := ⟨x0, lt_of_lt_of_le hx0 (h1 x0)⟩
  have hTp : ∃ x, fp x < (γ : EReal) := ⟨x1 + 1, lt_of_le_of_lt (h2 x1 (x1 + 1) (by linarith)) hx1⟩
  have hsep : ∀ x y, (γ : EReal) < fm x → fp y < γ → x < y := by
    intro x y hx hy
    by_contra h; push Not at h
    have := lt_of_lt_of_le hx (le_trans (hm h) (h3 y))
    exact absurd (lt_trans this hy) (lt_irrefl _)
  have hbddm : BddAbove {x | (γ : EReal) < fm x} := by
    obtain ⟨y, hy⟩ := hTp
    exact ⟨y, fun x hx => (hsep x y hx hy).le⟩
  have hbddp : BddBelow {x | fp x < (γ : EReal)} := by
    obtain ⟨y, hy⟩ := hSm
    exact ⟨y, fun x hx => (hsep y x hy hx).le⟩
  refine ⟨csSup_le_csSup hbddm ⟨x0, hx0⟩ fun x hx => lt_of_lt_of_le hx (h1 x),
    csSup_le hSm fun x hx => le_csInf hTp fun y hy => (hsep x y hx hy).le, ?_⟩
  refine le_csInf ⟨x1, hx1⟩ fun x hx => ?_
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hmem : fp (x + ε / 2) < (γ : EReal) := lt_of_le_of_lt (h2 x _ (by linarith)) hx
  exact lt_of_le_of_lt (csInf_le hbddp hmem) (by linarith)

lemma thresh_flat (hf : Antitone f) (hS : ∃ x, (γ : EReal) < f x) (hT : ∃ x, f x < γ)
    (hlt : sSup {x | (γ : EReal) < f x} < sInf {x | f x < (γ : EReal)}) :
    ∃ a b, a < b ∧ ∀ x ∈ Set.Ioo a b, f x = (γ : EReal) := by
  refine ⟨_, _, hlt, fun x hx => le_antisymm ?_ ?_⟩
  · by_contra h; push Not at h
    exact absurd (le_csSup (S_bdd hf hT) h) (not_le.2 hx.1)
  · by_contra h; push Not at h
    exact absurd (csInf_le (T_bdd hf hS) h) (not_le.2 hx.2)

lemma thresh_countable (hf : Antitone f) (hS : ∀ γ : ℝ, 0 < γ → ∃ x, (γ : EReal) < f x)
    (hT : ∀ γ : ℝ, 0 < γ → ∃ x, f x < (γ : EReal)) :
    {γ : ℝ | 0 < γ ∧ sSup {x | (γ : EReal) < f x} ≠ sInf {x | f x < (γ : EReal)}}.Countable := by
  set S := {γ : ℝ | 0 < γ ∧ sSup {x | (γ : EReal) < f x} ≠ sInf {x | f x < (γ : EReal)}}
  have hq : ∀ γ : S, ∃ q : ℚ, f q = ((γ : ℝ) : EReal) := by
    rintro ⟨γ, hγ0, hne⟩
    have hle := sSup_le_sInf hf (hS γ hγ0) (hT γ hγ0)
    obtain ⟨a, b, hab, hfl⟩ := thresh_flat hf (hS γ hγ0) (hT γ hγ0) (lt_of_le_of_ne hle hne)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
    exact ⟨q, hfl q ⟨hq1, hq2⟩⟩
  choose g hg using hq
  have hinj : Function.Injective g := fun γ γ' h => by
    have := (hg γ).symm.trans (h ▸ hg γ')
    exact Subtype.ext (EReal.coe_injective this)
  have : Countable S := hinj.countable
  exact Set.countable_coe_iff.1 this

end Thresh

/-! ### Monotonicity facts -/

section Mono

variable {α Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}

lemma negLogRate_anti {q q' : ℝ} {pp : ℕ} (h : q ≤ q') : negLogRate q' pp ≤ negLogRate q pp := by
  unfold negLogRate
  by_cases hq : q ≤ 0
  · rw [if_pos hq]; exact le_top
  · push Not at hq
    rw [if_neg (not_le.2 hq), if_neg (not_le.2 (lt_of_lt_of_le hq h))]
    exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right (by linarith [Real.log_le_log hq h])
      (Nat.cast_nonneg _))

lemma psiN_mono {N : ℕ} (μ : Measure (Mat N 1 → ℝ)) [IsFiniteMeasure μ] {x x' : ℝ} (h : x ≤ x') (r : ℝ) :
    psiN μ x r ≤ psiN μ x' r :=
  measureReal_mono fun Φ hΦ => le_trans hΦ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma Jm_anti (hν : ∀ j, IsProbabilityMeasure (ν j)) (r : ℝ) : Antitone fun x => Jm p ν x r := by
  intro x x' h
  exact liminf_le_liminf (Eventually.of_forall fun j => negLogRate_anti (psiN_mono (ν j) h r))

lemma Jm_le_Jp (x r : ℝ) : Jm p ν x r ≤ Jp p ν x r := liminf_le_limsup

lemma Jp_eq_top (hs : Sizes α n p) (hν : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)) {x r : ℝ} (hr : 0 ≤ r)
    (hx : x < -√r - Cf) : Jp p ν x r = ⊤ := by
  have : (fun j => negLogRate (psiN (ν j) x r) (p j)) = fun _ => ⊤ := by
    funext j; simp [negLogRate, psiN_eq_zero (hs.pos j).1 (hν j) hr hx]
  simp only [Jp, this, limsup_const]

lemma jfr_anti {m : ℕ} (hα : 0 ≤ α) (φ : ℝ → (Fin m → ℝ) → ℝ) (r : ℝ) : Antitone fun x => jfr α φ x r := by
  intro x x' h
  unfold jfr
  refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 hα)
  exact iInf₂_mono' fun c hc => ⟨c, ⟨hc.1, le_trans hc.2 h⟩, le_rfl⟩

lemma Cball_zero {m : ℕ} : Cball (0 : Fin m → ℝ) = 0 := by
  simp [Cball]

lemma jfr_le_zero {m : ℕ} (hα : 0 ≤ α) {φ : ℝ → (Fin m → ℝ) → ℝ} {x r : ℝ} (hx : φ r 0 ≤ x) :
    jfr α φ x r ≤ 0 := by
  unfold jfr
  have : ⨅ c ∈ {c : Fin m → ℝ | c ⬝ᵥ c ≤ 1 ∧ φ r c ≤ x}, Cball c ≤ 0 := by
    have := iInf₂_le (f := fun c (_ : c ∈ {c : Fin m → ℝ | c ⬝ᵥ c ≤ 1 ∧ φ r c ≤ x}) => Cball c) 0
      ⟨by simp, hx⟩
    rwa [Cball_zero] at this
  calc (α : EReal) * _ ≤ (α : EReal) * 0 := mul_le_mul_of_nonneg_left this (EReal.coe_nonneg.2 hα)
    _ = 0 := mul_zero _

end Mono

end FiniteRank

open FiniteRank in
/-- **`prop:finiterank`** (finite-rank landscapes). In the setting of `prop:remclass` with `k = 1`, let
`Φ₁(y) = n φ(|y|²/n, U_nᵀO₁y/|y|)` for `y ≠ 0`, with `U_n` deterministic with orthonormal columns, `O₁` Haar on
`O(n)`, and `φ(r, ·)` continuous on `B̄_m`. With `j(x,r) = α inf{C(c) : φ(r,c) ≤ x}`:
(a) `J⁺(x',r) ≤ j(x,r) ≤ J⁻(x,r)` for `r > 0`, `x < x'`;
(b) with `Λ_j(x) = inf_{r ∈ (w'₋,w'₊)} [I_q(r) + j(x,r)]` and its thresholds `x_j^±`:
`x_j⁻ ≤ x_q⁻ ≤ x_q⁺ ≤ x_j⁺`; `x_j⁻ < x_j⁺` only if `Λ_j = γ` on an interval; this happens for at most countably many
`γ`; for every other `γ`, `V₁/n → x_j⁻` in probability and in `L¹`;
(c) the same for `V₀⁰` with `j(·,1)` and the thresholds `x₀₀^±` of `prop:remclass` (ii).
The landscape law does not depend on `γ`; the model at rate `γ` has `M = ⌈e^{γp}⌉` codewords. -/
theorem prop_finiterank {α Cf : ℝ} {m : ℕ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p)
    (hnm : ∀ j, m + 3 ≤ n j) (φ : ℝ → (Fin m → ℝ) → ℝ)
    (hφ : ∀ r > 0, ContinuousOn (φ r) {c | c ⬝ᵥ c ≤ 1})
    (U : ∀ j, Matrix (Fin (n j)) (Fin m) ℝ) (hU : ∀ j, (U j)ᵀ * U j = 1)
    (η : ∀ j, Measure (Matrix (Fin (n j)) (Fin (n j)) ℝ)) (hη : ∀ j, IsHaarO (n j) (η j)) (Φ0 : ℕ → ℝ)
    (ν : ∀ j, Measure (Mat (n j) 1 → ℝ))
    (hν : ∀ j, ν j = (η j).map fun O y => if y = 0 then Φ0 j else
      (n j : ℝ) * φ (sqn y / n j) (fun a => ((U j)ᵀ * O * y) a 0 / √(sqn y)))
    (hinv : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)) :
    let Λj := fun (x : ℝ) => ⨅ r ∈ Set.Ioo (wm α) (wp α), ((Iq α r : ℝ) : EReal) + jfr α φ x r
    let xjm := fun (γ : ℝ) => sSup {x | (γ : EReal) < Λj x}
    let xjp := fun (γ : ℝ) => sInf {x | Λj x < (γ : EReal)}
    let x0m := fun (γ : ℝ) => sSup {x | (γ : EReal) < jfr α φ x 1}
    let x0p := fun (γ : ℝ) => sInf {x | jfr α φ x 1 < (γ : EReal)}
    (∀ r > 0, ∀ x x', x < x' → Jp p ν x' r ≤ jfr α φ x r ∧ jfr α φ x r ≤ Jm p ν x r) ∧
    (∀ γ > 0, xjm γ ≤ xqm α γ p ν ∧ xqm α γ p ν ≤ xqp α γ p ν ∧ xqp α γ p ν ≤ xjp γ) ∧
    (∀ γ > 0, xjm γ < xjp γ → ∃ a b, a < b ∧ ∀ x ∈ Set.Ioo a b, Λj x = (γ : EReal)) ∧
    {γ | 0 < γ ∧ xjm γ ≠ xjp γ}.Countable ∧
    (∀ γ > 0, xjm γ = xjp γ →
      ConvProb (remμ γ n p ν) (fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / n j) (xjm γ) ∧
      ConvL1 (remμ γ n p ν) (fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / n j) (xjm γ)) ∧
    (∀ γ > 0, x0m γ ≤ x00m γ p ν ∧ x00m γ p ν ≤ x00 γ p ν ∧ x00 γ p ν ≤ x0p γ) ∧
    {γ | 0 < γ ∧ x0m γ ≠ x0p γ}.Countable ∧
    (∀ γ > 0, x0m γ = x0p γ →
      ConvProb (remμ γ n p ν) (fun j y => RotModel.v0 (Mcode_pos γ (p j)) one1 y / n j) (x0m γ) ∧
      ConvL1 (remμ γ n p ν) (fun j y => RotModel.v0 (Mcode_pos γ (p j)) one1 y / n j) (x0m γ)) := by
  intro Λj xjm xjp x0m x0p
  have hα0 : 0 < α := by linarith
  have hprob : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hinv j).prob
  have hCf := Cf_nonneg hs hinv
  have hψ : ∀ j (x r : ℝ), 0 < r → psiN (ν j) x r = (η j).real {O | φ r (cO (U j) O) ≤ x} :=
    fun j x r hr => psi_eq (by have := hnm j; omega) (hν j)
      (aemeas_F (by have := hnm j; omega) (by have := hnm j; omega) hφ (hU j) (hη j) (Φ0 j)) hr
  -- (a)
  have hA : ∀ r > 0, ∀ x x', x < x' → Jp p ν x' r ≤ jfr α φ x r ∧ jfr α φ x r ≤ Jm p ν x r :=
    fun r hr x x' hxx => ⟨fr_lower hα0 hs hnm hU hη φ hr (hφ r hr) hxx fun j => hψ j x' r hr,
      fr_upper hα0 hs hnm hU hη φ r x fun j => hψ j x r hr⟩
  have hwm0 := wm_pos hα
  have hrpos : ∀ r ∈ Set.Ioo (wm α) (wp α), 0 < r := fun r hr => lt_trans hwm0 hr.1
  have h1mem : (1 : ℝ) ∈ Set.Ioo (wm α) (wp α) := ⟨wm_lt_one hα, one_lt_wp hα⟩
  -- monotonicity
  have hΛanti : Antitone Λj := fun x x' h =>
    iInf₂_mono fun r _ => add_le_add_right (jfr_anti hα0.le φ r h) _
  have hLanti : Antitone (LamQm α p ν) := fun x x' h =>
    iInf₂_mono fun r _ => add_le_add_right (Jm_anti hprob r h) _
  have h1 : ∀ x, Λj x ≤ LamQm α p ν x := fun x =>
    iInf₂_mono fun r hr => add_le_add_right (hA r (hrpos r hr) x (x + 1) (by linarith)).2 _
  have h2 : ∀ x x', x < x' → LamQp α p ν x' ≤ Λj x := fun x x' h =>
    iInf₂_mono fun r hr => add_le_add_right (hA r (hrpos r hr) x x' h).1 _
  have h3 : ∀ x, LamQm α p ν x ≤ LamQp α p ν x := fun x =>
    iInf₂_mono fun r _ => add_le_add_right (Jm_le_Jp x r) _
  -- `j = +∞` far to the left
  have hjtop : ∀ r ∈ Set.Ioo (wm α) (wp α), ∀ x, x < -√(wp α) - Cf - 1 → jfr α φ x r = ⊤ := by
    intro r hr x hx
    have hsq : √r ≤ √(wp α) := Real.sqrt_le_sqrt hr.2.le
    have hJ := Jp_eq_top hs hinv (hrpos r hr).le (x := x + 1 / 2) (by linarith)
    have := (hA r (hrpos r hr) x (x + 1 / 2) (by linarith)).1
    rw [hJ] at this
    exact top_le_iff.1 this
  set x0 := -√(wp α) - Cf - 2
  have hx0 : x0 < -√(wp α) - Cf - 1 := by simp only [x0]; linarith
  have hS : ∀ γ : ℝ, ∃ x, (γ : EReal) < Λj x := fun γ => ⟨x0, by
    have : Λj x0 = ⊤ := by
      refine top_le_iff.1 (le_iInf₂ fun r hr => ?_)
      rw [hjtop r hr x0 hx0, EReal.coe_add_top]
    rw [this]; exact EReal.coe_lt_top _⟩
  have hI1 : Iq α 1 < 1 / 2 := lt_of_le_of_lt (Iq_one_le hα) (by norm_num)
  have hT : ∀ γ : ℝ, 0 < γ → ∃ x, Λj x < (γ : EReal) := fun γ hγ => ⟨φ 1 0, by
    have hle : Λj (φ 1 0) ≤ ((Iq α 1 : ℝ) : EReal) + jfr α φ (φ 1 0) 1 :=
      iInf₂_le (f := fun r (_ : r ∈ Set.Ioo (wm α) (wp α)) => ((Iq α r : ℝ) : EReal) + jfr α φ (φ 1 0) r) 1 h1mem
    refine lt_of_le_of_lt (hle.trans (add_le_add_right (jfr_le_zero hα0.le le_rfl) _)) ?_
    rw [add_zero]
    exact EReal.coe_lt_coe_iff.2 (lt_of_le_of_lt (Iq_one_le hα) hγ)⟩
  have hS0 : ∀ γ : ℝ, ∃ x, (γ : EReal) < jfr α φ x 1 := fun γ =>
    ⟨x0, by rw [hjtop 1 h1mem x0 hx0]; exact EReal.coe_lt_top _⟩
  have hT0 : ∀ γ : ℝ, 0 < γ → ∃ x, jfr α φ x 1 < (γ : EReal) := fun γ hγ =>
    ⟨φ 1 0, lt_of_le_of_lt (jfr_le_zero hα0.le le_rfl) (EReal.coe_lt_coe_iff.2 hγ)⟩
  have hchain : ∀ γ > 0, xjm γ ≤ xqm α γ p ν ∧ xqm α γ p ν ≤ xqp α γ p ν ∧ xqp α γ p ν ≤ xjp γ :=
    fun γ hγ => thresh_chain h1 h2 h3 hLanti (hS γ) (hT γ hγ)
  have hchain0 : ∀ γ > 0, x0m γ ≤ x00m γ p ν ∧ x00m γ p ν ≤ x00 γ p ν ∧ x00 γ p ν ≤ x0p γ :=
    fun γ hγ => thresh_chain (f := fun x => jfr α φ x 1) (fm := fun x => Jm p ν x 1)
      (fp := fun x => Jp p ν x 1) (fun x => (hA 1 one_pos x (x + 1) (by linarith)).2)
      (fun x x' h => (hA 1 one_pos x x' h).1) (fun x => Jm_le_Jp x 1) (Jm_anti hprob 1) (hS0 γ) (hT0 γ hγ)
  refine ⟨hA, hchain, fun γ hγ hlt => thresh_flat hΛanti (hS γ) (hT γ hγ) hlt,
    thresh_countable hΛanti (fun γ _ => hS γ) hT, fun γ hγ heq => ?_, hchain0,
    thresh_countable (jfr_anti hα0.le φ 1) (fun γ _ => hS0 γ) hT0, fun γ hγ heq => ?_⟩
  · have hR : RemClass α γ Cf n p ν := ⟨hα, hγ, hs, hinv⟩
    obtain ⟨c1, c2, c3⟩ := hchain γ hγ
    have hq : xqm α γ p ν = xqp α γ p ν := le_antisymm c2 (by linarith)
    have hxm : xqm α γ p ν = xjm γ := by linarith
    rw [← hxm]
    exact (prop_remclassq_gen hR).2.2 hq
  · have hR : RemClass α γ Cf n p ν := ⟨hα, hγ, hs, hinv⟩
    obtain ⟨c1, c2, c3⟩ := hchain0 γ hγ
    have hq : x00m γ p ν = x00 γ p ν := le_antisymm c2 (by linarith)
    have hxm : x00 γ p ν = x0m γ := by linarith
    rw [← hxm]
    exact (prop_remclass hR).2.2.2.2.2 hq

end GaussianComparison.Limit
