import GaussianComparison.Static.Counter
import GaussianComparison.Static.Crossing

/-! Paper II. Localization on three rotation wells. -/
open Real MeasureTheory Filter Topology Finset ProbabilityTheory
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static.ThreeWells

def landscape (a b : ℝ) (n : ℕ) (θ φ : ℝ) :=
  n * a * cos (θ + φ) - n * b * cos (3 * φ)

private def d := 2 * π / 3

private def best (t : ℝ) (y : Fin 6 → ℝ) :=
  min (rt t y 0) (min (rt t y d) (rt t y (-d)))

private lemma center (t : ℝ) (y : Fin 6 → ℝ) (k : ℤ) :
    best t y ≤ rt t y (k * (2 * π) / 3) := by
  let j : ℤ := (k+1) / 3
  have h : k = 3*j ∨ k = 3*j+1 ∨ k = 3*j-1 := by dsimp [j]; omega
  have per := (rt_periodic t y).int_mul j
  unfold best
  rcases h with h|h|h <;> rw [h] <;> push_cast
  · rw [show 3 * (j : ℝ) * (2 * π) / 3 = 0 + j * (2*π) by ring, per]
    exact min_le_left _ _
  · rw [show (3 * (j : ℝ)+1) * (2 * π) / 3 = d + j * (2*π) by unfold d; ring, per]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [show (3 * (j : ℝ)-1) * (2 * π) / 3 = -d + j * (2*π) by unfold d; ring, per]
    exact (min_le_right _ _).trans (min_le_right _ _)

private lemma wrap (x : ℝ) : ∃ k : ℤ, |x - k * (2*π)| ≤ π := by
  let k : ℤ := ⌊(x+π)/(2*π)⌋
  have hp : 0 < 2*π := by positivity
  have hl : (k : ℝ) * (2*π) ≤ x+π := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hu : x+π < ((k : ℝ)+1) * (2*π) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  exact ⟨k, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma cost {c K x : ℝ} (hc : 0 < c) (n : ℕ) (hx : |x| ≤ π) :
    √(n : ℝ) * (K * |x|) ≤ n*c*(1-cos x) + (π*K)^2/c := by
  have h := mul_abs_le_abs_sin (x := x/2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have h1 : |x| ≤ π * |sin (x/2)| := by
    field_simp at h
    linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg x) h1 2
  rw [mul_pow, sq_abs, sq_abs] at h2
  have h3 := cos_two_mul' (x/2)
  rw [show 2*(x/2) = x by ring] at h3
  have h4 : 2*x^2 ≤ π^2 * (1-cos x) := by
    rw [h3, show cos (x/2)^2 = 1 - sin (x/2)^2 by linarith [sin_sq_add_cos_sq (x/2)]]
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < c*π^2 by positivity)
  rw [mul_add, ← mul_div_assoc, show c*π^2 * (π*K)^2 / c = π^2*(π*K)^2 by field_simp]
  have h5 := sq_nonneg (√(n:ℝ)*c*|x| - π^2*K)
  rw [sub_sq, mul_pow, sq_abs, mul_pow, sq_sqrt (by positivity)] at h5
  nlinarith only [h5, mul_le_mul_of_nonneg_left h4 (show 0 ≤ (n:ℝ)*c^2 by positivity),
    sq_nonneg (π^2*K), show 0 ≤ (n:ℝ)*c^2*x^2 by positivity]

private lemma lip {q q' : ℝ → ℝ} {K : ℝ} (h : ∀ x, HasDerivAt q (q' x) x)
    (hb : ∀ x, |q' x| ≤ K) (x z : ℝ) : |q x - q z| ≤ K * |x-z| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := q) (f' := q') (C := K) (fun u _ => (h u).hasDerivWithinAt)
    (fun u _ => by rw [Real.norm_eq_abs]; exact hb u) convex_univ (Set.mem_univ z) (Set.mem_univ x)

private lemma anchor (t : ℝ) (y : Fin 6 → ℝ) (φ : ℝ) :
    qin t y φ 0 = rt t y φ := by simp [qin, rt]

def game (a b : ℝ) (n : ℕ) (t : ℝ) (y : Fin 6 → ℝ) (θ φ : ℝ) :=
  √(n:ℝ)*rhoT t y θ φ + landscape a b n θ φ

private lemma shift (a b : ℝ) (n : ℕ) (t : ℝ) (y : Fin 6 → ℝ) (θ φ : ℝ) (z : ℤ) :
    game a b n t y (θ+z*(2*π)) φ = game a b n t y θ φ ∧
    game a b n t y θ (φ+z*(2*π)) = game a b n t y θ φ := by
  unfold game rhoT zc landscape
  rw [show φ-(θ+z*(2*π)) = φ-θ-z*(2*π) by ring,
      show φ+z*(2*π)-θ = φ-θ+z*(2*π) by ring,
      show θ+z*(2*π)+φ = θ+φ+z*(2*π) by ring,
      ← add_assoc θ φ, show 3*(φ+z*(2*π)) = 3*φ+((3*z:ℤ):ℝ)*(2*π) by push_cast; ring]
  simp only [(cos_periodic.int_mul z).sub_eq, (sin_periodic.int_mul z).sub_eq,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, and_self, eq_self]

private lemma localize {I J : Type*} [Nonempty I] [Nonempty J]
    (L : I → ℝ) (R : J → ℝ) (opp : ∀ j, ∃ i, ∃ z : ℤ, L i = -R j + z*(2*π))
    (centers : ∀ x, x = 0 ∨ x = d ∨ x = -d → ∃ j, ∃ z : ℤ, R j = x + z*(2*π)) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (y : Fin 6 → ℝ) :
    |(⨅ j, ⨆ i, game a b n t y (L i) (R j)) - (n*(a-b) + √(n:ℝ)*best t y)| ≤
      (π*Ksum y)^2/a + (π*(4*Ksum y))^2/b := by
  let H := fun θ φ => √(n:ℝ)*rhoT t y θ φ + landscape a b n θ φ
  let V := fun j => ⨆ i, H (L i) (R j)
  have hK := Ksum_nonneg y
  have hs := sqrt_nonneg (n:ℝ)
  have bounded (φ : ℝ) : BddAbove (Set.range fun i => H (L i) φ) := by
    refine ⟨√(n:ℝ)*Ksum y + (n*a - n*b*cos (3*φ)), Set.forall_mem_range.mpr fun θ => ?_⟩
    unfold H landscape
    rw [rhoT_eq_qin]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_of_abs_le (qin_bounds ht y φ _).1) hs)
      (sub_le_sub (mul_le_of_le_one_right (by positivity) (cos_le_one _)) le_rfl)
  have lower (j : J) : n*(a-b)+√(n:ℝ)*best t y - (π*(4*Ksum y))^2/b ≤ V j := by
    obtain ⟨i, u, hi⟩ := opp j
    refine le_trans ?_ (le_ciSup (bounded (R j)) i)
    rw [hi, show H _ _ = H (-R j) (R j) from (shift a b n t y (-R j) (R j) u).1]
    let φ := R j
    change _ ≤ H (-φ) φ
    obtain ⟨k,hk⟩ := wrap (3*φ)
    let z := k*(2*π)/3
    have h := lip (hasDerivAt_rt t y) (fun u => (rtw_bounds ht y u).2.1) z φ
    have hz : |z-φ| ≤ |3*φ-k*(2*π)| := by
      rw [show z-φ = -(3*φ-k*(2*π))/3 by unfold z; ring, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith [abs_nonneg (3*φ-k*(2*π))]
    have hl := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
    have hc := cost (K := 4*Ksum y) hb n hk
    rw [show cos (3*φ-k*(2*π)) = cos (3*φ) from ((cos_periodic.int_mul k).sub_eq (3*φ))] at hc
    unfold H landscape
    rw [rhoT_eq_qin, neg_add_cancel, anchor, cos_zero]
    have hz' : best t y ≤ rt t y z := center t y k
    linarith only [hc, mul_le_mul_of_nonneg_left hl hs, mul_le_mul_of_nonneg_left hz' hs]
  have upper (φ : ℝ) (mem : φ = 0 ∨ φ = d ∨ φ = -d) (he : cos (3*φ) = 1) :
      (⨅ u, V u) ≤ n*(a-b)+√(n:ℝ)*rt t y φ + (π*Ksum y)^2/a := by
    obtain ⟨j, u, hj⟩ := centers φ mem
    refine (ciInf_le (show BddBelow (Set.range V) from ⟨_, Set.forall_mem_range.mpr lower⟩) j).trans ?_
    refine ciSup_le fun i => ?_
    rw [hj, show H _ _ = H (L i) φ from (shift a b n t y (L i) φ u).2]
    let θ := L i
    change H θ φ ≤ _
    obtain ⟨k,hk⟩ := wrap (θ+φ)
    let x := θ+φ-k*(2*π)
    have h := lip (hasDerivAt_qin t y φ) (fun u => (qin_bounds ht y φ u).2.1) x 0
    rw [sub_zero, anchor, show qin t y φ x = qin t y φ (θ+φ) from
      ((qin_periodic t y φ).int_mul k).sub_eq (θ+φ)] at h
    have hc := cost (K := Ksum y) ha n hk
    rw [((cos_periodic.int_mul k).sub_eq (θ+φ))] at hc
    unfold H landscape
    rw [rhoT_eq_qin, he]
    unfold x at h
    linarith only [hc, mul_le_mul_of_nonneg_left (le_of_abs_le h) hs]
  change |(⨅ u, V u) - _| ≤ _
  have h0 := upper 0 (by simp) (by simp)
  have h1 := upper d (by simp) (by rw [show 3*d = 2*π by unfold d; ring, cos_two_pi])
  have h2 := upper (-d) (by simp) (by rw [show 3*(-d) = -(2*π) by unfold d; ring, cos_neg, cos_two_pi])
  refine abs_le.mpr ⟨by linarith [le_ciInf lower, show 0 ≤ (π*Ksum y)^2/a by positivity], ?_⟩
  have hp : 0 ≤ (π*(4*Ksum y))^2/b := by positivity
  unfold best
  simp only [min_def]
  split_ifs <;> linarith

open Set
-- Evaluate the first absolute moment by splitting the Gaussian integral at zero.
lemma integral_abs_gaussianReal_std :
    ∫ x : ℝ, |x| ∂ProbabilityTheory.gaussianReal 0 1 = √(2 / π) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have hpdf : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x • |x| =
      (√(2 * π))⁻¹ * (|x| * exp (-(x ^ 2) / 2)) := fun x => by
    simp only [ProbabilityTheory.gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    ring
  simp_rw [hpdf, integral_const_mul]
  have hint_pos : ∫ x in Ioi (0 : ℝ), x * exp (-(x ^ 2) / 2) = 1 := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -exp (-(t ^ 2) / 2)) (x * exp (-(x ^ 2) / 2)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have hsq := (hasDerivAt_pow 2 x).neg.div_const 2
        convert hsq using 1; ring
      have h2 := (h1.exp).neg
      convert h2 using 1; ring
    have htend : Tendsto (fun t : ℝ => -exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
        have hsq : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
        have hneg : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot := tendsto_neg_atTop_atBot.comp hsq
        convert hneg using 1; ext t; ring
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * exp (-(x ^ 2) / 2) := fun x hx =>
      mul_nonneg hx.le (exp_pos _).le
    have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend
    simpa using hI
  let f := fun x : ℝ => |x| * exp (-(x ^ 2) / 2)
  have hi : Integrable f := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := 1)
      (by norm_num) (by norm_num)).abs
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [f, rpow_one, abs_mul, abs_of_pos (exp_pos _)]
    congr 2
    ring
  have he : ∫ x in Ioi 0, f x = 1 := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => x * exp (-(x^2)/2))
      (fun x hx => by simp only [f, abs_of_pos (show 0 < x from hx)])) hint_pos
  have he' : ∫ x in Iic 0, f x = 1 := by
    simpa [f] using (integral_comp_neg_Ioi 0 f).symm.trans (by simpa [f] using he : _ = (1:ℝ))
  have hf : ∫ x, f x = 2 := by
    rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hi, compl_Ioi, he, he']
    norm_num
  rw [hf, inv_mul_eq_div, ← sqrt_sq (by norm_num : (0:ℝ) ≤ 2), ← sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

private lemma abs_linear (u : Fin 6 → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hu : u ⬝ᵥ u = s^2) :
    (∫ y, |u ⬝ᵥ y| ∂gauss6) = √2 * (s * √(2/π)) := by
  have mp : MeasurePreserving (fun y : Fin 6 → ℝ => fun i => √2 * y i) (gaussPi 6) gauss6 := by
    refine measurePreserving_pi _ _ fun i => ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hv : (gaussPi 6).map (fun y => u ⬝ᵥ y) = (gaussianReal 0 1).map (s * ·) := by
    rw [law_linform, hu, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [sq_nonneg]
  have h := congrArg (fun μ : Measure ℝ => ∫ x, |x| ∂μ) hv
  rw [integral_map (by fun_prop) continuous_abs.aestronglyMeasurable,
    integral_map (by fun_prop) continuous_abs.aestronglyMeasurable] at h
  simp_rw [abs_mul, abs_of_nonneg hs, integral_const_mul, integral_abs_gaussianReal_std] at h
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (by fun_prop)]
  have ee (y : Fin 6 → ℝ) : u ⬝ᵥ (fun i => √2 * y i) = √2 * (u ⬝ᵥ y) := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]
  simp_rw [ee, abs_mul, abs_of_nonneg (sqrt_nonneg _), integral_const_mul, h]

private lemma range_three (a b c : ℝ) :
    min a (min b c) + min (-a) (min (-b) (-c)) =
      - (|a-b| + |a-c| + |b-c|) / 2 := by
  simp only [min_def, abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private lemma mean_min (u v w : Fin 6 → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h1 : (u-v) ⬝ᵥ (u-v) = s^2) (h2 : (u-w) ⬝ᵥ (u-w) = s^2)
    (h3 : (v-w) ⬝ᵥ (v-w) = s^2) :
    (∫ y, min (u ⬝ᵥ y) (min (v ⬝ᵥ y) (w ⬝ᵥ y)) ∂gauss6) = -3/4 * (√2 * (s * √(2/π))) := by
  let f := fun y => min (u ⬝ᵥ y) (min (v ⬝ᵥ y) (w ⬝ᵥ y))
  have hi (z : Fin 6 → ℝ) : Integrable (fun y => z ⬝ᵥ y) gauss6 := (lin6_props z).1
  have hf : Integrable f gauss6 := (hi u).inf ((hi v).inf (hi w))
  have mp : MeasurePreserving (fun y => -y) gauss6 gauss6 :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hneg : ∫ y, f (-y) ∂gauss6 = ∫ y, f y ∂gauss6 := by
    rw [← integral_map mp.measurable.aemeasurable (by unfold f; fun_prop), mp.map_eq]
  have he (y : Fin 6 → ℝ) : f y + f (-y) =
      - (|(u-v) ⬝ᵥ y| + |(u-w) ⬝ᵥ y| + |(v-w) ⬝ᵥ y|) / 2 := by
    simp only [f, dotProduct_neg, sub_dotProduct, range_three]
  have h := integral_add hf (mp.integrable_comp_of_integrable hf)
  change (∫ y, f y + f (-y) ∂gauss6) = (∫ y, f y ∂gauss6) + ∫ y, f (-y) ∂gauss6 at h
  rw [hneg] at h
  simp_rw [he] at h
  have i12 : Integrable (fun y => |(u-v) ⬝ᵥ y| + |(u-w) ⬝ᵥ y|) gauss6 :=
    (hi _).abs.add (hi _).abs
  rw [integral_div, integral_neg, integral_add i12 (hi _).abs,
    integral_add (hi _).abs (hi _).abs, abs_linear _ s hs h1, abs_linear _ s hs h2,
    abs_linear _ s hs h3] at h
  change (∫ y, f y ∂gauss6) = _
  linarith

private def vec (t x : ℝ) : Fin 6 → ℝ :=
  ![√t * cos (2*x), √t * sin (2*x), √(1-t)*cos x, √(1-t)*sin x,
    √(1-t)*cos x, -√(1-t)*sin x]

private lemma repr_best (t : ℝ) : best t = fun y =>
    min (vec t 0 ⬝ᵥ y) (min (vec t d ⬝ᵥ y) (vec t (-d) ⬝ᵥ y)) := by
  have h (x : ℝ) (y : Fin 6 → ℝ) : rt t y x = vec t x ⬝ᵥ y := by
    simp [rt, zc, vec, dotProduct, Fin.sum_univ_six]
    ring
  funext y
  simp only [best, h]

set_option maxHeartbeats 800000 in
private lemma mean_best {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ y, best t y ∂gauss6) = -3/4 * (√2 * (√(6-3*t) * √(2/π))) := by
  have hd : cos d = -1/2 := by
    rw [show d = π - π/3 by unfold d; ring, cos_pi_sub, cos_pi_div_three, neg_div]
  have he : sin d = √3/2 := by
    rw [show d = π - π/3 by unfold d; ring, sin_pi_sub, sin_pi_div_three]
  have hc : cos (2*d) = cos d := by
    rw [show 2*d = -d+2*π by unfold d; ring, cos_add_two_pi, cos_neg]
  have hs : sin (2*d) = -sin d := by
    rw [show 2*d = -d+2*π by unfold d; ring, sin_add_two_pi, sin_neg]
  have h1 := sq_sqrt ht.1
  have h2 := sq_sqrt (sub_nonneg.mpr ht.2)
  have h3 := sq_sqrt (show 0 ≤ 6-3*t by linarith [ht.2])
  have h4 := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [repr_best]
  apply mean_min _ _ _ (sqrt_nonneg _)
  all_goals
    rw [h3]
    simp [vec, dotProduct, Fin.sum_univ_six, mul_neg, hc, hs, hd, he]
    ring_nf
    simp only [h1,h2,h4]
    ring

private def err (a b : ℝ) (y : Fin 6 → ℝ) :=
  (π*Ksum y)^2/a + (π*(4*Ksum y))^2/b

private lemma expected_aux {a b t : ℝ} (_ha : 0 < a) (_hb : 0 < b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (F : (Fin 6 → ℝ) → ℝ) (iw : AEStronglyMeasurable F gauss6)
    (hl : ∀ y, |F y - (n*(a-b) + √(n:ℝ)*best t y)| ≤ err a b y) :
    Integrable F gauss6 ∧ |(∫ y, F y ∂gauss6) -
      (n*(a-b) + √(n:ℝ)*(-3/4 * (√2 * (√(6-3*t) * √(2/π)))))| ≤
      ∫ y, err a b y ∂gauss6 := by
  have hi (z : Fin 6 → ℝ) : Integrable (fun y => z ⬝ᵥ y) gauss6 := (lin6_props z).1
  have ib : Integrable (best t) gauss6 := by
    rw [repr_best]
    exact (hi _).inf ((hi _).inf (hi _))
  have ik : MemLp Ksum 2 gauss6 := by
    have h := memLp_finsetSum' (μ := gauss6) (p := 2) Finset.univ
      (f := fun i (y : Fin 6 → ℝ) => |y i|) fun i _ => (memLp_coord 2 i).abs
    convert h using 1
    funext y; rw [Finset.sum_apply]; rfl
  have ie : Integrable (err a b) gauss6 := by
    exact (((ik.const_mul π).integrable_sq).div_const a).add
      ((((ik.const_mul 4).const_mul π).integrable_sq).div_const b)
  let L := fun y => n*(a-b)+√(n:ℝ)*best t y
  have il : Integrable L gauss6 := (integrable_const _).add (ib.const_mul _)
  have h (y) : ‖F y - L y‖ ≤ err a b y := by
    rw [Real.norm_eq_abs]
    exact hl y
  have idiff := ie.mono' (iw.sub il.1) (ae_of_all _ h)
  have iv : Integrable F gauss6 :=
    (idiff.add il).congr (ae_of_all _ fun y => by simp)
  have e : ∫ y, L y ∂gauss6 = n*(a-b)+√(n:ℝ)*(-3/4 * (√2 * (√(6-3*t) * √(2/π)))) := by
    unfold L
    rw [integral_add (integrable_const _) (ib.const_mul _), integral_const, integral_const_mul,
      mean_best ht]
    simp
  refine ⟨iv, ?_⟩
  rw [← e, ← integral_sub iv il, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ie (ae_of_all _ h)

private lemma expected {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    |(∫ y, Worb n t (landscape a b n) y ∂gauss6) -
      (n*(a-b) + √(n:ℝ)*(-3/4 * (√2 * (√(6-3*t) * √(2/π)))))| ≤
      ∫ y, err a b y ∂gauss6 := by
  have hF (θ φ : ℝ) : |landscape a b n θ φ| ≤ n*a + n*b := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)*_)] <;>
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  exact (expected_aux ha hb ht n _ (Worb_props n t hF).2.aestronglyMeasurable
    (localize id id (fun j => ⟨-j,0,by simp⟩) (fun x _ => ⟨x,0,by simp⟩) ha hb ht n)).2

/-- Leading coefficient for the expected unnormalized endpoint gap. -/
def coefficient : ℝ := 3/4 * √2 * (√6 - √3) * √(2/π)

theorem coefficient_pos : 0 < coefficient := by
  have h : √3 < √6 := sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold coefficient
  positivity

/-- The continuous three-well model, in the coordinates of EVc_orbit_gauss6. -/
theorem three_well_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, ∀ n : ℕ,
      |(∫ y, Worb n 1 (landscape a b n) y ∂gauss6) -
       (∫ y, Worb n 0 (landscape a b n) y ∂gauss6) - coefficient * √(n:ℝ)| ≤ C := by
  refine ⟨2 * ∫ y, err a b y ∂gauss6, fun n => ?_⟩
  have h := abs_le.mp (expected ha hb (t := 1) (by simp) n)
  have g := abs_le.mp (expected ha hb (t := 0) (by simp) n)
  rw [show (6:ℝ)-3*1 = 3 by norm_num] at h
  rw [show (6:ℝ)-3*0 = 6 by norm_num] at g
  unfold coefficient
  rw [abs_le]
  constructor <;> linarith


/-- A finite grid only needs to contain the three centres and an inner response
to each outer angle. There is no mesh error in the leading coefficient. -/
theorem grid_gap_modulo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, ∀ (n : ℕ) (I J : Type) [Fintype I] [Fintype J] [DecidableEq I]
      [DecidableEq J] [Nonempty I] [Nonempty J] (L : I → ℝ) (R : J → ℝ),
      (∀ j, ∃ i, ∃ z : ℤ, L i = -R j + z*(2*π)) →
      (∀ x, x = 0 ∨ x = 2*π/3 ∨ x = -(2*π/3) → ∃ j, ∃ z : ℤ, R j = x + z*(2*π)) →
      ∀ β m : ℝ, 0 < β → 0 < m →
      let E := fun t => ∫ y, Fnest β m (fun ij : I × J =>
        game a b n t y (L ij.1) (R ij.2)) ∂gauss6
      |E 1 - E 0 - coefficient * √(n:ℝ)| ≤ C + epsBM I J β m := by
  refine ⟨2 * ∫ y, err a b y ∂gauss6, ?_⟩
  intro n I J _ _ _ _ _ _ L R opp centers β m hβ hm
  let H := fun t y (ij : I × J) => game a b n t y (L ij.1) (R ij.2)
  let E := fun t => ∫ y, Fnest β m (H t y) ∂gauss6
  let M := fun t => ∫ y, Vmm (H t y) ∂gauss6
  have aux (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      (M t - log (Fintype.card J) / (β*m) ≤ E t ∧ E t ≤ M t + log (Fintype.card I)/β) ∧
      |M t - (n*(a-b)+√(n:ℝ)*(-3/4 * (√2 * (√(6-3*t) * √(2/π)))))| ≤
        ∫ y, err a b y ∂gauss6 := by
    have hc : Continuous (H t) := by unfold H game rhoT zc; fun_prop
    have hv : Continuous (fun y => Vmm (H t y)) :=
      Continuous.finset_inf'_apply univ_nonempty fun j _ =>
        Continuous.finset_sup'_apply univ_nonempty fun i _ => (continuous_apply (i,j)).comp hc
    have hl (y) : |Vmm (H t y) - (n*(a-b)+√(n:ℝ)*best t y)| ≤ err a b y := by
      simp only [Vmm, Finset.inf'_univ_eq_ciInf, Finset.sup'_univ_eq_ciSup]
      exact localize L R opp centers ha hb ht n y
    obtain ⟨hi, he⟩ := expected_aux ha hb ht n _ hv.aestronglyMeasurable hl
    exact And.intro (expect_Fnest_bounds hβ hm hc.aestronglyMeasurable hi) he
  have h := aux 1 (by simp)
  have g := aux 0 (by simp)
  rw [show (6:ℝ)-3*1 = 3 by norm_num] at h
  rw [show (6:ℝ)-3*0 = 6 by norm_num] at g
  rw [abs_le] at h g
  change |E 1 - E 0 -
    coefficient * √(n:ℝ)| ≤ _
  unfold coefficient epsBM
  rw [abs_le]
  constructor <;> linarith

/-- The closed form used in the manuscript. -/
theorem coefficient_eq : coefficient = (2-√2)*(3*√3)/(2*√(2*π)) := by
  have h : √6 = √2*√3 := by rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  unfold coefficient
  rw [h, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring_nf
  linear_combination (2 * (√2)^2 - 2 * √2 + 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem grid_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, ∀ (n : ℕ) (I J : Type) [Fintype I] [Fintype J] [DecidableEq I]
      [DecidableEq J] [Nonempty I] [Nonempty J] (L : I → ℝ) (R : J → ℝ),
      (∀ j, ∃ i, L i = -R j) →
      (∀ x, x = 0 ∨ x = 2*π/3 ∨ x = -(2*π/3) → ∃ j, R j = x) →
      ∀ β m : ℝ, 0 < β → 0 < m →
      let E := fun t => ∫ y, Fnest β m (fun ij : I × J =>
        game a b n t y (L ij.1) (R ij.2)) ∂gauss6
      |E 1 - E 0 - coefficient * √(n:ℝ)| ≤ C + epsBM I J β m := by
  obtain ⟨C,h⟩ := grid_gap_modulo ha hb
  refine ⟨C, ?_⟩
  intro n I J _ _ _ _ _ _ L R opp centers
  apply h n I J L R
  · intro j
    obtain ⟨i,hi⟩ := opp j
    exact ⟨i,0,by simpa using hi⟩
  · intro x hx
    obtain ⟨j,hj⟩ := centers x hx
    exact ⟨j,0,by simpa using hj⟩


open Matrix

/-- Full circles, with the original matrix Gaussian noise at both endpoints. -/
theorem orbit_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, ∀ {n p : ℕ}, 0 < n → 0 < p →
      ∀ {L : Mat n 2} {R : Mat p 2}, Lᵀ * L = (n:ℝ) • 1 → Rᵀ * R = (p:ℝ) • 1 →
      ∀ f : Mat n 2 → Mat p 2 → ℝ, (∀ θ φ, f (L * rot θ) (R * rot φ) = landscape a b n θ φ) →
      let V := EVc 1 1 (Set.range fun θ => L * rot θ) (Set.range fun φ => R * rot φ) f
      |V 1 - V 0 - (2-√2)*(3*√3)/(2*√(2*π))*√(n:ℝ)| ≤ C := by
  obtain ⟨C,hC⟩ := three_well_gap ha hb
  refine ⟨C, ?_⟩
  intro n p hn hp L R hL hR f hf V
  have hF (θ φ : ℝ) : |f (L * rot θ) (R * rot φ)| ≤ n*a + n*b := by
    rw [hf]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)*_)] <;>
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have e (t) : V t = ∫ y, Worb n t (landscape a b n) y ∂gauss6 := by
    unfold V
    rw [EVc_orbit_gauss6 hn hp hL hR f hF t]
    simp_rw [hf]
  rw [e, e, ← coefficient_eq]
  exact hC n

/-- The finite grid uses the same noise as the continuous matrix game. -/
theorem grid_orbit_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, ∀ {n p : ℕ}, 0 < n → 0 < p →
      ∀ {L : Mat n 2} {R : Mat p 2}, Lᵀ * L = (n:ℝ) • 1 → Rᵀ * R = (p:ℝ) • 1 →
      ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I]
      [DecidableEq J] [Nonempty I] [Nonempty J] (θ : I → ℝ) (φ : J → ℝ),
      (∀ j, ∃ i, ∃ z : ℤ, θ i = -φ j + z*(2*π)) →
      (∀ x, x = 0 ∨ x = 2*π/3 ∨ x = -(2*π/3) → ∃ j, ∃ z : ℤ, φ j = x + z*(2*π)) →
      ∀ β m : ℝ, 0 < β → 0 < m →
      let E := fun t : ℝ => ∫ ω, Fnest β m (fun ij : I × J =>
        √t * Zc (L * rot (θ ij.1)) (R * rot (φ ij.2)) ω +
        √(1-t) * PsiC 1 1 (L * rot (θ ij.1)) (R * rot (φ ij.2)) ω +
        landscape a b n (θ ij.1) (φ ij.2)) ∂(gaussV 1)
      |E 1 - E 0 - (2-√2)*(3*√3)/(2*√(2*π))*√(n:ℝ)| ≤ C + epsBM I J β m := by
  obtain ⟨C,hC⟩ := grid_gap_modulo ha hb
  refine ⟨C, ?_⟩
  intro n p hn hp L R hL hR I J _ _ _ _ _ _ θ φ opp centers β m hβ hm E
  have e (t) : E t = ∫ y, Fnest β m (fun ij : I × J =>
      game a b n t y (θ ij.1) (φ ij.2)) ∂gauss6 := by
    let H := fun y (ij : I × J) => game a b n t y (θ ij.1) (φ ij.2)
    have hc : Continuous H := by unfold H game rhoT zc; fun_prop
    have hM : Continuous (fun ω : Noise n p 2 → ℝ => orbM L R *ᵥ ω) := by
      refine continuous_pi fun i => ?_
      simp only [mulVec, dotProduct]; fun_prop
    change E t = ∫ y, Fnest β m (H y) ∂(gaussV (2 : NNReal))
    rw [← map_lin_gaussV _ 2 (orbM_gram hn hp hL hR),
      integral_map (f := fun y => Fnest β m (H y)) hM.aemeasurable ((continuous_Fnest hβ.ne' hm.ne').comp hc).aestronglyMeasurable]
    unfold E
    simp_rw [field_orbit hn hp]
    rfl
  rw [e, e, ← coefficient_eq]
  exact hC n I J θ φ opp centers β m hβ hm

end GaussianComparison.Static.ThreeWells
