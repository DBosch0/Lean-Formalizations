import GaussianComparison.Attention.ShortcutMoments
/-! Paper VII, Section 10. Directional curvature in the accumulated-change bound. -/
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def logitSlope (T z : ℝ) := (z-T)*z*(1-z)

theorem slope_range {z T : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (ht : 0.18 ≤ T)
    (hs : T ≤ 0.88) : -0.125 ≤ logitSlope T z ∧ logitSlope T z ≤ 0.110 := by
  have h := mul_nonneg hz (sub_nonneg.mpr hu)
  unfold logitSlope
  constructor
  · have hp := mul_nonneg (sq_nonneg (1-z-0.69)) (show 0 ≤ 1-z+0.26 by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr hs) h]
  · have hp := mul_nonneg (sq_nonneg (z-0.7)) (show 0 ≤ z+0.22 by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr ht) h]

theorem slope_high {z T : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (ht : 0.53 ≤ T) :
    logitSlope T z ≤ 0.056 := by
  unfold logitSlope
  have hh := mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hz (sub_nonneg.mpr hu))
  have hp := mul_nonneg hz (sq_nonneg (z-0.765))
  linarith

theorem pair_curvature {a b : ℝ} (ha : -0.125 ≤ a) (ha' : a ≤ 0.110)
    (hb : -0.125 ≤ b) (hb' : b ≤ 0.056) (x y : ℝ) :
    a*(x*(x-y))+b*(y*(y-x)) ≤ 0.171*(x^2+y^2) := by
  have choose (r s t l : ℝ) (hr : s ≤ r) (ht : r ≤ t) :
      r*l ≤ s*l ∨ r*l ≤ t*l := by
    rcases le_total l 0 with h|h
    · exact Or.inl (mul_le_mul_of_nonpos_right hr h)
    · exact Or.inr (mul_le_mul_of_nonneg_right ht h)
  rcases choose _ _ _ (x*(x-y)) ha ha' with h|h <;>
    rcases choose _ _ _ (y*(y-x)) hb hb' with g|g <;>
    refine (add_le_add h g).trans ?_
  · nlinarith only [sq_nonneg (592*x+(-250:ℝ)*y), sq_nonneg y]
  · nlinarith only [sq_nonneg (592*x+(-69:ℝ)*y), sq_nonneg y]
  · nlinarith only [sq_nonneg (122*x+(-15:ℝ)*y), sq_nonneg y]
  · nlinarith only [sq_nonneg (122*x+(166:ℝ)*y), sq_nonneg y]

def targetSlope (t l : ℝ) := logitSlope (deviationAt t + 1/2) (sigmoid l)

theorem target_range (t l : ℝ) :
    -0.125 ≤ targetSlope t l ∧ targetSlope t l ≤ 0.110 := by
  apply slope_range (sigmoid_pos l).le (sigmoid_lt_one l).le <;>
    unfold deviationAt <;> linarith [sigmoid_pos t, sigmoid_lt_one t]

theorem target_high {t : ℝ} (ht : 0 ≤ t) (l : ℝ) : targetSlope t l ≤ 0.056 := by
  apply slope_high (sigmoid_pos l).le (sigmoid_lt_one l).le
  have h := sigmoid_le ht
  rw [sigmoid_zero] at h
  unfold deviationAt
  linarith

theorem target_curvature (r s l m x y : ℝ) :
    targetSlope (r*(r-s)) l * (x*(x-y)) + targetSlope (s*(s-r)) m * (y*(y-x)) ≤
      0.171*(x^2+y^2) := by
  obtain ⟨ha,ha'⟩ := target_range (r*(r-s)) l
  obtain ⟨hb,hb'⟩ := target_range (s*(s-r)) m
  rcases le_total 0 (s*(s-r)) with h|h
  · exact pair_curvature ha ha' hb (target_high h m) x y
  · have hr : 0 ≤ r*(r-s) := by nlinarith [sq_nonneg (r-s)]
    simpa only [add_comm] using pair_curvature hb hb' ha (target_high hr l) y x


def weightedDirection {ι : Type*} [Fintype ι] (k r s l m x y : ι → ℝ) :=
  ∑ i, k i * (targetSlope (r i*(r i-s i)) (l i) * (x i*(x i-y i)) +
    targetSlope (s i*(s i-r i)) (m i) * (y i*(y i-x i)))

theorem direction_bound {ι : Type*} [Fintype ι] (k r s l m x y : ι → ℝ)
    {n P : ℝ} (hn : 0 < n) (hp : 0 ≤ P)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 0.501)
    (hx : ∑ i, ((x i)^2+(y i)^2) ≤ 3.33*n*P) :
    2/n * weightedDirection k r s l m x y ≤ 0.571*P := by
  have hsum : weightedDirection k r s l m x y ≤
      (0.501*0.171)*∑ i, ((x i)^2+(y i)^2) := by
    unfold weightedDirection
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc (0.501:ℝ)]
    exact (mul_le_mul_of_nonneg_left (target_curvature _ _ _ _ _ _) (hk i).1).trans
      (mul_le_mul_of_nonneg_right (hk i).2 (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ hn]
  linarith [mul_nonneg hn.le hp]

theorem direction_step {a f g E J U : ℝ} (hu : U ≤ 0.571*E)
    (ht : 2*(g-f) ≤ -a*E+U+0.101*J) : 2*(g-f) ≤ -(a-0.571)*E+0.101*J := by
  linarith


open Filter Topology

theorem direction_accumulated {f E J : ℕ → ℝ} {a : ℝ}
    (he : E 0 = 0) (hj : J 0 = 0) (nonneg : ∀ i, 0 ≤ f i)
    (step : ∀ i, 2*(f (i+1)-f i) ≤ -(a-0.571)*(E (i+1)-E i) +
      0.101*(J (i+1)-J i)) (n : ℕ) :
    (a-0.571)*E n ≤ 2*f 0+0.101*J n := by
  suffices 2*(f n-f 0) ≤ -(a-0.571)*E n+0.101*J n by linarith [nonneg n]
  induction n with
  | zero => rw [he,hj]; simp
  | succ n ih => linarith [step n]

/-- The eventual lower-bound formulation also covers a ratio tending to infinity. -/
theorem direction_divergent {f E J : ℕ → ℝ} {a : ℝ}
    (he : E 0 = 0) (hj : J 0 = 0) (mono : Monotone E) (nonneg : ∀ i, 0 ≤ f i)
    (step : ∀ i, 2*(f (i+1)-f i) ≤ -(a-0.571)*(E (i+1)-E i) +
      0.101*(J (i+1)-J i))
    (hn : ¬ Tendsto (fun i => E (i+1) - E i) atTop (𝓝 0)) :
    Tendsto E atTop atTop ∧ ∀ b : ℝ, b < (a-0.571)/0.101 →
      ∀ᶠ n in atTop, b < J n/E n := by
  have ht : Tendsto E atTop atTop := by
    apply tendsto_atTop.2
    intro c
    by_cases h : ∃ n, c ≤ E n
    · obtain ⟨n, hn'⟩ := h
      exact (eventually_ge_atTop n).mono fun _ h' => hn'.trans (mono h')
    · push Not at h
      have hl := tendsto_atTop_ciSup mono
        ⟨c, Set.forall_mem_range.mpr fun i => (h i).le⟩
      apply False.elim
      apply hn
      simpa [Function.comp_def] using (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  refine ⟨ht, fun b hb => ?_⟩
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<0.101)] at hb
  have hδ : 0 < a-0.571-b*0.101 := by linarith
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (2*f 0/(a-0.571-b*0.101)))] with i hi hx
  rw [div_lt_iff₀ hδ] at hx
  rw [lt_div_iff₀ hi]
  linarith [direction_accumulated he hj nonneg step i]


theorem direction_cofinal {f E J : ℕ → ℝ} {a b C : ℝ}
    (he : E 0 = 0) (hj : J 0 = 0) (mono : Monotone E) (nonneg : ∀ i, 0 ≤ f i)
    (step : ∀ i, 2*(f (i+1)-f i) ≤ -(a-0.571)*(E (i+1)-E i) +
      0.101*(J (i+1)-J i))
    (hb : b < (a-0.571)/0.101) (sub : ∀ n, ∃ N ≥ n, J N ≤ b*E N+C) :
    Tendsto (fun i => E (i+1) - E i) atTop (𝓝 0) := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<0.101)] at hb
  have hd : 0 < a-0.571-b*0.101 := by linarith
  have hu (i : ℕ) : E i ≤ (2*f 0+0.101*C)/(a-0.571-b*0.101) := by
    obtain ⟨N,hin,hN⟩ := sub i
    refine (mono hin).trans ((le_div_iff₀ hd).mpr ?_)
    linarith [direction_accumulated he hj nonneg step N]
  have hl := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.mpr hu⟩
  simpa [Function.comp_def] using (hl.comp (tendsto_add_atTop_nat 1)).sub hl

end
end GaussianComparison.Attention.Shortcut
