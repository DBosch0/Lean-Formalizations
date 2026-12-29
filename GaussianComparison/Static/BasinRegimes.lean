import GaussianComparison.Static.BasinAverage

/-! Paper II. A finite mixture of outer basins. The underlying probability
space includes time, the independent landscape and the Gaussian disorder. -/
open MeasureTheory Real Set Finset
noncomputable section
namespace GaussianComparison.Static.Basins
variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I]

/-- Layer integration of the lower tail of a nonnegative spacing.
Here the spacing is already multiplied by the outer inverse temperature. -/
theorem laplace_spacing {G : Ω → ℝ} (hg : Measurable G) (hg0 : ∀ x, 0 ≤ G x)
    {D : ℝ} (hd : ∀ u : ℝ, 0 < u → P.real {x | G x < u} ≤ D*u) :
    (∫ x, exp (-G x) ∂P) ≤ D := by
  let ν := volume.restrict (Ioi (0:ℝ))
  let f := fun x u => if G x < u then exp (-u) else 0
  have hi : Integrable (Function.uncurry f) (P.prod ν) := by
    have h : Integrable (fun u => exp (-u)) ν := integrableOn_exp_neg_Ioi 0
    refine (h.comp_snd P).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (Measurable.ite (measurableSet_lt (hg.comp measurable_fst) measurable_snd)
        (by fun_prop : Measurable (fun z : Ω × ℝ => exp (-z.2))) measurable_const).aestronglyMeasurable
    · simp only [Function.uncurry, f, Real.norm_eq_abs]
      split <;> simp [abs_of_pos, exp_pos, (exp_pos _).le]
  have hx (x : Ω) : exp (-G x) = ∫ u, f x u ∂ν := by
    have he : f x = (Ioi (G x)).indicator (fun u => exp (-u)) := by
      funext u; simp [f, Set.indicator, Set.mem_Ioi]
    rw [he, integral_indicator measurableSet_Ioi]
    unfold ν
    rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (hg0 x)), integral_exp_neg_Ioi]
  have hu (u : ℝ) : (∫ x, f x u ∂P) = P.real {x | G x < u} * exp (-u) := by
    have he : (fun x => f x u) = {x | G x < u}.indicator (fun _ => exp (-u)) := by
      funext x; simp [f, Set.indicator]
    rw [he, integral_indicator_const _ (measurableSet_lt hg measurable_const), smul_eq_mul]
  have i2 : Integrable (fun u => exp (-u)*u) ν := by
    simpa [show (2:ℝ)-1 = 1 by norm_num, IntegrableOn, ν] using (GammaIntegral_convergent (s := 2) (by norm_num))
  have e2 : (∫ u, exp (-u)*u ∂ν) = 1 := by
    have h := Gamma_eq_integral (s := 2) (by norm_num)
    norm_num [Gamma_add_one] at h
    exact h.symm
  simp_rw [hx]
  rw [integral_integral_swap hi]
  refine le_trans (integral_mono_ae hi.integral_prod_right (i2.const_mul D) ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with u hu0
    change (∫ x, f x u ∂P) ≤ D * (exp (-u)*u)
    rw [hu, mul_left_comm D, mul_comm (exp (-u))]
    exact mul_le_mul_of_nonneg_right (hd u hu0) (exp_pos _).le
  · rw [integral_const_mul, e2, mul_one]

/-- Off-diagonal contribution of two independent basin labels. -/
def cross (p : I → ℝ) (R : I → I → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else p i * p j * R i j

private lemma cross_bound {p : I → ℝ} {R : I → I → ℝ} {B g : ℝ}
    (hb : 0 ≤ B) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i j, i ≠ j → |R i j| ≤ B)
    (winner : ∃ k, ∀ i, i ≠ k → p i ≤ p k * exp (-g)) :
    |cross p R| ≤ (2 * Fintype.card I * B) * exp (-g) := by
  obtain ⟨k,hk⟩ := winner
  have h1 : p k ≤ 1 := (single_le_sum (f := p) (fun i _ => hp i) (mem_univ k)).trans_eq hs
  have he (i) (h : i ≠ k) : p i ≤ exp (-g) :=
    (hk i h).trans (mul_le_of_le_one_left (exp_pos _).le h1)
  unfold cross
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, (p i + p j) * (B * exp (-g)) := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      have hi := hp i
      have hj := hp j
      split
      · rw [abs_zero]; positivity
      next h =>
        rw [abs_mul, abs_of_nonneg (mul_nonneg hi hj)]
        have hpp : p i * p j ≤ (p i + p j) * exp (-g) := by
          by_cases e : j = k
          · rw [mul_comm (p i)]
            exact mul_le_mul (le_add_of_nonneg_left hi) (he i (by exact fun e' => h (e'.trans e.symm)))
              hi (by positivity)
          · exact mul_le_mul (le_add_of_nonneg_right hj) (he j e) hj (by positivity)
        exact (mul_le_mul hpp (hr i j h) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by
      simp only [← Finset.sum_mul, sum_add_distrib, hs, sum_const, card_univ, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
      ring

/-- The diagonal part of a conditional pair average. -/
def within (q X : Ω → I → ℝ) (x : Ω) := ∑ i, q x i ^ 2 * X x i

omit [MeasurableSpace Ω] [DecidableEq I] in
private lemma weighted {q X Z : Ω → I → ℝ} {x : Ω}
    (h : ∀ i, |X x i| ≤ Z x i) : |within q X x| ≤ within q Z x := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)

/-- Conditional two-level comparison. S,Y are the conditional symmetric and skew
means. U is the mean sum of the two fourth powers of normalized distances.
V,T are the two covariance products. R gives the cross-basin conditional means.
G is the gap in basin free energies in units of the outer temperature. -/
theorem basin_regimes {q S Y U V T : Ω → I → ℝ} {R : Ω → I → I → ℝ} {G : Ω → ℝ}
    {β m n p k c βs A B D : ℝ} (hb : 0 < β) (hm : 0 < m)
    (hn : 0 < n) (hp : 0 < p) (hk : 0 ≤ k) (hbs : 0 < βs) (hB : 0 ≤ B)
    (hq : ∀ x i, 0 ≤ q x i) (hsum : ∀ x, ∑ i, q x i = 1)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hgap : ∀ u : ℝ, 0 < u → P.real {x | G x < u} ≤ D/(β*m*√n)*u)
    (hw : ∀ x, ∃ j, ∀ i, i ≠ j → q x i ≤ q x j * exp (-G x))
    (hr : ∀ x i j, i ≠ j → |R x i j| ≤ B)
    (hs : ∀ x i, |S x i| ≤ U x i / 8)
    (hy : ∀ x i, n/2 * |Y x i| ≤ √(n/p)*V x i + (k+1)/(4*p)*T x i)
    (iu : Integrable (within q U) P) (iv : Integrable (within q V) P)
    (it : Integrable (within q T) P) (iy : Integrable (within q Y) P)
    (hu : (∫ x, within q U x ∂P) ≤ A/βs^2)
    (hv : (∫ x, within q V x ∂P) ≤ c/(β*m))
    (ht : (∫ x, within q T x ∂P) ≤ c^2*k*p/(βs*β*m)) :
    |β*n*m/2 * ∫ x, within q S x + within q Y x + cross (q x) (R x) ∂P| ≤
      β*n*m*A/(16*βs^2) + (c*√(n/p) + c^2*k*(k+1)/(4*βs)) +
        Fintype.card I * B * D * √n := by
  have hY : ∀ᵐ x ∂P, n/2 * |within q Y x| ≤
      √(n/p)*within q V x + (k+1)/(4*p)*within q T x := by
    refine ae_of_all _ fun x => ?_
    refine (mul_le_mul_of_nonneg_left (weighted (q := q) (X := Y) (x := x)
      (Z := fun w i => |Y w i|) (fun _ => le_rfl)) (half_pos hn).le).trans ?_
    unfold within
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (hy x i) (sq_nonneg (q x i))]
  have hsk := basin_average hb hm hn hp hk hbs iv it hY hv ht
  have hg := laplace_spacing hG hG0 hgap
  have ig : Integrable (fun x => exp (-G x)) P := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (hG0 _))
  let C := 2 * (Fintype.card I : ℝ) * B
  have hc : 0 ≤ C := by unfold C; positivity
  have i1 : Integrable (fun x => within q U x / 8 + |within q Y x|) P :=
    (iu.div_const 8).add iy.abs
  have hbound (x : Ω) : ‖within q S x + within q Y x + cross (q x) (R x)‖ ≤
      within q U x / 8 + |within q Y x| + C * exp (-G x) := by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add_left ?_ _)) (cross_bound hB (hq x) (hsum x) (hr x) (hw x)))
    have h := weighted (q := q) (X := S) (Z := fun w i => U w i / 8) (hs x)
    simpa only [within, ← mul_div_assoc, Finset.sum_div] using h
  have h := norm_integral_le_of_norm_le (i1.add (ig.const_mul C)) (ae_of_all _ hbound)
  simp only [Pi.add_apply, Real.norm_eq_abs] at h
  rw [integral_add i1 (ig.const_mul C), integral_add (iu.div_const 8) iy.abs,
    integral_div, integral_const_mul] at h
  rw [abs_mul, abs_of_pos (by positivity : 0 < β*n*m/2)]
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add
    (add_le_add (div_le_div_of_nonneg_right hu (by norm_num)) le_rfl)
    (mul_le_mul_of_nonneg_left hg hc))) (by positivity : 0 ≤ β*n*m/2)).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (le_of_eq (by ring)) hsk) (le_of_eq ?_)
  unfold C
  have hsqrt := sqrt_pos.mpr hn
  field_simp
  rw [sq_sqrt hn.le]
  ring

end GaussianComparison.Static.Basins

