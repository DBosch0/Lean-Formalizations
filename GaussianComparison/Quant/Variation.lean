import GaussianComparison.Quant.Audit

/-! Selection with a bound on the relative variance of the selected loss. -/
namespace GaussianComparison.Quant.Variation
open MeasureTheory
noncomputable section

def score (a A B : ℝ) : ℝ := if A = 0 then 1 else 1 - (max 0 (1-a*(B/A)))^2

private theorem bounds {a A B : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ score a A B ∧ score a A B ≤ 1 := by
  unfold score
  split
  · simp
  have h : max 0 (1-a*(B/A)) ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have h0 : 0 ≤ max 0 (1-a*(B/A)) := le_max_left _ _
  constructor <;> nlinarith

private theorem majorant {a A B b : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : 0 ≤ b) :
    score a A B ≤ 1 - (2*b)*(A-a*B) + b^2*A^2 := by
  unfold score
  split
  · subst A
    nlinarith [show 0 ≤ b*(a*B) by positivity]
  next h =>
    have he : A-a*B = A*(1-a*(B/A)) := by field_simp
    have hx := mul_le_mul_of_nonneg_left (le_max_right 0 (1-a*(B/A)))
      (show 0 ≤ 2*b*A by positivity)
    rw [he]
    nlinarith only [hx,sq_nonneg (max 0 (1-a*(B/A)) - b*A)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem score_int {a : ℝ} (ha : 0 < a) {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x) :
    Integrable (fun x => score a (A x) (B x)) P := by
  have hm : Measurable (fun x => score a (A x) (B x)) := by
    unfold score
    exact Measurable.ite (measurableSet_eq_fun hA measurable_const) measurable_const
      (by fun_prop)
  apply Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h := bounds ha.le (hA0 x) (hB0 x)
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

/-- v denotes the variance divided by the squared mean, so the second
moment is (1+v) times that squared mean. -/
theorem score_mean {a μ v : ℝ} (ha : 0 < a) (ha1 : a < 1) (hm : 0 < μ) (hv : 0 ≤ v)
    {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x)
    (iA : Integrable A P) (iB : Integrable B P) (i2 : Integrable (fun x => A x ^ 2) P)
    (mA : ∫ x, A x ∂P = μ) (mB : ∫ x, B x ∂P ≤ μ)
    (m2 : ∫ x, A x^2 ∂P = (1+v)*μ^2) :
    ∫ x, score a (A x) (B x) ∂P ≤ 1-(1-a)^2/(1+v) := by
  let b := (1-a)/(μ*(1+v))
  have hb : 0 < b := div_pos (sub_pos.mpr ha1) (by positivity)
  have hi := iA.sub' (iB.const_mul a)
  refine (integral_mono (score_int ha hA hB hA0 hB0)
    (((integrable_const 1).sub' (hi.const_mul (2*b))).add (i2.const_mul (b^2)))
    (fun x => majorant ha.le (hA0 x) (hB0 x) hb.le)).trans ?_
  rw [integral_add' ((integrable_const _).sub' (hi.const_mul _)) (i2.const_mul _),
    integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_sub iA (iB.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, m2, mA]
  calc
    _ ≤ 1 - (2*b)*(μ-a*μ) + b^2*((1+v)*μ^2) := by
      gcongr
    _ = _ := by unfold b; field_simp; ring

private theorem score_mono {a A B C : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (h : B ≤ C) :
    score a A B ≤ score a A C := by
  unfold score
  split
  · exact le_rfl
  apply sub_le_sub_left
  gcongr

variable {J : Type*} [Fintype J] [Nonempty J] {m : ℕ}

def gain (a d : ℝ) (A : Ω → ℝ) (L : J → Ω → ℝ) (x : Fin m → Ω) (t : ℝ) :=
  d ^ ((m : ℝ)⁻¹) * Finset.univ.inf' Finset.univ_nonempty
    (fun j => (∏ i, score a (A (x i)) ((1+t)*L j (x i))) ^ ((m : ℝ)⁻¹))

def threshold (a d : ℝ) (A : Ω → ℝ) (L : J → Ω → ℝ) (x : Fin m → Ω) (t : ℝ) :=
  (1-a)^2 / (1-gain a d A L x t) - 1

omit [MeasurableSpace Ω] in
private theorem witness {a d v : ℝ} (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d)
    (hv : 0 ≤ v) (hm : m ≠ 0) {A : Ω → ℝ} {L : J → Ω → ℝ} (hA : ∀ x, 0 ≤ A x)
    (hL : ∀ j x, 0 ≤ L j x) {x : Fin m → Ω} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (pass : v < threshold a d A L x s) (j : J) :
    (1-(1-a)^2/(1+v))^m < d * ∏ i, score a (A (x i)) ((1+t)*L j (x i)) := by
  unfold threshold at pass
  have hg : 0 < 1-gain a d A L x s := by
    by_contra! he
    linarith [div_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-a)) he]
  have hc : 0 ≤ 1-(1-a)^2/(1+v) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  have h : 1-(1-a)^2/(1+v) < gain a d A L x s := by
    have h' := (lt_div_iff₀ hg).mp (lt_sub_iff_add_lt.mp pass)
    rw [sub_lt_comm, lt_div_iff₀ (by positivity)]
    nlinarith
  have h' := h.trans_le (mul_le_mul_of_nonneg_left
    (Finset.inf'_le _ (Finset.mem_univ j)) (Real.rpow_nonneg hd.le _))
  have hs0 (i : Fin m) := (bounds ha.le (hA (x i))
    (mul_nonneg (show 0 ≤ 1+s by linarith) (hL j (x i)))).1
  have hp := pow_lt_pow_left₀ h' hc hm
  rw [mul_pow, Real.rpow_inv_natCast_pow hd.le hm,
    Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun i _ => hs0 i)) hm] at hp
  refine hp.trans_le (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => hs0 i) (fun i _ => score_mono ha (hA _) ?_)) hd.le)
  exact mul_le_mul_of_nonneg_right (by linarith) (hL j _)


/-- Population comparator including the selected candidate. -/
def best (P : Measure Ω) (μ : ℝ) (L : J → Ω → ℝ) :=
  min μ (Finset.univ.inf' Finset.univ_nonempty (fun j => ∫ x, L j x ∂P))

theorem one_case {a d μ v : ℝ} (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d)
    (hm : m ≠ 0) (grid : Finset ℝ) (hg : ∀ t ∈ grid, 0 ≤ t)
    (hμ : 0 < μ) (hv : 0 ≤ v) {A : Ω → ℝ} {L : J → Ω → ℝ}
    (hA : Measurable A) (hL : ∀ j, Measurable (L j))
    (hA0 : ∀ x, 0 ≤ A x) (hL0 : ∀ j x, 0 ≤ L j x)
    (iA : Integrable A P) (iL : ∀ j, Integrable (L j) P)
    (i2 : Integrable (fun x => A x ^ 2) P)
    (mA : ∫ x, A x ∂P = μ) (m2 : ∫ x, A x^2 ∂P = (1+v)*μ^2) :
    (Measure.pi (fun _ : Fin m => P)).real
      {x | ∃ t ∈ grid, v < threshold a d A L x t ∧ (1+t)*best P μ L < μ} ≤ d := by
  classical
  let bad := grid.filter (fun t => (1+t)*best P μ L < μ)
  by_cases hex : bad.Nonempty
  · let t := bad.max' hex
    obtain ⟨ht,hfail⟩ := Finset.mem_filter.mp (bad.max'_mem hex)
    have ht0 : 0 ≤ t := hg _ ht
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j => ∫ x, L j x ∂P)
    change (1+t)*best P μ L < μ at hfail
    unfold best at hfail
    rw [hj] at hfail
    let B := fun x => (1+t)*L j x
    have hB : Measurable B := measurable_const.mul (hL j)
    have hB0 : ∀ x, 0 ≤ B x := fun x => mul_nonneg (by positivity) (hL0 j x)
    have mB : ∫ x, B x ∂P ≤ μ := by
      unfold B
      rw [integral_const_mul]
      by_cases h : μ ≤ ∫ x, L j x ∂P
      · rw [min_eq_left h] at hfail
        nlinarith
      rw [min_eq_right (le_of_not_ge h)] at hfail
      exact hfail.le
    have hscore := score_mean ha ha1 hμ hv hA hB hA0 hB0 iA
      ((iL j).const_mul _) i2 mA mB m2
    have nonneg : 0 ≤ fun x => score a (A x) (B x) :=
      fun x => (bounds ha.le (hA0 x) (hB0 x)).1
    refine le_trans (measureReal_mono ?_) (Audit.product_test m
      (score_int (P := P) ha hA hB hA0 hB0) nonneg hd)
    rintro x ⟨s,hs,pass,fail⟩
    exact (pow_le_pow_left₀ (integral_nonneg nonneg) hscore m).trans_lt
      (witness ha ha1 hd hv hm hA0 hL0 (hg s hs)
        (Finset.le_max' bad s (Finset.mem_filter.mpr ⟨hs,fail⟩)) pass j)
  · have empty : {x : Fin m → Ω | ∃ t ∈ grid, v < threshold a d A L x t ∧
        (1+t)*best P μ L < μ} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨s,hs,_,hf⟩
      exact hex ⟨s,Finset.mem_filter.mpr ⟨hs,hf⟩⟩
    rw [empty, measureReal_empty]
    exact hd.le

/-- All cases may reuse the same windows. Each case has its own relative
variance v, and a common tail allocation covers the whole tolerance grid. -/
theorem variation {D : Type*} [Fintype D] [Nonempty D]
    {a δ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hd : 0 < δ)
    (hm : m ≠ 0) (grid : Finset ℝ) (hg : ∀ t ∈ grid, 0 ≤ t)
    (μ v : D → ℝ) (A : D → Ω → ℝ) (L : D → J → Ω → ℝ)
    (hμ : ∀ c, 0 < μ c) (hA : ∀ c, Measurable (A c)) (hL : ∀ c j, Measurable (L c j))
    (hA0 : ∀ c x, 0 ≤ A c x) (hL0 : ∀ c j x, 0 ≤ L c j x)
    (iA : ∀ c, Integrable (A c) P) (iL : ∀ c j, Integrable (L c j) P)
    (i2 : ∀ c, Integrable (fun x => A c x ^ 2) P)
    (mA : ∀ c, ∫ x, A c x ∂P = μ c)
    (variance : ∀ c, v c = (∫ x, (A c x - μ c)^2 ∂P) / (μ c)^2) :
    (Measure.pi (fun _ : Fin m => P)).real
      (⋃ c, {x | ∃ t ∈ grid,
        v c < threshold a (δ / Fintype.card D) (A c) (L c) x t ∧
        (1+t)*best P (μ c) (L c) < μ c}) ≤ δ := by
  apply Audit.simultaneous
  intro c
  have hv : 0 ≤ v c := by
    rw [variance]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  refine one_case ha ha1 (by positivity) hm grid hg (hμ c) hv (hA c) (hL c)
    (hA0 c) (hL0 c) (iA c) (iL c) (i2 c) (mA c) ?_
  have h := (eq_div_iff (pow_ne_zero 2 (hμ c).ne')).mp (variance c)
  simp_rw [sub_sq] at h
  have hi : Integrable (fun x => 2*A c x*μ c) P :=
    ((iA c).const_mul _).mul_const _
  rw [integral_add ((i2 c).sub' hi) (integrable_const _), integral_sub (i2 c) hi,
    integral_mul_const, integral_const_mul, mA c, integral_const, probReal_univ, one_smul] at h
  linarith

end
end GaussianComparison.Quant.Variation
