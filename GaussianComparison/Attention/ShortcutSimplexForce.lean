import GaussianComparison.Attention.ShortcutPhaseGate

/-! Paper VII, Section 7. Exact paired logistic force on the simplex designs. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

def simplexA : ℝ := 3/4
def simplexT := (0.18:ℝ)+0.7*sigmoid (2*simplexA^2)

def pairedForce (T x : ℝ) := -4*x*logisticFactor T (2*x^2)
def forceSlope (T x : ℝ) :=
  let z := sigmoid (2*x^2)
  4*z*(1-z)*((T-z)*(1+4*x^2*(1-2*z))-4*x^2*z*(1-z))

def forceRatio (T x : ℝ) :=
  let z := sigmoid (2*x^2)
  4*z*(1-z)*(T-z)

theorem force_ratio (T x : ℝ) : pairedForce T x = x*forceRatio T x := by
  unfold pairedForce logisticFactor forceRatio
  ring

theorem force_deriv (T x : ℝ) : HasDerivAt (pairedForce T) (forceSlope T x) x := by
  have h := (logisticFactor_deriv T _).comp x (((hasDerivAt_id' x).pow 2).const_mul 2)
  convert ((hasDerivAt_id' x).const_mul (-4)).mul h using 1
  · rfl
  simp only [Function.comp_apply,Pi.pow_apply,forceSlope,logisticFactor,logisticSlope]
  ring

theorem force_odd (T x : ℝ) : pairedForce T (-x) = -pairedForce T x := by
  rw [pairedForce,neg_sq,pairedForce]
  ring

theorem slope_zero (T : ℝ) : forceSlope T 0 = T-1/2 := by
  norm_num [forceSlope,sigmoid_zero]

theorem ratio_zero (T : ℝ) : forceRatio T 0 = T-1/2 := by
  norm_num [forceRatio,sigmoid_zero]

private theorem sigmoid_interval {x a b l u : ℝ}
    (h : a ≤ exp (-x) ∧ exp (-x) ≤ b)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (h₁ : l*(1+b) < 1) (h₂ : 1 < u*(1+a)) :
    l < sigmoid x ∧ sigmoid x < u := by
  rw [sigmoid_def,← one_div]
  have hp : 0 < 1+exp (-x) := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> nlinarith [h.1,h.2]

theorem simplex_target : 0.70 < simplexT ∧ simplexT < 0.71 := by
  have he := exp_bound (x := -9/16) (by norm_num) (n := 8) (by norm_num)
  rw [abs_le] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hh : 0.569 ≤ exp (-9/16) ∧ exp (-9/16) ≤ 0.571 := by constructor <;> linarith
  have hx : 0.323 ≤ exp (-(2*simplexA^2)) ∧ exp (-(2*simplexA^2)) ≤ 0.327 := by
    rw [show -(2*simplexA^2) = -9/16 + -9/16 by norm_num [simplexA],exp_add]
    constructor <;> nlinarith [hh.1,hh.2]
  have ht : 0.75 < sigmoid (2*simplexA^2) ∧ sigmoid (2*simplexA^2) < 0.757 :=
    sigmoid_interval hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold simplexT
  constructor <;> linarith [ht.1,ht.2]

theorem sigmoid_half : 0.62 < sigmoid 0.5 ∧ sigmoid 0.5 < 0.63 := by
  have he := exp_bound (x := -0.5) (by norm_num) (n := 8) (by norm_num)
  rw [abs_le] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  apply sigmoid_interval (a := 0.606) (b := 0.607) _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  constructor <;> linarith

theorem sigmoid_upper_field : 0.71 < sigmoid (2*0.68^2) ∧ sigmoid (2*0.68^2) < 0.72 := by
  have he := exp_bound (x := -(2*0.68^2)) (by norm_num) (n := 9) (by norm_num)
  rw [abs_le] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  apply sigmoid_interval (a := 0.396) (b := 0.397) _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  constructor <;> norm_num <;> linarith


theorem force_active {x : ℝ} (ht : sigmoid (2*x^2) ≤ simplexT) :
    x < 0.68 ∧ 1/2 ≤ sigmoid (2*x^2) := by
  constructor
  · by_contra! h
    have hu := sigmoid_le (show 2*0.68^2 ≤ 2*x^2 by gcongr)
    linarith [simplex_target.2,sigmoid_upper_field.1]
  · simpa only [sigmoid_zero,one_div] using sigmoid_le (show 0 ≤ 2*x^2 by positivity)

theorem force_slope_range {x : ℝ} (hx : 0 ≤ x) (ht : sigmoid (2*x^2) ≤ simplexT) :
    -0.47 < forceSlope simplexT x ∧ (0.5 ≤ x → forceSlope simplexT x < 0) := by
  obtain ⟨hu,hz⟩ := force_active ht
  let z := sigmoid (2*x^2)
  have hz' : z < 0.71 := ht.trans_lt simplex_target.2
  change 1/2 ≤ z at hz
  change z ≤ simplexT at ht
  have hm : 0.2 < z*(1-z) := by nlinarith
  have hp : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
  have hb : 0 < 1+4*x^2*(1-2*z) := by
    nlinarith [mul_le_mul_of_nonneg_left (show -0.42 ≤ 1-2*z by linarith) (sq_nonneg x)]
  have hb' : 1+4*x^2*(1-2*z) ≤ 1 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (show 1-2*z ≤ 0 by linarith)]
  let b := (simplexT-z)*(1+4*x^2*(1-2*z))-4*x^2*(z*(1-z))
  have he : forceSlope simplexT x = 4*(z*(1-z))*b := by
    unfold forceSlope b z
    ring
  rw [he]
  constructor
  · have hv : -0.47 < b := by
      unfold b
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) hb.le,
        mul_le_mul_of_nonneg_left hp (sq_nonneg x),pow_le_pow_left₀ hx hu.le 2]
    nlinarith
  · intro h
    have hv : b < 0 := by
      have ht' := sigmoid_le (show 0.5 ≤ 2*x^2 by nlinarith)
      change sigmoid 0.5 ≤ z at ht'
      unfold b
      nlinarith only [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr ht),
        mul_le_mul_of_nonneg_left hm.le (sq_nonneg x),pow_le_pow_left₀ (by norm_num) h 2,
        sigmoid_half.1,ht',simplex_target.2]
    exact mul_neg_of_pos_of_neg (by linarith) hv

theorem force_decreasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : sigmoid (2*y^2) ≤ simplexT) :
    forceRatio simplexT y < forceRatio simplexT x := by
  have hx' := sigmoid_strictMono (show 2*x^2 < 2*y^2 by nlinarith)
  have hz := (force_active (hx'.le.trans hy)).2
  unfold forceRatio
  dsimp only
  generalize sigmoid (2*x^2) = u at *
  generalize sigmoid (2*y^2) = v at *
  have ht := simplex_target.2
  have he : 4*v*(1-v) ≤ 4*u*(1-u) := by nlinarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hy))
    (mul_lt_mul_of_pos_left (by linarith) (by nlinarith))

theorem ratio_half_lower : 0.01 < simplexA^2 * forceRatio simplexT 0.5 := by
  unfold forceRatio simplexA
  rw [show (2:ℝ)*0.5^2 = 0.5 by norm_num]
  dsimp only
  have ht := simplex_target.1
  obtain ⟨hl,hu⟩ := sigmoid_half
  have hh : 0.8 < 4*sigmoid 0.5*(1-sigmoid 0.5) := by nlinarith
  nlinarith only [mul_lt_mul_of_pos_left (show 0.07 < simplexT-sigmoid 0.5 by linarith)
    (show 0 < 4*sigmoid 0.5*(1-sigmoid 0.5) by linarith),hh]

def activeMap (ρ η x : ℝ) := ρ*x + η*pairedForce simplexT x

structure ActiveRoot (ρ η r : ℝ) : Prop where
  decay : 0.99 ≤ ρ
  strict : ρ < 1
  low : simplexA^2 ≤ η
  high : η ≤ 1
  lower : 0.5 < r
  upper : r < 0.68
  target : sigmoid (2*r^2) < simplexT
  fixed : ρ+η*forceRatio simplexT r = 1

theorem active_root_exists {ρ η : ℝ} (hd : 0.99 ≤ ρ) (hd' : ρ < 1)
    (hl : simplexA^2 ≤ η) (hu : η ≤ 1) : ∃ r, ActiveRoot ρ η r := by
  have hp : 0 < η := lt_of_lt_of_le (by norm_num [simplexA]) hl
  have hf : 0 < forceRatio simplexT 0.5 := by
    have h := ratio_half_lower
    unfold simplexA at h
    linarith
  let f := fun x => ρ + η * forceRatio simplexT x
  have hc : Continuous f := by unfold f forceRatio; fun_prop
  have h₁ : 1 < f 0.5 := by
    unfold f
    linarith [ratio_half_lower,mul_le_mul_of_nonneg_right hl hf.le]
  have hm (x : ℝ) (h : simplexT ≤ sigmoid (2*x^2)) : f x < 1 := by
    have hn : forceRatio simplexT x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) (sigmoid_nonneg _))
        (sub_nonneg.mpr (sigmoid_le_one _))) (sub_nonpos.mpr h)
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le hn)).trans_lt hd'
  have h₂ := hm _ (simplex_target.2.trans sigmoid_upper_field.1).le
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (by norm_num : (0.5:ℝ) ≤ 0.68)
    hc.continuousOn (show 1 ∈ Icc (f 0.68) (f 0.5) from ⟨h₂.le,h₁.le⟩)
  refine ⟨r,hd,hd',hl,hu,hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_,?_,he⟩
  · rintro rfl; exact h₁.ne he.symm
  · rintro rfl; exact h₂.ne he
  · exact lt_of_not_ge (fun h => (hm r h).ne he)

variable {ρ η r x : ℝ}

theorem active_deriv (ρ η x : ℝ) :
    HasDerivAt (activeMap ρ η) (ρ+η*forceSlope simplexT x) x := by
  have he := ((hasDerivAt_id' x).const_mul ρ).add
    ((force_deriv simplexT x).const_mul η)
  rw [mul_one] at he
  exact he

theorem active_mul (ρ η x : ℝ) :
    activeMap ρ η x = (ρ+η*forceRatio simplexT x)*x := by
  rw [activeMap,force_ratio]
  ring

theorem ActiveRoot.at_root (h : ActiveRoot ρ η r) : activeMap ρ η r = r := by
  rw [active_mul,h.fixed,one_mul]

theorem ActiveRoot.slope (h : ActiveRoot ρ η r) :
    -0.47 < forceSlope simplexT r ∧ forceSlope simplexT r < 0 := by
  obtain ⟨hl,hu⟩ := force_slope_range (by linarith [h.lower] : 0 ≤ r) h.target.le
  exact ⟨hl,hu h.lower.le⟩

theorem ActiveRoot.increase (h : ActiveRoot ρ η r) (hx : 0 < x) (hr : x < r) :
    x < activeMap ρ η x := by
  have he := force_decreasing hx.le hr h.target.le
  have hp : 0 < η := lt_of_lt_of_le (by norm_num [simplexA]) h.low
  rw [active_mul]
  exact lt_mul_of_one_lt_left hx (by linarith [h.fixed,mul_lt_mul_of_pos_left he hp])

theorem ActiveRoot.unique (h : ActiveRoot ρ η r) (hx : 0 < x) (he : activeMap ρ η x = x) :
    x = r := by
  have hp : 0 < η := lt_of_lt_of_le (by norm_num [simplexA]) h.low
  have hm : ρ+η*forceRatio simplexT x = 1 := by
    rw [active_mul] at he
    exact mul_right_cancel₀ hx.ne' (by rw [one_mul]; exact he)
  have ht : sigmoid (2*x^2) ≤ simplexT := by
    by_contra! hu
    have hn : forceRatio simplexT x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) (sigmoid_nonneg _))
        (sub_nonneg.mpr (sigmoid_le_one _))) (sub_nonpos.mpr hu.le)
    linarith [h.strict,mul_nonpos_of_nonneg_of_nonpos hp.le hn]
  rcases lt_trichotomy x r with hl|hl|hl
  · exact False.elim ((h.increase hx hl).ne he.symm)
  · exact hl
  · have hh := force_decreasing (by linarith [h.lower] : 0 ≤ r) hl ht
    linarith [h.fixed,mul_lt_mul_of_pos_left hh hp]

theorem active_continuous (ρ η : ℝ) : Continuous (activeMap ρ η) :=
  continuous_iff_continuousAt.mpr fun x => (active_deriv ρ η x).continuousAt

theorem ActiveRoot.mono (h : ActiveRoot ρ η r) :
    StrictMonoOn (activeMap ρ η) (Icc 0 r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (active_continuous _ _).continuousOn
  intro y hy
  obtain ⟨hy,hy'⟩ := interior_subset (s := Icc (0:ℝ) r) hy
  have ht := sigmoid_le (show 2*y^2 ≤ 2*r^2 by gcongr)
  have hl := (force_slope_range hy (ht.trans h.target.le)).1
  have hp : 0 < η := lt_of_lt_of_le (by norm_num [simplexA]) h.low
  rw [(active_deriv _ _ _).deriv]
  linarith [mul_lt_mul_of_pos_left hl hp,h.high,h.decay]

theorem ActiveRoot.iterates (h : ActiveRoot ρ η r) (hx : x ∈ Ioc 0 r) (n : ℕ) :
    (activeMap ρ η)^[n] x ∈ Ioc 0 r ∧ (activeMap ρ η)^[n] x ≤ (activeMap ρ η)^[n+1] x := by
  have hu (y : ℝ) (hy : y ∈ Ioc 0 r) : y ≤ activeMap ρ η y ∧ activeMap ρ η y ≤ r := by
    rcases hy.2.eq_or_lt with he|he
    · subst y; simp [h.at_root]
    · have hh := h.mono (show y ∈ Icc 0 r from ⟨hy.1.le,hy.2⟩)
        (show r ∈ Icc 0 r from ⟨hy.1.le.trans hy.2,le_rfl⟩) he
      rw [h.at_root] at hh
      exact ⟨(h.increase hy.1 he).le,hh.le⟩
  have hb : (activeMap ρ η)^[n] x ∈ Ioc 0 r := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans_le (hu _ ih).1,(hu _ ih).2⟩
  rw [Function.iterate_succ_apply']
  exact ⟨hb,(hu _ hb).1⟩

theorem ActiveRoot.converges (h : ActiveRoot ρ η r) (hx : x ∈ Ioc 0 r) :
    reaches (activeMap ρ η) x r := by
  let v := fun n => (activeMap ρ η)^[n] x
  have hb : BddAbove (range v) := ⟨r,by rintro _ ⟨n,rfl⟩; exact (h.iterates hx n).1.2⟩
  have ht := tendsto_atTop_ciSup (f := v) (monotone_nat_of_le_succ fun n => (h.iterates hx n).2) hb
  have he : activeMap ρ η (⨆ n, v n) = ⨆ n, v n := by
    apply tendsto_nhds_unique ((active_continuous ρ η).continuousAt.tendsto.comp ht)
    simpa only [v,Function.iterate_succ_apply',Function.comp_def] using
      (tendsto_add_atTop_iff_nat 1).mpr ht
  rw [h.unique (lt_of_lt_of_le (show 0 < v 0 from hx.1) (le_ciSup hb 0)) he] at ht
  exact ht
end
end GaussianComparison.Attention.Shortcut
