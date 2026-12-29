import GaussianComparison.Limit.PercSpin

/-! Global uniqueness of a zero-margin replica-symmetric saddle.
The substitution u = 1/(1-q) makes the row term convex. Testing the
dual at t' = t u'/u gives a strict supporting line at each saddle. -/
open Real MeasureTheory Filter Topology
noncomputable section
namespace GaussianComparison.Limit.Perc

/-- The saddle equations in the variable t = √q̂. The second equation
is the zero partial derivative in q with the dual held fixed. -/
structure Saddle (α q t : ℝ) : Prop where
  density : 0 < α
  overlap : q ∈ Set.Ioo (0 : ℝ) 1
  tilt : 0 < t
  spin_eq : q = ∫ z, tanh (t*z)^2 ∂N01
  row_eq : HasDerivAt (fun x => α * rowTerm (odds x)) (-(t^2)/2) q

variable {α q t : ℝ}

theorem response_eq (t : ℝ) : response t = 1 - ∫ z, tanh (t*z)^2 ∂N01 := by
  have hi : Integrable (fun z => tanh (t*z)^2) N01 := by
    refine Integrable.of_bound ?_ 1 ?_
    · simp_rw [tanh_eq_sinh_div_cosh]
      apply Measurable.aestronglyMeasurable
      fun_prop
    · exact ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                                    exact (tanh_sq_lt_one _).le
  unfold response
  have he (z : ℝ) : 1 / cosh (t*z)^2 = 1 - tanh (t*z)^2 := by
    rw [tanh_eq_sinh_div_cosh,div_pow]
    field_simp
    linarith [cosh_sq_sub_sinh_sq (t*z)]
  simp_rw [he]
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]

theorem Saddle.resp (h : Saddle α q t) : response t = 1-q := by
  rw [response_eq,← h.spin_eq]

private lemma odds_ge (hq : q ∈ Set.Ico (0 : ℝ) 1) : 1 ≤ odds q :=
  (one_le_div (sub_pos.mpr hq.2)).mpr (sub_le_self _ hq.1)

set_option maxHeartbeats 600000 in
private lemma row_support (h : Saddle α q t) {v : ℝ} (hv : 1 ≤ v) :
    α * rowTerm (odds q) + (-(t^2)/2 / (odds q)^2) * (v-odds q) ≤ α * rowTerm v := by
  have hu := odds_ge (q := q) ⟨h.overlap.1.le,h.overlap.2⟩
  have hp : 0 < odds q := by linarith
  have hq : 1-1/odds q = q := by unfold odds; rw [one_div_one_div]; ring
  have hd : HasDerivAt (fun x => α * rowTerm x) (-(t^2)/2 / (odds q)^2) (odds q) := by
    have hd1 : HasDerivAt (fun x : ℝ => 1-1/x) (1/(odds q)^2) (odds q) := by
      simp only [one_div]
      convert ((hasDerivAt_id' (odds q)).inv hp.ne').const_sub 1 using 1; ring
    have hh : HasDerivAt (fun x => α * rowTerm (odds x)) (-(t^2)/2) (1-1/odds q) :=
      by rw [hq]; exact h.row_eq
    have he : (fun x => α * rowTerm (odds x)) ∘ (fun x => 1-1/x) = fun x => α * rowTerm x := by
      funext x
      simp [odds]
    have hc := HasDerivAt.comp (h := fun x : ℝ => 1-1/x) (odds q) hh hd1
    rw [he,one_div, ← div_eq_mul_inv] at hc
    exact hc
  have hc : ConvexOn ℝ (Set.Ici 1) (fun x => α * rowTerm x) :=
    row_convex.smul h.density.le
  rcases lt_trichotomy (odds q) v with hlt|he|hgt
  · have hl := hc.le_slope_of_hasDerivAt hu hv hlt hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hlt)] at hl
    linarith
  · rw [he]; simp
  · have hl := hc.slope_le_of_hasDerivAt hv hu hgt hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hgt)] at hl
    linarith

private lemma spin_support (h : Saddle α q t) {v : ℝ} (hne : v ≠ t) :
    spin t + t*(1-q)*(v-t) < spin v := by
  have hd := spin_deriv t
  rw [h.resp] at hd
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hh := spin_strict.slope_lt_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hlt hd
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hlt)] at hh
    linarith
  · have hh := spin_strict.lt_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hgt hd
    rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hgt)] at hh
    linarith

theorem Saddle.minimum (h : Saddle α q t) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hne : r ≠ q) : salpha α q < salpha α r := by
  have ht := h.tilt
  have hq := sub_pos.mpr h.overlap.2
  have hr' := sub_pos.mpr hr.2
  let v := t*(1-q)/(1-r)
  have hv : v ≠ t := by
    unfold v
    rw [ne_eq,div_eq_iff hr'.ne']
    intro he
    exact hne (by linarith [mul_left_cancel₀ ht.ne' he])
  have hl := spin_support h hv
  have hu := row_support h (odds_ge hr)
  rw [entropy_eq α h.overlap.2 ht h.resp]
  refine lt_of_lt_of_le ?_ (entropy_ge α hr.2 (show 0 ≤ v by unfold v; positivity))
  have he : t*(1-q)*(v-t) + (-(t^2)/2 / (odds q)^2) * (odds r-odds q) =
      v^2*(1-r)/2-t^2*(1-q)/2 := by
    unfold odds v
    field_simp
    ring
  unfold dual
  linarith

theorem Saddle.unique (h : Saddle α q t) {r s : ℝ} (h' : Saddle α r s) :
    q = r ∧ t = s := by
  have he : q = r := by
    by_contra hn
    exact (h.minimum ⟨h'.overlap.1.le,h'.overlap.2⟩ (Ne.symm hn)).not_ge
      (h'.minimum ⟨h.overlap.1.le,h.overlap.2⟩ hn).le
  exact ⟨he,response_anti.injOn h.tilt.le h'.tilt.le (by rw [h.resp,h'.resp,he])⟩

theorem Saddle.value (h : Saddle α q t) : sinf α = (salpha α q : EReal) := by
  apply le_antisymm (iInf₂_le q (show q ∈ Set.Ico (0 : ℝ) 1 from ⟨h.overlap.1.le,h.overlap.2⟩))
  refine le_iInf₂ fun r hr => EReal.coe_le_coe_iff.mpr ?_
  by_cases he : r = q
  · exact he ▸ le_rfl
  exact (h.minimum hr he).le

theorem Saddle.threshold (h : Saddle α q t) (hz : salpha α q = 0)
    {a : ℝ} (ha : 0 < a) {n p : ℕ → ℕ} (hs : Sizes a n p) :
    (a ≤ α → Spm false n p = 0 ∧ Spm true n p = 0) ∧
    (α < a → 0 < Spm false n p ∧ Spm false n p ≤ Spm true n p) := by
  have h0 := h.value
  rw [hz,EReal.coe_zero] at h0
  have hc := cor_frozencap ha hs
  constructor
  · intro he
    apply hc.1
    rcases he.eq_or_lt with rfl|hlt
    · exact h0.ge
    have hh := (prop_frozenkm ha).2.2.2 α hlt
    rw [h0] at hh
    have hp : (0:EReal) < ↑((α-a)*log 2) := by
      exact EReal.coe_pos.mpr (mul_pos (sub_pos.mpr hlt) (log_pos (by norm_num)))
    by_contra! hn
    exact hh.not_gt ((EReal.sub_neg (.inr (EReal.coe_ne_top _))
      (.inr (EReal.coe_ne_bot _))).mpr (hn.trans hp))
  · intro hlt
    apply hc.2
    have hh := (prop_frozenkm h.density).2.2.2 a hlt
    rw [h0,zero_sub] at hh
    exact hh.trans_lt (EReal.neg_lt_zero.mpr (EReal.coe_pos.mpr
      (mul_pos (sub_pos.mpr hlt) (log_pos (by norm_num)))))

