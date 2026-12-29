import GaussianComparison.Attention.ShortcutPairSpan
/-! Paper VII. Nonconstancy of the pair test by two finite antipodal probes. -/
namespace GaussianComparison.Attention.Shortcut
open Real Set Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem large_slope_ratio {T l : ℝ} (ht : T ≤ 0.88) (hl : 100 ≤ l) :
    0 < logitSlope T (sigmoid l) ∧
    -logitSlope T (sigmoid l) ≤ slopeDerivative T (sigmoid l) ∧
    2*slopeDerivative T (sigmoid l) ≤ -logitSlope T (sigmoid l) := by
  have hz := sigmoid_large hl
  have hu := sigmoid_le_one l
  have hp := sigmoid_pos l
  have hq := sub_pos.mpr (sigmoid_lt_one l)
  have hh : 0 < sigmoid l - T := by linarith
  have ha : 0 < logitSlope T (sigmoid l) := mul_pos (mul_pos hh hp) hq
  refine ⟨ha,?_,?_⟩
  · unfold slopeDerivative
    unfold logitSlope at *
    linarith [mul_nonneg ha.le hq.le,sq_nonneg (sigmoid l*(1-sigmoid l))]
  · have hm : sigmoid l*(1-sigmoid l) ≤ 0.01 := by nlinarith
    have hn := mul_le_mul_of_nonneg_right (show 2*(sigmoid l*(1-sigmoid l)) ≤
      0.9*(sigmoid l-T) by linarith) (mul_pos hp hq).le
    have he := mul_le_mul_of_nonneg_left hz ha.le
    unfold slopeDerivative
    unfold logitSlope at *
    linarith

def probeTest (T r a q b : ℝ) :=
  logitSlope T (sigmoid (2*r^2)) * (r*a+q*b) +
    4*slopeDerivative T (sigmoid (2*r^2))*r^2*q*b

theorem probe_separation {T U r a q b : ℝ} (ht : T ≤ 0.88) (hu : U ≤ 0.88)
    (hr : 10 < r) (hq : q ≠ 0)
    (h : probeTest T r a q b = 0) (h' : probeTest U (2*r) (2*a) (2*q) (2*b) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨hp,hl,_⟩ := large_slope_ratio ht (show 100 ≤ 2*r^2 by nlinarith)
  obtain ⟨hp',_,hu'⟩ := large_slope_ratio hu (show 100 ≤ 2*(2*r)^2 by nlinarith)
  have hd : 0 < logitSlope U (sigmoid (2*(2*r)^2))*slopeDerivative T (sigmoid (2*r^2)) -
      4*logitSlope T (sigmoid (2*r^2))*slopeDerivative U (sigmoid (2*(2*r)^2)) := by
    linarith only [mul_le_mul_of_nonneg_left hl hp'.le,mul_le_mul_of_nonneg_left hu' hp.le,
      mul_pos hp hp']
  unfold probeTest at h h'
  have he : (logitSlope U (sigmoid (2*(2*r)^2))*slopeDerivative T (sigmoid (2*r^2)) -
      4*logitSlope T (sigmoid (2*r^2))*slopeDerivative U (sigmoid (2*(2*r)^2))) * (r^2*q*b) = 0 := by
    linear_combination logitSlope U (sigmoid (2*(2*r)^2))/4 * h -
      logitSlope T (sigmoid (2*r^2))/16 * h'
  have hh : 0 < r := by linarith
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd.ne')).resolve_left
    (mul_ne_zero (by positivity) hq)
  rw [hb] at h
  simp [hp.ne',hh.ne'] at h
  exact ⟨h,hb⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem antipodal_row (y w q a b : E) (t : ℝ) :
    rowTest y (y+y) w q a b t = 4*probeTest (t+1/2) ⟪y,w⟫_ℝ ⟪y,a⟫_ℝ ⟪y,q⟫_ℝ ⟪y,b⟫_ℝ := by
  have he : logit y (y+y) w = 2*⟪y,w⟫_ℝ^2 := by rw [logit,inner_add_left]; ring
  simp only [rowTest,probeTest,he,mixedLogit,inner_add_left]
  ring

theorem antipodal_test (v u w q a b y : E) (d : ℝ) :
    pairTest v u d (rawPair (y-u) (-(y-u))) w q a b =
      ‖(y-u)- -(y-u)‖^2/d * (8*probeTest
        (teacherField (⟪v,y-u⟫_ℝ, -⟪v,y-u⟫_ℝ)+1/2)
        ⟪y,w⟫_ℝ ⟪y,a⟫_ℝ ⟪y,q⟫_ℝ ⟪y,b⟫_ℝ) := by
  unfold pairTest
  rw [raw_example]
  have h₁ : y-u- -(y-u)+2 • u = y+y := by rw [two_smul]; abel
  have h₂ : -(y-u)-u = -y := by abel
  have h₃ (r : ℝ) : teacherField (-r,r) = teacherField (r,-r) := by
    unfold teacherField teacherLogit
    congr 1
    dsimp
    ring
  simp only [Example.p,h₁,h₂,sub_add_cancel,inner_neg_right,h₃]
  rw [show -(y+y) = -y + -y by abel,antipodal_row,antipodal_row]
  simp only [inner_neg_left,probeTest,neg_sq]
  ring

theorem zero_inner_open {y a : E} (h : ∀ᶠ z in 𝓝 y, ⟪z,a⟫_ℝ = 0) : a = 0 := by
  have he : (innerSL ℝ a : E → ℝ) =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [h] with z hz
    rw [innerSL_apply_apply,real_inner_comm]
    exact hz
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [(innerSL ℝ a).hasFDerivAt.fderiv] at hh
  simp at hh
  exact inner_self_eq_zero.mp (show ⟪a,a⟫_ℝ = 0 by
    rw [← innerSL_apply_apply,hh]; rfl)

theorem pair_test_nontrivial {v u w q a b : E} {d : ℝ} (hd : 0 < d)
    (hw : w ≠ 0) (hq : q ≠ 0)
    (h : ∀ X, pairTest v u d X w q a b = 0) : a = 0 ∧ b = 0 := by
  let R := 10 + |⟪u,w⟫_ℝ|
  have hr : 10 ≤ R := by unfold R; linarith [abs_nonneg ⟪u,w⟫_ℝ]
  have hr' : ⟪u,w⟫_ℝ < R := by unfold R; linarith [le_abs_self ⟪u,w⟫_ℝ]
  let y₀ := ((R+1)/‖w‖^2) • w
  have h₀ : R < ⟪y₀,w⟫_ℝ := by
    unfold y₀
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (by positivity)]
    linarith
  have hy : ∃ y : E, R < ⟪y,w⟫_ℝ ∧ ⟪y,q⟫_ℝ ≠ 0 := by
    by_contra! hh
    apply hq
    apply zero_inner_open (y := y₀)
    filter_upwards [(show Continuous (fun y => ⟪y,w⟫_ℝ) by fun_prop).continuousAt.eventually
      (lt_mem_nhds h₀)] with y hy
    exact hh y hy
  obtain ⟨y,hy,hy'⟩ := hy
  let T := fun z => teacherField (⟪v,z-u⟫_ℝ,-⟪v,z-u⟫_ℝ)+1/2
  have ht (z : E) : T z ≤ 0.88 := by
    unfold T teacherField deviationAt
    linarith [sigmoid_le_one (teacherLogit (⟪v,z-u⟫_ℝ,-⟪v,z-u⟫_ℝ))]
  have hp (z : E) (hz : R < ⟪z,w⟫_ℝ) :
      probeTest (T z) ⟪z,w⟫_ℝ ⟪z,a⟫_ℝ ⟪z,q⟫_ℝ ⟪z,b⟫_ℝ = 0 := by
    have he := h (rawPair (z-u) (-(z-u)))
    rw [antipodal_test] at he
    have hn : (z-u)- -(z-u) ≠ 0 := by
      rw [sub_neg_eq_add,← two_smul ℝ]
      exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr (by intro h'; rw [h'] at hz; linarith))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))).resolve_left
      (by norm_num)
  have he : ∀ᶠ z in 𝓝 y, ⟪z,a⟫_ℝ = 0 ∧ ⟪z,b⟫_ℝ = 0 := by
    filter_upwards [(show Continuous (fun z => ⟪z,w⟫_ℝ) by fun_prop).continuousAt.eventually
      (lt_mem_nhds hy), (show Continuous (fun z => ⟪z,q⟫_ℝ) by fun_prop).continuousAt.eventually
      (isOpen_ne.mem_nhds hy')] with z hz hz'
    change R < ⟪z,w⟫_ℝ at hz
    have hh := hp ((2:ℝ) • z) (by rw [real_inner_smul_left]; linarith)
    simp only [real_inner_smul_left] at hh
    exact probe_separation (ht z) (ht _) (by linarith) hz' (hp z hz) hh
  exact ⟨zero_inner_open (he.mono fun _ h' => h'.1),
    zero_inner_open (he.mono fun _ h' => h'.2)⟩

open Module MeasureTheory

theorem gaussian_pair_separation [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v u : E} (hv : ⟪v,u⟫_ℝ = 0) {d : ℝ} (hd : 0 < d)
    {n : ℕ} (hn : 3*finrank ℝ E + 4 < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ w q a b : E, w ≠ 0 → q ≠ 0 →
      (∀ i, fderiv ℝ (fun Y => pairTest v u d Y w q a b) (X i) = 0) → a = 0 ∧ b = 0 := by
  filter_upwards [pair_constancy hv hd hn] with X h
  exact fun w q a b hw hq hg => pair_test_nontrivial hd hw hq (h w q a b hw hg)

end
end GaussianComparison.Attention.Shortcut
