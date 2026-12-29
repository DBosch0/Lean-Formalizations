import GaussianComparison.Attention.ShortcutEmpiricalEnergy
/-! Paper VII, Section 10. Vanishing steps and convergence of a fixed-gate path. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric
open scoped InnerProductSpace
noncomputable section

theorem isolated_cluster_limit {M : Type*} [MetricSpace M] {w : ℕ → M}
    {K : Set M} (hk : IsCompact K) (hm : ∀ᶠ i in atTop, w i ∈ K)
    (hs : Tendsto (fun n => dist (w (n+1)) (w n)) atTop (𝓝 0))
    {x : M} (hx : MapClusterPt x atTop w)
    {r : ℝ} (hr : 0 < r)
    (hi : ∀ y ∈ K, MapClusterPt y atTop w → dist y x < r → y = x) :
    Tendsto w atTop (𝓝 x) := by
  have he : ∀ᶠ n in atTop, ¬ (r/3 ≤ dist (w n) x ∧ dist (w n) x ≤ 2*r/3) := by
    by_contra hf
    have hfr : ∃ᶠ n in atTop, w n ∈ K ∩ {y | r/3 ≤ dist y x ∧ dist y x ≤ 2*r/3} := by
      have hf : ∃ᶠ n in atTop, r/3 ≤ dist (w n) x ∧ dist (w n) x ≤ 2*r/3 := hf
      exact hf.and_eventually hm |>.mono fun i h => ⟨h.2,h.1⟩
    have hc : IsClosed {y | r/3 ≤ dist y x ∧ dist y x ≤ 2*r/3} :=
      (isClosed_Icc.preimage (continuous_id.dist continuous_const))
    obtain ⟨y,⟨hy,hl,hu⟩,hcl⟩ := (hk.inter_right hc).exists_mapClusterPt_of_frequently hfr
    have hxy := hi y hy hcl (by linarith)
    rw [hxy,dist_self] at hl
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (he.and (hs.eventually (gt_mem_nhds (show 0 < r/3 by positivity))))
  have hfr : ∃ᶠ i in atTop, dist (w i) x < r/3 :=
    hx.frequently (ball_mem_nhds x (show 0 < r/3 by positivity))
  obtain ⟨m,hmx,hn⟩ := (hfr.and_eventually (eventually_ge_atTop N)).exists
  have hkeep : ∀ i ≥ m, dist (w i) x < r/3 := by
    intro i hi'
    induction i, hi' using Nat.le_induction with
    | base => exact hmx
    | succ i hi' ih =>
      have hstep : dist (w (i+1)) (w i) < r/3 := (hN i (hn.trans hi')).2
      have hu : dist (w (i+1)) x ≤ 2*r/3 := by
        linarith [dist_triangle (w (i+1)) (w i) x]
      exact lt_of_not_ge fun h => (hN (i+1) (by omega)).1 ⟨h,hu⟩
  apply (hk.inter_right (isClosed_closedBall (x := x) (ε := r/3))).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hm,eventually_ge_atTop m] with i h h'
    exact ⟨h,(hkeep i h').le⟩
  · intro y hy h
    have hu := mem_closedBall.mp hy.2
    exact hi y hy.1 h (by linarith)

theorem finite_fixed_limit {M : Type*} [MetricSpace M] {w : ℕ → M} {D : M → M}
    {K : Set M} (hk : IsCompact K) (hm : ∀ᶠ i in atTop, w i ∈ K)
    (hd : Continuous D) (hw : ∀ n, w (n+1) = D (w n))
    (hf : Set.Finite {x | D x = x})
    (hs : Tendsto (fun n => dist (w (n+1)) (w n)) atTop (𝓝 0)) :
    ∃ x, D x = x ∧ Tendsto w atTop (𝓝 x) := by
  have fix (y : M) (hy : MapClusterPt y atTop w) : D y = y := by
    obtain ⟨ψ,hψ,hl⟩ := hy.tendsto_subseq
    have he := (hd.continuousAt.tendsto.comp hl).dist hl
    apply dist_eq_zero.mp
    apply tendsto_nhds_unique he
    simpa only [Function.comp_def,hw] using hs.comp hψ.tendsto_atTop
  obtain ⟨x,_,hx⟩ := hk.exists_mapClusterPt_of_frequently hm.frequently
  have hop := (hf.sdiff (t := {x})).isClosed.isOpen_compl
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hop x (by simp)
  refine ⟨x,fix x hx,isolated_cluster_limit hk hm hs hx hr ?_⟩
  intro y _ hy h
  by_contra hne
  exact hr' (mem_ball.mpr h) ⟨fix y hy,hne⟩

theorem logit_tail (l : ℝ) : |l| * (Real.sigmoid l * (1-Real.sigmoid l)) ≤ 1 := by
  have aux (a : ℝ) (ha : 0 ≤ a) : a * Real.sigmoid (-a) ≤ 1 := by
    rw [Real.sigmoid_def,neg_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp a]
  rcases le_total 0 l with h|h
  · rw [abs_of_nonneg h,← Real.sigmoid_neg]
    calc
      _ ≤ l * (1 * Real.sigmoid (-l)) := by
        gcongr
        · exact Real.sigmoid_nonneg _
        · exact Real.sigmoid_le_one _
      _ ≤ 1 := by simpa using aux l h
  · rw [abs_of_nonpos h]
    calc
      _ ≤ -l * (Real.sigmoid l * 1) := by
        have hp := Real.sigmoid_nonneg l
        gcongr <;> linarith
      _ ≤ 1 := by simpa using aux (-l) (neg_nonneg.mpr h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem row_radial (x p w : E) {k t : ℝ} (hk : 0 ≤ k) (ht : |t| ≤ 1/2) :
    -2*k ≤ ⟪rowGrad x p k t w,w⟫_ℝ := by
  have hb (l : ℝ) : |residual t l| ≤ 1 := by
    unfold residual
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ht, Real.sigmoid_nonneg l, Real.sigmoid_le_one l]
  have hh (l : ℝ) : |score k t l * l| ≤ k := by
    unfold score
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk,
      abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg l) (sub_nonneg.mpr (Real.sigmoid_le_one l)))]
    have he := mul_le_mul_of_nonneg_left (logit_tail l) (mul_nonneg hk (abs_nonneg (residual t l)))
    linarith [mul_le_mul_of_nonneg_left (hb l) hk]
  have ha := (abs_le.mp (hh (logit x p w))).1
  simp only [rowGrad,sym_apply,real_inner_smul_left,inner_add_left]
  unfold logit at *
  linarith only [ha]

variable {ι : Type*} [Fintype ι]

/-- The radial and fixed-point arguments require no upper bound on the weights. -/
def teacherPair (X : Example E) : Prop :=
  0 ≤ X.k ∧ ∃ r s, X.t = deviationAt (r*(r-s)) ∧ X.s = deviationAt (s*(s-r))

def radialConstant (X : ι → Example E) :=
  (Fintype.card ι:ℝ)⁻¹ * ∑ i, 8*(X i).k

theorem update_radial {X : ι → Example E} (hx : ∀ i, teacherPair (X i)) (ρ : ℝ) (u w : E) :
    ⟪update X ρ u w-w,w⟫_ℝ ≤ -2*ρ*‖w‖^2+radialConstant X := by
  have h (i : ι) : -2*⟪(X i).grad u w,w⟫_ℝ ≤ 8*(X i).k := by
    obtain ⟨hk,r,s,ht,hs⟩ := hx i
    unfold Example.grad
    rw [inner_add_left,ht,hs]
    linarith only [row_radial ((X i).x+u) ((X i).p+2 • u) w hk (deviation_bound (r*(r-s))),
      row_radial ((X i).y-u) (-((X i).p+2 • u)) w hk (deviation_bound (s*(s-r)))]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum] at hh
  unfold update empGrad radialConstant
  simp only [inner_sub_left,real_inner_smul_left,inner_add_left,sum_inner,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (Fintype.card ι:ℝ)⁻¹ by positivity)]

theorem energy_update_continuous (X : ι → Example E) (ρ : ℝ) (u : E) :
    Continuous (update X ρ u) := by
  unfold update empGrad Example.grad rowGrad score residual logit
  fun_prop (disch := exact Real.continuous_sigmoid)

theorem radial_limit [FiniteDimensional ℝ E] {D : E → E} (hd : Continuous D)
    {ρ C : ℝ} (hr : 0 < ρ) (hb : ∀ w, ⟪D w-w,w⟫_ℝ ≤ -2*ρ*‖w‖^2+C)
    (hf : Set.Finite {x | D x = x}) {w : ℕ → E} (hw : ∀ n, w (n+1) = D (w n))
    (hs : Tendsto (fun i => ‖w (i+1)-w i‖) atTop (𝓝 0)) :
    ∃ x, D x = x ∧ Tendsto w atTop (𝓝 x) := by
  have hm : ∀ᶠ i in atTop, w i ∈ closedBall (0:E) (max (1/ρ) C) := by
    filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with i hi
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    obtain ⟨hl,hu⟩ := max_lt_iff.mp h
    rw [div_lt_iff₀ hr] at hl
    have hv : ‖D (w i)-w i‖ < 1 := by rw [← hw i]; exact hi
    have ha := (abs_le.mp (abs_real_inner_le_norm (D (w i)-w i) (w i))).1
    linarith [hb (w i),mul_le_mul_of_nonneg_right hv.le (norm_nonneg (w i)),
      mul_le_mul_of_nonneg_right hl.le (norm_nonneg (w i))]
  exact finite_fixed_limit (isCompact_closedBall _ _) hm hd hw hf (by simpa [dist_eq_norm] using hs)


variable [FiniteDimensional ℝ E]

theorem empirical_fixed_limit {X : ι → Example E} {u : E}
    (hx : ∀ i, teacherPair (X i)) {ρ : ℝ} (hr : 0 < ρ)
    (hf : Set.Finite {x | update X ρ u x = x})
    {w : ℕ → E} (hw : ∀ n, w (n+1) = update X ρ u (w n))
    (hs : Tendsto (fun i => ‖w (i+1)-w i‖) atTop (𝓝 0)) :
    ∃ x, update X ρ u x = x ∧ Tendsto w atTop (𝓝 x) :=
  radial_limit (energy_update_continuous X ρ u) hr (update_radial hx ρ u) hf hw hs

theorem cofinal_fixed_limit [Nonempty ι] {X : ι → Example E} {u : E}
    (hx : ∀ i, validPair (X i)) (hs : stackBound X u) {ρ : ℝ} (hr : 0 < ρ)
    (hf : Set.Finite {x | update X ρ u x = x})
    {w : ℕ → E} (hw : ∀ n, w (n+1) = update X ρ u (w n))
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d)
    {b C : ℝ} (hb : b < (1-ρ-0.571)/0.101)
    (sub : ∀ n, ∃ N ≥ n, pathChange cost X u w N ≤ b*stepEnergy w N+C) :
    ∃ x, update X ρ u x = x ∧ Tendsto w atTop (𝓝 x) :=
  empirical_fixed_limit (fun i => ⟨(hx i).1.1,(hx i).2⟩) hr hf hw (path_cofinal hx hs hr.le hw hc hb sub)

theorem nonconvergent_ratio [Nonempty ι] {X : ι → Example E} {u : E}
    (hx : ∀ i, validPair (X i)) (hs : stackBound X u) {ρ : ℝ} (hr : 0 < ρ)
    (hf : Set.Finite {x | update X ρ u x = x})
    {w : ℕ → E} (hw : ∀ n, w (n+1) = update X ρ u (w n))
    {cost : ℝ → ℝ} (hc : ∀ d, clippedChange d ≤ cost d)
    (hn : ¬ ∃ x, Tendsto w atTop (𝓝 x)) :
    Tendsto (stepEnergy w) atTop atTop ∧ ∀ b : ℝ, b < (1-ρ-0.571)/0.101 →
      ∀ᶠ n in atTop, b < pathChange cost X u w n/stepEnergy w n := by
  apply path_divergent hx hs hr.le hw hc
  intro h
  obtain ⟨x,_,hl⟩ := empirical_fixed_limit (fun i => ⟨(hx i).1.1,(hx i).2⟩) hr hf hw h
  exact hn ⟨x,hl⟩

end
end GaussianComparison.Attention.Shortcut
