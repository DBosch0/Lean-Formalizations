import GaussianComparison.Attention.ShortcutLogTrack

/-! Paper VII, Theorem 5.1. Passage from logarithmic tracking to the
two basins, conditional on the axial and transverse certificates. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v x : E}
  {ρ M N S f s δ : ℝ}

theorem near_axis {a b y : E} (hb : ‖b‖ = 1)
    (_ha : 0 < ⟪a,y⟫_ℝ) (hc : 0 < ⟪b,y⟫_ℝ)
    (lo : s ≤ totalSize a b y) (up : totalSize a b y ≤ 2*s)
    (hd : δ ≤ s/4) (he : ⟪b,y⟫_ℝ < δ) (hr : ‖normalPart a b y‖ < δ) :
    ⟪a,y⟫_ℝ ∈ Set.Icc (s/2) (2*s) ∧ dist y (⟪a,y⟫_ℝ • a) < 2*δ := by
  unfold totalSize at lo up
  refine ⟨⟨by linarith,by linarith [norm_nonneg (normalPart a b y)]⟩,?_⟩
  rw [dist_eq_norm]
  have hit := norm_le_norm_sub_add (y-⟪a,y⟫_ℝ • a) (⟪b,y⟫_ℝ • b)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,hb,mul_one,← normal_apply] at hit
  linarith

theorem near_teacher {y : E} (h : Axes u v)
    (ha : 0 < ⟪u,y⟫_ℝ) (hc : 0 < ⟪v,y⟫_ℝ)
    (lo : s ≤ totalSize u v y) (up : totalSize u v y ≤ 2*s)
    (hd : δ ≤ s/4) (he : ⟪u,y⟫_ℝ < δ) (hr : ‖normalPart u v y‖ < δ) :
    ⟪v,y⟫_ℝ ∈ Set.Icc (s/2) (2*s) ∧ dist y (⟪v,y⟫_ℝ • v) < 2*δ := by
  have eq : normalPart v u y = normalPart u v y := by rw [normal_apply,normal_apply]; abel
  have et : totalSize v u y = totalSize u v y := by unfold totalSize; rw [eq,add_comm ⟪v,y⟫_ℝ]
  exact near_axis h.unitU hc ha (lo.trans et.ge) (et.le.trans up) hd he (by rwa [eq])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure BasinData (u v : E) (ρ M N S : ℝ) : Prop where
  axes : Axes u v
  order : GainOrder ρ
  scalar : LogisticAxes (2*ρ) M N S
  pos : attracts (logisticMap u v ρ true) (M • u)
  sem : attracts (logisticMap u v ρ true) (S • v)
  common : attracts (logisticMap u v ρ false) (S • v)

theorem BasinData.axis_basins (h : BasinData u v ρ M N S) (hs : 0 < s) (sm : 2*s ≤ 1/2) :
    ∃ δ > 0, δ ≤ s/4 ∧ ∀ t ∈ Set.Icc (s/2) (2*s), ∀ y : E,
      (dist y (t • u) < 2*δ → reaches (logisticMap u v ρ true) y (M • u)) ∧
      (dist y (t • v) < 2*δ → ∀ i : ℕ,
        reaches (logisticMap u v ρ true) ((logisticMap u v ρ false)^[i] y) (S • v)) := by
  let F := logisticMap u v ρ true
  let G := logisticMap u v ρ false
  have cf : Continuous F := logistic_continuous _ _ _ _
  have cg : Continuous G := logistic_continuous _ _ _ _
  obtain ⟨pos,_,sem⟩ := h.scalar.limits h.axes
  have bound (t : ℝ) (ht : t ∈ Set.Icc (s/2) (2*s)) : 0 < t ∧ t^2 ≤ 1/4 := by
    constructor <;> nlinarith [ht.1,ht.2]
  have hp : ∀ t ∈ Set.Icc (s/2) (2*s), ∀ᶠ y in 𝓝 (t • u), reaches F y (M • u) :=
    fun t ht => h.pos.open_basin cf (pos.2 t (bound t ht).1 (bound t ht).2)
  have hc : ∀ t ∈ Set.Icc (s/2) (2*s), ∀ᶠ y in 𝓝 (t • v),
      ∀ i : ℕ, reaches F (G^[i] y) (S • v) := by
    intro t ht
    have hq : t^2 ≤ 3/4 := by linarith [(bound t ht).2]
    apply common_basin h.sem h.common cf cg ((sem false).2 t (bound t ht).1 hq)
    intro i
    have same (b : Bool) (n : ℕ) : (logisticMap u v ρ b)^[n] (t • v) =
        (axisStep semGain (2*ρ))^[n] t • v := by
      induction n with
      | zero => simp only [Function.iterate_zero_apply]
      | succ n ih =>
        rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
        exact popStep_semantic h.axes ρ _ b
    have eq : G^[i] (t • v) = F^[i] (t • v) := (same false i).trans (same true i).symm
    rw [eq,shift_reaches]
    exact (sem true).2 t (bound t ht).1 hq
  obtain ⟨d,hd,p⟩ := compact_near (axis := fun t : ℝ => t • u) (by fun_prop) hp
  obtain ⟨e,he,c⟩ := compact_near (axis := fun t : ℝ => t • v) (by fun_prop) hc
  let δ := min (s/4) (min (d/2) (e/2))
  have hm := min_le_right (s/4) (min (d/2) (e/2))
  refine ⟨δ,by unfold δ; positivity,min_le_left _ _,fun t ht y => ⟨fun hy => p t ht y ?_,
    fun hy => c t ht y ?_⟩⟩
  · linarith [show δ ≤ d/2 from hm.trans (min_le_left _ _)]
  · linarith [show δ ≤ e/2 from hm.trans (min_le_right _ _)]

theorem logistic_duration (h : BasinData u v ρ M N S)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) :
    ∃ D > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : ℕ,
      let F := logisticMap u v ρ true
      let y := (logisticMap u v ρ false)^[K] (ε • x)
      ((K:ℝ) ≤ logisticCritical ρ * log (1/ε)-D → reaches F y (M • u)) ∧
      (logisticCritical ρ * log (1/ε)+D ≤ (K:ℝ) → reaches F y (S • v)) := by
  obtain ⟨f,s,hs,sm⟩ := h.order.scale u
  obtain ⟨δ,hd,small,basins⟩ := h.axis_basins hs.radius sm
  obtain ⟨D,_,hp,band⟩ := logistic_exit_band h.axes h.order hs hm hc hd
  refine ⟨D,hp,?_⟩
  filter_upwards [band] with ε hε
  intro K F y
  obtain ⟨n,p,c,lo,up,r,early,late,before,_⟩ := hε K
  constructor
  · intro hk
    have kn : K ≤ n := by
      by_contra! hn
      unfold totalSize at lo
      linarith only [lo,early hk,before hn.le,r,small,hs.radius]
    obtain ⟨ht,near⟩ := near_axis h.axes.unitV p c lo up small (early hk) r
    have hit := (basins _ ht _).1 near
    rw [blockPath,min_eq_right kn] at hit
    exact (shift_reaches F _ y (n-K)).mp hit
  · intro hk
    obtain ⟨ht,near⟩ := near_teacher h.axes p c lo up small (late hk) r
    have hit := (basins _ ht _).2 near
    rcases le_total K n with kn|nk
    · have h0 := hit 0
      rw [Function.iterate_zero_apply,blockPath,min_eq_right kn] at h0
      exact (shift_reaches F _ y (n-K)).mp h0
    · have h0 := hit (K-n)
      rw [blockPath,Nat.sub_eq_zero_of_le nk,Function.iterate_zero_apply,min_eq_left nk,
        ← Function.iterate_add_apply,Nat.sub_add_cancel nk] at h0
      exact h0


theorem logistic_orbit_tube (u v : E) (ρ : ℝ) (b : Bool) {z w : E}
    (hz : reaches (logisticMap u v ρ b) z w) :
    ∃ D : ℝ, 1 < D ∧ ∀ (y : E) (n : ℕ), D^n*dist y z < 1 →
      dist ((logisticMap u v ρ b)^[n] y) ((logisticMap u v ρ b)^[n] z) ≤ D^n*dist y z := by
  let G := logisticMap u v ρ b
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:E)).mp
    (Metric.isBounded_range_of_tendsto _ hz)
  obtain ⟨D,hD,hl⟩ := logistic_lipschitz u v ρ b (R+1)
  have hd := zero_lt_one.trans hD
  refine ⟨D,hD,?_⟩
  intro y n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn ⊢
    have sm : D^n*dist y z < 1 :=
      lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hD.le) hn
    have inZ : dist (G^[n] z) 0 ≤ R := hR (Set.mem_range_self n)
    have inY : dist (G^[n] y) 0 ≤ R+1 :=
      (dist_triangle _ (G^[n] z) _).trans (add_le_add (le_trans (ih sm) sm.le) inZ |>.trans
        (le_of_eq (add_comm _ _)))
    rw [dist_zero_right] at inZ inY
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',dist_eq_norm]
    refine (hl _ _ inY (le_trans inZ (by linarith))).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (ih sm) hd.le

theorem GainOrder.critical_range (h : GainOrder ρ) :
    0 < logisticCritical ρ ∧ logisticCritical ρ < 1/log (teacherGain ρ) := by
  obtain ⟨hu,hh,hp⟩ := h.logs
  have gap := clock_gap _ _ _ 1 0 hu hh hp (by norm_num)
  exact ⟨gap.1,gap.2.1⟩

theorem logistic_reverse (h : BasinData u v ρ M N S)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) :
    ∃ (L K₀ : ℕ) (T : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K ≥ K₀, ∀ J : ℕ,
      log (1/ε)/log (positionGain ρ true) + T + L*(K:ℝ) ≤ J →
      reaches (logisticMap u v ρ true)
        ((logisticMap u v ρ false)^[K] ((logisticMap u v ρ true)^[J] (ε • x))) (M • u) := by
  let F := logisticMap u v ρ true
  let G := logisticMap u v ρ false
  have cf : Continuous F := logistic_continuous _ _ _ _
  obtain ⟨p,o,_⟩ := h.scalar.limits h.axes
  have hz : reaches G (M • u) (N • u) := o.2 M h.scalar.pos.positive h.scalar.pos.within
  have hw : reaches F (N • u) (M • u) := p.2 N h.scalar.off.positive h.scalar.off.within
  obtain ⟨r,q,hr,hq,hq1,step⟩ := h.pos
  obtain ⟨L,K₀,budget⟩ := reverse_budget_of_tube cf (logistic_orbit_tube u v ρ false hz)
    hr hq hq1 step hz hw
  obtain ⟨f,s,hs,sm⟩ := h.order.scale u
  let seg := (fun t : ℝ => t • u) '' Set.Icc (s/2) (2*s)
  have comp : IsCompact seg := isCompact_Icc.image (by fun_prop)
  have basin : ∀ y ∈ seg, reaches F y (M • u) := by
    rintro _ ⟨t,ht,rfl⟩
    exact p.2 t (by linarith [hs.radius,ht.1]) (by nlinarith [ht.1,ht.2,hs.radius])
  obtain ⟨i,d,hd,enter⟩ := uniform_entry cf hr hq1 step comp basin
  let δ := min (s/4) (d/2)
  have hδ : 0 < δ := lt_min (by linarith [hs.radius]) (by positivity)
  obtain ⟨D,T,_,band⟩ := logistic_exit_band h.axes h.order hs hm hc hδ
  let P := log (positionGain ρ true)
  obtain ⟨hu,hh,hp⟩ := h.order.logs
  have hP : 0 < P := (hu.trans hh).trans hp
  refine ⟨L,K₀,T/P+i,?_⟩
  filter_upwards [band,log_scale.eventually (eventually_ge_atTop (D/logisticCritical ρ))] with ε esc hε
  obtain ⟨n,a,c,lo,up,small,early,_,_,time⟩ := esc 0
  have he := early (by
    rw [Nat.cast_zero]
    linarith [(div_le_iff₀ h.order.critical_range.1).mp hε])
  obtain ⟨ht,near⟩ := near_axis h.axes.unitV a c lo up (min_le_left _ _) he small
  have inside := enter _ ⟨_,ht,rfl⟩ _ (near.trans_le (by linarith [show δ ≤ d/2 from min_le_right _ _]))
  rw [blockPath,Nat.sub_zero,min_eq_right (Nat.zero_le _),Function.iterate_zero_apply,
    ← Function.iterate_add_apply] at inside
  have hn : (n:ℝ) ≤ log (1/ε)/P + T/P := by
    rw [← add_div]
    exact (le_div_iff₀ hP).mpr (by rw [mul_comm]; exact time rfl)
  intro K hk J hj
  have le : i+n+L*K ≤ J := by
    have le' : (i:ℝ)+n+(L:ℝ)*K ≤ J := by linarith only [hn,hj]
    exact_mod_cast le'
  have res := budget K hk _ inside (J-(i+n)) (by omega)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i+n ≤ J)] at res
  exact res


theorem logistic_matched (h : BasinData u v ρ M N S)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) :
    ∃ (D T : ℝ) (L : ℕ), 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K J : ℕ,
      logisticCritical ρ * log (1/ε) + D ≤ (K:ℝ) →
      log (1/ε)/log (positionGain ρ true) + T + L*(K:ℝ) ≤ J →
      let F := logisticMap u v ρ true
      let G := logisticMap u v ρ false
      reaches F (F^[J] (G^[K] (ε • x))) (S • v) ∧
      reaches F (G^[K] (F^[J] (ε • x))) (M • u) := by
  obtain ⟨L,K₀,T,rev⟩ := logistic_reverse h hm hc
  obtain ⟨D,hd,fwd⟩ := logistic_duration h hm hc
  refine ⟨D+K₀,T,L,by positivity,?_⟩
  filter_upwards [fwd,rev,log_scale.eventually (eventually_ge_atTop 0)] with ε fw rv hr
  intro K J hk hj F G
  have hk₀ : (K₀:ℝ) ≤ K := by
    linarith only [hk,hd,mul_nonneg h.order.critical_range.1.le hr]
  exact ⟨(shift_reaches _ _ _ J).mpr ((fw K).2 (by linarith [Nat.cast_nonneg (α := ℝ) K₀])),
    rv K (by exact_mod_cast hk₀) J hj⟩

theorem logistic_ceil (h : BasinData u v ρ M N S)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) :
    ∃ L : ℕ, ∀ k j : ℝ, logisticCritical ρ < k → 1/log (positionGain ρ true)+L*k < j →
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let R := log (1/ε)
      let F := logisticMap u v ρ true
      let G := logisticMap u v ρ false
      reaches F (F^[⌈j*R⌉₊] (G^[⌈k*R⌉₊] (ε • x))) (S • v) ∧
      reaches F (G^[⌈k*R⌉₊] (F^[⌈j*R⌉₊] (ε • x))) (M • u) := by
  obtain ⟨D,T,L,_,sched⟩ := logistic_matched h hm hc
  let P := log (positionGain ρ true)
  refine ⟨L,?_⟩
  intro k j hk hj
  change 1/P+L*k < j at hj
  filter_upwards [sched,log_scale.eventually (eventually_ge_atTop 0),
    log_scale.eventually (eventually_ge_atTop (D/(k-logisticCritical ρ))),
    log_scale.eventually (eventually_ge_atTop ((T+L)/(j-(1/P+L*k))))] with ε hs hr hd ht
  let R := log (1/ε)
  have pk := h.order.critical_range.1.trans hk
  apply hs ⌈k*R⌉₊ ⌈j*R⌉₊
  · apply le_trans _ (Nat.le_ceil _)
    have := (div_le_iff₀ (sub_pos.mpr hk)).mp hd
    change logisticCritical ρ*R+D ≤ k*R
    linarith only [this]
  · apply le_trans _ (Nat.le_ceil _)
    have up := Nat.ceil_lt_add_one (mul_nonneg pk.le hr)
    have ht' := (div_le_iff₀ (sub_pos.mpr hj)).mp ht
    change R/P + T + L*(⌈k*R⌉₊:ℝ) ≤ j*R
    rw [show R/P = R*(1/P) by ring]
    linarith only [ht',mul_le_mul_of_nonneg_left up.le (Nat.cast_nonneg (α := ℝ) L)]

end
end GaussianComparison.Attention.Shortcut
