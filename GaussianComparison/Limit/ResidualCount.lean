import GaussianComparison.Limit.ResidualLaw

/-! Exponential rate and concentration of the selected population. -/
noncomputable section
open Real MeasureTheory Matrix Filter Topology ProbabilityTheory Set
open scoped ENNReal
open GaussianComparison.Static
namespace GaussianComparison.Limit.Planted

private lemma measure_band_eq {m : ℕ} (hm : 1 ≤ m) (y y' : ℝ) :
    shellUnif (m + 1) {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ∈ Icc (-y') (-y)} =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * (Icc (-y') (-y)).indicator 1 (cos θ)) / Bsin m := by
  have hF : Measurable ((Icc (-y') (-y)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Icc
  rw [← lintegral_coord_law hm _ hF, ← lintegral_shell_first _ hF]
  have hms : MeasurableSet {R : Mat (m + 1) 1 | R 0 0 / √((m + 1 : ℕ) : ℝ) ∈ Icc (-y') (-y)} :=
    measurableSet_Icc.preimage ((measurable_mat_entry 0 0).div_const _)
  rw [← lintegral_indicator_one hms]
  refine lintegral_congr fun R => ?_
  simp only [Set.indicator, Set.mem_Icc, mem_ofPred_eq, Pi.one_apply]

private lemma band_ge {m : ℕ} (hm : 1 ≤ m) {y y' : ℝ} (hy0 : 0 ≤ y) (hyy : y < y') (hy1 : y' < 1) :
    (arccos (-y') - arccos (-y)) * √(1 - y' ^ 2) ^ (m - 1) / π ≤
      (shellUnif (m + 1)).real {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ∈ Icc (-y') (-y)} := by
  set a := arccos (-y)
  set b := arccos (-y')
  have hab : a < b := arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have ha0 : 0 < a := arccos_pos.2 (by linarith)
  have hbπ : b < π := arccos_lt_pi.2 (by linarith)
  have hsub : Icc a b ⊆ Ioo 0 π := fun θ hθ => ⟨ha0.trans_le hθ.1, hθ.2.trans_lt hbπ⟩
  set c := √(1 - y' ^ 2) ^ (m - 1)
  have hpt : ∀ θ ∈ Icc a b, ENNReal.ofReal c ≤ ENNReal.ofReal (sin θ ^ (m - 1)) * (Icc (-y') (-y)).indicator 1 (cos θ) := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := ha0.le.trans hθ.1
    have hθπ : θ ≤ π := hθ.2.trans hbπ.le
    have hc1 : cos θ ≤ -y := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi ha0.le hθπ hθ.1
      rwa [cos_arccos (by linarith) (by linarith)] at this
    have hc2 : -y' ≤ cos θ := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hbπ.le hθ.2
      rwa [cos_arccos (by linarith) (by linarith)] at this
    rw [Set.indicator_of_mem (show cos θ ∈ Icc (-y') (-y) from ⟨hc2,hc1⟩), Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)
    have hsn := sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
    rw [← Real.sqrt_sq hsn]
    refine Real.sqrt_le_sqrt ?_
    have := sin_sq_add_cos_sq θ
    nlinarith
  have hint : ENNReal.ofReal ((b - a) * c) ≤
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * (Icc (-y') (-y)).indicator 1 (cos θ) := by
    calc ENNReal.ofReal ((b - a) * c) = ∫⁻ _ in Icc a b, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c), mul_comm]
      _ ≤ ∫⁻ θ in Icc a b, ENNReal.ofReal (sin θ ^ (m - 1)) * (Icc (-y') (-y)).indicator 1 (cos θ) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ _ := lintegral_mono_set hsub
  have hπ := Bsin_le_pi m
  have hB0 : Bsin m ≠ 0 := by
    have := Bsin_ge hm; intro h; rw [h] at this
    exact absurd (le_antisymm this bot_le) (by
      rw [ENNReal.ofReal_eq_zero, not_le]; positivity)
  have hmeas := measure_band_eq hm y y'
  have hge : ENNReal.ofReal ((b - a) * c / π) ≤ shellUnif (m + 1) {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ∈ Icc (-y') (-y)} := by
    rw [hmeas, ENNReal.ofReal_div_of_pos pi_pos]
    exact ENNReal.div_le_div hint hπ
  have hne : shellUnif (m + 1) {R | R 0 0 / √((m + 1 : ℕ) : ℝ) ∈ Icc (-y') (-y)} ≠ ⊤ := by
    have := isProbabilityMeasure_shellUnif (m + 1); exact measure_ne_top _ _
  rw [Measure.real]
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hge


variable {a δ : ℝ} {k : ℕ}

private lemma gate_iff (R : Mat (k+1) 1) :
    R ∈ gate (k+1) (a+δ) δ ↔
    (R 0 0 / √((k+1:ℕ):ℝ))^2 ∈ Icc a (a+2*δ) := by
  simp only [gate, mem_ofPred_eq, frob_e0 (Nat.succ_pos k), div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    add_sub_cancel_right, show a+δ+δ = a+2*δ by ring]
  rfl

def gateProb (a δ : ℝ) (k : ℕ) := (shellUnif (k+1)).real (gate (k+1) (a+δ) δ)

private lemma lower (hk : 0 < k) (ha : 0 ≤ a) {b : ℝ} (hb : √a < b) (hb1 : b < 1)
    (hδ : b^2 ≤ a+2*δ) :
    (arccos (-b) - arccos (-√a)) * √(1-b^2) ^ (k-1) / π ≤ gateProb a δ k := by
  have := isProbabilityMeasure_shellUnif (k+1)
  refine (band_ge hk (Real.sqrt_nonneg _) hb hb1).trans (measureReal_mono ?_)
  intro R hR
  rw [gate_iff]
  obtain ⟨h1,h2⟩ := hR
  constructor <;> nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]

private lemma upper (hk : 0 < k) (ha : 0 ≤ a) (ha1 : a < 1) (δ : ℝ) :
    gateProb a δ k ≤ 2 * π * √(1-a) ^ (k-1) * √((k+1:ℕ):ℝ) := by
  have := isProbabilityMeasure_shellUnif (k+1)
  let μ := shellUnif (k+1)
  let S := {R : Mat (k+1) 1 | R 0 0 / √((k+1:ℕ):ℝ) ≤ -√a}
  let neg := fun R : Mat (k+1) 1 => -R
  have hsub : gate (k+1) (a+δ) δ ⊆ S ∪ neg ⁻¹' S := by
    intro R hr
    have h := (gate_iff R).mp hr
    simp only [Set.mem_union,Set.mem_preimage,S,neg,Set.mem_ofPred_eq, Matrix.neg_apply, neg_div]
    rcases le_total (R 0 0 / √((k+1:ℕ):ℝ)) 0 with hn|hn
    · left; nlinarith [h.1,Real.sq_sqrt ha,Real.sqrt_nonneg a]
    · right; nlinarith [h.1,Real.sq_sqrt ha,Real.sqrt_nonneg a]
  have hneg : μ.map neg = μ := by
    simpa [μ,neg] using shellUnif_map_orth (O := -(1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)) (by simp)
  have he : μ.real (neg ⁻¹' S) = μ.real S := by
    have ms : MeasurableSet S := measurableSet_le ((measurable_mat_entry 0 0).div_const _) measurable_const
    unfold Measure.real
    rw [← Measure.map_apply (show Measurable neg from measurable_id.neg) ms, hneg]
  have hc := cap_le hk (Real.sqrt_nonneg a) (Real.sqrt_le_one.mpr ha1.le)
  rw [Real.sq_sqrt ha] at hc
  refine (measureReal_mono (μ:=μ) hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [he]
  exact (add_le_add hc hc).trans_eq (by ring)


private lemma rate_id (ha : 0 ≤ a) (ha1 : a < 1) : log √(1-a) = - Ccos (√a) := by
  rw [Ccos, Real.sq_sqrt ha]
  rw [Real.log_sqrt (by linarith : 0 ≤ 1-a)]; ring


private lemma near_band (ha : 0 ≤ a) (ha1 : a < 1) (hd : 0 < δ)
    {u : ℝ} (hu : u < log √(1-a)) :
    ∃ b, √a < b ∧ b < 1 ∧ b^2 ≤ a+2*δ ∧ u < log √(1-b^2) := by
  have hc : ContinuousAt (fun b : ℝ => log √(1-b^2)) (√a) :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt.log (by
      change √(1-(√a)^2) ≠ 0
      rw [Real.sq_sqrt ha]; exact (Real.sqrt_pos.mpr (by linarith)).ne')
  have h1 : √a < 1 := by nlinarith [Real.sq_sqrt ha]
  have h2 : (√a)^2 < a+2*δ := by rw [Real.sq_sqrt ha]; linarith
  have h3 := hc.eventually (lt_mem_nhds (show u < log √(1-(√a)^2) by rwa [Real.sq_sqrt ha]))
  have ev : ∀ᶠ b in 𝓝[>] (√a), √a < b ∧ b < 1 ∧ b^2 ≤ a+2*δ ∧ u < log √(1-b^2) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1),
      mem_nhdsWithin_of_mem_nhds ((continuousAt_id.pow 2).eventually (gt_mem_nhds h2)),
      mem_nhdsWithin_of_mem_nhds h3] with b hb hb1 hb2 hb3
    exact ⟨hb,hb1,le_of_lt hb2,hb3⟩
  exact ev.exists

private lemma gate_pos (ha : 0 ≤ a) (ha1 : a < 1) (hd : 0 < δ) (hk : 0 < k) :
    0 < gateProb a δ k := by
  obtain ⟨b,hb,hb1,hb2,-⟩ := near_band ha ha1 hd (sub_one_lt _)
  have hc : arccos (-√a) < arccos (-b) :=
    arccos_lt_arccos (by linarith) (by linarith [Real.sqrt_nonneg a])  (by linarith [Real.sqrt_nonneg a])
  have h : 0 < 1-b^2 := by nlinarith [Real.sqrt_nonneg a]
  exact lt_of_lt_of_le (by have := sub_pos.mpr hc; positivity) (lower hk ha hb hb1 hb2)

private lemma base_rate {p : ℕ → ℕ} (ht : Tendsto p atTop atTop) {C x : ℝ} (hc : 0 < C) (hx : 0 < x) :
    Tendsto (fun j => log (C * x ^ (p j-1)) / p j) atTop (𝓝 (log x)) := by
  have hp : Tendsto (fun j => (p j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hh := ((tendsto_const_nhds (x := log C - log x)).div_atTop hp).const_add (log x)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually_ge_atTop 1] with j hj
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, Nat.cast_sub hj, Nat.cast_one]
  field_simp
  ring

lemma gate_rate (ha : 0 ≤ a) (ha1 : a < 1) (hd : 0 < δ) {p : ℕ → ℕ} (ht : Tendsto p atTop atTop) :
    Tendsto (fun j => log (gateProb a δ (p j)) / p j) atTop (𝓝 (-Ccos (√a))) := by
  rw [← rate_id ha ha1]
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨b,hb,hb1,hb2,hb3⟩ := near_band ha ha1 hd hu
    have hc : arccos (-√a) < arccos (-b) :=
      arccos_lt_arccos (by linarith) (by linarith [Real.sqrt_nonneg a])  (by linarith [Real.sqrt_nonneg a])
    have h : 0 < 1-b^2 := by nlinarith [Real.sqrt_nonneg a]
    have hC := div_pos (sub_pos.mpr hc) pi_pos
    filter_upwards [ht.eventually_ge_atTop 1, (base_rate ht hC (Real.sqrt_pos.mpr h)).eventually
      (lt_mem_nhds hb3)] with j hj hlow
    apply lt_of_lt_of_le hlow
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.log_le_log (by positivity)
    rw [div_mul_eq_mul_div]
    exact lower hj ha hb hb1 hb2
  · intro u hu
    have hp : Tendsto (fun j => (p j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
    have hb := base_rate ht (show 0 < 4*π by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr ha1))
    have hh := hb.add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hp)
    rw [add_zero] at hh
    filter_upwards [ht.eventually_ge_atTop 1, hh.eventually (gt_mem_nhds hu)] with j hj hhi
    refine lt_of_le_of_lt ?_ hhi
    change _ ≤ log _ / _ + log (p j : ℝ) / (p j:ℝ)
    have hp1 : (1:ℝ) ≤ p j := by exact_mod_cast hj
    have hs : √((p j+1:ℕ):ℝ) ≤ 2*p j := by
      rw [Real.sqrt_le_iff]; push_cast; constructor <;> nlinarith
    rw [← add_div, ← Real.log_mul (by have := sub_pos.mpr ha1; positivity) (by positivity)]
    refine div_le_div_of_nonneg_right (Real.log_le_log (gate_pos ha ha1 hd hj) ?_) (by positivity)
    refine (upper hj ha ha1 δ).trans ?_
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)


open scoped Classical in
private lemma count_dev {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {M : ℕ} {I : Set U} (hI : MeasurableSet I) (hq : 0 < M * μ.real I) :
    (Measure.pi fun _ : Fin M => μ).real
      {c | M * μ.real I / 2 ≤ |(∑ i, I.indicator (fun _ => (1:ℝ)) (c i)) - M * μ.real I|} ≤
      4 / (M * μ.real I) := by
  classical
  set P := Measure.pi fun _ : Fin M => μ
  set q := μ.real I with hqdef
  set S0 : Finset (Fin M) := Finset.univ
  have hcard : S0.card = M := by simp [S0]
  set N : (Fin M → U) → ℝ := fun c => ∑ i ∈ S0, I.indicator (fun _ => (1 : ℝ)) (c i) with hN
  have hNbad : P.real {c | M * q / 2 ≤ |N c - M * q|} ≤ 4 / (M * q) := by
    have hXm : Measurable (I.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hI
    have hXL : ∀ i : Fin M, MemLp (fun c : Fin M → U => I.indicator (fun _ => (1 : ℝ)) (c i)) 2 P := fun i =>
      MemLp.of_bound ((hXm.comp (measurable_pi_apply i)).aestronglyMeasurable) 1 (ae_of_all _ fun c => by
        simp only [Set.indicator]; split_ifs <;> simp)
    have hint1 : ∀ i : Fin M, ∫ c, I.indicator (fun _ => (1 : ℝ)) (c i) ∂P = q := fun i => by
      have h := integral_comp_eval (μ := fun _ : Fin M => μ) (i := i) (f := I.indicator (fun _ => (1 : ℝ)))
        hXm.aestronglyMeasurable
      rw [h, integral_indicator_const _ hI]; simp [hqdef]
    have hvar1 : ∀ i : Fin M, variance (fun c : Fin M → U => I.indicator (fun _ => (1 : ℝ)) (c i)) P ≤ q := fun i => by
      refine (variance_le_expectation_sq (hXL i).aestronglyMeasurable).trans ?_
      refine le_of_eq ?_
      rw [← hint1 i]
      refine integral_congr_ae (ae_of_all _ fun c => ?_)
      simp only [Set.indicator, Pi.pow_apply]; split_ifs <;> simp
    have hind : iIndepFun (fun (i : Fin M) (c : Fin M → U) => I.indicator (fun _ => (1 : ℝ)) (c i)) P :=
      iIndepFun_pi (μ := fun _ => μ) (X := fun _ x => I.indicator (fun _ => (1 : ℝ)) x) fun _ => hXm.aemeasurable
    have hNsum : N = ∑ i ∈ S0, fun c : Fin M → U => I.indicator (fun _ => (1 : ℝ)) (c i) := by
      funext c; simp [hN]
    have hNL : MemLp N 2 P := by rw [hNsum]; exact memLp_finsetSum' _ fun i _ => hXL i
    have hNmean : ∫ c, N c ∂P = M * q := by
      simp only [hN]
      rw [integral_finsetSum _ fun i _ => (hXL i).integrable (by norm_num)]
      simp_rw [hint1]; rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hNvar : variance N P ≤ M * q := by
      rw [hNsum, IndepFun.variance_sum (fun i _ => hXL i) fun i _ j _ hij => hind.indepFun hij]
      calc _ ≤ ∑ i ∈ S0, q := Finset.sum_le_sum fun i _ => hvar1 i
        _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hc := meas_ge_le_variance_div_sq hNL (c := M * q / 2) (by positivity)
    have hsub : {c | M * q / 2 ≤ |N c - M * q|} ⊆ {c | M * q / 2 ≤ |N c - ∫ c, N c ∂P|} := by
      intro c hc
      simp only [Set.mem_ofPred_eq] at hc ⊢
      rwa [hNmean]
    refine (measureReal_mono hsub).trans ?_
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h2
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hq]
    nlinarith [mul_le_mul_of_nonneg_right hNvar hq.le]
  exact hNbad

lemma succ_ratio {p : ℕ → ℕ} (ht : Tendsto p atTop atTop) :
    Tendsto (fun j => ((p j+1:ℕ):ℝ) / p j) atTop (𝓝 1) := by
  have hp : Tendsto (fun j => (p j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hp).const_add 1
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually_ge_atTop 1] with j hj
  push_cast
  field_simp

/-- A fixed band of squared overlaps has exponential rate determined by its lower edge. -/
theorem count_rate {p M : ℕ → ℕ} {γ : ℝ} (ht : Tendsto p atTop atTop)
    (hi : Function.Injective p) (hM : ∀ j, 0 < M j)
    (hm : Tendsto (fun j => log (M j) / ((p j+1:ℕ):ℝ)) atTop (𝓝 γ))
    (ha : 0 ≤ a) (ha1 : a < 1) (hd : 0 < δ) (hg : 0 < γ - Ccos (√a))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (code : ∀ j, Ω → Fin (M j) → Mat (p j+1) 1) (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j+1) (M j)) :
    ∀ᵐ w ∂P, (∀ᶠ j in atTop, 0 < (edgeShell (code j w) (a+δ) δ).card) ∧
      Tendsto (fun j => log (edgeShell (code j w) (a+δ) δ).card / p j) atTop (𝓝 (γ - Ccos (√a))) := by
  let L := fun j => (M j : ℝ) * gateProb a δ (p j)
  have hp : Tendsto (fun j => (p j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hl : ∀ᶠ j in atTop, 0 < L j := by
    filter_upwards [ht.eventually_ge_atTop 1] with j hj
    exact mul_pos (Nat.cast_pos.mpr (hM j)) (gate_pos ha ha1 hd hj)
  have hlim : Tendsto (fun j => log (L j) / p j) atTop (𝓝 (γ - Ccos (√a))) := by
    have h := (hm.mul (succ_ratio ht)).add (gate_rate ha ha1 hd ht)
    rw [mul_one, ← sub_eq_add_neg] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually_ge_atTop 1] with j hj
    unfold L
    rw [ Real.log_mul (Nat.cast_pos.mpr (hM j)).ne' (gate_pos ha ha1 hd hj).ne']
    field_simp
  let c := (γ - Ccos (√a)) / 2
  have hc : 0 < c := half_pos hg
  let B := fun j => {u : Fin (M j) → Mat (p j+1) 1 |
    L j / 2 ≤ |((edgeShell u (a+δ) δ).card : ℝ) - L j|}
  have hb : ∀ᶠ j in atTop, codeMeas (p j+1) (M j) (B j) ≤
      ENNReal.ofReal (4 * exp c * ((p j+1:ℕ):ℝ) * exp (-c * ((p j+1:ℕ):ℝ))) := by
    filter_upwards [hl, ht.eventually_ge_atTop 1, hlim.eventually (lt_mem_nhds (show c < _ from half_lt_self hg))]
      with j hj h1 h2
    have := isProbabilityMeasure_shellUnif (p j+1)
    have : IsProbabilityMeasure (codeMeas (p j+1) (M j)) := by unfold codeMeas; infer_instance
    rw [← ENNReal.ofReal_toReal (measure_ne_top (codeMeas _ _) _)]
    apply ENNReal.ofReal_le_ofReal
    have h3 := count_dev (M := M j) (μ := shellUnif (p j+1)) (I := gate (p j+1) (a+δ) δ) gate_meas hj
    have e : ∀ u : Fin (M j) → Mat (p j+1) 1, ((edgeShell u (a+δ) δ).card : ℝ) =
        ∑ i, (gate (p j+1) (a+δ) δ).indicator (fun _ => (1:ℝ)) (u i) := by
      intro u
      calc
        _ = ∑ _i ∈ edgeShell u (a+δ) δ, (1:ℝ) := by simp
        _ = _ := by
          unfold edgeShell
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [gate,Set.indicator]
    simp_rw [← e] at h3
    refine h3.trans ?_
    have h4 : exp (c*p j) ≤ L j := ((Real.lt_log_iff_exp_lt hj).mp
      ((lt_div_iff₀ (show (0:ℝ)<p j by positivity)).mp h2)).le
    change 4 / L j ≤ _
    refine (div_le_div_of_nonneg_left (by norm_num) (exp_pos _) h4).trans ?_
    push_cast
    rw [show -c * ((p j:ℝ)+1) = -(c*p j) - c by ring, exp_sub, exp_neg]
    field_simp
    nlinarith
  have hae := ae_eventually_code_notMem (p := fun j => p j + 1) (fun i j h => hi (Nat.succ.inj h))
    P code hmeas hcode B (by positivity) hc hb
  filter_upwards [hae] with w hw
  let N := fun j => (edgeShell (code j w) (a+δ) δ).card
  have hev : ∀ᶠ j in atTop, 0 < (N j:ℝ) ∧ L j / 2 ≤ N j ∧ (N j:ℝ) ≤ L j * 2 := by
    filter_upwards [hw,hl] with j hj h
    have e : |(N j:ℝ) - L j| < L j / 2 := not_le.mp hj
    rw [abs_lt] at e
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hev.mono fun j h => Nat.cast_pos.mp h.1, ?_⟩
  have hz := (tendsto_const_nhds (x := log 2)).div_atTop hp
  have hL := hlim.sub hz
  have hU := hlim.add hz
  rw [sub_zero] at hL
  rw [add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [hev,hl] with j hj hj'
    rw [← sub_div, ← Real.log_div hj'.ne' (by norm_num)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hj.2.1) (by positivity)
  · filter_upwards [hev,hl] with j hj hj'
    rw [← add_div, ← Real.log_mul hj'.ne' (by norm_num)]
    exact div_le_div_of_nonneg_right (Real.log_le_log hj.1 hj.2.2) (by positivity)
end GaussianComparison.Limit.Planted
