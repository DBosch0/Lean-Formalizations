import GaussianComparison.Attention.ShortcutLeakLaw

/-! Paper VII §6. Uniformity in the normalized direction, radius and shift. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem envelope_min (z : Quad) : 1 ≤ planeEnvelope z := by
  unfold planeEnvelope
  linarith only [sq_nonneg z.1.1,sq_nonneg z.1.2,sq_nonneg z.2.1,sq_nonneg z.2.2]

theorem envelope_compact (L : ℝ) : IsCompact {z : Quad | planeEnvelope z ≤ L} := by
  let s := Set.Icc (-L) L
  have h : IsCompact s := isCompact_Icc
  refine ((h.prod h).prod (h.prod h)).of_isClosed_subset
    (isClosed_le plane_regular.cont continuous_const) ?_
  intro z hz
  have he : planeEnvelope z ≤ L := hz
  unfold planeEnvelope at he
  have hu (x : ℝ) (hx : 3*x^2+6 ≤ L) : x ∈ s :=
    ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩
  refine ⟨⟨hu _ ?_,hu _ ?_⟩,hu _ ?_,hu _ ?_⟩ <;>
    linarith only [he,sq_nonneg z.1.1,sq_nonneg z.1.2,sq_nonneg z.2.1,sq_nonneg z.2.2]

theorem leak_coordinate_bound {p : Quad} {R : ℝ} (hp : p ∈ leakSet R) (z : Quad) :
    dist (leakageWeights p z) 0 ≤ 2*√(planeEnvelope z) := by
  have h := (le_abs_self _).trans (show |leakEnergy p z| ≤ 4*planeEnvelope z from leak_majorant hp z)
  have hz := zero_le_one.trans (envelope_min z)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero]
  unfold leakEnergy at h
  apply max_le <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [sq_abs,mul_pow,sq_sqrt hz] <;>
    linarith only [h,sq_nonneg (leakageWeights p z).1,sq_nonneg (leakageWeights p z).2]

theorem leak_equicontinuous (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ leakSet R, ∀ q ∈ leakSet R, dist p q < δ →
      ∀ z, dist (leakageWeights p z) (leakageWeights q z) ≤ ε*planeEnvelope z := by
  let L := (4/ε)^2
  have hc : Continuous (fun x : Quad × Quad => leakageWeights x.1 x.2) := by
    unfold leakageWeights planeSlope planeX planeY score residual teacherField teacherLogit deviationAt
    fun_prop
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (((leak_compact R).prod (envelope_compact L)).uniformContinuousOn_of_continuous hc.continuousOn) ε he
  refine ⟨δ,hd,fun p hp q hq h z => ?_⟩
  by_cases hz : planeEnvelope z ≤ L
  · apply le_trans (b := ε) _ (le_mul_of_one_le_right he.le (envelope_min z))
    exact (hh (p,z) ⟨hp,hz⟩ (q,z) ⟨hq,hz⟩ (by rw [Prod.dist_eq]; exact max_lt h (by simpa using hd : dist z z < δ))).le
  have ht : 4/ε ≤ √(planeEnvelope z) := le_sqrt_of_sq_le (le_of_not_ge hz)
  have he' := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) (sqrt_nonneg (planeEnvelope z))
  have hz' := sq_sqrt (zero_le_one.trans (envelope_min z))
  apply (dist_triangle_right _ _ 0).trans
  linarith only [leak_coordinate_bound hp z,leak_coordinate_bound hq z,he',
    congrArg (fun a => ε*a) hz']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E} {n : ℕ}

theorem weighted_test (w : E) (x : E × E) (v : E) (D : ℝ) (a b : ℝ × ℝ)
    {r : ℝ} (h : dist a b ≤ r) :
    |⟪(a.1 • x.1 + a.2 • x.2)-(b.1 • x.1 + b.2 • x.2),w⟫_ℝ| ≤
      4*r*fieldSize (gaussianExample v D x) 0 w := by
  obtain ⟨h₁,h₂⟩ := field_control (gaussianExample v D x) 0
  have ha := (h₁ w).1
  have hb := (h₂ w).1
  let Y := fieldSize (gaussianExample v D x) 0 w
  change |⟪(1/2:ℝ) • x.1+0,w⟫_ℝ| ≤ Y at ha
  change |⟪(1/2:ℝ) • x.2-0,w⟫_ℝ| ≤ Y at hb
  rw [add_zero,real_inner_smul_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at ha
  rw [sub_zero,real_inner_smul_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hb
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  have hr := (abs_nonneg _).trans h.1
  rw [add_sub_add_comm,← sub_smul,← sub_smul,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  change _ ≤ 4*r*Y
  linarith only [mul_le_mul h.1 (show |⟪x.1,w⟫_ℝ| ≤ 2*Y by linarith) (abs_nonneg _) hr,
    mul_le_mul h.2 (show |⟪x.2,w⟫_ℝ| ≤ 2*Y by linarith) (abs_nonneg _) hr]


theorem weighted_difference [NeZero n] {C M : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M)
    {X : TrainingPairs E n} {D : ℝ} (hd : StackControl (sampleDesign v D X) 0 C)
    {a b : Fin n → ℝ × ℝ} {r : Fin n → ℝ} (hr : ∀ i, dist (a i) (b i) ≤ r i)
    (hs : ∑ i, r i ^ 2 ≤ n*M^2) :
    ‖weightedSum a X-weightedSum b X‖ ≤ 2*M*C := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let w := weightedSum a X-weightedSum b X
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  change ‖w‖*‖w‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; unfold w weightedSum
  rw [← smul_sub,← Finset.sum_sub_distrib,real_inner_smul_left,sum_inner,inv_mul_le_iff₀ (by positivity)]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (le_abs_self _).trans (weighted_test w (X i) v D (a i) (b i) (hr i))).trans
  have he := cross_estimate hm (by positivity) hs (hd w)
  simp only [← mul_assoc] at he
  simp only [mul_assoc,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans
  right
  ring

theorem leak_stable [NeZero n] {C ε : ℝ} (hc : 0 ≤ C) (he : 0 ≤ ε)
    {X : TrainingPairs E n} {D : ℝ} (ha : Axes u v)
    (hd : StackControl (sampleDesign v D X) 0 C)
    (hs : |average (fun z => planeEnvelope z ^ 3) (twoFields u v ∘ X) - sixthMean| ≤ 1)
    {p q : Quad} (hpq : ∀ z, dist (leakageWeights p z) (leakageWeights q z) ≤ ε*planeEnvelope z) :
    |‖leakVector u v p X‖-‖leakVector u v q X‖| ≤ 2*(ε*sixthBound)*C := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [leakVector,leakVector,← map_sub]
  apply ((planePerp u v).le_opNorm _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (planePerp_norm ha)).trans
  have hm : 0 ≤ sixthBound := sqrt_nonneg _
  apply weighted_difference hc (by positivity) hd (fun i => hpq (twoFields u v (X i)))
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h : average (fun z => planeEnvelope z ^ 3) (twoFields u v ∘ X) ≤ |sixthMean|+1 := by
    linarith [(abs_le.mp hs).2,le_abs_self sixthMean]
  simp only [average,Function.comp_apply] at h
  rw [div_le_iff₀ hn] at h
  simp only [mul_pow,← Finset.mul_sum,sixthBound,sq_sqrt (by positivity : 0 ≤ |sixthMean|+1)]
  apply (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_right₀ (envelope_min (twoFields u v (X i))) (by decide : 2 ≤ 3)).trans h)
    (sq_nonneg ε)).trans
  right
  ring


/-- A finite-net lemma for a triangular array. The exceptional sets need
not be measurable since we only use upper bounds on their outer measure. -/
theorem uniform_from_net {A : Type*} [PseudoMetricSpace A] {K : Set A}
    (hk : IsCompact K) {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (μ : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)]
    (f : ∀ d, Ω d → A → ℝ) {g : A → ℝ} (hg : ContinuousOn g K)
    (pt : ∀ p ∈ K, ∀ e : ℝ, 0 < e → Tendsto (fun d => (μ d).real
      {x | e ≤ |f d x p-g p|}) atTop (𝓝 0))
    (eqc : ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun d => (μ d).real
      {x | ¬ ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → |f d x p-f d x q| ≤ e}) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (μ d).real {x | ∃ p ∈ K, ε ≤ |f d x p-g p|}) atTop (𝓝 0) := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hf⟩ := eqc _ hp
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hg) _ hp
  obtain ⟨T,hs,hT,hcov⟩ := hk.finite_cover_balls (lt_min hd hη)
  let := hT.fintype
  let B := fun (d : ℕ) (q : T) => {x : Ω d | ε/3 ≤ |f d x q-g q|}
  have hu : Tendsto (fun d => ∑ q : T, (μ d).real (B d q)) atTop (𝓝 (∑ _q : T, (0:ℝ))) :=
    tendsto_finsetSum _ fun q _ => pt q (hs q.property) _ hp
  have ht := hf.add hu
  simp only [Finset.sum_const_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards with d
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_iUnion_fintype_le (B d))))
  rintro x ⟨p,hp',hx⟩
  apply or_iff_not_imp_left.mpr
  intro hw
  obtain ⟨q,hq,hδ⟩ := Set.mem_iUnion₂.mp (hcov hp')
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (Metric.mem_ball.mp hδ)
  refine Set.mem_iUnion.mpr ⟨⟨q,hq⟩,?_⟩
  change ε/3 ≤ |f d x q-g q|
  have h₃ := (not_not.mp hw) p hp' q (hs hq) h₁
  have h₄ := hh p hp' q (hs hq) h₂
  rw [Real.dist_eq] at h₄
  by_contra! h
  rcases le_abs.mp hx with hx|hx <;> linarith [abs_le.mp h₃,abs_lt.mp h₄,abs_lt.mp h]

variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {U V : ∀ d, F d} {N : ℕ → ℕ}

def leakLimit (α : ℝ) (p : Quad) := √(leakMean p/(4*α))

theorem leak_pointwise_norm {α : ℝ} (ha : 0 < α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (q : Quad)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ε ≤ |‖leakVector (U d) (V d) q X‖-leakLimit α q|}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (continuous_sqrt.continuousAt (x := leakMean q/(4*α))) ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (leak_pointwise q ha hd hv hr hδ) (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards with d
  refine measureReal_mono ?_
  intro X hx
  rw [Set.mem_ofPred]
  apply le_of_not_gt
  intro ht
  have hh := h (x := ‖leakVector (U d) (V d) q X‖^2) (by rw [Real.dist_eq]; exact ht)
  rw [Real.dist_eq,sqrt_sq (norm_nonneg _)] at hh
  exact hh.not_ge hx


theorem leak_uniform (R : ℝ) {α : ℝ} (ha : 0 < α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ∃ p ∈ leakSet R, ε ≤ |‖leakVector (U d) (V d) p X‖-leakLimit α p|}) atTop (𝓝 0) := by
  have hc : ContinuousOn (leakLimit α) (leakSet R) :=
    ((leak_continuous R).div_const (4*α)).sqrt
  refine uniform_from_net (leak_compact R) (fun d => sampleLaw (tokenLaw (F d)) (N d))
    (fun d X p => ‖leakVector (U d) (V d) p X‖) hc
    (fun q _ _ h => leak_pointwise_norm ha hd hv hr q h) ?_ he
  intro e he'
  let B := (3/2*(√α+1)^2+1)/α
  let C := √(2*B+4)
  have hb : 3/2*(√α+1)^2 < α*B := by
    unfold B
    rw [mul_div_cancel₀ _ ha.ne']
    linarith
  have hc' : 0 < C := by unfold C B; positivity
  have hm : 0 < sixthBound := by unfold sixthBound; positivity
  let r := e/(2*sixthBound*C)
  obtain ⟨δ,hδ,hq⟩ := leak_equicontinuous R (show 0 < r by unfold r; positivity)
  refine ⟨δ,hδ,?_⟩
  have hn := positive_sample_limit ha hr
  have ht := (planar_controls ha hr hd hv hb).add
    (planar_average_limit hv hn (plane_regular.powers 3) zero_lt_one)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,hn.eventually (eventually_gt_atTop 0)] with d h h'
  have : NeZero (N d) := ⟨h'.ne'⟩
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro X hx
  by_contra hf
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hf
  apply hx
  intro p hp q hq' hd'
  have hs := (hf.1.2 0 (by simp)).1
  apply (leak_stable hc'.le (by unfold r; positivity : 0 ≤ r) h hs hf.2
    (hq p hp q hq' hd')).trans
  right
  unfold r
  field_simp

end
end GaussianComparison.Attention.Shortcut
