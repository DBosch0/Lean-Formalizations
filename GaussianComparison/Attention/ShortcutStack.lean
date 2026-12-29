import GaussianComparison.Attention.ShortcutGenericGate
import GaussianComparison.Attention.ShortcutGramTail
import GaussianComparison.Attention.ShortcutGaussianRows
import GaussianComparison.Attention.ShortcutResidualNorm
import GaussianComparison.Attention.ShortcutCluster

/-! Paper VII, Theorem 10.4. Stack control via the antisymmetric sample mean. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}

def meanWeights (n : ℕ) := fun _ : Fin n => ((1/2:ℝ),(-1/2:ℝ))

theorem mean_scale (hn : 0 < n) : weightedScale (meanWeights n)^2 = 1/(8*n) := by
  simp only [weightedScale,meanWeights,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  rw [sq_sqrt (by positivity)]
  field_simp
  ring

theorem stack_identity (v u w : E) (D : ℝ) (X : TrainingPairs E n) (hn : 0 < n) :
    ∑ i, pairFieldsSq (sampleDesign v D X i) u w =
      (∑ i, ⟪(X i).1,w⟫_ℝ^2)/4 + (∑ i, ⟪(X i).2,w⟫_ℝ^2)/4 +
        2*n*(⟪u,w⟫_ℝ^2+2*⟪u,w⟫_ℝ *⟪weightedSum (meanWeights n) X,w⟫_ℝ) := by
  have he (i : Fin n) : pairFieldsSq (sampleDesign v D X i) u w =
      ⟪(X i).1,w⟫_ℝ^2/4 + ⟪(X i).2,w⟫_ℝ^2/4 + 2*⟪u,w⟫_ℝ^2 +
      2*⟪u,w⟫_ℝ *(1/2*⟪(X i).1,w⟫_ℝ + -1/2*⟪(X i).2,w⟫_ℝ) := by
    simp only [pairFieldsSq,sampleDesign,gaussianExample,inner_add_left,
      inner_sub_left,real_inner_smul_left]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,weightedSum,meanWeights,
    real_inner_smul_left,sum_inner,inner_add_left]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stack_of_rows (v u : E) (D : ℝ) (X : TrainingPairs E n) (hn : 0 < n)
    {L : ℝ} (hL : L^2 ≤ 2.49*n)
    (hx : (fun i => (X i).1) ∉ badRows n E L)
    (hy : (fun i => (X i).2) ∉ badRows n E L)
    (hu : 2*‖u + weightedSum (meanWeights n) X‖^2 ≤ 2.085) :
    stackBound (sampleDesign v D X) u := by
  intro w
  rw [stack_identity v u w D X hn,Fintype.card_fin]
  let m := weightedSum (meanWeights n) X
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u+m) w) 2
  rw [sq_abs,inner_add_left,mul_pow] at h
  have hs : 2*(⟪u,w⟫_ℝ^2+2*⟪u,w⟫_ℝ *⟪m,w⟫_ℝ) ≤ 2.085*‖w‖^2 := by
    linarith only [h,sq_nonneg ⟪m,w⟫_ℝ,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖w‖)]
  linarith only [rows_control hx w,rows_control hy w,
    mul_le_mul_of_nonneg_right hL (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shifted_mean {u z : E} (hu : ‖u‖ = 1) (hd : 3*d ≤ n) (hn : 0 < n)
    (hr : |‖z‖^2-(d:ℝ)| ≤ 0.008*d) (ha : ⟪u,z⟫_ℝ^2 ≤ 0.000001*d) (b : Bool) :
    2*‖(if b then u else 0) + weightedScale (meanWeights n) • z‖^2 ≤ 2.085 := by
  have hd' : 3*(d:ℝ) ≤ n := by exact_mod_cast hd
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := weightedScale (meanWeights n)
  have h : a^2 = 1/(8*n) := mean_scale hn
  have hz : ‖a • z‖^2 ≤ 0.042 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [(abs_le.mp hr).2]
  have hi : ⟪u,a • z⟫_ℝ ≤ 0.00025 := by
    have ht : ⟪u,a • z⟫_ℝ^2 ≤ 0.00025^2 := by
      rw [real_inner_smul_right,mul_pow,h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    nlinarith
  cases b
  · simp only [Bool.false_eq_true,ite_false,zero_add]
    linarith
  · simp only [ite_true,norm_add_sq_real,hu]
    linarith

def meanBad (u : E) (n : ℕ) := {X : TrainingPairs E n | ∃ b : Bool,
  2.085 < 2*‖(if b then u else 0) + weightedSum (meanWeights n) X‖^2}

theorem mean_tail (basis : OrthonormalBasis (Fin d) ℝ E) {u : E} (hu : ‖u‖ = 1)
    (hd : 3*d ≤ n) (hp : 0 < d) :
    (sampleLaw (tokenLaw E) n).real (meanBad u n) ≤
      2*exp (-(d:ℝ)*0.008^2/16) + 1/(0.000001*d) := by
  let S := {m : E | ∃ b : Bool, 2.085 < 2*‖(if b then u else 0) + m‖^2}
  have hs : MeasurableSet S := by
    simp only [S,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun b => measurableSet_lt measurable_const (by fun_prop)
  have hp' := weightedSum_law (E := E) (meanWeights n)
  change (sampleLaw (tokenLaw E) n).real (weightedSum (meanWeights n) ⁻¹' S) ≤ _
  rw [hp'.measureReal_preimage hs.nullMeasurableSet,Measure.real,Measure.map_apply (by fun_prop) hs]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (gaussian_radius_tail basis (ε := 0.008) (by norm_num) (by norm_num))
      (gaussian_axis_tail hu (t := 0.000001*d) (by positivity))))
  rintro z ⟨b,hb⟩
  exact or_iff_not_imp_left.mpr fun hr => le_of_not_gt fun ha =>
    hb.not_ge (shifted_mean hu hd (by omega) (le_of_not_gt hr) ha.le b)


theorem stack_noise_le (v u : E) (D : ℝ) {L : ℝ} (hn : 0 < n) (hb : L^2 ≤ 2.49*n)
    (b : OrthonormalBasis (Fin d) ℝ E) :
    (sampleLaw (tokenLaw E) n).real {X | X ∉ meanBad u n ∧
      ¬ ∀ a : Bool, stackBound (sampleDesign v D X) (if a then u else 0)} ≤
      2 * (gaussPi (n*d+d+n+1)).real {x | ∃ w ∈ Sph d, L < enrm (Gv x w)} := by
  have hf : MeasurePreserving (fun X : TrainingPairs E n => fun i => (X i).1)
      (sampleLaw (tokenLaw E) n) (sampleLaw (stdGaussian E) n) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_fst)
  have hs : MeasurePreserving (fun X : TrainingPairs E n => fun i => (X i).2)
      (sampleLaw (tokenLaw E) n) (sampleLaw (stdGaussian E) n) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_snd)
  rw [two_mul]
  have h := badRows_le n L b
  have hm := (badRows_measurable (E := E) n L).nullMeasurableSet (μ := sampleLaw (stdGaussian E) n)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add ((hf.measureReal_preimage hm).le.trans h) ((hs.measureReal_preimage hm).le.trans h)))
  intro X hX
  exact or_iff_not_imp_left.mpr (fun hx => by
    by_contra hy
    exact hX.2 fun a => stack_of_rows v _ D X hn hb hx hy
      (le_of_not_gt fun h => hX.1 ⟨a,h⟩))

theorem stack_noise_probability {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    (v u : ∀ d, F d) {N : ℕ → ℕ} {α : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hα : 0 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hb : 1*(√α+1)^2 < α*2.49) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | X ∉ meanBad (u d) (N d) ∧ ¬ ∀ b : Bool, stackBound (sampleDesign (v d) d X) (if b then u d else 0)}) atTop (𝓝 0) := by
  have hp : ∃ ε : ℝ, 0 < ε ∧ 1*(√α+1+ε)^2 < α*2.49 := by
    have hh : Continuous (fun ε : ℝ => 1*(√α+1+ε)^2) := by fun_prop
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), 1*(√α+1+ε)^2 < α*2.49 :=
      (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
        (gt_mem_nhds (by simpa using hb))
    have hh' : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
    exact (hh'.and he).exists
  obtain ⟨ε,hε,hb'⟩ := hp
  have h := (opnorm_tail N hα hN hε).const_mul (2:ℝ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hd,eventually_gt_atTop 0,(hN.mul_const 2.49).eventually (lt_mem_nhds hb')]
    with d hdim hd0 hs
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hb'' : 1*((√α+1+ε)*√d)^2 ≤ (N d:ℝ)*2.49 := by
    rw [mul_pow,sq_sqrt hd'.le,← mul_assoc]
    have he : 1*(√α+1+ε)^2 < (N d:ℝ)/d*2.49 := hs
    rw [div_mul_eq_mul_div (N d:ℝ),lt_div_iff₀ hd'] at he
    exact he.le
  have hn : 0 < N d := by
    by_contra! hh
    rw [Nat.le_zero.mp hh,Nat.cast_zero] at hb''
    have : 0 < ((√α+1+ε)*√d)^2 := by positivity
    linarith
  exact stack_noise_le (v d) (u d) d hn (by linarith only [hb''])
    ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hdim))

variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]

theorem stack_probability (v u : ∀ d, F d) {N : ℕ → ℕ} {α : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hu : ∀ᶠ d in atTop, ‖u d‖ = 1)
    (ha : 3 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ ∀ b : Bool, stackBound (sampleDesign (v d) d X) (if b then u d else 0)})
      atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => 0.008^2/16*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hr := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (2:ℝ)
  have hs : Tendsto (fun d : ℕ => 0.000001*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hp : 0 < α := by linarith
  have hb : 1*(√α+1)^2 < α*2.49 := by
    nlinarith [sq_sqrt hp.le,sq_nonneg (√α-1.73)]
  have hg := (hr.add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hs)).add
    (stack_noise_probability v u hd hp hN hb)
  rw [mul_zero,add_zero,add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hd,hu,eventually_gt_atTop 0,hN.eventually (lt_mem_nhds ha)] with d hf h₁ h₂ hh
  have hn : 3*d ≤ N d := by
    have h : (3:ℝ) < N d/(d:ℝ) := hh
    rw [lt_div_iff₀ (by positivity)] at h
    exact_mod_cast h.le
  have hm := mean_tail ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hf)) h₁ hn h₂
  rw [show -(d:ℝ)*0.008^2/16 = -(0.008^2/16*d) by ring] at hm
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hm le_rfl))
  intro X hX
  exact or_iff_not_imp_left.mpr fun h => ⟨h,hX⟩


def changeCondition (X : Fin n → Example E) (u : E) (ρ : ℝ) (w : ℕ → E) : Prop :=
  ∃ (cost : ℝ → ℝ) (b C : ℝ), (∀ r, clippedChange r ≤ cost r) ∧
    b < (1-ρ-0.571)/0.101 ∧
    ∀ i, ∃ j ≥ i, pathChange cost X u w j ≤ b*stepEnergy w j+C

def AccumulatedChanges (μ : Measure E) (X : Fin n → Example E) (ρ : ℝ) (u : Bool → E) : Prop :=
  4.2 < (1-ρ-0.571)/0.101 ∧
  (∀ (a : Bool) (w : ℕ → E), (∀ i, w (i+1) = update X ρ (u a) (w i)) →
    ((¬ ∃ x, Tendsto w atTop (𝓝 x)) →
      Tendsto (stepEnergy w) atTop atTop ∧ ∀ cost : ℝ → ℝ, (∀ r, clippedChange r ≤ cost r) →
        ∀ b : ℝ, b < (1-ρ-0.571)/0.101 →
          ∀ᶠ j in atTop, b < pathChange cost X (u a) w j / stepEnergy w j) ∧
    (changeCondition X (u a) ρ w →
      ∃ x, update X ρ (u a) x = x ∧ Tendsto w atTop (𝓝 x))) ∧
  ∀ᵐ x ∂μ, ∀ (l : List Bool) (a : Bool),
    let y := gatePrefix (fun b => update X ρ (u b)) l x
    let w := fun i : ℕ => (update X ρ (u a))^[i] y
    changeCondition X (u a) ρ w → entersTrap (update X ρ (u a)) w

omit [BorelSpace E] in
theorem accumulated_of_generic [NeZero n] {μ : Measure E} {X : Fin n → Example E}
    {ρ : ℝ} {u : Bool → E} (hg : GateConclusions μ X ρ u) (hr : 0 < ρ)
    (hb : 4.2 < (1-ρ-0.571)/0.101) (hx : ∀ i, validPair (X i))
    (hs : ∀ a, stackBound X (u a)) : AccumulatedChanges μ X ρ u := by
  refine ⟨hb,?_,?_⟩
  · intro a w hw
    have hf := (hg.1 a).1
    constructor
    · intro h
      refine ⟨(nonconvergent_ratio hx (hs a) hr hf hw (fun _ => le_rfl) h).1,?_⟩
      exact fun _ hc => (nonconvergent_ratio hx (hs a) hr hf hw hc h).2
    · rintro ⟨cost,b,C,hc,hb',sub⟩
      exact cofinal_fixed_limit hx (hs a) hr hf hw hc hb' sub
  · filter_upwards [hg.2] with x h
    intro l a
    dsimp only
    rintro ⟨cost,b,C,hc,hb',sub⟩
    apply (h l a).mpr
    exact path_cofinal hx (hs a) hr.le (fun _ => Function.iterate_succ_apply' _ _ _) hc hb' sub

/-- Theorem 10.4, simultaneously for all costs dominating the clipped change. -/
theorem gaussian_accumulated (μ : ∀ d, Measure (F d))
    [∀ d, (μ d).IsAddHaarMeasure] [∀ d, (μ d).InnerRegular]
    (v u : ∀ d, F d) {N : ℕ → ℕ} {α : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hu : ∀ᶠ d in atTop, ‖u d‖ = 1) (hv : ∀ᶠ d in atTop, ⟪v d,u d⟫_ℝ = 0)
    (ha : 3 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ AccumulatedChanges (μ d) (sampleDesign (v d) d X) (0.01*d/N d)
        (fun b => if b then u d else 0)}) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (4:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (tendsto_const_nhds (x := (3:ℝ))).add ht
  rw [add_zero] at hh
  have hn : ∀ᶠ d in atTop, (N d:ℝ) ≤ (α+1)*d := by
    filter_upwards [hN.eventually (gt_mem_nhds (show α < α+1 by linarith)),
      eventually_gt_atTop 0] with d h hd'
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < d)).mp h).le
  have hg := (gram_probability hd (by linarith : 0 < α+1) hn
    (by norm_num : (0:ℝ) < 0.002) (by norm_num)).add (stack_probability v u hd hu ha hN)
  rw [add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hd,hv,eventually_gt_atTop 0,hh.eventually_lt hN ha
    ] with d hf hv' hd' he
  have hp : 0 < (d:ℝ) := by positivity
  have he' : 3+4/(d:ℝ) < (N d:ℝ)/d := he
  rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne'] at he'
  have hn' : 3*finrank ℝ (F d)+4 < N d := by rw [hf]; exact_mod_cast he'
  have hp' : 0 < (N d:ℝ) := by linarith
  have : NeZero (N d) := ⟨by omega⟩
  let r := 0.01*(d:ℝ)/N d
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 0.004 := (div_lt_iff₀ hp').mpr (by linarith)
  have h := gaussian_generic_gate (n := N d) (μ d) (v := v d) (u := fun b => if b then u d else 0)
    (fun b => by cases b <;> simp [hv']) hp hr (by linarith) (by linarith) hn'
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (measureReal_union_le _ _)
  filter_upwards [h] with X hX
  intro hbad
  apply or_iff_not_imp_left.mpr
  intro hw hs
  apply hbad
  refine accumulated_of_generic hX hr (by apply (lt_div_iff₀ (by norm_num)).mpr; change 4.2*0.101 < 1-r-0.571; linarith only [hr']) (fun i => ?_) hs
  have hi := design_teacher (v d) hp.le X i
  refine ⟨⟨hi.1,?_⟩,hi.2⟩
  change gramWeight d (X i) ≤ 0.501
  have hw' : |gramWeight d (X i)-1/2| ≤ 0.002/2 := le_of_not_gt fun h' => hw ⟨i,h'⟩
  linarith [(abs_le.mp hw').2]

end
end GaussianComparison.Attention.Shortcut
