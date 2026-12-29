import GaussianComparison.Attention.ShortcutGramTail
import GaussianComparison.Attention.ShortcutOffTrack

/-! Paper VII, Section 6. The first constant-weight teacher moment. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

def teacherScore (z : ℝ × ℝ) := teacherField z*teacherLogit z

def pairedScore (z : ℝ × ℝ) := (teacherScore z + teacherScore z.swap)/2

theorem paired_moments : MemLp pairedScore 2 (pairLaw (1/4)) ∧
    (∫ z, pairedScore z ∂pairLaw (1/4)) = beta teacherLaw := by
  have hi := shiftedAxis_moments 0
  rw [show shiftedAxis 0 = teacherLogit by ext z; simp [shiftedAxis]] at hi
  have ht : MemLp teacherScore 2 (pairLaw (1/4)) := by
    refine (hi.lp 2 (by norm_num)).norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherScore teacherField deviationAt teacherLogit
      fun_prop
    rw [teacherScore,norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg (teacherLogit z)) ((deviation_bound (teacherLogit z)).trans (by norm_num))
  have hs := Measure.measurePreserving_swap (μ := teacherLaw) (ν := teacherLaw)
  have hu := ht.comp_measurePreserving hs
  constructor
  · unfold pairedScore
    simpa only [pairedScore,div_eq_mul_inv,Pi.add_apply,Function.comp_apply] using (ht.add hu).mul_const (2:ℝ)⁻¹
  · unfold pairedScore
    have he : (∫ z, teacherScore z.swap ∂pairLaw (1/4)) = ∫ z, teacherScore z ∂pairLaw (1/4) :=
      transferReal (g := teacherScore) hs ht.aestronglyMeasurable
    have hv : Integrable (fun z => teacherScore z.swap) (pairLaw (1/4)) := hu.integrable (by norm_num)
    rw [integral_div,integral_add (ht.integrable (by norm_num)) hv,he,← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem half_first {v : E} (hv : ‖v‖ = 1) (d ρ : ℝ) (X : TrainingPairs E n) :
    ⟪v,halfOperator v d ρ X v⟫_ℝ = 1-2*ρ + average pairedScore (readPair v ∘ X) := by
  have h (i : Fin n) : ⟪v,(1/2:ℝ) • symOp (offData v d X i).p (offData v d X i).weighted v⟫_ℝ =
      2*pairedScore (readPair v (X i)) := by
    simp only [sym_apply,offData,Function.comp_apply,Example.p,Example.weighted,
      gaussianExample,pairedScore,teacherScore,readPair,targetField,teacherLogit,
      Prod.swap,field,innerSL_apply_apply,real_inner_smul_left,
      real_inner_smul_right,inner_add_right,inner_sub_right,inner_sub_left,
      real_inner_comm (X i).1 v,real_inner_comm (X i).2 v]
    ring
  rw [halfOperator,gramLinear_apply,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hv,real_inner_smul_right,inner_sum]
  simp only [h,← Finset.mul_sum,average,Function.comp_apply]
  ring


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem readPair_law {v : E} (hv : ‖v‖ = 1) :
    MeasurePreserving (readPair v) (tokenLaw E) (pairLaw (1/4)) := by
  have h := field_law v
  have he : fieldVar v = 1/4 := by
    ext
    rw [fieldVar_coe,hv]
    norm_num
  rw [he] at h
  exact h.prod h

theorem first_tail {v : E} (hv : ‖v‖ = 1) (d ρ : ℝ) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    (sampleLaw (tokenLaw E) n).real
      {X | ε < |⟪v,halfOperator v d ρ X v⟫_ℝ - (1-2*ρ+beta teacherLaw)|} ≤
      Var[pairedScore; pairLaw (1/4)] / ((n:ℝ)*ε^2) := by
  let S := {Y : Fin n → ℝ × ℝ | ε < |average pairedScore Y - beta teacherLaw|}
  have hs : MeasurableSet S := by
    refine measurableSet_lt measurable_const ?_
    unfold average pairedScore teacherScore teacherField teacherLogit deviationAt
    fun_prop
  have hm := measurePreserving_pi (fun _ : Fin n => tokenLaw E) (fun _ => pairLaw (1/4))
    (fun _ => readPair_law hv)
  have h := average_tail (ι := Unit) (F := fun _ => pairedScore)
    (fun _ => paired_moments.1) hn he (A := S) (by
      intro Y hy hc
      have ht := hc ()
      rw [paired_moments.2] at ht
      exact (not_lt_of_ge ht) hy)
  simp only [Fintype.sum_unique] at h
  simp_rw [half_first hv,add_sub_add_left_eq_sub]
  exact le_of_eq_of_le (congrArg ENNReal.toReal (hm.measure_preimage hs.nullMeasurableSet)) h


theorem first_limit {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ} {r : ℝ}
    (hv : ∀ᶠ d in atTop, ‖v d‖ = 1) (hn : Tendsto N atTop atTop)
    (hr : Tendsto (fun d => 1-2*ρ d) atTop (𝓝 r)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ε ≤ |⟪v d,halfOperator (v d) d (ρ d) X (v d)⟫_ℝ - (r+beta teacherLaw)|})
      atTop (𝓝 0) := by
  have ht : Tendsto (fun d => (N d:ℝ)*(ε/2)^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (by positivity)
  have hg := tendsto_const_nhds (x := Var[pairedScore; pairLaw (1/4)]) |>.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,hn.eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.mp hr) (ε/2) (by positivity)] with d hd h₁ h₂
  rw [Real.dist_eq] at h₂
  refine (measureReal_mono ?_).trans (first_tail hd d (ρ d) h₁ (by positivity : 0 < ε/2))
  intro X hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra! h
  rcases le_abs.mp hx with hx | hx <;> linarith [abs_le.mp h,abs_lt.mp h₂]


section Residual

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def teacherResidual (M : G →ₗ[ℝ] G) (v : G) := M v - ⟪v,M v⟫_ℝ • v

def contractions (M : G →ₗ[ℝ] G) (v : G) :=
  let y := teacherResidual M v
  (‖y‖^2,⟪y,M y⟫_ℝ)

def recoverTests (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1,x.1^2+x.2.1,x.1^3+2*x.1*x.2.1+x.2.2)

theorem gram_symmetric (Y : Fin n → Example G) (r : Fin n → ℝ) (ρ : ℝ) :
    (gramLinear Y r ρ).IsSymmetric := by
  intro w z
  have hh (i : Fin n) :
      ⟪r i • symOp (Y i).p (Y i).weighted w,z⟫_ℝ =
      ⟪w,r i • symOp (Y i).p (Y i).weighted z⟫_ℝ := by
    simp only [sym_apply,real_inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
      real_inner_comm w]
    ring
  rw [gramLinear_apply,gramLinear_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,sum_inner,inner_sum]
  simp only [hh]

theorem recovered_moments {v : G} (hv : ‖v‖ = 1) {M : G →ₗ[ℝ] G} (hm : M.IsSymmetric) :
    testMoments M v = recoverTests (⟪v,M v⟫_ℝ,contractions M v) := by
  simp only [testMoments,recoverTests,contractions,teacherResidual,← real_inner_self_eq_norm_sq,
    map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq v,hv,real_inner_comm (M v) v,← hm v (M v)]
  congr 2 <;> ring

end Residual


theorem half_of_contractions {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ} {r B s j : ℝ}
    (hv : ∀ᶠ d in atTop, ‖v d‖ = 1) (hn : Tendsto N atTop atTop)
    (hr : Tendsto (fun d => 1-2*ρ d) atTop (𝓝 r))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ε ≤ dist (contractions (halfOperator (v d) d (ρ d) X) (v d)) (s^2,B*s^2+j)})
        atTop (𝓝 0)) :
    HalfLimits v N ρ B (r+beta teacherLaw) s j := by
  intro ε he
  let C := r+beta teacherLaw
  let x : ℝ × ℝ × ℝ := (C,s^2,B*s^2+j)
  have ht : Continuous recoverTests := by unfold recoverTests; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (ht.continuousAt (x := x)) ε he
  have hx : recoverTests x = testTarget B C s j := by
    simp only [recoverTests,x,testTarget]
    congr 2; ring
  rw [hx] at hd
  have hg := (first_limit hv hn hr hδ).add (hc δ hδ)
  rw [add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv] with d h
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro X hX
  simp only [Set.mem_union,Set.mem_ofPred_eq] at hX ⊢
  by_contra! hh
  let M := halfOperator (v d) d (ρ d) X
  have hs : M.IsSymmetric := gram_symmetric _ _ _
  rw [recovered_moments h hs] at hX
  apply (not_lt_of_ge hX)
  apply hd
  rw [Prod.dist_eq,Real.dist_eq]
  exact max_lt hh.1 hh.2

end
end GaussianComparison.Attention.Shortcut
