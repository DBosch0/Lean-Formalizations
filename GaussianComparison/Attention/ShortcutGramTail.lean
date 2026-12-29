import GaussianComparison.Attention.ShortcutGramControl
import GaussianComparison.Attention.Model

/-! Paper VII, Section 6. Simultaneous concentration of exact token weights. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n d : ℕ}

private theorem decode_norm (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d → ℝ) :
    ‖∑ j, x j • b j‖^2 = ∑ j, x j^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  simp [inner_sum,real_inner_smul_left,real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal,sq]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem single_gram_tail (b : OrthonormalBasis (Fin d) ℝ E) (hd : 0 < d)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    (tokenLaw E).real {x | ε/2 < |gramWeight d x-1/2|} ≤ 2*exp (-(d:ℝ)*ε^2/16) := by
  let f := fun x : Fin d → ℝ => ∑ j, x j • b j
  have hp : MeasurePreserving f (gaussPi d) (stdGaussian E) :=
    ⟨by unfold f; fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  have hm := (hp.prod hp).comp (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussPi d))
  have ht := measurePreserving_diffMap (σ := 1) (by norm_num) d
  simp only [one_pow,Real.toNNReal_one,mul_one] at ht
  let S := {x : E × E | ε/2 < |gramWeight d x-1/2|}
  let T := {y : Fin d → ℝ | ε*d < |∑ k, y k^2 - (d:ℝ)|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (by unfold gramWeight; fun_prop)
  have hu : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hpre : (Prod.map f f ∘ MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Fin d → ℝ)) ⁻¹' S =
      (fun x : Fin 2 → Fin d → ℝ => fun k => (x 0 k - x 1 k)/√2) ⁻¹' T := by
    ext x
    change ε/2 < |gramWeight d (f (x 0), f (x 1))-1/2| ↔
      ε*d < |∑ k, ((x 0 k-x 1 k)/√2)^2 - (d:ℝ)|
    have hw : (1/2:ℝ) • f (x 0) - (1/2:ℝ) • f (x 1) =
        ∑ j, ((x 0 j-x 1 j)/2) • b j := by
      unfold f
      rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by module)
    have hsum : ∑ k, ((x 0 k-x 1 k)/√2)^2 = 2*∑ k, ((x 0 k-x 1 k)/2)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [div_pow,sq_sqrt (by norm_num)]
      ring
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    unfold gramWeight
    rw [hw,decode_norm,hsum]
    generalize ∑ k, ((x 0 k-x 1 k)/2)^2 = a
    rw [show a/d-1/2 = (2*a-d)/(2*d) by field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*d),
      lt_div_iff₀ (by positivity)]
    ring_nf
  change (tokenLaw E).real S ≤ _
  unfold tokenLaw Measure.real
  rw [← hm.measure_preimage hs.nullMeasurableSet,hpre]
  refine le_of_eq_of_le (congrArg ENNReal.toReal (ht.measure_preimage hu.nullMeasurableSet)) ?_
  exact chisq_two_sided_tail d he he'


theorem sample_gram_tail (b : OrthonormalBasis (Fin d) ℝ E) (hd : 0 < d)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    (sampleLaw (tokenLaw E) n).real {X | ∃ i, ε/2 < |gramWeight d (X i)-1/2|} ≤
      n*(2*exp (-(d:ℝ)*ε^2/16)) := by
  let S := {x : E × E | ε/2 < |gramWeight d x-1/2|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (by unfold gramWeight; fun_prop)
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hh (i : Fin n) : (sampleLaw (tokenLaw E) n).real {X | ε/2 < |gramWeight d (X i)-1/2|} ≤
      2*exp (-(d:ℝ)*ε^2/16) := by
    have hp := measurePreserving_eval (fun _ : Fin n => tokenLaw E) i
    exact le_of_eq_of_le (congrArg ENNReal.toReal (hp.measure_preimage hs.nullMeasurableSet))
      (single_gram_tail b hd he he')
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)


variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem gram_probability (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    {A : ℝ} (ha : 0 < A) (hn : ∀ᶠ d in atTop, (N d:ℝ) ≤ A*d)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ∃ i, ε/2 < |gramWeight d (X i)-1/2|}) atTop (𝓝 0) := by
  let k := ε^2/16
  have hk : 0 < k := by unfold k; positivity
  have ht : Tendsto (fun d : ℕ => k*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hk
  have hg := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (2*A/k)
  rw [mul_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hd,hn,eventually_gt_atTop 0] with d hf h₁ h₂
  refine (sample_gram_tail ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hf)) h₂ he he').trans
    ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_)
  simp only [Function.comp_apply,pow_one]
  rw [show -(d:ℝ)*ε^2/16 = -(k*d) by unfold k; ring]
  field_simp
  exact le_of_eq (by ring)

def HalfLimits (v : ∀ d, F d) (N : ℕ → ℕ) (ρ : ℕ → ℝ) (B C s j : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
    {X | ε ≤ dist (testMoments (halfOperator (v d) d (ρ d) X) (v d)) (testTarget B C s j)})
      atTop (𝓝 0)

theorem HalfLimits.exact_weights {B C s j α : ℝ} (hl : HalfLimits v N ρ B C s j)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 2 ≤ α) (ha' : α ≤ 4)
    (hr : ∀ᶠ d in atTop, |1-2*ρ d| ≤ 2) :
    ThreeLimits v N ρ B C s j := by
  intro ε he
  let η := min (ε/20000) 1
  have he₁ : 0 < η := by unfold η; positivity
  have he₂ : η ≤ 1 := min_le_right _ _
  have hn := ratio_five hN ha'
  have hg := ((design_probability v hd (by linarith) hN (design_constant ha)).add
    (gram_probability hd (by norm_num) hn he₁ he₂)).add (hl (ε/2) (by positivity))
  rw [add_zero,add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,hr,hn,eventually_gt_atTop 0] with d h₁ h₂ h₃ h₄
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))
  intro X hx
  by_cases h : DesignBound (offData (v d) d X) 4.4
  · by_cases ht : ∃ i, η/2 < |gramWeight d (X i)-1/2|
    · exact Or.inl (Or.inr ht)
    right
    push Not at ht
    have hh := half_moments h₁ (by exact_mod_cast h₄) h₃ h₂ h
      (by positivity : 0 ≤ η/2) (by linarith) ht
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hq := hx.trans (dist_triangle _ (testMoments (halfOperator (v d) d (ρ d) X) (v d)) _)
    linarith only [hh,hq,show η ≤ ε/20000 from min_le_left _ _]
  · exact Or.inl (Or.inl h)

end
end GaussianComparison.Attention.Shortcut
