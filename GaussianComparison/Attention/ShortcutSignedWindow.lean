import GaussianComparison.Attention.ShortcutWindowTrace

namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u w : E}

open Filter Topology
variable [MeasurableSpace E] [BorelSpace E] {n : ℕ}

def signGood (d : ℝ) (X : TrainingPairs E n) :=
  FieldBound X 1.14 ∧ ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem signGood_iff (d : ℝ) (s : Fin n → Bool) (X : TrainingPairs E n) :
    signGood d (signedTokens s X) ↔ signGood d X := by
  have hg (i) : gramWeight d (signedTokens s X i) = gramWeight d (X i) := by
    cases hi : s i <;> simp [gramWeight,signedTokens,hi]
    rw [add_comm,← sub_eq_add_neg,norm_sub_rev]
  have he (a : E) (i) : fieldEnergy (readPair a (signedTokens s X i)) =
      fieldEnergy (readPair a (X i)) := by
    cases hi : s i <;> simp [fieldEnergy,readPair,signedTokens,hi]
  simp only [signGood,hg,FieldBound,he]

theorem signGood_measurable (d : ℝ) :
    MeasurableSet {X : TrainingPairs E n | signGood d X} := by
  apply IsClosed.measurableSet
  unfold signGood FieldBound
  rw [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro w
    apply isClosed_le _ continuous_const
    simp only [fieldEnergy,readPair]
    fun_prop
  · apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    unfold gramWeight
    fun_prop

open Classical in
def signTest (v : E) (d : ℝ) (f : TrainingPairs E n → E) (X : TrainingPairs E n) :=
  if signGood d X then ⟪signColumn (sampleDesign v d X),f X⟫_ℝ else 0

theorem signTest_square (v : E) (d : ℝ) {f : TrainingPairs E n → E}
    (hm : Measurable f) (hs : ∀ s X, f (signedTokens s X) = f X)
    {B : ℝ} (hb : ∀ X, ‖f X‖ ≤ B) (hn : 0 < n) :
    let μ := sampleLaw (tokenLaw E) n
    Integrable (fun X => (signTest v d f X)^2) μ ∧
    (∫ X, (signTest v d f X)^2 ∂μ) ≤ 0.573*B^2/n := by
  intro μ
  let g := fun X => (signTest v d f X)^2
  let c : ℝ := Fintype.card (Fin n → Bool)
  have hc : 0 < c := by unfold c; positivity
  have hg : Measurable g := by
    unfold g signTest
    apply Measurable.pow_const
    apply Measurable.ite (signGood_measurable d) _ measurable_const
    exact (sign_design_cont v d).measurable.inner hm
  have ht (X) : ∑ s, g (signedTokens s X) ≤ 0.573*B^2/n*c := by
    by_cases h : signGood d X
    · simp only [g,signTest,signGood_iff,h,↓reduceIte,hs]
      apply (div_le_iff₀ hc).mp
      exact (sign_average v (f X) h.1 hn h.2).trans (by gcongr; exact hb X)
    · simp only [g,signTest,signGood_iff,h,↓reduceIte,zero_pow (by decide : (2:ℕ) ≠ 0),
        Finset.sum_const_zero]
      positivity
  have hi (s) : Integrable (fun X => g (signedTokens s X)) μ := by
    apply (integrable_const (0.573*B^2/n*c)).mono'
    · exact (hg.comp (signed_law s).measurable).aestronglyMeasurable
    apply ae_of_all
    intro X
    change ‖g _‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun t => g (signedTokens t X))
      (fun _ _ => sq_nonneg _) (Finset.mem_univ s)).trans (ht X)
  have he (s) : (∫ X, g (signedTokens s X) ∂μ) = ∫ X, g X ∂μ := by
    have hh := integral_map (signed_law s).measurable.aemeasurable
      (hg.aestronglyMeasurable (μ := μ.map (signedTokens s)))
    rw [(signed_law s).map_eq] at hh
    exact hh.symm
  have hj := integral_mono (integrable_finsetSum _ (fun s _ => hi s)) (integrable_const _) ht
  rw [integral_finsetSum _ (fun s _ => hi s),integral_const,probReal_univ,one_smul] at hj
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hj
  constructor
  · have hf (X : TrainingPairs E n) : signedTokens (fun _ => false) X = X := by funext i; simp [signedTokens]
    simpa only [hf,g] using hi (fun _ => false)
  · apply le_of_mul_le_mul_right _ hc
    rw [mul_comm _ c]
    exact hj


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {C ε α : ℝ}

theorem window_signed {w : ∀ d, F d} (v : ∀ d, F d) (r : ℕ → ℝ) (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hw : ∀ᶠ d in atTop, ‖w d‖ ≤ C) :
    ∀ᶠ x in trainingFilter F N, offBound (v x.1) x.1 (r x.1) x.2 →
      ∀ i ≤ logWindow x.1,
      |⟪signColumn (sampleDesign (v x.1) x.1 x.2),
        (offOperator (v x.1) x.1 (r x.1) x.2 ^ i) (w x.1)⟫_ℝ| < ε := by
  let f := fun d i (X : TrainingPairs (F d) (N d)) => safePower (v d) d (r d) i X (w d)
  let g := fun d i => signTest (v d) d (f d i)
  suffices ∀ᶠ x in trainingFilter F N, ∀ i ≤ logWindow x.1, |g x.1 i x.2| < ε by
    filter_upwards [this,gaussian_field_bound hd ha hN,
      training_gram hd (by linarith : 0 < α) hN (by norm_num : (0:ℝ) < 0.001) (by norm_num)]
      with x hx hb hg h i hi
    have hh : signGood x.1 x.2 := ⟨hb,hg⟩
    simpa only [g,signTest,hh,↓reduceIte,f,safePower_eq h] using hx i hi
  apply window_probable (sq_nonneg C) he
  filter_upwards [hw,hN.eventually (lt_mem_nhds (by linarith : 1 < α)),
    eventually_gt_atTop 2] with d hd' hr hp
  have ht : 2 < (d:ℝ) := by exact_mod_cast hp
  have hn : (d:ℝ) < N d := by
    have := (lt_div_iff₀ (by linarith : (0:ℝ) < d)).mp hr
    linarith
  have hn' : 0 < N d := by exact_mod_cast (show (0:ℝ) < N d by linarith)
  intro i
  have hs (s) (X) : f d i (signedTokens s X) = f d i X := by
    have he : offBound (v d) d (r d) (signedTokens s X) ↔ offBound (v d) d (r d) X := by
      unfold offBound
      rw [signed_tokens_off]
    by_cases hh : offBound (v d) d (r d) X
    · simp only [f,safePower_eq (he.mpr hh),safePower_eq hh,signed_tokens_off]
    · simp [f,safePower,hh,mt he.mp hh]
  have hb (X) : ‖f d i X‖ ≤ 1.07^i*C := (safePower_norm _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left hd' (by positivity))
  obtain ⟨h1,h2⟩ := signTest_square (v d) d (safePower_measurable _ _ _ _ _) hs hb hn'
  refine ⟨h1,(mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht.le)).trans ?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right
    (show ((d:ℝ)-2)*0.573 ≤ N d by linarith) (sq_nonneg (1.07^i*C))]


theorem window_projections {u v w : ∀ d, F d} (m : ℝ) (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d))
    (hw : ∀ᶠ d in atTop, ⟪w d,u d⟫_ℝ = 0 ∧ ‖w d‖ ≤ C) :
    ∀ᶠ x in trainingFilter F N,
      let X := sampleDesign (v x.1) x.1 x.2
      let M := linearStep X (0.01/((N x.1:ℝ)/x.1)) 0
      ∀ i ≤ logWindow x.1,
        let z := (M.toLinearMap ^ i) (m • u x.1 + w x.1)
        |⟪u x.1,z⟫_ℝ-m*tracePower M i| < ε ∧ |⟪signColumn X,z⟫_ℝ| < ε := by
  let r := fun d => 0.01/((N d:ℝ)/d)
  have hh : ∀ᶠ d in atTop, ‖m • u d + w d‖ ≤ |m|+C := by
    filter_upwards [hv,hw] with d h h'
    apply (norm_add_le _ _).trans
    rw [norm_smul,h.unitU,mul_one,Real.norm_eq_abs]
    exact add_le_add le_rfl h'.2
  filter_upwards [window_start r he hd hv hw m,window_signed v r he hd ha hN hh,
    gaussian_margins ha hu hd hv hN he] with x h1 h2 hm
  obtain ⟨_,l,_,_,_,hx,_⟩ := hm.2
  have hb : offBound (v x.1) x.1 (r x.1) x.2 :=
    fun a => (hx.leading.bound a).trans (mul_le_mul_of_nonneg_right (by linarith [hx.upper]) (norm_nonneg _))
  exact fun i hi => ⟨h1 hb i hi,h2 hb i hi⟩

end
end GaussianComparison.Attention.Shortcut
