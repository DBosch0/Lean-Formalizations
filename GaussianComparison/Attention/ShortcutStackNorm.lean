import GaussianComparison.Attention.ShortcutMarginTests
import GaussianComparison.Attention.ShortcutEdgeDensity

namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory ProbabilityTheory Filter Topology GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}

def fieldEnergy (z : FieldPair) := z.1^2+z.2^2

def FieldBound (X : TrainingPairs E n) (B : ℝ) :=
  ∀ w, ∑ i, fieldEnergy (readPair w (X i)) ≤ n * B * ‖w‖^2

theorem field_bound_rows {L B : ℝ} (hb : 1/2*L^2 ≤ n*B)
    (X : TrainingPairs E n) (hx : (fun i => (X i).1) ∉ badRows n E L)
    (hy : (fun i => (X i).2) ∉ badRows n E L) :
    FieldBound X B := by
  intro w
  have he (i : Fin n) : fieldEnergy (readPair w (X i)) =
      1/4*(⟪(X i).1,w⟫_ℝ^2+⟪(X i).2,w⟫_ℝ^2) := by
    simp only [fieldEnergy,readPair,field,innerSL_apply_apply,real_inner_smul_left,
      real_inner_comm w (X i).1,real_inner_comm w (X i).2]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [rows_control hx w,rows_control hy w,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖)]

theorem field_failure_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {B L : ℝ} (hb : 1/2*L^2 ≤ n*B) (b : OrthonormalBasis (Fin d) ℝ E) :
    (sampleLaw (tokenLaw E) n).real {X | ¬ FieldBound X B} ≤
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
    exact hX (field_bound_rows hb X hx hy))

theorem gaussian_field_bound {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)] {N : ℕ → ℕ} {α : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (ha : 3.9 ≤ α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ x in trainingFilter F N, FieldBound x.2 1.14 := by
  have hα : 0 < α := by linarith
  have hb : 1/2*(√α+1+0.001)^2 < α*1.14 := by
    nlinarith [sq_sqrt hα.le,sq_nonneg (√α-1.975)]
  have h := (opnorm_tail N hα hN (by norm_num : (0:ℝ) < 0.001)).const_mul (2:ℝ)
  rw [mul_zero] at h
  rw [trainingFilter,probable_event]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hd,eventually_gt_atTop 0,(hN.mul_const 1.14).eventually (lt_mem_nhds hb)]
    with d hdim hd0 hs
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have ht : 1/2*((√α+1+0.001)*√d)^2 ≤ (N d:ℝ)*1.14 := by
    rw [mul_pow,sq_sqrt hd'.le,← mul_assoc]
    rw [div_mul_eq_mul_div (N d:ℝ),lt_div_iff₀ hd'] at hs
    exact hs.le
  exact field_failure_le ht ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hdim))


theorem block_minimum (z w : FieldPair) :
    -0.175*fieldEnergy w ≤ blockForm z w := by
  obtain ⟨_,_,_,hd⟩ := edge_lambda_range z
  have hp := blockSum_pos z
  unfold blockSum at hp
  have hi := mul_nonneg hp.le (sq_nonneg (w.1-w.2))
  have ht := abs_le.mp hd
  unfold blockForm pairDot blockMul fieldEnergy
  linarith only [hi,mul_le_mul_of_nonneg_right ht.1 (sq_nonneg w.1),
    mul_le_mul_of_nonneg_right ht.2 (sq_nonneg w.2)]

theorem off_exact_form (v w : E) (d ρ : ℝ) (X : TrainingPairs E n) :
    ⟪offOperator v d ρ X w,w⟫_ℝ = (1-2*ρ)*‖w‖^2 + (n:ℝ)⁻¹ *
      ∑ i, 2*gramWeight d (X i)*blockForm (readPair v (X i)) (readPair w (X i)) := by
  have h (i : Fin n) : ⟪offRow v d (X i) w,w⟫_ℝ =
      2*(2*gramWeight d (X i)*blockForm (readPair v (X i)) (readPair w (X i))) := by
    simp only [offRow,Example.p,Example.weighted,gaussianExample,gramWeight,
      blockForm,pairDot,blockMul,readPair,targetField,Prod.swap,field,
      innerSL_apply_apply,real_inner_smul_left,inner_add_left,
      inner_sub_left,real_inner_comm w (X i).1,real_inner_comm w (X i).2]
    ring
  rw [off_apply]
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,sum_inner,h,
    ← Finset.mul_sum]
  ring

theorem FieldBound.lower {X : TrainingPairs E n} (h : FieldBound X 1.14)
    (hn : 0 < n) {d ρ : ℝ} (hr : 0.994 ≤ 1-2*ρ)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) (v w : E) :
    0.794*‖w‖^2 ≤ ⟪offOperator v d ρ X w,w⟫_ℝ := by
  have hi (i : Fin n) :
      -0.1752*fieldEnergy (readPair w (X i)) ≤
      2*gramWeight d (X i)*blockForm (readPair v (X i)) (readPair w (X i)) := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hg i)
    have hp : 0 ≤ fieldEnergy (readPair w (X i)) := by unfold fieldEnergy; positivity
    linarith [mul_le_mul_of_nonneg_left (block_minimum (readPair v (X i)) (readPair w (X i)))
      (show 0 ≤ 2*gramWeight d (X i) by linarith),mul_le_mul_of_nonneg_right hb hp]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum] at ht
  rw [off_exact_form,← sub_le_iff_le_add',← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [h w,ht,mul_le_mul_of_nonneg_right hr
    (show 0 ≤ ‖w‖^2*n by positivity),show 0 ≤ ‖w‖^2*n by positivity]


theorem FieldBound.modified_lower {X : TrainingPairs E n} (h : FieldBound X 1.14)
    (hn : 0 < n) {d ρ : ℝ} (hr : 0.994 ≤ 1-2*ρ)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2)
    (w : E) (q : Fin n → ℝ)
    (hq : ∀ i, -0.5*fieldEnergy (readPair w (X i)) ≤ q i) :
    0.423*‖w‖^2 ≤ (1-2*ρ)*‖w‖^2 + (n:ℝ)⁻¹ * ∑ i, 2*gramWeight d (X i)*q i := by
  have hi (i : Fin n) : -0.5005*fieldEnergy (readPair w (X i)) ≤ 2*gramWeight d (X i)*q i := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hg i)
    have hp : 0 ≤ fieldEnergy (readPair w (X i)) := by unfold fieldEnergy; positivity
    linarith [mul_le_mul_of_nonneg_left (hq i)
      (show 0 ≤ 2*gramWeight d (X i) by linarith),mul_le_mul_of_nonneg_right hb hp]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum] at ht
  rw [← sub_le_iff_le_add',← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [h w,ht,mul_le_mul_of_nonneg_right hr
    (show 0 ≤ ‖w‖^2*n by positivity),show 0 ≤ ‖w‖^2*n by positivity]

theorem gaussian_bulk_lower {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)] {N : ℕ → ℕ} {α : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (ha : 3.9 ≤ α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hn : Tendsto N atTop atTop) :
    ∀ᶠ x in trainingFilter F N, ∀ v w : F x.1, 0.794*‖w‖^2 ≤
      ⟪offOperator v x.1 (0.01/((N x.1:ℝ)/x.1)) x.2 w,w⟫_ℝ := by
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [gaussian_field_bound hd ha hN,training_gram hd (by linarith : 0 < α)
    hN (by norm_num : (0:ℝ) < 0.001) (by norm_num),
    hi.eventually (hn.eventually (eventually_gt_atTop 0)),
    hi.eventually (hN.eventually (lt_mem_nhds (by linarith : 3.8 < α)))] with x ht hg hp hb
  apply ht.lower hp _ hg
  have hh : 0.01/((N x.1:ℝ)/x.1) ≤ 0.003 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

end
end GaussianComparison.Attention.Shortcut
