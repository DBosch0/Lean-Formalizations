import GaussianComparison.Attention.ShortcutDesign
import GaussianComparison.Gaussian.OpNorm

/-! Paper VII, Section 6. Transfer the Gaussian matrix bound to the token design. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real Module Filter Topology GaussianComparison.Gauss
open scoped InnerProductSpace
noncomputable section

variable {n d : ℕ}

theorem matrix_rows_law (n d : ℕ) :
    MeasurePreserving (fun (x : Fin (n*d+d+n+1) → ℝ) (i : Fin n) (j : Fin d) => x (iG i j))
      (gaussPi (n*d+d+n+1)) (sampleLaw (gaussPi d) n) := by
  let I := Fin n × Fin d
  let f : I → Fin (n*d+d+n+1) := fun q => iG q.1 q.2
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have he : finProdFinEquiv (i,j) = finProdFinEquiv (k,l) := by
      apply Fin.ext
      simpa [f,iG] using congrArg Fin.val h
    exact finProdFinEquiv.injective he
  let m := gaussianReal 0 1
  have h1 : MeasurePreserving (fun (x : Fin (n*d+d+n+1) → ℝ) (i : I) => x (f i))
      (gaussPi (n*d+d+n+1)) (Measure.pi fun _ : I => m) := by
    have hi := iIndepFun_pi (μ := fun _ : Fin (n*d+d+n+1) => m)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)).mp (hi.precomp hf)
    refine ⟨by fun_prop,he.trans ?_⟩
    congr 1
    funext i
    exact (measurePreserving_eval (fun _ => m) (f i)).map_eq
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin d) ℝ).symm
      (sampleLaw (gaussPi d) n) (Measure.pi fun _ : I => m) := by
    have hi := iIndepFun_uncurry_infinitePi' (X := fun _ _ => id)
      (fun (_ : Fin n) (_ : Fin d) => m) (fun _ _ => measurable_id)
    simp only [Measure.infinitePi_eq_pi] at hi
    have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1)).aemeasurable)).mp hi
    refine ⟨MeasurableEquiv.measurable _,he.trans ?_⟩
    congr 1
    funext i
    exact ((measurePreserving_eval (fun _ => m) i.2).comp
      (measurePreserving_eval (fun _ => gaussPi d) i.1)).map_eq
  exact (h2.symm _).comp h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def decodeRows (b : OrthonormalBasis (Fin d) ℝ E)
    (x : Fin (n*d+d+n+1) → ℝ) (i : Fin n) :=
  ∑ j, x (iG i j) • b j

theorem decode_law (b : OrthonormalBasis (Fin d) ℝ E) (n : ℕ) :
    MeasurePreserving (decodeRows (n := n) b) (gaussPi (n*d+d+n+1))
      (sampleLaw (stdGaussian E) n) := by
  have hp : MeasurePreserving (fun x : Fin d → ℝ => ∑ j, x j • b j)
      (gaussPi d) (stdGaussian E) := ⟨by fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
  exact (measurePreserving_pi (fun _ => gaussPi d) (fun _ => stdGaussian E) (fun _ => hp)).comp
    (matrix_rows_law n d)


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem decode_test (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin (n*d+d+n+1) → ℝ)
    (w : E) (i : Fin n) :
    ⟪decodeRows b x i,w⟫_ℝ = Gv x (fun j => ⟪b j,w⟫_ℝ) i := by
  simp only [decodeRows,sum_inner,real_inner_smul_left,Gv]

def badRows (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : ℝ) :=
  {Y : Fin n → E | ∃ w : E, ‖w‖ = 1 ∧ L^2 < ∑ i, ⟪Y i,w⟫_ℝ^2}

theorem badRows_measurable (n : ℕ) (L : ℝ) : MeasurableSet (badRows n E L) := by
  have he : badRows n E L = ⋃ w : {w : E // ‖w‖ = 1},
      {Y : Fin n → E | L^2 < ∑ i, ⟪Y i,(w:E)⟫_ℝ^2} := by
    ext Y
    simp only [badRows,Set.mem_ofPred_eq,Set.mem_iUnion]
    exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h⟩, fun ⟨w,h⟩ => ⟨w,w.property,h⟩⟩
  rw [he]
  apply IsOpen.measurableSet
  exact isOpen_iUnion (fun w => isOpen_lt continuous_const (by fun_prop))

theorem badRows_le (n : ℕ) (L : ℝ) (b : OrthonormalBasis (Fin d) ℝ E) :
    (sampleLaw (stdGaussian E) n).real (badRows n E L) ≤
      (gaussPi (n*d+d+n+1)).real {x | ∃ v ∈ Sph d, L < enrm (Gv x v)} := by
  rw [← (decode_law b n).measureReal_preimage (badRows_measurable n L).nullMeasurableSet]
  refine measureReal_mono ?_
  rintro x ⟨w,hw,h⟩
  refine ⟨fun j => ⟪b j,w⟫_ℝ,?_,?_⟩
  · have he := b.sum_sq_norm_inner_right w
    simp only [Real.norm_eq_abs,sq_abs,hw] at he
    change √(∑ j, ⟪b j,w⟫_ℝ^2) = 1
    rw [he]
    norm_num
  · simp only [decode_test] at h
    exact Real.lt_sqrt_of_sq_lt h


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rows_control {Y : Fin n → E} {L : ℝ} (h : Y ∉ badRows n E L) (w : E) :
    ∑ i, ⟪Y i,w⟫_ℝ^2 ≤ L^2*‖w‖^2 := by
  by_cases hw : w = 0
  · simp [hw]
  have hp := norm_pos_iff.mpr hw
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul,hp.ne']
  have hu : ∑ i, ⟪Y i,‖w‖⁻¹ • w⟫_ℝ^2 ≤ L^2 :=
    le_of_not_gt (fun hh => h ⟨_,hn,hh⟩)
  simp only [inner_smul_right,mul_pow,← Finset.mul_sum,inv_pow] at hu
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)] at hu
  exact hu

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem design_of_rows (v : E) (D : ℝ) {B L : ℝ} (hb : 3/2*L^2 ≤ n*B)
    (X : TrainingPairs E n) (hx : (fun i => (X i).1) ∉ badRows n E L)
    (hy : (fun i => (X i).2) ∉ badRows n E L) :
    DesignBound (offData v D X) B := by
  intro w
  have hi (i : Fin n) : pairEnergy (offData v D X i) w ≤
      3/4*(⟪(X i).1,w⟫_ℝ^2+⟪(X i).2,w⟫_ℝ^2) := by
    simp only [pairEnergy,offData,Function.comp_apply,gaussianExample,Example.p,
      inner_sub_left,real_inner_smul_left]
    nlinarith [sq_nonneg (⟪(X i).1,w⟫_ℝ+⟪(X i).2,w⟫_ℝ)]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [rows_control hx w,rows_control hy w,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖)]

theorem design_failure_le (v : E) (D : ℝ) {B L : ℝ} (hb : 3/2*L^2 ≤ n*B)
    (b : OrthonormalBasis (Fin d) ℝ E) :
    (sampleLaw (tokenLaw E) n).real {X | ¬ DesignBound (offData v D X) B} ≤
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
    exact hX (design_of_rows v D hb X hx hy))


theorem design_probability {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    (v : ∀ d, F d) {N : ℕ → ℕ} {α B : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hα : 0 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hb : 3/2*(√α+1)^2 < α*B) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ DesignBound (offData (v d) d X) B}) atTop (𝓝 0) := by
  have hp : ∃ ε : ℝ, 0 < ε ∧ 3/2*(√α+1+ε)^2 < α*B := by
    have hh : Continuous (fun ε : ℝ => 3/2*(√α+1+ε)^2) := by fun_prop
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), 3/2*(√α+1+ε)^2 < α*B :=
      (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
        (gt_mem_nhds (by simpa using hb))
    have hh' : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
    exact (hh'.and he).exists
  obtain ⟨ε,hε,hb'⟩ := hp
  have h := (opnorm_tail N hα hN hε).const_mul (2:ℝ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hd,eventually_gt_atTop 0,(hN.mul_const B).eventually (lt_mem_nhds hb')]
    with d hdim hd0 hs
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hb'' : 3/2*((√α+1+ε)*√d)^2 ≤ (N d:ℝ)*B := by
    rw [mul_pow,sq_sqrt hd'.le,← mul_assoc]
    have he : 3/2*(√α+1+ε)^2 < (N d:ℝ)/d*B := hs
    rw [div_mul_eq_mul_div (N d:ℝ),lt_div_iff₀ hd'] at he
    exact he.le
  exact design_failure_le (v d) d hb'' ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hdim))

theorem design_constant {α : ℝ} (ha : 2 ≤ α) : 3/2*(√α+1)^2 < α*4.4 := by
  have hp : 0 ≤ α := by linarith
  nlinarith [sq_sqrt hp,sq_nonneg (√α-1.5)]

end
end GaussianComparison.Attention.Shortcut
