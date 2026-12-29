import GaussianComparison.Limit.Planted
import GaussianComparison.Limit.SpectralIII

/-! Conditional law of the residual code in the planted model. -/
noncomputable section
open Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianComparison.Static
namespace GaussianComparison.Limit.Planted
variable {p M : ℕ} {m δ : ℝ}

def gate (p : ℕ) (m δ : ℝ) : Set (Mat p 1) :=
  {R | frob R (e0 p) ^ 2 / p ∈ Set.Icc (m-δ) (m+δ)}

lemma gate_meas : MeasurableSet (gate p m δ) := by
  unfold gate frob
  exact measurableSet_Icc.preimage (by fun_prop)

def dir (R : Mat p 1) : Mat (p-1) 1 := (√((p:ℝ)-1) / √(sqn (rv R))) • rv R

lemma dir_meas : Measurable (dir (p := p)) := by
  have hm : Measurable (rv (p := p)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun _ => measurable_mat_entry _ _
  exact (measurable_const.div (continuous_sqn.measurable.comp hm).sqrt).smul hm

private def block (O : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (O i)))

private lemma block_orth {O : Matrix (Fin p) (Fin p) ℝ} (h : Oᵀ * O = 1) :
    (block O)ᵀ * block O = 1 := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Function.swap,block,Matrix.mul_apply,Fin.sum_univ_succ, Matrix.one_apply]
  · exact (Fin.succ_ne_zero _).symm
  · rename_i i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) j

private lemma block_apply (O : Matrix (Fin p) (Fin p) ℝ) (R : Mat (p+1) 1) :
    (block O * R) 0 0 = R 0 0 ∧ rv (block O * R) = O * (show Mat p 1 from rv R) := by
  constructor
  · simp [Matrix.mul_apply,block,Fin.sum_univ_succ]
  · ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (block O * R) (Fin.succ i) 0 = ∑ k, O i k * R (Fin.succ k) 0
    simp [Matrix.mul_apply,block,Fin.sum_univ_succ]

lemma dir_shell (hp : 1 < p) (hd : m+δ < 1) {R : Mat p 1} (h : sqn R = p)
    (hr : R ∈ gate p m δ) : sqn (dir R) = ((p-1:ℕ):ℝ) := by
  have h1 := hr.2
  rw [frob_e0 (by omega)] at h1
  have h2 := (div_lt_one (show (0:ℝ) < p by positivity)).mp (h1.trans_lt hd)
  have ht := sqn_split (by omega) R
  have hv : 0 < sqn (rv R) := by linarith
  rw [dir, sqn_smul', div_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by
    have : (1:ℝ) < p := by exact_mod_cast hp
    linarith), div_mul_cancel₀ _ hv.ne', Nat.cast_sub (by omega), Nat.cast_one]

/-- Rotations fixing the planted axis preserve selection and rotate only the residual. -/
private lemma rotate {O : Matrix (Fin p) (Fin p) ℝ} (h : Oᵀ * O = 1) (R : Mat (p+1) 1) :
    (block O * R ∈ gate (p+1) m δ ↔ R ∈ gate (p+1) m δ) ∧ dir (block O * R) = O * (show Mat p 1 from dir R) := by
  obtain ⟨h0,hv⟩ := block_apply O R
  constructor
  · simp only [gate, Set.mem_ofPred_eq, frob_e0 (Nat.succ_pos p)]
    change (block O * R) 0 0 ^ 2 / _ ∈ _ ↔ R 0 0 ^ 2 / _ ∈ _
    rw [h0]
  · rw [dir, dir, hv, sqn_orth_mul h, Matrix.mul_smul]

private lemma shellOrbit (hp : 2 ≤ p) {R : Mat p 1} (hR : sqn R = p)
    {s : Set (Mat p 1)} (hs : MeasurableSet s) :
    ∫⁻ O, s.indicator (fun _ => (1:ℝ≥0∞)) (O * R) ∂haarO p = shellUnif p s := by
  have h := orbit_avg (isHaarO_haarO p) hp (c := fun _ => 1) measurable_const
    (Ψ := s.indicator (fun _ => (1:ℝ≥0∞))) (measurable_const.indicator hs) R
  have := (isHaarO_haarO p).prob
  simp only [one_mul, lintegral_const, measure_univ, mul_one, hR] at h
  have ht : Measurable (fun θ : Mat p 1 => s.indicator (fun _ => (1:ℝ≥0∞)) (√(p:ℝ) • θ)) := (measurable_const.indicator hs).comp (continuous_id.const_smul (√(p:ℝ))).measurable
  rw [h, unitUnif, lintegral_map ht (show Measurable (fun R : Mat p 1 => (√(p:ℝ))⁻¹ • R) from (continuous_id.const_smul ((√(p:ℝ))⁻¹)).measurable)]
  simp only [smul_inv_smul₀ (show √(p:ℝ) ≠ 0 by positivity)]
  exact lintegral_indicator_one hs

/-- For dimensions at least three, the two poles have measure zero. -/
lemma ae_dir (hp : 3 ≤ p) : ∀ᵐ R ∂shellUnif p, sqn (dir R) = ((p-1:ℕ):ℝ) := by
  have := isProbabilityMeasure_shellUnif p
  let i : Fin p := ⟨0,by omega⟩
  have hc := cap_le' (p:=p) (by omega) zero_le_one le_rfl
  have hz : (shellUnif p).real {R | R i 0 / √(p:ℝ) ≤ -1} = 0 := by
    refine le_antisymm (hc.trans ?_) measureReal_nonneg
    simp [zero_pow (show p-2 ≠ 0 by omega)]
  have he : ∀ᵐ R ∂shellUnif p, -1 < R i 0 / √(p:ℝ) := by
    rw [ae_iff]
    simp only [not_lt]
    exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _)
  have hn : (shellUnif p).map (fun R => -R) = shellUnif p := by
    simpa using shellUnif_map_orth (O := -(1 : Matrix (Fin p) (Fin p) ℝ)) (by simp)
  have he' : ∀ᵐ R ∂(shellUnif p).map (fun R => -R), -1 < R i 0 / √(p:ℝ) := by rwa [hn]
  filter_upwards [he, ae_of_ae_map (show AEMeasurable (fun R : Mat p 1 => -R) (shellUnif p) from
    measurable_id.neg.aemeasurable) he', ae_sqn_shellUnif (by omega : 0 < p)] with R h1 h2 hR
  change -1 < -(R i 0) / √(p:ℝ) at h2
  rw [neg_div] at h2
  have h3 : (R i 0 / √(p:ℝ))^2 < 1 := by nlinarith
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h3
  exact dir_shell (by omega) (m:=R i 0 ^ 2 / p) (δ:=0) (by simpa using h3) hR (by
    simp only [gate,Set.mem_ofPred_eq,frob_e0 (by omega : 0 < p),sub_zero,add_zero]
    exact ⟨le_rfl,le_rfl⟩)

lemma gate_dir (hp : 3 ≤ p) {s : Set (Mat (p-1) 1)} (hs : MeasurableSet s) :
    shellUnif p (gate p m δ ∩ dir ⁻¹' s) = shellUnif p (gate p m δ) * shellUnif (p-1) s := by
  obtain ⟨k,rfl⟩ : ∃ k, p = k+1 := ⟨p-1,by omega⟩
  let G := gate (k+1) m δ
  let μ := shellUnif (k+1)
  have := isProbabilityMeasure_shellUnif (k+1)
  have := (isHaarO_haarO k).prob
  let Y : Mat (k+1) 1 → Mat k 1 := dir
  have my : Measurable Y := dir_meas
  let g := fun (R : Mat (k+1) 1) (O : Matrix (Fin k) (Fin k) ℝ) =>
    G.indicator (fun _ => (1:ℝ≥0∞)) R * s.indicator (fun _ => (1:ℝ≥0∞)) (O * Y R)
  have mg : Measurable (Function.uncurry g) := by
    have mt : Measurable (fun z : Mat (k+1) 1 × Matrix (Fin k) (Fin k) ℝ => z.2 * Y z.1) :=
      (continuous_snd.matrix_mul continuous_fst).measurable.comp ((my.comp measurable_fst).prodMk measurable_snd)
    exact ((measurable_const.indicator gate_meas).comp measurable_fst).mul ((measurable_const.indicator hs).comp mt)
  have h1 : (∫⁻ R, ∫⁻ O, g R O ∂haarO k ∂μ) = μ G * shellUnif k s := by
    rw [← lintegral_indicator_one (μ := μ) (show MeasurableSet G from gate_meas),
      ← lintegral_mul_const _ (show Measurable (G.indicator (1 : Mat (k+1) 1 → ℝ≥0∞)) from measurable_const.indicator gate_meas)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dir hp] with R hR
    by_cases hr : R ∈ G
    · have hY : sqn (Y R) = k := hR
      have mt : Measurable fun O : Matrix (Fin k) (Fin k) ℝ =>
          s.indicator (fun _ => (1:ℝ≥0∞)) (O * Y R) := (measurable_const.indicator hs).comp (measurable_mulVec_mat _)
      unfold g
      rw [lintegral_const_mul _ mt]
      exact congrArg (fun x => G.indicator (fun _ => (1:ℝ≥0∞)) R * x) (shellOrbit (by omega) hY hs)
    · simp [g,hr]
  rw [lintegral_lintegral_swap mg.aemeasurable] at h1
  refine Eq.trans ?_ h1
  conv_lhs => rw [← show (∫⁻ _ : Matrix (Fin k) (Fin k) ℝ, μ (G ∩ Y ⁻¹' s) ∂haarO k) =
    μ (G ∩ Y ⁻¹' s) by simp]
  refine lintegral_congr_ae ?_
  filter_upwards [(isHaarO_haarO k).supp] with O hO
  have ho := mul_eq_one_comm.mp ((mem_orthogonalGroup_iff _ _).mp hO)
  have mt : MeasurableSet (G ∩ Y ⁻¹' s) := gate_meas.inter (hs.preimage my)
  have he : μ.map (fun R => block O * R) = μ := shellUnif_map_orth (block_orth ho)
  change μ (G ∩ Y ⁻¹' s) = _
  rw [← lintegral_indicator_one mt]
  conv_lhs => rw [← he]
  rw [lintegral_map (show Measurable ((G ∩ Y ⁻¹' s).indicator (1 : Mat (k+1) 1 → ℝ≥0∞)) from measurable_const.indicator mt) (measurable_mul_mat (block O))]
  refine lintegral_congr fun R => ?_
  have h0 : block O * R ∈ G ↔ R ∈ G := (rotate ho R).1
  have hy : Y (block O * R) = O * Y R := (rotate (m:=m) (δ:=δ) ho R).2
  simp only [g, Set.indicator, Set.mem_inter_iff, Set.mem_preimage, h0, hy]
  by_cases hg : R ∈ G <;> by_cases he : O * Y R ∈ s <;> simp [hg, he, h0, hy]


def mask (p : ℕ) (m δ : ℝ) (S : Finset (Fin M)) : Set (Fin M → Mat p 1) :=
  {c | edgeShell c m δ = S}

private def testSet (p : ℕ) (m δ : ℝ) (S : Finset (Fin M)) (i : Fin M) :=
  if i ∈ S then gate p m δ else (gate p m δ)ᶜ

private lemma mask_eq (S : Finset (Fin M)) :
    mask p m δ S = Set.univ.pi (testSet p m δ S) := by
  ext c
  simp only [mask, Set.mem_ofPred_eq, Finset.ext_iff, edgeShell, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_pi, Set.mem_univ, true_implies, testSet]
  apply forall_congr'
  intro i
  split_ifs <;> simp_all [gate]

lemma mask_meas (S : Finset (Fin M)) : MeasurableSet (mask p m δ S) := by
  rw [mask_eq]
  exact MeasurableSet.univ_pi fun i => by
    unfold testSet; split <;> first | exact gate_meas | exact gate_meas.compl

def pick (S : Finset (Fin M)) (c : Fin M → Mat p 1) (a : Fin S.card) :=
  dir (c (S.equivFin.symm a))

lemma pick_meas (S : Finset (Fin M)) : Measurable (pick (p := p) S) :=
  Measurable.of_eval fun _ => dir_meas.comp (measurable_pi_apply _)

/-- Conditioning on the full membership mask leaves the selected directions i.i.d. uniform. -/
theorem mask_law (hp : 3 ≤ p) (S : Finset (Fin M)) :
    ((codeMeas p M).restrict (mask p m δ S)).map (pick S) =
      (codeMeas p M (mask p m δ S)) • codeMeas (p-1) S.card := by
  classical
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_shellUnif (p-1)
  have : IsProbabilityMeasure (codeMeas p M) := by unfold codeMeas; infer_instance
  let z := codeMeas p M (mask p m δ S)
  by_cases hz : z = 0
  · rw [Measure.restrict_eq_zero.mpr hz, Measure.map_zero, show codeMeas p M (mask p m δ S) = 0 from hz, zero_smul]
  have zf : z ≠ ⊤ := measure_ne_top _ _
  let ν := ((codeMeas p M).restrict (mask p m δ S)).map (pick S)
  suffices hh : codeMeas (p-1) S.card = z⁻¹ • ν by
    rw [hh, smul_smul, ENNReal.mul_inv_cancel hz zf, one_smul]
  let e : Fin S.card → Fin M := fun a => S.equivFin.symm a
  have he : Function.Injective e := Subtype.val_injective.comp S.equivFin.symm.injective
  have em (a) : e a ∈ S := (S.equivFin.symm a).property
  have es (i) (hi : i ∈ S) : ∃ a, e a = i := ⟨S.equivFin ⟨i,hi⟩, by simp [e]⟩
  apply Measure.pi_eq
  intro s hs
  let t : Fin M → Set (Mat (p-1) 1) := Function.extend e s (fun _ => Set.univ)
  have hpre : pick S ⁻¹' Set.univ.pi s ∩ mask p m δ S =
      Set.univ.pi (fun i => testSet p m δ S i ∩ dir ⁻¹' t i) := by
    rw [mask_eq]
    ext c
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_preimage]
    constructor
    · rintro ⟨h1,h2⟩ i
      refine ⟨h2 i, ?_⟩
      by_cases hi : ∃ a, e a = i
      · obtain ⟨a,rfl⟩ := hi
        rw [show t (e a) = s a from he.extend_apply _ _ _]
        exact h1 a
      · simp [t,Function.extend_apply' _ _ _ hi]
    · intro h
      refine ⟨fun a => ?_, fun i => (h i).1⟩
      change dir (c (e a)) ∈ s a
      simpa only [t,he.extend_apply] using (h (e a)).2
  have fac : ∀ i, shellUnif p (testSet p m δ S i ∩ dir ⁻¹' t i) =
      shellUnif p (testSet p m δ S i) * shellUnif (p-1) (t i) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨a,rfl⟩ := es i hi
      simp only [testSet, hi, ite_true, t, he.extend_apply]
      exact gate_dir hp (hs a)
    · have h : ¬∃ a, e a = i := by rintro ⟨a,rfl⟩; exact hi (em a)
      simp [t, Function.extend_apply' _ _ _ h]
  have pr : ∏ i, shellUnif (p-1) (t i) = ∏ a, shellUnif (p-1) (s a) := by
    symm
    refine Fintype.prod_of_injective e he _ _ (fun i hi => ?_) (fun a => ?_)
    · have h : ¬∃ a, e a = i := fun ⟨a,ha⟩ => hi ⟨a,ha⟩
      simp [t,Function.extend_apply' _ _ _ h]
    · simp [t,he.extend_apply]
  have ez : ∏ i, shellUnif p (testSet p m δ S i) = z := by
    unfold z codeMeas
    rw [mask_eq, Measure.pi_pi]
  unfold ν
  rw [smul_apply, smul_eq_mul, Measure.map_apply (pick_meas S) (MeasurableSet.univ_pi hs),
    Measure.restrict_apply ((MeasurableSet.univ_pi hs).preimage (pick_meas S)), hpre, codeMeas, Measure.pi_pi]
  simp_rw [fac]
  rw [Finset.prod_mul_distrib, ez, pr, ← mul_assoc, ENNReal.inv_mul_cancel hz zf, one_mul]

lemma residual_bad (hp : 3 ≤ p)
    (B : ∀ k, Set (Fin k → Mat (p-1) 1)) {b : ℝ≥0∞}
    (hb : ∀ k, 0 < k → codeMeas (p-1) k (B k) ≤ b) :
    codeMeas p M {c | 0 < (edgeShell c m δ).card ∧ residCode c m δ ∈ B _} ≤ b := by
  have := isProbabilityMeasure_shellUnif p
  have : IsProbabilityMeasure (codeMeas p M) := by unfold codeMeas; infer_instance
  let E := {c : Fin M → Mat p 1 | 0 < (edgeShell c m δ).card ∧ residCode c m δ ∈ B _}
  let U := codeMeas p M
  have hdis : Pairwise (Function.onFun Disjoint (mask (M:=M) p m δ)) := by
    intro S T h
    exact Set.disjoint_left.mpr fun _ h1 h2 => h (Eq.trans (Eq.symm h1) h2)
  have he : (⋃ S : Finset (Fin M), mask p m δ S) = Set.univ := by
    ext c
    exact iff_of_true (Set.mem_iUnion.mpr ⟨_,rfl⟩) (Set.mem_univ _)
  have hu : ∑' S : Finset (Fin M), U (mask p m δ S) = 1 := by
    rw [← measure_iUnion hdis (fun _ => mask_meas _), he, measure_univ]
  calc
    U E ≤ U (⋃ S, E ∩ mask p m δ S) := by simp [← Set.inter_iUnion, he]
    _ ≤ ∑' S, U (E ∩ mask p m δ S) := measure_iUnion_le _
    _ ≤ ∑' S, U (mask p m δ S) * b := by
      refine tsum_le_tsum fun S => ?_
      by_cases h : 0 < S.card
      · let T := toMeasurable (codeMeas (p-1) S.card) (B S.card)
        have ht : MeasurableSet T := measurableSet_toMeasurable _ _
        have hs : E ∩ mask p m δ S ⊆ pick S ⁻¹' T ∩ mask p m δ S := by
          rintro c ⟨hc,heq⟩
          refine ⟨?_,heq⟩
          change edgeShell c m δ = S at heq
          unfold T
          subst S
          exact subset_toMeasurable _ _ hc.2
        refine (measure_mono hs).trans ?_
        rw [← Measure.restrict_apply (ht.preimage (pick_meas S)),
          ← Measure.map_apply (pick_meas S) ht, mask_law hp, smul_apply, smul_eq_mul]
        apply mul_le_mul_right
        unfold T
        rw [measure_toMeasurable]
        exact hb _ h
      · have : E ∩ mask p m δ S = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro c ⟨hc,heq⟩
          change edgeShell c m δ = S at heq
          exact h (heq ▸ hc.1)
        simp [this]
    _ = b := by rw [ENNReal.tsum_mul_right, hu, one_mul]

end GaussianComparison.Limit.Planted
