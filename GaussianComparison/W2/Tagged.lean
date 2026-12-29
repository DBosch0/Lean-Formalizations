import GaussianComparison.W2.ChaosGen

open MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianComparison.W2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
  {Y : ∀ n, Ω n → ι n → E} {μ : Measure E} [IsProbabilityMeasure μ]
  {m : ℕ} {e : ∀ n, Fin m → ι n}

private def tag (e : ∀ n, Fin m → ι n) (Y : ∀ n, Ω n → ι n → E)
    (f : Fin m → E → ℝ) (n : ℕ) (ω : Ω n) := ∏ j, f j (Y n ω (e n j))

private lemma tb {f : Fin m → E → ℝ} (hb : ∀ j x, |f j x| ≤ 1) (n : ℕ) (ω : Ω n) :
    |tag e Y f n ω| ≤ 1 := by
  simpa [tag] using abs_prod_le (fun j => f j (Y n ω (e n j))) (fun j => hb j _)

private lemma tm (hy : ∀ n i, Measurable fun ω => Y n ω i)
    {f : Fin m → E → ℝ} (hf : ∀ j, Continuous (f j)) (n : ℕ) :
    Measurable (tag e Y f n) :=
  Finset.measurable_prod _ fun j _ => (hf j).measurable.comp (hy n (e n j))

private def avgTag (P : ∀ n, Measure (Ω n)) (e : ∀ n, Fin m → ι n)
    (Y : ∀ n, Ω n → ι n → E) (f : Fin m → E → ℝ) (g : E → ℝ) (n : ℕ) :=
  (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ∫ ω, tag e Y f n ω * g (Y n ω i) ∂P n

private lemma bddInt {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsFiniteMeasure ρ]
    {f : S → ℝ} (hf : AEStronglyMeasurable f ρ) {M : ℝ} (hb : ∀ x, |f x| ≤ M) : Integrable f ρ :=
  (integrable_const M).mono' hf (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

private lemma avgTag_lim (hy : ∀ n i, Measurable fun ω => Y n ω i)
    {f : Fin m → E → ℝ} (hf : ∀ j, Continuous (f j)) (hb : ∀ j x, |f j x| ≤ 1)
    {g : E → ℝ} (hg : Continuous g) (bg : ∀ x, |g x| ≤ 1)
    (hp : ConvP P (fun n ω => Bridge.empM (Y n ω)) μ g) :
    Tendsto (fun n => avgTag P e Y f g n - (∫ ω, tag e Y f n ω ∂P n) * ∫ x, g x ∂μ)
      atTop (𝓝 0) := by
  let A := fun n ω => ∫ x, g x ∂Bridge.empM (Y n ω)
  have am : ∀ n, Measurable (A n) := by
    intro n
    simp_rw [A,Bridge.integral_empM]
    exact (Finset.measurable_sum _ fun i _ => hg.measurable.comp (hy n i)).const_mul _
  have al := convL1_of_convP (fun n => inferInstance) (fun n ω => Bridge.empM_prob _)
    hg.aestronglyMeasurable zero_le_one bg (fun _ _ => hg.aestronglyMeasurable) am hp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) al
  have ti := bddInt (ρ := P n) (tm (e := e) hy hf n).aestronglyMeasurable
    (tb (e := e) (Y := Y) hb n)
  have ti' (i : ι n) : Integrable (fun ω => tag e Y f n ω * g (Y n ω i)) (P n) :=
    bddInt (((tm hy hf n).mul (hg.measurable.comp (hy n i))).aestronglyMeasurable)
      (M := 1) fun ω => by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (tb hb n ω)).trans (bg _)
  have eq : avgTag P e Y f g n = ∫ ω, tag e Y f n ω * A n ω ∂P n := by
    simp only [A, Bridge.integral_empM,avgTag]
    rw [← integral_finsetSum _ (fun i _ => ti' i), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [← Finset.mul_sum,mul_left_comm])
  have ai : Integrable (A n) (P n) := by
    simp_rw [A,Bridge.integral_empM]
    exact (integrable_finsetSum _ fun i _ => bddInt
      (hg.measurable.comp (hy n i)).aestronglyMeasurable (fun ω => bg _)).const_mul _
  have ia : Integrable (fun ω => tag e Y f n ω * A n ω) (P n) := by
    exact Integrable.bdd_mul ai (tm hy hf n).aestronglyMeasurable (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact tb hb n ω)
  rw [eq,← integral_mul_const,← integral_sub ia (ti.mul_const _)]
  refine abs_integral_le_integral_abs.trans (integral_mono (ia.sub (ti.mul_const _)).abs
    (ai.sub (integrable_const _)).abs (fun ω => ?_))
  simp only [A,← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (tb hb n ω)


/-- Only exchanges within a common pattern are required. The gates are indicators
on the support of the trajectories. -/
def WithinPattern (P : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ι n → E)
    {C : Type*} (b : C → E → ℝ) : Prop :=
  ∀ n (i j : ι n) q (g : (ι n → E) → ℝ), Continuous g →
    (∫ ω, b q (Y n ω i) * b q (Y n ω j) * g (Y n ω) ∂P n) =
    ∫ ω, b q (Y n ω i) * b q (Y n ω j) * g (Y n ω ∘ Equiv.swap i j) ∂P n

variable {C : Type*} {b : C → E → ℝ}
  (hy : ∀ n i, Measurable fun ω => Y n ω i)
  (hn : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
  (he : ∀ n, Function.Injective (e n)) (hs : WithinPattern P Y b)
  (bc : ∀ q, Continuous (b q)) (bb : ∀ q x, b q x ∈ Set.Icc (0:ℝ) 1)
  (hw : ∀ (g : E → ℝ), Continuous g → (∀ x, |g x| ≤ 1) →
    ConvP P (fun n ω => Bridge.empM (Y n ω)) μ g)

private lemma oneInt {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {f : S → ℝ} (hb : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂ρ| ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := f)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

include hn he hs in
private lemma avg_swap {f g : Fin m → E → ℝ} (hf : ∀ j, Continuous (f j))
    (bf : ∀ j x, |f j x| ≤ 1) (bg : ∀ j x, |g j x| ≤ 1)
    (k : Fin m) (q : C) (v : E → ℝ) (vc : Continuous v)
    (fk : f k = fun x => b q x * v x) (gk : g k = b q)
    (eq : ∀ j, j ≠ k → f j = g j) :
    Tendsto (fun n => avgTag P e Y f (g k) n - avgTag P e Y g (f k) n) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs, sub_zero]
  have hl := (hn.inv_tendsto_atTop).mul_const ((m:ℝ)*2)
  rw [zero_mul] at hl
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hl
  let t := e n k
  let A := univ.image (e n)
  let L := fun i => ∫ ω, tag e Y f n ω * g k (Y n ω i) ∂P n
  let R := fun i => ∫ ω, tag e Y g n ω * f k (Y n ω i) ∂P n
  have off : ∀ i ∉ A, L i = R i := by
    intro i hi
    let U := fun y : ι n → E => ∏ j ∈ univ.erase k, f j (y (e n j))
    have hu : Continuous U := continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply _)
    have h := hs n t i q (fun y => v (y t) * U y) ((vc.comp (continuous_apply t)).mul hu)
    refine Eq.trans ?_ (h.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only [tag,U,t]
      rw [← mul_prod_erase _ _ (mem_univ k),fk,gk]
      ring
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have r : U (Y n ω ∘ Equiv.swap t i) = ∏ j ∈ univ.erase k, g j (Y n ω (e n j)) := by
        refine prod_congr rfl fun j hj => ?_
        have hj' := (mem_erase.mp hj).1
        have hji : e n j ≠ i := fun e' => hi (mem_image.mpr ⟨j,mem_univ _,e'⟩)
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ((he n).ne hj') hji, eq j hj']
      dsimp only [tag]
      rw [r,Function.comp_apply,Equiv.swap_apply_left,← mul_prod_erase _ _ (mem_univ k),gk,fk]
      unfold t
      ring
  change |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, L i - _ * ∑ i, R i| ≤ _
  rw [← mul_sub,← sum_sub_distrib, abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (ι n) : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_subset (subset_univ A) (fun i _ hi => sub_eq_zero.mpr (off i hi))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (2:ℝ)) fun i _ => ?_).trans ?_)
  · have l : |L i| ≤ 1 := oneInt fun ω => by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (tb bf n ω)).trans (bg k _)
    have r : |R i| ≤ 1 := oneInt fun ω => by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (tb bg n ω)).trans (bf k _)
    exact (abs_sub _ _).trans (by linarith)
  · simp [A,Finset.card_image_of_injective _ (he n)]


include hy hn he hs bc bb hw in
private lemma gated_limit (q : Fin m → C)
    (ht : Tendsto (fun n => ∫ ω, ∏ j, b (q j) (Y n ω (e n j)) ∂P n) atTop
      (𝓝 (∏ j, ∫ x, b (q j) x ∂μ)))
    (v : Fin m → E → ℝ) (vc : ∀ j, Continuous (v j)) (vb : ∀ j x, |v j x| ≤ 1) :
    Tendsto (fun n => ∫ ω, ∏ j, b (q j) (Y n ω (e n j)) * v j (Y n ω (e n j)) ∂P n)
      atTop (𝓝 (∏ j, ∫ x, b (q j) x * v j x ∂μ)) := by
  let f := fun (A : Finset (Fin m)) (j : Fin m) (x : E) => b (q j) x * (if j ∈ A then v j x else 1)
  have fc (A j) : Continuous (f A j) := by
    unfold f; split_ifs <;> exact (bc _).mul (by first | exact vc j | exact continuous_const)
  have fb (A j x) : |f A j x| ≤ 1 := by
    unfold f
    rw [abs_mul,abs_of_nonneg (bb _ _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (bb _ _).2).trans ?_
    split_ifs
    · exact vb j x
    · simp
  let T := fun A n => ∫ ω, tag e Y (f A) n ω ∂P n
  let M := fun A j => ∫ x, f A j x ∂μ
  have lim : ∀ A, Tendsto (T A) atTop (𝓝 (∏ j, M A j)) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa [T,M,tag,f] using ht
    | @insert k A hk ih =>
      let B := insert k A
      change Tendsto (T B) _ (𝓝 (∏ j, M B j))
      have ek : f A k = b (q k) := by ext; simp [f,hk]
      have rk : f B k = fun x => b (q k) x * v k x := by ext; simp [f,B]
      have other : ∀ j, j ≠ k → f B j = f A j := by
        intro j hj; ext; simp [B,f,hj]
      by_cases h0 : M A k = 0
      · have mb : M B k = 0 := by
          refine abs_nonpos_iff.mp ?_
          unfold M at *
          rw [← h0]
          refine abs_integral_le_integral_abs.trans (integral_mono
            (bddInt (fc B k).aestronglyMeasurable (fb B k)).abs
            (bddInt (fc A k).aestronglyMeasurable (fb A k)) ?_)
          intro x
          rw [ek,rk]; dsimp only; rw [abs_mul,abs_of_nonneg (bb _ _).1]
          exact mul_le_of_le_one_right (bb _ _).1 (vb _ _)
        rw [prod_eq_zero (mem_univ k) mb,tendsto_iff_norm_sub_tendsto_zero]
        simp only [sub_zero,Real.norm_eq_abs]
        have z : (∫ x, b (q k) x ∂μ) = 0 := by simpa [M,ek] using h0
        rw [prod_eq_zero (mem_univ k) z] at ht
        refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) ht
        have hbc (j : Fin m) (x : E) : |b (q j) x| ≤ 1 := by
          rw [abs_of_nonneg (bb _ _).1]; exact (bb _ _).2
        refine abs_integral_le_integral_abs.trans (integral_mono
          (bddInt (tm (e := e) hy (fc B) n).aestronglyMeasurable (tb (fb B) n)).abs
          (bddInt (tm (e := e) hy (fun j => bc (q j)) n).aestronglyMeasurable (tb hbc n)) ?_)
        intro ω
        simp only [tag,abs_prod]
        gcongr with j
        simp only [f,abs_mul,abs_of_nonneg (bb _ _).1]
        apply mul_le_of_le_one_right (bb _ _).1
        split_ifs
        · exact vb _ _
        · simp
      have l := avgTag_lim (e := e) hy (fc B) (fb B) (fc A k) (fb A k) (hw _ (fc A k) (fb A k))
      have r := avgTag_lim (e := e) hy (fc A) (fb A) (fc B k) (fb B k) (hw _ (fc B k) (fb B k))
      have s := avg_swap hn he hs (fc B) (fb B) (fb A) k (q k) (v k) (vc k) rk ek other
      have p := ((((s.add r).sub l).add (ih.mul_const (M B k))).div_const (M A k))
      have me : (∏ j, M A j) * M B k / M A k = ∏ j, M B j := by
        have hr : ∏ j ∈ univ.erase k, M A j = ∏ j ∈ univ.erase k, M B j :=
          prod_congr rfl fun j hj => by unfold M; rw [other j (mem_erase.mp hj).1]
        rw [← mul_prod_erase _ _ (mem_univ k),← mul_prod_erase _ (M B) (mem_univ k),hr]
        field_simp
      rw [zero_add,sub_zero,zero_add,me] at p
      refine p.congr fun n => ?_
      dsimp only [T,M]
      apply (div_eq_iff h0).mpr
      unfold M
      ring
  simpa [T,M,tag,f] using lim univ


variable [Fintype C] (bu : ∀ x, ∑ q, b q x = 1)
  (ht : ∀ q : Fin m → C, Tendsto (fun n => ∫ ω, ∏ j, b (q j) (Y n ω (e n j)) ∂P n) atTop
      (𝓝 (∏ j, ∫ x, b (q j) x ∂μ)))
include hy hn he hs bc bb hw bu ht

private lemma all_tags
    (v : Fin m → E → ℝ) (vc : ∀ j, Continuous (v j)) (vb : ∀ j x, |v j x| ≤ 1) :
    Tendsto (fun n => ∫ ω, ∏ j, v j (Y n ω (e n j)) ∂P n)
      atTop (𝓝 (∏ j, ∫ x, v j x ∂μ)) := by
  classical
  let f := fun (q : Fin m → C) j x => b (q j) x * v j x
  have fc (q j) : Continuous (f q j) := (bc _).mul (vc _)
  have fb (q j x) : |f q j x| ≤ 1 := by
    unfold f
    rw [abs_mul,abs_of_nonneg (bb _ _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bb _ _).2).trans (vb _ _)
  have eq (y : Fin m → E) : ∏ j, v j (y j) = ∑ q : Fin m → C, ∏ j, f q j (y j) := by
    rw [← Fintype.prod_sum (fun j q => b q (y j) * v j (y j))]
    simp_rw [← Finset.sum_mul, bu, one_mul]
  have rhs : ∏ j, ∫ x, v j x ∂μ = ∑ q : Fin m → C, ∏ j, ∫ x, f q j x ∂μ := by
    rw [← Fintype.prod_sum (fun j q => ∫ x, b q x * v j x ∂μ)]
    refine prod_congr rfl fun j _ => ?_
    rw [← integral_finsetSum _ (fun q _ => bddInt (fc (fun _ => q) j).aestronglyMeasurable
      (fb (fun _ => q) j))]
    simp only [f]
    simp_rw [← Finset.sum_mul, bu, one_mul]
  rw [rhs]
  refine (tendsto_finsetSum univ (fun q _ => gated_limit hy hn he hs bc bb hw q (ht q) v vc vb)).congr ?_
  intro n
  change (∑ q : Fin m → C, ∫ ω, tag e Y (f q) n ω ∂P n) = _
  rw [← integral_finsetSum _ (fun q _ => bddInt (ρ := P n) (tm (e := e) hy (fc q) n).aestronglyMeasurable
    (tb (fb q) n))]
  exact integral_congr_ae (ae_of_all _ fun ω => (eq fun j => Y n ω (e n j)).symm)

open Complex WithLp
/-- Fixed tagged rows need only within-pattern symmetry and convergence of the
tagged patterns. There is no lower bound on positive pattern masses. -/
theorem tagged_weak :
    Tendsto (fun n => tupPM (P n) (fun ω j => Y n ω (e n j))) atTop (𝓝 (piPM μ m)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [tupPM, piPM, ProbabilityMeasure.coe_mk]
  rw [charFun_piLaw]
  simp_rw [charFun_tupLaw _ (measurable_pi_iff.2 fun j => hy _ (e _ j))]
  let f := fun j => fexp (t j)
  have hf : ∀ j, Measurable (f j) := fun j => (continuous_fexp _).measurable
  have hM : ∀ j x, ‖f j x‖ ≤ 1 := fun j x => (norm_fexp _ _).le
  have hφc : ∀ A j, Continuous (phiA A f j) := fun A j => by
    by_cases h : j ∈ A
    · rw [phiA_mem h]; exact Complex.continuous_im.comp (continuous_fexp _)
    · rw [phiA_nmem h]; exact Complex.continuous_re.comp (continuous_fexp _)
  have hφM : ∀ A j x, |phiA A f j x| ≤ 1 := fun A j x => by
    by_cases h : j ∈ A
    · rw [phiA_mem h]; exact (abs_im_le_norm _).trans (hM j x)
    · rw [phiA_nmem h]; exact (abs_re_le_norm _).trans (hM j x)
  have hT := fun A => all_tags hy hn he hs bc bb hw bu ht (phiA A f) (hφc A) (hφM A)
  have hTi : ∀ n A, Integrable (fun ω => ∏ j, phiA A f j (Y n ω (e n j))) (P n) := fun n A =>
    bddInt (tm (e := e) hy (hφc A) n).aestronglyMeasurable (tb (hφM A) n)

  have hlhs : ∀ n, ∫ ω, ∏ j, f j (Y n ω (e n j)) ∂(P n) =
      ∑ A ∈ (univ : Finset (Fin m)).powerset, I ^ A.card *
        ((∫ ω, ∏ j, phiA A f j (Y n ω (e n j)) ∂(P n) : ℝ) : ℂ) := fun n => by
    have hpt : ∀ ω, ∏ j, f j (Y n ω (e n j)) = ∑ A ∈ (univ : Finset (Fin m)).powerset,
        I ^ A.card * ((∏ j, phiA A f j (Y n ω (e n j)) : ℝ) : ℂ) := fun ω => prod_phiA f (fun j => Y n ω (e n j))
    have hi : ∀ A ∈ (univ : Finset (Fin m)).powerset, Integrable (fun ω => I ^ A.card *
        ((∏ j, phiA A f j (Y n ω (e n j)) : ℝ) : ℂ)) (P n) := fun A _ =>
      ((hTi n A).ofReal (𝕜 := ℂ)).const_mul _
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ hi]
    refine sum_congr rfl fun A _ => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  have hfi : ∀ j, Integrable (f j) μ := fun j =>
    (integrable_const (1:ℝ)).mono' (hf j).aestronglyMeasurable (ae_of_all _ fun x => hM j x)
  have hrhs : ∏ j, ∫ x, f j x ∂μ = ∑ A ∈ (univ : Finset (Fin m)).powerset, I ^ A.card *
      ((∏ j, ∫ x, phiA A f j x ∂μ : ℝ) : ℂ) := by
    rw [prod_reIm]
    refine sum_congr rfl fun A _ => ?_
    congr 2
    refine Complex.ofReal_injective ?_
    congr 1
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j ∈ A
    · rw [phiA_mem h, ite_eq_left h]; exact (integral_im (hfi j)).symm
    · rw [phiA_nmem h, ite_eq_right h]; exact (integral_re (hfi j)).symm
  rw [hrhs]
  refine Tendsto.congr (fun n => (hlhs n).symm) ?_
  exact tendsto_finsetSum _ fun A _ => ((Complex.continuous_ofReal.tendsto _).comp (hT A)).const_mul _
end GaussianComparison.W2
