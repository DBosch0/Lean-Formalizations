import GaussianComparison.Attention.ShortcutResidual
import GaussianComparison.Attention.ShortcutLeakEnergy
import GaussianComparison.Attention.ShortcutExposureCoords

/-! Paper VII, Theorem 6.2. Nondegeneracy of a fresh score conditional on the past. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

abbrev FieldPair := ℝ × ℝ

def normalizedScore (r : ℝ) (q h : FieldPair) : FieldPair :=
  let a := planeSlope r h.1 h.2 q
  let b := planeSlope r h.2 h.1 q.swap
  (a*(2*h.1-h.2)-b*h.2,b*(2*h.2-h.1)-a*h.1)

theorem normalizedScore_cont (r : ℝ) (q : FieldPair) : Continuous (normalizedScore r q) := by
  unfold normalizedScore planeSlope score residual
  fun_prop

theorem one_teacher_positive (q : FieldPair) :
    0 < teacherField q ∨ 0 < teacherField q.swap := by
  have aux (z : FieldPair) (h : 0 ≤ teacherLogit z) : 0 < teacherField z := by
    have he := sigmoid_le h
    rw [sigmoid_zero] at he
    unfold teacherField deviationAt
    linarith
  by_cases h : 0 ≤ teacherLogit q
  · exact Or.inl (aux _ h)
  right
  apply aux
  simp only [teacherLogit,Prod.fst_swap,Prod.snd_swap] at *
  nlinarith [sq_nonneg (q.1-q.2)]

theorem normalizedScore_varies (r : ℝ) (q v : FieldPair) :
    ∃ h, normalizedScore r q h ≠ v := by
  by_cases hv : v = 0
  · subst v
    have aux (z : FieldPair) (hz : 0 < teacherField z) :
        ∃ δ : ℝ, 0 < δ ∧ planeSlope r δ 0 z ≠ 0 := by
      have hc : Continuous (fun δ : ℝ => planeSlope r δ 0 z) := by
        unfold planeSlope score residual
        fun_prop
      have hn : planeSlope r 0 0 z ≠ 0 := by
        norm_num [planeSlope,score,residual,sigmoid_zero]
        linarith
      have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
      exact (hs.and ((hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
        (eventually_ne_nhds hn))).exists
    rcases one_teacher_positive q with h|h
    · obtain ⟨d,hd,hs⟩ := aux _ h
      refine ⟨(d,0),fun he => ?_⟩
      have hi := congrArg Prod.fst he
      simp only [normalizedScore,mul_zero,sub_zero,Prod.fst_zero] at hi
      exact mul_ne_zero hs (by positivity) hi
    · obtain ⟨d,hd,hs⟩ := aux _ h
      refine ⟨(0,d),fun he => ?_⟩
      have hi := congrArg Prod.snd he
      simp only [normalizedScore,mul_zero,sub_zero,Prod.snd_zero] at hi
      exact mul_ne_zero hs (by positivity) hi
  exact ⟨(0,0),by simp only [normalizedScore,mul_zero,sub_zero]; exact Ne.symm hv⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem fresh_score_ne {ν : Measure FieldPair} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    (r : ℝ) {c : ℝ} (hc : c ≠ 0) (q base old : Ω → FieldPair) :
    ¬ (fun z : Ω × FieldPair => normalizedScore r (q z.1) (base z.1 + c • z.2))
      =ᵐ[μ.prod ν] (fun z => old z.1) := by
  intro he
  obtain ⟨w,hw⟩ := (Measure.ae_ae_of_ae_prod he).exists
  have hcont : Continuous (fun x : FieldPair => normalizedScore r (q w) (base w + c • x)) :=
    (normalizedScore_cont _ _).comp (by fun_prop)
  have eq : (fun x : FieldPair => normalizedScore r (q w) (base w + c • x)) =
      (fun _ => old w) := (hcont.ae_eq_iff_eq (μ := ν) continuous_const).mp hw
  obtain ⟨x,hx⟩ := normalizedScore_varies r (q w) (old w)
  apply hx
  simpa [smul_smul,hc] using congrFun eq (c⁻¹ • (x - base w))


theorem normalizedScore_zero (q h : FieldPair) :
    normalizedScore 0 q h = -blockMul q h := by
  ext <;> simp [normalizedScore,planeSlope,score,residual,sigmoid_zero,blockMul] <;> ring

def starDot (μ : Measure Ω) (x y : Ω → FieldPair) := ∫ w, pairDot (x w) (y w) ∂μ

def starLength (μ : Measure Ω) (x : Ω → FieldPair) := √(starDot μ x x)

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
  {x y : Ω → FieldPair}

def PairMom (μ : Measure Ω) (x : Ω → FieldPair) :=
  Moments μ (fun w => (x w).1) ∧ Moments μ (fun w => (x w).2)

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem PairMom.plus (hx : PairMom μ x) (hy : PairMom μ y) : PairMom μ (x+y) :=
  ⟨hx.1.plus hy.1,hx.2.plus hy.2⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem PairMom.minus (hx : PairMom μ x) (hy : PairMom μ y) : PairMom μ (x-y) :=
  ⟨hx.1.minus hy.1,hx.2.minus hy.2⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] in
theorem PairMom.scale (hx : PairMom μ x) (c : ℝ) : PairMom μ (c • x) :=
  ⟨(constantMom _ c).times hx.1,(constantMom _ c).times hx.2⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] in
theorem PairMom.dot (hx : PairMom μ x) (hy : PairMom μ y) :
    Integrable (fun w => pairDot (x w) (y w)) μ :=
  ((((hx.1.times hy.1).plus (hx.2.times hy.2))).lp 1 (by simp)).integrable le_rfl

omit [SecondCountableTopology Ω] in
theorem PairMom.score (hx : PairMom μ x) (r : ℝ) {q : Ω → FieldPair} (hq : Continuous q) :
    PairMom μ (fun w => normalizedScore r (q w) (x w)) := by
  have aux {f g : Ω → ℝ} (hf : Moments μ f) (hg : Moments μ g)
      {z : Ω → FieldPair} (hz : Continuous z) :
      Moments μ (fun w => planeSlope r (f w) (g w) (z w)) := by
    have hc : Continuous (fun w => planeSlope r (f w) (g w) (z w)) := by
      have ha := hf.cont
      have hb := hg.cont
      unfold planeSlope GaussianComparison.Attention.Shortcut.score residual teacherField teacherLogit deviationAt
      fun_prop
    refine ⟨hc,fun _ _ => (memLp_const (1/2:ℝ)).mono' hc.aestronglyMeasurable ?_⟩
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs]
    exact (score_delta (deviation_bound _) zero_le_one (by norm_num) _ 0).1
  have a := aux hx.1 hx.2 hq
  have b := aux hx.2 hx.1 (z := fun w => (q w).swap) (by fun_prop)
  exact ⟨(a.times (((constantMom _ 2).times hx.1).minus hx.2)).minus (b.times hx.2),
    (b.times (((constantMom _ 2).times hx.2).minus hx.1)).minus (a.times hx.1)⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] in
theorem starLength_pos (hx : PairMom μ x) (hy : PairMom μ y) (hne : ¬ x =ᵐ[μ] y) :
    0 < starLength μ (x-y) := by
  have hn (w : Ω) : 0 ≤ pairDot ((x-y) w) ((x-y) w) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  apply sqrt_pos.mpr
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro he
  have h := (integral_eq_zero_iff_of_nonneg hn ((hx.minus hy).dot (hx.minus hy))).mp he.symm
  apply hne
  filter_upwards [h] with w hw
  change pairDot (x w - y w) (x w - y w) = 0 at hw
  simp only [pairDot,Prod.fst_sub,Prod.snd_sub] at hw
  ext <;> nlinarith [sq_nonneg ((x w).1-(y w).1),sq_nonneg ((x w).2-(y w).2)]


omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem PairMom.lift (hx : PairMom μ x) :
    PairMom (μ.prod (pairLaw (1/4))) (fun z => x z.1) :=
  ⟨⟨hx.1.cont.comp continuous_fst,fun p hp =>
    (hx.1.lp p hp).comp_measurePreserving measurePreserving_fst⟩,
   ⟨hx.2.cont.comp continuous_fst,fun p hp =>
    (hx.2.lp p hp).comp_measurePreserving measurePreserving_fst⟩⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] in
theorem fresh_mom (μ : Measure Ω) [IsProbabilityMeasure μ] :
    PairMom (μ.prod (pairLaw (1/4))) Prod.snd := by
  have h := IsGaussian.memLp_id teacherLaw
  exact ⟨⟨by fun_prop,fun p hp => ((h p hp).comp_measurePreserving
      measurePreserving_fst).comp_measurePreserving measurePreserving_snd⟩,
    ⟨by fun_prop,fun p hp => ((h p hp).comp_measurePreserving
      measurePreserving_snd).comp_measurePreserving measurePreserving_snd⟩⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] in
theorem pairMom_sum {j : ℕ} (Q : Fin j → Ω → FieldPair) (hQ : ∀ i, PairMom μ (Q i))
    (a : Fin j → ℝ) : PairMom μ (∑ i, a i • Q i) := by
  suffices ∀ s : Finset (Fin j), PairMom μ (∑ i ∈ s, a i • Q i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨constantMom _ 0,constantMom _ 0⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hQ i).scale _).plus ih

def newScore (r c : ℝ) (q base : Ω → FieldPair) (z : Ω × FieldPair) :=
  normalizedScore r (q z.1) (base z.1 + c • z.2)

omit [SecondCountableTopology Ω] in
theorem newScore_mom (r c : ℝ) {q base : Ω → FieldPair}
    (hq : Continuous q) (hb : PairMom μ base) :
    PairMom (μ.prod (pairLaw (1/4))) (newScore r c q base) :=
  (hb.lift.plus ((fresh_mom μ).scale c)).score r (hq.comp continuous_fst)

omit [SecondCountableTopology Ω] in
theorem innovation_positive (r : ℝ) {c : ℝ} (hc : c ≠ 0) {q base : Ω → FieldPair}
    (hq : Continuous q) (hb : PairMom μ base) {j : ℕ} (Q : Fin j → Ω → FieldPair)
    (hQ : ∀ i, PairMom μ (Q i)) (a : Fin j → ℝ) :
    0 < starLength (μ.prod (pairLaw (1/4)))
      (newScore r c q base - fun z => (∑ i, a i • Q i) z.1) := by
  have : (gaussianReal 0 (1/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).isOpenPosMeasure
  exact starLength_pos (newScore_mom r c hq hb) (pairMom_sum Q hQ a).lift
    (fresh_score_ne r hc q base _)

end
end GaussianComparison.Attention.Shortcut
