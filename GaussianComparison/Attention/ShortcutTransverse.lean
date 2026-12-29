import GaussianComparison.Attention.ShortcutContraction

/-! Paper VII, Proposition 5.2. Exact scalar reduction of transverse multipliers. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace
noncomputable section

abbrev axisLaw2 := pairLaw (1/4)
abbrev Fields := ℝ × ℝ
def axisShift (d : ℝ) (z : Fields) : Fields := (d+z.1,-d+z.2)
def quadW (q : ℝ) (p y : Fields) :=
  q*((2*p.1-p.2)*y.1-p.1*y.2)^2
def quadZ (y : Fields) := 2*y.1*(y.1-y.2)
def meanW (q d : ℝ) (p : Fields) :=
  q*((2*p.1-p.2)^2+p.1^2)/4 + q*d^2*(3*p.1-p.2)^2
def meanZ (d : ℝ) := 1/2+4*d^2

def testRow (q t : ℝ) (p y : Fields) :=
  logisticSlope t (q*teacherLogit p)*quadW q p y +
  logisticFactor t (q*teacherLogit p)*quadZ y

def avgTest (q t d : ℝ) (p : Fields) :=
  logisticSlope t (q*teacherLogit p)*meanW q d p +
  logisticFactor t (q*teacherLogit p)*meanZ d

private theorem coord_mom (d : ℝ) :
    Moments axisLaw2 (fun z => (axisShift d z).1) ∧
    Moments axisLaw2 (fun z => (axisShift d z).2) := by
  have hx : Moments axisLaw2 (fun z => z.1) :=
    ⟨continuous_fst,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_fst⟩
  have hy : Moments axisLaw2 (fun z => z.2) :=
    ⟨continuous_snd,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_snd⟩
  exact ⟨(constantMom _ d).plus hx,(constantMom _ (-d)).plus hy⟩

theorem quad_int (q d : ℝ) (p : Fields) :
    Integrable (fun z => quadW q p (axisShift d z)) axisLaw2 ∧
    Integrable (fun z => quadZ (axisShift d z)) axisLaw2 := by
  obtain ⟨hx,hy⟩ := coord_mom d
  have hw := (constantMom _ q).times ((((constantMom _ (2*p.1-p.2)).times hx).minus
    ((constantMom _ p.1).times hy)).powers 2)
  have hz := ((constantMom _ 2).times hx).times (hx.minus hy)
  exact ⟨(hw.lp 1 (by simp)).integrable le_rfl,(hz.lp 1 (by simp)).integrable le_rfl⟩

theorem quadZ_mean (d : ℝ) : (∫ z, quadZ (axisShift d z) ∂axisLaw2) = meanZ d := by
  have he (z : Fields) : quadZ (axisShift d z) = 2*teacherLogit (d+z.1,-d+z.2) := by
    unfold quadZ axisShift teacherLogit
    simp only
    ring
  simp_rw [he]
  unfold axisLaw2 meanZ
  rw [integral_const_mul,shifted_logit]
  norm_num
  ring

private theorem linear_square (a b c : ℝ) :
    (∫ z, (a*z.1 + b*z.2 + c)^2 ∂axisLaw2) = (a^2+b^2)/4 + c^2 := by
  have hi : Integrable (fun x : ℝ => x) teacherLaw := by simpa only [pow_one] using gaussian_powers 0 (1/4) 1
  have hj : Integrable (fun x : ℝ => x^2) teacherLaw := gaussian_powers 0 (1/4) 2
  have h1 := (hj.comp_fst teacherLaw).const_mul (a^2)
  have h2 := (hj.comp_snd teacherLaw).const_mul (b^2)
  have h3 := (hi.mul_prod hi).const_mul (2*a*b)
  have h4 := (hi.comp_fst teacherLaw).const_mul (2*a*c)
  have h5 := (hi.comp_snd teacherLaw).const_mul (2*b*c)
  have h6 := integrable_const (μ := axisLaw2) (c^2)
  have he (z : Fields) : (a*z.1+b*z.2+c)^2 = a^2*z.1^2 + b^2*z.2^2 + (2*a*b)*(z.1*z.2) +
      (2*a*c)*z.1 + (2*b*c)*z.2 + c^2 := by ring
  simp_rw [he]
  erw [integral_add ((((h1.add h2).add h3).add h4).add h5) h6,
    integral_add (((h1.add h2).add h3).add h4) h5,integral_add ((h1.add h2).add h3) h4,
    integral_add (h1.add h2) h3,integral_add h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun x : ℝ => x^2),
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),integral_fun_fst (fun x : ℝ => x),
    integral_fun_snd (fun x : ℝ => x),integral_const]
  simp only [teacherLaw,probReal_univ,one_smul,(gaussian_moments 0 (1/4)).1,integral_id_gaussianReal]
  norm_num
  ring

theorem quadW_mean (q d : ℝ) (p : Fields) :
    (∫ z, quadW q p (axisShift d z) ∂axisLaw2) = meanW q d p := by
  have he (z : Fields) : quadW q p (axisShift d z) =
      q*((2*p.1-p.2)*z.1+(-p.1)*z.2+d*(3*p.1-p.2))^2 := by
    simp only [quadW,axisShift]
    ring
  simp_rw [he]
  rw [integral_const_mul,linear_square]
  unfold meanW
  ring

theorem testRow_mean (q t d : ℝ) (p : Fields) :
    (∫ z, testRow q t p (axisShift d z) ∂axisLaw2) = avgTest q t d p := by
  obtain ⟨hw,hz⟩ := quad_int q d p
  unfold testRow avgTest
  rw [integral_add (hw.const_mul _) (hz.const_mul _),integral_const_mul,integral_const_mul,
    quadW_mean,quadZ_mean]

theorem trueTarget_int : Integrable trueTarget axisLaw2 ∧
    (∫ z, trueTarget z ∂axisLaw2) = 1/2+tau teacherLaw := by
  have hi : Integrable teacherField axisLaw2 := field_integrable teacherLaw
  refine ⟨(integrable_const _).add hi,?_⟩
  unfold trueTarget
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  rfl


def targetXX := ∫ z, trueTarget z * z.1^2 ∂axisLaw2
def targetYY := ∫ z, trueTarget z * z.2^2 ∂axisLaw2
def targetXY := ∫ z, trueTarget z * (z.1*z.2) ∂axisLaw2
def targetW (q : ℝ) (p : Fields) :=
  q*((2*p.1-p.2)^2*targetXX + p.1^2*targetYY - 2*(2*p.1-p.2)*p.1*targetXY)
def targetZ := 2*(targetXX-targetXY)

theorem target_moments_int :
    Integrable (fun z => trueTarget z*z.1^2) axisLaw2 ∧
    Integrable (fun z => trueTarget z*z.2^2) axisLaw2 ∧
    Integrable (fun z => trueTarget z*(z.1*z.2)) axisLaw2 := by
  have ht : Moments axisLaw2 trueTarget := by
    have hc : Continuous trueTarget := by
      unfold trueTarget teacherField teacherLogit deviationAt
      fun_prop
    refine ⟨hc,fun p _ => (memLp_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)⟩
    rw [Real.norm_eq_abs,abs_le]
    unfold trueTarget teacherField
    obtain ⟨a,b⟩ := abs_le.mp (deviation_bound (teacherLogit z))
    constructor <;> linarith
  have hx : Moments axisLaw2 (fun z => z.1) :=
    ⟨continuous_fst,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_fst⟩
  have hy : Moments axisLaw2 (fun z => z.2) :=
    ⟨continuous_snd,fun p hp =>
      (IsGaussian.memLp_id teacherLaw p hp).comp_measurePreserving measurePreserving_snd⟩
  exact ⟨((ht.times (hx.powers 2)).lp 1 (by simp)).integrable le_rfl,
    ((ht.times (hy.powers 2)).lp 1 (by simp)).integrable le_rfl,
    ((ht.times (hx.times hy)).lp 1 (by simp)).integrable le_rfl⟩

theorem targetW_mean (q : ℝ) (p : Fields) :
    Integrable (fun z => trueTarget z * quadW q p z) axisLaw2 ∧
    (∫ z, trueTarget z * quadW q p z ∂axisLaw2) = targetW q p := by
  obtain ⟨hx,hy,hc⟩ := target_moments_int
  have h1 := hx.const_mul ((2*p.1-p.2)^2)
  have h2 := hy.const_mul (p.1^2)
  have h3 := hc.const_mul (2*(2*p.1-p.2)*p.1)
  have he (z : Fields) : trueTarget z * quadW q p z =
      q*((2*p.1-p.2)^2*(trueTarget z*z.1^2) + p.1^2*(trueTarget z*z.2^2) -
         2*(2*p.1-p.2)*p.1*(trueTarget z*(z.1*z.2))) := by
    unfold quadW
    ring
  simp_rw [he]
  refine ⟨((h1.add h2).sub h3).const_mul _,?_⟩
  erw [integral_const_mul,integral_sub (h1.add h2) h3,integral_add h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul]
  rfl

theorem targetZ_mean :
    Integrable (fun z => trueTarget z * quadZ z) axisLaw2 ∧
    (∫ z, trueTarget z * quadZ z ∂axisLaw2) = targetZ := by
  obtain ⟨hx,_,hc⟩ := target_moments_int
  have he (z : Fields) : trueTarget z * quadZ z =
      2*((trueTarget z*z.1^2) - trueTarget z*(z.1*z.2)) := by
    unfold quadZ
    ring
  simp_rw [he]
  refine ⟨(hx.sub hc).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hx hc]
  rfl

def targetCorrection (l w z : ℝ) :=
  let d := sigmoid l*(1-sigmoid l)
  d*(1-2*sigmoid l)*w + d*z

def teacherTest (q : ℝ) (p : Fields) :=
  avgTest q 0 0 p - targetCorrection (q*teacherLogit p) (targetW q p) targetZ

theorem testRow_split (q t : ℝ) (p y : Fields) :
    testRow q t p y = testRow q 0 p y -
      targetCorrection (q*teacherLogit p) (t*quadW q p y) (t*quadZ y) := by
  simp only [testRow,targetCorrection,logisticSlope,logisticFactor]
  ring

theorem teacherTest_mean (q : ℝ) (p : Fields) :
    (∫ z, testRow q (trueTarget z) p z ∂axisLaw2) = teacherTest q p := by
  obtain ⟨hw,hz⟩ := quad_int q 0 p
  have he : axisShift 0 = id := by ext z <;> simp [axisShift]
  simp only [he,id_eq] at hw hz
  have hi : Integrable (testRow q 0 p) axisLaw2 := (hw.const_mul _).add (hz.const_mul _)
  have h0 := testRow_mean q 0 0 p
  simp only [he,id_eq] at h0
  obtain ⟨ha,ha'⟩ := targetW_mean q p
  obtain ⟨hb,hb'⟩ := targetZ_mean
  simp_rw [fun z => testRow_split q (trueTarget z) p z]
  unfold teacherTest targetCorrection
  erw [integral_sub hi ((ha.const_mul _).add (hb.const_mul _)),h0,
    integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul,ha',hb']

theorem avgTest_mean (q : ℝ) (p : Fields) :
    (∫ z, avgTest q (trueTarget z) 0 p ∂axisLaw2) = avgTest q (meanTarget p) 0 p := by
  let C := targetCorrection (q*teacherLogit p) (meanW q 0 p) (meanZ 0)
  have he (t : ℝ) : avgTest q t 0 p = avgTest q 0 0 p - C*t := by
    simp only [avgTest,C,targetCorrection,logisticSlope,logisticFactor]
    ring
  rw [he (meanTarget p)]
  simp_rw [fun z => he (trueTarget z)]
  rw [integral_sub (integrable_const _) (trueTarget_int.1.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,trueTarget_int.2]
  rfl


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem transverse_fields (g v w a : E) (r : ℝ) (p : E × E) :
    transverseIntegrand g v (r • w) a p =
      testRow (r^2) (trueTarget (readPair v p))
        (axisShift ⟪g,w⟫_ℝ (readPair w p)) (axisShift ⟪g,a⟫_ℝ (readPair a p)) := by
  let x := axisShift ⟪g,w⟫_ℝ (readPair w p)
  let y := axisShift ⟪g,a⟫_ℝ (readPair a p)
  have hf (c : E) : ⟪shiftedToken g p,c⟫_ℝ = (axisShift ⟪g,c⟫_ℝ (readPair c p)).1 ∧
      ⟪shiftedDiff g p,c⟫_ℝ = (axisShift ⟪g,c⟫_ℝ (readPair c p)).1 -
        (axisShift ⟪g,c⟫_ℝ (readPair c p)).2 := by
    simp only [shiftedToken,shiftedDiff,readPair,axisShift,field,innerSL_apply_apply,
      inner_add_left,inner_sub_left,real_inner_smul_left,inner_neg_left,Prod.fst_swap]
    rw [real_inner_comm c p.1,real_inner_comm c p.2]
    constructor <;> ring
  have hl : logit (shiftedToken g p) (shiftedDiff g p) (r • w) = r^2*teacherLogit x := by
    rw [input_logit,scaled_input]
    rfl
  have hW : (⟪shiftedToken g p,r • w⟫_ℝ * ⟪shiftedDiff g p,a⟫_ℝ +
        ⟪shiftedDiff g p,r • w⟫_ℝ * ⟪shiftedToken g p,a⟫_ℝ)^2 = quadW (r^2) x y := by
    rw [inner_smul_right,inner_smul_right,(hf w).1,(hf a).1,(hf w).2,(hf a).2]
    unfold quadW x y
    ring
  have hz : 2*⟪shiftedToken g p,a⟫_ℝ *⟪shiftedDiff g p,a⟫_ℝ = quadZ y := by
    rw [(hf a).1,(hf a).2]; rfl
  unfold transverseIntegrand
  simp only [hl,hW,hz]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v a : E}

private theorem reduce_fields {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E × E → Ω} (hf : MeasurePreserving f (tokenLaw E) μ)
    (u v w a : E) (ha : ‖a‖ = 1) (ρ : ℝ) (b : Bool)
    (F : Ω → ℝ) (hm : AEStronglyMeasurable F μ)
    (he : ∀ p, F (f p) = transverseIntegrand (positionGate u b) v w a p) :
    Integrable F μ ∧ ⟪a,jacobian u v ρ b w a⟫_ℝ =
      1-2*ρ-2*(∫ z, F z ∂μ) := by
  obtain ⟨hi,h⟩ := transverse_integral u v w a ha ρ b
  refine ⟨(hf.integrable_comp hm).mp ?_,?_⟩
  · simp only [Function.comp_def,he]
    exact hi
  · rw [← transferReal hf hm]
    simp_rw [he]
    exact h

def semanticTest (q d : ℝ) (z : Fields) := avgTest q (trueTarget z) d z
def positionTest (q : ℝ) (z : Fields) := teacherTest q (axisShift 1 z)
def residualTest (q : ℝ) (z : Fields) :=
  avgTest q (meanTarget z) 0 (axisShift 1 z)
def multiplier (ρ : ℝ) (F : Fields → ℝ) := 1-2*ρ-2*(∫ z, F z ∂axisLaw2)

private theorem test_cont {X : Type*} [TopologicalSpace X] {t : X → ℝ} {p y : X → Fields}
    (q : ℝ) (ht : Continuous t) (hp : Continuous p) (hy : Continuous y) :
    Continuous (fun x => testRow q (t x) (p x) (y x)) := by
  unfold testRow logisticSlope logisticFactor quadW quadZ teacherLogit
  fun_prop

private theorem targetContinuous : Continuous trueTarget := by
  unfold trueTarget teacherField deviationAt teacherLogit; fun_prop

private theorem shiftContinuous (d : ℝ) : Continuous (axisShift d) := by
  unfold axisShift; fun_prop

private theorem integrate_out {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : X × Fields → ℝ} {G : X → ℝ}
    (hi : Integrable F (μ.prod axisLaw2)) (he : ∀ z, (∫ w, F (z,w) ∂axisLaw2) = G z) :
    Integrable G μ ∧ (∫ z, F z ∂μ.prod axisLaw2) = ∫ z, G z ∂μ := by
  have h := hi.integral_prod_left
  rw [integral_prod F hi]
  simp_rw [he] at h ⊢
  exact ⟨h,trivial⟩

private theorem integrate_test {F : Quad → ℝ} {G : Fields → ℝ} {ρ A : ℝ}
    (hi : Integrable F fourLaw) (ht : A = 1-2*ρ-2*(∫ z, F z ∂fourLaw))
    (hj : ∀ z, (∫ w, F (z,w) ∂axisLaw2) = G z) :
    Integrable G axisLaw2 ∧ A = multiplier ρ G := by
  obtain ⟨hk,he⟩ := integrate_out hi hj
  rw [he] at ht
  exact ⟨hk,ht⟩

theorem semantic_multiplier (u : E) (h : Axes v a) (ρ r : ℝ) (b : Bool)
    (hg : ⟪positionGate u b,v⟫_ℝ = 0) :
    Integrable (semanticTest (r^2) ⟪positionGate u b,a⟫_ℝ) axisLaw2 ∧
    ⟪a,jacobian u v ρ b (r • v) a⟫_ℝ =
      multiplier ρ (semanticTest (r^2) ⟪positionGate u b,a⟫_ℝ) := by
  let d := ⟪positionGate u b,a⟫_ℝ
  let F := fun z : Quad => testRow (r^2) (trueTarget z.1) z.1 (axisShift d z.2)
  have hm : Continuous F := test_cont (r^2) (targetContinuous.comp continuous_fst) continuous_fst ((shiftContinuous d).comp continuous_snd)
  have he (p : E × E) : F (twoFields v a p) =
      transverseIntegrand (positionGate u b) v (r • v) a p := by
    rw [transverse_fields,hg,show axisShift 0 = id by ext z <;> simp [axisShift]]
    rfl
  obtain ⟨hi,ht⟩ := reduce_fields (twoFields_law h) u v _ _ h.unitV ρ b F
    hm.aestronglyMeasurable he
  have hj (z : Fields) : (∫ w, F (z,w) ∂axisLaw2) = semanticTest (r^2) d z :=
    testRow_mean (r^2) (trueTarget z) d z
  exact integrate_test hi ht hj

theorem position_multiplier (h : Axes u v) (ρ r : ℝ) :
    Integrable (positionTest (r^2)) axisLaw2 ∧
    ⟪v,jacobian u v ρ true (r • u) v⟫_ℝ =
      multiplier ρ (positionTest (r^2)) := by
  let F := fun z : Quad => testRow (r^2) (trueTarget z.2) (axisShift 1 z.1) z.2
  have hm : Continuous F := test_cont (r^2) (targetContinuous.comp continuous_snd) ((shiftContinuous 1).comp continuous_fst) continuous_snd
  have he (p : E × E) : F (twoFields u v p) =
      transverseIntegrand (positionGate u true) v (r • u) v p := by
    rw [transverse_fields,show positionGate u true = u by rfl,real_inner_self_eq_norm_sq,
      h.unitU,one_pow,h.orth,show axisShift 0 = id by ext z <;> simp [axisShift]]
    rfl
  obtain ⟨hi,ht⟩ := reduce_fields (twoFields_law h) u v _ _ h.unitV ρ true F
    hm.aestronglyMeasurable he
  have hj (z : Fields) : (∫ w, F (z,w) ∂axisLaw2) = positionTest (r^2) z :=
    teacherTest_mean (r^2) (axisShift 1 z)
  exact integrate_test hi ht hj

theorem residual_multiplier (h : Axes u v) (ha : ‖a‖ = 1)
    (hu : ⟪u,a⟫_ℝ = 0) (hv : ⟪v,a⟫_ℝ = 0) (ρ r : ℝ) :
    Integrable (residualTest (r^2)) axisLaw2 ∧
    ⟪a,jacobian u v ρ true (r • u) a⟫_ℝ =
      multiplier ρ (residualTest (r^2)) := by
  let F := fun z : Quad × Fields => testRow (r^2) (trueTarget z.1.2) (axisShift 1 z.1.1)
    (axisShift 0 z.2)
  have hm : Continuous F := test_cont (r^2) (targetContinuous.comp (continuous_fst.snd)) ((shiftContinuous 1).comp continuous_fst.fst) ((shiftContinuous 0).comp continuous_snd)
  have he (p : E × E) : F (twoFields u v p,readPair a p) =
      transverseIntegrand (positionGate u true) v (r • u) a p := by
    rw [transverse_fields,show positionGate u true = u by rfl,real_inner_self_eq_norm_sq,
      h.unitU,one_pow,hu]
    rfl
  obtain ⟨hi,ht⟩ := reduce_fields (third_law h ha hu hv) u v _ _ ha ρ true F
    hm.aestronglyMeasurable he
  let G := fun z : Quad => avgTest (r^2) (trueTarget z.2) 0 (axisShift 1 z.1)
  have hj (z : Quad) : (∫ w, F (z,w) ∂axisLaw2) = G z :=
    testRow_mean (r^2) (trueTarget z.2) 0 (axisShift 1 z.1)
  obtain ⟨hk,heq⟩ := integrate_out hi hj
  rw [heq] at ht
  have hl (z : Fields) : (∫ w, G (z,w) ∂axisLaw2) = residualTest (r^2) z :=
    avgTest_mean (r^2) (axisShift 1 z)
  exact integrate_test hk ht hl


/-- The four enclosures from the scalar quadrature, evaluated only at roots. -/
structure TransverseNumerics : Prop where
  pos : ∀ ρ q : ℝ, 2*ρ ∈ Set.Icc (0.005:ℝ) 0.01 → q ∈ Set.Icc (0.077687:ℝ) 0.080550 →
    posGain q = 2*ρ →
    multiplier ρ (positionTest q) ∈ Set.Icc (0.99524:ℝ) 0.99910 ∧
    multiplier ρ (residualTest q) ∈ Set.Icc (0.97003:ℝ) 0.97395
  sem : ∀ ρ q : ℝ, 2*ρ ∈ Set.Icc (0.005:ℝ) 0.01 → q ∈ Set.Icc (0.575786:ℝ) 0.693856 →
    semGain q = 2*ρ →
    multiplier ρ (semanticTest q 1) ∈ Set.Icc (0.84897:ℝ) 0.88821 ∧
    multiplier ρ (semanticTest q 0) ∈ Set.Icc (0.97361:ℝ) 0.97614

def transverseSpectrum (J : E →L[ℝ] E) (u : E) (A B : ℝ) : Prop :=
  ∀ x : E, x ≠ 0 → ⟪u,x⟫_ℝ = 0 → ∀ c : ℝ, J x = c • x → c = A ∨ c = B

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem spectrum_of_split (h : Axes u v) {J : E →L[ℝ] E} {A B : ℝ}
    (ha : J v = A • v)
    (hb : ∀ w, ‖w‖ = 1 → ⟪u,w⟫_ℝ = 0 → ⟪v,w⟫_ℝ = 0 → J w = B • w) :
    transverseSpectrum J u A B := by
  intro x hx hu c he
  let w := x - ⟪v,x⟫_ℝ • v
  have wu : ⟪u,w⟫_ℝ = 0 := by simp [w,inner_sub_right,inner_smul_right,hu,h.orth]
  have wv : ⟪v,w⟫_ℝ = 0 := by simp [w,inner_sub_right,inner_smul_right,h.unitV]
  have hw : J w = B • w := by
    by_cases hz : w = 0
    · simp [hz]
    have hp := norm_ne_zero_iff.mpr hz
    have hh := hb (‖w‖⁻¹ • w) (by simp [norm_smul,hp])
      (by simp [inner_smul_right,wu]) (by simp [inner_smul_right,wv])
    rw [map_smul,smul_comm B] at hh
    exact smul_right_injective E (inv_ne_zero hp) hh
  by_cases h0 : ⟪v,x⟫_ℝ = 0
  · right
    rw [show w = x by simp [w,h0],he] at hw
    exact smul_left_injective ℝ hx hw
  left
  have eq := congrArg (fun y => ⟪v,y⟫_ℝ) hw
  change ⟪v,J (x-⟪v,x⟫_ℝ • v)⟫_ℝ = ⟪v,B • w⟫_ℝ at eq
  rw [map_sub,map_smul,he,ha,inner_sub_right,inner_smul_right,inner_smul_right,
    inner_smul_right,inner_smul_right,wv,real_inner_self_eq_norm_sq,h.unitV] at eq
  exact mul_right_cancel₀ h0 (by linarith : c * ⟪v,x⟫_ℝ = A * ⟪v,x⟫_ℝ)

variable {ρ M N S : ℝ}

theorem pos_spectrum (h : Axes u v) (ρ M : ℝ) :
    transverseSpectrum (jacobian u v ρ true (M • u)) u
      (multiplier ρ (positionTest (M^2))) (multiplier ρ (residualTest (M^2))) := by
  have hv : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  refine spectrum_of_split h ?_ ?_
  · rw [← (position_multiplier h ρ M).2]
    exact transverse_eigen h.unitV (.inr hv) (.inl rfl) h.unitV
      (by simp [inner_smul_right,hv]) ρ true
  · intro w hw wu wv
    have hu : ⟪w,u⟫_ℝ = 0 := by rw [real_inner_comm,wu]
    rw [← (residual_multiplier h hw wu wv ρ M).2]
    exact transverse_eigen hw (.inr hu) (.inr (by rw [real_inner_comm,wv])) h.unitV
      (by simp [inner_smul_right,hu]) ρ true

theorem sem_spectrum (h : Axes u v) (ρ S : ℝ) (b : Bool) :
    transverseSpectrum (jacobian u v ρ b (S • v)) v
      (multiplier ρ (semanticTest (S^2) (if b then 1 else 0)))
      (multiplier ρ (semanticTest (S^2) 0)) := by
  have hv : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  have h' : Axes v u := ⟨h.unitV,h.unitU,hv⟩
  have hg : ⟪positionGate u b,v⟫_ℝ = 0 := by cases b <;> simp [positionGate,h.orth]
  refine spectrum_of_split h' ?_ ?_
  · have he := (semantic_multiplier u h' ρ S b hg).2
    rw [show ⟪positionGate u b,u⟫_ℝ = (if b then 1 else 0) by
      cases b <;> simp [positionGate,h.unitU]] at he
    rw [← he]
    exact transverse_eigen h.unitU (.inl rfl) (.inr h.orth) h.unitV
      (by simp [inner_smul_right,h.orth]) ρ b
  · intro w hw wv wu
    have hwv : ⟪w,v⟫_ℝ = 0 := by rw [real_inner_comm,wv]
    have he := (semantic_multiplier u (show Axes v w from ⟨h.unitV,hw,wv⟩) ρ S b hg).2
    rw [show ⟪positionGate u b,w⟫_ℝ = 0 by cases b <;> simp [positionGate,wu]] at he
    rw [← he]
    exact transverse_eigen hw (.inr (by rw [real_inner_comm,wu])) (.inr hwv) h.unitV
      (by simp [inner_smul_right,hwv]) ρ b


def boundedTransverse (J : E →L[ℝ] E) (a : E) :=
  ∀ w : E, w ≠ 0 → ⟪a,w⟫_ℝ = 0 → ∀ c : ℝ, J w = c • w →
    c ∈ Set.Icc (0.84897:ℝ) 0.99910

structure SpectrumBounds (u v : E) (ρ M S : ℝ) : Prop where
  pos : boundedTransverse (jacobian u v ρ true (M • u)) u
  sem : ∀ b, boundedTransverse (jacobian u v ρ b (S • v)) v

theorem TransverseNumerics.bounds (hc : TransverseNumerics) (h : Axes u v)
    (hd : 2*ρ ∈ Set.Icc (0.005:ℝ) 0.01) (hs : LogisticAxes (2*ρ) M N S) :
    SpectrumBounds u v ρ M S := by
  obtain ⟨a,b⟩ := hc.pos ρ (M^2) hd (Set.Ioo_subset_Icc_self hs.pos.bracket) hs.pos.root
  obtain ⟨c,d⟩ := hc.sem ρ (S^2) hd (Set.Ioo_subset_Icc_self hs.sem.bracket) hs.sem.root
  constructor
  · intro w hw hu t he
    rcases pos_spectrum h ρ M w hw hu t he with e|e
    · rw [e]; exact ⟨by linarith [a.1],a.2⟩
    · rw [e]; exact ⟨by linarith [b.1],by linarith [b.2]⟩
  · intro g w hw hv t he
    have hd' : multiplier ρ (semanticTest (S^2) 0) ∈ Set.Icc (0.84897:ℝ) 0.99910 :=
      ⟨by linarith [d.1],by linarith [d.2]⟩
    rcases sem_spectrum h ρ S g w hw hv t he with e|e
    · rw [e]; split
      · exact ⟨c.1,by linarith [c.2]⟩
      · exact hd'
    · rwa [e]

private theorem checked_direction {w z : E} {b : Bool} (h : Axes u v)
    (ht : boundedTransverse (jacobian u v ρ b z) a) (hw : ‖w‖ = 1)
    (hu : u = w ∨ ⟪w,u⟫_ℝ = 0) (hv : v = w ∨ ⟪w,v⟫_ℝ = 0)
    (hz : ⟪w,z⟫_ℝ = 0) (ha : ⟪a,w⟫_ℝ = 0) :
    |⟪w,jacobian u v ρ b z w⟫_ℝ| ≤ 0.99910 := by
  have he := ht w (by intro e; simp [e] at hw) ha _
    (transverse_eigen hw hu hv h.unitV hz ρ b)
  exact abs_le.mpr ⟨by linarith [he.1],he.2⟩

theorem SpectrumBounds.transverse (ht : SpectrumBounds u v ρ M S) (h : Axes u v) :
    Transverse u v ρ M S := by
  have hv : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  constructor
  · exact lt_of_le_of_lt (checked_direction h ht.pos h.unitV (.inr hv) (.inl rfl)
      (by simp [inner_smul_right,hv]) h.orth) (by norm_num)
  · intro b
    exact lt_of_le_of_lt (checked_direction h (ht.sem b) h.unitU (.inl rfl) (.inr h.orth)
      (by simp [inner_smul_right,h.orth]) hv) (by norm_num)
  · refine ⟨0.99910,by norm_num,by norm_num,?_⟩
    intro w hw wu wv
    exact checked_direction h ht.pos hw (.inr wu) (.inr wv)
      (by simp [inner_smul_right,wu]) (by rw [real_inner_comm,wu])
  · intro b
    refine ⟨0.99910,by norm_num,by norm_num,?_⟩
    intro w hw wu wv
    exact checked_direction h (ht.sem b) hw (.inr wu) (.inr wv)
      (by simp [inner_smul_right,wv]) (by rw [real_inner_comm,wv])

theorem logistic_of_integrals (h : Axes u v) {α : ℝ} (ha : α ∈ Set.Icc (2:ℝ) 4)
    (hc : LogisticChecks) (ht : TransverseNumerics) :
    ∃ M N S : ℝ, BasinData u v (0.01/α) M N S ∧ SpectrumBounds u v (0.01/α) M S := by
  have hp : 0 < α := by linarith [ha.1]
  have hd : 2*(0.01/α) ∈ Set.Icc (0.005:ℝ) 0.01 := by
    rw [← mul_div_assoc]
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [ha.2]),(div_le_iff₀ hp).mpr (by linarith [ha.1])⟩
  obtain ⟨M,N,S,hx⟩ := hc.roots hd
  have hb := ht.bounds h hd hx
  exact ⟨M,N,S,(hb.transverse h).basins h (hc.gains hd) hx,hb⟩

end
end GaussianComparison.Attention.Shortcut
