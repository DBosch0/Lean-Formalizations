import GaussianComparison.Attention.ShortcutTilt

/-! Scalar responses of the two retained Gaussian axes in Theorem 3.2. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal
noncomputable section

abbrev Quad := (ℝ × ℝ) × ℝ × ℝ
abbrev Regular (F : Response) := Moments fourLaw F
def densityGram (d : ℝ) (z : Quad) := 1/2 + (sqDiff z.1 + sqDiff z.2 - 1) / d
def tilt (d : ℝ) (F : Response) := ∫ z, densityGram d z * F z ∂fourLaw

theorem coord_regular :
    Regular (fun z => z.1.1) ∧ Regular (fun z => z.1.2) ∧
    Regular (fun z => z.2.1) ∧ Regular (fun z => z.2.2) := by
  have h (p : ℝ≥0∞) (hp : p ≠ ⊤) := IsGaussian.memLp_id teacherLaw p hp
  exact ⟨⟨by fun_prop,fun p hp => ((h p hp).comp_measurePreserving
      measurePreserving_fst).comp_measurePreserving measurePreserving_fst⟩,
    ⟨by fun_prop,fun p hp => ((h p hp).comp_measurePreserving
      measurePreserving_snd).comp_measurePreserving measurePreserving_fst⟩,
    ⟨by fun_prop,fun p hp => ((h p hp).comp_measurePreserving
      measurePreserving_fst).comp_measurePreserving measurePreserving_snd⟩,
    ⟨by fun_prop,fun p hp => ((h p hp).comp_measurePreserving
      measurePreserving_snd).comp_measurePreserving measurePreserving_snd⟩⟩

theorem response_regular :
    Regular (fun z => teacherField z.1) ∧ Regular (fun z => teacherLogit z.1) ∧
    Regular (fun z => teacherLogit z.2) ∧ Regular (fun z => sqDiff z.1) ∧
    Regular (fun z => sqDiff z.2) := by
  obtain ⟨a,b,c,e⟩ := coord_regular
  refine ⟨?_,a.times (a.minus b),c.times (c.minus e),(a.minus b).powers 2,(c.minus e).powers 2⟩
  have hc : Continuous (fun z : Quad => teacherField z.1) := by
    unfold teacherField teacherLogit deviationAt
    fun_prop
  exact ⟨hc,fun _ _ => (memLp_const (1/2:ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact deviation_bound _)⟩

variable {F G : Response}

theorem response_int (h : Regular F) : Integrable F fourLaw :=
  (h.lp 1 (by simp)).integrable le_rfl

theorem response_admissible (h : Regular F) : Admissible F :=
  ⟨response_int h,response_int (response_regular.2.2.2.1.times h),
    response_int (response_regular.2.2.2.2.times h)⟩

theorem tilt_int (d : ℝ) (h : Regular F) :
    Integrable (fun z => densityGram d z * F z) fourLaw := by
  obtain ⟨a,b⟩ := response_regular.2.2.2
  simp only [densityGram,div_eq_mul_inv]
  exact response_int (((constantMom _ _).plus (((a.plus b).minus
    (constantMom _ _)).times (constantMom _ _))).times h)

theorem tilt_formula (d : ℝ) (h : Regular F) :
    tilt d F = (∫ z, F z ∂fourLaw)/2 + gramCorrection F / d := by
  have hi := response_admissible h
  have he (z : Quad) : densityGram d z * F z =
      F z / 2 + ((sqDiff z.1 * F z + sqDiff z.2 * F z) - F z) / d := by
    unfold densityGram
    ring
  unfold tilt gramCorrection
  simp_rw [he]
  erw [integral_add (hi.base.div_const _) (((hi.first.add hi.second).sub hi.base).div_const _),
    integral_div,integral_div,integral_sub (hi.first.add hi.second) hi.base,
    integral_add hi.first hi.second]

theorem tilt_add (d : ℝ) (hf : Regular F) (hg : Regular G) :
    tilt d (fun z => F z + G z) = tilt d F + tilt d G := by
  unfold tilt
  simp_rw [mul_add]
  exact integral_add (tilt_int d hf) (tilt_int d hg)

theorem tilt_scale (d a : ℝ) (F : Response) :
    tilt d (fun z => a * F z) = a * tilt d F := by
  unfold tilt
  simp_rw [mul_left_comm (densityGram d _) a]
  exact integral_const_mul _ _

def flipZ (p : Quad) : Quad := (-p.1,p.2)
def flipN (p : Quad) : Quad := (p.1,-p.2)

theorem tilt_flip (d : ℝ) (hf : Regular F) :
    tilt d (fun z => F (flipZ z)) = tilt d F ∧
    tilt d (fun z => F (flipN z)) = tilt d F := by
  have hs : MeasurePreserving (fun x : ℝ => -x) teacherLaw teacherLaw :=
    ⟨by fun_prop,by rw [teacherLaw,gaussianReal_map_neg,neg_zero]⟩
  have hr : MeasurePreserving (fun z => -z) (pairLaw (1/4)) (pairLaw (1/4)) := hs.prod hs
  have hz : MeasurePreserving flipZ fourLaw fourLaw := hr.prod (MeasurePreserving.id _)
  have hn : MeasurePreserving flipN fourLaw fourLaw := (MeasurePreserving.id _).prod hr
  have he (x : ℝ × ℝ) : sqDiff (-x) = sqDiff x := by
    simp [sqDiff]
    ring
  constructor
  · have e (z : Quad) : densityGram d (flipZ z) = densityGram d z := by simp [densityGram,flipZ,he]
    simpa only [e,tilt] using transferReal hz (tilt_int d hf).aestronglyMeasurable
  · have e (z : Quad) : densityGram d (flipN z) = densityGram d z := by simp [densityGram,flipN,he]
    simpa only [e,tilt] using transferReal hn (tilt_int d hf).aestronglyMeasurable


def responseQ (c b a : ℝ) (z : Quad) := teacherField z.1 *
  teacherLogit (c*z.1.1+b*z.2.1+a,c*z.1.2+b*z.2.2-a)

theorem regularQ (c b a : ℝ) : Regular (responseQ c b a) := by
  obtain ⟨x,y,s,t⟩ := coord_regular
  have h := (((constantMom _ c).times x).plus ((constantMom _ b).times s)).plus (constantMom _ a)
  have k := (((constantMom _ c).times y).plus ((constantMom _ b).times t)).minus (constantMom _ a)
  exact response_regular.1.times (h.times (h.minus k))

theorem tiltQ (d c b a : ℝ) : tilt d (responseQ c b a) =
    c^2 * tilt d (fun z => teacherField z.1 * teacherLogit z.1) +
    b^2 * tilt d (fun z => teacherField z.1 * teacherLogit z.2) +
    (2*a^2) * tilt d (fun z => teacherField z.1) := by
  have hz (r : ℝ) : tilt d (responseQ (-c) r a) = tilt d (responseQ c r a) := by
    rw [← (tilt_flip d (regularQ c r a)).1]
    congr 1
    ext z
    have he (x : ℝ × ℝ) : teacherField (-x) = teacherField x := by
      unfold teacherField
      congr 1
      simp [teacherLogit]
      ring
    simp only [responseQ,flipZ,he,Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg]
  have hn : tilt d (responseQ c (-b) a) = tilt d (responseQ c b a) := by
    rw [← (tilt_flip d (regularQ c b a)).2]
    congr 1
    ext z
    simp only [responseQ,flipN,Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg]
  have H := response_regular.1
  have J := H.times response_regular.2.1
  have K := H.times response_regular.2.2.1
  have e : (fun z => (responseQ c b a z + responseQ (-c) b a z) +
      (responseQ c (-b) a z + responseQ (-c) (-b) a z)) =
      (fun z => ((4*c^2)*(teacherField z.1 * teacherLogit z.1) +
        (4*b^2)*(teacherField z.1 * teacherLogit z.2)) + (8*a^2)*teacherField z.1) := by
    ext z
    unfold responseQ teacherLogit
    ring
  have he := congrArg (tilt d) e
  have U := (constantMom _ (4*c^2)).times J
  have V := (constantMom _ (4*b^2)).times K
  rw [tilt_add d ((regularQ _ _ _).plus (regularQ _ _ _))
    ((regularQ _ _ _).plus (regularQ _ _ _)),tilt_add d (regularQ _ _ _) (regularQ _ _ _),
    tilt_add d (regularQ _ _ _) (regularQ _ _ _),hz,hz,hn,
    tilt_add d (U.plus V) ((constantMom _ _).times H),tilt_add d U V,
    tilt_scale,tilt_scale,tilt_scale] at he
  linarith


def mixedFourth (x : ℝ × ℝ) := (3*x.1-x.2)^2 + 4*teacherLogit x
def responseU (r a : ℝ) (z : Quad) := teacherLogit (r*z.1.1+a,r*z.1.2-a)^2

theorem regularU (r a : ℝ) : Regular (responseU r a) := by
  obtain ⟨x,y,_⟩ := coord_regular
  have h := ((constantMom _ r).times x).plus (constantMom _ a)
  have k := ((constantMom _ r).times y).minus (constantMom _ a)
  exact (h.times (h.minus k)).powers 2

theorem regularMixed : Regular (fun z => mixedFourth z.1) := by
  obtain ⟨x,y,_⟩ := coord_regular
  exact ((((constantMom _ 3).times x).minus y).powers 2).plus
    ((constantMom _ 4).times response_regular.2.1)

theorem tiltU (d r a : ℝ) : tilt d (responseU r a) =
    r^4 * tilt d (fun z => teacherLogit z.1 ^ 2) +
    (r^2*a^2) * tilt d (fun z => mixedFourth z.1) +
    (4*a^4) * tilt d (fun _ => 1) := by
  have hz : tilt d (responseU (-r) a) = tilt d (responseU r a) := by
    rw [← (tilt_flip d (regularU r a)).1]
    congr 1
    ext z
    simp only [responseU,flipZ,Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg]
  have e : (fun z => responseU r a z + responseU (-r) a z) =
      (fun z : Quad => ((2*r^4)*(teacherLogit z.1 ^ 2) +
        (2*r^2*a^2)*mixedFourth z.1) + (8*a^4)*1) := by
    ext z
    unfold responseU mixedFourth teacherLogit
    ring
  have he := congrArg (tilt d) e
  have U := (constantMom _ (2*r^4)).times (response_regular.2.1.powers 2)
  have V := (constantMom _ (2*r^2*a^2)).times regularMixed
  rw [tilt_add d (regularU _ _) (regularU _ _),hz,
    tilt_add d (U.plus V) ((constantMom _ _).times (constantMom _ _)),tilt_add d U V,
    tilt_scale,tilt_scale,tilt_scale] at he
  linarith

theorem mixedFourth_mean : (∫ z, mixedFourth z ∂pairLaw (1/4)) = 7/2 := by
  have h2 := gaussian_powers 0 (1/4) 2
  have hl := logit_integrable h2
  have hD : Integrable sqDiff (pairLaw (1/4)) :=
    .of_integral_ne_zero (by rw [mean_sqDiff]; norm_num)
  have hm : (∫ z, teacherLogit z ∂pairLaw (1/4)) = 1/4 := by
    simpa using shifted_logit 0 0 (1/4)
  have e : mixedFourth = fun z => 8*teacherLogit z + sqDiff z + 4*z.1^2 := by
    ext z
    unfold mixedFourth teacherLogit sqDiff
    ring
  rw [e]
  erw [integral_add ((hl.const_mul 8).add hD) ((h2.comp_fst teacherLaw).const_mul 4),
    integral_add (hl.const_mul 8) hD,integral_const_mul,integral_const_mul,
    integral_fun_fst (fun x : ℝ => x^2)]
  simp only [probReal_univ,one_smul]
  change 8*(∫ z, teacherLogit z ∂pairLaw (1/4)) + (∫ z, sqDiff z ∂pairLaw (1/4)) +
    4*(∫ x, x^2 ∂gaussianReal 0 (1/4)) = _
  rw [hm,mean_sqDiff,(gaussian_moments 0 (1/4)).1]
  norm_num


def tiltB (d : ℝ) := 1 + 2 * tilt d (fun z => teacherField z.1 * teacherLogit z.2)
def tiltA (d : ℝ) := tiltB d + 4 * tilt d (fun z => teacherField z.1)
def tiltC (d : ℝ) := 1 + 2 * tilt d (fun z => teacherField z.1 * teacherLogit z.1)
def tiltD (d : ℝ) := tilt d (fun z => teacherLogit z.1 ^ 2) / 2
def tiltJ (d : ℝ) := tilt d (fun z => mixedFourth z.1) / 4

open Filter Topology

theorem tilt_limit (h : Regular F) :
    Tendsto (fun d => tilt d F) atTop (𝓝 ((∫ z, F z ∂fourLaw)/2)) := by
  simp_rw [fun d => tilt_formula d h]
  exact weighted_projection_limit F

theorem five_limits :
    Tendsto tiltA atTop (𝓝 (1+9*tau teacherLaw/4)) ∧
    Tendsto tiltB atTop (𝓝 (1+tau teacherLaw/4)) ∧
    Tendsto tiltC atTop (𝓝 (1+beta teacherLaw)) ∧
    Tendsto tiltD atTop (𝓝 (1/16)) ∧
    Tendsto tiltJ atTop (𝓝 (7/16)) := by
  have h := response_regular.1
  have hm : (∫ z, teacherLogit z ∂pairLaw (1/4)) = 1/4 := by
    simpa using shifted_logit 0 0 (1/4)
  have hb := ((tilt_limit (h.times response_regular.2.2.1)).const_mul 2).const_add 1
  have ht := (tilt_limit h).const_mul 4
  have hc := ((tilt_limit (h.times response_regular.2.1)).const_mul 2).const_add 1
  have hd := (tilt_limit (response_regular.2.1.powers 2)).div_const 2
  have hj := (tilt_limit regularMixed).div_const 4
  have h4 : (∫ z, teacherLogit z ^ 2 ∂pairLaw (1/4)) = 1/4 := by
    simpa using (show (∫ z, teacherLogit z ^ 2 ∂(gaussianReal 0 (1/4)).prod
      (gaussianReal (-0) (1/4))) = 1/4 by rw [field_fourth]; norm_num)
  erw [integral_prod_mul teacherField teacherLogit,hm] at hb
  erw [integral_fun_fst teacherField,probReal_univ,one_smul] at ht
  erw [integral_fun_fst (fun z => teacherField z * teacherLogit z),probReal_univ,one_smul] at hc
  erw [integral_fun_fst (fun z => teacherLogit z ^ 2),probReal_univ,one_smul,h4] at hd
  erw [integral_fun_fst mixedFourth,probReal_univ,one_smul,mixedFourth_mean] at hj
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert hb.add ht using 2
    · rfl
    unfold tau teacherLaw pairLaw
    ring
  · convert hb using 2
    · rfl
    unfold tau teacherLaw pairLaw
    ring
  · convert hc using 2
    · rfl
    unfold beta teacherLaw pairLaw
    ring
  · convert hd using 2
    · rfl
    norm_num
  · convert hj using 2
    · rfl
    norm_num


theorem five_margins : ∀ᶠ d in atTop,
    |tiltA d-(1+9*tau teacherLaw/4)| ≤ 0.0001 ∧
    |tiltB d-(1+tau teacherLaw/4)| ≤ 0.0001 ∧
    |tiltC d-(1+beta teacherLaw)| ≤ 0.0001 ∧
    |tiltD d-1/16| ≤ 0.0001 ∧ |tiltJ d-7/16| ≤ 0.0001 := by
  have near {f : ℝ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
      ∀ᶠ d in atTop, |f d - x| ≤ 0.0001 := by
    filter_upwards [Metric.tendsto_nhds.mp h 0.0001 (by norm_num)] with d hd
    rw [Real.dist_eq] at hd
    exact hd.le
  obtain ⟨a,b,c,e,j⟩ := five_limits
  exact (near a).and ((near b).and ((near c).and ((near e).and (near j))))

end
end GaussianComparison.Attention.Shortcut
