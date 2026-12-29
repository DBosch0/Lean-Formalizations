import GaussianComparison.Attention.ShortcutPlanar

/-! Paper VII, Theorem 6.1. Strictly positive normalized perpendicular variance.
Parameters are ((radius, shift), (position coefficient, teacher coefficient)). -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal
noncomputable section

def planeX (p z : Quad) := p.2.1*(z.1.1+p.1.2)+p.2.2*z.2.1
def planeY (p z : Quad) := p.2.1*(z.1.2-p.1.2)+p.2.2*z.2.2

def planeSlope (r x y : ℝ) (q : ℝ × ℝ) :=
  score 1 (teacherField q) (r^2*x*(x-y))

def leakageWeights (p z : Quad) : ℝ × ℝ :=
  let x := planeX p z
  let y := planeY p z
  let a := planeSlope p.1.1 x y z.2
  let b := planeSlope p.1.1 y x z.2.swap
  (a*(2*x-y)-b*y,b*(2*y-x)-a*x)

def leakEnergy (p z : Quad) := (leakageWeights p z).1^2+(leakageWeights p z).2^2
def leakMean (p : Quad) := ∫ z, leakEnergy p z ∂fourLaw

theorem slope_regular {x y : Quad → ℝ} (hx : Regular x) (hy : Regular y)
    {q : Quad → ℝ × ℝ} (hq : Continuous q) (r : ℝ) :
    Regular (fun z => planeSlope r (x z) (y z) (q z)) := by
  have hc : Continuous (fun z => planeSlope r (x z) (y z) (q z)) := by
    have ha := hx.cont
    have hb := hy.cont
    unfold planeSlope score residual teacherField teacherLogit deviationAt
    fun_prop
  refine ⟨hc,fun _ _ => (memLp_const (1/2:ℝ)).mono' hc.aestronglyMeasurable ?_⟩
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  exact (score_delta (deviation_bound _) zero_le_one (by norm_num) _ 0).1

theorem leak_regular (p : Quad) : Regular (leakEnergy p) := by
  obtain ⟨a,b,c,d⟩ := coord_regular
  have hx : Regular (planeX p) := ((constantMom _ p.2.1).times (a.plus (constantMom _ p.1.2))).plus
    ((constantMom _ p.2.2).times c)
  have hy : Regular (planeY p) := ((constantMom _ p.2.1).times (b.minus (constantMom _ p.1.2))).plus
    ((constantMom _ p.2.2).times d)
  have ha := slope_regular hx hy (q := fun z => z.2) continuous_snd p.1.1
  have hb := slope_regular hy hx (q := fun z => z.2.swap) (by fun_prop) p.1.1
  exact ((ha.times (((constantMom _ 2).times hx).minus hy) |>.minus (hb.times hy)).powers 2).plus
    ((hb.times (((constantMom _ 2).times hy).minus hx) |>.minus (ha.times hx)).powers 2)

theorem small_slope (r b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ planeSlope r δ 0 (δ*b,0) ≠ 0 := by
  have hc : Continuous (fun δ : ℝ => planeSlope r δ 0 (δ*b,0)) := by
    unfold planeSlope score teacherField teacherLogit residual deviationAt
    fun_prop
  have hz : planeSlope r 0 0 (0*b,0) ≠ 0 := by
    norm_num [planeSlope,score,teacherField,teacherLogit,residual,deviationAt,sigmoid_zero]
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hs.and ((hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (eventually_ne_nhds hz))).exists

theorem leak_positive {p : Quad} (hp : p.2.1^2+p.2.2^2 = 1) : 0 < leakMean p := by
  obtain ⟨δ,hd,hs⟩ := small_slope p.1.1 p.2.2
  let z : Quad := ((δ*p.2.1-p.1.2,p.1.2),(δ*p.2.2,0))
  have hx : planeX p z = δ := by
    unfold planeX z
    dsimp
    linarith only [congrArg (fun x => δ*x) hp]
  have hy : planeY p z = 0 := by simp [planeY,z]
  have h : (leakageWeights p z).1 ≠ 0 := by
    simp only [leakageWeights,hx,hy,mul_zero,sub_zero]
    exact mul_ne_zero hs (by positivity)
  have : (gaussianReal 0 (1/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).isOpenPosMeasure
  have hi := leak_regular p
  refine integral_pos_of_integrable_nonneg_ne_zero hi.cont (response_int hi)
    (fun x => show 0 ≤ leakEnergy p x by unfold leakEnergy; positivity) (x := z) ?_
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'


def leakSet (R : ℝ) : Set Quad :=
  (Set.Icc 0 R ×ˢ Set.Icc (-1) 1) ×ˢ {x : ℝ × ℝ | x.1^2+x.2^2 = 1}

theorem leak_compact (R : ℝ) : IsCompact (leakSet R) := by
  apply (isCompact_Icc.prod isCompact_Icc).prod
  have h := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  refine h.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) ?_
  intro x hx
  change x.1^2+x.2^2 = 1 at hx
  exact ⟨⟨by nlinarith [sq_nonneg x.2],by nlinarith [sq_nonneg x.2]⟩,
    ⟨by nlinarith [sq_nonneg x.1],by nlinarith [sq_nonneg x.1]⟩⟩

theorem plane_xy_bound {p : Quad} {R : ℝ} (hp : p ∈ leakSet R) (z : Quad) :
    planeX p z ^ 2 + planeY p z ^ 2 ≤ planeEnvelope z := by
  have h : p.2.1^2+p.2.2^2 = 1 := hp.2
  have hg : |p.1.2| ≤ 1 := abs_le.mpr hp.1.2
  have ht : p.1.2^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hg 2
  have he (x y g : ℝ) (hh : g^2 ≤ 1) :
      (p.2.1*(x+g)+p.2.2*y)^2 ≤ 3*(x^2+y^2+1) := by
    have hb : (p.2.1*(x+g)+p.2.2*y)^2 ≤ (x+g)^2+y^2 := by
      have he := congrArg (fun a => a*((x+g)^2+y^2)) h
      linarith only [he,sq_nonneg (p.2.1*y-p.2.2*(x+g))]
    linarith only [hb,hh,sq_nonneg (x-g),sq_nonneg x,sq_nonneg y]
  unfold planeX planeY planeEnvelope
  rw [sub_eq_add_neg]
  linarith only [he z.1.1 z.2.1 _ ht,he z.1.2 z.2.2 (-p.1.2) (by simpa using ht)]

theorem leak_majorant {p : Quad} {R : ℝ} (hp : p ∈ leakSet R) (z : Quad) :
    ‖leakEnergy p z‖ ≤ 4*planeEnvelope z := by
  have ha (x y : ℝ) (q : ℝ × ℝ) : |planeSlope p.1.1 x y q| ≤ 1/2 :=
    (score_delta (deviation_bound _) zero_le_one (by norm_num) _ 0).1
  have he (x y a b : ℝ) (h : |a| ≤ 1/2) (h' : |b| ≤ 1/2) :
      (a*(2*x-y)-b*y)^2 ≤ 2*(x^2+y^2) := by
    have hl : |a*(2*x-y)-b*y| ≤ |x|+|y| := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      have ht := abs_sub (2*x) y
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
      linarith only [ht,mul_le_mul_of_nonneg_right h (abs_nonneg (2*x-y)),
        mul_le_mul_of_nonneg_right h' (abs_nonneg y)]
    have hu := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hu
    linarith only [hu,sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold leakEnergy; positivity)]
  let x := planeX p z
  let y := planeY p z
  exact (add_le_add (he x y _ _ (ha x y z.2) (ha y x z.2.swap))
    (he y x _ _ (ha y x z.2.swap) (ha x y z.2))).trans
      (by unfold x y; linarith only [plane_xy_bound hp z])

theorem leak_continuous (R : ℝ) : ContinuousOn leakMean (leakSet R) := by
  refine continuousOn_of_dominated (F := leakEnergy) (bound := fun z => 4*planeEnvelope z)
    (fun p _ => (leak_regular p).cont.aestronglyMeasurable)
    (fun p hp => ae_of_all _ (leak_majorant hp))
    ((response_int plane_regular).const_mul _) (ae_of_all _ fun z => ?_)
  have h : Continuous (fun p => leakageWeights p z) := by
    unfold leakageWeights planeSlope planeX planeY score residual
    fun_prop
  exact ((h.fst.pow 2).add (h.snd.pow 2)).continuousOn

theorem uniform_leak_mean {R : ℝ} (hr : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ leakSet R, c ≤ leakMean p := by
  have h : (leakSet R).Nonempty :=
    ⟨((0,0),(1,0)),by simp [leakSet,hr]⟩
  obtain ⟨p,hp,hm⟩ := (leak_compact R).exists_isMinOn h (leak_continuous R)
  exact ⟨_,leak_positive (p := p) hp.2,fun _ hq => hm hq⟩

end
end GaussianComparison.Attention.Shortcut
