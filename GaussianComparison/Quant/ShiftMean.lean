import GaussianComparison.Quant.GapRate

namespace GaussianComparison.Quant.ShiftMean
open Rotation RotationLaw GridFlow GridClock FiniteTime MeasureTheory Set Topology Filter
open Gap GapMoment HaarPath FieldDiscs Consistency
noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → ℝ} {x y C : ℝ}

def Concentrates (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (x : ℝ) :=
  ∀ ε > (0:ℝ), Tendsto (fun n => (μ n).real {ω | ε ≤ dist x (X n ω)}) atTop (𝓝 0)

theorem mean (hm : ∀ n, Measurable (X n)) (hb : ∀ n, ∀ᵐ ω ∂μ n, |X n ω| ≤ C)
    (h : Concentrates μ X x) :
    Tendsto (fun n => risk (μ n) (X n) x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht := (h _ (half_pos he)).mul_const (C+|x|)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with n hn
  let E := {ω | ε/2 ≤ dist x (X n ω)}
  have hm' : MeasurableSet E := measurableSet_le measurable_const (measurable_const.dist (hm n))
  have hi : Integrable (X n) (μ n) := Integrable.of_bound (hm n).aestronglyMeasurable C (hb n)
  have hh := integral_mono_ae (hi.sub (integrable_const x)).abs
    ((integrable_const (ε/2)).add ((integrable_const (C+|x|)).indicator hm')) (by
      filter_upwards [hb n] with ω hw
      change |X n ω-x| ≤ ε/2+E.indicator (fun _ => C+|x|) ω
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω]
        linarith [abs_sub (X n ω) x]
      rw [indicator_of_notMem hω,add_zero,abs_sub_comm,← Real.dist_eq]
      exact le_of_not_ge hω)
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm'),
    integral_const,probReal_univ,one_smul,integral_indicator hm',setIntegral_const,smul_eq_mul] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ risk (μ n) (X n) x from
    integral_nonneg fun _ => abs_nonneg _)]
  exact hh.trans_lt ((add_lt_add_right hn _).trans_eq (add_halves ε))

theorem unique (h : Concentrates μ X x) (h' : Concentrates μ X y) : x = y := by
  by_contra hn
  have he := half_pos (dist_pos.mpr hn)
  have ht := (h _ he).add (h' _ he)
  rw [add_zero] at ht
  obtain ⟨n,hn'⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hs : univ ⊆ {ω | dist x y/2 ≤ dist x (X n ω)} ∪ {ω | dist x y/2 ≤ dist y (X n ω)} := by
    intro ω _
    simp only [mem_union,mem_ofPred_eq]
    have hd := dist_triangle x (X n ω) y
    rw [dist_comm (X n ω) y] at hd
    by_contra! hh
    linarith
  exact hn'.not_ge (probReal_univ (μ:=μ n) ▸
    (measureReal_mono (μ:=μ n) hs).trans (measureReal_union_le _ _))

variable {b : Params} (S : Series b) {U t : ℝ} {hu : 0 ≤ U}
def limit (S : Series b) (hu : 0 ≤ U) := (existsPath S hu).choose
def Y (S : Series b) (t : ℝ) : FeatureState.Values :=
  if ht : 0 ≤ t then (limit S ht).Y ⟨t,ht,le_rfl⟩ else S.Y

theorem point {Q : TypicalPath.Limit b U hu} (h : Starts S Q) (u : Times U) (j : Tag)
    {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    Concentrates S.law (fun n O => value (S.A n) O j u z y) (Q.Y u j z y) := by
  intro ε he
  have hh := FiniteTime.uniform h j {(u,z,y)} isCompact_singleton
    (by rintro _ rfl; exact ⟨hz,hy⟩) ε he
  simpa [abs_of_nonneg hz,abs_of_nonneg hy] using hh

theorem converges (ht : 0 ≤ t) (j : Tag) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    Concentrates S.law (fun n O => value (S.A n) O j t z y) (Y S t j z y) := by
  rw [Y,dite_eq_left ht]
  exact point S (existsPath S ht).choose_spec.1 ⟨t,ht,le_rfl⟩ j hz hy

theorem coherent {Q : TypicalPath.Limit b U hu} (h : Starts S Q) (u : Times U) (j : Tag)
    {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) : Q.Y u j z y = Y S u j z y := by
  have hμ (n) := (S.haar n).prob
  exact unique (point S h u j hz hy) (converges S u.property.1 j hz hy)


def training (A : Input b) (i : ℕ) (O : Mat A) := fit A (V A O) i
def testing (A : Input b) (i : ℕ) (O : Mat A) := test A (V A O) i

theorem meas (A : Input b) (i : ℕ) :
    Measurable (training A i) ∧ Measurable (testing A i) := by
  have hm (j) := (PrefixValues.measurable A.m A.T A.n (A.n-i) b.f b.mono.measurable i j 0 0).1.comp
    (measurable_pi_iff.mpr (measurable_dirs A.e))
  refine ⟨?_,hm .K⟩
  unfold training; simpa only [zero_mul,add_zero,Function.comp_def,PrefixValues.value,Variational.obj,fit,err,target,V] using hm .L

theorem finite (ht : 0 ≤ t) :
    Tendsto (fun n => risk (S.law n) (training (S.A n) (index (S.A n).n t))
      (Y S t .L 0 0)) atTop (𝓝 0) ∧
    Tendsto (fun n => risk (S.law n) (testing (S.A n) (index (S.A n).n t))
      (Y S t .K 0 0)) atTop (𝓝 0) := by
  have hμ (n) := (S.haar n).prob
  constructor
  · refine mean (fun n => (meas _ _).1) (C:=bound b) ?_ ?_
    · intro n
      filter_upwards [(S.haar n).supp] with O ho
      exact (basic (frame _ _ ho (S.A n).data.top (S.A n).data.init
        (GridClock.lt (S.A n).pos t).le) (GridClock.lt (S.A n).pos t).le).1
    unfold training; simpa only [zero_mul,add_zero,fit,err,target,V,value,PrefixError.observation,PrefixValues.value,
      Variational.obj] using converges S ht .L (le_refl (0:ℝ)) (le_refl (0:ℝ))
  refine mean (fun n => (meas _ _).2) (C:=b.H*(Gap.C b)^2) ?_
    (converges S ht .K le_rfl le_rfl)
  intro n
  filter_upwards [(S.haar n).supp] with O ho
  exact (basic (frame _ _ ho (S.A n).data.top (S.A n).data.init
    (GridClock.lt (S.A n).pos t).le) (GridClock.lt (S.A n).pos t).le).2.2

theorem probability (hi : ∀ n, Integrable (X n) (μ n))
    (h : Tendsto (fun n => risk (μ n) (X n) x) atTop (𝓝 0)) : Concentrates μ X x := by
  intro ε he
  have hh := h.div_const ε
  rw [zero_div] at hh
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hh
  rw [le_div_iff₀ he,mul_comm]
  simp only [dist_comm x,Real.dist_eq]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((hi n).sub (integrable_const x)).abs ε

def Terminal (j : Tag) (Z : ∀ n, Mat (S.A n) → ℝ) (c r : ℝ) :=
  ∃ x, Tendsto (fun t => Y S t j 0 0) atTop (𝓝 x) ∧
    (∀ t ≥ 0, |Y S t j 0 0-x| ≤ c*Real.exp (-r*t)) ∧
    Tendsto (fun n => risk (S.law n) (Z n) x) atTop (𝓝 0) ∧ Concentrates S.law Z x

theorem terminal {H : ℝ} (hh : b.a < H)
    (hb : ∀ n x, (S.A n).m.H x x ≤ H*‖x‖^2) :
    Terminal S .L (fun n => training (S.A n) (S.A n).n) (GapRate.cost b H) (b.a/H) ∧
    Terminal S .K (fun n => testing (S.A n) (S.A n).n)
      (2*Gap.C b*b.H/Real.sqrt b.a * Real.sqrt (GapRate.cost b H)) (b.a/H/2) := by
  have hμ (n) := (S.haar n).prob
  have hr := div_pos b.pos (b.pos.trans hh)
  have hi (n) (u : ℝ) := (GridClock.lt (S.A n).pos u).le
  constructor
  · have hl (n) := (losses (S.haar n) le_rfl).1
    obtain ⟨x,hx,hc,hm⟩ := TerminalLimit.terminal S.law S.grows
      (fun n => training (S.A n) (S.A n).n)
      (fun n t => training (S.A n) (index (S.A n).n t))
      (fun t => Y S t .L 0 0) hl (fun n t => (losses (S.haar n) (hi n t)).1)
      (fun _ ht => (finite S ht).1) (C:=GapRate.cost b H) hr
      (fun t ht => Eventually.of_forall fun n => by
        simpa only [GridClock.rem _ ht,TerminalLimit.ratio,training] using
          GapRate.fitRate (S.haar n) (hi n t) hh (hb n))
    exact ⟨x,hx,hc,hm,probability hl hm⟩
  have hl (n) := (losses (S.haar n) le_rfl).2
  obtain ⟨x,hx,hc,hm⟩ := TerminalLimit.terminal S.law S.grows
    (fun n => testing (S.A n) (S.A n).n)
    (fun n t => testing (S.A n) (index (S.A n).n t))
    (fun t => Y S t .K 0 0) hl (fun n t => (losses (S.haar n) (hi n t)).2)
    (fun _ ht => (finite S ht).2) (C:=2*Gap.C b*b.H/Real.sqrt b.a * Real.sqrt (GapRate.cost b H))
    (half_pos hr) (fun t ht => Eventually.of_forall fun n => by
      simpa only [GridClock.rem _ ht,TerminalLimit.ratio,testing] using
        GapRate.testRate (S.haar n) (hi n t) hh (hb n))
  exact ⟨x,hx,hc,hm,probability hl hm⟩
end
end GaussianComparison.Quant.ShiftMean
