import GaussianComparison.Attention.ShortcutTrapSize
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

def fieldTent (a b : ℝ) (z : FieldPair) := b-|z.1-a|-|z.2-a|
def fieldBump (a b : ℝ) (z : FieldPair) := fieldTent a b z + |fieldTent a b z|

theorem bump_cont (a b : ℝ) : Continuous (fieldBump a b) := by
  unfold fieldBump fieldTent
  fun_prop

theorem bump_lip (a b : ℝ) (x y : FieldPair) :
    |fieldBump a b x-fieldBump a b y| ≤ 2*(|x.1-y.1|+|x.2-y.2|) := by
  have hi : |fieldTent a b x-fieldTent a b y| ≤ |x.1-y.1|+|x.2-y.2| := by
    have h (p q : ℝ) : |p-a|-|q-a| ≤ |p-q| := by
      simpa using abs_sub_abs_le_abs_sub (p-a) (q-a)
    unfold fieldTent
    rw [abs_le]
    constructor <;> linarith only [h x.1 y.1,h y.1 x.1,h x.2 y.2,h y.2 x.2,
      abs_sub_comm y.1 x.1,abs_sub_comm y.2 x.2]
  unfold fieldBump
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  linarith only [hi,abs_abs_sub_abs_le (fieldTent a b x) (fieldTent a b y)]

theorem bump_strip {C : ℝ} (h : 0 ≤ C) :
    ∃ a b : ℝ, 0 < b ∧ ∀ x y, ¬ forbiddenStrip C x y → fieldBump a b (x,y) = 0 := by
  let a := 1000*(1+C)
  have ha : 1000 ≤ a := by unfold a; linarith
  let b := 0.01/a
  have ha' : 0 < a := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*a = 0.01 := div_mul_cancel₀ _ ha'.ne'
  have hh : b ≤ 1 := by nlinarith
  refine ⟨a,b,hb,fun x y hf => ?_⟩
  have hi : fieldTent a b (x,y) ≤ 0 := by
    by_contra! ht
    change 0 < b-|x-a|-|y-a| at ht
    have hx := abs_le.mp (le_refl |x-a|)
    have hy := abs_le.mp (le_refl |y-a|)
    apply hf
    constructor
    · exact lt_of_lt_of_le (by change a < x+y; linarith) (le_abs_self _)
    · have h₁ : |x-y| ≤ b := abs_le.mpr (by constructor <;> linarith)
      have h₂ : |x+y| ≤ 3*a := abs_le.mpr (by constructor <;> linarith)
      exact (mul_le_mul h₁ h₂ (abs_nonneg _) hb.le).trans_lt (by linarith)
  rw [fieldBump,abs_of_nonpos hi,add_neg_cancel]

variable {I Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Filter I} {n : I → ℕ}
  {z : ∀ i, Fin (n i) → Ω} {A : ∀ i, ExposureRows (n i)} {f : Ω → FieldPair}

theorem PairApprox.bump (ha : PairApprox L μ z A f) (a b : ℝ) :
    ArrayApprox L μ z (fun i j => fieldBump a b (A i j)) (fun w => fieldBump a b (f w)) := by
  have h := array_scalar μ z (tendsto_const_nhds (x := a) (f := L))
  have g := array_scalar μ z (tendsto_const_nhds (x := b) (f := L))
  have hi := (g.minus (ha.1.minus h).absolute).minus (ha.2.minus h).absolute
  exact hi.plus hi.absolute

omit [TopologicalSpace Ω] in
theorem bump_pos {a b c r : ℝ} (hb : 0 < b) (hc : c ≠ 0) (hr : r ≠ 0)
    (f : Ω → FieldPair)
    (hi : Integrable (fun z : Ω × FieldPair => fieldBump a b (r • (f z.1+c • z.2)))
      (μ.prod (pairLaw (1/4)))) :
    0 < ∫ z : Ω × FieldPair, fieldBump a b (r • (f z.1+c • z.2)) ∂μ.prod (pairLaw (1/4)) := by
  have hn (z : Ω × FieldPair) : 0 ≤ fieldBump a b (r • (f z.1+c • z.2)) :=
    neg_le_iff_add_nonneg.mp (neg_abs_le _)
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro he
  have hh := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
  obtain ⟨w,hw⟩ := (Measure.ae_ae_of_ae_prod hh).exists
  have : (gaussianReal 0 (1/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).isOpenPosMeasure
  have ht : Continuous (fun y : FieldPair => fieldBump a b (r • (f w+c • y))) :=
    (bump_cont _ _).comp (by fun_prop)
  have eq : (fun y : FieldPair => fieldBump a b (r • (f w+c • y))) = (fun _ => 0) :=
    (ht.ae_eq_iff_eq (μ := pairLaw (1/4)) continuous_const).mp hw
  have h := congrFun eq (c⁻¹ • (r⁻¹ • (a,a)-f w))
  simp [smul_smul,hc,hr,fieldBump,fieldTent,abs_of_pos hb] at h
  linarith

end
end GaussianComparison.Attention.Shortcut
