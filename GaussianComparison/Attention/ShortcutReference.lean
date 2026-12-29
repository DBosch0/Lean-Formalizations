import GaussianComparison.Attention.ShortcutLocal
import GaussianComparison.Attention.ShortcutIntegrability

/-! Paper VII. The deterministic conditions on the expected finite-dimensional update. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A and B are the two position multipliers, C is the teacher multiplier.
Off the plane the multiplier is B for either gate. -/
def diagStep (u v : E) (A B C : ℝ) (x : E) (b : Bool) :=
  ((if b then A else B)*⟪u,x⟫_ℝ) • u + (C*⟪v,x⟫_ℝ) • v + B • normalPart u v x

structure Axes (u v : E) : Prop where
  unitU : ‖u‖ = 1
  unitV : ‖v‖ = 1
  orth : ⟪u,v⟫_ℝ = 0

variable {u v : E} {A B C : ℝ}

theorem diag_coords (h : Axes u v) (A B C : ℝ) (x : E) (b : Bool) :
    ⟪u,diagStep u v A B C x b⟫_ℝ = (if b then A else B)*⟪u,x⟫_ℝ ∧
    ⟪v,diagStep u v A B C x b⟫_ℝ = C*⟪v,x⟫_ℝ ∧
    normalPart u v (diagStep u v A B C x b) = B • normalPart u v x := by
  have hvo : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  have hu : ⟪u,diagStep u v A B C x b⟫_ℝ = (if b then A else B)*⟪u,x⟫_ℝ := by
    cases b <;> simp [diagStep,normal_apply,inner_add_right,inner_smul_right,inner_sub_right,h.orth,h.unitU]
  have hv : ⟪v,diagStep u v A B C x b⟫_ℝ = C*⟪v,x⟫_ℝ := by
    cases b <;> simp [diagStep,normal_apply,inner_add_right,inner_smul_right,inner_sub_right,hvo,h.unitV]
  refine ⟨hu,hv,?_⟩
  rw [normal_apply,hu,hv]
  unfold diagStep
  abel

theorem diag_commute (h : Axes u v) (A B C : ℝ) (x : E) :
    diagStep u v A B C (diagStep u v A B C x false) true =
      diagStep u v A B C (diagStep u v A B C x true) false := by
  conv_lhs => rw [diagStep]
  conv_rhs => rw [diagStep]
  obtain ⟨hm,hc,hr⟩ := diag_coords h A B C x false
  obtain ⟨hm',hc',hr'⟩ := diag_coords h A B C x true
  rw [hm,hc,hr,hm',hc',hr']
  simp only [ite_true,Bool.false_eq_true,ite_false,mul_left_comm A B]

def inBand (x : ℝ) := 0.95 ≤ x ∧ x ≤ 1.39

theorem diag_bound (h : Axes u v) (ha : inBand A) (hb : inBand B) (hc : inBand C)
    (x : E) (b : Bool) : ‖diagStep u v A B C x b‖ ≤ 1.39*‖x‖ := by
  have hp (a z : ℝ) (h : inBand a) : (a*z)^2 ≤ 1.39^2*z^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [h.1]) h.2 2) (sq_nonneg _)
  have he := normal_decomp u v h.unitU h.unitV h.orth (diagStep u v A B C x b)
  obtain ⟨hm,hy,hr⟩ := diag_coords h A B C x b
  rw [hm,hy,hr,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [hb.1] : 0 < B)] at he
  have ht : inBand (if b then A else B) := by split <;> assumption
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow (1.39:ℝ),normal_decomp u v h.unitU h.unitV h.orth x]
  linarith only [hp _ ⟪u,x⟫_ℝ ht,hp _ ⟪v,x⟫_ℝ hc,hp _ ‖normalPart u v x‖ hb]

def plainThird (u v : E) (d₀ d₁ : ℝ) (x : E) (b : Bool) :=
  -⟪v,x⟫_ℝ * (d₀*‖x‖^2 + (if b then d₁ else 0)*⟪u,x⟫_ℝ^2)

def swapFactor (A B C d₀ d₁ : ℝ) :=
  C*(d₀*(A^2-1) - (d₀+d₁)*(B^2-1))

theorem diag_swap (h : Axes u v) (A B C d₀ d₁ : ℝ) (x : E) :
    let P := plainThird u v d₀ d₁
    let M := diagStep u v A B C
    (C*P x false + P (M x false) true) - (C*P x true + P (M x true) false) =
      swapFactor A B C d₀ d₁ * ⟪v,x⟫_ℝ * ⟪u,x⟫_ℝ^2 := by
  have hq (b : Bool) := normal_decomp u v h.unitU h.unitV h.orth (diagStep u v A B C x b)
  simp only [plainThird,swapFactor,hq,(diag_coords h A B C x _).1,
    (diag_coords h A B C x _).2.1,(diag_coords h A B C x _).2.2,
    Bool.false_eq_true,ite_true,ite_false]
  ring


theorem swap_margin {d₀ d₁ : ℝ} (ha : 1.04 ≤ A) (hb : inBand B) (hc : inBand C)
    (hg : 8.25*(B-1)+0.002 ≤ A-1)
    (hd : 0.0624 ≤ d₀) (hs : 0 ≤ d₀+d₁) (ht : d₀+d₁ ≤ 8.25*d₀) :
    0.0001 ≤ swapFactor A B C d₀ d₁ := by
  have hm : 0.002 ≤ A^2-1 - 8.25*(B^2-1) ∨ B ≤ 1 := by
    by_cases h : B ≤ 1
    · exact Or.inr h
    left
    have h1 := mul_le_mul_of_nonneg_right hg (show 0 ≤ A+1 by linarith)
    have h2 := mul_nonneg (show 0 ≤ B-1 by linarith) (show 0 ≤ A-B by linarith)
    nlinarith
  have hv : 0.0001248 ≤ d₀*(A^2-1)-(d₀+d₁)*(B^2-1) := by
    by_cases h : B ≤ 1
    · have h1 : B^2 ≤ 1 := by nlinarith [hb.1]
      have h2 : 0.002 ≤ A^2-1 := by nlinarith
      linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h1),
        mul_le_mul hd h2 (by norm_num) (by linarith)]
    · have h1 := mul_le_mul_of_nonneg_right ht (show 0 ≤ B^2-1 by nlinarith)
      have h2 := mul_le_mul hd (hm.resolve_right h) (by norm_num) (by linarith)
      linarith
  unfold swapFactor
  linarith [mul_le_mul hc.1 hv (by norm_num) (by linarith [hc.1])]

def signedModel (h : Axes u v) (A B C d₀ d₁ s : ℝ) (ha : inBand A)
    (hb : inBand B) (hc : inBand C) (hs : |s| = 1)
    (hk : 0 < swapFactor A B C d₀ d₁) : Growing E where
  M := diagStep u v A B C
  P := fun x b => s * plainThird u v d₀ d₁ x b
  y := s • (innerSL ℝ v).toLinearMap
  m := (innerSL ℝ u).toLinearMap
  C := C
  K := swapFactor A B C d₀ d₁
  lower := hc.1
  upper := hc.2
  gain := hk
  ynorm := by
    intro x
    change |s*⟪v,x⟫_ℝ| ≤ _
    rw [abs_mul,hs,one_mul]
    simpa [h.unitV] using abs_real_inner_le_norm v x
  growth := diag_bound h ha hb hc
  stable := by
    intro x z b
    have he : diagStep u v A B C x b - diagStep u v A B C z b =
        diagStep u v A B C (x-z) b := by
      simp only [diagStep,map_sub,inner_sub_right]
      module
    rw [he]
    exact diag_bound h ha hb hc _ _
  teacher := by
    intro x b
    change s*⟪v,diagStep u v A B C x b⟫_ℝ = C*(s*⟪v,x⟫_ℝ)
    rw [(diag_coords h A B C x b).2.1]
    ring
  position := by
    intro x b
    change 0.95*|⟪u,x⟫_ℝ| ≤ |⟪u,diagStep u v A B C x b⟫_ℝ|
    rw [(diag_coords h A B C x b).1,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact le_trans (by split; exact ha.1; exact hb.1) (le_abs_self _)
  commute := diag_commute h A B C
  swap := by
    intro x
    change swapFactor A B C d₀ d₁ * (s*⟪v,x⟫_ℝ) * ⟪u,x⟫_ℝ^2 ≤ _
    apply le_of_eq
    have he := diag_swap h A B C d₀ d₁ x
    dsimp only at he
    linear_combination -s * he


theorem teacher_upper : tau teacherLaw ≤ 0.1175 ∧ beta teacherLaw ≤ 0.05125 := by
  have he (z : ℝ × ℝ) : teacherLogit z ^ 2 =
      z.1^4 - 2*(z.1^3*z.2^1) + z.1^2*z.2^2 := by unfold teacherLogit; ring
  have hi : Integrable (fun z => teacherLogit z ^ 2) (pairLaw (1/4)) := by
    simp_rw [he]
    exact (((gaussian_powers 0 (1/4) 4).comp_fst teacherLaw).sub
      (((gaussian_powers 0 (1/4) 3).mul_prod (gaussian_powers 0 (1/4) 1)).const_mul 2)).add
        ((gaussian_powers 0 (1/4) 2).mul_prod (gaussian_powers 0 (1/4) 2))
  have hq : (∫ z, teacherLogit z^2 ∂pairLaw (1/4)) = 1/4 := by
    have h := field_fourth 0 (1/4)
    norm_num [pairLaw] at h ⊢
    exact h
  have hl : (∫ z, teacherLogit z ∂pairLaw (1/4)) = 1/4 := by
    simpa using shifted_logit 0 0 (1/4)
  have hb (a : ℝ) : deviationAt a ≤ 0.03+0.175*(a^2+1/4) := by
    unfold deviationAt
    nlinarith [(abs_le.mp (sigmoid_linear_bound a)).2,
      sq_nonneg (|a|-1/2),sq_abs a]
  have ht (a : ℝ) : deviationAt a * a ≤ 0.03*a+0.175*a^2 := by
    unfold deviationAt
    have h := mul_le_mul_of_nonneg_right (sigmoid_linear_bound a) (abs_nonneg a)
    rw [← abs_mul,div_mul_eq_mul_div,← sq,sq_abs] at h
    linarith [(abs_le.mp h).2]
  have hL := logit_integrable (μ := teacherLaw) (gaussian_powers 0 _ 2)
  have hT : Integrable (fun z => teacherField z*teacherLogit z) (pairLaw (1/4)) := by
    refine hL.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold teacherField deviationAt teacherLogit
      fun_prop
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((deviation_bound _).trans (by norm_num))
  constructor
  · have H := integral_mono (field_integrable teacherLaw)
      ((integrable_const (0.03:ℝ)).add ((hi.add (integrable_const (1/4:ℝ))).const_mul 0.175))
      (fun z => hb (teacherLogit z))
    simp only [Pi.add_apply] at H
    erw [integral_add (integrable_const _) ((hi.add (integrable_const _)).const_mul _),
      integral_const_mul,integral_add hi (integrable_const _),hq,integral_const,integral_const,
      probReal_univ,one_smul,one_smul] at H
    exact H.trans (by norm_num)
  · have H := integral_mono hT ((hL.const_mul 0.03).add (hi.const_mul 0.175))
      (fun z => ht (teacherLogit z))
    simp only [Pi.add_apply] at H
    erw [integral_add (hL.const_mul _) (hi.const_mul _),integral_const_mul,
      integral_const_mul,hq,hl] at H
    exact H.trans (by norm_num)


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Five numbers at zero penalty. The ridge adds the same shift to all linear gains. -/
def referenceCoefficients (u v : E) (d : ℝ) :=
  ∃ A B C d₀ d₁ : ℝ,
    |A-(1+9*tau teacherLaw/4)| ≤ 0.0001 ∧
    |B-(1+tau teacherLaw/4)| ≤ 0.0001 ∧
    |C-(1+beta teacherLaw)| ≤ 0.0001 ∧
    |d₀-1/16| ≤ 0.0001 ∧ |d₁-7/16| ≤ 0.0001 ∧
    (∀ x b, coeffStep 0 (gaussianReference u v d b) x = diagStep u v A B C x b) ∧
    ∀ x b, ⟪v,(gaussianReference u v d b).2.1 x x x⟫_ℝ = plainThird u v d₀ d₁ x b

theorem reference_reduction (h : Axes u v) (d : ℝ) (hD : referenceCoefficients u v d)
    (w : E) (hm : ⟪u,w⟫_ℝ ≠ 0) (hy : ⟪v,w⟫_ℝ ≠ 0) :
    referenceReady u v w d := by
  obtain ⟨a,b,c,d₀,d₁,ha,hb,hc,hd,he,hl,hp⟩ := hD
  rw [abs_le] at ha hb hc hd he
  let s := if 0 < ⟪v,w⟫_ℝ then (1:ℝ) else -1
  have hs : |s| = 1 := by unfold s; split <;> simp
  have hsy : s*⟪v,w⟫_ℝ = |⟪v,w⟫_ℝ| := by
    unfold s
    split
    · rw [one_mul,abs_of_pos (by assumption)]
    · rw [neg_one_mul,abs_of_nonpos (by linarith)]
  refine ⟨|⟪v,w⟫_ℝ|,0.0001*|⟪v,w⟫_ℝ| * ⟪u,w⟫_ℝ^2,abs_pos.mpr hy,
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr hy)) (sq_pos_of_ne_zero hm),?_⟩
  intro ρ hρ hρ'
  obtain ⟨ht,hβ⟩ := teacher_moments
  obtain ⟨hu,hβ'⟩ := teacher_upper
  let A := a-2*ρ
  let B := b-2*ρ
  let C := c-2*ρ
  have hA : inBand A := by unfold inBand A; constructor <;> linarith
  have hB : inBand B := by unfold inBand B; constructor <;> linarith
  have hC : inBand C := by unfold inBand C; constructor <;> linarith
  have hk : 0.0001 ≤ swapFactor A B C d₀ d₁ :=
    swap_margin (by unfold A; linarith) hB hC (by unfold A B; linarith)
      (by linarith) (by linarith) (by linarith)
  refine ⟨signedModel h A B C d₀ d₁ s hA hB hC hs (by linarith),hsy.ge,?_,?_,?_,?_⟩
  · change _ ≤ swapFactor A B C d₀ d₁ * (s*⟪v,w⟫_ℝ) * ⟪u,w⟫_ℝ^2
    rw [hsy]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) (sq_nonneg _)
  · intro x
    change |s*⟪v,x⟫_ℝ| = _
    rw [abs_mul,hs,one_mul]
  · intro x j
    change diagStep u v A B C x j = _
    rw [show coeffStep ρ (gaussianReference u v d j) x =
        coeffStep 0 (gaussianReference u v d j) x - (2*ρ) • x by unfold coeffStep; module,
      hl]
    cases j <;> simp only [diagStep,normal_apply,A,B,C,ite_true,Bool.false_eq_true,ite_false] <;> module
  · intro x j
    change s*plainThird u v d₀ d₁ x j = s*⟪v,(gaussianReference u v d j).2.1 x x x⟫_ℝ
    rw [hp]

end
end GaussianComparison.Attention.Shortcut
