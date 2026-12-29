import GaussianComparison.Attention.ShortcutBlockBounds
import Mathlib.Analysis.Complex.Liouville

/-! Paper VII, Appendix A. Uniform holomorphic bounds for the four teacher moments. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory Metric
noncomputable section

def complexField (a : ℂ) : ℂ :=
  (7/10)*((1+Complex.exp (-a))⁻¹-1/2)+3/100

def complexDensity (x y : ℂ) : ℂ :=
  (2/(π:ℂ))*Complex.exp (-2*(x^2+y^2))

theorem complexField_real (a : ℝ) : complexField a = (deviationAt a : ℂ) := by
  unfold complexField deviationAt
  rw [sigmoid_def]
  norm_num [Complex.ofReal_exp]

theorem complexDensity_real (x y : ℝ) :
    complexDensity x y = (density2 (1/4) (x,y) : ℂ) := by
  unfold complexDensity density2
  norm_num [Complex.ofReal_exp]
  ring_nf

theorem logistic_denominator {a : ℂ} (h : |a.im| ≤ 49/32) :
    0 ≤ (Complex.exp (-a)).re ∧ 1+Complex.exp (-a) ≠ 0 := by
  have hr : 0 ≤ (Complex.exp (-a)).re := by
    rw [Complex.exp_re,Complex.neg_im]
    exact mul_nonneg (exp_pos _).le (cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [abs_le.mp h,pi_gt_d2]) (by linarith [abs_le.mp h,pi_gt_d2]))
  refine ⟨hr,fun he => ?_⟩
  have hh := congrArg Complex.re he
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
  linarith

theorem halfplane_sigmoid {u : ℂ} (hu : 0 ≤ u.re) (hne : 1+u ≠ 0) :
    ‖(1+u)⁻¹-1/2‖ ≤ 1/2 := by
  have hs : ‖1-u‖^2 ≤ ‖1+u‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    linarith
  have h : ‖1-u‖ ≤ ‖1+u‖ := by nlinarith [norm_nonneg (1+u)]
  rw [show (1+u)⁻¹-1/2 = (1-u)/(1+u)/2 by field_simp; ring,
    norm_div,norm_div,Complex.norm_ofNat]
  gcongr
  exact (div_le_one (norm_pos_iff.mpr hne)).mpr h

theorem complexField_bound {a : ℂ} (h : |a.im| ≤ 49/32) :
    ‖complexField a‖ ≤ 38/100 := by
  obtain ⟨hp,hn⟩ := logistic_denominator h
  have hb := halfplane_sigmoid hp hn
  unfold complexField
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_div,norm_div]
  norm_num
  linarith

structure TeacherStrip (x y : ℂ) : Prop where
  left : ‖x‖ ≤ 33/8
  right : ‖y‖ ≤ 33/8
  total : ‖x‖+‖y‖ ≤ 65/8
  imag : |x.im|+|y.im| ≤ 1/8

theorem TeacherStrip.swap {x y : ℂ} (h : TeacherStrip x y) : TeacherStrip y x :=
  ⟨h.right,h.left,by linarith [h.total],by linarith [h.imag]⟩

theorem teacherStrip_disc {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4)
    {x : ℂ} (hx : x ∈ closedBall (a:ℂ) (1/8)) : TeacherStrip x b := by
  rw [mem_closedBall,dist_eq_norm] at hx
  have h₁ := (norm_le_norm_sub_add x (a:ℂ)).trans (add_le_add hx
    (show ‖(a:ℂ)‖ ≤ 4 by simpa using ha))
  have h₂ := (Complex.abs_im_le_norm (x-a)).trans hx
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₂
  have h₃ : ‖(b:ℂ)‖ ≤ 4 := by simpa using hb
  exact ⟨by linarith,by linarith,by linarith,by simpa using h₂⟩

theorem TeacherStrip.logit {x y : ℂ} (h : TeacherStrip x y) :
    ‖x*(x-y)‖ ≤ 34 ∧ |(x*(x-y)).im| ≤ 49/32 := by
  constructor
  · rw [norm_mul]
    exact (mul_le_mul h.left ((norm_sub_le x y).trans h.total) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  rw [Complex.mul_im,abs_le]
  have hx := (Complex.abs_re_le_norm x).trans h.left
  have hy := (Complex.abs_re_le_norm (x-y)).trans ((norm_sub_le x y).trans h.total)
  have hs : |(x-y).im| ≤ 1/8 := by
    rw [Complex.sub_im]
    exact (abs_sub _ _).trans h.imag
  have hi : |x.im| ≤ 1/8 := by linarith [h.imag,abs_nonneg y.im]
  have hu := mul_le_mul hx hs (abs_nonneg _) (by norm_num)
  have hv := mul_le_mul hi hy (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at hu hv
  constructor <;> linarith


theorem TeacherStrip.density {x y : ℂ} (h : TeacherStrip x y) :
    ‖complexDensity x y‖ ≤ 7/10 := by
  have hm : (-2*(x^2+y^2)).re ≤ 1/32 := by
    norm_num [sq,Complex.mul_re,Complex.add_re]
    have ha := pow_le_pow_left₀ (by positivity : 0 ≤ |x.im|+|y.im|) h.imag 2
    nlinarith [sq_abs x.im,sq_abs y.im,mul_nonneg (abs_nonneg x.im) (abs_nonneg y.im),
      sq_nonneg x.re,sq_nonneg y.re]
  have he := (exp_le_exp.mpr hm).trans
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  rw [complexDensity,norm_mul,norm_div,Complex.norm_exp,Complex.norm_ofNat,
    Complex.norm_of_nonneg pi_pos.le]
  exact (mul_le_mul (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num) pi_gt_three.le) he (exp_pos _).le (by norm_num)).trans (by norm_num)

def complexBlock (x y : ℂ) (w : ℂ × ℂ) : ℂ × ℂ :=
  let a := complexField (x*(x-y))
  let b := complexField (y*(y-x))
  ((2*a*w.1-(a+b)*w.2)/4,(2*b*w.2-(a+b)*w.1)/4)

theorem complexBlock_real (x y : ℝ) (w : Fields) :
    complexBlock x y ((w.1:ℂ),(w.2:ℂ)) =
      (((blockMul (x,y) w).1:ℂ), ((blockMul (x,y) w).2:ℂ)) := by
  simp only [complexBlock,blockMul,teacherField,teacherLogit,Prod.fst_swap,Prod.snd_swap]
  push_cast
  rw [← Complex.ofReal_sub,← Complex.ofReal_mul,complexField_real,← Complex.ofReal_sub (r := y),← Complex.ofReal_mul (r := y),complexField_real]

private theorem component_bound {a b u v : ℂ} (ha : ‖a‖ ≤ 38/100)
    (hb : ‖b‖ ≤ 38/100) :
    ‖(2*a*u-(a+b)*v)/4‖ ≤ 19/100*(‖u‖+‖v‖) := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg u),
    mul_le_mul_of_nonneg_right ((norm_add_le a b).trans (add_le_add ha hb)) (norm_nonneg v)]

theorem TeacherStrip.block {x y : ℂ} (h : TeacherStrip x y) (w : ℂ × ℂ) :
    ‖(complexBlock x y w).1‖ ≤ 19/100*(‖w.1‖+‖w.2‖) ∧
    ‖(complexBlock x y w).2‖ ≤ 19/100*(‖w.1‖+‖w.2‖) := by
  have ha := complexField_bound h.logit.2
  have hb := complexField_bound h.swap.logit.2
  refine ⟨component_bound ha hb,?_⟩
  simp only [complexBlock]
  rw [add_comm (complexField _),add_comm ‖w.1‖]
  exact component_bound hb ha


inductive TeacherIndex
  | tau | beta | energy | third
  deriving DecidableEq

def TeacherIndex.realFn (k : TeacherIndex) : Fields → ℝ :=
  match k with
  | .tau => teacherField
  | .beta => teacherScore
  | .energy => blockEnergy
  | .third => thirdForm

def TeacherIndex.extension (k : TeacherIndex) (x y : ℂ) :=
  let a := complexBlock x y (x,y)
  let b := complexBlock x y a
  complexDensity x y * match k with
  | .tau => complexField (x*(x-y))
  | .beta => complexField (x*(x-y)) * (x*(x-y))
  | .energy => a.1^2 + a.2^2
  | .third => b.1*a.1+b.2*a.2

theorem TeacherIndex.extension_real (k : TeacherIndex) (x y : ℝ) :
    k.extension x y = ((density2 (1/4) (x,y) * k.realFn (x,y) : ℝ) : ℂ) := by
  have he := complexBlock_real x y (x,y)
  have hf := complexBlock_real x y (blockMul (x,y) (x,y))
  have hx : complexField ((x:ℂ)*(x-y)) = (teacherField (x,y) : ℂ) := by
    rw [← Complex.ofReal_sub,← Complex.ofReal_mul,complexField_real]
    rfl
  cases k <;> simp only [extension,complexDensity_real,he,hf,hx,realFn,teacherScore,
    teacherLogit,blockEnergy,thirdForm,blockForm,pairDot] <;> push_cast <;> rfl

theorem TeacherStrip.extension_bound {x y : ℂ} (h : TeacherStrip x y) (k : TeacherIndex) :
    ‖k.extension x y‖ ≤ 10 := by
  let a := complexBlock x y (x,y)
  let b := complexBlock x y a
  have h₁ : ‖a.1‖ ≤ 8/5 := (h.block (x,y)).1.trans (by dsimp; linarith [h.total])
  have h₂ : ‖a.2‖ ≤ 8/5 := (h.block (x,y)).2.trans (by dsimp; linarith [h.total])
  have h₃ : ‖b.1‖ ≤ 1 := (h.block a).1.trans (by linarith)
  have h₄ : ‖b.2‖ ≤ 1 := (h.block a).2.trans (by linarith)
  have ht := complexField_bound h.logit.2
  unfold TeacherIndex.extension
  dsimp only
  rw [norm_mul]
  refine (mul_le_mul h.density (show _ ≤ (13:ℝ) from ?_) (norm_nonneg _) (by norm_num)).trans
    (by norm_num)
  cases k
  · exact ht.trans (by norm_num)
  · rw [norm_mul]
    exact (mul_le_mul ht h.logit.1 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · change ‖a.1^2+a.2^2‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    nlinarith [norm_nonneg a.1,norm_nonneg a.2]
  · change ‖b.1*a.1+b.2*a.2‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    linarith [mul_le_mul h₃ h₁ (norm_nonneg _) (by norm_num),
      mul_le_mul h₄ h₂ (norm_nonneg _) (by norm_num)]


private theorem holomorphic_block {f g u v : ℂ → ℂ} {z : ℂ}
    (ha : DifferentiableAt ℂ (fun w => complexField (f w*(f w-g w))) z)
    (hb : DifferentiableAt ℂ (fun w => complexField (g w*(g w-f w))) z)
    (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z) :
    DifferentiableAt ℂ (fun w => (complexBlock (f w) (g w) (u w,v w)).1) z ∧
    DifferentiableAt ℂ (fun w => (complexBlock (f w) (g w) (u w,v w)).2) z := by
  exact ⟨((((differentiableAt_const (2:ℂ)).mul ha).mul hu).sub ((ha.add hb).mul hv)).div_const _,
    ((((differentiableAt_const (2:ℂ)).mul hb).mul hv).sub ((ha.add hb).mul hu)).div_const _⟩

theorem TeacherIndex.holomorphic (k : TeacherIndex) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (h : TeacherStrip (f z) (g z)) :
    DifferentiableAt ℂ (fun w => k.extension (f w) (g w)) z := by
  have hx := (logistic_denominator h.logit.2).2
  have hy := (logistic_denominator h.swap.logit.2).2
  have ha : DifferentiableAt ℂ (fun w => complexField (f w*(f w-g w))) z := by
    unfold complexField
    fun_prop (disch := assumption)
  have hb : DifferentiableAt ℂ (fun w => complexField (g w*(g w-f w))) z := by
    unfold complexField
    fun_prop (disch := assumption)
  have hd : DifferentiableAt ℂ (fun w => complexDensity (f w) (g w)) z := by
    unfold complexDensity
    fun_prop
  obtain ⟨h₁,h₂⟩ := holomorphic_block ha hb hf hg
  obtain ⟨h₃,h₄⟩ := holomorphic_block ha hb h₁ h₂
  cases k
  · exact hd.mul ha
  · exact hd.mul (ha.mul (hf.mul (hf.sub hg)))
  · exact hd.mul ((h₁.pow 2).add (h₂.pow 2))
  · exact hd.mul ((h₃.mul h₁).add (h₄.mul h₂))

def TeacherIndex.slice (k : TeacherIndex) (flip : Bool) (b : ℝ) (w : ℂ) :=
  if flip then k.extension b w else k.extension w b

theorem TeacherIndex.disc (k : TeacherIndex) (flip : Bool)
    {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) :
    DifferentiableOn ℂ (k.slice flip b) (closedBall (a:ℂ) (1/8)) ∧
    ∀ z ∈ closedBall (a:ℂ) (1/8), ‖k.slice flip b z‖ ≤ 10 := by
  constructor
  · intro z hz
    have hs := teacherStrip_disc ha hb hz
    cases flip
    · exact (k.holomorphic (f := id) (g := fun _ => b) differentiableAt_id
        (differentiableAt_const _) hs).differentiableWithinAt
    · exact (k.holomorphic (f := fun _ => b) (g := id) (differentiableAt_const _)
        differentiableAt_id hs.swap).differentiableWithinAt
  · intro z hz
    have hs := teacherStrip_disc ha hb hz
    cases flip
    · exact hs.extension_bound k
    · exact hs.swap.extension_bound k

theorem TeacherIndex.cauchy (k : TeacherIndex) (flip : Bool)
    {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) (n : ℕ) :
    ‖iteratedDeriv n (k.slice flip b) (a:ℂ)‖ ≤ n.factorial * 10 * (8:ℝ)^n := by
  obtain ⟨hd,hu⟩ := k.disc flip ha hb
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1/8) (hd.diffContOnCl_ball (Set.Subset.refl _))
    (fun z hz => hu z (sphere_subset_closedBall hz))).trans ?_
  simp [div_eq_mul_inv]

end
end GaussianComparison.Attention.Shortcut
