import GaussianComparison.Static.SkewDec
import GaussianComparison.Limit.SecMom
open MeasureTheory Matrix Real Finset
noncomputable section
namespace GaussianComparison.Static
variable {Ω ι κ k : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [Fintype κ] [Fintype k]

def mcov (P : Measure Ω) (x y : Ω → ℝ) :=
  (∫ s, x s*y s ∂P) - (∫ s, x s ∂P)*(∫ s, y s ∂P)

private def wedge (x y : Ω → ℝ) (s : Ω × Ω) := x s.1*y s.2-y s.1*x s.2
private def rotCoord (P : Measure Ω) (x y : Ω → ℝ) (s : Ω) :=
  (∫ t, x t ∂P)*y s-(∫ t, y t ∂P)*x s

private lemma moment_pair {x y u v : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P)
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    Integrable (fun s => wedge x y s * wedge u v s) (P.prod P) ∧
    Integrable (fun s => rotCoord P x y s * rotCoord P u v s) P ∧
    (∫ s, wedge x y s * wedge u v s ∂P.prod P) =
      2 * (∫ s, rotCoord P x y s * rotCoord P u v s ∂P) +
      2 * (mcov P x u * mcov P y v - mcov P x v * mcov P y u) := by
  let a := ∫ t, x t ∂P
  let b := ∫ t, y t ∂P
  let c := ∫ t, u t ∂P
  let d := ∫ t, v t ∂P
  have e : (fun s => wedge x y s * wedge u v s) = fun s : Ω × Ω =>
      ((x s.1*u s.1)*(y s.2*v s.2) - (x s.1*v s.1)*(y s.2*u s.2)) -
      ((y s.1*u s.1)*(x s.2*v s.2) - (y s.1*v s.1)*(x s.2*u s.2)) := by
    funext s; unfold wedge; ring
  have e' : (fun s => rotCoord P x y s * rotCoord P u v s) = fun s =>
      (a*c*(y s*v s) - a*d*(y s*u s)) - (b*c*(x s*v s) - b*d*(x s*u s)) := by
    funext s; unfold rotCoord a b c d; ring
  have h1 := hx.integrable_mul hu
  have h2 := hx.integrable_mul hv
  have h3 := hy.integrable_mul hu
  have h4 := hy.integrable_mul hv
  rw [e,e']
  refine ⟨((h1.mul_prod h4).sub (h2.mul_prod h3)).sub ((h3.mul_prod h2).sub (h4.mul_prod h1)),
    ((h4.const_mul _).sub (h3.const_mul _)).sub ((h2.const_mul _).sub (h1.const_mul _)),?_⟩
  erw [integral_sub ((h1.mul_prod h4).sub (h2.mul_prod h3)) ((h3.mul_prod h2).sub (h4.mul_prod h1)),
    integral_sub ((h4.const_mul _).sub (h3.const_mul _)) ((h2.const_mul _).sub (h1.const_mul _))]
  simp only [Pi.sub_apply]
  erw [integral_sub (h1.mul_prod h4) (h2.mul_prod h3),integral_sub (h3.mul_prod h2) (h4.mul_prod h1),
    integral_sub (h4.const_mul _) (h3.const_mul _),integral_sub (h2.const_mul _) (h1.const_mul _)]
  simp only [integral_prod_mul,integral_const_mul,mcov,a,b,c,d]
  simp only [Pi.mul_apply]
  ring

def lawMean (P : Measure Ω) (L : Ω → Matrix ι k ℝ) := Matrix.of fun i a => ∫ s, L s i a ∂P
def lawC (P : Measure Ω) (L : Ω → Matrix ι k ℝ) (R : Ω → Matrix κ k ℝ) (a b : k) :=
  Matrix.of fun i j => mcov P (fun s => L s i a) (fun s => R s j b)
def lawRot (P : Measure Ω) (n : ℝ) (L : Ω → Matrix ι k ℝ) (s : Ω) := Arot n (lawMean P L) (L s)

private lemma skew_entry (X Y : Matrix ι k ℝ) (a b : k) :
    skewPart (Xᵀ * Y) a b = 1/2 * ∑ i, (X i a * Y i b - X i b * Y i a) := by
  simp [skewPart,Matrix.mul_apply,sum_sub_distrib,mul_comm]

private lemma bi_skew (L L' : Matrix ι k ℝ) (R R' : Matrix κ k ℝ) :
    frob (skewPart (Lᵀ * L')) (skewPart (Rᵀ * R')) =
    1/4 * ∑ a, ∑ b, ∑ i, ∑ j, (L i a*L' i b - L i b*L' i a)*(R j a*R' j b - R j b*R' j a) := by
  simp only [frob,skew_entry,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [← mul_sum, ← sum_mul]
  ring


private lemma int_four {μ : Measure Ω} (f : Ω → k → k → ι → κ → ℝ)
    (hi : ∀ a b i j, Integrable (fun s => f s a b i j) μ) :
    (∫ s, ∑ a, ∑ b, ∑ i, ∑ j, f s a b i j ∂μ) =
      ∑ a, ∑ b, ∑ i, ∑ j, ∫ s, f s a b i j ∂μ := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi a b i j]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hi a b i j]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi a b i j]
  exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi a b i j

def MatrixL2 (P : Measure Ω) (L : Ω → Matrix ι k ℝ) :=
  ∀ i a, MemLp (fun s => L s i a) 2 P

theorem skewdec_law {L : Ω → Matrix ι k ℝ} {R : Ω → Matrix κ k ℝ}
    (hl : MatrixL2 P L) (hr : MatrixL2 P R) {n p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    (∫ s, piSkew n p (L s.1) (L s.2) (R s.1) (R s.2) ∂P.prod P) =
      2 / √(n*p) * (∫ s, frob (lawRot P n L s) (lawRot P p R s) ∂P) +
      1 / (2*n*p) * ∑ a, ∑ b, (frob (lawC P L R a a) (lawC P L R b b) -
        frob (lawC P L R a b) (lawC P L R b a)) := by
  let X := fun i a s => L s i a
  let Y := fun j a s => R s j a
  let F := fun s a b i j => wedge (X i a) (X i b) s * wedge (Y j a) (Y j b) s
  let G := fun s a b i j => rotCoord P (X i a) (X i b) s * rotCoord P (Y j a) (Y j b) s
  have H := fun a b i j => moment_pair (hl i a) (hl i b) (hr j a) (hr j b)
  have he (s : Ω × Ω) : piSkew n p (L s.1) (L s.2) (R s.1) (R s.2) =
      (n⁻¹*(p⁻¹*(1/4))) * ∑ a, ∑ b, ∑ i, ∑ j, F s a b i j := by
    rw [piSkew,cg,cg,skewPart_smul,skewPart_smul,frob_smul_left,frob_smul_right,bi_skew]
    simp only [mul_assoc]; rfl
  have hg (s : Ω) : frob (lawRot P n L s) (lawRot P p R s) =
      ((√n)⁻¹*((√p)⁻¹*(1/4))) * ∑ a, ∑ b, ∑ i, ∑ j, G s a b i j := by
    rw [lawRot,lawRot,Arot,Arot,frob_smul_left,frob_smul_right,bi_skew]
    simp only [mul_assoc]; rfl
  simp_rw [he,hg,integral_const_mul]
  rw [int_four F (fun a b i j => (H a b i j).1),int_four G (fun a b i j => (H a b i j).2.1)]
  simp only [frob,lawC,Matrix.of_apply,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => ?_
  have e : (∫ s, F s a b i j ∂P.prod P) = 2 * (∫ s, G s a b i j ∂P) +
      2 * (mcov P (X i a) (Y j a) * mcov P (X i b) (Y j b) -
        mcov P (X i a) (Y j b) * mcov P (X i b) (Y j a)) := (H a b i j).2.2
  rw [e,Real.sqrt_mul hn.le]
  unfold X Y
  have := Real.sqrt_pos.mpr hn
  have := Real.sqrt_pos.mpr hp
  field_simp
  ring_nf
  <;> simp only [Real.sq_sqrt hn.le,Real.sq_sqrt hp.le]


variable {L : Ω → Matrix ι k ℝ} {R : Ω → Matrix κ k ℝ}

private lemma cent_entry (hl : MatrixL2 P L) (i : ι) (a : k) :
    MemLp (fun s => (L s - lawMean P L) i a) 2 P :=
  (hl i a).sub (memLp_const _)

private lemma cen_mcov {x y : Ω → ℝ} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    (∫ s, (x s - ∫ t, x t ∂P)*(y s - ∫ t, y t ∂P) ∂P) = mcov P x y := by
  have h1 := hx.integrable (by norm_num)
  have h2 := hy.integrable (by norm_num)
  have h3 : Integrable (fun s => x s * y s) P := hx.integrable_mul hy
  simp_rw [sub_mul,mul_sub]
  erw [integral_sub (h3.sub (h1.mul_const _)) ((h2.const_mul _).sub (integrable_const _))]
  simp only [Pi.sub_apply]
  rw [integral_sub h3 (h1.mul_const _),integral_sub (h2.const_mul _) (integrable_const _),
    integral_const_mul,integral_mul_const,integral_const,probReal_univ,one_smul]
  unfold mcov
  ring

def lawTrace (P : Measure Ω) (R : Ω → Matrix κ k ℝ) :=
  ∑ b, ∑ j, ∫ s, ((R s - lawMean P R) j b)^2 ∂P

private lemma lawC_le (hl : MatrixL2 P L) (hr : MatrixL2 P R) {lam : ℝ}
    (hlam : 0 ≤ lam) (hs : ∀ v : Matrix ι k ℝ, (∫ s, frob v (L s - lawMean P L)^2 ∂P) ≤ lam * frob v v) :
    ∑ a, ∑ b, frob (lawC P L R a b) (lawC P L R a b) ≤ lam * lawTrace P R := by
  rw [sum_comm]
  unfold lawTrace
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [frob,mul_sum]
  rw [show (∑ a, ∑ i, ∑ j, lawC P L R a b i j * lawC P L R a b i j) =
    ∑ j, ∑ i, ∑ a, lawC P L R a b i j * lawC P L R a b i j by
      rw [sum_comm]; simp_rw [show ∀ i, (∑ a, ∑ j, lawC P L R a b i j * lawC P L R a b i j) =
        ∑ j, ∑ a, lawC P L R a b i j * lawC P L R a b i j from fun _ => sum_comm]; rw [sum_comm]]
  refine sum_le_sum fun j _ => ?_
  let v : Matrix ι k ℝ := Matrix.of fun i a => lawC P L R a b i j
  let X := fun s => frob v (L s - lawMean P L)
  let Y := fun s => (R s - lawMean P R) j b
  have hx : MemLp X 2 P := memLp_finsetSum _ fun i _ =>
    memLp_finsetSum _ fun a _ => (cent_entry hl i a).const_mul (v i a)
  have hy : MemLp Y 2 P := cent_entry hr j b
  have he : (∫ s, X s * Y s ∂P) = frob v v := by
    simp only [X,frob,sum_mul,mul_assoc]
    have hi (i a) : Integrable (fun s => v i a * ((L s - lawMean P L) i a * Y s)) P :=
      ((cent_entry hl i a).integrable_mul hy).const_mul _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => hi i a]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun a _ => hi i a]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    exact congrArg (v i a * ·) (cen_mcov (hl i a) (hr j b))
  have h := GaussianComparison.Limit.sq_integral_mul_le' hx.integrable_sq hy.integrable_sq (hx.integrable_mul hy)
  rw [he] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (hs v) (integral_nonneg fun _ => sq_nonneg _))
  change frob v v ≤ lam * ∫ s, Y s ^ 2 ∂P
  have hy0 : 0 ≤ ∫ s, Y s ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  by_contra! hlt
  have hpos := (mul_nonneg hlam hy0).trans_lt hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hpos]

private lemma lawRot_mem (hl : MatrixL2 P L) (n : ℝ) :
    MatrixL2 P (lawRot P n L) := by
  intro a b
  simp only [lawRot,Arot,skew_entry,Matrix.smul_apply,smul_eq_mul]
  exact ((memLp_finsetSum _ fun i _ =>
    ((hl i b).const_mul _).sub ((hl i a).const_mul _)).const_mul _).const_mul _

private lemma law_frob_cs {X Y : Ω → Matrix k k ℝ} (hx : MatrixL2 P X) (hy : MatrixL2 P Y) :
    |∫ s, frob (X s) (Y s) ∂P| ≤
      √((∫ s, frob (X s) (X s) ∂P) * (∫ s, frob (Y s) (Y s) ∂P)) := by
  have hi {Z : Ω → Matrix k k ℝ} (hz : MatrixL2 P Z) :
      MemLp (fun s => √(frob (Z s) (Z s))) 2 P := by
    have hh : Integrable (fun s => frob (Z s) (Z s)) P :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hz i j).integrable_mul (hz i j)
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hh.aestronglyMeasurable)).mpr ?_
    simpa only [Real.sq_sqrt (frob_self_nonneg _)] using hh
  have hxy : Integrable (fun s => frob (X s) (Y s)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hx i j).integrable_mul (hy i j)
  have ht := GaussianComparison.Limit.sq_integral_mul_le' (hi hx).integrable_sq (hi hy).integrable_sq
    ((hi hx).integrable_mul (hi hy))
  simp only [Real.sq_sqrt (frob_self_nonneg _)] at ht
  exact abs_integral_le_integral_abs.trans ((integral_mono hxy.abs ((hi hx).integrable_mul (hi hy))
    (fun s => abs_frob_le _ _)).trans ((le_abs_self _).trans (abs_le_sqrt ht)))

def lawVar (P : Measure Ω) (n : ℝ) (L : Ω → Matrix ι k ℝ) :=
  ∫ s, frob (lawRot P n L s) (lawRot P n L s) ∂P

theorem skewdec_law_bound (hl : MatrixL2 P L) (hr : MatrixL2 P R)
    {n p lam : ℝ} (hn : 0 < n) (hp : 0 < p) (hlam : 0 ≤ lam)
    (hs : ∀ v : Matrix ι k ℝ, (∫ s, frob v (L s - lawMean P L)^2 ∂P) ≤ lam * frob v v) :
    n/2 * |∫ s, piSkew n p (L s.1) (L s.2) (R s.1) (R s.2) ∂P.prod P| ≤
    √(n/p) * √(lawVar P n L * lawVar P p R) + (Fintype.card k + 1)/(4*p)*lam*lawTrace P R := by
  have h1 := law_frob_cs (lawRot_mem hl n) (lawRot_mem hr p)
  have h2 := (cross_le (lawC P L R)).trans (mul_le_mul_of_nonneg_left
    (lawC_le hl hr hlam hs) (by positivity))
  rw [skewdec_law hl hr hn hp]
  have h3 := mul_le_mul_of_nonneg_left (abs_add_le
    (2 / √(n*p) * (∫ s, frob (lawRot P n L s) (lawRot P p R s) ∂P))
    (1/(2*n*p) * ∑ a, ∑ b, (frob (lawC P L R a a) (lawC P L R b b) -
      frob (lawC P L R a b) (lawC P L R b a)))) (half_pos hn).le
  refine h3.trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2 / √(n*p)),
    abs_of_pos (by positivity : 0 < 1 / (2*n*p))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))) (half_pos hn).le).trans (le_of_eq ?_)
  rw [mul_add,← mul_assoc,show n/2 * (2/√(n*p)) = √(n/p) by
    rw [sqrt_mul hn.le,sqrt_div hn.le]
    have := Real.sqrt_pos.mpr hn
    have := Real.sqrt_pos.mpr hp
    field_simp
    nlinarith [Real.sq_sqrt hn.le]]
  unfold lawVar
  congr 1
  field_simp
  <;> ring

theorem lawRot_mean_zero (hl : MatrixL2 P L) (n : ℝ) (a b : k) :
    (∫ s, lawRot P n L s a b ∂P) = 0 := by
  simp only [lawRot,Arot,skew_entry,Matrix.smul_apply,smul_eq_mul,integral_const_mul]
  have hi := fun i a => (hl i a).integrable (by norm_num)
  erw [integral_finsetSum _ fun i _ =>
    ((hi i b).const_mul (lawMean P L i a)).sub ((hi i a).const_mul (lawMean P L i b))]
  have e (i : ι) : (∫ s, lawMean P L i a * L s i b - lawMean P L i b * L s i a ∂P) = 0 := by
    rw [integral_sub ((hi i b).const_mul _) ((hi i a).const_mul _),
      integral_const_mul,integral_const_mul]
    simp [lawMean,mul_comm]
  simp only [Pi.sub_apply,e,sum_const_zero,mul_zero]
end GaussianComparison.Static
