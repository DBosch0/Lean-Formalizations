import GaussianComparison.Cascade.IsingTree
/-! Backward propagation of the mean and level-square observable. -/
open MeasureTheory Real
noncomputable section
namespace GaussianComparison.Cascade.Ising

lemma Shape.meas {g : ℝ → Point} (h : Shape g) : Measurable g := by
  have ha := h.mono.measurable
  have hb : Monotone (fun x => 2*(g x).1+(g x).2) := by
    intro x y he; dsimp; linarith [(abs_le.mp (h.inc x y he)).1]
  have hc : Measurable fun x => (g x).2 := by
    have he : Measurable (fun x => 2*(g x).1+(g x).2 - 2*(g x).1) := hb.measurable.sub ((measurable_const (a := (2 : ℝ))).mul ha)
    simpa only [add_sub_cancel_left] using he
  exact ha.prodMk hc

def Same (r : ℕ) (q b : Grid) := ∀ j, 1 ≤ j → j ≤ r → sd q j = sd b j

structure Curve (r i j : ℕ) (q : Grid) where
  L : ℝ → ℝ
  m : ℝ → ℝ
  v : ℝ → ℝ
  shape : Shape fun t => (m t,v t)
  logZ : ∀ b, MonoT r b → Same r q b → ∀ f (ω : Tree r),
    part r b f j ω = L (state b f j ω) + offset r b f
  mean : ∀ b, MonoT r b → Same r q b → ∀ f (ω : Tree r),
    meanAt r b f j ω = m (state b f j ω)
  value : j ≤ i → ∀ b, MonoT r b → Same r q b → ∀ f (ω : Tree r),
    sqAt r b f i j ω = v (state b f j ω)
  bound : ∀ t, |m t| ≤ 1 ∧ |v t| ≤ 1

variable {r i j : ℕ} {q : Grid}

private lemma response_bound (x : ℝ) : |response (2*x)| ≤ 1 := by
  rw [response,abs_div,abs_of_pos (by positivity : 0 < exp _ + 1)]
  exact (div_le_iff₀ (by positivity)).mpr (abs_le.mpr ⟨by linarith [exp_pos (2*x)],by linarith⟩)

def lastCurve (q : Grid) (hi : i ≤ r) : Curve r i r q where
  L := fun x => log (cosh x)
  m := fun x => response (2*x)
  v := fun x => response (2*x)^2
  shape := Shape.square (fun _ _ h => response_mono (mul_le_mul_of_nonneg_left h (by norm_num))) response_bound
  logZ b hb _ f ω := by rw [part,Nat.sub_self,Xrec];exact (leaf_values hb f ω).1
  mean b hb _ f ω := by rw [meanAt,dcond_top _ _ marks];exact (leaf_values hb f ω).2
  value h b hb _ f ω := by
    obtain rfl := le_antisymm hi h
    rw [sq_same f le_rfl,meanAt,dcond_top _ _ marks,(leaf_values hb f ω).2]
  bound t := ⟨response_bound t,by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (response_bound t) 2⟩

private lemma next_part (b : Grid) (f : Field) (hj : j+1 ≤ r) (ω : Tree r) :
    part r b f j ω = (zt r (j+1))⁻¹ * log (∫ z, exp (zt r (j+1) *
      part r b f (j+1) (Function.update ω ⟨j+1,by omega⟩ z)) ∂normal) := by
  unfold part
  rw [show r-j = r-(j+1)+1 by omega]
  exact xrec_depth _ (Nat.succ_pos j) hj _

private lemma tilt_shift (F G : Mark → ℝ) (c : ℝ) :
    (∫ z, F z ∂normal.tilted (fun z => G z+c)) = ∫ z, F z ∂normal.tilted G := by
  rw [integral_tilted,integral_tilted]
  simp_rw [exp_add,integral_mul_const,mul_div_mul_right _ _ (exp_pos c).ne']

variable (C : Curve r i (j+1) q) (hj : j+1 ≤ r)
include hj
private lemma step_part_eq {b : Grid} (hb : MonoT r b) (he : Same r q b) (f : Field)
    (ω : Tree r) (z : Mark) :
    zt r (j+1) * part r b f (j+1) (Function.update ω ⟨j+1,by omega⟩ z) =
    zt r (j+1) * C.L (state b f j ω + sd q (j+1)*z 0) + zt r (j+1) * offset r b f := by
  rw [C.logZ b hb he,state_step b f hj,← he _ (Nat.succ_pos j) hj,mul_add]

lemma step_int (hq : MonoT r q) (x : ℝ) :
    Integrable (fun z : Mark => exp (zt r (j+1)*C.L (x + sd q (j+1)*z 0))) normal := by
  let f : Field := ![-x,x]
  have e : state q f j (0 : Tree r) = x := by simp [state,center,f]
  obtain ⟨_,hk,hL⟩ := leaf_lip r q f
  have h := (hL.xrec hk marks (r-(j+1)) (Nat.sub_le _ _)).integrable_exp_update hk marks
    (zt r (j+1)) 0 ⟨j+1,by omega⟩ 0
  change Integrable (fun z => exp (zt r (j+1)*part r q f (j+1)
    (Function.update (0 : Tree r) ⟨j+1,by omega⟩ z))) normal at h
  simp_rw [step_part_eq C hj hq (fun _ _ _ => rfl) f 0,e,exp_add] at h
  exact (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (exp_pos _).ne') _).mp h

lemma back_log (hq : MonoT r q) {b : Grid} (hb : MonoT r b) (he : Same r q b)
    (f : Field) (ω : Tree r) :
    part r b f j ω = (zt r (j+1))⁻¹ * log (∫ z : Mark, exp (zt r (j+1)*
      C.L (state b f j ω + sd q (j+1)*z 0)) ∂normal) + offset r b f := by
  rw [next_part b f hj]
  simp_rw [step_part_eq C hj hb he,exp_add,integral_mul_const]
  rw [log_mul (integral_exp_pos (step_int C hj hq _)).ne' (exp_pos _).ne',log_exp,mul_add,
    inv_mul_cancel_left₀ (zt_pos (Nat.succ_pos j)).ne']

lemma back_obs {b : Grid} (hb : MonoT r b) (he : Same r q b)
    (f : Field) (ω : Tree r) {g : Tree r → ℝ} (hg : OB 1 g) (a : ℝ → ℝ)
    (ha : ∀ w, dcond (gK 1) (leaf r b f) (j+1) g w = a (state b f (j+1) w)) :
    dcond (gK 1) (leaf r b f) j g ω =
      tilt (sd q (j+1)) (fun t => zt r (j+1)*C.L t) a (state b f j ω) := by
  rw [cond_next f hg hj]
  simp_rw [step_part_eq C hj hb he,ha,state_step b f hj,← he _ (Nat.succ_pos j) hj]
  exact tilt_shift _ _ _

private lemma tilt_bound (hq : MonoT r q) {a : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1) (x : ℝ) :
    |tilt (sd q (j+1)) (fun t => zt r (j+1)*C.L t) a x| ≤ 1 := by
  let μ := normal.tilted (fun z => zt r (j+1)*C.L (x+sd q (j+1)*z 0))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (step_int C hj hq x)
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => a (x+sd q (j+1)*z 0)) (C := 1) (ae_of_all _ fun z => (norm_eq_abs _).trans_le (ha _))
  simp only [probReal_univ,mul_one,norm_eq_abs] at hb
  exact hb

include C in
theorem back (hq : MonoT r q) (hi : i ≤ r) : Nonempty (Curve r i j q) := by
  let A := tilt (sd q (j+1)) (fun t => zt r (j+1)*C.L t)
  let m := A C.m
  let v := A C.v
  let L := fun x => (zt r (j+1))⁻¹ * log (∫ z : Mark, exp (zt r (j+1)*
      C.L (x + sd q (j+1)*z 0)) ∂normal)
  have hsh : Shape fun x => (m x,v x) := C.shape.gaussian (σ := sd q (j+1))
    (L := fun t => zt r (j+1)*C.L t) (by unfold sd; positivity) (step_int C hj hq)
    C.shape.meas C.bound
  have hM (b : Grid) (hb : MonoT r b) (he : Same r q b) (f : Field) (ω : Tree r) :
      meanAt r b f j ω = m (state b f j ω) :=
    back_obs C hj hb he f ω (sign_ob r hb f) C.m (C.mean b hb he f)
  have bm : ∀ x, |m x| ≤ 1 := tilt_bound C hj hq (fun x => (C.bound x).1)
  have hl := fun b => back_log C hj hq (b := b)
  by_cases e : j+1 ≤ i
  · refine ⟨⟨L,m,v,hsh,hl,hM,fun _ b hb he f ω => ?_,fun x => ⟨bm x,?_⟩⟩⟩
    · exact back_obs C hj hb he f ω (square_ob hb f hi) C.v (C.value e b hb he f)
    · exact tilt_bound C hj hq (a := C.v) (fun x => (C.bound x).2) x
  refine ⟨⟨L,m,(fun x => m x ^ 2),Shape.square hsh.mono bm,hl,hM,?_,?_⟩⟩
  · intro h b hb he f ω
    obtain rfl : i = j := by omega
    rw [sq_same f hi,hM b hb he]
  · intro t
    exact ⟨bm t,by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (bm t) 2⟩

omit hj in
theorem curve_exists (hq : MonoT r q) (hi : i ≤ r) (l : ℕ) (hl : l ≤ r) :
    Nonempty (Curve r i l q) := by
  induction hl using Nat.decreasingInduction with
  | self => exact ⟨lastCurve q hi⟩
  | of_succ j hj ih =>
    obtain ⟨D⟩ := ih
    exact back D hj hq hi

end GaussianComparison.Cascade.Ising
