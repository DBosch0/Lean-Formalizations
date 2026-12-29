import GaussianComparison.Cascade.IsingClip

/-! The depth-zero comparison by single crossing of the two spin responses. -/
open MeasureTheory Real Finset Matrix
noncomputable section
namespace GaussianComparison.Cascade.Ising

/-- Two increasing responses with equal means and a single crossing
are ordered in second moment. -/
theorem crossing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → ℝ) (m : ℝ → ℝ) (hm : Monotone m)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (u v : Ω → ℝ) (hu : ∀ w, u w = m (a*Z w+c)) (hv : ∀ w, v w = m (b*Z w+d))
    (iu : Integrable u P) (iv : Integrable v P)
    (iu2 : Integrable (fun w => u w ^ 2) P) (iv2 : Integrable (fun w => v w ^ 2) P)
    (he : ∫ w, u w ∂P = ∫ w, v w ∂P) :
    (∫ w, u w ^ 2 ∂P) ≤ ∫ w, v w ^ 2 ∂P := by
  let t := (c-d)/(b-a)
  have et : a*t+c = b*t+d := by
    have := div_mul_cancel₀ (c-d) (sub_ne_zero.mpr hab.ne')
    unfold t; linarith
  let k := m (a*t+c)
  have hp (w) : 0 ≤ (v w-u w)*(v w+u w-2*k) := by
    rw [hu,hv]; unfold k
    rcases le_total (Z w) t with h|h
    · have h1 := hm (show b*Z w+d ≤ a*Z w+c by nlinarith)
      have h2 := hm (show a*Z w+c ≤ a*t+c by nlinarith)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (by linarith)
    · have h1 := hm (show a*Z w+c ≤ b*Z w+d by nlinarith)
      have h2 := hm (show a*t+c ≤ a*Z w+c by nlinarith)
      exact mul_nonneg (sub_nonneg.mpr h1) (by linarith)
  have h := integral_mono (iu2.sub (iu.const_mul (2*k))) (iv2.sub (iv.const_mul (2*k)))
    (fun w => by simp only [Pi.sub_apply]; nlinarith [hp w])
  simp only [Pi.sub_apply] at h
  rw [integral_sub iu2 (iu.const_mul _),integral_sub iv2 (iv.const_mul _),
    integral_const_mul,integral_const_mul,he] at h
  linarith only [h]

abbrev Root := Branch (Fin 1 → ℝ) 0
abbrev rootLaw := brLaw (gK 1) 0
def response (t : ℝ) := (exp t-1)/(exp t+1)

lemma response_mono : Monotone response := by
  intro a b h
  exact (div_le_div_iff₀ (by positivity : 0 < exp a + 1) (by positivity : 0 < exp b + 1)).mpr
    (by linarith [exp_le_exp.mpr h])

def opt (ν : Field) (r : ℕ) (x : ℕ → ℝ) :=
  Classical.epsilon (IsFstar Vpm mupm ν (stp r (grid r x)))

def spin (ν : Field) (x : ℕ → ℝ) (ω : Root) :=
  av (muM mupm) (Hq Vpm (opt ν 0 x) (grid 0 x)) (fun w => Vpm w.2 0) ω

variable {x y : ℕ → ℝ} {ν : Field}

lemma level_eq (h : ∀ i ≤ r, x i = y i) : level ν r x = level ν r y := by
  have e : grid r x = grid r y := by
    funext i; simp only [grid,h _ (min_le_right i r)]
  unfold level; rw [e]

lemma spin_eq (ν : Field) (hx : x ∈ Mono1 0) (ω : Root) :
    spin ν x ω = response (2 * √2 * √(x 0) * ω 0 0 + (opt ν 0 x 1 - opt ν 0 x 0)) := by
  let f := opt ν 0 x
  let q := grid 0 x
  let H := Hq (r := 0) Vpm f q ω
  have hw : wq q ω 0 = √(x 0) * ω 0 0 := by
    rw [wq_one (mono_grid hx)]
    simp [dq,qs,grid]
  have h : H 1 - H 0 = 2 * √2 * √(x 0) * ω 0 0 + (f 1 - f 0) := by
    simp [H,Hq,Vpm,dotProduct,mulVec,hw]; ring
  change _ = response (2 * √2 * √(x 0) * ω 0 0 + (f 1 - f 0))
  rw [← h,response,Real.exp_sub,spin,av_muM (fun i => (finSet_pm.pos i).le),Fin.sum_univ_two,Fin.sum_univ_two]
  change ((1/2)*exp (H 0)*(-1) + (1/2)*exp (H 1)*1) /
    ((1/2)*exp (H 0) + (1/2)*exp (H 1)) = _
  field_simp
  ring

lemma opt_mean {r : ℕ} (hν : IntType ν) (hx : x ∈ Mono1 r) :
    nuR Vpm mupm r (grid r x) (opt ν r x) (fun i => Vpm i 0) = ν 1 - ν 0 := by
  have hq := stp_QP (mono_grid hx)
  let f := opt ν r x
  have hf : IsFstar Vpm mupm ν (stp r (grid r x)) f := dgnu_isFstar finSet_pm unitV_pm hq hν
  have hv := gnu_eq_val finSet_pm unitV_pm hq hν.1 hf
  have h1 := (((lem_gtype_b finSet_pm unitV_pm f hq).2 ν hν.1).2).mp (by rw [hv,valF]; ring)
  rw [nuR_eq_sum finSet_pm unitV_pm]
  have hh (i) := (congrFun h1 i).trans (Cav.nuStar_stp finSet_pm unitV_pm f (mono_grid hx) i)
  change ∑ i, Vpm i 0 * nuR Vpm mupm r (grid r x) f (ind i) = _
  simp_rw [← hh]
  simp [Fin.sum_univ_two,Vpm]; ring

lemma spin_mean (hν : IntType ν) (hx : x ∈ Mono1 0) :
    (∫ ω, spin ν x ω ∂rootLaw) = ν 1 - ν 0 := by
  simpa only [nuR,tlt,spin,show Icc 1 (0:ℕ) = ∅ by decide,prod_empty,one_mul] using opt_mean hν hx

lemma level_zero (ν : Field) (x : ℕ → ℝ) :
    level ν 0 x 0 = ∫ ω, spin ν x ω ^ 2 ∂rootLaw := by
  have he (ω ω' : Root) : spl ω ω' 0 = ω := by
    funext i; simp [spl]
  have : IsProbabilityMeasure rootLaw := by unfold rootLaw brLaw; infer_instance
  unfold level dpsiStep lev condPair condB
  simp only [of_apply,show Icc 1 (0:ℕ) = ∅ by decide,prod_empty,one_mul,he,Ioc_self,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_mul_const]
  simp only [pow_two]; rfl

lemma spin_int (ν : Field) (hx : x ∈ Mono1 0) :
    Integrable (spin ν x) rootLaw ∧ Integrable (fun ω => spin ν x ω ^ 2) rootLaw := by
  have : IsProbabilityMeasure rootLaw := by unfold rootLaw brLaw; infer_instance
  have hm : Measurable (spin ν x) := by
    rw [funext (spin_eq ν hx)]
    unfold response; fun_prop
  have h (ω : Root) : |spin ν x ω| ≤ 2 := by
    have := av_abs_le finSet_pm unitV_pm (grid 0 x) (opt ν 0 x) (fun i => Vpm i 0) ω
    rw [show (∑ i, |Vpm i 0|) = 2 by norm_num [Fin.sum_univ_two,Vpm]] at this
    exact this
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ h),
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_eq_abs,abs_pow]
  nlinarith [h ω,abs_nonneg (spin ν x ω)]

theorem shift_zero (hν : IntType ν) (hx : x ∈ Mono1 0) (hy : y ∈ Mono1 0) (he : x 0 ≤ y 0) :
    level ν 0 x 0 ≤ level ν 0 y 0 := by
  rcases he.eq_or_lt with h|h
  · rw [level_eq (ν := ν) (x := x) (y := y) (r := 0) (fun i hi => by rw [Nat.eq_zero_of_le_zero hi];exact h)]
  rw [level_zero,level_zero]
  have hi := spin_int ν hx
  have hj := spin_int ν hy
  exact crossing (fun ω : Root => ω 0 0) response response_mono
    (by positivity : 0 ≤ 2 * √2 * √(x 0))
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx.1 h) (by positivity))
    _ _ (spin_eq ν hx) (spin_eq ν hy) hi.1 hj.1 hi.2 hj.2 ((spin_mean hν hx).trans (spin_mean hν hy).symm)

theorem comparison_zero : ComparisonAt 0 := by
  intro ν hν x y hx hy i hi hp _
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact shift_zero hν hy hx (sub_pos.mp hp).le

/-- Fixed type convexity on constant scalar paths, including zero variance. -/
theorem constant_convex (hν : IntType ν) :
    ConvexOn ℝ (Set.Ici (0:ℝ)) (fun v => gnu Vpm mupm ν (fun _ => Matrix.of fun _ _ => v)) := by
  refine ⟨convex_Ici _,fun a ha b hb x y hx hy hxy => ?_⟩
  have h := interpolate comparison_zero hν (x := fun _ => a) (y := fun _ => b)
    ⟨ha,fun _ _ => le_rfl⟩ ⟨hb,fun _ _ => le_rfl⟩ (t := y) ⟨hy,by linarith⟩
  rw [show 1-y = x by linarith] at h
  exact h

end GaussianComparison.Cascade.Ising
