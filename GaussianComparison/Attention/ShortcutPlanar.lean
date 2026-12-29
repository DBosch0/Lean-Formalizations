import GaussianComparison.Attention.ShortcutModulus
import GaussianComparison.Attention.ShortcutResponse

/-! Paper VII, Theorem 6.1. Sixth moments uniformly on the teacher-position plane. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

def planeEnvelope (z : Quad) :=
  3*((z.1.1^2+z.2.1^2+1)+(z.1.2^2+z.2.2^2+1))

theorem plane_regular : Regular planeEnvelope := by
  obtain ⟨a,b,c,d⟩ := coord_regular
  exact (constantMom _ 3).times ((((a.powers 2).plus (c.powers 2)).plus (constantMom _ 1)).plus
    (((b.powers 2).plus (d.powers 2)).plus (constantMom _ 1)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v h y : E} {n : ℕ}

def OnPlane (u v y : E) := y = ⟪u,y⟫_ℝ • u + ⟪v,y⟫_ℝ • v

theorem plane_token (ha : Axes u v) (hy : OnPlane u v y) (hh : ‖h‖ ≤ 1) (x : E) :
    ⟪(1/2:ℝ) • x+h,y⟫_ℝ^2 ≤ 3*(field u x^2+field v x^2+1)*‖y‖^2 := by
  have he : ⟪(1/2:ℝ) • x+h,y⟫_ℝ =
      field u x * ⟪u,y⟫_ℝ + field v x * ⟪v,y⟫_ℝ + ⟪h,y⟫_ℝ := by
    rw [inner_add_left]
    congr 1
    conv_lhs => rhs; rw [show y = _ from hy]
    simp only [field,innerSL_apply_apply,inner_add_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_comm x u,real_inner_comm x v]
    ring
  have ht {a : E} (ha' : ‖a‖ ≤ 1) : ⟪a,y⟫_ℝ^2 ≤ ‖y‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ha')) 2
  have h₁ (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    linarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  rw [he]
  apply (h₁ _ _ _).trans
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (ht ha.unitU.le) (sq_nonneg (field u x)),
    mul_le_mul_of_nonneg_left (ht ha.unitV.le) (sq_nonneg (field v x)),ht hh]

theorem plane_pair (ha : Axes u v) (hy : OnPlane u v y) (hh : ‖h‖ ≤ 1) (D : ℝ) (x : E × E) :
    fieldSize (gaussianExample v D x) h y ^ 6 ≤ planeEnvelope (twoFields u v x)^3*‖y‖^6 := by
  rw [show (6:ℕ) = 2*3 by decide,pow_mul,field_sq,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by unfold pairFieldsSq; positivity)
  have hs := plane_token ha hy (show ‖-h‖ ≤ 1 by simpa using hh) x.2
  simp only [pairFieldsSq,gaussianExample,planeEnvelope,twoFields,readPair,sub_eq_add_neg]
  linarith only [plane_token ha hy hh x.1,hs]

def sixthMean := ∫ z, planeEnvelope z ^ 3 ∂fourLaw
def sixthBound := √(|sixthMean|+1)

theorem sixth_of_average (ha : Axes u v) (hy : OnPlane u v y) (hh : ‖h‖ ≤ 1) (D : ℝ)
    (X : TrainingPairs E n) (hn : 0 < n)
    (hx : |average (fun z => planeEnvelope z ^ 3) (twoFields u v ∘ X) - sixthMean| ≤ 1) :
    SixthControl (sampleDesign v D X) h y sixthBound := by
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => plane_pair ha hy hh D (X i)).trans
  have h : average (fun z => planeEnvelope z ^ 3) (twoFields u v ∘ X) ≤ |sixthMean|+1 := by
    linarith [(abs_le.mp hx).2,le_abs_self sixthMean]
  simp only [average,Function.comp_apply] at h
  rw [div_le_iff₀ (by positivity)] at h
  rw [← Finset.sum_mul,sixthBound,mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖y‖^6)]


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem planar_average_tail (ha : Axes u v) {f : Response} (hf : Regular f)
    (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    (sampleLaw (tokenLaw E) n).real
      {X | ε < |average f (twoFields u v ∘ X) - ∫ z, f z ∂fourLaw|} ≤
      Var[f;fourLaw]/((n:ℝ)*ε^2) := by
  let S := {Y : Fin n → Quad | ε < |average f Y - ∫ z, f z ∂fourLaw|}
  have hs : MeasurableSet S := by
    have hc := hf.cont
    refine measurableSet_lt measurable_const ?_
    unfold average
    exact (((Finset.measurable_fun_sum _ (fun i _ => hc.measurable.comp (measurable_pi_apply i))).div_const _).sub measurable_const).abs
  have hm := measurePreserving_pi (fun _ : Fin n => tokenLaw E) (fun _ => fourLaw)
    (fun _ => twoFields_law ha)
  have h := average_tail (ι := Unit) (F := fun _ => f)
    (fun _ => hf.lp 2 (by norm_num)) hn he (A := S)
    (fun _ hy hc => (not_lt_of_ge (hc ())) hy)
  simp only [Fintype.sum_unique] at h
  exact le_of_eq_of_le (congrArg ENNReal.toReal (hm.measure_preimage hs.nullMeasurableSet)) h

variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {U V : ∀ d, F d} {N : ℕ → ℕ}

theorem planar_average_limit (ha : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hn : Tendsto N atTop atTop) {f : Response} (hf : Regular f)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ε < |average f (twoFields (U d) (V d) ∘ X) - ∫ z, f z ∂fourLaw|})
      atTop (𝓝 0) := by
  have ht : Tendsto (fun d => (N d:ℝ)*ε^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (by positivity)
  have hg := tendsto_const_nhds (x := Var[f;fourLaw]) |>.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [ha,hn.eventually (eventually_gt_atTop 0)] with d h h'
  exact planar_average_tail h hf h' he

theorem sixth_probability (ha : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hn : Tendsto N atTop atTop) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ ∀ h y, ‖h‖ ≤ 1 → OnPlane (U d) (V d) y →
        SixthControl (sampleDesign (V d) d X) h y sixthBound}) atTop (𝓝 0) := by
  have hg := planar_average_limit ha hn (plane_regular.powers 3) zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [ha,hn.eventually (eventually_gt_atTop 0)] with d h h'
  refine measureReal_mono ?_
  intro X hx
  exact lt_of_not_ge fun he => hx fun _ _ hh hy => sixth_of_average h hy hh d X h' he


theorem positive_sample_limit {α : ℝ} (ha : 0 < α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) : Tendsto N atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have ht : Tendsto (fun d : ℕ => α/2*(d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (k:ℝ)),
    hN.eventually (lt_mem_nhds (half_lt_self ha)),eventually_gt_atTop 0] with d h₁ h₂ hd
  have h₃ := (lt_div_iff₀ (show (0:ℝ) < d by positivity)).mp h₂
  exact_mod_cast (show (k:ℝ) ≤ N d from le_trans h₁ h₃.le)

def PlanarControls (X : Fin n → Example E) (u v : E) (C : ℝ) :=
  (∀ i, validPair (X i)) ∧ ∀ h, ‖h‖ ≤ 1 → StackControl X h C ∧
    ∀ y, OnPlane u v y → SixthControl X h y sixthBound

theorem planar_controls {α B : ℝ} (ha : 0 < α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hd : ∀ᶠ d in atTop, Module.finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (U d) (V d)) (hb : 3/2*(√α+1)^2 < α*B) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ PlanarControls (sampleDesign (V d) d X) (U d) (V d) (√(2*B+4))})
      atTop (𝓝 0) := by
  have hn : ∀ᶠ d in atTop, (N d:ℝ) ≤ (α+1)*d := by
    filter_upwards [hN.eventually (gt_mem_nhds (show α < α+1 by linarith)),
      eventually_gt_atTop 0] with d h hd'
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < d)).mp h).le
  have h := (gram_probability hd (by linarith : 0 < α+1) hn
    (by norm_num : (0:ℝ) < 0.002) (by norm_num)).add
      ((design_probability V hd ha hN hb).add (sixth_probability hv (positive_sample_limit ha hN)))
  rw [add_zero,add_zero] at h
  have hp : 0 < B := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hb) ha.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards with d
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  intro X hx
  by_contra hf
  simp only [Set.mem_union,Set.mem_ofPred_eq] at hf
  push Not at hf
  apply hx
  constructor
  · intro i
    have ht := design_teacher (V d) (Nat.cast_nonneg d) X i
    refine ⟨⟨ht.1,?_⟩,ht.2⟩
    change gramWeight d (X i) ≤ 0.501
    linarith [(abs_le.mp (hf.1 i)).2]
  · intro h hh
    refine ⟨?_,fun y hy => hf.2.2 h y hh hy⟩
    intro z
    simp only [field_sq,mul_pow,sq_sqrt (by positivity : 0 ≤ 2*B+4)]
    rw [← mul_assoc]
    exact shifted_design hf.2.1 hh z


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem PlanarControls.modulus [NeZero n] {X : Fin n → Example E} {C : ℝ}
    (hx : PlanarControls X u v C) (hc : 0 ≤ C) {t R : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hh : ‖h‖ ≤ 1) (hy : OnPlane u v y) (hr : ‖y‖ ≤ R) {w : E}
    (hw : ‖w-y‖ ≤ t^2*‖y‖) (ρ : ℝ) :
    ‖update X ρ h w-update X ρ h y‖ ≤
      (|1-2*ρ|+4*modConst C sixthBound R*C)*t*‖y‖ :=
  update_modulus hx.1 hc (sqrt_nonneg _) ht ht' hr hw
    (hx.2 h hh).1 ((hx.2 h hh).2 _ hy) ρ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cone_scale {C R b K : ℝ} (hc : 0 ≤ C) (hb : 0 < b) (hk : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      (m : ℕ) [NeZero m] (X : Fin m → Example G)
      (a v' h' : G) (P : G →L[ℝ] G) (ρ : ℝ), PlanarControls X a v' C → ‖h'‖ ≤ 1 →
      (∀ z, P (P z) = P z) → ‖P‖ ≤ 1 → (∀ y, P y = 0 → OnPlane a v' y) →
      |1-2*ρ| ≤ K →
      (∀ y, 0 < ‖y‖ → ‖y‖ ≤ R → P y = 0 → b*‖y‖ ≤ ‖P (update X ρ h' y)‖) →
      ConeLeak P (update X ρ h') R η := by
  let L := K+4*modConst C sixthBound R*C
  have hL : 0 ≤ L := add_nonneg hk (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) hc)
  let t := min 1 (b/2/(L+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have hs : t*(L+1) ≤ b/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t^2/2,by positivity,?_⟩
  intro G _ _ m _ X a v' h' P ρ hx hh hid hp hy hρ hf
  apply empirical_cone hx.1 hid hp hc (sqrt_nonneg _) ht.le ht' (hx.2 h' hh).1
    (fun y h => (hx.2 h' hh).2 y (hy y h)) _ _ hf
  · nlinarith [mul_nonneg ht.le hL]
  · have he : |1-2*ρ|+4*modConst C sixthBound R*C ≤ L+1 := by unfold L; linarith
    exact (mul_le_mul_of_nonneg_right he ht.le).trans ((mul_comm _ _).le.trans hs)

end
end GaussianComparison.Attention.Shortcut
