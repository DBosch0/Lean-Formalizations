import GaussianComparison.Attention.ShortcutStack

/-! Paper VII, Theorem 6.1. Uniform stack and radius estimates and cone consequences. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem shifted_design {X : Fin n → Example E} {B : ℝ} (hx : DesignBound X B)
    {h : E} (hh : ‖h‖ ≤ 1) (w : E) :
    ∑ i, pairFieldsSq (X i) h w ≤ n*(2*B+4)*‖w‖^2 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm h w).trans (mul_le_of_le_one_left (norm_nonneg _) hh)) 2
  rw [sq_abs] at ht
  have hi (i : Fin n) :
      pairFieldsSq (X i) h w ≤ 2*pairEnergy (X i) w + 4*‖w‖^2 := by
    simp only [pairFieldsSq,pairEnergy,inner_add_left,inner_sub_left]
    linarith only [ht,sq_nonneg (⟪(X i).x,w⟫_ℝ-⟪h,w⟫_ℝ),
      sq_nonneg (⟪(X i).y,w⟫_ℝ+⟪h,w⟫_ℝ),sq_nonneg ⟪(X i).p,w⟫_ℝ]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hx w]

theorem fixed_radius [NeZero n] {X : Fin n → Example E} (hx : ∀ i, teacherPair (X i))
    {K : ℝ} (hk : ∀ i, (X i).k ≤ K) {ρ : ℝ} {u w : E} (hw : update X ρ u w = w) :
    ρ*‖w‖^2 ≤ 4*K := by
  have hr := update_radial hx ρ u w
  rw [hw,sub_self,inner_zero_left] at hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hb : radialConstant X ≤ 8*K := by
    rw [radialConstant,Fintype.card_fin,inv_mul_le_iff₀ hp]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hk i)
        (by norm_num : (0:ℝ) ≤ 8))
  linarith

def ConeLeak (P : E →L[ℝ] E) (D : E → E) (R η : ℝ) : Prop :=
  ∀ w, 0 < ‖w‖ → ‖w‖ ≤ R → ‖P w‖ ≤ η*‖w‖ → 2*η*‖w‖ ≤ ‖P (D w)‖

theorem cone_fixed {P : E →L[ℝ] E} {D : E → E} {R η : ℝ}
    (hl : ConeLeak P D R η) (he : 0 < η) {w : E} (hr : ‖w‖ ≤ R)
    (hw : D w = w) (hn : w ≠ 0) : η*‖w‖ < ‖P w‖ := by
  have hp := norm_pos_iff.mpr hn
  by_contra! h
  have ht := hl w hp hr h
  rw [hw] at ht
  linarith [mul_pos he hp]

theorem cone_distance {P : E →L[ℝ] E} {D : E → E} {R η : ℝ}
    (hl : ConeLeak P D R η) (he : 0 < η) (hp : ‖P‖ ≤ 1)
    {w z : E} (hz : P z = 0) (hr : ‖w‖ ≤ R) (hw : D w = w) :
    η/(1+η)*‖z‖ ≤ dist w z := by
  have hs : η*‖w‖ ≤ ‖P w‖ := by
    by_cases h : w = 0
    · simp [h]
    exact (cone_fixed hl he hr hw h).le
  have ha := (P.le_opNorm (w-z)).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  rw [map_sub,hz,sub_zero] at ha
  rw [dist_eq_norm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hb := norm_sub_norm_le z w
  rw [norm_sub_rev] at hb
  linarith [mul_le_mul_of_nonneg_left hb he.le]


def ConeBounds (X : Fin n → Example E) (ρ B R : ℝ) : Prop :=
  (∀ h w : E, ‖h‖ ≤ 1 → ∑ i, pairFieldsSq (X i) h w ≤ n*(2*B+4)*‖w‖^2) ∧
  (∀ h w : E, update X ρ h w = w → ‖w‖ ≤ R)

theorem gaussian_cone_bounds {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    (v : ∀ d, F d) {N : ℕ → ℕ} {α reg B R : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (ha : 0 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hb : 3/2*(√α+1)^2 < α*B) (hreg : 0 < reg) (hr : 0 < R)
    (hR : 2*α < reg*R^2) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ ConeBounds (sampleDesign (v d) d X) (reg*d/N d) B R}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hε',hεR⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (2+2*ε)*α < reg*R^2 := by
    have h : Continuous (fun t : ℝ => (2+2*t)*α) := by fun_prop
    have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ 1 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
    exact (h₁.and (h₂.and ((h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using hR))))).exists
  have hn : ∀ᶠ d in atTop, (N d:ℝ) ≤ (α+1)*d := by
    filter_upwards [hN.eventually (gt_mem_nhds (show α < α+1 by linarith)),
      eventually_gt_atTop 0] with d h hd'
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < d)).mp h).le
  have h := (design_probability v hd ha hN hb).add
    (gram_probability hd (by linarith : 0 < α+1) hn hε hε')
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [eventually_gt_atTop 0,hN.eventually (lt_mem_nhds ha),
    (hN.const_mul (2+2*ε)).eventually (gt_mem_nhds hεR)] with d hd' hp ht
  have hd0 : 0 < (d:ℝ) := by positivity
  have hp' : 0 < (N d:ℝ) := by
    have h' := (lt_div_iff₀ hd0).mp hp
    simpa using h'
  have : NeZero (N d) := ⟨(Nat.cast_pos.mp hp').ne'⟩
  have h' : (2+2*ε)*((N d:ℝ)/d) < reg*R^2 := ht
  rw [← mul_div_assoc,div_lt_iff₀ hd0] at h'
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro X hX
  by_contra hf
  rw [Set.mem_union,Set.mem_ofPred,Set.mem_ofPred] at hf
  push Not at hf
  apply hX
  refine ⟨fun h w hh => shifted_design hf.1 hh w,?_⟩
  intro u w hw
  have hk (i : Fin (N d)) : (sampleDesign (v d) d X i).k ≤ (1+ε)/2 := by
    change gramWeight d (X i) ≤ (1+ε)/2
    linarith [(abs_le.mp (hf.2 i)).2]
  have hw' := fixed_radius (design_teacher (v d) hd0.le X) hk hw
  rw [div_mul_eq_mul_div,div_le_iff₀ hp'] at hw'
  by_contra! hw''
  linarith only [hw',h',mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw'' hr.le
    (by norm_num : (2:ℕ) ≠ 0)) (show 0 < reg*d by positivity)]


/-- Compare at equal radii. No orthogonality is needed for this normalization. -/
theorem planar_compare {P : E →L[ℝ] E} (hid : ∀ x, P (P x) = P x)
    {w : E} (hw : ‖P w‖ < ‖w‖) :
    ∃ y, P y = 0 ∧ ‖y‖ = ‖w‖ ∧ ‖w-y‖ ≤ 2*‖P w‖ := by
  let x := w-P w
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hw.ne (congrArg norm h.symm)))
  have he : w-x = P w := sub_sub_cancel _ _
  have hd : |‖w‖-‖x‖| ≤ ‖P w‖ := by
    rw [← he]
    exact abs_norm_sub_norm_le w x
  refine ⟨(‖w‖/‖x‖) • x,?_,?_,?_⟩
  · simp [x,hid]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hx.ne']
  · let c := ‖w‖/‖x‖
    have hc : ‖x-c • x‖ = |‖w‖-‖x‖| := by
      rw [show x-c • x = (1-c) • x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
        ← abs_of_pos hx,← abs_mul,sub_mul,one_mul,abs_of_pos hx,abs_sub_comm]
      unfold c
      rw [div_mul_cancel₀ _ hx.ne']
    have ht := dist_triangle w x (c • x)
    simp only [dist_eq_norm,he,hc] at ht
    exact ht.trans (by linarith)

theorem cone_transfer {P : E →L[ℝ] E} (hid : ∀ x, P (P x) = P x)
    {D : E → E} {R η b : ℝ} (he : η < 1) (hb : 4*η ≤ b)
    (plane : ∀ y, 0 < ‖y‖ → ‖y‖ ≤ R → P y = 0 → b*‖y‖ ≤ ‖P (D y)‖)
    (stability : ∀ w y, 0 < ‖w‖ → ‖w‖ ≤ R → P y = 0 → ‖y‖ = ‖w‖ →
      ‖w-y‖ ≤ 2*η*‖w‖ → ‖P (D y)-P (D w)‖ ≤ b/2*‖w‖) :
    ConeLeak P D R η := by
  intro w hw hr hp
  obtain ⟨y,hy,hn,hd⟩ := planar_compare hid
    (hp.trans_lt (mul_lt_of_lt_one_left hw he))
  have h₁ := plane y (hn.symm ▸ hw) (hn.symm ▸ hr) hy
  rw [hn] at h₁
  have h₂ := stability w y hw hr hy hn (by linarith)
  linarith [norm_sub_norm_le (P (D y)) (P (D w)),mul_le_mul_of_nonneg_right hb hw.le]

end
end GaussianComparison.Attention.Shortcut
