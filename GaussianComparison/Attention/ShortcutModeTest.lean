import GaussianComparison.Attention.ShortcutSignLimits

namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v u w : E}

open Filter Topology

omit [FiniteDimensional ℝ E] in
theorem mode_test {M : E →L[ℝ] E} {l ε B : ℝ} {x : E} {i : ℕ}
    (hx : SeparatedMode M v 1.05375 1.070 1.0525 0.05 l x)
    (hv : ‖v‖ = 1) (hw : ‖w‖ ≤ B)
    (hi : (0.999:ℝ)^i*B < 0.025*ε)
    (ht : |⟪w,(M.toLinearMap ^ i) v⟫_ℝ| < 0.025*ε) :
    |⟪w,x⟫_ℝ| < ε := by
  have ha : 1.0525/l ≤ 0.999 := (div_le_iff₀ (by linarith [hx.lower])).mpr (by linarith [hx.lower])
  have hh := (abs_real_inner_le_norm w _).trans (mul_le_mul hw
    (hx.leading.gap v i) (norm_nonneg _) ((norm_nonneg _).trans hw))
  have hl := one_le_pow₀ hx.leading.expands.le (n := i)
  have hp : 0 < l^i := zero_lt_one.trans_le hl
  have hf : M^[i] v = (M.toLinearMap ^ i) v := by
    clear hi ht hh hl hp
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_apply_eq_comp]
      rw [ih]; rfl
  rw [hv,mul_one,inner_sub_right,along,real_inner_smul_right,real_inner_comm v x,
    flight_linear,hf,real_inner_smul_right] at hh
  have hj := abs_sub_abs_le_abs_sub ((⟪v,x⟫_ℝ)*⟪w,x⟫_ℝ)
    ((l^i)⁻¹*⟪w,(M.toLinearMap ^ i) v⟫_ℝ)
  rw [abs_sub_comm,abs_mul,abs_mul,abs_inv,abs_of_pos hp] at hj
  have hB := (norm_nonneg _).trans hw
  linarith only [hh,hj,ht,hi,mul_le_of_le_one_left (abs_nonneg ⟪w,(M.toLinearMap ^ i) v⟫_ℝ)
    (inv_le_one_of_one_le₀ hl),mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.leading.lo ha i) hB,
    mul_le_mul_of_nonneg_right hx.overlap.le (abs_nonneg ⟪w,x⟫_ℝ)]

theorem window_tendsto : Tendsto logWindow atTop atTop := by
  exact tendsto_nat_floor_atTop.comp ((tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0:ℝ) < 6.5))

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V : ∀ d, F d}

theorem signed_mode {ε : ℝ} (he : 0 < ε) (ha : 3.9 ≤ α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (r : ℕ → ℝ) :
    ∀ᶠ p in trainingFilter F N,
      let X := sampleDesign (V p.1) p.1 p.2
      ∀ l x, SeparatedMode (linearStep X (r p.1) 0) (V p.1) 1.05375 1.070 1.0525 0.05 l x →
        |⟪signColumn X,x⟫_ℝ| < ε := by
  have ht : 0 < 0.025*ε := by positivity
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.999) (by norm_num)
  obtain ⟨i,hi⟩ := (hn.eventually (gt_mem_nhds ht)).exists
  have h := window_signed V r ht hd ha hN (hv.mono (fun _ h => h.unitV.le))
  have hI : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [h,(gaussian_sign_limits ha hd hv hN).2,hI.eventually hv,
    (window_tendsto.comp hI).eventually (eventually_ge_atTop i)] with p hf hb hu hj
  intro X l x hx
  have hh : offBound (V p.1) p.1 (r p.1) p.2 :=
    fun a => (hx.leading.bound a).trans (mul_le_mul_of_nonneg_right (by linarith [hx.upper]) (norm_nonneg _))
  exact mode_test hx hu.unitV (hb.le.trans (by norm_num : (0.034:ℝ) ≤ 1))
    (by rw [mul_one]; exact hi) (hf hh i hj)


theorem transverse_mode {ε C : ℝ} {W : ∀ d, F d} (he : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖V d‖ = 1)
    (hw : ∀ᶠ d in atTop, ⟪V d,W d⟫_ℝ = 0 ∧ ‖W d‖ ≤ C) (r : ℕ → ℝ) :
    ∀ᶠ p in trainingFilter F N,
      let X := sampleDesign (V p.1) p.1 p.2
      ∀ l x, SeparatedMode (linearStep X (r p.1) 0) (V p.1) 1.05375 1.070 1.0525 0.05 l x →
        |⟪W p.1,x⟫_ℝ| < ε := by
  have ht : 0 < 0.025*ε := by positivity
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.999) (by norm_num)
  have hC := hn.mul_const C
  rw [zero_mul] at hC
  obtain ⟨i,hi⟩ := (hC.eventually (gt_mem_nhds ht)).exists
  have hI : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  let f := fun d j (X : TrainingPairs (F d) (N d)) => ⟪W d,safePower (V d) d (r d) j X (V d)⟫_ℝ
  have h : ∀ᶠ p in trainingFilter F N, ∀ j ≤ logWindow p.1, |f p.1 j p.2| < 0.025*ε := by
    apply window_probable (sq_nonneg C) ht
    filter_upwards [hd,hv,hw] with d ha hb hc
    intro j
    have hm := safePower_measurable (n := N d) (V d) d (r d) j
    have hy := safePower_norm (n := N d) (V d) d (r d) j
    refine ⟨overlap_square_int (hm (V d)) (fun ω => hy ω _) _,?_⟩
    have hh := mixed_rotation hm (safePower_law _ _ _ _ _) hy hc.1 hc.1
    rw [ha,hb,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc.2 2) (sq_nonneg _))
  filter_upwards [h,hI.eventually hw,hI.eventually hv,
    (window_tendsto.comp hI).eventually (eventually_ge_atTop i)] with p hf hb hu hj
  intro X l x hx
  have hh : offBound (V p.1) p.1 (r p.1) p.2 :=
    fun a => (hx.leading.bound a).trans (mul_le_mul_of_nonneg_right (by linarith [hx.upper]) (norm_nonneg _))
  apply mode_test hx hu hb.2 hi
  have hq := hf i hj
  simp only [f,safePower_eq hh] at hq
  exact hq


omit [FiniteDimensional ℝ E] in
theorem mode_overlap {n : ℕ} {X : Fin n → Example E} {r l L ε : ℝ} {x y : E}
    (hu : ‖u‖ = 1) (hx : linearStep X r 0 x = l • x)
    (hy : linearStep X r u y = L • y) (hn : ‖y‖ = 1)
    (hl : l ≤ 1.070) (hL : 1.1519 < L)
    (hb : ‖signColumn X‖ ≤ 1) (hm : |signMean X| ≤ 1)
    (ha : |⟪u,x⟫_ℝ| < ε) (hc : |⟪signColumn X,x⟫_ℝ| < ε) :
    |⟪x,y⟫_ℝ| < 40*ε := by
  have hs := update_symmetric X r u
  rw [(update_deriv _ _ _).fderiv] at hs
  have ht : ⟪linearStep X r u x,y⟫_ℝ = ⟪x,linearStep X r u y⟫_ℝ := hs x y
  rw [hy,real_inner_smul_right] at ht
  have hh := congrArg (fun a => ⟪a,y⟫_ℝ) (gate_split X u x r)
  simp only [hx,sym_apply,inner_sub_left,inner_add_left,real_inner_smul_left,ht] at hh
  have hb' := abs_real_inner_le_norm (signColumn X) y
  have hu' := abs_real_inner_le_norm u y
  rw [hn,mul_one] at hb' hu'
  have hi := abs_add_le (⟪u,x⟫_ℝ * ⟪signColumn X,y⟫_ℝ) (⟪signColumn X,x⟫_ℝ * ⟪u,y⟫_ℝ)
  have hj := abs_add_le (⟪u,x⟫_ℝ * ⟪signColumn X,y⟫_ℝ+⟪signColumn X,x⟫_ℝ * ⟪u,y⟫_ℝ)
    (signMean X*⟪u,x⟫_ℝ * ⟪u,y⟫_ℝ)
  rw [← hh,← sub_mul,abs_mul,abs_of_pos (by linarith : 0 < L-l),abs_mul,abs_mul] at hj
  rw [abs_mul,abs_mul] at hi
  have he := (abs_nonneg _).trans_lt ha
  linarith only [hi,hj,ha,hc,he,mul_le_of_le_one_right (abs_nonneg ⟪u,x⟫_ℝ) (hb'.trans hb),
    mul_le_of_le_one_right (abs_nonneg ⟪signColumn X,x⟫_ℝ) (hu'.trans hu.le),
    mul_le_of_le_one_right (mul_nonneg (abs_nonneg (signMean X)) (abs_nonneg ⟪u,x⟫_ℝ)) (hu'.trans hu.le),
    mul_le_of_le_one_left (abs_nonneg ⟪u,x⟫_ℝ) hm,
    mul_le_mul_of_nonneg_right (show 0.08 ≤ L-l by linarith) (abs_nonneg ⟪x,y⟫_ℝ)]


theorem gaussian_mode_tests {ε C : ℝ} {W : ∀ d, F d} (he : 0 < ε) (ha : 3.9 ≤ α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hw : ∀ᶠ d in atTop, ⟪V d,W d⟫_ℝ = 0 ∧ ‖W d‖ ≤ C)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ p in trainingFilter F N,
      let X := sampleDesign (V p.1) p.1 p.2
      let A := linearStep X (0.01/((N p.1:ℝ)/p.1))
      0.139 < signMean X ∧ signMean X < 0.140 ∧ ‖signColumn X‖ < 0.034 ∧
      ∀ l x, SeparatedMode (A 0) (V p.1) 1.05375 1.070 1.0525 0.05 l x →
        |⟪W p.1,x⟫_ℝ| < ε ∧
        ∀ L y, SeparatedMode (A (U p.1)) (U p.1) 1.1519 1.165 1.070 0.92 L y →
          |⟪x,y⟫_ℝ| < ε := by
  let r := fun d => 0.01/((N d:ℝ)/d)
  have ht : 0 < ε/40 := by positivity
  have hI : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  obtain ⟨hm,hb⟩ := gaussian_sign_limits ha hd hv hN
  have hu := hv.mono fun _ h => h.unitV
  have ho : ∀ᶠ d in atTop, ⟪V d,U d⟫_ℝ = 0 ∧ ‖U d‖ ≤ 1 :=
    hv.mono fun _ h => ⟨(real_inner_comm _ _).trans h.orth,h.unitU.le⟩
  filter_upwards [hI.eventually hv,hb,hm.eventually (lt_mem_nhds
    (show 0.139 < 2*tau teacherLaw by linarith [certified_box.1])),
    hm.eventually (gt_mem_nhds (show 2*tau teacherLaw < 0.140 by linarith [certified_box.2.1])),
    transverse_mode he hd hu hw r,transverse_mode ht hd hu ho r,signed_mode ht ha hd hv hN r]
    with p hax hb hl hh h1 h2 h3
  intro X A
  refine ⟨hl,hh,hb,fun l x hx => ⟨h1 l x hx,fun L y hy => ?_⟩⟩
  have hm' : |signMean X| ≤ 1 := by
    unfold X
    rw [abs_le]
    constructor <;> linarith
  apply (mode_overlap hax.unitU hx.leading.eigen hy.leading.eigen hy.leading.unit hx.upper hy.lower
    (hb.le.trans (by norm_num)) hm' (h2 l x hx) (h3 l x hx)).trans_le
  linarith

end
end GaussianComparison.Attention.Shortcut
