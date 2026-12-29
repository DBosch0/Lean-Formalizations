import GaussianComparison.Cascade.IsingSuffix

/-! Regularity of the inverse mean map on each conditional subtree. -/
open GaussianComparison.Static MeasureTheory Real Filter Topology
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {r i j : ℕ} {x : ℕ → ℝ} {q : Grid}

private lemma pos_avg {P : Measure Mark} [IsProbabilityMeasure P] {f : Mark → ℝ}
    (hi : Integrable f P) (hp : ∀ w, 0 < f w) : 0 < ∫ w, f w ∂P := by
  apply (integral_pos_iff_support_of_nonneg (fun w => (hp w).le) hi).2
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall (fun w => (hp w).ne')]
  simp

lemma Curve.inside (hq : MonoT r q) (hi : i ≤ r) (hj : j ≤ r) (C : Curve r i j q) (s : ℝ) :
    C.m s ∈ interior := by
  induction hj using Nat.decreasingInduction generalizing s with
  | self =>
    have H := C.mean q hq (fun _ _ _ => rfl) (field s) 0
    rw [meanAt,dcond_top _ _ marks,(leaf_values hq _ _).2,at_zero q le_rfl] at H
    rw [← H,response]
    have p := exp_pos (2*s)
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  | of_succ j hj ih =>
    obtain ⟨D⟩ := curve_exists hq hi _ hj
    rw [(C.step hq hj D s).2,tilt]
    let P := normal.tilted (fun z => zt r (j+1)*D.L (s+sd q (j+1)*z 0))
    let f := fun z : Mark => D.m (s+sd q (j+1)*z 0)
    have : IsProbabilityMeasure P := isProbabilityMeasure_tilted (step_int D hj hq s)
    have hf : Integrable f P := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun z => ?_)
      · exact (D.shape.meas.fst.comp (show Measurable (fun z : Mark => s+sd q (j+1)*z 0) by fun_prop)).aestronglyMeasurable
      rw [norm_eq_abs]; exact (D.bound _).1
    have H (z : Mark) : f z ∈ interior := ih D _
    have a := pos_avg ((integrable_const (1:ℝ)).add hf) (fun z => by
      simp only [Pi.add_apply]; linarith [(H z).1])
    have b := pos_avg ((integrable_const (1:ℝ)).sub hf) (fun z => sub_pos.mpr (H z).2)
    simp only [Pi.add_apply,Pi.sub_apply] at a b
    rw [integral_add (integrable_const _) hf] at a
    rw [integral_sub (integrable_const _) hf] at b
    simp only [integral_const,probReal_univ,one_smul] at a b
    change (∫ w, f w ∂P) ∈ interior
    constructor <;> linarith

lemma Curve.right_inv (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) {a : ℝ} (ha : a ∈ interior) :
    C.m (fieldAt (flatten x j) r a) = a := by
  have H := flatten_mono hx j
  obtain ⟨D⟩ := curve_exists (mono_grid H) hi 0 (Nat.zero_le _)
  rw [(C.flattened hx hi hj D).2]
  exact (centered H (flatten_zero _ _) hi D ha).1

lemma Curve.cont_m (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) : Continuous C.m := by
  refine continuous_iff_continuousAt.mpr fun s =>
    continuousAt_of_monotoneOn_of_image_mem_nhds ((show Monotone C.m from C.shape.mono).monotoneOn Set.univ)
      (Filter.univ_mem) ?_
  exact mem_of_superset (isOpen_Ioo.mem_nhds (C.inside (mono_grid hx) hi hj s))
    fun a ha => ⟨_,Set.mem_univ _,C.right_inv hx hi hj ha⟩

lemma Curve.left_inv (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) (s : ℝ) : fieldAt (flatten x j) r (C.m s) = s := by
  have H := C.inside (mono_grid hx) hi hj s
  have M : Monotone C.m := C.shape.mono
  have B (u : ℝ) (hu : 0 < u) :
      ∃ z : ℕ → ℝ, (∀ n, 0 < z n ∧ z n < u) ∧ Tendsto z atTop (𝓝 0) := by
    refine ⟨fun n => u / ((n:ℝ)+1+1),fun n => ⟨by positivity,div_lt_self hu ?_⟩,?_⟩
    · have := Nat.cast_nonneg (α := ℝ) n; linarith
    simpa [Function.comp_def,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul u
  obtain ⟨z,hz,ht⟩ := B (min (C.m s + 1) (1-C.m s))
    (lt_min (by linarith [H.1]) (by linarith [H.2]))
  have A (n) : C.m s-z n ∈ interior :=
    ⟨by linarith [((lt_min_iff.mp (hz n).2).1)],by linarith [(hz n).1,H.2]⟩
  have D (n) : C.m s+z n ∈ interior :=
    ⟨by linarith [(hz n).1,H.1],by linarith [((lt_min_iff.mp (hz n).2).2)]⟩
  refine le_antisymm (le_of_tendsto (field_limit (flatten_mono hx j) H A
    (by simpa using ht.const_sub (C.m s))) (Eventually.of_forall fun n => ?_))
    (ge_of_tendsto (field_limit (flatten_mono hx j) H D
    (by simpa using ht.const_add (C.m s))) (Eventually.of_forall fun n => ?_))
  · exact (M.reflect_lt ((C.right_inv hx hi hj (A n)).trans_lt (sub_lt_self _ (hz n).1))).le
  exact (M.reflect_lt ((lt_add_of_pos_right _ (hz n).1).trans_eq (C.right_inv hx hi hj (D n)).symm)).le

lemma Curve.strict_m (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) : StrictMono C.m := by
  intro s t h
  refine lt_of_le_of_ne (C.shape.mono h.le) ?_
  intro e
  change C.m s = C.m t at e
  exact h.ne ((C.left_inv hx hi hj s).symm.trans (by rw [e,C.left_inv hx hi hj]))

private lemma dual_eq (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) (a : ℝ) (f : Field) :
    valF Vpm mupm (law a) (stp r (grid r (flatten x j))) f =
      a * center f - C.L (center f) + grid r (flatten x j) r 0 0 := by
  have H := flatten_mono hx j
  obtain ⟨D⟩ := curve_exists (mono_grid H) hi 0 (Nat.zero_le _)
  rw [(C.flattened hx hi hj D).1,valF,psiF_stp finSet_pm unitV_pm f (mono_grid H)]
  have E (w : Tree r) : Xrec (gK 1) (leaf r (grid r (flatten x j)) f) r w =
      D.L (center f) + offset r (grid r (flatten x j)) f := by
    simpa only [part,Nat.sub_zero,state_root,sd_zero,flatten_zero,sqrt_zero,mul_zero,
      zero_mul,zero_add] using D.logZ _ (mono_grid H) (fun _ _ _ => rfl) f w
  have := branch_prob r
  change -(∫ w, Xrec (gK 1) (leaf r (grid r (flatten x j)) f) r w ∂branches r) + _ = _
  simp only [E,integral_const,probReal_univ,one_smul,Fin.sum_univ_two]
  simp [law,offset,center]; ring

lemma Curve.tangent (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) (s t : ℝ) : C.m s * (t-s) ≤ C.L t - C.L s := by
  have H := stp_QP (mono_grid (flatten_mono hx j))
  have A := law_int (C.inside (mono_grid hx) hi hj s)
  have f : IsFstar Vpm mupm (law (C.m s)) (stp r (grid r (flatten x j)))
      (opt (law (C.m s)) r (flatten x j)) := dgnu_isFstar finSet_pm unitV_pm H A
  have e := (isFstar_iff finSet_pm unitV_pm).mp f (field t)
  have h : center (opt (law (C.m s)) r (flatten x j)) = s := C.left_inv hx hi hj s
  rw [dual_eq hx hi hj C,dual_eq hx hi hj C,h,show center (field t) = t by simp [center,field]] at e
  linarith only [e]

lemma Curve.deriv_L (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r)
    (C : Curve r i j (grid r x)) (s : ℝ) : HasDerivAt C.L (C.m s) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have H : Tendsto C.m (𝓝[≠] s) (𝓝 (C.m s)) := (C.cont_m hx hi hj).continuousWithinAt
  have A := tendsto_const_nhds (x := C.m s) (f := 𝓝[≠] s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto _ _ (𝓝 (C.m s)) by
    simpa only [min_self] using A.min H) (by simpa only [max_self] using A.max H) ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t ht
    have e : t ≠ s := ht
    rw [slope_def_field]
    have a := C.tangent hx hi hj s t
    have b := C.tangent hx hi hj t s
    rcases e.lt_or_gt with h|h
    all_goals
      first | rw [min_eq_left (C.strict_m hx hi hj h).le] | rw [min_eq_right (C.strict_m hx hi hj h).le]
            | rw [max_eq_left (C.strict_m hx hi hj h).le] | rw [max_eq_right (C.strict_m hx hi hj h).le]
      first | rw [le_div_iff₀ (sub_pos.mpr h)] | rw [div_le_iff₀ (sub_pos.mpr h)]
            | rw [le_div_iff_of_neg (sub_neg.mpr h)] | rw [div_le_iff_of_neg (sub_neg.mpr h)]
      linarith only [a,b]

end GaussianComparison.Cascade.Ising
