import GaussianComparison.Attention.ShortcutGateSpectrum
import GaussianComparison.Attention.ShortcutSpectral

/-! Paper VII, Section 10. Expanding differences near an unstable fixed point. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure ExpansionSplit (A : E →L[ℝ] E) where
  P : E →ₗ[ℝ] E
  Q : E →ₗ[ℝ] E
  s : ℝ
  gap : 1 < s
  decomp : ∀ v, P v + Q v = v
  proj : ∀ v, P (P v) = P v
  left : ∀ v, ‖P v‖ ≤ ‖v‖
  right : ∀ v, ‖Q v‖ ≤ ‖v‖
  fast : ∀ v, s*‖P v‖ ≤ ‖P (A v)‖
  slow : ∀ v, ‖Q (A v)‖ ≤ ‖Q v‖
  nonzero : ∃ v, P v ≠ 0

private theorem finite_gap {ι : Type*} (f : ι → ℝ) (S : Finset ι) :
    ∃ s : ℝ, 1 < s ∧ ∀ i ∈ S, 1 < |f i| → s ≤ |f i| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨2,by norm_num,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,ha,h⟩ := ih
    by_cases h' : 1 < |f i|
    · refine ⟨min a |f i|,lt_min ha h',fun j hj hj' => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h j hj hj')
    · refine ⟨a,ha,fun j hj hj' => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (h' hj').elim
      · exact h j hj hj'

section Spectral
variable [FiniteDimensional ℝ E] {M : E →ₗ[ℝ] E}

private theorem sum_sq_coord (h : M.IsSymmetric) (x : E) :
    ‖x‖^2 = ∑ i, ((h.eigenvectorBasis rfl).repr x i)^2 := by
  rw [← real_inner_self_eq_norm_sq,← (h.eigenvectorBasis rfl).sum_inner_mul_inner x x]
  apply Finset.sum_congr rfl
  intro i _
  rw [OrthonormalBasis.repr_apply_apply,pow_two,real_inner_comm x]

private theorem split_bound (h : M.IsSymmetric) (f : ℝ → ℝ) (hf : ∀ t, f t = 0 ∨ f t = 1)
    (v : E) : ‖spectralMap h f v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sum_sq_coord h,sum_sq_coord h v]
  apply Finset.sum_le_sum
  intro i _
  rw [spectral_coord]
  rcases hf (h.eigenvalues rfl i) with he|he <;> simp [he,sq_nonneg]

theorem expanding_split (A : E →L[ℝ] E) (h : A.toLinearMap.IsSymmetric)
    (ha : 1 < ‖A‖) : Nonempty (ExpansionSplit A) := by
  let p := fun t : ℝ => if 1 < |t| then (1:ℝ) else 0
  let q := fun t : ℝ => if 1 < |t| then (0:ℝ) else 1
  let P := spectralMap h p
  let Q := spectralMap h q
  obtain ⟨s,hs,hg⟩ := finite_gap (h.eigenvalues rfl) Finset.univ
  have hd (v : E) : P v + Q v = v := by
    apply (h.eigenvectorBasis rfl).repr.injective
    apply PiLp.ext
    intro i
    simp only [map_add,PiLp.add_apply,P,Q,spectral_coord,p,q]
    split <;> simp
  have hj (v : E) : P (P v) = P v := by
    apply (h.eigenvectorBasis rfl).repr.injective
    apply PiLp.ext
    intro i
    simp only [P,spectral_coord,p]
    split <;> simp
  have he (x : E) (i : Fin (finrank ℝ E)) :
      (h.eigenvectorBasis rfl).repr (A x) i =
        h.eigenvalues rfl i * (h.eigenvectorBasis rfl).repr x i := by
    simpa using h.eigenvectorBasis_apply_self_apply rfl x i
  have hl (v : E) : ‖Q (A v)‖ ≤ ‖Q v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sum_sq_coord h,sum_sq_coord h (Q v)]
    apply Finset.sum_le_sum
    intro i _
    simp only [Q,spectral_coord,he,q]
    split
    · simp
    · rename_i hi
      simp only [one_mul,mul_pow]
      apply mul_le_of_le_one_left (sq_nonneg _)
      nlinarith [sq_abs (h.eigenvalues rfl i),abs_nonneg (h.eigenvalues rfl i)]
  refine ⟨P,Q,s,hs,hd,hj,split_bound h p (by intro t; unfold p; split <;> simp),
    split_bound h q (by intro t; unfold q; split <;> simp),?_,hl,?_⟩
  · intro v
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,sum_sq_coord h (P v),sum_sq_coord h (P (A v)),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [P,spectral_coord,he,p]
    split
    · rename_i hi'
      simp only [one_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [hg i hi hi',sq_abs (h.eigenvalues rfl i)]
    · simp
  · by_contra! h0
    have hq (v : E) : Q v = v := by simpa [h0] using hd v
    apply ha.not_ge
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa [hq] using hl v

end Spectral
variable {A : E →L[ℝ] E} {D : E → E}

theorem difference_step (S : ExpansionSplit A) (x y : E)
    (hc : ‖S.Q x‖ ≤ ‖S.P x‖) (he : ‖y-A x‖ ≤ (S.s-1)/8*‖x‖) :
    ‖S.Q y‖ ≤ ‖S.P y‖ ∧ (1+(S.s-1)/2)*‖S.P x‖ ≤ ‖S.P y‖ := by
  have hg := S.gap
  have h : ‖x‖ ≤ 2*‖S.P x‖ := by
    have h' := norm_add_le (S.P x) (S.Q x)
    rw [S.decomp] at h'
    linarith
  have hb := he.trans (mul_le_mul_of_nonneg_left h (by linarith))
  have hp := (S.left (y-A x)).trans hb
  have hq := (S.right (y-A x)).trans hb
  rw [map_sub,norm_sub_rev] at hp
  rw [map_sub] at hq
  have hl := (norm_sub_norm_le (S.P (A x)) (S.P y)).trans hp
  have hu := (norm_sub_norm_le (S.Q y) (S.Q (A x))).trans hq
  have hn := mul_nonneg (sub_nonneg.mpr hg.le) (norm_nonneg (S.P x))
  constructor <;> linarith only [hl,hu,hn,hc,S.fast x,S.slow x]

def survivors (D : E → E) (z : E) (r : ℝ) :=
  {x | ∀ n : ℕ, D^[n] x ∈ closedBall z r}

theorem survivor_cone (S : ExpansionSplit A) {z : E} {r : ℝ}
    (he : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
      ‖D x-D y-A (x-y)‖ ≤ (S.s-1)/8*‖x-y‖)
    {x y : E} (hx : x ∈ survivors D z r) (hy : y ∈ survivors D z r)
    (hc : ‖S.Q (x-y)‖ ≤ ‖S.P (x-y)‖) : x = y := by
  let b := 1+(S.s-1)/2
  have hb : 1 < b := by unfold b; linarith [S.gap]
  let d := fun n : ℕ => D^[n] x-D^[n] y
  have hi (n : ℕ) : ‖S.Q (d n)‖ ≤ ‖S.P (d n)‖ ∧
      b^n*‖S.P (x-y)‖ ≤ ‖S.P (d n)‖ := by
    induction n with
    | zero => exact ⟨hc,by simp [d]⟩
    | succ n ih =>
      have h := difference_step S (d n) (d (n+1)) ih.1 (by
        simp only [d,Function.iterate_succ_apply']
        exact he _ (hx n) _ (hy n))
      rw [pow_succ',mul_assoc]
      exact ⟨h.1,(mul_le_mul_of_nonneg_left ih.2 (by linarith : 0 ≤ b)).trans h.2⟩
  by_contra hn
  have hp : 0 < ‖S.P (x-y)‖ := by
    by_contra! hh
    have hd := S.decomp (x-y)
    rw [norm_le_zero_iff.mp hh,norm_le_zero_iff.mp (hc.trans hh),add_zero] at hd
    exact hn (sub_eq_zero.mp hd.symm)
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (2*r/‖S.P (x-y)‖) hb
  rw [div_lt_iff₀ hp] at h
  have hu := (hi n).2.trans (S.left _)
  have ht := dist_triangle_right (D^[n] x) (D^[n] y) z
  unfold d at hu
  rw [← dist_eq_norm] at hu
  linarith [mem_closedBall.mp (hx n),mem_closedBall.mp (hy n)]

theorem local_survivors (S : ExpansionSplit A) {z : E} (hd : HasStrictFDerivAt D A z) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ survivors D z r, ∀ y ∈ survivors D z r,
      ‖S.Q (x-y)‖ ≤ ‖S.P (x-y)‖ → x = y := by
  have hp : 0 < (S.s-1)/8 := by linarith [S.gap]
  let c : NNReal := ⟨_,hp.le⟩
  obtain ⟨s,hs,he⟩ := hd.approximates_deriv_on_nhds (c := c) (.inr hp)
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hs
  exact ⟨r,hr,fun _ hx _ hy => survivor_cone S
    (fun x h₁ y h₂ => he x (h h₁) y (h h₂)) hx hy⟩

open MeasureTheory
open scoped Pointwise

theorem survivor_difference (S : ExpansionSplit A) {s : Set E}
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖S.Q (x-y)‖ ≤ ‖S.P (x-y)‖ → x = y) :
    s - s ∉ 𝓝 (0:E) := by
  intro hs
  obtain ⟨v,hv⟩ := S.nonzero
  have ht : Tendsto (fun t : ℝ => t • S.P v) (𝓝 (0:ℝ)) (𝓝 (0:E)) := by
    have hh : Continuous (fun t : ℝ => t • S.P v) := by fun_prop
    simpa using hh.tendsto 0
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (ht hs)
  have hm : (δ/2) • S.P v ∈ s - s := hh (show δ/2 ∈ ball (0:ℝ) δ by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith)
  obtain ⟨x,hx,y,hy,he⟩ := hm
  change x-y = (δ/2) • S.P v at he
  have hq : S.Q (S.P v) = 0 := by
    have hd := S.decomp (S.P v)
    rw [S.proj] at hd
    exact add_left_cancel (hd.trans (add_zero _).symm)
  have hxy := h x hx y hy (by rw [he,map_smul,hq,smul_zero,norm_zero]; exact norm_nonneg _)
  rw [hxy,sub_self] at he
  exact hv ((smul_eq_zero.mp he.symm).resolve_left (by positivity))

omit [InnerProductSpace ℝ E] in
theorem survivors_closed (hd : Continuous D) (z : E) (r : ℝ) :
    IsClosed (survivors D z r) := by
  have he : survivors D z r = ⋂ n : ℕ, (D^[n]) ⁻¹' closedBall z r := by
    ext x
    simp [survivors]
  rw [he]
  exact isClosed_iInter fun n => isClosed_closedBall.preimage (hd.iterate n)

theorem unstable_survivors_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [μ.InnerRegular] (hd : ContDiff ℝ 1 D)
    {z : E} (hs : (fderiv ℝ D z).toLinearMap.IsSymmetric) (ha : 1 < ‖fderiv ℝ D z‖) :
    ∃ r : ℝ, 0 < r ∧ μ (survivors D z r) = 0 := by
  obtain ⟨S⟩ := expanding_split _ hs ha
  have ht := hd.contDiffAt.hasStrictFDerivAt
    (hd.differentiable one_ne_zero z).hasFDerivAt one_ne_zero
  obtain ⟨r,hr,h⟩ := local_survivors S ht
  refine ⟨r,hr,?_⟩
  by_contra hh
  exact survivor_difference S h (Measure.sub_mem_nhds_zero_of_addHaar_pos μ _
    (survivors_closed hd.continuous z r).measurableSet (pos_of_ne_zero hh))

def GateStable (D : E → E) (z : E) : Prop :=
  D z = z ∧ (∀ r : ℝ, 0 < r → survivors D z r ∈ 𝓝 z) ∧
    ∀ᶠ x in 𝓝 z, Tendsto (fun n : ℕ => D^[n] x) atTop (𝓝 z)

theorem expansion_unstable [FiniteDimensional ℝ E] (hd : ContDiff ℝ 1 D)
    {z : E} (hs : (fderiv ℝ D z).toLinearMap.IsSymmetric) (ha : 1 < ‖fderiv ℝ D z‖) :
    ¬ GateStable D z := by
  intro hg
  obtain ⟨S⟩ := expanding_split _ hs ha
  have ht := hd.contDiffAt.hasStrictFDerivAt
    (hd.differentiable one_ne_zero z).hasFDerivAt one_ne_zero
  obtain ⟨r,hr,h⟩ := local_survivors S ht
  have hm := hg.2.1 r hr
  apply survivor_difference S h
  have hn := (show Tendsto (fun x => x+z) (𝓝 (0:E)) (𝓝 z) by
    simpa using (show Continuous (fun x => x+z) by fun_prop).tendsto 0)
  filter_upwards [hn hm] with x hx
  exact ⟨x+z,hx,z,mem_of_mem_nhds hm,add_sub_cancel_right x z⟩

theorem contraction_stable [CompleteSpace E] (hd : ContDiff ℝ 1 D)
    {z : E} (hz : D z = z) (hg : ‖fderiv ℝ D z‖ < 1) : GateStable D z := by
  refine ⟨hz,?_,?_⟩
  · intro r hr
    obtain ⟨a,ha,ht⟩ := trap_at_fixed hd hz hg hr
    filter_upwards [closedBall_mem_nhds z ht.radius] with x hx
    intro n
    apply closedBall_subset_closedBall ha.le
    exact ht.inv.iterate n hx
  · obtain ⟨a,_,ht⟩ := trap_at_fixed hd hz hg zero_lt_one
    filter_upwards [closedBall_mem_nhds z ht.radius] with x hx
    obtain ⟨y,hy,hf,hl⟩ := trap_limit ht hx
    obtain ⟨L,hL,h⟩ := ht.lip
    have hh := h.dist_le_mul y hy z (mem_closedBall_self ht.radius.le)
    rw [hf,hz] at hh
    have he : y = z := by
      by_contra hn
      exact (mul_lt_of_lt_one_left (dist_pos.mpr hn) (show (L:ℝ) < 1 from hL)).not_ge hh
    rwa [he] at hl

theorem regular_gate_capture [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {X : ι → Example E} {ρ : ℝ} {u : E} (h : RegularGate X ρ u)
    {w : ℕ → E} (hw : ∀ n, w (n+1) = update X ρ u (w n)) :
    entersTrap (update X ρ u) w ↔
      ∃ z, GateStable (update X ρ u) z ∧ Tendsto w atTop (𝓝 z) := by
  have hd := smooth_gate X ρ u
  constructor
  · intro ht
    obtain ⟨z,hz,hg,hl⟩ := trap_convergence hd hw ht
    exact ⟨z,contraction_stable hd hz hg,hl⟩
  rintro ⟨z,hs,hl⟩
  have he := symmetric_norm_gap _ (gate_symmetric X ρ u z)
    (gate_no_plus h z hs.1) (gate_no_minus h z hs.1)
  have hg : ‖fderiv ℝ (update X ρ u) z‖ < 1 := by
    rcases lt_or_gt_of_ne he with hh|hh
    · exact hh
    · exact (expansion_unstable hd (gate_symmetric X ρ u z) hh hs).elim
  obtain ⟨r,_,ht⟩ := trap_at_fixed hd hs.1 hg zero_lt_one
  obtain ⟨n,hn⟩ := (hl.eventually (closedBall_mem_nhds z ht.radius)).exists
  exact ⟨n,z,r,ht,hn⟩

end
end GaussianComparison.Attention.Shortcut
