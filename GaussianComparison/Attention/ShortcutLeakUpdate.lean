import GaussianComparison.Attention.ShortcutLeakNet

/-! Paper VII, Theorem 6.1. From the normalized planar score to the exact update. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E} {n : ℕ}

def planePoint (u v : E) (p : Quad) := p.1.1 • (p.2.1 • u + p.2.2 • v)

theorem planePoint_fields (ha : Axes u v) (p : Quad) (x : E × E) :
    ⟪(1/2:ℝ) • x.1+p.1.2 • u,planePoint u v p⟫_ℝ = p.1.1*planeX p (twoFields u v x) ∧
    ⟪(1/2:ℝ) • x.2-p.1.2 • u,planePoint u v p⟫_ℝ = p.1.1*planeY p (twoFields u v x) := by
  simp only [planePoint,planeX,planeY,twoFields,readPair,field,innerSL_apply_apply,
    inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_right,inner_add_right,
    real_inner_self_eq_norm_sq,ha.unitU,ha.orth]
  rw [real_inner_comm x.1 u,real_inner_comm x.1 v,real_inner_comm x.2 u,real_inner_comm x.2 v]
  constructor <;> ring

def exactWeights (u v : E) (D : ℝ) (p : Quad) (x : E × E) :=
  (2*gramWeight D x) • leakageWeights p (twoFields u v x)

def exactLeak (u v : E) (D : ℝ) (p : Quad) (X : TrainingPairs E n) :=
  planePerp u v (weightedSum (exactWeights u v D p ∘ X) X)

theorem planePoint_grad (ha : Axes u v) (D : ℝ) (p : Quad) (x : E × E) :
    planePerp u v ((gaussianExample v D x).grad (p.1.2 • u) (planePoint u v p)) =
    (p.1.1/4) • planePerp u v ((exactWeights u v D p x).1 • x.1 + (exactWeights u v D p x).2 • x.2) := by
  let a := (1/2:ℝ) • x.1+p.1.2 • u
  let b := (1/2:ℝ) • x.2-p.1.2 • u
  let z := twoFields u v x
  let y := planePoint u v p
  let k := gramWeight D x
  have h₁ : ⟪a,y⟫_ℝ = p.1.1*planeX p z := (planePoint_fields ha p x).1
  have h₂ : ⟪b,y⟫_ℝ = p.1.1*planeY p z := (planePoint_fields ha p x).2
  have hp : (gaussianExample v D x).p + 2 • (p.1.2 • u) = a-b := by
    simp only [Example.p,gaussianExample,a,b,two_smul]
    abel
  have hs (t l : ℝ) : score k t l = k*score 1 t l := by unfold score; ring
  have hl (r s : ℝ) (q : ℝ × ℝ) :
      score k (teacherField q) (p.1.1*r*(p.1.1*r-p.1.1*s)) =
        k*planeSlope p.1.1 r s q := by
    rw [hs,planeSlope]
    ring_nf
  have h₃ : planePerp u v a = (1/2:ℝ) • planePerp u v x.1 := by
    simp [a,(planePerp_axes ha).1]
  have h₄ : planePerp u v b = (1/2:ℝ) • planePerp u v x.2 := by
    simp [b,(planePerp_axes ha).1]
  rw [Example.grad,hp,neg_sub]
  change planePerp u v (rowGrad a (a-b) k (teacherField z.2) y +
    rowGrad b (b-a) k (teacherField z.2.swap) y) =
    _ • planePerp u v (((2*k) • leakageWeights p z).1 • x.1 + ((2*k) • leakageWeights p z).2 • x.2)
  simp only [rowGrad,logit,sym_apply,inner_sub_left,h₁,h₂,hl,map_add,map_sub,map_smul,
    h₃,h₄,leakageWeights,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

theorem exact_projected_update (ha : Axes u v) (D ρ : ℝ) (p : Quad) (X : TrainingPairs E n) :
    planePerp u v (update (sampleDesign v D X) ρ (p.1.2 • u) (planePoint u v p)) =
      (-p.1.1) • exactLeak u v D p X := by
  have hz : planePerp u v (planePoint u v p) = 0 := by
    simp [planePoint,(planePerp_axes ha).1,(planePerp_axes ha).2]
  simp only [update,empGrad,Fintype.card_fin,map_sub,map_smul,hz,map_add,map_sum,
    smul_zero,zero_add,sampleDesign,planePoint_grad ha,← Finset.smul_sum]
  rw [exactLeak,weightedSum,map_smul,map_sum]
  simp only [Function.comp_apply,mul_inv_rev,map_add,map_smul]
  module


theorem exact_distance {D ε R : ℝ} {p : Quad} (hp : p ∈ leakSet R)
    (u v : E) (x : E × E) (hk : |gramWeight D x-1/2| ≤ ε/2) :
    dist (exactWeights u v D p x) (leakageWeights p (twoFields u v x)) ≤
      2*ε*planeEnvelope (twoFields u v x) := by
  let z := twoFields u v x
  have he : 0 ≤ ε := by linarith [abs_nonneg (gramWeight D x-1/2)]
  have hl := leak_coordinate_bound hp z
  rw [dist_zero_right] at hl
  have hm : √(planeEnvelope z) ≤ planeEnvelope z :=
    sqrt_le_iff.mpr ⟨zero_le_one.trans (envelope_min z),by nlinarith [envelope_min z]⟩
  have ht : |2*gramWeight D x-1| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hk]
  have heq (a : ℝ) (y : ℝ × ℝ) : a • y-y = (a-1) • y := by rw [sub_smul,one_smul]
  rw [dist_eq_norm,exactWeights,heq,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul ht (hl.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
    (norm_nonneg _) he).trans (by right; ring)

theorem exact_approx [NeZero n] {D ε R C : ℝ} {p : Quad} (hp : p ∈ leakSet R)
    (ha : Axes u v) {X : TrainingPairs E n} (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hd : StackControl (sampleDesign v D X) 0 C)
    (hs : |average (fun z => planeEnvelope z ^ 3) (twoFields u v ∘ X) - sixthMean| ≤ 1)
    (hk : ∀ i, |gramWeight D (X i)-1/2| ≤ ε/2) :
    |‖exactLeak u v D p X‖-‖leakVector u v p X‖| ≤ 2*(2*ε*sixthBound)*C := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [exactLeak,leakVector,← map_sub]
  apply ((planePerp u v).le_opNorm _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (planePerp_norm ha)).trans
  have hm : 0 ≤ sixthBound := sqrt_nonneg _
  apply weighted_difference hc (by positivity) hd (fun i => exact_distance hp u v (X i) (hk i))
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h : average (fun z => planeEnvelope z ^ 3) (twoFields u v ∘ X) ≤ |sixthMean|+1 := by
    linarith [(abs_le.mp hs).2,le_abs_self sixthMean]
  simp only [average,Function.comp_apply] at h
  rw [div_le_iff₀ hn] at h
  simp only [mul_pow,← Finset.mul_sum,sixthBound,sq_sqrt (by positivity : 0 ≤ |sixthMean|+1)]
  apply (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_right₀ (envelope_min (twoFields u v (X i))) (by decide : 2 ≤ 3)).trans h)
    (show 0 ≤ (2:ℝ)^2*ε^2 by positivity)).trans
  right
  ring


theorem plane_lower {D R b : ℝ} (ha : Axes u v) {X : TrainingPairs E n}
    (hl : ∀ p ∈ leakSet R, b ≤ ‖exactLeak u v D p X‖)
    (ρ : ℝ) {g : ℝ} (hg : |g| ≤ 1) {y : E} (hy : 0 < ‖y‖)
    (hr : ‖y‖ ≤ R) (hp : planePerp u v y = 0) :
    b*‖y‖ ≤ ‖planePerp u v (update (sampleDesign v D X) ρ (g • u) y)‖ := by
  let p : Quad := ((‖y‖,g),(⟪u,y⟫_ℝ/‖y‖,⟪v,y⟫_ℝ/‖y‖))
  have hs : p ∈ leakSet R := by
    refine ⟨⟨⟨hy.le,hr⟩,abs_le.mp hg⟩,?_⟩
    change (⟪u,y⟫_ℝ/‖y‖)^2+(⟪v,y⟫_ℝ/‖y‖)^2 = 1
    have h := planePerp_sq ha y
    rw [hp,norm_zero] at h
    rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity)]
    linarith
  have he : planePoint u v p = y := by
    unfold planePoint p
    simp only [smul_add,smul_smul,mul_div_cancel₀ _ hy.ne']
    exact ((planePerp_kernel _ _ _).mp hp).symm
  have ht := exact_projected_update ha D ρ p X
  rw [he] at ht
  change b*‖y‖ ≤ ‖planePerp u v (update (sampleDesign v D X) ρ (p.1.2 • u) y)‖
  rw [ht,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (show 0 < p.1.1 from hy),mul_comm b]
  exact mul_le_mul_of_nonneg_left (hl p hs) hy.le


variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {U V : ∀ d, F d} {N : ℕ → ℕ}

theorem exact_leak_uniform (R : ℝ) {α B : ℝ} (ha : 0 < α)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hb : 3/2*(√α+1)^2 < α*B) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ (PlanarControls (sampleDesign (V d) d X) (U d) (V d) (√(2*B+4)) ∧
        ∀ p ∈ leakSet R, |‖exactLeak (U d) (V d) d p X‖-leakLimit α p| < ε)})
      atTop (𝓝 0) := by
  let C := √(2*B+4)
  have hp : 0 < B := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hb) ha.le
  have hc : 0 < C := by unfold C; positivity
  have hm : 0 < sixthBound := by unfold sixthBound; positivity
  let r := min 1 (ε/(8*sixthBound*C))
  have ht : 0 < r := by unfold r; positivity
  have hs : 2*(2*r*sixthBound)*C ≤ ε/2 := by
    have h : r*(8*sixthBound*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  have hn := positive_sample_limit ha hr
  have hN : ∀ᶠ d in atTop, (N d:ℝ) ≤ (α+1)*d := by
    filter_upwards [hr.eventually (gt_mem_nhds (show α < α+1 by linarith)),
      eventually_gt_atTop 0] with d h hd'
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < d)).mp h).le
  have hg := (planar_controls ha hr hd hv hb).add
    ((gram_probability hd (by linarith : 0 < α+1) hN ht (min_le_left _ _)).add
      ((planar_average_limit hv hn (plane_regular.powers 3) zero_lt_one).add
        (leak_uniform R ha hd hv hr (half_pos he))))
  simp only [add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,hn.eventually (eventually_gt_atTop 0)] with d h h'
  have : NeZero (N d) := ⟨h'.ne'⟩
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))))
  intro X hx
  by_contra hf
  simp only [Set.mem_union,Set.mem_ofPred_eq] at hf
  push Not at hf
  refine hx ⟨hf.1,fun p hp' => ?_⟩
  have he' := (exact_approx hp' h hc.le ht.le (hf.1.2 0 (by simp)).1 hf.2.2.1 hf.2.1).trans hs
  rw [abs_lt]
  have hz := abs_lt.mp (hf.2.2.2 p hp')
  constructor <;> linarith only [abs_le.mp he',hz]


/-- Theorem 6.1, uniformly over bounded linear coefficients and continuous scalar gates. -/
theorem gaussian_cone {α R K : ℝ} (ha : 0 < α) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∃ η : ℝ, 0 < η ∧ Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ ∀ ρ g : ℝ, |1-2*ρ| ≤ K → |g| ≤ 1 →
        ConeLeak (planePerp (U d) (V d)) (update (sampleDesign (V d) d X) ρ (g • U d)) R η})
      atTop (𝓝 0) := by
  obtain ⟨c,hc,hmin⟩ := uniform_leak_mean hR
  let b := √(c/(4*α))/2
  have hb : 0 < b := by unfold b; positivity
  let B := (3/2*(√α+1)^2+1)/α
  have hB : 3/2*(√α+1)^2 < α*B := by
    unfold B
    rw [mul_div_cancel₀ _ ha.ne']
    linarith
  obtain ⟨η,hη,hh⟩ := cone_scale (R := R) (sqrt_nonneg (2*B+4)) hb hK
  refine ⟨η,hη,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exact_leak_uniform R ha hd hv hr hB hb) (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_⟩
  filter_upwards [hv,(positive_sample_limit ha hr).eventually (eventually_gt_atTop 0)] with d h h'
  have : NeZero (N d) := ⟨h'.ne'⟩
  refine measureReal_mono ?_
  intro X hx hf
  apply hx
  intro ρ g hρ hg
  apply hh _ _ _ _ _ _ _ _ hf.1 (by simpa [norm_smul,h.unitU] using hg) (planePerp_idem h)
    (planePerp_norm h) (fun _ => (planePerp_kernel _ _ _).mp) hρ
  intro y hy hyr hyp
  refine plane_lower h ?_ ρ hg hy hyr hyp
  intro p hp
  have hl : 2*b ≤ leakLimit α p := by
    unfold b leakLimit
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right (hmin p hp) (by positivity))
  linarith only [hl,(abs_lt.mp (hf.2 p hp)).1]

theorem gaussian_stationary {α reg : ℝ} (ha : 0 < α) (hreg : 0 < reg)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∃ η : ℝ, 0 < η ∧ Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ ∀ g : ℝ, |g| ≤ 1 → ∀ w, update (sampleDesign (V d) d X) (reg*d/N d) (g • U d) w = w →
        (w ≠ 0 → η*‖w‖ < ‖planePerp (U d) (V d) w‖) ∧
        ∀ z, OnPlane (U d) (V d) z → η/(1+η)*‖z‖ ≤ dist w z})
      atTop (𝓝 0) := by
  let R := √((2*α+1)/reg)
  have hR : 0 < R := by unfold R; positivity
  have hR' : 2*α < reg*R^2 := by
    unfold R
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ hreg.ne']
    linarith
  let B := (3/2*(√α+1)^2+1)/α
  have hB : 3/2*(√α+1)^2 < α*B := by
    unfold B
    rw [mul_div_cancel₀ _ ha.ne']
    linarith
  let K := 1+4*reg/α
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨η,hη,hh⟩ := gaussian_cone ha hR.le hk hd hv hr
  have ht := hh.add (gaussian_cone_bounds V hd ha hr hB hreg hR hR')
  rw [add_zero] at ht
  refine ⟨η,hη,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_⟩
  filter_upwards [hv,hr.eventually (lt_mem_nhds (half_lt_self ha)),eventually_gt_atTop 0]
    with d h h' hd'
  have hn := (lt_div_iff₀ (show (0:ℝ) < d by positivity)).mp h'
  have hp : 0 < (N d:ℝ) := lt_trans (by positivity) hn
  have hb : |1-2*(reg*d/N d)| ≤ K := by
    have h₀ : 0 ≤ reg*d/N d := by positivity
    have h₁ : 2*(reg*d/N d) ≤ 4*reg/α := by
      rw [← mul_div_assoc,div_le_div_iff₀ hp ha]
      linarith only [mul_le_mul_of_nonneg_left hn.le hreg.le]
    unfold K
    rw [abs_le]
    constructor <;> linarith
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro X hx
  by_contra hf
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hf
  apply hx
  intro g hg w hw
  have hl := hf.1 _ _ hb hg
  have hw' := hf.2.2 _ _ hw
  exact ⟨cone_fixed hl hη hw' hw, fun z hz => cone_distance hl hη (planePerp_norm h)
    ((planePerp_kernel _ _ _).mpr hz) hw' hw⟩


theorem update_growth [NeZero n] {X : Fin n → Example E} {C : ℝ} (hc : 0 ≤ C)
    (hx : ∀ i, validPair (X i)) (hs : StackControl X u C) (ρ : ℝ) (w : E) :
    ‖update X ρ u w‖ ≤ (|1-2*ρ|+32*C^2)*‖w‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let z := ∑ i, (X i).grad u w
  have hz : ‖z‖ ≤ 16*n*C^2*‖w‖ := by
    by_cases h : z = 0
    · rw [h,norm_zero]
      positivity
    have hp (i : Fin n) :
        ⟪(X i).grad u w,z⟫_ℝ ≤ 16*(fieldSize (X i) u w * fieldSize (X i) u z) := by
      have h₁ := pair_modulus (hx i) u w 0 z
      have h₂ : fieldSize (X i) u 0 = 0 := by simp [fieldSize,pairFieldsSq]
      have h₃ (r : ℝ) (hr : 0 ≤ r) : √(modSq r 0) = 8*r := by
        rw [show modSq r 0 = (8*r)^2 by unfold modSq; ring,sqrt_sq (by positivity)]
      rw [Example.grad_zero,sub_zero,sub_zero,h₂,h₃ (fieldSize (X i) u w) (sqrt_nonneg _)] at h₁
      exact (le_abs_self _).trans (h₁.trans (by right; ring))
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
    rw [← sq,← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold z
    rw [sum_inner]
    apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i).trans
    rw [← Finset.mul_sum]
    have ht := cross_estimate (by positivity) (by positivity) (hs w) (hs z)
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 16)).trans (by right; ring)
  have he : update X ρ u w = (1-2*ρ) • w - (2*(n:ℝ)⁻¹) • z := by
    simp only [update,empGrad,Fintype.card_fin,z]
    module
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*(n:ℝ)⁻¹)]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))).trans
  right
  field_simp
  ring

theorem cone_successor {P : E →L[ℝ] E} {D : E → E} {C R η : ℝ}
    (hc : 0 < C) (he : 0 < η) (hl : ConeLeak P D R η)
    {w : E} (hw : 0 < ‖w‖) (hr : ‖w‖ ≤ R) (hd : ‖D w‖ ≤ C*‖w‖)
    (hp : ‖P w‖ ≤ min η (η/C)*‖w‖) :
    min η (η/C)*‖D w‖ < ‖P (D w)‖ := by
  have h := hl w hw hr (hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hw.le))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ η/C))
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  linarith [mul_pos he hw]

theorem eventual_gate_fixed {X : Fin n → Example E} {ρ : ℝ} {w : ℕ → E} {x : E}
    (hs : ∀ᶠ i in atTop, w (i+1) = update X ρ u (w i))
    (hw : Tendsto w atTop (𝓝 x)) : update X ρ u x = x := by
  have h := ((energy_update_continuous X ρ u).tendsto x).comp hw
  exact tendsto_nhds_unique (h.congr' (f₂ := fun i => w (i+1)) (hs.mono fun _ hi => hi.symm))
    (hw.comp (tendsto_add_atTop_nat 1))

end
end GaussianComparison.Attention.Shortcut
