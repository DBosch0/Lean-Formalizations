import GaussianComparison.Attention.ShortcutProbability
import GaussianComparison.Attention.ShortcutInnovation

/-! Theorem 6.2. Simultaneous entrywise approximation by a random envelope.
The row index may vary along an arbitrary filter, in particular convergence in probability. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

variable {I Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} {L : Filter I} {n : I → ℕ}
  {z : ∀ i, Fin (n i) → Ω} {X Y : ∀ i, Fin (n i) → ℝ} {f g : Ω → ℝ}

def ArrayApprox (L : Filter I) (μ : Measure Ω) (z : ∀ i, Fin (n i) → Ω)
    (X : ∀ i, Fin (n i) → ℝ) (f : Ω → ℝ) : Prop :=
  Moments μ f ∧ ∃ e : Ω → ℝ, Moments μ e ∧ (∀ w, |f w| ≤ e w) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, ∀ j, |X i j - f (z i j)| ≤ δ * e (z i j)

theorem Moments.absolute (hf : Moments μ f) : Moments μ (fun w => |f w|) :=
  ⟨hf.cont.abs,fun p hp => by simpa only [Real.norm_eq_abs] using (hf.lp p hp).norm⟩

theorem array_exact (L : Filter I) (z : ∀ i, Fin (n i) → Ω) (hf : Moments μ f) :
    ArrayApprox L μ z (fun i j => f (z i j)) f := by
  refine ⟨hf,_,hf.absolute,fun _ => le_rfl,fun δ hd => Eventually.of_forall fun i j => ?_⟩
  rw [sub_self,abs_zero]
  positivity

theorem ArrayApprox.plus (hx : ArrayApprox L μ z X f) (hy : ArrayApprox L μ z Y g) :
    ArrayApprox L μ z (fun i j => X i j + Y i j) (fun w => f w + g w) := by
  obtain ⟨hf,e,he,ha,hx⟩ := hx
  obtain ⟨hg,d,hd,hb,hy⟩ := hy
  refine ⟨hf.plus hg,_,he.plus hd,fun w => (abs_add_le _ _).trans
    (add_le_add (ha w) (hb w)),fun δ h => ?_⟩
  filter_upwards [hx δ h,hy δ h] with i hi hj j
  rw [add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hi j) (hj j))

theorem ArrayApprox.minus (hx : ArrayApprox L μ z X f) (hy : ArrayApprox L μ z Y g) :
    ArrayApprox L μ z (fun i j => X i j - Y i j) (fun w => f w - g w) := by
  obtain ⟨hf,e,he,ha,hx⟩ := hx
  obtain ⟨hg,d,hd,hb,hy⟩ := hy
  refine ⟨hf.minus hg,_,he.plus hd,fun w => (abs_sub _ _).trans
    (add_le_add (ha w) (hb w)),fun δ h => ?_⟩
  filter_upwards [hx δ h,hy δ h] with i hi hj j
  rw [sub_sub_sub_comm,mul_add]
  exact (abs_sub _ _).trans (add_le_add (hi j) (hj j))

theorem ArrayApprox.times (hx : ArrayApprox L μ z X f) (hy : ArrayApprox L μ z Y g) :
    ArrayApprox L μ z (fun i j => X i j * Y i j) (fun w => f w * g w) := by
  obtain ⟨hf,e,he,ha,hx⟩ := hx
  obtain ⟨hg,d,hd,hb,hy⟩ := hy
  refine ⟨hf.times hg,_,he.times hd,fun w => ?_,fun δ h => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (ha w) (hb w) (abs_nonneg _) ((abs_nonneg _).trans (ha w))
  filter_upwards [hx 1 one_pos,hx (δ/3) (by positivity),hy (δ/3) (by positivity)]
    with i h1 hi hj j
  have he' := (abs_nonneg _).trans (ha (z i j))
  have hd' := (abs_nonneg _).trans (hb (z i j))
  have hb' : |X i j| ≤ 2*e (z i j) := by
    linarith only [abs_sub_abs_le_abs_sub (X i j) (f (z i j)),h1 j,ha (z i j)]
  rw [show X i j * Y i j - f (z i j) * g (z i j) =
    X i j * (Y i j-g (z i j)) + (X i j-f (z i j))*g (z i j) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hb' (hj j) (abs_nonneg _) (by positivity))
    (mul_le_mul (hi j) (hb _) (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)


variable [IsProbabilityMeasure μ]

theorem array_scalar (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ∀ i, Fin (n i) → Ω)
    {a : I → ℝ} {b : ℝ} (ha : Tendsto a L (𝓝 b)) :
    ArrayApprox L μ z (fun i _ => a i) (fun _ => b) := by
  refine ⟨constantMom _ _,_,constantMom _ (|b|+1),fun _ => by linarith,fun δ hd => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ha δ hd] with i hi j
  rw [Real.dist_eq] at hi
  nlinarith [mul_nonneg hd.le (abs_nonneg b)]

theorem ArrayApprox.powers (hx : ArrayApprox L μ z X f) (p : ℕ) :
    ArrayApprox L μ z (fun i j => X i j ^ p) (fun w => f w ^ p) := by
  induction p with
  | zero => simpa only [pow_zero] using
      (array_scalar μ z (tendsto_const_nhds (x := (1:ℝ)) (f := L)))
  | succ p ih => simpa only [pow_succ] using ih.times hx

theorem ArrayApprox.slope [OpensMeasurableSpace Ω] (hx : ArrayApprox L μ z X f)
    {q : Ω → FieldPair} (hq : Continuous q) :
    ArrayApprox L μ z (fun i j => score 1 (teacherField (q (z i j))) (X i j))
      (fun w => score 1 (teacherField (q w)) (f w)) := by
  obtain ⟨hf,e,he,ha,hx⟩ := hx
  have hc : Continuous (fun w => score 1 (teacherField (q w)) (f w)) := by
    have h := hf.cont
    unfold score residual teacherField teacherLogit deviationAt
    fun_prop
  have h (w : Ω) := score_delta (deviation_bound (teacherLogit (q w))) zero_le_one
    (by norm_num) (f w) 0
  refine ⟨⟨hc,fun _ _ => (memLp_const (1/2:ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact (h w).1)⟩,_,
    he.plus (constantMom μ (1/2:ℝ)),fun w => ?_,fun δ hd => ?_⟩
  · exact (h w).1.trans (le_add_of_nonneg_left ((abs_nonneg _).trans (ha w)))
  filter_upwards [hx δ hd] with i hi j
  exact (score_delta (deviation_bound _) zero_le_one (by norm_num) _ _).2.2.trans
    ((hi j).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hd.le))

omit [IsProbabilityMeasure μ] in
theorem ArrayApprox.mean (hx : ArrayApprox L μ z X f)
    (hll : ∀ g : Ω → ℝ, Moments μ g →
      Tendsto (fun i => average g (z i)) L (𝓝 (∫ w, g w ∂μ))) :
    Tendsto (fun i => (∑ j, X i j)/(n i:ℝ)) L (𝓝 (∫ w, f w ∂μ)) := by
  obtain ⟨hf,e,he,ha,hx⟩ := hx
  let M := |∫ w, e w ∂μ| + 1
  have hm : (∫ w, e w ∂μ) < M := by unfold M; linarith [le_abs_self (∫ w, e w ∂μ)]
  have hp : 0 < M := by unfold M; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/2)/M
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hx δ hd,(hll e he).eventually (gt_mem_nhds hm),
    Metric.tendsto_nhds.mp (hll f hf) (ε/2) (half_pos hε)] with i hi hi' hi''
  refine lt_of_le_of_lt (dist_triangle _ (average f (z i)) _) ?_
  have ha' : dist ((∑ j, X i j)/(n i:ℝ)) (average f (z i)) ≤ δ * average e (z i) := by
    rw [Real.dist_eq,average,average,← sub_div,abs_div,Nat.abs_cast,← Finset.sum_sub_distrib,
      ← mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => hi j)) (by positivity)
  have hi₀ : average e (z i) < M := hi'
  have hle := ha'.trans_lt (mul_lt_mul_of_pos_left hi₀ hd)
  rw [show δ*M = ε/2 from div_mul_cancel₀ _ hp.ne'] at hle
  linarith


omit [IsProbabilityMeasure μ] in
theorem ArrayApprox.absolute (hx : ArrayApprox L μ z X f) :
    ArrayApprox L μ z (fun i j => |X i j|) (fun w => |f w|) := by
  obtain ⟨hf,e,he,ha,hx⟩ := hx
  refine ⟨hf.absolute,e,he,fun w => by simpa using ha w,fun δ hd => ?_⟩
  filter_upwards [hx δ hd] with i hi j
  exact (abs_abs_sub_abs_le _ _).trans (hi j)

theorem ArrayApprox.error_moment (hx : ArrayApprox L μ z X f)
    (hll : ∀ g : Ω → ℝ, Moments μ g →
      Tendsto (fun i => average g (z i)) L (𝓝 (∫ w, g w ∂μ))) {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun i => (∑ j, |X i j - f (z i j)| ^ p)/(n i:ℝ)) L (𝓝 0) := by
  have h := (((hx.minus (array_exact L z hx.1)).absolute).powers p).mean hll
  simpa [zero_pow hp] using h

def PairApprox (L : Filter I) (μ : Measure Ω) (z : ∀ i, Fin (n i) → Ω)
    (A : ∀ i, ExposureRows (n i)) (a : Ω → FieldPair) :=
  ArrayApprox L μ z (fun i j => (A i j).1) (fun w => (a w).1) ∧
  ArrayApprox L μ z (fun i j => (A i j).2) (fun w => (a w).2)

variable {A B : ∀ i, ExposureRows (n i)} {a b : Ω → FieldPair}

omit [IsProbabilityMeasure μ] in
theorem PairApprox.dot (ha : PairApprox L μ z A a) (hb : PairApprox L μ z B b)
    (hll : ∀ g : Ω → ℝ, Moments μ g →
      Tendsto (fun i => average g (z i)) L (𝓝 (∫ w, g w ∂μ))) :
    Tendsto (fun i => rowDot (A i) (B i)/(n i:ℝ)) L (𝓝 (starDot μ a b)) :=
  ((ha.1.times hb.1).plus (ha.2.times hb.2)).mean hll

theorem PairApprox.query [OpensMeasurableSpace Ω] (ha : PairApprox L μ z A a)
    {r : I → ℝ} {r₀ : ℝ} (hr : Tendsto r L (𝓝 r₀)) {q : Ω → FieldPair} (hq : Continuous q) :
    PairApprox L μ z (fun i j => normalizedScore (r i) (q (z i j)) (A i j))
      (fun w => normalizedScore r₀ (q w) (a w)) := by
  have hs := (array_scalar μ z hr).powers 2
  have ht := array_scalar μ z (tendsto_const_nhds (x := (2:ℝ)) (f := L))
  have h₁ := ((hs.times ha.1).times (ha.1.minus ha.2)).slope hq
  have h₂ := ((hs.times ha.2).times (ha.2.minus ha.1)).slope
    (q := fun w => (q w).swap) (by fun_prop)
  exact ⟨(h₁.times ((ht.times ha.1).minus ha.2)).minus (h₂.times ha.2),
    (h₂.times ((ht.times ha.2).minus ha.1)).minus (h₁.times ha.1)⟩

end
end GaussianComparison.Attention.Shortcut
