import GaussianComparison.Quant.ClipProcess

/-! Uniform control of both conditional means on a compact range of pivots. -/
namespace GaussianComparison.Quant.ClipField
open MeasureTheory Real ClipDrift ClipODE Innovation ClipProcess Set
noncomputable section
variable {rd : ℝ → ℝ} {B α : ℝ}

def rate (rd : ℝ → ℝ) (test : Bool) (x d a : ℝ) :=
  (if test then 1 else d/a)*mean rd test (x/d)

def bound (B α : ℝ) := 20*(B^2+1)/(α-1)

theorem stable (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (ha : 1 < α)
    (test : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    |rate rd test x (α-1+t) α - rate rd test y (α-1+t) α| ≤ bound B α * |x-y| := by
  let d := α-1+t
  have hd : 0 < d := by unfold d; linarith [ht.1]
  have h : |if test then (1:ℝ) else d/α| ≤ 1 := by
    split
    · norm_num
    rw [abs_of_nonneg (div_nonneg hd.le (by linarith)),div_le_one (by linarith)]
    unfold d; linarith [ht.2]
  have hl := (global hr hb test).dist_le_mul (x/d) (y/d)
  rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hd] at hl
  unfold rate
  rw [← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) h).trans (hl.trans ?_)
  change 20*(B^2+1)*(|x-y|/d) ≤ 20*(B^2+1)/(α-1)*|x-y|
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by unfold d; linarith [ht.1])

theorem uniform (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (ha : 1 < α)
    (test : Bool) (M : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∀ x ∈ Icc 0 M, ∀ d ∈ Icc (α-1) α, ∀ u a : ℝ,
      |u-d| ≤ η → |a-α| ≤ η →
      |rate rd test x u a - rate rd test x d α| ≤ δ := by
  let b := (α-1)/2
  let K := Icc (0:ℝ) M ×ˢ Icc b (α+1) ×ˢ Icc b (α+1)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hb' : 0 < b := by unfold b; linarith
  let f := fun z : ℝ × ℝ × ℝ => rate rd test z.1 z.2.1 z.2.2
  have hf : ContinuousOn f K := by
    have h1 : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.1/z.2.1) K :=
      continuousOn_fst.div (continuous_fst.comp continuous_snd).continuousOn
        (fun _ hz => (hb'.trans_le hz.2.1.1).ne')
    have h2 : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.1/z.2.2) K :=
      (continuous_fst.comp continuous_snd).continuousOn.div
        (continuous_snd.comp continuous_snd).continuousOn
        (fun _ hz => (hb'.trans_le hz.2.2.1).ne')
    refine ContinuousOn.mul ?_ ((global hr hb test).continuous.comp_continuousOn h1)
    cases test
    · exact h2
    exact continuousOn_const
  obtain ⟨ε,he,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf) δ hd
  refine ⟨min (ε/2) (min b 1),by positivity,fun x hx d hd u a hu ha' => ?_⟩
  have H (w z : ℝ) (hw : w ∈ Icc (α-1) α) (hz : |z-w| ≤ min (ε/2) (min b 1)) :
      z ∈ Icc b (α+1) ∧ dist z w < ε := by
    obtain ⟨h1,h2,h3⟩ := (show _ ∧ _ ∧ _ by simpa only [le_min_iff] using hz)
    rw [Real.dist_eq]
    unfold b at *
    exact ⟨⟨by linarith [hw.1,(abs_le.mp h2).1],by linarith [hw.2,(abs_le.mp h3).2]⟩,
      by linarith⟩
  have h1 := H d u hd hu
  have h2 := H α a ⟨by linarith,le_rfl⟩ ha'
  have h3 : (x,d,α) ∈ K := ⟨hx,⟨by unfold b; linarith [hd.1],by linarith [hd.2]⟩,
    by unfold b; linarith,by linarith⟩
  have hp := h (x,u,a) ⟨hx,h1.1,h2.1⟩ (x,d,α) h3 (by
    simp [Prod.dist_eq,h1.2,h2.2])
  rw [Real.dist_eq] at hp
  exact hp.le

def good (l : Limits) (rd : ℝ → ℝ) (n p : ℕ) (α η δ : ℝ) (x : Past) :=
  (∀ i < p, |x.1 i/p-(α-1+(i:ℝ)/p)| ≤ η) ∧
    ∀ test j, j ≤ p → |deviation l rd test n j x| ≤ p*δ

def approx (rd : ℝ → ℝ) (test : Bool) (n p : ℕ) (α δ L : ℝ) (x : Past) :=
  (∀ j ≤ p, |total rd test n j x / p -
    ScalarPath.drift p j (field rd test n p x) (fun i => state rd i x / p)| ≤ δ) ∧
  ∀ i < p, ∀ y : ℝ, |field rd test n p x i (state rd i x/p) -
    rate rd test y (α-1+(i:ℝ)/p) α| ≤ δ + L*|state rd i x/p-y|

theorem estimates (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (ha : 1 < α)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ l : Limits, ∃ η > 0, ∀ (n p : ℕ), 0 < p → |n/(p:ℝ)-α| ≤ η →
      ∀ x, good l rd n p α η δ x → ∀ test, approx rd test n p α δ (bound B α) x := by
  let M := 2+cap B+δ
  let b := (α-1)/2
  have hm : 0 < M := by unfold M cap; positivity
  have hb' : 0 < b := by unfold b; linarith
  let l : Limits := ⟨M/b,α+1,by positivity,by linarith⟩
  choose e he he' using fun test => uniform hr hb ha test M hd
  let η := min (min (e true) (e false)) (min b 1)
  have hη : 0 < η := lt_min (lt_min (he _) (he _)) (lt_min hb' zero_lt_one)
  refine ⟨l,η,hη,fun n p hp hn x hx test => ?_⟩
  have hp' : (0:ℝ) < p := by positivity
  have hηb : η ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hn' : 1 ≤ n/(p:ℝ) := by unfold b at *; linarith [(abs_le.mp hn).1]
  have ht (i : ℕ) (hi : i < p) : i/(p:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp').mpr (by exact_mod_cast hi.le)⟩
  have hD (i : ℕ) (hi : i < p) : x.1 i/p ∈ Icc b (α+1) := by
    have h := abs_le.mp (hx.1 i hi)
    unfold b at *
    constructor <;> linarith [(ht i hi).1,(ht i hi).2,h.1,h.2]
  have hv (i : ℕ) (hi : i < p) (hs : state rd i x / p ≤ M) :
      state rd i x / x.1 i ≤ l.V := by
    rw [← div_div_div_cancel_right₀ hp'.ne']
    exact div_le_div₀ hm.le hs hb' (hD i hi).1
  have hs := path_bound l n hr hb hp x (by unfold M; linarith : 1+cap B+δ < M)
    hv (hx.2 true)
  have hc (i : ℕ) (hi : i < p) : scale test n (x.1 i) ∈ Icc 0 l.C := by
    unfold scale
    split
    · exact ⟨zero_le_one,l.hc⟩
    rw [← div_div_div_cancel_right₀ hp'.ne']
    exact ⟨div_nonneg (hb'.le.trans (hD i hi).1) (zero_le_one.trans hn'),
      (div_le_self (hb'.le.trans (hD i hi).1) hn').trans (hD i hi).2⟩
  constructor
  · intro j hj
    rw [residual l test n hp x (fun i hi => hv i (hi.trans_le hj) (hs i (hi.trans_le hj).le))
      (fun i hi => hc i (hi.trans_le hj)),abs_div,abs_of_pos hp',div_le_iff₀ hp',mul_comm]
    exact hx.2 test j hj
  intro i hi y
  have heη : η ≤ e test := by
    cases test
    · exact (min_le_left _ _).trans (min_le_right _ _)
    exact (min_le_left _ _).trans (min_le_left _ _)
  have h := he' test (state rd i x/p) ⟨div_nonneg (state_nonneg _ _ _) hp'.le,hs i hi.le⟩
    (α-1+(i:ℝ)/p) ⟨by linarith [(ht i hi).1],by linarith [(ht i hi).2]⟩
    _ _ ((hx.1 i hi).trans heη) (hn.trans heη)
  have eq : field rd test n p x i (state rd i x/p) =
      rate rd test (state rd i x/p) (x.1 i/p) (n/(p:ℝ)) := by
    simp only [field,scale,rate,div_div_div_cancel_right₀ hp'.ne']
  rw [eq]
  exact (abs_sub_le _ _ _).trans (add_le_add h (stable hr hb ha test (ht i hi) _ _))
open ProbabilityTheory Filter Topology GaussianComparison.Gauss

structure Sample (d : ℕ → ℕ) (μ : ℕ → Measure Past) : Prop where
  pairs : ∀ p, fresh (μ p) p
  pivots : ∀ p (i : Fin p), IdentDistrib (fun x => x.1 i.val) Chi.stat (μ p)
    (gaussPi (d p+i.val+1))

theorem probability (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B) (ha : 1 < α)
    {d : ℕ → ℕ} {μ : ℕ → Measure Past} [∀ p, IsProbabilityMeasure (μ p)]
    (h : Sample d μ) (hd : Tendsto (fun p => ((d p:ℝ)+p)/p) atTop (𝓝 α))
    (l : Limits) {η δ : ℝ} (he : 0 < η) (hδ : 0 < δ) :
    Tendsto (fun p => (μ p).real {x | ¬good l rd (d p+p) p α η δ x}) atTop (𝓝 0) := by
  let E := fun (p : ℕ) (test : Bool) =>
    {x | ∃ j ≤ p, (p:ℝ)*δ < |deviation l rd test (d p+p) j x|}
  have ht (test : Bool) : Tendsto (fun p => (μ p).real (E p test)) atTop (𝓝 0) := by
    have H := tendsto_one_div_atTop_nhds_zero_nat.mul_const
      ((∫ z, ClipMoments.envelope B l.V l.C z ^ 2 ∂ClipMoments.law)/δ^2)
    rw [zero_mul] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
    refine (concentration l test (d p+p) hr hb (h.pairs p)
      (by positivity : 0 < (p:ℝ)*δ)).trans_eq ?_
    field_simp
  let D := fun (p : ℕ) => {x : Past | ∃ i : Fin p, η/2 <
    |x.1 i.val/p-((α-1)+((i.val:ℝ)+1)/p)|}
  have hg : Tendsto (fun p => (μ p).real (D p)) atTop (𝓝 0) :=
    Diagonals.uniform μ _ d h.pivots ha hd (half_pos he)
  have H := hg.add ((ht true).add (ht false))
  simp only [add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos he))]
    with p hp
  refine (measureReal_mono (μ:=μ p) (s₂:=D p ∪ (E p true ∪ E p false)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _))
  intro x hx
  by_contra hn
  simp only [Set.mem_union,not_or] at hn
  apply hx
  constructor
  · intro i hi
    have hh : |x.1 i/p-((α-1)+((i:ℝ)+1)/p)| ≤ η/2 :=
      le_of_not_gt fun hu => hn.1 ⟨⟨i,hi⟩,hu⟩
    rw [add_div] at hh
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
      show (0:ℝ) ≤ 1/p by positivity]
  intro test j hj
  apply le_of_not_gt
  cases test
  · exact fun hu => hn.2.2 ⟨j,hj,hu⟩
  exact fun hu => hn.2.1 ⟨j,hj,hu⟩

end
end GaussianComparison.Quant.ClipField
