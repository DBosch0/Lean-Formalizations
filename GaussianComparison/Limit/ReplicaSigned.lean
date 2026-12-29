/- Joint off-diagonal law for bounded Lipschitz tests. -/
import GaussianComparison.Limit.ReplicaOff
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
attribute [local instance] code_prob
variable {n p m : ℕ}

def joint (T : Test) (γ β : ℝ) (n p : ℕ) :=
  orig0 γ β n p fun C X i j => omitDiag i j (T.F (gL0 C X i j) (gR0 C i j))

def conditional (T : Test) (β : ℝ) (m : ℕ) (X : Mat n p) :=
  ∫ C, off T β X C ∂codeMeas p (m+1)

theorem conditional_meas (T : Test) (β : ℝ) (m : ℕ) :
    Measurable (conditional T β m (n := n) (p := p)) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (off_meas T β).stronglyMeasurable

theorem conditional_unit (T : Test) (β : ℝ) (m : ℕ) (X : Mat n p) :
    |conditional T β m X| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  filter_upwards with C
  rw [Real.norm_eq_abs]
  exact off_unit ..

theorem joint_conditional (T : Test) {γ : ℝ} (β : ℝ) (n : ℕ) (hM : Mcode γ p = m+1) :
    joint T γ β n p = ∫ X, conditional T β m X ∂Xlaw n p := by
  have hi : Integrable (fun z : Mat n p × Code p (m+1) => off T β z.1 z.2)
      ((Xlaw n p).prod (codeMeas p (m+1))) := by
    refine (integrable_const (1:ℝ)).mono' (off_meas T β).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact off_unit ..
  unfold conditional joint orig0
  rw [hM,integral_integral_swap (f := fun X C => off T β X C) hi]
  simp only [off,omitDiag,kernel,mul_ite,mul_zero]
  rfl

set_option maxHeartbeats 1000000 in
theorem conditional_off {dimB : ℕ → ℕ} (s : Band dimB) (n m : ℕ → ℕ) (X : ∀ j, Mat (n j) (dimB j+1))
    (r : ℕ → ℝ) {β L U l q A B : ℝ} (hb0 : 0 ≤ β) (hL : 0 < L) (hq : 0 < q)
    (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1) (ha : A = l*B/q) (hb : B = 1-s.h)
    (hn : ∀ j, 0 < n j) (hr : ∀ j, 0 < r j)
    (hsize : ∀ j, r j * (↑(dimB j+1 : ℕ):ℝ) = n j)
    (hl : ∀ j, s.l j = dW (r j) (X j) (s.o j))
    (hd : ∀ j, s.d j = fun i => dW (r j) (X j) ((s.o j).succAbove i))
    (bounds : ∀ j i, dW (r j) (X j) i ∈ Icc L U)
    (hbot : Tendsto s.l atTop (𝓝 l)) (hlo : Tendsto s.b atTop (𝓝 q))
    (hhi : Tendsto s.c atTop (𝓝 q))
    (hloc : Tendsto (fun j => ((m j:ℝ)+1) * s.test j (mix (m j) β (X j) 1) (s.inside j)ᶜ)
      atTop (𝓝 0))
    (T : Test) (ht : target T.F A B = 0) :
    Tendsto (fun j => conditional T β (m j) (X j)) atTop (𝓝 0) := by
  let f := fun j => mix (m j) β (X j) 1
  let M := fun j => (m j:ℝ)+1
  have hnorm (j) : M j * (∫ y, f j (ray (s.o j) (s.l j) (s.d j) y) ∂gaussPi (dimB j+1)) = 1 := by
    rw [hl,hd]
    exact mix_normalised _ hb0 (hn j) (hr j) (hsize j) _ _
  let S := of_weight s f M (fun j => mix_properties _ hb0 _ 1) (by intro j; unfold M; positivity)
    (by intro j; simpa only [Band.test,indicator_univ,Function.comp_def] using hnorm j)
    hloc hbot hlo hhi
  have hfull (j i) : dfull (s.o j) (s.l j) (s.d j) i = dW (r j) (X j) i := by
    rw [hl,hd,dfull_dW]
  have hc : ContinuousAt (wordError A B U) (point l q (1-s.h)) := by
    have hh : point l q (1-s.h) 1 ≠ 0 := hq.ne'
    have hclip {f : Record → ℝ} (hf : ContinuousAt f (point l q (1-s.h))) : ContinuousAt (fun z => clip (f z)) (point l q (1-s.h)) := continuousAt_const.min (continuousAt_const.max hf)
    unfold wordError
    have h (i : Fin 4) : ContinuousAt (fun z : Record => z i) (point l q (1-s.h)) := (continuous_apply i).continuousAt
    exact (((hclip ((((h 0).mul (h 2)).div (h 1) hh).sub continuousAt_const).abs).add (hclip ((h 2).sub continuousAt_const).abs)).add (hclip ((continuousAt_const.mul (h 3)).div (h 1) hh))).add (hclip (h 3))
  have he := selected_test S (loss_meas ..) hc (C := 4) (by
    filter_upwards with j
    filter_upwards with z
    rw [abs_of_nonneg (loss_range ..).1]; exact (loss_range ..).2)
  have hz : wordError A B U (point l q (1-s.h)) = 0 := by
    simp [wordError,point,clip,ha,hb]
  rw [hz] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := (he.const_mul 2).div_const (ε/2)
  rw [mul_zero,zero_div] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hε))] with j hj
  rw [Real.dist_eq,sub_zero]
  exact (off_bound (m j) hb0 (hr j) (hn j) (hsize j) (X j) (s.o j) (s.l j) (s.d j)
    (funext (hfull j)) hA hB hL (bounds j) T ht (half_pos hε)).trans_lt
    ((add_lt_add_right hj (ε/2)).trans_eq (add_halves ε))

def Test.center (T : Test) (A B : ℝ) : Test where
  F x y := (T.F x y - target T.F A B)/2
  lip := by
    intro x y z w
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [T.lip x y z w,abs_nonneg (T.F x y - T.F z w)]
  unit := by
    intro x y
    have hu := abs_le.mp (T.unit x y)
    have hv := abs_le.mp (T.unit A B)
    have hw := abs_le.mp (T.unit (-A) (-B))
    unfold target
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Test.center_zero (T : Test) (A B : ℝ) : target (T.center A B).F A B = 0 := by
  simp only [Test.center,target]; ring

private theorem center_sum [NeZero m] (T : Test) (A B β : ℝ) (X : Mat n p) (C : Code p m) :
    off T β X C = 2 * off (T.center A B) β X C +
      target T.F A B * (1 - ∑ i, prob β X C i ^ 2) := by
  let w := prob β X C
  have hw : ∑ i, w i = 1 := prob_sum ..
  have h : 1 - ∑ i, w i ^ 2 = ∑ i, ∑ j, omitDiag i j (w i*w j) := by
    have he (i j) : omitDiag i j (w i*w j) = w i*w j - if i = j then w i ^ 2 else 0 := by
      by_cases h : i = j <;> simp [h,omitDiag,pow_two]
    simp only [he,sum_sub_distrib,← mul_sum,hw,mul_one,sum_ite_eq,Finset.mem_univ,ite_true]
  unfold off
  rw [h,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold omitDiag
  split
  · ring
  simp only [kernel,Test.center,w]
  ring

private theorem off_int (T : Test) (β : ℝ) (X : Mat n p) (m : ℕ) :
    Integrable (off T β X) (codeMeas p (m+1)) := by
  have hm := (off_meas (n := n) (p := p) (m := m+1) T β).comp
    (show Measurable (fun C : Code p (m+1) => (X,C)) from measurable_const.prodMk measurable_id)
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with C
  rw [Real.norm_eq_abs]
  exact off_unit ..

private theorem center_cond (T : Test) (A B β : ℝ) (X : Mat n p) (hn : 0 < n) (m : ℕ) :
    conditional T β m X = 2 * conditional (T.center A B) β m X +
      target T.F A B * (1 - ((m:ℝ)+1) * ∫ R, mix m β X 2 (value X R) ∂shellUnif p) := by
  have hi : Integrable (fun C => ∑ i, prob β X C i ^ 2) (codeMeas p (m+1)) := by
    refine integrable_finsetSum _ fun i _ => (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      simp only [prob,part,boltz,sqn,frob,Matrix.mul_apply]; fun_prop
    filter_upwards with C
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (prob_unit ..).1 (prob_unit ..).2
  have hm := marked_code hn β X m 2 (F := fun _ => 1) measurable_const (A := 1) (fun _ => by simp)
  simp only [mul_one] at hm
  unfold conditional
  simp_rw [center_sum T A B β X]
  have hj : Integrable (fun C => 1 - ∑ i, prob β X C i ^ 2) (codeMeas p (m+1)) := (integrable_const _).sub hi
  rw [integral_add ((off_int (T.center A B) β X m).const_mul 2) (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,hm]
set_option maxHeartbeats 800000 in
theorem orig_joint_limit {dimB : ℕ → ℕ} (n m : ℕ → ℕ) (r : ℕ → ℝ) {γ α β κ l q A B : ℝ} (T : Test)
    (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1) (hAB : A = l*B/q)
    (ha : 0 < α) (hk : 0 < κ) (hb : κ < β) (hq : 0 < q)
    (scale : (q-l) / √q = 1/(α*κ)) (hn : ∀ j, 0 < n j) (hr : ∀ j, 0 < r j)
    (hsize : ∀ j, r j * (↑(dimB j+1 : ℕ):ℝ) = n j) (hr' : Tendsto r atTop (𝓝 α))
    (hM : ∀ j, Mcode γ (dimB j+1) = m j+1)
    (G : ∀ j, Set (Mat (n j) (dimB j+1))) (hg : ∀ j, (G j).Nonempty)
    (hm : ∀ j, MeasurableSet (G j))
    (hbad : ProbTo0 (fun j => Xlaw (n j) (dimB j+1)) (fun j => (G j)ᶜ))
    (hs : ∀ X : ∀ j, Mat (n j) (dimB j+1), (∀ j, X j ∈ G j) →
      ∃ (s : Band dimB) (L U : ℝ), 0 < L ∧ B = 1-s.h ∧
      (∀ j, s.l j = dW (r j) (X j) (s.o j)) ∧
      (∀ j, s.d j = fun i => dW (r j) (X j) ((s.o j).succAbove i)) ∧
      (∀ j i, s.l j ≤ dW (r j) (X j) i) ∧ (∀ j i, dW (r j) (X j) i ∈ Icc L U) ∧
      Tendsto s.l atTop (𝓝 l) ∧ Tendsto s.b atTop (𝓝 q) ∧ Tendsto s.c atTop (𝓝 q) ∧
      Tendsto (fun j => ((m j:ℝ)+1) * s.test j (mix (m j) β (X j) 1) (s.inside j)ᶜ)
        atTop (𝓝 0)) :
    Tendsto (fun j => joint T γ β (n j) (dimB j+1) /
      (1 - orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0))
      atTop (𝓝 (target T.F A B)) := by
  have hp := orig_limit n m r ha hk hb hq scale hn hr hsize hr' hM G hg hm hbad (by
    intro X hx
    obtain ⟨s,L,U,hL,_,h⟩ := hs X hx
    exact ⟨s,L,U,hL,h⟩)
  have hc : Tendsto (fun j => joint T γ β (n j) (dimB j+1))
      atTop (𝓝 (target T.F A B * (κ/β))) := by
    simp_rw [fun j => joint_conditional T β (n j) (hM j)]
    apply average_good _ G hg hm hbad _ (fun j => conditional_meas T β (m j))
      (fun j => conditional_unit T β (m j))
    intro X hx
    obtain ⟨s,L,U,hL,hsB,hl,hd,hmin,bounds,hbot,hlo,hhi,hloc⟩ := hs X hx
    have hz := conditional_off s n m X r (hk.trans hb).le hL hq hA hB hAB hsB hn hr hsize
      hl hd bounds hbot hlo hhi hloc (T.center A B) (T.center_zero A B)
    have hdg := conditional_diagonal s n m X r ha hk hb hL hq scale hn hr hsize hr'
      hl hd hmin bounds hbot hlo hhi hloc
    have ht := (hz.const_mul 2).add (((tendsto_const_nhds (x := (1:ℝ))).sub hdg).const_mul
      (target T.F A B))
    rw [mul_zero,zero_add,sub_sub_cancel] at ht
    apply ht.congr'
    filter_upwards with j
    rw [center_cond T A B β (X j) (hn j),hl,hd,
      shell_to_ray (hn j) (X j) (s.o j) (hr j) (hsize j) (mix_properties _ (hk.trans hb).le _ 2).1.measurable]
  have hden := (tendsto_const_nhds (x := (1:ℝ))).sub hp
  rw [sub_sub_cancel] at hden
  have hne := (div_pos hk (hk.trans hb)).ne'
  have hres := hc.div hden hne
  rw [mul_div_cancel_right₀ _ hne] at hres
  exact hres
end GaussianComparison.Limit.Replica
