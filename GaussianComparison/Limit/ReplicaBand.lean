/- Shrinking energy windows for the original ensemble. -/
import GaussianComparison.Limit.ReplicaEnergy
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open PureCode FiniteRank
attribute [local instance] code_prob
variable {n p m : ℕ}

def missed (c d : ℝ) (X : Mat n p) (R : Mat p 1) :=
  if d < |√(value X R) - c| then (1:ℝ) else 0

def lost (b c d : ℝ) (z : Mat n p × Code p m) :=
  ∑ i, prob b z.1 z.2 i * missed c d z.1 (z.2 i)

def spill (m : ℕ) (b c d : ℝ) (X : Mat n p) :=
  ∫ C, lost b c d (X,C) ∂codeMeas p m

theorem lost_meas (b c d : ℝ) :
    Measurable (lost (n := n) (p := p) (m := m) b c d) := by
  have h (i : Fin m) : Measurable (fun z : Mat n p × Code p m =>
      boltz b z.1 (z.2 i)) := by simp only [boltz,sqn,frob,Matrix.mul_apply]; fun_prop
  refine Finset.measurable_fun_sum _ fun i _ =>
    ((h i).div (Finset.measurable_fun_sum _ fun j _ => h j)).mul ?_
  unfold missed
  refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
  simp only [value,sqn,frob,Matrix.mul_apply]
  fun_prop

theorem lost_box [NeZero m] (b c d : ℝ) (z : Mat n p × Code p m) :
    lost b c d z ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (prob_unit ..).1 (by unfold missed; split <;> simp)
  · refine le_trans (sum_le_sum fun i _ => ?_) (prob_sum b z.1 z.2).le
    exact mul_le_of_le_one_right (prob_unit ..).1 (by unfold missed; split <;> simp)

theorem spill_meas (m : ℕ) (b c d : ℝ) :
    Measurable (spill (n := n) (p := p) m b c d) :=
  by apply StronglyMeasurable.measurable; apply StronglyMeasurable.integral_prod_right; exact (lost_meas ..).stronglyMeasurable

theorem spill_box [NeZero m] (b c d : ℝ) (X : Mat n p) :
    spill m b c d X ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg fun _ => (lost_box ..).1
  · apply le_trans (le_abs_self _)
    have h := norm_integral_le_of_norm_le_const (μ := codeMeas p m)
      (f := fun C => lost b c d (X,C)) (C := 1) (ae_of_all _ fun C => by
        rw [norm_eq_abs,abs_of_nonneg (lost_box ..).1]; exact (lost_box ..).2)
    simpa [spill,Real.norm_eq_abs] using h

theorem lost_le {d : ℝ} (_hd : 0 < d) (b c : ℝ) (hn : 0 < n)
    (x : (Noise n p 1 → ℝ) × Code p m) :
    d * lost b c d (Xc x.1,x.2) ≤ deviation b (c*n) x / n := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [le_div_iff₀ hn',lost,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  rw [mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prob_unit ..).1
  have he : vR n p x.1 (x.2 i) = √(value (Xc x.1) (x.2 i)) * n := by
    have h0 : 0 ≤ sqn (Xc x.1 * x.2 i) := by
      unfold sqn frob; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
    rw [vR,value,sqrt_mul hn'.le,sqrt_div h0]
    field_simp
    rw [sq_sqrt hn'.le]
    ring
  rw [he,← sub_mul,abs_mul,abs_of_pos hn']
  apply mul_le_mul_of_nonneg_right _ hn'.le
  unfold missed
  split
  · rw [mul_one]; exact le_of_lt (by assumption)
  · rw [mul_zero]; exact abs_nonneg _

variable {α γ b : ℝ} {N P : ℕ → ℕ}
theorem spill_markov (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < b) (hs : Sizes α N P)
    (j : ℕ) {d : ℝ} (hd : 0 < d) :
    d * (d * (Xlaw (N j) (P j)).real
      {X | d ≤ spill (Mcode γ (P j)) b (√(sq α γ)) d X}) ≤
      (∫ x, deviation b (√(sq α γ)*N j) x ∂μ γ N P j) / N j := by
  let c := √(sq α γ)
  let M := Mcode γ (P j)
  have : NeZero M := ⟨(Mcode_pos ..).ne'⟩
  have hm : Measurable (Xc (n := N j) (p := P j) (k := 1)) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    simp only [Xc, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    exact measurable_const.mul (measurable_pi_apply _)
  have hi : Integrable (spill M b c d) (Xlaw (N j) (P j)) := by
    refine (integrable_const (1:ℝ)).mono' (spill_meas ..).aestronglyMeasurable ?_
    filter_upwards with X
    rw [norm_eq_abs,abs_of_nonneg (spill_box ..).1]; exact (spill_box ..).2
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => (spill_box ..).1) hi d
  refine (mul_le_mul_of_nonneg_left h hd.le).trans ?_
  have hi' : Integrable (fun x => lost b c d (Xc x.1,x.2)) (μ γ N P j) := by
    refine (integrable_const (1:ℝ)).mono'
      ((lost_meas ..).comp ((hm.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_eq_abs,abs_of_nonneg (lost_box ..).1]; exact (lost_box ..).2
  have hl := integral_mono (hi'.const_mul d) ((deviation_int hα hγ hb hs j).div_const (N j : ℝ))
    (fun x => lost_le hd b c (hs.pos j).1 x)
  rw [integral_const_mul,integral_div,μ,integral_prod _ hi'] at hl
  rw [← map_Xc_gam (k := 1),integral_map hm.aemeasurable (spill_meas ..).aestronglyMeasurable]
  exact hl

/-- A deterministic shrinking window, valid for typical matrices under Xlaw. -/
theorem shrinking_window (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < b) (hs : Sizes α N P) :
    ∃ d : ℕ → ℝ, (∀ j, 0 < d j) ∧ Tendsto d atTop (𝓝 0) ∧
      ProbTo0 (fun j => Xlaw (N j) (P j))
        (fun j => {X | d j ≤ spill (Mcode γ (P j)) b (√(sq α γ)) (d j) X}) := by
  let E := fun j => (∫ x, deviation b (√(sq α γ)*N j) x ∂μ γ N P j) / N j
  have he (j) : 0 ≤ E j :=
    div_nonneg (integral_nonneg (fun x => deviation_nn _ _ x)) (Nat.cast_nonneg _)
  let d := fun j : ℕ => √(√(E j) + 1/((j:ℝ)+1))
  have hd (j) : 0 < d j := by unfold d; positivity
  have ht : Tendsto (fun j => √(E j)) atTop (𝓝 0) := by
    simpa [E] using (selected_energy hα hγ hb hs).sqrt
  refine ⟨d,hd,?_,?_⟩
  · simpa [d] using (ht.add tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
  refine squeeze_zero (fun j => measureReal_nonneg) (fun j => ?_) ht
  apply le_of_mul_le_mul_left _ (mul_pos (hd j) (hd j))
  rw [mul_assoc]
  refine (spill_markov hα hγ hb hs j (hd j)).trans ?_
  rw [← pow_two,show d j ^ 2 = √(E j) + 1/((j:ℝ)+1) from sq_sqrt (by positivity)]
  change E j ≤ _
  nlinarith [sq_sqrt (he j),show 0 ≤ 1/((j:ℝ)+1)*√(E j) by positivity]

theorem spill_ray {dimB : ℕ → ℕ} (s : Band dimB) {c d r : ℝ} (hd : 0 < d) (hc : d ≤ c) (hb : 0 ≤ b)
    (hn : 0 < n) (hr : 0 < r) (hsize : r * (↑(dimB p+1 : ℕ):ℝ) = n)
    (X : Mat n (dimB p+1)) (hl : s.l p = dW r X (s.o p))
    (he : s.d p = fun i => dW r X ((s.o p).succAbove i))
    (h₁ : s.b p = (c-d)^2) (h₂ : s.c p = (c+d)^2) :
    spill (m+1) b c d X = ((m:ℝ)+1) * s.test p (mix m b X 1) (s.inside p)ᶜ := by
  let S := (Icc (s.b p) (s.c p))ᶜ
  let F := fun R => S.indicator (fun _ => (1:ℝ)) (value X R)
  have hm : MeasurableSet S := measurableSet_Icc.compl
  have hf : Measurable F := (measurable_const.indicator hm).comp (value_meas X)
  have hu (R) : |F R| ≤ 1 := by unfold F; rw [Set.indicator]; split <;> simp
  have hmiss (R) : missed c d X R = F R := by
    have hv : 0 ≤ value X R := div_nonneg
      (by unfold sqn frob; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
      (Nat.cast_nonneg _)
    have h : value X R ∈ Icc (s.b p) (s.c p) ↔ |√(value X R) - c| ≤ d := by
      rw [Set.mem_Icc,h₁,h₂,← Real.le_sqrt (sub_nonneg.mpr hc) hv,
        ← Real.sqrt_le_left (by linarith : 0 ≤ c+d),abs_le]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    simp only [missed,F,S,Set.indicator,mem_compl_iff,h,not_le]
  have h := marked_code hn b X m 1 hf hu
  simp only [pow_one] at h
  unfold spill lost
  simp_rw [hmiss]
  rw [h]
  congr 1
  have hray := shell_to_ray hn X (s.o p) hr hsize
    (F := S.indicator (mix m b X 1)) ((mix_properties m hb X 1).1.measurable.indicator hm)
  rw [← hl,← he] at hray
  refine Eq.trans ?_ (hray.trans ?_)
  · apply integral_congr_ae
    filter_upwards with R
    unfold F
    simp only [Set.indicator,mul_ite,mul_zero,mul_one]
    split_ifs <;> rfl
  · unfold Band.test Band.inside
    apply integral_congr_ae
    filter_upwards with y
    simp only [S,Set.indicator,mem_compl_iff,Set.mem_preimage,Function.comp_apply]
end GaussianComparison.Limit.Replica
