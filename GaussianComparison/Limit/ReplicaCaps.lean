/- A uniform exponential moment for a root projection and an orthogonal
projection of a spherical word. Both exceptional sets use the same moment. -/
import GaussianComparison.Limit.HierCoupUp
import GaussianComparison.Limit.HierTiltUp
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {p : ℕ}

def slope (r : ℝ) := r / (1-r^2)
def peakRate (r : ℝ) := slope r * r - Cf r
def boost (r v w : ℝ) := slope r * v + ((v-r)^2+w^2)/2

theorem cap_gap {r v w : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (h : v^2+w^2 < 1) :
    boost r v w ≤ peakRate r + C2 v w := by
  have hd : 0 < 1-r^2 := by nlinarith
  have hx : 0 < 1-v^2-w^2 := by linarith
  have ht := log_le_sub_one_of_pos (div_pos hx hd)
  rw [log_div hx.ne' hd.ne'] at ht
  have he : boost r v w ≤ slope r * v + ((v-r)^2+w^2)/(2*(1-r^2)) := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [sq_nonneg r]))
  apply he.trans
  unfold peakRate Cf C2 slope
  field_simp at ht ⊢
  linarith

private theorem boost_grid {r v w x y h : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : v ≤ |x|) (hy : w ≤ |y|)
    (hx' : |x| ≤ v+h) (hy' : |y| ≤ w+h) (hx1 : |x| ≤ 1) (hy1 : |y| ≤ 1) :
    boost r x y ≤ boost r v w + (slope r + 2)*h := by
  have hd : 0 < 1-r^2 := by nlinarith
  have hs : r ≤ slope r := by
    rw [slope,le_div_iff₀ hd]; nlinarith [mul_nonneg hr (sq_nonneg r)]
  have he (a b : ℝ) (_ha : 0 ≤ a) (hb : a ≤ |b|) (hc : |b| ≤ a+h) (ht : |b| ≤ 1) :
      b^2 ≤ a^2 + 2*h := by
    nlinarith [sq_abs b,mul_le_mul_of_nonneg_left (show |b| + a ≤ 2 by linarith)
      (sub_nonneg.mpr hb)]
  have h0 := mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx') (sub_nonneg.mpr hs)
  unfold boost
  nlinarith [he v x hv hx hx' hx1,he w y hw hy hy' hy1,mul_nonneg hr (show 0 ≤ h by linarith)]

def cosine (d : Fin p → ℝ) (R : Mat p 1) := ip d R / √(p:ℝ)
def boosted (r : ℝ) (d e : Fin p → ℝ) (R : Mat p 1) :=
  exp (p * boost r (cosine d R) (cosine e R))

private theorem project_unit {d : Fin p → ℝ} (hd : ∑ k, d k ^ 2 = 1)
    {R : Mat p 1} (hR : sqn R = p) : |ip d R| ≤ √p := by
  refine Real.abs_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d fun k => R k 0
  rw [hd, ← sqn_eq,hR,one_mul] at h; exact h

private theorem bins {N : ℕ} (hN : 0 < N) (hp : 0 < p) {d : Fin p → ℝ}
    (hd : ∑ k, d k ^ 2 = 1) {R : Mat p 1} (hR : sqn R = p) :
    ∃ j : Fin (N+1), √p*((j:ℝ)/N) ≤ |ip d R| ∧ (j:ℝ)/N ≤ |cosine d R| ∧
      |cosine d R| ≤ (j:ℝ)/N+1/N ∧ |cosine d R| ≤ 1 := by
  have h := project_unit hd hR
  obtain ⟨j,hj,hj'⟩ := grid_pt hp hN h
  refine ⟨j,hj,?_⟩
  have hs : 0 < √(p:ℝ) := by positivity
  rw [cosine,abs_div,abs_of_pos hs,le_div_iff₀ hs,div_le_iff₀ hs,div_le_iff₀ hs]
  exact ⟨by rwa [mul_comm],by rwa [mul_comm],by simpa using h⟩

set_option maxHeartbeats 800000 in
theorem cap_moment {r η : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ d e : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 →
      ∑ k, d k * e k = 0 →
      Integrable (boosted r d e) (shellUnif p) ∧
      ∫ R, boosted r d e R ∂shellUnif p ≤ exp (p * (peakRate r + η)) := by
  let δ := η/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 ((slope r + 2)/δ))
  have hn : (0:ℝ) < N := by linarith [(le_max_left (1:ℝ) ((slope r + 2)/δ)).trans hN.le]
  have hstep : (slope r + 2)*(1/(N:ℝ)) ≤ δ := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hn,mul_comm]
    exact (div_le_iff₀ hδ).mp ((le_max_right ..).trans hN.le)
  let v := fun j : Fin (N+1) => (j:ℝ)/N
  let I := Fin (N+1) × Fin (N+1)
  have hc : ∀ᶠ p : ℕ in atTop, ∀ j k : Fin (N+1), ∀ d e : Fin p → ℝ,
      ∑ i, d i ^ 2 = 1 → ∑ i, e i ^ 2 = 1 → ∑ i, d i * e i = 0 →
      (shellUnif p).real {R | √p * v j ≤ |ip d R| ∧ √p * v k ≤ |ip e R|} ≤
        if v j ^ 2 + v k ^ 2 < 1 then 4 * exp (-(p * (C2 (v j) (v k) - δ))) else 0 := by
    rw [eventually_all]; intro j; rw [eventually_all]; intro k
    unfold v
    exact cap4 (by positivity) (by positivity) hδ
  have ht := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  filter_upwards [hc,eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop
    ((Fintype.card I:ℝ)*4))] with p hcap hp ht' d e hd he hde
  have := isProbabilityMeasure_shellUnif p
  let E := fun q : I => {R | √p*v q.1 ≤ |ip d R| ∧ √p*v q.2 ≤ |ip e R|}
  let W := fun q : I => exp (p * (boost r (v q.1) (v q.2) + δ))
  let G := fun q : I => (E q).indicator (fun _ => W q)
  have hm (q) : MeasurableSet (E q) := (measurableSet_le measurable_const
    (measurable_ip d).abs).inter (measurableSet_le measurable_const (measurable_ip e).abs)
  have hi (q) : Integrable (G q) (shellUnif p) := (integrable_const _).indicator (hm q)
  have hsum := integrable_finsetSum univ (fun q _ => hi q)
  have hs : ∀ᵐ R ∂shellUnif p, boosted r d e R ≤ ∑ q, G q R := by
    filter_upwards [ae_sqn_shellUnif hp] with R hR
    obtain ⟨j,hj,hx,hx',hx1⟩ := bins (Nat.cast_pos.mp hn) hp hd hR
    obtain ⟨k,hk,hy,hy',hy1⟩ := bins (Nat.cast_pos.mp hn) hp he hR
    have hg (q) : 0 ≤ G q R := indicator_nonneg (fun _ _ => (exp_pos _).le) _
    refine le_trans ?_ (single_le_sum (f := fun q => G q R) (fun q _ => hg q) (mem_univ (j,k)))
    unfold G
    rw [indicator_of_mem (show R ∈ E (j,k) from ⟨hj,hk⟩)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((boost_grid hr hr' (by positivity)
      (by positivity) hx hy hx' hy' hx1 hy1).trans (add_le_add le_rfl hstep)) (Nat.cast_nonneg _))
  have hi' : Integrable (boosted r d e) (shellUnif p) := by
    refine hsum.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have hd' := measurable_ip d
      have he' := measurable_ip e
      unfold boosted boost cosine
      fun_prop
    filter_upwards [hs] with R hR
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < boosted r d e R from exp_pos _)]; exact hR
  refine ⟨hi',(integral_mono_ae hi' hsum hs).trans ?_⟩
  rw [integral_finsetSum _ (fun q _ => hi q)]
  have heach (q : I) : ∫ R, G q R ∂shellUnif p ≤ 4 * exp (p * (peakRate r + 2*δ)) := by
    unfold G
    rw [integral_indicator (hm q),setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hcap q.1 q.2 d e hd he hde) (exp_pos _).le).trans ?_
    split
    · rename_i h
      rw [mul_assoc,← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left (cap_gap hr hr' h) (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    rw [zero_mul]; positivity
  refine (sum_le_sum (fun q _ => heach q)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht' (exp_pos _).le).trans_eq ?_
  change exp (p*δ) * _ = _
  rw [← exp_add]
  unfold δ; congr 1; ring
