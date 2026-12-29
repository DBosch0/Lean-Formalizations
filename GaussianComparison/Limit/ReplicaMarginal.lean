/- The single-word marginal in the eigenbasis of the matrix. -/
import GaussianComparison.Limit.ReplicaAxes
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
attribute [local instance] code_prob
variable {n p m : ℕ}

theorem mix_rot (m : ℕ) (β : ℝ) (X : Mat n p) (q : ℝ) :
    mix m β (X * Oev X) 1 q = mix m β X 1 q := by
  let G := fun C : Fin m → Mat p 1 => weight (β*n) (part β X C) (√q) ^ 1
  have hg : Measurable G := by
    have := part_meas (m := m) β X
    unfold G weight; fun_prop
  change _ = ∫ C, G C ∂codeMeas p m
  conv_rhs => rw [← codeMeas_map_orth (Oev_orth X)]
  have hm : Measurable (fun C : Fin m → Mat p 1 => fun k => Oev X * C k) :=
    measurable_pi_iff.mpr fun k => (measurable_mul_mat _).comp (measurable_pi_apply k)
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simp only [mix,G,part,boltz,Matrix.mul_assoc]

theorem axis_meas : Measurable (axis (p := p)) := by
  exact measurable_pi_iff.mpr fun k => (measurable_mat_entry k 0).div_const _

theorem axis_law (hp : 0 < p) :
    (shellUnif p).map axis = (gaussPi p).map nrm := by
  let V := fun u : Mat p 1 => fun k => u k 0
  have hv : Measurable V := measurable_pi_iff.mpr fun k => measurable_mat_entry _ _
  have := isProbabilityMeasure_shellUnif p
  have : IsProbabilityMeasure (unitUnif p) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_smul_mat _).aemeasurable).mpr inferInstance
  have hm : (unitUnif p).map V = (gaussPi p).map nrm := by
    ext A hA
    rw [Measure.map_apply hv hA, Measure.map_apply measurable_nrm hA]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (unitUnif_real_eq_gauss hp hA)
  rw [← hm,unitUnif,Measure.map_map hv (measurable_smul_mat _)]
  congr 1
  funext R k
  simp [axis,V,div_eq_inv_mul]

theorem record_nrm (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ)
    (z : Fin (p+1) → ℝ) (hz : 0 < rad z) :
    record o l d (nrm z) = record o l d z := by
  have hn : rad (nrm z) = 1 := by
    unfold rad at *
    simp only [nrm_sq,← sum_div,div_self hz.ne']
  have hc (i) : coord i (nrm z) = coord i z := by rw [coord,hn,div_one,nrm_sq]; rfl
  have hr : ray o l d (nrm z) = ray o l d z := by
    unfold rad at hn
    unfold ray
    rw [hn,div_one]
    simp only [nrm_sq,← mul_div_assoc,← sum_div]
  simp only [record,hr,hc,other]

def shellRec (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ) (R : Mat (p+1) 1) :=
  record o l d (axis R)

theorem shell_ray (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ)
    {R : Mat (p+1) 1} (hR : sqn R = (↑(p+1:ℕ):ℝ)) :
    ray o l d (axis R) = Q (dfull o l d) R := by
  have h : ∑ k, axis R k ^ 2 = 1 := right_sum (Nat.succ_pos p) hR
  rw [ray,h,div_one]; rfl

set_option maxHeartbeats 600000 in
theorem code_record (m : ℕ) {α β : ℝ} (hb : 0 ≤ β) (ha : 0 < α) (hn : 0 < n)
    (hsize : α * (↑(p+1:ℕ):ℝ) = n) (X : Mat n (p+1)) (o : Fin (p+1))
    (l : ℝ) (d : Fin p → ℝ) (hd : dfull o l d = dW α X)
    {g : Record → ℝ} (hg : Measurable g) {K : ℝ} (hk : ∀ z, |g z| ≤ K) :
    (∫ C, ∑ i, prob β (X * Oev X) C i * g (shellRec o l d (C i)) ∂codeMeas (p+1) (m+1)) =
    ∫ z, g z ∂selected o l d ((m:ℝ)+1) (mix m β X 1) := by
  have hp := Nat.succ_pos p
  have hf := mix_properties m hb X 1
  have hm := marked_code hn β (X * Oev X) m 1 (F := fun R => g (shellRec o l d R))
    (hg.comp ((record_meas ..).comp axis_meas)) (A := K) (fun _ => hk _)
  simp only [pow_one] at hm
  rw [hm,selected_int _ _ _ (by positivity) hf.1.measurable (fun x => (hf.2.2 x).1) hg]
  let H := fun z => mix m β X 1 (ray o l d z) * g (record o l d z)
  have hh : Measurable H := (hf.1.measurable.comp (show Measurable (ray o l d) by
    unfold ray; fun_prop)).mul (hg.comp (record_meas ..))
  apply congrArg (fun x : ℝ => ((m:ℝ)+1)*x)
  refine Eq.trans (b := ∫ R, H (axis R) ∂shellUnif (p+1)) (integral_congr_ae ?_) ?_
  · filter_upwards [ae_sqn_shellUnif hp] with R hR
    unfold H value
    rw [mix_rot,Matrix.mul_assoc,sqn_axes ha hp hsize,mul_div_cancel_left₀ _
      (by positivity : (n:ℝ) ≠ 0),shell_ray o l d hR,hd]
    rfl
  rw [← integral_map axis_meas.aemeasurable hh.aestronglyMeasurable,axis_law hp,
    integral_map measurable_nrm.aemeasurable hh.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [rad_pos hp] with z hz
  have hr : ray o l d (nrm z) = ray o l d z :=
    congrFun (record_nrm o l d z hz) 1
  unfold H
  rw [hr,record_nrm o l d z hz]
end GaussianComparison.Limit.Replica
