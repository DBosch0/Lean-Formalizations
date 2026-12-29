/- A local count is bounded by the difference of two shifted traces.
The discrete nature of counts removes the p^(-2) regularisation. -/
import GaussianComparison.Limit.EdgeCharge
import GaussianComparison.Limit.EdgeCrowding
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

variable {s d t B k : ℝ}

def count (X : MatX) (t : ℝ) := (neighbours (Ridge.eig X) (idx X) t).card

private theorem kernel {x : ℝ} (hs : 0 < s) (hd : 2*s ≤ d)
    (hx : 0 ≤ x) (hxt : x ≤ t) (ht : t ≤ d) :
    1 ≤ 4*(s+t)*((x+s)⁻¹-(x+d)⁻¹) := by
  have hd0 : 0 < d := by linarith
  have hv : 0 < x+d := by positivity
  have hu : 0 < x+s := by positivity
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hxt) (sub_nonneg.mpr (show s ≤ d by linarith)),
    mul_nonneg hu.le (show 0 ≤ 4*(d-s)-(x+d) by linarith)]

theorem count_trace (hs : 0 < s) (hd : 2*s ≤ d) (ht : 0 ≤ t) (htd : t ≤ d) (X : MatX) :
    (count X t:ℝ) ≤ 4*(s+t)*p*(bulk s X-bulk d X) := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  let S := univ.filter (· ≠ idx X)
  let f := fun i => 4*(s+t)*(weight s X i-weight d X i)
  have he : ∑ i ∈ S, f i = 4*(s+t)*p*(bulk s X-bulk d X) := by
    unfold bulk f S
    rw [← Finset.mul_sum,sum_sub_distrib,← mul_sub,mul_assoc _ (p:ℝ),mul_inv_cancel_left₀ hp.ne']
  rw [← he]
  have hnn (i) : 0 ≤ f i := by
    have hu : weight d X i ≤ weight s X i := inv_anti₀ (shift_pos hs X i) (by unfold pole; linarith)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  let U := neighbours (Ridge.eig X) (idx X) t
  refine le_trans (b:=∑ i ∈ U, f i) ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun i _ _ => hnn i))
  have hh (i) (hi : i ∈ U) : 1 ≤ f i := by
    have h := kernel hs hd (sub_nonneg.mpr (low_le X i)) (mem_filter.mp hi).2 htd
    unfold f weight pole
    simpa only [sub_sub_eq_add_sub,sub_add_eq_add_sub,sub_eq_add_neg,neg_sub,add_assoc,
      add_comm,add_left_comm,neg_add_rev,neg_neg] using h
  simpa [U,count] using (sum_le_sum hh : (∑ _i ∈ U, (1:ℝ)) ≤ ∑ i ∈ U, f i)

theorem local_count (w : Window (aspect n p) B (p:ℝ)⁻¹ (1/k^10))
    (hk : 2 ≤ k) (hp : k^48 ≤ (p:ℝ)) (hb : 8*B ≤ k)
    {X : MatX} (hx : X ∉ alert n p B k)
    (ht : 0 ≤ t) (htd : t ≤ 1/k^20) :
    (count X t:ℝ) ≤ 8*B*p*t/k^8 := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hb0 : 0 < B := by linarith [w.big]
  have hp0 : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hfee : fee B (1/k^10) X < 1/k^8 := lt_of_not_ge hx
  have hgood : X ∉ bad n p (1/k^10) := fun h =>
    hfee.not_ge ((one_div_le_one_div_of_le one_pos (one_le_pow₀ hk1)).trans
      (by rw [one_div_one]; exact fee_bad w X h))
  have hu := (fee_good w X hgood).trans (mul_le_mul_of_nonneg_left hfee.le hb0.le)
  have hd : 2*((p:ℝ)⁻¹)^2 ≤ (1/k^10)^2 := by
    field_simp
    calc
      _ ≤ k^21 := by rw [pow_succ k 20,mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ (p:ℝ)^2 := (pow_le_pow_right₀ hk1 (by decide : 21 ≤ 48)).trans (hp.trans (by nlinarith))
  have ht' : t ≤ (1/k^10)^2 := by rwa [div_pow,one_pow,← pow_mul]
  have hc := (count_trace (by positivity) hd ht ht' X).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  by_cases hn : count X t = 0
  · rw [hn,Nat.cast_zero]; positivity
  have hn1 : (1:ℝ) ≤ count X t := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh : 8*B ≤ (p:ℝ)*k^8 :=
    hb.trans ((show k ≤ k^8 by simpa using pow_le_pow_right₀ hk1 (by decide : 1 ≤ 8)).trans (le_mul_of_one_le_left (by positivity) hp1))
  have hz : 4*((p:ℝ)⁻¹)^2*p*(B*(1/k^8)) ≤ 1/2 := by field_simp; linarith
  rw [div_eq_mul_inv]
  simp only [one_div] at hc hz
  linarith only [hn1,hc,hz]
end GaussianComparison.Limit.Edge
