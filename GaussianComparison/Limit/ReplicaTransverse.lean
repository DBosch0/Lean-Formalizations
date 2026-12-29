import GaussianComparison.Limit.ReplicaFree
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {p : ℕ}

def ortho (hp : 2 ≤ p) : Fin p → ℝ := Pi.single ⟨1,by omega⟩ 1
def axis0 (hp : 2 ≤ p) := HierCode.e0 (by omega : 0 < p)
def rest (hp : 2 ≤ p) (R : Mat p 1) :=
  if 0 < pn2 (by omega : 0 < p) (fun k => R k 0) then
    ed (by omega : 0 < p) (fun k => R k 0) else ortho hp

theorem ortho_unit (hp : 2 ≤ p) :
    ∑ i, ortho hp i ^ 2 = 1 ∧ ∑ i, axis0 hp i * ortho hp i = 0 := by
  simp [axis0,HierCode.e0,ortho,Pi.single_apply,ite_pow]

theorem rest_unit (hp : 2 ≤ p) (R : Mat p 1) :
    ∑ i, rest hp R i ^ 2 = 1 ∧ ∑ i, axis0 hp i * rest hp R i = 0 := by
  unfold rest
  split
  · exact ⟨ed_sq _ ‹_›,ed_e0 ..⟩
  exact ortho_unit hp

theorem rest_meas (hp : 2 ≤ p) : Measurable (rest hp) := by
  unfold rest
  refine Measurable.ite ?_ ?_ measurable_const
  · unfold pn2; apply measurableSet_lt <;> fun_prop
  refine measurable_pi_iff.mpr fun k => ?_
  unfold ed pn2
  split <;> fun_prop

theorem cosine_unit (hp : 0 < p) {d : Fin p → ℝ} (hd : ∑ k, d k ^ 2 = 1)
    {R : Mat p 1} (hR : sqn R = p) : |cosine d R| ≤ 1 := by
  rw [cosine,abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (by positivity),one_mul]
  apply Real.abs_le_sqrt
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d fun k => R k 0
  rw [hd,← sqn_eq,hR,one_mul] at h; exact h

theorem transverse_bound (hp : 2 ≤ p) {R : Mat p 1} (hR : sqn R = p) (S : Mat p 1) :
    |frob R S / p - cosine (axis0 hp) R * cosine (axis0 hp) S| ≤
      |cosine (rest hp R) S| := by
  have hp0 : 0 < p := by omega
  let z := fun k => R k 0
  have he : frob R S / p - cosine (axis0 hp) R * cosine (axis0 hp) S = pz hp0 z S / p := by
    rw [axis0,cosine,cosine,ip_e0,ip_e0,div_mul_div_comm,← pow_two,sq_sqrt (Nat.cast_nonneg _),
      ← sub_div]
    simp only [pz,ip,z,frob,Fin.sum_univ_one]
  rw [he]
  by_cases h : 0 < pn2 hp0 z
  · have hs : √(pn2 hp0 z) ≤ √p := by
      apply sqrt_le_sqrt
      rw [pn2]
      exact (sub_le_self _ (sq_nonneg _)).trans (by rw [← hR,sqn_eq])
    rw [pz_ed hp0 h,rest,ite_eq_left h,cosine,abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p),abs_div,abs_of_nonneg (sqrt_nonneg _)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      (Nat.cast_nonneg p)).trans_eq ?_
    rw [div_eq_div_iff (by positivity) (by positivity),mul_right_comm,← pow_two,
      sq_sqrt (Nat.cast_nonneg _),mul_comm]
  have hz := le_antisymm (not_lt.mp h) (pn2_nonneg hp0 z)
  have he0 : pz hp0 z S = 0 := by
    rw [pn2_eq] at hz
    rw [pz,ip,sum_eq_single (⟨0,hp0⟩ : Fin p),sub_self]
    · intro k _ hk
      have hh := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz k (mem_univ _)
      rw [ite_eq_right hk] at hh
      simp [sq_eq_zero_iff.mp hh]
    simp
  rw [he0,zero_div,abs_zero]; exact abs_nonneg _
end GaussianComparison.Limit.Replica
