/- The code and the leaf noise rotate together in the outer Gibbs law. -/
import GaussianComparison.Limit.ReplicaRotate
import GaussianComparison.Limit.ReplicaRightRoot
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {p m : ℕ}

def bias (A : ℝ) (g : Fin p → ℝ) (C : Code p m) (i : Fin m) := √A * ip g (C i)
def outerFail (A B τ k b ε : ℝ) (g : Fin p → ℝ) (C : Code p m) :=
  repeatsOrFar (√B) ε C (indexProb (bias A g C) (bulkField τ C) b k)

theorem outer_meas (A B τ k b ε : ℝ) (g : Fin p → ℝ) :
    Measurable (outerFail (m := m) A B τ k b ε g) := by
  apply repeats_meas measurable_id
  refine measurable_pi_iff.mpr fun i => index_meas ?_ ?_ b k i
  · unfold bias ip; fun_prop
  · unfold bulkField; fun_prop

theorem index_rotate {O : Mat p p} (ho : Oᵀ * O = 1) (τ k b : ℝ)
    (a : Fin m → ℝ) (C : Code p m) :
    indexProb a (bulkField τ (fun i => O * C i)) b k = indexProb a (bulkField τ C) b k := by
  let V := bulkField τ (fun i => O * C i)
  let W := bulkField τ C
  have hf (i y) : field a V i (rot O y) = field a W i y := by
    have hm : V i = rot O (W i) := by
      funext j
      simp only [V,W,bulkField,rot,Matrix.mul_apply,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [field,field,hm,dotProduct,dotProduct,rot_dot ho]
  have hz (y) : Z a V b (rot O y) = Z a W b y := by simp only [Z,hf]
  have h : MeasurePreserving (rot O) (gaussPi p) (gaussPi p) := mp_orth ho
  have changeVar (f : (Fin p → ℝ) → ℝ) (hm : Measurable f) :
      ∫ y, f y ∂gaussPi p = ∫ y, f (rot O y) ∂gaussPi p := by
    simpa only [h.map_eq] using integral_map (μ := gaussPi p) h.measurable.aemeasurable
      hm.aestronglyMeasurable
  funext i
  change indexProb a V b k i = indexProb a W b k i
  rw [indexProb,indexProb,N,N,changeVar (numerator a V b k i)
    (by unfold numerator Z field dotProduct; fun_prop),changeVar (fun y => Z a V b y ^ (k/b))
    (by unfold Z field dotProduct; fun_prop)]
  simp only [numerator,hf,hz]

theorem outer_align (hp : 0 < p) (A B τ k b ε : ℝ) (g : Fin p → ℝ) :
    ∫ C, outerFail A B τ k b ε g C ∂codeMeas p m =
    ∫ C, rightError hp (√A*radiusRatio g) τ k b (√B) ε C ∂codeMeas p m := by
  obtain ⟨O,hO,ho⟩ := axis_rotation hp g
  have hm : Measurable (fun (C : Code p m) i => O * C i) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun l => ?_
    simp only [Matrix.mul_apply]; fun_prop
  conv_lhs => rw [← codeMeas_map_orth (M := m) hO]
  rw [integral_map hm.aemeasurable (outer_meas ..).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun C => ?_)
  have ha : bias A g (fun i => O * C i) = rootField hp (√A*radiusRatio g) C := by
    funext i
    unfold bias
    rw [← show ip (rot O (rootVec hp (radiusRatio g))) (O * C i) = ip g (O * C i) by rw [ho],
      show ip (rot O (rootVec hp (radiusRatio g))) (O * C i) = _ from ip_orth hO _ _]
    simp [ip,rootVec,rootField]; ring
  have he (i j) : gR0 (fun i => O * C i) i j = gR0 C i j := by
    simp only [gR0,frob_eq_trace,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Oᵀ,hO,
      Matrix.one_mul]
  simp only [outerFail,ha,index_rotate hO]
  simp only [rightError,repeatsOrFar,he]
end GaussianComparison.Limit.Replica
