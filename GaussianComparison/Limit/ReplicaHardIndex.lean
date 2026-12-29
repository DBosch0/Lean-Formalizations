/- The distribution of the winning word, including its dependence on the code. -/
import GaussianComparison.Limit.ReplicaWinner
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {p m : ℕ} [Nonempty (Fin m)]

theorem hardIndex_meas {Ω : Type} [MeasurableSpace Ω] {a : Ω → Fin m → ℝ}
    {u : Ω → Fin m → Fin p → ℝ} (ha : Measurable a) (hu : Measurable u)
    (k : ℝ) (i : Fin m) : Measurable (fun x => hardIndex (a x) (u x) k i) := by
  have hf : Measurable (fun z : Ω × (Fin p → ℝ) => scores (a z.1) (u z.1) z.2) := by
    unfold scores field dotProduct; fun_prop
  have hz : Measurable (fun z : Ω × (Fin p → ℝ) => hardWeight (a z.1) (u z.1) k z.2) :=
    ((Measurable.iSup fun j => (measurable_pi_apply j).comp hf).const_mul k).exp
  have ht : Measurable (fun z : Ω × (Fin p → ℝ) => takes (a z.1) (u z.1) i z.2) :=
    Measurable.ite (measurableSet_eq_fun (winner_meas.comp hf) measurable_const)
      measurable_const measurable_const
  unfold hardIndex hardZ
  apply Measurable.div <;> apply StronglyMeasurable.measurable <;>
    apply StronglyMeasurable.integral_prod_right
  · exact (hz.mul ht).stronglyMeasurable
  · exact hz.stronglyMeasurable

def hardError (B τ k ε : ℝ) (a : Fin m → ℝ) (C : Code p m) :=
  repeatsOrFar (√B) ε C (hardIndex a (bulkField τ C) k)

theorem hardError_meas {Ω : Type} [MeasurableSpace Ω] {a : Ω → Fin m → ℝ} {C : Ω → Code p m}
    (ha : Measurable a) (hc : Measurable C) (B τ k ε : ℝ) :
    Measurable (fun x => hardError B τ k ε (a x) (C x)) := by
  refine repeats_meas hc (measurable_pi_iff.mpr fun i => hardIndex_meas ha ?_ k i) _ _
  unfold bulkField; fun_prop

theorem hardError_box (B τ k ε : ℝ) (a : Fin m → ℝ) (C : Code p m) :
    hardError B τ k ε a C ∈ Icc (0:ℝ) 1 := by
  let w := hardIndex a (bulkField τ C) k
  obtain ⟨hw,hs,_⟩ := hard_probs a (bulkField τ C) k
  have hsum : ∑ i,w i = 1 := hs
  change repeatsOrFar (√B) ε C w ∈ Icc (0:ℝ) 1
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split; exact mul_nonneg (hw i) (hw j); exact le_rfl
  · refine le_trans (b := ∑ i, ∑ j, w i * w j)
      (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ?_
    · split; exact le_rfl; exact mul_nonneg (hw i) (hw j)
    simp_rw [← mul_sum,hsum,mul_one]
    exact hsum.le

theorem winner_rotate {O : Mat p p} (ho : Oᵀ * O = 1) (τ k : ℝ)
    (a : Fin m → ℝ) (C : Code p m) :
    hardIndex a (bulkField τ (fun i => O * C i)) k = hardIndex a (bulkField τ C) k := by
  let V := bulkField τ (fun i => O * C i)
  let W := bulkField τ C
  have hf (y) : scores a V (rot O y) = scores a W y := by
    funext i
    have hm : V i = rot O (W i) := by
      funext j
      simp only [V,W,bulkField,rot,Matrix.mul_apply,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [scores,scores,field,field,hm,dotProduct,dotProduct,rot_dot ho]
  have h : MeasurePreserving (rot O) (gaussPi p) (gaussPi p) := mp_orth ho
  have changeVar (f : (Fin p → ℝ) → ℝ) (hm : Measurable f) :
      ∫ y, f y ∂gaussPi p = ∫ y, f (rot O y) ∂gaussPi p := by
    simpa only [h.map_eq] using integral_map (μ := gaussPi p) h.measurable.aemeasurable
      hm.aestronglyMeasurable
  funext i
  change hardIndex a V k i = hardIndex a W k i
  rw [hardIndex,hardIndex,hardZ,hardZ,changeVar (fun y => hardWeight a V k y * takes a V i y)
    ((hard_meas ..).mul (takes_meas ..)),changeVar _ (hard_meas a V k)]
  simp only [hardWeight,takes,hf]

theorem hard_align (hp : 0 < p) (A B τ k ε : ℝ) (g : Fin p → ℝ) :
    (∫ C, hardError B τ k ε (bias A g C) C ∂codeMeas p m) =
    ∫ C, hardError B τ k ε (rootField hp (√A*radiusRatio g) C) C ∂codeMeas p m := by
  obtain ⟨O,hO,ho⟩ := axis_rotation hp g
  have hm : Measurable (fun (C : Code p m) i => O * C i) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun l => ?_
    simp only [Matrix.mul_apply]; fun_prop
  have he : Measurable (fun C : Code p m => hardError B τ k ε (bias A g C) C) :=
    hardError_meas (by unfold bias ip; fun_prop) measurable_id B τ k ε
  conv_lhs => rw [← codeMeas_map_orth (M := m) hO]
  rw [integral_map hm.aemeasurable he.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun C => ?_)
  have ha : bias A g (fun i => O * C i) = rootField hp (√A*radiusRatio g) C := by
    funext i
    unfold bias
    rw [← show ip (rot O (rootVec hp (radiusRatio g))) (O * C i) = ip g (O * C i) by rw [ho],
      show ip (rot O (rootVec hp (radiusRatio g))) (O * C i) = _ from ip_orth hO _ _]
    simp [ip,rootVec,rootField]; ring
  have hov (i j) : gR0 (fun i => O * C i) i j = gR0 C i j := by
    simp only [gR0,frob_eq_trace,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Oᵀ,hO,
      Matrix.one_mul]
  simp only [hardError,ha,winner_rotate hO,repeatsOrFar,hov]
end GaussianComparison.Limit.Replica
