import GaussianComparison.Attention.ShortcutSparseRead
namespace GaussianComparison.Attention.Shortcut
open Real Finset ContinuousLinearMap MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d : ℕ} {s : Finset (Fin n)}

def padRows (q : SparseVec s) : ExposureRows n := fun i =>
  if h : i ∈ s then (q (⟨i,h⟩,0),q (⟨i,h⟩,1)) else 0

theorem pad_mass (q : SparseVec s) : rowMass (padRows q) = ‖q‖^2 := by
  rw [rowMass,← Finset.sum_subset (subset_univ s) (fun i _ hi => by simp [padRows,hi]),
    EuclideanSpace.norm_eq,sq_sqrt (by positivity),Fintype.sum_prod_type,← Finset.sum_attach]
  change ∑ i : ↥s, _ = _
  apply Finset.sum_congr rfl
  intro i _
  simp [padRows,i.property,Fin.sum_univ_two,Real.norm_eq_abs]

theorem adjoint_read (v : E) (d : ℝ) (X : TrainingPairs E n) (q : SparseVec s) :
    adjoint (readMap (sampleDesign v d X) s 0) q = (1/2:ℝ) • alongRows (padRows q) X := by
  apply ext_inner_right ℝ
  intro z
  rw [adjoint_inner_left,real_inner_smul_left,← colMap_dot]
  change ⟪q,selectedFields (sampleDesign v d X) s 0 z⟫_ℝ = _
  rw [rowDot,← Finset.sum_subset (subset_univ s) (fun i _ hi => by simp [padRows,hi]),
    PiLp.inner_apply,Fintype.sum_prod_type,← Finset.sum_attach s]
  change _ = ∑ i : ↥s, _
  apply Finset.sum_congr rfl
  intro i _
  simp [padRows,i.property,Fin.sum_univ_two,selectedFields,sampleDesign,gaussianExample,
    colMap_apply,readPair,field,real_inner_smul_left,real_inner_comm z (X i).1,real_inner_comm z (X i).2]
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem combination_law {a : ExposureRows n} (ha : rowMass a = 1) :
    MeasurePreserving (alongRows a) (sampleLaw (tokenLaw E) n) (stdGaussian E) := by
  have hp := refresh_law (E := E) ha
  have hm : Measurable (alongRows (E := E) a) := by unfold alongRows; fun_prop
  refine ⟨hm,?_⟩
  have he : alongRows a ∘ (fun p : E × TrainingPairs E n => refreshRows a p.1 p.2) = Prod.fst :=
    funext fun p => along_refresh ha _ _
  rw [← hp.map_eq,Measure.map_map hm hp.measurable,he]
  exact measurePreserving_fst.map_eq

theorem sparse_test (b : OrthonormalBasis (Fin d) ℝ E) (hn : (n:ℝ) ≤ 5*d)
    (v : E) {q : SparseVec s} (hq : ‖q‖ = 1) :
    (sampleLaw (tokenLaw E) n).real {X |
      ‖adjoint (readMap (sampleDesign v d X) s 0) q‖ < √(n:ℝ)/8} ≤
      2*exp (-(d:ℝ)/64) := by
  have hp := combination_law (E := E) (a := padRows q) (by rw [pad_mass,hq,one_pow])
  have hm : MeasurableSet {x : E | 1/2*d < |‖x‖^2-(d:ℝ)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [show -(d:ℝ)/64 = -(d:ℝ)*(1/2)^2/16 by ring]
  refine le_trans (measureReal_mono ?_) ((hp.measureReal_preimage hm.nullMeasurableSet).le.trans
    (single_norm_tail b (by norm_num : (0:ℝ) < 1/2) (by norm_num)))
  intro X hx
  simp only [Set.mem_ofPred_eq,adjoint_read,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hx
  have hi := pow_lt_pow_left₀ hx (by positivity) (by decide : 2 ≠ 0)
  rw [div_pow,sq_sqrt (by positivity)] at hi
  change 1/2*d < |‖alongRows (padRows q) X‖^2-(d:ℝ)|
  exact lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) (neg_le_abs _)

end
end GaussianComparison.Attention.Shortcut
