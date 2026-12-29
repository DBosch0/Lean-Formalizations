import GaussianComparison.Attention.ShortcutDelayResponsive
import GaussianComparison.Attention.ShortcutRegression
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace NNReal
noncomputable section

abbrev Channel (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev ChannelMap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :=
  E →L[ℝ] Channel n

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ}

def channel (X : Fin n → E) : ChannelMap E n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => WithLp.toLp 2 (fun i => ⟪X i,w⟫_ℝ)
    map_add' := by intro a b; ext i; simp [inner_add_right]
    map_smul' := by intro a b; ext i; simp [real_inner_smul_right] }

theorem channel_apply (X : Fin n → E) (w : E) (i : Fin n) :
    channel X w i = ⟪X i,w⟫_ℝ := rfl

theorem channel_adjoint (X : Fin n → E) (q : Channel n) :
    adjoint (channel X) q = ∑ i, q i • X i := by
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left,PiLp.inner_apply,sum_inner]
  simp [channel_apply,real_inner_smul_left,mul_comm]

theorem channel_cont : Continuous (channel (E := E) (n := n)) := by
  let L : (Fin n → E) →ₗ[ℝ] ChannelMap E n := {
    toFun := channel
    map_add' := by intro a b; ext w i; simp [channel_apply,inner_add_left]
    map_smul' := by intro a b; ext w i; simp [channel_apply,real_inner_smul_left] }
  exact L.continuous_of_finiteDimensional

def replaceColumn (e : E) (z : Channel n) (M : ChannelMap E n) :=
  M + rankOne ℝ (z-M e) e
def replaceRow (q : Channel n) (y : E) (M : ChannelMap E n) :=
  M + rankOne ℝ q (y-adjoint M q)

variable [MeasurableSpace E] [BorelSpace E]

def channelNoise (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) :=
  (sampleLaw (stdGaussian E) n).map channel

theorem channel_law :
    MeasurePreserving (channel (E := E) (n := n)) (sampleLaw (stdGaussian E) n) (channelNoise E n) :=
  ⟨channel_cont.measurable,rfl⟩

instance channelNoise.probability : IsProbabilityMeasure (channelNoise E n) :=
  ⟨by rw [channelNoise,Measure.map_apply channel_cont.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem law_cancel {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} {f : A → B} {g : B → C}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g)
    (hh : MeasurePreserving (g ∘ f) μ ρ) : MeasurePreserving g ν ρ := by
  refine ⟨hg,?_⟩
  rw [← hf.map_eq,Measure.map_map hg hf.measurable,hh.map_eq]

theorem replace_row_law {q : Channel n} (hq : ‖q‖ = 1) :
    MeasurePreserving (fun p : E × ChannelMap E n => replaceRow q p.1 p.2)
      ((stdGaussian E).prod (channelNoise E n)) (channelNoise E n) := by
  let a : Fin n → ℝ × ℝ := fun i => (q i,0)
  have ha : rowMass a = 1 := by
    have hh := EuclideanSpace.norm_sq_eq q
    simp [hq] at hh
    simpa [rowMass,a] using hh.symm
  have hf : MeasurePreserving (fun X : TrainingPairs E n => fun i => (X i).1)
      (sampleLaw (tokenLaw E) n) (sampleLaw (stdGaussian E) n) :=
    measurePreserving_pi (fun _ => tokenLaw E) (fun _ => stdGaussian E)
      (fun _ => measurePreserving_fst)
  have hp := channel_law.comp hf
  apply law_cancel ((MeasurePreserving.id (stdGaussian E)).prod hp)
    (by unfold replaceRow; fun_prop)
  convert hp.comp (refresh_law ha) using 1
  ext ⟨y,X⟩ w i
  simp [Function.comp_def,replaceRow,channel_apply,channel_adjoint,rankOne_apply,
    refreshRows,liftRows,alongRows,a,inner_add_left,real_inner_smul_left,mul_comm,inner_sub_left,sum_inner,mul_sub,Finset.mul_sum,mul_assoc,mul_left_comm]


theorem replace_column_law {e : E} (he : ‖e‖ = 1) (n : ℕ) :
    MeasurePreserving (fun p : Channel n × ChannelMap E n => replaceColumn e p.1 p.2)
      ((stdGaussian (Channel n)).prod (channelNoise E n)) (channelNoise E n) := by
  have hs : MeasurePreserving (fun x : ℝ => 2*x) teacherLaw (gaussianReal 0 1) := by
    refine ⟨by fun_prop,?_⟩
    rw [teacherLaw,gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext
    norm_num
  have ht : MeasurePreserving (WithLp.toLp 2) (sampleLaw (gaussianReal 0 1) n)
      (stdGaussian (Channel n)) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hz := ht.comp (measurePreserving_pi (fun _ => teacherLaw) (fun _ => gaussianReal 0 1)
    (fun _ => hs))
  have hi := (measurePreserving_pi (fun _ => teacherLaw.prod (stdGaussian E))
    (fun _ => stdGaussian E) (fun _ => injectField_law he)).comp (zip_samples teacherLaw (stdGaussian E) n)
  apply law_cancel (hz.prod channel_law) (by unfold replaceColumn; fun_prop)
  convert channel_law.comp hi using 1
  ext ⟨z,X⟩ w i
  simp [Function.comp_def,replaceColumn,rankOne_apply,channel_apply,injectField,transversePart,
    inner_add_left,inner_sub_left,real_inner_smul_left]
  rw [real_inner_comm (X i) e]
  ring

end
end GaussianComparison.Attention.Shortcut
