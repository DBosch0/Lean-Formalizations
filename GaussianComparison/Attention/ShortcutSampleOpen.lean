import GaussianComparison.Attention.ShortcutSinkFamily

/-! Paper VII. Openness in raw tokens with teacher and Gram factors recomputed. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  {u v w x y a : E} {d l t D : ℝ}

def rawUpdate (v : E) (d l : ℝ) (u : E) (X : ι → E × E) :=
  update (fun i => gaussianExample v d (X i)) l u

attribute [local fun_prop] ContDiff.inner
set_option maxHeartbeats 800000 in
theorem raw_row_smooth (v u : E) (d : ℝ) :
    ContDiff ℝ 1 (fun z : (E × E) × E => (gaussianExample v d z.1).grad u z.2) := by
  simp only [Example.grad,Example.p,gaussianExample,rowGrad,score,residual,logit,
    targetField,teacherField,teacherLogit,deviationAt,Prod.fst_swap,Prod.snd_swap,
    sym_apply,← real_inner_self_eq_norm_sq,Real.sigmoid_def,div_eq_mul_inv]
  fun_prop (disch := intros; positivity)

theorem raw_smooth (v u : E) (d l : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (rawUpdate (ι := ι) v d l u)) := by
  have hs (i : ι) : ContDiff ℝ 1 (fun z : (ι → E × E) × E =>
      (gaussianExample v d (z.1 i)).grad u z.2) :=
    (raw_row_smooth v u d).comp (f := fun z : (ι → E × E) × E => (z.1 i,z.2)) (by fun_prop)
  have ht := ContDiff.sum (s := Finset.univ) (fun i _ => hs i)
  unfold Function.uncurry rawUpdate update empGrad
  fun_prop

def tokenDesign {m : ℕ} (pad : ℕ) (v : E) (Q : Fin m → E) (B J : ℝ) :
    PairSlots m pad → E × E :=
  Sum.elim (Sum.elim (fun j => antiTokens (simplexToken v (Q j) simplexA B))
    (fun j => antiTokens (simplexToken v (Q j) (-simplexA) J))) (fun _ => (0,0))

theorem raw_design {m : ℕ} (pad : ℕ) (v : E) (Q : Fin m → E) (B J d l : ℝ) (u : E) :
    rawUpdate v d l u (tokenDesign pad v Q B J) = update (simplexDesign pad v Q B J d) l u := by
  have he : (fun i => gaussianExample v d (tokenDesign pad v Q B J i)) =
      simplexDesign pad v Q B J d := by
    funext i
    rcases i with (i|i)|i <;> rfl
  rw [rawUpdate,he]

section Support
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem std_support (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsOpenPosMeasure := by
  have hm : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hi : (Measure.pi (fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)).IsOpenPosMeasure :=
    @Measure.pi.isOpenPosMeasure _ _ _ _ _ _ _ (fun _ => hm)
  rw [stdGaussian]
  apply Continuous.isOpenPosMeasure_map
  · fun_prop
  · intro x
    exact ⟨_,(stdOrthonormalBasis ℝ E).sum_repr x⟩

theorem raw_support (ι : Type*) [Fintype ι] :
    (Measure.pi (fun _ : ι => tokenLaw E)).IsOpenPosMeasure := by
  have := std_support E
  exact @Measure.pi.isOpenPosMeasure _ _ _ _ _ _ _ (fun _ => by infer_instance)
end Support


theorem raw_open_positive [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ι → E × E} {R : (ι → E × E) → Prop} (h : ∀ᶠ Y in 𝓝 X, R Y) :
    ∃ U ∈ 𝓝 X, IsOpen U ∧ 0 < Measure.pi (fun _ : ι => tokenLaw E) U ∧ ∀ Y ∈ U, R Y := by
  have := raw_support (E := E) ι
  have ht := mem_interior_iff_mem_nhds.mpr (show {Y | R Y} ∈ 𝓝 X from h)
  have hu := isOpen_interior.mem_nhds ht
  exact ⟨_,hu,isOpen_interior,Measure.measure_pos_of_mem_nhds _ hu,
    fun _ hy => interior_subset hy⟩

theorem StrongBand.raw_open [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m pad : ℕ} {Q : Fin m → E} {B J : ℝ}
    (h : StrongBand (update (simplexDesign pad v Q B J d) l u)
      (update (simplexDesign pad v Q B J d) l 0) w x y a t D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 (tokenDesign pad v Q B J), IsOpen U ∧
      0 < Measure.pi (fun _ : PairSlots m pad => tokenLaw E) U ∧ ∀ Y ∈ U,
      let F := rawUpdate v d l u Y
      let G := rawUpdate v d l 0 Y
      ∃ x' y', dist x' x < ε ∧ dist y' y < ε ∧
        StrongSink F x' ∧ StrongSink F y' ∧ EmpiricalBand F G w x' y' t D := by
  rw [← raw_design,← raw_design] at h
  exact raw_open_positive (h.open_band (raw_smooth _ _ _ _) (raw_smooth _ _ _ _) he)

end
end GaussianComparison.Attention.Shortcut
