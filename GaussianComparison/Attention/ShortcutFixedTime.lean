import GaussianComparison.Attention.ShortcutLinearLimit

/-! Theorem 6.2 in the original coordinates, including a zero initial residual. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem third_axis {u v w : E} (hd : 2 < finrank ℝ E) (hu : ⟪u,w⟫_ℝ = 0)
    (hv : ⟪v,w⟫_ℝ = 0) :
    ∃ z : E, ‖z‖ = 1 ∧ ⟪u,z⟫_ℝ = 0 ∧ ⟪v,z⟫_ℝ = 0 ∧ ‖w‖ • z = w := by
  have hex : ∃ x : E, x ≠ 0 ∧ ⟪u,x⟫_ℝ = 0 ∧ ⟪v,x⟫_ℝ = 0 ∧ (w = 0 ∨ w = x) := by
    by_cases hw : w = 0
    · let T := (innerSL ℝ u).toLinearMap.prod (innerSL ℝ v).toLinearMap
      have hn : ¬ Function.Injective T := by
        intro h
        have hle := LinearMap.finrank_le_finrank_of_injective h
        rw [Module.finrank_prod,Module.finrank_self] at hle
        omega
      rw [← LinearMap.ker_eq_bot] at hn
      obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      have hy : (⟪u,x⟫_ℝ,⟪v,x⟫_ℝ) = (0,0) := LinearMap.mem_ker.mp hx
      exact ⟨x,hne,congrArg Prod.fst hy,congrArg Prod.snd hy,Or.inl hw⟩
    exact ⟨w,hw,hu,hv,Or.inr rfl⟩
  obtain ⟨x,hx,ha,hb,hw⟩ := hex
  have hp := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_right,ha,mul_zero]
  · rw [real_inner_smul_right,hb,mul_zero]
  rcases hw with hw|hw
  · simp [hw]
  · rw [hw,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

theorem three_frame {u v w : E} (hd : 2 < finrank ℝ E) (h : Axes u v)
    (hu : ⟪u,w⟫_ℝ = 0) (hv : ⟪v,w⟫_ℝ = 0) :
    ∃ z : E, Orthonormal ℝ ![u,v,z] ∧ ‖w‖ • z = w := by
  obtain ⟨z,hz,ha,hb,he⟩ := third_axis hd hu hv
  have hov : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  have hzu : ⟪z,u⟫_ℝ = 0 := by rw [real_inner_comm,ha]
  have hzv : ⟪z,v⟫_ℝ = 0 := by rw [real_inner_comm,hb]
  refine ⟨z,orthonormal_iff_ite.mpr ?_,he⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h.unitU,h.unitV,hz,h.orth,ha,hb,hov,hzu,hzv]

theorem three_initial (u v z w : E) (hz : ‖w‖ • z = w) (a b : ℝ) :
    synthesize ![u,v,z] ![a,b,‖w‖] = a • u + b • v + w := by
  simp [synthesize,Fin.sum_univ_succ,hz,add_assoc]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {ρ : ℝ} {g : ℕ → ℝ}


theorem regularization_limit {α : ℝ} (hα : 0 < α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (reg : ℝ) :
    Tendsto (fun d => reg*d/N d) atTop (𝓝 (reg/α)) := by
  have ht := (hN.inv₀ hα.ne').const_mul reg
  simp only [inv_div] at ht
  simpa only [div_eq_mul_inv,mul_assoc] using ht


def trainingValues {n : ℕ} (u v w : E) (a b r d p : ℝ) (g : ℕ → ℝ) (k : ℕ)
    (X : TrainingPairs E n) :=
  scaledValues u v (exactIter (sampleDesign v d X) u
    (r • (a • u+b • v+w)) p g k) r

def tangentValues {n : ℕ} (u v w : E) (a b d p : ℝ) (g : ℕ → ℝ) (k : ℕ)
    (X : TrainingPairs E n) :=
  signedOverlaps u v (linearIter (sampleDesign v d X) u (a • u+b • v+w) p g k)

structure FixedData (N : ℕ → ℕ) (u v w : ∀ d, F d) (α l : ℝ) : Prop where
  dimension : ∀ᶠ d in atTop, finrank ℝ (F d) = d
  axes : ∀ᶠ d in atTop, Axes (u d) (v d) ∧ ⟪u d,w d⟫_ℝ = 0 ∧ ⟪v d,w d⟫_ℝ = 0
  ratio : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)
  positive : 0 < α
  radius : Tendsto (fun d => ‖w d‖) atTop (𝓝 l)

variable {α l r₀ : ℝ}

omit [∀ d, FiniteDimensional ℝ (F d)] [∀ d, BorelSpace (F d)] [∀ d, MeasurableSpace (F d)] in
theorem FixedData.frame (h : FixedData N u v w α l) :
    ∃ z : ∀ d, F d, ∀ᶠ d in atTop,
      Orthonormal ℝ ![u d,v d,z d] ∧ ‖w d‖ • z d = w d := by
  have aux (d : ℕ) : ∃ z : F d, (2 < finrank ℝ (F d) ∧ Axes (u d) (v d) ∧
      ⟪u d,w d⟫_ℝ = 0 ∧ ⟪v d,w d⟫_ℝ = 0) →
      Orthonormal ℝ ![u d,v d,z] ∧ ‖w d‖ • z = w d := by
    by_cases hd : 2 < finrank ℝ (F d) ∧ Axes (u d) (v d) ∧
        ⟪u d,w d⟫_ℝ = 0 ∧ ⟪v d,w d⟫_ℝ = 0
    · obtain ⟨z,hz⟩ := three_frame hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun ht => (hd ht).elim⟩
  choose z hz using aux
  refine ⟨z,?_⟩
  filter_upwards [h.dimension,h.axes,eventually_gt_atTop 2] with d hd ha hg
  exact hz d ⟨hd.symm ▸ hg,ha⟩

theorem fixed_time (h : FixedData N u v w α l) (a b : ℝ) (ha : a ≠ 0)
    (hr : Tendsto r atTop (𝓝 r₀)) (hrp : ∀ᶠ d in atTop, 0 < r d)
    (reg : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      trainingValues (u x.1) (v x.1) (w x.1) a b (r x.1) x.1 (reg*x.1/N x.1) g k x.2)
      (trainingFilter F N)
      (𝓝 (limitRun a b l r₀ (1-2*(reg/α)) α ha h.positive g k).values) := by
  obtain ⟨z,hz⟩ := h.frame
  have ht := exact_overlap_limit h.dimension (fun d => ![u d,v d,z d])
    (hz.mono fun _ hd => hd.1) a b ha h.radius hr hrp
    (regularization_limit h.positive h.ratio reg) h.positive
    (positive_sample_limit h.positive h.ratio) h.ratio g k
  apply ht.congr'
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [hi.eventually hz] with x hx
  rw [three_initial _ _ _ _ hx.2]
  rfl

theorem fixed_time_linear (h : FixedData N u v w α l) (a b : ℝ) (ha : a ≠ 0)
    (reg : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      tangentValues (u x.1) (v x.1) (w x.1) a b x.1 (reg*x.1/N x.1) g k x.2)
      (trainingFilter F N)
      (𝓝 (limitRun a b l 0 (1-2*(reg/α)) α ha h.positive g k).values) := by
  obtain ⟨z,hz⟩ := h.frame
  have ht := linear_overlap_limit h.dimension (fun d => ![u d,v d,z d])
    (hz.mono fun _ hd => hd.1) a b ha h.radius
    (regularization_limit h.positive h.ratio reg) h.positive
    (positive_sample_limit h.positive h.ratio) h.ratio g k
  apply ht.congr'
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [hi.eventually hz] with x hx
  rw [three_initial _ _ _ _ hx.2]
  rfl


theorem fixed_time_joint (h : FixedData N u v w α l) (a b : ℝ) (ha : a ≠ 0)
    (hr : Tendsto r atTop (𝓝 r₀)) (hrp : ∀ᶠ d in atTop, 0 < r d)
    (reg : ℝ) {ι : Type} [Finite ι] (g : ι → ℕ → ℝ) (k : ι → ℕ)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real {X | ∃ i,
      ε ≤ dist (trainingValues (u d) (v d) (w d) a b (r d) d (reg*d/N d) (g i) (k i) X)
        (limitRun a b l r₀ (1-2*(reg/α)) α ha h.positive (g i) (k i)).values}) atTop (𝓝 0) :=
  probable_finite (fun d => sampleLaw (tokenLaw (F d)) (N d))
    (fun i => fixed_time h a b ha hr hrp reg (g i) (k i)) he

theorem fixed_time_linear_joint (h : FixedData N u v w α l) (a b : ℝ) (ha : a ≠ 0)
    (reg : ℝ) {ι : Type} [Finite ι] (g : ι → ℕ → ℝ) (k : ι → ℕ)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real {X | ∃ i,
      ε ≤ dist (tangentValues (u d) (v d) (w d) a b d (reg*d/N d) (g i) (k i) X)
        (limitRun a b l 0 (1-2*(reg/α)) α ha h.positive (g i) (k i)).values}) atTop (𝓝 0) :=
  probable_finite (fun d => sampleLaw (tokenLaw (F d)) (N d))
    (fun i => fixed_time_linear h a b ha reg (g i) (k i)) he

end
end GaussianComparison.Attention.Shortcut
