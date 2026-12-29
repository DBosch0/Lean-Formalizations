/- The left marginal with a random Gaussian root. -/
import GaussianComparison.Limit.ReplicaRoots
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {n : ℕ}

def innerFail (hn : 0 < n) (κ A B ε s : ℝ) :=
  let μ := innerLaw hn κ B s
  (μ.prod μ).real {z | ε ≤ |leftPair hn B s z - A|}

theorem left_meas (hn : 0 < n) (B : ℝ) :
    Measurable (fun z : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => leftPair hn B z.1 z.2) := by
  simp_rw [show ∀ z : ℝ × (Fin n → ℝ) × (Fin n → ℝ),
    leftPair hn B z.1 z.2 = _ from fun z => physical_left hn B z.1 z.2.1 z.2.2]
  simp only [hsq,innerField,rootVec]
  fun_prop

private theorem weighted_meas {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (W : ℝ → Ω → ℝ≥0∞) (Z : ℝ → ℝ≥0∞) (E : ℝ → Set (Ω × Ω))
    (hw : Measurable (Function.uncurry W)) (hz : Measurable Z)
    (he : MeasurableSet {z : ℝ × Ω × Ω | z.2 ∈ E z.1}) :
    Measurable (fun s => ((Z s • μ.withDensity (W s)).prod
      (Z s • μ.withDensity (W s))).real (E s)) := by
  have hw' (s) : Measurable (W s) := hw.comp (measurable_const.prodMk measurable_id)
  have he' (s) : MeasurableSet (E s) := (measurable_const.prodMk measurable_id) he
  let F := fun (s : ℝ) z => (E s).indicator (fun z => W s z.1 * W s z.2) z
  have hf : Measurable (Function.uncurry F) := by
    exact ((hw.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hw.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).indicator he
  have heq : (fun s => ((Z s • μ.withDensity (W s)).prod
      (Z s • μ.withDensity (W s))).real (E s)) = fun s => (Z s * (Z s *
      ∫⁻ z, F s z ∂μ.prod μ)).toReal := by
    funext s
    rw [measureReal_def,Measure.prod_smul_left,Measure.prod_smul_right,
      prod_withDensity (hw' s) (hw' s),smul_apply,smul_apply,
      withDensity_apply _ (he' s),← lintegral_indicator (he' s)]
    rfl
  rw [heq]
  exact (hz.mul (hz.mul hf.lintegral_prod_right')).ennreal_toReal

theorem innerFail_meas (hn : 0 < n) (κ A B ε : ℝ) : Measurable (innerFail hn κ A B ε) := by
  let W := fun (s : ℝ) (x : Fin n → ℝ) => ENNReal.ofReal (innerWeight hn κ B s x)
  let Z := fun s => (ENNReal.ofReal (Zin κ B (rootVec hn s)))⁻¹
  let E := fun s => {z | ε ≤ |leftPair hn B s z - A|}
  have hw : Measurable (Function.uncurry W) := by
    simp only [W,innerWeight,hsq,rootVec]
    fun_prop
  have hz : Measurable Z :=
    ((measurable_Zin κ B).comp (by unfold rootVec; fun_prop : Measurable (rootVec hn))).ennreal_ofReal.inv
  have he : MeasurableSet {z : ℝ × (Fin n → ℝ) × (Fin n → ℝ) | z.2 ∈ E z.1} :=
    measurableSet_le measurable_const ((left_meas hn B).sub measurable_const).abs
  exact weighted_meas (gaussPi n) W Z E hw hz he

theorem innerFail_box (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (A B ε s : ℝ) :
    innerFail hn κ A B ε s ∈ Icc (0:ℝ) 1 := by
  have := inner_prob hn hk B s
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

def leftMean (κ A B ε : ℝ) (n : ℕ) :=
  ∫ x, if hn : 0 < n then innerFail hn κ A B ε (radiusRatio x) else 0 ∂gaussPi n

theorem left_root_limit {α γ τ2 β ε : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (hu : us α (sq α γ) = ue α) (hτ : tau2min α γ ≤ τ2) (hb : kstar α γ < β)
    (he : 0 < ε) :
    Tendsto (leftMean (kstar α γ) (A0star α γ) (B0star α γ) ε) atTop (𝓝 0) := by
  let f := fun (n : ℕ) s => if hn : 0 < n then
    innerFail hn (kstar α γ) (A0star α γ) (B0star α γ) ε s else 0
  have hk := (hier_opt hα hγ).2.2.2.1
  refine gaussian_average f ?_ ?_ ?_
  · intro j hj
    simp only [f,dite_eq_left hj]; exact innerFail_meas ..
  · intro j hj s
    rw [show f j s = _ from dite_eq_left hj]
    exact innerFail_box _ hk _ _ _ _
  intro s hs
  refine tendsto_order.mpr ⟨fun _ h => ?_,fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with j hj
    simp only [f,dite_eq_left hj]
    exact h.trans_le (innerFail_box _ hk _ _ _ _).1
  · filter_upwards [(auxiliary_optimal hα hγ hu hτ hb s s hs hs he (half_pos ha) one_pos).1,
      eventually_gt_atTop 0] with j h hj
    simp only [f,dite_eq_left hj]
    exact (h hj).trans_lt (half_lt_self ha)
end GaussianComparison.Limit.Replica
