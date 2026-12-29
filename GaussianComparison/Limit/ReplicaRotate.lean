/- Rotation of the inner tilted Gaussian law, including a zero root. -/
import GaussianComparison.Limit.ReplicaLeftRoot
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset Matrix
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {n : ℕ}

def rot (O : Mat n n) (y : Fin n → ℝ) (i : Fin n) := ∑ j, O i j * y j

theorem axis_rotation (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ O : Mat n n, Oᵀ * O = 1 ∧ rot O (rootVec hn (radiusRatio x)) = x := by
  obtain ⟨u,hu,hx⟩ := exists_unit hn x
  obtain ⟨O,hO,ho⟩ := exists_rot hn hu
  refine ⟨O,hO,?_⟩
  funext i
  simp [rot,rootVec,radiusRatio,ho]
  rw [hx i]
  field_simp

theorem rot_dot {O : Mat n n} (ho : Oᵀ * O = 1) (x y : Fin n → ℝ) :
    (∑ i, rot O x i * rot O y i) = ∑ i, x i * y i := by
  simpa [rot,ip,Matrix.mul_apply] using
    ip_orth ho x (Matrix.of fun i (_ : Fin 1) => y i)

def shift (B : ℝ) (x y : Fin n → ℝ) (i : Fin n) := √B * x i + √(1-B) * y i

theorem rot_shift (O : Mat n n) (B : ℝ) (x y : Fin n → ℝ) :
    shift B (rot O x) (rot O y) = rot O (shift B x y) := by
  funext i
  simp only [shift,rot,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem rot_sq {O : Mat n n} (ho : Oᵀ * O = 1) (B : ℝ) (x y : Fin n → ℝ) :
    hsq B (rot O x) (rot O y) = hsq B x y := by
  simp only [hsq,pow_two]
  exact (by rw [rot_shift,rot_dot ho] :
    (∑ i, shift B (rot O x) (rot O y) i * shift B (rot O x) (rot O y) i) =
      ∑ i, shift B x y i * shift B x y i)

def rawCos (B : ℝ) (x : Fin n → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :=
  (∑ i, shift B x z.1 i * shift B x z.2 i) / (√(hsq B x z.1)*√(hsq B x z.2))
def rawWeight (k B : ℝ) (x y : Fin n → ℝ) := exp (-k * (√n * √(hsq B x y)))
def rawLaw (k B : ℝ) (x : Fin n → ℝ) :=
  (ENNReal.ofReal (Zin k B x))⁻¹ • (gaussPi n).withDensity
    (fun y => ENNReal.ofReal (rawWeight k B x y))
def rawFail (k A B ε : ℝ) (x : Fin n → ℝ) :=
  let μ := rawLaw k B x
  (μ.prod μ).real {z | ε ≤ |rawCos B x z - A|}

theorem raw_meas (B : ℝ) (x : Fin n → ℝ) : Measurable (rawCos B x) := by
  unfold rawCos shift hsq; fun_prop

theorem raw_prob {k : ℝ} (hk : 0 < k) (B : ℝ) (x : Fin n → ℝ) :
    IsProbabilityMeasure (rawLaw k B x) := by
  constructor
  unfold rawLaw
  have hi : Integrable (rawWeight k B x) (gaussPi n) := Zin_integrable hk _
  rw [smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (exp_pos _).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Zin_pos B hk _)).ne' ENNReal.ofReal_ne_top

private theorem weighted_rot {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Ω} (h : MeasurePreserving f μ μ) {w v : Ω → ℝ}
    (hw : Measurable w) (he : ∀ y, w (f y) = v y) (c : ℝ≥0∞) :
    MeasurePreserving f (c • μ.withDensity fun y => ENNReal.ofReal (v y))
      (c • μ.withDensity fun y => ENNReal.ofReal (w y)) := by
  refine ⟨h.measurable,?_⟩
  ext S hs
  rw [Measure.map_apply h.measurable hs,smul_apply,smul_apply,
    withDensity_apply _ (h.measurable hs),withDensity_apply _ hs,
    ← lintegral_indicator (h.measurable hs),← lintegral_indicator hs]
  have hi := lintegral_map (μ := μ) (hw.ennreal_ofReal.indicator hs) h.measurable
  rw [h.map_eq] at hi
  rw [hi]
  congr 1
  apply lintegral_congr
  intro y
  by_cases hy : f y ∈ S
  · rw [indicator_of_mem (show y ∈ f ⁻¹' S from hy),indicator_of_mem hy,he]
  · rw [indicator_of_notMem (show y ∉ f ⁻¹' S from hy),indicator_of_notMem hy]

theorem rotate_law {O : Mat n n} (ho : Oᵀ * O = 1) (k B : ℝ) (x : Fin n → ℝ) :
    MeasurePreserving (rot O) (rawLaw k B x) (rawLaw k B (rot O x)) := by
  have h : MeasurePreserving (rot O) (gaussPi n) (gaussPi n) := mp_orth ho
  have hw : Measurable (rawWeight k B (rot O x)) := by unfold rawWeight hsq; fun_prop
  have he (y) : rawWeight k B (rot O x) (rot O y) = rawWeight k B x y := by
    rw [rawWeight,rot_sq ho]; rfl
  have hz : Zin k B (rot O x) = Zin k B x := by
    change (∫ y, rawWeight k B (rot O x) y ∂gaussPi n) = _
    have hi := integral_map (μ := gaussPi n) h.measurable.aemeasurable hw.aestronglyMeasurable
    rw [h.map_eq] at hi
    rw [hi]; simp_rw [he]; rfl
  unfold rawLaw
  rw [hz]
  exact weighted_rot h hw he _

theorem raw_align (hn : 0 < n) {k : ℝ} (hk : 0 < k) (A B ε : ℝ) (x : Fin n → ℝ) :
    rawFail k A B ε x = innerFail hn k A B ε (radiusRatio x) := by
  obtain ⟨O,hO,hx⟩ := axis_rotation hn x
  let v := rootVec hn (radiusRatio x)
  have he : rot O v = x := hx
  have h := rotate_law hO k B v
  rw [he] at h
  have := raw_prob hk B v
  have := raw_prob hk B x
  have hm : MeasurableSet {z | ε ≤ |rawCos B x z - A|} :=
    measurableSet_le measurable_const ((raw_meas B x).sub measurable_const).abs
  unfold rawFail innerFail
  dsimp only
  rw [measureReal_def,measureReal_def,← (h.prod h).measure_preimage hm.nullMeasurableSet]
  congr 2
  ext z
  change (ε ≤ |rawCos B x (rot O z.1,rot O z.2)-A|) ↔ _
  have hid : rawCos B x (rot O z.1,rot O z.2) = leftPair hn B (radiusRatio x) z := by
    rw [show rawCos B x = rawCos B (rot O v) by rw [he],rawCos]
    simp only [rot_sq hO,rot_shift,rot_dot hO]
    exact (physical_left hn B (radiusRatio x) z.1 z.2).symm
  rw [hid]; rfl
end GaussianComparison.Limit.Replica
