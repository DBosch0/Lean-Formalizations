/- Specialising the Poisson pair identity to the two Gaussian fields. -/
import GaussianComparison.Limit.ReplicaTilt
import GaussianComparison.Limit.ReplicaGood
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {n p m : ℕ}

private theorem diffuse (hn : 0 < n) : NullSingletonClass (gaussPi n) := by
  let i : Fin n := ⟨0,hn⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  constructor
  intro x
  have h : ∀ᵐ y ∂gaussianReal 0 1, y ≠ x i :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := gaussianReal 0 1) (x i))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => gaussianReal (0:ℝ) 1) i).quasiMeasurePreserving.ae h]
    with y hy
  exact fun hh => hy (congrFun (show y = x from hh) i)

theorem inner_density (hn : 0 < n) {κ β : ℝ} (hk : 0 < κ) (hb : κ < β) (B r : ℝ) :
    (gaussPi n).withDensity (fun y => ENNReal.ofReal (innerWeight hn β B r y) ^ (κ/β)) =
      ENNReal.ofReal (Zin κ B (rootVec hn r)) • innerLaw hn κ B r := by
  have hβ := hk.trans hb
  rw [innerLaw,smul_smul,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
    (Zin_pos B hk _)).ne' ENNReal.ofReal_ne_top,one_smul]
  congr 1
  funext y
  unfold innerWeight
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
  congr 2
  field_simp

theorem gaussian_leaves [Nonempty (Fin m)] (hn : 0 < n) (hp : 0 < p) {κ β α : ℝ}
    (hk : 0 < κ) (hb : κ < β) (ha : 0 < α) (B r a τ : ℝ) (C : Code p m)
    {A : Set (((Fin n → ℝ) × (Fin p → ℝ)) × ((Fin n → ℝ) × (Fin p → ℝ)))}
    (hA : MeasurableSet A) :
    let b := rootField hp a C
    let u := bulkField τ C
    let ν := (innerLaw hn κ B r).prod (tilt b u (β*√α) (κ*√α))
    distinct ((gaussPi n).prod (gaussPi p)) (κ/β)
      (fun z => ENNReal.ofReal (innerWeight hn β B r z.1) *
        ENNReal.ofReal (Z b u (β*√α) z.2)) A =
      separation (κ/β) * (ν.prod ν) A := by
  intro b u ν
  have hi := inner_prob hn hk B r
  have hd := diffuse hn
  have : NullSingletonClass (innerLaw hn κ B r) := by
    constructor
    intro x
    unfold innerLaw
    rw [smul_apply,measure_singleton,smul_eq_mul,mul_zero]
  have hm : Measurable (fun y => ENNReal.ofReal (innerWeight hn β B r y)) := by
    have := measurable_hsq B (rootVec hn r)
    unfold innerWeight; fun_prop
  have hs : κ*√α/(β*√α) = κ/β := mul_div_mul_right _ _ (sqrt_pos.mpr ha).ne'
  have he := cascade_pair b u (ρ := gaussPi n) (ν := innerLaw hn κ B r)
    (mul_lt_mul_of_pos_right hb (sqrt_pos.mpr ha)) (mul_pos hk (sqrt_pos.mpr ha)) hm
    (ENNReal.ofReal_pos.mpr (Zin_pos B hk (rootVec hn r))) ENNReal.ofReal_ne_top
    (by rw [hs]; exact inner_density hn hk hb B r) hA
  rw [hs] at he
  exact he
end GaussianComparison.Limit.Replica
