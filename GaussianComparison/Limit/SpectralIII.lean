/-
Paper III, `sec:spectral`: `thm:spectral` (iii), the conditional law of `XR` given `𝔖 = σ(Δ, det U, det V)`.

For n = 1 the right factor supplies a sign flip preserving both determinants.

Route. Both Haar factors are averaged over orbits: for `O` Haar on `O(m)` (`m ≥ 2`) and a weight depending on
`det O` only, `∫ c(det O) Ψ(Oy) dη = (∫ c(det O) dη) · E_θ Ψ(|y|θ)` (`orbit_avg`). This uses right invariance
(`IsHaarO.right`, from `Limit/Haar.lean`) and the transitivity of `SO(m)` on the unit sphere (`exists_SO_map`).
-/
import GaussianComparison.Limit.Haar
import GaussianComparison.Limit.Spread

open MeasureTheory Matrix Set Real ProbabilityTheory Filter
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

variable {m : ℕ}

lemma sqn_eq_mul_transpose (a : Mat m 1) : (aᵀ * a) = (sqn a) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp [sqn, frob, Matrix.mul_apply]

/-- `O ∈ O(m)` with `O e₀ = a`, for a unit column `a`. -/
lemma exists_O_bvec {i0 : Fin m} {a : Mat m 1} (ha : sqn a = 1) :
    ∃ O ∈ orthogonalGroup (Fin m) ℝ, O * bvec i0 = a := by
  have hm : 0 < m := Fin.pos i0
  obtain ⟨O, hO, hOa⟩ := exists_orth_map_orthonormal_cols hm (bvec i0) a
    (by rw [sqn_eq_mul_transpose, sqn_bvec, one_smul]) (by rw [sqn_eq_mul_transpose, ha, one_smul])
  exact ⟨O, hO, hOa⟩

/-- `Q ∈ SO(m)` with `Q e₀ = a`, for a unit column `a` and `m ≥ 2`. -/
lemma exists_SO_bvec (hm : 2 ≤ m) {a : Mat m 1} (ha : sqn a = 1) :
    ∃ O ∈ specialOrthogonalGroup (Fin m) ℝ, O * bvec (⟨0, by omega⟩ : Fin m) = a := by
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨O, hO, hOa⟩ := exists_O_bvec (i0 := i0) ha
  have hOt : Oᵀ * O = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hO)
  rcases det_orth_sq hOt with hd | hd
  · exact ⟨O, mem_specialOrthogonalGroup_iff.2 ⟨hO, hd⟩, hOa⟩
  · have hR : refl i1 ∈ orthogonalGroup (Fin m) ℝ := by
      rw [mem_orthogonalGroup_iff]; exact mul_eq_one_comm.1 (refl_orth _)
    refine ⟨O * refl i1, mem_specialOrthogonalGroup_iff.2 ⟨Submonoid.mul_mem _ hO hR, ?_⟩, ?_⟩
    · rw [det_mul, hd, det_refl]; norm_num
    · rw [Matrix.mul_assoc, refl_bvec h01, hOa]

/-- **Transitivity of `SO(m)` on the unit sphere** (`m ≥ 2`). -/
lemma exists_SO_map (hm : 2 ≤ m) {a b : Mat m 1} (ha : sqn a = 1) (hb : sqn b = 1) :
    ∃ Q ∈ specialOrthogonalGroup (Fin m) ℝ, Q * a = b := by
  obtain ⟨A, hA, hAa⟩ := exists_SO_bvec hm ha
  obtain ⟨B, hB, hBb⟩ := exists_SO_bvec hm hb
  have hAt : Aᵀ * A = 1 :=
    mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 (mem_specialOrthogonalGroup_iff.1 hA).1)
  refine ⟨B * Aᵀ, Submonoid.mul_mem _ hB (transpose_mem_specialOrthogonalGroup hA), ?_⟩
  rw [← hAa, ← hBb, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hAt, Matrix.one_mul]

lemma measurable_mulVec_mat (y : Mat m 1) : Measurable fun O : Matrix (Fin m) (Fin m) ℝ => O * y :=
  (continuous_id.matrix_mul continuous_const).measurable

lemma measurable_det_mat : Measurable fun O : Matrix (Fin m) (Fin m) ℝ => O.det :=
  continuous_id.matrix_det.measurable

set_option maxHeartbeats 1000000 in
/-- **Orbit averaging.** For `η` Haar on `O(m)`, `m ≥ 2`, a weight `c` of `det O` and `Ψ ≥ 0`,
`∫ c(det O) Ψ(Oy) dη = (∫ c(det O) dη) · E_θ Ψ(|y|θ)`, `θ` uniform on the unit sphere. -/
lemma orbit_avg {η : Measure (Matrix (Fin m) (Fin m) ℝ)} (hη : IsHaarO m η) (hm : 2 ≤ m)
    {c : ℝ → ℝ≥0∞} (hc : Measurable c) {Ψ : Mat m 1 → ℝ≥0∞} (hΨ : Measurable Ψ) (y : Mat m 1) :
    ∫⁻ O, c O.det * Ψ (O * y) ∂η = (∫⁻ O, c O.det ∂η) * ∫⁻ θ, Ψ (√(sqn y) • θ) ∂unitUnif m := by
  have := hη.prob
  have := isProbabilityMeasure_unitUnif m
  set J : Mat m 1 → ℝ≥0∞ := fun z => ∫⁻ O, c O.det * Ψ (O * z) ∂η
  have hmeas : ∀ z : Mat m 1, Measurable fun O : Matrix (Fin m) (Fin m) ℝ => c O.det * Ψ (O * z) := fun z =>
    (hc.comp measurable_det_mat).mul (hΨ.comp (measurable_mulVec_mat z))
  -- invariance under `SO(m)`
  have hJinv : ∀ Q ∈ specialOrthogonalGroup (Fin m) ℝ, ∀ z, J (Q * z) = J z := by
    intro Q hQ z
    have hQo := mem_specialOrthogonalGroup_iff.1 hQ
    simp only [J]
    conv_rhs => rw [← hη.right hQo.1]
    rw [lintegral_map (hmeas z) (measurable_mul_right_mat Q)]
    refine lintegral_congr fun O => ?_
    rw [det_mul, hQo.2, mul_one, Matrix.mul_assoc]
  -- `J` is constant on spheres
  have hJsph : ∀ θ : Mat m 1, sqn θ = 1 → J (√(sqn y) • θ) = J y := by
    intro θ hθ
    by_cases hy : sqn y = 0
    · have : y = 0 := by
        ext i j
        have h0 : ∀ i j, y i j ^ 2 = 0 := by
          intro i j
          have hle := Finset.single_le_sum (f := fun i => ∑ j, y i j * y i j)
            (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
          have hle2 := Finset.single_le_sum (f := fun j => y i j * y i j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
          simp only [sqn, frob] at hy
          nlinarith [sq_nonneg (y i j)]
        simpa using h0 i j
      rw [hy, this, Real.sqrt_zero, zero_smul]
    · have hy0 : 0 < sqn y := lt_of_le_of_ne (sqn_nonneg' y) (Ne.symm hy)
      set r := √(sqn y)
      have hr : 0 < r := Real.sqrt_pos.2 hy0
      have hyu : sqn (r⁻¹ • y) = 1 := by
        have e : sqn (r⁻¹ • y) = r⁻¹ ^ 2 * sqn y := by
          simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [e, inv_pow, Real.sq_sqrt hy0.le, inv_mul_cancel₀ hy]
      obtain ⟨Q, hQ, hQy⟩ := exists_SO_map hm hyu hθ
      rw [← hQy, ← hJinv Q hQ y, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  -- average over the sphere
  have hJ : J y = ∫⁻ θ, J (√(sqn y) • θ) ∂unitUnif m := by
    rw [lintegral_congr_ae (g := fun _ => J y)]
    · rw [lintegral_const, measure_univ, mul_one]
    · filter_upwards [ae_sqn_unitUnif (by omega : 0 < m)] with θ hθ using hJsph θ hθ
  rw [show (∫⁻ O, c O.det * Ψ (O * y) ∂η) = J y from rfl, hJ]
  simp only [J]
  have hjoint : Measurable fun z : Mat m 1 × Matrix (Fin m) (Fin m) ℝ =>
      c z.2.det * Ψ (z.2 * (√(sqn y) • z.1)) :=
    (hc.comp (continuous_snd.matrix_det.measurable)).mul
      (hΨ.comp (continuous_snd.matrix_mul (continuous_fst.const_smul (√(sqn y)))).measurable)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  rw [← lintegral_mul_const _ (show Measurable fun O : Matrix (Fin m) (Fin m) ℝ => c O.det from
    hc.comp measurable_det_mat)]
  refine lintegral_congr_ae ?_
  filter_upwards [hη.supp] with O hO
  rw [lintegral_const_mul _ (show Measurable fun x : Mat m 1 => Ψ (O * √(sqn y) • x) from
    hΨ.comp ((continuous_const.matrix_mul (continuous_id.const_smul (√(sqn y)))).measurable))]
  congr 1
  have hOt : Oᵀ * O = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hO)
  conv_rhs => rw [← unitUnif_map_orth hOt]
  rw [lintegral_map (show Measurable fun x : Mat m 1 => Ψ (√(sqn y) • x) from
    hΨ.comp (continuous_id.const_smul (√(sqn y))).measurable) (measurable_mul_mat O)]
  refine lintegral_congr fun θ => ?_
  rw [Matrix.mul_smul]

/-! ### The angular function -/

section Ang

variable {n p : ℕ}

/-- `G(Y) = E_u P_θ(Φ(√(n uᵀW'u) θ) ≤ x)`, with `W' = (p/n) YᵀY`, as an `ℝ≥0∞` integral. -/
def Gang (Φ : Mat n 1 → ℝ) (x : ℝ) (Y : Matrix (Fin n) (Fin p) ℝ) : ℝ≥0∞ :=
  ∫⁻ u, unitUnif n {θ | Φ (√(quadF (Wprime ((n : ℝ) / p) Y) u * n) • θ) ≤ x} ∂unitUnif p

lemma measurableSet_angSet {Φ : Mat n 1 → ℝ} (hΦ : Measurable Φ) (x : ℝ) :
    MeasurableSet {z : (Matrix (Fin n) (Fin p) ℝ × Mat p 1) × Mat n 1 |
      Φ (√(quadF (Wprime ((n : ℝ) / p) z.1.1) z.1.2 * n) • z.2) ≤ x} := by
  refine measurableSet_le (hΦ.comp (Continuous.measurable ?_)) measurable_const
  refine Continuous.smul (Continuous.sqrt ?_) continuous_snd
  refine Continuous.mul ?_ continuous_const
  exact (continuous_quadF_joint _).comp (continuous_fst.fst.prodMk continuous_fst.snd)

lemma measurable_Gang {Φ : Mat n 1 → ℝ} (hΦ : Measurable Φ) (x : ℝ) :
    Measurable (Gang (p := p) Φ x) := by
  have := isProbabilityMeasure_unitUnif n
  have := isProbabilityMeasure_unitUnif p
  have h1 : Measurable fun z : Matrix (Fin n) (Fin p) ℝ × Mat p 1 =>
      unitUnif n {θ | Φ (√(quadF (Wprime ((n : ℝ) / p) z.1) z.2 * n) • θ) ≤ x} :=
    measurable_measure_prodMk_left (measurableSet_angSet (p := p) hΦ x)
  exact h1.lintegral_prod_right'

lemma Gang_le_one (Φ : Mat n 1 → ℝ) (x : ℝ) (Y : Matrix (Fin n) (Fin p) ℝ) : Gang Φ x Y ≤ 1 := by
  have := isProbabilityMeasure_unitUnif n
  have := isProbabilityMeasure_unitUnif p
  calc Gang Φ x Y ≤ ∫⁻ _, 1 ∂unitUnif p := lintegral_mono fun u => prob_le_one
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

lemma quad_n_eq (hn : 0 < n) (hp : 0 < p) (Y : Matrix (Fin n) (Fin p) ℝ) (u : Mat p 1) :
    quadF (Wprime ((n : ℝ) / p) Y) u * n = p * sqn (Y * u) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [quadF_Wprime_eq]; field_simp

/-- `G` is invariant under `Y ↦ OYWᵀ` with `O`, `W` orthogonal. -/
lemma Gang_orth (hn : 0 < n) (hp : 0 < p) {Φ : Mat n 1 → ℝ} (hΦ : Measurable Φ) (x : ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) {O : Matrix (Fin n) (Fin n) ℝ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hO : O ∈ orthogonalGroup (Fin n) ℝ) (hW : W ∈ orthogonalGroup (Fin p) ℝ) :
    Gang Φ x (O * D * Wᵀ) = Gang Φ x D := by
  have hOt : Oᵀ * O = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 hO)
  have hWt : (Wᵀ)ᵀ * Wᵀ = 1 := by rw [transpose_transpose]; exact (mem_orthogonalGroup_iff _ _).1 hW
  unfold Gang
  have hk : Measurable fun u : Mat p 1 =>
      unitUnif n {θ | Φ (√(quadF (Wprime ((n : ℝ) / p) D) u * n) • θ) ≤ x} := by
    have := isProbabilityMeasure_unitUnif n
    have hS : MeasurableSet {z : Mat p 1 × Mat n 1 |
        Φ (√(quadF (Wprime ((n : ℝ) / p) D) z.1 * n) • z.2) ≤ x} := by
      refine measurableSet_le (hΦ.comp (Continuous.measurable ?_)) measurable_const
      refine Continuous.smul (Continuous.sqrt ?_) continuous_snd
      exact ((continuous_quadF _).comp continuous_fst).mul continuous_const
    exact measurable_measure_prodMk_left hS
  conv_rhs => rw [← unitUnif_map_orth hWt, lintegral_map hk (measurable_mul_mat _)]
  refine lintegral_congr fun u => ?_
  simp only [quad_n_eq hn hp, Matrix.mul_assoc, sqn_mul_orth hOt]

/-- `G(D) = E_u E_θ 1{Φ(√(|D√p u|²) θ) ≤ x}`. -/
lemma Gang_eq_iter (hn : 0 < n) (hp : 0 < p) {Φ : Mat n 1 → ℝ} (hΦ : Measurable Φ) (x : ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) :
    Gang Φ x D = ∫⁻ u, ∫⁻ θ, {y : Mat n 1 | Φ y ≤ x}.indicator 1
      (√(sqn (D * (√(p : ℝ) • u))) • θ) ∂unitUnif n ∂unitUnif p := by
  unfold Gang
  refine lintegral_congr fun u => ?_
  have e : sqn (D * (√(p : ℝ) • u)) = quadF (Wprime ((n : ℝ) / p) D) u * n := by
    rw [quad_n_eq hn hp, Matrix.mul_smul]
    simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p); nlinarith [this]
  rw [e]
  set r := √(quadF (Wprime ((n : ℝ) / p) D) u * n)
  have hT : MeasurableSet {θ : Mat n 1 | Φ (r • θ) ≤ x} :=
    measurableSet_le (hΦ.comp (continuous_id.const_smul r).measurable) measurable_const
  rw [← lintegral_indicator_one hT]
  refine lintegral_congr fun θ => ?_
  by_cases h : Φ (r • θ) ≤ x
  · rw [Set.indicator_of_mem (show θ ∈ {θ : Mat n 1 | Φ (r • θ) ≤ x} from h),
      Set.indicator_of_mem (show r • θ ∈ {y : Mat n 1 | Φ y ≤ x} from h)]; rfl
  · rw [Set.indicator_of_notMem (show θ ∉ {θ : Mat n 1 | Φ (r • θ) ≤ x} from h),
      Set.indicator_of_notMem (show r • θ ∉ {y : Mat n 1 | Φ y ≤ x} from h)]

end Ang

/-! ### The identity for a fixed `Δ` -/

section PerD

variable {n p : ℕ}

/-- For an even test function the orbit formula includes dimension one. -/
private lemma evenOrbit {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (hη : IsHaarO n η) (hn : 0 < n)
    {c : ℝ → ℝ≥0∞} (hc : Measurable c) {Ψ : Mat n 1 → ℝ≥0∞} (hΨ : Measurable Ψ)
    (he : ∀ z, Ψ (-z) = Ψ z) (y : Mat n 1) :
    ∫⁻ O, c O.det * Ψ (O * y) ∂η = (∫⁻ O, c O.det ∂η) * ∫⁻ θ, Ψ (√(sqn y) • θ) ∂unitUnif n := by
  by_cases hn' : 2 ≤ n
  · exact orbit_avg hη hn' hc hΨ y
  obtain rfl : n = 1 := by omega
  have := isProbabilityMeasure_unitUnif 1
  rw [← lintegral_mul_const _ (show Measurable fun O : Matrix (Fin 1) (Fin 1) ℝ => c O.det from hc.comp measurable_det_mat)]
  refine lintegral_congr_ae ?_
  filter_upwards [hη.supp] with O hO
  congr 1
  have hs : sqn (O * y) = sqn y :=
    sqn_orth_mul (mul_eq_one_comm.mp ((mem_orthogonalGroup_iff _ _).mp hO)) y
  have ht : ∀ᵐ θ ∂unitUnif 1, Ψ (√(sqn y) • θ) = Ψ (O * y) := by
    filter_upwards [ae_sqn_unitUnif (by decide : 0 < 1)] with θ hθ
    have hm : sqn (√(sqn y) • θ) = sqn (O * y) := by
      rw [hs, show sqn (√(sqn y) • θ) = (√(sqn y))^2 * sqn θ by
        simp [sqn, frob]; ring, hθ, mul_one, Real.sq_sqrt (sqn_nonneg' y)]
    have h1 (z : Mat 1 1) : sqn z = (z 0 0)^2 := by simp [sqn,frob,pow_two]
    rw [h1, h1 (O * y)] at hm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with h|h
    · exact congrArg Ψ (by ext i j; fin_cases i; fin_cases j; exact h)
    · rw [show √(sqn y) • θ = -(O * y) by ext i j; fin_cases i; fin_cases j; exact h, he]
  rw [lintegral_congr_ae ht, lintegral_const, measure_univ, mul_one]

private lemma negateSphere {Ψ : Mat n 1 → ℝ≥0∞} (hΨ : Measurable Ψ) (a : ℝ) :
    (∫⁻ θ, Ψ (-(a • θ)) ∂unitUnif n) = ∫⁻ θ, Ψ (a • θ) ∂unitUnif n := by
  let Q : Matrix (Fin n) (Fin n) ℝ := -1
  have hQ : Qᵀ * Q = 1 := by simp [Q]
  have hm : Measurable (fun θ => Ψ (a • θ)) := hΨ.comp (continuous_id.const_smul a).measurable
  conv_rhs => rw [← unitUnif_map_orth hQ]
  rw [lintegral_map hm (measurable_mul_mat Q)]
  simp [Q]

private lemma rightFlip (hp : 2 ≤ p) {R : Mat p 1} (hR : sqn R = p) :
    ∃ Q ∈ specialOrthogonalGroup (Fin p) ℝ, Qᵀ * R = -R := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  let a := (√(p:ℝ))⁻¹ • R
  have ha : sqn a = 1 := by
    have h : sqn a = (√(p:ℝ))⁻¹ ^ 2 * sqn R := by
      simp only [a, sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h, inv_pow, Real.sq_sqrt hp0.le, hR, inv_mul_cancel₀ hp0.ne']
  have hb : sqn (-a) = 1 := by simpa [sqn, frob] using ha
  obtain ⟨O,hO,ho⟩ := exists_SO_map hp ha hb
  refine ⟨Oᵀ, transpose_mem_specialOrthogonalGroup hO, ?_⟩
  have he : √(p:ℝ) • a = R := smul_inv_smul₀ (by positivity) _
  rw [transpose_transpose, ← he, Matrix.mul_smul, ho, smul_neg]

set_option maxHeartbeats 1000000 in
/-- For fixed `Δ = D`, averaging the Haar factors `O` (on `O(n)`) and `W` (on `O(p)`) with a weight depending on
`(D, det O, det W)` turns `1{Φ(ODWᵀR) ≤ x}` into `G(D)`. -/
lemma perD {ηU : Measure (Matrix (Fin n) (Fin n) ℝ)} {ηV : Measure (Matrix (Fin p) (Fin p) ℝ)}
    (hU : IsHaarO n ηU) (hV : IsHaarO p ηV) (hn : 0 < n) (hp : 2 ≤ p)
    {C : Set (Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ)} (hC : MeasurableSet C) {Φ : Mat n 1 → ℝ} (hΦ : Measurable Φ)
    (x : ℝ) {R : Mat p 1} (hR : sqn R = p) (D : Matrix (Fin n) (Fin p) ℝ) :
    ∫⁻ W, ∫⁻ O, C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (D, O.det, W.det) * {y : Mat n 1 | Φ y ≤ x}.indicator (1 : Mat n 1 → ℝ≥0∞) (O * D * Wᵀ * R) ∂ηU ∂ηV =
      (∫⁻ W, ∫⁻ O, C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (D, O.det, W.det) ∂ηU ∂ηV) * Gang Φ x D := by
  have := hU.prob
  have := hV.prob
  have := isProbabilityMeasure_unitUnif n
  have := isProbabilityMeasure_unitUnif p
  have hS : MeasurableSet {y : Mat n 1 | Φ y ≤ x} := measurableSet_le hΦ measurable_const
  set Ψ : Mat n 1 → ℝ≥0∞ := {y : Mat n 1 | Φ y ≤ x}.indicator (1 : Mat n 1 → ℝ≥0∞)
  have hΨ : Measurable Ψ := measurable_const.indicator hS
  have hCi : Measurable fun z : ℝ × ℝ => C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (D, z.1, z.2) :=
    (measurable_const.indicator hC).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  -- the `W` average
  set cD : ℝ → ℝ≥0∞ := fun d => ∫⁻ O, C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (D, O.det, d) ∂ηU
  have hcD : Measurable cD := by
    have h : Measurable fun z : Matrix (Fin n) (Fin n) ℝ × ℝ =>
        C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (D, z.1.det, z.2) :=
      hCi.comp (((continuous_fst (X := Matrix (Fin n) (Fin n) ℝ) (Y := ℝ)).matrix_det.measurable).prodMk
        measurable_snd)
    exact h.lintegral_prod_left'
  set Ψ₂ : Mat p 1 → ℝ≥0∞ := fun z => ∫⁻ θ, Ψ (√(sqn (D * z)) • θ) ∂unitUnif n
  have hΨ₂ : Measurable Ψ₂ := by
    have hc : Continuous fun z : Mat p 1 × Mat n 1 => √(sqn (D * z.1)) • z.2 := by
      refine Continuous.smul (Continuous.sqrt ?_) continuous_snd
      unfold sqn frob; fun_prop
    exact (hΨ.comp hc.measurable).lintegral_prod_right'
  have hf : Measurable fun W : Matrix (Fin p) (Fin p) ℝ => cD W.det * Ψ₂ (Wᵀ * R) :=
    (hcD.comp measurable_det_mat).mul (hΨ₂.comp (continuous_id.matrix_transpose.matrix_mul continuous_const).measurable)
  let c := fun (W : Matrix (Fin p) (Fin p) ℝ) (O : Matrix (Fin n) (Fin n) ℝ) =>
    C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (D,O.det,W.det)
  let J := fun W => ∫⁻ O, c W O * Ψ (O * D * Wᵀ * R) ∂ηU
  have mj : Measurable J := by
    have m : Measurable fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin n) (Fin n) ℝ =>
        c z.1 z.2 * Ψ (z.2 * D * z.1ᵀ * R) :=
      (hCi.comp ((measurable_det_mat.comp measurable_snd).prodMk (measurable_det_mat.comp measurable_fst))).mul
        (hΨ.comp (((continuous_snd.matrix_mul continuous_const).matrix_mul
          continuous_fst.matrix_transpose).matrix_mul continuous_const).measurable)
    exact m.lintegral_prod_right'
  obtain ⟨Q,hQ,hQR⟩ := rightFlip hp hR
  have flip : (∫⁻ W, J (Q * W) ∂ηV) = ∫⁻ W, J W ∂ηV := by
    rw [← lintegral_map mj (show Measurable (fun W : Matrix (Fin p) (Fin p) ℝ => Q * W) from (continuous_const.matrix_mul continuous_id).measurable), hV.inv Q (mem_specialOrthogonalGroup_iff.mp hQ).1]
  have sym : (∫⁻ W, J W ∂ηV) = ∫⁻ W, cD W.det * Ψ₂ (Wᵀ * R) ∂ηV := by
    apply (ENNReal.mul_right_inj (a := 2) (by norm_num) (by norm_num)).mp
    rw [two_mul, two_mul, ← lintegral_add_left hf]
    conv_lhs => rhs; rw [← flip]
    rw [← lintegral_add_left mj]
    refine lintegral_congr fun W => ?_
    have hc : Measurable fun d : ℝ => C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (D,d,W.det) :=
      hCi.comp (measurable_id.prodMk measurable_const)
    have h := evenOrbit hU hn hc (Ψ := fun z => Ψ z + Ψ (-z)) (hΨ.add (hΨ.comp measurable_neg))
      (fun z => by simp [add_comm]) (D * (Wᵀ * R))
    have m1 : Measurable fun O => c W O * Ψ (O * D * Wᵀ * R) :=
      (hc.comp measurable_det_mat).mul (hΨ.comp (((continuous_id.matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_mul continuous_const).measurable)
    have m2 : Measurable fun θ => Ψ (√(sqn (D * (Wᵀ * R))) • θ) := hΨ.comp (continuous_id.const_smul (√(sqn (D * (Wᵀ * R))))).measurable
    rw [lintegral_add_left m2, negateSphere hΨ, mul_add] at h
    unfold J
    rw [← lintegral_add_left m1]
    simp only [c, det_mul, (mem_specialOrthogonalGroup_iff.mp hQ).2, one_mul, transpose_mul,
      Matrix.mul_assoc, hQR, Matrix.mul_neg, ← mul_add]
    simpa only [← mul_add, cD, Ψ₂] using h
  rw [sym]
  have e1 : ∫⁻ W, cD W.det * Ψ₂ (Wᵀ * R) ∂ηV = ∫⁻ W, cD W.det * Ψ₂ (W * R) ∂ηV := by
    conv_lhs => rw [← hV.transpose]
    rw [lintegral_map hf measurable_transpose_mat]
    simp only [det_transpose, transpose_transpose]
  have e2 := orbit_avg hV hp hcD hΨ₂ R
  change ∫⁻ W, cD W.det * Ψ₂ (Wᵀ * R) ∂ηV = (∫⁻ W, cD W.det ∂ηV) * Gang Φ x D
  rw [e1, e2, hR, Gang_eq_iter (by omega) (by omega) hΦ x D]

end PerD

/-! ### The joint law of `(U, V, Δ)` -/

section Joint

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
  {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ}

/-- Under `SVDModel`, `E H(U,V,Δ) = ∫ dμ_Δ(D) ∫ dη_V(W) ∫ dη_U(O) H(O,W,D)`. -/
lemma svd_lintegral (hsvd : SVDModel n p P U Δ V)
    {H : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ ω, H (U ω, V ω, Δ ω) ∂P =
      ∫⁻ D, ∫⁻ W, ∫⁻ O, H (O, W, D) ∂(P.map U) ∂(P.map V) ∂(P.map Δ) := by
  have := hsvd.prob
  have hU := hsvd.measU
  have hV := hsvd.measV
  have hΔ := hsvd.measΔ
  -- `V ⊥ Δ`
  have hVΔ : IndepFun V Δ P := by
    have := hsvd.indep.comp (φ := Prod.snd) (ψ := id) measurable_snd measurable_id
    exact this
  have lawVΔ : P.map (fun ω => (V ω, Δ ω)) = (P.map V).prod (P.map Δ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hΔ.aemeasurable).1 hVΔ
  have lawΔV : P.map (fun ω => (Δ ω, V ω)) = (P.map Δ).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hΔ.aemeasurable hV.aemeasurable).1 hVΔ.symm
  -- `(V,Δ) ⊥ U`
  have law3 : P.map (fun ω => ((Δ ω, V ω), U ω)) = ((P.map Δ).prod (P.map V)).prod (P.map U) := by
    have hi : IndepFun (fun ω => (Δ ω, V ω)) U P := by
      have := hsvd.indepU.symm.comp (φ := Prod.swap) (ψ := id) measurable_swap measurable_id
      exact this
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hΔ.prodMk hV).aemeasurable hU.aemeasurable).1 hi, lawΔV]
  have hm3 : Measurable fun ω => ((Δ ω, V ω), U ω) := (hΔ.prodMk hV).prodMk hU
  have hH' : Measurable fun z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ) × Matrix (Fin n) (Fin n) ℝ =>
      H (z.2, z.1.2, z.1.1) := hH.comp (measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst))
  have e := lintegral_map (μ := P) hH' hm3
  rw [law3] at e
  simp only at e
  rw [← e, lintegral_prod _ hH'.aemeasurable, lintegral_prod]
  exact (hH'.lintegral_prod_right').aemeasurable

end Joint

lemma sqn_of_shell {p : ℕ} (hp : 0 < p) {R : Mat p 1} (hR : R ∈ shell p one1 (m := p)) : sqn R = p := by
  have h := sqn_unit_of_shell hp hR
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have e : sqn ((√(p : ℝ))⁻¹ • R) = (p : ℝ)⁻¹ * sqn R := by
    have hs : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hp0.le]
    simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hs]; ring
  rw [e] at h
  field_simp at h; linarith

lemma measurable_Gang_inner {n p : ℕ} {Φ : Mat n 1 → ℝ} (hΦ : Measurable Φ) (x : ℝ)
    (Y : Matrix (Fin n) (Fin p) ℝ) :
    Measurable fun u : Mat p 1 => unitUnif n {θ | Φ (√(quadF (Wprime ((n : ℝ) / p) Y) u * n) • θ) ≤ x} := by
  have := isProbabilityMeasure_unitUnif n
  have hS : MeasurableSet {z : Mat p 1 × Mat n 1 |
      Φ (√(quadF (Wprime ((n : ℝ) / p) Y) z.1 * n) • z.2) ≤ x} := by
    refine measurableSet_le (hΦ.comp (Continuous.measurable ?_)) measurable_const
    refine Continuous.smul (Continuous.sqrt ?_) continuous_snd
    exact ((continuous_quadF _).comp continuous_fst).mul continuous_const
  exact measurable_measure_prodMk_left hS

lemma setIntegral_toReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {h : Ω → ℝ≥0∞} (hh : Measurable h) (h1 : ∀ ω, h ω ≤ 1) {S : Set Ω} (hS : MeasurableSet S) :
    ∫ ω in S, (h ω).toReal ∂P = (∫⁻ ω, S.indicator h ω ∂P).toReal := by
  rw [integral_toReal hh.aemeasurable (Eventually.of_forall fun ω => lt_of_le_of_lt (h1 ω) ENNReal.one_lt_top),
    lintegral_indicator hS]

lemma indicator_preimage_eq {Ω β : Type*} (G : Ω → β) (C : Set β) (h : Ω → ℝ≥0∞) (ω : Ω) :
    (G ⁻¹' C).indicator h ω = C.indicator (1 : β → ℝ≥0∞) (G ω) * h ω := by
  by_cases hc : G ω ∈ C
  · rw [Set.indicator_of_mem (show ω ∈ G ⁻¹' C from hc), Set.indicator_of_mem hc, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem (show ω ∉ G ⁻¹' C from hc), Set.indicator_of_notMem hc, zero_mul]

set_option maxHeartbeats 2000000 in
/-- **`thm:spectral` (iii)**: for `k = 1`, `Q_R = 1`, positive `n` and every measurable `Φ`,
`P_𝔖(Φ(XR) ≤ x) = E_u ψ(x, uᵀW'u)` with `ψ(x,r) = P(Φ(√(rn) θ) ≤ x)`, `θ` and `u` uniform on the unit spheres. -/
theorem thm_spectral_iii {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) (hp3 : 3 ≤ p)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Δ : Ω → Matrix (Fin n) (Fin p) ℝ) (V : Ω → Matrix (Fin p) (Fin p) ℝ) (hsvd : SVDModel n p P U Δ V) :
    let X := fun ω => U ω * Δ ω * (V ω)ᵀ
    (k = 1 → ∀ (hk : k = 1) (R : Mat p k), R ∈ shell p (1 : Matrix (Fin k) (Fin k) ℝ) →
      ∀ (Φ : Mat n k → ℝ), Measurable Φ → ∀ x, ∀ᵐ ω ∂P,
        condP (svdGen U Δ V) P {ω' | Φ (X ω' * R) ≤ x} ω =
          ∫ u, (unitUnif n).real {θ | Φ (hk ▸ (√(quadF (Wprime ((n : ℝ) / p) (X ω)) u * n) • θ)) ≤ x}
            ∂(unitUnif p)) := by
  have hn2 := h.hn
  intro X _ hk R hR Φ hΦ x
  subst hk
  have := hsvd.prob
  have := isProbabilityMeasure_unitUnif n
  have := isProbabilityMeasure_unitUnif p
  have hp : 2 ≤ p := by omega
  have hU := hsvd.measU
  have hV := hsvd.measV
  have hΔ := hsvd.measΔ
  have hRn : sqn R = p := sqn_of_shell (by omega) hR
  set G := svdGen U Δ V
  have hG : Measurable G := hΔ.prodMk ((measurable_det_mat.comp hU).prodMk (measurable_det_mat.comp hV))
  have hX : Measurable X :=
    (((continuous_fst.matrix_mul continuous_snd.fst).matrix_mul
      continuous_snd.snd.matrix_transpose).measurable).comp (hU.prodMk (hΔ.prodMk hV))
  have hS : MeasurableSet {y : Mat n 1 | Φ y ≤ x} := measurableSet_le hΦ measurable_const
  set A := {ω' | Φ (X ω' * R) ≤ x}
  have hA : MeasurableSet A := hS.preimage ((continuous_id.matrix_mul continuous_const).measurable.comp hX)
  set g : Ω → ℝ := fun ω => (Gang Φ x (Δ ω)).toReal
  have hGang := measurable_Gang (p := p) hΦ x
  -- step 1: `g` is a version of the conditional probability
  have hcond : g =ᵐ[P] condP G P A := by
    unfold condP
    refine ae_eq_condExp_of_forall_setIntegral_eq hG.comap_le
      ((integrable_const (1 : ℝ)).indicator hA) (fun s _ _ => ?_) (fun s hs _ => ?_) ?_
    · refine Integrable.integrableOn ?_
      refine Integrable.of_bound (C := 1) (hGang.comp hΔ).ennreal_toReal.aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact Gang_le_one _ _ _)
    · obtain ⟨C, hC, rfl⟩ := hs
      have hsm : MeasurableSet (G ⁻¹' C) := hG hC
      have e1 : ∫ ω in G ⁻¹' C, g ω ∂P = (∫⁻ ω, (G ⁻¹' C).indicator (fun ω => Gang Φ x (Δ ω)) ω ∂P).toReal :=
        setIntegral_toReal_eq (hGang.comp hΔ) (fun ω => Gang_le_one _ _ _) hsm
      have e2 : ∫ ω in G ⁻¹' C, A.indicator (fun _ => (1 : ℝ)) ω ∂P =
          (∫⁻ ω, (G ⁻¹' C).indicator (A.indicator 1) ω ∂P).toReal := by
        refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
          (setIntegral_toReal_eq (h := A.indicator (1 : Ω → ℝ≥0∞)) (measurable_const.indicator hA)
            (fun ω => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)) hsm)
        by_cases h : ω ∈ A
        · simp only [Set.indicator_of_mem h, Pi.one_apply, ENNReal.toReal_one]
        · simp only [Set.indicator_of_notMem h, ENNReal.toReal_zero]
      rw [e1, e2]
      congr 1
      simp_rw [indicator_preimage_eq]
      have hCi : Measurable fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ =>
          C.indicator (1 : Matrix (Fin n) (Fin p) ℝ × ℝ × ℝ → ℝ≥0∞) (z.2.2, z.1.det, z.2.1.det) :=
        (measurable_const.indicator hC).comp (measurable_snd.snd.prodMk
          ((measurable_det_mat.comp measurable_fst).prodMk (measurable_det_mat.comp measurable_snd.fst)))
      have H1 := svd_lintegral hsvd (hCi.mul (hGang.comp measurable_snd.snd))
      have hΨ : Measurable fun z : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ =>
          {y : Mat n 1 | Φ y ≤ x}.indicator (1 : Mat n 1 → ℝ≥0∞) (z.1 * z.2.2 * z.2.1ᵀ * R) :=
        (measurable_const.indicator hS).comp
          (((continuous_fst.matrix_mul continuous_snd.snd).matrix_mul
            continuous_snd.fst.matrix_transpose).matrix_mul continuous_const).measurable
      have H2 := svd_lintegral hsvd (hCi.mul hΨ)
      simp only [Pi.mul_apply, Function.comp_apply] at H1 H2
      simp only [G, svdGen] at H1 H2 ⊢
      have hAi : ∀ ω, A.indicator (1 : Ω → ℝ≥0∞) ω =
          {y : Mat n 1 | Φ y ≤ x}.indicator (1 : Mat n 1 → ℝ≥0∞) (U ω * Δ ω * (V ω)ᵀ * R) := fun ω => by
        by_cases h : ω ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ {y : Mat n 1 | Φ y ≤ x} from h)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ {y : Mat n 1 | Φ y ≤ x} from h)]
      simp_rw [hAi]
      rw [H1, H2]
      refine lintegral_congr fun D => ?_
      rw [perD hsvd.haarU hsvd.haarV hn2 hp hC hΦ x hRn D]
      have hne : Gang Φ x D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Gang_le_one _ _ _)
      rw [← lintegral_mul_const' _ _ hne]
      refine lintegral_congr fun W => ?_
      rw [← lintegral_mul_const' _ _ hne]
    · exact ((hGang.comp measurable_fst).ennreal_toReal.comp
        (comap_measurable G)).stronglyMeasurable.aestronglyMeasurable
  -- step 2: `g` is the stated right-hand side
  have hUo : ∀ᵐ ω ∂P, U ω ∈ orthogonalGroup (Fin n) ℝ :=
    ae_of_ae_map hU.aemeasurable hsvd.haarU.supp
  have hVo : ∀ᵐ ω ∂P, V ω ∈ orthogonalGroup (Fin p) ℝ :=
    ae_of_ae_map hV.aemeasurable hsvd.haarV.supp
  filter_upwards [hcond, hUo, hVo] with ω hω hUω hVω
  rw [← hω]
  simp only [g]
  rw [← Gang_orth (by omega) (by omega) hΦ x (Δ ω) hUω hVω]
  unfold Gang
  simp only [measureReal_def]
  rw [integral_toReal (measurable_Gang_inner hΦ x _).aemeasurable
    (Eventually.of_forall fun u => measure_lt_top _ _)]

/-- For every spectrum the product representation has independent radius and
uniform direction, including when the radius vanishes. -/
theorem spectral_polar {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (Y : Matrix (Fin n) (Fin p) ℝ) :
    let ρ := fun u => √(quadF (Wprime ((n : ℝ) / p) Y) u * n)
    let μ := (unitUnif p).prod (unitUnif n)
    IndepFun (fun z => ρ z.1) Prod.snd μ ∧
      μ.map Prod.snd = unitUnif n ∧
      ∀ᵐ z ∂μ, sqn (ρ z.1 • z.2) = ρ z.1 ^ 2 ∧
        sqn (ρ z.1 • z.2) / n = quadF (Wprime ((n : ℝ) / p) Y) z.1 := by
  intro ρ μ
  have := isProbabilityMeasure_unitUnif p
  have := isProbabilityMeasure_unitUnif n
  have hm : Measurable ρ := ((continuous_quadF _).mul continuous_const).sqrt.measurable
  refine ⟨indepFun_prod (Y := id) hm measurable_id, ?_, ?_⟩
  · simp [μ]
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := unitUnif p) (ν := unitUnif n)).ae
      (ae_sqn_unitUnif hn)] with z hz
    have e : sqn (ρ z.1 • z.2) = ρ z.1 ^ 2 * sqn z.2 := by
      simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    change sqn z.2 = 1 at hz
    rw [e, hz, mul_one]
    refine ⟨rfl, ?_⟩
    unfold ρ
    rw [Real.sq_sqrt (by rw [quad_n_eq hn hp]; exact mul_nonneg (by positivity) (sqn_nonneg' _)),
      mul_div_cancel_right₀ _ (by positivity)]

/-- The conditional law tested on any Borel set is the pushforward of the
independent spherical coordinates in spectral_polar. -/
theorem spectral_product {n p M : ℕ} {QL QR : Matrix (Fin 1) (Fin 1) ℝ} {SL : Set (Mat n 1)}
    {Rf : Fin M → Mat p 1} {f : Mat n 1 → Mat p 1 → ℝ} (h : SecMomSetting QL QR SL Rf f) (hp : 3 ≤ p)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Δ : Ω → Matrix (Fin n) (Fin p) ℝ) (V : Ω → Matrix (Fin p) (Fin p) ℝ) (hsvd : SVDModel n p P U Δ V)
    {R : Mat p 1} (hR : R ∈ shell p one1) {S : Set (Mat n 1)} (hs : MeasurableSet S) :
    let X := fun ω => U ω * Δ ω * (V ω)ᵀ
    ∀ᵐ ω ∂P, condP (svdGen U Δ V) P {w | X w * R ∈ S} ω =
      ((unitUnif p).prod (unitUnif n)).real
        {z | √(quadF (Wprime ((n : ℝ) / p) (X ω)) z.1 * n) • z.2 ∈ S} := by
  intro X
  have := isProbabilityMeasure_unitUnif n
  have := isProbabilityMeasure_unitUnif p
  let Φ := Sᶜ.indicator (fun _ => (1:ℝ))
  have hm : Measurable Φ := measurable_const.indicator hs.compl
  have iffS (x) : Φ x ≤ 0 ↔ x ∈ S := by by_cases hx : x ∈ S <;> simp [Φ,hx]
  have hc := thm_spectral_iii h hp P U Δ V hsvd rfl rfl R hR Φ hm 0
  filter_upwards [hc] with ω hw
  change condP _ _ {w | Φ (X w * R) ≤ 0} ω = _ at hw
  simp only [measureReal_def] at hw
  rw [integral_toReal (measurable_Gang_inner hm 0 _).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)] at hw
  simp only [iffS] at hw
  have ms : MeasurableSet {z : Mat p 1 × Mat n 1 |
      √(quadF (Wprime ((n : ℝ) / p) (X ω)) z.1 * n) • z.2 ∈ S} :=
    ((Continuous.smul (((continuous_quadF _).comp continuous_fst).mul continuous_const).sqrt
      continuous_snd).measurable hs)
  rw [measureReal_def, Measure.prod_apply ms]
  exact hw

end GaussianComparison.Limit
