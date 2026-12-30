import Mathlib

/-! Directional variation of a positive semidefinite loss. -/
namespace GaussianComparison.Quant.Directions
open MeasureTheory Finset Matrix
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def off (s : Finset ι) (f : ι → ι → ℝ) := ∑ i ∈ s, ∑ j ∈ s.erase i, f i j

private theorem split (s : Finset ι) (f : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = (∑ i ∈ s, f i i) + off s f := by
  unfold off
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => (add_sum_erase s _ hi).symm

private theorem swap (s : Finset ι) (f : ι → ι → ℝ) :
    off s f = off s (fun i j => f j i) := by
  have h := sum_comm (s := s) (t := s) (f := f)
  rw [split, split s (fun i j => f j i)] at h
  exact add_left_cancel h

theorem upper (s : Finset ι) (b : ι → ℝ) (C : ι → ι → ℝ) (v w u : ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hs : ∑ i ∈ s, b i = 1)
    (hc : ∀ i j, C i j = C j i)
    (hv : ∀ i ∈ s, C i i ≤ v)
    (hu : ∀ i ∈ s, ∑ j ∈ s.erase i, max 0 (C i j - w) ≤ u) :
    (∑ i ∈ s, b i ^ 2 * C i i) + off s (fun i j => b i*b j*C i j) ≤
      (v+u)*(∑ i ∈ s, b i ^ 2) + w*(1-∑ i ∈ s, b i ^ 2) := by
  let f := fun i j => b i^2 * max 0 (C i j - w)
  have bound : off s f ≤ u * ∑ i ∈ s, b i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold f
    rw [← mul_sum, mul_comm u]
    exact mul_le_mul_of_nonneg_left (hu i hi) (sq_nonneg _)
  have diag : ∑ i ∈ s, b i^2*C i i ≤ v * ∑ i ∈ s, b i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [mul_comm v]; gcongr; exact hv i hi
  have mass : (∑ i ∈ s, b i^2) + off s (fun i j => b i*b j) = 1 := by
    simp_rw [sq]
    rw [← split s (fun i j => b i*b j)]
    simp_rw [← mul_sum, hs, mul_one, hs]
  have he : 2 * off s (fun i j => b i*b j*C i j) ≤
      2*w*off s (fun i j => b i*b j) + (off s f + off s (fun i j => f j i)) := by
    simp only [off, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold f
    rw [hc j i]
    have h := mul_nonneg (hb i hi) (hb j (mem_of_mem_erase hj))
    nlinarith only [mul_nonneg (sq_nonneg (b i - b j)) (le_max_left 0 (C i j - w)),
      mul_le_mul_of_nonneg_left (le_max_right 0 (C i j - w)) h]
  rw [← swap s f] at he
  linarith [congrArg (fun z => w*z) mass]


variable [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def cov (P : Measure Ω) (d : ι → Ω → ℝ) (l : ι → ℝ) (i j : ι) :=
  ∫ x, (d i x / l i - 1) * (d j x / l j - 1) ∂P

/-- Zero eigenvalues are discarded only after proving the corresponding
directional observations vanish almost surely. -/
theorem decompose (d : ι → Ω → ℝ) (l : ι → ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hs : ∑ i, l i = μ) (hd : ∀ i x, 0 ≤ d i x)
    (hi : ∀ i, Integrable (d i) P) (hl : ∀ i, ∫ x, d i x ∂P = l i)
    (hi2 : ∀ i j, Integrable (fun x => (d i x / l i - 1) * (d j x / l j - 1)) P) :
    let s := univ.filter fun i => 0 < l i
    let b := fun i => l i / μ
    let C := cov P d l
    (∑ i ∈ s, b i) = 1 ∧
    (∫ x, ((∑ i, d i x) - μ)^2 ∂P) / μ^2 =
      (∑ i ∈ s, b i^2*C i i) + off s (fun i j => b i*b j*C i j) := by
  intro s b C
  have hn (i : ι) : 0 ≤ l i := (integral_nonneg (μ := P) (hd i)).trans_eq (hl i)
  have hz (i : ι) (h : ¬ 0 < l i) : l i = 0 := le_antisymm (le_of_not_gt h) (hn i)
  have mass : ∑ i ∈ s, b i = 1 := by
    unfold b
    rw [← sum_div, sum_filter_of_ne (s := univ) (f := l) (p := fun i => 0 < l i)
      (fun i _ h => (hn i).lt_of_ne (Ne.symm h)), hs, div_self hμ.ne']
  refine ⟨mass, ?_⟩
  have zeros : ∀ᵐ x ∂P, ∀ i, ¬ 0 < l i → d i x = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : 0 < l i
    · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
    have h0 := (integral_eq_zero_iff_of_nonneg (hd i) (hi i)).mp ((hl i).trans (hz i h))
    filter_upwards [h0] with x hx using fun _ => hx
  let f := fun i j x => (b i*b j)*((d i x/l i-1)*(d j x/l j-1))
  have hf (i j : ι) : Integrable (f i j) P := (hi2 i j).const_mul _
  rw [← integral_div]
  calc
    _ = ∫ x, ∑ i ∈ s, ∑ j ∈ s, f i j x ∂P := by
      apply integral_congr_ae
      filter_upwards [zeros] with x hx
      have h : ∑ i ∈ s, b i * (d i x / l i - 1) = ((∑ i, d i x) - μ)/μ := by
        simp_rw [mul_sub, mul_one, sum_sub_distrib, mass]
        have he : ∑ i ∈ s, b i * (d i x/l i) = ∑ i ∈ s, d i x / μ := by
          refine sum_congr rfl fun i hi' => ?_
          have hp := (mem_filter.mp hi').2
          unfold b
          field_simp
        rw [he, ← sum_div]
        have he' : ∑ i ∈ s, d i x = ∑ i, d i x := by
          refine sum_subset (filter_subset _ _) ?_
          exact fun i hi' hnot => hx i (fun hi'' => hnot (mem_filter.mpr ⟨hi',hi''⟩))
        rw [he', sub_div, div_self hμ.ne']
      rw [← div_pow, ← h, sq, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold f; ring
    _ = ∑ i ∈ s, ∑ j ∈ s, b i * b j * C i j := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hf i j)]
      exact sum_congr rfl fun j _ => integral_const_mul _ _
    _ = _ := by rw [split]; simp only [sq]

variable {κ : Type*} [Fintype κ]

def dir (H : Matrix κ ι ℝ) (T : Matrix κ κ ℝ) (i : ι) := (Hᵀ * T * H) i i

/-- The columns of H are the error directions F u. -/
theorem rotated (F : Matrix κ ι ℝ) (U : Matrix ι ι ℝ) (S : Matrix κ κ ℝ)
    (l : ι → ℝ) (hu : U * Uᵀ = 1) (hu' : Uᵀ * U = 1)
    (he : (Fᵀ * S * F) * U = U * diagonal l) :
    (F*U)*(F*U)ᵀ = F*Fᵀ ∧ (F*U)ᵀ * S * (F*U) = diagonal l := by
  rw [transpose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hu, Matrix.one_mul]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc S,
      ← Matrix.mul_assoc Fᵀ, ← Matrix.mul_assoc Fᵀ, he, ← Matrix.mul_assoc, hu', Matrix.one_mul]

theorem traces (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (l : ι → ℝ)
    (h : Hᵀ * (R*R) * H = diagonal l) :
    let M := H * Hᵀ
    let J := R * M * R
    (∀ T, (T * M).trace = ∑ i, dir H T i) ∧
    J.trace = ∑ i, l i ∧ (J*J).trace = ∑ i, l i^2 := by
  intro M J
  have hj : J = (R*H)*(Hᵀ*R) := by simp [J,M,Matrix.mul_assoc]
  have hg : (Hᵀ*R)*(R*H) = diagonal l := by simpa [Matrix.mul_assoc] using h
  refine ⟨fun T => ?_, ?_, ?_⟩
  · unfold M
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    rfl
  · rw [hj, trace_mul_comm, hg, trace_diagonal]
  · rw [hj, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc (Hᵀ*R), hg,
      Matrix.mul_assoc, hg, diagonal_mul_diagonal, trace_diagonal]
    simp [sq]

omit [DecidableEq ι] [Fintype ι] in
theorem direction_mean (H : Matrix κ ι ℝ) (T : Ω → Matrix κ κ ℝ) (S : Matrix κ κ ℝ)
    (hi : ∀ a b, Integrable (fun ω => T ω a b) P)
    (hS : ∀ a b, ∫ ω, T ω a b ∂P = S a b) (i : ι) :
    Integrable (fun ω => dir H (T ω) i) P ∧
      (∫ ω, dir H (T ω) i ∂P) = dir H S i := by
  have hint (b : κ) := (integrable_finsetSum univ fun a _ =>
    (hi a b).const_mul (H a i)).mul_const (H b i)
  simp only [dir, Matrix.mul_apply, transpose_apply]
  refine ⟨integrable_finsetSum _ (fun b _ => hint b), ?_⟩
  rw [integral_finsetSum _ (fun b _ => hint b)]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, integral_finsetSum _ (fun a _ => (hi a b).const_mul _)]
  simp_rw [integral_const_mul, hS]


theorem directions (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (l : ι → ℝ)
    (he : Hᵀ * (R*R) * H = diagonal l) (T : Ω → Matrix κ κ ℝ)
    (hi : ∀ a b, Integrable (fun ω => T ω a b) P)
    (hS : ∀ a b, ∫ ω, T ω a b ∂P = (R*R) a b)
    (hpos : ∀ ω, (T ω).PosSemidef)
    (hi2 : ∀ i j, Integrable (fun x =>
      (dir H (T x) i / l i - 1) * (dir H (T x) j / l j - 1)) P)
    (v w u : ℝ) :
    let M := H*Hᵀ
    let J := R*M*R
    let μ := J.trace
    let s := univ.filter fun i => 0 < l i
    let b := fun i => l i / μ
    let C := cov P (fun i x => dir H (T x) i) l
    let k2 := (∫ x, ((T x * M).trace - μ)^2 ∂P) / μ^2
    let r := μ^2 / (J*J).trace
    0 < μ →
    k2 = (∑ i ∈ s, b i^2*C i i) + off s (fun i j => b i*b j*C i j) ∧
    ((∀ i ∈ s, C i i ≤ v) → (∀ i ∈ s, ∑ j ∈ s.erase i, max 0 (C i j-w) ≤ u) →
      k2 ≤ (v+u)/r + w*(1-1/r)) := by
  intro M J μ s b C k2 r hμ
  obtain ⟨loss, htr, hsq⟩ := traces H R l he
  let d := fun i x => dir H (T x) i
  have hd (i : ι) (x : Ω) : 0 ≤ d i x := by
    simpa [d, dir] using ((hpos x).conjTranspose_mul_mul_same H).diag_nonneg (i := i)
  have hmean (i : ι) : ∫ x, d i x ∂P = l i := by
    rw [show d i = fun x => dir H (T x) i from rfl,
      (direction_mean H T _ hi hS i).2, dir, he, diagonal_apply_eq]
  obtain ⟨mass, identity⟩ := decompose d l hμ htr.symm hd
    (fun i => (direction_mean H T _ hi hS i).1) hmean hi2
  have ident : k2 = (∑ i ∈ s, b i^2*C i i) + off s (fun i j => b i*b j*C i j) := by
    unfold k2 M
    simp_rw [loss]
    exact identity
  refine ⟨ident, fun hv hu => ?_⟩
  have hb (i : ι) (hi' : i ∈ s) : 0 ≤ b i := div_nonneg (mem_filter.mp hi').2.le hμ.le
  have hc (i j : ι) : C i j = C j i := by unfold C cov; simp_rw [mul_comm]
  have eff : ∑ i ∈ s, b i^2 = 1/r := by
    unfold b r
    simp_rw [div_pow, ← sum_div]
    have hsum : ∑ i ∈ s, l i^2 = ∑ i, l i^2 := by
      apply sum_subset (filter_subset _ _)
      intro i hu' hnot
      have hl := (integral_nonneg (μ := P) (hd i)).trans_eq (hmean i)
      have he0 : l i = 0 := le_antisymm
        (le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hu',h⟩)) hl
      simp [he0]
    rw [hsum, ← hsq, one_div, inv_div]
  rw [ident]
  refine (upper s b C v w u hb mass hc hv hu).trans_eq ?_
  rw [eff, ← mul_div_assoc, mul_one]

end
end GaussianComparison.Quant.Directions
