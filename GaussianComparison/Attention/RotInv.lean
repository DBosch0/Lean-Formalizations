/-
Paper IV, `lem:rotinv` and `lem:rotinvk`: rotation-invariant matrices acting on independent vectors and frames.

**Status: proved.** The law of `⟨w, Mw⟩/|w|²` does not depend on `w` when the law of `M` is conjugation-invariant, so an
independent vector may be replaced by a standard Gaussian one. The Gaussian Poincaré inequality then gives the
concentration around `tr M/N`. No Haar measure is used. The conditional uniformity is stated as invariance of the joint law
under the rotations that fix the frame.
-/
import GaussianComparison.Attention.AchTools
import GaussianComparison.Gaussian.Poincare
import GaussianComparison.Limit.Codes

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1)
open GaussianComparison.Gauss (gaussPi PolyGrowth pd)

noncomputable section

namespace GaussianComparison.Attention

namespace RotInv

open Explore

variable {N : ℕ}

/-- The centred quadratic form. -/
def qd (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : ℝ := w ⬝ᵥ (M *ᵥ w) - ((N : ℝ)⁻¹ * M.trace) * (w ⬝ᵥ w)

lemma qf_eq (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : w ⬝ᵥ (M *ᵥ w) = ∑ i, ∑ j, M i j * (w i * w j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma continuous_qf (M : Matrix (Fin N) (Fin N) ℝ) : Continuous fun w : Fin N → ℝ => w ⬝ᵥ (M *ᵥ w) := by
  simp_rw [qf_eq]; fun_prop

lemma polyGrowth_lin (v : Fin N → ℝ) : PolyGrowth fun w : Fin N → ℝ => ∑ j, v j * w j :=
  PolyGrowth.sum _ fun j => (Gauss.polyGrowth_norm.const_mul 1 |> fun h => (by
    obtain ⟨C, m, h⟩ := h
    exact ⟨C, m, fun x => le_trans (by simpa using norm_le_pi_norm x j) ((le_abs_self _).trans (h x))⟩ : PolyGrowth fun w : Fin N → ℝ => w j)).const_mul _

/-- **Variance of a Gaussian quadratic form.** -/
lemma qf_var {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    MemLp (fun g => g ⬝ᵥ (M *ᵥ g) - M.trace) 2 (gaussPi N) ∧ ∫ g, (g ⬝ᵥ (M *ᵥ g) - M.trace) ^ 2 ∂gaussPi N ≤ 4 * ∑ i, ∑ j, M i j ^ 2 := by
  cases N with
  | zero =>
    have h : ∀ g : Fin 0 → ℝ, g ⬝ᵥ (M *ᵥ g) - M.trace = 0 := fun g => by simp [Matrix.trace]
    simp only [h]
    exact ⟨MemLp.zero', by simp⟩
  | succ N =>
    set F : (Fin (N + 1) → ℝ) → ℝ := fun g => g ⬝ᵥ (M *ᵥ g) with hF
    have hc : ContDiff ℝ 2 F := by simp only [hF, qf_eq]; fun_prop
    have hpd : ∀ a, pd F a = fun g => ∑ j, (2 * M a j) * g j := fun a => by
      funext g
      refine Gauss.pd_eq_of_hasDerivAt (hc.differentiable (by norm_num) g) a ?_
      have e : ∀ t : ℝ, F (g + t • Pi.single a 1) = F g + t * (∑ j, (2 * M a j) * g j) + t ^ 2 * M a a := fun t => by
        have h1 : (g ⬝ᵥ (M *ᵥ Pi.single a (1 : ℝ))) = ∑ j, M a j * g j := by
          rw [Matrix.mulVec_single_one, dotProduct]
          exact Finset.sum_congr rfl fun j _ => by rw [Matrix.col_apply, ← hM.apply a j]; ring
        have h2 : (Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ g)) = ∑ j, M a j * g j := by rw [single_one_dotProduct]; rfl
        have h3 : (Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single a (1 : ℝ))) = M a a := by rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
        simp only [hF, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2, h3]
        have h4 : ∑ j, 2 * M a j * g j = 2 * ∑ j, M a j * g j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h4]; ring
      simp_rw [e]
      have h5 := (((hasDerivAt_id (0 : ℝ)).mul_const (∑ j, (2 * M a j) * g j)).const_add (F g)).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (M a a))
      have h6 : HasDerivAt (fun t : ℝ => F g + t * (∑ j, (2 * M a j) * g j) + t ^ 2 * M a a) (1 * (∑ j, (2 * M a j) * g j) + (2 * (0:ℝ) ^ (2 - 1) * 1) * M a a) 0 := h5
      convert h6 using 1; simp
    have hpd2 : ∀ a b, pd (pd F a) b = fun _ => 2 * M a b := fun a b => by
      rw [hpd]; funext g
      refine Gauss.pd_eq_of_hasDerivAt ((by fun_prop : ContDiff ℝ 1 fun g : Fin (N + 1) → ℝ => ∑ j, (2 * M a j) * g j).differentiable (by norm_num) g) b ?_
      have e : ∀ t : ℝ, ∑ j, (2 * M a j) * (g + t • Pi.single b 1 : Fin (N + 1) → ℝ) j = ∑ j, (2 * M a j) * g j + t * (2 * M a b) := fun t => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single b (fun j _ hj => by simp [Pi.single_apply, hj]) (fun h => absurd (Finset.mem_univ b) h)]
        simp; ring
      simp_rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * M a b)).const_add (∑ j, (2 * M a j) * g j)
    have pgc : ∀ j, PolyGrowth fun w : Fin (N + 1) → ℝ => w j := fun j => by
      obtain ⟨C, m, h⟩ := polyGrowth_lin (Pi.single j (1 : ℝ) : Fin (N + 1) → ℝ)
      exact ⟨C, m, fun x => by have := h x; simpa [Pi.single_apply] using this⟩
    have pgF : PolyGrowth F := by
      simp only [hF, qf_eq]
      exact PolyGrowth.sum _ fun i => PolyGrowth.sum _ fun j => ((pgc i).mul (pgc j)).const_mul _
    have pg1 : ∀ a, PolyGrowth (pd F a) := fun a => by rw [hpd]; exact polyGrowth_lin _
    have pg2 : ∀ a b, PolyGrowth (pd (pd F a) b) := fun a b => by
      rw [hpd2]; exact ⟨|2 * M a b|, 0, fun _ => by simp⟩
    have hP := Gauss.gaussian_poincare hc pgF pg1 pg2
    have hml : ∀ j, MemLp (fun g : Fin (N + 1) → ℝ => g j) 2 (gaussPi (N + 1)) := fun j => memLp_coord (v := 1) j
    have hcov : ∀ i j, ∫ g : Fin (N + 1) → ℝ, g i * g j ∂gaussPi (N + 1) = if i = j then 1 else 0 := fun i j => cov_coord (v := 1) i j
    have hi : ∀ i j, Integrable (fun g : Fin (N + 1) → ℝ => M i j * (g i * g j)) (gaussPi (N + 1)) := fun i j => ((hml i).integrable_mul (hml j)).const_mul _
    have hmean : ∫ g, F g ∂gaussPi (N + 1) = M.trace := by
      simp only [hF, qf_eq]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hi i j]
      simp_rw [integral_const_mul, hcov]; simp
    have hF2 : MemLp F 2 (gaussPi (N + 1)) := by
      rw [memLp_two_iff_integrable_sq hc.continuous.aestronglyMeasurable]
      have := (pgF.mul pgF).integrable (by fun_prop)
      simpa [pow_two] using this
    refine ⟨hF2.sub (memLp_const _), ?_⟩
    have h1 : ∫ g, (F g - M.trace) ^ 2 ∂gaussPi (N + 1) = ∫ x, F x ^ 2 ∂(gaussPi (N + 1)) - (∫ x, F x ∂(gaussPi (N + 1))) ^ 2 := by
      have e : ∀ g, (F g - M.trace) ^ 2 = (F g ^ 2 - (2 * M.trace) * F g) + M.trace ^ 2 := fun g => by ring
      simp_rw [e]
      have i1 : Integrable (fun g => F g ^ 2 - (2 * M.trace) * F g) (gaussPi (N + 1)) := hF2.integrable_sq.sub ((hF2.integrable one_le_two).const_mul _)
      rw [integral_add i1 (integrable_const _), integral_sub hF2.integrable_sq ((hF2.integrable one_le_two).const_mul _),
        integral_const_mul, hmean]
      simp; ring
    rw [h1]
    refine hP.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpd]
    have e : ∀ g : Fin (N + 1) → ℝ, (∑ j, (2 * M a j) * g j) ^ 2 = ∑ i, ∑ j, (4 * (M a i * M a j)) * (g i * g j) := fun g => by
      rw [pow_two, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hi' : ∀ i j, Integrable (fun g : Fin (N + 1) → ℝ => (4 * (M a i * M a j)) * (g i * g j)) (gaussPi (N + 1)) := fun i j => ((hml i).integrable_mul (hml j)).const_mul _
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi' i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi' i j]
    simp_rw [integral_const_mul, hcov]; simp; ring

lemma qf_cheb {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) {t : ℝ} (ht : 0 < t) :
    (gaussPi N).real {g | t ≤ |g ⬝ᵥ (M *ᵥ g) - M.trace|} ≤ 4 * (∑ i, ∑ j, M i j ^ 2) / t ^ 2 := by
  obtain ⟨h1, h2⟩ := qf_var hM
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi N) (f := fun g => (g ⬝ᵥ (M *ᵥ g) - M.trace) ^ 2) (ae_of_all _ fun _ => sq_nonneg _) h1.integrable_sq (t ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (le_of_eq ?_) (h3.trans h2)
  congr 2; ext g
  simp only [Set.mem_ofPred_eq]
  rw [← sq_abs (_ - _)]
  exact ⟨fun h => pow_le_pow_left₀ ht.le h 2, fun h => (pow_le_pow_iff_left₀ ht.le (abs_nonneg _) two_ne_zero).1 h⟩

lemma qd_gauss (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) {η : ℝ} (hη : 0 < η) :
    (gaussPi N).real {g | η * (g ⬝ᵥ g) < |qd M g|} ≤ 16 / N + 16 * (∑ i, ∑ j, M i j ^ 2) / (η ^ 2 * N ^ 2) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set τ := (N : ℝ)⁻¹ * M.trace with hτ
  set M' := M - τ • (1 : Matrix (Fin N) (Fin N) ℝ) with hM'
  have hs : M'.IsSymm := by rw [hM', Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hM]
  have htr : M'.trace = 0 := by rw [hM', Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hτ, smul_eq_mul]; field_simp; ring
  have hq : ∀ g, g ⬝ᵥ (M' *ᵥ g) - M'.trace = qd M g := fun g => by
    rw [htr, hM', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_zero]; rfl
  have hsum : ∑ i, ∑ j, M' i j ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
    have e : ∀ i, ∑ j, M' i j ^ 2 = ∑ j, M i j ^ 2 - 2 * τ * M i i + τ ^ 2 := fun i => by
      have e1 : ∀ j, M' i j ^ 2 = M i j ^ 2 - 2 * τ * (M i j * if i = j then 1 else 0) + τ ^ 2 * (if i = j then 1 else 0) := fun j => by
        simp only [hM', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ i, M i i = N * τ := by rw [hτ]; field_simp; rfl
    rw [h1]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hN'.le (sq_nonneg τ)]
  have a1 := qf_cheb (N := N) (M := 1) Matrix.isSymm_one (t := N / 2) (by positivity)
  have a2 := qf_cheb hs (t := η * (N / 2)) (by positivity)
  simp only [Matrix.one_mulVec, Matrix.trace_one, Fintype.card_fin] at a1
  simp only [hq] at a2
  have h1 : ∑ i : Fin N, ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j ^ 2 = N := by simp [Matrix.one_apply]
  rw [h1] at a1
  have hsub : {g : Fin N → ℝ | η * (g ⬝ᵥ g) < |qd M g|} ⊆ {g | (N : ℝ) / 2 ≤ |g ⬝ᵥ g - N|} ∪ {g | η * (N / 2) ≤ |qd M g|} := fun g hg => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h hg
    have := (abs_lt.1 h.1).1
    have h2 : (N : ℝ) / 2 < g ⬝ᵥ g := by linarith
    have := mul_lt_mul_of_pos_left h2 hη
    linarith [h.2]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add (a1.trans (le_of_eq (by field_simp; ring))) (a2.trans ?_)))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsum (show 0 ≤ η ^ 2 * (N : ℝ) ^ 2 by positivity)]

/-! ### Invariance -/

lemma qd_conj {R : Matrix (Fin N) (Fin N) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    qd (R * M * Rᵀ) w = qd M (Rᵀ *ᵥ w) := by
  have h1 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hR
  have h2 : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hR
  have g : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (v x : Fin N → ℝ), (Aᵀ *ᵥ v) ⬝ᵥ x = v ⬝ᵥ (A *ᵥ x) := fun A v x => by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  unfold qd
  have e1 : (Rᵀ *ᵥ w) ⬝ᵥ (Rᵀ *ᵥ w) = w ⬝ᵥ w := by rw [g, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have e2 : (Rᵀ *ᵥ w) ⬝ᵥ (M *ᵥ (Rᵀ *ᵥ w)) = w ⬝ᵥ ((R * M * Rᵀ) *ᵥ w) := by rw [g, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have e3 : (R * M * Rᵀ).trace = M.trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [e1, e2, e3]

lemma conj_pow {R : Matrix (Fin N) (Fin N) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) :
    (R * M * Rᵀ) ^ j = R * M ^ j * Rᵀ := by
  have h1 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hR
  have h2 : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hR
  induction j with
  | zero => simp [h2]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    calc R * M ^ j * Rᵀ * (R * M * Rᵀ) = R * M ^ j * (Rᵀ * R) * M * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]

lemma qd_smul (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (w : Fin N → ℝ) : qd M (c • w) = c ^ 2 * qd M w := by
  unfold qd; simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

/-- The bad event for the vector `w`. -/
def Bd (j : ℕ) (η : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ)) := {q | η * (q.2 ⬝ᵥ q.2) < |qd (q.1 ^ j) q.2|}

lemma continuous_qd_pow (j : ℕ) : Continuous fun q : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) => qd (q.1 ^ j) q.2 := by
  have h1 : Continuous fun q : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) => q.1 ^ j := continuous_fst.pow j
  unfold qd
  exact (continuous_snd.dotProduct (h1.matrix_mulVec continuous_snd)).sub ((continuous_const.mul h1.matrix_trace).mul (continuous_snd.dotProduct continuous_snd))

instance : BorelSpace (Matrix (Fin N) (Fin N) ℝ) := inferInstanceAs (BorelSpace (Fin N → Fin N → ℝ))
instance : SecondCountableTopology (Matrix (Fin N) (Fin N) ℝ) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℝ))

lemma measurableSet_Bd (j : ℕ) (η : ℝ) : MeasurableSet (Bd (N := N) j η) :=
  measurableSet_lt (by fun_prop) (continuous_qd_pow j).abs.measurable

lemma Bd_smul (j : ℕ) (η : ℝ) (P : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) {c : ℝ} (hc : c ≠ 0) : (P, c • w) ∈ Bd j η ↔ (P, w) ∈ Bd j η := by
  have h : 0 < c ^ 2 := by positivity
  simp only [Bd, Set.mem_ofPred_eq, qd_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos h]
  rw [show η * (c * (c * (w ⬝ᵥ w))) = c ^ 2 * (η * (w ⬝ᵥ w)) by ring, mul_lt_mul_iff_right₀ h]

lemma exists_orth {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : ∃ R ∈ Matrix.orthogonalGroup (Fin N) ℝ, R *ᵥ u = v := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hu
    · exact h
  obtain ⟨R, hR, h⟩ := Limit.exists_orth_map_orthonormal_cols (k := 1) hN (Matrix.of fun i _ => u i) (Matrix.of fun i _ => v i)
    (by ext a b; fin_cases a; fin_cases b; simpa [Matrix.mul_apply, dotProduct] using hu) (by ext a b; fin_cases a; fin_cases b; simpa [Matrix.mul_apply, dotProduct] using hv)
  exact ⟨R, hR, funext fun i => by simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) 0⟩

variable {μ : Measure (Matrix (Fin N) (Fin N) ℝ)} [IsProbabilityMeasure μ]

lemma Bd_const (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin N) ℝ, μ.map (fun P => R * P * Rᵀ) = μ) (j : ℕ) (η : ℝ) {w w' : Fin N → ℝ} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    μ {P | (P, w) ∈ Bd j η} = μ {P | (P, w') ∈ Bd j η} := by
  have hpos : ∀ {w : Fin N → ℝ}, w ≠ 0 → 0 < w ⬝ᵥ w := fun {w} h => lt_of_le_of_ne (dot_self_nonneg w) fun h' => h (dot_self_zero h'.symm)
  have hunit : ∀ {w : Fin N → ℝ}, w ≠ 0 → ((√(w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ ((√(w ⬝ᵥ w))⁻¹ • w) = 1 := fun {w} h => by
    have h1 := hpos h
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  obtain ⟨R, hR, h⟩ := exists_orth (hunit hw) (hunit hw')
  have hm : ∀ w, MeasurableSet {P : Matrix (Fin N) (Fin N) ℝ | (P, w) ∈ Bd j η} := fun w => measurable_prodMk_right (measurableSet_Bd j η)
  have hc : Measurable fun P : Matrix (Fin N) (Fin N) ℝ => R * P * Rᵀ := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have e1 : ∀ {w : Fin N → ℝ}, w ≠ 0 → {P : Matrix (Fin N) (Fin N) ℝ | (P, w) ∈ Bd j η} = {P | (P, (√(w ⬝ᵥ w))⁻¹ • w) ∈ Bd j η} := fun {w} h => by
    ext P; exact (Bd_smul j η P w (inv_ne_zero (Real.sqrt_pos.2 (hpos h)).ne')).symm
  rw [e1 hw, e1 hw']
  nth_rw 2 [← hinv R hR]
  rw [Measure.map_apply hc (hm _)]
  congr 1; ext P
  have h1 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hR
  simp only [Bd, Set.mem_ofPred_eq, Set.mem_preimage, conj_pow hR, qd_conj hR, ← h, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have : (R *ᵥ ((√(w ⬝ᵥ w))⁻¹ • w)) ⬝ᵥ (R *ᵥ ((√(w ⬝ᵥ w))⁻¹ • w)) = ((√(w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ ((√(w ⬝ᵥ w))⁻¹ • w) := by
    rw [h, hunit hw, hunit hw']
  rw [this]

/-- **The uniform bound.** -/
lemma Bd_le (hN : 0 < N) (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin N) ℝ, μ.map (fun P => R * P * Rᵀ) = μ) (hs : ∀ᵐ P ∂μ, P.IsSymm) (j : ℕ) {η : ℝ} (hη : 0 < η) {K : ℝ} (hK : 0 ≤ K)
    (w : Fin N → ℝ) :
    μ {P | (P, w) ∈ Bd j η} ≤ μ {P | K < (N : ℝ)⁻¹ * (P ^ (2 * j)).trace} + ENNReal.ofReal (16 / N + 16 * K / (η ^ 2 * N)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  by_cases hw : w = 0
  · have : {P : Matrix (Fin N) (Fin N) ℝ | (P, w) ∈ Bd j η} = ∅ := by ext P; simp [Bd, hw, qd]
    rw [this]; simp
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h0 : ∀ᵐ g ∂gaussPi N, g ≠ 0 := by
    rw [ae_iff]; simp only [not_not]
    exact measure_singleton (μ := gaussPi N) (0 : Fin N → ℝ)
  have hS := measurableSet_Bd (N := N) j η
  have h1 : μ {P | (P, w) ∈ Bd j η} = (μ.prod (gaussPi N)) (Bd j η) := by
    rw [Measure.prod_apply_symm hS]
    have : ∫⁻ g, μ ((fun P => (P, g)) ⁻¹' Bd j η) ∂gaussPi N = ∫⁻ _, μ {P | (P, w) ∈ Bd j η} ∂gaussPi N :=
      lintegral_congr_ae (by filter_upwards [h0] with g hg; exact Bd_const hinv j η hg hw)
    rw [this]; simp
  rw [h1, Measure.prod_apply hS]
  have hBm : MeasurableSet {P : Matrix (Fin N) (Fin N) ℝ | K < (N : ℝ)⁻¹ * (P ^ (2 * j)).trace} :=
    measurableSet_lt measurable_const (continuous_const.mul (continuous_id.pow (2 * j)).matrix_trace).measurable
  have h2 : ∀ᵐ P ∂μ, gaussPi N (Prod.mk P ⁻¹' Bd j η) ≤ ({P : Matrix (Fin N) (Fin N) ℝ | K < (N : ℝ)⁻¹ * (P ^ (2 * j)).trace}.indicator 1 P : ENNReal) + ENNReal.ofReal (16 / N + 16 * K / (η ^ 2 * N)) := by
    filter_upwards [hs] with P hP
    by_cases hb : K < (N : ℝ)⁻¹ * (P ^ (2 * j)).trace
    · rw [Set.indicator_of_mem (by exact hb)]
      exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem (by exact hb), zero_add]
      have hPj : (P ^ j).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_pow, hP]
      have h3 := qd_gauss hN hPj hη
      have h4 : ∑ i, ∑ k, (P ^ j) i k ^ 2 = (P ^ (2 * j)).trace := by
        rw [two_mul, pow_add, Matrix.trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [pow_two, hPj.apply i k]
      rw [h4] at h3
      have h5 : (P ^ (2 * j)).trace ≤ K * N := by rw [not_lt, inv_mul_le_iff₀ hN'] at hb; linarith
      have h6 : 16 * (P ^ (2 * j)).trace / (η ^ 2 * (N : ℝ) ^ 2) ≤ 16 * K / (η ^ 2 * N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ η ^ 2 * (N : ℝ) by positivity)]
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      exact h3.trans (by linarith)
  refine (lintegral_mono_ae h2).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hBm]; simp

/-! ### Convergence of the quadratic forms -/

section Conv

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {PP : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (PP N)]
  {Pm : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}

/-- The assumptions on the matrices. -/
structure RI (PP : ∀ N, Measure (Ω N)) (Pm : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ) (mm : ℕ → ℝ) : Prop where
  meas : ∀ N, Measurable (Pm N)
  symm : ∀ N ω, (Pm N ω).IsSymm
  inv : ∀ N, ∀ R ∈ Matrix.orthogonalGroup (Fin N) ℝ, (PP N).map (fun ω => R * Pm N ω * Rᵀ) = (PP N).map (Pm N)
  mom : ∀ j : ℕ, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((Pm N ω) ^ j).trace) (mm j)

variable {mm : ℕ → ℝ}

omit [∀ N, IsProbabilityMeasure (PP N)] in
lemma RI.inv' (h : RI PP Pm mm) (N : ℕ) (R : Matrix (Fin N) (Fin N) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    ((PP N).map (Pm N)).map (fun P => R * P * Rᵀ) = (PP N).map (Pm N) := by
  have hc : Measurable fun P : Matrix (Fin N) (Fin N) ℝ => R * P * Rᵀ := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  rw [Measure.map_map hc (h.meas N)]; exact h.inv N R hR

lemma core_prob (h : RI PP Pm mm) {w : ∀ N, Ω N → Fin N → ℝ} (hw : ∀ N, Measurable (w N)) (hind : ∀ N, IndepFun (Pm N) (w N) (PP N)) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N => (PP N).real {ω | (Pm N ω, w N ω) ∈ Bd j η}) atTop (𝓝 0) := by
  set K := |mm (2 * j)| + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : Tendsto (fun N => (PP N).real {ω | 1 < |((N : ℝ))⁻¹ * ((Pm N ω) ^ (2 * j)).trace - mm (2 * j)|} + (16 / (N : ℝ) + 16 * K / η ^ 2 / N)) atTop (𝓝 0) := by
    have := (h.mom (2 * j) 1 one_pos).add ((tendsto_const_div_atTop_nhds_zero_nat 16).add (tendsto_const_div_atTop_nhds_zero_nat (16 * K / η ^ 2)))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun N => measureReal_nonneg) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hS := measurableSet_Bd (N := N) j η
  have hs : ∀ᵐ P ∂(PP N).map (Pm N), P.IsSymm := by
    have hcl : MeasurableSet {P : Matrix (Fin N) (Fin N) ℝ | P.IsSymm} := (isClosed_eq (continuous_id.matrix_transpose) continuous_id).measurableSet
    rw [ae_map_iff (h.meas N).aemeasurable hcl]
    exact ae_of_all _ (h.symm N)
  have hBm : MeasurableSet {P : Matrix (Fin N) (Fin N) ℝ | K < (N : ℝ)⁻¹ * (P ^ (2 * j)).trace} :=
    measurableSet_lt measurable_const (continuous_const.mul (continuous_id.pow (2 * j)).matrix_trace).measurable
  have h2 : (PP N) {ω | (Pm N ω, w N ω) ∈ Bd j η} ≤ (PP N) {ω | K < (N : ℝ)⁻¹ * ((Pm N ω) ^ (2 * j)).trace} + ENNReal.ofReal (16 / N + 16 * K / (η ^ 2 * N)) := by
    have e1 : (PP N) {ω | (Pm N ω, w N ω) ∈ Bd j η} = ((PP N).map fun ω => (Pm N ω, w N ω)) (Bd j η) := by
      rw [Measure.map_apply ((h.meas N).prodMk (hw N)) hS]; rfl
    rw [e1, (indepFun_iff_map_prod_eq_prod_map_map (h.meas N).aemeasurable (hw N).aemeasurable).1 (hind N), Measure.prod_apply_symm hS]
    refine (lintegral_mono fun v => Bd_le hN (h.inv' N) hs j hη hK0 v).trans ?_
    rw [Measure.map_apply (h.meas N) hBm]
    simp
  have h3 : (PP N).real {ω | (Pm N ω, w N ω) ∈ Bd j η} ≤ (PP N).real {ω | K < (N : ℝ)⁻¹ * ((Pm N ω) ^ (2 * j)).trace} + (16 / N + 16 * K / (η ^ 2 * N)) := by
    have := ENNReal.toReal_mono (by finiteness) h2
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
  refine h3.trans (add_le_add (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)) (by rw [div_div]))
  simp only [Set.mem_ofPred_eq, hK] at hω ⊢
  have := le_abs_self (mm (2 * j))
  have := le_abs_self ((N : ℝ)⁻¹ * ((Pm N ω) ^ (2 * j)).trace - mm (2 * j))
  linarith

lemma quad_conv (h : RI PP Pm mm) {w : ∀ N, Ω N → Fin N → ℝ} (hw : ∀ N, Measurable (w N)) (hind : ∀ N, IndepFun (Pm N) (w N) (PP N)) {D : ℝ}
    (hD : ConvProb PP (fun N ω => (N : ℝ)⁻¹ * (w N ω ⬝ᵥ w N ω)) D) (j : ℕ) :
    ConvProb PP (fun N ω => (N : ℝ)⁻¹ * (w N ω ⬝ᵥ ((Pm N ω) ^ j *ᵥ w N ω))) (mm j * D) := by
  have h1 : ConvProb PP (fun N ω => (N : ℝ)⁻¹ * qd ((Pm N ω) ^ j) (w N ω)) 0 := by
    intro η hη
    set D' := |D| + 1 with hD'
    have hD0 : 0 < D' := by positivity
    have h2 := (hD 1 one_pos).add (core_prob h hw hind j (η := η / D') (by positivity))
    rw [add_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun N => measureReal_nonneg) ?_ h2
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, Bd, sub_zero] at hcon hω
    obtain ⟨c1, c2⟩ := hcon
    have c3 : (N : ℝ)⁻¹ * (w N ω ⬝ᵥ w N ω) ≤ D' := by have := (abs_le.1 c1).2; have := le_abs_self D; linarith
    rw [abs_mul, abs_of_pos (inv_pos.2 hN')] at hω
    have c4 := mul_le_mul_of_nonneg_left c2 (inv_pos.2 hN').le
    have c5 : (N : ℝ)⁻¹ * (η / D' * (w N ω ⬝ᵥ w N ω)) ≤ η := by
      have := mul_le_mul_of_nonneg_left c3 (show 0 ≤ η / D' by positivity)
      rw [div_mul_cancel₀ _ hD0.ne'] at this
      linarith
    linarith
  let S : Fin 3 → ∀ N, Ω N → ℝ := fun i N ω => ![(N : ℝ)⁻¹ * qd ((Pm N ω) ^ j) (w N ω), ((N : ℝ))⁻¹ * ((Pm N ω) ^ j).trace, (N : ℝ)⁻¹ * (w N ω ⬝ᵥ w N ω)] i
  have hS : ∀ i, ConvProb PP (S i) ((![0, mm j, D] : Fin 3 → ℝ) i) := fun i => by
    fin_cases i
    · exact h1
    · exact h.mom j
    · exact hD
  refine convProb_of_filter hS ?_
  have hst := fun i => (tendsto_pi_nhds.1 (tendsto_snd.comp (tendsto_comap (f := fun x : Σ N, Ω N => (x.1, fun i => S i x.1 x.2)) (x := (atTop : Filter ℕ) ×ˢ 𝓝 (![0, mm j, D] : Fin 3 → ℝ))))) i
  have := (hst 0).add ((hst 1).mul (hst 2))
  have e : (![0, mm j, D] : Fin 3 → ℝ) 0 + (![0, mm j, D] : Fin 3 → ℝ) 1 * (![0, mm j, D] : Fin 3 → ℝ) 2 = mm j * D := by simp
  rw [e] at this
  refine this.congr fun x => ?_
  change (x.1 : ℝ)⁻¹ * qd ((Pm x.1 x.2) ^ j) (w x.1 x.2) + ((x.1 : ℝ))⁻¹ * ((Pm x.1 x.2) ^ j).trace * ((x.1 : ℝ)⁻¹ * (w x.1 x.2 ⬝ᵥ w x.1 x.2)) = _
  unfold qd; ring

lemma bil_symm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) (x y : Fin N → ℝ) : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

lemma bil_conv (h : RI PP Pm mm) {w w' : ∀ N, Ω N → Fin N → ℝ} (hw : ∀ N, Measurable (w N)) (hw' : ∀ N, Measurable (w' N))
    (hind : ∀ N, IndepFun (Pm N) (fun ω => (w N ω, w' N ω)) (PP N)) {D1 D2 D12 : ℝ}
    (h1 : ConvProb PP (fun N ω => (N : ℝ)⁻¹ * (w N ω ⬝ᵥ w N ω)) D1) (h2 : ConvProb PP (fun N ω => (N : ℝ)⁻¹ * (w' N ω ⬝ᵥ w' N ω)) D2)
    (h12 : ConvProb PP (fun N ω => (N : ℝ)⁻¹ * (w N ω ⬝ᵥ w' N ω)) D12) (j : ℕ) :
    ConvProb PP (fun N ω => (N : ℝ)⁻¹ * (w N ω ⬝ᵥ ((Pm N ω) ^ j *ᵥ w' N ω))) (mm j * D12) := by
  have q1 := quad_conv h hw (fun N => (hind N).comp measurable_id measurable_fst) h1 j
  have q2 := quad_conv h hw' (fun N => (hind N).comp measurable_id measurable_snd) h2 j
  have hs : ConvProb PP (fun N ω => (N : ℝ)⁻¹ * ((w N ω + w' N ω) ⬝ᵥ (w N ω + w' N ω))) (D1 + D2 + 2 * D12) := by
    let S : Fin 3 → ∀ N, Ω N → ℝ := fun i N ω => ![(N : ℝ)⁻¹ * (w N ω ⬝ᵥ w N ω), (N : ℝ)⁻¹ * (w' N ω ⬝ᵥ w' N ω), (N : ℝ)⁻¹ * (w N ω ⬝ᵥ w' N ω)] i
    have hS : ∀ i, ConvProb PP (S i) ((![D1, D2, D12] : Fin 3 → ℝ) i) := fun i => by
      fin_cases i
      · exact h1
      · exact h2
      · exact h12
    refine convProb_of_filter hS ?_
    have hst := fun i => (tendsto_pi_nhds.1 (tendsto_snd.comp (tendsto_comap (f := fun x : Σ N, Ω N => (x.1, fun i => S i x.1 x.2)) (x := (atTop : Filter ℕ) ×ˢ 𝓝 (![D1, D2, D12] : Fin 3 → ℝ))))) i
    refine (((hst 0).add (hst 1)).add ((hst 2).const_mul 2)).congr fun x => ?_
    change (x.1 : ℝ)⁻¹ * (w x.1 x.2 ⬝ᵥ w x.1 x.2) + (x.1 : ℝ)⁻¹ * (w' x.1 x.2 ⬝ᵥ w' x.1 x.2) + 2 * ((x.1 : ℝ)⁻¹ * (w x.1 x.2 ⬝ᵥ w' x.1 x.2)) = _
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (w' x.1 x.2) (w x.1 x.2)]; ring
  have q3 := quad_conv h (w := fun N ω => w N ω + w' N ω) (fun N => (hw N).add (hw' N)) (fun N => (hind N).comp measurable_id (measurable_fst.add measurable_snd)) hs j
  let S : Fin 3 → ∀ N, Ω N → ℝ := fun i N ω => ![(N : ℝ)⁻¹ * (w N ω ⬝ᵥ ((Pm N ω) ^ j *ᵥ w N ω)), (N : ℝ)⁻¹ * (w' N ω ⬝ᵥ ((Pm N ω) ^ j *ᵥ w' N ω)),
    (N : ℝ)⁻¹ * ((w N ω + w' N ω) ⬝ᵥ ((Pm N ω) ^ j *ᵥ (w N ω + w' N ω)))] i
  have hS : ∀ i, ConvProb PP (S i) ((![mm j * D1, mm j * D2, mm j * (D1 + D2 + 2 * D12)] : Fin 3 → ℝ) i) := fun i => by
    fin_cases i
    · exact q1
    · exact q2
    · exact q3
  refine convProb_of_filter hS ?_
  have hst := fun i => (tendsto_pi_nhds.1 (tendsto_snd.comp (tendsto_comap (f := fun x : Σ N, Ω N => (x.1, fun i => S i x.1 x.2))
    (x := (atTop : Filter ℕ) ×ˢ 𝓝 (![mm j * D1, mm j * D2, mm j * (D1 + D2 + 2 * D12)] : Fin 3 → ℝ))))) i
  have := (((hst 2).sub (hst 0)).sub (hst 1)).const_mul (1 / 2)
  have e : 1 / 2 * ((![mm j * D1, mm j * D2, mm j * (D1 + D2 + 2 * D12)] : Fin 3 → ℝ) 2 - (![mm j * D1, mm j * D2, mm j * (D1 + D2 + 2 * D12)] : Fin 3 → ℝ) 0 -
      (![mm j * D1, mm j * D2, mm j * (D1 + D2 + 2 * D12)] : Fin 3 → ℝ) 1) = mm j * D12 := by simp; ring
  rw [e] at this
  refine this.congr fun x => ?_
  change 1 / 2 * ((x.1 : ℝ)⁻¹ * ((w x.1 x.2 + w' x.1 x.2) ⬝ᵥ ((Pm x.1 x.2) ^ j *ᵥ (w x.1 x.2 + w' x.1 x.2))) - (x.1 : ℝ)⁻¹ * (w x.1 x.2 ⬝ᵥ ((Pm x.1 x.2) ^ j *ᵥ w x.1 x.2)) -
    (x.1 : ℝ)⁻¹ * (w' x.1 x.2 ⬝ᵥ ((Pm x.1 x.2) ^ j *ᵥ w' x.1 x.2))) = _
  have hsy : ((Pm x.1 x.2) ^ j).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_pow, h.symm]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, bil_symm hsy (w x.1 x.2) (w' x.1 x.2)]; ring

end Conv

lemma measurable_mat_inv {k : ℕ} : Measurable fun A : Matrix (Fin k) (Fin k) ℝ => A⁻¹ := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have h : (fun A : Matrix (Fin k) (Fin k) ℝ => A⁻¹ i j) = fun A => (A.det)⁻¹ * A.adjugate i j := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [h]
  exact (continuous_id.matrix_det.measurable.inv).mul ((continuous_id.matrix_adjugate.matrix_elem i j).measurable)

/-- `A = (V^⊤V)^{-1}V^⊤PV`. -/
def Af {N k : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ := (Vᵀ * V)⁻¹ * (Vᵀ * P * V)

/-- `Ξ = PV − VA`. -/
def Xf {N k : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin N) (Fin k) ℝ := P * V - V * Af P V

instance {m n : ℕ} : BorelSpace (Matrix (Fin m) (Fin n) ℝ) := inferInstanceAs (BorelSpace (Fin m → Fin n → ℝ))
instance {m n : ℕ} : SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) := inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))

lemma measurable_mm {α : Type*} [MeasurableSpace α] {a b c : ℕ} {f : α → Matrix (Fin a) (Fin b) ℝ} {g : α → Matrix (Fin b) (Fin c) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hf)).mul ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp hg))

lemma measurable_mt {α : Type*} [MeasurableSpace α] {a b : ℕ} {f : α → Matrix (Fin a) (Fin b) ℝ} (hf : Measurable f) : Measurable fun x => (f x)ᵀ :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf)

lemma measurable_Af {N k : ℕ} : Measurable fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin k) ℝ => Af q.1 q.2 :=
  measurable_mm (measurable_mat_inv.comp (measurable_mm (measurable_mt measurable_snd) measurable_snd))
    (measurable_mm (measurable_mm (measurable_mt measurable_snd) measurable_fst) measurable_snd)

lemma measurable_Xf {N k : ℕ} : Measurable fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin k) ℝ => Xf q.1 q.2 :=
  (measurable_mm measurable_fst measurable_snd).sub (measurable_mm measurable_snd measurable_Af)

lemma Af_conj {N k : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) {V : Matrix (Fin N) (Fin k) ℝ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin N) ℝ) (hV : R * V = V) :
    Af (R * P * Rᵀ) V = Af P V ∧ Xf (R * P * Rᵀ) V = R * Xf P V := by
  have h1 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hR
  have hV' : Rᵀ * V = V := by nth_rw 1 [← hV]; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hV2 : Vᵀ * R = Vᵀ := by have := congrArg Matrix.transpose hV'; rwa [Matrix.transpose_mul, Matrix.transpose_transpose] at this
  have h2 : Vᵀ * (R * P * Rᵀ) * V = Vᵀ * P * V := by
    calc Vᵀ * (R * P * Rᵀ) * V = (Vᵀ * R) * P * (Rᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV2, hV']
  have h3 : Af (R * P * Rᵀ) V = Af P V := by unfold Af; rw [h2]
  refine ⟨h3, ?_⟩
  unfold Xf
  rw [h3, Matrix.mul_sub, ← Matrix.mul_assoc R V, hV, Matrix.mul_assoc (R * P), hV', Matrix.mul_assoc]

lemma measurable_ent {m n : ℕ} (i : Fin m) (j : Fin n) : Measurable fun M : Matrix (Fin m) (Fin n) ℝ => M i j := (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- The case `k = 1` in vector notation. -/
def Sq {N : ℕ} (q : Matrix (Fin N) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin N) (Fin 1) ℝ) : (Fin N → ℝ) × ℝ × ℝ × (Fin N → ℝ) :=
  (fun i => q.1 i 0, q.2.1 0 0, √(q.2.2.1 0 0), fun i => q.2.2.2 i 0)

lemma measurable_Sq {N : ℕ} : Measurable (Sq (N := N)) := by
  unfold Sq
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · exact measurable_pi_iff.2 fun i => (measurable_ent i 0).comp measurable_fst
  · exact (measurable_ent 0 0).comp (measurable_fst.comp measurable_snd)
  · exact ((measurable_ent 0 0).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).sqrt
  · exact measurable_pi_iff.2 fun i => (measurable_ent i 0).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

lemma push_Sq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → Matrix (Fin N) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin N) (Fin 1) ℝ}
    (hf : Measurable f) (hg : Measurable g) (h : P.map f = P.map g) : P.map (fun ω => Sq (f ω)) = P.map fun ω => Sq (g ω) := by
  have := congrArg (Measure.map Sq) h
  rwa [Measure.map_map measurable_Sq hf, Measure.map_map measurable_Sq hg] at this

/-- The triple of `lem:rotinvk` and the residual, as a function of `(V, P)`. -/
def Tq {N k : ℕ} (q : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ :=
  (q.1, Af q.2 q.1, (Xf q.2 q.1)ᵀ * Xf q.2 q.1, Xf q.2 q.1)

attribute [local irreducible] Af Xf in
lemma measurable_Tq {N k : ℕ} : Measurable (Tq (N := N) (k := k)) := by
  have hTX : Measurable fun q : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin N) ℝ => Xf q.2 q.1 :=
    Measurable.comp (g := fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin k) ℝ => Xf q.1 q.2) measurable_Xf measurable_swap
  have hTA : Measurable fun q : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin N) ℝ => Af q.2 q.1 :=
    Measurable.comp (g := fun q : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin k) ℝ => Af q.1 q.2) measurable_Af measurable_swap
  have hTT : Measurable fun q : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin N) ℝ => (Xf q.2 q.1)ᵀ * Xf q.2 q.1 := measurable_mm (measurable_mt hTX) hTX
  unfold Tq
  exact Measurable.prodMk measurable_fst (Measurable.prodMk hTA (Measurable.prodMk hTT hTX))

lemma Tq_conj {N k : ℕ} {V : Matrix (Fin N) (Fin k) ℝ} (P : Matrix (Fin N) (Fin N) ℝ) {R : Matrix (Fin N) (Fin N) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin N) ℝ) (hV : R * V = V) :
    Tq (V, R * P * Rᵀ) = (V, Af P V, (Xf P V)ᵀ * Xf P V, R * Xf P V) := by
  obtain ⟨d1, d2⟩ := Af_conj P hR hV
  have h1 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hR
  have h2 : (R * Xf P V)ᵀ * (R * Xf P V) = (Xf P V)ᵀ * Xf P V := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, h1, Matrix.one_mul]
  simp only [Tq, d1, d2, h2]

end RotInv

open RotInv

attribute [local irreducible] Af Xf in
set_option maxHeartbeats 1600000 in
/-- **`lem:rotinvk`** (rotation-invariant matrices acting on independent frames). `P_N` is as in `lem:rotinv`;
`V_N ∈ ℝ^{N×k}` is independent of `P_N` with `V^⊤V/N → Σ_V ≻ 0` in probability. With `A = (V^⊤V)^{-1}V^⊤PV` and
`Ξ = PV − VA`: `V^⊤Ξ = 0`, `A → m̄₁ I`, `Ξ^⊤Ξ/N → (m̄₂ − m̄₁²)Σ_V` in probability, and the law of `Ξ` given
`(V, A, Ξ^⊤Ξ)` is invariant under every rotation fixing the columns of `V`. -/
theorem lem_rotinvk {k : ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (PP : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (PP N)] (Pm : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (V : ∀ N, Ω N → Matrix (Fin N) (Fin k) ℝ)
    (hmeas : ∀ N, Measurable (Pm N) ∧ Measurable (V N)) (hsymm : ∀ N ω, (Pm N ω).IsSymm)
    (hinv : ∀ N, ∀ R ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      (PP N).map (fun ω => R * Pm N ω * Rᵀ) = (PP N).map (Pm N)) (ρ : Measure ℝ)
    (hmom : ∀ j : ℕ, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((Pm N ω) ^ j).trace) (∫ x, x ^ j ∂ρ))
    (hind : ∀ N, IndepFun (Pm N) (V N) (PP N)) {SigV : Matrix (Fin k) (Fin k) ℝ} (hSig : SigV.PosDef)
    (hV : ∀ a b, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((V N ω)ᵀ * V N ω) a b) (SigV a b)) :
    let A := fun N ω => ((V N ω)ᵀ * V N ω)⁻¹ * ((V N ω)ᵀ * Pm N ω * V N ω)
    let Ξ := fun N ω => Pm N ω * V N ω - V N ω * A N ω
    let m1 := ∫ x, x ∂ρ
    let m2 := ∫ x, x ^ 2 ∂ρ
    (∀ᶠ N in atTop, ∀ ω, ((V N ω)ᵀ * V N ω).det ≠ 0 → (V N ω)ᵀ * Ξ N ω = 0) ∧
    (∀ a b, ConvProb PP (fun N ω => A N ω a b) ((m1 • (1 : Matrix (Fin k) (Fin k) ℝ)) a b)) ∧
    (∀ a b, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((Ξ N ω)ᵀ * Ξ N ω) a b) ((m2 - m1 ^ 2) * SigV a b)) ∧
    ∀ N (R : Matrix (Fin N) (Fin k) ℝ → Matrix (Fin N) (Fin N) ℝ), Measurable R →
      (∀ Y, R Y ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧ R Y * Y = Y) →
      (PP N).map (fun ω => (V N ω, A N ω, (Ξ N ω)ᵀ * Ξ N ω, R (V N ω) * Ξ N ω)) =
        (PP N).map (fun ω => (V N ω, A N ω, (Ξ N ω)ᵀ * Ξ N ω, Ξ N ω)) := by
  intro A Ξ m1 m2
  have hRI : RI PP Pm fun j => ∫ x, x ^ j ∂ρ := ⟨fun N => (hmeas N).1, hsymm, hinv, hmom⟩
  -- the three Gram matrices
  let G : Fin 3 → ∀ N, Ω N → Matrix (Fin k) (Fin k) ℝ := fun i N ω => (N : ℝ)⁻¹ • ((V N ω)ᵀ * (Pm N ω) ^ (i : ℕ) * V N ω)
  let g : Fin 3 → Matrix (Fin k) (Fin k) ℝ := ![SigV, m1 • SigV, m2 • SigV]
  have hcol : ∀ a N, Measurable fun ω => (fun i => V N ω i a : Fin N → ℝ) := fun a N =>
    measurable_pi_iff.2 fun i => (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (hmeas N).2)
  have hent : ∀ (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ) N ω a b, ((V N ω)ᵀ * M N ω * V N ω) a b = (fun i => V N ω i a) ⬝ᵥ (M N ω *ᵥ fun i => V N ω i b) := fun M N ω a b => by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have hV' : ∀ a b, ConvProb PP (fun N ω => (N : ℝ)⁻¹ * ((fun i => V N ω i a) ⬝ᵥ fun i => V N ω i b)) (SigV a b) := fun a b => hV a b
  have hGc : ∀ p : Fin 3 × Fin k × Fin k, ConvProb PP (fun N ω => G p.1 N ω p.2.1 p.2.2) (g p.1 p.2.1 p.2.2) := by
    rintro ⟨i, a, b⟩
    have hpair : ∀ N, IndepFun (Pm N) (fun ω => ((fun i => V N ω i a : Fin N → ℝ), (fun i => V N ω i b : Fin N → ℝ))) (PP N) := fun N => by
      have hm : Measurable fun Y : Matrix (Fin N) (Fin k) ℝ => ((fun i => Y i a : Fin N → ℝ), (fun i => Y i b : Fin N → ℝ)) :=
        (measurable_pi_iff.2 fun i => (measurable_pi_apply a).comp (measurable_pi_apply i)).prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply b).comp (measurable_pi_apply i))
      exact (hind N).comp measurable_id hm
    have h := bil_conv hRI (hcol a) (hcol b) hpair (hV' a a) (hV' b b) (hV' a b) (i : ℕ)
    have e : ∀ N ω, G i N ω a b = (N : ℝ)⁻¹ * ((fun i => V N ω i a) ⬝ᵥ ((Pm N ω) ^ (i : ℕ) *ᵥ fun i => V N ω i b)) := fun N ω => by
      simp only [G, Matrix.smul_apply, smul_eq_mul, hent (fun N ω => (Pm N ω) ^ (i : ℕ))]
    simp only [e]
    fin_cases i
    · -- `j = 0`
      have h0 := hV' a b
      simpa [g] using h0
    · simpa [g, m1] using h
    · simpa [g, m2] using h
  set l : Filter (Σ N, Ω N) := comap (fun x : Σ N, Ω N => (x.1, fun p : Fin 3 × Fin k × Fin k => G p.1 x.1 x.2 p.2.1 p.2.2)) (atTop ×ˢ 𝓝 fun p => g p.1 p.2.1 p.2.2) with hl
  have hN : Tendsto (fun x : Σ N, Ω N => x.1) l atTop := tendsto_fst.comp tendsto_comap
  have hst : ∀ i, Tendsto (fun x : Σ N, Ω N => G i x.1 x.2) l (𝓝 (g i)) := fun i =>
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b =>
      (tendsto_pi_nhds.1 (tendsto_snd.comp (tendsto_comap (f := fun x : Σ N, Ω N => (x.1, fun p : Fin 3 × Fin k × Fin k => G p.1 x.1 x.2 p.2.1 p.2.2))))) (i, a, b)
  have hdet : SigV.det ≠ 0 := hSig.det_pos.ne'
  have hinvc : Tendsto (fun x : Σ N, Ω N => (G 0 x.1 x.2)⁻¹) l (𝓝 SigV⁻¹) := by
    have h1 : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℝ => M⁻¹) SigV := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet
    exact h1.tendsto.comp (hst 0)
  have hAt : Tendsto (fun x : Σ N, Ω N => A x.1 x.2) l (𝓝 (m1 • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
    have h1 := hinvc.mul (hst 1)
    have e : SigV⁻¹ * g 1 = m1 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      change SigV⁻¹ * (m1 • SigV) = _
      rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)]
    rw [e] at h1
    refine h1.congr' ?_
    have hd0 : ∀ᶠ x in l, (G 0 x.1 x.2).det ≠ 0 :=
      ((continuous_id.matrix_det.tendsto SigV).comp (hst 0)).eventually_ne hdet
    filter_upwards [hN.eventually_gt_atTop 0, hd0] with x hx hdx
    have hx' : ((x.1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_pos.2 hx).ne'
    simp only [G, A, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.mul_one] at hdx ⊢
    set W := (V x.1 x.2)ᵀ * V x.1 x.2 with hW
    have hWd : IsUnit W.det := by
      rw [Matrix.det_smul] at hdx; exact Ne.isUnit (right_ne_zero_of_mul hdx)
    have e2 : ((x.1 : ℝ)⁻¹ • W)⁻¹ = (x.1 : ℝ) • W⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hWd, mul_inv_cancel₀ (Nat.cast_pos.2 hx).ne', one_smul]
    rw [e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (Nat.cast_pos.2 hx).ne', one_smul]
  have hXt : Tendsto (fun x : Σ N, Ω N => (x.1 : ℝ)⁻¹ • ((Ξ x.1 x.2)ᵀ * Ξ x.1 x.2)) l (𝓝 ((m2 - m1 ^ 2) • SigV)) := by
    have hAT : Tendsto (fun x : Σ N, Ω N => (A x.1 x.2)ᵀ) l (𝓝 (m1 • (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ) := (continuous_id.matrix_transpose.tendsto _).comp hAt
    have h1 := (((hst 2).sub ((hst 1).mul hAt)).sub (hAT.mul (hst 1))).add ((hAT.mul (hst 0)).mul hAt)
    have e : g 2 - g 1 * (m1 • (1 : Matrix (Fin k) (Fin k) ℝ)) - (m1 • (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ * g 1 + (m1 • (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ * g 0 * (m1 • (1 : Matrix (Fin k) (Fin k) ℝ)) =
        (m2 - m1 ^ 2) • SigV := by
      change m2 • SigV - (m1 • SigV) * (m1 • 1) - (m1 • 1)ᵀ * (m1 • SigV) + (m1 • 1)ᵀ * SigV * (m1 • 1) = _
      ext i j
      simp [Matrix.transpose_smul, smul_smul]; ring
    rw [e] at h1
    refine h1.congr fun x => ?_
    have hs := hsymm x.1 x.2
    have hXT : (Ξ x.1 x.2)ᵀ = (V x.1 x.2)ᵀ * Pm x.1 x.2 - (A x.1 x.2)ᵀ * (V x.1 x.2)ᵀ := by
      simp only [Ξ]; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hs]
    rw [hXT]
    simp only [Ξ, G, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.mul_one]
    have e3 : ((2 : Fin 3) : ℕ) = 2 := rfl
    rw [e3, pow_two]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
    abel
  have key : ∀ {f : ∀ N, Ω N → ℝ} {v : ℝ}, Tendsto (fun x : Σ N, Ω N => f x.1 x.2) l (𝓝 v) → ConvProb PP f v := fun hf => Explore.convProb_of_filter hGc hf
  refine ⟨?_, fun a b => key ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hAt) a)) b), fun a b => ?_, ?_⟩
  · refine Eventually.of_forall fun N ω hd => ?_
    simp only [Ξ, A]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (V N ω)ᵀ (V N ω), ← Matrix.mul_assoc ((V N ω)ᵀ * V N ω), Matrix.mul_nonsing_inv _ (Ne.isUnit hd), Matrix.one_mul, ← Matrix.mul_assoc, sub_self]
  · exact key (f := fun N ω => ((N : ℝ))⁻¹ * ((Ξ N ω)ᵀ * Ξ N ω) a b) (v := (m2 - m1 ^ 2) * SigV a b) ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hXt) a)) b)
  · intro N R hR hRY
    set μ := (PP N).map (Pm N) with hμ
    set ν := (PP N).map (V N) with hν
    have hJ : (PP N).map (fun ω => (V N ω, Pm N ω)) = ν.prod μ :=
      (indepFun_iff_map_prod_eq_prod_map_map (hmeas N).2.aemeasurable (hmeas N).1.aemeasurable).1 (hind N).symm
    have hg : Measurable (Function.uncurry fun (Y : Matrix (Fin N) (Fin k) ℝ) (P : Matrix (Fin N) (Fin N) ℝ) => R Y * P * (R Y)ᵀ) :=
      measurable_mm (measurable_mm (hR.comp measurable_fst) measurable_snd) (measurable_mt (hR.comp measurable_fst))
    have hS : MeasurePreserving (fun q : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin N) ℝ => (q.1, R q.1 * q.2 * (R q.1)ᵀ)) (ν.prod μ) (ν.prod μ) :=
      (MeasurePreserving.id ν).skew_product hg (ae_of_all _ fun Y => hRI.inv' N _ (hRY Y).1)
    have hVP : Measurable fun ω => (V N ω, Pm N ω) := (hmeas N).2.prodMk (hmeas N).1
    have r1 : (PP N).map (fun ω => (V N ω, A N ω, (Ξ N ω)ᵀ * Ξ N ω, Ξ N ω)) = (ν.prod μ).map Tq := by
      rw [← hJ, Measure.map_map measurable_Tq hVP]
      refine congrArg (fun f => Measure.map f (PP N)) (funext fun ω => ?_)
      simp only [Tq, Function.comp, A, Ξ]; unfold Xf Af; rfl
    have r2 : (PP N).map (fun ω => (V N ω, A N ω, (Ξ N ω)ᵀ * Ξ N ω, R (V N ω) * Ξ N ω)) = (ν.prod μ).map (Tq ∘ fun q => (q.1, R q.1 * q.2 * (R q.1)ᵀ)) := by
      rw [← hJ, Measure.map_map (measurable_Tq.comp hS.measurable) hVP]
      refine congrArg (fun f => Measure.map f (PP N)) (funext fun ω => ?_)
      simp only [Function.comp]
      rw [Tq_conj _ (hRY _).1 (hRY _).2]
      simp only [A, Ξ]; unfold Xf Af; rfl
    rw [r1, r2, ← Measure.map_map measurable_Tq hS.measurable, hS.map_eq]

set_option maxHeartbeats 1600000 in
/-- **`lem:rotinv`** (rotation-invariant matrices acting on an independent vector). For each `N`, `P_N` is a random
symmetric `N × N` matrix whose law is invariant under conjugation by `O(N)`, whose moments converge in probability to those
of a law `ρ`; `v_N` is independent of `P_N` with `|v|²/N → D_v² > 0` in probability. With `a = ⟨v, Pv⟩/|v|²` and
`ξ = Pv − av` (so `ξ ⊥ v`): `a → ∫x dρ`, `|ξ|²/N → D_v²(∫x² dρ − (∫x dρ)²)` in probability, and the direction of `ξ` is
conditionally uniform on `v^⊥` given `(v, a, |ξ|)`. The bound `‖P_N‖ ≤ C` of the paper is not needed when all moments
converge. -/
theorem lem_rotinv {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (PP : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (PP N)] (Pm : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ) (v : ∀ N, Ω N → (Fin N → ℝ))
    (hmeas : ∀ N, Measurable (Pm N) ∧ Measurable (v N)) (hsymm : ∀ N ω, (Pm N ω).IsSymm)
    (hinv : ∀ N, ∀ R ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      (PP N).map (fun ω => R * Pm N ω * Rᵀ) = (PP N).map (Pm N)) (ρ : Measure ℝ)
    (hmom : ∀ k : ℕ, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((Pm N ω) ^ k).trace) (∫ x, x ^ k ∂ρ))
    (hind : ∀ N, IndepFun (Pm N) (v N) (PP N)) {Dv : ℝ} (hDv : 0 < Dv)
    (hv : ConvProb PP (fun N ω => v N ω ⬝ᵥ v N ω / N) (Dv ^ 2)) :
    let a := fun N ω => v N ω ⬝ᵥ (Pm N ω *ᵥ v N ω) / (v N ω ⬝ᵥ v N ω)
    let ξ := fun N ω => Pm N ω *ᵥ v N ω - a N ω • v N ω
    (∀ N ω, ξ N ω ⬝ᵥ v N ω = 0) ∧
    ConvProb PP a (∫ x, x ∂ρ) ∧
    ConvProb PP (fun N ω => ξ N ω ⬝ᵥ ξ N ω / N) (Dv ^ 2 * ((∫ x, x ^ 2 ∂ρ) - (∫ x, x ∂ρ) ^ 2)) ∧
    ∀ N (R : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ), Measurable R →
      (∀ y, R y ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧ R y *ᵥ y = y) →
      (PP N).map (fun ω => (v N ω, a N ω, √(ξ N ω ⬝ᵥ ξ N ω), R (v N ω) *ᵥ ξ N ω)) =
        (PP N).map (fun ω => (v N ω, a N ω, √(ξ N ω ⬝ᵥ ξ N ω), ξ N ω)) := by
  intro a ξ
  let V : ∀ N, Ω N → Matrix (Fin N) (Fin 1) ℝ := fun N ω => Matrix.of fun i _ => v N ω i
  have hcolm : ∀ N, Measurable fun (y : Fin N → ℝ) => (Matrix.of fun i _ => y i : Matrix (Fin N) (Fin 1) ℝ) := fun N =>
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _ => measurable_pi_apply i
  have hVV : ∀ N ω, ((V N ω)ᵀ * V N ω) 0 0 = v N ω ⬝ᵥ v N ω := fun N ω => rfl
  have a1 : ∀ N, Measurable (Pm N) ∧ Measurable (V N) := fun N => ⟨(hmeas N).1, Measurable.comp (g := fun (y : Fin N → ℝ) => (Matrix.of fun i _ => y i : Matrix (Fin N) (Fin 1) ℝ)) (hcolm N) (hmeas N).2⟩
  have a2 : ∀ N, IndepFun (Pm N) (V N) (PP N) := fun N =>
    IndepFun.comp (φ := id) (ψ := fun (y : Fin N → ℝ) => (Matrix.of fun i _ => y i : Matrix (Fin N) (Fin 1) ℝ)) (hind N) measurable_id (hcolm N)
  let SV : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => Dv ^ 2
  have a3 : SV.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun _ _ => by simp [SV]) fun x hx => ?_
    have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    have : star x ⬝ᵥ (SV *ᵥ x) = Dv ^ 2 * x 0 ^ 2 := by simp [SV, dotProduct, Matrix.mulVec]; ring
    rw [this]; positivity
  have a4 : ∀ i j, ConvProb PP (fun N ω => ((N : ℝ))⁻¹ * ((V N ω)ᵀ * V N ω) i j) (SV i j) := fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have e : (fun (N : ℕ) (ω : Ω N) => ((N : ℝ))⁻¹ * ((V N ω)ᵀ * V N ω) 0 0) = fun N ω => v N ω ⬝ᵥ v N ω / N := by
      funext N ω; rw [hVV, div_eq_inv_mul]
    rw [e]; exact hv
  have hSV : SV 0 0 = Dv ^ 2 := rfl
  clear_value SV
  have h := lem_rotinvk (k := 1) PP Pm V a1 hsymm hinv ρ hmom a2 a3 a4
  obtain ⟨-, h2, h3, h4⟩ := h
  have hA : ∀ N ω, (((V N ω)ᵀ * V N ω)⁻¹ * ((V N ω)ᵀ * Pm N ω * V N ω)) 0 0 = a N ω := fun N ω => by
    have e1 : ((V N ω)ᵀ * Pm N ω * V N ω) 0 0 = v N ω ⬝ᵥ (Pm N ω *ᵥ v N ω) := by rw [Matrix.mul_assoc]; rfl
    have e2 : (((V N ω)ᵀ * V N ω)⁻¹) 0 0 = (v N ω ⬝ᵥ v N ω)⁻¹ := by
      rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.det_fin_one, hVV, Ring.inverse_eq_inv']; simp
    rw [Matrix.mul_apply, Fin.sum_univ_one, e1, e2]; simp only [a]; rw [div_eq_inv_mul]
  have hX : ∀ N ω i, (Pm N ω * V N ω - V N ω * (((V N ω)ᵀ * V N ω)⁻¹ * ((V N ω)ᵀ * Pm N ω * V N ω))) i 0 = ξ N ω i := fun N ω i => by
    rw [Matrix.sub_apply, Matrix.mul_apply (M := V N ω), Fin.sum_univ_one, hA]
    simp only [ξ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact mul_comm _ _
  have hXX : ∀ N ω, ((Pm N ω * V N ω - V N ω * (((V N ω)ᵀ * V N ω)⁻¹ * ((V N ω)ᵀ * Pm N ω * V N ω)))ᵀ *
      (Pm N ω * V N ω - V N ω * (((V N ω)ᵀ * V N ω)⁻¹ * ((V N ω)ᵀ * Pm N ω * V N ω)))) 0 0 = ξ N ω ⬝ᵥ ξ N ω := fun N ω => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, hX]
  refine ⟨fun N ω => ?_, ?_, ?_, fun N R hR hRy => ?_⟩
  · simp only [ξ, a, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases h0 : v N ω ⬝ᵥ v N ω = 0
    · have : v N ω = 0 := Explore.dot_self_zero h0
      simp [this]
    · rw [div_mul_cancel₀ _ h0, dotProduct_comm, sub_self]
  · have := h2 0 0
    simp only [hA] at this
    simpa using this
  · have := h3 0 0
    simp only [hXX] at this
    refine (iff_of_eq ?_).1 this
    congr 1
    · funext N ω; rw [div_eq_inv_mul]
    · rw [hSV]; ring
  · have hr := h4 N (fun Y => R fun i => Y i 0) (hR.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply 0).comp (measurable_pi_apply i)))
      (fun Y => ⟨(hRy _).1, by
        ext i j; fin_cases j
        have := congrFun (hRy fun i => Y i 0).2 i
        rw [Matrix.mul_apply]; exact this⟩)
    have hPV : Measurable fun ω => (V N ω, Pm N ω) := (a1 N).2.prodMk (a1 N).1
    have hT := Measurable.comp (g := Tq (N := N) (k := 1)) (f := fun ω => (V N ω, Pm N ω)) measurable_Tq hPV
    have hT1 : Measurable fun ω => Tq (V N ω, Pm N ω) := hT
    have hRm : Measurable fun ω => R (v N ω) * (Tq (V N ω, Pm N ω)).2.2.2 := measurable_mm (hR.comp (hmeas N).2) (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT1)))
    have hT2 : Measurable fun ω => ((Tq (V N ω, Pm N ω)).1, (Tq (V N ω, Pm N ω)).2.1, (Tq (V N ω, Pm N ω)).2.2.1, R (v N ω) * (Tq (V N ω, Pm N ω)).2.2.2) :=
      Measurable.prodMk (measurable_fst.comp hT1) (Measurable.prodMk (measurable_fst.comp (measurable_snd.comp hT1))
        (Measurable.prodMk (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hT1))) hRm))
    have hr3 := push_Sq hT2 hT1 hr
    have f1 : (fun ω => Sq (Tq (V N ω, Pm N ω))) = fun ω => (v N ω, a N ω, √(ξ N ω ⬝ᵥ ξ N ω), ξ N ω) :=
      funext fun ω => Prod.ext rfl (Prod.ext (hA N ω) (Prod.ext (congrArg Real.sqrt (hXX N ω)) (funext fun i => hX N ω i)))
    have f2 : (fun ω => Sq ((Tq (V N ω, Pm N ω)).1, (Tq (V N ω, Pm N ω)).2.1, (Tq (V N ω, Pm N ω)).2.2.1, R (v N ω) * (Tq (V N ω, Pm N ω)).2.2.2)) =
        fun ω => (v N ω, a N ω, √(ξ N ω ⬝ᵥ ξ N ω), R (v N ω) *ᵥ ξ N ω) := by
      funext ω
      refine Prod.ext rfl (Prod.ext (hA N ω) (Prod.ext (congrArg Real.sqrt (hXX N ω)) (funext fun i => ?_)))
      change (R (v N ω) * Xf (Pm N ω) (V N ω)) i 0 = _
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (hX N ω j)
    rw [f1, f2] at hr3
    exact hr3

end GaussianComparison.Attention
