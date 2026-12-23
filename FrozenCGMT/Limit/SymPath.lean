/-
Paper III, `sec:matrix`: the symmetric path identity `thm:sympath` and its consequences `cor:kbounds`, `prop:cone`.

**Status: complete.** `thm_sympath`, `cor_kbounds` (modulo `SyncFact`) and `prop_cone` (`k = 1`, or modulo
`SyncFact`) are proved; the general forms `thm_sympath'`, `cor_kbounds'` take `k = 1 ∨ SyncFact`.

The proof follows the paper: Paper II's Steps 1–5 (nets, outer perturbation, Ghirlanda–Guerra identities,
symmetrization) with Paper II's interpolation replaced by `thm_path`. The Ghirlanda–Guerra identities and the
synchronization step are used at each fixed time `t` of the path (`mgordon_step4` with `μ` the law of the
perturbation coefficients only); the skew term is then integrated over `t` by dominated convergence.

* *The perturbation.* Paper II's `Y_u = Σ_θ 2^{-(θ+1)} u_θ B_θ g` has variance `Σ_θ 4^{-(θ+1)} u_θ² ≤ 4/3`. The
  statement asks for a centred Gaussian of variance at most `1` under `E_u`, so we use `½ Y_u + c_u z`, with `z` a
  standard Gaussian shared by all `R` and `c_u² = 1 − ¼ Var Y_u`. The shared term shifts the field by a constant,
  which changes no Gibbs average (`avgPair_add_const`), and every marginal is exactly `N(0, 1)`.
-/
import FrozenCGMT.Limit.Transport

open Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open FrozenCGMT.Static FrozenCGMT.Gauss

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-! ### Gibbs averages are invariant under constant shifts -/

section Shift

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [Nonempty IL] [Nonempty IR]

lemma lz_add_const (β : ℝ) (H : IL × IR → ℝ) (c : ℝ) (R : IR) :
    lz β (fun x => H x + c) R = lz β H R + β * c := by
  unfold lz
  have : ∀ L, exp (β * (H (L, R) + c)) = exp (β * H (L, R)) * exp (β * c) := fun L => by
    rw [← exp_add]; ring_nf
  simp_rw [this, ← Finset.sum_mul]
  rw [log_mul (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne' (exp_pos _).ne', log_exp]

lemma om_add_const (β : ℝ) (H : IL × IR → ℝ) (c : ℝ) (R : IR) (L : IL) :
    om β (fun x => H x + c) R L = om β H R L := by
  unfold om; rw [lz_add_const]; ring_nf

lemma lo_add_const (β m : ℝ) (H : IL × IR → ℝ) (c : ℝ) :
    lo β m (fun x => H x + c) = lo β m H - m * (β * c) := by
  unfold lo
  have : ∀ R, exp (-m * lz β (fun x => H x + c) R) = exp (-m * lz β H R) * exp (-m * (β * c)) := fun R => by
    rw [lz_add_const, ← exp_add]; ring_nf
  simp_rw [this, ← Finset.sum_mul]
  rw [log_mul (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne' (exp_pos _).ne', log_exp]
  ring

lemma pw_add_const (β m : ℝ) (H : IL × IR → ℝ) (c : ℝ) (R : IR) :
    pw β m (fun x => H x + c) R = pw β m H R := by
  unfold pw; rw [lz_add_const, lo_add_const]; ring_nf

lemma wt_add_const (β m : ℝ) (H : IL × IR → ℝ) (c : ℝ) (x : IL × IR) :
    wt β m (fun x => H x + c) x = wt β m H x := by
  unfold wt; rw [pw_add_const, om_add_const]

/-- Adding a constant to the field changes no two-replica average. -/
lemma avgPair_add_const (β m : ℝ) (H : IL × IR → ℝ) (c : ℝ) (D : IL × IR → IL × IR → ℝ) :
    avgPair β m (fun x => H x + c) D = avgPair β m H D := by
  unfold avgPair; simp_rw [wt_add_const]

end Shift

/-! ### Laws of linear functionals of a standard Gaussian vector -/

section Law

/-- A linear functional `∑ wᵢ yᵢ` of a standard Gaussian vector is `N(0, ∑ wᵢ²)`. -/
lemma map_lin_gaussPi {D : ℕ} (w : Fin D → ℝ) :
    (gaussPi D).map (fun y => ∑ i, w i * y i) = gaussianReal 0 (∑ i, w i ^ 2).toNNReal := by
  have hm : Measurable (fun y : Fin D → ℝ => ∑ i, w i * y i) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have : IsProbabilityMeasure ((gaussPi D).map (fun y => ∑ i, w i * y i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have e : ∀ y : Fin D → ℝ, Complex.exp (↑ξ * ↑(∑ i, w i * y i) * Complex.I) =
      Complex.exp ((∑ i, (ξ * w i) * y i : ℝ) * Complex.I) := fun y => by
    congr 2; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  have := integral_exp_lin_gaussV (E := Fin D) 1 (fun i => ξ * w i)
  simp only [NNReal.coe_one, one_mul] at this
  rw [show (gaussPi D) = (gaussV (E := Fin D) 1 : Measure (Fin D → ℝ)) from rfl, this]
  rw [Real.coe_toNNReal _ (by positivity)]
  congr 1
  push_cast
  simp_rw [mul_pow, ← Finset.mul_sum]
  ring

/-- A mixture of copies of one law is that law. -/
lemma map_prod_eq_of_ae {V W : Type*} [MeasurableSpace V] [MeasurableSpace W] (ν : Measure V) (P : Measure W)
    [IsProbabilityMeasure ν] [SFinite ν] [SFinite P] {F : V → W → ℝ} (hF : Measurable (Function.uncurry F))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ᵐ v ∂ν, P.map (F v) = μ) :
    (ν.prod P).map (Function.uncurry F) = μ := by
  ext S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS)]
  have hv : ∀ᵐ v ∂ν, P (Prod.mk v ⁻¹' (Function.uncurry F ⁻¹' S)) = μ S := by
    filter_upwards [h] with v hv
    rw [← hv, Measure.map_apply (show Measurable (F v) from hF.comp measurable_prodMk_left) hS]
    rfl
  rw [lintegral_congr_ae hv, lintegral_const, measure_univ, mul_one]

end Law

/-! ### The perturbation of the statement -/

section Pert

variable {b T N : ℕ}

/-- `B_θ` with an extra zero column, for the shared variable `z`. -/
def Bpad (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (θ : Fin T) : Matrix (Fin b) (Fin (N + 1 + 1)) ℝ :=
  Matrix.of fun R c => Fin.lastCases 0 (fun c' => Bθ θ R c') c

lemma Bpad_last (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (θ : Fin T) (R : Fin b) :
    Bpad Bθ θ R (Fin.last _) = 0 := by simp [Bpad]

lemma Bpad_castSucc (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (θ : Fin T) (R : Fin b) (c : Fin (N + 1)) :
    Bpad Bθ θ R (Fin.castSucc c) = Bθ θ R c := by simp [Bpad]

lemma Bpad_mul (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (θ θ' : Fin T) :
    Bpad Bθ θ * (Bpad Bθ θ')ᵀ = Bθ θ * (Bθ θ')ᵀ := by
  ext R R'
  simp only [Matrix.mul_apply, transpose_apply]
  rw [Fin.sum_univ_castSucc]
  simp [Bpad_last, Bpad_castSucc]

lemma pertCov_pad {Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ} {K : Fin T → Fin b → Fin b → ℝ}
    (hB : PertCov Bθ K) : PertCov (Bpad Bθ) K where
  indep θ θ' h := by rw [Bpad_mul]; exact hB.indep θ θ' h
  cov θ := by rw [Bpad_mul]; exact hB.cov θ
  bdd := hB.bdd
  diag := hB.diag

/-- The variance of `Y_u(R)`, `Σ_θ (2^{-(θ+1)} u_θ)² κ_θ` (with `κ_θ` the diagonal of `K_θ`). -/
def vY (κ : Fin T → ℝ) (u : Fin T → ℝ) : ℝ := ∑ θ : Fin T, ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ) ^ 2 * κ θ

/-- The coefficient of the shared variable, `c_u = (1 − ¼ Var Y_u)^{1/2}`. -/
def cz (κ : Fin T → ℝ) (u : Fin T → ℝ) : ℝ := √(1 - vY κ u / 4)

/-- The coefficient matrix of `Y_u`, `Σ_θ 2^{-(θ+1)} u_θ B_θ`. -/
def Amat (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (u : Fin T → ℝ) : Matrix (Fin b) (Fin (N + 1)) ℝ :=
  ∑ θ : Fin T, ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ) • Bθ θ

lemma Yu_eq_Amat (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (u : Fin T → ℝ) (y : Fin (N + 1) → ℝ) (R : Fin b) :
    Yu Bθ u y R = ∑ c, Amat Bθ u R c * y c := by
  simp only [Yu, Amat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => by ring

lemma Amat_row_sq {Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ} {K : Fin T → Fin b → Fin b → ℝ}
    (hB : PertCov Bθ K) {κ : Fin T → ℝ} (hκ : ∀ θ R, K θ R R = κ θ) (u : Fin T → ℝ) (R : Fin b) :
    ∑ c, Amat Bθ u R c ^ 2 = vY κ u := by
  have h2 : Amat Bθ u * (Amat Bθ u)ᵀ = ∑ θ : Fin T, ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ) ^ 2 • Matrix.of (K θ) := by
    simp only [Amat, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_eq_single θ (fun θ' _ h => by rw [hB.indep θ' θ h]; simp) (by simp), hB.cov θ, smul_smul, pow_two]
  have h3 := congrFun (congrFun h2 R) R
  simp only [Matrix.mul_apply, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, hκ] at h3
  rw [vY, ← h3]
  exact Finset.sum_congr rfl fun c _ => pow_two _

lemma Amat_pad_last (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (u : Fin T → ℝ) (R : Fin b) :
    Amat (Bpad Bθ) u R (Fin.last _) = 0 := by
  simp [Amat, Matrix.sum_apply, Bpad_last]

/-- The row of coefficients of the statement's `Y_u(R)` in the Gaussian vector `(g, z)`. -/
def Yrow (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (κ : Fin T → ℝ) (u : Fin T → ℝ) (R : Fin b)
    (c : Fin (N + 1 + 1)) : ℝ :=
  (1 / 2) * Amat (Bpad Bθ) u R c + if c = Fin.last _ then cz κ u else 0

lemma Yrow_sq {Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ} {K : Fin T → Fin b → Fin b → ℝ}
    (hB : PertCov Bθ K) {κ : Fin T → ℝ} (hκ : ∀ θ R, K θ R R = κ θ) {u : Fin T → ℝ} (hu : vY κ u ≤ 4)
    (R : Fin b) : ∑ c, Yrow Bθ κ u R c ^ 2 = 1 := by
  have hA := Amat_row_sq (pertCov_pad hB) hκ u R
  have hl := Amat_pad_last Bθ u R
  rw [Fin.sum_univ_castSucc] at hA ⊢
  rw [hl] at hA
  have e1 : ∀ i : Fin (N + 1), Yrow Bθ κ u R (Fin.castSucc i) = (1 / 2) * Amat (Bpad Bθ) u R (Fin.castSucc i) :=
    fun i => by simp [Yrow, Fin.castSucc_ne_last]
  have e2 : Yrow Bθ κ u R (Fin.last _) = cz κ u := by simp [Yrow, hl]
  simp_rw [e1, e2]
  rw [cz, Real.sq_sqrt (by linarith)]
  have : ∑ i : Fin (N + 1), ((1 / 2) * Amat (Bpad Bθ) u R (Fin.castSucc i)) ^ 2 =
      (1 / 4) * ∑ i : Fin (N + 1), Amat (Bpad Bθ) u R (Fin.castSucc i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  have hA' : ∑ i : Fin (N + 1), Amat (Bpad Bθ) u R (Fin.castSucc i) ^ 2 = vY κ u := by
    simpa using hA
  rw [hA']; ring

/-- `vY ≤ 4/3` for `u ∈ [1,2]^T`. -/
lemma vY_le {K : Fin T → Fin b → Fin b → ℝ} {κ : Fin T → ℝ} (hbd : ∀ θ R R', |K θ R R'| ≤ 1) (R0 : Fin b)
    (hκ : ∀ θ R, K θ R R = κ θ) {u : Fin T → ℝ} (hu : ∀ θ, u θ ∈ Icc (1 : ℝ) 2) : vY κ u ≤ 4 := by
  have hκ1 : ∀ θ, κ θ ≤ 1 := fun θ => by rw [← hκ θ R0]; exact (le_abs_self _).trans (hbd θ R0 R0)
  have hterm : ∀ θ : Fin T, ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ) ^ 2 * κ θ ≤ 4 * ((4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1)) := by
    intro θ
    have hu2 : u θ ^ 2 ≤ 4 := by nlinarith [(hu θ).1, (hu θ).2]
    have e : ((2 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ) ^ 2 = (4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm ((θ : ℕ) + 1) 2, pow_mul]; norm_num
    rw [e]
    have hp : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) := by positivity
    have hκ0 : κ θ ≤ 1 := hκ1 θ
    by_cases h0 : κ θ ≤ 0
    · nlinarith [sq_nonneg (u θ)]
    · push Not at h0
      calc (4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * u θ ^ 2 * κ θ ≤ (4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) * 4 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hu2 hp) hκ0 h0.le (by positivity)
        _ = 4 * ((4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1)) := by ring
  calc vY κ u ≤ ∑ θ : Fin T, 4 * ((4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1)) := Finset.sum_le_sum fun θ _ => hterm θ
    _ ≤ 4 := by
      rw [← Finset.mul_sum]
      have : ∑ θ : Fin T, (4 : ℝ)⁻¹ ^ ((θ : ℕ) + 1) ≤ 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (4 : ℝ)⁻¹ ^ (i + 1)) T]
        have h := geom_sum_Ico_le_of_lt_one (x := (4 : ℝ)⁻¹) (m := 1) (n := T + 1) (by norm_num) (by norm_num)
        rw [Finset.sum_Ico_eq_sum_range] at h
        simp only [Nat.add_sub_cancel] at h
        have e : ∀ i, (4 : ℝ)⁻¹ ^ (1 + i) = (4 : ℝ)⁻¹ ^ (i + 1) := fun i => by rw [add_comm]
        simp_rw [e] at h
        refine h.trans ?_
        norm_num
      linarith

end Pert

section PertLaw

variable {b T N p k : ℕ}

/-- The law of the perturbation coefficients `u ∼ U[1,2]^ℕ`. -/
abbrev nuU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => unif12

/-- The perturbation parameters `(u, (g, z))` and their law. -/
abbrev PU (N : ℕ) : Measure ((ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ)) := nuU.prod (gaussPi (N + 1 + 1))

lemma ae_nuU (T : ℕ) : ∀ᵐ v ∂nuU, ∀ θ : Fin T, rT T v θ ∈ Icc (1 : ℝ) 2 := by
  have h := ae_unifU T
  rw [← infinitePi_map_fin T] at h
  exact ae_of_ae_map (measurable_pi_iff.2 fun i => measurable_pi_apply _).aemeasurable h

lemma continuous_Yrow (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (κ : Fin T → ℝ) (R : Fin b)
    (c : Fin (N + 1 + 1)) : Continuous fun u : Fin T → ℝ => Yrow Bθ κ u R c := by
  unfold Yrow Amat cz vY
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> fun_prop

open Classical in
/-- The statement's perturbation `Y_u(R)`: `½ Y_u(i) + c_u z` at the net point `R = N_R(i)`, and `z` elsewhere. -/
def Yst [NeZero b] (NR : Fin b → Mat p k) (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (κ : Fin T → ℝ)
    (u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ)) (R : Mat p k) : ℝ :=
  if R ∈ range NR then ∑ c, Yrow Bθ κ (rT T u.1) (Function.invFun NR R) c * u.2 c else u.2 (Fin.last _)

lemma Yst_net [NeZero b] {NR : Fin b → Mat p k} (hinj : Function.Injective NR) (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ)
    (κ : Fin T → ℝ) (u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ)) (i : Fin b) :
    Yst NR Bθ κ u (NR i) = ∑ c, Yrow Bθ κ (rT T u.1) i c * u.2 c := by
  unfold Yst
  rw [if_pos (mem_range_self i), Function.leftInverse_invFun hinj i]

lemma Yst_net_eq [NeZero b] {NR : Fin b → Mat p k} (hinj : Function.Injective NR) (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ)
    (κ : Fin T → ℝ) (u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ)) (i : Fin b) :
    Yst NR Bθ κ u (NR i) = (1 / 2) * Yu (Bpad Bθ) (rT T u.1) u.2 i + cz κ (rT T u.1) * u.2 (Fin.last _) := by
  rw [Yst_net hinj, Yu_eq_Amat, Finset.mul_sum]
  simp only [Yrow, add_mul, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => by ring
  · simp [ite_mul]

lemma measurable_Yst_R [NeZero b] (NR : Fin b → Mat p k) (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (κ : Fin T → ℝ)
    (R : Mat p k) : Measurable fun u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ) => Yst NR Bθ κ u R := by
  unfold Yst
  split_ifs
  · refine Finset.measurable_sum _ fun c _ => ?_
    exact (((continuous_Yrow Bθ κ _ c).comp (continuous_rT T)).measurable.comp measurable_fst).mul
      ((measurable_pi_apply c).comp measurable_snd)
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Every `Y_u(R)` is standard Gaussian under the law of the perturbation. -/
lemma law_Yst {K : Fin T → Fin b → Fin b → ℝ} {Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ} (hB : PertCov Bθ K)
    {κ : Fin T → ℝ} (hκ : ∀ θ R, K θ R R = κ θ) (NR : Fin b → Mat p k) [NeZero b] (R : Mat p k) :
    (PU N).map (fun u => Yst NR Bθ κ u R) = gaussianReal 0 1 := by
  have hm := measurable_Yst_R NR Bθ κ R
  have e1 : (fun u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ) => Yst NR Bθ κ u R) =
      Function.uncurry fun v y => Yst NR Bθ κ (v, y) R := rfl
  rw [e1]
  refine map_prod_eq_of_ae nuU (gaussPi (N + 1 + 1)) (by rw [← e1]; exact hm) _ ?_
  classical
  by_cases hR : R ∈ range NR
  · filter_upwards [ae_nuU T] with v hv
    have e : (fun y => Yst NR Bθ κ (v, y) R) =
        fun y => ∑ c, Yrow Bθ κ (rT T v) (Function.invFun NR R) c * y c := by
      funext y; simp [Yst, hR]
    rw [e, map_lin_gaussPi, Yrow_sq hB hκ (vY_le hB.bdd 0 hκ hv)]
    simp
  · refine Eventually.of_forall fun v => ?_
    have e : (fun y => Yst NR Bθ κ (v, y) R) = fun y => ∑ c, (Pi.single (Fin.last _) 1 : Fin (N + 1 + 1) → ℝ) c * y c := by
      funext y; simp [Yst, hR, Pi.single_apply]
    rw [e, map_lin_gaussPi]
    simp [Pi.single_apply]

/-- `E_u max_i |Y_u(N_R(i))| ≤ √(2 log(2b))`. -/
lemma integral_max_Yst_le {K : Fin T → Fin b → Fin b → ℝ} {Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ}
    (hB : PertCov Bθ K) {κ : Fin T → ℝ} (hκ : ∀ θ R, K θ R R = κ θ) {NR : Fin b → Mat p k}
    (hinj : Function.Injective NR) [NeZero b] :
    Integrable (fun u => Finset.univ.sup' Finset.univ_nonempty fun i : Fin b => |Yst NR Bθ κ u (NR i)|) (PU N) ∧
    ∫ u, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin b => |Yst NR Bθ κ u (NR i)|) ∂(PU N) ≤
      √(2 * log (2 * b)) := by
  set Mx := fun u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ) =>
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin b => |Yst NR Bθ κ u (NR i)|
  have hmi : ∀ i, Measurable fun u => |Yst NR Bθ κ u (NR i)| := fun i => (measurable_Yst_R NR Bθ κ _).abs
  have hint1 : ∀ i, Integrable (fun u => |Yst NR Bθ κ u (NR i)|) (PU N) := fun i => by
    have h := law_Yst hB hκ NR (NR i)
    have hid : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable one_le_two).abs
    rw [← h] at hid
    exact (integrable_map_measure (by fun_prop) (measurable_Yst_R NR Bθ κ _).aemeasurable).1 hid
  have hMm : Measurable Mx := by
    have := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty fun i _ => hmi i
    convert this using 1
    funext u; simp only [Mx, Finset.sup'_apply]
  have hMint : Integrable Mx (PU N) := by
    refine (integrable_finsetSum Finset.univ fun i _ => hint1 i).mono' hMm.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans
      (Finset.le_sup' (fun i : Fin b => |Yst NR Bθ κ u (NR i)|) (Finset.mem_univ (0 : Fin b))))]
    exact Finset.sup'_le _ _ fun i _ => Finset.single_le_sum (f := fun i => |Yst NR Bθ κ u (NR i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨hMint, ?_⟩
  rw [integral_prod _ hMint]
  have hb : ∀ᵐ v ∂nuU, ∫ y, Mx (v, y) ∂(gaussPi (N + 1 + 1)) ≤ √(2 * log (2 * b)) := by
    filter_upwards [ae_nuU T] with v hv
    set A : Matrix (Fin b) (Fin (N + 1 + 1)) ℝ := Matrix.of fun i c => Yrow Bθ κ (rT T v) i c
    have hA : ∀ i, (A * Aᵀ) i i ≤ 1 ^ 2 := fun i => by
      have := Yrow_sq hB hκ (vY_le hB.bdd 0 hκ hv) i
      simp only [Matrix.mul_apply, transpose_apply, A, Matrix.of_apply, ← pow_two, this]; norm_num
    have hg := gauss_max_le A zero_le_one hA
    simp only [one_mul, Fintype.card_fin] at hg
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun y => ?_)) hg
    simp only [Mx, Yst_net hinj, A, mulVec, dotProduct, Matrix.of_apply]
  have hconst : ∫ v, √(2 * log (2 * b)) ∂nuU = √(2 * log (2 * b)) := by simp
  rw [← hconst]
  exact integral_mono_ae hMint.integral_prod_left (integrable_const _) hb

end PertLaw

/-! ### Values on finite nets, in law -/

section Values

variable {n p k a b : ℕ} [NeZero a] [NeZero b]

lemma mmSet_range (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (H : Mat n k → Mat p k → ℝ) :
    mmSet (Set.range NL) (Set.range NR) H = Vmm (fun x : Fin a × Fin b => H (NL x.1) (NR x.2)) := by
  have hsup : ∀ j : Fin b, sSup ((fun L => H L (NR j)) '' Set.range NL) =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin a => H (NL i) (NR j) := fun j => by
    apply le_antisymm
    · refine csSup_le ((Set.range_nonempty NL).image _) ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Finset.le_sup' (fun i : Fin a => H (NL i) (NR j)) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ => ?_
      exact le_csSup (Set.Finite.bddAbove ((Set.finite_range NL).image _)) ⟨NL i, ⟨i, rfl⟩, rfl⟩
  rw [mmSet, Vmm]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun j _ => ?_
    rw [← hsup j]
    exact csInf_le (Set.Finite.bddBelow ((Set.finite_range NR).image _)) ⟨NR j, ⟨j, rfl⟩, rfl⟩
  · refine le_csInf ((Set.range_nonempty NR).image _) ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change _ ≤ sSup ((fun L => H L (NR j)) '' Set.range NL)
    rw [hsup j]
    exact Finset.inf'_le (fun j : Fin b => Finset.univ.sup' Finset.univ_nonempty fun i : Fin a =>
      H (NL i) (NR j)) (Finset.mem_univ j)

/-- On finite nets, `E V₁ = E Vmm(ζ_{1,0} + f)` and `E V₀^{ÂÂᵀ} = E Vmm(ζ_{0,ÂÂᵀ} + f)`, with `ζ_{t,A}` of law
`N(0, C_{t,A})`. -/
lemma EVc_range_eq (hn : 0 < n) (hp : 0 < p) {QR At Bh : Matrix (Fin k) (Fin k) ℝ} (hBh : Bh * Bhᵀ = QR)
    (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) :
    EVc At Bh (Set.range NL) (Set.range NR) f 1 = EV1f NL NR QR (fun x => f (NL x.1) (NR x.2)) ∧
    EVc At Bh (Set.range NL) (Set.range NR) f 0 = EV0f NL NR QR (fun x => f (NL x.1) (NR x.2)) (At * Atᵀ) := by
  obtain ⟨N, A_mat, B_mat, hGR, hlaw⟩ := gaussRep_concrete (Ah := At) hn hp rfl hBh NL NR
  have hnr : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hpr : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  set f0 : Fin a × Fin b → ℝ := fun x => f (NL x.1) (NR x.2)
  have hV_cont : Continuous (fun ζ : Fin a × Fin b → ℝ => Vmm (ζ + f0)) :=
    (continuous_Vmm_of_continuous (F := fun H : Fin a × Fin b → ℝ => H) continuous_apply).comp
      (continuous_id.add continuous_const)
  have hZm : Measurable (fun ω : Noise n p k → ℝ => fun x : Fin a × Fin b => Zc (NL x.1) (NR x.2) ω) :=
    measurable_pi_iff.2 fun x => by
      simp only [Zc, trace_eq_linform]
      exact (Finset.measurable_sum _ fun e _ => measurable_const.mul (measurable_pi_apply (Sum.inl e))).const_mul _
  have hPm : Measurable (fun ω : Noise n p k → ℝ => fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω) :=
    measurable_pi_iff.2 fun x => by
      simp only [PsiC, PsiQ_eq]
      exact Finset.measurable_sum _ fun v _ => measurable_const.mul (measurable_pi_apply (Sum.inr v))
  have hJm : Measurable (fun ω : Noise n p k → ℝ =>
      ((fun x : Fin a × Fin b => Zc (NL x.1) (NR x.2) ω), (fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω))) :=
    hZm.prodMk hPm
  have hABm : Measurable (fun g : Fin (N + 1) → ℝ => (A_mat *ᵥ g, B_mat *ᵥ g)) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) (measurable_pi_iff.2 fun x => ?_)
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  constructor
  · have hAA : A_mat * A_matᵀ = CtA NL NR QR 1 0 := by
      ext x y
      rw [hGR.covZ x y]
      have h0 : ∀ M : Matrix (Fin k) (Fin k) ℝ, frob (0 : Matrix (Fin k) (Fin k) ℝ) M = 0 := fun M => by
        simp [frob]
      simp only [CtA, Matrix.of_apply, one_mul, sub_self, zero_mul, add_zero, ovL, ovR, cg,
        frob_smul_left, frob_smul_right, h0, mul_zero]
      field_simp
    have hlaw1 : (gaussV (E := Noise n p k) 1).map (fun ω => fun x : Fin a × Fin b => Zc (NL x.1) (NR x.2) ω) =
        gaussCov (CtA NL NR QR 1 0) := by
      have h1 := congrArg (Measure.map Prod.fst) hlaw.symm
      rw [Measure.map_map measurable_fst hJm, Measure.map_map measurable_fst hABm] at h1
      rw [show (fun ω : Noise n p k → ℝ => fun x : Fin a × Fin b => Zc (NL x.1) (NR x.2) ω) =
        Prod.fst ∘ (fun ω : Noise n p k → ℝ => ((fun x : Fin a × Fin b => Zc (NL x.1) (NR x.2) ω),
          (fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω))) from rfl, h1]
      exact gaussCov_eq_map_of_mul_transpose (by rw [← hAA]; exact gram_mul_transpose_psd A_mat) A_mat hAA
    rw [EVc, EV1f, ← hlaw1, integral_map hZm.aemeasurable hV_cont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show mmSet (range NL) (range NR) _ = _
    rw [mmSet_range]
    congr 1; funext x; simp [Hc, f0]
  · have hBB : B_mat * B_matᵀ = CtA NL NR QR 0 (At * Atᵀ) := by
      ext x y
      have h1 := hGR.covPsi x y
      have h2 : frob (At * Atᵀ) (ovR NR x y) = (p : ℝ)⁻¹ * frob (At * Atᵀ) ((NR x.2)ᵀ * NR y.2) := by
        simp only [ovR, cg, frob_smul_right]
      have h3 : frob (ovL NL x y) QR = (n : ℝ)⁻¹ * frob QR ((NL x.1)ᵀ * NL y.1) := by
        rw [frob_comm]; simp only [ovL, cg, frob_smul_right]
      simp only [CtA, Matrix.of_apply, zero_mul, zero_add, sub_zero, one_mul]
      rw [h1, h2, h3]
      field_simp
    have hlaw0 : (gaussV (E := Noise n p k) 1).map (fun ω => fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω) =
        gaussCov (CtA NL NR QR 0 (At * Atᵀ)) := by
      have h1 := congrArg (Measure.map Prod.snd) hlaw.symm
      rw [Measure.map_map measurable_snd hJm, Measure.map_map measurable_snd hABm] at h1
      rw [show (fun ω : Noise n p k → ℝ => fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω) =
        Prod.snd ∘ (fun ω : Noise n p k → ℝ => ((fun x : Fin a × Fin b => Zc (NL x.1) (NR x.2) ω),
          (fun x : Fin a × Fin b => PsiC At Bh (NL x.1) (NR x.2) ω))) from rfl, h1]
      exact gaussCov_eq_map_of_mul_transpose (by rw [← hBB]; exact gram_mul_transpose_psd B_mat) B_mat hBB
    rw [EVc, EV0f, ← hlaw0, integral_map hPm.aemeasurable hV_cont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show mmSet (range NL) (range NR) _ = _
    rw [mmSet_range]
    congr 1; funext x; simp [Hc, f0]

end Values

/-! ### Parametric continuity of Gaussian integrals -/

section ParamCont

/-- `(x, C) ↦ E F(x, ζ)`, `ζ ∼ N(0, C)`, is continuous on `X × {C ⪰ 0}` for `F` jointly continuous and bounded. -/
lemma continuousOn_integral_gaussCov_param {X ι : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [Fintype ι] [DecidableEq ι] {F : X → (ι → ℝ) → ℝ} (hFc : Continuous fun q : X × (ι → ℝ) => F q.1 q.2) {M : ℝ}
    (hFb : ∀ x z, |F x z| ≤ M) :
    ContinuousOn (fun q : X × Matrix ι ι ℝ => ∫ z, F q.1 z ∂gaussCov q.2) (univ ×ˢ {C | C.PosSemidef}) := by
  rw [continuousOn_iff_continuous_restrict]
  have : FirstCountableTopology (Matrix ι ι ℝ) := inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  refine SeqContinuous.continuous ?_
  intro u a hu
  have hu' : Tendsto (fun k => ((u k : X × Matrix ι ι ℝ))) atTop (𝓝 (a : X × Matrix ι ι ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hu
  have hu1 : Tendsto (fun k => (u k : X × Matrix ι ι ℝ).1) atTop (𝓝 (a : X × Matrix ι ι ℝ).1) :=
    (continuous_fst.tendsto _).comp hu'
  have hu2 : Tendsto (fun k => (u k : X × Matrix ι ι ℝ).2) atTop (𝓝 (a : X × Matrix ι ι ℝ).2) :=
    (continuous_snd.tendsto _).comp hu'
  have hpsd : ∀ k, ((u k : X × Matrix ι ι ℝ).2).PosSemidef := fun k => (u k).2.2
  have hpsda : ((a : X × Matrix ι ι ℝ).2).PosSemidef := a.2.2
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have htrace : Tendsto (fun k => trace ((u (φ k) : X × Matrix ι ι ℝ).2)) atTop
      (𝓝 (trace ((a : X × Matrix ι ι ℝ).2))) := by
    have hc : Continuous (fun X : Matrix ι ι ℝ => trace X) := by
      simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
    exact hc.continuousAt.tendsto.comp (hu2.comp hφ)
  obtain ⟨R0, hR0⟩ := htrace.isBoundedUnder_le
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hR0
  set R : ℝ := √(max (max R0 0) (Finset.sup' (Finset.range (N0 + 1)) (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero N0))
    fun k => trace ((u (φ k) : X × Matrix ι ι ℝ).2)))
  have hR_nn : 0 ≤ R := sqrt_nonneg _
  set Aseq : ℕ → Matrix ι ι ℝ := fun k => psdFactor (hpsd (φ k))
  have hA_mem : ∀ k, Aseq k ∈ Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Set.Icc (-R) R := by
    intro k i _ j _
    have htr_eq : ∑ i', ∑ j', (Aseq k i' j') ^ 2 = trace ((u (φ k) : X × Matrix ι ι ℝ).2) := by
      have hmul := psdFactor_mul_transpose (hpsd (φ k))
      rw [← hmul, Matrix.trace]
      refine Finset.sum_congr rfl fun i' _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun j' _ => pow_two (Aseq k i' j')
    have hsq_le : (Aseq k i j) ^ 2 ≤ trace ((u (φ k) : X × Matrix ι ι ℝ).2) := by
      rw [← htr_eq]
      have h1 : (Aseq k i j) ^ 2 ≤ ∑ j', (Aseq k i j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j', (Aseq k i j') ^ 2 ≤ ∑ i', ∑ j', (Aseq k i' j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact le_trans h1 h2
    have htr_le : trace ((u (φ k) : X × Matrix ι ι ℝ).2) ≤ R ^ 2 := by
      rw [sq_sqrt (by positivity)]
      by_cases hk : N0 ≤ k
      · exact le_trans (hN0 k hk) (le_trans (le_max_left _ _) (le_max_left _ _))
      · push Not at hk
        have hmem : k ∈ Finset.range (N0 + 1) := Finset.mem_range.2 (by omega)
        exact le_trans (Finset.le_sup' (fun m => trace ((u (φ m) : X × Matrix ι ι ℝ).2)) hmem) (le_max_right _ _)
    have habs : |Aseq k i j| ≤ R := by
      rw [← sqrt_sq_eq_abs, ← sqrt_sq hR_nn]
      exact sqrt_le_sqrt (le_trans hsq_le htr_le)
    exact abs_le.1 habs
  have hcomp : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Set.Icc (-R) R : Set (ι → ι → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hA_mem' : ∀ k, (fun i j => Aseq k i j) ∈
      (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι => Set.Icc (-R) R : Set (ι → ι → ℝ)) := hA_mem
  obtain ⟨A', _, ψ, hψ, hA_lim⟩ := hcomp.tendsto_subseq hA_mem'
  let A : Matrix ι ι ℝ := Matrix.of A'
  have hA_cov : A * Aᵀ = (a : X × Matrix ι ι ℝ).2 := by
    have hc_mul : Continuous (fun X : ι → ι → ℝ => Matrix.of X * (Matrix.of X)ᵀ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]; fun_prop
    have h1 : Tendsto (fun m => Matrix.of (Aseq (ψ m) : ι → ι → ℝ) * (Matrix.of (Aseq (ψ m) : ι → ι → ℝ))ᵀ)
        atTop (𝓝 (A * Aᵀ)) :=
      hc_mul.continuousAt.tendsto.comp hA_lim
    have h2 : Tendsto (fun m => (u (φ (ψ m)) : X × Matrix ι ι ℝ).2) atTop (𝓝 (a : X × Matrix ι ι ℝ).2) :=
      (hu2.comp hφ).comp hψ.tendsto_atTop
    have heq : (fun m => Matrix.of (Aseq (ψ m) : ι → ι → ℝ) * (Matrix.of (Aseq (ψ m) : ι → ι → ℝ))ᵀ) =
        fun m => (u (φ (ψ m)) : X × Matrix ι ι ℝ).2 :=
      funext fun m => psdFactor_mul_transpose (hpsd (φ (ψ m)))
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨ψ, ?_⟩
  have hlaw_a : gaussCov (a : X × Matrix ι ι ℝ).2 = (gaussV (E := ι) 1).map (fun g => A *ᵥ g) :=
    (gaussCov_eq_map_of_mul_transpose hpsda A hA_cov).symm
  have hcont_mv : ∀ X : Matrix ι ι ℝ, Continuous (fun g : ι → ℝ => X *ᵥ g) := fun X => by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hFx : ∀ x, Continuous (F x) := fun x => hFc.comp (continuous_const.prodMk continuous_id)
  have hx_lim : Tendsto (fun m => (u (φ (ψ m)) : X × Matrix ι ι ℝ).1) atTop (𝓝 (a : X × Matrix ι ι ℝ).1) :=
    (hu1.comp hφ).comp hψ.tendsto_atTop
  have hlim_int : Tendsto (fun m => ∫ g, F (u (φ (ψ m)) : X × Matrix ι ι ℝ).1 (Aseq (ψ m) *ᵥ g)
      ∂gaussV (E := ι) 1) atTop (𝓝 (∫ g, F (a : X × Matrix ι ι ℝ).1 (A *ᵥ g) ∂gaussV (E := ι) 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun m => ((hFx _).comp (hcont_mv _)).aestronglyMeasurable) (integrable_const M)
      (fun m => Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hFb _ _)
      (Eventually.of_forall fun g => ?_)
    have hmv : Continuous (fun X : Matrix ι ι ℝ => X *ᵥ g) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hpair : Tendsto (fun m => ((u (φ (ψ m)) : X × Matrix ι ι ℝ).1, Aseq (ψ m) *ᵥ g)) atTop
        (𝓝 ((a : X × Matrix ι ι ℝ).1, A *ᵥ g)) :=
      hx_lim.prodMk_nhds ((hmv.tendsto _).comp hA_lim)
    exact (hFc.tendsto _).comp hpair
  have hrhs : ∫ z, F (a : X × Matrix ι ι ℝ).1 z ∂gaussCov (a : X × Matrix ι ι ℝ).2 =
      ∫ g, F (a : X × Matrix ι ι ℝ).1 (A *ᵥ g) ∂gaussV (E := ι) 1 := by
    rw [hlaw_a, integral_map (hcont_mv A).aemeasurable (hFx _).aestronglyMeasurable]
  change Tendsto (fun m => ∫ z, F (u (φ (ψ m)) : X × Matrix ι ι ℝ).1 z ∂gaussCov (u (φ (ψ m)) : X × Matrix ι ι ℝ).2)
    atTop (𝓝 (∫ z, F (a : X × Matrix ι ι ℝ).1 z ∂gaussCov (a : X × Matrix ι ι ℝ).2))
  rw [hrhs]
  refine hlim_int.congr fun m => ?_
  rw [gaussCov_eq_map_psdFactor (hpsd (φ (ψ m))),
    integral_map (hcont_mv _).aemeasurable (hFx _).aestronglyMeasurable]

end ParamCont

/-! ### The path `A(t)` and the covariance `C_t` -/

section PathUtil

variable {k : ℕ}

lemma continuous_Apath {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) : Continuous (Apath Λ) := by
  obtain ⟨BΛ, hBΛ⟩ := hΛ.bdd
  set B0 : ℝ := max BΛ 0
  have hB0_nn : 0 ≤ B0 := le_max_right _ _
  have hΛ_le : ∀ s a b, |Λ s a b| ≤ B0 := fun s a b => le_trans (hBΛ s a b) (le_max_left _ _)
  have hΛ_meas : ∀ a b, Measurable (fun s => Λ s a b) := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hΛ.meas)
  have hΛ_int : ∀ a b (u v : ℝ), IntervalIntegrable (fun s => Λ s a b) volume u v := fun a b u v =>
    (intervalIntegrable_const (c := B0)).mono_fun' (hΛ_meas a b).aestronglyMeasurable
      (Eventually.of_forall fun s => by dsimp only; rw [Real.norm_eq_abs]; exact hΛ_le s a b)
  have hApath_sub : ∀ u v a b, Apath Λ v a b - Apath Λ u a b = - ∫ s in u..v, Λ s a b := fun u v a b => by
    simp only [Apath, Matrix.of_apply]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hΛ_int a b u v) (hΛ_int a b v 1)
    linarith
  refine continuous_pi fun a => continuous_pi fun b => ?_
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (B0 + 1), div_pos hε (by linarith), fun s hs => ?_⟩
  rw [Real.dist_eq, hApath_sub t s a b, abs_neg]
  have hle : |∫ r in t..s, Λ r a b| ≤ B0 * |s - t| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (C := B0)
      fun r _ => by rw [Real.norm_eq_abs]; exact hΛ_le r a b
  rw [Real.dist_eq] at hs
  have hlt : B0 * |s - t| < (B0 + 1) * (ε / (B0 + 1)) := by nlinarith [abs_nonneg (s - t), hB0_nn, hs]
  have heq : (B0 + 1) * (ε / (B0 + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith

lemma abs_Apath_le {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} {lam0 : ℝ} (hl : ∀ t a b, |Λ t a b| ≤ lam0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (a b : Fin k) : |Apath Λ t a b| ≤ lam0 := by
  simp only [Apath, Matrix.of_apply]
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := lam0)
    fun r _ => by rw [Real.norm_eq_abs]; exact hl r a b).trans ?_
  have h0 : 0 ≤ lam0 := (abs_nonneg _).trans (hl 0 a b)
  have : |1 - t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  nlinarith

/-- `t ↦ C_{t, A(t)}` is continuous. -/
lemma continuous_CtA_path {n p a b : ℕ} (NL : Fin a → Mat n k) (NR : Fin b → Mat p k)
    (QR : Matrix (Fin k) (Fin k) ℝ) {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) :
    Continuous fun t => CtA NL NR QR t (Apath Λ t) := by
  have hA := continuous_Apath hΛ
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [CtA, Matrix.of_apply, frob]
  have hA_ent : ∀ a b, Continuous (fun t => Apath Λ t a b) := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hA)
  fun_prop

/-- The clamp `t ↦ min(max(t, 0), 1)`. -/
def clamp01 (t : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)

lemma continuous_clamp01 : Continuous clamp01 := continuous_subtypeVal.comp continuous_projIcc

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2

lemma clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, Set.projIcc_of_mem _ ht]

end PathUtil

lemma isProb_gaussCov {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    IsProbabilityMeasure (gaussCov C) := by
  rw [gaussCov_eq_map_psdFactor hC]
  have hcont_f : Continuous (fun g : ι → ℝ => psdFactor hC *ᵥ g) := by
    refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-! ### Two-replica averages as functions of the perturbation values -/

section PhiD

variable {n p k a b : ℕ} [NeZero a] [NeZero b]

/-- `E⟨D⟩` for the field `ζ + f − τ y/β` (`y` the values of the perturbation on the outer net), `ζ ∼ N(0, C)`. -/
def PhiD (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    (D : Fin a × Fin b → Fin a × Fin b → ℝ) (y : Fin b → ℝ) (C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ) : ℝ :=
  ∫ ζ, avgPair β 1 (fun x => ζ x + f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1)) D ∂gaussCov C

lemma pertPairE_eq_PhiD (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ)
    (f : Mat n k → Mat p k → ℝ) (β τ t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (Y : Mat p k → ℝ)
    (D : Fin a × Fin b → Fin a × Fin b → ℝ) :
    pertPairE NL NR QR f β 1 τ t A Y D = PhiD NL NR f β τ D (fun i => Y (NR i)) (CtA NL NR QR t A) := rfl

/-- The bound `Σ|D|`. -/
def Dbd (D : Fin a × Fin b → Fin a × Fin b → ℝ) : ℝ := ∑ x, ∑ y, |D x y|

lemma abs_D_le_Dbd (D : Fin a × Fin b → Fin a × Fin b → ℝ) (x y : Fin a × Fin b) : |D x y| ≤ Dbd D :=
  (Finset.single_le_sum (f := fun y => |D x y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, |D x y|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ x))

lemma continuous_avgPair_field (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ)
    (β τ : ℝ) (D : Fin a × Fin b → Fin a × Fin b → ℝ) :
    Continuous fun q : (Fin b → ℝ) × (Fin a × Fin b → ℝ) =>
      avgPair β 1 (fun x => q.2 x + f (NL x.1) (NR x.2) - τ * q.1 x.2 / (β * 1)) D := by
  refine (continuous_avgPair β 1 D).comp (continuous_pi fun x => ?_)
  exact (((continuous_apply x).comp continuous_snd).add continuous_const).sub
    ((continuous_const.mul ((continuous_apply x.2).comp continuous_fst)).div_const _)

lemma abs_PhiD_le (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    (D : Fin a × Fin b → Fin a × Fin b → ℝ) (y : Fin b → ℝ) {C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ}
    (hC : C.PosSemidef) : |PhiD NL NR f β τ D y C| ≤ Dbd D := by
  haveI := isProb_gaussCov hC
  unfold PhiD
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Dbd D) (Eventually.of_forall fun ζ => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  exact abs_avgPair_le_of β 1 (abs_D_le_Dbd D) _

/-- `(y, t) ↦ E⟨D⟩_{t, A(t)}` with `t` clamped to `[0,1]`: continuous. -/
lemma continuous_PhiD_path {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ) (D : Fin a × Fin b → Fin a × Fin b → ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) :
    Continuous fun q : (Fin b → ℝ) × ℝ =>
      PhiD NL NR f β τ D q.1 (CtA NL NR QR (clamp01 q.2) (Apath Λ (clamp01 q.2))) := by
  have h := continuousOn_integral_gaussCov_param (X := Fin b → ℝ) (ι := Fin a × Fin b)
    (F := fun y ζ => avgPair β 1 (fun x => ζ x + f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1)) D)
    (continuous_avgPair_field NL NR f β τ D) (M := Dbd D)
    (fun y ζ => abs_avgPair_le_of β 1 (abs_D_le_Dbd D) _)
  set g : (Fin b → ℝ) × ℝ → (Fin b → ℝ) × Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ :=
    fun q => (q.1, CtA NL NR QR (clamp01 q.2) (Apath Λ (clamp01 q.2))) with hg_def
  have hg : Continuous g := continuous_fst.prodMk
    ((continuous_CtA_path NL NR QR hΛ).comp (continuous_clamp01.comp continuous_snd))
  have hmem : ∀ q, g q ∈ (univ : Set (Fin b → ℝ)) ×ˢ {C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ | C.PosSemidef} :=
    fun q => ⟨mem_univ _, CtA_posSemidef hS (clamp01_mem _) (hΛ.psd _ (clamp01_mem _))⟩
  refine (h.comp_continuous hg hmem).congr fun q => ?_
  simp only [Function.comp_apply, g]
  rfl

end PhiD

/-! ### `lem:gg` at a fixed time -/

section GGTime

variable {k p : ℕ} {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL]
  [Nonempty IR] {N N' T : ℕ}

/-- `gg_fixed` with `u` the first `T` coordinates of `U[1,2]^ℕ`. -/
theorem gg_fixed_nu {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hAB : A * Bᵀ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ x, (A * Aᵀ) x x + (B * Bᵀ) x x ≤ ρ ^ 2) {Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ}
    {K : Fin T → IR → IR → ℝ} (hB : PertCov Bθ K) (f0 : IL × IR → ℝ) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (θ : Fin T) {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → IR) → ℝ)
    (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    ∫ v, |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ (rT T v) t z) s Φ (K θ)| ∂nuU ≤
      22 * 2 ^ ((θ : ℕ) + 1) * (1 + √(β * ρ + 2 * τ)) / τ := by
  have hDc2 : Continuous fun q : (Fin T → ℝ) × ℝ =>
      |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ q.1 q.2 z) s Φ (K θ)| :=
    (continuous_ggDefect_Gw A B Bθ f0 β τ s Φ (K θ)).abs
  have hDc : Continuous fun u : Fin T → ℝ =>
      |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ u t z) s Φ (K θ)| := by
    have h3 := hDc2.comp (continuous_id.prodMk continuous_const : Continuous fun u : Fin T → ℝ => (u, t))
    exact h3
  have hm : ∫ v, |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ (rT T v) t z) s Φ (K θ)| ∂nuU =
      ∫ u, |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ u t z) s Φ (K θ)| ∂(unifU T) := by
    rw [← infinitePi_map_fin T, integral_map (continuous_rT T).measurable.aemeasurable hDc.aestronglyMeasurable]
  rw [hm]
  exact gg_fixed hAB hρ hrow hB f0 hβ hτ ht θ hs Φ hΦ

/-- `gg_slot` at a fixed time. -/
theorem gg_slot_t {QR : Matrix (Fin k) (Fin k) ℝ} (hp : 0 < p) {Rc : IR → Mat p k}
    (hR : ∀ x, OnShell (p : ℝ) QR (Rc x)) {A B : Matrix (IL × IR) (Fin (N + 1)) ℝ} (hAB : A * Bᵀ = 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hrow : ∀ x, (A * Aᵀ) x x + (B * Bᵀ) x x ≤ ρ ^ 2) {Bθ : Fin T → Matrix IR (Fin (N' + 1)) ℝ}
    (hB : PertCov Bθ (fun i => Kslot QR Rc i)) (f0 : IL × IR → ℝ) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {s : ℕ} (hs : 2 ≤ s) (Φ : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ) (hΦ : ∀ w, |Φ w| ≤ 1)
    {q r : ℕ} {lam : Fin r → Fin k → ℚ} {ns : Fin r → ℕ} {i : ℕ} (hi : i < T)
    (hθ : thetaEnum k i = ⟨(q, r), (lam, ns)⟩) :
    ∫ v, |ggDefectOv ((gaussPi (N + 1)).prod (gaussPi (N' + 1)))
        (fun z => Gw A B Bθ f0 β τ (rT T v) t z) Rc s Φ (covMono q (fun i a => (lam i a : ℝ)) ns)| ∂nuU ≤
      |covθ (thetaEnum k i) QR| * (22 * 2 ^ (i + 1) * (1 + √(β * ρ + 2 * τ)) / τ) := by
  set c := if 0 < covθ (thetaEnum k i) QR then covθ (thetaEnum k i) QR else 0
  have hc : |c| ≤ |covθ (thetaEnum k i) QR| := by
    simp only [c]; split_ifs <;> simp
  have hcov : (fun x y : IR => covMono q (fun i a => (lam i a : ℝ)) ns (cg (p : ℝ) (Rc x) (Rc y))) =
      fun x y => c * Kslot QR Rc i x y := by
    funext x y
    have := covθ_eq_Kslot hp hR i x y
    simp only [c]
    rw [← this, hθ]
    rfl
  have e : ∀ v : ℕ → ℝ, |ggDefectOv ((gaussPi (N + 1)).prod (gaussPi (N' + 1)))
      (fun z => Gw A B Bθ f0 β τ (rT T v) t z) Rc s Φ (covMono q (fun i a => (lam i a : ℝ)) ns)| =
      |c| * |ggDefect (gaussPi (N + 1)) (fun z => Gw A B Bθ f0 β τ (rT T v) t z) s
        (fun σ => Φ (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l')))) ((fun i : Fin T => Kslot QR Rc i) ⟨i, hi⟩)| :=
    fun v => by
      rw [ggDefectOv_eq, hcov, ggDefect_const_mul, abs_mul]
  simp_rw [e]
  rw [integral_const_mul]
  have hg := gg_fixed_nu hAB hρ hrow hB f0 hβ hτ ht ⟨i, hi⟩ hs
    (fun σ => Φ (fun l l' => cg (p : ℝ) (Rc (σ l)) (Rc (σ l')))) (fun σ => hΦ _)
  exact mul_le_mul hc hg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _)

end GGTime

/-! ### The bracket: symmetric and skew parts -/

section Bracket

variable {n p k a b : ℕ} [NeZero a] [NeZero b]

/-- The full bracket `⟨Γ_L − Λ, Γ_R − Q_R⟩_F` of `thm:path`. -/
def Dfull (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR Λt : Matrix (Fin k) (Fin k) ℝ)
    (x y : Fin a × Fin b) : ℝ :=
  frob (ovL NL x y - Λt) (ovR NR x y - QR)

/-- The symmetric bracket `⟨sym Γ_L − Λ, sym Γ_R − Q_R⟩_F` of `thm:sympath`. -/
def Dsym (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR Λt : Matrix (Fin k) (Fin k) ℝ)
    (x y : Fin a × Fin b) : ℝ :=
  frob (symPart (cg (n : ℝ) (NL x.1) (NL y.1)) - Λt) (symPart (cg (p : ℝ) (NR x.2) (NR y.2)) - QR)

/-- The skew bracket `⟨skew Γ_L, skew Γ_R⟩_F`. -/
def Dsk (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (x y : Fin a × Fin b) : ℝ :=
  frob (skewPart (ovL NL x y)) (skewPart (ovR NR x y))

/-- `‖skew Γ_R^{RR'}‖_F`. -/
def skF2 (NR : Fin b → Mat p k) (R R' : Fin b) : ℝ :=
  √(frob (skewPart (cg (p : ℝ) (NR R) (NR R'))) (skewPart (cg (p : ℝ) (NR R) (NR R'))))

/-- `‖skew Γ_R^{xy}‖_F` as a pair function. -/
def Dskb (NR : Fin b → Mat p k) (x y : Fin a × Fin b) : ℝ := skF2 NR x.2 y.2

lemma Dfull_eq (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) {QR Λt : Matrix (Fin k) (Fin k) ℝ}
    (hQR : QRᵀ = QR) (hΛ : Λtᵀ = Λt) (x y : Fin a × Fin b) :
    Dfull NL NR QR Λt x y = Dsym NL NR QR Λt x y + Dsk NL NR x y := by
  unfold Dfull Dsym Dsk ovL ovR
  set Gl := cg (n : ℝ) (NL x.1) (NL y.1)
  set Gr := cg (p : ℝ) (NR x.2) (NR y.2)
  have e1 : Gl - Λt = (symPart Gl - Λt) + skewPart Gl := by
    conv_lhs => rw [← symPart_add_skewPart Gl]
    abel
  have e2 : Gr - QR = (symPart Gr - QR) + skewPart Gr := by
    conv_lhs => rw [← symPart_add_skewPart Gr]
    abel
  have hs1 : (symPart Gl - Λt)ᵀ = symPart Gl - Λt := by rw [transpose_sub, symPart_transpose, hΛ]
  have hs2 : (symPart Gr - QR)ᵀ = symPart Gr - QR := by rw [transpose_sub, symPart_transpose, hQR]
  rw [e1, e2, frob_add_left, frob_add_right, frob_add_right, frob_skew_of_symm hs1,
    frob_comm (skewPart Gl) (symPart Gr - QR), frob_skew_of_symm hs2]
  ring

lemma skF2_nonneg (NR : Fin b → Mat p k) (R R' : Fin b) : 0 ≤ skF2 NR R R' := Real.sqrt_nonneg _

lemma abs_Dsk_le {NL : Fin a → Mat n k} {QL : Matrix (Fin k) (Fin k) ℝ} (hn : 0 < n)
    (hL : ∀ i, OnShell (n : ℝ) QL (NL i)) (NR : Fin b → Mat p k) (x y : Fin a × Fin b) :
    |Dsk NL NR x y| ≤ trace QL * Dskb (a := a) NR x y := by
  unfold Dsk Dskb skF2 ovL ovR
  refine (abs_frob_le_sqrt _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt (frob_skewPart_le _)).trans (sqrt_frob_cg_le hn (hL x.1) (hL y.1))

lemma avgPair_add' (β m : ℝ) (H : Fin a × Fin b → ℝ) (D1 D2 : Fin a × Fin b → Fin a × Fin b → ℝ) :
    avgPair β m H (fun x y => D1 x y + D2 x y) = avgPair β m H D1 + avgPair β m H D2 := by
  simp only [avgPair, mul_add, Finset.sum_add_distrib]

lemma avgPair_smul' (β m : ℝ) (H : Fin a × Fin b → ℝ) (c : ℝ) (D : Fin a × Fin b → Fin a × Fin b → ℝ) :
    avgPair β m H (fun x y => c * D x y) = c * avgPair β m H D := by
  simp only [avgPair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma avgPair_neg' (β m : ℝ) (H : Fin a × Fin b → ℝ) (D : Fin a × Fin b → Fin a × Fin b → ℝ) :
    avgPair β m H (fun x y => -D x y) = -avgPair β m H D := by
  have := avgPair_smul' β m H (-1) D
  simp only [neg_one_mul] at this
  exact this

lemma abs_avgPair_le_avgPair {β m : ℝ} (H : Fin a × Fin b → ℝ) {D D' : Fin a × Fin b → Fin a × Fin b → ℝ}
    (h : ∀ x y, |D x y| ≤ D' x y) : |avgPair β m H D| ≤ avgPair β m H D' := by
  refine abs_le.2 ⟨?_, avgPair_mono β m H fun x y => (le_abs_self _).trans (h x y)⟩
  have := avgPair_mono β m H (P := fun x y => -D x y) (P' := D') fun x y => (neg_le_abs _).trans (h x y)
  rw [avgPair_neg'] at this
  linarith

/-- The outer two-replica average of `‖skew Γ_R‖_F`. -/
lemma avgPair_Dskb (β m : ℝ) (H : Fin a × Fin b → ℝ) (NR : Fin b → Mat p k) :
    avgPair β m H (Dskb NR) = ∑ R, ∑ R', pw β m H R * pw β m H R' * skF2 NR R R' := by
  have hsw : ∀ φ : Fin b → ℝ, ∑ x : Fin a × Fin b, wt β m H x * φ x.2 = ∑ R, pw β m H R * φ R := fun φ => by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp only [wt]
    rw [show ∑ L, pw β m H R * om β H R L * φ R = pw β m H R * φ R * ∑ L, om β H R L by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ => by ring, om_sum, mul_one]
  unfold avgPair Dskb
  have e1 : ∀ x : Fin a × Fin b, ∑ y : Fin a × Fin b, wt β m H x * wt β m H y * skF2 NR x.2 y.2 =
      wt β m H x * ∑ R', pw β m H R' * skF2 NR x.2 R' := fun x => by
    rw [← hsw (fun R' => skF2 NR x.2 R'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [e1]
  rw [hsw (fun R => ∑ R', pw β m H R' * skF2 NR R R')]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R' _ => by ring

lemma integrable_avgPair_field (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ)
    (β τ : ℝ) (D : Fin a × Fin b → Fin a × Fin b → ℝ) (y : Fin b → ℝ)
    {C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ} (hC : C.PosSemidef) :
    Integrable (fun ζ => avgPair β 1 (fun x => ζ x + f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1)) D) (gaussCov C) := by
  haveI := isProb_gaussCov hC
  have hc : Continuous fun ζ : Fin a × Fin b → ℝ =>
      avgPair β 1 (fun x => ζ x + f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1)) D := by
    have h := continuous_avgPair_field NL NR f β τ D
    have h3 := h.comp (continuous_const.prodMk continuous_id : Continuous fun ζ : Fin a × Fin b → ℝ => (y, ζ))
    exact h3
  exact (integrable_const (Dbd D)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact abs_avgPair_le_of β 1 (abs_D_le_Dbd D) _)

lemma PhiD_add (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    (D1 D2 : Fin a × Fin b → Fin a × Fin b → ℝ) (y : Fin b → ℝ)
    {C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ} (hC : C.PosSemidef) :
    PhiD NL NR f β τ (fun x y => D1 x y + D2 x y) y C = PhiD NL NR f β τ D1 y C + PhiD NL NR f β τ D2 y C := by
  unfold PhiD
  simp_rw [avgPair_add']
  exact integral_add (integrable_avgPair_field NL NR f β τ D1 y hC) (integrable_avgPair_field NL NR f β τ D2 y hC)

lemma PhiD_smul (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ) (c : ℝ)
    (D : Fin a × Fin b → Fin a × Fin b → ℝ) (y : Fin b → ℝ) (C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ) :
    PhiD NL NR f β τ (fun x y => c * D x y) y C = c * PhiD NL NR f β τ D y C := by
  unfold PhiD
  simp_rw [avgPair_smul']
  exact integral_const_mul c _

lemma PhiD_sum (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {ι : Type*} (s : Finset ι) (D : ι → Fin a × Fin b → Fin a × Fin b → ℝ) (y : Fin b → ℝ)
    {C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ} (hC : C.PosSemidef) :
    PhiD NL NR f β τ (fun x y => ∑ i ∈ s, D i x y) y C = ∑ i ∈ s, PhiD NL NR f β τ (D i) y C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := PhiD_smul NL NR f β τ 0 (fun _ _ => (0 : ℝ)) y C
    simp only [zero_mul] at this
    exact this
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [PhiD_add NL NR f β τ (D i) (fun x y => ∑ i ∈ s, D i x y) y hC, ih]

lemma PhiD_mono (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {D D' : Fin a × Fin b → Fin a × Fin b → ℝ} (h : ∀ x y, |D x y| ≤ D' x y) (y : Fin b → ℝ)
    {C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ} (hC : C.PosSemidef) :
    |PhiD NL NR f β τ D y C| ≤ PhiD NL NR f β τ D' y C := by
  unfold PhiD
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_avgPair_field NL NR f β τ D y hC).abs
    (integrable_avgPair_field NL NR f β τ D' y hC) fun ζ => ?_)
  exact abs_avgPair_le_avgPair _ h

/-- The symmetric bracket is affine in `Λ`. -/
lemma Dsym_eq (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR Λt : Matrix (Fin k) (Fin k) ℝ) (x y : Fin a × Fin b) :
    Dsym NL NR QR Λt x y = Dsym NL NR QR 0 x y -
      ∑ e : Fin k × Fin k, Λt e.1 e.2 * (symPart (cg (p : ℝ) (NR x.2) (NR y.2)) - QR) e.1 e.2 := by
  unfold Dsym
  rw [sub_zero, frob_sub_left, frob_eq_sum_prod Λt]

end Bracket

/-! ### The identity for one perturbation -/

section PerU

variable {n p k a b : ℕ} [NeZero a] [NeZero b]

/-- `C_{t, A(t)}` with `t` clamped to `[0,1]`. -/
def Cp (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ)
    (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ) (t : ℝ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ :=
  CtA NL NR QR (clamp01 t) (Apath Λ (clamp01 t))

/-- The entry `(sym Γ_R − Q_R)_e`. -/
def Esym (NR : Fin b → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (e : Fin k × Fin k) (x y : Fin a × Fin b) : ℝ :=
  (symPart (cg (p : ℝ) (NR x.2) (NR y.2)) - QR) e.1 e.2

/-- `E⟨sym bracket⟩_t` written affinely in `Λ(t)`, with the covariance clamped. -/
def Psym (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (f : Mat n k → Mat p k → ℝ)
    (β τ : ℝ) (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ) (y : Fin b → ℝ) (t : ℝ) : ℝ :=
  PhiD NL NR f β τ (Dsym NL NR QR 0) y (Cp NL NR QR Λ t) -
    ∑ e : Fin k × Fin k, Λ t e.1 e.2 * PhiD NL NR f β τ (Esym NR QR e) y (Cp NL NR QR Λ t)

/-- `E⟨‖skew Γ_R‖_F⟩_t`, with the covariance clamped. -/
def Psk (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ) (f : Mat n k → Mat p k → ℝ)
    (β τ : ℝ) (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ) (y : Fin b → ℝ) (t : ℝ) : ℝ :=
  PhiD NL NR f β τ (Dskb NR) y (Cp NL NR QR Λ t)

variable {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}

lemma Cp_psd (hS : OnShells NL NR QL QR) {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) (t : ℝ) :
    (Cp NL NR QR Λ t).PosSemidef :=
  CtA_posSemidef hS (clamp01_mem _) (hΛ.psd _ (clamp01_mem _))

lemma Cp_of_mem {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Cp NL NR QR Λ t = CtA NL NR QR t (Apath Λ t) := by
  simp [Cp, clamp01_of_mem ht]

lemma continuous_Psk (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) :
    Continuous fun q : (Fin b → ℝ) × ℝ => Psk NL NR QR f β τ Λ q.1 q.2 :=
  continuous_PhiD_path hS f β τ (Dskb NR) hΛ

lemma measurable_Psym (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) :
    Measurable fun q : (Fin b → ℝ) × ℝ => Psym NL NR QR f β τ Λ q.1 q.2 := by
  unfold Psym
  refine (continuous_PhiD_path hS f β τ (Dsym NL NR QR 0) hΛ).measurable.sub
    (Finset.measurable_sum _ fun e _ => ?_)
  have hΛm : Measurable fun t => Λ t e.1 e.2 :=
    (measurable_pi_apply e.2).comp ((measurable_pi_apply e.1).comp hΛ.meas)
  exact (hΛm.comp measurable_snd).mul (continuous_PhiD_path hS f β τ (Esym NR QR e) hΛ).measurable

lemma Psym_bdd (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) :
    ∃ M, ∀ y t, |Psym NL NR QR f β τ Λ y t| ≤ M := by
  obtain ⟨B, hB⟩ := hΛ.bdd
  refine ⟨Dbd (Dsym NL NR QR 0) + ∑ e : Fin k × Fin k, |B| * Dbd (Esym (a := a) NR QR e), fun y t => ?_⟩
  unfold Psym
  refine (abs_sub _ _).trans (add_le_add (abs_PhiD_le _ _ _ _ _ _ _ (Cp_psd hS hΛ t)) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  exact mul_le_mul ((hB t e.1 e.2).trans (le_abs_self _)) (abs_PhiD_le _ _ _ _ _ _ _ (Cp_psd hS hΛ t))
    (abs_nonneg _) (abs_nonneg _)

lemma Psk_nonneg (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) (y : Fin b → ℝ) (t : ℝ) :
    0 ≤ Psk NL NR QR f β τ Λ y t := by
  haveI := isProb_gaussCov (Cp_psd hS hΛ t)
  unfold Psk PhiD
  refine integral_nonneg fun ζ => ?_
  rw [avgPair_Dskb]
  exact Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun R' _ =>
    mul_nonneg (mul_nonneg (pw_pos _ _ _ _).le (pw_pos _ _ _ _).le) (skF2_nonneg _ _ _)

lemma Psk_le (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) (y : Fin b → ℝ) (t : ℝ) :
    Psk NL NR QR f β τ Λ y t ≤ Dbd (Dskb (a := a) NR) :=
  (le_abs_self _).trans (abs_PhiD_le _ _ _ _ _ _ _ (Cp_psd hS hΛ t))

lemma Psym_eq (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) (y : Fin b → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PhiD NL NR f β τ (Dsym NL NR QR (Λ t)) y (CtA NL NR QR t (Apath Λ t)) = Psym NL NR QR f β τ Λ y t := by
  have hC := Cp_psd hS hΛ t
  rw [← Cp_of_mem ht]
  have e : Dsym NL NR QR (Λ t) = fun x y => Dsym NL NR QR 0 x y +
      (-1) * ∑ e : Fin k × Fin k, Λ t e.1 e.2 * Esym NR QR e x y := by
    funext x y; rw [Dsym_eq]; simp only [Esym]; ring
  rw [e, PhiD_add _ _ _ _ _ _ _ _ hC, PhiD_smul,
    PhiD_sum _ _ _ _ _ _ (fun e x y => Λ t e.1 e.2 * Esym NR QR e x y) _ hC]
  simp_rw [PhiD_smul]
  unfold Psym
  ring

lemma pairE_eq_PhiD' (NL : Fin a → Mat n k) (NR : Fin b → Mat p k) (QR : Matrix (Fin k) (Fin k) ℝ)
    (f : Mat n k → Mat p k → ℝ) (β τ t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (y : Fin b → ℝ)
    (D : Fin a × Fin b → Fin a × Fin b → ℝ) :
    pairE NL NR QR (fun x => f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1)) β 1 t A D =
      PhiD NL NR f β τ D y (CtA NL NR QR t A) := by
  have e : ∀ ζ : Fin a × Fin b → ℝ, ζ + (fun x => f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1)) =
      fun x => ζ x + f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1) := fun ζ => by
    funext x; simp only [Pi.add_apply]; ring
  unfold pairE PhiD
  simp_rw [e]

/-- **The identity for one perturbation** (`thm:path` for `f − τy/β`, bracket split, perturbation removed):
`|E V₁ − E V₀^{A(0)} − (βn/2) ∫₀¹ E⟨sym bracket⟩_t dt| ≤ 2(τ/β) max|y| + (βn/2) tr Q_L ∫₀¹ E⟨‖skew Γ_R‖⟩_t dt + ε`. -/
theorem path_u (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hΛ : PathLam Λ) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (y : Fin b → ℝ) :
    |EV1f NL NR QR (fun x => f (NL x.1) (NR x.2)) - EV0f NL NR QR (fun x => f (NL x.1) (NR x.2)) (Apath Λ 0) -
        β * n / 2 * ∫ t in (0 : ℝ)..1, Psym NL NR QR f β τ Λ y t| ≤
      2 * (τ / β * Finset.univ.sup' Finset.univ_nonempty fun i => |y i|) +
        β * n / 2 * (trace QL * ∫ t in (0 : ℝ)..1, Psk NL NR QR f β τ Λ y t) + epsBM (Fin a) (Fin b) β 1 := by
  set f0 : Fin a × Fin b → ℝ := fun x => f (NL x.1) (NR x.2)
  set fu : Fin a × Fin b → ℝ := fun x => f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1)
  set My := Finset.univ.sup' Finset.univ_nonempty fun i => |y i|
  have hQRt : QRᵀ = QR := by
    have := hS.hQR.1; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have htrQL : 0 ≤ trace QL := hS.hQL.posSemidef.trace_nonneg
  obtain ⟨r, hr, hpath⟩ := thm_path hS fu hΛ hβ one_pos
  -- the pair averages
  have hpair : ∀ t ∈ Icc (0 : ℝ) 1, pairE NL NR QR fu β 1 t (Apath Λ t)
      (fun x y => frob (ovL NL x y - Λ t) (ovR NR x y - QR)) =
      Psym NL NR QR f β τ Λ y t + PhiD NL NR f β τ (Dsk NL NR) y (Cp NL NR QR Λ t) := fun t ht => by
    have hC := Cp_psd hS hΛ t
    rw [← Psym_eq hS f β τ hΛ y ht, ← Cp_of_mem ht, ← PhiD_add _ _ _ _ _ _ _ _ hC, Cp_of_mem ht]
    have hΛs : (Λ t)ᵀ = Λ t := hΛ.symm t
    have e : (fun x y => frob (ovL NL x y - Λ t) (ovR NR x y - QR)) =
        fun x y => Dsym NL NR QR (Λ t) x y + Dsk NL NR x y := by
      funext x y; exact Dfull_eq NL NR hQRt hΛs x y
    rw [e]
    exact pairE_eq_PhiD' NL NR QR f β τ t _ y _
  -- integrability in `t`
  obtain ⟨Ms, hMs⟩ := Psym_bdd hS f β τ hΛ
  have hPsym_int : IntervalIntegrable (fun t => Psym NL NR QR f β τ Λ y t) volume 0 1 := by
    refine (intervalIntegrable_const (c := Ms)).mono_fun' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((measurable_Psym hS f β τ hΛ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · show ‖Psym NL NR QR f β τ Λ y t‖ ≤ Ms
      rw [Real.norm_eq_abs]; exact hMs y t
  have hPskc : Continuous fun t => Psk NL NR QR f β τ Λ y t := by
    have h3 := (continuous_Psk hS f β τ hΛ).comp
      (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => (y, t))
    exact h3
  have hDskc : Continuous fun t => PhiD NL NR f β τ (Dsk NL NR) y (Cp NL NR QR Λ t) := by
    have h3 := (continuous_PhiD_path hS f β τ (Dsk NL NR) hΛ).comp
      (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => (y, t))
    exact h3
  have hint_eq : ∫ t in (0 : ℝ)..1, pairE NL NR QR fu β 1 t (Apath Λ t)
      (fun x y => frob (ovL NL x y - Λ t) (ovR NR x y - QR)) =
      (∫ t in (0 : ℝ)..1, Psym NL NR QR f β τ Λ y t) +
        ∫ t in (0 : ℝ)..1, PhiD NL NR f β τ (Dsk NL NR) y (Cp NL NR QR Λ t) := by
    rw [← intervalIntegral.integral_add hPsym_int (hDskc.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact hpair t ht
  -- the skew term
  have hsk : |∫ t in (0 : ℝ)..1, PhiD NL NR f β τ (Dsk NL NR) y (Cp NL NR QR Λ t)| ≤
      trace QL * ∫ t in (0 : ℝ)..1, Psk NL NR QR f β τ Λ y t := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (hDskc.abs.intervalIntegrable 0 1)
      ((continuous_const.mul hPskc).intervalIntegrable 0 1) fun t _ => ?_
    have h1 := PhiD_mono NL NR f β τ (D := Dsk NL NR) (D' := fun x y => trace QL * Dskb NR x y)
      (fun x y => abs_Dsk_le hS.hn hS.hL NR x y) y (Cp_psd hS hΛ t)
    rw [PhiD_smul] at h1
    exact h1
  -- removing the perturbation
  have hpert : ∀ C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ, C.PosSemidef →
      |(∫ ζ, Vmm (ζ + fu) ∂gaussCov C) - ∫ ζ, Vmm (ζ + f0) ∂gaussCov C| ≤ τ / β * My := fun C hC => by
    haveI := isProb_gaussCov hC
    rw [← integral_sub (integrable_Vmm_gaussCov fu hC) (integrable_Vmm_gaussCov f0 hC)]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const (τ / β * My))
      (Eventually.of_forall fun ζ => ?_)).trans (by simp)
    show |Vmm (ζ + fu) - Vmm (ζ + f0)| ≤ τ / β * My
    have e : ζ + fu = (ζ + f0) + fun x => -(τ * y x.2 / (β * 1)) := by
      funext x; simp only [Pi.add_apply, fu, f0]; ring
    rw [e]
    refine (abs_Vmm_sub_le _ _).trans (Finset.sup'_le _ _ fun x _ => ?_)
    rw [abs_neg, mul_one, abs_div, abs_mul, abs_of_nonneg hτ, abs_of_pos hβ, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => |y i|) (Finset.mem_univ x.2)) (by positivity)
  have h1 := hpert (CtA NL NR QR 1 0) (CtA_posSemidef hS ⟨zero_le_one, le_rfl⟩ PosSemidef.zero)
  have h0 := hpert (CtA NL NR QR 0 (Apath Λ 0))
    (CtA_posSemidef hS ⟨le_rfl, zero_le_one⟩ (hΛ.psd 0 ⟨le_rfl, zero_le_one⟩))
  have hpath' : EV1f NL NR QR fu - EV0f NL NR QR fu (Apath Λ 0) =
      β * n / 2 * (∫ t in (0 : ℝ)..1, Psym NL NR QR f β τ Λ y t) +
        β * n / 2 * (∫ t in (0 : ℝ)..1, PhiD NL NR f β τ (Dsk NL NR) y (Cp NL NR QR Λ t)) + r := by
    rw [hpath, hint_eq]; ring
  unfold EV1f EV0f at hpath' ⊢
  have hβn : 0 ≤ β * n / 2 := by positivity
  have hsk' := mul_le_mul_of_nonneg_left hsk hβn
  have hsk'' := abs_le.1 (show |β * n / 2 * ∫ t in (0 : ℝ)..1, PhiD NL NR f β τ (Dsk NL NR) y (Cp NL NR QR Λ t)| ≤
      β * n / 2 * (trace QL * ∫ t in (0 : ℝ)..1, Psk NL NR QR f β τ Λ y t) by
    rw [abs_mul, abs_of_nonneg hβn]; exact hsk')
  rw [abs_le] at h1 h0 hr ⊢
  constructor <;> linarith [h1.1, h1.2, h0.1, h0.2, hr.1, hr.2, hsk''.1, hsk''.2]

end PerU

/-! ### Averaging over the perturbation -/

section Avg

variable {n p k a b T N : ℕ} [NeZero a] [NeZero b]

/-- The values `(Y_u(N_R(i)))_i` of the perturbation on the outer net. -/
def yv (NR : Fin b → Mat p k) (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (κ : Fin T → ℝ)
    (u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ)) : Fin b → ℝ := fun i => Yst NR Bθ κ u (NR i)

lemma measurable_yv (NR : Fin b → Mat p k) (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (κ : Fin T → ℝ) :
    Measurable (yv NR Bθ κ) :=
  measurable_pi_iff.2 fun i => measurable_Yst_R NR Bθ κ (NR i)

/-- `y ↦ ∫₀¹ F(y, t) dt` is measurable for `F` jointly measurable. -/
lemma measurable_intervalIntegral_param {F : (Fin b → ℝ) × ℝ → ℝ} (hF : Measurable F) :
    Measurable fun y : Fin b → ℝ => ∫ t in (0 : ℝ)..1, F (y, t) := by
  have h := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have e : (fun y : Fin b → ℝ => ∫ t in (0 : ℝ)..1, F (y, t)) = fun y => ∫ t in Ioc (0 : ℝ) 1, F (y, t) :=
    funext fun y => intervalIntegral.integral_of_le zero_le_one
  rw [e]; exact h

variable {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}

/-- **`thm:sympath` at a fixed size**: the identity averaged over the perturbation. -/
theorem core_avg (hS : OnShells NL NR QL QR) (hinj : Function.Injective NR) (f : Mat n k → Mat p k → ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    {Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ} {K : Fin T → Fin b → Fin b → ℝ} (hB : PertCov Bθ K)
    {κ : Fin T → ℝ} (hκ : ∀ θ R, K θ R R = κ θ) :
    |EV1f NL NR QR (fun x => f (NL x.1) (NR x.2)) - EV0f NL NR QR (fun x => f (NL x.1) (NR x.2)) (Apath Λ 0) -
        β * n / 2 * ∫ u, (∫ t in (0 : ℝ)..1, Psym NL NR QR f β τ Λ (yv NR Bθ κ u) t) ∂(PU N)| ≤
      2 * (τ / β * √(2 * log (2 * b))) +
        β * n / 2 * (trace QL * ∫ u, (∫ t in (0 : ℝ)..1, Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t) ∂(PU N)) +
        epsBM (Fin a) (Fin b) β 1 := by
  set c := EV1f NL NR QR (fun x => f (NL x.1) (NR x.2)) - EV0f NL NR QR (fun x => f (NL x.1) (NR x.2)) (Apath Λ 0)
  set J : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ) → ℝ := fun u => ∫ t in (0 : ℝ)..1, Psym NL NR QR f β τ Λ (yv NR Bθ κ u) t
  set Ks : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ) → ℝ := fun u => ∫ t in (0 : ℝ)..1, Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t
  set Mx : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ) → ℝ :=
    fun u => Finset.univ.sup' Finset.univ_nonempty fun i : Fin b => |Yst NR Bθ κ u (NR i)|
  obtain ⟨hMxi, hMxle⟩ := integral_max_Yst_le hB hκ hinj (N := N)
  obtain ⟨Ms, hMs⟩ := Psym_bdd hS f β τ hΛ
  have hJm : Measurable J :=
    (measurable_intervalIntegral_param (measurable_Psym hS f β τ hΛ)).comp (measurable_yv NR Bθ κ)
  have hKm : Measurable Ks :=
    (measurable_intervalIntegral_param (continuous_Psk hS f β τ hΛ).measurable).comp (measurable_yv NR Bθ κ)
  have hJb : ∀ u, |J u| ≤ Ms := fun u => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Ms)
      (f := fun t => Psym NL NR QR f β τ Λ (yv NR Bθ κ u) t) fun t _ => by
        rw [Real.norm_eq_abs]; exact hMs _ t
    rw [Real.norm_eq_abs] at h
    simpa using h
  have hKb : ∀ u, |Ks u| ≤ Dbd (Dskb (a := a) NR) := fun u => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Dbd (Dskb (a := a) NR))
      (f := fun t => Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t) fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Psk_nonneg hS f β τ hΛ _ t)]; exact Psk_le hS f β τ hΛ _ t
    rw [Real.norm_eq_abs] at h
    simpa using h
  have hJi : Integrable J (PU N) := (integrable_const Ms).mono' hJm.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hJb u)
  have hKi : Integrable Ks (PU N) := (integrable_const (Dbd (Dskb (a := a) NR))).mono' hKm.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hKb u)
  have hpt : ∀ u, |c - β * n / 2 * J u| ≤
      2 * (τ / β * Mx u) + β * n / 2 * (trace QL * Ks u) + epsBM (Fin a) (Fin b) β 1 := fun u => by
    have h := path_u hS f hΛ hβ hτ (yv NR Bθ κ u)
    exact h
  have e1 : c - β * n / 2 * ∫ u, J u ∂(PU N) = ∫ u, (c - β * n / 2 * J u) ∂(PU N) := by
    rw [integral_sub (integrable_const c) (hJi.const_mul _), integral_const, integral_const_mul]
    simp
  rw [e1]
  refine (abs_integral_le_integral_abs).trans ?_
  have hrhs : Integrable (fun u => 2 * (τ / β * Mx u) + β * n / 2 * (trace QL * Ks u) + epsBM (Fin a) (Fin b) β 1)
      (PU N) := ((hMxi.const_mul (τ / β)).const_mul 2 |>.add ((hKi.const_mul _).const_mul _)).add (integrable_const _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hrhs
    (Eventually.of_forall hpt)).trans ?_
  have hA : Integrable (fun u => 2 * (τ / β * Mx u)) (PU N) := (hMxi.const_mul (τ / β)).const_mul 2
  have hB' : Integrable (fun u => β * n / 2 * (trace QL * Ks u)) (PU N) := (hKi.const_mul _).const_mul _
  have e2 : ∫ u, (2 * (τ / β * Mx u) + β * n / 2 * (trace QL * Ks u) + epsBM (Fin a) (Fin b) β 1) ∂(PU N) =
      2 * (τ / β * ∫ u, Mx u ∂(PU N)) + β * n / 2 * (trace QL * ∫ u, Ks u ∂(PU N)) + epsBM (Fin a) (Fin b) β 1 := by
    have hAB := integral_add hA hB'
    have hABc := integral_add (hA.add hB') (integrable_const (epsBM (Fin a) (Fin b) β 1))
    simp only [Pi.add_apply] at hAB hABc
    rw [hABc, hAB, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
    simp
  rw [e2]
  have htb : 0 ≤ τ / β := by positivity
  have h2 := mul_le_mul_of_nonneg_left hMxle htb
  linarith

end Avg

/-! ### The skew term as an outer overlap average -/

section SkewRep

variable {n p k a b T N M : ℕ} [NeZero a] [NeZero b]

lemma skF_two (NR : Fin b → Mat p k) (R R' : Fin b) :
    skF (fun l l' => cg (p : ℝ) (NR (![R, R'] l)) (NR (![R, R'] l'))) = skF2 NR R R' := by
  simp [skF, skF2]

lemma Ht_one_zero {M : ℕ} (F : Matrix (Fin a × Fin b) (Fin (M + 1)) ℝ) (f0 : Fin a × Fin b → ℝ)
    (g : Fin (M + 1) → ℝ) : Ht F 0 f0 1 g = fun x => (F *ᵥ g) x + f0 x := by
  funext x
  simp [Ht]

/-- The outer weights of the field `Fg + f − τY_u/β` are the weights `Gw` of `lem:gg` with `τ/2`. -/
lemma pw_field_eq {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} (hinj : Function.Injective NR)
    (f : Mat n k → Mat p k → ℝ) {β : ℝ} (hβ : β ≠ 0) (τ : ℝ) (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ)
    (κ : Fin T → ℝ) (F : Matrix (Fin a × Fin b) (Fin (M + 1)) ℝ) (v : ℕ → ℝ) (g : Fin (M + 1) → ℝ)
    (y' : Fin (N + 1 + 1) → ℝ) (R : Fin b) :
    pw β 1 (fun x => (F *ᵥ g) x + f (NL x.1) (NR x.2) - τ * yv NR Bθ κ (v, y') x.2 / (β * 1)) R =
      Gw F 0 (Bpad Bθ) (fun x => f (NL x.1) (NR x.2)) β (τ / 2) (rT T v) 1 (g, y') R := by
  unfold Gw
  rw [Ht_one_zero]
  set c : ℝ := -(τ * (cz κ (rT T v) * y' (Fin.last _)) / β)
  have e : (fun x : Fin a × Fin b => (F *ᵥ g) x + f (NL x.1) (NR x.2) - τ * yv NR Bθ κ (v, y') x.2 / (β * 1)) =
      fun x => (fun x => (F *ᵥ g) x + fP (Bpad Bθ) (fun x => f (NL x.1) (NR x.2)) β (τ / 2) (rT T v) y' x) x + c := by
    funext x
    simp only [yv, Yst_net_eq hinj, fP, c]
    field_simp
    ring
  rw [e, pw_add_const]

/-- `E_u E⟨‖skew Γ_R‖⟩_t` is the outer overlap average of `‖skew Γ_R^{12}‖_F` for the weights `Gw`. -/
lemma skew_rep {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells NL NR QL QR) (hinj : Function.Injective NR) (f : Mat n k → Mat p k → ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) {β : ℝ} (hβ : β ≠ 0) (τ : ℝ)
    (Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ) (κ : Fin T → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (F : Matrix (Fin a × Fin b) (Fin (M + 1)) ℝ) (hF : F * Fᵀ = CtA NL NR QR t (Apath Λ t)) :
    ∫ u, Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t ∂(PU N) =
      ∫ v, ovAvg ((gaussPi (M + 1)).prod (gaussPi (N + 1 + 1)))
        (fun ω => Gw F 0 (Bpad Bθ) (fun x => f (NL x.1) (NR x.2)) β (τ / 2) (rT T v) 1 ω) NR 2 skF ∂nuU := by
  set f0 : Fin a × Fin b → ℝ := fun x => f (NL x.1) (NR x.2)
  set C := CtA NL NR QR t (Apath Λ t)
  have hC : C.PosSemidef := CtA_posSemidef hS ht (hΛ.psd t ht)
  have hlaw : (gaussPi (M + 1)).map (fun g => F *ᵥ g) = gaussCov C :=
    gaussCov_eq_map_of_mul_transpose hC F hF
  have hFc : Continuous fun g : Fin (M + 1) → ℝ => F *ᵥ g := by
    refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  -- the integrand as a function of `(v, g, y')`
  set W : (ℕ → ℝ) → (Fin (M + 1) → ℝ) × (Fin (N + 1 + 1) → ℝ) → ℝ := fun v ω =>
    repAvg (Gw F 0 (Bpad Bθ) f0 β (τ / 2) (rT T v) 1 ω) 2
      (fun σ => skF (fun l l' => cg (p : ℝ) (NR (σ l)) (NR (σ l'))))
  have hWeq : ∀ v g y', avgPair β 1 (fun x => (F *ᵥ g) x + f0 x - τ * yv NR Bθ κ (v, y') x.2 / (β * 1)) (Dskb NR) =
      W v (g, y') := fun v g y' => by
    rw [avgPair_Dskb]
    simp only [W, repAvg_two, skF_two]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun R' _ => ?_
    rw [pw_field_eq hinj f hβ τ Bθ κ F v g y' R, pw_field_eq hinj f hβ τ Bθ κ F v g y' R']
  have hWc : ∀ v, Continuous (W v) := fun v => by
    have hGc : ∀ R, Continuous fun ω : (Fin (M + 1) → ℝ) × (Fin (N + 1 + 1) → ℝ) =>
        Gw F 0 (Bpad Bθ) f0 β (τ / 2) (rT T v) 1 ω R := fun R => by
      have h3 := (continuous_Gw F 0 (Bpad Bθ) f0 β (τ / 2) R).comp
        ((continuous_const : Continuous fun _ : (Fin (M + 1) → ℝ) × (Fin (N + 1 + 1) → ℝ) =>
          ((rT T v, (1 : ℝ)))).prodMk continuous_id)
      exact h3
    simp only [W, repAvg_two]
    exact continuous_finsetSum _ fun R _ => continuous_finsetSum _ fun R' _ =>
      ((hGc R).mul (hGc R')).mul continuous_const
  have hWb : ∀ v ω, |W v ω| ≤ Dbd (Dskb (a := a) NR) := fun v ω => by
    obtain ⟨g, y'⟩ := ω
    rw [← hWeq]
    exact abs_avgPair_le_of β 1 (abs_D_le_Dbd _) _
  have hWi : ∀ v, Integrable (W v) ((gaussPi (M + 1)).prod (gaussPi (N + 1 + 1))) := fun v =>
    (integrable_const (Dbd (Dskb (a := a) NR))).mono' (hWc v).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hWb v ω)
  -- the left side, pointwise in `u`
  have hL : ∀ u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ), Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t =
      ∫ g, W u.1 (g, u.2) ∂(gaussPi (M + 1)) := fun u => by
    obtain ⟨v, y'⟩ := u
    unfold Psk PhiD
    rw [Cp_of_mem ht, ← hlaw, integral_map hFc.aemeasurable]
    · exact integral_congr_ae (Eventually.of_forall fun g => hWeq v g y')
    · have h := continuous_avgPair_field NL NR f β τ (Dskb NR)
      have h3 := h.comp ((continuous_const : Continuous fun _ : Fin a × Fin b → ℝ => yv NR Bθ κ (v, y')).prodMk
        continuous_id)
      exact h3.aestronglyMeasurable
  have hRv : ∀ v, ovAvg ((gaussPi (M + 1)).prod (gaussPi (N + 1 + 1)))
      (fun ω => Gw F 0 (Bpad Bθ) f0 β (τ / 2) (rT T v) 1 ω) NR 2 skF =
      ∫ y', ∫ g, W v (g, y') ∂(gaussPi (M + 1)) ∂(gaussPi (N + 1 + 1)) := fun v => by
    unfold ovAvg
    exact integral_prod_symm _ (hWi v)
  -- integrability in `u`
  have hPm : Measurable fun u : (ℕ → ℝ) × (Fin (N + 1 + 1) → ℝ) => Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t := by
    have h := (continuous_Psk hS f β τ hΛ).measurable.comp
      ((measurable_yv NR Bθ κ).prodMk (measurable_const (a := t)))
    exact h
  have hPi : Integrable (fun u => Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t) (PU N) :=
    (integrable_const (Dbd (Dskb (a := a) NR))).mono' hPm.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Psk_nonneg hS f β τ hΛ _ t)]; exact Psk_le hS f β τ hΛ _ t)
  rw [integral_prod _ hPi]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  show ∫ y', Psk NL NR QR f β τ Λ (yv NR Bθ κ (v, y')) t ∂(gaussPi (N + 1 + 1)) = _
  exact (integral_congr_ae (Eventually.of_forall fun y' => hL (v, y'))).trans (hRv v).symm

end SkewRep

/-! ### The skew term vanishes -/

section SkewVanish

variable {n p k a b T N : ℕ} [NeZero a] [NeZero b]

/-- A factor of `C ⪰ 0` with a `Fin (M + 1)`-indexed noise. -/
lemma exists_fac {C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ} (hC : C.PosSemidef) :
    ∃ M : ℕ, ∃ F : Matrix (Fin a × Fin b) (Fin (M + 1)) ℝ, F * Fᵀ = C := by
  have hpos : 0 < Fintype.card (Fin a × Fin b) := Fintype.card_pos
  set M := Fintype.card (Fin a × Fin b) - 1
  have hcard : Fintype.card (Fin a × Fin b) = M + 1 := by omega
  set e : Fin (M + 1) ≃ Fin a × Fin b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨M, Matrix.of fun x c => psdFactor hC x (e c), ?_⟩
  have h := psdFactor_mul_transpose hC
  ext x y
  have hxy := congrFun (congrFun h x) y
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply] at hxy ⊢
  rw [← hxy]
  exact Equiv.sum_comp e (fun z => psdFactor hC x z * psdFactor hC y z)

lemma skF2_le {NR : Fin b → Mat p k} {QR : Matrix (Fin k) (Fin k) ℝ} (hp : 0 < p)
    (hR : ∀ i, OnShell (p : ℝ) QR (NR i)) (R R' : Fin b) : skF2 NR R R' ≤ trace QR :=
  (Real.sqrt_le_sqrt (frob_skewPart_le _)).trans (sqrt_frob_cg_le hp (hR R) (hR R'))

lemma Psk_le_tr {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells NL NR QL QR) (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) (y : Fin b → ℝ) (t : ℝ) :
    Psk NL NR QR f β τ Λ y t ≤ trace QR := by
  haveI := isProb_gaussCov (Cp_psd hS hΛ t)
  unfold Psk PhiD
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ζ => ?_) (integrable_const (trace QR))
    (Eventually.of_forall fun ζ => ?_)).trans (by simp)
  · rw [avgPair_Dskb]
    exact Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun R' _ =>
      mul_nonneg (mul_nonneg (pw_pos _ _ _ _).le (pw_pos _ _ _ _).le) (skF2_nonneg _ _ _)
  · have h := avgPair_mono β 1 (fun x => ζ x + f (NL x.1) (NR x.2) - τ * y x.2 / (β * 1))
      (P := Dskb NR) (P' := fun _ _ => trace QR) fun x y => skF2_le hS.hp hS.hR x.2 y.2
    refine h.trans (le_of_eq ?_)
    simp only [avgPair, ← Finset.sum_mul, ← Finset.mul_sum, wt_sum, one_mul]

lemma Psk_eq_zero_of_k1 (hk : k = 1) {NL : Fin a → Mat n k} {NR : Fin b → Mat p k}
    {QR : Matrix (Fin k) (Fin k) ℝ} (f : Mat n k → Mat p k → ℝ) (β τ : ℝ)
    (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ) (y : Fin b → ℝ) (t : ℝ) : Psk NL NR QR f β τ Λ y t = 0 := by
  subst hk
  have h0 : ∀ R R', skF2 NR R R' = 0 := fun R R' => by
    have : skewPart (cg (p : ℝ) (NR R) (NR R')) = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [skewPart]
    simp [skF2, this, frob]
  unfold Psk PhiD
  simp [avgPair, Dskb, h0]

/-- On the shells, the diagonal of `C_{t,A}` is `n(⟨Q_L,Q_R⟩ + ⟨A,Q_R⟩)`. -/
lemma CtA_diag {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells NL NR QL QR) (t : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin a × Fin b) :
    CtA NL NR QR t A x x = n * (frob QL QR + frob A QR) := by
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hS.hn).ne'
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hS.hp).ne'
  simp only [CtA, Matrix.of_apply, ovL, ovR, cg_self_of_shell hn (hS.hL x.1), cg_self_of_shell hp (hS.hR x.2)]
  ring

lemma frob_le_lam {A Q : Matrix (Fin k) (Fin k) ℝ} {lam0 : ℝ} (hA : ∀ a b, |A a b| ≤ lam0) :
    frob A Q ≤ |lam0| * ∑ e : Fin k × Fin k, |Q e.1 e.2| := by
  rw [frob_eq_sum_prod, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hA e.1 e.2).trans (le_abs_self _)) (abs_nonneg _)

/-- **The skew term vanishes** (`thm:sympath`, Step 4 of Paper II's `thm:mgordon` at each time, then dominated
convergence in `t`): `E_u ∫₀¹ E⟨‖skew Γ_R^{12}‖_F⟩^u_t dt → 0`. For `k = 1` the skew part is `0`; for `k > 1` this
uses `fact:sync`. -/
theorem skew_vanish {k : ℕ} (hsync : k = 1 ∨ SyncFact) {QL QR : Matrix (Fin k) (Fin k) ℝ}
    {n p a b N : ℕ → ℕ} [∀ j, NeZero (a j)] [∀ j, NeZero (b j)]
    (hp : Tendsto p atTop atTop) (hn1 : ∀ j, (1 : ℝ) ≤ n j)
    (NL : ∀ j, Fin (a j) → Mat (n j) k) (NR : ∀ j, Fin (b j) → Mat (p j) k)
    (hS : ∀ j, OnShells (NL j) (NR j) QL QR) (hinj : ∀ j, Function.Injective (NR j))
    (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ) {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) {lam0 : ℝ}
    (hl : ∀ t a b, |Λ t a b| ≤ lam0) {β : ℝ} (hβ : 0 < β)
    (Bθ : ∀ j, Fin j → Matrix (Fin (b j)) (Fin (N j + 1)) ℝ) (hB : ∀ j, PertCov (Bθ j) (fun i => Kslot QR (NR j) i))
    (κ : ∀ j, Fin j → ℝ) (ha_tend : Tendsto (fun j => a8 (n j)) atTop atTop) :
    Tendsto (fun j => ∫ u, (∫ t in (0 : ℝ)..1, Psk (NL j) (NR j) QR (f j) β (a8 (n j) ^ 3) Λ
      (yv (NR j) (Bθ j) (κ j) u) t) ∂(PU (N j))) atTop (𝓝 0) := by
  rcases hsync with hk | hsync
  · have e : ∀ j, ∫ u, (∫ t in (0 : ℝ)..1, Psk (NL j) (NR j) QR (f j) β (a8 (n j) ^ 3) Λ
        (yv (NR j) (Bθ j) (κ j) u) t) ∂(PU (N j)) = 0 := fun j => by
      simp [Psk_eq_zero_of_k1 hk]
    simp only [e]; exact tendsto_const_nhds
  set τ : ℕ → ℝ := fun j => a8 (n j) ^ 3
  have hQR := (hS 0).hQR
  -- the time-`t` averages
  set h : ℕ → ℝ → ℝ := fun j t => ∫ u, Psk (NL j) (NR j) QR (f j) β (τ j) Λ (yv (NR j) (Bθ j) (κ j) u) t ∂(PU (N j))
  have hFm : ∀ j, Measurable fun z : ((ℕ → ℝ) × (Fin (N j + 1 + 1) → ℝ)) × ℝ =>
      Psk (NL j) (NR j) QR (f j) β (τ j) Λ (yv (NR j) (Bθ j) (κ j) z.1) z.2 := fun j => by
    have h3 := (continuous_Psk (hS j) (f j) β (τ j) hΛ).measurable.comp
      (((measurable_yv (NR j) (Bθ j) (κ j)).comp measurable_fst).prodMk measurable_snd)
    exact h3
  have hFb : ∀ j (z : ((ℕ → ℝ) × (Fin (N j + 1 + 1) → ℝ)) × ℝ),
      ‖Psk (NL j) (NR j) QR (f j) β (τ j) Λ (yv (NR j) (Bθ j) (κ j) z.1) z.2‖ ≤ trace QR := fun j z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Psk_nonneg (hS j) _ _ _ hΛ _ _)]
    exact Psk_le_tr (hS j) _ _ _ hΛ _ _
  -- Fubini
  have hswap : ∀ j, ∫ u, (∫ t in (0 : ℝ)..1, Psk (NL j) (NR j) QR (f j) β (τ j) Λ
      (yv (NR j) (Bθ j) (κ j) u) t) ∂(PU (N j)) = ∫ t in (0 : ℝ)..1, h j t := fun j => by
    symm
    refine intervalIntegral_integral_swap ?_
    rw [uIoc_of_le zero_le_one]
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    refine (integrable_const (trace QR)).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have h3 := (hFm j).comp (measurable_snd.prodMk measurable_fst)
      exact h3.aestronglyMeasurable
    · exact hFb j (z.2, z.1)
  refine Tendsto.congr (fun j => (hswap j).symm) ?_
  -- pointwise limits
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun j => h j t) atTop (𝓝 0) := by
    intro t ht
    have hfac := fun j => exists_fac (CtA_posSemidef (hS j) ht (hΛ.psd t ht) : (CtA (NL j) (NR j) QR t (Apath Λ t)).PosSemidef)
    choose M F hF using hfac
    have hrep : ∀ j, h j t = ∫ v, ovAvg ((gaussPi (M j + 1)).prod (gaussPi (N j + 1 + 1)))
        (fun ω => Gw (F j) 0 (Bpad (Bθ j)) (fun x => f j (NL j x.1) (NR j x.2)) β (τ j / 2) (rT j v) 1 ω)
        (NR j) 2 skF ∂nuU := fun j =>
      skew_rep (hS j) (hinj j) (f j) hΛ hβ.ne' (τ j) (Bθ j) (κ j) ht (F j) (hF j)
    simp_rw [hrep]
    set c0 : ℝ := |frob QL QR| + |lam0| * ∑ e : Fin k × Fin k, |QR e.1 e.2|
    have hc0 : 0 ≤ c0 := by positivity
    set aj : ℕ → ℝ := fun j => a8 (n j)
    have ha1 : ∀ j, 1 ≤ aj j := fun j => one_le_a8 (hn1 j)
    set ρ : ℕ → ℝ := fun j => aj j ^ 4 * √c0
    have hρ : ∀ j, 0 ≤ ρ j := fun j => by have := ha1 j; simp only [ρ]; positivity
    have hrow : ∀ j (x : Fin (a j) × Fin (b j)), (F j * (F j)ᵀ) x x + ((0 : Matrix _ (Fin (M j + 1)) ℝ) *
        (0 : Matrix _ (Fin (M j + 1)) ℝ)ᵀ) x x ≤ ρ j ^ 2 := fun j x => by
      rw [hF j, CtA_diag (hS j), Matrix.zero_mul, Matrix.zero_apply, add_zero]
      have e : ρ j ^ 2 = aj j ^ 8 * c0 := by
        simp only [ρ]; rw [mul_pow, Real.sq_sqrt hc0]; ring
      rw [e, a8_sq8 (by linarith [hn1 j])]
      have hA := frob_le_lam (Q := QR) (abs_Apath_le hl ht)
      have h1 := le_abs_self (frob QL QR)
      have hn0 : (0 : ℝ) ≤ n j := by linarith [hn1 j]
      nlinarith
    set G : ∀ j, (ℕ → ℝ) → (Fin (M j + 1) → ℝ) × (Fin (N j + 1 + 1) → ℝ) → Fin (b j) → ℝ :=
      fun j v ω R => Gw (F j) 0 (Bpad (Bθ j)) (fun x => f j (NL j x.1) (NR j x.2)) β (τ j / 2) (rT j v) 1 ω R
    have hGm : ∀ j x, Measurable fun z : (ℕ → ℝ) × ((Fin (M j + 1) → ℝ) × (Fin (N j + 1 + 1) → ℝ)) =>
        G j z.1 z.2 x := fun j x => by
      have hc := continuous_Gw (F j) 0 (Bpad (Bθ j)) (fun x => f j (NL j x.1) (NR j x.2)) β (τ j / 2) x
      have hemb : Continuous fun z : (ℕ → ℝ) × ((Fin (M j + 1) → ℝ) × (Fin (N j + 1 + 1) → ℝ)) =>
          ((rT j z.1, (1 : ℝ)), z.2) :=
        (((continuous_rT j).comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
      have h3 := hc.comp hemb
      exact h3.measurable
    have hG0 : ∀ j v ω x, 0 ≤ G j v ω x := fun j v ω x => (pw_pos _ _ _ _).le
    have hG1 : ∀ j v ω, ∑ x, G j v ω x = 1 := fun j v ω => pw_sum _ _ _
    have hinv : ∀ K : ℝ, Tendsto (fun j => K / aj j) atTop (𝓝 0) := fun K =>
      tendsto_const_nhds.div_atTop ha_tend
    have hgg : ∀ s, 2 ≤ s → ∀ Φ : (Fin s → Fin s → Matrix (Fin k) (Fin k) ℝ) → ℝ, Continuous Φ →
        (∀ w, |Φ w| ≤ 1) → ∀ (q r : ℕ) (lam : Fin r → Fin k → ℚ) (ns : Fin r → ℕ), (∀ j a, |lam j a| ≤ 1) →
          Tendsto (fun j => ∫ v, |ggDefectOv ((gaussPi (M j + 1)).prod (gaussPi (N j + 1 + 1))) (G j v)
            (NR j) s Φ (covMono q (fun i a => (lam i a : ℝ)) ns)| ∂nuU) atTop (𝓝 0) := by
      intro s hs Φ _ hΦ q r lam ns _
      obtain ⟨i, hi⟩ := thetaEnum_surj k ⟨(q, r), (lam, ns)⟩
      set K : ℝ := |covθ (thetaEnum k i) QR| * (22 * 2 ^ (i + 1) * (2 * (1 + √(β * √c0 + 2))))
      refine squeeze_zero' (Eventually.of_forall fun j => integral_nonneg fun _ => abs_nonneg _) ?_ (hinv K)
      filter_upwards [eventually_gt_atTop i] with j hj
      have hτ2 : 0 < τ j / 2 := by have := ha1 j; simp only [τ]; positivity
      have h1 := gg_slot_t (hS j).hp (hS j).hR (A := F j) (B := 0) (by simp) (hρ j) (hrow j)
        (pertCov_pad (hB j)) (fun x => f j (NL j x.1) (NR j x.2)) hβ hτ2 (t := 1) ⟨zero_le_one, le_rfl⟩ hs Φ hΦ hj hi
      refine h1.trans ?_
      have hr := gg_rate (ha1 j) hβ.le (Real.sqrt_nonneg c0)
      have hle : (1 + √(β * ρ j + 2 * (τ j / 2))) / (τ j / 2) ≤
          2 * ((1 + √(β * (aj j ^ 4 * √c0) + 2 * aj j ^ 3)) / aj j ^ 3) := by
        have ha3 : 0 < aj j ^ 3 := by have := ha1 j; positivity
        have hs1 : √(β * ρ j + 2 * (τ j / 2)) ≤ √(β * (aj j ^ 4 * √c0) + 2 * aj j ^ 3) := by
          refine Real.sqrt_le_sqrt ?_
          simp only [ρ, τ]; nlinarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < τ j / 2)]
        simp only [τ]
        rw [show 2 * ((1 + √(β * (aj j ^ 4 * √c0) + 2 * aj j ^ 3)) / aj j ^ 3) * (a8 (n j) ^ 3 / 2) =
          1 + √(β * (aj j ^ 4 * √c0) + 2 * aj j ^ 3) by
            have : a8 (n j) ≠ 0 := by have := ha1 j; simp only [aj] at this; positivity
            simp only [aj]; field_simp]
        linarith
      have e2 : K / aj j = |covθ (thetaEnum k i) QR| * (22 * 2 ^ (i + 1) * (2 * ((1 + √(β * √c0 + 2)) / aj j))) := by
        simp only [K]; ring
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (hle.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left hr (by norm_num)
    have hSk := mgordon_step4 hsync hQR p hp (fun j => Fin (b j)) NR (fun j => (hS j).hR)
      (fun j => (Fin (M j + 1) → ℝ) × (Fin (N j + 1 + 1) → ℝ))
      (fun j => (gaussPi (M j + 1)).prod (gaussPi (N j + 1 + 1))) nuU G hGm hG0 hG1 hgg
    exact hSk
  -- dominated convergence in `t`
  have hhm : ∀ j, Measurable (h j) := fun j => by
    have h3 := ((hFm j).stronglyMeasurable.integral_prod_left' (μ := PU (N j))).measurable
    exact h3
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  suffices hsuf : Tendsto (fun j => ∫ t in Ioc (0 : ℝ) 1, h j t) atTop (𝓝 (∫ t in Ioc (0 : ℝ) 1, (0 : ℝ))) by
    simpa using hsuf
  refine tendsto_integral_of_dominated_convergence (fun _ => trace QR) (fun j => (hhm j).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun t => ?_) ?_
  · rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const (trace QR))
      (Eventually.of_forall fun u => ?_)).trans (by simp)
    have := hFb j (u, t)
    rwa [Real.norm_eq_abs] at this
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hlim t (Ioc_subset_Icc_self ht)

end SkewVanish

/-! ### One size: nets, the identity and the perturbation -/

section Size

variable {n p k a b T N : ℕ} [NeZero a] [NeZero b]

/-- The net constant `E_n(Â)` of `EVc_net_le`. -/
def Enet (n p k : ℕ) (QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
    √(p * k + 1) * √(frob Ah Ah) + √(n * k + 1) * √(frob Bh Bh))

lemma coe_image_univ {m : ℕ} {X : Type*} [DecidableEq X] (N : Fin m → X) :
    ((Finset.univ.image N : Finset X) : Set X) = Set.range N := by
  simp

/-- **`thm:sympath` at one size**, for `δ`-nets given as maps. -/
theorem size_bound {QL QR Ah Bh Ah0 : Matrix (Fin k) (Fin k) ℝ} (hn : 0 < n) (hp : 0 < p) (hQL : QL.PosDef)
    (hQR : QR.PosDef) (hBh : Bh * Bhᵀ = QR) {SL : Set (Mat n k)} {SR : Set (Mat p k)}
    (hL : ∀ L ∈ SL, OnShell (n : ℝ) QL L) (hR : ∀ R ∈ SR, OnShell (p : ℝ) QR R)
    {f : Mat n k → Mat p k → ℝ} {ϖ : ℝ → ℝ} (hϖm : Monotone ϖ) (hf : ModCont ϖ SL SR f) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} (hNL : IsNet (n : ℝ) SL NL δ) (hNR : IsNet (p : ℝ) SR NR δ)
    (hinj : Function.Injective NR) {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ)
    (hAh0 : Ah0 * Ah0ᵀ = Apath Λ 0) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    {Bθ : Fin T → Matrix (Fin b) (Fin (N + 1)) ℝ} {K : Fin T → Fin b → Fin b → ℝ} (hB : PertCov Bθ K)
    {κ : Fin T → ℝ} (hκ : ∀ θ R, K θ R R = κ θ) :
    |(EVc Ah Bh SL SR f 1 - EVc Ah0 Bh SL SR f 0) -
        β * n / 2 * ∫ u, (∫ t in (0 : ℝ)..1, Psym NL NR QR f β τ Λ (yv NR Bθ κ u) t) ∂(PU N)| ≤
      δ * (Enet n p k QL QR Ah Bh + Enet n p k QL QR Ah0 Bh) + 2 * (n * ϖ δ) +
        2 * (τ / β * √(2 * log (2 * b))) +
        β * n / 2 * (trace QL * ∫ u, (∫ t in (0 : ℝ)..1, Psk NL NR QR f β τ Λ (yv NR Bθ κ u) t) ∂(PU N)) +
        epsBM (Fin a) (Fin b) β 1 := by
  classical
  have hS : OnShells NL NR QL QR := ⟨hn, hp, hQL, hQR, fun i => hL _ (hNL.1 i), fun i => hR _ (hNR.1 i)⟩
  set FL : Finset (Mat n k) := Finset.univ.image NL
  set FR : Finset (Mat p k) := Finset.univ.image NR
  have hFL : (FL : Set (Mat n k)) = Set.range NL := coe_image_univ NL
  have hFR : (FR : Set (Mat p k)) = Set.range NR := coe_image_univ NR
  have hFLs : ↑FL ⊆ SL := by rw [hFL]; rintro _ ⟨i, rfl⟩; exact hNL.1 i
  have hFRs : ↑FR ⊆ SR := by rw [hFR]; rintro _ ⟨i, rfl⟩; exact hNR.1 i
  have hFL0 : (FL : Set (Mat n k)).Nonempty := by rw [hFL]; exact Set.range_nonempty NL
  have hFR0 : (FR : Set (Mat p k)).Nonempty := by rw [hFR]; exact Set.range_nonempty NR
  have hFLc : ∀ L ∈ SL, ∃ L' ∈ FL, √(frob (L - L') (L - L')) / √(n : ℝ) ≤ δ := fun L hL' => by
    obtain ⟨i, hi⟩ := hNL.2 L hL'
    exact ⟨NL i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  have hFRc : ∀ R ∈ SR, ∃ R' ∈ FR, √(frob (R - R') (R - R')) / √(p : ℝ) ≤ δ := fun R hR' => by
    obtain ⟨i, hi⟩ := hNR.2 R hR'
    exact ⟨NR i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  have hL0 : SL.Nonempty := ⟨NL 0, hNL.1 0⟩
  have hR0 : SR.Nonempty := ⟨NR 0, hNR.1 0⟩
  have hBf := f_bdd_net hϖm hf hFLs hFRs hFLc hFRc
  have h1 := EVc_net_le (Ah := Ah) (Bh := Bh) hn hp hL hR hL0 hR0 hBf hϖm hf hFLs hFRs hFL0 hFR0 hFLc hFRc hδ0
    (t := 1) ⟨zero_le_one, le_rfl⟩
  have h0 := EVc_net_le (Ah := Ah0) (Bh := Bh) hn hp hL hR hL0 hR0 hBf hϖm hf hFLs hFRs hFL0 hFR0 hFLc hFRc hδ0
    (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [hFL, hFR] at h1 h0
  obtain ⟨e1, -⟩ := EVc_range_eq (At := Ah) hn hp hBh NL NR f
  obtain ⟨-, e0⟩ := EVc_range_eq (At := Ah0) hn hp hBh NL NR f
  rw [e1] at h1
  rw [e0, hAh0] at h0
  have hc := core_avg hS hinj f hΛ hβ hτ hB hκ (N := N)
  unfold Enet
  rw [abs_le] at h1 h0 hc ⊢
  constructor <;> nlinarith [h1.1, h1.2, h0.1, h0.2, hc.1, hc.2]

end Size


/-! ### Assembly -/

lemma a8_cube {x : ℝ} (hx : 0 ≤ x) : a8 x ^ 3 = x ^ (3 / 8 : ℝ) := by
  have h : a8 x = x ^ (1 / 8 : ℝ) := by
    unfold a8
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx, ← Real.rpow_mul hx]
    norm_num
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma frob_Ah0_le {k : ℕ} {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} {lam0 : ℝ} (hl : ∀ t a b, |Λ t a b| ≤ lam0)
    {Ah0 : Matrix (Fin k) (Fin k) ℝ} (hAh0 : Ah0 * Ah0ᵀ = Apath Λ 0) : frob Ah0 Ah0 ≤ k * |lam0| := by
  rw [frob_eq_trace, Matrix.trace_mul_comm, hAh0, Matrix.trace]
  calc ∑ a, Apath Λ 0 a a ≤ ∑ _a : Fin k, |lam0| :=
        Finset.sum_le_sum fun a _ => (le_abs_self _).trans ((abs_Apath_le hl ⟨le_rfl, zero_le_one⟩ a a).trans
          (le_abs_self _))
    _ = k * |lam0| := by simp

set_option maxHeartbeats 1600000 in
/-- `thm:sympath` with the hypothesis `k = 1 ∨ fact:sync` (for `k = 1` the skew term vanishes identically). -/
theorem thm_sympath' {k : ℕ} (hsync : k = 1 ∨ SyncFact) {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ)
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j)) (lam0 : ℝ) :
    ∃ C > 0, ∀ (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ), PathLam Λ → (∀ t a b, |Λ t a b| ≤ lam0) →
      ∀ (Ah0 : Matrix (Fin k) (Fin k) ℝ), Ah0 * Ah0ᵀ = Apath Λ 0 →
      ∀ β ≥ 1, ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ ∀ j,
        ∃ (a b : ℕ) (_ : NeZero a) (_ : NeZero b) (NL : Fin a → Mat (n j) k) (NR : Fin b → Mat (p j) k)
          (U : Type) (_ : MeasurableSpace U) (Pu : Measure U) (Y : U → Mat (p j) k → ℝ),
          IsNet (n j) (SL j) NL δ ∧ IsNet (p j) (SR j) NR δ ∧ IsProbabilityMeasure Pu ∧
          (∀ R, ∃ v ≤ (1 : NNReal), Pu.map (fun u => Y u R) = ProbabilityTheory.gaussianReal 0 v) ∧
          |(EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j -
            β / 2 * ∫ u, (∫ t in (0 : ℝ)..1, pertPairE NL NR QR (f j) β 1 ((n j : ℝ) ^ (3 / 8 : ℝ)) t
              (Apath Λ t) (Y u) fun x y => frob (symPart (cg (n j : ℝ) (NL x.1) (NL y.1)) - Λ t)
                (symPart (cg (p j : ℝ) (NR x.2) (NR y.2)) - QR)) ∂Pu| ≤
            ρ j + C * (δ + ϖ δ + log (C / δ) / β) := by
  classical
  obtain ⟨CL, hCL, hnetL⟩ := net_exists k QL
  obtain ⟨CR, hCR, hnetR⟩ := net_exists k QR
  have hα := hS.hα
  set Y0 : ℝ := √(frob Ah Ah) + √(k * |lam0|)
  set Cm : ℝ := √((32 * gm 1 + 1) * (2 + 1 / α)) * (√(trace QR) + √(trace QL)) +
    √((1 / α + 1) * k + 1) * Y0 + √(k + 1) * √(frob Bh Bh)
  set C : ℝ := max (max CL CR) (max (2 * Cm) (max 2 (k * (2 + 1 / α))))
  have hC2 : 2 ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hCm : 2 * Cm ≤ C := le_max_of_le_right (le_max_left _ _)
  have hCk : k * (2 + 1 / α) ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hCL' : CL ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCR' : CR ≤ C := le_max_of_le_left (le_max_right _ _)
  refine ⟨C, by linarith, ?_⟩
  intro Λ hΛ hl Ah0 hAh0 β hβ δ hδ
  have hβ0 : 0 < β := by linarith
  have hδ0 : 0 < δ := hδ.1
  set Lg := log (C / δ)
  have hLg : 0 ≤ Lg := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith [hδ.2])
  -- nets
  have hnets : ∀ j, ∃ (NL : Finset (Mat (n j) k)) (NR : Finset (Mat (p j) k)), ↑NL ⊆ SL j ∧ ↑NR ⊆ SR j ∧
      (NL.card : ℝ) ≤ (CL / δ) ^ (n j * k) ∧ (NR.card : ℝ) ≤ (CR / δ) ^ (p j * k) ∧
      (∀ L ∈ SL j, ∃ L' ∈ NL, √(frob (L - L') (L - L')) / √(n j : ℝ) ≤ δ) ∧
      (∀ R ∈ SR j, ∃ R' ∈ NR, √(frob (R - R') (R - R')) / √(p j : ℝ) ≤ δ) := fun j => by
    obtain ⟨NL, h1, h2, h3⟩ := hnetL (n j) (hS.hpos j).1 (SL j) (hS.shL j) δ hδ
    obtain ⟨NR, h1', h2', h3'⟩ := hnetR (p j) (hS.hpos j).2 (SR j) (hS.shR j) δ hδ
    exact ⟨NL, NR, h1, h1', h2, h2', h3, h3'⟩
  choose NLf NRf hNLs hNRs hcardL hcardR hcovL hcovR using hnets
  set a : ℕ → ℕ := fun j => (NLf j).card
  set b : ℕ → ℕ := fun j => (NRf j).card
  have ha0 : ∀ j, a j ≠ 0 := fun j => by
    obtain ⟨L, hL⟩ := hS.neL j; obtain ⟨L', h', -⟩ := hcovL j L hL
    exact Finset.card_ne_zero_of_mem h'
  have hb0 : ∀ j, b j ≠ 0 := fun j => by
    obtain ⟨R, hR⟩ := hS.neR j; obtain ⟨R', h', -⟩ := hcovR j R hR
    exact Finset.card_ne_zero_of_mem h'
  haveI : ∀ j, NeZero (a j) := fun j => ⟨ha0 j⟩
  haveI : ∀ j, NeZero (b j) := fun j => ⟨hb0 j⟩
  set NL : ∀ j, Fin (a j) → Mat (n j) k := fun j i => ((NLf j).equivFin.symm i).1
  set NR : ∀ j, Fin (b j) → Mat (p j) k := fun j i => ((NRf j).equivFin.symm i).1
  have hNLnet : ∀ j, IsNet (n j : ℝ) (SL j) (NL j) δ := fun j =>
    ⟨fun i => hNLs j ((NLf j).equivFin.symm i).2, fun L hL => by
      obtain ⟨L', h', hd⟩ := hcovL j L hL
      refine ⟨(NLf j).equivFin ⟨L', h'⟩, ?_⟩
      simpa [NL] using hd⟩
  have hNRnet : ∀ j, IsNet (p j : ℝ) (SR j) (NR j) δ := fun j =>
    ⟨fun i => hNRs j ((NRf j).equivFin.symm i).2, fun R hR => by
      obtain ⟨R', h', hd⟩ := hcovR j R hR
      refine ⟨(NRf j).equivFin ⟨R', h'⟩, ?_⟩
      simpa [NR] using hd⟩
  have hinj : ∀ j, Function.Injective (NR j) := fun j =>
    Subtype.val_injective.comp (NRf j).equivFin.symm.injective
  have hLsh : ∀ j i, OnShell (n j : ℝ) QL (NL j i) := fun j i => hS.shL j _ ((hNLnet j).1 i)
  have hRsh : ∀ j i, OnShell (p j : ℝ) QR (NR j i) := fun j i => hS.shR j _ ((hNRnet j).1 i)
  have hSj : ∀ j, OnShells (NL j) (NR j) QL QR := fun j =>
    ⟨(hS.hpos j).1, (hS.hpos j).2, hS.hQL, hS.hQR, hLsh j, hRsh j⟩
  have hpert := fun j => exists_pert (QR := QR) (hS.hpos j).2 (hRsh j) j
  choose N Bθ hB using hpert
  have hdiag := fun j (θ : Fin j) => Kslot_diag (QR := QR) (hS.hpos j).2 (hRsh j) (θ : ℕ)
  choose κ hκ using hdiag
  set τ : ℕ → ℝ := fun j => (n j : ℝ) ^ (3 / 8 : ℝ)
  have hτa : ∀ j, a8 (n j) ^ 3 = τ j := fun j => a8_cube (Nat.cast_nonneg _)
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _
  set Jint : ℕ → ℝ := fun j => ∫ u, (∫ t in (0 : ℝ)..1, Psym (NL j) (NR j) QR (f j) β (τ j) Λ
    (yv (NR j) (Bθ j) (κ j) u) t) ∂(PU (N j))
  set Ks : ℕ → ℝ := fun j => ∫ u, (∫ t in (0 : ℝ)..1, Psk (NL j) (NR j) QR (f j) β (τ j) Λ
    (yv (NR j) (Bθ j) (κ j) u) t) ∂(PU (N j))
  set E : ℕ → ℝ := fun j =>
    (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j - β / 2 * Jint j
  set Bd : ℝ := C * (δ + ϖ δ + Lg / β)
  have hstat : ∀ j, ∫ u, (∫ t in (0 : ℝ)..1, pertPairE (NL j) (NR j) QR (f j) β 1 (τ j) t (Apath Λ t)
      (Yst (NR j) (Bθ j) (κ j) u) fun x y => frob (symPart (cg (n j : ℝ) (NL j x.1) (NL j y.1)) - Λ t)
        (symPart (cg (p j : ℝ) (NR j x.2) (NR j y.2)) - QR)) ∂(PU (N j)) = Jint j := fun j => by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact (pertPairE_eq_PhiD _ _ _ _ _ _ _ _ _ _).trans (Psym_eq (hSj j) (f j) β (τ j) hΛ _ ht)
  -- the key estimate
  have hn1 : ∀ j, (1 : ℝ) ≤ n j := fun j => by exact_mod_cast (hS.hpos j).1
  have hp_tend : Tendsto p atTop atTop := by
    have h1 : ∀ᶠ j in atTop, (n j : ℝ) / p j ≤ 2 * α :=
      ((tendsto_order.1 hS.hnp).2 (2 * α) (by linarith)).mono fun j hj => hj.le
    have h2 : Tendsto (fun j => (n j : ℝ) / (2 * α)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hS.hn).atTop_div_const (by linarith)
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop (h1.mono fun j hj => ?_) h2)
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hS.hpos j).2
    rw [div_le_iff₀ hp0] at hj
    rw [div_le_iff₀ (by linarith)]
    linarith
  set aj : ℕ → ℝ := fun j => a8 (n j)
  have ha_tend : Tendsto aj atTop atTop := tendsto_a8.comp (tendsto_natCast_atTop_atTop.comp hS.hn)
  have ha1 : ∀ j, 1 ≤ aj j := fun j => one_le_a8 (hn1 j)
  have hsk := skew_vanish hsync hp_tend hn1 NL NR hSj hinj f hΛ hl hβ0 Bθ hB κ ha_tend
  simp_rw [hτa] at hsk
  have key : ∀ ε > 0, ∀ᶠ j in atTop, |E j| ≤ Bd + ε := by
    intro ε hε
    have E1 : ∀ᶠ j in atTop, (p j : ℝ) / n j ≤ 1 / α + 1 := by
      have h := hS.hnp.inv₀ hα.ne'
      refine ((tendsto_order.1 h).2 (α⁻¹ + 1) (by linarith)).mono fun j hj => ?_
      rw [inv_div] at hj; rw [one_div]; exact hj.le
    have E2 : ∀ᶠ j in atTop, β / 2 * trace QL * Ks j < ε / 2 := by
      have h := hsk.const_mul (β / 2 * trace QL)
      rw [mul_zero] at h
      exact (tendsto_order.1 h).2 _ (by positivity)
    set W : ℝ := 2 + 2 * ((1 / α + 1) * k * Lg)
    have E3 : ∀ᶠ j in atTop, 4 * √W / β / aj j < ε / 2 :=
      (tendsto_order.1 (tendsto_const_nhds.div_atTop ha_tend)).2 _ (by positivity)
    filter_upwards [E1, E2, E3] with j hj1 hj2 hj3
    have hnr : (0 : ℝ) < n j := by linarith [hn1 j]
    have hpn1 : (p j : ℝ) ≤ (1 / α + 1) * n j := by rwa [div_le_iff₀ hnr] at hj1
    have sb := size_bound (Ah := Ah) (hS.hpos j).1 (hS.hpos j).2 hS.hQL hS.hQR hS.hBh (hS.shL j) (hS.shR j)
      hϖ.mono (hf j) hδ0.le (hNLnet j) (hNRnet j) (hinj j) hΛ hAh0 hβ0 (hτ0 j) (hB j) (hκ j) (N := N j)
    -- B1: nets
    have hX : 0 ≤ √(trace QR) + √(trace QL) := by positivity
    have hEn1 := En_le (k := k) hα (hn1 j) hpn1 (X := √(trace QR) + √(trace QL)) (Y := √(frob Ah Ah))
      (Z := √(frob Bh Bh)) hX (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hEn0 := En_le (k := k) hα (hn1 j) hpn1 (X := √(trace QR) + √(trace QL)) (Y := √(frob Ah0 Ah0))
      (Z := √(frob Bh Bh)) hX (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hY1 : √(frob Ah Ah) ≤ Y0 := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hY0 : √(frob Ah0 Ah0) ≤ Y0 :=
      (Real.sqrt_le_sqrt (frob_Ah0_le hl hAh0)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    have hs1 : 0 ≤ √((1 / α + 1) * k + 1) := Real.sqrt_nonneg _
    have B1 : δ * (Enet (n j) (p j) k QL QR Ah Bh + Enet (n j) (p j) k QL QR Ah0 Bh) ≤ n j * (C * δ) := by
      have h1 : Enet (n j) (p j) k QL QR Ah Bh ≤ n j * Cm := by
        refine hEn1.trans (mul_le_mul_of_nonneg_left ?_ hnr.le)
        have := mul_le_mul_of_nonneg_left hY1 hs1; simp only [Cm]; linarith
      have h0 : Enet (n j) (p j) k QL QR Ah0 Bh ≤ n j * Cm := by
        refine hEn0.trans (mul_le_mul_of_nonneg_left ?_ hnr.le)
        have := mul_le_mul_of_nonneg_left hY0 hs1; simp only [Cm]; linarith
      have h2 : n j * Cm + n j * Cm ≤ n j * C := by nlinarith
      nlinarith
    -- the modulus
    have B5 : 2 * (n j * ϖ δ) ≤ n j * (C * ϖ δ) := by
      have h0 := hϖ.nonneg δ
      have h1 : 2 * ϖ δ ≤ C * ϖ δ := mul_le_mul_of_nonneg_right hC2 h0
      have h2 := mul_le_mul_of_nonneg_left h1 hnr.le
      linarith
    -- card bounds
    have hlogL : log (a j) ≤ n j * k * Lg := by
      have hc : (0 : ℝ) < a j := by exact_mod_cast Nat.pos_of_ne_zero (ha0 j)
      have h1 := Real.log_le_log hc (hcardL j)
      rw [Real.log_pow] at h1
      have h2 : log (CL / δ) ≤ Lg := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hCL' hδ0.le)
      push_cast at h1
      nlinarith [Nat.cast_nonneg (α := ℝ) (n j), Nat.cast_nonneg (α := ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (n j)) (Nat.cast_nonneg (α := ℝ) k)]
    have hlogR : log (b j) ≤ p j * k * Lg := by
      have hc : (0 : ℝ) < b j := by exact_mod_cast Nat.pos_of_ne_zero (hb0 j)
      have h1 := Real.log_le_log hc (hcardR j)
      rw [Real.log_pow] at h1
      have h2 : log (CR / δ) ≤ Lg := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hCR' hδ0.le)
      push_cast at h1
      nlinarith [Nat.cast_nonneg (α := ℝ) (p j), Nat.cast_nonneg (α := ℝ) k,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (p j)) (Nat.cast_nonneg (α := ℝ) k)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkL : 0 ≤ (k : ℝ) * Lg := mul_nonneg hk0 hLg
    -- B4: entropy
    have B4 : epsBM (Fin (a j)) (Fin (b j)) β 1 ≤ n j * (C * Lg / β) := by
      simp only [epsBM, Fintype.card_fin, mul_one]
      rw [← add_div]
      have h1 : (p j : ℝ) * k * Lg ≤ (1 / α + 1) * n j * (k * Lg) := by
        have := mul_le_mul_of_nonneg_right hpn1 hkL; linarith
      have h2 : log (a j) + log (b j) ≤ n j * (k * (2 + 1 / α) * Lg) := by nlinarith
      have h3 : n j * (k * (2 + 1 / α) * Lg) ≤ n j * (C * Lg) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCk hLg) hnr.le
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hβ0]
      linarith
    -- B3: skew
    have B3 : β * n j / 2 * (trace QL * Ks j) ≤ n j * (ε / 2) := by
      have e : β * n j / 2 * (trace QL * Ks j) = n j * (β / 2 * trace QL * Ks j) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hj2.le hnr.le
    -- B2: perturbation
    have B2 : 2 * (τ j / β * √(2 * log (2 * (b j : ℝ)))) ≤ n j * (ε / 2) := by
      have hc : (0 : ℝ) < b j := by exact_mod_cast Nat.pos_of_ne_zero (hb0 j)
      rw [Real.log_mul two_ne_zero hc.ne']
      have hl2 : log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
      have hW : 2 * (log 2 + log (b j)) ≤ W * n j := by
        have h1 : (p j : ℝ) * k * Lg ≤ (1 / α + 1) * k * Lg * n j := by
          have := mul_le_mul_of_nonneg_right hpn1 hkL; linarith
        have h2 : (1 / α + 1) * k * Lg * n j ≥ 0 := by positivity
        simp only [W]; nlinarith [hn1 j]
      have hs : √(2 * (log 2 + log (b j))) ≤ √W * aj j ^ 4 := by
        rw [a8_sq4 hnr.le, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hW
      have ha := ha1 j
      have ha0' : 0 < aj j := by linarith
      have h8 : (n j : ℝ) = aj j ^ 8 := (a8_sq8 hnr.le).symm
      have h3 : 4 * √W / β < aj j * (ε / 2) := by have := (div_lt_iff₀ ha0').1 hj3; linarith
      rw [← hτa j]
      calc 2 * (aj j ^ 3 / β * √(2 * (log 2 + log (b j))))
          ≤ 2 * (aj j ^ 3 / β * (√W * aj j ^ 4)) := by gcongr
        _ = aj j ^ 7 * (4 * √W / β) / 2 := by ring
        _ ≤ aj j ^ 7 * (aj j * (ε / 2)) / 2 := by gcongr
        _ ≤ aj j ^ 7 * (aj j * (ε / 2)) := by
          have : 0 ≤ aj j ^ 7 * (aj j * (ε / 2)) := by positivity
          linarith
        _ = n j * (ε / 2) := by rw [h8]; ring
    -- conclusion
    have hE : E j = ((EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah0 Bh (SL j) (SR j) (f j) 0) -
        β * n j / 2 * Jint j) / n j := by
      simp only [E]; field_simp
    rw [hE, abs_div, abs_of_pos hnr, div_le_iff₀ hnr]
    have hBd : (Bd + ε) * n j = n j * (C * δ) + n j * (C * ϖ δ) + n j * (C * Lg / β) + n j * ε := by
      simp only [Bd]; ring
    rw [hBd]
    linarith [sb, B1, B2, B3, B4, B5]
  refine ⟨fun j => max 0 (|E j| - Bd), ?_, fun j => ?_⟩
  · refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun j => lt_of_lt_of_le hc (le_max_left _ _),
      fun c hc => ?_⟩
    filter_upwards [key (c / 2) (by linarith)] with j hj
    exact max_lt hc (by linarith)
  · refine ⟨a j, b j, inferInstance, inferInstance, NL j, NR j, _, inferInstance, PU (N j),
      Yst (NR j) (Bθ j) (κ j), hNLnet j, hNRnet j, inferInstance,
      fun R => ⟨1, le_rfl, law_Yst (hB j) (hκ j) (NR j) R⟩, ?_⟩
    rw [hstat j]
    show |E j| ≤ max 0 (|E j| - Bd) + Bd
    linarith [le_max_right 0 (|E j| - Bd)]

/-! ### The statements -/

/-- **`thm:sympath`** (symmetric path identity, `k ≥ 1`), modulo `fact:sync`. Under the hypotheses of Paper II's
`thm:mgordon` (`ShellSeq`, `ModCont`) and a path `Λ` with `‖Λ(t)‖ ≤ λ₀`: there is `C` depending only on
`k, α, Q_L, Q_R, λ₀` such that for `β ≥ 1`, `m = 1`, `δ ∈ (0,1)` there are `ρ_n → 0` and, for each `n`, `δ`-nets
of `I_L`, `I_R` and a perturbation `τ_nY_u(R)`, `τ_n = n^{3/8}`, `Y_u(R)` centred Gaussian of variance `≤ 1` under
`E_u`, with
`|(E V₁ − E V₀^{A(0)})/n − (β/2) E_u ∫₀¹ E⟨⟨sym Γ_L¹² − Λ(t), sym Γ_R¹² − Q_R⟩_F⟩^u_t dt| ≤
ρ_n + C(δ + ϖ(δ) + log(C/δ)/β)`. (`Âₜ` is any factor of `A(0)`; the operator-norm bound on `Λ` is entrywise.) -/
theorem thm_sympath (hsync : SyncFact) {k : ℕ} {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ)
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j)) (lam0 : ℝ) :
    ∃ C > 0, ∀ (Λ : ℝ → Matrix (Fin k) (Fin k) ℝ), PathLam Λ → (∀ t a b, |Λ t a b| ≤ lam0) →
      ∀ (Ah0 : Matrix (Fin k) (Fin k) ℝ), Ah0 * Ah0ᵀ = Apath Λ 0 →
      ∀ β ≥ 1, ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ ∀ j,
        ∃ (a b : ℕ) (_ : NeZero a) (_ : NeZero b) (NL : Fin a → Mat (n j) k) (NR : Fin b → Mat (p j) k)
          (U : Type) (_ : MeasurableSpace U) (Pu : Measure U) (Y : U → Mat (p j) k → ℝ),
          IsNet (n j) (SL j) NL δ ∧ IsNet (p j) (SR j) NR δ ∧ IsProbabilityMeasure Pu ∧
          (∀ R, ∃ v ≤ (1 : NNReal), Pu.map (fun u => Y u R) = ProbabilityTheory.gaussianReal 0 v) ∧
          |(EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j -
            β / 2 * ∫ u, (∫ t in (0 : ℝ)..1, pertPairE NL NR QR (f j) β 1 ((n j : ℝ) ^ (3 / 8 : ℝ)) t
              (Apath Λ t) (Y u) fun x y => frob (symPart (cg (n j : ℝ) (NL x.1) (NL y.1)) - Λ t)
                (symPart (cg (p j : ℝ) (NR x.2) (NR y.2)) - QR)) ∂Pu| ≤
            ρ j + C * (δ + ϖ δ + log (C / δ) / β) :=
  thm_sympath' (Or.inr hsync) hS hϖ hf lam0


/-! ### Upper bounds from the symmetric identity (`cor:kbounds`) -/

section KBounds

variable {n p k a b : ℕ} [NeZero a] [NeZero b]

lemma symPart_smul' (c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : symPart (c • A) = c • symPart A := by
  ext i j; simp only [symPart, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]; ring

lemma symPart_sum' {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin k) (Fin k) ℝ) :
    symPart (∑ i ∈ s, A i) = ∑ i ∈ s, symPart (A i) := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul, Matrix.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]

lemma frob_sum_left' {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    frob (∑ i ∈ s, A i) M = ∑ i ∈ s, frob (A i) M := by
  rw [frob_comm, frob_sum_right]
  exact Finset.sum_congr rfl fun i _ => frob_comm _ _

/-- Averaging the overlap over two independent inner replicas gives the overlap of the inner means. -/
lemma sum_om_frob (c : ℝ) (X : Fin a → Mat n k) (w w' : Fin a → ℝ) (hw : ∑ L, w L = 1) (hw' : ∑ L, w' L = 1)
    (Λt M : Matrix (Fin k) (Fin k) ℝ) :
    ∑ L, ∑ L', w L * w' L' * frob (symPart (cg c (X L) (X L')) - Λt) M =
      frob (c⁻¹ • symPart ((∑ L, w L • X L)ᵀ * ∑ L', w' L' • X L') - Λt) M := by
  have e1 : (∑ L, w L • X L)ᵀ * ∑ L', w' L' • X L' = ∑ L, ∑ L', (w L * w' L') • ((X L)ᵀ * X L') := by
    rw [Matrix.transpose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun L' _ => ?_
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e1, symPart_sum', Finset.smul_sum, frob_sub_left, frob_sum_left']
  have e2 : ∀ L, frob (c⁻¹ • ∑ L', symPart ((w L * w' L') • ((X L)ᵀ * X L'))) M =
      ∑ L', w L * w' L' * frob (symPart (cg c (X L) (X L'))) M := fun L => by
    rw [Finset.smul_sum, frob_sum_left']
    refine Finset.sum_congr rfl fun L' _ => ?_
    rw [symPart_smul', smul_smul, frob_smul_left, cg, symPart_smul', frob_smul_left]
    ring
  simp_rw [symPart_sum', e2, frob_sub_left, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hw', mul_one, hw, one_mul]

/-- Under `sym(σ_Rᵀσ_{R'})/n ⪰ Λ` for `R ≠ R'`, the two-replica average of the symmetric bracket is `≤ 0`. -/
lemma avgPair_Dsym_nonpos {NL : Fin a → Mat n k} {NR : Fin b → Mat p k} {QL QR : Matrix (Fin k) (Fin k) ℝ}
    (hS : OnShells NL NR QL QR) {Λt : Matrix (Fin k) (Fin k) ℝ} (β : ℝ) (H : Fin a × Fin b → ℝ)
    (hpos : ∀ R R', R ≠ R' → ((n : ℝ)⁻¹ • symPart ((sigmaR NL β H R)ᵀ * sigmaR NL β H R') - Λt).PosSemidef) :
    avgPair β 1 H (Dsym NL NR QR Λt) ≤ 0 := by
  have hQRt : QRᵀ = QR := by
    have := hS.hQR.1; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hS.hp).ne'
  have e : avgPair β 1 H (Dsym NL NR QR Λt) = ∑ R, ∑ R', pw β 1 H R * pw β 1 H R' *
      ∑ L, ∑ L', om β H R L * om β H R' L' * Dsym NL NR QR Λt (L, R) (L', R') := by
    unfold avgPair
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp_rw [Fintype.sum_prod_type_right (f := fun y => _ * _ * Dsym NL NR QR Λt _ y)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L' _ => ?_
    simp only [wt]; ring
  rw [e]
  refine Finset.sum_nonpos fun R _ => Finset.sum_nonpos fun R' _ => ?_
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pw_pos _ _ _ _).le (pw_pos _ _ _ _).le) ?_
  simp only [Dsym]
  rw [sum_om_frob (n : ℝ) NL (om β H R) (om β H R') (om_sum β H R) (om_sum β H R')]
  by_cases hRR : R = R'
  · subst hRR
    rw [cg_self_of_shell hp (hS.hR R)]
    have : symPart QR - QR = 0 := by
      ext i j; simp only [symPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
        smul_eq_mul, Matrix.zero_apply]
      have := congrFun (congrFun hQRt i) j; simp only [transpose_apply] at this; rw [this]; ring
    rw [this]; simp [frob]
  · have hE := hpos R R' hRR
    have hEs : ((n : ℝ)⁻¹ • symPart ((sigmaR NL β H R)ᵀ * sigmaR NL β H R') - Λt)ᵀ =
        (n : ℝ)⁻¹ • symPart ((sigmaR NL β H R)ᵀ * sigmaR NL β H R') - Λt := by
      have := hE.1; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have h1 := frob_psd_ovR_sub_QR_nonpos hS hE ((0 : Fin a), R) ((0 : Fin a), R')
    have hsk : symPart (cg (p : ℝ) (NR R) (NR R')) - QR =
        (cg (p : ℝ) (NR R) (NR R') - QR) - skewPart (cg (p : ℝ) (NR R) (NR R')) := by
      have e := symPart_add_skewPart (cg (p : ℝ) (NR R) (NR R'))
      calc symPart (cg (p : ℝ) (NR R) (NR R')) - QR
          = (symPart (cg (p : ℝ) (NR R) (NR R')) + skewPart (cg (p : ℝ) (NR R) (NR R')) - QR) -
            skewPart (cg (p : ℝ) (NR R) (NR R')) := by abel
        _ = _ := by rw [e]
    have h2 : frob ((n : ℝ)⁻¹ • symPart ((sigmaR NL β H R)ᵀ * sigmaR NL β H R') - Λt)
        (symPart (cg (p : ℝ) (NR R) (NR R')) - QR) =
        frob ((n : ℝ)⁻¹ • symPart ((sigmaR NL β H R)ᵀ * sigmaR NL β H R') - Λt)
          (ovR NR ((0 : Fin a), R) ((0 : Fin a), R') - QR) := by
      rw [hsk, frob_sub_right, frob_skew_of_symm hEs, sub_zero]; rfl
    exact h2.le.trans h1

end KBounds

/-- `cor:kbounds` with the hypothesis `k = 1 ∨ fact:sync`. -/
theorem cor_kbounds' {k : ℕ} (hsync : k = 1 ∨ SyncFact) {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ)
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j))
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) (Ah0 : Matrix (Fin k) (Fin k) ℝ)
    (hAh0 : Ah0 * Ah0ᵀ = Apath Λ 0)
    (hpos : ∀ᶠ j in atTop, ∀ β ≥ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a b : ℕ) [NeZero a] [NeZero b]
      (NL : Fin a → Mat (n j) k) (NR : Fin b → Mat (p j) k), (∀ i, NL i ∈ SL j) → (∀ i, NR i ∈ SR j) →
      ∀ (H : Fin a × Fin b → ℝ) (R R' : Fin b), R ≠ R' →
        ((n j : ℝ)⁻¹ • symPart ((sigmaR NL β H R)ᵀ * sigmaR NL β H R') - Λ t).PosSemidef) :
    LimsupLe (fun j => (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  obtain ⟨B, hB⟩ := hΛ.bdd
  obtain ⟨C, hC, hmain⟩ := thm_sympath' hsync hS hϖ hf B
  intro ε hε
  -- choose `δ` and `β`
  have hlim : Tendsto (fun δ => C * (δ + ϖ δ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have := (h1.add hϖ.tendsto).const_mul C
    simpa using this
  obtain ⟨δ, hδ1, hδlt⟩ := ((hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := hδlt
  set β : ℝ := max 1 (3 * |C * log (C / δ)| / ε + 1)
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hβ0 : 0 < β := by linarith
  have hβlog : C * log (C / δ) / β < ε / 3 := by
    rw [div_lt_iff₀ hβ0]
    have h1 : 3 * |C * log (C / δ)| / ε + 1 ≤ β := le_max_right _ _
    have h2 : 3 * |C * log (C / δ)| < ε * β := by
      have := (div_lt_iff₀ hε).1 (by linarith : 3 * |C * log (C / δ)| / ε < β)
      linarith
    linarith [le_abs_self (C * log (C / δ))]
  obtain ⟨ρ, hρ, hbound⟩ := hmain Λ hΛ hB Ah0 hAh0 β hβ1 δ hδ
  filter_upwards [hpos, (tendsto_order.1 hρ).2 (ε / 3) (by linarith)] with j hpj hρj
  obtain ⟨a, b, _, _, NL, NR, U, _, Pu, Y, hNL, hNR, _, -, hj⟩ := hbound j
  have hSj : OnShells NL NR QL QR := ⟨(hS.hpos j).1, (hS.hpos j).2, hS.hQL, hS.hQR,
    fun i => hS.shL j _ (hNL.1 i), fun i => hS.shR j _ (hNR.1 i)⟩
  -- the integrand is `≤ 0`
  have hI : ∫ u, (∫ t in (0 : ℝ)..1, pertPairE NL NR QR (f j) β 1 ((n j : ℝ) ^ (3 / 8 : ℝ)) t
      (Apath Λ t) (Y u) fun x y => frob (symPart (cg (n j : ℝ) (NL x.1) (NL y.1)) - Λ t)
        (symPart (cg (p j : ℝ) (NR x.2) (NR y.2)) - QR)) ∂Pu ≤ 0 := by
    refine integral_nonpos fun u => ?_
    rw [Pi.zero_apply]
    have h := intervalIntegral.integral_nonneg (μ := volume) zero_le_one (f := fun t => -pertPairE NL NR QR (f j) β 1
      ((n j : ℝ) ^ (3 / 8 : ℝ)) t (Apath Λ t) (Y u) fun x y => frob (symPart (cg (n j : ℝ) (NL x.1) (NL y.1)) - Λ t)
        (symPart (cg (p j : ℝ) (NR x.2) (NR y.2)) - QR)) fun t ht => by
      refine neg_nonneg.2 (integral_nonpos fun ζ => ?_)
      rw [Pi.zero_apply]
      exact avgPair_Dsym_nonpos hSj β _ fun R R' hRR =>
        hpj β hβ1 t ht a b NL NR hNL.1 hNR.1 _ R R' hRR
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hb := (abs_le.1 hj).2
  have hβI := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ β / 2) hI
  have hsplit : C * (δ + ϖ δ + log (C / δ) / β) = C * (δ + ϖ δ) + C * log (C / δ) / β := by ring
  have hδ1' : C * (δ + ϖ δ) < ε / 3 := hδ1
  linarith

/-- **`cor:kbounds`** (upper bounds for `k ≥ 1`), modulo `fact:sync`. If for all large `n`, all `β ≥ 1`, `t ∈ [0,1]`,
all finite nets of `I_L`, `I_R`, every realisation `H` of the field and every pair `R ≠ R'` of outer net points,
`sym(σ_Rᵀσ_{R'})/n ⪰ Λ(t)`, then `limsup (E V₁ − E V₀^{A(0)})/n ≤ 0`. (The hypothesis is asked for every net, which
is at least as strong as the paper's.) -/
theorem cor_kbounds (hsync : SyncFact) {k : ℕ} {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ)
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j))
    {Λ : ℝ → Matrix (Fin k) (Fin k) ℝ} (hΛ : PathLam Λ) (Ah0 : Matrix (Fin k) (Fin k) ℝ)
    (hAh0 : Ah0 * Ah0ᵀ = Apath Λ 0)
    (hpos : ∀ᶠ j in atTop, ∀ β ≥ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a b : ℕ) [NeZero a] [NeZero b]
      (NL : Fin a → Mat (n j) k) (NR : Fin b → Mat (p j) k), (∀ i, NL i ∈ SL j) → (∀ i, NR i ∈ SR j) →
      ∀ (H : Fin a × Fin b → ℝ) (R R' : Fin b), R ≠ R' →
        ((n j : ℝ)⁻¹ • symPart ((sigmaR NL β H R)ᵀ * sigmaR NL β H R') - Λ t).PosSemidef) :
    LimsupLe (fun j => (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j) 0 :=
  cor_kbounds' (Or.inr hsync) hS hϖ hf hΛ Ah0 hAh0 hpos

/-- **`prop:cone`** (sign-constrained inner sets). If `I_L ⊆ K` for a closed convex cone `K` with
`sym(AᵀB) ⪰ 0` for all `A, B ∈ K`, then, in the setting of `thm:sympath`, `limsup (E V₁ − E V₀⁰)/n ≤ 0`. For `k = 1`
without `fact:sync`; for `k > 1` modulo it. -/
theorem prop_cone {k : ℕ} (hsync : k = 1 ∨ SyncFact) {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ)
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j))
    (K : ∀ j, Set (Mat (n j) k)) (hKc : ∀ j, IsClosed (K j)) (hKcv : ∀ j, Convex ℝ (K j))
    (hKcone : ∀ j, ∀ c : ℝ, 0 ≤ c → ∀ L ∈ K j, c • L ∈ K j)
    (hKpos : ∀ j, ∀ A ∈ K j, ∀ B ∈ K j, (symPart (Aᵀ * B)).PosSemidef) (hsub : ∀ j, SL j ⊆ K j) :
    LimsupLe (fun j => (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc 0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  have hΛ : PathLam (fun _ : ℝ => (0 : Matrix (Fin k) (Fin k) ℝ)) :=
    ⟨measurable_const, ⟨0, fun _ _ _ => by simp⟩, fun _ => by simp [Matrix.IsSymm],
      fun _ _ => by
        have : (Matrix.of fun _ _ => (0 : ℝ) : Matrix (Fin k) (Fin k) ℝ) = 0 := rfl
        simpa [this] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin k) (Fin k) ℝ).PosSemidef)⟩
  have hA0 : (0 : Matrix (Fin k) (Fin k) ℝ) * 0ᵀ = Apath (fun _ : ℝ => (0 : Matrix (Fin k) (Fin k) ℝ)) 0 := by
    ext a b; simp [Apath]
  refine cor_kbounds' hsync hS hϖ hf hΛ 0 hA0 (Eventually.of_forall fun j β _ t _ a b _ _ NL NR hNL _ H R R' _ => ?_)
  have hmem : ∀ R, sigmaR NL β H R ∈ K j := fun R =>
    (hKcv j).sum_mem (fun L _ => (om_pos β H R L).le) (by simpa using om_sum β H R)
      (fun L _ => hsub j (hNL L))
  rw [sub_zero]
  exact (hKpos j _ (hmem R) _ (hmem R')).smul (inv_nonneg.2 (Nat.cast_nonneg _))


end FrozenCGMT.Limit
