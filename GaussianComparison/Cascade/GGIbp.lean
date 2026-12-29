/-
Paper V, `lem:ggibp` (from fluctuations to Ghirlanda–Guerra identities): Gaussian integration by parts for a tilted
random Gibbs measure.

The field is `Y(ξ, c) = Σ_j a_j(c) ξ_j` with `ξ` i.i.d. standard Gaussian (`Γ`, the product measure on `ℕ → ℝ`) and
finitely many non-zero `a_j(c)` at each point, `Σ_j a_j(c)² = 1`; its covariance is `κ(c,c') = Σ_j a_j(c)a_j(c')`.

Route. Fix the outer disorder and a replica tuple `x`. With `u = a(x₀)`, the Gaussian vector splits as
`ξ = ⟨u,ξ⟩u + (ξ − ⟨u,ξ⟩u)`, and the two parts are independent with `⟨u,ξ⟩ ~ N(0,1)` (`decomp_law`, from Mathlib's
independence of uncorrelated jointly Gaussian processes). Along the line `t ↦ tu + y` the field is
`tκ(x₀,·) + Y(y,·)`, so the replica weight is `f(t) = A e^{btL}/Z(t)^s` with `Z(t) = ∫ w e^{btκ(x₀,·)}`, and
one-dimensional Stein (`stein_ft`) gives `E[t f] = E[b(L − sK/Z) f]`. Integrating over `y` and over the replicas gives
the identity of the paper.
-/
import GaussianComparison.Gaussian.IBP

open MeasureTheory ProbabilityTheory Finset Real

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

local notation "γ1" => gaussianReal 0 1

noncomputable section

namespace GaussianComparison.Cascade.GGIbp

/-- The standard Gaussian product measure on `ℕ → ℝ`. -/
abbrev Γ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1



lemma isGaussian_pi (I : Type*) [Fintype I] : IsGaussian (Measure.pi fun _ : I => γ1) := by
  have h := map_pi_eq_stdGaussian (ι := I)
  have : Measure.pi (fun _ : I => γ1) = (stdGaussian (EuclideanSpace ℝ I)).map (EuclideanSpace.equiv I ℝ) := by
    rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
    have : (⇑(EuclideanSpace.equiv I ℝ) ∘ fun x : I → ℝ => WithLp.toLp 2 x) = id := by ext; rfl
    rw [this, Measure.map_id]
  rw [this]; infer_instance

lemma isGP_coord : IsGaussianProcess (fun (j : ℕ) (ξ : ℕ → ℝ) => ξ j) Γ where
  hasGaussianLaw I := by
    refine ⟨by fun_prop, ?_⟩
    have := Measure.infinitePi_map_restrict (μ := fun _ : ℕ => γ1) (I := I)
    erw [this]
    exact isGaussian_pi _


lemma mp_eval (j : ℕ) : MeasurePreserving (fun ξ : ℕ → ℝ => ξ j) Γ γ1 :=
  measurePreserving_eval_infinitePi _ j

lemma memLp_coord (j : ℕ) : MemLp (fun ξ : ℕ → ℝ => ξ j) 2 Γ :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (mp_eval j)

lemma integral_coord (j : ℕ) : ∫ ξ, ξ j ∂Γ = 0 := by
  have h := (mp_eval j).map_eq
  calc ∫ ξ, ξ j ∂Γ = ∫ x, x ∂(Γ.map fun ξ : ℕ → ℝ => ξ j) :=
        by simpa using (integral_map (μ := Γ) (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id).symm
    _ = 0 := by rw [h]; simp

lemma cov_coord (i k : ℕ) : cov[fun ξ : ℕ → ℝ => ξ i, fun ξ => ξ k; Γ] = if i = k then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (measurable_pi_apply i).aemeasurable]
    have : Var[fun ξ : ℕ → ℝ => ξ i; Γ] = Var[id; Γ.map fun ξ => ξ i] := by
      rw [variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable]; rfl
    rw [this, (mp_eval i).map_eq, variance_id_gaussianReal]; simp
  · have hind := (iIndepFun_infinitePi (P := fun _ : ℕ => γ1) (X := fun _ ω => ω) (by fun_prop)).indepFun h
    exact hind.covariance_eq_zero (memLp_coord i) (memLp_coord k)

/-- `⟨u, ξ⟩` for `u` supported in `[0, N)`. -/
def lin (u : ℕ → ℝ) (N : ℕ) (ξ : ℕ → ℝ) : ℝ := ∑ j ∈ range N, u j * ξ j

/-- `ξ − ⟨u, ξ⟩u`. -/
def perp (u : ℕ → ℝ) (N : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ := fun k => ξ k - u k * lin u N ξ

lemma measurable_lin (u : ℕ → ℝ) (N : ℕ) : Measurable (lin u N) := by unfold lin; fun_prop

lemma measurable_perp (u : ℕ → ℝ) (N : ℕ) : Measurable (perp u N) := by
  unfold perp; have := measurable_lin u N; fun_prop

lemma memLp_lin (u : ℕ → ℝ) (N : ℕ) : MemLp (lin u N) 2 Γ := by
  unfold lin
  exact memLp_finsetSum _ fun j _ => (memLp_coord j).const_mul (u j)

lemma cov_lin_coord (u : ℕ → ℝ) (N : ℕ) (k : ℕ) :
    cov[lin u N, fun ξ => ξ k; Γ] = if k < N then u k else 0 := by
  have e : lin u N = ∑ j ∈ range N, fun ξ : ℕ → ℝ => u j * ξ j := by
    ext ξ; simp [lin, Finset.sum_apply]
  rw [e, covariance_sum_left' (fun j _ => (memLp_coord j).const_mul (u j)) (memLp_coord k)]
  simp_rw [show ∀ j, (fun ξ : ℕ → ℝ => u j * ξ j) = u j • fun ξ : ℕ → ℝ => ξ j from fun j => rfl,
    covariance_smul_left, cov_coord]
  simp [Finset.sum_ite_eq', Finset.mem_range]

lemma cov_lin_lin (u : ℕ → ℝ) (N : ℕ) : cov[lin u N, lin u N; Γ] = ∑ j ∈ range N, u j ^ 2 := by
  have e : lin u N = ∑ j ∈ range N, fun ξ : ℕ → ℝ => u j * ξ j := by
    ext ξ; simp [lin, Finset.sum_apply]
  rw [show cov[lin u N, lin u N; Γ] = cov[lin u N, ∑ j ∈ range N, fun ξ : ℕ → ℝ => u j * ξ j; Γ] by rw [← e]]
  rw [covariance_sum_right' (fun j _ => (memLp_coord j).const_mul (u j)) (memLp_lin u N)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show (fun ξ : ℕ → ℝ => u j * ξ j) = u j • fun ξ : ℕ → ℝ => ξ j from rfl, covariance_smul_right,
    cov_lin_coord, if_pos (Finset.mem_range.1 hj)]
  ring


lemma integral_lin (u : ℕ → ℝ) (N : ℕ) : ∫ ξ, lin u N ξ ∂Γ = 0 := by
  unfold lin
  rw [integral_finsetSum _ fun j _ => ((memLp_coord j).integrable one_le_two).const_mul (u j)]
  simp [integral_const_mul, integral_coord]

lemma law_lin (u : ℕ → ℝ) (N : ℕ) (hu : ∑ j ∈ range N, u j ^ 2 = 1) (hG : HasGaussianLaw (lin u N) Γ) :
    Γ.map (lin u N) = γ1 := by
  have hI := hG.isGaussian_map
  rw [IsGaussian.eq_gaussianReal _ hI]
  have hm : (Γ.map (lin u N))[id] = 0 := by
    rw [integral_map (measurable_lin u N).aemeasurable aestronglyMeasurable_id]
    exact integral_lin u N
  have hv : Var[id; Γ.map (lin u N)] = 1 := by
    rw [variance_map aemeasurable_id (measurable_lin u N).aemeasurable, Function.id_comp,
      ← covariance_self (measurable_lin u N).aemeasurable, cov_lin_lin, hu]
  rw [hm, hv]; simp

/-- The joint process `(⟨u,ξ⟩, ξ − ⟨u,ξ⟩u)`. -/
def jointX (u : ℕ → ℝ) (N : ℕ) : Unit ⊕ ℕ → (ℕ → ℝ) → ℝ :=
  Sum.elim (fun _ => lin u N) fun k ξ => perp u N ξ k

lemma isGP_joint (u : ℕ → ℝ) (N : ℕ) : IsGaussianProcess (jointX u N) Γ := by
  classical
  refine isGP_coord.of_isGaussianProcess fun s => ?_
  rcases s with _ | k
  · let L : (range N → ℝ) →L[ℝ] ℝ :=
      { toFun x := ∑ j : range N, u j * x j
        map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
        map_smul' c x := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    refine ⟨range N, L, fun ω => ?_⟩
    simp only [jointX, Sum.elim_inl, lin, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Finset.restrict]
    exact (Finset.sum_coe_sort (range N) fun j => u j * ω j).symm
  · let L : ((insert k (range N) : Finset ℕ) → ℝ) →L[ℝ] ℝ :=
      { toFun x := x ⟨k, Finset.mem_insert_self _ _⟩ - u k * ∑ j : range N,
          u j * x ⟨j, Finset.mem_insert_of_mem j.2⟩
        map_add' x y := by simp [mul_add, Finset.sum_add_distrib]; ring
        map_smul' c x := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_sub]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring }
    refine ⟨insert k (range N), L, fun ω => ?_⟩
    simp only [jointX, Sum.elim_inr, perp, lin, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Finset.restrict]
    congr 2
    exact (Finset.sum_coe_sort (range N) fun j => u j * ω j).symm

lemma cov_joint (u : ℕ → ℝ) (N : ℕ) (hu : ∑ j ∈ range N, u j ^ 2 = 1) (hN : ∀ j, N ≤ j → u j = 0)
    (k : ℕ) : cov[lin u N, fun ξ => perp u N ξ k; Γ] = 0 := by
  have e : (fun ξ => perp u N ξ k) = fun ξ => ξ k - lin u N ξ * u k := by
    funext ξ; simp [perp]; ring
  rw [e, covariance_fun_sub_right (memLp_lin u N) (memLp_coord k) ((memLp_lin u N).mul_const (u k)),
    covariance_mul_const_right, cov_lin_coord, cov_lin_lin, hu]
  split_ifs with h
  · ring
  · rw [hN k (not_lt.1 h)]; ring

/-- **The Gaussian decomposition.** `(⟨u,ξ⟩, ξ − ⟨u,ξ⟩u)` has law `γ ⊗ law(ξ − ⟨u,ξ⟩u)` under `Γ`. -/
theorem decomp_law (u : ℕ → ℝ) (N : ℕ) (hu : ∑ j ∈ range N, u j ^ 2 = 1) (hN : ∀ j, N ≤ j → u j = 0) :
    Γ.map (fun ξ => (lin u N ξ, perp u N ξ)) = (gaussianReal 0 1).prod (Γ.map (perp u N)) := by
  have hX := isGP_joint u N
  have hind : IndepFun (fun ξ (_ : Unit) => lin u N ξ) (fun ξ t => perp u N ξ t) Γ :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun (_ : Unit) => lin u N)
      (Y := fun k ξ => perp u N ξ k) hX (fun _ => (measurable_lin u N).aemeasurable)
      (fun k => ((measurable_pi_apply k).comp (measurable_perp u N)).aemeasurable)
      fun _ k => cov_joint u N hu hN k
  have hlaw : Γ.map (lin u N) = γ1 := law_lin u N hu (hX.hasGaussianLaw_eval (Sum.inl ()))
  have hl : Measurable fun ξ (_ : Unit) => lin u N ξ := measurable_pi_iff.mpr fun _ => measurable_lin u N
  have hp := hind.map_prod_eq_prod_map_map hl.aemeasurable (measurable_perp u N).aemeasurable
  have hev : Measurable fun v : Unit → ℝ => v () := measurable_pi_apply ()
  have := congrArg (fun μ => μ.map (Prod.map (fun v : Unit → ℝ => v ()) id)) hp
  rw [Measure.map_map (hev.prodMap measurable_id) (hl.prodMk (measurable_perp u N)),
    ← Measure.map_prod_map _ _ hev measurable_id, Measure.map_map hev hl, Measure.map_id] at this
  rw [← hlaw]
  exact this





lemma integrable_exp_abs (c : ℝ) : Integrable (fun t : ℝ => exp (c * |t|)) γ1 := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; simp only [Pi.add_apply]; linarith [exp_pos (-c * t)]
  · rw [abs_of_nonpos h]; simp only [Pi.add_apply]; rw [show c * -t = -c * t by ring]; linarith [exp_pos (c * t)]

lemma integrable_abs_mul_exp_abs (c : ℝ) : Integrable (fun t : ℝ => |t| * exp (c * |t|)) γ1 := by
  refine (integrable_exp_abs (c + 1)).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), add_mul, one_mul, exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((Real.add_one_le_exp _).trans' (by linarith)) (exp_pos _).le

section OneD

variable {C : Type*} [MeasurableSpace C] {m : Measure C} [IsProbabilityMeasure m] {w k : C → ℝ} {b : ℝ}

/-- `Z(t) = ∫ w e^{btk} dm`. -/
def Zt (m : Measure C) (w k : C → ℝ) (b t : ℝ) : ℝ := ∫ c, w c * exp (b * t * k c) ∂m

/-- `K(t) = ∫ k w e^{btk} dm`. -/
def Kt (m : Measure C) (w k : C → ℝ) (b t : ℝ) : ℝ := ∫ c, k c * (w c * exp (b * t * k c)) ∂m

omit [MeasurableSpace C] [IsProbabilityMeasure m] in
lemma exp_btk_le (hk1 : ∀ c, |k c| ≤ 1) (t t' : ℝ) (c : C) : exp (b * t * k c) ≤ exp (|b| * |t - t'|) * exp (b * t' * k c) := by
  rw [← exp_add, exp_le_exp]
  have : |b * (t - t') * k c| ≤ |b| * |t - t'| := by
    rw [abs_mul, abs_mul]; exact mul_le_of_le_one_right (by positivity) (hk1 c)
  nlinarith [le_abs_self (b * (t - t') * k c)]

variable (hw : Integrable w m) (hwp : ∀ c, 0 < w c) (hk : Measurable k) (hk1 : ∀ c, |k c| ≤ 1)
include hw hwp hk hk1

omit [IsProbabilityMeasure m] in
lemma integrable_wexp (t : ℝ) : Integrable (fun c => w c * exp (b * t * k c)) m := by
  refine (hw.mul_const (exp (|b| * |t|))).mono' (hw.1.mul (by fun_prop)) (Filter.Eventually.of_forall fun c => ?_)
  rw [Real.norm_of_nonneg (mul_pos (hwp c) (exp_pos _)).le]
  refine mul_le_mul_of_nonneg_left ?_ (hwp c).le
  have := exp_btk_le (b := b) hk1 t 0 c
  simpa using this

omit [IsProbabilityMeasure m] in
lemma integrable_kwexp (t : ℝ) : Integrable (fun c => k c * (w c * exp (b * t * k c))) m := by
  refine (integrable_wexp (b := b) hw hwp hk hk1 t).mono' (hk.aestronglyMeasurable.mul (integrable_wexp (b := b) hw hwp hk hk1 t).1)
    (Filter.Eventually.of_forall fun c => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_pos (hwp c) (exp_pos _)).le]
  exact mul_le_of_le_one_left (mul_pos (hwp c) (exp_pos _)).le (hk1 c)

lemma Zt_pos (t : ℝ) : 0 < Zt m w k b t := by
  unfold Zt
  refine (integral_pos_iff_support_of_nonneg (fun c => (mul_pos (hwp c) (exp_pos _)).le)
    (integrable_wexp (b := b) hw hwp hk hk1 t)).2 ?_
  have : Function.support (fun c => w c * exp (b * t * k c)) = Set.univ :=
    Set.eq_univ_of_forall fun c => (mul_pos (hwp c) (exp_pos _)).ne'
  rw [this]; simp

omit [IsProbabilityMeasure m] in
lemma Zt_le (t t' : ℝ) : Zt m w k b t ≤ exp (|b| * |t - t'|) * Zt m w k b t' := by
  unfold Zt
  rw [← integral_const_mul]
  refine integral_mono (integrable_wexp (b := b) hw hwp hk hk1 t) ((integrable_wexp (b := b) hw hwp hk hk1 t').const_mul _)
    fun c => ?_
  have := exp_btk_le (b := b) hk1 t t' c
  calc w c * exp (b * t * k c) ≤ w c * (exp (|b| * |t - t'|) * exp (b * t' * k c)) :=
        mul_le_mul_of_nonneg_left this (hwp c).le
    _ = _ := by ring

lemma abs_Kt_le (t : ℝ) : |Kt m w k b t| ≤ Zt m w k b t := by
  unfold Kt Zt
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_kwexp (b := b) hw hwp hk hk1 t).abs
    (integrable_wexp (b := b) hw hwp hk hk1 t) fun c => ?_)
  rw [abs_mul, abs_of_pos (mul_pos (hwp c) (exp_pos _))]
  exact mul_le_of_le_one_left (mul_pos (hwp c) (exp_pos _)).le (hk1 c)

lemma hasDerivAt_Zt (t₀ : ℝ) : HasDerivAt (fun t => Zt m w k b t) (b * Kt m w k b t₀) t₀ := by
  unfold Zt Kt
  rw [← integral_const_mul]
  have hb : ∀ c t, HasDerivAt (fun t => w c * exp (b * t * k c)) (b * (k c * (w c * exp (b * t * k c)))) t :=
    fun c t => by
      have := (((hasDerivAt_id' t).const_mul b).mul_const (k c)).exp.const_mul (w c)
      convert this using 1; ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun c => |b| * (w c * exp (|b| * (|t₀| + 1))))
    (Metric.ball_mem_nhds t₀ one_pos) (Filter.Eventually.of_forall fun t => (integrable_wexp (b := b) hw hwp hk hk1 t).1)
    (integrable_wexp (b := b) hw hwp hk hk1 t₀) ((integrable_kwexp (b := b) hw hwp hk hk1 t₀).const_mul b).1
    (Filter.Eventually.of_forall fun c t ht => ?_) ((hw.mul_const _).const_mul _)
    (Filter.Eventually.of_forall fun c t _ => hb c t)).2
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (hwp c).le, Real.norm_of_nonneg (exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
  have h1 : |t| ≤ |t₀| + 1 := by
    have := Metric.mem_ball.1 ht; rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub t t₀]
  have h2 : exp (b * t * k c) ≤ exp (|b| * (|t₀| + 1)) := by
    have := exp_btk_le (b := b) hk1 t 0 (c := c)
    simp only [sub_zero, mul_zero, zero_mul, exp_zero, mul_one] at this
    exact this.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (abs_nonneg b)))
  calc |k c| * (w c * exp (b * t * k c)) ≤ 1 * (w c * exp (|b| * (|t₀| + 1))) :=
        mul_le_mul (hk1 c) (mul_le_mul_of_nonneg_left h2 (hwp c).le) (mul_pos (hwp c) (exp_pos _)).le zero_le_one
    _ = _ := one_mul _

/-- `f(t) = A e^{btL}/Z(t)^s`. -/
def ft (m : Measure C) (w k : C → ℝ) (b A L : ℝ) (s : ℕ) (t : ℝ) : ℝ := A * exp (b * t * L) / Zt m w k b t ^ s

lemma hasDerivAt_ft (A L : ℝ) (s : ℕ) (t : ℝ) :
    HasDerivAt (ft m w k b A L s) (b * (L - s * Kt m w k b t / Zt m w k b t) * ft m w k b A L s t) t := by
  have hZ := hasDerivAt_Zt (b := b) hw hwp hk hk1 t
  have hZ0 := (Zt_pos (b := b) hw hwp hk hk1 t).ne'
  have hN : HasDerivAt (fun t => A * exp (b * t * L)) (A * (exp (b * t * L) * (b * L))) t := by
    have := (((hasDerivAt_id' t).const_mul b).mul_const L).exp.const_mul A
    convert this using 1; ring
  have := hN.div (hZ.pow s) (pow_ne_zero s hZ0)
  unfold ft
  convert this using 1
  rcases s with _ | s
  · simp; ring
  · simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring

lemma ft_le {A L : ℝ} (hA : 0 ≤ A) {s : ℕ} (hL : |L| ≤ s) (t t' : ℝ) :
    ft m w k b A L s t ≤ exp (2 * s * |b| * |t - t'|) * ft m w k b A L s t' := by
  set E := exp (|b| * |t - t'|) with hE
  have hZt := Zt_pos (b := b) hw hwp hk hk1 t
  have hZt' := Zt_pos (b := b) hw hwp hk hk1 t'
  have hZ : Zt m w k b t' ^ s ≤ E ^ s * Zt m w k b t ^ s := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hZt'.le ?_ s
    have := Zt_le (b := b) hw hwp hk hk1 t' t
    rwa [abs_sub_comm] at this
  have hX : exp (b * t * L) ≤ E ^ s * exp (b * t' * L) := by
    rw [hE, ← exp_natCast_mul, ← exp_add, exp_le_exp]
    have : |b * (t - t') * L| ≤ |b| * |t - t'| * s := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith [le_abs_self (b * (t - t') * L)]
  have h2 : exp (2 * s * |b| * |t - t'|) = E ^ s * E ^ s := by
    rw [hE, ← exp_natCast_mul, ← exp_add]; ring_nf
  unfold ft
  rw [h2, div_le_iff₀ (pow_pos hZt s)]
  have hpos : 0 < Zt m w k b t' ^ s := pow_pos hZt' s
  calc A * exp (b * t * L) ≤ A * (E ^ s * exp (b * t' * L)) := mul_le_mul_of_nonneg_left hX hA
    _ = E ^ s * (A * exp (b * t' * L) / Zt m w k b t' ^ s) * Zt m w k b t' ^ s := by field_simp
    _ ≤ E ^ s * (A * exp (b * t' * L) / Zt m w k b t' ^ s) * (E ^ s * Zt m w k b t ^ s) :=
        mul_le_mul_of_nonneg_left hZ (mul_nonneg (by positivity) (div_nonneg (by positivity) hpos.le))
    _ = _ := by ring

lemma ft_nonneg {A L : ℝ} (hA : 0 ≤ A) (s : ℕ) (t : ℝ) : 0 ≤ ft m w k b A L s t :=
  div_nonneg (mul_nonneg hA (exp_pos _).le) (pow_pos (Zt_pos (b := b) hw hwp hk hk1 t) s).le

lemma continuous_ft (A L : ℝ) (s : ℕ) : Continuous (ft m w k b A L s) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_ft (b := b) hw hwp hk hk1 A L s t).continuousAt

lemma integrable_ft {A L : ℝ} (hA : 0 ≤ A) {s : ℕ} (hL : |L| ≤ s) :
    Integrable (fun t => (1 + |t|) * ft m w k b A L s t) γ1 := by
  refine (((integrable_exp_abs (2 * s * |b|)).add (integrable_abs_mul_exp_abs (2 * s * |b|))).mul_const
    (ft m w k b A L s 0)).mono' (by have := continuous_ft (b := b) hw hwp hk hk1 A L s; fun_prop)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (ft_nonneg (b := b) (L := L) hw hwp hk hk1 hA s t))]
  have := ft_le (b := b) hw hwp hk hk1 hA hL t 0
  rw [sub_zero] at this
  simp only [Pi.add_apply]
  calc (1 + |t|) * ft m w k b A L s t ≤ (1 + |t|) * (exp (2 * s * |b| * |t|) * ft m w k b A L s 0) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **Stein's identity along the direction**: `E[t f(t)] = E[f'(t)]` with `f' = b(L − sK/Z)f`. -/
theorem stein_ft {A L : ℝ} (hA : 0 ≤ A) {s : ℕ} (hL : |L| ≤ s) :
    ∫ t, t * ft m w k b A L s t ∂γ1 =
      ∫ t, b * (L - s * Kt m w k b t / Zt m w k b t) * ft m w k b A L s t ∂γ1 := by
  have hI := integrable_ft (b := b) hw hwp hk hk1 hA hL
  have hd := hasDerivAt_ft (b := b) hw hwp hk hk1 A L s
  refine GaussianComparison.Gauss.stein_gauss hd ?_ ?_ ?_
  · refine hI.mono' (by have := continuous_ft (b := b) hw hwp hk hk1 A L s; fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (ft_nonneg (b := b) (L := L) hw hwp hk hk1 hA s t)]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (ft_nonneg (b := b) (L := L) hw hwp hk hk1 hA s t)
  · have hmeas : AEStronglyMeasurable (fun t => b * (L - s * Kt m w k b t / Zt m w k b t) *
        ft m w k b A L s t) γ1 := by
      have : (fun t => b * (L - s * Kt m w k b t / Zt m w k b t) * ft m w k b A L s t) =
          deriv (ft m w k b A L s) := funext fun t => (hd t).deriv.symm
      rw [this]; exact (measurable_deriv _).aestronglyMeasurable
    refine (hI.const_mul (|b| * (2 * s))).mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    have hft := ft_nonneg (b := b) (L := L) hw hwp hk hk1 hA s t
    have hK : |Kt m w k b t / Zt m w k b t| ≤ 1 := by
      rw [abs_div, abs_of_pos (Zt_pos (b := b) hw hwp hk hk1 t)]
      exact (div_le_one (Zt_pos (b := b) hw hwp hk hk1 t)).2 (abs_Kt_le (b := b) hw hwp hk hk1 t)
    have h1 : |L - s * (Kt m w k b t / Zt m w k b t)| ≤ 2 * s := by
      have := abs_sub (L) (s * (Kt m w k b t / Zt m w k b t))
      rw [abs_mul, Nat.abs_cast] at this
      nlinarith [mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hft, mul_div_assoc]
    have e : |b| * (2 * s) * ((1 + |t|) * ft m w k b A L s t) =
        |b| * ((2 * s) * ((1 + |t|) * ft m w k b A L s t)) := by ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
    exact mul_le_mul h1 (le_mul_of_one_le_left hft (by linarith [abs_nonneg t])) hft (by positivity)
  · refine hI.mono' (continuous_ft (b := b) hw hwp hk hk1 A L s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (ft_nonneg (b := b) (L := L) hw hwp hk hk1 hA s t)]
    exact le_mul_of_one_le_left (ft_nonneg (b := b) (L := L) hw hwp hk hk1 hA s t) (by linarith [abs_nonneg t])

end OneD


/-- `f(t) D ≤ e^{c|t|} E f`, with `D = E e^{−2c|t|}`, for `f ≥ 0` with `f(t) ≤ e^{c|t−t'|} f(t')`. -/
lemma pt_bound {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t) (hfi : Integrable f γ1) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ t t', f t ≤ exp (c * |t - t'|) * f t') (t : ℝ) :
    f t * ∫ t', exp (-(2 * c) * |t'|) ∂γ1 ≤ exp (c * |t|) * ∫ t', f t' ∂γ1 := by
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((integrable_exp_abs _).const_mul _) (hfi.const_mul _) fun t' => ?_
  have h1 := hle t t'
  have h2 : exp (c * |t - t'|) ≤ exp (c * |t|) * exp (c * |t'|) := by
    rw [← exp_add, exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) hc
  have h3 : f t ≤ exp (c * |t|) * exp (c * |t'|) * f t' := h1.trans (mul_le_mul_of_nonneg_right h2 (hf0 t'))
  have h4 : exp (-(2 * c) * |t'|) * exp (c * |t'|) ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]; nlinarith [abs_nonneg t']
  calc f t * exp (-(2 * c) * |t'|) ≤ exp (c * |t|) * exp (c * |t'|) * f t' * exp (-(2 * c) * |t'|) :=
        mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = exp (c * |t|) * f t' * (exp (-(2 * c) * |t'|) * exp (c * |t'|)) := by ring
    _ ≤ exp (c * |t|) * f t' * 1 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (exp_pos _).le (hf0 t'))
    _ = _ := mul_one _

lemma Dc_pos (c : ℝ) : 0 < ∫ t', exp (-(2 * c) * |t'|) ∂γ1 := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) (integrable_exp_abs _)).2 ?_
  have : Function.support (fun t' : ℝ => exp (-(2 * c) * |t'|)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (exp_pos _).ne'
  rw [this]; simp

/-- The constant `M_c = E[|t|e^{c|t|}] / E e^{−2c|t|}`. -/
def Mc (c : ℝ) : ℝ := (∫ t, |t| * exp (c * |t|) ∂γ1) / ∫ t', exp (-(2 * c) * |t'|) ∂γ1


/-! ### The field -/

section Field

variable {C : Type*} [MeasurableSpace C]

/-- The hypotheses on the field at fixed outer disorder: `m` a probability, `e^H` integrable, `a(c)` finitely
supported with `Σ_j a_j(c)² = 1`, `κ(c,c') = Σ_j a_j(c)a_j(c')`, and `Y(ξ,c) = Σ_j a_j(c)ξ_j`. -/
structure FOK (m : Measure C) (H : C → ℝ) (a : C → ℕ → ℝ) (κ : C → C → ℝ) (Y : (ℕ → ℝ) → C → ℝ) : Prop where
  hH : Measurable H
  hHi : Integrable (fun c => exp (H c)) m
  supp : ∀ c, ∃ N, ∀ j, N ≤ j → a c j = 0
  κa : ∀ c c', κ c c' = ∑' j, a c j * a c' j
  diag : ∀ c, κ c c = 1
  κm : Measurable (Function.uncurry κ)
  Ym : Measurable (Function.uncurry Y)
  Ya : ∀ ξ c, Y ξ c = ∑' j, a c j * ξ j

variable {m : Measure C} {H : C → ℝ} {a : C → ℕ → ℝ} {κ : C → C → ℝ} {Y : (ℕ → ℝ) → C → ℝ}

lemma tsum_supp {f : ℕ → ℝ} {N : ℕ} (hf : ∀ j, N ≤ j → f j = 0) : ∑' j, f j = ∑ j ∈ range N, f j :=
  tsum_eq_sum fun j hj => hf j (not_lt.1 (Finset.mem_range.not.1 hj))

lemma FOK.sq_sum (hF : FOK m H a κ Y) {c : C} {N : ℕ} (hN : ∀ j, N ≤ j → a c j = 0) :
    ∑ j ∈ range N, a c j ^ 2 = 1 := by
  have := hF.diag c
  rw [hF.κa, tsum_supp (N := N) fun j hj => by rw [hN j hj, zero_mul]] at this
  simpa [sq] using this

lemma FOK.κ_abs (hF : FOK m H a κ Y) (c c' : C) : |κ c c'| ≤ 1 := by
  obtain ⟨N₁, h₁⟩ := hF.supp c
  obtain ⟨N₂, h₂⟩ := hF.supp c'
  have h1 : ∀ j, max N₁ N₂ ≤ j → a c j = 0 := fun j hj => h₁ j (le_of_max_le_left hj)
  have h2 : ∀ j, max N₁ N₂ ≤ j → a c' j = 0 := fun j hj => h₂ j (le_of_max_le_right hj)
  rw [hF.κa, tsum_supp (N := max N₁ N₂) fun j hj => by rw [h1 j hj, zero_mul]]
  have := Finset.sum_mul_sq_le_sq_mul_sq (range (max N₁ N₂)) (a c) (a c')
  rw [hF.sq_sum h1, hF.sq_sum h2, one_mul] at this
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

lemma FOK.Y_line (hF : FOK m H a κ Y) (c₀ c : C) (t : ℝ) (y : ℕ → ℝ) :
    Y (fun j => t * a c₀ j + y j) c = t * κ c₀ c + Y y c := by
  obtain ⟨N, hN⟩ := hF.supp c
  rw [hF.Ya, hF.Ya, hF.κa, tsum_supp (N := N) fun j hj => by simp [hN j hj],
    tsum_supp (N := N) fun j hj => by simp [hN j hj], tsum_supp (N := N) fun j hj => by simp [hN j hj],
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma FOK.Y_lin (hF : FOK m H a κ Y) {c₀ : C} {N : ℕ} (hN : ∀ j, N ≤ j → a c₀ j = 0) (ξ : ℕ → ℝ) :
    Y ξ c₀ = lin (a c₀) N ξ := by
  rw [hF.Ya, tsum_supp (N := N) fun j hj => by rw [hN j hj, zero_mul]]; rfl

lemma decomp_pt (u : ℕ → ℝ) (N : ℕ) (ξ : ℕ → ℝ) : ξ = fun j => lin u N ξ * u j + perp u N ξ j := by
  funext j; simp only [perp]; ring

/-- The Gibbs exponent `H(c) + bY(ξ,c)`. -/
def hf (H : C → ℝ) (Y : (ℕ → ℝ) → C → ℝ) (b : ℝ) (ξ : ℕ → ℝ) (c : C) : ℝ := H c + b * Y ξ c

/-- `Z(ξ) = ∫ e^{H + bY(ξ,·)} dm`. -/
def Zf (m : Measure C) (H : C → ℝ) (Y : (ℕ → ℝ) → C → ℝ) (b : ℝ) (ξ : ℕ → ℝ) : ℝ := ∫ c, exp (hf H Y b ξ c) ∂m

/-- `K(ξ) = ∫ κ(c₀,·)e^{H + bY(ξ,·)} dm`. -/
def Kf (m : Measure C) (H : C → ℝ) (κ : C → C → ℝ) (Y : (ℕ → ℝ) → C → ℝ) (b : ℝ) (c₀ : C) (ξ : ℕ → ℝ) : ℝ :=
  ∫ c, κ c₀ c * exp (hf H Y b ξ c) ∂m

/-- The replica weight `Ψ_x(ξ) = ∏_i e^{H(x_i) + bY(ξ,x_i)} / Z(ξ)^s`. -/
def Psi (m : Measure C) (H : C → ℝ) (Y : (ℕ → ℝ) → C → ℝ) (b : ℝ) {s : ℕ} (x : Fin s → C) (ξ : ℕ → ℝ) : ℝ :=
  (∏ i, exp (hf H Y b ξ (x i))) / Zf m H Y b ξ ^ s

lemma FOK.measurable_hf (hF : FOK m H a κ Y) (b : ℝ) : Measurable fun p : (ℕ → ℝ) × C => hf H Y b p.1 p.2 := by
  unfold hf; have := hF.Ym; have := hF.hH; fun_prop

lemma FOK.measurable_Zf [SFinite m] (hF : FOK m H a κ Y) (b : ℝ) : Measurable (Zf m H Y b) := by
  have := (hF.measurable_hf b).exp.stronglyMeasurable.integral_prod_right' (ν := m)
  exact this.measurable

lemma FOK.measurable_Kf [SFinite m] (hF : FOK m H a κ Y) (b : ℝ) (c₀ : C) : Measurable (Kf m H κ Y b c₀) := by
  have hk : Measurable fun p : (ℕ → ℝ) × C => κ c₀ p.2 :=
    hF.κm.comp (measurable_const.prodMk measurable_snd)
  have := (hk.mul (hF.measurable_hf b).exp).stronglyMeasurable.integral_prod_right' (ν := m)
  exact this.measurable

lemma FOK.measurable_Psi [SFinite m] (hF : FOK m H a κ Y) (b : ℝ) {s : ℕ} (x : Fin s → C) :
    Measurable (Psi m H Y b x) := by
  unfold Psi
  have hZ := hF.measurable_Zf b
  have : ∀ i, Measurable fun ξ => exp (hf H Y b ξ (x i)) := fun i =>
    ((hF.measurable_hf b).comp (measurable_id.prodMk measurable_const)).exp
  exact (Finset.measurable_prod _ fun i _ => this i).div (hZ.pow_const s)

end Field

section Line

variable {C : Type*} [MeasurableSpace C] {m : Measure C} {H : C → ℝ} {a : C → ℕ → ℝ} {κ : C → C → ℝ}
  {Y : (ℕ → ℝ) → C → ℝ}

/-- `w_y(c) = e^{H(c) + bY(y,c)}`. -/
def wy (H : C → ℝ) (Y : (ℕ → ℝ) → C → ℝ) (b : ℝ) (y : ℕ → ℝ) (c : C) : ℝ := exp (H c + b * Y y c)

lemma FOK.exp_hf_line (hF : FOK m H a κ Y) (b : ℝ) (c₀ c : C) (t : ℝ) (y : ℕ → ℝ) :
    exp (hf H Y b (fun j => t * a c₀ j + y j) c) = wy H Y b y c * exp (b * t * κ c₀ c) := by
  rw [hf, hF.Y_line, wy, ← exp_add]; ring_nf

lemma FOK.Zf_line (hF : FOK m H a κ Y) (b : ℝ) (c₀ : C) (t : ℝ) (y : ℕ → ℝ) :
    Zf m H Y b (fun j => t * a c₀ j + y j) = Zt m (wy H Y b y) (κ c₀) b t := by
  unfold Zf Zt; simp_rw [hF.exp_hf_line]

lemma FOK.Kf_line (hF : FOK m H a κ Y) (b : ℝ) (c₀ : C) (t : ℝ) (y : ℕ → ℝ) :
    Kf m H κ Y b c₀ (fun j => t * a c₀ j + y j) = Kt m (wy H Y b y) (κ c₀) b t := by
  unfold Kf Kt; simp_rw [hF.exp_hf_line]

lemma FOK.Psi_line (hF : FOK m H a κ Y) (b : ℝ) {s : ℕ} (x : Fin s → C) (c₀ : C) (t : ℝ) (y : ℕ → ℝ) :
    Psi m H Y b x (fun j => t * a c₀ j + y j) =
      ft m (wy H Y b y) (κ c₀) b (∏ i, wy H Y b y (x i)) (∑ i, κ c₀ (x i)) s t := by
  unfold Psi ft
  rw [hF.Zf_line]
  congr 1
  simp_rw [hF.exp_hf_line, Finset.prod_mul_distrib, ← exp_sum, Finset.mul_sum]

lemma Zf_nonneg (ξ : ℕ → ℝ) (b : ℝ) : 0 ≤ Zf m H Y b ξ := integral_nonneg fun _ => (exp_pos _).le

lemma Psi_nonneg (b : ℝ) {s : ℕ} (x : Fin s → C) (ξ : ℕ → ℝ) : 0 ≤ Psi m H Y b x ξ :=
  div_nonneg (Finset.prod_nonneg fun _ _ => (exp_pos _).le) (pow_nonneg (Zf_nonneg ξ b) s)

lemma FOK.Kf_div_abs (hF : FOK m H a κ Y) (b : ℝ) (c₀ : C) (ξ : ℕ → ℝ) :
    |Kf m H κ Y b c₀ ξ / Zf m H Y b ξ| ≤ 1 := by
  by_cases hi : Integrable (fun c => exp (hf H Y b ξ c)) m
  · rcases (Zf_nonneg (m := m) (H := H) (Y := Y) ξ b).eq_or_lt with h | h
    · rw [← h, div_zero, abs_zero]; exact zero_le_one
    have hb : ∀ c, |κ c₀ c * exp (hf H Y b ξ c)| ≤ exp (hf H Y b ξ c) := fun c => by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (exp_pos _).le (hF.κ_abs c₀ c)
    have hk : Integrable (fun c => κ c₀ c * exp (hf H Y b ξ c)) m :=
      hi.mono' ((hF.κm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hi.1)
        (Filter.Eventually.of_forall fun c => by rw [Real.norm_eq_abs]; exact hb c)
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact abs_integral_le_integral_abs.trans (integral_mono hk.abs hi hb)
  · rw [Zf, integral_undef hi, div_zero, abs_zero]; exact zero_le_one

end Line

/-! ### Integration by parts at a fixed replica tuple -/

section StepX

/-- The lift `(t, y) ↦ tu + y`. -/
def lift (u : ℕ → ℝ) (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ := fun j => p.1 * u j + p.2 j

lemma measurable_lift (u : ℕ → ℝ) : Measurable (lift u) := by
  refine measurable_pi_iff.2 fun j => ?_
  unfold lift; fun_prop

lemma lin_perp (u : ℕ → ℝ) (N : ℕ) (hu : ∑ j ∈ range N, u j ^ 2 = 1) (ξ : ℕ → ℝ) : lin u N (perp u N ξ) = 0 := by
  simp only [lin, perp, mul_sub, Finset.sum_sub_distrib]
  have : ∑ x ∈ range N, u x * (u x * ∑ j ∈ range N, u j * ξ j) =
      (∑ x ∈ range N, u x ^ 2) * ∑ j ∈ range N, u j * ξ j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hu, one_mul, sub_self]

lemma transfer (u : ℕ → ℝ) (N : ℕ) (hu : ∑ j ∈ range N, u j ^ 2 = 1) (hN : ∀ j, N ≤ j → u j = 0)
    {F : (ℕ → ℝ) → ℝ} (hFm : Measurable F) :
    (Integrable F Γ ↔ Integrable (F ∘ lift u) ((gaussianReal 0 1).prod (Γ.map (perp u N)))) ∧
      ∫ ξ, F ξ ∂Γ = ∫ p, F (lift u p) ∂((gaussianReal 0 1).prod (Γ.map (perp u N))) := by
  have hT : Measurable fun ξ => (lin u N ξ, perp u N ξ) := (measurable_lin u N).prodMk (measurable_perp u N)
  have hlaw := decomp_law u N hu hN
  have hF : F = (F ∘ lift u) ∘ fun ξ => (lin u N ξ, perp u N ξ) := funext fun ξ => by
    simp only [Function.comp, lift]; exact congrArg F (decomp_pt u N ξ)
  have hm := (hFm.comp (measurable_lift u)).aestronglyMeasurable (μ := Γ.map fun ξ => (lin u N ξ, perp u N ξ))
  constructor
  · rw [← hlaw, integrable_map_measure hm hT.aemeasurable, ← hF]
  · rw [← hlaw]
    calc ∫ ξ, F ξ ∂Γ = ∫ ξ, ((F ∘ lift u) ∘ fun ξ => (lin u N ξ, perp u N ξ)) ξ ∂Γ := by
          conv_lhs => rw [hF]
      _ = _ := (integral_map hT.aemeasurable hm).symm

variable {C : Type*} [MeasurableSpace C] {m : Measure C} [IsProbabilityMeasure m] {H : C → ℝ} {a : C → ℕ → ℝ}
  {κ : C → C → ℝ} {Y : (ℕ → ℝ) → C → ℝ}

lemma FOK.integrable_wy_of (hF : FOK m H a κ Y) (b : ℝ) (c₀ : C) (y : ℕ → ℝ) (t : ℝ)
    (h : Integrable (fun c => wy H Y b y c * exp (b * t * κ c₀ c)) m) : Integrable (wy H Y b y) m := by
  have hwm : Measurable (wy H Y b y) := by
    unfold wy; have := hF.Ym; have := hF.hH
    exact (hF.hH.add ((hF.Ym.comp (measurable_const.prodMk measurable_id)).const_mul b)).exp
  refine (h.mul_const (exp (|b| * |t|))).mono' hwm.aestronglyMeasurable (Filter.Eventually.of_forall fun c => ?_)
  rw [Real.norm_of_nonneg (by unfold wy; positivity), mul_assoc]
  refine le_mul_of_one_le_right (by unfold wy; positivity) ?_
  rw [← exp_add, one_le_exp_iff]
  have : |b * t * κ c₀ c| ≤ |b| * |t| := by
    rw [abs_mul, abs_mul]; exact mul_le_of_le_one_right (by positivity) (hF.κ_abs c₀ c)
  linarith [neg_abs_le (b * t * κ c₀ c)]

lemma FOK.Psi_line_zero (hF : FOK m H a κ Y) (b : ℝ) {s : ℕ} (x : Fin s → C) (i₀ : Fin s) (y : ℕ → ℝ)
    (hy : ¬ Integrable (wy H Y b y) m) (t : ℝ) : Psi m H Y b x (fun j => t * a (x i₀) j + y j) = 0 := by
  have hs : s ≠ 0 := fun h => by subst h; exact i₀.elim0
  rw [hF.Psi_line, ft, Zt, integral_undef fun h => hy (hF.integrable_wy_of b _ y t h), zero_pow hs, div_zero]

/-- **Integration by parts at a fixed replica tuple.** For the replica `i₀`,
`E[Y(x_{i₀}) Ψ_x] = E[b(Σ_i κ(x_{i₀},x_i) − sK/Z) Ψ_x]`, with `E[|Y(x_{i₀})|Ψ_x] ≤ M E Ψ_x`. -/
theorem FOK.stein_x (hF : FOK m H a κ Y) (b : ℝ) {s : ℕ} (x : Fin s → C) (i₀ : Fin s)
    (hΨ : Integrable (Psi m H Y b x) Γ) :
    Integrable (fun ξ => Y ξ (x i₀) * Psi m H Y b x ξ) Γ ∧
    ∫ ξ, |Y ξ (x i₀)| * Psi m H Y b x ξ ∂Γ ≤ Mc (2 * s * |b|) * ∫ ξ, Psi m H Y b x ξ ∂Γ ∧
    ∫ ξ, Y ξ (x i₀) * Psi m H Y b x ξ ∂Γ =
      ∫ ξ, b * (∑ i, κ (x i₀) (x i) - s * Kf m H κ Y b (x i₀) ξ / Zf m H Y b ξ) * Psi m H Y b x ξ ∂Γ := by
  set c₀ := x i₀ with hc₀
  obtain ⟨N, hN⟩ := hF.supp c₀
  set u := a c₀ with hu_def
  have hu := hF.sq_sum hN
  set ν := Γ.map (perp u N) with hν
  set μ2 := (gaussianReal 0 1).prod ν with hμ2
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.map_apply (measurable_perp u N) MeasurableSet.univ]; simp⟩
  set L := ∑ i, κ c₀ (x i) with hL_def
  set c := 2 * s * |b| with hc_def
  set D := ∫ t', exp (-(2 * c) * |t'|) ∂(gaussianReal 0 1) with hD_def
  have hD := Dc_pos c
  have hc : 0 ≤ c := by positivity
  have hL : |L| ≤ s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin s))) => hF.κ_abs c₀ (x i)
    simpa using this
  have hk : Measurable (κ c₀) := hF.κm.comp (measurable_const.prodMk measurable_id)
  have hk1 := hF.κ_abs c₀
  have hΨm := hF.measurable_Psi b x
  -- the weight on the product space
  set G : ℝ × (ℕ → ℝ) → ℝ := fun p => Psi m H Y b x (lift u p) with hG_def
  have hGm : Measurable G := hΨm.comp (measurable_lift u)
  have hG0 : ∀ p, 0 ≤ G p := fun p => Psi_nonneg b x _
  have hGl : ∀ t y, G (t, y) = ft m (wy H Y b y) (κ c₀) b (∏ i, wy H Y b y (x i)) L s t := fun t y =>
    hF.Psi_line b x c₀ t y
  have hGi : Integrable G μ2 := (transfer u N hu hN hΨm).1.1 hΨ
  set g : (ℕ → ℝ) → ℝ := fun y => ∫ t, G (t, y) ∂(gaussianReal 0 1) with hg_def
  have hgi : Integrable g ν := hGi.integral_prod_right
  -- the pointwise bound
  have hpt : ∀ t y, |t| * G (t, y) ≤ |t| * exp (c * |t|) / D * g y := fun t y => by
    by_cases hy : Integrable (wy H Y b y) m
    · have hwp : ∀ c, 0 < wy H Y b y c := fun _ => exp_pos _
      have hA : 0 ≤ ∏ i, wy H Y b y (x i) := Finset.prod_nonneg fun i _ => (hwp _).le
      have hfi := integrable_ft (b := b) hy hwp hk hk1 hA hL
      have hfi' : Integrable (ft m (wy H Y b y) (κ c₀) b (∏ i, wy H Y b y (x i)) L s) (gaussianReal 0 1) :=
        hfi.mono' (continuous_ft (b := b) hy hwp hk hk1 _ L s).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_of_nonneg (ft_nonneg (b := b) (L := L) hy hwp hk hk1 hA s t)]
            exact le_mul_of_one_le_left (ft_nonneg (b := b) (L := L) hy hwp hk hk1 hA s t)
              (by linarith [abs_nonneg t]))
      have hb := pt_bound (fun t => ft_nonneg (b := b) (L := L) hy hwp hk hk1 hA s t) hfi' hc
        (fun t t' => ft_le (b := b) hy hwp hk hk1 hA hL t t') t
      have hgy : g y = ∫ t, ft m (wy H Y b y) (κ c₀) b (∏ i, wy H Y b y (x i)) L s t ∂(gaussianReal 0 1) := by
        simp only [hg_def, hGl]
      rw [hgy, hGl, mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      rw [div_mul_eq_mul_div, le_div_iff₀ hD]
      exact hb
    · have h0 : ∀ t, G (t, y) = 0 := fun t => hF.Psi_line_zero b x i₀ y hy t
      have : g y = 0 := by simp only [hg_def, h0, integral_zero]
      rw [h0, this]; simp
  -- integrability of `|t| G`
  have hB : Integrable (fun p : ℝ × (ℕ → ℝ) => |p.1| * exp (c * |p.1|) / D * g p.2) μ2 :=
    ((integrable_abs_mul_exp_abs c).div_const D).mul_prod hgi
  have htG : Integrable (fun p : ℝ × (ℕ → ℝ) => p.1 * G p) μ2 :=
    hB.mono' (measurable_fst.mul hGm).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hG0 p)]; exact hpt p.1 p.2)
  -- the field at the replica `i₀` along the line
  have hlin0 : ∀ᵐ p ∂μ2, lin u N p.2 = 0 := by
    have h1 : ∀ᵐ y ∂ν, lin u N y = 0 := by
      rw [hν, ae_map_iff (measurable_perp u N).aemeasurable (measurableSet_eq_fun (measurable_lin u N)
        measurable_const)]
      exact Filter.Eventually.of_forall fun ξ => lin_perp u N hu ξ
    have h2 : (μ2.map Prod.snd) = ν := by rw [hμ2, Measure.map_snd_prod]; simp
    exact ae_of_ae_map measurable_snd.aemeasurable (h2 ▸ h1)
  have hYl : ∀ p : ℝ × (ℕ → ℝ), Y (lift u p) c₀ = p.1 + lin u N p.2 := fun p => by
    rw [show lift u p = fun j => p.1 * a c₀ j + p.2 j from rfl, hF.Y_line, hF.diag, hF.Y_lin hN]; ring
  have hFm : Measurable fun ξ => Y ξ c₀ * Psi m H Y b x ξ :=
    (hF.Ym.comp (measurable_id.prodMk measurable_const)).mul hΨm
  have hFl : (fun p => (fun ξ => Y ξ c₀ * Psi m H Y b x ξ) (lift u p)) =ᵐ[μ2] fun p => p.1 * G p := by
    filter_upwards [hlin0] with p hp
    simp only [hYl, hp, add_zero, hG_def]
  have hFi : Integrable (fun ξ => Y ξ c₀ * Psi m H Y b x ξ) Γ :=
    (transfer u N hu hN hFm).1.2 (htG.congr hFl.symm)
  refine ⟨hFi, ?_, ?_⟩
  · -- the bound on `E|Y|Ψ`
    have hAm : Measurable fun ξ => |Y ξ c₀| * Psi m H Y b x ξ :=
      (hF.Ym.comp (measurable_id.prodMk measurable_const)).abs.mul hΨm
    rw [(transfer u N hu hN hAm).2, (transfer u N hu hN hΨm).2]
    have hAl : (fun p => |Y (lift u p) c₀| * Psi m H Y b x (lift u p)) =ᵐ[μ2] fun p => |p.1| * G p := by
      filter_upwards [hlin0] with p hp
      simp only [hYl, hp, add_zero, hG_def]
    rw [integral_congr_ae hAl]
    calc ∫ p, |p.1| * G p ∂μ2 ≤ ∫ p, |p.1| * exp (c * |p.1|) / D * g p.2 ∂μ2 :=
          integral_mono (htG.norm.congr (Filter.Eventually.of_forall fun p => by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hG0 p)])) hB fun p => hpt p.1 p.2
      _ = (∫ t, |t| * exp (c * |t|) / D ∂(gaussianReal 0 1)) * ∫ y, g y ∂ν :=
          integral_prod_mul (fun t : ℝ => |t| * exp (c * |t|) / D) g
      _ = Mc c * ∫ p, G p ∂μ2 := by
          rw [integral_div, ← integral_prod_symm _ hGi]; rfl
  · -- the identity
    have hRm : Measurable fun ξ => b * (L - s * Kf m H κ Y b c₀ ξ / Zf m H Y b ξ) * Psi m H Y b x ξ :=
      ((measurable_const.sub ((measurable_const.mul (hF.measurable_Kf b c₀)).div (hF.measurable_Zf b))).const_mul
        b).mul hΨm
    have hRi : Integrable (fun ξ => b * (L - s * Kf m H κ Y b c₀ ξ / Zf m H Y b ξ) * Psi m H Y b x ξ) Γ := by
      refine (hΨ.const_mul (|b| * (2 * s))).mono' hRm.aestronglyMeasurable (Filter.Eventually.of_forall
        fun ξ => ?_)
      have hK := hF.Kf_div_abs b c₀ ξ
      have h1 : |L - s * Kf m H κ Y b c₀ ξ / Zf m H Y b ξ| ≤ 2 * s := by
        rw [mul_div_assoc]
        have := abs_sub L (s * (Kf m H κ Y b c₀ ξ / Zf m H Y b ξ))
        rw [abs_mul, Nat.abs_cast] at this
        nlinarith [mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Psi_nonneg b x ξ),
        mul_assoc, mul_assoc (|b|) (2 * (s : ℝ))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Psi_nonneg b x ξ)) (abs_nonneg b)
    have hRl : Integrable (fun p => b * (L - s * Kf m H κ Y b c₀ (lift u p) / Zf m H Y b (lift u p)) *
        Psi m H Y b x (lift u p)) μ2 := (transfer u N hu hN hRm).1.1 hRi
    rw [(transfer u N hu hN hFm).2, (transfer u N hu hN hRm).2, integral_congr_ae hFl,
      integral_prod_symm _ htG, integral_prod_symm _ hRl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp]
    by_cases hy : Integrable (wy H Y b y) m
    · have hwp : ∀ c, 0 < wy H Y b y c := fun _ => exp_pos _
      have hA : 0 ≤ ∏ i, wy H Y b y (x i) := Finset.prod_nonneg fun i _ => (hwp _).le
      have := stein_ft (b := b) hy hwp hk hk1 hA hL
      simp only [hG_def]
      simp_rw [show ∀ t, lift u (t, y) = fun j => t * a c₀ j + y j from fun t => rfl, hF.Psi_line,
        hF.Kf_line, hF.Zf_line]
      exact this
    · have h0 : ∀ t, Psi m H Y b x (lift u (t, y)) = 0 := fun t => hF.Psi_line_zero b x i₀ y hy t
      simp [hG_def, h0]

end StepX

/-! ### Replicas: products of tilted measures -/

section Pi

variable {C : Type*} [MeasurableSpace C]

set_option maxHeartbeats 1000000 in
lemma pi_withDensity (μ : Measure C) [IsProbabilityMeasure μ] {d : C → ENNReal} (hd : Measurable d)
    (hfin : ∫⁻ c, d c ∂μ ≠ ⊤) (s : ℕ) :
    Measure.pi (fun _ : Fin s => μ.withDensity d) =
      (Measure.pi fun _ : Fin s => μ).withDensity fun x => ∏ i, d (x i) := by
  have : IsFiniteMeasure (μ.withDensity d) := isFiniteMeasure_withDensity hfin
  refine Measure.pi_eq fun A hA => ?_
  have hprod : Measurable fun x : Fin s → C => ∏ i, d (x i) :=
    Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA), ← lintegral_indicator (MeasurableSet.univ_pi hA)]
  have e : (Set.pi Set.univ A).indicator (fun x : Fin s → C => ∏ i, d (x i)) =
      fun x => ∏ i, (A i).indicator d (x i) := by
    funext x
    by_cases hx : x ∈ Set.pi Set.univ A
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) d).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ A i := by
        by_contra h; push Not at h; exact hx fun i _ => h i
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi d)).symm
  rw [e]
  show ∫⁻ x : Fin s → C, ∏ i, (A i).indicator d (x i) ∂(Measure.pi fun _ : Fin s => μ) = _
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : Fin s → C) => (A i).indicator d (x i)) (iIndepFun_pi (μ := fun _ : Fin s => μ)
      (X := fun i => (A i).indicator d) fun i => (hd.indicator (hA i)).aemeasurable)
    fun i => (hd.indicator (hA i)).comp (measurable_pi_apply i)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin s => μ) i).lintegral_comp (hd.indicator (hA i)),
    lintegral_indicator (hA i), withDensity_apply _ (hA i)]

/-- Replica averages over `μ.tilted f`: `∫ F d(μ.tilted f)^{⊗s} = ∫ F ∏_i e^{f(x_i)} / Z^s dμ^{⊗s}`. -/
lemma integral_pi_tilted (μ : Measure C) [IsProbabilityMeasure μ] {f : C → ℝ} (hf : Measurable f)
    {s : ℕ} (hs : s ≠ 0) (F : (Fin s → C) → ℝ) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin s => μ.tilted f) =
      ∫ x, F x * ((∏ i, exp (f (x i))) / (∫ c, exp (f c) ∂μ) ^ s) ∂(Measure.pi fun _ : Fin s => μ) := by
  by_cases hi : Integrable (fun c => exp (f c)) μ
  · have hZ : 0 < ∫ c, exp (f c) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi).2 ?_
      rw [show Function.support (fun c => exp (f c)) = Set.univ from
        Set.eq_univ_of_forall fun c => (exp_pos _).ne']
      simp
    have hd : Measurable fun c => ENNReal.ofReal (exp (f c) / ∫ c, exp (f c) ∂μ) := by fun_prop
    have hfin : ∫⁻ c, ENNReal.ofReal (exp (f c) / ∫ c, exp (f c) ∂μ) ∂μ ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
        (Filter.Eventually.of_forall fun c => div_nonneg (exp_pos _).le hZ.le)]
      exact ENNReal.ofReal_ne_top
    have hdx : Measurable fun x : Fin s → C => ∏ i, ENNReal.ofReal (exp (f (x i)) / ∫ c, exp (f c) ∂μ) :=
      Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i)
    unfold Measure.tilted
    rw [pi_withDensity μ hd hfin s, integral_withDensity_eq_integral_toReal_smul hdx
      (Filter.Eventually.of_forall fun x => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_prod]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hZ.le),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [tilted_of_not_integrable hi, integral_undef hi, zero_pow hs]
    simp only [div_zero, mul_zero, integral_zero]
    have : (Measure.pi fun _ : Fin s => (0 : Measure C)) = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp
    rw [this, integral_zero_measure]

end Pi

end GaussianComparison.Cascade.GGIbp
