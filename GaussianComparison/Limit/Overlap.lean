/-
Paper III: the law of the overlap of two independent uniform codewords, and the moment bounds used in
`prop:fixedcode` (b) and `thm:spread` (random codes).

* `lintegral_coord_law`: for `g` standard Gaussian in `ℝ^{m+1}`, `m ≥ 1`, and `F ≥ 0` measurable,
  `E F(g₁/|g|) = ∫₀^π F(cos θ) sin^{m−1}θ dθ / ∫₀^π sin^{m−1}θ dθ`. The proof splits off the first coordinate,
  writes the remaining `m` coordinates in spherical coordinates (Mathlib's `measurePreserving_homeomorphUnitSphereProd`)
  and then uses plane polar coordinates in `(g₁, |g_{2:m+1}|)`. The normalising constant is identified with `F ≡ 1`.
* `lintegral_overlap_law`: the same for the overlap `R·R'/p` of a fixed point `R` of the sphere of radius `√p` and a
  uniform point `R'` (`shellUnif`), by rotation invariance; `lintegral_code_pair` for two codewords of a random code.
* `Tp_integrand_le`, `Sigma_integrand_le`, `Bsin_ge`: bounds on the angular integrands of `T_p` and `Σ_p`, and
  `∫₀^π sin^{m−1} ≥ 1/√(m+1)`.
* `code_pairsum_markov`: Markov's inequality for `Σ_{i≠i'} G(Γ_{ii'})`; `ae_eventually_code_notMem`: Borel–Cantelli
  along distinct sizes `p_j`.
* The rotation-invariance lemmas for `shellUnif` (`shellUnif_map_orth`, `ae_sqn_shellUnif`, …) were moved here from
  `Hier.lean`, where they were private.

**Status: proved** (no `sorry`).
-/
import GaussianComparison.Limit.Codes

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open scoped ENNReal
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Rotation invariance (moved from `Hier.lean`) -/

lemma continuous_mat_entry {m l : ℕ} (i : Fin m) (j : Fin l) :
    Continuous (fun A : Matrix (Fin m) (Fin l) ℝ => A i j) :=
  (continuous_apply j).comp (continuous_apply i)


lemma measurable_mat_entry {m l : ℕ} (i : Fin m) (j : Fin l) :
    Measurable (fun A : Matrix (Fin m) (Fin l) ℝ => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)


lemma sqn_mul_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (R : Mat p 1) :
    sqn (O * R) = sqn R := by
  have h1 : ∀ M : Mat p 1, sqn M = (Mᵀ * M) 0 0 := fun M => by
    simp only [sqn, frob, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
  rw [h1, h1, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ O R, hO, Matrix.one_mul]


lemma gaussV_map_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (gaussV (E := Fin p × Fin 1) 1).map (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) =
      gaussV (E := Fin p × Fin 1) 1 := by
  have hcont : Continuous (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) := by
    refine continuous_pi fun e => ?_
    have heq : (fun g : Fin p × Fin 1 → ℝ => (O * Xof g) e.1 e.2) =
        fun g => ∑ k : Fin p, O e.1 k * g (k, e.2) :=
      funext fun g => by simp [Matrix.mul_apply, Xof]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply (k, e.2))
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]
  let w : Fin p × Fin 1 → ℝ := fun e => L (Pi.single e 1)
  have hL_eq : ∀ x : Fin p × Fin 1 → ℝ, L x = ∑ e : Fin p × Fin 1, w e * x e := fun x => by
    have hx : x = ∑ e : Fin p × Fin 1, x e • Pi.single e (1 : ℝ) := by
      ext e; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let wO : Fin p × Fin 1 → ℝ := fun e => ∑ i : Fin p, w (i, e.2) * O i e.1
  have hLwO : ∀ g : Fin p × Fin 1 → ℝ,
      L (fun e => (O * Xof g) e.1 e.2) = ∑ e : Fin p × Fin 1, wO e * g e := fun g => by
    rw [hL_eq]
    simp only [Matrix.mul_apply, Xof, Matrix.of_apply, Finset.mul_sum, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [wO, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hLwO, hL_eq]
  have hnorm : ∑ e : Fin p × Fin 1, wO e ^ 2 = ∑ e : Fin p × Fin 1, w e ^ 2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
    have h1 : ∀ k : Fin p, wO (k, 0) ^ 2 = ∑ i : Fin p, ∑ i' : Fin p, w (i, 0) * w (i', 0) * (O i k * O i' k) := fun k => by
      dsimp only [wO]
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
    have hsum : ∀ i i' : Fin p, (∑ k : Fin p, w (i, 0) * w (i', 0) * (O i k * O i' k)) =
        w (i, 0) * w (i', 0) * (1 : Matrix (Fin p) (Fin p) ℝ) i i' := fun i i' => by
      rw [← Finset.mul_sum, ← hOOt, Matrix.mul_apply]
      congr 1
    simp_rw [hsum, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcf1 := GaussianComparison.Static.integral_exp_lin_gaussV (E := Fin p × Fin 1) 1 wO
  have hcf2 := GaussianComparison.Static.integral_exp_lin_gaussV (E := Fin p × Fin 1) 1 w
  simp only [NNReal.coe_one, one_mul] at hcf1 hcf2
  rw [hcf1, hcf2, hnorm]


lemma shellUnif_map_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (shellUnif p).map (fun R : Mat p 1 => O * R) = shellUnif p := by
  have hcont_O : Continuous (fun R : Mat p 1 => O * R) := by
    change Continuous (fun R : Fin p → Fin 1 → ℝ => fun i j => ∑ k : Fin p, O i k * R k j)
    refine continuous_pi fun i => continuous_pi fun j =>
      continuous_finsetSum Finset.univ fun k _ => continuous_const.mul ((continuous_apply j).comp (continuous_apply k))
  have hmeas_norm : Measurable (fun g : Fin p × Fin 1 → ℝ => (√(p : ℝ) / √(sqn (Xof g))) • Xof g) := by
    have hsqn : Measurable (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) := by
      have heq : (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) =
          fun g => ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) :=
        funext fun g => by simp [sqn, frob, Xof]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
    have hXof : Measurable (fun g : Fin p × Fin 1 → ℝ => Xof g) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
    exact (measurable_const.div hsqn.sqrt).smul hXof
  have hcont_lin : Continuous (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) := by
    refine continuous_pi fun e => ?_
    have heq : (fun g : Fin p × Fin 1 → ℝ => (O * Xof g) e.1 e.2) =
        fun g => ∑ k : Fin p, O e.1 k * g (k, e.2) :=
      funext fun g => by simp [Matrix.mul_apply, Xof]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply (k, e.2))
  rw [shellUnif, Measure.map_map hcont_O.measurable hmeas_norm]
  conv_rhs => rw [← gaussV_map_orth hO, Measure.map_map hmeas_norm hcont_lin.measurable]
  congr 1
  funext g
  simp only [Function.comp_def, Matrix.mul_smul]
  have hXeq : Xof (fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) = O * Xof g := by
    ext i j; simp [Xof]
  rw [hXeq, sqn_mul_orth hO]


lemma isProbabilityMeasure_shellUnif (p : ℕ) : IsProbabilityMeasure (shellUnif p) := by
  rw [shellUnif]
  have hmeas : Measurable (fun g : Fin p × Fin 1 → ℝ => (√(p : ℝ) / √(sqn (Xof g))) • Xof g) := by
    have hsqn : Measurable (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) := by
      have heq : (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) =
          fun g => ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) :=
        funext fun g => by simp [sqn, frob, Xof]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
    have hXof : Measurable (fun g : Fin p × Fin 1 → ℝ => Xof g) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
    exact (measurable_const.div hsqn.sqrt).smul hXof
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance


lemma ae_sqn_shellUnif {p : ℕ} (hp : 0 < p) :
    ∀ᵐ R ∂shellUnif p, sqn R = p := by
  have hmeas : Measurable (fun g : Fin p × Fin 1 → ℝ => (√(p : ℝ) / √(sqn (Xof g))) • Xof g) := by
    have hsqn : Measurable (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) := by
      have heq : (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) =
          fun g => ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) :=
        funext fun g => by simp [sqn, frob, Xof]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
    have hXof : Measurable (fun g : Fin p × Fin 1 → ℝ => Xof g) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
    exact (measurable_const.div hsqn.sqrt).smul hXof
  have hms : MeasurableSet {R : Mat p 1 | sqn R = p} := by
    have hcont : Continuous (fun R : Mat p 1 => sqn R) := by
      have heq : (fun R : Mat p 1 => sqn R) = fun R => ∑ i : Fin p, ∑ j : Fin 1, R i j * R i j :=
        funext fun R => by simp [sqn, frob]
      rw [heq]
      exact continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
        (continuous_mat_entry i j).mul (continuous_mat_entry i j)
    exact isClosed_eq hcont continuous_const |>.measurableSet
  rw [shellUnif, ae_map_iff hmeas.aemeasurable hms]
  have hne0 : ∀ᵐ g ∂(gaussV (E := Fin p × Fin 1) 1), g (⟨0, hp⟩, 0) ≠ 0 := by
    have hmp : MeasurePreserving (fun g : Fin p × Fin 1 → ℝ => g (⟨0, hp⟩, 0))
        (gaussV (E := Fin p × Fin 1) 1) (ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin p × Fin 1 => ProbabilityTheory.gaussianReal 0 1) (⟨0, hp⟩, 0)
    have h0 : ProbabilityTheory.gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
      simp
    have hpre : (gaussV (E := Fin p × Fin 1) 1) {g | g (⟨0, hp⟩, 0) = 0} = 0 := by
      have : {g : Fin p × Fin 1 → ℝ | g (⟨0, hp⟩, 0) = 0} =
          (fun g : Fin p × Fin 1 → ℝ => g (⟨0, hp⟩, 0)) ⁻¹' {(0 : ℝ)} := rfl
      rw [this, hmp.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet, h0]
    exact ae_iff.2 (by simpa using hpre)
  filter_upwards [hne0] with g hg
  have hpos : 0 < sqn (Xof g) := by
    simp only [sqn, frob, Xof, Matrix.of_apply]
    have h1 : 0 < g (⟨0, hp⟩, 0) * g (⟨0, hp⟩, 0) := mul_self_pos.2 hg
    have h2 : g (⟨0, hp⟩, 0) * g (⟨0, hp⟩, 0) ≤
        ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (g (i, j))) (Finset.mem_univ (⟨0, hp⟩ : Fin p)))
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (g (⟨0, hp⟩, j))) (Finset.mem_univ (0 : Fin 1))
    linarith
  have hsqn_smul : ∀ (c : ℝ) (M : Mat p 1), sqn (c • M) = c ^ 2 * sqn M := fun c M => by
    simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsqn_smul, div_pow, sq_sqrt (Nat.cast_nonneg p), sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']


/-! ### Radial integrals in Euclidean space -/

/-- `∫⁻ f(|x|) dx = σ(S) ∫₀^∞ r^{d−1} f(r) dr` on `EuclideanSpace ℝ ι`, `d = |ι|`. -/
lemma lintegral_fun_norm_euclid {ι : Type*} [Fintype ι] [Nonempty ι] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : EuclideanSpace ℝ ι, f ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere univ *
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (Fintype.card ι - 1)) * f y := by
  set E := EuclideanSpace ℝ ι
  have hdim : Module.finrank ℝ E = Fintype.card ι := finrank_euclideanSpace
  have h1 : ∫⁻ x : E, f ‖x‖ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.val‖ ∂((volume : Measure E).comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x : E => f ‖x‖),
      restrict_compl_singleton]
  have h2 := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (fun z => f z.2.val)
  simp only [homeomorphUnitSphereProd_apply_snd_coe] at h2
  have hg : Measurable (fun y : Ioi (0 : ℝ) => f y.val) := hf.comp measurable_subtypeVal
  rw [h1, h2, lintegral_prod (fun z : (Metric.sphere (0 : E) 1) × (Ioi (0 : ℝ)) => f z.2.val)
      (hf.comp (measurable_subtypeVal.comp measurable_snd)).aemeasurable,
    lintegral_const (c := ∫⁻ y, f y.val ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)), Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg, hdim, mul_comm]
  congr 1
  rw [← lintegral_subtype_comap measurableSet_Ioi (fun y => ENNReal.ofReal (y ^ (Fintype.card ι - 1)) * f y)]
  rfl

/-- The standard Gaussian on `ℝ^n` has density `∏ φ(x_r)`. -/
lemma gaussPi_withDensity (n : ℕ) (v : NNReal) (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) v) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ∏ r : Fin n, ProbabilityTheory.gaussianPDF 0 v (x r)) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) v) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod_ind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun x => ∏ r : Fin n, ProbabilityTheory.gaussianPDF 0 v (x r)) x =
        ∏ r : Fin n, (s r).indicator (ProbabilityTheory.gaussianPDF 0 v) (x r) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun r _ => (Set.indicator_of_mem (hx r trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨r, hr⟩ := hx
      symm; refine Finset.prod_eq_zero (Finset.mem_univ r) (Set.indicator_of_notMem hr _)
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := rfl
  rw [← MeasureTheory.lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hprod_ind]
  have hfac : ∀ (m : ℕ) (g : Fin m → ℝ → ENNReal), (∀ r, Measurable (g r)) →
      ∫⁻ x : Fin m → ℝ, (∏ r : Fin m, g r (x r)) ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
        ∏ r : Fin m, ∫⁻ a, g r a ∂volume := by
    intro m
    induction m with
    | zero => intro g _; simp
    | succ m ih =>
      intro g hg
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have h1 := hmp.lintegral_comp_emb e.measurableEmbedding
        (fun q : ℝ × (Fin m → ℝ) => g 0 q.1 * ∏ j : Fin m, g j.succ (q.2 j))
      have heq : ∫⁻ x : Fin (m + 1) → ℝ, (∏ r : Fin (m + 1), g r (x r)) ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
          ∫⁻ q : ℝ × (Fin m → ℝ), (g 0 q.1 * ∏ j : Fin m, g j.succ (q.2 j)) ∂(volume.prod (Measure.pi fun _ => volume)) := by
        rw [← h1]
        refine lintegral_congr fun x => by simp [Fin.prod_univ_succ, Fin.tail_def]
      rw [heq]
      have hm1 : Measurable (fun q : ℝ × (Fin m → ℝ) => g 0 q.1) := (hg 0).comp measurable_fst
      have hm_tail : Measurable (fun y : Fin m → ℝ => ∏ j : Fin m, g j.succ (y j)) :=
        Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
      have hm2 : Measurable (fun q : ℝ × (Fin m → ℝ) => ∏ j : Fin m, g j.succ (q.2 j)) :=
        hm_tail.comp measurable_snd
      have hm12 : Measurable (fun q : ℝ × (Fin m → ℝ) => g 0 q.1 * ∏ j : Fin m, g j.succ (q.2 j)) := hm1.mul hm2
      rw [MeasureTheory.lintegral_prod _ hm12.aemeasurable]
      simp_rw [lintegral_const_mul _ hm_tail]
      rw [ih (fun j => g j.succ) (fun j => hg j.succ), lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]
  rw [hvol, hfac n (fun r a => (s r).indicator (ProbabilityTheory.gaussianPDF 0 v) a)
    (fun r => (ProbabilityTheory.measurable_gaussianPDF 0 v).indicator (hs r))]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [MeasureTheory.lintegral_indicator (hs r), ← withDensity_apply _ (hs r),
    ← ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]

/-- The Gaussian density as a function of `|y|²`. -/
lemma prod_gaussianPDF_one {m : ℕ} (y : Fin m → ℝ) :
    ∏ r : Fin m, gaussianPDF 0 1 (y r) =
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ m * exp (-(∑ r, y r ^ 2) / 2)) := by
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib]

/-- **Radial form of the Gaussian on `ℝ^m`.** There is `c` with
`E K(|y|²) = c ∫₀^∞ r^{m−1} e^{−r²/2} K(r²) dr` for every measurable `K ≥ 0`. -/
lemma lintegral_gauss_sumsq {m : ℕ} (hm : 1 ≤ m) : ∃ c : ℝ≥0∞, ∀ K : ℝ → ℝ≥0∞, Measurable K →
    ∫⁻ y, K (∑ r, y r ^ 2) ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      c * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * ENNReal.ofReal (exp (-r ^ 2 / 2)) * K (r ^ 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set C0 : ℝ := (√(2 * π))⁻¹ ^ m
  refine ⟨(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ * ENNReal.ofReal C0, fun K hK => ?_⟩
  set H : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (C0 * exp (-s / 2)) * K s
  have hH : Measurable H := by fun_prop
  have hd : Measurable (fun x : Fin m → ℝ => ∏ r : Fin m, gaussianPDF 0 1 (x r)) :=
    Finset.measurable_prod _ fun r _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply r)
  have hs : Measurable (fun y : Fin m → ℝ => ∑ r, y r ^ 2) :=
    Finset.measurable_sum _ fun r _ => (measurable_pi_apply r).pow_const 2
  have hKs : Measurable (fun y : Fin m → ℝ => K (∑ r, y r ^ 2)) := hK.comp hs
  rw [gaussPi_withDensity m 1 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ hd hKs]
  have e1 : ∀ y : Fin m → ℝ, ((fun x : Fin m → ℝ => ∏ r : Fin m, gaussianPDF 0 1 (x r)) *
      fun y : Fin m → ℝ => K (∑ r, y r ^ 2)) y = H (∑ r, y r ^ 2) := fun y => by
    simp only [Pi.mul_apply, prod_gaussianPDF_one, H, C0]
  simp_rw [e1]
  have e2 := (PiLp.volume_preserving_ofLp (Fin m)).lintegral_comp
    (f := fun y : Fin m → ℝ => H (∑ r, y r ^ 2)) (hH.comp hs)
  rw [← e2]
  have e3 : ∀ x : EuclideanSpace ℝ (Fin m), (∑ r, (WithLp.ofLp x) r ^ 2) = ‖x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [e3]
  rw [lintegral_fun_norm_euclid (fun r => H (r ^ 2)) (hH.comp (measurable_id.pow_const 2)),
    Fintype.card_fin, mul_assoc]
  congr 1
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [H]
  rw [ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-! ### The first coordinate of a uniform point of the sphere -/

/-- Splitting off the first coordinate: `g ↦ (g₁, (g_{i+1})_i)`. -/
def splitFirst (m : ℕ) (g : Fin (m + 1) × Fin 1 → ℝ) : ℝ × (Fin m → ℝ) :=
  (g (0, 0), fun i => g (i.succ, 0))

lemma measurePreserving_splitFirst (m : ℕ) :
    MeasurePreserving (splitFirst m) (gaussV (E := Fin (m + 1) × Fin 1) 1)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1)) := by
  let f : Fin (m + 1) × Fin 1 ≃ Fin (m + 1) := Equiv.prodUnique (Fin (m + 1)) (Fin 1)
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => gaussianReal (0 : ℝ) 1) f
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal (0 : ℝ) 1) 0
  have h3 := h2.comp h1
  have e : splitFirst m = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) f) := by
    funext g
    have hap : ∀ i : Fin (m + 1), (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) f) g i = g (i, 0) :=
      fun i => by
        have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + 1) => ℝ) f g (i, 0)
        simpa [f] using this
    simp only [splitFirst, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply]
    ext
    · simp [Fin.insertNthEquiv, hap]
    · simp [Fin.insertNthEquiv, Fin.tail, hap]
  rw [e]
  exact h3

/-- `|g|² = g₁² + Σ_i g_{i+1}²`. -/
lemma sum_sq_splitFirst {m : ℕ} (g : Fin (m + 1) × Fin 1 → ℝ) :
    ∑ e, g e ^ 2 = (splitFirst m g).1 ^ 2 + ∑ i, (splitFirst m g).2 i ^ 2 := by
  simp [splitFirst, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The integrand `G(x, r) = r^{m−1} e^{−r²/2} F(x/√(x²+r²))`. -/
def Gpol (m : ℕ) (F : ℝ → ℝ≥0∞) (x r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (m - 1)) * ENNReal.ofReal (exp (-r ^ 2 / 2)) * F (x / √(x ^ 2 + r ^ 2))

lemma measurable_Gpol (m : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : ℝ × ℝ => Gpol m F q.1 q.2 := by
  unfold Gpol
  have h1 : Measurable fun q : ℝ × ℝ => q.1 / √(q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  exact ((by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.2 ^ (m - 1))).mul
    (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (exp (-q.2 ^ 2 / 2)))).mul (hF.comp h1)

/-- The angular part `B(θ) = 1_{(0,π)}(θ) sin^{m−1}θ F(cos θ)`. -/
def Bang (m : ℕ) (F : ℝ → ℝ≥0∞) (θ : ℝ) : ℝ≥0∞ :=
  (Ioo 0 π).indicator (fun θ => ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) θ

/-- The radial part `A(ρ) = (2π)^{−1/2} ρ^m e^{−ρ²/2}`. -/
def Arad (m : ℕ) (ρ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ * ρ ^ m * exp (-ρ ^ 2 / 2))

lemma polar_integrand {m : ℕ} (hm : 1 ≤ m) (F : ℝ → ℝ≥0∞) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-π) π) :
    ENNReal.ofReal ρ * (gaussianPDF 0 1 (ρ * cos θ) *
      (Ioi (0 : ℝ)).indicator (fun r => Gpol m F (ρ * cos θ) r) (ρ * sin θ)) = Arad m ρ * Bang m F θ := by
  by_cases h0 : θ ∈ Ioo 0 π
  · have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0.1 h0.2
    have hrs : 0 < ρ * sin θ := mul_pos hρ hs
    rw [Set.indicator_of_mem (show ρ * sin θ ∈ Ioi (0 : ℝ) from hrs), Bang, Set.indicator_of_mem h0]
    have hnorm : √((ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2) = ρ := by
      have : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
        have := sin_sq_add_cos_sq θ; nlinarith
      rw [this, Real.sqrt_sq hρ.le]
    have hcos : ρ * cos θ / √((ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2) = cos θ := by
      rw [hnorm]; field_simp
    simp only [Gpol, hcos, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Arad]
    have hρm : ρ ^ m = ρ * ρ ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    have e : ρ * ((√(2 * π))⁻¹ * exp (-(ρ * cos θ) ^ 2 / 2)) * ((ρ * sin θ) ^ (m - 1) *
        exp (-(ρ * sin θ) ^ 2 / 2)) = (√(2 * π))⁻¹ * ρ ^ m * exp (-ρ ^ 2 / 2) * sin θ ^ (m - 1) := by
      have hsc := sin_sq_add_cos_sq θ
      have hexp : exp (-(ρ * cos θ) ^ 2 / 2) * exp (-(ρ * sin θ) ^ 2 / 2) = exp (-ρ ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1
        have : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by nlinarith
        linarith
      rw [hρm, mul_pow, ← hexp]; ring_nf
    have hpos1 : 0 ≤ (√(2 * π))⁻¹ * exp (-(ρ * cos θ) ^ 2 / 2) := by positivity
    have hpos2 : 0 ≤ (ρ * sin θ) ^ (m - 1) := pow_nonneg hrs.le _
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hρ.le, mul_assoc (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul hpos2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e,
      ENNReal.ofReal_mul (by positivity)]
    ring_nf
  · have hs : sin θ ≤ 0 := by
      have hθ0 : θ ≤ 0 := by
        by_contra h; push Not at h; exact h0 ⟨h, hθ.2⟩
      exact sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθ.1.le
    rw [Set.indicator_of_notMem (show ρ * sin θ ∉ Ioi (0 : ℝ) from fun h =>
      absurd (mem_Ioi.1 h) (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hρ.le hs))), Bang,
      Set.indicator_of_notMem h0]
    simp

/-- **The law of the first coordinate of a uniform point of the sphere** (up to a constant). -/
lemma lintegral_coord_const {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ≥0∞, ∀ F : ℝ → ℝ≥0∞, Measurable F →
    ∫⁻ g, F (g (0, 0) / √(∑ e, g e ^ 2)) ∂(gaussV (E := Fin (m + 1) × Fin 1) 1) =
      K * ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ) := by
  obtain ⟨c, hc⟩ := lintegral_gauss_sumsq hm
  refine ⟨c * ∫⁻ ρ in Ioi 0, Arad m ρ, fun F hF => ?_⟩
  -- step 1: split off the first coordinate
  have hΦ : Measurable fun z : ℝ × (Fin m → ℝ) => F (z.1 / √(z.1 ^ 2 + ∑ i, z.2 i ^ 2)) :=
    hF.comp (by fun_prop)
  have e1 := (measurePreserving_splitFirst m).lintegral_comp hΦ
  simp only [← sum_sq_splitFirst] at e1
  simp only [splitFirst] at e1
  rw [e1, lintegral_prod _ hΦ.aemeasurable]
  -- step 2: the radial integral over the other coordinates
  have e2 : ∀ x : ℝ, ∫⁻ y, F (x / √(x ^ 2 + ∑ i, y i ^ 2)) ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      c * ∫⁻ r in Ioi (0 : ℝ), Gpol m F x r := fun x => by
    have := hc (fun s => F (x / √(x ^ 2 + s))) (hF.comp (by fun_prop))
    simpa [Gpol] using this
  simp only [e2]
  have hGm := measurable_Gpol m hF
  have hIm : Measurable fun x : ℝ => ∫⁻ r in Ioi (0 : ℝ), Gpol m F x r :=
    hGm.lintegral_prod_right'
  rw [lintegral_const_mul _ hIm, mul_assoc]
  congr 1
  -- step 3: the Gaussian density in the first coordinate, and the product measure on `ℝ²`
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 1) hIm]
  set f : ℝ × ℝ → ℝ≥0∞ := fun q => gaussianPDF 0 1 q.1 * (Ioi (0 : ℝ)).indicator (fun r => Gpol m F q.1 r) q.2
  have hf : Measurable f := by
    have hS : MeasurableSet (Set.univ ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
    have h2 : Measurable fun q : ℝ × ℝ =>
        (Set.univ ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)).indicator (fun q : ℝ × ℝ => Gpol m F q.1 q.2) q :=
      hGm.indicator hS
    have h1 : Measurable fun q : ℝ × ℝ => gaussianPDF 0 1 q.1 := (measurable_gaussianPDF 0 1).comp measurable_fst
    convert h1.mul h2 using 1
    funext q
    simp only [f, Set.indicator, Set.mem_prod, Set.mem_univ, true_and, Pi.mul_apply]
  have e3 : ∫⁻ x, ((gaussianPDF 0 1) * fun x => ∫⁻ r in Ioi (0 : ℝ), Gpol m F x r) x = ∫⁻ q, f q := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, f]
    have hx : Measurable fun r : ℝ => (Ioi (0 : ℝ)).indicator (fun r => Gpol m F x r) r :=
      (hGm.comp (measurable_const.prodMk measurable_id :
        Measurable fun r : ℝ => (x, r))).indicator measurableSet_Ioi
    rw [lintegral_const_mul _ hx, lintegral_indicator measurableSet_Ioi]
  rw [e3, ← lintegral_comp_polarCoord_symm f]
  -- step 4: polar coordinates
  have e4 : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • f (polarCoord.symm q) =
      ∫⁻ q in polarCoord.target, Arad m q.1 * Bang m F q.2 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
    obtain ⟨hρ, hθ⟩ := hq
    simp only [polarCoord_symm_apply, smul_eq_mul, f]
    exact polar_integrand hm F hρ hθ
  rw [e4, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (by unfold Arad; fun_prop) ?_]
  · congr 1
    unfold Bang
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.2 (Set.Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl)]
  · unfold Bang
    exact ((by fun_prop : Measurable fun θ : ℝ => ENNReal.ofReal (sin θ ^ (m - 1))).mul
      (hF.comp continuous_cos.measurable)).indicator measurableSet_Ioo |>.aemeasurable

lemma sqn_Xof_eq {p : ℕ} (g : Fin p × Fin 1 → ℝ) : sqn (Xof g) = ∑ e, g e ^ 2 := by
  simp [sqn, frob, Xof, Fintype.sum_prod_type, pow_two]

/-- `∫₀^π sin^{m−1}θ dθ` as an extended real. -/
def Bsin (m : ℕ) : ℝ≥0∞ := ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1))

/-- **The law of `g₁/|g|`** for `g` standard Gaussian in `ℝ^{m+1}`, `m ≥ 1`: its density is proportional to
`(1 − q²)^{(m−2)/2}`, written in the angle `q = cos θ`. -/
theorem lintegral_coord_law {m : ℕ} (hm : 1 ≤ m) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F (g (0, 0) / √(sqn (Xof g))) ∂(gaussV (E := Fin (m + 1) × Fin 1) 1) =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) / Bsin m := by
  obtain ⟨K, hK⟩ := lintegral_coord_const hm
  have h1 := hK (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1
  have hKB : K * Bsin m = 1 := by rw [Bsin]; exact h1.symm
  have hB0 : Bsin m ≠ 0 := fun h => by rw [h, mul_zero] at hKB; exact zero_ne_one hKB
  have hBt : Bsin m ≠ ⊤ := fun h => by
    rw [h] at hKB
    by_cases hK0 : K = 0
    · rw [hK0, zero_mul] at hKB; exact zero_ne_one hKB
    · rw [ENNReal.mul_top hK0] at hKB; exact ENNReal.top_ne_one hKB
  have hK' : K = 1 / Bsin m := by
    rw [ENNReal.eq_div_iff hB0 hBt, mul_comm]; exact hKB
  simp_rw [sqn_Xof_eq]
  rw [hK F hF, hK', div_eq_mul_inv, one_mul, div_eq_mul_inv, mul_comm]

lemma frob_mul_left {p : ℕ} (A B : Mat p 1) (O : Matrix (Fin p) (Fin p) ℝ) :
    frob A (O * B) = frob (Oᵀ * A) B := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The first basis vector of `ℝ^{p×1}`. -/
def eFirst (m : ℕ) : Mat (m + 1) 1 := Matrix.of fun i _ => if i = 0 then 1 else 0

lemma lintegral_shell_first {m : ℕ} (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ R, F (R 0 0 / √((m + 1 : ℕ) : ℝ)) ∂shellUnif (m + 1) =
      ∫⁻ g, F (g (0, 0) / √(sqn (Xof g))) ∂(gaussV (E := Fin (m + 1) × Fin 1) 1) := by
  have hmeas : Measurable (fun g : Fin (m + 1) × Fin 1 → ℝ =>
      (√((m + 1 : ℕ) : ℝ) / √(sqn (Xof g))) • Xof g) := by
    have hsqn : Measurable (fun g : Fin (m + 1) × Fin 1 → ℝ => sqn (Xof g)) := by
      simp_rw [sqn_Xof_eq]; fun_prop
    have hXof : Measurable (fun g : Fin (m + 1) × Fin 1 → ℝ => Xof g) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
    exact (measurable_const.div hsqn.sqrt).smul hXof
  have hh : Measurable (fun R : Mat (m + 1) 1 => F (R 0 0 / √((m + 1 : ℕ) : ℝ))) :=
    hF.comp ((measurable_mat_entry 0 0).div_const _)
  rw [shellUnif, lintegral_map hh hmeas]
  refine lintegral_congr fun g => ?_
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply]
  have hp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hs : √((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp

/-- **The overlap law.** For `R` on the sphere of radius `√p` (`p = m + 1`, `m ≥ 1`) and `R'` uniform on it, the
overlap `R·R'/p` has the law of `cos θ` with density `∝ sin^{p−2}θ` on `(0, π)`. -/
theorem lintegral_overlap_law {m : ℕ} (hm : 1 ≤ m) {R : Mat (m + 1) 1} (hR : sqn R = (m + 1 : ℕ))
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ R', F (frob R R' / (m + 1 : ℕ)) ∂shellUnif (m + 1) =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) / Bsin m := by
  set p : ℝ := ((m + 1 : ℕ) : ℝ)
  have hp : 0 < p := by positivity
  have hsp : 0 < √p := Real.sqrt_pos.2 hp
  set U : Mat (m + 1) 1 := (√p)⁻¹ • R
  have hU : Uᵀ * U = 1 := by
    ext a b
    fin_cases a; fin_cases b
    have : (Rᵀ * R) 0 0 = sqn R := by simp [sqn, frob, Matrix.mul_apply]
    simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq]
    rw [this, hR, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have he : (eFirst m)ᵀ * eFirst m = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [eFirst, Matrix.mul_apply, Finset.sum_ite_eq']
  obtain ⟨O, hOg, hOe⟩ := exists_orth_map_orthonormal_cols (Nat.succ_pos m) (eFirst m) U he hU
  have hO : Oᵀ * O = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).1 hOg
    simpa using this
  have hOtR : Oᵀ * R = √p • eFirst m := by
    have hR' : R = √p • U := by
      simp only [U, smul_smul, mul_inv_cancel₀ hsp.ne', one_smul]
    rw [hR', Matrix.mul_smul, ← hOe, ← Matrix.mul_assoc, hO, Matrix.one_mul]
  have hOmeas : Measurable fun R' : Mat (m + 1) 1 => O * R' := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    have heq : (fun R' : Mat (m + 1) 1 => (O * R') a b) = fun R' => ∑ k, O a k * R' k b :=
      funext fun R' => by simp only [Matrix.mul_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_mat_entry k b)
  have hfr : Measurable fun R' : Mat (m + 1) 1 => frob R R' := by
    have heq : (fun R' : Mat (m + 1) 1 => frob R R') = fun R' => ∑ i, ∑ a, R i a * R' i a := rfl
    rw [heq]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun a _ =>
      measurable_const.mul (measurable_mat_entry i a)
  have hh : Measurable (fun R' : Mat (m + 1) 1 => F (frob R R' / p)) := hF.comp (hfr.div_const _)
  rw [← shellUnif_map_orth hO, lintegral_map hh hOmeas]
  have e1 : ∀ R' : Mat (m + 1) 1, frob R (O * R') / p = R' 0 0 / √p := fun R' => by
    rw [frob_mul_left, hOtR]
    have : frob (√p • eFirst m) R' = √p * R' 0 0 := by
      simp [frob, eFirst, Finset.sum_ite_eq']
    rw [this]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  simp_rw [e1]
  rw [lintegral_shell_first F hF, lintegral_coord_law hm F hF]

/-! ### Bounds on the angular integrals -/

/-- `∫₀^π sin^{m−1} ≥ 1/√(m+1)`. -/
lemma Bsin_ge {m : ℕ} (hm : 1 ≤ m) : ENNReal.ofReal (1 / √((m + 1 : ℕ) : ℝ)) ≤ Bsin m := by
  set q : ℝ := ((m + 1 : ℕ) : ℝ)
  have hq : (2 : ℝ) ≤ q := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [q]; push_cast; linarith
  set δ : ℝ := 1 / √q
  have hsq : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ^ 2 = 1 / q := by simp only [δ]; rw [div_pow, Real.sq_sqrt (by linarith), one_pow]
  have hδ1 : δ < π / 2 := by
    have : δ ≤ 1 := by
      simp only [δ]; rw [div_le_one hsq]
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √q := Real.sqrt_le_sqrt (by linarith)
    linarith [pi_gt_three]
  have hsub : Icc (π / 2 - δ) (π / 2 + δ) ⊆ Ioo 0 π := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hpt : ∀ θ ∈ Icc (π / 2 - δ) (π / 2 + δ), ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (sin θ ^ (m - 1)) := by
    intro θ hθ
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (θ - π / 2) ^ 2 ≤ δ ^ 2 := by
      have : |θ - π / 2| ≤ δ := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      calc (θ - π / 2) ^ 2 = |θ - π / 2| ^ 2 := (sq_abs _).symm
        _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : 1 - 1 / (2 * q) ≤ sin θ := by
      rw [← Real.cos_sub_pi_div_two]
      have := Real.one_sub_sq_div_two_le_cos (x := θ - π / 2)
      rw [hδ2] at h1
      have : 1 / (2 * q) = (1 / q) / 2 := by ring
      linarith
    have ha : (-2 : ℝ) ≤ -(1 / (2 * q)) := by
      have : 1 / (2 * q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h3 := one_add_mul_le_pow ha (m - 1)
    have h4 : (0 : ℝ) ≤ 1 + -(1 / (2 * q)) := by
      have : 1 / (2 * q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h5 : (1 + -(1 / (2 * q))) ^ (m - 1) ≤ sin θ ^ (m - 1) :=
      pow_le_pow_left₀ h4 (by linarith) _
    have h6 : (1 : ℝ) / 2 ≤ 1 + ((m - 1 : ℕ) : ℝ) * -(1 / (2 * q)) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ q := by simp only [q]; push_cast [Nat.cast_sub hm]; linarith
      have : ((m - 1 : ℕ) : ℝ) * (1 / (2 * q)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
      linarith
    linarith
  calc ENNReal.ofReal (1 / √q) = ENNReal.ofReal (1 / 2) * volume (Icc (π / 2 - δ) (π / 2 + δ)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; simp only [δ]; ring
    _ = ∫⁻ _ in Icc (π / 2 - δ) (π / 2 + δ), ENNReal.ofReal (1 / 2) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ θ in Icc (π / 2 - δ) (π / 2 + δ), ENNReal.ofReal (sin θ ^ (m - 1)) :=
        setLIntegral_mono (by fun_prop) hpt
    _ ≤ Bsin m := lintegral_mono_set hsub

/-- `1/∫₀^π sin^{m−1} ≤ √(m+1)`. -/
lemma inv_Bsin_le {m : ℕ} (hm : 1 ≤ m) : (Bsin m)⁻¹ ≤ ENNReal.ofReal √((m + 1 : ℕ) : ℝ) := by
  have h := Bsin_ge hm
  have hs : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [one_div] at h
  calc (Bsin m)⁻¹ ≤ (ENNReal.ofReal (√((m + 1 : ℕ) : ℝ))⁻¹)⁻¹ := ENNReal.inv_le_inv.2 h
    _ = ENNReal.ofReal √((m + 1 : ℕ) : ℝ) := by rw [ENNReal.ofReal_inv_of_pos hs, inv_inv]

/-- A uniform bound on the angular integrand turns into a bound on the overlap moment. -/
lemma angular_le {m : ℕ} (hm : 1 ≤ m) (F : ℝ → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ θ ∈ Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ) ≤ ENNReal.ofReal b) :
    (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) / Bsin m ≤
      ENNReal.ofReal (π * b * √((m + 1 : ℕ) : ℝ)) := by
  have h1 : ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ) ≤ ENNReal.ofReal (π * b) := by
    calc _ ≤ ∫⁻ _ in Ioo 0 π, ENNReal.ofReal b := setLIntegral_mono_ae (by fun_prop)
            (Eventually.of_forall fun θ hθ => hF θ hθ)
      _ = ENNReal.ofReal (π * b) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hb, mul_comm]
  rw [div_eq_mul_inv]
  calc _ ≤ ENNReal.ofReal (π * b) * ENNReal.ofReal √((m + 1 : ℕ) : ℝ) := mul_le_mul' h1 (inv_Bsin_le hm)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- The integrand of `T_p`: `sin^{m−1}θ (1 − β cos²θ)^{−t} ≤ (1 − β)^{min(e,0)}`, `e = (m−1)/(2β) − t`. -/
lemma Tp_integrand_le {m : ℕ} {β t : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    sin θ ^ (m - 1) * (1 - β * cos θ ^ 2) ^ (-t) ≤
      (1 - β) ^ (min (((m - 1 : ℕ) : ℝ) / (2 * β) - t) 0) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  set S : ℝ := sin θ ^ 2
  have hS : 0 < S := by positivity
  have hS1 : S ≤ 1 := by have := sin_sq_le_one θ; simpa [S] using this
  set w : ℝ := 1 - β * cos θ ^ 2
  have hw : w = 1 - β + β * S := by simp only [w, S]; rw [cos_sq']; ring
  have hw1 : w ≤ 1 := by rw [hw]; nlinarith [hβ.1]
  have hwβ : 1 - β ≤ w := by rw [hw]; nlinarith [hβ.1]
  have hw0 : 0 < w := lt_of_lt_of_le (by linarith [hβ.2]) hwβ
  -- `S ≤ w^{1/β}` (Bernoulli)
  have hSw : S ≤ w ^ (1 / β) := by
    have h := one_add_mul_self_le_rpow_one_add (s := -(β * (1 - S))) (p := 1 / β)
      (by nlinarith [hβ.1, hβ.2]) (by rw [le_div_iff₀ hβ.1]; linarith [hβ.2])
    have e1 : 1 + -(β * (1 - S)) = w := by rw [hw]; ring
    have e2 : 1 + 1 / β * -(β * (1 - S)) = S := by have := hβ.1.ne'; field_simp; ring
    rw [e1, e2] at h; exact h
  -- `sin^{m−1} = S^{(m−1)/2} ≤ w^{(m−1)/(2β)}`
  have hsin : sin θ ^ (m - 1) = S ^ (((m - 1 : ℕ) : ℝ) / 2) := by
    simp only [S]
    rw [← Real.rpow_natCast (sin θ) 2, ← Real.rpow_mul hs.le]
    rw [show ((2 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) / 2) = ((m - 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hsin' : sin θ ^ (m - 1) ≤ w ^ (((m - 1 : ℕ) : ℝ) / (2 * β)) := by
    rw [hsin]
    calc S ^ (((m - 1 : ℕ) : ℝ) / 2) ≤ (w ^ (1 / β)) ^ (((m - 1 : ℕ) : ℝ) / 2) :=
          Real.rpow_le_rpow hS.le hSw (by positivity)
      _ = w ^ (((m - 1 : ℕ) : ℝ) / (2 * β)) := by
          rw [← Real.rpow_mul hw0.le]; congr 1; field_simp
  have hprod : sin θ ^ (m - 1) * w ^ (-t) ≤ w ^ (((m - 1 : ℕ) : ℝ) / (2 * β) - t) := by
    rw [sub_eq_add_neg, Real.rpow_add hw0]
    exact mul_le_mul_of_nonneg_right hsin' (Real.rpow_nonneg hw0.le _)
  refine hprod.trans ?_
  rcases le_total (((m - 1 : ℕ) : ℝ) / (2 * β) - t) 0 with he | he
  · rw [min_eq_left he]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hβ.2]) hwβ he
  · rw [min_eq_right he, Real.rpow_zero]
    exact Real.rpow_le_one hw0.le hw1 he

/-- The integrand of `Σ_p`: `sin^{p−2}θ min((sin²θ)^{−p/2}, M) ≤ M^{2/p}` (`p ≥ 2`, `M ≥ 1`). -/
lemma Sigma_integrand_le {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 1 ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    sin θ ^ (p - 2) * min ((1 - cos θ ^ 2) ^ (-(p : ℝ) / 2)) M ≤ M ^ (2 / (p : ℝ)) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have e1 : (1 - cos θ ^ 2) ^ (-(p : ℝ) / 2) = sin θ ^ (-(p : ℝ)) := by
    rw [← sin_sq, ← Real.rpow_natCast (sin θ) 2, ← Real.rpow_mul hs.le]; congr 1; push_cast; ring
  rw [e1]
  have e2 : sin θ ^ (p - 2) = sin θ ^ ((p : ℝ) - 2) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast [Nat.cast_sub hp]; ring
  rw [e2]
  set x := sin θ
  rcases le_total (x ^ (-(p : ℝ))) M with h | h
  · rw [min_eq_left h, ← Real.rpow_add hs]
    have : (p : ℝ) - 2 + -(p : ℝ) = -(p : ℝ) * (2 / p) := by field_simp; ring
    rw [this, Real.rpow_mul hs.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hs.le _) h (by positivity)
  · rw [min_eq_right h]
    -- `x^p ≤ 1/M`, so `x^{p−2} = (x^p)^{(p−2)/p} ≤ M^{−(p−2)/p}`
    have hxp : x ^ (p : ℝ) ≤ M⁻¹ := by
      rw [Real.rpow_neg hs.le] at h
      have hpos : 0 < x ^ (p : ℝ) := Real.rpow_pos_of_pos hs _
      exact (le_inv_comm₀ (by linarith) hpos).1 h
    have e3 : x ^ ((p : ℝ) - 2) = (x ^ (p : ℝ)) ^ (((p : ℝ) - 2) / p) := by
      rw [← Real.rpow_mul hs.le]; congr 1; field_simp
    have hexp : 0 ≤ ((p : ℝ) - 2) / p := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      exact div_nonneg (by linarith) hp0.le
    have h4 : x ^ ((p : ℝ) - 2) ≤ (M⁻¹) ^ (((p : ℝ) - 2) / p) := by
      rw [e3]; exact Real.rpow_le_rpow (Real.rpow_nonneg hs.le _) hxp hexp
    have hM0 : 0 < M := by linarith
    calc x ^ ((p : ℝ) - 2) * M ≤ (M⁻¹) ^ (((p : ℝ) - 2) / p) * M := mul_le_mul_of_nonneg_right h4 hM0.le
      _ = M ^ (2 / (p : ℝ)) := by
          rw [Real.inv_rpow hM0.le, ← Real.rpow_neg hM0.le]
          conv_lhs => arg 2; rw [← Real.rpow_one M]
          rw [← Real.rpow_add hM0]; congr 1; field_simp; ring

/-! ### Pairs of codewords -/

lemma codeMeas_map_pair {p M : ℕ} {i i' : Fin M} (hii : i ≠ i') :
    (codeMeas p M).map (fun c => (c i, c i')) = (shellUnif p).prod (shellUnif p) := by
  have := isProbabilityMeasure_shellUnif p
  have : IsProbabilityMeasure (codeMeas p M) := by unfold codeMeas; infer_instance
  have hind : iIndepFun (fun i (c : Fin M → Mat p 1) => c i) (codeMeas p M) := by
    have := iIndepFun_pi (μ := fun _ : Fin M => shellUnif p) (X := fun _ => id) (fun _ => aemeasurable_id)
    simpa [codeMeas] using this
  have h2 := (hind.indepFun hii).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply i').aemeasurable
  have hi : ∀ j : Fin M, (codeMeas p M).map (fun c => c j) = shellUnif p := fun j =>
    (measurePreserving_eval (fun _ : Fin M => shellUnif p) j).map_eq
  rw [h2, hi, hi]

/-- **Overlap of two codewords of a random code.** -/
theorem lintegral_code_pair {m M : ℕ} (hm : 1 ≤ m) {i i' : Fin M} (hii : i ≠ i') (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ c, F (frob (c i) (c i') / (m + 1 : ℕ)) ∂codeMeas (m + 1) M =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) / Bsin m := by
  have := isProbabilityMeasure_shellUnif (m + 1)
  have hfr : Measurable fun z : Mat (m + 1) 1 × Mat (m + 1) 1 => frob z.1 z.2 := by
    have heq : (fun z : Mat (m + 1) 1 × Mat (m + 1) 1 => frob z.1 z.2) =
        fun z => ∑ a, ∑ b, z.1 a b * z.2 a b := rfl
    rw [heq]
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      ((measurable_mat_entry a b).comp measurable_fst).mul ((measurable_mat_entry a b).comp measurable_snd)
  have hG : Measurable fun z : Mat (m + 1) 1 × Mat (m + 1) 1 => F (frob z.1 z.2 / (m + 1 : ℕ)) :=
    hF.comp (hfr.div_const _)
  have hpair : Measurable fun c : Fin M → Mat (m + 1) 1 => (c i, c i') :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply i')
  have e1 : ∫⁻ c, F (frob (c i) (c i') / (m + 1 : ℕ)) ∂codeMeas (m + 1) M =
      ∫⁻ z, F (frob z.1 z.2 / (m + 1 : ℕ)) ∂((shellUnif (m + 1)).prod (shellUnif (m + 1))) := by
    rw [← codeMeas_map_pair hii, lintegral_map hG hpair]
  rw [e1, lintegral_prod _ hG.aemeasurable]
  have e2 : ∀ᵐ R ∂shellUnif (m + 1), ∫⁻ R', F (frob R R' / (m + 1 : ℕ)) ∂shellUnif (m + 1) =
      (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ (m - 1)) * F (cos θ)) / Bsin m := by
    filter_upwards [ae_sqn_shellUnif (Nat.succ_pos m)] with R hR
    exact lintegral_overlap_law hm hR F hF
  rw [lintegral_congr_ae e2, lintegral_const, measure_univ, mul_one]

/-- Almost surely every codeword of a random code lies on the sphere. -/
lemma ae_code_shell {p M : ℕ} (hp : 0 < p) : ∀ᵐ c ∂codeMeas p M, ∀ i, sqn (c i) = p := by
  have := isProbabilityMeasure_shellUnif p
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin M => shellUnif p) i).quasiMeasurePreserving.ae
    (ae_sqn_shellUnif hp)

/-- `Γ² ≤ 1` on the sphere. -/
lemma ovl_sq_le_one {p : ℕ} (hp : 0 < p) {R R' : Mat p 1} (hR : sqn R = p) (hR' : sqn R' = p) :
    (frob R R' / p) ^ 2 ≤ 1 := by
  have hcs : frob R R' ^ 2 ≤ sqn R * sqn R' := by
    simp only [sqn, frob, Fin.sum_univ_one]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _ |>.trans (le_of_eq (by simp [pow_two]))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_pow, div_le_one (by positivity)]
  rw [hR, hR'] at hcs; nlinarith

/-! ### Borel–Cantelli along an injective sequence of sizes -/

lemma tsum_ne_top_of_bound {p : ℕ → ℕ} (hp : Function.Injective p) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (a : ℕ → ℝ≥0∞) (J : ℕ) (ha : ∀ j ≥ J, a j ≤ ENNReal.ofReal (C * p j * exp (-c * p j)))
    (ha1 : ∀ j, a j ≤ 1) : ∑' j, a j ≠ ⊤ := by
  set g : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (C * k * exp (-c * k))
  have hb : ∀ j, a j ≤ (if j < J then 1 else 0) + g (p j) := fun j => by
    by_cases hj : j < J
    · simp only [hj, ite_true]; exact (ha1 j).trans le_self_add
    · simp only [hj, ite_false, zero_add]; exact ha j (not_lt.1 hj)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
  rw [tsum_add]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · rw [tsum_eq_sum (s := Finset.range J) (fun j hj => by simp only [Finset.mem_range] at hj; simp [hj])]
    exact ENNReal.sum_ne_top.2 fun j _ => by split_ifs <;> simp
  · refine ne_top_of_le_ne_top ?_ (tsum_comp_le_tsum_of_injective hp g)
    have hsum : Summable fun k : ℕ => C * k * exp (-c * k) := by
      have := (Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left C
      simpa [pow_one, mul_assoc] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
    exact ENNReal.ofReal_ne_top

/-! ### Markov bound for a sum over pairs of codewords -/

lemma measurable_frob_pair {p M : ℕ} (i i' : Fin M) :
    Measurable fun c : Fin M → Mat p 1 => frob (c i) (c i') := by
  have heq : (fun c : Fin M → Mat p 1 => frob (c i) (c i')) = fun c => ∑ a, ∑ b, c i a b * c i' a b := rfl
  rw [heq]
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    ((measurable_mat_entry a b).comp (measurable_pi_apply i)).mul
      ((measurable_mat_entry a b).comp (measurable_pi_apply i'))

/-- **Markov's inequality for a pair sum over a random code.** If `sin^{p−2}θ G(cos θ) ≤ b` on `(0, π)` and `G ≥ 0` on
`[−1, 1]`, then the probability that a codeword leaves the sphere or that `Σ_{i≠i'} G(Γ_{ii'}) ≥ t M²` is at most
`π b √p / t`. -/
theorem code_pairsum_markov {p M : ℕ} (hp : 2 ≤ p) (hM : 0 < M) (G : ℝ → ℝ) (hG : Measurable G)
    (hG0 : ∀ q : ℝ, q ^ 2 ≤ 1 → 0 ≤ G q) {b : ℝ} (hb : 0 ≤ b)
    (hGb : ∀ θ ∈ Ioo 0 π, sin θ ^ (p - 2) * G (cos θ) ≤ b) {t : ℝ} (ht : 0 < t) :
    codeMeas p M {c | ¬ (∀ i, sqn (c i) = p) ∨
      t * (M : ℝ) ^ 2 ≤ ∑ i, ∑ i' ∈ univ.erase i, G (frob (c i) (c i') / p)} ≤
      ENNReal.ofReal (π * b * √(p : ℝ) / t) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have := isProbabilityMeasure_shellUnif (m + 1)
  set K : ℝ := π * b * √((m + 1 : ℕ) : ℝ)
  have hK : 0 ≤ K := by positivity
  set Z : (Fin M → Mat (m + 1) 1) → ℝ≥0∞ := fun c =>
    ∑ i, ∑ i' ∈ univ.erase i, ENNReal.ofReal (G (frob (c i) (c i') / (m + 1 : ℕ)))
  have hmeasT : ∀ i i' : Fin M, Measurable fun c : Fin M → Mat (m + 1) 1 =>
      ENNReal.ofReal (G (frob (c i) (c i') / (m + 1 : ℕ))) := fun i i' =>
    ENNReal.measurable_ofReal.comp (hG.comp ((measurable_frob_pair i i').div_const _))
  have hZm : Measurable Z :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ => hmeasT i i'
  -- each pair
  have hpair : ∀ i i' : Fin M, i ≠ i' →
      ∫⁻ c, ENNReal.ofReal (G (frob (c i) (c i') / (m + 1 : ℕ))) ∂codeMeas (m + 1) M ≤ ENNReal.ofReal K := by
    intro i i' hii
    rw [lintegral_code_pair hm hii (fun q => ENNReal.ofReal (G q)) (ENNReal.measurable_ofReal.comp hG)]
    refine angular_le hm (fun q => ENNReal.ofReal (G q)) hb fun θ hθ => ?_
    have hs : 0 ≤ sin θ ^ (m - 1) := pow_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _
    show ENNReal.ofReal (sin θ ^ (m - 1)) * ENNReal.ofReal (G (cos θ)) ≤ _
    rw [← ENNReal.ofReal_mul hs]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hGb θ hθ
    simpa using this
  have hZ : ∫⁻ c, Z c ∂codeMeas (m + 1) M ≤ (M : ℝ≥0∞) * ((M : ℝ≥0∞) * ENNReal.ofReal K) := by
    simp only [Z]
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun i' _ => hmeasT i i']
    calc _ ≤ ∑ _i : Fin M, (M : ℝ≥0∞) * ENNReal.ofReal K := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_finsetSum _ fun i' _ => hmeasT i i']
          calc _ ≤ ∑ _i' ∈ univ.erase i, ENNReal.ofReal K :=
                Finset.sum_le_sum fun i' hi' => hpair i i' (Finset.ne_of_mem_erase hi').symm
            _ ≤ ∑ _i' : Fin M, ENNReal.ofReal K := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
            _ = _ := by simp
      _ = _ := by simp
  -- the bad set
  have hsub : {c : Fin M → Mat (m + 1) 1 | ¬ (∀ i, sqn (c i) = ((m + 1 : ℕ) : ℝ)) ∨
      t * (M : ℝ) ^ 2 ≤ ∑ i, ∑ i' ∈ univ.erase i, G (frob (c i) (c i') / (m + 1 : ℕ))} ⊆
      {c | ¬ (∀ i, sqn (c i) = ((m + 1 : ℕ) : ℝ))} ∪ {c | ENNReal.ofReal (t * (M : ℝ) ^ 2) ≤ Z c} := by
    intro c hc
    by_cases hsh : ∀ i, sqn (c i) = ((m + 1 : ℕ) : ℝ)
    · right
      have hc' := hc.resolve_left (not_not.2 hsh)
      have hnn : ∀ i, ∀ i' ∈ univ.erase i, 0 ≤ G (frob (c i) (c i') / (m + 1 : ℕ)) := fun i i' _ =>
        hG0 _ (ovl_sq_le_one (Nat.succ_pos m) (hsh i) (hsh i'))
      show ENNReal.ofReal (t * (M : ℝ) ^ 2) ≤ ∑ i, ∑ i' ∈ univ.erase i, _
      calc ENNReal.ofReal (t * (M : ℝ) ^ 2) ≤ ENNReal.ofReal (∑ i, ∑ i' ∈ univ.erase i,
            G (frob (c i) (c i') / (m + 1 : ℕ))) := ENNReal.ofReal_le_ofReal hc'
        _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg (hnn i)]
          exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg (hnn i)
    · left; exact hsh
  have h0 : codeMeas (m + 1) M {c | ¬ (∀ i, sqn (c i) = ((m + 1 : ℕ) : ℝ))} = 0 := by
    have := ae_code_shell (M := M) (Nat.succ_pos m)
    rw [ae_iff] at this
    simpa using this
  have htM : 0 < t * (M : ℝ) ^ 2 := by positivity
  calc _ ≤ codeMeas (m + 1) M ({c | ¬ (∀ i, sqn (c i) = ((m + 1 : ℕ) : ℝ))} ∪
        {c | ENNReal.ofReal (t * (M : ℝ) ^ 2) ≤ Z c}) := measure_mono hsub
    _ ≤ 0 + codeMeas (m + 1) M {c | ENNReal.ofReal (t * (M : ℝ) ^ 2) ≤ Z c} := by
        rw [← h0]; exact measure_union_le _ _
    _ ≤ (∫⁻ c, Z c ∂codeMeas (m + 1) M) / ENNReal.ofReal (t * (M : ℝ) ^ 2) := by
        rw [zero_add]
        exact meas_ge_le_lintegral_div hZm.aemeasurable (ENNReal.ofReal_pos.2 htM).ne' ENNReal.ofReal_ne_top
    _ ≤ ((M : ℝ≥0∞) * ((M : ℝ≥0∞) * ENNReal.ofReal K)) / ENNReal.ofReal (t * (M : ℝ) ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (K / t) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos htM]
        congr 1
        have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
        field_simp
    _ = _ := rfl

/-! ### Borel–Cantelli for a sequence of random codes -/

/-- **Borel–Cantelli.** If the bad sets of the codes have probability `≤ C p e^{−cp}` eventually, and the sizes `p_j`
are distinct, then almost surely the code avoids its bad set eventually. -/
theorem ae_eventually_code_notMem {p M : ℕ → ℕ} (hp : Function.Injective p) {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω') [IsProbabilityMeasure P] (code : ∀ j, Ω' → Fin (M j) → Mat (p j) 1)
    (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (M j)) (B : ∀ j, Set (Fin (M j) → Mat (p j) 1))
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hB : ∀ᶠ j in atTop, codeMeas (p j) (M j) (B j) ≤ ENNReal.ofReal (C * p j * exp (-c * p j))) :
    ∀ᵐ ω' ∂P, ∀ᶠ j in atTop, code j ω' ∉ B j := by
  have hprob : ∀ j, IsProbabilityMeasure (codeMeas (p j) (M j)) := fun j => by
    have := isProbabilityMeasure_shellUnif (p j); unfold codeMeas; infer_instance
  have hP : ∀ j, P (code j ⁻¹' B j) ≤ codeMeas (p j) (M j) (B j) := fun j => by
    have hae := hmeas j
    calc P (code j ⁻¹' B j) ≤ P (code j ⁻¹' toMeasurable (codeMeas (p j) (M j)) (B j)) :=
          measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
      _ = codeMeas (p j) (M j) (B j) := by
          rw [← Measure.map_apply_of_aemeasurable hae (measurableSet_toMeasurable _ _), hcode j,
            measure_toMeasurable]
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hB
  have hsum : ∑' j, P (code j ⁻¹' B j) ≠ ⊤ :=
    tsum_ne_top_of_bound hp hC hc _ J (fun j hj => (hP j).trans (hJ j hj)) (fun j => prob_le_one)
  have := ae_eventually_notMem hsum
  filter_upwards [this] with ω' hω'
  exact hω'

/-- Combining countably many `ε`: if for each `ε > 0` a property holds a.s. eventually, and it is monotone in `ε`,
then a.s. it holds eventually for every `ε > 0`. -/
lemma ae_forall_pos_eventually {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} (Q : ℝ → ℕ → Ω' → Prop)
    (h : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ j in atTop, Q ε j ω)
    (hmono : ∀ ε ε' j ω, ε ≤ ε' → Q ε j ω → Q ε' j ω) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ j in atTop, Q ε j ω := by
  have h' : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ j in atTop, Q (1 / (k + 1 : ℝ)) j ω :=
    ae_all_iff.2 fun k => h _ (by positivity)
  filter_upwards [h'] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hω k).mono fun j hj => hmono _ _ _ _ hk.le hj

/-- `S < e^{εp} M²` with `S ≥ 0` gives `(1/p) log(S/M²) ≤ ε`. -/
lemma log_avg_le {S ε : ℝ} {M p : ℕ} (hε : 0 ≤ ε) (hS : 0 ≤ S) (hM : 0 < M) (hp : 0 < p)
    (h : S < exp (ε * p) * (M : ℝ) ^ 2) : log ((1 / (M : ℝ) ^ 2) * S) / p ≤ ε := by
  have hM0 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hp0]
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, log_zero]; positivity
  · have hY : 0 < (1 / (M : ℝ) ^ 2) * S := by positivity
    have : (1 / (M : ℝ) ^ 2) * S < exp (ε * p) := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hM0]; exact h
    have := (log_lt_log hY this)
    rw [log_exp] at this
    linarith

end GaussianComparison.Limit
