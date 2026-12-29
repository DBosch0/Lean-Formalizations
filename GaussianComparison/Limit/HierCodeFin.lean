import GaussianComparison.Limit.HierCodeLim

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

/-! ### Marginals of Gaussian product measures -/

lemma mp_comp_inj {ι ι' : Type*} [Fintype ι] [Fintype ι'] (μ : Measure ℝ) [IsProbabilityMeasure μ] {e : ι' → ι}
    (he : Function.Injective e) :
    MeasurePreserving (fun (y : ι → ℝ) i => y (e i)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have hm : Measurable (fun (y : ι → ℝ) i => y (e i)) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  set t : ι → Set ℝ := fun i => if h : ∃ j, e j = i then s h.choose else Set.univ with ht
  have ht1 : ∀ j, t (e j) = s j := fun j => by
    have h : ∃ j', e j' = e j := ⟨j, rfl⟩
    simp only [ht, dif_pos h]; exact congrArg s (he h.choose_spec)
  have ht2 : ∀ i, i ∉ Finset.univ.image e → t i = Set.univ := fun i hi => by
    have h : ¬ ∃ j, e j = i := fun ⟨j, hj⟩ => hi (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
    simp only [ht, dif_neg h]
  have hpre : (fun (y : ι → ℝ) i => y (e i)) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ Finset.univ.image e
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
        rw [ht1]; exact h j
      · rw [ht2 i hi]; trivial
    · intro h j; rw [← ht1]; exact h (e j)
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e))
    (fun i _ hi => by rw [ht2 i hi, measure_univ]), Finset.prod_image (fun a _ b _ h => he h)]
  exact Finset.prod_congr rfl fun j _ => by rw [ht1]

/-- The `(g, h)` part of one vertex. -/
def ghOf {n p : ℕ} (ζ : DNoise n p → ℝ) : (Fin p → ℝ) × (Fin n → ℝ) :=
  (fun r => ζ (Sum.inl (r, 0)), fun i => ζ (Sum.inr (Sum.inl (i, 0))))

lemma mp_ghOf (n p : ℕ) : MeasurePreserving (ghOf (n := n) (p := p)) (dGauss n p) ((gaussPi p).prod (gaussPi n)) := by
  set e : Fin p ⊕ Fin n → DNoise n p := Sum.elim (fun r => Sum.inl (r, 0)) (fun i => Sum.inr (Sum.inl (i, 0))) with he
  have hinj : Function.Injective e := by
    rintro (a | a) (b | b) h <;> simp_all
  have h1 := mp_comp_inj (gaussianReal 0 1) hinj
  have h2 := (measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin n => gaussianReal (0 : ℝ) 1)).comp h1
  exact h2

lemma mp_ghOf_root (n p : ℕ) : MeasurePreserving (fun ξ : HPath n p 1 => ghOf (ξ 0)) (pathGauss n p 1)
    ((gaussPi p).prod (gaussPi n)) :=
  (mp_ghOf n p).comp (measurePreserving_eval (fun _ : Fin (1 + 1) => dGauss n p) 0)

/-- Orthogonal invariance of `gaussPi`. -/
lemma mp_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    MeasurePreserving (fun z : Fin p → ℝ => fun r => ∑ k, O r k * z k) (gaussPi p) (gaussPi p) := by
  have hinj : Function.Injective (fun r : Fin p => (r, (0 : Fin 1))) := fun a b h => (Prod.mk.inj h).1
  have h1 := mp_comp_inj (gaussianReal 0 1) hinj
  have hm : Measurable (fun z : Fin p → ℝ => fun r => ∑ k, O r k * z k) := by fun_prop
  refine ⟨hm, ?_⟩
  have h2 := gaussV_map_orth hO
  have hm2 : Measurable fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2 := by
    refine measurable_pi_iff.2 fun e => ?_
    simp only [Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
  calc (gaussPi p).map (fun z : Fin p → ℝ => fun r => ∑ k, O r k * z k)
      = ((gaussV (E := Fin p × Fin 1) 1).map (fun y i => y (i, 0))).map (fun z : Fin p → ℝ => fun r => ∑ k, O r k * z k) := by
        rw [h1.map_eq]
    _ = ((gaussV (E := Fin p × Fin 1) 1).map (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2)).map
          (fun y i => y (i, 0)) := by
        rw [Measure.map_map hm h1.measurable, Measure.map_map h1.measurable hm2]; rfl
    _ = _ := by rw [h2, h1.map_eq]

/-- `|g|`. -/
def nrm {m : ℕ} (g : Fin m → ℝ) : ℝ := √(∑ k, g k ^ 2)

lemma measurable_nrm {m : ℕ} : Measurable (nrm (m := m)) := by unfold nrm; fun_prop

lemma exists_unit {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) : ∃ u : Fin m → ℝ, ∑ k, u k ^ 2 = 1 ∧ ∀ k, g k = nrm g * u k := by
  have h0 : 0 ≤ ∑ k, g k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : nrm g = 0
  · refine ⟨e0 hm, sum_e0_sq hm, fun k => ?_⟩
    rw [h, zero_mul]
    have h1 : ∑ k, g k ^ 2 = 0 := (Real.sqrt_eq_zero h0).1 h
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 k (Finset.mem_univ _))
  · refine ⟨fun k => g k / nrm g, ?_, fun k => by field_simp⟩
    simp only [div_pow]
    rw [← Finset.sum_div, nrm, Real.sq_sqrt h0, div_self]
    intro h1; exact h (by rw [nrm, h1, Real.sqrt_zero])

lemma dev_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {s ε : ℝ} (hε : 0 < ε)
    (hX : Integrable X μ) (hX2 : Integrable (fun ω => X ω ^ 2) μ) (h1 : ∫ ω, X ω ^ 2 ∂μ = 1) (h2 : |∫ ω, X ω ∂μ - 1| ≤ s)
    (hs : s / ε ≤ ε / 2) : Integrable (fun ω => |X ω - 1|) μ ∧ ∫ ω, |X ω - 1| ∂μ ≤ ε := by
  have hint : Integrable (fun ω => |X ω - 1|) μ := (hX.sub (integrable_const 1)).abs
  refine ⟨hint, ?_⟩
  have hpt : ∀ ω, |X ω - 1| ≤ (ε / 2 + 1 / ε) + (1 / (2 * ε)) * X ω ^ 2 + (-(1 / ε)) * X ω - 1 / (2 * ε) := fun ω => by
    have h1 := sq_abs (X ω - 1)
    set x := |X ω - 1|
    have h3 : (ε / 2 + 1 / ε) + (1 / (2 * ε)) * X ω ^ 2 + (-(1 / ε)) * X ω - 1 / (2 * ε) = (ε ^ 2 + x ^ 2) / (2 * ε) := by
      rw [h1]; field_simp; ring
    rw [h3, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - ε)]
  have i1 : Integrable (fun ω => (ε / 2 + 1 / ε) + (1 / (2 * ε)) * X ω ^ 2) μ :=
    (integrable_const (μ := μ) (ε / 2 + 1 / ε)).add (hX2.const_mul (1 / (2 * ε)))
  have i2 : Integrable (fun ω => (ε / 2 + 1 / ε) + (1 / (2 * ε)) * X ω ^ 2 + (-(1 / ε)) * X ω) μ :=
    i1.add (hX.const_mul (-(1 / ε)))
  have h3 := integral_mono hint (i2.sub (integrable_const (1 / (2 * ε)))) hpt
  have h4 : ∫ ω, ((ε / 2 + 1 / ε) + (1 / (2 * ε)) * X ω ^ 2 + (-(1 / ε)) * X ω - 1 / (2 * ε)) ∂μ =
      (ε / 2 + 1 / ε) + (1 / (2 * ε)) * 1 + (-(1 / ε)) * ∫ ω, X ω ∂μ - 1 / (2 * ε) := by
    rw [integral_sub i2 (integrable_const _)]
    rw [integral_add i1 (hX.const_mul _)]
    rw [integral_add (integrable_const _) (hX2.const_mul _), integral_const_mul, integral_const_mul, h1,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
  refine h3.trans (le_trans (le_of_eq h4) ?_)
  have h5 := (abs_le.1 h2).1
  have h6 : (1 / ε) * (1 - ∫ ω, X ω ∂μ) ≤ s / ε := by
    rw [div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right (by linarith) hε.le
  linarith

/-- `E||g|/√m − 1| → 0`. -/
lemma nrm_dev {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, Integrable (fun g : Fin m → ℝ => |nrm g / √m - 1|) (gaussPi m) ∧
    ∫ g, |nrm g / √m - 1| ∂gaussPi m ≤ ε := by
  have hlim : Tendsto (fun m : ℕ => √(C4 / m) / ε) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => C4 / (m : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    simpa using h2.div_const ε
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (ge_mem_nhds (half_pos hε))] with m hm hs
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  obtain ⟨hi, hb⟩ := pi_norm_mean hm (id : Fin m → Fin m) Function.injective_id
  simp only [id] at hi hb
  have hX : Integrable (fun g : Fin m → ℝ => nrm g / √m) (gaussPi m) := hi.div_const _
  have hsq : ∀ k : Fin m, Integrable (fun g : Fin m → ℝ => g k ^ 2) (gaussPi m) := fun k =>
    (measurePreserving_eval (fun _ : Fin m => gaussianReal (0 : ℝ) 1) k).integrable_comp_of_integrable integrable_sq_gauss
  have hX2 : Integrable (fun g : Fin m → ℝ => (nrm g / √m) ^ 2) (gaussPi m) := by
    refine ((integrable_finsetSum Finset.univ fun k _ => hsq k).div_const (m : ℝ)).congr (ae_of_all _ fun g => ?_)
    simp only [nrm]
    rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt hm0.le]
  have hX2v : ∫ g, (nrm g / √m) ^ 2 ∂gaussPi m = 1 := by
    have : (fun g : Fin m → ℝ => (nrm g / √m) ^ 2) = fun g : Fin m → ℝ => (∑ k, g k ^ 2) / m := by
      funext g; simp only [nrm]
      rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt hm0.le]
    rw [this, integral_div, integral_finsetSum _ fun k _ => hsq k]
    have h1 : ∀ k : Fin m, ∫ g : Fin m → ℝ, g k ^ 2 ∂gaussPi m = 1 := fun k => GaussianComparison.Gauss.integral_coord_sq k
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hm0.ne']
  refine dev_of_sq hε hX hX2 hX2v ?_ hs
  have h3 : ∫ g, nrm g / √m ∂gaussPi m = (∫ g : Fin m → ℝ, √(∑ r, g r ^ 2) ∂gaussPi m) / √m := integral_div _ _
  rw [h3]; exact hb

/-! ### The root reductions -/

variable {p n : ℕ}

/-- `E₁ exp(k max_i −(√A₀ g⁽⁰⁾ + √τ² z)·R_i)`. -/
def ZtG {M : ℕ} (k A0 τ2 : ℝ) (g0 : Fin p → ℝ) (c : Fin M → Mat p 1) : ℝ :=
  ∫ z, exp (k * ⨆ i, -ip (fun r => √A0 * g0 r + √τ2 * z r) (c i)) ∂gaussPi p

lemma measurable_ZtG {M : ℕ} (k A0 τ2 : ℝ) :
    Measurable fun x : (Fin p → ℝ) × (Fin M → Mat p 1) => ZtG k A0 τ2 x.1 x.2 := by
  have h : Measurable fun x : ((Fin p → ℝ) × (Fin M → Mat p 1)) × (Fin p → ℝ) =>
      exp (k * ⨆ i, -ip (fun r => √A0 * x.1.1 r + √τ2 * x.2 r) (x.1.2 i)) := by
    refine ((Measurable.iSup fun i => ?_).const_mul k).exp
    have h1 : Measurable fun x : ((Fin p → ℝ) × (Fin M → Mat p 1)) × (Fin p → ℝ) =>
        ((fun r => √A0 * x.1.1 r + √τ2 * x.2 r : Fin p → ℝ), x.1.2 i) :=
      (measurable_pi_iff.2 fun r => by fun_prop).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    exact (measurable_ip2.comp h1).neg
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gaussPi p)).measurable

lemma exists_rot (hp : 0 < p) {u : Fin p → ℝ} (hu : ∑ k, u k ^ 2 = 1) :
    ∃ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 ∧ ∀ r, O r ⟨0, hp⟩ = u r := by
  have h1 : (Matrix.of fun (r : Fin p) (_ : Fin 1) => e0 hp r)ᵀ * (Matrix.of fun (r : Fin p) (_ : Fin 1) => e0 hp r) = 1 := by
    ext a b; fin_cases a; fin_cases b
    simpa [Matrix.mul_apply, pow_two] using sum_e0_sq hp
  have h2 : (Matrix.of fun (r : Fin p) (_ : Fin 1) => u r)ᵀ * (Matrix.of fun (r : Fin p) (_ : Fin 1) => u r) = 1 := by
    ext a b; fin_cases a; fin_cases b
    simpa [Matrix.mul_apply, pow_two] using hu
  obtain ⟨O, hO, hOu⟩ := exists_orth_map_orthonormal_cols hp _ _ h1 h2
  refine ⟨O, ?_, fun r => ?_⟩
  · have := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hO; simpa [Matrix.star_eq_conjTranspose] using this
  · have := congrFun (congrFun hOu r) 0
    simpa [Matrix.mul_apply, e0, Pi.single_apply] using this

lemma ip_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (z : Fin p → ℝ) (R : Mat p 1) :
    ip (fun r => ∑ k, O r k * z k) (O * R) = ip z R := by
  have h : ∀ k l, ∑ r, O r k * O r l = if k = l then 1 else 0 := fun k l => by
    have := congrFun (congrFun hO k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [ip, Matrix.mul_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  calc ∑ l, ∑ r, O r k * z k * (O r l * R l 0) = ∑ l, z k * R l 0 * ∑ r, O r k * O r l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by simp_rw [h]; simp

/-- Rotation to the first axis. -/
lemma ZtG_rot {M : ℕ} (hp : 0 < p) (k A0 τ2 : ℝ) (g0 : Fin p → ℝ) :
    ∃ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 ∧ ∀ c : Fin M → Mat p 1,
      ZtG k A0 τ2 g0 (fun i => O * c i) = Ztl hp k (√A0 * nrm g0 / √p) √τ2 c := by
  obtain ⟨u, hu, hgu⟩ := exists_unit hp g0
  obtain ⟨O, hO, hO0⟩ := exists_rot hp (u := fun r => -u r) (by simpa using hu)
  have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hp)).ne'
  have hO' : (-O)ᵀ * (-O) = 1 := by simpa using hO
  refine ⟨O, hO, fun c => ?_⟩
  have hm : Measurable fun z : Fin p → ℝ => exp (k * ⨆ i, -ip (fun r => √A0 * g0 r + √τ2 * z r) (O * c i)) :=
    ((Measurable.iSup fun i => by unfold ip; fun_prop).const_mul k).exp
  have hch := integral_map (μ := gaussPi p) (mp_orth hO').measurable.aemeasurable hm.aestronglyMeasurable
  rw [(mp_orth hO').map_eq] at hch
  rw [ZtG, Ztl, hch]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  congr 2
  refine iSup_congr fun i => ?_
  have h1 : ip (fun r => ∑ k, O r k * e0 hp k) (O * c i) = c i ⟨0, hp⟩ 0 := by rw [ip_orth hO, ip_e0]
  have h2 : (fun r => ∑ k, O r k * e0 hp k) = fun r => -u r := by
    funext r; rw [← hO0]; simp [e0, Pi.single_apply]
  rw [h2] at h1
  have h3 := ip_orth hO z (c i)
  have h4 : -ip (fun r => √A0 * g0 r + √τ2 * ∑ k, (-O) r k * z k) (O * c i) =
      √A0 * nrm g0 * ip (fun r => -u r) (O * c i) + √τ2 * ip (fun r => ∑ k, O r k * z k) (O * c i) := by
    simp only [ip]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ∑ k, (-O) r k * z k = -∑ k, O r k * z k := by simp
    rw [this, hgu r]; ring
  rw [h4, h1, h3, tX]
  field_simp

/-- Lipschitz dependence on the direction field. -/
lemma logZ_lip {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) {k τ a a' : ℝ} (hk : 0 ≤ k) {c : Fin M → Mat p 1}
    (hc : ∀ i, sqn (c i) = p) : |log (Ztl hp k a τ c) - log (Ztl hp k a' τ c)| ≤ p * (k * |a - a'|) := by
  have key : ∀ a a' : ℝ, log (Ztl hp k a τ c) - log (Ztl hp k a' τ c) ≤ p * (k * |a - a'|) := by
    intro a a'
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
    have h1 : Ztl hp k a τ c ≤ exp (p * (k * |a - a'|)) * Ztl hp k a' τ c := by
      rw [Ztl, Ztl, ← integral_const_mul]
      refine integral_mono (integrable_Ztl hp k a τ c) ((integrable_Ztl hp k a' τ c).const_mul _) fun z => ?_
      show exp _ ≤ exp _ * exp _
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have h2 : ⨆ i, tX hp a τ z (c i) ≤ p * |a - a'| + ⨆ i, tX hp a' τ z (c i) := by
        refine ciSup_le fun i => ?_
        have h3 := le_ciSup (Set.finite_range fun i => tX hp a' τ z (c i)).bddAbove i
        have h4 : (a - a') * √p * c i ⟨0, hp⟩ 0 ≤ p * |a - a'| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc _ ≤ |a - a'| * √p * √p := mul_le_mul_of_nonneg_left (abs_R0_le hp (hc i)) (by positivity)
            _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hp0.le, mul_comm]
        have h5 : tX hp a τ z (c i) = (a - a') * √p * c i ⟨0, hp⟩ 0 + tX hp a' τ z (c i) := by simp only [tX]; ring
        linarith
      calc _ ≤ k * (p * |a - a'| + ⨆ i, tX hp a' τ z (c i)) := mul_le_mul_of_nonneg_left h2 hk
        _ = _ := by ring
    have h2 := Real.log_le_log (Ztl_pos hp k a τ c) h1
    rw [Real.log_mul (exp_pos _).ne' (Ztl_pos hp k a' τ c).ne', Real.log_exp] at h2
    linarith
  have h1 := key a a'; have h2 := key a' a
  rw [abs_sub_comm a' a] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

lemma sqn_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (R : Mat p 1) : sqn (O * R) = sqn R := by
  rw [sqn, frob_eq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul, ← frob_eq_trace, sqn]

/-- With no innovation, the tilt is the minimum over the code in the root field. -/
lemma logZtG_zero {M : ℕ} [Nonempty (Fin M)] (k A : ℝ) (g : Fin p → ℝ) (c : Fin M → Mat p 1) :
    log (ZtG k A 0 g c) = -(k * √A) * ⨅ i, frob (Matrix.of fun r (_ : Fin 1) => g r) (c i) := by
  let f := fun i => frob (Matrix.of fun r (_ : Fin 1) => g r) (c i)
  have he : (⨆ i, -ip (fun r => √A * g r) (c i)) = -(√A * ⨅ i, f i) := by
    have hg : ∀ i, ip (fun r => √A * g r) (c i) = √A * f i := by
      intro i
      simp only [ip, f, frob, Fin.sum_univ_one, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    simp_rw [hg]
    refine le_antisymm (ciSup_le fun i => neg_le_neg (mul_le_mul_of_nonneg_left
      (ciInf_le (Set.finite_range f).bddBelow i) (Real.sqrt_nonneg _))) ?_
    obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := f)
    rw [← hi]
    exact le_ciSup (Set.finite_range (fun i => -(√A * f i))).bddAbove i
  simp only [ZtG, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ, one_smul,
    Real.log_exp, he, f]
  ring

/-- Bound for `log ZtG`. -/
lemma logZtG_bdd {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) {k A0 τ2 : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ2) (g0 : Fin p → ℝ)
    {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) :
    |log (ZtG k A0 τ2 g0 c)| ≤ p * Bd k (√A0 * nrm g0 / √p) √τ2 := by
  rcases hτ.eq_or_lt with hτ|hτ
  · subst τ2
    rw [logZtG_zero, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hk (sqrt_nonneg _))]
    let G : Mat p 1 := Matrix.of fun r _ => g0 r
    obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i => frob G (c i))
    rw [← hi]
    have hn : √(sqn G) = nrm g0 := by simp [sqn,frob,G,nrm,pow_two]
    have h1 := abs_frob_le_sqrt G (c i)
    rw [hn,hc] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have hp0 : 0 < (p:ℝ) := by positivity
    have he : k * √A0 * (nrm g0 * √p) = p * (k * (√A0 * nrm g0 / √p)) := by
      field_simp
      ring_nf
      rw [sq_sqrt hp0.le]
    rw [he]
    exact mul_le_mul_of_nonneg_left (by unfold Bd; exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _))).trans (le_add_of_nonneg_right one_pos.le)) hp0.le
  obtain ⟨O, hO, h⟩ := ZtG_rot (M := M) hp k A0 τ2 g0
  have hO2 : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  have h1 := h fun i => Oᵀ * c i
  simp only [← Matrix.mul_assoc, hO2, Matrix.one_mul] at h1
  rw [h1]
  exact logZ_bdd hp hk le_rfl (by unfold nrm; positivity) (Real.sqrt_pos.2 hτ) fun i => by
    rw [sqn_orth (by rw [transpose_transpose]; exact hO2), hc]

/-- The code average depends on `g⁽⁰⁾` only through its norm, and Lipschitz continuously. -/
lemma ZtG_mean (hp : 0 < p) {γ k A0 τ2 : ℝ} (hk : 0 ≤ k) (hτ : 0 < τ2) (g0 : Fin p → ℝ) :
    |(∫ c, log (ZtG k A0 τ2 g0 c) ∂codeMeas p (Mcode γ p)) / p -
      (∫ c, log (Ztl hp k √A0 √τ2 c) ∂codeMeas p (Mcode γ p)) / p| ≤ k * √A0 * |nrm g0 / √p - 1| := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have := isProbabilityMeasure_shellUnif p
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  have hτ' := Real.sqrt_pos.2 hτ
  obtain ⟨O, hO, h⟩ := ZtG_rot (M := Mcode γ p) hp k A0 τ2 g0
  have hm : Measurable fun c : Fin (Mcode γ p) → Mat p 1 => log (ZtG k A0 τ2 g0 c) :=
    ((measurable_ZtG k A0 τ2).comp (measurable_const.prodMk measurable_id)).log
  have hOm : Measurable fun (c : Fin (Mcode γ p) → Mat p 1) i => O * c i := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((measurable_mat_entry k b).comp (measurable_pi_apply i))
  have h1 : ∫ c, log (ZtG k A0 τ2 g0 c) ∂codeMeas p (Mcode γ p) =
      ∫ c, log (Ztl hp k (√A0 * nrm g0 / √p) √τ2 c) ∂codeMeas p (Mcode γ p) := by
    conv_lhs => rw [← codeMeas_map_orth (M := Mcode γ p) hO]
    rw [integral_map hOm.aemeasurable hm.aestronglyMeasurable]
    simp_rw [h]
  have hi : ∀ a, 0 ≤ a → Integrable (fun c => log (Ztl hp k a √τ2 c)) (codeMeas p (Mcode γ p)) := fun a ha => by
    refine Integrable.of_bound (measurable_Ztl hp k a _).log.aestronglyMeasurable (p * Bd k a √τ2) ?_
    filter_upwards [ae_code_shell hp] with c hc
    exact logZ_bdd hp hk le_rfl ha hτ' hc
  have ha0 : 0 ≤ √A0 * nrm g0 / √p := by unfold nrm; positivity
  rw [h1, ← sub_div, ← integral_sub (hi _ ha0) (hi _ (Real.sqrt_nonneg _)), abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
  have h2 : ∀ᵐ c ∂codeMeas p (Mcode γ p), ‖log (Ztl hp k (√A0 * nrm g0 / √p) √τ2 c) - log (Ztl hp k √A0 √τ2 c)‖ ≤
      p * (k * |√A0 * nrm g0 / √p - √A0|) := by
    filter_upwards [ae_code_shell hp] with c hc
    exact logZ_lip hp hk hc
  have h3 := norm_integral_le_of_norm_le_const h2
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h3
  refine h3.trans (le_of_eq ?_)
  rw [show √A0 * nrm g0 / √p - √A0 = √A0 * (nrm g0 / √p - 1) by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-! ### The inner term -/

lemma sqrt_sum_eq (f : Fin n → ℝ) : √(∑ k, f k ^ 2) = ‖WithLp.toLp 2 f‖ := by
  rw [EuclideanSpace.norm_eq]; simp

lemma measurable_Zin (κ B0 : ℝ) : Measurable (Zin (n := n) κ B0) := by
  have h : Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) => exp (-κ * (√n * √(hsq B0 x.1 x.2))) := by
    unfold hsq; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gaussPi n)).measurable

lemma Zin_pos {κ : ℝ} (B0 : ℝ) (hκ : 0 < κ) (h0 : Fin n → ℝ) : 0 < Zin κ B0 h0 := integral_exp_pos (Zin_integrable hκ h0)

/-- `log Zin` is Lipschitz along the ray. -/
lemma logZin_lip {κ B0 : ℝ} (hκ : 0 < κ) {u : Fin n → ℝ} (hu : ∑ k, u k ^ 2 = 1) (s t : ℝ) :
    |log (Zin κ B0 fun k => s * u k) - log (Zin κ B0 fun k => t * u k)| ≤ κ * (√n * (√B0 * |s - t|)) := by
  have hd : ∀ s t : ℝ, ∀ z : Fin n → ℝ, √(hsq B0 (fun k => t * u k) z) ≤ √(hsq B0 (fun k => s * u k) z) + √B0 * |s - t| := by
    intro s t z
    unfold hsq
    rw [sqrt_sum_eq, sqrt_sum_eq]
    have h1 : WithLp.toLp 2 (fun k => √B0 * (t * u k) + √(1 - B0) * z k) =
        WithLp.toLp 2 (fun k => √B0 * (s * u k) + √(1 - B0) * z k) + (√B0 * (t - s)) • WithLp.toLp 2 u := by
      ext k; simp; ring
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, ← sqrt_sum_eq, hu, Real.sqrt_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
  have key : ∀ s t : ℝ, log (Zin κ B0 fun k => s * u k) - log (Zin κ B0 fun k => t * u k) ≤ κ * (√n * (√B0 * |s - t|)) := by
    intro s t
    have h1 : (Zin κ B0 fun k => s * u k) ≤ exp (κ * (√n * (√B0 * |s - t|))) * Zin κ B0 fun k => t * u k := by
      rw [Zin, Zin, ← integral_const_mul]
      refine integral_mono (Zin_integrable hκ _) ((Zin_integrable hκ _).const_mul _) fun z => ?_
      show exp _ ≤ exp _ * exp _
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hd s t z) (by positivity : 0 ≤ κ * √n)
      linarith
    have h2 := Real.log_le_log (Zin_pos B0 hκ _) h1
    rw [Real.log_mul (exp_pos _).ne' (Zin_pos B0 hκ _).ne', Real.log_exp] at h2
    linarith
  have h1 := key s t; have h2 := key t s
  rw [abs_sub_comm t s] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- `−(1/n) log Zin → κ 𝖩_in` uniformly on the sphere `|h⁽⁰⁾|² = n`. -/
lemma logZin_unif {κ B0 ε : ℝ} (hB : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h0 : Fin n → ℝ, ∑ k, h0 k ^ 2 = n → |log (Zin κ B0 h0) / n + κ * Jin B0 κ| ≤ ε := by
  rcases hB.2.eq_or_lt with rfl | hB1
  · filter_upwards [eventually_gt_atTop 0] with n hn h0 hh
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : Zin κ 1 h0 = exp (-κ * n) := by
      have : ∀ z : Fin n → ℝ, √n * √(hsq 1 h0 z) = n := fun z => by
        simp only [hsq, Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero, hh]
        exact Real.mul_self_sqrt hn0.le
      simp only [Zin, this, integral_const, probReal_univ, one_smul]
    rw [h1, Real.log_exp, Jin, ite_eq_left rfl]
    have : -κ * n / n + κ * 1 = 0 := by field_simp; ring
    rw [this, abs_zero]; exact hε.le
  · -- a near-optimal pair
    have hex : ∃ c w : ℝ, 0 < w ∧ √(c ^ 2 + w) + Rin B0 c w / κ < Jin B0 κ + ε / (2 * κ) := by
      by_contra h; push Not at h
      have := Jin_ge (κ := κ) hB1 h
      have : 0 < ε / (2 * κ) := by positivity
      linarith
    obtain ⟨c, w, hw, hcw⟩ := hex
    filter_upwards [eventually_gt_atTop 0, inner_upper hB.1 hB1 hκ hε, inner_lower (c := c) hB.1 hB1 hκ (half_pos hε) hw]
      with n hn h1 h2 h0 hh
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 := Real.log_le_log (Zin_pos B0 hκ h0) (h1 h0 hh)
    have h2 := Real.log_le_log (exp_pos _) (h2 h0 hh)
    rw [Real.log_exp] at h1 h2
    have h3 : κ * √(c ^ 2 + w) + Rin B0 c w ≤ κ * Jin B0 κ + ε / 2 := by
      have h4 := mul_le_mul_of_nonneg_left hcw.le hκ.le
      have e1 : κ * (√(c ^ 2 + w) + Rin B0 c w / κ) = κ * √(c ^ 2 + w) + Rin B0 c w := by field_simp
      have e2 : κ * (Jin B0 κ + ε / (2 * κ)) = κ * Jin B0 κ + ε / 2 := by field_simp
      linarith
    rw [abs_le]; constructor
    · have : -(κ * Jin B0 κ + ε) ≤ log (Zin κ B0 h0) / n := by
        rw [le_div_iff₀ hn0]
        have := mul_le_mul_of_nonneg_left h3 hn0.le
        linarith
      linarith
    · have : log (Zin κ B0 h0) / n ≤ -(κ * Jin B0 κ - ε) := by rw [div_le_iff₀ hn0]; linarith
      linarith

lemma logZin_dev {κ B0 ε : ℝ} (hB : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h0 : Fin n → ℝ, |log (Zin κ B0 h0) / n + κ * Jin B0 κ| ≤ ε + κ * |nrm h0 / √n - 1| := by
  filter_upwards [eventually_gt_atTop 0, logZin_unif hB hκ hε] with n hn h h0
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  obtain ⟨u, hu, hgu⟩ := exists_unit hn h0
  have h1 := h (fun k => √n * u k) (by simp only [mul_pow]; rw [← Finset.mul_sum, hu, hsn2, mul_one])
  have h2 := logZin_lip (B0 := B0) hκ hu (nrm h0) √n
  rw [show (fun k => nrm h0 * u k) = h0 from funext fun k => (hgu k).symm] at h2
  have h3 : |log (Zin κ B0 h0) / n - log (Zin κ B0 fun k => √n * u k) / n| ≤ κ * |nrm h0 / √n - 1| := by
    rw [← sub_div, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    refine h2.trans ?_
    have h4 : |nrm h0 - √n| = √n * |nrm h0 / √n - 1| := by
      rw [← abs_of_pos hsn, ← abs_mul, abs_of_pos hsn]; congr 1; field_simp
    rw [h4]
    have h5 : √B0 ≤ 1 := Real.sqrt_le_one.2 hB.2
    calc κ * (√n * (√B0 * (√n * |nrm h0 / √n - 1|))) = √B0 * (κ * n * |nrm h0 / √n - 1|) := by
          linear_combination (κ * √B0 * |nrm h0 / √n - 1|) * hsn2
      _ ≤ 1 * (κ * n * |nrm h0 / √n - 1|) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have h6 := abs_add_le (log (Zin κ B0 h0) / n - log (Zin κ B0 fun k => √n * u k) / n)
    (log (Zin κ B0 fun k => √n * u k) / n + κ * Jin B0 κ)
  rw [show log (Zin κ B0 h0) / n - log (Zin κ B0 fun k => √n * u k) / n +
    (log (Zin κ B0 fun k => √n * u k) / n + κ * Jin B0 κ) = log (Zin κ B0 h0) / n + κ * Jin B0 κ by ring] at h6
  linarith

/-! ### The recursion splits, and the limit -/

/-- `max_{L ∈ S} [s₀ + H·L] = s₀ + ψ(H)`: the inner value of the set `S` is `ψ`. -/
def InnerVal (S : Set (Mat n 1)) (ψ : Mat n 1 → ℝ) : Prop :=
  ∀ (H : Mat n 1) (s0 : ℝ), sSup ((fun L : Mat n 1 => s0 + frob H L + 0) '' S) = s0 + ψ H

lemma innerVal_shell (hn : 0 < n) : InnerVal (shell n one1) fun H : Mat n 1 => √(n * sqn H) := by
  intro H s0
  have hne : (shell n one1 (m := n)).Nonempty := shell_one1_nonempty hn
  have hbdd : BddAbove ((fun L : Mat n 1 => trace (Lᵀ * H) + (0 : ℝ)) '' shell n one1) :=
    bddAbove_inner_shell (fun _ h => h) (f := fun _ _ => 0) (R := (0 : Mat n 1)) (C := 0) (fun _ _ => by simp) H
  have h1 : (fun L : Mat n 1 => s0 + frob H L + 0) '' shell n one1 =
      (fun x => s0 + x) '' ((fun L : Mat n 1 => trace (Lᵀ * H) + (0 : ℝ)) '' shell n one1) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun L _ => ?_
    simp only [Function.comp, frob_comm H L, frob_eq_trace, add_zero]
  have h2 := ((OrderIso.addLeft s0).map_csSup' (hne.image _) hbdd).symm
  change sSup ((fun x => s0 + x) '' _) = s0 + sSup _ at h2
  rw [h1, h2]
  exact congrArg _ (PhiR_shell_one1 hn (0 : Mat n 1) H)

lemma leaf_gen {M : ℕ} [Nonempty (Fin M)] {S : Set (Mat n 1)} {ψ : Mat n 1 → ℝ} (hS : InnerVal S ψ) {s κ : ℝ} (hs : 0 ≤ s)
    (c : Fin M → Mat p 1) (G : Mat p 1) (H : Mat n 1) :
    -κ * mmSet S Set.univ (fun (L : Mat n 1) i => s * frob G (c i) + frob H L + 0) =
      κ * s * (⨆ i, -frob G (c i)) - κ * ψ H := by
  have hrange : (supSet S fun (L : Mat n 1) i => s * frob G (c i) + frob H L + 0) '' Set.univ =
      Set.range fun i => s * frob G (c i) + ψ H := by
    rw [Set.image_univ]; exact congrArg _ (funext fun i => hS H _)
  rw [mmSet, hrange]
  change -κ * (⨅ i, (s * frob G (c i) + ψ H)) = _
  have h3 : ⨅ i, (s * frob G (c i) + ψ H) = -(s * ⨆ i, -frob G (c i)) + ψ H := by
    refine le_antisymm ?_ (le_ciInf fun i => ?_)
    · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => -frob G (c i))
      refine (ciInf_le (Set.finite_range _).bddBelow i).trans (le_of_eq ?_)
      rw [← hi]; ring
    · have := mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range fun i => -frob G (c i)).bddAbove i) hs
      linarith
  rw [h3]; ring

/-- `E₁ exp(−κ ψ(√B₀ h⁽⁰⁾ + √(1−B₀) z))`. -/
def ZinG (ψ : Mat n 1 → ℝ) (κ B0 : ℝ) (h0 : Fin n → ℝ) : ℝ :=
  ∫ z, exp (-κ * ψ (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k)) ∂gaussPi n

lemma ZinG_shell (hn : 0 < n) (κ B0 : ℝ) (h0 : Fin n → ℝ) :
    ZinG (fun H : Mat n 1 => √(n * sqn H)) κ B0 h0 = Zin κ B0 h0 := by
  simp only [ZinG, Zin, sqn_eq, Matrix.of_apply, hsq, Real.sqrt_mul (Nat.cast_nonneg n)]

lemma gPath_two (A0 A1 : ℝ) (ξ : HPath n p 1) (r : Fin p) :
    gPath (two A0 A1) ξ r 0 = √A0 * ξ 0 (Sum.inl (r, 0)) + √(A1 - A0) * ξ 1 (Sum.inl (r, 0)) := by
  unfold gPath
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp [prevV, two, Xof]

lemma hPath_two (B0 B1 : ℝ) (ξ : HPath n p 1) (r : Fin n) :
    hPath (two B0 B1) ξ r 0 = √B0 * ξ 0 (Sum.inr (Sum.inl (r, 0))) + √(B1 - B0) * ξ 1 (Sum.inr (Sum.inl (r, 0))) := by
  unfold hPath
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp [prevV, two, Xof]

lemma ZtG_pos {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) (k A0 τ2 : ℝ) (g : Fin p → ℝ) (c : Fin M → Mat p 1) :
    0 < ZtG k A0 τ2 g c := by
  obtain ⟨O, hO, h⟩ := ZtG_rot (M := M) hp k A0 τ2 g
  have h1 := h fun i => Oᵀ * c i
  simp only [← Matrix.mul_assoc, mul_eq_one_comm.1 hO, Matrix.one_mul] at h1
  rw [h1]; exact Ztl_pos hp _ _ _ _

/-- The one-step recursion splits into the tilt term and the inner term. -/
lemma Trec_split_gen {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) {S : Set (Mat n 1)} {ψ : Mat n 1 → ℝ} (hS : InnerVal S ψ)
    (hψ : Measurable ψ) {A0 τ2 B0 κ : ℝ} (hpos : ∀ h0, 0 < ZinG ψ κ B0 h0) (c : Fin M → Mat p 1) (ξ : HPath n p 1) :
    Trec (two 0 κ) (leafV0 S c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1)) 1 ξ =
      -κ⁻¹ * (log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 (ghOf (ξ 0)).1 c) + log (ZinG ψ κ B0 (ghOf (ξ 0)).2)) := by
  have hexp : ∀ ζ : DNoise n p → ℝ,
      exp (-κ * leafV0 S c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (Function.update ξ 1 ζ)) =
      exp (κ * √((n : ℝ) / p) * ⨆ i, -ip (fun r => √A0 * (ghOf (ξ 0)).1 r + √τ2 * (ghOf ζ).1 r) (c i)) *
        exp (-κ * ψ (Matrix.of fun k _ => √B0 * (ghOf (ξ 0)).2 k + √(1 - B0) * (ghOf ζ).2 k)) := fun ζ => by
    have h1 : ∀ R : Mat p 1, frob (gPath (two A0 (A0 + τ2)) (Function.update ξ 1 ζ)) R =
        ip (fun r => √A0 * (ghOf (ξ 0)).1 r + √τ2 * (ghOf ζ).1 r) R := fun R => by
      simp only [frob, ip, Fin.sum_univ_one, gPath_two, Function.update_self, add_sub_cancel_left, ghOf,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have h2 : hPath (two B0 1) (Function.update ξ 1 ζ) =
        Matrix.of fun k _ => √B0 * (ghOf (ξ 0)).2 k + √(1 - B0) * (ghOf ζ).2 k := by
      ext i j; fin_cases j
      simp only [Fin.zero_eta, hPath_two, Function.update_self, ghOf, Matrix.of_apply,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have h3 := leaf_gen (κ := κ) hS (Real.sqrt_nonneg ((n : ℝ) / p)) c (gPath (two A0 (A0 + τ2)) (Function.update ξ 1 ζ))
      (hPath (two B0 1) (Function.update ξ 1 ζ))
    rw [leafV0, h3, h2, ← exp_add]
    simp_rw [h1]
    congr 1; ring
  have hT : Trec (two 0 κ) (leafV0 S c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1)) 1 ξ =
      -κ⁻¹ * log (∫ ζ, exp (-κ * leafV0 S c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1)
        (Function.update ξ 1 ζ)) ∂dGauss n p) := by
    simp only [Trec, Nat.sub_zero, two, one_ne_zero, ↓reduceIte]
    rfl
  rw [hT]
  simp_rw [hexp]
  rw [← Real.log_mul (ZtG_pos hp _ _ _ _ _).ne' (hpos _).ne', ZtG, ZinG, ← integral_prod_mul, ← (mp_ghOf n p).map_eq,
    integral_map (mp_ghOf n p).measurable.aemeasurable]
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.mul ((Measurable.iSup fun i => ?_).const_mul _).exp ?_
  · unfold ip; fun_prop
  · have h1 : Measurable fun x : (Fin p → ℝ) × (Fin n → ℝ) =>
        (Matrix.of fun k _ => √B0 * (ghOf (ξ 0)).2 k + √(1 - B0) * x.2 k : Mat n 1) :=
      measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun _ => by simp only [Matrix.of_apply]; fun_prop
    exact ((hψ.comp h1).const_mul _).exp

lemma avg_dev {m : ℕ} {F : (Fin m → ℝ) → ℝ} {L a b : ℝ} (hF : Measurable F) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : ∀ g, |F g - L| ≤ a + b * |nrm g / √m - 1|)
    (hi : Integrable (fun g : Fin m → ℝ => |nrm g / √m - 1|) (gaussPi m))
    (hv : ∫ g : Fin m → ℝ, |nrm g / √m - 1| ∂gaussPi m ≤ a / (b + 1)) :
    Integrable F (gaussPi m) ∧ |∫ g, F g ∂gaussPi m - L| ≤ 2 * a := by
  have hbd : Integrable (fun g : Fin m → ℝ => a + b * |nrm g / √m - 1|) (gaussPi m) :=
    (integrable_const a).add (hi.const_mul b)
  have h' : ∀ᵐ g ∂gaussPi m, ‖F g - L‖ ≤ a + b * |nrm g / √m - 1| := ae_of_all _ h
  have hFL : Integrable (fun g => F g - L) (gaussPi m) := hbd.mono' (hF.sub_const L).aestronglyMeasurable h'
  have hFi : Integrable F (gaussPi m) := (hFL.add (integrable_const L)).congr (ae_of_all _ fun g => by simp)
  refine ⟨hFi, ?_⟩
  have e : ∫ g, F g ∂gaussPi m - L = ∫ g, (F g - L) ∂gaussPi m := by
    rw [integral_sub hFi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  refine (norm_integral_le_of_norm_le hbd h').trans ?_
  rw [integral_add (integrable_const a) (hi.const_mul b), integral_const, probReal_univ, one_smul, integral_const_mul]
  have h1 : b * ∫ g : Fin m → ℝ, |nrm g / √m - 1| ∂gaussPi m ≤ a := by
    refine (mul_le_mul_of_nonneg_left hv hb).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The averaged tilt term. -/
def I1 (γ k A0 τ2 : ℝ) (p : ℕ) : ℝ := ∫ g, (∫ c, log (ZtG k A0 τ2 g c) ∂codeMeas p (Mcode γ p)) / p ∂gaussPi p

/-- The averaged inner term. -/
def I2 (κ B0 : ℝ) (n : ℕ) : ℝ := ∫ h, log (Zin κ B0 h) / n ∂gaussPi n

lemma I1_lim {α γ A0 τ2 κ ε : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hA0 : 0 ≤ A0) (hτ : 0 < τ2) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ p : ℕ in atTop, ∀ k, 0 ≤ k → |k - κ * √α| ≤ δ → |I1 γ k A0 τ2 p - α * κ * Jt α γ A0 τ2 κ| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := tilt_mean (γ := γ) hα hκ hτ hγ hA0 (half_pos hε)
  have hb : 0 ≤ (κ * √α + δ) * √A0 := by positivity
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, nrm_dev (ε := ε / 2 / ((κ * √α + δ) * √A0 + 1)) (by positivity)]
    with p h1 hp h2 k hk0 hk
  have := isProbabilityMeasure_shellUnif p
  have hF : Measurable fun g => (∫ c, log (ZtG k A0 τ2 g c) ∂codeMeas p (Mcode γ p)) / p :=
    (((measurable_ZtG k A0 τ2).log.stronglyMeasurable.integral_prod_right'
      (ν := codeMeas p (Mcode γ p))).measurable).div_const _
  have h3 := (avg_dev (L := α * κ * Jt α γ A0 τ2 κ) hF hb (half_pos hε).le (fun g => ?_) h2.1 h2.2).2
  · unfold I1; linarith
  · have h4 := ZtG_mean (γ := γ) (k := k) (A0 := A0) hp hk0 hτ g
    have h5 := h1 hp k hk0 hk
    have h6 : k * √A0 * |nrm g / √p - 1| ≤ (κ * √α + δ) * √A0 * |nrm g / √p - 1| := by
      have := (abs_le.1 hk).2
      gcongr; linarith
    have h7 := abs_sub_le ((∫ c, log (ZtG k A0 τ2 g c) ∂codeMeas p (Mcode γ p)) / p)
      ((∫ c, log (Ztl hp k √A0 √τ2 c) ∂codeMeas p (Mcode γ p)) / p) (α * κ * Jt α γ A0 τ2 κ)
    linarith

lemma I2_lim {κ B0 ε : ℝ} (hB : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Integrable (fun h : Fin n → ℝ => log (Zin κ B0 h)) (gaussPi n) ∧
      |I2 κ B0 n + κ * Jin B0 κ| ≤ ε := by
  filter_upwards [logZin_dev hB hκ (half_pos hε), eventually_gt_atTop 0, nrm_dev (ε := ε / 2 / (κ + 1)) (by positivity)]
    with n h hn h2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h3 := avg_dev (F := fun h : Fin n → ℝ => log (Zin κ B0 h) / n) (L := -(κ * Jin B0 κ))
    ((measurable_Zin κ B0).log.div_const _) hκ.le (half_pos hε).le (fun g => by rw [sub_neg_eq_add]; exact h g) h2.1 h2.2
  refine ⟨(h3.1.mul_const (n : ℝ)).congr (ae_of_all _ fun g => by simp only; field_simp), ?_⟩
  have h4 := h3.2
  rw [sub_neg_eq_add] at h4
  unfold I2; linarith

/-- The dominating function of `log ZtG`. -/
def bdG (k A0 τ2 : ℝ) (g : Fin p → ℝ) : ℝ := p * Bd k (√A0 * nrm g / √p) √τ2

lemma integrable_bdG (hp : 0 < p) (k A0 τ2 : ℝ) : Integrable (bdG k A0 τ2) (gaussPi p) := by
  have h1 : Integrable (nrm (m := p)) (gaussPi p) := (pi_norm_mean hp (id : Fin p → Fin p) Function.injective_id).1
  unfold bdG Bd
  exact ((((((h1.const_mul √A0).div_const √p).const_mul k).add (integrable_const _)).add (integrable_const _)).add
    (integrable_const _)).const_mul _

lemma measurable_logZtG {M : ℕ} (k A0 τ2 : ℝ) :
    Measurable fun x : (Fin M → Mat p 1) × (Fin p → ℝ) => log (ZtG k A0 τ2 x.2 x.1) :=
  ((measurable_ZtG k A0 τ2).comp measurable_swap).log

lemma integrable_logZtG {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) {k A0 τ2 : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ2)
    {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) : Integrable (fun g => log (ZtG k A0 τ2 g c)) (gaussPi p) :=
  (integrable_bdG hp k A0 τ2).mono' ((measurable_logZtG k A0 τ2).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun g => logZtG_bdd hp hk hτ g hc)

lemma integrable_logZtG_prod {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) {k A0 τ2 : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ2) :
    Integrable (fun x : (Fin M → Mat p 1) × (Fin p → ℝ) => log (ZtG k A0 τ2 x.2 x.1)) ((codeMeas p M).prod (gaussPi p)) := by
  have := isProbabilityMeasure_shellUnif p
  refine ((integrable_bdG hp k A0 τ2).comp_snd (codeMeas p M)).mono' (measurable_logZtG k A0 τ2).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_code_shell (M := M) hp)] with x hx
  exact logZtG_bdd hp hk hτ x.2 hx

/-- `𝒫^sh_1` for a fixed code on the sphere and an inner set with value `ψ`. -/
lemma Psh_gen {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) {S : Set (Mat n 1)} {ψ : Mat n 1 → ℝ} (hS : InnerVal S ψ)
    (hψ : Measurable ψ) {A0 τ2 B0 κ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ2) (hpos : ∀ h0, 0 < ZinG ψ κ B0 h0)
    (hm2 : Measurable (ZinG ψ κ B0)) (hi2 : Integrable (fun h : Fin n → ℝ => log (ZinG ψ κ B0 h)) (gaussPi n))
    {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) :
    Psh (n := n) (p := p) 1 S c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) =
      -κ⁻¹ * ((∫ g, log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 g c) ∂gaussPi p) + ∫ h, log (ZinG ψ κ B0 h) ∂gaussPi n) +
        n / 2 * (κ * (A0 + τ2 - A0 * B0)) := by
  have hk0 : 0 ≤ κ * √((n : ℝ) / p) := by positivity
  have hi1 := integrable_logZtG (A0 := A0) hp hk0 hτ hc
  have hs : (∑ l ∈ Icc 1 1, two 0 κ l * (two A0 (A0 + τ2) l * two B0 1 l - two A0 (A0 + τ2) (l - 1) * two B0 1 (l - 1))) =
      κ * (A0 + τ2 - A0 * B0) := by simp [two]
  rw [Psh, hs, PshT0]
  congr 1
  simp_rw [Trec_split_gen (B0 := B0) hp hS hψ hpos c]
  rw [integral_const_mul]
  congr 1
  have hsm : Measurable fun x : (Fin p → ℝ) × (Fin n → ℝ) =>
      log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 x.1 c) + log (ZinG ψ κ B0 x.2) :=
    ((measurable_logZtG _ A0 τ2).comp (measurable_const.prodMk measurable_fst)).add (hm2.log.comp measurable_snd)
  have h1 := integral_map (μ := pathGauss n p 1) (mp_ghOf_root n p).measurable.aemeasurable
    hsm.aestronglyMeasurable
  rw [(mp_ghOf_root n p).map_eq] at h1
  rw [← h1, integral_add (hi1.comp_fst _) (hi2.comp_snd _), integral_fun_fst (fun g => log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 g c)),
    integral_fun_snd (fun h => log (ZinG ψ κ B0 h))]
  simp

/-- `𝒫^sh_1/n` in terms of the two averages. -/
lemma PshPure_eq (hn : 0 < n) (hp : 0 < p) {γ A0 τ2 B0 κ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ2)
    (hi2 : Integrable (fun h : Fin n → ℝ => log (Zin κ B0 h)) (gaussPi n)) :
    PshPure γ n p A0 τ2 B0 κ = -κ⁻¹ * (((n : ℝ) / p)⁻¹ * I1 γ (κ * √((n : ℝ) / p)) A0 τ2 p + I2 κ B0 n) +
      κ / 2 * (A0 + τ2 - A0 * B0) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have := isProbabilityMeasure_shellUnif p
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  have hk0 : 0 ≤ κ * √((n : ℝ) / p) := by positivity
  have hprod := integrable_logZtG_prod (M := Mcode γ p) (A0 := A0) hp hk0 hτ
  have hZ : ZinG (fun H : Mat n 1 => √(n * sqn H)) κ B0 = Zin κ B0 := funext fun h0 => ZinG_shell hn κ B0 h0
  have hψ : Measurable fun H : Mat n 1 => √(n * sqn H) := by
    simp only [sqn_eq]
    exact ((Finset.measurable_sum _ fun k _ => (measurable_mat_entry k 0).pow_const 2).const_mul _).sqrt
  have hcode : ∀ᵐ c ∂codeMeas p (Mcode γ p),
      Psh (n := n) (p := p) 1 (shell n one1) c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) =
      -κ⁻¹ * ((∫ g, log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 g c) ∂gaussPi p) + ∫ h, log (Zin κ B0 h) ∂gaussPi n) +
        n / 2 * (κ * (A0 + τ2 - A0 * B0)) := by
    filter_upwards [ae_code_shell hp] with c hc
    have h := Psh_gen (B0 := B0) (A0 := A0) hp (innerVal_shell hn) hψ hκ hτ (by rw [hZ]; exact Zin_pos B0 hκ)
      (by rw [hZ]; exact measurable_Zin κ B0) (by rw [hZ]; exact hi2) hc
    rw [hZ] at h; exact h
  have hA := hprod.integral_prod_left
  simp only at hA
  have hA2 := (hA.add (integrable_const (∫ h, log (Zin κ B0 h) ∂gaussPi n))).const_mul (-κ⁻¹)
  simp only [Pi.add_apply] at hA2
  rw [PshPure, integral_congr_ae hcode, integral_add hA2 (integrable_const _),
    integral_const_mul, integral_add hA (integrable_const _), integral_const, integral_const, probReal_univ, one_smul,
    one_smul, integral_integral_swap (f := fun c g => log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 g c)) hprod]
  have e1 : ∫ g, ∫ c, log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 g c) ∂codeMeas p (Mcode γ p) ∂gaussPi p =
      p * I1 γ (κ * √((n : ℝ) / p)) A0 τ2 p := by
    rw [I1, integral_div, mul_div_assoc', mul_div_cancel_left₀ _ hp0.ne']
  have e2 : ∫ h, log (Zin κ B0 h) ∂gaussPi n = n * I2 κ B0 n := by
    rw [I2, integral_div, mul_div_assoc', mul_div_cancel_left₀ _ hn0.ne']
  rw [e1, e2]
  field_simp

end HierCode

open HierCode in
/-- **`lem:hiercode`** (the shared-`X` functional of the pure code). `lim_n 𝒫^sh_1/n = 𝖯(A₀,τ²,B₀,κ)`. -/
theorem lem_hiercode {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) {A0 τ2 B0 κ : ℝ}
    (hA0 : 0 ≤ A0) (hτ : 0 < τ2) (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) :
    Tendsto (fun j => PshPure γ (n j) (p j) A0 τ2 B0 κ) atTop (𝓝 (Pform α γ A0 τ2 B0 κ)) := by
  have hα0 : 0 < α := by linarith
  have hnt : Tendsto n atTop atTop := by
    have h1 : Tendsto (fun j => (n j : ℝ) / p j * p j) atTop atTop :=
      hs.ratio.pos_mul_atTop hα0 (tendsto_natCast_atTop_atTop.comp hs.tend)
    refine tendsto_natCast_atTop_iff.1 (h1.congr fun j => ?_)
    have : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hs.pos j).2.ne'
    field_simp
  have hkt : Tendsto (fun j => κ * √((n j : ℝ) / p j)) atTop (𝓝 (κ * √α)) :=
    ((Real.continuous_sqrt.tendsto α).comp hs.ratio).const_mul κ
  have hT1 : Tendsto (fun j => I1 γ (κ * √((n j : ℝ) / p j)) A0 τ2 (p j)) atTop (𝓝 (α * κ * Jt α γ A0 τ2 κ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := I1_lim (γ := γ) hα0 hγ hA0 hτ hκ (half_pos hε)
    filter_upwards [hs.tend.eventually h, (Metric.tendsto_nhds.1 hkt) δ hδ] with j h1 h2
    rw [Real.dist_eq] at h2 ⊢
    exact (h1 _ (by positivity) h2.le).trans_lt (by linarith)
  have hT2 : Tendsto (fun j => I2 κ B0 (n j)) atTop (𝓝 (-(κ * Jin B0 κ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnt.eventually (I2_lim hB0 hκ (half_pos hε))] with j h1
    rw [Real.dist_eq, sub_neg_eq_add]
    exact h1.2.trans_lt (by linarith)
  have hlim := ((((hs.ratio.inv₀ hα0.ne').mul hT1).add hT2).const_mul (-κ⁻¹)).add_const (κ / 2 * (A0 + τ2 - A0 * B0))
  have e : -κ⁻¹ * (α⁻¹ * (α * κ * Jt α γ A0 τ2 κ) + -(κ * Jin B0 κ)) + κ / 2 * (A0 + τ2 - A0 * B0) =
      Pform α γ A0 τ2 B0 κ := by
    rw [Pform]; field_simp; ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hnt.eventually (I2_lim hB0 hκ one_pos)] with j h1
  exact (PshPure_eq (hs.pos j).1 (hs.pos j).2 hκ hτ.le h1.1).symm

end GaussianComparison.Limit
