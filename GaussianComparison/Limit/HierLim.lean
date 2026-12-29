/-
Paper III, `thm:hiersupinf`, the limit clause (`thm_hiersupinf_lim`).

**Status: proved** (no `sorry`).

Route: Fubini over the code, then `PureCode.tendsto_integral_code` (dominated convergence in the code along
subsequences on which `p` is strictly increasing), with `prop_allcodes_b` for almost every independent sequence of
codes. The bound `0 ≤ E_X V₁/n ≤ 1` for codes on the shell is `PureCode.slice_v1`.
-/
import GaussianComparison.Limit.AllCodes
import GaussianComparison.Limit.HierSupInf

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

open PureCode in
/-- **`thm:hiersupinf`**, the limit clause: for the pure random code, `lim E V₁/n = √s_q`, which by
`thm_hiersupinf` is `sup_{κ,B₀} inf_{A₀,τ²} 𝖯`. Derived from `prop:allcodes`(b) (`prop_allcodes_b`) by Fubini
and dominated convergence over the code. -/
theorem thm_hiersupinf_lim {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    Tendsto (fun j => (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j) atTop (𝓝 (√(sq α γ))) := by
  set c0 := √(sq α γ)
  have hc0 : 0 ≤ c0 := Real.sqrt_nonneg _
  set F : ∀ j, (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ := fun j c =>
    (∫ ω, v1 γ n p j (ω, c) ∂gam (n j) (p j) 1) / n j - c0
  have hfub : ∀ j, (∫ x, v1 γ n p j x ∂μ γ n p j) / n j =
      (∫ c, F j c ∂codeMeas (p j) (Mcode γ (p j))) + c0 := by
    intro j
    rw [show (∫ x, v1 γ n p j x ∂μ γ n p j) =
        ∫ c, (∫ ω, v1 γ n p j (ω, c) ∂gam (n j) (p j) 1) ∂codeMeas (p j) (Mcode γ (p j)) from
      integral_prod_symm _ (integrable_v1 (γ := γ) j (hs.pos j).1 (hs.pos j).2)]
    simp only [F]
    have hi : Integrable (fun c => (∫ ω, v1 γ n p j (ω, c) ∂gam (n j) (p j) 1))
        (codeMeas (p j) (Mcode γ (p j))) :=
      MeasureTheory.Integrable.integral_prod_right (integrable_v1 (γ := γ) j (hs.pos j).1 (hs.pos j).2)
    rw [integral_sub (hi.div_const _) (integrable_const _), integral_div]
    simp
  have hmeas : ∀ j, Measurable (F j) := fun j =>
    ((StronglyMeasurable.integral_prod_left' (f := fun x : Ω γ n p j => v1 γ n p j x)
      (measurable_v1 j (hs.pos j).1).stronglyMeasurable).measurable.div_const _).sub measurable_const
  have hF0 : Tendsto (fun j => ∫ c, F j c ∂codeMeas (p j) (Mcode γ (p j))) atTop (𝓝 0) := by
    refine tendsto_integral_code (B := 1 + c0) hmeas (fun j => ?_) hs.tend ?_
    · filter_upwards [ae_code_shell' (M := Mcode γ (p j)) (hs.pos j).2] with c hc
      obtain ⟨hm, hi, hle⟩ := slice_v1 j (hs.pos j).1 (hs.pos j).2 hc
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
      have h0 : 0 ≤ (∫ ω, v1 γ n p j (ω, c) ∂gam (n j) (p j) 1) / n j :=
        div_nonneg (integral_nonneg fun ω => v1_nonneg j (hs.pos j).1 _) hn0.le
      have h1 : (∫ ω, v1 γ n p j (ω, c) ∂gam (n j) (p j) 1) / n j ≤ 1 := by
        rw [div_le_one hn0]; exact hle
      simp only [F]
      rw [abs_le]; constructor <;> linarith
    · intro J hJ hJp
      set P := Measure.infinitePi fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))
      have hsJ : Sizes α (n ∘ J) (p ∘ J) :=
        ⟨fun k => hs.pos (J k), hs.tend.comp hJ, hs.ratio.comp hJ⟩
      have hA := prop_allcodes_b (n := n ∘ J) (p := p ∘ J) hα hγ hsJ hJp.injective P
        (fun k ω' => ω' k) (fun k => (measurable_pi_apply k).aemeasurable)
        (fun k => Measure.infinitePi_map_eval _ k)
      have hsh : ∀ᵐ ω' ∂P, ∀ k i, ω' k i ∈ shell (p (J k)) one1 (m := p (J k)) := by
        rw [ae_all_iff]; intro k
        have h1 := ae_code_shell' (M := Mcode γ (p (J k))) (hs.pos (J k)).2
        rw [← Measure.infinitePi_map_eval (fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))) k] at h1
        exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h1
      filter_upwards [hA, hsh] with ω' hω hsh'
      have hL1 := hω.2
      rw [ConvL1] at hL1
      refine squeeze_zero_norm (fun k => ?_) hL1
      have hi := (slice_v1 (J k) (hs.pos _).1 (hs.pos _).2 (hsh' k)).2.1
      have heq : F (J k) (ω' k) = ∫ ω, (v1 γ n p (J k) (ω, ω' k) / n (J k) - c0) ∂gam (n (J k)) (p (J k)) 1 := by
        simp only [F]
        rw [integral_sub (hi.div_const _) (integrable_const _), integral_div]
        simp
      rw [heq, Real.norm_eq_abs]
      exact abs_integral_le_integral_abs
  have := hF0.add_const c0
  simp only [zero_add] at this
  simpa only [hfub] using this


/-! ### `lem:frozen` (b) -/

section Frozen

/-- The slab inequality: `e^{−Lw} 1(y₀ ≤ w) ≤ Σ_{k<K} e^{−L(y₀+kη)} 1(w < y₀+(k+1)η) + e^{−L(y₀+Kη)}`. -/
lemma slab_pt {L η y0 w : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (K : ℕ) :
    exp (-L * w) * (if y0 ≤ w then 1 else 0) ≤
      ∑ k ∈ Finset.range K, exp (-L * (y0 + k * η)) * (if w < y0 + (k + 1) * η then 1 else 0) +
        exp (-L * (y0 + K * η)) := by
  have hnn : 0 ≤ ∑ k ∈ Finset.range K, exp (-L * (y0 + k * η)) * (if w < y0 + (k + 1) * η then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (exp_pos _).le (by split_ifs <;> norm_num)
  by_cases h0 : y0 ≤ w
  · rw [if_pos h0, mul_one]
    by_cases hK : y0 + K * η ≤ w
    · have : exp (-L * w) ≤ exp (-L * (y0 + K * η)) := exp_le_exp.2 (by nlinarith)
      linarith
    · push Not at hK
      set k := ⌊(w - y0) / η⌋₊
      have hq0 : 0 ≤ (w - y0) / η := div_nonneg (by linarith) hη.le
      have hk1 : (k : ℝ) ≤ (w - y0) / η := Nat.floor_le hq0
      have hk2 : (w - y0) / η < k + 1 := Nat.lt_floor_add_one _
      have hk1' : y0 + k * η ≤ w := by rw [le_div_iff₀ hη] at hk1; linarith
      have hk2' : w < y0 + (k + 1) * η := by rw [div_lt_iff₀ hη] at hk2; linarith
      have hkK : k < K := by
        have : (w - y0) / η < K := by rw [div_lt_iff₀ hη]; linarith
        exact_mod_cast lt_of_le_of_lt hk1 this
      have hterm : exp (-L * w) ≤ exp (-L * (y0 + k * η)) * (if w < y0 + (k + 1) * η then 1 else 0) := by
        rw [if_pos hk2', mul_one]; exact exp_le_exp.2 (by nlinarith)
      have := Finset.single_le_sum (f := fun k : ℕ => exp (-L * (y0 + k * η)) *
        (if w < y0 + (k + 1) * η then (1 : ℝ) else 0))
        (fun k _ => mul_nonneg (exp_pos _).le (by split_ifs <;> norm_num)) (Finset.mem_range.2 hkK)
      linarith [exp_pos (-L * (y0 + K * η))]
  · rw [if_neg h0, mul_zero]; linarith [exp_pos (-L * (y0 + K * η))]

/-- The tangent-line bound `log t ≤ log a + t/a − 1`. -/
lemma log_le_tangent {t a : ℝ} (ht : 0 < t) (ha : 0 < a) : log t ≤ log a + t / a - 1 := by
  have := Real.log_le_sub_one_of_pos (div_pos ht ha)
  rw [Real.log_div ht.ne' ha.ne'] at this
  linarith

/-- Jensen for `log` via the tangent line: `E log Y ≤ log E Y` for `Y` bounded between positive constants. -/
lemma integral_log_le {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν] {Y : β → ℝ}
    {lo hi : ℝ} (hlo : 0 < lo) (hY : Measurable Y) (hb : ∀ x, lo ≤ Y x ∧ Y x ≤ hi) :
    ∫ x, log (Y x) ∂ν ≤ log (∫ x, Y x ∂ν) := by
  have hYi : Integrable Y ν := Integrable.of_bound (C := max |lo| |hi|) hY.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hb x).1 (hb x).2)
  set a := ∫ x, Y x ∂ν
  have ha : lo ≤ a := by
    have := integral_mono (integrable_const lo) hYi (fun x => (hb x).1)
    simpa using this
  have ha0 : 0 < a := lt_of_lt_of_le hlo ha
  have hlogi : Integrable (fun x => log (Y x)) ν := by
    refine Integrable.of_bound (C := max |log lo| |log hi|) (Real.measurable_log.comp hY).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 : log lo ≤ log (Y x) := Real.log_le_log hlo (hb x).1
    have h2 : log (Y x) ≤ log hi := Real.log_le_log (lt_of_lt_of_le hlo (hb x).1) (hb x).2
    exact abs_le_max_abs_abs h1 h2
  have hpt : ∀ x, log (Y x) ≤ log a + Y x / a - 1 := fun x =>
    log_le_tangent (lt_of_lt_of_le hlo (hb x).1) ha0
  have hint : Integrable (fun x => log a + Y x / a - 1) ν :=
    ((integrable_const _).add (hYi.div_const _)).sub (integrable_const _)
  refine (integral_mono hlogi hint hpt).trans (le_of_eq ?_)
  have e : (fun x => log a + Y x / a - 1) = fun x => Y x / a + (log a - 1) := by funext x; ring
  rw [e, integral_add (hYi.div_const _) (integrable_const _), integral_div]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [show (∫ x, Y x ∂ν) = a from rfl, div_self ha0.ne']; ring


variable {n p : ℕ}

/-- The inner value of one codeword, `v(R) = max_{|L|² = n} ⟨L, XR⟩ = √(n |XR|²)`. -/
def vR (n p : ℕ) (ω : Noise n p 1 → ℝ) (R : Mat p 1) : ℝ := √((n : ℝ) * sqn (Xc ω * R))

lemma continuous_vR (ω : Noise n p 1 → ℝ) : Continuous (vR n p ω) :=
  (continuous_const.mul (continuous_sqn_Xc_mul.comp (continuous_const.prodMk continuous_id))).sqrt

lemma continuous_vR_joint : Continuous (fun z : (Noise n p 1 → ℝ) × Mat p 1 => vR n p z.1 z.2) :=
  (continuous_const.mul continuous_sqn_Xc_mul).sqrt

/-- The restricted partition function `S₊ = Σ_i e^{−λ v_i} 1(y ≤ v_i)`. -/
def Splus {M : ℕ} (lam y : ℝ) (ω : Noise n p 1 → ℝ) (c : Fin M → Mat p 1) : ℝ :=
  ∑ i, exp (-lam * vR n p ω (c i)) * (if y ≤ vR n p ω (c i) then 1 else 0)

/-- One codeword's contribution. -/
def gR (lam y : ℝ) (ω : Noise n p 1 → ℝ) (R : Mat p 1) : ℝ :=
  exp (-lam * vR n p ω R) * (if y ≤ vR n p ω R then 1 else 0)

lemma gR_nonneg (lam y : ℝ) (ω : Noise n p 1 → ℝ) (R : Mat p 1) : 0 ≤ gR lam y ω R :=
  mul_nonneg (exp_pos _).le (by split_ifs <;> norm_num)

lemma gR_le_one {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) (ω : Noise n p 1 → ℝ) (R : Mat p 1) : gR lam y ω R ≤ 1 := by
  unfold gR
  have h1 : exp (-lam * vR n p ω R) ≤ 1 :=
    exp_le_one_iff.2 (by have := Real.sqrt_nonneg ((n : ℝ) * sqn (Xc ω * R)); unfold vR; nlinarith)
  split_ifs
  · rw [mul_one]; exact h1
  · simp

lemma measurable_gR (lam y : ℝ) :
    Measurable (fun z : (Noise n p 1 → ℝ) × Mat p 1 => gR lam y z.1 z.2) := by
  unfold gR
  refine (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_vR_joint.measurable)).mul ?_
  exact Measurable.ite (measurableSet_le measurable_const continuous_vR_joint.measurable) measurable_const
    measurable_const

lemma measurable_gR_left (lam y : ℝ) (ω : Noise n p 1 → ℝ) : Measurable (gR (n := n) (p := p) lam y ω) := by
  unfold gR
  refine (Real.continuous_exp.measurable.comp (measurable_const.mul (continuous_vR ω).measurable)).mul ?_
  exact Measurable.ite (measurableSet_le measurable_const (continuous_vR ω).measurable) measurable_const
    measurable_const

lemma integrable_gR_left {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) (ω : Noise n p 1 → ℝ) (ν : Measure (Mat p 1))
    [IsProbabilityMeasure ν] : Integrable (gR (n := n) (p := p) lam y ω) ν :=
  Integrable.of_bound (C := 1) (measurable_gR_left lam y ω).aestronglyMeasurable (ae_of_all _ fun R => by
    rw [Real.norm_eq_abs, abs_of_nonneg (gR_nonneg _ _ _ _)]; exact gR_le_one hlam _ _ _)

/-- Averaging `S₊` over a uniform random code: `E_code S₊ = M E_R g(R)`. -/
lemma integral_Splus {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) (ω : Noise n p 1 → ℝ) :
    ∫ c, Splus lam y ω c ∂codeMeas p M = M * ∫ R, gR lam y ω R ∂shellUnif p := by
  have := isProbabilityMeasure_shellUnif p
  have hcode : IsProbabilityMeasure (codeMeas p M) := by unfold codeMeas; infer_instance
  have hterm : ∀ i : Fin M, ∫ c, gR lam y ω (c i) ∂codeMeas p M = ∫ R, gR lam y ω R ∂shellUnif p := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) (codeMeas p M) (shellUnif p) := by
      unfold codeMeas; exact measurePreserving_eval _ i
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_gR_left lam y ω).aestronglyMeasurable]
  unfold Splus
  rw [integral_finsetSum _ fun i _ => ?_]
  · simp_rw [show ∀ c : Fin M → Mat p 1, ∀ i, exp (-lam * vR n p ω (c i)) * (if y ≤ vR n p ω (c i) then (1 : ℝ) else 0)
        = gR lam y ω (c i) from fun _ _ => rfl, hterm]
    simp
  · exact (integrable_gR_left hlam y ω _).comp_measurable (measurable_pi_apply i) |>.congr (ae_of_all _ fun _ => rfl)


/-- The slab bound for one codeword. -/
lemma shell_slab {lam h : ℝ} (hlam : 0 ≤ lam) (hh : 0 < h) (y : ℝ) (K : ℕ) (ω : Noise n p 1 → ℝ) :
    ∫ R, gR lam y ω R ∂shellUnif p ≤
      ∑ k ∈ Finset.range K, exp (-lam * (y + k * h)) * (shellUnif p).real {R | vR n p ω R < y + (k + 1) * h} +
        exp (-lam * (y + K * h)) := by
  have := isProbabilityMeasure_shellUnif p
  have hind : ∀ k : ℕ, Integrable (fun R => exp (-lam * (y + k * h)) *
      (if vR n p ω R < y + (k + 1) * h then (1 : ℝ) else 0)) (shellUnif p) := fun k =>
    (Integrable.of_bound (C := 1) (Measurable.ite (measurableSet_lt (continuous_vR ω).measurable measurable_const)
      measurable_const measurable_const).aestronglyMeasurable (ae_of_all _ fun R => by
        split_ifs <;> simp)).const_mul _
  have hpt := fun R => slab_pt (L := lam) (η := h) (y0 := y) (w := vR n p ω R) hlam hh K
  have hrhs : Integrable (fun R => ∑ k ∈ Finset.range K, exp (-lam * (y + k * h)) *
      (if vR n p ω R < y + (k + 1) * h then (1 : ℝ) else 0) + exp (-lam * (y + K * h))) (shellUnif p) :=
    (integrable_finsetSum _ fun k _ => hind k).add (integrable_const _)
  refine (integral_mono (integrable_gR_left hlam y ω _) hrhs hpt).trans (le_of_eq ?_)
  rw [integral_add (integrable_finsetSum _ fun k _ => hind k) (integrable_const _),
    integral_finsetSum _ fun k _ => hind k]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  congr 1
  have hm : MeasurableSet {R | vR n p ω R < y + (k + 1) * h} :=
    measurableSet_lt (continuous_vR ω).measurable measurable_const
  rw [← integral_indicator_one hm]
  rfl

/-- The radial event of one codeword in terms of `uᵀW'u`. -/
lemma shell_v_lt {α z : ℝ} (hα : 0 < α) (hn : 0 < n) (hp : 0 < p) (hz : 0 < z) (ω : Noise n p 1 → ℝ) :
    (shellUnif p).real {R | vR n p ω R < z} ≤
      (unitUnif p).real {u | quadF (Wprime α (Xc ω)) u ∈ Iic ((z / √((n : ℝ) * α * p)) ^ 2)} := by
  have := isProbabilityMeasure_shellUnif p
  have hm : MeasurableSet {u : Mat p 1 | quadF (Wprime α (Xc ω)) u ∈ Iic ((z / √((n : ℝ) * α * p)) ^ 2)} :=
    (continuous_quadF _).measurable measurableSet_Iic
  rw [unitUnif, measureReal_def, measureReal_def, Measure.map_apply (measurable_smul_mat _) hm]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun R hR => ?_)
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic, vR] at hR ⊢
  rw [Real.sqrt_lt' hz, sqn_mul_eq_quadF hα.ne' hp] at hR
  have hm0 : 0 < (n : ℝ) * α * p := by positivity
  rw [div_pow, Real.sq_sqrt hm0.le, le_div_iff₀ hm0]
  nlinarith


/-- The first-moment bound on the good event: `M E_R g(R) ≤ 2(K+1) e^{−λm x_q + λmη + pε}`, with `m = √(nαp)`. -/
lemma frozen_avg_bound {α γ κ xq lam η ε : ℝ} {K M : ℕ} (ω : Noise n p 1 → ℝ) (hα : 0 < α) (hn : 0 < n)
    (hp : 0 < p) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ) (hxq : 0 < xq) (hxq1 : xq ≤ 1) (hη : 0 < η) (hε : 0 ≤ ε)
    (hM : (M : ℝ) ≤ 2 * exp (γ * p)) (hlm : p * α * κ ≤ lam * √((n : ℝ) * α * p))
    (hγ1 : γ ≤ α * κ * (1 - xq)) (hK : 1 ≤ xq - η + K * η)
    (hG : ∀ k < K, xq + k * η < 1 →
      (unitUnif p).real {u | quadF (Wprime α (Xc ω)) u ∈ Iic ((xq + k * η) ^ 2)} ≤
        exp (-(p : ℝ) * (γ - α * κ * (k * η) - ε))) :
    M * ∫ R, gR lam (√((n : ℝ) * α * p) * (xq - η)) ω R ∂shellUnif p ≤
      2 * (K + 1) * exp (-lam * √((n : ℝ) * α * p) * xq + lam * √((n : ℝ) * α * p) * η + p * ε) := by
  set m := √((n : ℝ) * α * p) with hmdef
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set E := -lam * m * xq + lam * m * η + p * ε
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hsl := shell_slab (n := n) (p := p) hlam (mul_pos hm0 hη) (m * (xq - η)) K ω
  -- each slab term
  have hterm : ∀ k ∈ Finset.range K, (M : ℝ) * (exp (-lam * (m * (xq - η) + k * (m * η))) *
      (shellUnif p).real {R | vR n p ω R < m * (xq - η) + (k + 1) * (m * η)}) ≤ 2 * exp E := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hz : 0 < m * (xq - η) + (k + 1) * (m * η) := by
      have : m * (xq - η) + (k + 1) * (m * η) = m * (xq + k * η) := by ring
      rw [this]; exact mul_pos hm0 (by positivity)
    have hP := shell_v_lt (α := α) hα hn hp hz ω
    have hzm : (m * (xq - η) + (k + 1) * (m * η)) / m = xq + k * η := by field_simp; ring
    rw [← hmdef, hzm] at hP
    have hPk : (shellUnif p).real {R | vR n p ω R < m * (xq - η) + (k + 1) * (m * η)} ≤
        exp (-(p : ℝ) * (γ - α * κ * (k * η) - ε)) := by
      refine hP.trans ?_
      by_cases h1 : xq + k * η < 1
      · exact hG k hk' h1
      · push Not at h1
        have := isProbabilityMeasure_unitUnif p
        refine measureReal_le_one.trans ?_
        rw [← exp_zero]; refine exp_le_exp.2 ?_
        have : γ ≤ α * κ * (k * η) := by
          refine hγ1.trans ?_
          have := mul_le_mul_of_nonneg_left (show 1 - xq ≤ k * η by linarith) (mul_nonneg hα.le hκ)
          linarith
        nlinarith
    have hP0 : 0 ≤ (shellUnif p).real {R | vR n p ω R < m * (xq - η) + (k + 1) * (m * η)} := measureReal_nonneg
    calc (M : ℝ) * (exp (-lam * (m * (xq - η) + k * (m * η))) *
          (shellUnif p).real {R | vR n p ω R < m * (xq - η) + (k + 1) * (m * η)})
        ≤ (2 * exp (γ * p)) * (exp (-lam * (m * (xq - η) + k * (m * η))) *
          exp (-(p : ℝ) * (γ - α * κ * (k * η) - ε))) := by gcongr
      _ = 2 * exp (γ * p + -lam * (m * (xq - η) + k * (m * η)) + -(p : ℝ) * (γ - α * κ * (k * η) - ε)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * exp E := by
          gcongr
          simp only [E]
          have hk0 : (0 : ℝ) ≤ k * η := by positivity
          have := mul_le_mul_of_nonneg_right hlm hk0
          nlinarith
  have hlast : (M : ℝ) * exp (-lam * (m * (xq - η) + K * (m * η))) ≤ 2 * exp E := by
    calc (M : ℝ) * exp (-lam * (m * (xq - η) + K * (m * η))) ≤
          (2 * exp (γ * p)) * exp (-lam * (m * (xq - η) + K * (m * η))) := by gcongr
      _ = 2 * exp (γ * p + -lam * (m * (xq - η) + K * (m * η))) := by rw [Real.exp_add]; ring
      _ ≤ 2 * exp E := by
          gcongr
          simp only [E]
          have h1 : γ * p ≤ p * α * κ * (1 - xq) := by
            have := mul_le_mul_of_nonneg_left hγ1 hp0.le; linarith
          have h2 : 0 ≤ 1 - xq ∨ 1 - xq < 0 := le_or_gt 0 _
          have h3 : p * α * κ * (1 - xq) ≤ lam * m * (xq - η + K * η - xq) := by
            have hpk : 0 ≤ p * α * κ := by positivity
            have h4 : 1 - xq ≤ xq - η + K * η - xq := by linarith
            calc p * α * κ * (1 - xq) ≤ p * α * κ * (xq - η + K * η - xq) := by
                  rcases h2 with h2 | h2
                  · exact mul_le_mul_of_nonneg_left h4 hpk
                  · exact mul_le_mul_of_nonneg_left h4 hpk
              _ ≤ lam * m * (xq - η + K * η - xq) := by
                  refine mul_le_mul_of_nonneg_right hlm ?_
                  linarith
          have h5 : 0 ≤ lam * m * η + p * ε := by positivity
          nlinarith
  calc (M : ℝ) * ∫ R, gR lam (m * (xq - η)) ω R ∂shellUnif p
      ≤ M * (∑ k ∈ Finset.range K, exp (-lam * (m * (xq - η) + k * (m * η))) *
          (shellUnif p).real {R | vR n p ω R < m * (xq - η) + (k + 1) * (m * η)} +
          exp (-lam * (m * (xq - η) + K * (m * η)))) := mul_le_mul_of_nonneg_left hsl hM0
    _ = ∑ k ∈ Finset.range K, (M : ℝ) * (exp (-lam * (m * (xq - η) + k * (m * η))) *
          (shellUnif p).real {R | vR n p ω R < m * (xq - η) + (k + 1) * (m * η)}) +
          M * exp (-lam * (m * (xq - η) + K * (m * η))) := by rw [mul_add, Finset.mul_sum]
    _ ≤ ∑ _k ∈ Finset.range K, 2 * exp E + 2 * exp E := add_le_add (Finset.sum_le_sum hterm) hlast
    _ = 2 * (K + 1) * exp E := by simp; ring


/-- The soft minimum of a code, in terms of `vR`. -/
def Fsoft {M : ℕ} (lam : ℝ) (x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1)) : ℝ :=
  -(1 / lam) * log (∑ i, exp (-lam * vR n p x.1 (x.2 i)))

/-- The minimum of a code, in terms of `vR`. -/
def vmin {M : ℕ} (x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1)) : ℝ := ⨅ i, vR n p x.1 (x.2 i)

lemma vR_nonneg (ω : Noise n p 1 → ℝ) (R : Mat p 1) : 0 ≤ vR n p ω R := Real.sqrt_nonneg _

lemma vmin_le {M : ℕ} (x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1)) (i : Fin M) : vmin x ≤ vR n p x.1 (x.2 i) :=
  ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact vR_nonneg _ _⟩ i

lemma Splus_nonneg {M : ℕ} (lam y : ℝ) (ω : Noise n p 1 → ℝ) (c : Fin M → Mat p 1) : 0 ≤ Splus lam y ω c :=
  Finset.sum_nonneg fun i _ => gR_nonneg lam y ω (c i)

lemma Splus_le {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) (ω : Noise n p 1 → ℝ) (c : Fin M → Mat p 1) :
    Splus lam y ω c ≤ M := by
  calc Splus lam y ω c ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => gR_le_one hlam y ω (c i)
    _ = M := by simp

/-- The pointwise comparison: `F ≥ −λ⁻¹ log(S₊ + b) − (−λ⁻¹ log b + λ⁻¹ log M) 1(v_min < T)`. -/
lemma Fsoft_ge {M : ℕ} (hM : 0 < M) {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b) (hb1 : b ≤ 1) (T : ℝ)
    (x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1)) :
    -(1 / lam) * log (Splus lam T x.1 x.2 + b) -
        (-(1 / lam) * log b + (1 / lam) * log M) * (if vmin x < T then 1 else 0) ≤ Fsoft lam x := by
  have hi0 : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set Z := ∑ i, exp (-lam * vR n p x.1 (x.2 i))
  have hZ0 : 0 < Z := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  have hS0 := Splus_nonneg lam T x.1 x.2
  have hl : 0 < 1 / lam := by positivity
  unfold Fsoft
  by_cases hv : vmin x < T
  · rw [if_pos hv, mul_one]
    have hZM : Z ≤ M := by
      calc Z ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            exp_le_one_iff.2 (by have := vR_nonneg x.1 (x.2 i); nlinarith)
        _ = M := by simp
    have h1 : log Z ≤ log M := Real.log_le_log hZ0 hZM
    have h2 : log b ≤ log (Splus lam T x.1 x.2 + b) := Real.log_le_log hb (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 hl.le
    have h4 := mul_le_mul_of_nonneg_left h2 hl.le
    linarith
  · rw [if_neg hv, mul_zero, sub_zero]
    push Not at hv
    have hSZ : Splus lam T x.1 x.2 = Z := by
      unfold Splus
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos (hv.trans (vmin_le x i)), mul_one]
    rw [hSZ]
    have : log Z ≤ log (Z + b) := Real.log_le_log hZ0 (by linarith)
    have := mul_le_mul_of_nonneg_left this hl.le
    linarith


lemma measurable_Xc_i {M : ℕ} (i : Fin M) :
    Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => Xc x.1 * x.2 i) := by
  refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
  simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
  refine Finset.measurable_sum _ fun q _ => ?_
  have h1 : Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => x.1 (Sum.inl (r, q))) :=
    (measurable_pi_apply _).comp measurable_fst
  have h2 : Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => x.2 i q a) :=
    (measurable_pi_apply a).comp ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_snd))
  exact (measurable_const.mul h1).mul h2

lemma measurable_vR_i {M : ℕ} (i : Fin M) :
    Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => vR n p x.1 (x.2 i)) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.mul (continuous_sqn.measurable.comp (measurable_Xc_i i)))

lemma measurable_Splus {M : ℕ} (lam y : ℝ) :
    Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => Splus lam y x.1 x.2) := by
  unfold Splus
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_vR_i i))).mul ?_
  exact Measurable.ite (measurableSet_le measurable_const (measurable_vR_i i)) measurable_const measurable_const

lemma measurable_Fsoft {M : ℕ} (lam : ℝ) :
    Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => Fsoft lam x) := by
  unfold Fsoft
  refine measurable_const.mul (Real.measurable_log.comp (Finset.measurable_sum _ fun i _ => ?_))
  exact Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_vR_i i))

lemma measurable_vmin {M : ℕ} :
    Measurable (fun x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1) => vmin x) :=
  Measurable.iInf fun i => measurable_vR_i i

lemma Fsoft_le {M : ℕ} {lam : ℝ} (hlam : 0 < lam) (x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1)) (i : Fin M) :
    Fsoft lam x ≤ vR n p x.1 (x.2 i) := by
  unfold Fsoft
  have h1 : exp (-lam * vR n p x.1 (x.2 i)) ≤ ∑ i, exp (-lam * vR n p x.1 (x.2 i)) :=
    Finset.single_le_sum (f := fun i => exp (-lam * vR n p x.1 (x.2 i))) (fun i _ => (exp_pos _).le)
      (Finset.mem_univ i)
  have h2 := Real.log_le_log (exp_pos _) h1
  rw [Real.log_exp] at h2
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / lam by positivity)
  have e : 1 / lam * (-lam * vR n p x.1 (x.2 i)) = -vR n p x.1 (x.2 i) := by field_simp
  linarith


open PureCode in
/-- The averaged bound at fixed size: `E F ≥ A P(G) + B P(Gᶜ) − C P(v_min < T)`. -/
lemma Fsoft_mean_ge {γ : ℝ} {n p : ℕ → ℕ} (j : ℕ) (hn : 0 < n j) (hp : 0 < p j) {lam b T A B : ℝ}
    (hlam : 0 < lam) (hb : 0 < b) (hb1 : b ≤ 1) {G : Set (Noise (n j) (p j) 1 → ℝ)} (hGm : MeasurableSet G)
    (hA : ∀ ω ∈ G, A ≤ -(1 / lam) * log (Mcode γ (p j) * ∫ R, gR lam T ω R ∂shellUnif (p j) + b))
    (hB : B ≤ -(1 / lam) * log (Mcode γ (p j) + b)) :
    A * (gam (n j) (p j) 1).real G + B * (1 - (gam (n j) (p j) 1).real G) -
        (-(1 / lam) * log b + (1 / lam) * log (Mcode γ (p j))) * (μ γ n p j).real {x | vmin x < T} ≤
      ∫ x, Fsoft lam x ∂μ γ n p j := by
  set M := Mcode γ (p j)
  have hM := Mcode_pos γ (p j)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have := isProbabilityMeasure_shellUnif (p j)
  have hcode : IsProbabilityMeasure (codeMeas (p j) M) := by unfold codeMeas; infer_instance
  set C := -(1 / lam) * log b + (1 / lam) * log M
  set Y : Ω γ n p j → ℝ := fun x => -(1 / lam) * log (Splus lam T x.1 x.2 + b)
  have hYm : Measurable Y := measurable_const.mul (Real.measurable_log.comp ((measurable_Splus lam T).add_const b))
  have hl : 0 < 1 / lam := by positivity
  have hYb : ∀ x, -(1 / lam) * log (M + b) ≤ Y x ∧ Y x ≤ -(1 / lam) * log b := fun x => by
    have h0 := Splus_nonneg lam T x.1 x.2
    have h1 := Splus_le hlam.le T x.1 x.2
    have e1 := Real.log_le_log (by linarith) (show Splus lam T x.1 x.2 + b ≤ M + b by linarith)
    have e2 := Real.log_le_log hb (show b ≤ Splus lam T x.1 x.2 + b by linarith)
    constructor
    · have := mul_le_mul_of_nonneg_left e1 hl.le; simp only [Y]; linarith
    · have := mul_le_mul_of_nonneg_left e2 hl.le; simp only [Y]; linarith
  have hYi : Integrable Y (μ γ n p j) :=
    Integrable.of_bound (C := max |-(1 / lam) * log (M + b)| |-(1 / lam) * log b|) hYm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hYb x).1 (hYb x).2)
  set I : Ω γ n p j → ℝ := fun x => if vmin x < T then 1 else 0
  have hIm : Measurable I := Measurable.ite (measurableSet_lt measurable_vmin measurable_const) measurable_const
    measurable_const
  have hIi : Integrable I (μ γ n p j) := Integrable.of_bound (C := 1) hIm.aestronglyMeasurable
    (ae_of_all _ fun x => by simp only [I]; split_ifs <;> simp)
  -- integrability of `F`
  have i0 : Fin M := ⟨0, hM⟩
  have hFi : Integrable (fun x => Fsoft lam x) (μ γ n p j) := by
    have hup : Integrable (fun x : Ω γ n p j => ((n j : ℝ) + sqn (Xc x.1 * x.2 i0)) / 2) (μ γ n p j) :=
      ((integrable_const _).add (integrable_sqn_code j hp i0)).div_const 2
    refine Integrable.mono' (hup.add ((hYi.sub (hIi.const_mul C)).abs)) (measurable_Fsoft lam).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hlo := Fsoft_ge hM hlam hb hb1 T x
    have hhi := Fsoft_le hlam x i0
    have hv : vR (n j) (p j) x.1 (x.2 i0) ≤ ((n j : ℝ) + sqn (Xc x.1 * x.2 i0)) / 2 := by
      have h0 : 0 ≤ sqn (Xc x.1 * x.2 i0) := frob_self_nonneg _
      unfold vR
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg ((n j : ℝ) - sqn (Xc x.1 * x.2 i0))]
    rw [Real.norm_eq_abs, abs_le]
    have hab := le_abs_self (Y x - C * I x)
    have hab2 := neg_abs_le (Y x - C * I x)
    have hnn : 0 ≤ ((n j : ℝ) + sqn (Xc x.1 * x.2 i0)) / 2 :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _) (frob_self_nonneg _)) two_pos.le
    simp only [Pi.add_apply, Pi.sub_apply] at *
    constructor <;> nlinarith [abs_nonneg (Y x - C * I x)]
  -- `E F ≥ E Y − C P(v_min < T)`
  have h1 : ∫ x, Y x ∂μ γ n p j - C * (μ γ n p j).real {x | vmin x < T} ≤ ∫ x, Fsoft lam x ∂μ γ n p j := by
    have hIint : ∫ x, I x ∂μ γ n p j = (μ γ n p j).real {x | vmin x < T} := by
      rw [← integral_indicator_one (measurableSet_lt measurable_vmin measurable_const)]
      rfl
    rw [← hIint, ← integral_const_mul, ← integral_sub hYi (hIi.const_mul C)]
    exact integral_mono (hYi.sub (hIi.const_mul C)) hFi fun x => Fsoft_ge hM hlam hb hb1 T x
  -- `E Y ≥ A P(G) + B P(Gᶜ)`
  have h2 : A * (gam (n j) (p j) 1).real G + B * (1 - (gam (n j) (p j) 1).real G) ≤ ∫ x, Y x ∂μ γ n p j := by
    rw [μ, integral_prod _ hYi]
    set ψ : (Noise (n j) (p j) 1 → ℝ) → ℝ := fun ω => B + G.indicator (fun _ => A - B) ω
    have hψi : Integrable ψ (gam (n j) (p j) 1) := (integrable_const _).add ((integrable_const _).indicator hGm)
    have hψ : ∫ ω, ψ ω ∂gam (n j) (p j) 1 = A * (gam (n j) (p j) 1).real G + B * (1 - (gam (n j) (p j) 1).real G) := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hGm), integral_indicator_const _ hGm]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [← hψ]
    refine integral_mono hψi hYi.integral_prod_left fun ω => ?_
    -- the inner integral
    have hinner : -(1 / lam) * log (M * ∫ R, gR lam T ω R ∂shellUnif (p j) + b) ≤
        ∫ c, Y (ω, c) ∂codeMeas (p j) M := by
      have hSm : Measurable (fun c : Fin M → Mat (p j) 1 => Splus lam T ω c + b) :=
        ((measurable_Splus (n := n j) (p := p j) (M := M) lam T).comp measurable_prodMk_left).add_const b
      have hjen := integral_log_le (ν := codeMeas (p j) M) hb hSm
        (hi := M + b) fun c => ⟨by linarith [Splus_nonneg lam T ω c], by linarith [Splus_le hlam.le T ω c]⟩
      have hSi : Integrable (fun c : Fin M → Mat (p j) 1 => Splus lam T ω c) (codeMeas (p j) M) :=
        Integrable.of_bound (C := M) (measurable_Splus (n := n j) (p := p j) (M := M) lam T |>.comp
          measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun c => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Splus_nonneg _ _ _ _)]; exact Splus_le hlam.le T ω c)
      rw [integral_add hSi (integrable_const _), integral_Splus hlam.le] at hjen
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hjen
      have hY : ∫ c, Y (ω, c) ∂codeMeas (p j) M = -(1 / lam) * ∫ c, log (Splus lam T ω c + b) ∂codeMeas (p j) M := by
        simp only [Y]; rw [integral_const_mul]
      rw [hY]
      have := mul_le_mul_of_nonneg_left hjen hl.le
      linarith
    by_cases hω : ω ∈ G
    · simp only [ψ, Set.indicator_of_mem hω]
      linarith [(hA ω hω).trans hinner]
    · simp only [ψ, Set.indicator_of_notMem hω, add_zero]
      refine hB.trans (le_trans ?_ hinner)
      have hg1 : ∫ R, gR lam T ω R ∂shellUnif (p j) ≤ 1 := by
        have := integral_mono (μ := shellUnif (p j)) (integrable_gR_left hlam.le T ω _)
          (integrable_const (1 : ℝ)) fun R => gR_le_one hlam.le T ω R
        simpa using this
      have hg0 : 0 ≤ ∫ R, gR lam T ω R ∂shellUnif (p j) := integral_nonneg fun R => gR_nonneg _ _ _ _
      have hle : (M : ℝ) * ∫ R, gR lam T ω R ∂shellUnif (p j) + b ≤ M + b := by nlinarith
      have := Real.log_le_log (by positivity) hle
      have := mul_le_mul_of_nonneg_left this hl.le
      linarith
  linarith


lemma V1_singleton (hn : 0 < n) (ω : Noise n p 1 → ℝ) (R : Mat p 1) :
    V1 (shell n one1) {R} 0 ω = vR n p ω R := by
  have e : ({R} : Set (Mat p 1)) = range (fun _ : Fin 1 => R) := by ext; simp [eq_comm]
  rw [e, V1_eq_sInf_range]
  have : (range fun _ : Fin 1 => PhiR (shell n one1) (0 : Mat n 1 → Mat p 1 → ℝ) R (Xc ω * R)) =
      {PhiR (shell n one1) (0 : Mat n 1 → Mat p 1 → ℝ) R (Xc ω * R)} := by ext; simp [eq_comm]
  rw [this, csInf_singleton]
  exact PhiR_shell_one1 hn R _

lemma softMin_eq {γ : ℝ} {n p : ℕ → ℕ} (lam : ℝ) (j : ℕ) (hn : 0 < n j) (x : PureCode.Ω γ n p j) :
    PureCode.softMin γ n p lam j x = Fsoft lam x := by
  unfold PureCode.softMin Fsoft
  simp_rw [V1_singleton hn]

lemma v1_eq_vmin {γ : ℝ} {n p : ℕ → ℕ} (j : ℕ) (hn : 0 < n j) (x : PureCode.Ω γ n p j) :
    PureCode.v1 γ n p j x = vmin x := PureCode.v1_eq j hn x


open PureCode in
/-- `prop:allcodes`(a) averaged over the pure random code: `P(V₁ ≤ (√s_q − η)n) → 0`. -/
lemma pure_lower_tail {α γ η : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hη : 0 < η) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ProbTo0 (μ γ n p) fun j => {x | v1 γ n p j x ≤ (√(sq α γ) - η) * n j} := by
  have hE : ∀ j, MeasurableSet {x : Ω γ n p j | v1 γ n p j x ≤ (√(sq α γ) - η) * n j} := fun j =>
    measurableSet_le (measurable_v1 j (hs.pos j).1) measurable_const
  unfold ProbTo0
  simp_rw [measureReal_eq_integral _ (hE _)]
  refine tendsto_integral_code (B := 1) (fun j => (measurable_measure_prodMk_right (hE j)).ennreal_toReal)
    (fun j => ae_of_all _ fun c => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) hs.tend ?_
  intro J hJ hJp
  have hsh : ∀ᵐ ω' ∂(Measure.infinitePi fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))),
      ∀ k i, ω' k i ∈ shell (p (J k)) one1 (m := p (J k)) := by
    rw [ae_all_iff]; intro k
    have h1 := ae_code_shell' (M := Mcode γ (p (J k))) (hs.pos (J k)).2
    rw [← Measure.infinitePi_map_eval (fun k => codeMeas (p (J k)) (Mcode γ (p (J k)))) k] at h1
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h1
  filter_upwards [hsh] with ω' hsh'
  have hsJ : Sizes α (n ∘ J) (p ∘ J) := ⟨fun k => hs.pos (J k), hs.tend.comp hJ, hs.ratio.comp hJ⟩
  have hF : FixedCodes α γ (n ∘ J) (p ∘ J) (fun k => Mcode γ (p (J k))) (fun k => ω' k) :=
    ⟨hα, hγ, hsJ, fun k => Mcode_pos γ _, hsh', log_Mcode_rate hγ (hs.tend.comp hJ)⟩
  exact allcodes_a_prob hF hη

/-- The good spectral event: the radial bounds of `lem:qradial`(a) at the grid points `x_q + kη < 1`. -/
def Ggood (α γ κ xq η ε : ℝ) (K : ℕ) (n p : ℕ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  ⋂ k ∈ (Finset.range K).filter (fun k : ℕ => xq + k * η < 1),
    {X | (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic ((xq + k * η) ^ 2)} ≤
      exp (-(p : ℝ) * (γ - α * κ * (k * η) - ε))}

lemma measurableSet_Ggood (α γ κ xq η ε : ℝ) (K n p : ℕ) : MeasurableSet (Ggood α γ κ xq η ε K n p) :=
  Finset.measurableSet_biInter _ fun k _ => measurableSet_qle α _ measurableSet_Iic

lemma mem_Ggood {α γ κ xq η ε : ℝ} {K n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ Ggood α γ κ xq η ε K n p)
    (k : ℕ) (hk : k < K) (h1 : xq + k * η < 1) :
    (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic ((xq + k * η) ^ 2)} ≤
      exp (-(p : ℝ) * (γ - α * κ * (k * η) - ε)) := by
  have := Set.mem_iInter₂.1 hX k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, h1⟩)
  exact this

lemma probTo1_Ggood {α γ η ε : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hη : 0 < η) (hε : 0 < ε) (K : ℕ)
    {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => Ggood α γ (kstar α γ) (√(sq α γ)) η ε K (n j) (p j) := by
  set xq := √(sq α γ)
  set κ := kstar α γ
  obtain ⟨hsI, -, -⟩ := sq_spec hα hγ
  have hsq0 : 0 < sq α γ := lt_trans (wm_pos hα) hsI.1
  have hxq0 : 0 < xq := Real.sqrt_pos.2 hsq0
  have hxq2 : xq ^ 2 = sq α γ := Real.sq_sqrt hsq0.le
  have hfa := (lem_frozen_a hα hγ).2.1
  set S := (Finset.range K).filter (fun k : ℕ => xq + k * η < 1)
  have hk : ∀ k ∈ S, ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
      {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Iic ((xq + k * η) ^ 2)} ≤
        exp (-(p j : ℝ) * (γ - α * κ * (k * η) - ε))}ᶜ := by
    intro k hkS
    have h1 := (Finset.mem_filter.1 hkS).2
    have hy0 : 0 < xq + k * η := by positivity
    have hy2 : (xq + k * η) ^ 2 ∈ Ioo (wm α) 1 := by
      constructor
      · have : xq ^ 2 ≤ (xq + k * η) ^ 2 := by
          have : 0 ≤ (k : ℝ) * η := by positivity
          nlinarith
        linarith [hsI.1]
      · nlinarith
    have hr : (xq + k * η) ^ 2 ∈ Ioo (wm α) (wp α) := ⟨hy2.1, lt_trans hy2.2 (one_lt_wp hα)⟩
    have hq := (lem_qradial hα hs hr hε).1 hy2.2.le
    have hIq := hfa (xq + k * η) hy0 hy2
    have hsub : ∀ j, {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | (unitUnif (p j)).real
        {u | quadF (Wprime α X) u ∈ Iic ((xq + k * η) ^ 2)} ≤ exp (-(p j) * (Iq α ((xq + k * η) ^ 2) - ε))} ⊆
        {X | (unitUnif (p j)).real {u | quadF (Wprime α X) u ∈ Iic ((xq + k * η) ^ 2)} ≤
          exp (-(p j : ℝ) * (γ - α * κ * (k * η) - ε))} := by
      intro j X hX
      refine le_trans hX (exp_le_exp.2 ?_)
      have : γ - α * κ * (k * η) ≤ Iq α ((xq + k * η) ^ 2) := by
        have e : xq + k * η - xq = k * η := by ring
        rw [e] at hIq; linarith
      have hp0 : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
      nlinarith
    have h2 := probTo1_mono' hsub hq
    exact probTo0_compl (fun j => measurableSet_qle α _ measurableSet_Iic) h2
  have hU := probTo0_finset (μ := fun j => Xlaw (n j) (p j)) S hk
  unfold ProbTo1
  unfold ProbTo0 at hU
  have e : ∀ j, (Xlaw (n j) (p j)).real (Ggood α γ κ xq η ε K (n j) (p j)) =
      1 - (Xlaw (n j) (p j)).real (⋃ k ∈ S, {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | (unitUnif (p j)).real
        {u | quadF (Wprime α X) u ∈ Iic ((xq + k * η) ^ 2)} ≤ exp (-(p j : ℝ) * (γ - α * κ * (k * η) - ε))}ᶜ) := by
    intro j
    have hc : (⋃ k ∈ S, {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | (unitUnif (p j)).real
        {u | quadF (Wprime α X) u ∈ Iic ((xq + k * η) ^ 2)} ≤ exp (-(p j : ℝ) * (γ - α * κ * (k * η) - ε))}ᶜ) =
        (Ggood α γ κ xq η ε K (n j) (p j))ᶜ := by
      simp only [Ggood, Set.compl_iInter]; rfl
    rw [hc, measureReal_compl (measurableSet_Ggood _ _ _ _ _ _ _ _ _), probReal_univ]; ring
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hU


lemma measurable_Xc' {n p : ℕ} : Measurable (Xc (n := n) (p := p) (k := 1)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [Xc, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
  exact measurable_const.mul (measurable_pi_apply _)

set_option maxHeartbeats 1000000 in
open PureCode in
/-- The bound on `E F_λ` at a fixed size. -/
lemma frozen_j {α γ lam η ε : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hlam0 : 0 < lam) (hη : 0 < η) (hε : 0 < ε)
    {K : ℕ} (hK : 1 ≤ √(sq α γ) - η + K * η) {n p : ℕ → ℕ} (hs : Sizes α n p) (j : ℕ)
    (hlm : p j * α * kstar α γ ≤ lam * √((n j : ℝ) * α * p j)) :
    (√((n j : ℝ) * α * p j) * √(sq α γ) - √((n j : ℝ) * α * p j) * η - p j * ε / lam - log (2 * K + 3) / lam) *
        (gam (n j) (p j) 1).real {ω | Xc ω ∈ Ggood α γ (kstar α γ) (√(sq α γ)) η ε K (n j) (p j)} +
      (-(γ * p j + log 3) / lam) *
        (1 - (gam (n j) (p j) 1).real {ω | Xc ω ∈ Ggood α γ (kstar α γ) (√(sq α γ)) η ε K (n j) (p j)}) -
      (√((n j : ℝ) * α * p j) + (γ * p j + log 2) / lam) *
        (μ γ n p j).real {x | vmin x < √((n j : ℝ) * α * p j) * (√(sq α γ) - η)} ≤
      ∫ x, Fsoft lam x ∂μ γ n p j := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hn, hp⟩ := hs.pos j
  obtain ⟨hsI, -, -⟩ := sq_spec hα hγ
  have hsq0 : 0 < sq α γ := lt_trans (wm_pos hα) hsI.1
  set xq := √(sq α γ)
  set κ := kstar α γ
  have hxq0 : 0 < xq := Real.sqrt_pos.2 hsq0
  have hxq1 : xq ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hsI.2.le
  have hκ : 0 ≤ κ := (hier_opt hα hγ).2.2.2.1.le
  have hγ1 := (lem_frozen_a hα hγ).2.2
  set m := √((n j : ℝ) * α * p j)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  set M := Mcode γ (p j)
  have hMle : (M : ℝ) ≤ 2 * exp (γ * p j) := Mcode_le γ hγ.le (p j)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Mcode_pos γ (p j)
  set E := -lam * m * xq + lam * m * η + p j * ε
  set b := exp (-lam * m)
  have hb0 : 0 < b := exp_pos _
  have hb1 : b ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hbE : b ≤ exp E := exp_le_exp.2 (by
    simp only [E]
    have : 0 ≤ lam * m * η + p j * ε := by positivity
    have : lam * m * xq ≤ lam * m := by
      have := mul_le_mul_of_nonneg_left hxq1 (show 0 ≤ lam * m by positivity); linarith
    linarith)
  set G := {ω : Noise (n j) (p j) 1 → ℝ | Xc ω ∈ Ggood α γ κ xq η ε K (n j) (p j)}
  have hGm : MeasurableSet G := (measurableSet_Ggood _ _ _ _ _ _ _ _ _).preimage measurable_Xc'
  have hl : 0 < 1 / lam := by positivity
  have h := Fsoft_mean_ge (γ := γ) (n := n) (p := p) j hn hp (T := m * (xq - η)) hlam0 hb0 hb1 hGm
    (A := -(1 / lam) * (log (2 * K + 3) + E)) (B := -(γ * p j + log 3) / lam) ?_ ?_
  · -- compare coefficients
    have hA : -(1 / lam) * (log (2 * K + 3) + E) = m * xq - m * η - p j * ε / lam - log (2 * K + 3) / lam := by
      simp only [E]; field_simp; ring
    have hC : -(1 / lam) * log b + (1 / lam) * log M ≤ m + (γ * p j + log 2) / lam := by
      simp only [b]; rw [Real.log_exp]
      have h1 : log M ≤ γ * p j + log 2 := by
        have := Real.log_le_log (by positivity) hMle
        rw [Real.log_mul two_ne_zero (exp_pos _).ne', Real.log_exp] at this; linarith
      have := mul_le_mul_of_nonneg_left h1 hl.le
      have e : -(1 / lam) * (-lam * m) = m := by field_simp
      rw [e]
      have e2 : 1 / lam * (γ * p j + log 2) = (γ * p j + log 2) / lam := by ring
      linarith
    have hPB := measureReal_nonneg (μ := μ γ n p j) (s := {x | vmin x < m * (xq - η)})
    rw [hA] at h
    have := mul_le_mul_of_nonneg_right hC hPB
    linarith
  · intro ω hω
    have hG' : ∀ k < K, xq + k * η < 1 →
        (unitUnif (p j)).real {u | quadF (Wprime α (Xc ω)) u ∈ Iic ((xq + k * η) ^ 2)} ≤
          exp (-(p j : ℝ) * (γ - α * κ * (k * η) - ε)) := fun k hk h1 => mem_Ggood hω k hk h1
    have hbd := frozen_avg_bound (K := K) (M := M) ω hα0 hn hp hlam0.le hκ hxq0 hxq1 hη hε.le hMle hlm hγ1 hK hG'
    have hpos : 0 < (M : ℝ) * ∫ R, gR lam (m * (xq - η)) ω R ∂shellUnif (p j) + b := by
      have := integral_nonneg (μ := shellUnif (p j)) fun R => gR_nonneg lam (m * (xq - η)) ω R
      positivity
    have hle : (M : ℝ) * ∫ R, gR lam (m * (xq - η)) ω R ∂shellUnif (p j) + b ≤ (2 * K + 3) * exp E := by
      have : (2 : ℝ) * (K + 1) * exp E + exp E = (2 * K + 3) * exp E := by ring
      linarith
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp] at hlog
    have := mul_le_mul_of_nonneg_left hlog hl.le
    linarith
  · have h1 : (M : ℝ) + b ≤ 3 * exp (γ * p j) := by
      have : 1 ≤ exp (γ * p j) := Real.one_le_exp (by positivity)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h2
    have := mul_le_mul_of_nonneg_left h2 hl.le
    have e : -(γ * p j + log 3) / lam = -(1 / lam) * (γ * p j + log 3) := by ring
    rw [e]; linarith


lemma Fsoft_ge_logM {M : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam) (x : (Noise n p 1 → ℝ) × (Fin M → Mat p 1)) :
    -(1 / lam) * log M ≤ Fsoft lam x := by
  have hi0 : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hZ0 : 0 < ∑ i, exp (-lam * vR n p x.1 (x.2 i)) := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  have hZM : ∑ i, exp (-lam * vR n p x.1 (x.2 i)) ≤ M := by
    calc ∑ i, exp (-lam * vR n p x.1 (x.2 i)) ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          exp_le_one_iff.2 (by have := vR_nonneg x.1 (x.2 i); nlinarith)
      _ = M := by simp
  have h1 := Real.log_le_log hZ0 hZM
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / lam by positivity)
  unfold Fsoft; linarith

open PureCode in
lemma integrable_Fsoft {γ : ℝ} {n p : ℕ → ℕ} (j : ℕ) (hp : 0 < p j) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x => Fsoft lam x) (μ γ n p j) := by
  have hM := Mcode_pos γ (p j)
  have i0 : Fin (Mcode γ (p j)) := ⟨0, hM⟩
  have hup : Integrable (fun x : Ω γ n p j => |-(1 / lam) * log (Mcode γ (p j))| +
      ((n j : ℝ) + sqn (Xc x.1 * x.2 i0)) / 2) (μ γ n p j) :=
    (integrable_const _).add (((integrable_const _).add (integrable_sqn_code j hp i0)).div_const 2)
  refine Integrable.mono' hup (measurable_Fsoft lam).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hlo := Fsoft_ge_logM hM hlam x
  have hhi := Fsoft_le hlam x i0
  have hv : vR (n j) (p j) x.1 (x.2 i0) ≤ ((n j : ℝ) + sqn (Xc x.1 * x.2 i0)) / 2 := by
    have h0 : 0 ≤ sqn (Xc x.1 * x.2 i0) := frob_self_nonneg _
    unfold vR
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((n j : ℝ) - sqn (Xc x.1 * x.2 i0))]
  have hnn : 0 ≤ ((n j : ℝ) + sqn (Xc x.1 * x.2 i0)) / 2 :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) (frob_self_nonneg _)) two_pos.le
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (-(1 / lam) * log (Mcode γ (p j)))]
  · linarith [abs_nonneg (-(1 / lam) * log (Mcode γ (p j)))]


end Frozen

open PureCode in
/-- **`lem:frozen`(b)** (frozen soft minimum): for `λ > κ*`, `E[V₁ − F_λ] = o(n)`. The lower bound on `F_λ` is a
first moment over the code given `X` (`frozen_j`: slabs of `√q`, `lem:qradial`(a), `lem_frozen_a`, and the tangent-line
form of Jensen's inequality over the code), on the event `V₁ ≥ m(x_q − η)` given by `prop:allcodes`(a); the upper
bound `E V₁/n → x_q` is `thm_hiersupinf_lim`. -/
theorem lem_frozen_b {α γ lam : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hlam : kstar α γ < lam) {n p : ℕ → ℕ}
    (hs : Sizes α n p) :
    Tendsto (fun j => (∫ x, (PureCode.v1 γ n p j x - PureCode.softMin γ n p lam j x) ∂PureCode.μ γ n p j) / n j)
      atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  set xq := √(sq α γ)
  set κ := kstar α γ
  have hκ : 0 < κ := (hier_opt hα hγ).2.2.2.1
  have hlam0 : 0 < lam := lt_trans hκ hlam
  obtain ⟨hsI, -, -⟩ := sq_spec hα hγ
  have hsq0 : 0 < sq α γ := lt_trans (wm_pos hα) hsI.1
  have hxq0 : 0 < xq := Real.sqrt_pos.2 hsq0
  have hxq1 : xq ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hsI.2.le
  set D := fun j => (∫ x, (PureCode.v1 γ n p j x - PureCode.softMin γ n p lam j x) ∂PureCode.μ γ n p j) / n j
  -- the integrand is nonnegative, and `D = E V₁/n − E F/n`
  have hpt : ∀ j x, Fsoft lam x ≤ PureCode.v1 γ n p j x := fun j x => by
    rw [v1_eq_vmin j (hs.pos j).1]
    have : Nonempty (Fin (Mcode γ (p j))) := ⟨⟨0, Mcode_pos γ (p j)⟩⟩
    exact le_ciInf fun i => Fsoft_le hlam0 x i
  have hD : ∀ j, D j = (∫ x, v1 γ n p j x ∂μ γ n p j) / n j - (∫ x, Fsoft lam x ∂μ γ n p j) / n j := by
    intro j
    simp only [D]
    simp_rw [softMin_eq lam j (hs.pos j).1]
    rw [integral_sub (integrable_v1 j (hs.pos j).1 (hs.pos j).2) (integrable_Fsoft j (hs.pos j).2 hlam0), sub_div]
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    simp only [D]
    refine div_nonneg (integral_nonneg fun x => ?_) (Nat.cast_nonneg _)
    rw [softMin_eq lam j (hs.pos j).1]
    exact sub_nonneg.2 (hpt j x)
  have hEv := thm_hiersupinf_lim hα hγ hs
  -- basic limits
  have hnT := tendsto_n_atTop hα0 hs
  have hz : Tendsto (fun j => 1 / (n j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnT
  have hr : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 (1 / α)) := by
    have := hs.ratio.inv₀ hα0.ne'
    simpa [inv_div, one_div] using this
  have hmeq : ∀ j, √((n j : ℝ) * α * p j) / n j = √(α * p j / n j) := fun j => by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    rw [show (n j : ℝ) * α * p j = (n j) ^ 2 * (α * p j / n j) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
    field_simp
  have ha : Tendsto (fun j => √((n j : ℝ) * α * p j) / n j) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (scale_tendsto hα0 hs)
    rw [Real.sqrt_one] at h
    exact h.congr fun j => (hmeq j).symm
  -- the main estimate
  have hmain : ∀ δ > 0, ∀ᶠ j in atTop, D j < δ := by
    intro δ hδ
    set c := 1 + 1 / (α * lam)
    have hc : 0 < c := by positivity
    set θ := δ / (4 * c)
    have hθ : 0 < θ := by positivity
    have hθc : θ + θ / (α * lam) = δ / 4 := by
      simp only [θ, c]; field_simp
    obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 - xq + θ) / θ ≤ K := ⟨_, Nat.le_ceil _⟩
    have hK' : 1 ≤ xq - θ + K * θ := by rw [div_le_iff₀ hθ] at hK; linarith
    -- the good event and the lower tail
    have hPG := probTo1_Xc (k := 1) (fun j => measurableSet_Ggood α γ κ xq θ θ K (n j) (p j))
      (probTo1_Ggood hα hγ hθ hθ K hs)
    have hlt := pure_lower_tail hα hγ (half_pos hθ) hs
    have hev1 : ∀ᶠ j in atTop, √((n j : ℝ) * α * p j) / n j * (xq - θ) ≤ xq - θ / 2 := by
      have := (ha.mul_const (xq - θ)).eventually (gt_mem_nhds (show 1 * (xq - θ) < xq - θ / 2 by linarith))
      filter_upwards [this] with j hj using hj.le
    have hPB : ProbTo0 (μ γ n p) fun j => {x | vmin x < √((n j : ℝ) * α * p j) * (xq - θ)} := by
      unfold ProbTo0
      refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ hlt
      filter_upwards [hev1] with j hj
      refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
      simp only [Set.mem_setOf_eq] at hx ⊢
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
      rw [v1_eq_vmin j (hs.pos j).1]
      rw [div_mul_eq_mul_div, div_le_iff₀ hn0] at hj
      linarith
    -- the eventual hypothesis of `frozen_j`
    have hev2 : ∀ᶠ j in atTop, (p j : ℝ) * α * κ ≤ lam * √((n j : ℝ) * α * p j) := by
      have hlim : Tendsto (fun j => lam * (√((n j : ℝ) * α * p j) / n j) - (p j : ℝ) / n j * α * κ) atTop
          (𝓝 (lam * 1 - 1 / α * α * κ)) := (ha.const_mul lam).sub ((hr.mul_const α).mul_const κ)
      have hpos : 0 < lam * 1 - 1 / α * α * κ := by field_simp; linarith
      filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with j hj
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
      have e : lam * (√((n j : ℝ) * α * p j) / n j) - (p j : ℝ) / n j * α * κ =
          (lam * √((n j : ℝ) * α * p j) - p j * α * κ) / n j := by field_simp
      rw [e] at hj
      have := (div_pos_iff_of_pos_right hn0).1 hj
      linarith
    -- the limit of the lower bound
    set PG := fun j => (gam (n j) (p j) 1).real {ω | Xc ω ∈ Ggood α γ κ xq θ θ K (n j) (p j)}
    set PB := fun j => (μ γ n p j).real {x | vmin x < √((n j : ℝ) * α * p j) * (xq - θ)}
    set Lb := fun j => (√((n j : ℝ) * α * p j) / n j * xq - √((n j : ℝ) * α * p j) / n j * θ -
        (p j : ℝ) / n j * θ / lam - log (2 * K + 3) * (1 / (n j : ℝ)) / lam) * PG j +
      (-(γ * ((p j : ℝ) / n j) + log 3 * (1 / (n j : ℝ))) / lam) * (1 - PG j) -
      (√((n j : ℝ) * α * p j) / n j + (γ * ((p j : ℝ) / n j) + log 2 * (1 / (n j : ℝ))) / lam) * PB j
    have hLb : Tendsto Lb atTop (𝓝 ((1 * xq - 1 * θ - 1 / α * θ / lam - log (2 * K + 3) * 0 / lam) * 1 +
        (-(γ * (1 / α) + log 3 * 0) / lam) * (1 - 1) - (1 + (γ * (1 / α) + log 2 * 0) / lam) * 0)) := by
      refine Tendsto.sub (Tendsto.add (Tendsto.mul ?_ hPG) (Tendsto.mul ?_ (tendsto_const_nhds.sub hPG)))
        (Tendsto.mul ?_ hPB)
      · exact (((ha.mul_const xq).sub (ha.mul_const θ)).sub ((hr.mul_const θ).div_const lam)).sub
          ((hz.const_mul _).div_const lam)
      · exact (((hr.const_mul γ).add (hz.const_mul _)).neg).div_const lam
      · exact ha.add (((hr.const_mul γ).add (hz.const_mul _)).div_const lam)
    have hval : (1 * xq - 1 * θ - 1 / α * θ / lam - log (2 * K + 3) * 0 / lam) * 1 +
        (-(γ * (1 / α) + log 3 * 0) / lam) * (1 - 1) - (1 + (γ * (1 / α) + log 2 * 0) / lam) * 0 =
        xq - (θ + θ / (α * lam)) := by field_simp; ring
    rw [hval, hθc] at hLb
    have hgap := hEv.sub hLb
    have hlt' : √(sq α γ) - (xq - δ / 4) < δ := by simp only [xq]; linarith
    filter_upwards [hgap.eventually (gt_mem_nhds hlt'), hev2] with j hj hj2
    have hF := frozen_j hα hγ hlam0 hθ hθ hK' hs j hj2
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hLe : Lb j ≤ (∫ x, Fsoft lam x ∂μ γ n p j) / n j := by
      rw [le_div_iff₀ hn0]
      refine le_trans (le_of_eq ?_) hF
      simp only [Lb, PG, PB]
      field_simp
      ring
    rw [hD j]
    linarith
  rw [tendsto_order]
  exact ⟨fun a ha => Eventually.of_forall fun j => lt_of_lt_of_le ha (hD0 j), fun a ha => hmain a ha⟩

end GaussianComparison.Limit
