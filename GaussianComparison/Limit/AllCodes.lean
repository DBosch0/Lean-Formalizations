/-
Copyright (c) 2026. All rights reserved.

# `prop:allcodes`: all spherical codes, every rate

Part (a) is proved here without `cor:spectral`: the law of `X` is invariant under `X ↦ XO`, so on any event `G`
of `X` with the same invariance, a fixed codeword `R` contributes exactly what a uniform codeword contributes
(`fixed_eq_rand`). With `G` the good event of `qradial_a_low`, the union bound gives
`P(V₁ ≤ (√s_q − η)n) ≤ P(Gᶜ) + M e^{−p(I_q(r) − ε)} → 0`, and Gaussian concentration (`thm_secmom`) turns this into
`liminf E V₁/n ≥ √s_q`.
-/
import GaussianComparison.Limit.RemClassQ
import GaussianComparison.Limit.Cube

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static
open scoped ENNReal

namespace GaussianComparison.Limit

/-! ### Right-rotation invariance of `X` -/

section Invariance

variable {n p : ℕ}

lemma Xlaw_map_mul_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (Xlaw n p).map (fun X => X * O) = Xlaw n p := by
  classical
  set T : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
    Matrix.of fun a b => if a.1 = b.1 then O b.2 a.2 else 0
  have hT : T * Tᵀ = 1 := by
    ext a c
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases h : a.1 = c.1
    · rw [Finset.sum_eq_single a.1]
      · have := congrFun (congrFun hO a.2) c.2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
        simp only [h.symm, if_true]
        rw [this, Matrix.one_apply]
        by_cases h2 : a.2 = c.2
        · simp [h2, Prod.ext h h2]
        · have : a ≠ c := fun hac => h2 (by rw [hac])
          simp [h2, this]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [Matrix.one_apply, if_neg (fun hac => h (by rw [hac]))]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : a.1 = i
      · have : ¬ c.1 = i := fun h2 => h (h1.trans h2.symm)
        simp [this]
      · simp [h1]
  have hTv : ∀ g : Fin n × Fin p → ℝ, Xof (T *ᵥ g) = Xof g * O := fun g => by
    ext i j
    simp only [Xof, T, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp only [if_pos rfl]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hcont : Continuous (fun g : Fin n × Fin p → ℝ => T *ᵥ g) := by
    refine continuous_pi fun f => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  have hmeas2 : Measurable (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    exact measurable_const.mul (measurable_pi_apply _)
  unfold Xlaw
  have hmO : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ => X * O) :=
    (continuous_id.matrix_mul continuous_const).measurable
  rw [Measure.map_map hmO hmeas2]
  conv_rhs => rw [← gaussV_map_lin T hT, Measure.map_map hmeas2 hcont.measurable]
  congr 1
  funext g
  simp only [Function.comp, hTv, Matrix.smul_mul]

lemma unit_of_shell {R : Mat p 1} (hp : 0 < p) (hR : R ∈ shell p one1 (m := p)) :
    ((√(p : ℝ))⁻¹ • R)ᵀ * ((√(p : ℝ))⁻¹ • R) = 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have h : Rᵀ * R = (p : ℝ) • one1 := hR
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  rw [show (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ * p = 1 by
    rw [← mul_inv, Real.mul_self_sqrt hp0.le, inv_mul_cancel₀ hp0.ne'], one_smul]

/-- **Fixed codeword = uniform codeword** on right-rotation-invariant events. -/
lemma fixed_eq_rand (hp : 0 < p) {S : Set (Matrix (Fin n) (Fin p) ℝ × Mat p 1)} (hS : MeasurableSet S)
    (hinv : ∀ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 → ∀ X R, (X * O, R) ∈ S ↔ (X, O * R) ∈ S)
    {R : Mat p 1} (hR : R ∈ shell p one1 (m := p)) :
    (Xlaw n p) {X | (X, R) ∈ S} = ((Xlaw n p).prod (shellUnif p)) S := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hg : ∀ R' ∈ shell p one1 (m := p), (Xlaw n p) {X | (X, R') ∈ S} = (Xlaw n p) {X | (X, R) ∈ S} := by
    intro R' hR'
    obtain ⟨O, hOg, hOR⟩ := exists_orth_map_orthonormal_cols hp _ _ (unit_of_shell hp hR) (unit_of_shell hp hR')
    have hO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hOg
    have hOR' : O * R = R' := by
      have := congrArg (fun A => √(p : ℝ) • A) hOR
      simp only [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hp0).ne', one_smul] at this
      exact this
    have hm : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ => X * O) :=
      (continuous_id.matrix_mul continuous_const).measurable
    have hmS : MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ | (X, R) ∈ S} := measurable_prodMk_right hS
    calc (Xlaw n p) {X | (X, R') ∈ S} = (Xlaw n p) {X | (X * O, R) ∈ S} := by
          congr 1; ext X; simp only [Set.mem_setOf_eq, hinv O hO, hOR']
      _ = ((Xlaw n p).map (fun X => X * O)) {X | (X, R) ∈ S} := by
          rw [Measure.map_apply hm hmS]; rfl
      _ = _ := by rw [Xlaw_map_mul_orth hO]
  haveI := isProbabilityMeasure_shellUnif p
  rw [Measure.prod_apply_symm hS]
  have hc : (fun y : Mat p 1 => (Xlaw n p) ((fun x => (x, y)) ⁻¹' S)) =ᵐ[shellUnif p]
      fun _ => (Xlaw n p) {X | (X, R) ∈ S} :=
    (ae_shell_unif hp).mono fun R' hR' => hg R' hR'
  rw [lintegral_congr_ae hc, lintegral_const, measure_univ, mul_one]

end Invariance

/-! ### The union bound on a spectral event -/

section Union

variable {n p : ℕ}

lemma quadF_Wprime_mul_orth (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (O : Matrix (Fin p) (Fin p) ℝ) (u : Mat p 1) :
    quadF (Wprime α (X * O)) u = quadF (Wprime α X) (O * u) := by
  unfold quadF Wprime
  simp only [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The spectral good event: `P_u(uᵀW'u ≤ r) ≤ b`. -/
def qGood (α r b : ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic r} ≤ b}

lemma measurableSet_qGood (α r b : ℝ) : MeasurableSet (qGood (n := n) (p := p) α r b) := by
  unfold qGood; exact measurableSet_qle α b measurableSet_Iic

lemma qGood_mul_orth {α r b : ℝ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (X : Matrix (Fin n) (Fin p) ℝ) :
    X * O ∈ qGood α r b ↔ X ∈ qGood α r b := by
  have hm : MeasurableSet {u : Mat p 1 | quadF (Wprime α X) u ∈ Iic r} :=
    (continuous_quadF _).measurable measurableSet_Iic
  have : (unitUnif p).real {u | quadF (Wprime α (X * O)) u ∈ Iic r} =
      (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic r} := by
    simp_rw [quadF_Wprime_mul_orth]
    conv_rhs => rw [← unitUnif_map_orth hO]
    rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_mul_mat O) hm]; rfl
  simp only [qGood, Set.mem_setOf_eq, this]

/-- The joint event `{(X, R) : X ∈ G, (R/√p)ᵀW'(R/√p) ≤ r}`. -/
def Sgood (n p : ℕ) (α r b : ℝ) : Set (Matrix (Fin n) (Fin p) ℝ × Mat p 1) :=
  {z | z.1 ∈ qGood α r b ∧ quadF (Wprime α z.1) ((√(p : ℝ))⁻¹ • z.2) ≤ r}

lemma continuous_quadF_scaled (α c : ℝ) :
    Continuous (fun z : Matrix (Fin n) (Fin p) ℝ × Mat p 1 => quadF (Wprime α z.1) (c • z.2)) := by
  simp only [quadF, Wprime, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  fun_prop

lemma measurableSet_Sgood (α r b : ℝ) : MeasurableSet (Sgood n p α r b) := by
  have h1 : MeasurableSet {z : Matrix (Fin n) (Fin p) ℝ × Mat p 1 | z.1 ∈ qGood α r b} :=
    (measurableSet_qGood α r b).preimage measurable_fst
  have h2 : MeasurableSet {z : Matrix (Fin n) (Fin p) ℝ × Mat p 1 |
      quadF (Wprime α z.1) ((√(p : ℝ))⁻¹ • z.2) ≤ r} :=
    measurableSet_le (continuous_quadF_scaled α _).measurable measurable_const
  exact h1.inter h2

lemma Sgood_inv {α r b : ℝ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (X : Matrix (Fin n) (Fin p) ℝ)
    (R : Mat p 1) : (X * O, R) ∈ Sgood n p α r b ↔ (X, O * R) ∈ Sgood n p α r b := by
  unfold Sgood
  simp only [Set.mem_setOf_eq]
  rw [qGood_mul_orth hO, quadF_Wprime_mul_orth, Matrix.mul_smul]

/-- On the spectral event, a fixed codeword on the shell has `P(uᵀW'u ≤ r) ≤ b`. -/
lemma fixed_qGood_le (hp : 0 < p) {α r b : ℝ} (hb : 0 ≤ b) {R : Mat p 1} (hR : R ∈ shell p one1 (m := p)) :
    (Xlaw n p).real {X | X ∈ qGood α r b ∧ quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R) ≤ r} ≤ b := by
  set S := Sgood n p α r b
  have hS : MeasurableSet S := measurableSet_Sgood α r b
  have hinv : ∀ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 → ∀ X R, (X * O, R) ∈ S ↔ (X, O * R) ∈ S :=
    fun O hO X R => Sgood_inv hO X R
  have heq := fixed_eq_rand (n := n) hp hS hinv hR
  haveI := isProbabilityMeasure_shellUnif p
  have hle : ((Xlaw n p).prod (shellUnif p)) S ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ X, shellUnif p (Prod.mk X ⁻¹' S) ∂Xlaw n p ≤ ∫⁻ _, ENNReal.ofReal b ∂Xlaw n p := by
          refine lintegral_mono fun X => ?_
          by_cases hX : X ∈ qGood α r b
          · have := isProbabilityMeasure_unitUnif p
            have hm : MeasurableSet {u : Mat p 1 | quadF (Wprime α X) u ∈ Iic r} :=
              (continuous_quadF _).measurable measurableSet_Iic
            have h1 : shellUnif p (Prod.mk X ⁻¹' S) = unitUnif p {u | quadF (Wprime α X) u ∈ Iic r} := by
              unfold unitUnif
              rw [Measure.map_apply (measurable_smul_mat _) hm]
              congr 1; ext R; simp [S, Sgood, hX]
            rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hX
          · have : Prod.mk X ⁻¹' S = ∅ := by ext R; simp [S, Sgood, hX]
            rw [this, measure_empty]; exact bot_le
      _ = ENNReal.ofReal b := by
          haveI : IsProbabilityMeasure (Xlaw n p) := inferInstance
          rw [lintegral_const, measure_univ, mul_one]
  have : (Xlaw n p) {X | X ∈ qGood α r b ∧ quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R) ≤ r} ≤ ENNReal.ofReal b :=
    heq ▸ hle
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hb this

end Union

/-! ### `prop:allcodes` (a) -/

section PartA

variable {α γ : ℝ} {n p M : ℕ → ℕ} {code : ∀ j, Fin (M j) → Mat (p j) 1}

set_option maxHeartbeats 1000000 in
/-- The probability part of `prop:allcodes` (a). -/
theorem allcodes_a_prob (h : FixedCodes α γ n p M code) {η : ℝ} (hη : 0 < η) :
    ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | V1 (shell (n j) one1) (range (code j)) 0 ω ≤ (√(sq α γ) - η) * n j} := by
  have hα := h.hα
  have hγ := h.hγ
  have hs := h.sizes
  have hα0 : 0 < α := by linarith
  obtain ⟨hsI, hsγ, -⟩ := sq_spec hα hγ
  have hwm0 := wm_pos hα
  have hsq0 : 0 < sq α γ := by linarith [hsI.1]
  set x0 := √(sq α γ) - η
  set a := max (wm α) (max x0 0 ^ 2)
  have hxs : max x0 0 < √(sq α γ) := max_lt (by simp only [x0]; linarith) (Real.sqrt_pos.2 hsq0)
  have ha : a < sq α γ := by
    refine max_lt hsI.1 ?_
    have h0 : 0 ≤ max x0 0 := le_max_right _ _
    have := Real.sq_sqrt hsq0.le
    nlinarith [Real.sqrt_nonneg (sq α γ)]
  set r := (a + sq α γ) / 2
  have hra : a < r := by simp only [r]; linarith
  have hrs : r < sq α γ := by simp only [r]; linarith
  have hwr : wm α < r := lt_of_le_of_lt (le_max_left _ _) hra
  have hr1 : r < 1 := by linarith [hsI.2]
  have hIq : γ < Iq α r := Iq_gt_of_lt_sq hα hγ ⟨hwr, hr1⟩ hrs
  set ε := (Iq α r - γ) / 3 with hεd
  have hε : 0 < ε := by simp only [ε]; linarith
  set b : ℕ → ℝ := fun j => exp (-(p j) * (Iq α r - ε))
  -- the good event
  have hG := qradial_a_low hα hs ⟨hwr, by linarith [one_lt_wp hα]⟩ hr1.le hε
  have hGc := probTo0_compl (fun j => measurableSet_qle α (b j) measurableSet_Iic) hG
  -- the scale
  have hsc : ∀ᶠ j in atTop, max x0 0 ^ 2 * n j ≤ α * p j * r := by
    have hlim := scale_tendsto hα0 hs
    have hlt : max x0 0 ^ 2 < r := lt_of_le_of_lt (le_max_right _ _) hra
    have hr0 : 0 < r := by linarith
    have : ∀ᶠ j in atTop, max x0 0 ^ 2 / r < α * p j / n j :=
      hlim.eventually (lt_mem_nhds (by rw [div_lt_one hr0]; exact hlt))
    filter_upwards [this] with j hj
    obtain ⟨hnj, -⟩ := hs.pos j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
    rw [div_lt_div_iff₀ hr0 hn0] at hj; linarith
  -- the count
  have hM : ∀ᶠ j in atTop, (M j : ℝ) ≤ exp ((p j) * (γ + ε)) := by
    have : ∀ᶠ j in atTop, log (M j) / p j < γ + ε := h.rate.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with j hj
    obtain ⟨-, hpj⟩ := hs.pos j
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
    have hM0 : (0 : ℝ) < M j := Nat.cast_pos.2 (h.hM j)
    rw [div_lt_iff₀ hp0] at hj
    calc (M j : ℝ) = exp (log (M j)) := (Real.exp_log hM0).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hMb : Tendsto (fun j => (M j : ℝ) * b j) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun j => exp (-((p j : ℝ) * ε))) atTop (𝓝 0) := exp_neg_tendsto_zero hs.tend hε
    refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ hlim0
    filter_upwards [hM] with j hj
    calc (M j : ℝ) * b j ≤ exp ((p j) * (γ + ε)) * b j := mul_le_mul_of_nonneg_right hj (by positivity)
      _ = exp (-((p j : ℝ) * ε)) := by
          rw [← Real.exp_add]; congr 1; rw [hεd]; ring
  -- the bound
  refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ (by
    simpa using (show Tendsto (fun j => (gam (n j) (p j) 1).real {ω | Xc ω ∈ (qGood α r (b j))ᶜ} +
        (M j : ℝ) * b j) atTop (𝓝 (0 + 0)) from by
      refine Tendsto.add ?_ hMb
      have : ∀ j, (gam (n j) (p j) 1).real {ω | Xc ω ∈ (qGood α r (b j))ᶜ} =
          (Xlaw (n j) (p j)).real (qGood α r (b j))ᶜ := fun j =>
        gam_real_Xc (measurableSet_qGood α r (b j)).compl
      simp_rw [this]
      exact hGc))
  filter_upwards [hsc] with j hj
  obtain ⟨hnj, hpj⟩ := hs.pos j
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
  set E : Fin (M j) → Set (Noise (n j) (p j) 1 → ℝ) := fun i =>
    {ω | Xc ω ∈ qGood α r (b j) ∧ quadF (Wprime α (Xc ω)) ((√(p j : ℝ))⁻¹ • code j i) ≤ r}
  have hsub : {ω | V1 (shell (n j) one1) (range (code j)) 0 ω ≤ x0 * n j} ⊆
      {ω | Xc ω ∈ (qGood α r (b j))ᶜ} ∪ ⋃ i, E i := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    rw [V1_eq_sInf_range] at hω
    have : Nonempty (Fin (M j)) := ⟨⟨0, h.hM j⟩⟩
    obtain ⟨i, hi⟩ := (Set.range_nonempty
      fun i : Fin (M j) => PhiR (shell (n j) one1) (0 : Mat (n j) 1 → Mat (p j) 1 → ℝ) (code j i)
        (Xc ω * code j i)).csInf_mem
      (Set.toFinite _)
    rw [← hi] at hω
    have hP := PhiR_shell_one1 hnj (code j i) (Xc ω * code j i)
    change PhiR (shell (n j) one1) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ x0 * n j at hω
    rw [hP] at hω
    by_cases hg : Xc ω ∈ qGood α r (b j)
    · right
      refine Set.mem_iUnion.2 ⟨i, hg, ?_⟩
      have hq := sqn_mul_eq_quadF (n := n j) hα0.ne' hpj (Xc ω) (code j i)
      have hsq0 : 0 ≤ sqn (Xc ω * code j i) := frob_self_nonneg _
      have hx0 : 0 ≤ x0 * n j := le_trans (Real.sqrt_nonneg _) hω
      have h1 : (n j : ℝ) * sqn (Xc ω * code j i) ≤ (x0 * n j) ^ 2 := by
        have := Real.sqrt_le_sqrt (le_of_eq (rfl : (n j : ℝ) * sqn (Xc ω * code j i) = _))
        calc (n j : ℝ) * sqn (Xc ω * code j i) = (√((n j : ℝ) * sqn (Xc ω * code j i))) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ (x0 * n j) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hω 2
      have hx0' : 0 ≤ x0 := nonneg_of_mul_nonneg_left hx0 hn0
      have h2 : sqn (Xc ω * code j i) ≤ max x0 0 ^ 2 * n j := by
        rw [max_eq_left hx0']
        have : (n j : ℝ) * sqn (Xc ω * code j i) ≤ (n j : ℝ) * (x0 ^ 2 * n j) := by nlinarith
        exact le_of_mul_le_mul_left this hn0
      have hap : 0 < α * p j := mul_pos hα0 (Nat.cast_pos.2 hpj)
      rw [hq] at h2
      have := h2.trans hj
      exact le_of_mul_le_mul_left this hap
    · left; exact hg
  have hEi : ∀ i, (gam (n j) (p j) 1).real (E i) ≤ b j := by
    intro i
    have := gam_real_Xc (n := n j) (p := p j) (k := 1) (E := {X | X ∈ qGood α r (b j) ∧
      quadF (Wprime α X) ((√(p j : ℝ))⁻¹ • code j i) ≤ r}) ?_
    · rw [show E i = {ω | Xc ω ∈ {X | X ∈ qGood α r (b j) ∧
          quadF (Wprime α X) ((√(p j : ℝ))⁻¹ • code j i) ≤ r}} from rfl, this]
      exact fixed_qGood_le hpj (by positivity) (h.shell j i)
    · exact (measurableSet_qle α (b j) measurableSet_Iic).inter (measurableSet_le
        ((continuous_quadF_joint α).comp (continuous_id.prodMk
          (continuous_const (y := (√(p j : ℝ))⁻¹ • code j i)))).measurable measurable_const)
  calc (gam (n j) (p j) 1).real {ω | V1 (shell (n j) one1) (range (code j)) 0 ω ≤ x0 * n j}
      ≤ (gam (n j) (p j) 1).real ({ω | Xc ω ∈ (qGood α r (b j))ᶜ} ∪ ⋃ i, E i) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (gam (n j) (p j) 1).real {ω | Xc ω ∈ (qGood α r (b j))ᶜ} + (gam (n j) (p j) 1).real (⋃ i, E i) :=
        measureReal_union_le _ _
    _ ≤ (gam (n j) (p j) 1).real {ω | Xc ω ∈ (qGood α r (b j))ᶜ} + ∑ i, (gam (n j) (p j) 1).real (E i) :=
        by gcongr; exact measureReal_iUnion_fintype_le _
    _ ≤ (gam (n j) (p j) 1).real {ω | Xc ω ∈ (qGood α r (b j))ᶜ} + (M j : ℝ) * b j := by
        gcongr
        calc ∑ i, (gam (n j) (p j) 1).real (E i) ≤ ∑ _i : Fin (M j), b j := Finset.sum_le_sum fun i _ => hEi i
          _ = (M j : ℝ) * b j := by simp

lemma fixedCodes_setting (h : FixedCodes α γ n p M code) (j : ℕ) :
    SecMomSetting one1 one1 (shell (n j) one1 (m := n j)) (code j)
      (fun (_ : Mat (n j) 1) (_ : Mat (p j) 1) => (0 : ℝ)) :=
  { hn := (h.sizes.pos j).1
    hp := (h.sizes.pos j).2
    hM := h.hM j
    hQL := by simpa [one1] using Matrix.PosSemidef.one
    hQR := by simpa [one1] using Matrix.PosSemidef.one
    cpt := isCompact_shell_one1 (n j)
    ne := shell_one1_nonempty (h.sizes.pos j).1
    sub := fun _ hL => hL
    hR := h.shell j
    bdd := ⟨0, fun _ _ _ => by simp⟩ }

/-- Concentration turns a small lower tail into a lower bound on the mean. -/
lemma mean_ge_of_tail (h : FixedCodes α γ n p M code) (j : ℕ) {y : ℝ}
    (hy : (gam (n j) (p j) 1).real {ω | V1 (shell (n j) one1) (range (code j)) 0 ω ≤ y} < 1 / 2) :
    y - √(2 * n j * log 2) ≤ ∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1 := by
  have hset := fixedCodes_setting h j
  have hconc := (thm_secmom hset).1
  set V := V1 (shell (n j) one1 (m := n j)) (range (code j)) (fun (_ : Mat (n j) 1) (_ : Mat (p j) 1) => (0 : ℝ))
  set EV := ∫ ω, V ω ∂gam (n j) (p j) 1
  have hc : trace (one1 : Matrix (Fin 1) (Fin 1) ℝ) * trace one1 = 1 := by simp [one1, Matrix.trace]
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.sizes.pos j).1
  set u := √(2 * n j * log 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hup := (hconc u hu0).1
  rw [hc, mul_one] at hup
  have hu2 : u ^ 2 = 2 * n j * log 2 := Real.sq_sqrt (by have := Real.log_pos (one_lt_two (α := ℝ)); positivity)
  have hexp : exp (-u ^ 2 / (2 * n j)) = 1 / 2 := by
    rw [hu2, show -(2 * (n j : ℝ) * log 2) / (2 * n j) = -log 2 by field_simp, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [hexp] at hup
  by_contra hlt; push Not at hlt
  have hlt' : EV < y - u := hlt
  have hcov : (Set.univ : Set (Noise (n j) (p j) 1 → ℝ)) ⊆ {ω | V ω ≤ y} ∪ {ω | u ≤ V ω - EV} := by
    intro ω _
    by_cases hω : V ω ≤ y
    · left; exact hω
    · right; push Not at hω; show u ≤ V ω - EV; linarith
  have h1 : (1 : ℝ) ≤ (gam (n j) (p j) 1).real {ω | V ω ≤ y} + (gam (n j) (p j) 1).real {ω | u ≤ V ω - EV} := by
    calc (1 : ℝ) = (gam (n j) (p j) 1).real Set.univ := by simp
      _ ≤ (gam (n j) (p j) 1).real ({ω | V ω ≤ y} ∪ {ω | u ≤ V ω - EV}) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ _ := measureReal_union_le _ _
  have hy' : (gam (n j) (p j) 1).real {ω | V ω ≤ y} < 1 / 2 := hy
  linarith

/-- **`prop:allcodes`** (a) (all spherical codes, every rate). -/
theorem prop_allcodes_a (h : FixedCodes α γ n p M code) :
    (∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | V1 (shell (n j) one1) (range (code j)) 0 ω ≤ (√(sq α γ) - η) * n j}) ∧
    LiminfGe (fun j => (∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1) / n j)
      (√(sq α γ)) := by
  refine ⟨fun η hη => allcodes_a_prob h hη, fun ε hε => ?_⟩
  have hP := allcodes_a_prob h (half_pos hε)
  have hev1 := hP.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hn_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_n_atTop (by linarith [h.hα]) h.sizes
  have hsq : Tendsto (fun j => √(2 * log 2 / n j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 2 * log 2 / (n j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn_top
    simpa [Function.comp_def] using (continuous_sqrt.tendsto 0).comp h1
  have hev2 := hsq.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [hev1, hev2] with j hj1 hj2
  have hm := mean_ge_of_tail h j hj1
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.sizes.pos j).1
  rw [le_div_iff₀ hn0]
  have hl : 0 ≤ 2 * log 2 := by have := Real.log_pos (one_lt_two (α := ℝ)); positivity
  have hu : √(2 * n j * log 2) = √(2 * log 2 / n j) * n j := by
    rw [show 2 * (n j : ℝ) * log 2 = (2 * log 2 / n j) * (n j) ^ 2 by field_simp,
      Real.sqrt_mul (div_nonneg hl hn0.le), Real.sqrt_sq hn0.le]
  rw [hu] at hm
  nlinarith

/-- **`prop:allcodes`** (a) for the hypercube `{±1}^p` (`γ = log 2`). -/
theorem prop_allcodes_cube {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) :
    (∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | V1 (shell (n j) one1) (range (cubeCode (p j))) 0 ω ≤ (√(sq α (log 2)) - η) * n j}) ∧
    LiminfGe (fun j => (∫ ω, V1 (shell (n j) one1) (range (cubeCode (p j))) 0 ω ∂gam (n j) (p j) 1) / n j)
      (√(sq α (log 2))) := by
  have hcard : ∀ q : ℕ, Fintype.card (Fin q → Bool) = 2 ^ q := fun q => by simp
  refine prop_allcodes_a ⟨hα, Real.log_pos one_lt_two, hs, fun j => by rw [hcard]; positivity,
    fun j i => cubeCode_mem_shell (p j) i, ?_⟩
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
  show log 2 = log (Fintype.card (Fin (p j) → Bool) : ℝ) / p j
  rw [hcard, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  field_simp

end PartA

/-! ### `prop:allcodes` (b) -/

section PartB

open PureCode (v1 v1_eq v1_le v1_nonneg measurable_v1 slice_v1)

variable {α γ : ℝ} {n p : ℕ → ℕ}

lemma continuous_sqn_Xc_mul {n p : ℕ} :
    Continuous (fun z : (Noise n p 1 → ℝ) × Mat p 1 => sqn (Xc z.1 * z.2)) := by
  simp only [sqn, frob, Xc, Matrix.mul_apply, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
  fun_prop

/-- The radial good event in the noise model. -/
def radGood (n p : ℕ) (r ε b : ℝ) : Set (Noise n p 1 → ℝ) :=
  {ω | b ≤ (shellUnif p).real {R | |sqn (Xc ω * R) / n - r| ≤ ε}}

lemma measurableSet_radGood (n p : ℕ) (r ε b : ℝ) : MeasurableSet (radGood n p r ε b) := by
  haveI := isProbabilityMeasure_shellUnif p
  have hj : MeasurableSet {z : (Noise n p 1 → ℝ) × Mat p 1 | |sqn (Xc z.1 * z.2) / n - r| ≤ ε} :=
    measurableSet_le ((continuous_sqn_Xc_mul.div_const _).sub continuous_const).abs.measurable measurable_const
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left (ν := shellUnif p) hj).ennreal_toReal

/-- **Averaged over a uniform random code**, the upper tail on the radial good event is doubly exponentially small:
`E_code P(G, V₁ > xn) ≤ exp(−M b)`. -/
lemma upper_code_avg (j : ℕ) (hn : 0 < n j) {x r ε b : ℝ} (hx : 0 < x) (hrx : r + ε ≤ x ^ 2) :
    ∫⁻ c, gam (n j) (p j) 1 {ω | ω ∈ radGood (n j) (p j) r ε b ∧ x * n j < v1 γ n p j (ω, c)}
        ∂codeMeas (p j) (Mcode γ (p j)) ≤ ENNReal.ofReal (exp (-(Mcode γ (p j) : ℝ) * b)) := by
  set M := Mcode γ (p j)
  haveI := isProbabilityMeasure_shellUnif (p j)
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  set S : Set ((Noise (n j) (p j) 1 → ℝ) × (Fin M → Mat (p j) 1)) :=
    {z | z.1 ∈ radGood (n j) (p j) r ε b ∧ x * n j < v1 γ n p j z}
  have hS : MeasurableSet S :=
    ((measurableSet_radGood _ _ r ε b).preimage measurable_fst).inter
      (measurableSet_lt measurable_const (measurable_v1 j hn))
  have e1 : ∫⁻ c, gam (n j) (p j) 1 {ω | ω ∈ radGood (n j) (p j) r ε b ∧ x * n j < v1 γ n p j (ω, c)}
      ∂codeMeas (p j) M = ((gam (n j) (p j) 1).prod (codeMeas (p j) M)) S := by
    rw [Measure.prod_apply_symm hS]; rfl
  rw [e1, Measure.prod_apply hS]
  have hpt : ∀ ω, codeMeas (p j) M (Prod.mk ω ⁻¹' S) ≤ ENNReal.ofReal (exp (-(M : ℝ) * b)) := by
    intro ω
    by_cases hG : ω ∈ radGood (n j) (p j) r ε b
    · set B : Set (Mat (p j) 1) := {R | x * n j < √((n j : ℝ) * sqn (Xc ω * R))}
      set C : Set (Mat (p j) 1) := {R | |sqn (Xc ω * R) / n j - r| ≤ ε}
      have hsub : Prod.mk ω ⁻¹' S ⊆ Set.pi Set.univ fun _ => B := by
        intro c hc i _
        exact lt_of_lt_of_le hc.2 (v1_le j hn (ω, c) i)
      have hBm : MeasurableSet B :=
        measurableSet_lt measurable_const ((continuous_const.mul (continuous_sqn_Xc_mul.comp
          (continuous_const.prodMk continuous_id))).sqrt.measurable)
      have hCm : MeasurableSet C :=
        measurableSet_le (((continuous_sqn_Xc_mul.comp (continuous_const.prodMk continuous_id)).div_const
          _).sub continuous_const).abs.measurable measurable_const
      have hdisj : Disjoint B C := by
        rw [Set.disjoint_left]
        intro R hB hC
        simp only [B, C, Set.mem_setOf_eq] at hB hC
        have h1 : sqn (Xc ω * R) ≤ x ^ 2 * n j := by
          have := (abs_le.1 hC).2
          rw [div_sub' hn0.ne', div_le_iff₀ hn0] at this
          nlinarith
        have h2 : √((n j : ℝ) * sqn (Xc ω * R)) ≤ x * n j := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        linarith
      have hB1 : (shellUnif (p j)).real B ≤ 1 - b := by
        have hu := measureReal_union hdisj hCm (μ := shellUnif (p j))
        have hle : (shellUnif (p j)).real (B ∪ C) ≤ 1 := by
          calc (shellUnif (p j)).real (B ∪ C) ≤ (shellUnif (p j)).real Set.univ :=
                measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
            _ = 1 := by simp
        have hG' : b ≤ (shellUnif (p j)).real C := hG
        linarith
      have hb1 : 0 ≤ 1 - b := le_trans measureReal_nonneg hB1
      calc codeMeas (p j) M (Prod.mk ω ⁻¹' S) ≤ codeMeas (p j) M (Set.pi Set.univ fun _ => B) :=
            measure_mono hsub
        _ = ∏ _i : Fin M, shellUnif (p j) B := by unfold codeMeas; rw [Measure.pi_pi]
        _ = shellUnif (p j) B ^ M := by simp
        _ ≤ ENNReal.ofReal (1 - b) ^ M := by
            gcongr
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hB1
        _ = ENNReal.ofReal ((1 - b) ^ M) := (ENNReal.ofReal_pow hb1 M).symm
        _ ≤ ENNReal.ofReal (exp (-(M : ℝ) * b)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc (1 - b) ^ M ≤ exp (-b) ^ M := by
                  gcongr
                  linarith [Real.add_one_le_exp (-b)]
              _ = exp (-(M : ℝ) * b) := by rw [← Real.exp_nat_mul]; ring_nf
    · have : Prod.mk ω ⁻¹' S = ∅ := by
        ext c; simp only [S, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hG h.1
      rw [this, measure_empty]; exact bot_le
  calc ∫⁻ ω, codeMeas (p j) M (Prod.mk ω ⁻¹' S) ∂gam (n j) (p j) 1
      ≤ ∫⁻ _, ENNReal.ofReal (exp (-(M : ℝ) * b)) ∂gam (n j) (p j) 1 := lintegral_mono hpt
    _ = ENNReal.ofReal (exp (-(M : ℝ) * b)) := by rw [lintegral_const, measure_univ, mul_one]

lemma exp_mul_ge_two_mul {δ t : ℝ} (hδ : 0 < δ) (ht : 4 / δ ^ 2 ≤ t) : 2 * t ≤ exp (δ * t) := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hδ.le ht0)
  have h2 : 4 ≤ δ ^ 2 * t := by rwa [div_le_iff₀ (by positivity), mul_comm] at ht
  nlinarith

/-- **Upper tail of `prop:allcodes` (b)**, for almost every sequence of random codes. -/
lemma allcodes_b_upper (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) (hp_inj : Function.Injective p)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (code : ∀ j, Ω' → Fin (Mcode γ (p j)) → Mat (p j) 1) (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (Mcode γ (p j))) {x : ℝ} (hx : √(sq α γ) < x) :
    ∀ᵐ ω' ∂P, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | x < V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j} := by
  obtain ⟨hsI, hsγ, -⟩ := sq_spec hα hγ
  have hwm0 := wm_pos hα
  have hs0 : 0 ≤ sq α γ := le_trans hwm0.le hsI.1.le
  have hx0 : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hx
  have hsx : sq α γ < x ^ 2 := by
    have := Real.sq_sqrt hs0
    nlinarith [Real.sqrt_nonneg (sq α γ)]
  set r := (sq α γ + min (x ^ 2) 1) / 2
  have hmin : sq α γ < min (x ^ 2) 1 := lt_min hsx hsI.2
  have hr1 : sq α γ < r := by simp only [r]; linarith
  have hr2 : r < min (x ^ 2) 1 := by simp only [r]; linarith
  have hrx : r < x ^ 2 := lt_of_lt_of_le hr2 (min_le_left _ _)
  have hrI : r ∈ Ioo (wm α) (wp α) :=
    ⟨by linarith [hsI.1], by linarith [min_le_right (x ^ 2) 1, one_lt_wp hα]⟩
  have hIq := Iq_lt_of_gt_sq hα hγ (by linarith [min_le_right (x ^ 2) 1]) hr1
  set δ := (γ - Iq α r) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set ε := min (x ^ 2 - r) δ
  have hε : 0 < ε := lt_min (by linarith) hδ
  have hrε : r + ε ≤ x ^ 2 := by linarith [min_le_left (x ^ 2 - r) δ]
  have hIε : Iq α r + ε ≤ γ - δ := by
    have := min_le_right (x ^ 2 - r) δ
    simp only [δ] at this ⊢; linarith
  set b : ℕ → ℝ := fun j => exp (-(p j) * (Iq α r + ε))
  -- the code-dependent part
  set F : ∀ j, (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ≥0∞ := fun j c =>
    gam (n j) (p j) 1 {ω | ω ∈ radGood (n j) (p j) r ε (b j) ∧ x * n j < v1 γ n p j (ω, c)}
  have hFm : ∀ j, Measurable (F j) := by
    intro j
    have hS : MeasurableSet {z : (Noise (n j) (p j) 1 → ℝ) × (Fin (Mcode γ (p j)) → Mat (p j) 1) |
        z.1 ∈ radGood (n j) (p j) r ε (b j) ∧ x * n j < v1 γ n p j z} :=
      ((measurableSet_radGood _ _ r ε (b j)).preimage measurable_fst).inter
        (measurableSet_lt measurable_const (measurable_v1 j (hs.pos j).1))
    exact measurable_measure_prodMk_right hS
  set sj : ℕ → Set Ω' := fun j => {ω' | ENNReal.ofReal (exp (-(p j : ℝ))) ≤ F j (code j ω')}
  set cj : ℕ → ℝ := fun j => exp ((p j : ℝ) - Mcode γ (p j) * b j)
  have hPs : ∀ j, P (sj j) ≤ ENNReal.ofReal (cj j) := by
    intro j
    have hT : MeasurableSet {c | ENNReal.ofReal (exp (-(p j : ℝ))) ≤ F j c} :=
      measurableSet_le measurable_const (hFm j)
    have h1 : P (sj j) = codeMeas (p j) (Mcode γ (p j)) {c | ENNReal.ofReal (exp (-(p j : ℝ))) ≤ F j c} := by
      rw [← hcode j, Measure.map_apply_of_aemeasurable (hmeas j) hT]; rfl
    rw [h1]
    have hne : ENNReal.ofReal (exp (-(p j : ℝ))) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact exp_pos _
    refine (meas_ge_le_lintegral_div (hFm j).aemeasurable hne ENNReal.ofReal_ne_top).trans ?_
    calc (∫⁻ c, F j c ∂codeMeas (p j) (Mcode γ (p j))) / ENNReal.ofReal (exp (-(p j : ℝ)))
        ≤ ENNReal.ofReal (exp (-(Mcode γ (p j) : ℝ) * b j)) / ENNReal.ofReal (exp (-(p j : ℝ))) := by
          gcongr; exact upper_code_avg j (hs.pos j).1 hx0 hrε
      _ = ENNReal.ofReal (exp (-(Mcode γ (p j) : ℝ) * b j) / exp (-(p j : ℝ))) :=
          (ENNReal.ofReal_div_of_pos (exp_pos _)).symm
      _ = ENNReal.ofReal (cj j) := by
          congr 1; rw [← Real.exp_sub]; congr 1; ring
  -- summability
  have hsum : Summable cj := by
    have hg : Summable (fun j => exp (-(p j : ℝ))) := by
      have := (Real.summable_exp_neg_nat).comp_injective hp_inj
      simpa [Function.comp_def] using this
    refine Summable.of_norm_bounded_eventually_nat hg ?_
    have hev : ∀ᶠ j in atTop, 4 / δ ^ 2 ≤ (p j : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hs.tend).eventually (eventually_ge_atTop _)
    filter_upwards [hev] with j hj
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.2 ?_
    have hM : exp (γ * p j) ≤ Mcode γ (p j) := Nat.le_ceil _
    have hMb : exp (δ * p j) ≤ Mcode γ (p j) * b j := by
      have hb : exp (-(p j : ℝ) * (γ - δ)) ≤ b j := exp_le_exp.2 (by
        have : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
        nlinarith)
      calc exp (δ * p j) = exp (γ * p j) * exp (-(p j : ℝ) * (γ - δ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Mcode γ (p j) * b j := mul_le_mul hM hb (exp_pos _).le (by positivity)
    have := exp_mul_ge_two_mul hδ hj
    linarith
  have hfin : ∑' j, P (sj j) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (exp_pos _).le) hsum]
    exact ENNReal.ofReal_ne_top
  -- the noise-only part
  have hGc : Tendsto (fun j => (gam (n j) (p j) 1).real (radGood (n j) (p j) r ε (b j))ᶜ) atTop (𝓝 0) :=
    qrad_gam_event hα hs hrI ε hε
  filter_upwards [ae_eventually_notMem hfin] with ω' hω'
  have hexp : Tendsto (fun j => exp (-(p j : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hs.tend)
  refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ (by simpa using hGc.add hexp)
  filter_upwards [hω'] with j hj
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
  simp only [sj, Set.mem_setOf_eq, not_le] at hj
  have hFr : (gam (n j) (p j) 1).real {ω | ω ∈ radGood (n j) (p j) r ε (b j) ∧
      x * n j < v1 γ n p j (ω, code j ω')} ≤ exp (-(p j : ℝ)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hj.le
  have hsub : {ω | x < V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j} ⊆
      (radGood (n j) (p j) r ε (b j))ᶜ ∪
        {ω | ω ∈ radGood (n j) (p j) r ε (b j) ∧ x * n j < v1 γ n p j (ω, code j ω')} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, lt_div_iff₀ hn0] at hω
    by_cases hg : ω ∈ radGood (n j) (p j) r ε (b j)
    · exact Or.inr ⟨hg, hω⟩
    · exact Or.inl hg
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by gcongr

/-- **`prop:allcodes`** (b). If the codes are random, `M = ⌈e^{γp}⌉` i.i.d. uniform codewords for each `p`, then
for almost every realisation of the sequence of codes, `V₁/n → √s_q` in probability and in `L¹`. -/
theorem prop_allcodes_b (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hp_inj : Function.Injective p) {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (code : ∀ j, Ω' → Fin (Mcode γ (p j)) → Mat (p j) 1)
    (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (Mcode γ (p j))) :
    ∀ᵐ ω' ∂P,
      ConvProb (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j) (√(sq α γ)) ∧
      ConvL1 (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j) (√(sq α γ)) := by
  have hup : ∀ᵐ ω' ∂P, ∀ q : ℚ, √(sq α γ) < q → ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | (q : ℝ) < V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j} := by
    rw [ae_all_iff]; intro q
    by_cases hq : √(sq α γ) < q
    · filter_upwards [allcodes_b_upper hα hγ hs hp_inj P code hmeas hcode hq] with ω' h using fun _ => h
    · exact ae_of_all _ fun _ h => absurd h hq
  have hsh : ∀ᵐ ω' ∂P, ∀ j i, code j ω' i ∈ shell (p j) one1 (m := p j) := by
    rw [ae_all_iff]; intro j
    have h1 := ae_code_shell' (M := Mcode γ (p j)) (hs.pos j).2
    rw [← hcode j] at h1
    exact ae_of_ae_map (hmeas j) h1
  filter_upwards [hup, hsh] with ω' hu hc
  have hfix : FixedCodes α γ n p (fun j => Mcode γ (p j)) (fun j => code j ω') :=
    ⟨hα, hγ, hs, fun j => Mcode_pos γ _, hc, PureCode.log_Mcode_rate hγ hs.tend⟩
  set Y : ∀ j, (Noise (n j) (p j) 1 → ℝ) → ℝ := fun j ω => V1 (shell (n j) one1) (range (code j ω')) 0 ω / n j
  have hP : ConvProb (fun j => gam (n j) (p j) 1) Y (√(sq α γ)) := by
    refine convProb_of_tails (fun x hx => ?_) (fun x hx => ?_)
    · have h1 := allcodes_a_prob hfix (sub_pos.2 hx)
      have heq : ∀ j, {ω | Y j ω ≤ x} =
          {ω | V1 (shell (n j) one1) (range (code j ω')) 0 ω ≤ (√(sq α γ) - (√(sq α γ) - x)) * n j} := by
        intro j; ext ω
        have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
        simp only [Y, Set.mem_setOf_eq, sub_sub_cancel, div_le_iff₀ hn0]
      unfold ProbTo0; simp_rw [heq]; exact h1
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
      exact squeeze_zero (fun _ => measureReal_nonneg)
        (fun j => measureReal_mono (fun ω hω => lt_trans hq2 hω) (measure_ne_top _ _)) (hu q hq1)
  refine ⟨hP, ?_⟩
  set i0 : ∀ j, Fin (Mcode γ (p j)) := fun j => ⟨0, Mcode_pos γ (p j)⟩
  set U : ∀ j, (Noise (n j) (p j) 1 → ℝ) → ℝ := fun j ω => √(sqn (Xc ω * code j ω' (i0 j)) / n j)
  have hsq : ∀ j, Integrable (fun ω => sqn (Xc ω * code j ω' (i0 j))) (gam (n j) (p j) 1) ∧
      ∫ ω, sqn (Xc ω * code j ω' (i0 j)) ∂(gam (n j) (p j) 1) = n j :=
    fun j => sqn_Xc_code (hs.pos j).2 (hc j (i0 j))
  have hU2eq : ∀ j ω, U j ω ^ 2 = sqn (Xc ω * code j ω' (i0 j)) / n j := fun j ω =>
    Real.sq_sqrt (div_nonneg (frob_self_nonneg _) (Nat.cast_nonneg _))
  have hUm : ∀ j, Measurable (U j) := fun j =>
    ((continuous_sqn_Xc_mul.comp (continuous_id.prodMk continuous_const)).div_const _).sqrt.measurable
  refine convL1_of_dom (U := U) (C2 := 1) hP (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) ?_
  · exact (slice_v1 j (hs.pos j).1 (hs.pos j).2 (hc j)).2.1.div_const _
  · refine Integrable.mono' ((integrable_const (1 : ℝ)).add ((hsq j).1.div_const (n j : ℝ))) (hUm j).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h0 : 0 ≤ sqn (Xc ω * code j ω' (i0 j)) / n j := div_nonneg (frob_self_nonneg _) (Nat.cast_nonneg _)
    have := Real.sq_sqrt h0
    show √(sqn (Xc ω * code j ω' (i0 j)) / n j) ≤ 1 + sqn (Xc ω * code j ω' (i0 j)) / n j
    nlinarith [Real.sqrt_nonneg (sqn (Xc ω * code j ω' (i0 j)) / n j),
      sq_nonneg (√(sqn (Xc ω * code j ω' (i0 j)) / n j) - 1 / 2)]
  · simp_rw [hU2eq]; exact (hsq j).1.div_const _
  · refine ae_of_all _ fun ω => ?_
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hv0 := v1_nonneg j (hs.pos j).1 (ω, code j ω')
    have hv := v1_le j (hs.pos j).1 (ω, code j ω') (i0 j)
    have hY : Y j ω = v1 γ n p j (ω, code j ω') / n j := rfl
    rw [hY, abs_of_nonneg (div_nonneg hv0 hn0.le), div_le_iff₀ hn0]
    refine hv.trans (le_of_eq ?_)
    simp only [U]
    rw [show (n j : ℝ) * sqn (Xc ω * code j ω' (i0 j)) = (n j) ^ 2 * (sqn (Xc ω * code j ω' (i0 j)) / n j) by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le, mul_comm]
  · refine Eventually.of_forall fun j => le_of_eq ?_
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    simp_rw [hU2eq]
    rw [integral_div, (hsq j).2, div_self hn0.ne']

end PartB

end GaussianComparison.Limit
