/-
Paper III, `sec:secmom`: identifying the limit by a second moment (`thm:secmom`, `cor:secmom`, `cor:restricted`,
`prop:fixedcode`).

**Status: proved.** `thm_secmom`, `cor_secmom`, `cor_secmompos`, `cor_restricted_finite`, `cor_restricted`,
`prop_fixedcode_a` and `prop_fixedcode_b` are proved (the latter from the overlap law of `Limit/Overlap.lean`,
Markov's inequality and Borel–Cantelli).

Formulation.
* *Exponential rates.* `x_FM = sup {x : limsup (1/n) log N_n(xn) < 0}` is written with `N_n(xn) ≤ e^{cn}`
  eventually, for some `c < 0` (so that `N_n = 0` is allowed). `D(x) = limsup D_n(x) ≤ D₀` is written as: eventually
  `N_n(xn) > 0` and `D_n(x) ≤ D₀ + ε`. The bound `limsup E V₁/n ≤ inf_x [x + √(2cD(x))]` of `cor:secmom` (b) is
  stated for each `x` and each such `D₀`, which is equivalent.
* *Events measurable with respect to `X`* (`cor:restricted`) are sets of values of `X`.
* *Codes for different `p` may be dependent* (`prop:fixedcode` (b)): one probability space carries the whole sequence
  of codes, each with the law of `M` i.i.d. uniform codewords; the conclusion holds for almost every sequence. The
  sizes `p_j` are distinct (`Function.Injective p`, one code for each `p`, as in the paper), and each `code j` is
  a.e.-measurable. Without distinct sizes the statement is false: `Sizes` lets a value of `p` repeat arbitrarily
  (finitely) often, and with independent codes a fixed-`p` event of positive probability (all codewords in one cap,
  making `T_p` large) then occurs infinitely often.
-/
import GaussianComparison.Limit.Overlap

open Finset Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-- The setting of `sec:secmom`: `I_L ⊆ 𝕊_L` compact non-empty, `I_R = {R_1, …, R_M} ⊆ 𝕊_R`, `f` deterministic and
bounded. -/
structure SecMomSetting {n p k M : ℕ} (QL QR : Matrix (Fin k) (Fin k) ℝ) (SL : Set (Mat n k))
    (Rf : Fin M → Mat p k) (f : Mat n k → Mat p k → ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  hM : 0 < M
  hQL : QL.PosSemidef
  hQR : QR.PosSemidef
  cpt : IsCompact SL
  ne : SL.Nonempty
  sub : SL ⊆ shell n QL
  hR : ∀ i, Rf i ∈ shell p QR
  bdd : ∃ C, ∀ L ∈ SL, ∀ i, |f L (Rf i)| ≤ C

/-! ### Helpers for `thm:secmom`, `cor:secmom`, and `cor:restricted` -/

lemma V1_eq_sInf_range {n p k M : ℕ} (SL : Set (Mat n k)) (Rf : Fin M → Mat p k)
    (f : Mat n k → Mat p k → ℝ) (ω : Noise n p k → ℝ) :
    V1 SL (range Rf) f ω = sInf (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω * Rf i)) := by
  simp only [V1, Vt, mmSet]
  congr 1
  rw [← Set.range_comp]
  congr 1; funext i
  simp only [Function.comp_def, supSet, Hc, sub_self, sqrt_zero, zero_mul, add_zero, sqrt_one, one_mul, PhiR]
  congr 1
  refine Set.image_congr fun L _ => ?_
  simp only [Zc, Xc, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]

lemma measurable_PhiR_Xc {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) (i : Fin M) :
    Measurable (fun ω : Noise n p k → ℝ => PhiR SL f (Rf i) (Xc ω * Rf i)) := by
  obtain ⟨C, hC⟩ := h.bdd
  have hPhi_lsc : LowerSemicontinuous (PhiR SL f (Rf i)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    have hpre : PhiR SL f (Rf i) ⁻¹' Set.Ioi a =
        ⋃ L ∈ SL, {y : Mat n k | a < trace (Lᵀ * y) + f L (Rf i)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, PhiR]
      rw [lt_csSup_iff (bddAbove_inner_shell h.sub (fun L hL => hC L hL i) y) (h.ne.image _)]
      constructor
      · rintro ⟨_, ⟨L, hL, rfl⟩, ha⟩; exact ⟨L, hL, ha⟩
      · rintro ⟨L, hL, ha⟩; exact ⟨trace (Lᵀ * y) + f L (Rf i), ⟨L, hL, rfl⟩, ha⟩
    rw [hpre]
    refine isOpen_biUnion fun L _ => ?_
    have hcont : Continuous (fun y : Mat n k => trace (Lᵀ * y) + f L (Rf i)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
    exact isOpen_lt continuous_const hcont
  have hc : Continuous (fun ω : Noise n p k → ℝ => Xc ω * Rf i) := by
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
  exact hPhi_lsc.measurable.comp hc.measurable

lemma prob_V1_le_Nn {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) (x : ℝ) :
    (gam n p k).real {ω | V1 SL (range Rf) f ω ≤ x} ≤ Nn SL Rf f x := by
  have : Nonempty (Fin M) := ⟨⟨0, h.hM⟩⟩
  have hsub : {ω | V1 SL (range Rf) f ω ≤ x} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin M)), {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, V1_eq_sInf_range] at hω
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin M => PhiR SL f (Rf i) (Xc ω * Rf i)) Finset.univ_nonempty
    have hle : PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x :=
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j))).trans hω
    exact Set.mem_biUnion (Finset.mem_univ i) hle
  calc (gam n p k).real {ω | V1 SL (range Rf) f ω ≤ x}
      ≤ (gam n p k).real (⋃ i ∈ (Finset.univ : Finset (Fin M)),
          {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin M, (gam n p k).real {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x} :=
        measureReal_biUnion_finset_le _ _
    _ = Nn SL Rf f x := rfl

lemma sq_integral_mul_le' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha2 : Integrable (fun x => a x ^ 2) μ) (hb2 : Integrable (fun x => b x ^ 2) μ)
    (hab : Integrable (fun x => a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, a x ^ 2 ∂μ) - 2 * t * (∫ x, a x * b x ∂μ) + (∫ x, b x ^ 2 ∂μ) := fun t => by
    have hnn : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hfun : (fun x => (t * a x - b x) ^ 2) =
        fun x => (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) + b x ^ 2 := by ext x; ring
    rw [hfun,
      integral_add (f := fun x => t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) (g := fun x => b x ^ 2)
        ((ha2.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))) hb2,
      integral_sub (f := fun x => t ^ 2 * a x ^ 2) (g := fun x => 2 * t * (a x * b x))
        (ha2.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  set A := ∫ x, a x ^ 2 ∂μ
  set B := ∫ x, a x * b x ∂μ
  set C := ∫ x, b x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  rcases hA.lt_or_eq with hAp | hA0
  · have h := hq (B / A)
    have heq : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp; ring
    rw [heq] at h
    have h1 : B ^ 2 / A ≤ C := by linarith
    have h2 : B ^ 2 ≤ C * A := (div_le_iff₀ hAp).1 h1
    linarith
  · rw [← hA0, zero_mul]
    by_contra hlt
    push Not at hlt
    have hBne : B ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hlt; exact lt_irrefl _ hlt
    have h := hq ((C + 1) / (2 * B))
    rw [← hA0, mul_zero, zero_sub] at h
    have heq : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
    linarith

/-- Paley–Zygmund + Gaussian concentration: for any measurable witness events `A i ⊆ {V₁ ≤ x}`,
if `N₁ = Σ_i P(A_i) > 0` and `S₁ = Σ_{i,j} P(A_i ∩ A_j)`, then `E V₁ ≤ x + √(2cn log(S₁/N₁²))`. -/
private lemma expect_V1_le_of_count {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    (A : Fin M → Set (Noise n p k → ℝ)) (hAm : ∀ i, MeasurableSet (A i)) (x : ℝ)
    (hwit : ∀ i ω, ω ∈ A i → V1 SL (range Rf) f ω ≤ x)
    (hNpos : 0 < ∑ i : Fin M, (gam n p k).real (A i)) :
    ∫ ω, V1 SL (range Rf) f ω ∂gam n p k ≤
      x + √(2 * (trace QL * trace QR) * n *
        log ((∑ i : Fin M, ∑ i' : Fin M, (gam n p k).real (A i ∩ A i')) /
          (∑ i : Fin M, (gam n p k).real (A i)) ^ 2)) := by
  set γ := gam n p k
  set c := trace QL * trace QR
  set V := V1 SL (range Rf) f
  set EV := ∫ ω, V ω ∂γ
  set N1 := ∑ i : Fin M, γ.real (A i)
  set S1 := ∑ i : Fin M, ∑ i' : Fin M, γ.real (A i ∩ A i')
  have hlip := V1_lipschitz h.hn h.hp h.hM h.ne h.sub h.hR h.bdd
  have hc0 : 0 ≤ c := hlip.1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
  have hconc := GaussianComparison.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg (c * n)) hlip.2
  have hVc : Continuous V := hconc.1
  set B := {ω | V ω ≤ x}
  have hBm : MeasurableSet B := measurableSet_le hVc.measurable measurable_const
  -- Paley–Zygmund via Cauchy–Schwarz on N_cnt = Σ_i 1_{A_i}
  set Ncnt : (Noise n p k → ℝ) → ℝ := fun ω => ∑ i : Fin M, Set.indicator (A i) (fun _ => (1 : ℝ)) ω
  have hind_int : ∀ (S : Set (Noise n p k → ℝ)), MeasurableSet S →
      Integrable (Set.indicator S (fun _ => (1 : ℝ))) γ := fun S hSm =>
    (integrable_const (1 : ℝ)).indicator hSm
  have hNcnt_int : Integrable Ncnt γ := integrable_finsetSum _ fun i _ => hind_int (A i) (hAm i)
  have hNcnt_sq_eq : ∀ ω, Ncnt ω ^ 2 =
      ∑ i : Fin M, ∑ i' : Fin M, Set.indicator (A i ∩ A i') (fun _ => (1 : ℝ)) ω := fun ω => by
    show (∑ i : Fin M, Set.indicator (A i) (fun _ => (1 : ℝ)) ω) ^ 2 = _
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h1 : ω ∈ A i <;> by_cases h2 : ω ∈ A i' <;> simp [h1, h2]
  have hNcnt_sq_int : Integrable (fun ω => Ncnt ω ^ 2) γ := by
    simp_rw [hNcnt_sq_eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      hind_int (A i ∩ A i') ((hAm i).inter (hAm i'))
  have hEN : ∫ ω, Ncnt ω ∂γ = N1 := by
    simp only [Ncnt, N1]
    rw [integral_finsetSum _ fun i _ => hind_int (A i) (hAm i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (hAm i), smul_eq_mul, mul_one]
  have hES : ∫ ω, Ncnt ω ^ 2 ∂γ = S1 := by
    simp_rw [hNcnt_sq_eq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      hind_int (A i ∩ A i') ((hAm i).inter (hAm i'))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => hind_int (A i ∩ A i') ((hAm i).inter (hAm i'))]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) ((hAm i).inter (hAm i')), smul_eq_mul, mul_one]
  have hmul_eq : ∀ ω, Ncnt ω * Set.indicator B (fun _ => (1 : ℝ)) ω = Ncnt ω := fun ω => by
    by_cases hB : ω ∈ B
    · simp [hB]
    · simp only [Set.indicator_of_notMem hB, mul_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hni : ω ∉ A i := fun hi => hB (hwit i ω hi)
      simp [hni]
  have hBsq_eq : (fun ω => (Set.indicator B (fun _ => (1 : ℝ)) ω) ^ 2) =
      Set.indicator B (fun _ => (1 : ℝ)) := by
    ext ω; by_cases hB : ω ∈ B <;> simp [hB]
  have hcs : N1 ^ 2 ≤ S1 * γ.real B := by
    have h := sq_integral_mul_le' (μ := γ) (a := Ncnt) (b := Set.indicator B (fun _ => (1 : ℝ)))
      hNcnt_sq_int (by rw [hBsq_eq]; exact hind_int B hBm)
      (by simp_rw [hmul_eq]; exact hNcnt_int)
    simp_rw [hmul_eq, hBsq_eq] at h
    rw [hEN, hES, MeasureTheory.integral_indicator_const (1 : ℝ) hBm, smul_eq_mul, mul_one] at h
    exact h
  have hS1_pos : 0 < S1 := by
    by_contra hle
    push Not at hle
    have hS0 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have : S1 = 0 := le_antisymm hle hS0
    rw [this, zero_mul] at hcs
    nlinarith [sq_pos_of_pos hNpos]
  have hPB_ge : N1 ^ 2 / S1 ≤ γ.real B := (div_le_iff₀ hS1_pos).2 (by linarith)
  -- Compare with Gaussian concentration lower tail
  set u := EV - x
  rcases le_or_gt u 0 with hu | hu
  · linarith [sqrt_nonneg (2 * c * n * log (S1 / N1 ^ 2))]
  · rcases hc0.lt_or_eq with hcp | hc0'
    · have htail := (hconc.2.2 u hu.le).2
      have hsq : 2 * √(c * n) ^ 2 = 2 * c * n := by rw [sq_sqrt (mul_nonneg hcp.le hn0.le)]; ring
      rw [hsq] at htail
      have hB_eq : B = {ω | V ω - EV ≤ -u} := by
        ext ω; simp only [B, u, Set.mem_ofPred_eq]; constructor <;> intro h' <;> linarith
      rw [← hB_eq] at htail
      have hle_exp : N1 ^ 2 / S1 ≤ exp (-u ^ 2 / (2 * c * n)) := hPB_ge.trans htail
      have hlog := log_le_log (div_pos (sq_pos_of_pos hNpos) hS1_pos) hle_exp
      rw [log_exp] at hlog
      have hlog_inv : log (N1 ^ 2 / S1) = -log (S1 / N1 ^ 2) := by
        rw [← inv_div, log_inv]
      rw [hlog_inv, neg_div] at hlog
      have h2cn : 0 < 2 * c * n := by positivity
      have hu2 : u ^ 2 ≤ 2 * c * n * log (S1 / N1 ^ 2) := by
        have h1 : u ^ 2 / (2 * c * n) ≤ log (S1 / N1 ^ 2) := by linarith
        have h2 := (div_le_iff₀ h2cn).1 h1
        linarith
      have hu_le : u ≤ √(2 * c * n * log (S1 / N1 ^ 2)) := by
        rw [← sqrt_sq hu.le]
        exact sqrt_le_sqrt hu2
      linarith
    · -- c = 0: V is constant, so V ω = EV > x everywhere, contradicting γ.real B > 0
      have hconst : ∀ ω, V ω = V 0 := fun ω => by
        have h1 := hlip.2 ω 0
        rw [show trace QL * trace QR = 0 from hc0'.symm, zero_mul, sqrt_zero, zero_mul] at h1
        linarith [abs_nonpos_iff.1 h1]
      have hEV0 : EV = V 0 := by simp [EV, hconst]
      have hempty : B = ∅ := by
        ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hconst ω, ← hEV0]
        linarith
      rw [hempty, measureReal_empty] at hPB_ge
      linarith [div_pos (sq_pos_of_pos hNpos) hS1_pos]

/-- **`thm:secmom`** (first and second moment with concentration). With `c = tr Q_L tr Q_R`, for every `n`, `x`:
(i) `P(V₁ − E V₁ ≥ u) ≤ e^{−u²/(2cn)}` and `P(V₁ − E V₁ ≤ −u) ≤ e^{−u²/(2cn)}`, `u ≥ 0`;
(ii) if `N_n(x) ≤ ½`, then `E V₁ ≥ x − √(2cn log 2)`;
(iii) if `N_n(x) > 0`, then `E V₁ ≤ x + √(2cn log(S_n(x)/N_n(x)²))`. -/
theorem thm_secmom {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)} {Rf : Fin M → Mat p k}
    {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f) :
    let c := trace QL * trace QR
    let V := V1 SL (range Rf) f
    let EV := ∫ ω, V ω ∂gam n p k
    (∀ u ≥ 0, (gam n p k).real {ω | u ≤ V ω - EV} ≤ exp (-u ^ 2 / (2 * c * n)) ∧
      (gam n p k).real {ω | V ω - EV ≤ -u} ≤ exp (-u ^ 2 / (2 * c * n))) ∧
    (∀ x, Nn SL Rf f x ≤ 1 / 2 → x - √(2 * c * n * log 2) ≤ EV) ∧
    (∀ x, 0 < Nn SL Rf f x → EV ≤ x + √(2 * c * n * log (Sn SL Rf f x / Nn SL Rf f x ^ 2))) := by
  set γ := gam n p k
  set c := trace QL * trace QR
  set V := V1 SL (range Rf) f
  set EV := ∫ ω, V ω ∂γ
  have hlip := V1_lipschitz h.hn h.hp h.hM h.ne h.sub h.hR h.bdd
  have hc0 : 0 ≤ c := hlip.1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
  have hconc := GaussianComparison.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg (c * n)) hlip.2
  have hsq : 2 * √(c * n) ^ 2 = 2 * c * n := by rw [sq_sqrt (mul_nonneg hc0 hn0.le)]; ring
  have hpart1 : ∀ u ≥ 0, γ.real {ω | u ≤ V ω - EV} ≤ exp (-u ^ 2 / (2 * c * n)) ∧
      γ.real {ω | V ω - EV ≤ -u} ≤ exp (-u ^ 2 / (2 * c * n)) := fun u hu => by
    have ht := hconc.2.2 u hu
    rwa [hsq] at ht
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part (ii)
    intro x hx
    have hle_half : γ.real {ω | V ω ≤ x} ≤ 1 / 2 := (prob_V1_le_Nn h x).trans hx
    have hBm : MeasurableSet {ω | V ω ≤ x} := measurableSet_le hconc.1.measurable measurable_const
    have hgt_half : 1 / 2 ≤ γ.real {ω | x < V ω} := by
      have hcompl : {ω | x < V ω} = {ω | V ω ≤ x}ᶜ := by ext ω; simp
      rw [hcompl, probReal_compl_eq_one_sub hBm]
      linarith
    by_contra hlt
    push Not at hlt
    set u := x - EV
    have hu : √(2 * c * n * log 2) < u := by linarith
    have hu0 : 0 < u := lt_of_le_of_lt (sqrt_nonneg _) hu
    rcases hc0.lt_or_eq with hcp | hc0'
    · have h2cn : 0 < 2 * c * n := by positivity
      have hu2 : 2 * c * n * log 2 < u ^ 2 := by
        have h1 : √(2 * c * n * log 2) ^ 2 < u ^ 2 :=
          pow_lt_pow_left₀ hu (sqrt_nonneg _) two_ne_zero
        rwa [sq_sqrt (by positivity)] at h1
      have hexp : exp (-u ^ 2 / (2 * c * n)) < 1 / 2 := by
        have h1 : -u ^ 2 / (2 * c * n) < -log 2 := by
          rw [div_lt_iff₀ h2cn]; linarith
        calc exp (-u ^ 2 / (2 * c * n)) < exp (-log 2) := exp_lt_exp.2 h1
          _ = 1 / 2 := by rw [exp_neg, exp_log two_pos, one_div]
      have hsub : {ω | x < V ω} ⊆ {ω | u ≤ V ω - EV} := fun ω (hω : x < V ω) => by
        show u ≤ V ω - EV; linarith
      have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans (hpart1 u hu0.le).1
      linarith
    · have hconst : ∀ ω, V ω = V 0 := fun ω => by
        have h1 := hlip.2 ω 0
        rw [show trace QL * trace QR = 0 from hc0'.symm, zero_mul, sqrt_zero, zero_mul] at h1
        linarith [abs_nonpos_iff.1 h1]
      have hEV0 : EV = V 0 := by simp [EV, hconst]
      have hempty : {ω | x < V ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hconst ω, ← hEV0]
        linarith
      rw [hempty, measureReal_empty] at hgt_half
      norm_num at hgt_half
  · -- Part (iii)
    intro x hx
    have hA_meas : ∀ i : Fin M, MeasurableSet {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x} := fun i =>
      measurableSet_le (measurable_PhiR_Xc h i) measurable_const
    have hwit : ∀ i ω, PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x → V1 SL (range Rf) f ω ≤ x := fun i ω hi => by
      rw [V1_eq_sInf_range]
      exact (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩).trans hi
    exact expect_V1_le_of_count h (fun i => {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x}) hA_meas x hwit hx

/-- A sequence of problems as in `thm:secmom`, with fixed `k`, `Q_L`, `Q_R` and `α > 0`. -/
structure SecMomSeq (k : ℕ) (α : ℝ) (QL QR : Matrix (Fin k) (Fin k) ℝ) (n p M : ℕ → ℕ)
    (SL : ∀ j, Set (Mat (n j) k)) (Rf : ∀ j, Fin (M j) → Mat (p j) k) (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ) :
    Prop where
  hα : 0 < α
  sizes : Sizes α n p
  setting : ∀ j, SecMomSetting QL QR (SL j) (Rf j) (f j)

/-- `x_FM = sup {x : limsup (1/n) log N_n(xn) < 0}`. -/
def xFMseq {k : ℕ} {n p M : ℕ → ℕ} (SL : ∀ j, Set (Mat (n j) k)) (Rf : ∀ j, Fin (M j) → Mat (p j) k)
    (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ) : ℝ :=
  sSup {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)}

/-- `D_n(x) = (1/n) log(S_n(xn)/N_n(xn)²)` (used where `N_n(xn) > 0`). -/
def Dn {n p k M : ℕ} (SL : Set (Mat n k)) (Rf : Fin M → Mat p k) (f : Mat n k → Mat p k → ℝ) (x : ℝ) : ℝ :=
  log (Sn SL Rf f (x * n) / Nn SL Rf f (x * n) ^ 2) / n

/-- `limsup_n D_n(x) ≤ D₀` (with `N_n(xn) > 0` eventually). -/
def DLe {k : ℕ} {n p M : ℕ → ℕ} (SL : ∀ j, Set (Mat (n j) k)) (Rf : ∀ j, Fin (M j) → Mat (p j) k)
    (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ) (x D₀ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, 0 < Nn (SL j) (Rf j) (f j) (x * n j) ∧ Dn (SL j) (Rf j) (f j) x ≤ D₀ + ε

/-- **`cor:secmom`** (identification under a two-replica condition), for `x_FM` finite (the set defining it is
non-empty and bounded above).
(a) `liminf E V₁/n ≥ x_FM` and `P(V₁ ≤ (x_FM − η)n) → 0`;
(b) `limsup E V₁/n ≤ x + √(2cD₀)` whenever `D(x) ≤ D₀`;
(c) if `D(x) → 0` as `x ↓ x_FM`, then `E V₁/n → x_FM` and `V₁/n → x_FM` in probability; if moreover
`max |f| ≤ C_f n`, then `limsup (E V₁ − E V₀⁰)/n ≤ 0`. -/
lemma tendsto_n_atTop {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) :
    Tendsto (fun j => (n j : ℝ)) atTop atTop := by
  have hpR : Tendsto (fun j => (p j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.tend
  have hmul : Tendsto (fun j => ((n j : ℝ) / p j) * p j) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop hα hs.ratio hpR
  refine hmul.congr' (Filter.Eventually.of_forall fun j => ?_)
  have hp0 : (p j : ℝ) ≠ 0 := (Nat.cast_pos.2 (hs.pos j).2).ne'
  exact div_mul_cancel₀ _ hp0

private lemma Nn_mono {n p k M : ℕ} (SL : Set (Mat n k)) (Rf : Fin M → Mat p k)
    (f : Mat n k → Mat p k → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    Nn SL Rf f x ≤ Nn SL Rf f y :=
  Finset.sum_le_sum fun i _ =>
    measureReal_mono (fun ω (hω : PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x) => hω.trans hxy) (measure_ne_top _ _)

private lemma sqrt_mul_div_eq {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    √(a * b * x) / b = √(a * (x / b)) := by
  by_cases hx : 0 ≤ x
  · calc √(a * b * x) / b = √(a * b * x) / √(b ^ 2) := by rw [sqrt_sq hb.le]
      _ = √((a * b * x) / b ^ 2) := (sqrt_div (by positivity) _).symm
      _ = √(a * (x / b)) := by congr 1; field_simp [hb.ne']
  · push Not at hx
    rw [sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le), zero_div,
      sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (div_nonpos_of_nonpos_of_nonneg hx.le hb.le))]

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : a < 0) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun j => exp (a * u j)) atTop (𝓝 0) := by
  have hpos : Tendsto (fun j => (-a) * u j) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.2 ha) hu
  have hneg : Tendsto (fun j => a * u j) atTop atBot := by
    have h1 := Filter.tendsto_neg_atTop_atBot.comp hpos
    exact h1.congr fun j => by simp only [Function.comp_def]; ring
  exact Real.tendsto_exp_atBot.comp hneg

theorem cor_secmom {k : ℕ} {α : ℝ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {n p M : ℕ → ℕ}
    {SL : ∀ j, Set (Mat (n j) k)} {Rf : ∀ j, Fin (M j) → Mat (p j) k} {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (h : SecMomSeq k α QL QR n p M SL Rf f)
    (hfin : BddAbove {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)} ∧
      {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)}.Nonempty) :
    let c := trace QL * trace QR
    let x₀ := xFMseq SL Rf f
    let EV := fun j => (∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j
    (LiminfGe EV x₀ ∧ ∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) k)
        fun j => {ω | V1 (SL j) (range (Rf j)) (f j) ω ≤ (x₀ - η) * n j}) ∧
    (∀ x D₀, 0 ≤ D₀ → DLe SL Rf f x D₀ → LimsupLe EV (x + √(2 * c * D₀))) ∧
    ((∀ ε > 0, ∀ δ > 0, ∃ x ∈ Ioo x₀ (x₀ + δ), DLe SL Rf f x ε) →
      Tendsto EV atTop (𝓝 x₀) ∧
      ConvProb (fun j => gam (n j) (p j) k) (fun j ω => V1 (SL j) (range (Rf j)) (f j) ω / n j) x₀ ∧
      ∀ (Cf : ℝ) (Bh : Matrix (Fin k) (Fin k) ℝ), Bh * Bhᵀ = QR →
        (∀ j, ∀ L ∈ SL j, ∀ i, |f j L (Rf j i)| ≤ Cf * n j) →
        LimsupLe (fun j => ((∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) -
          ∫ ω, V0 0 Bh (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) 0) := by
  set c := trace QL * trace QR
  set x₀ := xFMseq SL Rf f
  set EV := fun j => (∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j
  have hc0 : 0 ≤ c :=
    (V1_lipschitz (h.setting 0).hn (h.setting 0).hp (h.setting 0).hM (h.setting 0).ne
      (h.setting 0).sub (h.setting 0).hR (h.setting 0).bdd).1
  have hn_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_n_atTop h.hα h.sizes
  -- Helper: for any x < x₀, Nn (x * n j) → 0
  have hNn_zero : ∀ x < x₀, Tendsto (fun j => Nn (SL j) (Rf j) (f j) (x * n j)) atTop (𝓝 0) := fun x hx => by
    obtain ⟨y, ⟨cexp, hcexp, hev⟩, hxy⟩ := (lt_csSup_iff hfin.1 hfin.2).1 hx
    have hexp0 : Tendsto (fun j => exp (cexp * n j)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_atTop hcexp hn_top
    refine squeeze_zero' (Filter.Eventually.of_forall fun j => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
      ?_ hexp0
    filter_upwards [hev] with j hj
    exact (Nn_mono _ _ _ (mul_le_mul_of_nonneg_right hxy.le (Nat.cast_nonneg _))).trans hj
  -- Part (a)
  have hpart_a : LiminfGe EV x₀ ∧ ∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) k)
      fun j => {ω | V1 (SL j) (range (Rf j)) (f j) ω ≤ (x₀ - η) * n j} := by
    constructor
    · intro ε hε
      have hN0 := hNn_zero (x₀ - ε / 2) (by linarith)
      have hev1 : ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) ((x₀ - ε / 2) * n j) ≤ 1 / 2 :=
        hN0.eventually (ge_mem_nhds (by norm_num))
      have hsqrt0 : Tendsto (fun j => √(2 * c * log 2 / n j)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => 2 * c * log 2 / (n j : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hn_top
        have h2 := (continuous_sqrt.tendsto 0).comp h1
        simpa [Function.comp_def] using h2
      have hev2 : ∀ᶠ j in atTop, √(2 * c * log 2 / n j) ≤ ε / 2 :=
        hsqrt0.eventually (ge_mem_nhds (by positivity))
      filter_upwards [hev1, hev2] with j hj1 hj2
      have hthm := (thm_secmom (h.setting j)).2.1 ((x₀ - ε / 2) * n j) hj1
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.setting j).hn
      have hdiv : (x₀ - ε / 2) - √(2 * c * log 2 / n j) ≤ EV j := by
        have h1 := div_le_div_of_nonneg_right hthm hn0.le
        rw [sub_div, mul_div_cancel_right₀ _ hn0.ne'] at h1
        have h2 : √(2 * c * (n j : ℝ) * log 2) / n j = √(2 * c * log 2 / n j) := by
          rw [sqrt_mul_div_eq (by positivity) hn0]; congr 1; ring
        rwa [h2] at h1
      linarith
    · intro η hη
      have hN0 := hNn_zero (x₀ - η) (by linarith)
      exact squeeze_zero (fun _ => measureReal_nonneg) (fun j => prob_V1_le_Nn (h.setting j) _) hN0
  -- Part (b)
  have hpart_b : ∀ x D₀, 0 ≤ D₀ → DLe SL Rf f x D₀ → LimsupLe EV (x + √(2 * c * D₀)) := by
    intro x D₀ hD0 hD ε hε
    have hcont : ContinuousAt (fun t => √(2 * c * t)) D₀ :=
      (continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_le⟩ := hcont ε hε
    have hev := hD (δ / 2) (by positivity)
    filter_upwards [hev] with j ⟨hNpos, hDn_le⟩
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.setting j).hn
    have hthm := (thm_secmom (h.setting j)).2.2 (x * n j) hNpos
    have hdiv : EV j ≤ x + √(2 * c * Dn (SL j) (Rf j) (f j) x) := by
      have h1 := div_le_div_of_nonneg_right hthm hn0.le
      rw [add_div, mul_div_cancel_right₀ _ hn0.ne'] at h1
      have h2 : √(2 * c * (n j : ℝ) * log (Sn (SL j) (Rf j) (f j) (x * n j) /
          Nn (SL j) (Rf j) (f j) (x * n j) ^ 2)) / n j =
          √(2 * c * Dn (SL j) (Rf j) (f j) x) :=
        sqrt_mul_div_eq (by positivity) hn0
      rwa [h2] at h1
    have hD_diff : |√(2 * c * (D₀ + δ / 2)) - √(2 * c * D₀)| < ε := by
      have := hδ_le (show dist (D₀ + δ / 2) D₀ < δ by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
      rwa [Real.dist_eq] at this
    have hmono : √(2 * c * Dn (SL j) (Rf j) (f j) x) ≤ √(2 * c * (D₀ + δ / 2)) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDn_le (by positivity))
    linarith [(abs_lt.1 hD_diff).2]
  -- Part (c)
  refine ⟨hpart_a, hpart_b, fun hD0 => ?_⟩
  have hlimsup : LimsupLe EV x₀ := by
    intro η hη
    have hcont : ContinuousAt (fun t => √(2 * c * t)) 0 :=
      (continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨ε, hε, hε_le⟩ := hcont (η / 3) (by positivity)
    have hε' : 0 < ε / 2 := by positivity
    obtain ⟨x, hx_mem, hδ_D⟩ := hD0 (ε / 2) hε' (η / 3) (by positivity)
    have hbd := hpart_b x (ε / 2) hε'.le hδ_D (η / 3) (by positivity)
    have hsq_lt : √(2 * c * (ε / 2)) < η / 3 := by
      have := hε_le (show dist (ε / 2) 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_pos hε']; linarith)
      rw [Real.dist_eq, mul_zero, sqrt_zero, sub_zero, abs_of_nonneg (sqrt_nonneg _)] at this
      exact this
    filter_upwards [hbd] with j hj
    have hx_le : x ≤ x₀ + η / 3 := hx_mem.2.le
    linarith
  have htend : Tendsto EV atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev1 := hpart_a.1 (ε / 2) (by positivity)
    have hev2 := hlimsup (ε / 2) (by positivity)
    rw [Filter.eventually_atTop] at hev1 hev2
    obtain ⟨N1, hN1⟩ := hev1
    obtain ⟨N2, hN2⟩ := hev2
    refine ⟨max N1 N2, fun j hj => ?_⟩
    rw [Real.dist_eq]
    exact abs_lt.2 ⟨by linarith [hN1 j (le_trans (le_max_left _ _) hj)],
      by linarith [hN2 j (le_trans (le_max_right _ _) hj)]⟩
  have hconvP : ConvProb (fun j => gam (n j) (p j) k)
      (fun j ω => V1 (SL j) (range (Rf j)) (f j) ω / n j) x₀ := by
    intro η hη
    have hev_mean : ∀ᶠ j in atTop, |EV j - x₀| < η / 2 :=
      (Filter.eventually_atTop.2 (Metric.tendsto_atTop.1 htend (η / 2) (by positivity))).mono fun j hj => by
        rwa [Real.dist_eq] at hj
    have htail_zero : Tendsto (fun j => if c = 0 then (0 : ℝ) else 2 * exp (-(η / 2) ^ 2 * n j / (2 * c)))
        atTop (𝓝 0) := by
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        have hcp : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
        have ha : -(η / 2) ^ 2 / (2 * c) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) (by positivity)
        have h1 : Tendsto (fun j => 2 * exp ((-(η / 2) ^ 2 / (2 * c)) * (n j : ℝ))) atTop (𝓝 0) := by
          simpa using (tendsto_exp_neg_mul_atTop ha hn_top).const_mul 2
        refine h1.congr fun j => by congr 2; ring
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ htail_zero
    filter_upwards [hev_mean] with j hj
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.setting j).hn
    have hsub : {ω | η < |V1 (SL j) (range (Rf j)) (f j) ω / n j - x₀|} ⊆
        {ω | (η / 2) * n j ≤ V1 (SL j) (range (Rf j)) (f j) ω - ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k} ∪
        {ω | V1 (SL j) (range (Rf j)) (f j) ω - ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k ≤ -((η / 2) * n j)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      have h1 : η / 2 < |V1 (SL j) (range (Rf j)) (f j) ω / n j - EV j| := by
        have htri := abs_add_le (V1 (SL j) (range (Rf j)) (f j) ω / n j - EV j) (EV j - x₀)
        have : (V1 (SL j) (range (Rf j)) (f j) ω / n j - EV j) + (EV j - x₀) =
            V1 (SL j) (range (Rf j)) (f j) ω / n j - x₀ := by ring
        rw [this] at htri; linarith
      have h2 : (η / 2) * n j < |V1 (SL j) (range (Rf j)) (f j) ω - ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k| := by
        have heq : V1 (SL j) (range (Rf j)) (f j) ω / n j - EV j =
            (V1 (SL j) (range (Rf j)) (f j) ω - ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k) / n j := by
          simp only [EV, sub_div]
        rw [heq, abs_div, abs_of_pos hn0, lt_div_iff₀ hn0] at h1
        exact h1
      rcases le_or_gt 0 (V1 (SL j) (range (Rf j)) (f j) ω - ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k) with hs | hs
      · rw [abs_of_nonneg hs] at h2; exact Or.inl h2.le
      · rw [abs_of_neg hs] at h2; exact Or.inr (by linarith)
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
      have hlip := (V1_lipschitz (h.setting j).hn (h.setting j).hp (h.setting j).hM (h.setting j).ne
        (h.setting j).sub (h.setting j).hR (h.setting j).bdd).2
      have hconst : ∀ ω, V1 (SL j) (range (Rf j)) (f j) ω = V1 (SL j) (range (Rf j)) (f j) 0 := fun ω => by
        have h1 := hlip ω 0; rw [show trace QL * trace QR = 0 from hc, zero_mul, sqrt_zero, zero_mul] at h1
        linarith [abs_nonpos_iff.1 h1]
      have hEV0 : ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k =
          V1 (SL j) (range (Rf j)) (f j) 0 := by simp [hconst]
      have hempty : {ω | η < |V1 (SL j) (range (Rf j)) (f j) ω / n j - x₀|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hconst ω]
        have : V1 (SL j) (range (Rf j)) (f j) 0 / n j = EV j := by simp [EV, hEV0]
        rw [this]; linarith
      rw [hempty, measureReal_empty]
    · simp only [hc, ↓reduceIte]
      have ht := (thm_secmom (h.setting j)).1 ((η / 2) * n j) (by positivity)
      have heq : -((η / 2) * (n j : ℝ)) ^ 2 / (2 * c * (n j : ℝ)) = -(η / 2) ^ 2 * n j / (2 * c) := by
        field_simp [hn0.ne']
      rw [heq] at ht
      calc (gam (n j) (p j) k).real {ω | η < |V1 (SL j) (range (Rf j)) (f j) ω / n j - x₀|}
          ≤ (gam (n j) (p j) k).real (_ ∪ _) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (gam (n j) (p j) k).real _ + (gam (n j) (p j) k).real _ := measureReal_union_le _ _
        _ ≤ exp (-(η / 2) ^ 2 * n j / (2 * c)) + exp (-(η / 2) ^ 2 * n j / (2 * c)) := add_le_add ht.1 ht.2
        _ = 2 * exp (-(η / 2) ^ 2 * n j / (2 * c)) := by ring
  refine ⟨htend, hconvP, fun Cf Bh hBh hf => ?_⟩
  -- Apply prop_fm using NnAux = Nn on the shell
  have hNn_eq : ∀ j y, NnAux Bh (SL j) (Rf j) (f j) y = Nn (SL j) (Rf j) (f j) y := fun j y => by
    have hV1_e : V1 ({0} : Set (Mat (n j) k)) (∅ : Set (Mat (p j) k)) (fun _ _ => 0) = fun _ => 0 := by
      ext ω; simp [V1, Vt, mmSet]
    have hV0_e : V0 0 Bh ({0} : Set (Mat (n j) k)) (∅ : Set (Mat (p j) k)) (fun _ _ => 0) = fun _ => 0 := by
      ext ω; simp [V0, Vt, mmSet]
    have hlaw := (lem_process (n := n j) (p := p j) (k := k) (h.setting j).hp QR Bh hBh
      ({0} : Set (Mat (n j) k)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
      (fun _ hm => absurd hm (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
      ⟨by rw [hV1_e]; exact integrable_const 0, by rw [hV0_e]; exact integrable_const 0⟩
      (fun _ hm => absurd hm (Set.notMem_empty _))).2.2.2.1
    simp only [NnAux, Nn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hPhi_lsc : LowerSemicontinuous (PhiR (SL j) (f j) (Rf j i)) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro a
      have hpre : PhiR (SL j) (f j) (Rf j i) ⁻¹' Set.Ioi a =
          ⋃ L ∈ SL j, {y : Mat (n j) k | a < trace (Lᵀ * y) + f j L (Rf j i)} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, PhiR]
        rw [lt_csSup_iff (bddAbove_inner_shell (h.setting j).sub (fun L hL => hf j L hL i) z) ((h.setting j).ne.image _)]
        constructor
        · rintro ⟨_, ⟨L, hL, rfl⟩, ha⟩; exact ⟨L, hL, ha⟩
        · rintro ⟨L, hL, ha⟩; exact ⟨trace (Lᵀ * z) + f j L (Rf j i), ⟨L, hL, rfl⟩, ha⟩
      rw [hpre]
      refine isOpen_biUnion fun L _ => ?_
      have hcont : Continuous (fun z : Mat (n j) k => trace (Lᵀ * z) + f j L (Rf j i)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
      exact isOpen_lt continuous_const hcont
    have hms : MeasurableSet {z : Mat (n j) k | PhiR (SL j) (f j) (Rf j i) z ≤ y} :=
      measurableSet_le hPhi_lsc.measurable measurable_const
    have hc1 : Continuous (fun ω : Noise (n j) (p j) k → ℝ => Xc ω * Rf j i) := by
      refine continuous_pi fun r => continuous_pi fun a => ?_
      simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
    have hc2 : Continuous (fun ω : Noise (n j) (p j) k → ℝ => hc ω * Bhᵀ) := by
      refine continuous_pi fun r => continuous_pi fun a => ?_
      simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
    have h1 : (gam (n j) (p j) k).real {ω | PhiR (SL j) (f j) (Rf j i) (hc ω * Bhᵀ) ≤ y} =
        ((gam (n j) (p j) k).map (fun ω => hc ω * Bhᵀ)).real {z | PhiR (SL j) (f j) (Rf j i) z ≤ y} := by
      rw [Measure.real, Measure.real, Measure.map_apply hc2.measurable hms]; rfl
    have h2 : (gam (n j) (p j) k).real {ω | PhiR (SL j) (f j) (Rf j i) (Xc ω * Rf j i) ≤ y} =
        ((gam (n j) (p j) k).map (fun ω => Xc ω * Rf j i)).real {z | PhiR (SL j) (f j) (Rf j i) z ≤ y} := by
      rw [Measure.real, Measure.real, Measure.map_apply hc1.measurable hms]; rfl
    rw [h1, h2, hlaw (Rf j i) ((h.setting j).hR i)]
  exact (prop_fm h.sizes hBh SL (fun j => (h.setting j).ne) (fun j => (h.setting j).sub) Rf
    (fun j => (h.setting j).hM) (fun j => (h.setting j).hR) f hf hconvP
    (fun η hη => by simp_rw [hNn_eq]; exact hNn_zero (x₀ - η) (by linarith))).2.2

/-- **`cor:secmompos`** (inner positivity under the two-replica condition): in the setting of `cor:secmom` with
`max |f| ≤ C_f n`, if `D(x) → 0` as `x ↓ x_FM`, then `limsup (E V₁ − E V₀⁰)/n ≤ 0`. -/
theorem cor_secmompos {k : ℕ} {α : ℝ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {n p M : ℕ → ℕ}
    {SL : ∀ j, Set (Mat (n j) k)} {Rf : ∀ j, Fin (M j) → Mat (p j) k} {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (h : SecMomSeq k α QL QR n p M SL Rf f)
    (hfin : BddAbove {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)} ∧
      {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)}.Nonempty)
    (hD : ∀ ε > 0, ∀ δ > 0, ∃ x ∈ Ioo (xFMseq SL Rf f) (xFMseq SL Rf f + δ), DLe SL Rf f x ε)
    {Cf : ℝ} (hf : ∀ j, ∀ L ∈ SL j, ∀ i, |f j L (Rf j i)| ≤ Cf * n j)
    {Bh : Matrix (Fin k) (Fin k) ℝ} (hBh : Bh * Bhᵀ = QR) :
    LimsupLe (fun j => ((∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) -
      ∫ ω, V0 0 Bh (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) 0 :=
  ((cor_secmom h hfin).2.2 hD).2.2 Cf Bh hBh hf

/-- The restricted first moment `N^𝓔_n(x) = Σ_R P(Φ_R(XR) ≤ x, X ∈ 𝓔_R)`. -/
def NnE {n p k M : ℕ} (SL : Set (Mat n k)) (Rf : Fin M → Mat p k) (f : Mat n k → Mat p k → ℝ)
    (E : Fin M → Set (Matrix (Fin n) (Fin p) ℝ)) (x : ℝ) : ℝ :=
  ∑ i, (gam n p k).real {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x ∧ Xc ω ∈ E i}

/-- The restricted second moment `S^𝓔_n(x)`. -/
def SnE {n p k M : ℕ} (SL : Set (Mat n k)) (Rf : Fin M → Mat p k) (f : Mat n k → Mat p k → ℝ)
    (E : Fin M → Set (Matrix (Fin n) (Fin p) ℝ)) (x : ℝ) : ℝ :=
  ∑ i, ∑ i', (gam n p k).real {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x ∧ Xc ω ∈ E i ∧
    PhiR SL f (Rf i') (Xc ω * Rf i') ≤ x ∧ Xc ω ∈ E i'}

/-- **`cor:restricted`** (restricted second moment), finite part: if `N^𝓔_n(x) > 0`, then
`E V₁ ≤ x + √(2cn log(S^𝓔_n(x)/N^𝓔_n(x)²))`. The events are measurable sets of values of `X`. -/
theorem cor_restricted_finite {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
    {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ} (h : SecMomSetting QL QR SL Rf f)
    (E : Fin M → Set (Matrix (Fin n) (Fin p) ℝ)) (hE : ∀ i, MeasurableSet (E i)) (x : ℝ)
    (hN : 0 < NnE SL Rf f E x) :
    ∫ ω, V1 SL (range Rf) f ω ∂gam n p k ≤
      x + √(2 * (trace QL * trace QR) * n * log (SnE SL Rf f E x / NnE SL Rf f E x ^ 2)) := by
  have hXc_cont : Continuous (Xc (n := n) (p := p) (k := k)) := by
    refine continuous_pi fun r => continuous_pi fun s => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply]; fun_prop
  set A : Fin M → Set (Noise n p k → ℝ) := fun i => {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x ∧ Xc ω ∈ E i}
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_le (measurable_PhiR_Xc h i) measurable_const).inter (hE i |>.preimage hXc_cont.measurable)
  have hwit : ∀ i ω, ω ∈ A i → V1 SL (range Rf) f ω ≤ x := fun i ω hi => by
    rw [V1_eq_sInf_range]
    exact (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩).trans hi.1
  have hSn_eq : (∑ i : Fin M, ∑ i' : Fin M, (gam n p k).real (A i ∩ A i')) = SnE SL Rf f E x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    congr 1; ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [← hSn_eq]
  exact expect_V1_le_of_count h A hAm x hwit hN

/-- **`cor:restricted`**, asymptotic part: if `(1/n) log(S^𝓔_n(xn)/N^𝓔_n(xn)²) → 0` (with `N^𝓔_n(xn) > 0`), then
`limsup E V₁/n ≤ x` and `P(V₁ ≥ (x + η)n) → 0`. -/
theorem cor_restricted {k : ℕ} {α : ℝ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {n p M : ℕ → ℕ}
    {SL : ∀ j, Set (Mat (n j) k)} {Rf : ∀ j, Fin (M j) → Mat (p j) k} {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (h : SecMomSeq k α QL QR n p M SL Rf f) (E : ∀ j, Fin (M j) → Set (Matrix (Fin (n j)) (Fin (p j)) ℝ))
    (hE : ∀ j i, MeasurableSet (E j i)) (x : ℝ) (hpos : ∀ j, 0 < NnE (SL j) (Rf j) (f j) (E j) (x * n j))
    (hlim : Tendsto (fun j => log (SnE (SL j) (Rf j) (f j) (E j) (x * n j) /
      NnE (SL j) (Rf j) (f j) (E j) (x * n j) ^ 2) / n j) atTop (𝓝 0)) :
    LimsupLe (fun j => (∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) x ∧
      ∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) k)
        fun j => {ω | (x + η) * n j ≤ V1 (SL j) (range (Rf j)) (f j) ω} := by
  set c := trace QL * trace QR
  have hc0 : 0 ≤ c :=
    (V1_lipschitz (h.setting 0).hn (h.setting 0).hp (h.setting 0).hM (h.setting 0).ne
      (h.setting 0).sub (h.setting 0).hR (h.setting 0).bdd).1
  have hn_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_n_atTop h.hα h.sizes
  have hlimsup : LimsupLe (fun j => (∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) x := by
    intro ε hε
    have hsqrt0 : Tendsto (fun j => √(2 * c * (log (SnE (SL j) (Rf j) (f j) (E j) (x * n j) /
        NnE (SL j) (Rf j) (f j) (E j) (x * n j) ^ 2) / n j))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j => 2 * c * (log (SnE (SL j) (Rf j) (f j) (E j) (x * n j) /
          NnE (SL j) (Rf j) (f j) (E j) (x * n j) ^ 2) / n j)) atTop (𝓝 0) := by
        simpa using hlim.const_mul (2 * c)
      have h2 := (continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def] using h2
    filter_upwards [hsqrt0.eventually (ge_mem_nhds hε)] with j hj
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.setting j).hn
    have hfin := cor_restricted_finite (h.setting j) (E j) (hE j) (x * n j) (hpos j)
    have hdiv := div_le_div_of_nonneg_right hfin hn0.le
    rw [add_div, mul_div_cancel_right₀ _ hn0.ne'] at hdiv
    have h2 : √(2 * c * (n j : ℝ) * log (SnE (SL j) (Rf j) (f j) (E j) (x * n j) /
        NnE (SL j) (Rf j) (f j) (E j) (x * n j) ^ 2)) / n j =
        √(2 * c * (log (SnE (SL j) (Rf j) (f j) (E j) (x * n j) /
        NnE (SL j) (Rf j) (f j) (E j) (x * n j) ^ 2) / n j)) :=
      sqrt_mul_div_eq (by positivity) hn0
    linarith
  refine ⟨hlimsup, fun η hη => ?_⟩
  have htail_zero : Tendsto (fun j => if c = 0 then (0 : ℝ) else exp (-(η / 2) ^ 2 * n j / (2 * c)))
      atTop (𝓝 0) := by
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have hcp : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      have ha : -(η / 2) ^ 2 / (2 * c) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) (by positivity)
      exact (tendsto_exp_neg_mul_atTop ha hn_top).congr fun j => by congr 1; ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ htail_zero
  filter_upwards [hlimsup (η / 2) (by positivity)] with j hj
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.setting j).hn
  have hEV_le : ∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k ≤ (x + η / 2) * n j :=
    (div_le_iff₀ hn0).1 hj
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
    have hlip := (V1_lipschitz (h.setting j).hn (h.setting j).hp (h.setting j).hM (h.setting j).ne
      (h.setting j).sub (h.setting j).hR (h.setting j).bdd).2
    have hconst : ∀ ω, V1 (SL j) (range (Rf j)) (f j) ω = V1 (SL j) (range (Rf j)) (f j) 0 := fun ω => by
      have h1 := hlip ω 0; rw [show trace QL * trace QR = 0 from hc, zero_mul, sqrt_zero, zero_mul] at h1
      linarith [abs_nonpos_iff.1 h1]
    have hEV0 : ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k =
        V1 (SL j) (range (Rf j)) (f j) 0 := by simp [hconst]
    have hempty : {ω | (x + η) * n j ≤ V1 (SL j) (range (Rf j)) (f j) ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hconst ω, ← hEV0]
      nlinarith
    rw [hempty, measureReal_empty]
  · simp only [hc, ↓reduceIte]
    have hsub : {ω | (x + η) * n j ≤ V1 (SL j) (range (Rf j)) (f j) ω} ⊆
        {ω | (η / 2) * n j ≤ V1 (SL j) (range (Rf j)) (f j) ω -
          ∫ ω', V1 (SL j) (range (Rf j)) (f j) ω' ∂gam (n j) (p j) k} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have ht := (thm_secmom (h.setting j)).1 ((η / 2) * n j) (by positivity)
    have heq : -((η / 2) * (n j : ℝ)) ^ 2 / (2 * c * (n j : ℝ)) = -(η / 2) ^ 2 * n j / (2 * c) := by
      field_simp [hn0.ne']
    rw [heq] at ht
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans ht.1

/-! ### Fixed spherical codes -/

/-- The overlaps `Γ_ij = R_i · R_j/p` of a code (`k = 1`). -/
def ovl {p M : ℕ} (code : Fin M → Mat p 1) (i i' : Fin M) : ℝ := frob (code i) (code i') / p

/-- `T_p(β) = (1/p) log((1/M²) Σ_{i≠j} (1 − βΓ_ij²)^{−n/2})`, for `M ≥ 2`. -/
def Tp (n : ℕ) {p M : ℕ} (code : Fin M → Mat p 1) (β : ℝ) : ℝ :=
  log ((1 / (M : ℝ) ^ 2) * ∑ i, ∑ i' ∈ univ.erase i, (1 - β * ovl code i i' ^ 2) ^ (-(n : ℝ) / 2)) / p

/-- `limsup_p T_p(β) ≤ 0` (`T_p = −∞` when `M = 1`). -/
def TpLimsupNonpos {n p M : ℕ → ℕ} (code : ∀ j, Fin (M j) → Mat (p j) 1) (β : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, M j ≤ 1 ∨ Tp (n j) (code j) β ≤ ε

/-- The fixed-code setting: `k = 1`, `Q_L = Q_R = 1`, `f = 0`, `I_L = 𝕊_L`, `α > 1`, deterministic codes on the shell
with `(1/p) log M → γ > 0`. -/
structure FixedCodes (α γ : ℝ) (n p M : ℕ → ℕ) (code : ∀ j, Fin (M j) → Mat (p j) 1) : Prop where
  hα : 1 < α
  hγ : 0 < γ
  sizes : Sizes α n p
  hM : ∀ j, 0 < M j
  shell : ∀ j i, code j i ∈ shell (p j) one1
  rate : Tendsto (fun j => log (M j) / p j) atTop (𝓝 γ)

/-! #### Helpers for `prop:fixedcode` (a) -/

lemma Irate_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (Irate α) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  simp only [Irate]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hab_pos : 0 < a / b := div_pos ha.1 hb.1
  have hab_ne : a / b ≠ 1 := (div_lt_one hb.1).2 hab |>.ne
  have hlog : log (a / b) < a / b - 1 := Real.log_lt_sub_one_of_pos hab_pos hab_ne
  rw [Real.log_div ha.1.ne' hb.1.ne'] at hlog
  have hdiff : a / b - 1 ≤ a - b := by
    have h1 : a / b - 1 = (a - b) / b := by field_simp [hb.1.ne']
    rw [h1]
    have h2 : a - b < 0 := by linarith
    have h3 : (a - b) / b ≤ a - b := by
      rw [div_le_iff₀ hb.1]
      nlinarith [hb.2]
    exact h3
  linarith

lemma sgam_props {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    sgam α γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    Irate α (sgam α γ) = γ ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) (sgam α γ), γ < Irate α s) ∧
    (∀ s ∈ Set.Ioo (sgam α γ) 1, Irate α s < γ) := by
  -- Find a small `r0 ∈ (0, 1)` with `γ < Irate α r0`
  let r0 : ℝ := min (1 / 2) (exp (-(2 * γ / α + 2)))
  have hr0_pos : 0 < r0 := lt_min (by norm_num) (exp_pos _)
  have hr0_lt1 : r0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hI_r0 : γ < Irate α r0 := by
    have hlog : log r0 ≤ -(2 * γ / α + 2) := by
      have h1 : r0 ≤ exp (-(2 * γ / α + 2)) := min_le_right _ _
      calc log r0 ≤ log (exp (-(2 * γ / α + 2))) := Real.log_le_log hr0_pos h1
        _ = -(2 * γ / α + 2) := Real.log_exp _
    simp only [Irate]
    have h1 : (α / 2) * (r0 - 1 - log r0) ≥ (α / 2) * (2 * γ / α + 1) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (α / 2) * (2 * γ / α + 1) = γ + α / 2 := by field_simp [hα.ne']
    linarith
  have hI_1 : Irate α 1 = 0 := by simp [Irate]
  have hcont : ContinuousOn (Irate α) (Set.Icc r0 1) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine (continuousOn_id.sub continuousOn_const).sub ?_
    exact Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le hr0_pos hx.1)
  have hmem : γ ∈ Set.Icc (Irate α 1) (Irate α r0) := ⟨by linarith, hI_r0.le⟩
  obtain ⟨s0, hs0_icc, hs0_eq⟩ := intermediate_value_Icc' hr0_lt1.le hcont hmem
  have hs0_pos : 0 < s0 := lt_of_lt_of_le hr0_pos hs0_icc.1
  have hs0_lt1 : s0 < 1 := lt_of_le_of_ne hs0_icc.2 fun h => by rw [h, hI_1] at hs0_eq; linarith
  have hanti := Irate_strictAntiOn hα
  have hset_eq : {s ∈ Set.Ioo (0 : ℝ) 1 | Irate α s ≤ γ} = Set.Ico s0 1 := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hs0', hs1'⟩, hle⟩
      refine ⟨?_, hs1'⟩
      by_contra hlt
      push Not at hlt
      have := hanti ⟨hs0', hs1'.le⟩ ⟨hs0_pos, hs0_lt1.le⟩ hlt
      linarith
    · rintro ⟨hs0', hs1'⟩
      refine ⟨⟨lt_of_lt_of_le hs0_pos hs0', hs1'⟩, ?_⟩
      rcases eq_or_lt_of_le hs0' with rfl | hlt
      · exact hs0_eq.le
      · exact (hanti ⟨hs0_pos, hs0_lt1.le⟩ ⟨lt_of_lt_of_le hs0_pos hs0', hs1'.le⟩ hlt).le.trans hs0_eq.le
  have hsgam_eq : sgam α γ = s0 := by
    rw [sgam, hset_eq]
    exact le_antisymm (csInf_le ⟨s0, fun x hx => hx.1⟩ ⟨le_rfl, hs0_lt1⟩)
      (le_csInf ⟨s0, le_rfl, hs0_lt1⟩ fun x hx => hx.1)
  rw [hsgam_eq]
  refine ⟨⟨hs0_pos, hs0_lt1⟩, hs0_eq, ?_, ?_⟩
  · intro s ⟨hs0', hss0⟩
    rw [← hs0_eq]
    exact hanti ⟨hs0', (hss0.trans hs0_lt1).le⟩ ⟨hs0_pos, hs0_lt1.le⟩ hss0
  · intro s ⟨hs0s, hs1⟩
    rw [← hs0_eq]
    exact hanti ⟨hs0_pos, hs0_lt1.le⟩ ⟨hs0_pos.trans hs0s, hs1.le⟩ hs0s

lemma shell_one1_nonempty {n : ℕ} (hn : 0 < n) : (shell n one1 (m := n)).Nonempty := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨√(n : ℝ) • theta0 n, ?_⟩
  show (√(n : ℝ) • theta0 n)ᵀ * (√(n : ℝ) • theta0 n) = (n : ℝ) • one1
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.transpose_smul, Matrix.smul_apply, smul_eq_mul, one1, Matrix.one_apply_eq, mul_one,
    Matrix.mul_apply, Matrix.transpose_apply, theta0, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [Real.mul_self_sqrt hn0.le]
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isCompact_shell_one1 (n : ℕ) : IsCompact (shell n one1 (m := n)) := by
  have hclosed : IsClosed (shell n one1 (m := n)) := by
    have hc : Continuous (fun L : Mat n 1 => Lᵀ * L) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
    exact isClosed_singleton.preimage hc
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin 1 => Set.Icc (-√(n : ℝ)) (√(n : ℝ))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun L hL => ?_
  have hf : frob L L = n := by rw [frob_eq_trace_of_shell hL]; simp [one1, Matrix.trace]
  intro r _ a _
  have hsq : L r a ^ 2 ≤ (n : ℝ) := by
    rw [← hf]; unfold frob
    have h1 : L r a ^ 2 ≤ ∑ b : Fin 1, L r b * L r b := by
      rw [pow_two]
      exact Finset.single_le_sum (fun b _ => mul_self_nonneg (L r b)) (Finset.mem_univ a)
    exact h1.trans (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _) (Finset.mem_univ r))
  have habs : |L r a| ≤ √(n : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  exact abs_le.1 habs

lemma PhiR_shell_one1 {n p : ℕ} (hn : 0 < n) (R : Mat p 1) (y : Mat n 1) :
    PhiR (shell n one1) (fun _ _ => 0) R y = √((n : ℝ) * sqn y) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have htr1 : trace (one1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [one1, Matrix.trace]
  have hne : (shell n one1 (m := n)).Nonempty := shell_one1_nonempty hn
  have hbdd : BddAbove ((fun L : Mat n 1 => trace (Lᵀ * y) + (0 : ℝ)) '' shell n one1) :=
    bddAbove_inner_shell (fun _ h => h) (f := fun _ _ => 0) (R := R) (C := 0) (fun _ _ => by simp) y
  refine le_antisymm ?_ ?_
  · rw [PhiR]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨L, hL, rfl⟩
    simp only [add_zero, ← frob_eq_trace]
    refine (le_abs_self _).trans ((abs_frob_le L y).trans (le_of_eq ?_))
    rw [frob_eq_trace_of_shell hL, htr1, mul_one, ← Real.sqrt_mul hn0.le]; rfl
  · by_cases hy : sqn y = 0
    · rw [hy, mul_zero, Real.sqrt_zero]
      obtain ⟨L0, hL0⟩ := hne
      have hy0 : y = 0 := by
        ext r c
        have hsum : ∑ r' : Fin n, ∑ c' : Fin 1, y r' c' * y r' c' = 0 := hy
        have hnn : ∀ r' : Fin n, 0 ≤ ∑ c' : Fin 1, y r' c' * y r' c' := fun _ =>
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hnn r').1 hsum r (Finset.mem_univ r)
        have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => mul_self_nonneg (y r c')).1 hr c (Finset.mem_univ c)
        exact mul_self_eq_zero.1 hc
      rw [hy0] at hbdd ⊢
      rw [PhiR]
      refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨L0, hL0, rfl⟩)
      simp
    · have hy_pos : 0 < sqn y := lt_of_le_of_ne (frob_self_nonneg y) (Ne.symm hy)
      let L0 : Mat n 1 := (√(n : ℝ) / √(sqn y)) • y
      have hL0 : L0 ∈ shell n one1 := by
        show L0ᵀ * L0 = (n : ℝ) • one1
        ext i j
        fin_cases i; fin_cases j
        have hgram : (yᵀ * y) 0 0 = sqn y := by
          simp [sqn, frob, Matrix.mul_apply, Matrix.transpose_apply]
        simp only [L0, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, one1, Matrix.one_apply_eq, mul_one]
        change √(n : ℝ) / √(sqn y) * (√(n : ℝ) / √(sqn y) * (yᵀ * y) 0 0) = n
        rw [hgram, ← mul_assoc, div_mul_div_comm, Real.mul_self_sqrt hn0.le, Real.mul_self_sqrt hy_pos.le,
          div_mul_cancel₀ _ hy_pos.ne']
      rw [PhiR]
      refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨L0, hL0, rfl⟩)
      simp only [L0, add_zero, Matrix.transpose_smul, Matrix.smul_mul, trace_smul,
        smul_eq_mul, ← frob_eq_trace]
      change √((n : ℝ) * sqn y) = √(n : ℝ) / √(sqn y) * sqn y
      rw [Real.sqrt_mul hn0.le, div_mul_eq_mul_div]
      field_simp [(Real.sqrt_pos.2 hy_pos).ne']
      rw [Real.sq_sqrt hy_pos.le]

private lemma integral_exp_neg_mul_sq_N01 {a : ℝ} (ha : 0 ≤ a) :
    ∫ x : ℝ, exp (-a * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) = (1 + 2 * a) ^ (-(1 / 2 : ℝ)) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hexp : ∀ x : ℝ, (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) * exp (-a * x ^ 2) =
      (√(2 * π))⁻¹ * exp (-(a + 1 / 2) * x ^ 2) := fun x => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_gaussian (a + 1 / 2)]
  have h1 : 0 < 1 + 2 * a := by linarith
  have h2 : (√(2 * π))⁻¹ * √(π / (a + 1 / 2)) = (√(1 + 2 * a))⁻¹ := by
    rw [Real.sqrt_div pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
    have h3 : √(a + 1 / 2) = √(1 + 2 * a) / √2 := by
      rw [← Real.sqrt_div (by linarith)]
      congr 1; ring
    rw [h3]
    have hsp : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hs1 : √(1 + 2 * a) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    field_simp [hsp, hs2, hs1]
  rw [h2, Real.rpow_neg h1.le, Real.sqrt_eq_rpow]

lemma chi2_lower_tail_ub {n p : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (gam n p 1).real {ω | sqn (hc ω) ≤ s * n} ≤ exp (-((n : ℝ) / 2) * (s - 1 - log s)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set u : ℝ := (1 - s) / (2 * s)
  have hu : 0 < u := div_pos (by linarith [hs.2]) (by linarith [hs.1])
  have hmarkov : (gam n p 1).real {ω | sqn (hc ω) ≤ s * n} ≤
      exp (u * s * n) * ∫ ω, exp (-u * sqn (hc ω)) ∂(gam n p 1) := by
    have hsub : {ω : Noise n p 1 → ℝ | sqn (hc ω) ≤ s * n} ⊆
        {ω | exp (-u * s * n) ≤ exp (-u * sqn (hc ω))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      refine Real.exp_le_exp.2 ?_
      have : u * sqn (hc ω) ≤ u * (s * n) := mul_le_mul_of_nonneg_left hω hu.le
      linarith
    have hint : Integrable (fun ω : Noise n p 1 → ℝ => exp (-u * sqn (hc ω))) (gam n p 1) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
      · refine (Real.continuous_exp.comp ?_).aestronglyMeasurable
        simp only [sqn, frob, hc, Xof, Matrix.of_apply]
        fun_prop
      · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_one_iff]
        have : 0 ≤ sqn (hc ω) := frob_self_nonneg _
        nlinarith
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gam n p 1)
      (f := fun ω => exp (-u * sqn (hc ω))) (ae_of_all _ fun ω => (exp_pos _).le) hint (exp (-u * s * n))
    have h2 : (gam n p 1).real {ω | sqn (hc ω) ≤ s * n} ≤
        (gam n p 1).real {ω | exp (-u * s * n) ≤ exp (-u * sqn (hc ω))} :=
      measureReal_mono hsub (measure_ne_top _ _)
    have h3 : exp (-u * s * n) * (gam n p 1).real {ω | sqn (hc ω) ≤ s * n} ≤
        ∫ ω, exp (-u * sqn (hc ω)) ∂(gam n p 1) :=
      (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans h1
    have h4 : exp (u * s * n) * exp (-u * s * n) = 1 := by rw [← Real.exp_add]; simp
    have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (u * s * n)).le
    rw [← mul_assoc, h4, one_mul] at h5
    exact h5
  -- Factor the integral over coordinates of `Noise n p 1`
  let f : Noise n p 1 → ℝ → ℝ := fun e x =>
    match e with
    | Sum.inr (Sum.inr _) => exp (-u * x ^ 2)
    | _ => 1
  have hprod : ∀ ω : Noise n p 1 → ℝ, exp (-u * sqn (hc ω)) = ∏ e : Noise n p 1, f e (ω e) := fun ω => by
    have hsq : sqn (hc ω) = ∑ r : Fin n, ω (Sum.inr (Sum.inr (r, 0))) ^ 2 := by
      simp [sqn, frob, hc, Xof, Matrix.of_apply, pow_two]
    rw [hsq, Finset.mul_sum, Real.exp_sum]
    have hsplit : ∏ e : Noise n p 1, f e (ω e) =
        (∏ _e : Fin n × Fin p, (1 : ℝ)) * ((∏ _e : Fin p × Fin 1, (1 : ℝ)) *
          ∏ e : Fin n × Fin 1, exp (-u * ω (Sum.inr (Sum.inr e)) ^ 2)) := by
      simp [Fintype.prod_sum_type, f]
    rw [hsplit]
    simp [Fintype.prod_prod_type]
  have hmgf : ∫ ω, exp (-u * sqn (hc ω)) ∂(gam n p 1) = (1 + 2 * u) ^ (-(n : ℝ) / 2) := by
    simp_rw [hprod]
    have hpi := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
    change ∫ ω, (∏ e : Noise n p 1, f e (ω e)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = _
    rw [hpi]
    have hsplit : ∏ e : Noise n p 1, ∫ x, f e x ∂(ProbabilityTheory.gaussianReal 0 1) =
        ∏ _e : Fin n × Fin 1, (1 + 2 * u) ^ (-(1 / 2 : ℝ)) := by
      simp only [Fintype.prod_sum_type, f, integral_const, probReal_univ, one_smul, Finset.prod_const_one, one_mul]
      exact Finset.prod_congr rfl fun _ _ => integral_exp_neg_mul_sq_N01 hu.le
    rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  rw [hmgf] at hmarkov
  refine hmarkov.trans (le_of_eq ?_)
  have h12u : 1 + 2 * u = s⁻¹ := by simp only [u]; field_simp [hs.1.ne']; ring
  rw [h12u, Real.inv_rpow hs.1.le, ← Real.rpow_neg hs.1.le, Real.rpow_def_of_pos hs.1, ← Real.exp_add]
  congr 1
  simp only [u]
  field_simp [hs.1.ne']
  ring

lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

lemma pi_chi2_var {n : ℕ} (hn : 0 < n) :
    let μ1 : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1
    let C4 : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun y : Fin n → ℝ => ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2) μ1 ∧
      ∫ y, ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2 ∂μ1 = C4 / n := by
  intro μ1 C4
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1d_int2 : Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
    have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) ((2 : ℕ) : ENNReal)
      (by simp)).integrable_norm_pow (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h1d_int4 : Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
    have h4 : Integrable (fun x : ℝ => x ^ 4) (ProbabilityTheory.gaussianReal 0 1) := by
      have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) ((4 : ℕ) : ENNReal)
        (by simp)).integrable_norm_pow (by norm_num)
      refine h.congr (ae_of_all _ fun x => ?_)
      simp only [id_eq, Real.norm_eq_abs]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
    rw [hexp]
    exact (h4.sub (h1d_int2.const_mul 2)).add (integrable_const 1)
  have h1d_sq : ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [ProbabilityTheory.integral_id_gaussianReal] using hvar
  have h1d_mean0 : ∫ x : ℝ, (x ^ 2 - 1) ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
    rw [integral_sub h1d_int2 (integrable_const 1), h1d_sq, integral_const, probReal_univ, one_smul, sub_self]
  have hterm_int : ∀ r₁ r₂ : Fin n,
      Integrable (fun y : Fin n → ℝ => (y r₁ ^ 2 - 1) * (y r₂ ^ 2 - 1)) μ1 := by
    intro r₁ r₂
    by_cases hrr : r₁ = r₂
    · subst hrr
      have hmp : MeasurePreserving (fun y : Fin n → ℝ => y r₁) μ1 (ProbabilityTheory.gaussianReal 0 1) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) 1) r₁
      have hint := (integrable_map_measure (hmp.map_eq.symm ▸ h1d_int4.aestronglyMeasurable)
        hmp.measurable.aemeasurable).1 (by rwa [hmp.map_eq])
      refine hint.congr (ae_of_all _ fun y => ?_)
      simp [pow_two]
    · let f : Fin n → ℝ → ℝ := fun r x =>
        if r = r₁ then x ^ 2 - 1 else if r = r₂ then x ^ 2 - 1 else 1
      have hprod : ∀ y : Fin n → ℝ, (y r₁ ^ 2 - 1) * (y r₂ ^ 2 - 1) = ∏ r : Fin n, f r (y r) := fun y => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hrr, Finset.mem_univ r₂⟩)]
        have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂, f r (y r) = 1 :=
          Finset.prod_eq_one fun r hr => by
            have h2 := (Finset.mem_erase.1 hr).1
            have h1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
            simp [f, h1, h2]
        rw [hrest, mul_one]; simp [f, Ne.symm hrr]
      have hfi : ∀ r : Fin n, Integrable (f r) (ProbabilityTheory.gaussianReal 0 1) := fun r => by
        dsimp only [f]; split_ifs
        · exact h1d_int2.sub (integrable_const 1)
        · exact h1d_int2.sub (integrable_const 1)
        · exact integrable_const 1
      have hint := MeasureTheory.Integrable.fintype_prod
        (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) 1) hfi
      exact hint.congr (ae_of_all _ fun y => (hprod y).symm)
  have hexpand : ∀ y : Fin n → ℝ,
      ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2 =
        ((n : ℝ)⁻¹ ^ 2) * ∑ r₁ : Fin n, ∑ r₂ : Fin n, (y r₁ ^ 2 - 1) * (y r₂ ^ 2 - 1) := fun y => by
    have h1 : (n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1 = (n : ℝ)⁻¹ * ∑ r : Fin n, (y r ^ 2 - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, mul_sub, inv_mul_cancel₀ hn0.ne']
    rw [h1, mul_pow]
    congr 1
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => by rw [Finset.mul_sum]
  have hint_all : Integrable (fun y : Fin n → ℝ => ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2) μ1 := by
    simp_rw [hexpand]
    exact (integrable_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ => hterm_int r₁ r₂).const_mul _
  refine ⟨hint_all, ?_⟩
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ fun r₁ _ => integrable_finsetSum _ fun r₂ _ => hterm_int r₁ r₂]
  have hrow : ∀ r₁ : Fin n,
      ∫ y, (∑ r₂ : Fin n, (y r₁ ^ 2 - 1) * (y r₂ ^ 2 - 1)) ∂μ1 = C4 := by
    intro r₁
    rw [integral_finsetSum _ fun r₂ _ => hterm_int r₁ r₂, Finset.sum_eq_single r₁]
    · let f : Fin n → ℝ → ℝ := fun r x => if r = r₁ then (x ^ 2 - 1) ^ 2 else 1
      have hprod : ∀ y : Fin n → ℝ, (y r₁ ^ 2 - 1) * (y r₁ ^ 2 - 1) = ∏ r : Fin n, f r (y r) := fun y => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁)]
        have hrest : ∏ r ∈ Finset.univ.erase r₁, f r (y r) = 1 :=
          Finset.prod_eq_one fun r hr => by simp [f, (Finset.mem_erase.1 hr).1]
        rw [hrest, mul_one]; simp [f, pow_two]
      simp_rw [hprod]
      rw [MeasureTheory.integral_fintype_prod_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁)]
      have hrest : ∏ r ∈ Finset.univ.erase r₁, ∫ x, f r x ∂(ProbabilityTheory.gaussianReal 0 1) = 1 :=
        Finset.prod_eq_one fun r hr => by simp [f, (Finset.mem_erase.1 hr).1]
      rw [hrest, mul_one]; simp [f, C4]
    · intro r₂ _ hr2
      let f : Fin n → ℝ → ℝ := fun r x =>
        if r = r₁ then x ^ 2 - 1 else if r = r₂ then x ^ 2 - 1 else 1
      have hprod : ∀ y : Fin n → ℝ, (y r₁ ^ 2 - 1) * (y r₂ ^ 2 - 1) = ∏ r : Fin n, f r (y r) := fun y => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hr2, Finset.mem_univ r₂⟩)]
        have hrest : ∏ r ∈ (Finset.univ.erase r₁).erase r₂, f r (y r) = 1 :=
          Finset.prod_eq_one fun r hr => by
            have h2 := (Finset.mem_erase.1 hr).1
            have h1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
            simp [f, h1, h2]
        rw [hrest, mul_one]; simp [f, hr2]
      simp_rw [hprod]
      rw [MeasureTheory.integral_fintype_prod_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ r₁) ?_
      simp [f, h1d_mean0]
    · intro h; exact absurd (Finset.mem_univ r₁) h
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0.ne']

lemma gaussianPi_eq_withDensity (n : ℕ) (v : NNReal) (hv : v ≠ 0) :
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

private lemma chi2_lower_tail_lb {s ε : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p,
      exp (-((n : ℝ) / 2) * (s - 1 - log s + ε)) ≤ (gam n p 1).real {ω | sqn (hc ω) ≤ s * n} := by
  -- Choose `t ∈ (0, s)` and `δ > 0` with `t - δ > 0`, `t + δ ≤ s`, and
  -- `(t - 1 - log t) + δ * (1 - t) / t ≤ (s - 1 - log s) + ε / 2`
  have hcont : ContinuousAt (fun t : ℝ => t - 1 - log t) s :=
    (continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hs.1.ne')
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by positivity)
  set t : ℝ := max (s / 2) (s - r / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [hs.1]) (le_max_left _ _)
  have ht_lt_s : t < s := max_lt (by linarith [hs.1]) (by linarith)
  have ht_lt1 : t < 1 := ht_lt_s.trans hs.2
  have ht_close : t - 1 - log t < s - 1 - log s + ε / 4 := by
    have hdist : dist t s < r := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : s - r / 2 ≤ t := le_max_right _ _
      linarith
    have h := hr hdist
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).2]
  set δ : ℝ := min (min (t / 2) (s - t)) (ε * t / (4 * (1 - t)))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (div_pos (by positivity) (by linarith))
  have hδ_le_st : δ ≤ s - t := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_t2 : δ ≤ t / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_term : δ * (1 - t) / t ≤ ε / 4 := by
    have h1 : δ ≤ ε * t / (4 * (1 - t)) := min_le_right _ _
    have h2 : δ * (1 - t) ≤ ε * t / 4 := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - t by linarith)
      have heq : ε * t / (4 * (1 - t)) * (1 - t) = ε * t / 4 := by field_simp [(show 1 - t ≠ 0 by linarith)]
      linarith
    rw [div_le_iff₀ ht_pos]; linarith
  have hexp_gap : (t - 1 - log t) + δ * (1 - t) / t ≤ (s - 1 - log s) + ε / 2 := by linarith
  let C4 : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun x => sq_nonneg _
  -- Choose N large enough for Chebyshev and `1/2 ≥ exp(-ε n / 4)`
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 * (1 + C4) / (δ / t) ^ 2)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (4 * log 2 / ε)
  refine ⟨max 1 (max N1 N2), fun n hn p => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hn1 : 2 * (1 + C4) / (δ / t) ^ 2 < n :=
    lt_of_lt_of_le hN1 (Nat.cast_le.2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have hn2 : 4 * log 2 / ε < n :=
    lt_of_lt_of_le hN2 (Nat.cast_le.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  -- Change of measure on `Fin n → ℝ`
  let μ1 : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1
  let μt : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) (Real.toNNReal t)
  have ht_nn : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht_pos.le
  have ht_ne : Real.toNNReal t ≠ 0 := by intro h; have := congrArg NNReal.toReal h; rw [ht_nn] at this; linarith
  let E : Set (Fin n → ℝ) := {x | (t - δ) * n ≤ ∑ r : Fin n, x r ^ 2 ∧ ∑ r : Fin n, x r ^ 2 ≤ (t + δ) * n}
  have hE_meas : MeasurableSet E := by
    have hc : Continuous (fun x : Fin n → ℝ => ∑ r : Fin n, x r ^ 2) := by fun_prop
    exact (measurableSet_le measurable_const hc.measurable).inter (measurableSet_le hc.measurable measurable_const)
  -- Measure-preserving map from `gam n p 1` to `μ1` via `r ↦ hc ω r 0`
  have hmp_hc : MeasurePreserving (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) (gam n p 1) μ1 := by
    have hmap : (gam n p 1).map (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) = μ1 := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      have hmeas_f : Measurable (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) :=
        Measurable.of_eval fun r => measurable_pi_apply (Sum.inr (Sum.inr (r, 0)))
      rw [Measure.map_apply hmeas_f (MeasurableSet.univ_pi hs)]
      have hpre : (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun e : Noise n p 1 =>
            match e with
            | Sum.inr (Sum.inr (r, _)) => s r
            | _ => Set.univ) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ_pi, hc, Xof, Matrix.of_apply]
        constructor
        · intro h e
          rcases e with _ | _ | ⟨r, c⟩
          · trivial
          · trivial
          · fin_cases c; exact h r
        · intro h r
          exact h (Sum.inr (Sum.inr (r, 0)))
      rw [hpre]
      change (Measure.pi fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) _ = _
      rw [Measure.pi_pi]
      simp [Fintype.prod_sum_type, Fintype.prod_prod_type]
    exact ⟨Measurable.of_eval fun r => measurable_pi_apply (Sum.inr (Sum.inr (r, 0))), hmap⟩
  -- Compare `μ1 E` and `μt E` via density ratio w.r.t. `volume`
  have hpi_dens := gaussianPi_eq_withDensity n
  have hdens_ratio : ∀ x ∈ E,
      ENNReal.ofReal (exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * (1 - t) / t))) *
        (∏ r : Fin n, ProbabilityTheory.gaussianPDF 0 (Real.toNNReal t) (x r)) ≤
      ∏ r : Fin n, ProbabilityTheory.gaussianPDF 0 1 (x r) := by
    intro x hx
    have hpt : ∀ r : Fin n,
        ProbabilityTheory.gaussianPDF 0 1 (x r) =
          ENNReal.ofReal (√t * exp (((1 - t) / (2 * t)) * x r ^ 2)) *
            ProbabilityTheory.gaussianPDF 0 (Real.toNNReal t) (x r) := fun r => by
      simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one,
        mul_one, sub_zero, ht_nn]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsq : √t * (√(2 * π * t))⁻¹ = (√(2 * π))⁻¹ := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), mul_inv]
        field_simp [(Real.sqrt_pos.2 ht_pos).ne', (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)).ne']
      calc (√(2 * π))⁻¹ * exp (-(x r) ^ 2 / 2)
          = (√t * (√(2 * π * t))⁻¹) * (exp (((1 - t) / (2 * t)) * x r ^ 2) * exp (-(x r) ^ 2 / (2 * t))) := by
            rw [hsq, ← Real.exp_add]; congr 2; field_simp [ht_pos.ne']; ring
        _ = √t * exp (((1 - t) / (2 * t)) * x r ^ 2) * ((√(2 * π * t))⁻¹ * exp (-(x r) ^ 2 / (2 * t))) := by ring
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_eq : ∏ r : Fin n, (√t * exp (((1 - t) / (2 * t)) * x r ^ 2)) =
        exp ((n : ℝ) / 2 * log t + ((1 - t) / (2 * t)) * ∑ r : Fin n, x r ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul ht_pos.le, Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
      congr 1; ring
    rw [hprod_eq]
    refine Real.exp_le_exp.2 ?_
    have h1 : (t - δ) * n ≤ ∑ r : Fin n, x r ^ 2 := hx.1
    have h2 : ((1 - t) / (2 * t)) * ((t - δ) * n) ≤ ((1 - t) / (2 * t)) * ∑ r : Fin n, x r ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) (by positivity))
    have h3 : -((n : ℝ) / 2) * ((t - 1 - log t) + δ * (1 - t) / t) =
        (n : ℝ) / 2 * log t + ((1 - t) / (2 * t)) * ((t - δ) * n) := by
      field_simp [ht_pos.ne']; ring
    linarith
  have hμ1_ge : ENNReal.ofReal (exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * (1 - t) / t))) * μt E ≤ μ1 E := by
    rw [show μ1 = _ from hpi_dens 1 one_ne_zero, show μt = _ from hpi_dens (Real.toNNReal t) ht_ne,
      withDensity_apply _ hE_meas, withDensity_apply _ hE_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' hE_meas (ae_of_all _ fun x hx => hdens_ratio x hx)
  -- Compute `μt E` by scaling `y ↦ √t • y`
  have hμt_map : μ1.map (fun y : Fin n → ℝ => fun r => √t * y r) = μt := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hm : Measurable (fun y : Fin n → ℝ => fun r => √t * y r) :=
      Measurable.of_eval fun r => measurable_const.mul (measurable_pi_apply r)
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun y : Fin n → ℝ => fun r => √t * y r) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun r => (fun a : ℝ => √t * a) ⁻¹' s r) := by ext y; simp
    rw [hpre]
    change (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) 1) _ = _
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1d : (ProbabilityTheory.gaussianReal (0 : ℝ) 1).map (fun a : ℝ => √t * a) =
        ProbabilityTheory.gaussianReal (0 : ℝ) (Real.toNNReal t) := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul]
      simp only [mul_zero]
      congr 1
      ext
      simp [ht_nn, Real.sq_sqrt ht_pos.le]
    rw [← h1d, Measure.map_apply (measurable_const_mul √t) (hs r)]
  -- Chebyshev bound: `μt E ≥ 1 / 2`
  have hμt_ge_half : (1 / 2 : ℝ) ≤ μt.real E := by
    have hpre_E : (fun y : Fin n → ℝ => fun r => √t * y r) ⁻¹' E =
        {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, mul_pow, Real.sq_sqrt ht_pos.le,
        ← Finset.mul_sum, abs_le]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · have : (t - δ) / t ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 := by
            rw [div_le_iff₀ ht_pos]
            have hmul : (n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) * t = (t * ∑ r : Fin n, y r ^ 2) / n := by ring
            rw [hmul, le_div_iff₀ hn0]; linarith
          have hsub : (t - δ) / t = 1 - δ / t := by field_simp [ht_pos.ne']
          linarith
        · have : (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 ≤ (t + δ) / t := by
            rw [le_div_iff₀ ht_pos, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hn0]; linarith
          have hadd : (t + δ) / t = 1 + δ / t := by field_simp [ht_pos.ne']
          linarith
      · rintro ⟨h1, h2⟩
        have h1' : (t - δ) / t ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 := by
          have : (t - δ) / t = 1 - δ / t := by field_simp [ht_pos.ne']
          linarith
        have h2' : (n : ℝ)⁻¹ * ∑ r : Fin n, y r ^ 2 ≤ (t + δ) / t := by
          have : (t + δ) / t = 1 + δ / t := by field_simp [ht_pos.ne']
          linarith
        constructor
        · rw [div_le_iff₀ ht_pos, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn0] at h1'; linarith
        · rw [le_div_iff₀ ht_pos, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hn0] at h2'; linarith
    have hμt_eq : μt.real E = μ1.real {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t} := by
      have hm : Measurable (fun y : Fin n → ℝ => fun r => √t * y r) :=
        Measurable.of_eval fun r => measurable_const.mul (measurable_pi_apply r)
      rw [← hμt_map, Measure.real, Measure.real, Measure.map_apply hm hE_meas, hpre_E]
    rw [hμt_eq]
    -- Use `pi_chi2_var`
    obtain ⟨hint, hE_var⟩ := pi_chi2_var hn_pos
    have hcompl_le : μ1.real {y : Fin n → ℝ | δ / t < |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|} ≤ 1 / 2 := by
      have hsub : {y : Fin n → ℝ | δ / t < |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|} ⊆
          {y | (δ / t) ^ 2 ≤ ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        have h := pow_le_pow_left₀ (by positivity) hy.le 2
        rwa [sq_abs] at h
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ1)
        (f := fun y => ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2)
        (ae_of_all _ fun y => sq_nonneg _) hint ((δ / t) ^ 2)
      have h1 : μ1.real {y | (δ / t) ^ 2 ≤ ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2} ≤
          ((1 + C4) / n) / (δ / t) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos (div_pos hδ_pos ht_pos)), mul_comm]
        have hE' : ∫ y, ((n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1) ^ 2 ∂μ1 ≤ (1 + C4) / n := by
          rw [hE_var]; exact div_le_div_of_nonneg_right (by linarith) hn0.le
        exact hmk.trans hE'
      have h2 : ((1 + C4) / n) / (δ / t) ^ 2 ≤ 1 / 2 := by
        rw [div_div, div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ (sq_pos_of_pos (div_pos hδ_pos ht_pos))).1 hn1
        linarith
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (h1.trans h2)
    have hms_le : MeasurableSet {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t} := by
      have hc : Continuous (fun y : Fin n → ℝ => |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|) := by fun_prop
      exact measurableSet_le hc.measurable measurable_const
    have hcompl_eq : {y : Fin n → ℝ | |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1| ≤ δ / t}ᶜ =
        {y | δ / t < |(n : ℝ)⁻¹ * (∑ r : Fin n, y r ^ 2) - 1|} := by ext y; simp [not_le]
    have hprob := probReal_compl_eq_one_sub (μ := μ1) hms_le
    rw [hcompl_eq] at hprob
    linarith
  -- Combine `hμ1_ge` and `hμt_ge_half`
  have hsub_s : (fun ω : Noise n p 1 → ℝ => fun r : Fin n => hc ω r 0) ⁻¹' E ⊆
      {ω | sqn (hc ω) ≤ s * n} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E] at hω ⊢
    have hsq : sqn (hc ω) = ∑ r : Fin n, hc ω r 0 ^ 2 := by
      simp [sqn, frob, pow_two]
    rw [hsq]
    exact hω.2.trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
  have hgam_ge : μ1.real E ≤ (gam n p 1).real {ω | sqn (hc ω) ≤ s * n} := by
    rw [← hmp_hc.map_eq, Measure.real, Measure.map_apply hmp_hc.measurable hE_meas]
    exact measureReal_mono hsub_s (measure_ne_top _ _)
  have hreal_ge : exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * (1 - t) / t)) * μt.real E ≤ μ1.real E := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ1 E) hμ1_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h1
    exact h1
  have hhalf_ge : exp (-((n : ℝ) / 2) * (s - 1 - log s + ε)) ≤
      exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * (1 - t) / t)) * (1 / 2) := by
    have h2eq : (1 / 2 : ℝ) = exp (-log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
    rw [h2eq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hn2' : 4 * log 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hn2
    nlinarith
  have hstep : exp (-((n : ℝ) / 2) * ((t - 1 - log t) + δ * (1 - t) / t)) * (1 / 2) ≤ μ1.real E :=
    (mul_le_mul_of_nonneg_left hμt_ge_half (exp_pos _).le).trans hreal_ge
  exact hhalf_ge.trans (hstep.trans hgam_ge)

set_option maxHeartbeats 400000 in
private lemma two_point_tail_bound {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {R₁ R₂ : Mat p 1} (hR₁ : R₁ ∈ shell p one1) (hR₂ : R₂ ∈ shell p one1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let q := frob R₁ R₂ / p
    (gam n p 1).real {ω | sqn (Xc ω * R₁) ≤ s * n ∧ sqn (Xc ω * R₂) ≤ s * n} ≤
      exp (-(n : ℝ) * (s - 1 - log s)) * (1 - (1 - s) ^ 2 * q ^ 2) ^ (-(n : ℝ) / 2) := by
  intro q
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hf1 : frob R₁ R₁ = p := by rw [frob_eq_trace_of_shell hR₁]; simp [one1, Matrix.trace]
  have hf2 : frob R₂ R₂ = p := by rw [frob_eq_trace_of_shell hR₂]; simp [one1, Matrix.trace]
  have hq_abs : |q| ≤ 1 := by
    simp only [q, abs_div, abs_of_pos hp0, div_le_one hp0]
    have h := abs_frob_le R₁ R₂
    rw [hf1, hf2, Real.mul_self_sqrt hp0.le] at h
    exact h
  have hq_sq : q ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2).trans (by norm_num)
  set u : ℝ := (1 - s) / s
  have hu : 0 < u := div_pos (by linarith [hs.2]) hs.1
  -- Markov inequality on `exp (-(u/2) * (sqn (Xc R₁) + sqn (Xc R₂)))`
  have hmarkov : (gam n p 1).real {ω | sqn (Xc ω * R₁) ≤ s * n ∧ sqn (Xc ω * R₂) ≤ s * n} ≤
      exp (u * s * n) * ∫ ω, exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂))) ∂(gam n p 1) := by
    have hsub : {ω : Noise n p 1 → ℝ | sqn (Xc ω * R₁) ≤ s * n ∧ sqn (Xc ω * R₂) ≤ s * n} ⊆
        {ω | exp (-u * s * n) ≤ exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂)))} := by
      intro ω ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq]
      refine Real.exp_le_exp.2 ?_
      have : (u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂)) ≤ (u / 2) * (2 * s * n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hint : Integrable (fun ω : Noise n p 1 → ℝ =>
        exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂)))) (gam n p 1) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
      · refine (Real.continuous_exp.comp ?_).aestronglyMeasurable
        simp only [sqn, frob, Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
        fun_prop
      · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_one_iff]
        have h1 : 0 ≤ sqn (Xc ω * R₁) := frob_self_nonneg _
        have h2 : 0 ≤ sqn (Xc ω * R₂) := frob_self_nonneg _
        nlinarith
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gam n p 1)
      (f := fun ω => exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂))))
      (ae_of_all _ fun ω => (exp_pos _).le) hint (exp (-u * s * n))
    have h2 : (gam n p 1).real {ω | sqn (Xc ω * R₁) ≤ s * n ∧ sqn (Xc ω * R₂) ≤ s * n} ≤
        (gam n p 1).real {ω | exp (-u * s * n) ≤ exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂)))} :=
      measureReal_mono hsub (measure_ne_top _ _)
    have h3 := (mul_le_mul_of_nonneg_left h2 (exp_pos (-u * s * n)).le).trans h1
    have h4 : exp (u * s * n) * exp (-u * s * n) = 1 := by rw [← Real.exp_add]; simp
    have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (u * s * n)).le
    rw [← mul_assoc, h4, one_mul] at h5
    exact h5
  -- Evaluate the MGF via `lem_process` (with `k = 1` if `|q| = 1`, `k = 2` if `|q| < 1`)
  have hmgf : ∫ ω, exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂))) ∂(gam n p 1) =
      ((1 + u) ^ 2 - u ^ 2 * q ^ 2) ^ (-(n : ℝ) / 2) := by
    by_cases hq1 : |q| = 1
    · have hq2 : q ^ 2 = 1 := by rw [← sq_abs, hq1]; norm_num
      have hR2_eq : R₂ = q • R₁ := by
        have hdiff : frob (R₂ - q • R₁) (R₂ - q • R₁) = 0 := by
          have hexp : frob (R₂ - q • R₁) (R₂ - q • R₁) =
              frob R₂ R₂ - 2 * q * frob R₁ R₂ + q ^ 2 * frob R₁ R₁ := by
            simp only [frob, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            calc ∑ i, ∑ j, (R₂ i j - q * R₁ i j) * (R₂ i j - q * R₁ i j)
                = ∑ i, ∑ j, (R₂ i j * R₂ i j - 2 * q * (R₁ i j * R₂ i j) + q ^ 2 * (R₁ i j * R₁ i j)) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              _ = _ := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h12 : frob R₁ R₂ = q * p := (div_eq_iff hp0.ne').1 rfl
          rw [hexp, hf1, hf2, h12]
          nlinarith [hq2]
        ext i j
        have hnn : ∀ i' : Fin p, 0 ≤ ∑ j' : Fin 1, (R₂ i' j' - q * R₁ i' j') * (R₂ i' j' - q * R₁ i' j') :=
          fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hnn i').1 hdiff i (Finset.mem_univ i)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => mul_self_nonneg _).1 hi j (Finset.mem_univ j)
        have h0 := mul_self_eq_zero.1 hj
        simp only [Matrix.smul_apply, smul_eq_mul]; linarith
      have hsq_eq : ∀ ω : Noise n p 1 → ℝ,
          sqn (Xc ω * R₁) + sqn (Xc ω * R₂) = 2 * sqn (Xc ω * R₁) := fun ω => by
        rw [hR2_eq, Matrix.mul_smul]
        have h2 : sqn (q • (Xc ω * R₁)) = q ^ 2 * sqn (Xc ω * R₁) := by
          simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h2, hq2, one_mul]; ring
      simp_rw [hsq_eq]
      -- Use `lem_process` (`k = 1`) to replace `Xc ω * R₁` by `hc ω`
      have hlaw := (lem_process (n := n) (p := p) (k := 1) hp one1 one1 (by simp [one1])
        ({0} : Set (Mat n 1)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
        (fun _ h => absurd h (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
        ⟨(integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V1, Vt, mmSet]),
         (integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V0, Vt, mmSet])⟩
        (fun _ h => absurd h (Set.notMem_empty _))).2.2.2.1 R₁ hR₁
      have hcont_g : Continuous (fun y : Mat n 1 => exp (-(u / 2) * (2 * sqn y))) := by
        refine Real.continuous_exp.comp ?_
        simp only [sqn, frob]; fun_prop
      have hXc_m : Measurable (fun ω : Noise n p 1 → ℝ => Xc ω * R₁) := by
        refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
        simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
      have hhc_m : Measurable (fun ω : Noise n p 1 → ℝ => hc ω * one1ᵀ) := by
        refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
        simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
      have heq_hc : ∫ ω, exp (-(u / 2) * (2 * sqn (Xc ω * R₁))) ∂(gam n p 1) =
          ∫ ω, exp (-u * sqn (hc ω)) ∂(gam n p 1) := by
        have h1 : ∫ ω, exp (-(u / 2) * (2 * sqn (Xc ω * R₁))) ∂(gam n p 1) =
            ∫ y, exp (-(u / 2) * (2 * sqn y)) ∂((gam n p 1).map (fun ω => Xc ω * R₁)) := by
          rw [integral_map hXc_m.aemeasurable hcont_g.aestronglyMeasurable]
        have h2 : ∫ y, exp (-(u / 2) * (2 * sqn y)) ∂((gam n p 1).map (fun ω => hc ω * one1ᵀ)) =
            ∫ ω, exp (-(u / 2) * (2 * sqn (hc ω * one1ᵀ))) ∂(gam n p 1) :=
          integral_map hhc_m.aemeasurable hcont_g.aestronglyMeasurable
        rw [h1, hlaw, h2]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [one1, Matrix.transpose_one, Matrix.mul_one]
        congr 1; ring
      rw [heq_hc]
      let f : Noise n p 1 → ℝ → ℝ := fun e x =>
        match e with | Sum.inr (Sum.inr _) => exp (-u * x ^ 2) | _ => 1
      have hprod : ∀ ω : Noise n p 1 → ℝ, exp (-u * sqn (hc ω)) = ∏ e : Noise n p 1, f e (ω e) := fun ω => by
        have hsq : sqn (hc ω) = ∑ r : Fin n, ω (Sum.inr (Sum.inr (r, 0))) ^ 2 := by
          simp [sqn, frob, hc, Xof, Matrix.of_apply, pow_two]
        rw [hsq, Finset.mul_sum, Real.exp_sum]
        have hsplit : ∏ e : Noise n p 1, f e (ω e) =
            (∏ _e : Fin n × Fin p, (1 : ℝ)) * ((∏ _e : Fin p × Fin 1, (1 : ℝ)) *
              ∏ e : Fin n × Fin 1, exp (-u * ω (Sum.inr (Sum.inr e)) ^ 2)) := by
          simp [Fintype.prod_sum_type, f]
        rw [hsplit]; simp [Fintype.prod_prod_type]
      simp_rw [hprod]
      have hpi := MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
      change ∫ ω, (∏ e : Noise n p 1, f e (ω e)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = _
      rw [hpi]
      have hsplit : ∏ e : Noise n p 1, ∫ x, f e x ∂(ProbabilityTheory.gaussianReal 0 1) =
          ∏ _e : Fin n × Fin 1, (1 + 2 * u) ^ (-(1 / 2 : ℝ)) := by
        simp only [Fintype.prod_sum_type, f, integral_const, probReal_univ, one_smul, Finset.prod_const_one, one_mul]
        exact Finset.prod_congr rfl fun _ _ => integral_exp_neg_mul_sq_N01 hu.le
      rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have halg : (1 + u) ^ 2 - u ^ 2 * q ^ 2 = 1 + 2 * u := by rw [hq2]; ring
      rw [halg]; congr 1; ring
    · -- Case `|q| < 1`: use `lem_process` with `k = 2`!
      have hq_lt : |q| < 1 := lt_of_le_of_ne hq_abs hq1
      have h1pq : 0 < 1 + q := by linarith [(abs_lt.1 hq_lt).1]
      have h1mq : 0 < 1 - q := by linarith [(abs_lt.1 hq_lt).2]
      let R : Mat p 2 := Matrix.of fun c a =>
        if a = 0 then (√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0)
        else (√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0)
      have hR_shell : R ∈ shell p (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        show Rᵀ * R = (p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        have h12 : frob R₁ R₂ = q * p := (div_eq_iff hp0.ne').1 rfl
        have hsum1 : ∑ c : Fin p, R₁ c 0 * R₁ c 0 = p := by simpa [frob] using hf1
        have hsum2 : ∑ c : Fin p, R₂ c 0 * R₂ c 0 = p := by simpa [frob] using hf2
        have hsum12 : ∑ c : Fin p, R₁ c 0 * R₂ c 0 = q * p := by simpa [frob] using h12
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Matrix.smul_apply,
            smul_eq_mul, Matrix.one_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
            mul_one, mul_zero]
        · have hsp : ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 + R₂ c 0) = 2 * (1 + q) * p := by
            calc ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 + R₂ c 0)
                = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 + 2 * (R₁ c 0 * R₂ c 0) + R₂ c 0 * R₂ c 0) :=
                  Finset.sum_congr rfl fun c _ => by ring
              _ = p + 2 * (q * p) + p := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hsum2, hsum12]
              _ = 2 * (1 + q) * p := by ring
          calc ∑ c : Fin p, (√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0) * ((√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0))
              = ((√(2 * (1 + q)))⁻¹) ^ 2 * ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 + R₂ c 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            _ = (2 * (1 + q))⁻¹ * (2 * (1 + q) * p) := by
                rw [inv_pow, Real.sq_sqrt (by positivity), hsp]
            _ = p := by field_simp [(by positivity : 2 * (1 + q) ≠ 0)]
        · have h0 : ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 - R₂ c 0) = 0 := by
            calc ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 - R₂ c 0)
                = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 - R₂ c 0 * R₂ c 0) :=
                  Finset.sum_congr rfl fun c _ => by ring
              _ = p - p := by rw [Finset.sum_sub_distrib, hsum1, hsum2]
              _ = 0 := sub_self _
          calc ∑ c : Fin p, (√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0) * ((√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0))
              = (√(2 * (1 + q)))⁻¹ * (√(2 * (1 - q)))⁻¹ * ∑ c : Fin p, (R₁ c 0 + R₂ c 0) * (R₁ c 0 - R₂ c 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            _ = 0 := by rw [h0, mul_zero]
        · have h0 : ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 + R₂ c 0) = 0 := by
            calc ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 + R₂ c 0)
                = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 - R₂ c 0 * R₂ c 0) :=
                  Finset.sum_congr rfl fun c _ => by ring
              _ = p - p := by rw [Finset.sum_sub_distrib, hsum1, hsum2]
              _ = 0 := sub_self _
          calc ∑ c : Fin p, (√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0) * ((√(2 * (1 + q)))⁻¹ * (R₁ c 0 + R₂ c 0))
              = (√(2 * (1 - q)))⁻¹ * (√(2 * (1 + q)))⁻¹ * ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 + R₂ c 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            _ = 0 := by rw [h0, mul_zero]
        · have hsm : ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 - R₂ c 0) = 2 * (1 - q) * p := by
            calc ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 - R₂ c 0)
                = ∑ c : Fin p, (R₁ c 0 * R₁ c 0 - 2 * (R₁ c 0 * R₂ c 0) + R₂ c 0 * R₂ c 0) :=
                  Finset.sum_congr rfl fun c _ => by ring
              _ = p - 2 * (q * p) + p := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2, hsum12]
              _ = 2 * (1 - q) * p := by ring
          calc ∑ c : Fin p, (√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0) * ((√(2 * (1 - q)))⁻¹ * (R₁ c 0 - R₂ c 0))
              = ((√(2 * (1 - q)))⁻¹) ^ 2 * ∑ c : Fin p, (R₁ c 0 - R₂ c 0) * (R₁ c 0 - R₂ c 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            _ = (2 * (1 - q))⁻¹ * (2 * (1 - q) * p) := by
                rw [inv_pow, Real.sq_sqrt (by positivity), hsm]
            _ = p := by field_simp [(by positivity : 2 * (1 - q) ≠ 0)]
      -- Parallelogram identity: `sqn (X R₁) + sqn (X R₂) = ∑ r, ((1+q) (X R)_{r,0}² + (1-q) (X R)_{r,1}²)`
      let Q2 : Mat n 2 → ℝ := fun Y => ∑ r : Fin n, ((1 + q) * Y r 0 ^ 2 + (1 - q) * Y r 1 ^ 2)
      have hpara : ∀ X : Matrix (Fin n) (Fin p) ℝ,
          sqn (X * R₁) + sqn (X * R₂) = Q2 (X * R) := fun X => by
        simp only [sqn, frob, Q2, Fin.sum_univ_one]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h0 : (X * R) r 0 = (√(2 * (1 + q)))⁻¹ * ((X * R₁) r 0 + (X * R₂) r 0) := by
          simp only [Matrix.mul_apply, R, Matrix.of_apply, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
        have h1 : (X * R) r 1 = (√(2 * (1 - q)))⁻¹ * ((X * R₁) r 0 - (X * R₂) r 0) := by
          simp only [Matrix.mul_apply, R, Matrix.of_apply, one_ne_zero, ↓reduceIte, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [h0, h1, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [(by positivity : 1 + q ≠ 0), (by positivity : 1 - q ≠ 0)]
        ring
      -- Relate `gam n p 1` and `gam n p 2` via their common `Sum.inl` marginal `gaussV (Fin n × Fin p) 1`
      have hmp_inl : ∀ k : ℕ, MeasurePreserving (fun ω : Noise n p k → ℝ => fun e : Fin n × Fin p => ω (Sum.inl e))
          (gam n p k) (gaussV (E := Fin n × Fin p) 1) := fun k => by
        refine ⟨Measurable.of_eval fun e => measurable_pi_apply (Sum.inl e), ?_⟩
        symm
        refine Measure.pi_eq fun s hs => ?_
        have hm : Measurable (fun ω : Noise n p k → ℝ => fun e : Fin n × Fin p => ω (Sum.inl e)) :=
          Measurable.of_eval fun e => measurable_pi_apply (Sum.inl e)
        rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
        have hpre : (fun ω : Noise n p k → ℝ => fun e : Fin n × Fin p => ω (Sum.inl e)) ⁻¹' Set.univ.pi s =
            Set.univ.pi (fun e : Noise n p k => match e with | Sum.inl ij => s ij | _ => Set.univ) := by
          ext ω; simp only [Set.mem_preimage, Set.mem_univ_pi]
          exact ⟨fun h e => by rcases e with ij | _ | _ <;> [exact h ij; trivial; trivial], fun h ij => h (Sum.inl ij)⟩
        rw [hpre]
        change (Measure.pi fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) _ = _
        rw [Measure.pi_pi]; simp [Fintype.prod_sum_type]
      let G : (Fin n × Fin p → ℝ) → ℝ := fun Xv => exp (-(u / 2) * Q2 (((√(p : ℝ))⁻¹ • Xof Xv) * R))
      have hG_int : Integrable G (gaussV (E := Fin n × Fin p) 1) := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun Xv => ?_)
        · refine (Real.continuous_exp.comp ?_).aestronglyMeasurable
          simp only [Q2, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
        · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_one_iff]
          have hQ0 : 0 ≤ Q2 (((√(p : ℝ))⁻¹ • Xof Xv) * R) :=
            Finset.sum_nonneg fun r _ => add_nonneg (mul_nonneg h1pq.le (sq_nonneg _)) (mul_nonneg h1mq.le (sq_nonneg _))
          nlinarith
      have h12_eq : ∫ ω, exp (-(u / 2) * (sqn (Xc ω * R₁) + sqn (Xc ω * R₂))) ∂(gam n p 1) =
          ∫ ω, exp (-(u / 2) * Q2 (Xc ω * R)) ∂(gam n p 2) := by
        simp_rw [hpara]
        exact (integral_comp_mp (hmp_inl 1) hG_int).trans (integral_comp_mp (hmp_inl 2) hG_int).symm
      rw [h12_eq]
      -- Apply `lem_process` with `k = 2` to replace `Xc ω * R` by `hc ω`
      have hlaw2 := (lem_process (n := n) (p := p) (k := 2) hp (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (by simp)
        ({0} : Set (Mat n 2)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
        (fun _ h => absurd h (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
        ⟨(integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V1, Vt, mmSet]),
         (integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V0, Vt, mmSet])⟩
        (fun _ h => absurd h (Set.notMem_empty _))).2.2.2.1 R hR_shell
      have hcont_Q : Continuous (fun Y : Mat n 2 => exp (-(u / 2) * Q2 Y)) := by
        refine Real.continuous_exp.comp ?_
        simp only [Q2]; fun_prop
      have hXc2_m : Measurable (fun ω : Noise n p 2 → ℝ => Xc ω * R) := by
        refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
        simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
      have hhc2_m : Measurable (fun ω : Noise n p 2 → ℝ => hc ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) := by
        refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
        simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
      have heq_hc2 : ∫ ω, exp (-(u / 2) * Q2 (Xc ω * R)) ∂(gam n p 2) =
          ∫ ω, exp (-(u / 2) * Q2 (hc ω)) ∂(gam n p 2) := by
        have ha : ∫ ω, exp (-(u / 2) * Q2 (Xc ω * R)) ∂(gam n p 2) =
            ∫ Y, exp (-(u / 2) * Q2 Y) ∂((gam n p 2).map (fun ω => Xc ω * R)) :=
          (integral_map hXc2_m.aemeasurable hcont_Q.aestronglyMeasurable).symm
        have hb : ∫ Y, exp (-(u / 2) * Q2 Y) ∂((gam n p 2).map (fun ω => hc ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) =
            ∫ ω, exp (-(u / 2) * Q2 (hc ω * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) ∂(gam n p 2) :=
          integral_map hhc2_m.aemeasurable hcont_Q.aestronglyMeasurable
        rw [ha, hlaw2, hb]
        simp only [Matrix.transpose_one, Matrix.mul_one]
      rw [heq_hc2]
      -- Factor over `Noise n p 2`
      let f : Noise n p 2 → ℝ → ℝ := fun e x =>
        match e with
        | Sum.inr (Sum.inr (_, a)) =>
            if a = 0 then exp (-(u * (1 + q) / 2) * x ^ 2) else exp (-(u * (1 - q) / 2) * x ^ 2)
        | _ => 1
      have hprod : ∀ ω : Noise n p 2 → ℝ, exp (-(u / 2) * Q2 (hc ω)) = ∏ e : Noise n p 2, f e (ω e) := fun ω => by
        simp only [Q2, Finset.mul_sum, Real.exp_sum, mul_add, Real.exp_add]
        have hsplit : ∏ e : Noise n p 2, f e (ω e) =
            (∏ _e : Fin n × Fin p, (1 : ℝ)) * ((∏ _e : Fin p × Fin 2, (1 : ℝ)) *
              ∏ r : Fin n, ∏ a : Fin 2, f (Sum.inr (Sum.inr (r, a))) (ω (Sum.inr (Sum.inr (r, a))))) := by
          simp [Fintype.prod_sum_type, Fintype.prod_prod_type, f]
        rw [hsplit]
        simp only [Finset.prod_const_one, one_mul, Fin.prod_univ_two, f, ↓reduceIte, one_ne_zero]
        refine Finset.prod_congr rfl fun r _ => ?_
        simp only [hc, Xof, Matrix.of_apply]
        congr 1 <;> congr 1 <;> ring
      simp_rw [hprod]
      have hpi := MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Noise n p 2 => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
      change ∫ ω, (∏ e : Noise n p 2, f e (ω e)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = _
      rw [hpi]
      have hsplit : ∏ e : Noise n p 2, ∫ x, f e x ∂(ProbabilityTheory.gaussianReal 0 1) =
          ∏ _r : Fin n, ((1 + u * (1 + q)) ^ (-(1 / 2 : ℝ)) * (1 + u * (1 - q)) ^ (-(1 / 2 : ℝ))) := by
        simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, f, integral_const, probReal_univ,
          one_smul, Finset.prod_const_one, one_mul, Fin.prod_univ_two, ↓reduceIte, one_ne_zero]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [integral_exp_neg_mul_sq_N01 (by positivity), integral_exp_neg_mul_sq_N01 (by positivity)]
        congr 1 <;> congr 1 <;> ring
      rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hbase : (1 + u * (1 + q)) ^ (-(1 / 2 : ℝ)) * (1 + u * (1 - q)) ^ (-(1 / 2 : ℝ)) =
          ((1 + u) ^ 2 - u ^ 2 * q ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith [hq_sq])]
      congr 1; ring
  rw [hmgf] at hmarkov
  refine hmarkov.trans (le_of_eq ?_)
  have hbase_eq : (1 + u) ^ 2 - u ^ 2 * q ^ 2 = s⁻¹ ^ 2 * (1 - (1 - s) ^ 2 * q ^ 2) := by
    simp only [u]; field_simp [hs.1.ne']; ring
  have h1mq2 : 0 < 1 - (1 - s) ^ 2 * q ^ 2 := by
    have h1 : (1 - s) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg (1 - s), hq_sq]
  rw [hbase_eq, Real.mul_rpow (by positivity) h1mq2.le, ← mul_assoc]
  congr 1
  rw [inv_pow, Real.inv_rpow (sq_nonneg s), ← Real.rpow_neg (sq_nonneg s),
    ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le, Real.rpow_def_of_pos hs.1, ← Real.exp_add]
  congr 1
  simp only [u]; field_simp [hs.1.ne']; ring

/-- A code on the shell, with `I_L` the whole sphere and `f = 0`, is in the setting of `sec:secmom`. -/
lemma secMomSetting_code {n p M : ℕ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (code : Fin M → Mat p 1)
    (hc : ∀ i, code i ∈ shell p one1) :
    SecMomSetting one1 one1 (shell n one1 (m := n)) code (fun _ _ => 0) :=
  { hn := hn
    hp := hp
    hM := hM
    hQL := by simpa [one1] using Matrix.PosSemidef.one
    hQR := by simpa [one1] using Matrix.PosSemidef.one
    cpt := isCompact_shell_one1 n
    ne := shell_one1_nonempty hn
    sub := fun _ hL => hL
    hR := hc
    bdd := ⟨0, fun _ _ _ => by simp⟩ }

/-- For a code on the shell, `N_n(x n) = M P(|h|² ≤ x² n)`. -/
lemma Nn_code_eq {n p M : ℕ} (hn : 0 < n) (hp : 0 < p) (code : Fin M → Mat p 1)
    (hcs : ∀ i, code i ∈ shell p one1) (x : ℝ) (hx : 0 ≤ x) :
    Nn (n := n) (shell n one1 (m := n)) code (fun _ _ => 0) (x * n) =
      (M : ℝ) * (gam n p 1).real {ω | sqn (hc ω) ≤ x ^ 2 * n} := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlaw := (lem_process (n := n) (p := p) (k := 1) hp one1 one1 (by simp [one1])
    ({0} : Set (Mat n 1)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
    (fun _ hm => absurd hm (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
    ⟨(integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V1, Vt, mmSet]),
     (integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V0, Vt, mmSet])⟩
    (fun _ hm => absurd hm (Set.notMem_empty _))).2.2.2.1
  simp only [Nn]
  have hterm : ∀ i : Fin M,
      (gam n p 1).real {ω | PhiR (shell n one1 (m := n)) (fun _ _ => 0) (code i) (Xc ω * code i) ≤ x * n} =
        (gam n p 1).real {ω | sqn (hc ω) ≤ x ^ 2 * n} := by
    intro i
    have hset : ∀ y : Mat n 1,
        PhiR (shell n one1 (m := n)) (fun _ _ => 0) (code i) y ≤ x * n ↔ sqn y ≤ x ^ 2 * n := fun y => by
      rw [PhiR_shell_one1 hn]
      rw [Real.sqrt_le_iff]
      exact ⟨fun ⟨_, h2⟩ => by nlinarith, fun h2 => ⟨by positivity, by nlinarith⟩⟩
    have hms : MeasurableSet {y : Mat n 1 | sqn y ≤ x ^ 2 * n} := by
      have hc : Continuous (fun y : Mat n 1 => sqn y) := by simp only [sqn, frob]; fun_prop
      exact measurableSet_le hc.measurable measurable_const
    have hXc_m : Measurable (fun ω : Noise n p 1 → ℝ => Xc ω * code i) := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
      simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
    have hhc_m : Measurable (fun ω : Noise n p 1 → ℝ => hc ω * one1ᵀ) := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
      simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
    have h1 : (gam n p 1).real {ω | PhiR (shell n one1 (m := n)) (fun _ _ => 0) (code i) (Xc ω * code i) ≤ x * n} =
        ((gam n p 1).map (fun ω => Xc ω * code i)).real {y | sqn y ≤ x ^ 2 * n} := by
      rw [Measure.real, Measure.real, Measure.map_apply hXc_m hms]
      congr 2; ext ω; exact hset (Xc ω * code i)
    have h2 : ((gam n p 1).map (fun ω => hc ω * one1ᵀ)).real {y | sqn y ≤ x ^ 2 * n} =
        (gam n p 1).real {ω | sqn (hc ω) ≤ x ^ 2 * n} := by
      rw [Measure.real, Measure.real, Measure.map_apply hhc_m hms]
      congr 2; ext ω; simp [one1]
    rw [h1, hlaw (code i) (hcs i), h2]
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The first-moment bound for a code on the shell: `P(V₁ ≤ √s n) ≤ M e^{−(n/2)(s − 1 − log s)}`. -/
lemma prob_V1_code_le {n p M : ℕ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) (code : Fin M → Mat p 1)
    (hcs : ∀ i, code i ∈ shell p one1) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (gam n p 1).real {ω | V1 (shell n one1 (m := n)) (range code) (fun _ _ => 0) ω ≤ √s * n} ≤
      (M : ℝ) * exp (-((n : ℝ) / 2) * (s - 1 - log s)) := by
  have h1 := prob_V1_le_Nn (secMomSetting_code (n := n) hn hp hM code hcs) (√s * n)
  rw [Nn_code_eq hn hp code hcs _ (Real.sqrt_nonneg _), Real.sq_sqrt hs.1.le] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (chi2_lower_tail_ub (p := p) hn hs) (Nat.cast_nonneg _))

set_option maxHeartbeats 400000 in
/-- **`prop:fixedcode`** (a). If `limsup_p T_p((1 − s_γ)²) ≤ 0`, then `V₁/n → √s_γ` in probability,
`E V₁/n → √s_γ`, and `limsup (E V₁ − E V₀⁰)/n ≤ 0`. -/
theorem prop_fixedcode_a {α γ : ℝ} {n p M : ℕ → ℕ} {code : ∀ j, Fin (M j) → Mat (p j) 1}
    (h : FixedCodes α γ n p M code) (hT : TpLimsupNonpos (n := n) code ((1 - sgam α γ) ^ 2)) :
    ConvProb (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j)) 0 ω / n j) (√(sgam α γ)) ∧
      Tendsto (fun j => (∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1) / n j)
        atTop (𝓝 (√(sgam α γ))) ∧
      LimsupLe (fun j => ((∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1) -
        ∫ ω, V0 0 one1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1) / n j) 0 := by
  have hα0 : 0 < α := by linarith [h.hα]
  obtain ⟨hsg_ioo, hI_sg, hI_gt, hI_lt⟩ := sgam_props hα0 h.hγ
  have hsg0 : 0 < sgam α γ := hsg_ioo.1
  have hsg1 : sgam α γ < 1 := hsg_ioo.2
  have hn_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_n_atTop hα0 h.sizes
  have hp_top : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.sizes.tend
  -- Build `SecMomSeq`
  have hseq : SecMomSeq 1 α one1 one1 n p M (fun j => shell (n j) one1) code (fun _ _ _ => 0) :=
    { hα := hα0
      sizes := h.sizes
      setting := fun j =>
        { hn := (h.sizes.pos j).1
          hp := (h.sizes.pos j).2
          hM := h.hM j
          hQL := by simpa [one1] using Matrix.PosSemidef.one
          hQR := by simpa [one1] using Matrix.PosSemidef.one
          cpt := isCompact_shell_one1 (n j)
          ne := shell_one1_nonempty (h.sizes.pos j).1
          sub := fun _ hL => hL
          hR := h.shell j
          bdd := ⟨0, fun _ _ _ => by simp⟩ } }
  -- Express `Nn` in terms of `M j` and `P(χ²_{n j} ≤ x² n j)`
  have hNn_eq : ∀ (j : ℕ) (x : ℝ), 0 ≤ x →
      Nn (n := n j) (shell (n j) one1) (code j) (fun _ _ => 0) (x * n j) =
        (M j : ℝ) * (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ x ^ 2 * n j} := by
    intro j x hx
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.sizes.pos j).1
    have hlaw := (lem_process (n := n j) (p := p j) (k := 1) (h.sizes.pos j).2 one1 one1 (by simp [one1])
      ({0} : Set (Mat (n j) 1)) ∅ (fun _ _ => 0) (Set.singleton_nonempty 0)
      (fun _ hm => absurd hm (Set.notMem_empty _)) (fun _ => ⟨by simp, by simp⟩)
      ⟨(integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V1, Vt, mmSet]),
       (integrable_const (0 : ℝ)).congr (ae_of_all _ fun ω => by simp [V0, Vt, mmSet])⟩
      (fun _ hm => absurd hm (Set.notMem_empty _))).2.2.2.1
    simp only [Nn]
    have hterm : ∀ i : Fin (M j),
        (gam (n j) (p j) 1).real {ω | PhiR (shell (n j) one1) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ x * n j} =
          (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ x ^ 2 * n j} := by
      intro i
      have hset : ∀ y : Mat (n j) 1,
          PhiR (shell (n j) one1) (fun _ _ => 0) (code j i) y ≤ x * n j ↔ sqn y ≤ x ^ 2 * n j := fun y => by
        rw [PhiR_shell_one1 (h.sizes.pos j).1]
        rw [Real.sqrt_le_iff]
        exact ⟨fun ⟨_, h2⟩ => by nlinarith, fun h2 => ⟨by positivity, by nlinarith⟩⟩
      have hms : MeasurableSet {y : Mat (n j) 1 | sqn y ≤ x ^ 2 * n j} := by
        have hc : Continuous (fun y : Mat (n j) 1 => sqn y) := by simp only [sqn, frob]; fun_prop
        exact measurableSet_le hc.measurable measurable_const
      have hXc_m : Measurable (fun ω : Noise (n j) (p j) 1 → ℝ => Xc ω * code j i) := by
        refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
        simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]; fun_prop
      have hhc_m : Measurable (fun ω : Noise (n j) (p j) 1 → ℝ => hc ω * one1ᵀ) := by
        refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
        simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]; fun_prop
      have h1 : (gam (n j) (p j) 1).real {ω | PhiR (shell (n j) one1) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ x * n j} =
          ((gam (n j) (p j) 1).map (fun ω => Xc ω * code j i)).real {y | sqn y ≤ x ^ 2 * n j} := by
        rw [Measure.real, Measure.real, Measure.map_apply hXc_m hms]
        congr 2; ext ω; exact hset (Xc ω * code j i)
      have h2 : ((gam (n j) (p j) 1).map (fun ω => hc ω * one1ᵀ)).real {y | sqn y ≤ x ^ 2 * n j} =
          (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ x ^ 2 * n j} := by
        rw [Measure.real, Measure.real, Measure.map_apply hhc_m hms]
        congr 2; ext ω; simp [one1]
      rw [h1, hlaw (code j i) (h.shell j i), h2]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  -- Asymptotics of `Nn(√s * n)`: decays for `s < sgam`, grows for `s ∈ (sgam, 1)`
  let SL : ∀ j, Set (Mat (n j) 1) := fun j => shell (n j) one1
  let Sfm := {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (code j) (fun _ _ => 0) (x * n j) ≤ exp (c * n j)}
  have hSfm_sqrt_lt : ∀ s ∈ Set.Ioo (0 : ℝ) (sgam α γ), √s ∈ Sfm := by
    intro s hs
    have hs_01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hsg1⟩
    have hI : γ < Irate α s := hI_gt s hs
    have hrate_ev : ∀ᶠ j in atTop, log (M j) / p j < γ + (Irate α s - γ) / 4 :=
      h.rate.eventually (gt_mem_nhds (by linarith))
    have hrat_ev : ∀ᶠ j in atTop,
        (Irate α s - γ) / 4 < ((n j : ℝ) / p j - α) * ((s - 1 - log s) / 2) + (Irate α s - γ) / 2 := by
      have hlim : Tendsto (fun j => ((n j : ℝ) / p j - α) * ((s - 1 - log s) / 2) + (Irate α s - γ) / 2)
          atTop (𝓝 ((Irate α s - γ) / 2)) := by
        have h0 := (h.sizes.ratio.sub (tendsto_const_nhds (x := α))).mul_const ((s - 1 - log s) / 2)
        simpa using h0.add (tendsto_const_nhds (x := (Irate α s - γ) / 2))
      exact hlim.eventually (lt_mem_nhds (by linarith))
    have hratio_ub : ∀ᶠ j in atTop, (n j : ℝ) / p j < 2 * α :=
      h.sizes.ratio.eventually (gt_mem_nhds (by linarith))
    refine ⟨-(Irate α s - γ) / (8 * α), div_neg_of_neg_of_pos (by linarith) (by positivity), ?_⟩
    filter_upwards [hrate_ev, hrat_ev, hratio_ub] with j hj_rate hj_rat hj_ub
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (h.sizes.pos j).2
    have hM0 : (0 : ℝ) < M j := Nat.cast_pos.2 (h.hM j)
    rw [hNn_eq j (√s) (Real.sqrt_nonneg _), Real.sq_sqrt hs.1.le]
    have hub := chi2_lower_tail_ub (n := n j) (p := p j) (h.sizes.pos j).1 hs_01
    have hM_eq : (M j : ℝ) = exp (log (M j)) := (Real.exp_log hM0).symm
    calc (M j : ℝ) * (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ s * n j}
        ≤ exp (log (M j)) * exp (-((n j : ℝ) / 2) * (s - 1 - log s)) := by
          rw [← hM_eq]; exact mul_le_mul_of_nonneg_left hub hM0.le
      _ = exp (log (M j) - ((n j : ℝ) / 2) * (s - 1 - log s)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ exp (-(Irate α s - γ) / (8 * α) * n j) := by
          refine Real.exp_le_exp.2 ?_
          have hlogM : log (M j) < (γ + (Irate α s - γ) / 4) * p j := (div_lt_iff₀ hp0).1 hj_rate
          have hIeq : Irate α s = (α / 2) * (s - 1 - log s) := rfl
          have hn_ub : (n j : ℝ) < 2 * α * p j := (div_lt_iff₀ hp0).1 hj_ub
          have hsub : log (M j) - ((n j : ℝ) / 2) * (s - 1 - log s) ≤ -((Irate α s - γ) / 4) * p j := by
            have h1 : ((n j : ℝ) / 2) * (s - 1 - log s) =
                (Irate α s + ((n j : ℝ) / p j - α) * ((s - 1 - log s) / 2)) * p j := by
              rw [hIeq]; field_simp [hp0.ne']; ring
            rw [h1]; nlinarith
          have h2 : -((Irate α s - γ) / 4) * p j ≤ -(Irate α s - γ) / (8 * α) * n j := by
            have : -(Irate α s - γ) / (8 * α) * (2 * α * p j) = -((Irate α s - γ) / 4) * p j := by
              field_simp [hα0.ne']; ring
            have hneg_c : -(Irate α s - γ) / (8 * α) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
            nlinarith
          linarith
  have hSfm_lt : ∀ x < √(sgam α γ), x ∈ Sfm := by
    intro x hx
    set y := max x 0
    have hy_nn : 0 ≤ y := le_max_right _ _
    have hy_lt : y < √(sgam α γ) := max_lt hx (Real.sqrt_pos.2 hsg0)
    set s := max (y ^ 2) (sgam α γ / 2)
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hs_lt : s < sgam α γ := max_lt (by
      have := mul_lt_mul'' hy_lt hy_lt hy_nn hy_nn
      simpa [pow_two, Real.mul_self_sqrt hsg0.le] using this) (by linarith)
    have hx_le : x ≤ √s :=
      (le_max_left x 0).trans (show y ≤ √s by rw [← Real.sqrt_sq hy_nn]; exact Real.sqrt_le_sqrt (le_max_left _ _))
    obtain ⟨c, hc, hev⟩ := hSfm_sqrt_lt s ⟨hs_pos, hs_lt⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev] with j hj
    exact (Nn_mono _ _ _ (mul_le_mul_of_nonneg_right hx_le (Nat.cast_nonneg _))).trans hj
  have hNn_grow : ∀ s ∈ Set.Ioo (sgam α γ) 1, ∃ c > 0,
      ∀ᶠ j in atTop, exp (c * n j) ≤ Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) := by
    intro s hs
    have hs_01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hsg0.trans hs.1, hs.2⟩
    have hI : Irate α s < γ := hI_lt s hs
    set gap := γ - Irate α s
    have hgap : 0 < gap := by linarith
    set ε := gap / (4 * α)
    have hε : 0 < ε := div_pos hgap (by positivity)
    obtain ⟨N0, hN0⟩ := chi2_lower_tail_lb hs_01 hε
    have hn_ge_N0 : ∀ᶠ j in atTop, N0 ≤ n j := by
      filter_upwards [hn_top.eventually (Filter.eventually_ge_atTop (N0 : ℝ))] with j hj
      exact Nat.cast_le.1 hj
    have hrate_ev : ∀ᶠ j in atTop, γ - gap / 4 < log (M j) / p j :=
      h.rate.eventually (lt_mem_nhds (by linarith))
    have hrat_ev : ∀ᶠ j in atTop,
        ((n j : ℝ) / p j - α) * ((s - 1 - log s) / 2) < gap / 4 := by
      have hlim : Tendsto (fun j => ((n j : ℝ) / p j - α) * ((s - 1 - log s) / 2)) atTop (𝓝 0) := by
        simpa using (h.sizes.ratio.sub (tendsto_const_nhds (x := α))).mul_const ((s - 1 - log s) / 2)
      exact hlim.eventually (gt_mem_nhds (by linarith))
    have hratio_ub : ∀ᶠ j in atTop, (n j : ℝ) / p j < 2 * α :=
      h.sizes.ratio.eventually (gt_mem_nhds (by linarith))
    refine ⟨gap / (8 * α), div_pos hgap (by positivity), ?_⟩
    filter_upwards [hn_ge_N0, hrate_ev, hrat_ev, hratio_ub] with j hj_N0 hj_rate hj_rat hj_ub
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (h.sizes.pos j).2
    have hM0 : (0 : ℝ) < M j := Nat.cast_pos.2 (h.hM j)
    rw [hNn_eq j (√s) (Real.sqrt_nonneg _), Real.sq_sqrt hs_01.1.le]
    have hlb := hN0 (n j) hj_N0 (p j)
    have hM_eq : (M j : ℝ) = exp (log (M j)) := (Real.exp_log hM0).symm
    calc exp (gap / (8 * α) * n j)
        ≤ exp (log (M j) - ((n j : ℝ) / 2) * (s - 1 - log s + ε)) := by
          refine Real.exp_le_exp.2 ?_
          have hlogM : (γ - gap / 4) * p j < log (M j) := (lt_div_iff₀ hp0).1 hj_rate
          have hn_ub : (n j : ℝ) < 2 * α * p j := (div_lt_iff₀ hp0).1 hj_ub
          have hIeq : Irate α s = (α / 2) * (s - 1 - log s) := rfl
          have h1 : ((n j : ℝ) / 2) * (s - 1 - log s) =
              (Irate α s + ((n j : ℝ) / p j - α) * ((s - 1 - log s) / 2)) * p j := by
            rw [hIeq]; field_simp [hp0.ne']; ring
          have h2 : ((n j : ℝ) / 2) * ε < (gap / 4) * p j := by
            have : (2 * α * p j / 2) * ε = (gap / 4) * p j := by simp only [ε]; field_simp [hα0.ne']
            nlinarith
          have h3 : gap / (8 * α) * n j < (gap / 4) * p j := by
            have : gap / (8 * α) * (2 * α * p j) = (gap / 4) * p j := by field_simp [hα0.ne']; ring
            nlinarith [div_pos hgap (show 0 < 8 * α by positivity)]
          nlinarith
      _ = exp (log (M j)) * exp (-((n j : ℝ) / 2) * (s - 1 - log s + ε)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (M j : ℝ) * (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ s * n j} := by
          rw [← hM_eq]; exact mul_le_mul_of_nonneg_left hlb hM0.le
  have hSfm_gt : ∀ x > √(sgam α γ), x ∉ Sfm := by
    intro x hx ⟨c, hc, hev⟩
    have hx_pos : 0 < x := lt_trans (Real.sqrt_pos.2 hsg0) hx
    have hx2_gt : sgam α γ < x ^ 2 := by
      have := mul_lt_mul'' hx hx (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      simpa [pow_two, Real.mul_self_sqrt hsg0.le] using this
    set s := min ((x ^ 2 + sgam α γ) / 2) ((sgam α γ + 1) / 2)
    have hs_ioo : s ∈ Set.Ioo (sgam α γ) 1 :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have hsq_le : √s ≤ x := by
      rw [← Real.sqrt_sq hx_pos.le]
      exact Real.sqrt_le_sqrt ((min_le_left _ _).trans (by linarith))
    obtain ⟨c', hc', hev'⟩ := hNn_grow s hs_ioo
    obtain ⟨j, hj1, hj2⟩ := (hev.and hev').exists
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.sizes.pos j).1
    have hle : exp (c' * n j) ≤ exp (c * n j) :=
      hj2.trans ((Nn_mono _ _ _ (mul_le_mul_of_nonneg_right hsq_le hn0.le)).trans hj1)
    have hle' : c' * n j ≤ c * n j := Real.exp_le_exp.1 hle
    nlinarith
  have hfin : BddAbove Sfm ∧ Sfm.Nonempty := by
    refine ⟨⟨√(sgam α γ), fun x hx => ?_⟩, ⟨0, hSfm_lt 0 (Real.sqrt_pos.2 hsg0)⟩⟩
    by_contra hgt; push Not at hgt; exact hSfm_gt x hgt hx
  have hxFM : xFMseq SL code (fun _ _ _ => 0) = √(sgam α γ) := by
    unfold xFMseq
    refine le_antisymm (csSup_le hfin.2 fun x hx => ?_) ?_
    · by_contra hgt; push Not at hgt; exact hSfm_gt x hgt hx
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hmem : √(sgam α γ) - ε ∈ Sfm := hSfm_lt _ (by linarith)
      have hle : √(sgam α γ) - ε ≤ sSup Sfm := le_csSup hfin.1 hmem
      linarith
  -- Second-moment bound: `DLe ... (√s) 0` for every `s ∈ (sgam α γ, 1)`
  have hDLe_zero : ∀ s ∈ Set.Ioo (sgam α γ) 1,
      DLe SL code (fun _ _ _ => 0) (√s) 0 := by
    intro s hs ε hε
    have hs_01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hsg0.trans hs.1, hs.2⟩
    obtain ⟨c, hc_pos, hgrow⟩ := hNn_grow s hs
    obtain ⟨N0, hN0⟩ := chi2_lower_tail_lb hs_01 (show 0 < ε / 4 by positivity)
    have hn_ge_N0 : ∀ᶠ j in atTop, N0 ≤ n j := by
      filter_upwards [hn_top.eventually (Filter.eventually_ge_atTop (N0 : ℝ))] with j hj
      exact Nat.cast_le.1 hj
    have hratio_lb : ∀ᶠ j in atTop, α / 2 < (n j : ℝ) / p j :=
      h.sizes.ratio.eventually (lt_mem_nhds (by linarith))
    have hlog2_ev : ∀ᶠ j in atTop, log 2 / n j ≤ ε / 4 := by
      have hlim : Tendsto (fun j => log 2 / (n j : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hn_top
      exact (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).mono fun _ hj => hj.le
    have hT_ev := hT (ε * α / 4) (by positivity)
    filter_upwards [hgrow, hn_ge_N0, hratio_lb, hlog2_ev, hT_ev] with j hj_grow hj_N0 hj_rat hj_log2 hj_T
    have hn_pos : 0 < n j := (h.sizes.pos j).1
    have hp_pos : 0 < p j := (h.sizes.pos j).2
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn_pos
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp_pos
    have hM0 : (0 : ℝ) < M j := Nat.cast_pos.2 (h.hM j)
    have hNn_ge1 : (1 : ℝ) ≤ Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) :=
      (Real.one_le_exp (by positivity)).trans hj_grow
    have hNn_pos : 0 < Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) :=
      lt_of_lt_of_le zero_lt_one hNn_ge1
    refine ⟨hNn_pos, ?_⟩
    rw [zero_add]
    -- Split `Sn` into diagonal (`= Nn`) and off-diagonal (`i ≠ i'`)
    have hSn_split : Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) ≤
        Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) +
          exp (-(n j : ℝ) * (s - 1 - log s)) *
            ∑ i : Fin (M j), ∑ i' ∈ Finset.univ.erase i,
              (1 - (1 - sgam α γ) ^ 2 * ovl (code j) i i' ^ 2) ^ (-(n j : ℝ) / 2) := by
      simp only [Sn, Nn]
      have hdiag : ∀ i : Fin (M j),
          ∑ i' : Fin (M j), (gam (n j) (p j) 1).real
              {ω | PhiR (SL j) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ √s * n j ∧
                   PhiR (SL j) (fun _ _ => 0) (code j i') (Xc ω * code j i') ≤ √s * n j} =
            (gam (n j) (p j) 1).real {ω | PhiR (SL j) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ √s * n j} +
            ∑ i' ∈ Finset.univ.erase i, (gam (n j) (p j) 1).real
              {ω | PhiR (SL j) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ √s * n j ∧
                   PhiR (SL j) (fun _ _ => 0) (code j i') (Xc ω * code j i') ≤ √s * n j} := fun i => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 2; ext ω; simp
      simp_rw [hdiag, Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i' _ => ?_
      have hset_eq : {ω : Noise (n j) (p j) 1 → ℝ |
            PhiR (SL j) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ √s * n j ∧
            PhiR (SL j) (fun _ _ => 0) (code j i') (Xc ω * code j i') ≤ √s * n j} =
          {ω | sqn (Xc ω * code j i) ≤ s * n j ∧ sqn (Xc ω * code j i') ≤ s * n j} := by
        ext ω
        simp only [SL, Set.mem_ofPred_eq, PhiR_shell_one1 hn_pos, Real.sqrt_le_iff]
        constructor
        · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
          have hsq : (√s * n j) ^ 2 = s * n j * n j := by rw [mul_pow, Real.sq_sqrt hs_01.1.le]; ring
          rw [hsq] at h1 h2; exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1, h2⟩
          have hsq : (√s * n j) ^ 2 = s * n j * n j := by rw [mul_pow, Real.sq_sqrt hs_01.1.le]; ring
          rw [hsq]; exact ⟨⟨by positivity, by nlinarith⟩, ⟨by positivity, by nlinarith⟩⟩
      rw [hset_eq]
      have htp := two_point_tail_bound hn_pos hp_pos (h.shell j i) (h.shell j i') hs_01
      refine htp.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      -- Monotonicity in `β`: `(1 - s)² ≤ (1 - sgam)²`
      have hovl_sq : ovl (code j) i i' ^ 2 ≤ 1 := by
        have hf1 : frob (code j i) (code j i) = p j := by
          rw [frob_eq_trace_of_shell (h.shell j i)]; simp [one1, Matrix.trace]
        have hf2 : frob (code j i') (code j i') = p j := by
          rw [frob_eq_trace_of_shell (h.shell j i')]; simp [one1, Matrix.trace]
        have habs : |ovl (code j) i i'| ≤ 1 := by
          simp only [ovl, abs_div, abs_of_pos hp0, div_le_one hp0]
          have := abs_frob_le (code j i) (code j i')
          rwa [hf1, hf2, Real.mul_self_sqrt hp0.le] at this
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by norm_num)
      have hpos_sg : 0 < 1 - (1 - sgam α γ) ^ 2 * ovl (code j) i i' ^ 2 := by
        have h1 : (1 - sgam α γ) ^ 2 < 1 := by nlinarith [hsg0, hsg1]
        nlinarith [sq_nonneg (1 - sgam α γ), hovl_sq]
      have hle_base : 1 - (1 - sgam α γ) ^ 2 * ovl (code j) i i' ^ 2 ≤
          1 - (1 - s) ^ 2 * ovl (code j) i i' ^ 2 := by
        have hsq_le : (1 - s) ^ 2 ≤ (1 - sgam α γ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hs.2]) (by linarith [hs.1]) 2
        nlinarith [sq_nonneg (ovl (code j) i i')]
      exact Real.rpow_le_rpow_of_nonpos hpos_sg hle_base (by linarith)
    rcases hj_T with hM1 | hTp_le
    · -- Case `M j ≤ 1`: off-diagonal sum is `0`
      have hoff0 : ∑ i : Fin (M j), ∑ i' ∈ Finset.univ.erase i,
          (1 - (1 - sgam α γ) ^ 2 * ovl (code j) i i' ^ 2) ^ (-(n j : ℝ) / 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' hi' => ?_
        exfalso
        have hne := (Finset.mem_erase.1 hi').1
        have : i' = i := Fin.ext (by omega)
        exact hne this
      rw [hoff0, mul_zero, add_zero] at hSn_split
      have hdiv_le : Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) /
          Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hNn_pos)]
        have : Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ≤
            Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 := by nlinarith
        exact hSn_split.trans this
      have hDn_le : Dn (SL j) (code j) (fun _ _ => 0) (√s) ≤ 0 := by
        simp only [Dn]
        exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_nonneg (by
          simp only [Sn]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
          (sq_nonneg _)) hdiv_le) hn0.le
      linarith
    · -- Case `Tp ≤ ε * α / 4`
      by_cases hM1 : M j ≤ 1
      · have hoff0 : ∑ i : Fin (M j), ∑ i' ∈ Finset.univ.erase i,
            (1 - (1 - sgam α γ) ^ 2 * ovl (code j) i i' ^ 2) ^ (-(n j : ℝ) / 2) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' hi' => ?_
          exfalso; exact (Finset.mem_erase.1 hi').1 (Fin.ext (by omega))
        rw [hoff0, mul_zero, add_zero] at hSn_split
        have hdiv_le : Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) /
            Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hNn_pos)]; nlinarith
        have hDn_le : Dn (SL j) (code j) (fun _ _ => 0) (√s) ≤ 0 := by
          simp only [Dn]
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_nonneg (by
            simp only [Sn]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
            (sq_nonneg _)) hdiv_le) hn0.le
        linarith
      · have hM2 : 2 ≤ M j := by omega
        set Ssum := ∑ i : Fin (M j), ∑ i' ∈ Finset.univ.erase i,
          (1 - (1 - sgam α γ) ^ 2 * ovl (code j) i i' ^ 2) ^ (-(n j : ℝ) / 2)
        have hSsum_pos : 0 < Ssum := by
          have hi0 : (⟨0, by omega⟩ : Fin (M j)) ∈ Finset.univ := Finset.mem_univ _
          have hi1 : (⟨1, by omega⟩ : Fin (M j)) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
            Finset.mem_erase.2 ⟨by intro h; injection h; omega, Finset.mem_univ _⟩
          have hterm_nn : ∀ i i' : Fin (M j),
              0 ≤ (1 - (1 - sgam α γ) ^ 2 * ovl (code j) i i' ^ 2) ^ (-(n j : ℝ) / 2) := fun i i' => by
            refine Real.rpow_nonneg ?_ _
            have hf1 : frob (code j i) (code j i) = p j := by
              rw [frob_eq_trace_of_shell (h.shell j i)]; simp [one1, Matrix.trace]
            have hf2 : frob (code j i') (code j i') = p j := by
              rw [frob_eq_trace_of_shell (h.shell j i')]; simp [one1, Matrix.trace]
            have habs : |ovl (code j) i i'| ≤ 1 := by
              simp only [ovl, abs_div, abs_of_pos hp0, div_le_one hp0]
              have := abs_frob_le (code j i) (code j i')
              rwa [hf1, hf2, Real.mul_self_sqrt hp0.le] at this
            have hovl_sq : ovl (code j) i i' ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by norm_num)
            have h1 : (1 - sgam α γ) ^ 2 < 1 := by nlinarith [hsg0, hsg1]
            nlinarith [sq_nonneg (1 - sgam α γ), hovl_sq]
          have hterm_pos : 0 < (1 - (1 - sgam α γ) ^ 2 *
              ovl (code j) ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2) ^ (-(n j : ℝ) / 2) := by
            refine Real.rpow_pos_of_pos ?_ _
            have hf1 : frob (code j ⟨0, by omega⟩) (code j ⟨0, by omega⟩) = p j := by
              rw [frob_eq_trace_of_shell (h.shell j _)]; simp [one1, Matrix.trace]
            have hf2 : frob (code j ⟨1, by omega⟩) (code j ⟨1, by omega⟩) = p j := by
              rw [frob_eq_trace_of_shell (h.shell j _)]; simp [one1, Matrix.trace]
            have habs : |ovl (code j) ⟨0, by omega⟩ ⟨1, by omega⟩| ≤ 1 := by
              simp only [ovl, abs_div, abs_of_pos hp0, div_le_one hp0]
              have := abs_frob_le (code j ⟨0, by omega⟩) (code j ⟨1, by omega⟩)
              rwa [hf1, hf2, Real.mul_self_sqrt hp0.le] at this
            have hovl_sq : ovl (code j) ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by norm_num)
            have h1 : (1 - sgam α γ) ^ 2 < 1 := by nlinarith [hsg0, hsg1]
            nlinarith [sq_nonneg (1 - sgam α γ), hovl_sq]
          exact lt_of_lt_of_le hterm_pos
            ((Finset.single_le_sum (fun i' _ => hterm_nn _ i') hi1).trans
              (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun i' _ => hterm_nn i i') hi0))
        have hSsum_ub : (1 / (M j : ℝ) ^ 2) * Ssum ≤ exp ((ε / 2) * n j) := by
          have hlog_le : log ((1 / (M j : ℝ) ^ 2) * Ssum) ≤ (ε * α / 4) * p j := by
            exact (div_le_iff₀ hp0).1 hTp_le
          have hp_ub : (p j : ℝ) < (2 / α) * n j := by
            have h1 := (lt_div_iff₀ hp0).1 hj_rat
            have : (2 / α) * (α / 2 * p j) = p j := by field_simp [hα0.ne']
            nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hα0]
          have h2 : (ε * α / 4) * p j ≤ (ε / 2) * n j := by
            have : (ε * α / 4) * ((2 / α) * n j) = (ε / 2) * n j := by field_simp [hα0.ne']; ring
            nlinarith [show 0 < ε * α / 4 by positivity]
          have hpos_arg : 0 < (1 / (M j : ℝ) ^ 2) * Ssum := by positivity
          rw [← Real.exp_log hpos_arg]
          exact Real.exp_le_exp.2 (hlog_le.trans h2)
        have hP_lb := hN0 (n j) hj_N0 (p j)
        have hNn_eq_j := hNn_eq j (√s) (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt hs_01.1.le] at hNn_eq_j
        have hP_pos : 0 < (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ s * n j} :=
          lt_of_lt_of_le (exp_pos _) hP_lb
        have hratio_ub : Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) /
            Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 ≤
            2 * exp ((3 * ε / 4) * n j) := by
          have h1 : Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) /
              Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 ≤
              1 / Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) +
              (exp (-(n j : ℝ) * (s - 1 - log s)) * Ssum) /
                Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hNn_pos)]
            have hlhs : (1 / Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) +
                (exp (-(n j : ℝ) * (s - 1 - log s)) * Ssum) /
                  Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2) *
                Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 =
                Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) +
                  exp (-(n j : ℝ) * (s - 1 - log s)) * Ssum := by
              field_simp [hNn_pos.ne']
            rw [hlhs]; exact hSn_split
          have hterm1 : 1 / Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ≤
              exp ((3 * ε / 4) * n j) := by
            have : 1 / Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ≤ 1 :=
              (div_le_one hNn_pos).2 hNn_ge1
            exact this.trans (Real.one_le_exp (by positivity))
          have hterm2 : (exp (-(n j : ℝ) * (s - 1 - log s)) * Ssum) /
              Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2 ≤
              exp ((3 * ε / 4) * n j) := by
            rw [hNn_eq_j, mul_pow]
            have hrewrite : (exp (-(n j : ℝ) * (s - 1 - log s)) * Ssum) /
                ((M j : ℝ) ^ 2 * (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ s * n j} ^ 2) =
                (exp (-(n j : ℝ) * (s - 1 - log s)) * ((1 / (M j : ℝ) ^ 2) * Ssum)) /
                  (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ s * n j} ^ 2 := by
              field_simp [hM0.ne', hP_pos.ne']
            rw [hrewrite, div_le_iff₀ (sq_pos_of_pos hP_pos)]
            have hP2 : exp (-(n j : ℝ) * (s - 1 - log s + ε / 4)) ≤
                (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ s * n j} ^ 2 := by
              have hsq := pow_le_pow_left₀ (exp_pos _).le hP_lb 2
              rw [← Real.exp_natCast_mul] at hsq
              refine le_trans (le_of_eq ?_) hsq
              congr 1; push_cast; ring
            calc exp (-(n j : ℝ) * (s - 1 - log s)) * ((1 / (M j : ℝ) ^ 2) * Ssum)
                ≤ exp (-(n j : ℝ) * (s - 1 - log s)) * exp ((ε / 2) * n j) :=
                  mul_le_mul_of_nonneg_left hSsum_ub (exp_pos _).le
              _ = exp ((3 * ε / 4) * n j) * exp (-(n j : ℝ) * (s - 1 - log s + ε / 4)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              _ ≤ exp ((3 * ε / 4) * n j) * (gam (n j) (p j) 1).real {ω | sqn (hc ω) ≤ s * n j} ^ 2 :=
                  mul_le_mul_of_nonneg_left hP2 (exp_pos _).le
          linarith
        have hSn_pos : 0 < Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) := by
          have hle : Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ≤
              Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) := by
            simp only [Sn, Nn]
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := Finset.single_le_sum (f := fun i' : Fin (M j) => (gam (n j) (p j) 1).real
              {ω | PhiR (SL j) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ √s * n j ∧
                   PhiR (SL j) (fun _ _ => 0) (code j i') (Xc ω * code j i') ≤ √s * n j})
              (fun _ _ => measureReal_nonneg) (Finset.mem_univ i)
            refine le_trans (le_of_eq ?_) h1; congr 2; ext ω; simp
          exact lt_of_lt_of_le hNn_pos hle
        simp only [Dn]
        have hlog_ub : log (Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) /
            Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2) ≤
            log 2 + (3 * ε / 4) * n j := by
          have h1 := Real.log_le_log (div_pos hSn_pos (sq_pos_of_pos hNn_pos)) hratio_ub
          rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h1
          exact h1
        calc log (Sn (SL j) (code j) (fun _ _ => 0) (√s * n j) /
              Nn (SL j) (code j) (fun _ _ => 0) (√s * n j) ^ 2) / n j
            ≤ (log 2 + (3 * ε / 4) * n j) / n j := div_le_div_of_nonneg_right hlog_ub hn0.le
          _ = log 2 / n j + 3 * ε / 4 := by field_simp [hn0.ne']
          _ ≤ ε := by linarith
  -- Apply `cor_secmom` (c)
  have hcor := (cor_secmom hseq hfin).2.2
  rw [hxFM] at hcor
  have hcond : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Ioo (√(sgam α γ)) (√(sgam α γ) + δ),
      DLe SL code (fun _ _ _ => 0) x ε := by
    intro ε hε
    refine ⟨1 - √(sgam α γ), by
      have : √(sgam α γ) < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hsg0.le hsg1
      linarith, fun x hx => ?_⟩
    have hx_pos : 0 < x := lt_trans (Real.sqrt_pos.2 hsg0) hx.1
    have hx_lt1 : x < 1 := by linarith [hx.2]
    have hx2_ioo : x ^ 2 ∈ Set.Ioo (sgam α γ) 1 := by
      constructor
      · have := mul_lt_mul'' hx.1 hx.1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        simpa [pow_two, Real.mul_self_sqrt hsg0.le] using this
      · nlinarith
    have hD0 := hDLe_zero (x ^ 2) hx2_ioo
    rw [Real.sqrt_sq hx_pos.le] at hD0
    intro η hη
    filter_upwards [hD0 η hη] with j ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩
  obtain ⟨htend, hconv, hlim_all⟩ := hcor (by
    intro ε hε δ hδ
    obtain ⟨d,hd,h⟩ := hcond ε hε
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min (lt_add_of_pos_right _ hδ) (lt_add_of_pos_right _ hd))
    exact ⟨x,⟨hx,(lt_min_iff.mp hx').1⟩,h x ⟨hx,(lt_min_iff.mp hx').2⟩⟩)
  refine ⟨hconv, htend, ?_⟩
  exact hlim_all 0 one1 (by simp [one1]) (fun j L _ i => by simp)

/-- **`prop:fixedcode`** (b). For random codes, `M = ⌈e^{γp}⌉` i.i.d. uniform codewords for each `p` (the codes for
different `p` may be dependent), if `s_γ ≥ 1 − α^{-1/2}`, then almost surely `limsup_p T_p((1 − s_γ)²) ≤ 0`. -/
theorem prop_fixedcode_b {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hp_inj : Function.Injective p)
    (hw : 1 - α ^ (-(1 / 2 : ℝ)) ≤ sgam α γ) {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    [IsProbabilityMeasure P] (code : ∀ j, Ω' → Fin (Mcode γ (p j)) → Mat (p j) 1)
    (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (Mcode γ (p j))) :
    ∀ᵐ ω' ∂P, TpLimsupNonpos (n := n) (fun j => code j ω') ((1 - sgam α γ) ^ 2) := by
  obtain ⟨hs01, -, -, -⟩ := sgam_props (by linarith : 0 < α) hγ
  set β : ℝ := (1 - sgam α γ) ^ 2 with hβdef
  have h1s : 0 < 1 - sgam α γ := by linarith [hs01.2]
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
    rw [hβdef]; nlinarith [hs01.1, hs01.2]⟩
  -- `αβ ≤ 1`, from `1 − s_γ ≤ α^{−1/2}`
  have hαβ : α * β ≤ 1 := by
    have ha0 : 0 < α := by linarith
    have h1 : 1 - sgam α γ ≤ α ^ (-(1 / 2 : ℝ)) := by linarith
    have h2 : β ≤ (α ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [hβdef]; exact pow_le_pow_left₀ h1s.le h1 2
    have h3 : (α ^ (-(1 / 2 : ℝ))) ^ 2 = α⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num [Real.rpow_neg_one]
    rw [h3] at h2
    calc α * β ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left h2 ha0.le
      _ = 1 := mul_inv_cancel₀ ha0.ne'
  set L : ℝ := -log (1 - β)
  have hL : 0 < L := neg_pos.2 (log_neg (by linarith [hβ.2]) (by linarith [hβ.1]))
  refine ae_forall_pos_eventually
    (fun ε j ω' => Mcode γ (p j) ≤ 1 ∨ Tp (n j) (code j ω') β ≤ ε) ?_
    (fun ε ε' j ω hle h => h.imp id fun h' => h'.trans hle)
  intro ε hε
  set η : ℝ := ε / L
  have hη : 0 < η := div_pos hε hL
  have hev_n : ∀ᶠ j in atTop, (n j : ℝ) ≤ (α + η) * p j := by
    have := hs.ratio.eventually (gt_mem_nhds (show α < α + η by linarith))
    filter_upwards [this] with j hj
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    rw [div_lt_iff₀ hp0] at hj; linarith
  have hev_p : ∀ᶠ j in atTop, 2 ≤ p j := hs.tend.eventually_ge_atTop 2
  let B : ∀ j, Set (Fin (Mcode γ (p j)) → Mat (p j) 1) := fun j =>
    {c | ¬ (∀ i, sqn (c i) = p j) ∨ exp (ε * p j) * (Mcode γ (p j) : ℝ) ^ 2 ≤
      ∑ i, ∑ i' ∈ univ.erase i, (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2)) (frob (c i) (c i') / p j)}
  have hB : ∀ᶠ j in atTop, codeMeas (p j) (Mcode γ (p j)) (B j) ≤
      ENNReal.ofReal (π * exp (L / β) * p j * exp (-(ε / 2) * p j)) := by
    filter_upwards [hev_n, hev_p] with j hn hp2
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    refine (code_pairsum_markov hp2 (Mcode_pos γ _) (fun q : ℝ => (1 - β * q ^ 2) ^ (-(n j : ℝ) / 2))
      (by fun_prop) ?_ (b := exp (L * (η * p j / 2 + 1 / β))) (exp_pos _).le ?_ (exp_pos (ε * p j))).trans ?_
    · intro q hq
      exact Real.rpow_nonneg (by nlinarith [hβ.2, hβ.1]) _
    · intro θ hθ
      have hT := Tp_integrand_le (m := p j - 1) hβ (t := (n j : ℝ) / 2) (by positivity) hθ
      rw [show p j - 1 - 1 = p j - 2 by omega] at hT
      have hneg : -(n j : ℝ) / 2 = -((n j : ℝ) / 2) := by ring
      simp only [hneg]
      refine hT.trans ?_
      rw [Real.rpow_def_of_pos (by linarith [hβ.2])]
      refine exp_le_exp.2 ?_
      have hcast : ((p j - 2 : ℕ) : ℝ) = p j - 2 := by push_cast [Nat.cast_sub hp2]; ring
      rw [hcast]
      have hkey : -(η * p j / 2 + 1 / β) ≤ min ((p j - 2) / (2 * β) - (n j : ℝ) / 2) 0 := by
        refine le_min ?_ (by have : 0 < 1 / β := by have := hβ.1; positivity
                             nlinarith [hη, hp0])
        have h1 : α * p j / 2 ≤ p j / (2 * β) := by
          rw [le_div_iff₀ (by linarith [hβ.1])]; nlinarith [hp0]
        have h2 : (p j - 2) / (2 * β) = p j / (2 * β) - 1 / β := by
          field_simp [hβ.1.ne']
        rw [h2]; nlinarith
      have : log (1 - β) = -L := by simp [L]
      rw [this]; nlinarith
    · refine ENNReal.ofReal_le_ofReal ?_
      have e : exp (L * (η * p j / 2 + 1 / β)) / exp (ε * p j) = exp (L / β) * exp (-(ε / 2) * p j) := by
        rw [← exp_sub, ← exp_add]; congr 1; simp only [η]; field_simp; ring
      have hsq : √(p j : ℝ) ≤ p j := by
        have : (1 : ℝ) ≤ p j := by exact_mod_cast (show 1 ≤ p j by omega)
        calc √(p j : ℝ) ≤ √(p j : ℝ) * √(p j : ℝ) := le_mul_of_one_le_right (Real.sqrt_nonneg _)
                (by rw [Real.one_le_sqrt]; exact this)
          _ = p j := Real.mul_self_sqrt hp0.le
      calc π * exp (L * (η * p j / 2 + 1 / β)) * √(p j : ℝ) / exp (ε * p j)
          = π * √(p j : ℝ) * (exp (L * (η * p j / 2 + 1 / β)) / exp (ε * p j)) := by ring
        _ = π * exp (L / β) * √(p j : ℝ) * exp (-(ε / 2) * p j) := by rw [e]; ring
        _ ≤ π * exp (L / β) * p j * exp (-(ε / 2) * p j) := by gcongr
  have hae := ae_eventually_code_notMem hp_inj P code hmeas hcode B (by positivity) (half_pos hε) hB
  filter_upwards [hae] with ω' hω'
  filter_upwards [hω'] with j hj
  right
  simp only [B, Set.mem_ofPred_eq, not_or, not_not, not_le] at hj
  obtain ⟨hsh, hlt⟩ := hj
  have hp0 : 0 < p j := (hs.pos j).2
  refine log_avg_le hε.le ?_ (Mcode_pos γ _) hp0 hlt
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => Real.rpow_nonneg ?_ _
  have : ovl (code j ω') i i' ^ 2 ≤ 1 := ovl_sq_le_one hp0 (hsh i) (hsh i')
  nlinarith [hβ.2, hβ.1]

end GaussianComparison.Limit
