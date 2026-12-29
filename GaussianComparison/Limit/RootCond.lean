/-
Paper III, `prop:rootcond`, the condensation clause (`prop_rootcond_b`).

**Status: proved, conditional on two cited edge inputs** (`EdgeGap`, `EdgeStieltjes`; both follow from edge rigidity
of the Marchenko–Pastur spectrum and the Tracy–Widom scale `p^{−2/3}` of the bottom eigenvalues, which are not
formalised).

Why the edge inputs are needed. At exponential scale the conditional rate is flat in how the condensed mass splits
between the bottom eigenvector and the next ones, so `(u·e₁)² → m` is a polynomial-scale statement. It needs
(i) the bottom eigenvalue `λ₁` to be simple, with gap `p(λ₂ − λ₁) ≥ C log p` for every `C` (`EdgeGap`), and
(ii) the edge Stieltjes sum `p⁻¹ Σ_{k ≠ 1} 1/(λ_k − λ₁) → 𝖦(w'₋)` (`EdgeStieltjes`). The convergence `λ₁ → w'₋` is
proved (`edge_low`, `exists_eig_near`).

Route. Rotate to the eigenbasis and split off the bottom coordinate `ζ` (Fubini). With `κ_j = (d_j − λ)/(r₊ − λ)`
(`r± = s_q ± ε'`), the window `{Σ d z²/Σ z² ∈ [r₋, r₊]}` has section `{ζ² ∈ [A, A']}`, where
`A = Σ(κ_j − 1)z_j²`. Integrating `e^{−A/2}` against the Gaussian bulk is the tilt `Q_κ` (`tilt_lintegral`). Upper
(`core_upper`) and lower (`core_lower`) bounds then compare the window and the deviation event under `Q_κ`.
Under `Q_κ`, `Σ κ_j z_j² ≈ n` and `Σ z_j² ≈ Σ κ_j⁻¹ = (r₊ − λ) Σ 1/(d_j − λ)`, so the condensed fraction is
`≈ 1 − (s_q − w'₋)𝖦(w'₋) = m` (`good_props`, `mval`). The bad event has `Q_κ`-probability `≤ e^{−c κ_min n}`
(`tilt_bad_le`), and `κ_min n ≳ C log p` by the gap (`det_bound`, `per_X`).
-/
import GaussianComparison.Limit.RankTwo
import GaussianComparison.Limit.FiniteRank
import GaussianComparison.Limit.HierSupInf

open Real MeasureTheory Set Filter Topology Finset ProbabilityTheory
open scoped ENNReal

namespace GaussianComparison.Limit

open GaussianComparison.Gauss GaussianComparison.Static

/-! ### One-dimensional Gaussian bounds -/

section OneDim

lemma integrable_exp_sq_gauss {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x => exp (t * x ^ 2)) (gaussianReal 0 1) := by
  have hθ : 0 < 1 + 2 * (-t) := by linarith
  have h1 := integral_exp_sq_gauss hθ
  have hne : ∫ x, exp (-(-t) * x ^ 2) ∂gaussianReal 0 1 ≠ 0 := by
    rw [h1]; exact (Real.rpow_pos_of_pos hθ _).ne'
  have := Integrable.of_integral_ne_zero hne
  simpa using this

/-- **Upper tail of `ζ²`** (Chernoff): `P(ζ² ≥ A) ≤ (1 − 2t)^{−1/2} e^{−tA}` for `0 ≤ t < 1/2`, any real `A`. -/
lemma gauss_sq_ge_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) (A : ℝ) :
    (gaussianReal 0 1).real {x | A ≤ x ^ 2} ≤ (1 - 2 * t) ^ (-(1 / 2 : ℝ)) * exp (-t * A) := by
  have hθ : 0 < 1 + 2 * (-t) := by linarith
  have hint := integrable_exp_sq_gauss ht
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (ae_of_all _ fun x => (exp_pos (t * x ^ 2)).le) hint (exp (t * A))
  have h1 := integral_exp_sq_gauss hθ
  simp only [neg_neg] at h1
  have e1 : (1 + 2 * -t) = 1 - 2 * t := by ring
  rw [e1] at h1
  have hsub : {x : ℝ | A ≤ x ^ 2} ⊆ {x | exp (t * A) ≤ exp (t * x ^ 2)} := fun x hx =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hx ht0)
  have h2 : exp (t * A) * (gaussianReal 0 1).real {x : ℝ | A ≤ x ^ 2} ≤ (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
    have := le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (exp_pos _).le) hm
    have e2 : ∫ x, exp (t * x ^ 2) ∂gaussianReal 0 1 = (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
      rw [← h1]
    rwa [e2] at this
  have hE : exp (-t * A) = (exp (t * A))⁻¹ := by rw [← exp_neg]; ring_nf
  rw [hE, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact h2

/-- **A window for `ζ²` of length `≈ 2`:** for `A ≥ 1` and `A' ≥ A + 3`,
`P(ζ² ∈ [A, A']) ≥ (2π)^{−1/2} e^{−3/2} A^{−1/2} e^{−A/2}`. -/
lemma gauss_sq_window_low {A A' : ℝ} (hA : 1 ≤ A) (hA' : A + 3 ≤ A') :
    (√(2 * π))⁻¹ * exp (-(3 / 2)) * (√A)⁻¹ * exp (-A / 2) ≤
      (gaussianReal 0 1).real {x | x ^ 2 ∈ Icc A A'} := by
  set y0 := √A
  have hy0 : 1 ≤ y0 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hA
  have hy0p : 0 < y0 := by linarith
  have hy2 : y0 ^ 2 = A := Real.sq_sqrt (by linarith)
  set ℓ := y0⁻¹
  have hℓ : 0 < ℓ := inv_pos.2 hy0p
  have hℓy : y0 * ℓ = 1 := mul_inv_cancel₀ hy0p.ne'
  have hℓ1 : ℓ ≤ 1 := inv_le_one_of_one_le₀ hy0
  have hend : (y0 + ℓ) ^ 2 ≤ A + 3 := by
    have : (y0 + ℓ) ^ 2 = y0 ^ 2 + 2 * (y0 * ℓ) + ℓ ^ 2 := by ring
    rw [this, hy2, hℓy]; nlinarith
  have hsub : Icc y0 (y0 + ℓ) ⊆ {x : ℝ | x ^ 2 ∈ Icc A A'} := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hy0p.le hx.1
    refine ⟨?_, ?_⟩
    · have : y0 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0p.le hx.1 2
      rwa [hy2] at this
    · exact le_trans (le_trans (pow_le_pow_left₀ hx0 hx.2 2) hend) hA'
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_def, gaussianReal_apply 0 one_ne_zero]
  have hlow : ∀ x ∈ Icc y0 (y0 + ℓ), ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(3 / 2)) * exp (-A / 2)) ≤
      gaussianPDF 0 1 x := by
    intro x hx
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have hx0 : 0 ≤ x := le_trans hy0p.le hx.1
    have : x ^ 2 ≤ A + 3 := le_trans (pow_le_pow_left₀ hx0 hx.2 2) hend
    linarith
  have := setLIntegral_mono' (μ := volume) measurableSet_Icc hlow
  rw [setLIntegral_const, Real.volume_Icc, show y0 + ℓ - y0 = ℓ by ring] at this
  rw [← gaussianReal_apply 0 one_ne_zero] at this ⊢
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) this
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hℓ.le] at h2
  calc (√(2 * π))⁻¹ * exp (-(3 / 2)) * (√A)⁻¹ * exp (-A / 2)
      = (√(2 * π))⁻¹ * exp (-(3 / 2)) * exp (-A / 2) * ℓ := by simp only [ℓ, y0]; ring
    _ ≤ _ := h2

end OneDim

/-! ### Splitting off one coordinate -/

section Split

variable {n : ℕ}

/-- The vector with `ζ` inserted at `i0`. -/
abbrev ins (i0 : Fin (n + 1)) (ζ : ℝ) (z : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.insertNth i0 ζ z

lemma gauss_split (i0 : Fin (n + 1)) {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    gaussPi (n + 1) S = ∫⁻ z', gaussianReal 0 1 {ζ | ins i0 ζ z' ∈ S} ∂(gaussPi n) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal (0 : ℝ) 1) i0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i0
  have h1 : S = e ⁻¹' (e.symm ⁻¹' S) := by ext y; simp
  have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  conv_lhs => rw [show gaussPi (n + 1) = Measure.pi (fun _ : Fin (n + 1) => gaussianReal (0 : ℝ) 1) from rfl, h1,
    hmp.measure_preimage hS'.nullMeasurableSet, Measure.prod_apply_symm hS']
  rfl

lemma sum_insertNth (i0 : Fin (n + 1)) (c : Fin (n + 1) → ℝ) (ζ : ℝ) (z : Fin n → ℝ) :
    ∑ k, c k * ins i0 ζ z k ^ 2 = c i0 * ζ ^ 2 + ∑ j, c (i0.succAbove j) * z j ^ 2 := by
  rw [Fin.sum_univ_succAbove _ i0]
  simp

lemma sumsq_insertNth (i0 : Fin (n + 1)) (ζ : ℝ) (z : Fin n → ℝ) :
    ∑ k, ins i0 ζ z k ^ 2 = ζ ^ 2 + ∑ j, z j ^ 2 := by
  have := sum_insertNth i0 (fun _ => 1) ζ z
  simpa using this

end Split

/-! ### The window in terms of the split-off coordinate -/

section Window

lemma window_iff {lam rm rp x S0 S1 : ℝ} (hlam : lam < rm) (hr : rm ≤ rp) (h : 0 < x + S0) :
    (lam * x + S1) / (x + S0) ∈ Icc rm rp ↔
      (S1 - rp * S0) / (rp - lam) ≤ x ∧ x ≤ (S1 - rm * S0) / (rm - lam) := by
  have hp : 0 < rp - lam := by linarith
  have hm : 0 < rm - lam := by linarith
  rw [Set.mem_Icc, le_div_iff₀ h, div_le_iff₀ h, div_le_iff₀ hp, le_div_iff₀ hm]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

end Window


/-! ### The deterministic core -/

section Core

variable {n : ℕ}

/-- The bulk coordinates. -/
def blk (i0 : Fin (n + 1)) (y : Fin (n + 1) → ℝ) : Fin n → ℝ := fun j => y (i0.succAbove j)

lemma measurable_blk (i0 : Fin (n + 1)) : Measurable (blk i0) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply _

@[simp] lemma blk_ins (i0 : Fin (n + 1)) (ζ : ℝ) (z : Fin n → ℝ) : blk i0 (ins i0 ζ z) = z := by
  funext j; simp [blk, ins]

/-- The critical tilt of the bulk: `κ_j = (d_j − λ)/(r₊ − λ)`. -/
noncomputable def kap (d : Fin n → ℝ) (lam rp : ℝ) : Fin n → ℝ := fun j => (d j - lam) / (rp - lam)

/-- `A = (S₁ − r₊S₀)/(r₊ − λ)`. -/
noncomputable def Aq (d : Fin n → ℝ) (lam rp : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ j, d j * z j ^ 2 - rp * ∑ j, z j ^ 2) / (rp - lam)

/-- `C₂ = Σ κ_j z_j²`. -/
noncomputable def Cq (d : Fin n → ℝ) (lam rp : ℝ) (z : Fin n → ℝ) : ℝ := ∑ j, kap d lam rp j * z j ^ 2

lemma Aq_eq (d : Fin n → ℝ) {lam rp : ℝ} (hp : lam < rp) (z : Fin n → ℝ) :
    Aq d lam rp z = ∑ j, (kap d lam rp j - 1) * z j ^ 2 := by
  have h : rp - lam ≠ 0 := by linarith
  simp only [Aq, kap, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp; ring

lemma Aq_eq_Cq (d : Fin n → ℝ) {lam rp : ℝ} (hp : lam < rp) (z : Fin n → ℝ) :
    Aq d lam rp z = Cq d lam rp z - ∑ j, z j ^ 2 := by
  rw [Aq_eq d hp, Cq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Aq_le_Cq (d : Fin n → ℝ) {lam rp : ℝ} (hp : lam < rp) (z : Fin n → ℝ) :
    Aq d lam rp z ≤ Cq d lam rp z := by
  rw [Aq_eq_Cq d hp]
  have : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

lemma measurable_Aq (d : Fin n → ℝ) (lam rp : ℝ) : Measurable (Aq d lam rp) := by
  unfold Aq; fun_prop

lemma measurable_Cq (d : Fin n → ℝ) (lam rp : ℝ) : Measurable (Cq d lam rp) := by
  unfold Cq; fun_prop

/-- The full eigenvalue vector. -/
abbrev dfull (i0 : Fin (n + 1)) (lam : ℝ) (d : Fin n → ℝ) : Fin (n + 1) → ℝ := ins i0 lam d

/-- The Rayleigh-quotient window. -/
def Wset (i0 : Fin (n + 1)) (lam : ℝ) (d : Fin n → ℝ) (rm rp : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | (∑ k, dfull i0 lam d k * y k ^ 2) / (∑ k, y k ^ 2) ∈ Icc rm rp}

/-- The deviation of the condensed fraction. -/
def Dset (i0 : Fin (n + 1)) (m ε : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | ε < |y i0 ^ 2 / (∑ k, y k ^ 2) - m|}

lemma measurableSet_Wset (i0 : Fin (n + 1)) (lam : ℝ) (d : Fin n → ℝ) (rm rp : ℝ) :
    MeasurableSet (Wset i0 lam d rm rp) := by
  have : Measurable fun y : Fin (n + 1) → ℝ => (∑ k, dfull i0 lam d k * y k ^ 2) / (∑ k, y k ^ 2) := by
    fun_prop
  exact this measurableSet_Icc

lemma measurableSet_Dset (i0 : Fin (n + 1)) (m ε : ℝ) : MeasurableSet (Dset i0 m ε) := by
  have : Measurable fun y : Fin (n + 1) → ℝ => |y i0 ^ 2 / (∑ k, y k ^ 2) - m| := by fun_prop
  exact measurableSet_lt measurable_const this

lemma quad_ins (i0 : Fin (n + 1)) (lam : ℝ) (d : Fin n → ℝ) (ζ : ℝ) (z : Fin n → ℝ) :
    ∑ k, dfull i0 lam d k * ins i0 ζ z k ^ 2 = lam * ζ ^ 2 + ∑ j, d j * z j ^ 2 := by
  rw [sum_insertNth]; simp [dfull, ins]

/-- The section of the window is inside `{ζ² ≥ A}`. -/
lemma Wsec_sub {i0 : Fin (n + 1)} {lam : ℝ} {d : Fin n → ℝ} {rm rp : ℝ} (hrm0 : 0 < rm) (hlam : lam < rm)
    (hr : rm ≤ rp) (z : Fin n → ℝ) :
    {ζ | ins i0 ζ z ∈ Wset i0 lam d rm rp} ⊆ {ζ | Aq d lam rp z ≤ ζ ^ 2} := by
  intro ζ hζ
  simp only [Wset, Set.mem_ofPred_eq, quad_ins, sumsq_insertNth] at hζ ⊢
  by_cases h : 0 < ζ ^ 2 + ∑ j, z j ^ 2
  · exact ((window_iff hlam hr h).1 hζ).1
  · have h0 : ζ ^ 2 + ∑ j, z j ^ 2 = 0 :=
      le_antisymm (not_lt.1 h) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))
    rw [h0, div_zero] at hζ
    exact absurd hζ.1 (not_le.2 hrm0)

/-- The window section contains `{ζ² ∈ [A, A']}` when `A > 0`. -/
lemma Wsec_sup {i0 : Fin (n + 1)} {lam : ℝ} {d : Fin n → ℝ} {rm rp : ℝ} (hlam : lam < rm)
    (hr : rm ≤ rp) {z : Fin n → ℝ} (hA : 0 < Aq d lam rp z) :
    {ζ : ℝ | ζ ^ 2 ∈ Icc (Aq d lam rp z) ((∑ j, d j * z j ^ 2 - rm * ∑ j, z j ^ 2) / (rm - lam))} ⊆
      {ζ | ins i0 ζ z ∈ Wset i0 lam d rm rp} := by
  intro ζ hζ
  simp only [Wset, Set.mem_ofPred_eq, quad_ins, sumsq_insertNth]
  have h : 0 < ζ ^ 2 + ∑ j, z j ^ 2 :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le hA hζ.1) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  exact (window_iff hlam hr h).2 hζ

/-- **Tilt identity.** `∫ F e^{−Σ(κ_j−1)z_j²/2} dγ = Π κ_j^{−1/2} ∫ F dQ_κ`. -/
lemma tilt_lintegral {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z * ENNReal.ofReal (exp (-(∑ j, (κ j - 1) * z j ^ 2) / 2)) ∂gaussPi n =
      ENNReal.ofReal (∏ j, κ j ^ (-(1 / 2 : ℝ))) * ∫⁻ z, F z ∂tiltPi κ := by
  have hg : Measurable fun z : Fin n → ℝ => F z * ENNReal.ofReal (exp (-(∑ j, (κ j - 1) * z j ^ 2) / 2)) :=
    hF.mul (by fun_prop)
  rw [gaussPi_eq_tilt_withDensity hκ, lintegral_withDensity_eq_lintegral_mul _
    (measurable_lratio κ).ennreal_ofReal hg, ← lintegral_const_mul _ hF]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  have hl0 : 0 ≤ lratio κ z := by
    unfold lratio; exact Finset.prod_nonneg fun j _ => mul_nonneg (rpow_nonneg (hκ j).le _) (exp_pos _).le
  rw [← mul_assoc, mul_comm _ (F z), mul_assoc, ← ENNReal.ofReal_mul hl0, mul_comm (F z)]
  congr 2
  rw [lratio, Finset.prod_mul_distrib, mul_assoc, ← Real.exp_sum, ← Real.exp_add]
  have e : ∑ j, (κ j - 1) / 2 * z j ^ 2 = (∑ j, (κ j - 1) * z j ^ 2) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, show (∑ j, (κ j - 1) * z j ^ 2) / 2 + -(∑ j, (κ j - 1) * z j ^ 2) / 2 = 0 by ring, exp_zero, mul_one]

open Classical in
lemma sec_inter (i0 : Fin (n + 1)) (W : Set (Fin (n + 1) → ℝ)) (B : Set (Fin n → ℝ)) (z : Fin n → ℝ) :
    {ζ | ins i0 ζ z ∈ W ∩ blk i0 ⁻¹' B} = if z ∈ B then {ζ | ins i0 ζ z ∈ W} else ∅ := by
  ext ζ
  split_ifs with h <;> simp [h]

lemma gauss_prob_ofReal (S : Set ℝ) : gaussianReal 0 1 S = ENNReal.ofReal ((gaussianReal 0 1).real S) := by
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

set_option maxHeartbeats 1000000 in
/-- **Upper bound.** `P(W ∩ {bulk ∈ B}) ≤ √p Π κ_j^{−1/2} ∫_B e^{C₂/(2p)} dQ_κ`. -/
lemma core_upper {i0 : Fin (n + 1)} {lam : ℝ} {d : Fin n → ℝ} {rm rp : ℝ} (hrm0 : 0 < rm) (hlam : lam < rm)
    (hr : rm ≤ rp) (hd : ∀ j, lam < d j) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    gaussPi (n + 1) (Wset i0 lam d rm rp ∩ blk i0 ⁻¹' B) ≤
      ENNReal.ofReal (√((n : ℝ) + 1)) * ENNReal.ofReal (∏ j, kap d lam rp j ^ (-(1 / 2 : ℝ))) *
        ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (exp (Cq d lam rp z / (2 * ((n : ℝ) + 1))))) z
          ∂tiltPi (kap d lam rp) := by
  have hp : lam < rp := by linarith
  have hκ : ∀ j, 0 < kap d lam rp j := fun j => div_pos (by linarith [hd j]) (by linarith)
  set P : ℝ := (n : ℝ) + 1
  have hP : 1 ≤ P := by simp only [P]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set t : ℝ := 1 / 2 - 1 / (2 * P)
  have hP0 : 0 < P := by linarith
  have ht0 : 0 ≤ t := by
    have : 1 / (2 * P) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    simp only [t]; linarith
  have ht : t < 1 / 2 := by
    have : 0 < 1 / (2 * P) := by positivity
    simp only [t]; linarith
  have h12t : (1 - 2 * t) ^ (-(1 / 2 : ℝ)) = √P := by
    have e : 1 - 2 * t = P⁻¹ := by simp only [t]; field_simp; ring
    rw [e, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, Real.sqrt_eq_rpow]
  have hmeasW := measurableSet_Wset i0 lam d rm rp
  rw [gauss_split i0 (hmeasW.inter (measurable_blk i0 hB))]
  -- pointwise bound on the sections
  have hsec : ∀ z, gaussianReal 0 1 {ζ | ins i0 ζ z ∈ Wset i0 lam d rm rp ∩ blk i0 ⁻¹' B} ≤
      B.indicator (fun z => ENNReal.ofReal (exp (Cq d lam rp z / (2 * P))) *
        ENNReal.ofReal (√P) * ENNReal.ofReal (exp (-(∑ j, (kap d lam rp j - 1) * z j ^ 2) / 2))) z := by
    intro z
    rw [sec_inter]
    by_cases hz : z ∈ B
    · rw [if_pos hz, Set.indicator_of_mem hz]
      refine le_trans (measure_mono (Wsec_sub hrm0 hlam hr z)) ?_
      rw [gauss_prob_ofReal, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (gauss_sq_ge_le ht0 ht _) ?_)
      rw [h12t, ← Aq_eq d hp]
      have hA := Aq_le_Cq d hp z
      have e1 : exp (-t * Aq d lam rp z) = exp (Aq d lam rp z / (2 * P)) * exp (-(Aq d lam rp z) / 2) := by
        rw [← exp_add]; congr 1; simp only [t]; ring
      rw [e1]
      have h2 : exp (Aq d lam rp z / (2 * P)) ≤ exp (Cq d lam rp z / (2 * P)) :=
        exp_le_exp.2 (div_le_div_of_nonneg_right hA (by positivity))
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (exp_pos (-(Aq d lam rp z) / 2)).le)
        (Real.sqrt_nonneg P)
      nlinarith [exp_pos (-(Aq d lam rp z) / 2), Real.sqrt_nonneg P]
    · rw [if_neg hz, Set.indicator_of_notMem hz, measure_empty]
  refine le_trans (lintegral_mono hsec) ?_
  have hF : Measurable (B.indicator fun z => ENNReal.ofReal (exp (Cq d lam rp z / (2 * P))) *
      ENNReal.ofReal (√P)) := by
    refine Measurable.indicator ?_ hB
    exact ((measurable_Cq d lam rp).div_const _).exp.ennreal_ofReal.mul_const _
  have e2 : ∀ z, B.indicator (fun z => ENNReal.ofReal (exp (Cq d lam rp z / (2 * P))) *
        ENNReal.ofReal (√P) * ENNReal.ofReal (exp (-(∑ j, (kap d lam rp j - 1) * z j ^ 2) / 2))) z =
      B.indicator (fun z => ENNReal.ofReal (exp (Cq d lam rp z / (2 * P))) * ENNReal.ofReal (√P)) z *
        ENNReal.ofReal (exp (-(∑ j, (kap d lam rp j - 1) * z j ^ 2) / 2)) := fun z => by
    by_cases hz : z ∈ B
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  simp_rw [e2]
  rw [tilt_lintegral hκ hF]
  have e3 : ∀ z, B.indicator (fun z => ENNReal.ofReal (exp (Cq d lam rp z / (2 * P))) * ENNReal.ofReal (√P)) z =
      ENNReal.ofReal (√P) * B.indicator (fun z => ENNReal.ofReal (exp (Cq d lam rp z / (2 * P)))) z := fun z => by
    by_cases hz : z ∈ B
    · simp [Set.indicator_of_mem hz, mul_comm]
    · simp [Set.indicator_of_notMem hz]
  simp_rw [e3]
  rw [lintegral_const_mul _ (Measurable.indicator
    ((measurable_Cq d lam rp).div_const _).exp.ennreal_ofReal hB)]
  exact le_of_eq (by ring)

/-- `A' = (S₁ − r₋S₀)/(r₋ − λ)`. -/
noncomputable def Aq' (d : Fin n → ℝ) (lam rm : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ j, d j * z j ^ 2 - rm * ∑ j, z j ^ 2) / (rm - lam)

set_option maxHeartbeats 1000000 in
/-- **Lower bound.** If on `Good` we have `1 ≤ A`, `A + 3 ≤ A'` and `A ≤ A_up`, then
`P(W) ≥ c₀ A_up^{−1/2} Π κ_j^{−1/2} Q_κ(Good)`, `c₀ = (2π)^{−1/2}e^{−3/2}`. -/
lemma core_lower {i0 : Fin (n + 1)} {lam : ℝ} {d : Fin n → ℝ} {rm rp : ℝ} (hlam : lam < rm)
    (hr : rm ≤ rp) (hd : ∀ j, lam < d j) {Good : Set (Fin n → ℝ)} (hG : MeasurableSet Good) {Aup : ℝ}
    (hgood : ∀ z ∈ Good, 1 ≤ Aq d lam rp z ∧ Aq d lam rp z + 3 ≤ Aq' d lam rm z ∧ Aq d lam rp z ≤ Aup) :
    ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(3 / 2)) * (√Aup)⁻¹) *
        ENNReal.ofReal (∏ j, kap d lam rp j ^ (-(1 / 2 : ℝ))) * tiltPi (kap d lam rp) Good ≤
      gaussPi (n + 1) (Wset i0 lam d rm rp) := by
  have hp : lam < rp := by linarith
  have hκ : ∀ j, 0 < kap d lam rp j := fun j => div_pos (by linarith [hd j]) (by linarith)
  set c0 : ℝ := (√(2 * π))⁻¹ * exp (-(3 / 2))
  have hc0 : 0 < c0 := by positivity
  have hmeasW := measurableSet_Wset i0 lam d rm rp
  refine le_trans ?_ (measure_mono (Set.inter_subset_left (t := blk i0 ⁻¹' Good)))
  rw [gauss_split i0 (hmeasW.inter (measurable_blk i0 hG))]
  have hsec : ∀ z, Good.indicator (fun _ => ENNReal.ofReal (c0 * (√Aup)⁻¹)) z *
      ENNReal.ofReal (exp (-(∑ j, (kap d lam rp j - 1) * z j ^ 2) / 2)) ≤
      gaussianReal 0 1 {ζ | ins i0 ζ z ∈ Wset i0 lam d rm rp ∩ blk i0 ⁻¹' Good} := by
    intro z
    rw [sec_inter]
    by_cases hz : z ∈ Good
    · rw [if_pos hz, Set.indicator_of_mem hz]
      obtain ⟨h1, h3, hup⟩ := hgood z hz
      refine le_trans ?_ (measure_mono (Wsec_sup (i0 := i0) hlam hr (by linarith)))
      rw [gauss_prob_ofReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (gauss_sq_window_low h1 h3))
      rw [← Aq_eq d hp]
      have hs : (√Aup)⁻¹ ≤ (√(Aq d lam rp z))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt hup)
      have e : -(Aq d lam rp z) / 2 = -Aq d lam rp z / 2 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc0.le)
        (exp_pos (-Aq d lam rp z / 2)).le
      simpa [c0, mul_assoc] using this
    · rw [Set.indicator_of_notMem hz, zero_mul]; exact bot_le
  refine le_trans ?_ (lintegral_mono hsec)
  rw [tilt_lintegral hκ (Measurable.indicator measurable_const hG), lintegral_indicator_const hG]
  exact le_of_eq (by ring)

/-- **Inclusion.** If every window configuration over `Good` has its condensed fraction within `ε` of `m`, the
deviation event inside the window lies over `Goodᶜ`. -/
lemma core_incl {i0 : Fin (n + 1)} {lam : ℝ} {d : Fin n → ℝ} {rm rp m ε : ℝ} (hrm0 : 0 < rm) (hlam : lam < rm)
    (hr : rm ≤ rp) {Good : Set (Fin n → ℝ)}
    (hdev : ∀ z ∈ Good, ∀ ζ : ℝ, Aq d lam rp z ≤ ζ ^ 2 → ζ ^ 2 ≤ Aq' d lam rm z →
      |ζ ^ 2 / (ζ ^ 2 + ∑ j, z j ^ 2) - m| ≤ ε) :
    Wset i0 lam d rm rp ∩ Dset i0 m ε ⊆ Wset i0 lam d rm rp ∩ blk i0 ⁻¹' Goodᶜ := by
  rintro y ⟨hW, hD⟩
  refine ⟨hW, fun hG => ?_⟩
  obtain ⟨ζ, z, rfl⟩ : ∃ ζ z, y = ins i0 ζ z :=
    ⟨y i0, blk i0 y, (Fin.insertNth_self_removeNth i0 y).symm⟩
  simp only [Set.mem_preimage, blk_ins] at hG
  simp only [Wset, Dset, Set.mem_ofPred_eq, quad_ins, sumsq_insertNth] at hW hD
  have hpos : 0 < ζ ^ 2 + ∑ j, z j ^ 2 := by
    by_contra h
    have h0 : ζ ^ 2 + ∑ j, z j ^ 2 = 0 :=
      le_antisymm (not_lt.1 h) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))
    rw [h0, div_zero] at hW
    exact absurd hW.1 (not_le.2 hrm0)
  obtain ⟨h1, h2⟩ := (window_iff hlam hr hpos).1 hW
  have hi : ins i0 ζ z i0 = ζ := by simp [ins]
  rw [hi] at hD
  exact absurd (hdev z hG ζ h1 h2) (not_le.2 hD)

end Core


/-! ### Chernoff bounds for weighted chi-squares -/

section Tails

variable {n : ℕ}

lemma chernoff_ge (c : Fin n → ℝ) {s b : ℝ} (hs : 0 ≤ s) (hc : ∀ j, 2 * s * c j < 1) :
    (gaussPi n).real {w | b ≤ ∑ j, c j * w j ^ 2} ≤
      exp (-(s * b) - (1 / 2) * ∑ j, log (1 + 2 * (-s) * c j)) := by
  have hκ : ∀ j, 0 < 1 + 2 * (-s) * c j := fun j => by linarith [hc j]
  have hint := integrable_exp_quad (p := n) hκ
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi n) (ae_of_all _ fun z => (exp_pos _).le)
    hint (exp (s * b))
  rw [integral_exp_quad hκ] at hm
  have hsub : {w : Fin n → ℝ | b ≤ ∑ j, c j * w j ^ 2} ⊆
      {w | exp (s * b) ≤ exp (-(-s) * ∑ j, c j * w j ^ 2)} := fun w hw => by
    simp only [Set.mem_ofPred_eq, neg_neg] at hw ⊢
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hw hs)
  have h2 := le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (exp_pos _).le) hm
  rw [show -(s * b) - (1 / 2) * ∑ j, log (1 + 2 * (-s) * c j) =
      -(1 / 2) * ∑ j, log (1 + 2 * (-s) * c j) - s * b by ring, Real.exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  exact h2

lemma chernoff_le' (c : Fin n → ℝ) {s b : ℝ} (hs : 0 ≤ s) (hc : ∀ j, 0 < 1 + 2 * s * c j) :
    (gaussPi n).real {w | ∑ j, c j * w j ^ 2 ≤ b} ≤
      exp (s * b - (1 / 2) * ∑ j, log (1 + 2 * s * c j)) := by
  have hint := integrable_exp_quad (p := n) hc
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi n) (ae_of_all _ fun z => (exp_pos _).le)
    hint (exp (-(s * b)))
  rw [integral_exp_quad hc] at hm
  have hsub : {w : Fin n → ℝ | ∑ j, c j * w j ^ 2 ≤ b} ⊆
      {w | exp (-(s * b)) ≤ exp (-s * ∑ j, c j * w j ^ 2)} := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    exact exp_le_exp.2 (by nlinarith)
  have h2 := le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (exp_pos _).le) hm
  rw [show s * b - (1 / 2) * ∑ j, log (1 + 2 * s * c j) =
      -(1 / 2) * ∑ j, log (1 + 2 * s * c j) - -(s * b) by ring, Real.exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  exact h2

lemma neg_log_one_sub_le' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at h
  have e : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  rw [e] at h
  have : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

lemma neg_log_one_add_le' {x : ℝ} (h0 : 0 ≤ x) : -log (1 + x) ≤ -x + x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at h
  have e : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
  rw [e] at h
  have : x - x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg x]
  linarith

/-- **Upper tail of a weighted chi-square.** For `0 ≤ c_j`, `4 s c_j ≤ 1`:
`P(Σ c_j w_j² ≥ Σ c_j + t) ≤ exp(−s t + 4 s² Σ c_j²)`. -/
lemma wchi_upper (c : Fin n → ℝ) (hc0 : ∀ j, 0 ≤ c j) {s t : ℝ} (hs : 0 ≤ s) (hc : ∀ j, 4 * s * c j ≤ 1) :
    (gaussPi n).real {w | ∑ j, c j + t ≤ ∑ j, c j * w j ^ 2} ≤ exp (-(s * t) + 4 * s ^ 2 * ∑ j, c j ^ 2) := by
  refine le_trans (chernoff_ge c hs fun j => by linarith [hc j]) (exp_le_exp.2 ?_)
  have hl : ∀ j, -log (1 + 2 * (-s) * c j) ≤ 2 * s * c j + 2 * (2 * s * c j) ^ 2 := fun j => by
    have e : 1 + 2 * (-s) * c j = 1 - 2 * s * c j := by ring
    rw [e]; exact neg_log_one_sub_le' (by have := hc0 j; positivity) (by linarith [hc j])
  have hsum : -(1 / 2) * ∑ j, log (1 + 2 * (-s) * c j) ≤ ∑ j, (s * c j + 4 * s ^ 2 * c j ^ 2) := by
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hl j]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  nlinarith

/-- **Lower tail of a weighted chi-square.** For `0 ≤ c_j`: `P(Σ c_j w_j² ≤ Σ c_j − t) ≤ exp(−s t + 2 s² Σ c_j²)`. -/
lemma wchi_lower (c : Fin n → ℝ) (hc0 : ∀ j, 0 ≤ c j) {s t : ℝ} (hs : 0 ≤ s) :
    (gaussPi n).real {w | ∑ j, c j * w j ^ 2 ≤ ∑ j, c j - t} ≤ exp (-(s * t) + 2 * s ^ 2 * ∑ j, c j ^ 2) := by
  have hc : ∀ j, 0 < 1 + 2 * s * c j := fun j => by have := hc0 j; positivity
  refine le_trans (chernoff_le' c hs hc) (exp_le_exp.2 ?_)
  have hl : ∀ j, -log (1 + 2 * s * c j) ≤ -(2 * s * c j) + (2 * s * c j) ^ 2 := fun j =>
    neg_log_one_add_le' (by have := hc0 j; positivity)
  have hsum : -(1 / 2) * ∑ j, log (1 + 2 * s * c j) ≤ ∑ j, (-(s * c j) + 2 * s ^ 2 * c j ^ 2) := by
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hl j]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have : 0 ≤ s ^ 2 * ∑ j, c j ^ 2 := by positivity
  nlinarith

/-- Events of the tilted law as events of the standard one. -/
lemma tilt_real_eq {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (tiltPi κ).real S = (gaussPi n).real {w | (fun j => (√(κ j))⁻¹ * w j) ∈ S} := by
  have hm : Measurable (fun y : Fin n → ℝ => fun k => (√(κ k))⁻¹ * y k) :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  rw [tiltPi_eq_map hκ, measureReal_def, Measure.map_apply hm hS, ← measureReal_def]
  rfl

lemma sq_tilt {κ : ℝ} (hκ : 0 < κ) (w : ℝ) : ((√κ)⁻¹ * w) ^ 2 = κ⁻¹ * w ^ 2 := by
  rw [mul_pow, inv_pow, Real.sq_sqrt hκ.le]

end Tails


/-! ### The bad event of the tilted law -/

section Bad

variable {n : ℕ}

/-- `Σ κ_j z_j²`. -/
noncomputable def cqk (κ : Fin n → ℝ) (z : Fin n → ℝ) : ℝ := ∑ j, κ j * z j ^ 2

/-- The good event of the tilted bulk. -/
def goodSet (κ : Fin n → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {z | |cqk κ z - n| ≤ δ * n ∧ |∑ j, z j ^ 2 - ∑ j, (κ j)⁻¹| ≤ δ * n}

lemma measurableSet_goodSet (κ : Fin n → ℝ) (δ : ℝ) : MeasurableSet (goodSet κ δ) := by
  have h1 : Measurable fun z : Fin n → ℝ => |cqk κ z - n| := by unfold cqk; fun_prop
  have h2 : Measurable fun z : Fin n → ℝ => |∑ j, z j ^ 2 - ∑ j, (κ j)⁻¹| := by fun_prop
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

lemma cqk_tilt {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (w : Fin n → ℝ) :
    cqk κ (fun j => (√(κ j))⁻¹ * w j) = ∑ j, 1 * w j ^ 2 := by
  unfold cqk
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq_tilt (hκ j)]; field_simp [(hκ j).ne']

lemma s0_tilt {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (w : Fin n → ℝ) :
    ∑ j, ((fun j => (√(κ j))⁻¹ * w j) j) ^ 2 = ∑ j, (κ j)⁻¹ * w j ^ 2 :=
  Finset.sum_congr rfl fun j _ => sq_tilt (hκ j) _

set_option maxHeartbeats 1000000 in
/-- **The bad event is exponentially rare.** With `κ_j ≥ κ_min > 0`, `Σ 1/κ_j ≤ K n`, `K ≥ 1`, `0 < δ ≤ 1`:
`Q_κ(Good_δᶜ) ≤ 2e^{−δ²n/16} + 2e^{−κ_min δ² n/(16K)}`. -/
lemma tilt_bad_le {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) {kmin K δ : ℝ} (hk : 0 < kmin) (hkm : ∀ j, kmin ≤ κ j)
    (hK : 1 ≤ K) (hM : ∑ j, (κ j)⁻¹ ≤ K * n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (tiltPi κ).real (goodSet κ δ)ᶜ ≤ 2 * exp (-(δ ^ 2 * n / 16)) + 2 * exp (-(kmin * δ ^ 2 * n / (16 * K))) := by
  set M := ∑ j, (κ j)⁻¹
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : ∀ j, 0 ≤ (κ j)⁻¹ := fun j => (inv_pos.2 (hκ j)).le
  have hcle : ∀ j, (κ j)⁻¹ ≤ kmin⁻¹ := fun j => inv_anti₀ hk (hkm j)
  have hsq : ∑ j, ((κ j)⁻¹) ^ 2 ≤ K * n / kmin := by
    have : ∀ j, ((κ j)⁻¹) ^ 2 ≤ (κ j)⁻¹ * kmin⁻¹ := fun j => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (hcle j) (hc0 j)
    calc ∑ j, ((κ j)⁻¹) ^ 2 ≤ ∑ j, (κ j)⁻¹ * kmin⁻¹ := Finset.sum_le_sum fun j _ => this j
      _ = M * kmin⁻¹ := by rw [← Finset.sum_mul]
      _ ≤ K * n * kmin⁻¹ := mul_le_mul_of_nonneg_right hM (inv_pos.2 hk).le
      _ = K * n / kmin := by ring
  -- the four tails
  set A1 := {z : Fin n → ℝ | n + δ * n ≤ cqk κ z}
  set A2 := {z : Fin n → ℝ | cqk κ z ≤ n - δ * n}
  set A3 := {z : Fin n → ℝ | M + δ * n ≤ ∑ j, z j ^ 2}
  set A4 := {z : Fin n → ℝ | ∑ j, z j ^ 2 ≤ M - δ * n}
  have hsub : (goodSet κ δ)ᶜ ⊆ (A1 ∪ A2) ∪ (A3 ∪ A4) := by
    intro z hz
    simp only [goodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hz
    rcases hz with h | h
    · left
      rcases lt_abs.1 h with h' | h'
      · left; simp only [A1, Set.mem_ofPred_eq]; linarith
      · right; simp only [A2, Set.mem_ofPred_eq]; linarith
    · right
      rcases lt_abs.1 h with h' | h'
      · left; simp only [A3, Set.mem_ofPred_eq]; linarith
      · right; simp only [A4, Set.mem_ofPred_eq]; linarith
  have hcq : Measurable (cqk κ) := by unfold cqk; fun_prop
  have hs0 : Measurable fun z : Fin n → ℝ => ∑ j, z j ^ 2 := by fun_prop
  have m1 : MeasurableSet A1 := measurableSet_le measurable_const hcq
  have m2 : MeasurableSet A2 := measurableSet_le hcq measurable_const
  have m3 : MeasurableSet A3 := measurableSet_le measurable_const hs0
  have m4 : MeasurableSet A4 := measurableSet_le hs0 measurable_const
  have hsum1 : ∑ j : Fin n, (1 : ℝ) = n := by simp
  have t1 : (tiltPi κ).real A1 ≤ exp (-(δ ^ 2 * n / 16)) := by
    rw [tilt_real_eq hκ m1]
    have h := wchi_upper (n := n) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (s := δ / 8) (t := δ * n) (by positivity)
      (fun _ => by linarith)
    simp only [hsum1, one_pow] at h
    refine le_trans (le_of_eq ?_) (le_trans h (exp_le_exp.2 ?_))
    · congr 1; ext w; simp only [A1, Set.mem_ofPred_eq, cqk_tilt hκ, one_mul]
    · nlinarith
  have t2 : (tiltPi κ).real A2 ≤ exp (-(δ ^ 2 * n / 16)) := by
    rw [tilt_real_eq hκ m2]
    have h := wchi_lower (n := n) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (s := δ / 4) (t := δ * n) (by positivity)
    simp only [hsum1, one_pow] at h
    refine le_trans (le_of_eq ?_) (le_trans h (exp_le_exp.2 ?_))
    · congr 1; ext w; simp only [A2, Set.mem_ofPred_eq, cqk_tilt hκ, one_mul]
    · nlinarith [sq_nonneg δ]
  set σ := kmin * δ / (8 * K)
  have hσ : 0 ≤ σ := by positivity
  have hσc : ∀ j, 4 * σ * (κ j)⁻¹ ≤ 1 := fun j => by
    have h1 : σ * (κ j)⁻¹ ≤ σ * kmin⁻¹ := mul_le_mul_of_nonneg_left (hcle j) hσ
    have h2 : σ * kmin⁻¹ = δ / (8 * K) := by simp only [σ]; field_simp
    have h3 : δ / (8 * K) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  have hσq : σ ^ 2 * (K * n / kmin) = kmin * δ ^ 2 * n / (64 * K) := by
    simp only [σ]; field_simp; ring
  have hσl : σ * (δ * n) = kmin * δ ^ 2 * n / (8 * K) := by simp only [σ]; field_simp
  have hX : 0 ≤ kmin * δ ^ 2 * n / (64 * K) := by positivity
  have t3 : (tiltPi κ).real A3 ≤ exp (-(kmin * δ ^ 2 * n / (16 * K))) := by
    rw [tilt_real_eq hκ m3]
    have h := wchi_upper (fun j => (κ j)⁻¹) hc0 (s := σ) (t := δ * n) hσ hσc
    refine le_trans (le_of_eq ?_) (le_trans h (exp_le_exp.2 ?_))
    · congr 1; ext w; simp only [A3, M, Set.mem_ofPred_eq, s0_tilt hκ]
    · have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * σ ^ 2)
      have e : 4 * σ ^ 2 * (K * n / kmin) = 4 * (σ ^ 2 * (K * n / kmin)) := by ring
      rw [e, hσq] at this
      rw [hσl]
      have e2 : kmin * δ ^ 2 * n / (16 * K) = 4 * (kmin * δ ^ 2 * n / (64 * K)) := by ring
      have e3 : kmin * δ ^ 2 * n / (8 * K) = 8 * (kmin * δ ^ 2 * n / (64 * K)) := by ring
      rw [e2, e3] at *; linarith
  have t4 : (tiltPi κ).real A4 ≤ exp (-(kmin * δ ^ 2 * n / (16 * K))) := by
    rw [tilt_real_eq hκ m4]
    have h := wchi_lower (fun j => (κ j)⁻¹) hc0 (s := σ) (t := δ * n) hσ
    refine le_trans (le_of_eq ?_) (le_trans h (exp_le_exp.2 ?_))
    · congr 1; ext w; simp only [A4, M, Set.mem_ofPred_eq, s0_tilt hκ]
    · have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)
      have e : 2 * σ ^ 2 * (K * n / kmin) = 2 * (σ ^ 2 * (K * n / kmin)) := by ring
      rw [e, hσq] at this
      rw [hσl]
      have e2 : kmin * δ ^ 2 * n / (16 * K) = 4 * (kmin * δ ^ 2 * n / (64 * K)) := by ring
      have e3 : kmin * δ ^ 2 * n / (8 * K) = 8 * (kmin * δ ^ 2 * n / (64 * K)) := by ring
      rw [e2, e3] at *; linarith
  calc (tiltPi κ).real (goodSet κ δ)ᶜ ≤ (tiltPi κ).real ((A1 ∪ A2) ∪ (A3 ∪ A4)) := measureReal_mono hsub
    _ ≤ (tiltPi κ).real (A1 ∪ A2) + (tiltPi κ).real (A3 ∪ A4) := measureReal_union_le _ _
    _ ≤ ((tiltPi κ).real A1 + (tiltPi κ).real A2) + ((tiltPi κ).real A3 + (tiltPi κ).real A4) :=
        add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ _ := by linarith

lemma tilt_lintegral_exp {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) :
    ∫⁻ z, ENNReal.ofReal (exp (cqk κ z / 4)) ∂tiltPi κ = ENNReal.ofReal (exp ((n : ℝ) / 2 * log 2)) := by
  have hm : Measurable (fun y : Fin n → ℝ => fun k => (√(κ k))⁻¹ * y k) :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  rw [tiltPi_eq_map hκ, lintegral_map (by unfold cqk; fun_prop) hm]
  have hc : ∀ k : Fin n, 0 < 1 + 2 * (-(1 / 4 : ℝ)) * (fun _ => (1 : ℝ)) k := fun _ => by norm_num
  have e1 : ∀ w : Fin n → ℝ, exp (cqk κ (fun k => (√(κ k))⁻¹ * w k) / 4) =
      exp (-(-(1 / 4 : ℝ)) * ∑ k, (fun _ => (1 : ℝ)) k * w k ^ 2) := fun w => by
    rw [cqk_tilt hκ]; congr 1; ring
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_quad hc) (ae_of_all _ fun _ => (exp_pos _).le),
    integral_exp_quad hc]
  congr 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (1 : ℝ) + 2 * -(1 / 4) * 1 = 2⁻¹ by norm_num, Real.log_inv]
  ring

lemma exp_split {C P : ℝ} (hC : 0 ≤ C) (hP : 4 ≤ P) : exp (C / (2 * P)) ≤ exp 2 + exp (C / 4 - P / 2) := by
  by_cases h : C ≤ 4 * P
  · have : C / (2 * P) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [exp_le_exp.2 this, exp_pos (C / 4 - P / 2)]
  · push Not at h
    have : C / (2 * P) ≤ C / 4 - P / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [exp_le_exp.2 this, exp_pos 2]

lemma cqk_nonneg {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) (z : Fin n → ℝ) : 0 ≤ cqk κ z :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hκ j).le (sq_nonneg _)

/-- The exponential weight on the bad event. -/
lemma tilt_bad_exp {κ : Fin n → ℝ} (hκ : ∀ j, 0 < κ j) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) {P : ℝ}
    (hP : 4 ≤ P) :
    ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (exp (cqk κ z / (2 * P)))) z ∂tiltPi κ ≤
      ENNReal.ofReal (exp 2 * (tiltPi κ).real B + exp (-(P / 2) + (n : ℝ) / 2 * log 2)) := by
  have hcq : Measurable (cqk κ) := by unfold cqk; fun_prop
  calc ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (exp (cqk κ z / (2 * P)))) z ∂tiltPi κ
      ≤ ∫⁻ z, (B.indicator (fun _ => ENNReal.ofReal (exp 2)) z +
          ENNReal.ofReal (exp (-(P / 2))) * ENNReal.ofReal (exp (cqk κ z / 4))) ∂tiltPi κ := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ B
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (exp_pos _).le,
            ← Real.exp_add, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have := exp_split (cqk_nonneg hκ z) hP
          rw [show -(P / 2) + cqk κ z / 4 = cqk κ z / 4 - P / 2 by ring]
          exact this
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_add]; exact zero_le
    _ = ENNReal.ofReal (exp 2) * tiltPi κ B +
          ENNReal.ofReal (exp (-(P / 2))) * ENNReal.ofReal (exp ((n : ℝ) / 2 * log 2)) := by
        rw [lintegral_add_left (Measurable.indicator measurable_const hB), lintegral_indicator_const hB,
          lintegral_const_mul _ ((hcq.div_const _).exp.ennreal_ofReal), tilt_lintegral_exp hκ]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add, ← ofReal_measureReal (μ := tiltPi κ) (s := B),
          ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (exp_pos _).le]

end Bad

/-! ### The finite-dimensional ratio bound -/

section Ratio

variable {n : ℕ}

lemma Cq_eq_cqk (d : Fin n → ℝ) (lam rp : ℝ) : Cq d lam rp = cqk (kap d lam rp) := rfl

set_option maxHeartbeats 2000000 in
/-- **The ratio bound at fixed dimension.** With `P = n + 1` and
`Bad = 2e^{−δ²n/16} + 2e^{−κ_min δ²n/(16K)}`:
`c₀ (2P)^{−1/2} (1 − Bad) P(W ∩ D) ≤ √P (e² Bad + e^{−P/2 + (n/2) log 2}) P(W)`. -/
lemma det_bound {i0 : Fin (n + 1)} {lam : ℝ} {d : Fin n → ℝ} {rm rp m ε δ K kmin : ℝ}
    (hrm0 : 0 < rm) (hlam : lam < rm) (hr : rm ≤ rp) (hd : ∀ j, lam < d j)
    (hk : 0 < kmin) (hkm : ∀ j, kmin ≤ kap d lam rp j) (hK : 1 ≤ K)
    (hM : ∑ j, (kap d lam rp j)⁻¹ ≤ K * n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hP : 4 ≤ (n : ℝ) + 1)
    (hdev : ∀ z ∈ goodSet (kap d lam rp) δ, ∀ ζ : ℝ, Aq d lam rp z ≤ ζ ^ 2 → ζ ^ 2 ≤ Aq' d lam rm z →
      |ζ ^ 2 / (ζ ^ 2 + ∑ j, z j ^ 2) - m| ≤ ε)
    (hlow : ∀ z ∈ goodSet (kap d lam rp) δ, 1 ≤ Aq d lam rp z ∧ Aq d lam rp z + 3 ≤ Aq' d lam rm z) :
    (√(2 * π))⁻¹ * exp (-(3 / 2)) * (√(2 * ((n : ℝ) + 1)))⁻¹ *
        (1 - (2 * exp (-(δ ^ 2 * n / 16)) + 2 * exp (-(kmin * δ ^ 2 * n / (16 * K))))) *
        (gaussPi (n + 1)).real (Wset i0 lam d rm rp ∩ Dset i0 m ε) ≤
      √((n : ℝ) + 1) * (exp 2 * (2 * exp (-(δ ^ 2 * n / 16)) + 2 * exp (-(kmin * δ ^ 2 * n / (16 * K)))) +
        exp (-(((n : ℝ) + 1) / 2) + (n : ℝ) / 2 * log 2)) * (gaussPi (n + 1)).real (Wset i0 lam d rm rp) := by
  have hp : lam < rp := by linarith
  set κ := kap d lam rp with hκdef
  have hκ : ∀ j, 0 < κ j := fun j => div_pos (by linarith [hd j]) (by linarith)
  set P : ℝ := (n : ℝ) + 1
  set Bad := 2 * exp (-(δ ^ 2 * n / 16)) + 2 * exp (-(kmin * δ ^ 2 * n / (16 * K)))
  set G := goodSet κ δ
  have hG : MeasurableSet G := measurableSet_goodSet κ δ
  set Pk := ∏ j, κ j ^ (-(1 / 2 : ℝ))
  have hPk : 0 ≤ Pk := Finset.prod_nonneg fun j _ => rpow_nonneg (hκ j).le _
  set c0 : ℝ := (√(2 * π))⁻¹ * exp (-(3 / 2))
  have hc0 : 0 < c0 := by positivity
  set a : ℝ := (√(2 * P))⁻¹
  have ha : 0 < a := by positivity
  set T := exp 2 * Bad + exp (-(P / 2) + (n : ℝ) / 2 * log 2)
  -- upper bound
  have hU := core_upper (i0 := i0) hrm0 hlam hr hd hG.compl
  rw [Cq_eq_cqk] at hU
  have hE := tilt_bad_exp hκ hG.compl hP
  have hbad := tilt_bad_le hκ hk hkm hK hM hδ0 hδ1
  have hE' : ∫⁻ z, Gᶜ.indicator (fun z => ENNReal.ofReal (exp (cqk κ z / (2 * P)))) z ∂tiltPi κ ≤
      ENNReal.ofReal T := by
    refine le_trans hE (ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left hbad (exp_pos 2).le
    simp only [T]; linarith
  have hUD : (gaussPi (n + 1)).real (Wset i0 lam d rm rp ∩ Dset i0 m ε) ≤ √P * Pk * T := by
    have h1 := measure_mono (μ := gaussPi (n + 1)) (core_incl (i0 := i0) hrm0 hlam hr hdev)
    have h2 := le_trans h1 (le_trans hU (mul_le_mul_right hE' _))
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal (by have : 0 ≤ T := by positivity
                                  positivity)] at h3
    exact h3
  -- lower bound
  have hgood : ∀ z ∈ G, 1 ≤ Aq d lam rp z ∧ Aq d lam rp z + 3 ≤ Aq' d lam rm z ∧ Aq d lam rp z ≤ 2 * P := by
    intro z hz
    refine ⟨(hlow z hz).1, (hlow z hz).2, ?_⟩
    have h1 := Aq_le_Cq d hp z
    rw [Cq_eq_cqk] at h1
    have h2 : cqk κ z ≤ n + δ * n := by have := (abs_le.1 hz.1).2; linarith
    have : δ * n ≤ n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [P]; linarith
  have hL := core_lower (i0 := i0) hlam hr hd hG hgood
  have hLr : c0 * a * Pk * (tiltPi κ).real G ≤ (gaussPi (n + 1)).real (Wset i0 lam d rm rp) := by
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) hL
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hPk] at h3
    simpa [measureReal_def, c0, a, mul_assoc] using h3
  have hQG : 1 - Bad ≤ (tiltPi κ).real G := by
    have := prob_compl_eq_one_sub (μ := tiltPi κ) hG
    have h2 : (tiltPi κ).real Gᶜ = 1 - (tiltPi κ).real G := by
      rw [measureReal_def, this, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
      simp [measureReal_def]
    linarith
  have hT : 0 ≤ T := by positivity
  have hPD : 0 ≤ (gaussPi (n + 1)).real (Wset i0 lam d rm rp ∩ Dset i0 m ε) := measureReal_nonneg
  have hsP : 0 ≤ √P := Real.sqrt_nonneg _
  show c0 * a * (1 - Bad) * _ ≤ √P * T * _
  by_cases hB : 1 - Bad ≤ 0
  · have : c0 * a * (1 - Bad) * (gaussPi (n + 1)).real (Wset i0 lam d rm rp ∩ Dset i0 m ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hB) hPD
    exact le_trans this (by positivity)
  · push Not at hB
    calc c0 * a * (1 - Bad) * (gaussPi (n + 1)).real (Wset i0 lam d rm rp ∩ Dset i0 m ε)
        ≤ c0 * a * (tiltPi κ).real G * (√P * Pk * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQG (by positivity)) hUD hPD (by positivity)
      _ = √P * T * (c0 * a * Pk * (tiltPi κ).real G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLr (by positivity)

end Ratio


/-! ### The condensed fraction on the good event -/

section Good

variable {n : ℕ}

/-- **Elementary perturbation bound.** -/
lemma pure_dev {h0 ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, η ≤ 1 / 2 ∧ ∀ h r δ a : ℝ, |h - h0| ≤ η → |r - 1| ≤ η → 0 ≤ δ → δ ≤ η →
      (h - δ) / (1 + δ) ≤ a → a ≤ (h + δ) / (1 - δ) → |a - h0| ≤ ε ∧ |a / r - h0| ≤ ε := by
  set B := |h0| + 2
  have hB : 2 ≤ B := by simp only [B]; linarith [abs_nonneg h0]
  refine ⟨min (1 / 2) (ε / (8 * B)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro h r δ a hh hr hδ0 hδη h1 h2
  have hη1 : min (1 / 2) (ε / (8 * B)) ≤ 1 / 2 := min_le_left _ _
  have hη2 : min (1 / 2) (ε / (8 * B)) ≤ ε / (8 * B) := min_le_right _ _
  set η := min (1 / 2) (ε / (8 * B))
  have hηB : 8 * B * η ≤ ε := by
    have := mul_le_mul_of_nonneg_left hη2 (by positivity : (0 : ℝ) ≤ 8 * B)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hη0 : 0 ≤ η := le_trans hδ0 hδη
  have hab := abs_le.1 hh
  have hh0 := abs_le.1 (le_refl |h0|)
  have hd1 : 0 < 1 + δ := by linarith
  have hd2 : 0 < 1 - δ := by linarith
  -- `|a − h0| ≤ 2Bη`
  have hlo : h0 - 2 * B * η ≤ a := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ hd1]
    have : δ * |h0| ≤ η * |h0| := mul_le_mul_of_nonneg_right hδη (abs_nonneg _)
    have : -(δ * h0) ≤ δ * |h0| := by
      have := neg_abs_le h0; nlinarith
    have : 0 ≤ B * η * δ := by positivity
    nlinarith [abs_nonneg h0]
  have hhi : a ≤ h0 + 2 * B * η := by
    refine le_trans h2 ?_
    rw [div_le_iff₀ hd2]
    have : δ * |h0| ≤ η * |h0| := mul_le_mul_of_nonneg_right hδη (abs_nonneg _)
    have : δ * h0 ≤ δ * |h0| := mul_le_mul_of_nonneg_left (le_abs_self h0) hδ0
    have : B * η * δ ≤ B * η * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [abs_nonneg h0]
  have ha : |a - h0| ≤ 2 * B * η := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨by nlinarith, ?_⟩
  have hra := abs_le.1 hr
  have hr0 : 1 / 2 ≤ r := by linarith
  have haB : |a| ≤ 2 * B := by
    have : |a| ≤ |h0| + 2 * B * η := by
      have := abs_sub_abs_le_abs_sub a h0; linarith
    nlinarith [abs_nonneg h0]
  have e : a / r - h0 = a * ((1 - r) / r) + (a - h0) := by field_simp; ring
  have h1r : |(1 - r) / r| ≤ 2 * η := by
    rw [abs_div, abs_of_pos (by linarith : 0 < r), div_le_iff₀ (by linarith), abs_sub_comm]
    nlinarith [abs_nonneg (r - 1)]
  rw [e]
  calc |a * ((1 - r) / r) + (a - h0)| ≤ |a| * |(1 - r) / r| + |a - h0| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 * B * (2 * η) + 2 * B * η :=
        add_le_add (mul_le_mul haB h1r (abs_nonneg _) (by positivity)) ha
    _ ≤ ε := by nlinarith

lemma Cq_eq (d : Fin n → ℝ) {lam rp : ℝ} (hp : lam < rp) (z : Fin n → ℝ) :
    Cq d lam rp z = (∑ j, d j * z j ^ 2 - lam * ∑ j, z j ^ 2) / (rp - lam) := by
  have h : rp - lam ≠ 0 := by linarith
  simp only [Cq, kap, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp

lemma Aq'_eq (d : Fin n → ℝ) {lam rm rp : ℝ} (hm : lam < rm) (hr : rm ≤ rp) (z : Fin n → ℝ) :
    Aq' d lam rm z = (rp - lam) / (rm - lam) * Cq d lam rp z - ∑ j, z j ^ 2 := by
  rw [Cq_eq d (by linarith) z, Aq']
  have h1 : rm - lam ≠ 0 := by linarith
  have h2 : rp - lam ≠ 0 := by linarith
  field_simp; ring

lemma y_bounds {C S0 x r : ℝ} (hC : 0 < C) (hS : 0 ≤ S0) (hr : 1 ≤ r) (h1 : C - S0 ≤ x)
    (h2 : x ≤ r * C - S0) : 1 - S0 / C ≤ x / (x + S0) ∧ x / (x + S0) ≤ 1 - S0 / C / r := by
  have hx : 0 < x + S0 := by linarith
  have e : x / (x + S0) = 1 - S0 / (x + S0) := by field_simp; ring
  rw [e]
  constructor
  · have : S0 / (x + S0) ≤ S0 / C := div_le_div_of_nonneg_left hS hC (by linarith)
    linarith
  · have : S0 / C / r ≤ S0 / (x + S0) := by
      rw [div_div]; exact div_le_div_of_nonneg_left hS hx (by linarith)
    linarith

/-- **The good event.** If `h = Σκ_j⁻¹/n` and `r = (r₊−λ)/(r₋−λ)` are close to `h₀` and `1`, the condensed
fraction of every window configuration over the good event is within `ε` of `1 − h₀`, and the window over the
good event is wide. -/
lemma good_props {d : Fin n → ℝ} {lam rm rp h0 ε η δ : ℝ} (hlam : lam < rm) (hr : rm < rp) (hd : ∀ j, lam < d j)
    (hn : 0 < n)
    (hη : ∀ h r δ a : ℝ, |h - h0| ≤ η → |r - 1| ≤ η → 0 ≤ δ → δ ≤ η →
      (h - δ) / (1 + δ) ≤ a → a ≤ (h + δ) / (1 - δ) → |a - h0| ≤ ε ∧ |a / r - h0| ≤ ε)
    (hδ0 : 0 < δ) (hδη : δ ≤ η) (hδ1 : δ ≤ 1 / 2) (hm : ε < 1 - h0)
    (hh : |(∑ j, (kap d lam rp j)⁻¹) / n - h0| ≤ η)
    (hrr : |(rp - lam) / (rm - lam) - 1| ≤ η) :
    ∀ z ∈ goodSet (kap d lam rp) δ, (∀ ζ : ℝ, Aq d lam rp z ≤ ζ ^ 2 → ζ ^ 2 ≤ Aq' d lam rm z →
      |ζ ^ 2 / (ζ ^ 2 + ∑ j, z j ^ 2) - (1 - h0)| ≤ ε) ∧
      (n : ℝ) / 2 * (1 - h0 - ε) ≤ Aq d lam rp z ∧
      ((rp - lam) / (rm - lam) - 1) * ((n : ℝ) / 2) ≤ Aq' d lam rm z - Aq d lam rp z := by
  intro z hz
  have hp : lam < rp := by linarith
  set κ := kap d lam rp
  have hκ : ∀ j, 0 < κ j := fun j => div_pos (by linarith [hd j]) (by linarith)
  set C := Cq d lam rp z
  set S0 := ∑ j, z j ^ 2
  set M := ∑ j, (κ j)⁻¹
  set r := (rp - lam) / (rm - lam)
  have hr1 : 1 ≤ r := by rw [le_div_iff₀ (by linarith)]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hC1 := abs_le.1 hz.1
  have hS1 := abs_le.1 hz.2
  have hCe : C = cqk κ z := rfl
  rw [← hCe] at hC1
  have hCpos : (n : ℝ) / 2 ≤ C := by nlinarith
  have hCp : 0 < C := by linarith
  set a := S0 / C
  set h := M / n
  have hMn : M = h * n := by simp only [h]; field_simp
  have hah1 : (h - δ) / (1 + δ) ≤ a := by
    by_cases hh0 : h - δ ≤ 0
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hh0 (by linarith)) (div_nonneg hS0 hCp.le)
    · push Not at hh0
      rw [div_le_div_iff₀ (by linarith) hCp]
      have : (h - δ) * n ≤ S0 := by nlinarith
      nlinarith
  have hah2 : a ≤ (h + δ) / (1 - δ) := by
    rw [div_le_div_iff₀ hCp (by linarith)]
    have : S0 ≤ (h + δ) * n := by nlinarith
    have hh1 : 0 ≤ h + δ := by
      have : 0 ≤ M := Finset.sum_nonneg fun j _ => (inv_pos.2 (hκ j)).le
      have : 0 ≤ h := div_nonneg this hn0.le
      linarith
    nlinarith
  obtain ⟨hA1, hA2⟩ := hη h r δ a hh hrr hδ0.le hδη hah1 hah2
  have hAq : Aq d lam rp z = C - S0 := Aq_eq_Cq d hp z
  have hAq' : Aq' d lam rm z = r * C - S0 := Aq'_eq d hlam hr.le z
  refine ⟨fun ζ h1 h2 => ?_, ?_, ?_⟩
  · rw [hAq] at h1; rw [hAq'] at h2
    obtain ⟨y1, y2⟩ := y_bounds hCp hS0 hr1 h1 h2
    have := abs_le.1 hA1
    have := abs_le.1 hA2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hAq]
    have : C - S0 = C * (1 - a) := by simp only [a]; field_simp
    rw [this]
    have := abs_le.1 hA1
    have h1a : 1 - h0 - ε ≤ 1 - a := by linarith
    have : (n : ℝ) / 2 * (1 - a) ≤ C * (1 - a) := mul_le_mul_of_nonneg_right hCpos (by linarith)
    nlinarith
  · rw [hAq, hAq']
    nlinarith

end Good


/-! ### From the sphere to the eigenbasis -/

section Translate

open FiniteRank

open Matrix

variable {nr p : ℕ}

lemma range_eigs_smul {α : ℝ} (hα : 0 < α) (hp : 0 < p) (X : Matrix (Fin n) (Fin p) ℝ) :
    Set.range (isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)).eigenvalues = Set.range (dW α X) := by
  have hM : (α ^ (-(1 / 2 : ℝ)) • X)ᴴ * (α ^ (-(1 / 2 : ℝ)) • X) = α⁻¹ • (Xᴴ * X) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [star_trivial]
    rw [← Real.rpow_add hα, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [← (isHermitian_conjTranspose_mul_self _).spectrum_real_eq_range_eigenvalues]
  rw [hM, spectrum.smul_eq_smul, (isHermitian_conjTranspose_mul_self X).spectrum_real_eq_range_eigenvalues]
  · ext x
    simp only [Set.mem_smul_set, Set.mem_range, dW, Ridge.eig, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by ring⟩
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, by ring⟩
  · rw [(isHermitian_conjTranspose_mul_self X).spectrum_real_eq_range_eigenvalues]
    exact ⟨_, ⟨⟨0, hp⟩, rfl⟩⟩

lemma sInf_range_dW (hp : 0 < p) (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    sInf (Set.range (dW α X)) ∈ Set.range (dW α X) ∧ ∀ k, sInf (Set.range (dW α X)) ≤ dW α X k :=
  ⟨Set.Nonempty.csInf_mem ⟨_, ⟨⟨0, hp⟩, rfl⟩⟩ (Set.finite_range _),
    fun k => csInf_le (Set.finite_range _).bddBelow ⟨k, rfl⟩⟩

/-- The bottom eigenvector of `W'` in the eigenbasis. -/
lemma frob_Oev_sq {α : ℝ} (X : Matrix (Fin n) (Fin p) ℝ) {e₁ : Mat p 1} (he : sqn e₁ = 1) {lam : ℝ}
    (heig : Wprime α X * e₁ = lam • e₁) {i0 : Fin p} (huniq : ∀ k, k ≠ i0 → dW α X k ≠ lam) (u : Mat p 1) :
    frob (Oev X * u) e₁ ^ 2 = u i0 0 ^ 2 := by
  set hA := isHermitian_conjTranspose_mul_self X
  set f : Fin p → ℝ := fun k => evec hA k ⬝ᵥ cv e₁
  have hfrob : frob (Oev X * u) e₁ = ∑ k, u k 0 * f k := by
    simp only [frob, Fin.sum_univ_one, Matrix.mul_apply, Oev, Matrix.of_apply, f, cv, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hmv : Wprime α X *ᵥ cv e₁ = lam • cv e₁ := by
    funext i
    have := congrFun (congrFun heig i) 0
    simpa [Matrix.mul_apply, mulVec, dotProduct, cv] using this
  have hf : ∀ k, (dW α X k - lam) * f k = 0 := fun k => by
    have h1 : evec hA k ⬝ᵥ (Wprime α X *ᵥ cv e₁) = lam * f k := by
      rw [hmv, dotProduct_smul, smul_eq_mul]
    have h2 : evec hA k ⬝ᵥ (Wprime α X *ᵥ cv e₁) = dW α X k * f k := by
      rw [Wprime, Matrix.smul_mulVec, dotProduct_smul, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show (Xᵀ * X)ᵀ = Xᴴ * X by simp [Matrix.transpose_mul], mulVec_evec, smul_dotProduct]
      simp only [smul_eq_mul, dW, Ridge.eig, f]
      ring
    rw [sub_mul, ← h2, h1, sub_self]
  have hf0 : ∀ k, k ≠ i0 → f k = 0 := fun k hk =>
    (mul_eq_zero.1 (hf k)).resolve_left (sub_ne_zero.2 (huniq k hk))
  have hsum : ∑ k, f k ^ 2 = 1 := by
    rw [← sq_evec hA, ← he]
    simp [sqn, frob, cv, dotProduct]
  have hfi : f i0 ^ 2 = 1 := by
    rw [← hsum, Finset.sum_eq_single i0 (fun k _ hk => by rw [hf0 k hk]; ring) (by simp)]
  rw [hfrob, Finset.sum_eq_single i0 (fun k _ hk => by rw [hf0 k hk, mul_zero]) (by simp), mul_pow, hfi,
    mul_one]

lemma unitUnif_real_rot {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) {E : Set (Mat p 1)}
    (hE : MeasurableSet E) : (unitUnif p).real E = (unitUnif p).real {u | O * u ∈ E} := by
  conv_lhs => rw [← unitUnif_map_orth hO]
  rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_mul_mat O) hE]
  rfl

lemma nrm_sq {q : ℕ} (z : Fin q → ℝ) (k : Fin q) : nrm z k ^ 2 = z k ^ 2 / ∑ i, z i ^ 2 := by
  rw [nrm, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

lemma dfull_dW {q : ℕ} {α : ℝ} (X : Matrix (Fin nr) (Fin (q + 1)) ℝ) (i0 : Fin (q + 1)) :
    dfull i0 (dW α X i0) (fun j => dW α X (i0.succAbove j)) = dW α X :=
  Fin.insertNth_self_removeNth i0 _

set_option maxHeartbeats 1000000 in
/-- **The events in Gaussian coordinates.** -/
lemma event_eq {q : ℕ} {α : ℝ} (X : Matrix (Fin nr) (Fin (q + 1)) ℝ) (i0 : Fin (q + 1)) {e₁ : Mat (q + 1) 1}
    (he : sqn e₁ = 1) {lam : ℝ} (heig : Wprime α X * e₁ = lam • e₁) (hlam : dW α X i0 = lam)
    (huniq : ∀ k, k ≠ i0 → dW α X k ≠ lam) (s ε' ε m : ℝ) :
    (unitUnif (q + 1)).real {u | |quadF (Wprime α X) u - s| ≤ ε' ∧ ε < |frob u e₁ ^ 2 - m|} =
        (gaussPi (q + 1)).real (Wset i0 lam (fun j => dW α X (i0.succAbove j)) (s - ε') (s + ε') ∩ Dset i0 m ε) ∧
      (unitUnif (q + 1)).real {u | |quadF (Wprime α X) u - s| ≤ ε'} =
        (gaussPi (q + 1)).real (Wset i0 lam (fun j => dW α X (i0.succAbove j)) (s - ε') (s + ε')) := by
  have hq : 0 < q + 1 := Nat.succ_pos q
  have hdf := dfull_dW (α := α) X i0
  rw [hlam] at hdf
  set d := fun j => dW α X (i0.succAbove j)
  have hQ : Measurable (quadF (Wprime α X)) := (continuous_quadF _).measurable
  have hF : Measurable fun u : Mat (q + 1) 1 => frob u e₁ ^ 2 := by
    unfold frob; fun_prop
  have hc : Measurable fun v : Fin (q + 1) → ℝ => ∑ k, dW α X k * v k ^ 2 := by fun_prop
  constructor
  · have hE : MeasurableSet {u : Mat (q + 1) 1 | |quadF (Wprime α X) u - s| ≤ ε' ∧ ε < |frob u e₁ ^ 2 - m|} :=
      (measurableSet_le ((hQ.sub_const _).abs) measurable_const).inter
        (measurableSet_lt measurable_const ((hF.sub_const _).abs))
    rw [unitUnif_real_rot (Oev_orth X) hE]
    set A : Set (Fin (q + 1) → ℝ) := {v | |∑ k, dW α X k * v k ^ 2 - s| ≤ ε' ∧ ε < |v i0 ^ 2 - m|}
    have hA : MeasurableSet A := by
      simp only [A, Set.ofPred_and]
      exact (measurableSet_le ((hc.sub_const _).abs) measurable_const).inter
        (measurableSet_lt measurable_const (((measurable_pi_apply i0).pow_const 2).sub_const _).abs)
    have hset : {u : Mat (q + 1) 1 | Oev X * u ∈ {u | |quadF (Wprime α X) u - s| ≤ ε' ∧
        ε < |frob u e₁ ^ 2 - m|}} = {u | (fun k => u k 0) ∈ A} := by
      ext u
      simp only [Set.mem_ofPred_eq, A, quadF_Oev, frob_Oev_sq X he heig (fun k hk => huniq k hk)]
    rw [hset, unitUnif_real_eq_gauss hq hA]
    congr 1
    ext z
    simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, nrm_sq, Wset, Dset, Set.mem_inter_iff, hdf]
    have e : ∑ k, dW α X k * (z k ^ 2 / ∑ i, z i ^ 2) = (∑ k, dW α X k * z k ^ 2) / ∑ i, z i ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, abs_sub_le_iff, Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · have hE : MeasurableSet {u : Mat (q + 1) 1 | |quadF (Wprime α X) u - s| ≤ ε'} :=
      measurableSet_le ((hQ.sub_const _).abs) measurable_const
    rw [unitUnif_real_rot (Oev_orth X) hE]
    set A : Set (Fin (q + 1) → ℝ) := {v | |∑ k, dW α X k * v k ^ 2 - s| ≤ ε'}
    have hA : MeasurableSet A := measurableSet_le ((hc.sub_const _).abs) measurable_const
    have hset : {u : Mat (q + 1) 1 | Oev X * u ∈ {u | |quadF (Wprime α X) u - s| ≤ ε'}} =
        {u | (fun k => u k 0) ∈ A} := by
      ext u
      simp only [Set.mem_ofPred_eq, A, quadF_Oev]
    rw [hset, unitUnif_real_eq_gauss hq hA]
    congr 1
    ext z
    simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, nrm_sq, Wset, hdf]
    have e : ∑ k, dW α X k * (z k ^ 2 / ∑ i, z i ^ 2) = (∑ k, dW α X k * z k ^ 2) / ∑ i, z i ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, abs_sub_le_iff, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

end Translate


/-! ### The value of the condensate -/

section Mval

lemma zu_ue' {α : ℝ} (hα : 1 < α) : zu α (ue α) = wm α := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hrpow : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
  rw [zu, ue, wm, hrpow]
  have h1 : √α - 1 ≠ 0 := by linarith
  have h2 : √α ≠ 0 := by linarith
  field_simp [h1, h2, hα0.ne']
  nlinarith [hsqα]

/-- **The condensate below the window.** With `s = s_q`, `w = w'₋`, `G₀ = 𝖦(w'₋)`:
`1 − c(s) = 1 − (s − w) G₀`, and `0 < (s − w) G₀ < 1`. -/
lemma mval {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) :
    wm α < sq α γ ∧ 0 < mpG α (wm α) ∧ 1 - cs α (sq α γ) = 1 - (sq α γ - wm α) * mpG α (wm α) ∧
      0 < (sq α γ - wm α) * mpG α (wm α) ∧ (sq α γ - wm α) * mpG α (wm α) < 1 := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hrpow : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
  have hsq := (sq_spec hα hγ).1
  set s := sq α γ
  have hue := ue_pos hα
  have hG : mpG α (wm α) = α * ue α := by
    have := ((lem_mpinv hα).2.2 (ue α) ⟨hue, le_rfl⟩).1
    rwa [zu_ue' hα] at this
  have hs_pos : 0 < s := lt_trans (wm_pos hα) hsq.1
  have h2 : s < (√α - 1) / √α := by
    rw [hrpow] at hbelow
    have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
    linarith
  have hus : us α s = ue α := by
    rw [us]
    apply min_eq_left
    rw [ue, le_sub_iff_add_le, le_div_iff₀ hs_pos]
    have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
    rw [h1]
    have h3 : s * √α < √α - 1 := (lt_div_iff₀ (by linarith : 0 < √α)).1 h2
    have h4 : √α / (√α - 1) * s < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith : 0 < √α - 1)]; linarith
    linarith
  have hcs : cs α s = (s - wm α) * mpG α (wm α) := by rw [cs, hus, zu_ue' hα, hG]; ring
  refine ⟨hsq.1, by rw [hG]; positivity, by rw [hcs], by rw [hG]; exact mul_pos (sub_pos.2 hsq.1) (by positivity), ?_⟩
  -- `(s − w) α u_e < (y* − w) α u_e = 1`
  rw [hG, wm, hrpow]
  have hsq2 : √α ^ 2 = α := sq_sqrt hα0.le
  have hsa0 : 0 < √α - 1 := by linarith
  rw [ue]
  have e : α * (1 / (√α - 1)) = √α ^ 2 / (√α - 1) := by rw [hsq2]; ring
  rw [e]
  have hy : (1 - (√α)⁻¹) - (1 - (√α)⁻¹) ^ 2 = (√α - 1) / √α ^ 2 := by
    field_simp [(by linarith : √α ≠ 0)]; ring
  have h5 : s - (1 - (√α)⁻¹) ^ 2 < (√α - 1) / √α ^ 2 := by
    have : (√α - 1) / √α = 1 - (√α)⁻¹ := by field_simp [(by linarith : √α ≠ 0)]
    linarith
  calc (s - (1 - (√α)⁻¹) ^ 2) * (√α ^ 2 / (√α - 1)) < (√α - 1) / √α ^ 2 * (√α ^ 2 / (√α - 1)) :=
        mul_lt_mul_of_pos_right h5 (by positivity)
    _ = 1 := by field_simp

end Mval


/-! ### Asymptotics in the dimension -/

section Asym

/-- The bad-event bound as a function of the dimension. -/
noncomputable def Bd (δ P : ℝ) : ℝ := 2 * exp (-(δ ^ 2 * (P - 1) / 16)) + 2 * exp (-(3 * log P))

/-- The upper-bound weight as a function of the dimension. -/
noncomputable def Tm (δ P : ℝ) : ℝ := exp 2 * Bd δ P + exp (-((1 - log 2) / 2 * P))

lemma tendsto_mul_exp_neg {a : ℝ} (ha : 0 < a) : Tendsto (fun P : ℝ => P * exp (-(a * P))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
  have h2 := h.const_mul a⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun P => ?_
  simp only [Function.comp, id, pow_one]
  field_simp

lemma tendsto_mul_exp_log : Tendsto (fun P : ℝ => P * exp (-(3 * log P))) atTop (𝓝 0) := by
  have h : Tendsto (fun P : ℝ => exp (-2 * log P)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_log_atTop.const_mul_atTop_of_neg (by norm_num))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  rw [show -2 * log P = log P + -(3 * log P) by ring, Real.exp_add, Real.exp_log hP]

lemma tendsto_Bd {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun P => P * Bd δ P) atTop (𝓝 0) := by
  have ha : 0 < δ ^ 2 / 16 := by positivity
  have h1 := (tendsto_mul_exp_neg ha).const_mul (2 * exp (δ ^ 2 / 16))
  have h2 := tendsto_mul_exp_log.const_mul 2
  rw [mul_zero] at h1 h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun P => ?_
  simp only [Bd]
  rw [show -(δ ^ 2 * (P - 1) / 16) = δ ^ 2 / 16 + -(δ ^ 2 / 16 * P) by ring, Real.exp_add]
  ring

lemma tendsto_Bd' {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun P => Bd δ P) atTop (𝓝 0) := by
  have h := (tendsto_Bd hδ).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  field_simp

lemma tendsto_Tm {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun P => P * Tm δ P) atTop (𝓝 0) := by
  have hl : 0 < (1 - log 2) / 2 := by
    have := Real.log_two_lt_d9; linarith
  have h := ((tendsto_Bd hδ).const_mul (exp 2)).add (tendsto_mul_exp_neg hl)
  rw [mul_zero, zero_add] at h
  refine h.congr fun P => ?_
  simp only [Tm]; ring

/-- **The dimension is eventually large enough.** -/
lemma asym_real {δ ε c0 : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hc0 : 0 < c0) :
    ∀ᶠ P : ℝ in atTop, Bd δ P < 1 ∧ √2 * P * Tm δ P ≤ ε * c0 * (1 - Bd δ P) := by
  have h1 := tendsto_Bd' hδ
  have h2 : Tendsto (fun P => ε * c0 * (1 - Bd δ P) - √2 * (P * Tm δ P)) atTop (𝓝 (ε * c0)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (ε * c0) |>.sub
      ((tendsto_Tm hδ).const_mul √2)
    simpa using this
  filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    h2.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < ε * c0))] with P hP1 hP2
  exact ⟨hP1, by nlinarith⟩

end Asym


/-! ### One matrix at a time -/

section PerX

open Matrix FiniteRank

lemma sum_filter_ne {q : ℕ} (i0 : Fin (q + 1)) (f : Fin (q + 1) → ℝ) :
    ∑ k ∈ Finset.univ.filter (· ≠ i0), f k = ∑ j, f (i0.succAbove j) := by
  rw [Finset.sum_filter, Fin.sum_univ_succAbove _ i0]
  simp [Fin.succAbove_ne]

set_option maxHeartbeats 4000000 in
/-- **The deterministic step.** For one matrix `X` with a simple bottom eigenvalue separated by `C log p / p`
from the rest, close to `w'₋`, and with edge Stieltjes sum close to `G₀`, the conditional bound holds. -/
lemma per_X {nr p : ℕ} {α : ℝ} (hα0 : 0 < α) (X : Matrix (Fin nr) (Fin p) ℝ)
    {s w G0 h0 ε ε1 η τ ε' τ1 : ℝ}
    (hρ0 : 0 < s - w) (hh0pos : 0 < h0) (hh0 : h0 < 1)
    (hε1 : 0 < ε1) (hε1ε : ε1 ≤ ε) (hε1h : ε1 ≤ (1 - h0) / 2)
    (hη0 : 0 < η) (hη12 : η ≤ 1 / 2)
    (hη : ∀ h r δ a : ℝ, |h - h0| ≤ η → |r - 1| ≤ η → 0 ≤ δ → δ ≤ η →
      (h - δ) / (1 + δ) ≤ a → a ≤ (h + δ) / (1 - δ) → |a - h0| ≤ ε1 ∧ |a / r - h0| ≤ ε1)
    (hτ0 : 0 < τ)
    (hτ : ∀ x y z : ℝ, |x - (s - w)| < τ → |y - 1| < τ → |z - G0| < τ → |x * y * z - h0| < η)
    (hε'0 : 0 < ε') (hε'τ : ε' ≤ τ / 3) (hε'ρ : ε' ≤ (s - w) / 4) (hε'η : ε' ≤ η * (s - w) / 4)
    (hτ10 : 0 < τ1) (hτ1τ : τ1 ≤ τ / 3) (hτ1ρ : τ1 ≤ (s - w) / 4) (hw : 0 < w)
    (hp4 : 4 ≤ (p : ℝ)) (hpτ : 1 / ((p : ℝ) - 1) < τ) (hph : 4 / (1 - h0) ≤ (p : ℝ) - 1)
    (hpε : 6 * (s - w) / ε' ≤ (p : ℝ) - 1)
    (hasym : Bd η p < 1 ∧ √2 * p * Tm η p ≤ ε * ((√(2 * π))⁻¹ * exp (-(3 / 2))) * (1 - Bd η p))
    {k₁ : Fin p}
    (hgap : ∀ k, k ≠ k₁ → dW α X k₁ + 192 * (s - w) * (h0 + 1) / η ^ 2 * log p / p ≤ dW α X k)
    (hlo : w - τ1 ≤ dW α X k₁) (hhi : dW α X k₁ ≤ w + τ1)
    (hg : |(p : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter (· ≠ k₁), 1 / (dW α X k - dW α X k₁) - G0| ≤ τ / 2) :
    ∀ e₁ : Mat p 1, sqn e₁ = 1 → Wprime α X * e₁ =
        (sInf (Set.range (isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)).eigenvalues)) • e₁ →
      (unitUnif p).real {u | |quadF (Wprime α X) u - s| ≤ ε' ∧ ε < |frob u e₁ ^ 2 - (1 - h0)|} ≤
        ε * (unitUnif p).real {u | |quadF (Wprime α X) u - s| ≤ ε'} := by
  have hp4' : 4 ≤ p := by exact_mod_cast hp4
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  intro e₁ he heig
  set P : ℝ := ((q + 1 : ℕ) : ℝ) with hPdef
  have hPq : P = (q : ℝ) + 1 := by simp [P]
  have hq1 : (3 : ℝ) ≤ q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  set lam := dW α X k₁
  set ρ0 := s - w
  set K := h0 + 1
  set Cc := 192 * ρ0 * K / η ^ 2
  have hlogP : 0 < log P := Real.log_pos (by linarith)
  have hCc : 0 < Cc := by positivity
  have hgP : 0 < Cc * log P / P := by positivity
  have hgt : ∀ k, k ≠ k₁ → lam < dW α X k := fun k hk => by linarith [hgap k hk]
  have hmin : sInf (Set.range (isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)).eigenvalues) = lam := by
    rw [range_eigs_smul hα0 (Nat.succ_pos q) X]
    refine le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨k₁, rfl⟩) ?_
    refine le_csInf ⟨_, ⟨k₁, rfl⟩⟩ ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = k₁
    · rw [hk]
    · exact (hgt k hk).le
  rw [hmin] at heig
  obtain ⟨hE1, hE2⟩ := event_eq X k₁ he heig rfl (fun k hk => (hgt k hk).ne') s ε' ε (1 - h0)
  rw [hE1, hE2]
  set d := fun j => dW α X (k₁.succAbove j)
  have hd : ∀ j, lam < d j := fun j => hgt _ (Fin.succAbove_ne k₁ j)
  set rm := s - ε'
  set rp := s + ε'
  set ρ := rp - lam
  set ρ' := rm - lam
  have hρ'lo : ρ0 / 2 ≤ ρ' := by simp only [ρ', rm, ρ0]; linarith
  have hρ'hi : ρ' ≤ 2 * ρ0 := by simp only [ρ', rm, ρ0]; linarith
  have hρhi : ρ ≤ 2 * ρ0 := by simp only [ρ, rp, ρ0]; linarith
  have hρpos : 0 < ρ := by simp only [ρ, rp, ρ0] at *; linarith
  have hρ'pos : 0 < ρ' := by linarith
  have hlam_rm : lam < rm := by linarith
  have hrm0 : 0 < rm := by simp only [rm]; linarith
  have hr : rm < rp := by simp only [rm, rp]; linarith
  set g := P⁻¹ * ∑ k ∈ Finset.univ.filter (· ≠ k₁), 1 / (dW α X k - lam)
  have hsumd : ∑ j, 1 / (d j - lam) = P * g := by
    simp only [g]; rw [sum_filter_ne]; field_simp; rfl
  have hM : ∑ j, (kap d lam rp j)⁻¹ = ρ * (P * g) := by
    rw [← hsumd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kap, inv_div]
    ring
  have hMq : (∑ j, (kap d lam rp j)⁻¹) / q = ρ * (P / q) * g := by
    rw [hM]; field_simp
  have hh : |(∑ j, (kap d lam rp j)⁻¹) / q - h0| ≤ η := by
    rw [hMq]
    refine (hτ ρ (P / q) g ?_ ?_ ?_).le
    · have e : ρ - (s - w) = ε' - (lam - w) := by simp only [ρ, rp]; ring
      rw [e]
      have : |ε' - (lam - w)| ≤ ε' + τ1 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · have e : P / q - 1 = 1 / ((q + 1 : ℕ) - 1 : ℝ) := by
        rw [hPq]; push_cast; rw [add_sub_cancel_right]; field_simp; ring
      rw [e, abs_of_pos (by push_cast; simp only [add_sub_cancel_right]; positivity)]
      exact hpτ
    · linarith
  have hr1 : ρ / ρ' - 1 = 2 * ε' / ρ' := by
    field_simp; simp only [ρ, ρ', rp, rm]; ring
  have hrr : |ρ / ρ' - 1| ≤ η := by
    rw [hr1, abs_of_pos (by positivity), div_le_iff₀ hρ'pos]
    nlinarith
  have hrr_lo : ε' / ρ0 ≤ ρ / ρ' - 1 := by
    rw [hr1, div_le_div_iff₀ (by positivity) hρ'pos]; nlinarith
  have good := good_props (n := q) hlam_rm hr hd (by exact_mod_cast hq0) hη hη0 le_rfl hη12
    (by linarith) hh hrr
  set kmin := Cc * log P / P / (2 * ρ0)
  have hk : 0 < kmin := by positivity
  have hkm : ∀ j, kmin ≤ kap d lam rp j := fun j => by
    have h1 : Cc * log P / P ≤ d j - lam := by
      have := hgap _ (Fin.succAbove_ne k₁ j)
      simp only [d]; linarith
    simp only [kap, kmin]
    calc Cc * log P / P / (2 * ρ0) ≤ Cc * log P / P / ρ :=
          div_le_div_of_nonneg_left hgP.le hρpos hρhi
      _ ≤ (d j - lam) / ρ := div_le_div_of_nonneg_right h1 hρpos.le
  have hK : 1 ≤ K := by simp only [K]; linarith
  have hMK : ∑ j, (kap d lam rp j)⁻¹ ≤ K * q := by
    have := (abs_le.1 hh).2
    have h2 : (∑ j, (kap d lam rp j)⁻¹) / q ≤ K := by simp only [K]; linarith
    rwa [div_le_iff₀ hq0] at h2
  have hP' : 4 ≤ (q : ℝ) + 1 := by linarith
  have hdev : ∀ z ∈ goodSet (kap d lam rp) η, ∀ ζ : ℝ, Aq d lam rp z ≤ ζ ^ 2 → ζ ^ 2 ≤ Aq' d lam rm z →
      |ζ ^ 2 / (ζ ^ 2 + ∑ j, z j ^ 2) - (1 - h0)| ≤ ε := fun z hz ζ h1 h2 =>
    le_trans ((good z hz).1 ζ h1 h2) hε1ε
  have hlow : ∀ z ∈ goodSet (kap d lam rp) η, 1 ≤ Aq d lam rp z ∧ Aq d lam rp z + 3 ≤ Aq' d lam rm z := by
    intro z hz
    obtain ⟨-, h1, h2⟩ := good z hz
    have hq4 : 4 ≤ q * (1 - h0) := by
      have : 4 / (1 - h0) ≤ q := by
        have := hph; push_cast at this; linarith
      rwa [div_le_iff₀ (by linarith)] at this
    have hq6 : 6 ≤ q * (ε' / ρ0) := by
      have : 6 * ρ0 / ε' ≤ q := by
        have := hpε; push_cast at this; linarith
      rw [div_le_iff₀ hε'0] at this
      rw [mul_div_assoc', le_div_iff₀ hρ0]; linarith
    constructor
    · nlinarith
    · have : ε' / ρ0 * (q / 2) ≤ (ρ / ρ' - 1) * (q / 2) := mul_le_mul_of_nonneg_right hrr_lo (by positivity)
      nlinarith
  have hdb := det_bound (i0 := k₁) (m := 1 - h0) (ε := ε) hrm0 hlam_rm hr.le hd hk hkm hK hMK hη0
    (by linarith) hP' hdev hlow
  -- bounds on the weights
  have hBad : 2 * exp (-(η ^ 2 * q / 16)) + 2 * exp (-(kmin * η ^ 2 * q / (16 * K))) ≤ Bd η P := by
    simp only [Bd]
    have e1 : -(η ^ 2 * q / 16) = -(η ^ 2 * (P - 1) / 16) := by rw [hPq]; ring
    rw [e1]
    have : -(kmin * η ^ 2 * q / (16 * K)) ≤ -(3 * log P) := by
      have e2 : kmin * η ^ 2 * q / (16 * K) = 6 * log P * (q / P) := by
        simp only [kmin, Cc]; field_simp; ring
      rw [e2, neg_le_neg_iff]
      have : (1 : ℝ) / 2 ≤ q / P := by rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    linarith [exp_le_exp.2 this]
  have hT : exp 2 * (2 * exp (-(η ^ 2 * q / 16)) + 2 * exp (-(kmin * η ^ 2 * q / (16 * K)))) +
      exp (-(((q : ℝ) + 1) / 2) + (q : ℝ) / 2 * log 2) ≤ Tm η P := by
    simp only [Tm]
    have : -(((q : ℝ) + 1) / 2) + (q : ℝ) / 2 * log 2 ≤ -((1 - log 2) / 2 * P) := by
      rw [hPq]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith
    have := exp_le_exp.2 this
    have := mul_le_mul_of_nonneg_left hBad (exp_pos 2).le
    linarith
  -- conclude
  set PWD := (gaussPi (q + 1)).real (Wset k₁ lam d rm rp ∩ Dset k₁ (1 - h0) ε)
  set PW := (gaussPi (q + 1)).real (Wset k₁ lam d rm rp)
  have hPWD : 0 ≤ PWD := measureReal_nonneg
  have hPW : 0 ≤ PW := measureReal_nonneg
  set c0 : ℝ := (√(2 * π))⁻¹ * exp (-(3 / 2))
  have hc0 : 0 < c0 := by positivity
  rw [← hPq] at hdb
  set Bad := 2 * exp (-(η ^ 2 * q / 16)) + 2 * exp (-(kmin * η ^ 2 * q / (16 * K)))
  set T := exp 2 * Bad + exp (-(P / 2) + (q : ℝ) / 2 * log 2)
  rw [← hPq] at hT
  have hPpos : 0 < P := by linarith
  have hsq : √P * √(2 * P) = √2 * P := by
    rw [Real.sqrt_mul (by norm_num) P, mul_comm √2, ← mul_assoc, Real.mul_self_sqrt hPpos.le, mul_comm]
  have hA : 0 < √(2 * P) := Real.sqrt_pos.2 (by positivity)
  have h1 : c0 * (1 - Bd η P) * PWD ≤ √2 * P * Tm η P * PW := by
    have h2 : c0 * (√(2 * P))⁻¹ * (1 - Bd η P) * PWD ≤ √P * Tm η P * PW := by
      calc c0 * (√(2 * P))⁻¹ * (1 - Bd η P) * PWD ≤ c0 * (√(2 * P))⁻¹ * (1 - Bad) * PWD := by
            gcongr
        _ ≤ √P * T * PW := hdb
        _ ≤ √P * Tm η P * PW := by gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 hA.le
    have e1 : √(2 * P) * (c0 * (√(2 * P))⁻¹ * (1 - Bd η P) * PWD) = c0 * (1 - Bd η P) * PWD := by
      field_simp
    have e2 : √(2 * P) * (√P * Tm η P * PW) = √2 * P * Tm η P * PW := by
      rw [← hsq]; ring
    rw [e1, e2] at h3
    exact h3
  have h4 : c0 * (1 - Bd η P) * PWD ≤ c0 * (1 - Bd η P) * (ε * PW) := by
    calc c0 * (1 - Bd η P) * PWD ≤ √2 * P * Tm η P * PW := h1
      _ ≤ ε * c0 * (1 - Bd η P) * PW := mul_le_mul_of_nonneg_right hasym.2 hPW
      _ = c0 * (1 - Bd η P) * (ε * PW) := by ring
  have hpos : 0 < c0 * (1 - Bd η P) := mul_pos hc0 (by linarith [hasym.1])
  exact le_of_mul_le_mul_left h4 hpos

end PerX


/-! ### The edge inputs and `prop:rootcond`(b) -/

section Main

open Matrix FiniteRank

/-- **Edge gap** (cited input; a consequence of edge rigidity and the Tracy–Widom scale `p^{−2/3}` of the bottom
eigenvalues): for every `C`, with probability `→ 1` the bottom eigenvalue of `W'` is simple and lies at least
`C log p / p` below all the others. -/
def EdgeGap (α : ℝ) (n p : ℕ → ℕ) : Prop :=
  ∀ C > 0, ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
    {X | ¬ ∃ k₁, ∀ k, k ≠ k₁ → dW α X k₁ + C * log (p j) / p j ≤ dW α X k}

/-- **Edge Stieltjes convergence** (cited input; a consequence of edge rigidity): the Stieltjes sum at the
bottom eigenvalue `λ₁`, `p⁻¹ Σ_{k ≠ k₁} 1/(d_k − λ₁)`, converges in probability to `𝖦(w'₋)`. -/
def EdgeStieltjes (α : ℝ) (n p : ℕ → ℕ) : Prop :=
  ∀ τ > 0, ProbTo0 (fun j => Xlaw (n j) (p j)) fun j =>
    {X | ∃ k₁, (∀ k, dW α X k₁ ≤ dW α X k) ∧
      τ < |(p j : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter (· ≠ k₁), 1 / (dW α X k - dW α X k₁) - mpG α (wm α)|}

set_option maxHeartbeats 4000000 in
/-- **`prop:rootcond`(b)**, conditional on the edge inputs `EdgeGap` and `EdgeStieltjes`. Below the window,
conditionally on the Rayleigh quotient `uᵀW'u` being near `s_q`, the squared overlap of `u` with the bottom
eigenvector `e₁` concentrates at `m = 1 − c(s_q)`. -/
theorem prop_rootcond_b {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) (hgap : EdgeGap α n p) (hstj : EdgeStieltjes α n p) :
    let m := 1 - cs α (sq α γ)
    ∀ ε > 0, ∃ ε' > 0, ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      ∀ e₁ : Mat (p j) 1, sqn e₁ = 1 → Wprime α X * e₁ =
          (sInf (Set.range (isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)).eigenvalues)) • e₁ →
        (unitUnif (p j)).real {u | |quadF (Wprime α X) u - sq α γ| ≤ ε' ∧ ε < |frob u e₁ ^ 2 - m|} ≤
          ε * (unitUnif (p j)).real {u | |quadF (Wprime α X) u - sq α γ| ≤ ε'}} := by
  intro m ε hε
  have hα0 : 0 < α := by linarith
  obtain ⟨hws, hG0, hmeq, hh0pos, hh0lt⟩ := mval hα hγ hbelow
  set s := sq α γ
  set w := wm α
  set G0 := mpG α w
  set h0 := (s - w) * G0
  have hm : m = 1 - h0 := hmeq
  rw [hm]
  have hρ0 : 0 < s - w := sub_pos.2 hws
  have hw : 0 < w := wm_pos hα
  set ε1 := min ε ((1 - h0) / 2)
  have hε1 : 0 < ε1 := lt_min hε (by linarith)
  obtain ⟨η, hη0, hη12, hη⟩ := pure_dev (h0 := h0) hε1
  -- continuity of `(x, y, z) ↦ xyz`
  have hcont : ContinuousAt (fun v : ℝ × ℝ × ℝ => v.1 * v.2.1 * v.2.2) (s - w, 1, G0) := by fun_prop
  obtain ⟨τ, hτ0, hτv⟩ := Metric.continuousAt_iff.1 hcont η hη0
  have hτ : ∀ x y z : ℝ, |x - (s - w)| < τ → |y - 1| < τ → |z - G0| < τ → |x * y * z - h0| < η := by
    intro x y z hx hy hz
    have := @hτv (x, y, z) (by
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq]
      exact max_lt hx (max_lt hy hz))
    simpa [Real.dist_eq, h0] using this
  set ε' := min (min (τ / 3) ((s - w) / 4)) (η * (s - w) / 4)
  have hε'0 : 0 < ε' := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε'τ : ε' ≤ τ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'ρ : ε' ≤ (s - w) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'η : ε' ≤ η * (s - w) / 4 := min_le_right _ _
  set τ1 := min (min (τ / 3) ((s - w) / 4)) (w / 2)
  have hτ10 : 0 < τ1 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ1τ : τ1 ≤ τ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hτ1ρ : τ1 ≤ (s - w) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτ1w : τ1 ≤ w := le_trans (min_le_right _ _) (by linarith)
  refine ⟨ε', hε'0, ?_⟩
  set Cc := 192 * (s - w) * (h0 + 1) / η ^ 2
  have hCc : 0 < Cc := by positivity
  -- the bad events
  set B1 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ |
    ¬ ∃ k₁, ∀ k, k ≠ k₁ → dW α X k₁ + Cc * log (p j) / p j ≤ dW α X k}
  set B2 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | cntX X (α * (w - τ1)) ≠ 0}
  set B3 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | ¬ ∃ k, |dW α X k - w| ≤ τ1}
  set B4 := fun j => {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | ∃ k₁, (∀ k, dW α X k₁ ≤ dW α X k) ∧
      τ / 2 < |(p j : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter (· ≠ k₁), 1 / (dW α X k - dW α X k₁) - G0|}
  have hB1 : ProbTo0 (fun j => Xlaw (n j) (p j)) B1 := hgap Cc hCc
  have hB2 : ProbTo0 (fun j => Xlaw (n j) (p j)) B2 := edge_low hα hs hτ10
  have hwl : w ≤ wp α := (lt_trans (wm_lt_one hα) (one_lt_wp hα)).le
  have hB3 : ProbTo0 (fun j => Xlaw (n j) (p j)) B3 := exists_eig_near hα hs ⟨le_rfl, hwl⟩ hτ10 hτ1w
  have hB4 : ProbTo0 (fun j => Xlaw (n j) (p j)) B4 := hstj (τ / 2) (by positivity)
  have hB := probTo0_union (probTo0_union (probTo0_union hB1 hB2) hB3) hB4
  -- the dimension conditions
  set c0 : ℝ := (√(2 * π))⁻¹ * exp (-(3 / 2))
  have hc0 : 0 < c0 := by positivity
  have hev : ∀ᶠ P : ℝ in atTop, 4 ≤ P ∧ 1 / (P - 1) < τ ∧ 4 / (1 - h0) ≤ P - 1 ∧ 6 * (s - w) / ε' ≤ P - 1 ∧
      (Bd η P < 1 ∧ √2 * P * Tm η P ≤ ε * c0 * (1 - Bd η P)) := by
    filter_upwards [eventually_ge_atTop 4, eventually_gt_atTop (1 + 1 / τ),
      eventually_ge_atTop (1 + 4 / (1 - h0)), eventually_ge_atTop (1 + 6 * (s - w) / ε'),
      asym_real hη0 hε hc0] with P h1 h2 h3 h4 h5
    refine ⟨h1, ?_, by linarith, by linarith, h5⟩
    have hP1 : 0 < P - 1 := by
      have : 0 < 1 / τ := by positivity
      linarith
    rw [div_lt_iff₀ hP1]
    have : 1 / τ < P - 1 := by linarith
    rw [div_lt_iff₀ hτ0] at this
    linarith
  have hpt : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  refine probTo1_of_compl (B := fun j => ((B1 j ∪ B2 j) ∪ B3 j) ∪ B4 j) ?_ hB
  filter_upwards [hpt.eventually hev] with j hj
  obtain ⟨hp4, hpτ, hph, hpε, hasym⟩ := hj
  intro X hX
  by_contra hXB
  apply hX
  obtain ⟨k₁, hgk⟩ : ∃ k₁, ∀ k, k ≠ k₁ → dW α X k₁ + Cc * log (p j) / p j ≤ dW α X k := by
    by_contra h; exact hXB (Or.inl (Or.inl (Or.inl h)))
  have hcnt : cntX X (α * (w - τ1)) = 0 := by
    by_contra h; exact hXB (Or.inl (Or.inl (Or.inr h)))
  obtain ⟨k2, hk2⟩ : ∃ k, |dW α X k - w| ≤ τ1 := by
    by_contra h; exact hXB (Or.inl (Or.inr h))
  have hst : ∀ k₁', (∀ k, dW α X k₁' ≤ dW α X k) →
      |(p j : ℝ)⁻¹ * ∑ k ∈ Finset.univ.filter (· ≠ k₁'), 1 / (dW α X k - dW α X k₁') - G0| ≤ τ / 2 := by
    intro k₁' hk
    by_contra h; push Not at h; exact hXB (Or.inr ⟨k₁', hk, h⟩)
  have hlo : w - τ1 ≤ dW α X k₁ := by
    rw [cntX_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcnt
    have := hcnt (Finset.mem_univ k₁)
    push Not at this
    have h := le_of_lt this
    simp only [dW]
    rw [le_div_iff₀ hα0]; linarith
  have hgP : 0 ≤ Cc * log (p j) / p j := by
    have : (0 : ℝ) ≤ log (p j) := Real.log_nonneg (by linarith)
    positivity
  have hmin : ∀ k, dW α X k₁ ≤ dW α X k := fun k => by
    by_cases hk : k = k₁
    · rw [hk]
    · linarith [hgk k hk]
  have hhi : dW α X k₁ ≤ w + τ1 := le_trans (hmin k2) (by linarith [(abs_le.1 hk2).2])
  have hg := hst k₁ hmin
  exact per_X hα0 X hρ0 hh0pos hh0lt hε1 (min_le_left _ _) (min_le_right _ _) hη0 hη12 hη hτ0 hτ hε'0 hε'τ hε'ρ
    hε'η hτ10 hτ1τ hτ1ρ hw hp4 hpτ hph hpε hasym hgk hlo hhi hg

end Main


end GaussianComparison.Limit
