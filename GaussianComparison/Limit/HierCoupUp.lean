import GaussianComparison.Limit.HierCoupLow
import GaussianComparison.Limit.HierLaplace

/-!
# The coupled code: upper bound for the leaf integral

A codeword `(R, b)` is put in a cell of a grid for the four cosines. The first moment of the leaf integral over the codes
whose root cosines are all nearly admissible is bounded cell by cell (`coup_first_moment`), and `coup_upper` follows by
Markov's inequality.

**Status**: proved, no `sorry`.
-/

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

variable {n p : ℕ}

/-- A grid point below `|y|/√p`. -/
lemma grid_pt (hp : 0 < p) {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : |y| ≤ √p) :
    ∃ j : Fin (N + 1), √p * ((j : ℝ) / N) ≤ |y| ∧ |y| ≤ √p * ((j : ℝ) / N + 1 / N) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : |y| / √p * N ≤ N := by
    have : |y| / √p ≤ 1 := (div_le_one hsp).2 hy
    nlinarith
  refine ⟨⟨⌊|y| / √p * N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le h1)⟩, ?_, ?_⟩
  · have h2 := Nat.floor_le (by positivity : 0 ≤ |y| / √p * N)
    simp only
    calc √p * ((⌊|y| / √p * N⌋₊ : ℝ) / N) ≤ √p * (|y| / √p) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hNr).2 h2) hsp.le
      _ = |y| := by field_simp
  · have h2 := (Nat.lt_floor_add_one (|y| / √p * N)).le
    simp only
    rw [← add_div]
    calc |y| = √p * (|y| / √p) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hNr).2 h2) hsp.le

/-- The leaf direction. -/
def ed (hp : 0 < p) (z : Fin p → ℝ) : Fin p → ℝ := fun k => (if k = ⟨0, hp⟩ then 0 else z k) / √(pn2 hp z)

lemma ed_sq (hp : 0 < p) {z : Fin p → ℝ} (hz : 0 < pn2 hp z) : ∑ k, ed hp z k ^ 2 = 1 := by
  simp only [ed, div_pow]; rw [← Finset.sum_div, ← pn2_eq, Real.sq_sqrt hz.le, div_self hz.ne']

lemma ed_e0 (hp : 0 < p) (z : Fin p → ℝ) : ∑ k, e0 hp k * ed hp z k = 0 := by simp [e0, Pi.single_apply, ed]

lemma pz_ed (hp : 0 < p) {z : Fin p → ℝ} (hz : 0 < pn2 hp z) (R : Mat p 1) : pz hp z R = √(pn2 hp z) * ip (ed hp z) R := by
  have hq0 : 0 < √(pn2 hp z) := Real.sqrt_pos.2 hz
  rw [pz_eq]; simp only [ip, ed]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

lemma ip_cs {d : Fin p → ℝ} (hd : ∑ k, d k ^ 2 = 1) {R : Mat p 1} (hR : sqn R = p) : |ip d R| ≤ √p := by
  refine Real.abs_le_sqrt ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d fun k => R k 0
  rw [hd, ← sqn_eq, hR, one_mul] at this; exact this

/-- The cell of `b`. -/
lemma cell_ptY (hn : 0 < n) {N : ℕ} (hN : 0 < N) {B0 β : ℝ} (hB : B0 ≤ 1) (hβ : 0 ≤ β) {y : Fin n → ℝ} (hy : 0 < pn2 hn y)
    {b : Mat n 1} (hb : sqn b = n) :
    ∃ j l : Fin (N + 1), √n * ((j : ℝ) / N) ≤ |b ⟨0, hn⟩ 0| ∧ √n * ((l : ℝ) / N) ≤ |ip (ed hn y) b| ∧
      n * phB β ((j : ℝ) / N + 1 / N) ((l : ℝ) / N + 1 / N) |√B0 + √(1 - B0) * (stR hn y).1| (√(1 - B0) * (stR hn y).2) ≤
        tY hn B0 β 1 y b := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hσ : √(1 - B0) ^ 2 = 1 - B0 := sq_sqrt (by linarith)
  have hσ0 : 0 ≤ √(1 - B0) := sqrt_nonneg _
  obtain ⟨j, hj1, hj2⟩ := grid_pt hn hN (abs_R0_le hn hb)
  obtain ⟨l, hl1, hl2⟩ := grid_pt hn hN (ip_cs (ed_sq hn hy) hb)
  refine ⟨j, l, hj1, hl1, ?_⟩
  set d := (j : ℝ) / N + 1 / N
  set e := (l : ℝ) / N + 1 / N
  set q := √(pn2 hn y) with hq
  have hq0 : 0 ≤ q := sqrt_nonneg _
  have hq2 : q ^ 2 = pn2 hn y := sq_sqrt hy.le
  set c := √B0 + √(1 - B0) * (stR hn y).1 with hc
  have hc' : √B0 * 1 * √n + √(1 - B0) * y ⟨0, hn⟩ = √n * c := by
    rw [hc, stR]; field_simp
  have hr : √(1 - B0) * (stR hn y).2 = √(1 - B0) * q / √n := by rw [stR, hq]; ring
  rw [tY, tY_sq hn hB y hb, hc', pz_ed hn hy b, ← hq, ← hq2, hr, phB]
  have h10 : ∀ Q : ℝ, (n : ℝ) * √Q = √n * √(n * Q) := fun Q => by
    rw [Real.sqrt_mul hn0.le, ← mul_assoc, ← pow_two, hsn2]
  rw [h10]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hsn.le
  have k1 : √n * c * b ⟨0, hn⟩ 0 ≤ n * (d * |c|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hsn]
    calc √n * |c| * |b ⟨0, hn⟩ 0| ≤ √n * |c| * (√n * d) := mul_le_mul_of_nonneg_left hj2 (by positivity)
      _ = _ := by linear_combination (d * |c|) * hsn2
  have k2 : √(1 - B0) * (q * ip (ed hn y) b) ≤ n * (e * (√(1 - B0) * q / √n)) := by
    calc √(1 - B0) * (q * ip (ed hn y) b) ≤ √(1 - B0) * (q * (√n * e)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl2) hq0) hσ0
      _ = √n ^ 2 * (e * (√(1 - B0) * q / √n)) := by field_simp
      _ = _ := by rw [hsn2]
  have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) (by positivity : 0 ≤ 2 * β)
  have k4 : n * (|c| ^ 2 + (√(1 - B0) * q / √n) ^ 2 + β ^ 2 - 2 * β * (d * |c| + e * (√(1 - B0) * q / √n))) =
      (√n * c) ^ 2 + (1 - B0) * q ^ 2 + β ^ 2 * n - 2 * β * (n * (d * |c|) + n * (e * (√(1 - B0) * q / √n))) := by
    rw [sq_abs, div_pow, mul_pow, mul_pow, hsn2, hσ]; field_simp
  rw [k4]
  linarith

lemma pcode_union {M : ℕ} {S : Set (Mat p 1 × Mat n 1)} (hS : MeasurableSet S) :
    (pcode n p M).real {c | ∃ i, c i ∈ S} ≤ min 1 (M * ((shellUnif p).prod (shellUnif n)).real S) := by
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_shellUnif n
  have := isProb_pcode n p M
  refine le_min measureReal_le_one ?_
  have e : {x : Fin M → Mat p 1 × Mat n 1 | ∃ i, x i ∈ S} = ⋃ i ∈ (Finset.univ : Finset (Fin M)),
      (fun x => x i) ⁻¹' S := by ext x; simp
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ i : Fin M, (pcode n p M).real ((fun x => x i) ⁻¹' S) = ((shellUnif p).prod (shellUnif n)).real S :=
    fun i => by
      have := (measurePreserving_eval (fun _ : Fin M => (shellUnif p).prod (shellUnif n)) i).measure_preimage hS.nullMeasurableSet
      rw [measureReal_def, measureReal_def, pcode]; exact congrArg _ this
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The grid index: `((j, l), (i, m))` for the cosines of `R` and of `b`. -/
abbrev GQ (N : ℕ) := (Fin (N + 1) × Fin (N + 1)) × (Fin (N + 1) × Fin (N + 1))

/-- The root cell. -/
def Rcell (hn : 0 < n) (hp : 0 < p) (N : ℕ) (q : GQ N) : Set (Mat p 1 × Mat n 1) :=
  {u | √p * ((q.1.1 : ℝ) / N) ≤ |u.1 ⟨0, hp⟩ 0| ∧ √n * ((q.2.1 : ℝ) / N) ≤ |u.2 ⟨0, hn⟩ 0|}

lemma measurableSet_Rcell (hn : 0 < n) (hp : 0 < p) (N : ℕ) (q : GQ N) : MeasurableSet (Rcell hn hp N q) :=
  (measurableSet_le measurable_const ((measurable_mat_entry _ 0).comp measurable_fst).abs).inter
    (measurableSet_le measurable_const ((measurable_mat_entry _ 0).comp measurable_snd).abs)

/-- The bound of the exponential in a cell. -/
def PhiP (hp : 0 < p) (k a τ v w : ℝ) (z : Fin p → ℝ) : ℝ :=
  exp (p * (k * (a * v))) * exp (k * τ * √p * v * |z ⟨0, hp⟩| + k * τ * w * (√p * √(pn2 hp z)))

def PhiN (hn : 0 < n) (κ β B0 d e : ℝ) (y : Fin n → ℝ) : ℝ :=
  exp (-(n * (κ * phB β d e |√B0 + √(1 - B0) * (stR hn y).1| (√(1 - B0) * (stR hn y).2))))

lemma measurable_PhiN (hn : 0 < n) (κ β B0 d e : ℝ) : Measurable (PhiN hn κ β B0 d e) := by
  have h := measurable_stR hn
  unfold PhiN phB; fun_prop

lemma measurable_PhiP (hp : 0 < p) (k a τ v w : ℝ) : Measurable (PhiP hp k a τ v w) := by
  unfold PhiP pn2; fun_prop

set_option maxHeartbeats 800000 in
/-- The first moment over the good codes, cell by cell. -/
lemma coup_first_moment {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) (hn2 : 2 ≤ n) (hp2 : 2 ≤ p)
    {k κ a τ B0 β : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hτ : 0 < τ) (hB : B0 ≤ 1) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 0 < N) (S : Finset (GQ N)) (B W1 W2 : GQ N → ℝ) (hB0 : ∀ q, 0 ≤ B q) (hW10 : ∀ q, 0 ≤ W1 q)
    (hBq : ∀ q ∈ S, ∀ z y, 0 < pn2 hp z → 0 < pn2 hn y → (pcode n p M).real {c | ∃ i, c i ∈
      Acell hp ((q.1.1 : ℝ) / N) ((q.1.2 : ℝ) / N) z ×ˢ Acell hn ((q.2.1 : ℝ) / N) ((q.2.2 : ℝ) / N) y} ≤ B q)
    (hW1 : ∀ q ∈ S, Integrable (PhiP hp k a τ ((q.1.1 : ℝ) / N + 1 / N) ((q.1.2 : ℝ) / N + 1 / N)) (gaussPi p) ∧
      ∫ z, PhiP hp k a τ ((q.1.1 : ℝ) / N + 1 / N) ((q.1.2 : ℝ) / N + 1 / N) z ∂gaussPi p ≤ W1 q)
    (hW2 : ∀ q ∈ S, Integrable (PhiN hn κ β B0 ((q.2.1 : ℝ) / N + 1 / N) ((q.2.2 : ℝ) / N + 1 / N)) (gaussPi n) ∧
      ∫ y, PhiN hn κ β B0 ((q.2.1 : ℝ) / N + 1 / N) ((q.2.2 : ℝ) / N + 1 / N) y ∂gaussPi n ≤ W2 q) :
    ∫⁻ c, {c : Fin M → Mat p 1 × Mat n 1 | ∀ q ∉ S, ∀ i, c i ∉ Rcell hn hp N q}.indicator
      (fun c => ENNReal.ofReal (ZC hn hp k κ a τ B0 β 1 c)) c ∂pcode n p M ≤
      ∑ q ∈ S, ENNReal.ofReal (B q * (W1 q * W2 q)) := by
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_shellUnif n
  have := isProb_pcode n p M
  set G : Set (Fin M → Mat p 1 × Mat n 1) := {c | ∀ q ∉ S, ∀ i, c i ∉ Rcell hn hp N q} with hG
  have hGm : MeasurableSet G := by
    have : G = ⋂ q, ⋂ (_ : q ∉ S), ⋂ i, {c | c i ∉ Rcell hn hp N q} := by ext c; simp [hG]
    rw [this]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
      ((measurableSet_Rcell hn hp N q).preimage (measurable_pi_apply i)).compl
  set F : (Fin M → Mat p 1 × Mat n 1) → (Fin p → ℝ) × (Fin n → ℝ) → ENNReal := fun c x =>
    G.indicator (fun c => ENNReal.ofReal (exp (⨆ i, tC hn hp k κ a τ B0 β 1 x (c i)))) c with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Function.uncurry F = (Prod.fst ⁻¹' G).indicator
        (fun x => ENNReal.ofReal (exp (⨆ i, tC hn hp k κ a τ B0 β 1 x.2 (x.1 i)))) := by
      funext x; obtain ⟨c, z⟩ := x
      by_cases hc : c ∈ G
      · simp only [Function.uncurry, hF, Set.indicator_of_mem hc]; rw [Set.indicator_of_mem (by exact hc)]
      · simp only [Function.uncurry, hF, Set.indicator_of_notMem hc]; rw [Set.indicator_of_notMem (by exact hc)]
    rw [h1]
    exact ((measurable_supC hn hp k κ a τ B0 β 1).exp.ennreal_ofReal).indicator (measurable_fst hGm)
  have e1 : ∀ c, G.indicator (fun c => ENNReal.ofReal (ZC hn hp k κ a τ B0 β 1 c)) c =
      ∫⁻ x, F c x ∂(gaussPi p).prod (gaussPi n) := by
    intro c
    by_cases hc : c ∈ G
    · simp only [hF, Set.indicator_of_mem hc, ZC]
      exact ofReal_integral_eq_lintegral_ofReal (integrable_ZC hn hp hk hκ c) (ae_of_all _ fun z => (exp_pos _).le)
    · simp only [hF, Set.indicator_of_notMem hc, lintegral_zero]
  simp_rw [e1]
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  set Φ : GQ N → (Fin p → ℝ) × (Fin n → ℝ) → ℝ := fun q x =>
    PhiP hp k a τ ((q.1.1 : ℝ) / N + 1 / N) ((q.1.2 : ℝ) / N + 1 / N) x.1 *
      PhiN hn κ β B0 ((q.2.1 : ℝ) / N + 1 / N) ((q.2.2 : ℝ) / N + 1 / N) x.2 with hΦ
  set A : GQ N → (Fin p → ℝ) × (Fin n → ℝ) → Set (Mat p 1 × Mat n 1) := fun q x =>
    Acell hp ((q.1.1 : ℝ) / N) ((q.1.2 : ℝ) / N) x.1 ×ˢ Acell hn ((q.2.1 : ℝ) / N) ((q.2.2 : ℝ) / N) x.2 with hA
  have hAm : ∀ q x, MeasurableSet {c : Fin M → Mat p 1 × Mat n 1 | ∃ i, c i ∈ A q x} := fun q x => by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun i => measurable_pi_apply i
      ((measurableSet_Acell hp _ _ x.1).prod (measurableSet_Acell hn _ _ x.2))
  have hcs : ∀ᵐ c ∂pcode n p M, ∀ i, sqn (c i).1 = p ∧ sqn (c i).2 = n := by
    rw [ae_all_iff]
    have hshell : ∀ᵐ u ∂(shellUnif p).prod (shellUnif n), sqn u.1 = p ∧ sqn u.2 = n := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sqn_shellUnif hp),
        Measure.quasiMeasurePreserving_snd.ae (ae_sqn_shellUnif hn)] with u h1 h2 using ⟨h1, h2⟩
    exact fun i => (measurePreserving_eval (fun _ : Fin M => (shellUnif p).prod (shellUnif n)) i).quasiMeasurePreserving.ae hshell
  have hstep1 : ∀ᵐ x ∂(gaussPi p).prod (gaussPi n), ∫⁻ c, F c x ∂pcode n p M ≤
      ∑ q ∈ S, ENNReal.ofReal (B q) * ENNReal.ofReal (Φ q x) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pn2_pos hp2),
      Measure.quasiMeasurePreserving_snd.ae (ae_pn2_pos hn2)] with x hz hy
    have hpt : ∀ᵐ c ∂pcode n p M, F c x ≤ ∑ q ∈ S, {c : Fin M → Mat p 1 × Mat n 1 | ∃ i, c i ∈ A q x}.indicator
        (fun _ => ENNReal.ofReal (Φ q x)) c := by
      filter_upwards [hcs] with c hc
      by_cases hcG : c ∈ G
      · simp only [hF, Set.indicator_of_mem hcG]
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => tC hn hp k κ a τ B0 β 1 x (c i))
        obtain ⟨j, l, h1, h2, h3⟩ := cell_pt hp hN ha hτ hz (hc i).1
        obtain ⟨j', l', h1', h2', h3'⟩ := cell_ptY hn hN hB hβ hy (hc i).2
        have hjS : ((j, l), (j', l')) ∈ S := by
          by_contra hnot
          exact hcG _ hnot i ⟨h1, h1'⟩
        refine le_trans ?_ (Finset.single_le_sum (fun x _ => bot_le) hjS)
        rw [Set.indicator_of_mem (show c ∈ {c : Fin M → Mat p 1 × Mat n 1 | ∃ i, c i ∈ A ((j, l), (j', l')) x} from
          ⟨i, ⟨by rw [ip_e0]; exact h1, h2⟩, ⟨by rw [ip_e0]; exact h1', h2'⟩⟩)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hi]
        simp only [hΦ, PhiP, PhiN]
        rw [← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have g1 := mul_le_mul_of_nonneg_left h3 hk
        have g2 := mul_le_mul_of_nonneg_left h3' hκ
        unfold tC
        linarith
      · simp only [hF, Set.indicator_of_notMem hcG]; exact bot_le
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_finsetSum _ fun q _ => measurable_const.indicator (hAm q x)]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [lintegral_indicator_const (hAm q x), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top (pcode n p M) _)]
    exact ENNReal.ofReal_le_ofReal (hBq q hq x.1 x.2 hz hy)
  refine (lintegral_mono_ae hstep1).trans ?_
  have hΦm : ∀ q, Measurable (Φ q) := fun q =>
    ((measurable_PhiP hp _ _ _ _ _).comp measurable_fst).mul ((measurable_PhiN hn _ _ _ _ _).comp measurable_snd)
  rw [lintegral_finsetSum _ fun q _ => (hΦm q).ennreal_ofReal.const_mul _]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [lintegral_const_mul _ (hΦm q).ennreal_ofReal]
  have hΦi : Integrable (Φ q) ((gaussPi p).prod (gaussPi n)) := (hW1 q hq).1.mul_prod (hW2 q hq).1
  rw [← ofReal_integral_eq_lintegral_ofReal hΦi (ae_of_all _ fun x => by simp only [hΦ, PhiP, PhiN]; positivity),
    ← ENNReal.ofReal_mul (hB0 q)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hB0 q))
  have h1 : ∫ x, Φ q x ∂(gaussPi p).prod (gaussPi n) = _ := integral_prod_mul _ _
  rw [h1]
  exact mul_le_mul (hW1 q hq).2 (hW2 q hq).2 (integral_nonneg fun y => (exp_pos _).le) (hW10 q)

lemma y_cell' {κ β B0 d e : ℝ} (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) (hd : d ≤ 2) (he : e ≤ 2)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m, Integrable (PhiN hm κ β B0 d e) (gaussPi m) ∧
      ∫ y, PhiN hm κ β B0 d e y ∂gaussPi m ≤ exp (-(m * (Iy κ β B0 d e - ε))) := y_cell hκ hB0 hB hβ hd he hε

set_option maxHeartbeats 1600000 in
/-- The exponent of a cell, at the limit parameters. -/
lemma cset_cell {α γ a τ κ β B0 ε : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB : B0 < 1)
    (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ v w d e : ℝ, 0 ≤ v → 0 ≤ w → 0 ≤ d → 0 ≤ e → v ^ 2 + w ^ 2 < 1 → d ^ 2 + e ^ 2 < 1 →
      Cf v + α * Cf d ≤ γ + γ * (1 / N) →
      Gv a τ (κ * √α) (v + 1 / N) (w + 1 / N) - α * Iy κ β B0 (d + 1 / N) (e + 1 / N) -
        max (C2 v w + α * C2 d e - γ) 0 ≤ Fc α γ a τ κ β B0 + ε := by
  have huc := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2)).uniformContinuousOn_of_continuous
    (f := fun x : ℝ × ℝ => Gv a τ (κ * √α) x.1 x.2)
    (((continuous_Gv a τ).comp (continuous_const.prodMk continuous_id)).continuousOn)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  have l1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have l2 : Tendsto (fun N : ℕ => 2 * (1 / (N : ℝ))) atTop (𝓝 0) := by simpa using l1.const_mul 2
  have l3 : Tendsto (fun N : ℕ => √(2 * (1 / (N : ℝ)))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp l2
    rw [Real.sqrt_zero] at h; exact h
  have l4 : Tendsto (fun N : ℕ => 4 * √(2 * (1 / (N : ℝ)))) atTop (𝓝 0) := by simpa using l3.const_mul 4
  have l5 : Tendsto (fun N : ℕ => α * (√(2 * (1 / (N : ℝ))) * (45 * κ * (1 + β)))) atTop (𝓝 0) := by
    simpa using (l3.mul_const (45 * κ * (1 + β))).const_mul α
  obtain ⟨N, hN, k1, k2, k3, k4⟩ := ((eventually_gt_atTop 0).and ((l2.eventually_lt_const hδ).and
    ((l4.eventually_lt_const one_pos).and ((l5.eventually_lt_const (half_pos hε)).and
      (l1.eventually_lt_const one_pos))))).exists
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨N, hN, fun v w d e hv hw hd he hvw hde hC => ?_⟩
  set h := 1 / (N : ℝ) with hh
  have hh0 : 0 < h := by positivity
  set s := h / (1 + h) with hs
  have hs0 : 0 < s := by positivity
  have hsh : s ≤ h := div_le_self hh0.le (by linarith)
  have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  have hv1 : v < 1 := by nlinarith
  have hw1 : w < 1 := by nlinarith
  have hd1 : d < 1 := by nlinarith
  have he1 : e < 1 := by nlinarith
  have hv' : (1 - s) * v ≤ v := by nlinarith
  have hd' : (1 - s) * d ≤ d := by nlinarith
  have hv0' : 0 ≤ (1 - s) * v := mul_nonneg (by linarith) hv
  have hd0' : 0 ≤ (1 - s) * d := mul_nonneg (by linarith) hd
  have q1 := pow_le_pow_left₀ hv0' hv' 2
  have q2 := pow_le_pow_left₀ hd0' hd' 2
  have hC' : Cf ((1 - s) * v) + α * Cf ((1 - s) * d) ≤ γ := by
    have c1 := Cf_shrink (x := v) (by nlinarith) hs0.le hs1.le
    have c2 := mul_le_mul_of_nonneg_left (Cf_shrink (x := d) (by nlinarith) hs0.le hs1.le) hα.le
    have c3 := mul_le_mul_of_nonneg_left hC (by linarith : 0 ≤ 1 - s)
    have c4 : (1 - s) * (γ + γ * h) = γ := by rw [hs]; field_simp; ring
    nlinarith
  have hmem : Gv a τ (κ * √α) ((1 - s) * v) w - α * Iy κ β B0 ((1 - s) * d) e -
      max (C2 ((1 - s) * v) w + α * C2 ((1 - s) * d) e - γ) 0 ≤ Fc α γ a τ κ β B0 :=
    le_csSup (cset_bdd hα hκ hB) ⟨(1 - s) * v, w, (1 - s) * d, e, hv0', hw, by linarith, hd0', he, by linarith, hC', rfl⟩
  have m1 : C2 ((1 - s) * v) w ≤ C2 v w := by
    have := Real.log_le_log (by linarith : 0 < 1 - v ^ 2 - w ^ 2) (by linarith : 1 - v ^ 2 - w ^ 2 ≤ 1 - ((1 - s) * v) ^ 2 - w ^ 2)
    simp only [C2]; linarith
  have m2 : C2 ((1 - s) * d) e ≤ C2 d e := by
    have := Real.log_le_log (by linarith : 0 < 1 - d ^ 2 - e ^ 2) (by linarith : 1 - d ^ 2 - e ^ 2 ≤ 1 - ((1 - s) * d) ^ 2 - e ^ 2)
    simp only [C2]; linarith
  have m3 : max (C2 ((1 - s) * v) w + α * C2 ((1 - s) * d) e - γ) 0 ≤ max (C2 v w + α * C2 d e - γ) 0 :=
    max_le_max (by have := mul_le_mul_of_nonneg_left m2 hα.le; linarith) le_rfl
  have g1 := hu (v + h, w + h) ⟨⟨by positivity, by simp only; linarith⟩, ⟨by positivity, by simp only; linarith⟩⟩ ((1 - s) * v, w)
    ⟨⟨hv0', by simp only; linarith⟩, ⟨hw, by simp only; linarith⟩⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt ?_ ?_
      · simp only; rw [abs_of_nonneg (by linarith)]
        nlinarith
      · simp only; rw [add_sub_cancel_left, abs_of_pos hh0]; linarith)
  rw [Real.dist_eq] at g1
  have g2 := (abs_lt.1 g1).2
  have g3 := Iy_pert (κ := κ) (β := β) (B0 := B0) (d := d + h) (e := e + h) (d' := (1 - s) * d) (e' := e) (η := 2 * h) hκ hB0 hB hβ
    hd0' he (by linarith) (by linarith) (by nlinarith) (by linarith) (by positivity) k2.le
  have g4 := mul_le_mul_of_nonneg_left g3 hα.le
  simp only at g2
  linarith

lemma cap_prod {η : ℝ} {v w d e : ℝ} {N P : ℕ} {S1 : Set (Mat P 1)} {S2 : Set (Mat N 1)}
    (h1 : (shellUnif P).real S1 ≤ if v ^ 2 + w ^ 2 < 1 then 4 * exp (-(P * (C2 v w - η))) else 0)
    (h2 : (shellUnif N).real S2 ≤ if d ^ 2 + e ^ 2 < 1 then 4 * exp (-(N * (C2 d e - η))) else 0) {γ : ℝ} (hγ : 0 ≤ γ)
    (hP : 0 < P) :
    (Mcode γ P : ℝ) * ((shellUnif P).prod (shellUnif N)).real (S1 ×ˢ S2) ≤
      if v ^ 2 + w ^ 2 < 1 ∧ d ^ 2 + e ^ 2 < 1 then
        32 * exp (P * (γ - (C2 v w - η) - (N : ℝ) / P * (C2 d e - η))) else 0 := by
  have := isProbabilityMeasure_shellUnif P
  have := isProbabilityMeasure_shellUnif N
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  rw [measureReal_prod_prod]
  have hM := Mcode_le γ hγ P
  by_cases c1 : v ^ 2 + w ^ 2 < 1
  · by_cases c2 : d ^ 2 + e ^ 2 < 1
    · rw [if_pos c1] at h1; rw [if_pos c2] at h2; rw [if_pos ⟨c1, c2⟩]
      calc _ ≤ 2 * exp (γ * P) * (4 * exp (-(P * (C2 v w - η))) * (4 * exp (-(N * (C2 d e - η))))) := by
            gcongr
        _ = 32 * (exp (γ * P) * (exp (-(P * (C2 v w - η))) * exp (-(N * (C2 d e - η))))) := by ring
        _ = _ := by rw [← exp_add, ← exp_add]; congr 2; field_simp; ring
    · rw [if_neg c2] at h2; rw [if_neg fun h => c2 h.2]
      rw [le_antisymm h2 measureReal_nonneg]; simp
  · rw [if_neg c1] at h1; rw [if_neg fun h => c1 h.1]
    rw [le_antisymm h1 measureReal_nonneg]; simp

lemma Gv_tend {a τ k0 : ℝ} (v w : ℝ) {k : ℕ → ℝ} (h : Tendsto k atTop (𝓝 k0)) :
    Tendsto (fun j => Gv a τ (k j) v w) atTop (𝓝 (Gv a τ k0 v w)) := by
  have h1 : Continuous fun x : ℝ => Gv a τ x v w := by
    have h := continuous_hK
    unfold Gv; fun_prop
  exact (h1.tendsto k0).comp h

set_option maxHeartbeats 1600000 in
/-- **Upper bound for the leaf integral.** -/
lemma coup_upper {α γ κ a τ B0 β : ℝ} {n p : ℕ → ℕ} (hs : Sizes α n p) (hα : 0 < α) (hγ : 0 < γ)
    (hκ : 0 < κ) (ha : 0 ≤ a) (hτ : 0 < τ) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hn : 0 < n j) (hp : 0 < p j),
      (pcode (n j) (p j) (Mcode γ (p j))).real
        {c | exp (p j * (Fc α γ a τ κ β B0 + ε)) < ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c} ≤ ε := by
  have hnt := sizes_n hα hs
  obtain ⟨N, hN, hcell⟩ := cset_cell (a := a) (τ := τ) hα hγ hκ hB0 hB hβ (show 0 < ε / 8 by positivity)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set h := 1 / (N : ℝ) with hh
  have hh0 : 0 < h := by positivity
  set g := γ * h with hg
  have hg0 : 0 < g := by positivity
  set F := Fc α γ a τ κ β B0 with hF
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, (1 + α) * η < ε / 8 ∧ (1 + α) * η < g / 2 := by
    refine ⟨min (ε / 8) (g / 2) / (2 * (1 + α)), by positivity, ?_, ?_⟩
    · have h1 : (1 + α) * (min (ε / 8) (g / 2) / (2 * (1 + α))) = min (ε / 8) (g / 2) / 2 := by field_simp
      have h2 : 0 < min (ε / 8) (g / 2) := by positivity
      rw [h1]; linarith [min_le_left (ε / 8) (g / 2)]
    · have h1 : (1 + α) * (min (ε / 8) (g / 2) / (2 * (1 + α))) = min (ε / 8) (g / 2) / 2 := by field_simp
      have h2 : 0 < min (ε / 8) (g / 2) := by positivity
      rw [h1]; linarith [min_le_right (ε / 8) (g / 2)]
  set t : ℕ → ℝ := fun j => (n j : ℝ) / p j with ht
  have htl : Tendsto t atTop (𝓝 α) := hs.ratio
  have hkl : Tendsto (fun j => κ * √(t j)) atTop (𝓝 (κ * √α)) := ((Real.continuous_sqrt.tendsto α).comp htl).const_mul κ
  set V : Fin (N + 1) → ℝ := fun j => (j : ℝ) / N with hV
  have hV0 : ∀ j, 0 ≤ V j := fun j => by simp only [hV]; positivity
  have hV1 : ∀ j, V j ≤ 1 := fun j => by
    simp only [hV]; rw [div_le_one hNr]; exact_mod_cast Nat.lt_succ_iff.1 j.2
  -- the inequalities for each cell
  have r1 : ∀ᶠ j in atTop, ∀ q : GQ N, C2 (V q.1.1) (V q.1.2) + α * C2 (V q.2.1) (V q.2.2) - ε / 8 <
      (C2 (V q.1.1) (V q.1.2) - η) + t j * (C2 (V q.2.1) (V q.2.2) - η) := by
    rw [eventually_all]; intro q
    refine ((htl.mul_const _).const_add _).eventually_const_lt ?_
    linarith
  have r2 : ∀ᶠ j in atTop, ∀ q : GQ N, C2 (V q.1.1) 0 + α * C2 (V q.2.1) 0 - g / 2 <
      (C2 (V q.1.1) 0 - η) + t j * (C2 (V q.2.1) 0 - η) := by
    rw [eventually_all]; intro q
    refine ((htl.mul_const _).const_add _).eventually_const_lt ?_
    linarith
  have r3 : ∀ᶠ j in atTop, ∀ q : GQ N, Gv a τ (κ * √(t j)) (V q.1.1 + h) (V q.1.2 + h) -
      t j * (Iy κ β B0 (V q.2.1 + h) (V q.2.2 + h) - η) <
      Gv a τ (κ * √α) (V q.1.1 + h) (V q.1.2 + h) - α * Iy κ β B0 (V q.2.1 + h) (V q.2.2 + h) + ε / 8 := by
    rw [eventually_all]; intro q
    have c1 : Tendsto (fun j => Gv a τ (κ * √(t j)) (V q.1.1 + h) (V q.1.2 + h)) atTop
        (𝓝 (Gv a τ (κ * √α) (V q.1.1 + h) (V q.1.2 + h))) :=
      Gv_tend _ _ hkl
    generalize Iy κ β B0 (V q.2.1 + h) (V q.2.2 + h) = I
    have c2 : Tendsto (fun j => t j * (I - η)) atTop (𝓝 (α * (I - η))) := htl.mul_const _
    refine (c1.sub c2).eventually_lt_const ?_
    have e1 : (1 + α) * η = η + α * η := by ring
    have e2 : α * (I - η) = α * I - α * η := by ring
    rw [e1] at hη1; rw [e2]; linarith
  have c4 : ∀ᶠ m : ℕ in atTop, ∀ x : Fin (N + 1) × Fin (N + 1), ∀ d e : Fin m → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 →
      ∑ k, d k * e k = 0 → (shellUnif m).real {R | √m * V x.1 ≤ |ip d R| ∧ √m * V x.2 ≤ |ip e R|} ≤
        if V x.1 ^ 2 + V x.2 ^ 2 < 1 then 4 * exp (-(m * (C2 (V x.1) (V x.2) - η))) else 0 := by
    rw [eventually_all]; intro x; exact cap4 (hV0 _) (hV0 _) hη
  have c5 : ∀ᶠ m : ℕ in atTop, ∀ x : Fin (N + 1), ∀ d e : Fin m → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 →
      ∑ k, d k * e k = 0 → (shellUnif m).real {R | √m * V x ≤ |ip d R| ∧ √m * 0 ≤ |ip e R|} ≤
        if V x ^ 2 + 0 ^ 2 < 1 then 4 * exp (-(m * (C2 (V x) 0 - η))) else 0 := by
    rw [eventually_all]; intro x; exact cap4 (hV0 _) le_rfl hη
  have c6 : ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m, ∀ q : GQ N,
      Integrable (PhiN hm κ β B0 (V q.2.1 + h) (V q.2.2 + h)) (gaussPi m) ∧
      ∫ y, PhiN hm κ β B0 (V q.2.1 + h) (V q.2.2 + h) y ∂gaussPi m ≤
        exp (-(m * (Iy κ β B0 (V q.2.1 + h) (V q.2.2 + h) - η))) := by
    have hh1 : h ≤ 1 := by rw [hh, div_le_one hNr]; exact_mod_cast hN
    have : ∀ᶠ m : ℕ in atTop, ∀ q : GQ N, ∀ hm : 0 < m,
        Integrable (PhiN hm κ β B0 (V q.2.1 + h) (V q.2.2 + h)) (gaussPi m) ∧
        ∫ y, PhiN hm κ β B0 (V q.2.1 + h) (V q.2.2 + h) y ∂gaussPi m ≤
          exp (-(m * (Iy κ β B0 (V q.2.1 + h) (V q.2.2 + h) - η))) := by
      rw [eventually_all]; intro q
      have w1 : V q.2.1 + h ≤ 2 := by linarith [hV1 q.2.1]
      have w2 : V q.2.2 + h ≤ 2 := by linarith [hV1 q.2.2]
      exact y_cell' hκ hB0 hB hβ w1 w2 hη
    exact this.mono fun m h hm q => h q hm
  set K : ℝ := (Fintype.card (GQ N) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  filter_upwards [r1, r2, r3, hs.tend.eventually c4, hnt.eventually c4, hs.tend.eventually c5, hnt.eventually c5,
    hnt.eventually c6, hs.tend.eventually (eventually_ge_atTop 2), hnt.eventually (eventually_ge_atTop 2),
    hs.tend.eventually ((exp_neg_lim (K * 32) (half_pos hg0)).eventually (ge_mem_nhds (half_pos hε))),
    hs.tend.eventually ((exp_neg_lim (K * 64) (half_pos hε)).eventually (ge_mem_nhds (half_pos hε)))]
    with j r1 r2 r3 a1 a2 a3 a4 a5 hp2 hn2 b1 b2 hn hp
  simp only [ht] at r1 r2 r3
  generalize n j = m at *
  generalize p j = P at *
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 hp
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hn
  have hsP : √(P : ℝ) ^ 2 = P := Real.sq_sqrt hP0.le
  have hmP : (m : ℝ) = P * ((m : ℝ) / P) := by field_simp
  have := isProbabilityMeasure_shellUnif P
  have := isProbabilityMeasure_shellUnif m
  have := isProb_pcode m P (Mcode γ P)
  have : Nonempty (Fin (Mcode γ P)) := ⟨⟨0, Mcode_pos γ P⟩⟩
  set k := κ * √((m : ℝ) / P) with hk
  have hk0 : 0 ≤ k := by positivity
  classical
  set S : Finset (GQ N) := Finset.univ.filter fun q => V q.1.1 < 1 ∧ V q.2.1 < 1 ∧ Cf (V q.1.1) + α * Cf (V q.2.1) ≤ γ + g with hS
  set B : GQ N → ℝ := fun q => if V q.1.1 ^ 2 + V q.1.2 ^ 2 < 1 ∧ V q.2.1 ^ 2 + V q.2.2 ^ 2 < 1 then
    32 * exp (-(P * (max (C2 (V q.1.1) (V q.1.2) + α * C2 (V q.2.1) (V q.2.2) - γ) 0 - ε / 8))) else 0 with hBdef
  have hBn : ∀ q, 0 ≤ B q := fun q => by simp only [hBdef]; split_ifs <;> positivity
  set W1 : GQ N → ℝ := fun q => 2 * exp (P * Gv a τ k (V q.1.1 + h) (V q.1.2 + h)) with hW1
  set W2 : GQ N → ℝ := fun q => exp (-(m * (Iy κ β B0 (V q.2.1 + h) (V q.2.2 + h) - η))) with hW2
  have hmain := coup_first_moment (M := Mcode γ P) (a := a) (τ := τ) (B0 := B0) (β := β) (k := k) (κ := κ) hn hp hn2 hp2 hk0 hκ.le ha hτ
    hB.le hβ hN S B W1 W2 hBn (fun q => by positivity) (fun q _ z y hz hy => by
      have h1 := cap_prod (a1 q.1 (e0 hp) (ed hp z) (sum_e0_sq hp) (ed_sq hp hz) (ed_e0 hp z))
        (a2 q.2 (e0 hn) (ed hn y) (sum_e0_sq hn) (ed_sq hn hy) (ed_e0 hn y)) hγ.le hp
      have h2 := pcode_union (n := m) (p := P) (M := Mcode γ P) ((measurableSet_Acell hp (V q.1.1) (V q.1.2) z).prod
        (measurableSet_Acell hn (V q.2.1) (V q.2.2) y))
      refine h2.trans ((min_le_min le_rfl h1).trans ?_)
      simp only [hBdef]
      split_ifs with hc
      · rcases le_total (C2 (V q.1.1) (V q.1.2) + α * C2 (V q.2.1) (V q.2.2) - γ) 0 with h0 | h0
        · rw [max_eq_right h0]
          have : (1 : ℝ) ≤ exp (-(P * (0 - ε / 8))) := Real.one_le_exp (by nlinarith)
          exact (min_le_left _ _).trans (by linarith)
        · rw [max_eq_left h0]
          refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num))
          have := mul_le_mul_of_nonneg_left (r1 q).le hP0.le
          linarith
      · exact min_le_right _ _)
    (fun q _ => by
      have hr := radial_bound hp (β := k * τ * √P * (V q.1.1 + h)) (K := k * τ * (V q.1.2 + h))
        (by have := hV0 q.1.1; positivity) (by have := hV0 q.1.2; positivity)
      refine ⟨hr.1.const_mul _, ?_⟩
      show ∫ z, exp (P * (k * (a * (V q.1.1 + h)))) * _ ∂gaussPi P ≤ _
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hr.2 (exp_pos _).le).trans (le_of_eq ?_)
      simp only [hW1]
      rw [mul_left_comm, ← exp_add]; congr 2
      rw [Gv]
      linear_combination ((k * τ * (V q.1.1 + h)) ^ 2 / 2) * hsP)
    (fun q _ => a5 hn q)
  set PP := pcode m P (Mcode γ P) with hPP
  set G : Set (Fin (Mcode γ P) → Mat P 1 × Mat m 1) := {c | ∀ q ∉ S, ∀ i, c i ∉ Rcell hn hp N q} with hG
  -- bad codes
  have hGbad : PP.real Gᶜ ≤ ε / 2 := by
    have hsub : Gᶜ ⊆ ⋃ q ∈ (Finset.univ.filter fun q => q ∉ S), {c | ∃ i, c i ∈ Rcell hn hp N q} := by
      intro c hc
      simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hc
      obtain ⟨q, hq, i, hi⟩ := hc
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)) ⟨i, hi⟩
    have hterm : ∀ q ∈ (Finset.univ.filter fun q => q ∉ S), PP.real {c | ∃ i, c i ∈ Rcell hn hp N q} ≤ 32 * exp (-(P * (g / 2))) := by
      intro q hq
      have hq' : q ∉ S := (Finset.mem_filter.1 hq).2
      have ex : ∀ {K : ℕ} (hK : 0 < K) (hK2 : 2 ≤ K), ∑ r, (Pi.single (⟨1, by omega⟩ : Fin K) (1 : ℝ) : Fin K → ℝ) r ^ 2 = 1 ∧
          ∑ r, e0 hK r * (Pi.single (⟨1, by omega⟩ : Fin K) (1 : ℝ) : Fin K → ℝ) r = 0 := fun hK hK2 => by
        constructor
        · simp [Pi.single_apply]
        · simp [e0, Pi.single_apply]
      have h1 := cap_prod (a3 q.1.1 (e0 hp) _ (sum_e0_sq hp) (ex hp hp2).1 (ex hp hp2).2)
        (a4 q.2.1 (e0 hn) _ (sum_e0_sq hn) (ex hn hn2).1 (ex hn hn2).2) hγ.le hp
      have e : Rcell hn hp N q ⊆ {R | √P * V q.1.1 ≤ |ip (e0 hp) R| ∧ √P * 0 ≤ |ip (Pi.single (⟨1, by omega⟩ : Fin P) (1 : ℝ)) R|} ×ˢ
          {R | √m * V q.2.1 ≤ |ip (e0 hn) R| ∧ √m * 0 ≤ |ip (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ℝ)) R|} := by
        rintro u ⟨h3, h4⟩
        refine ⟨⟨by rw [ip_e0]; exact h3, by simp⟩, ⟨by rw [ip_e0]; exact h4, by simp⟩⟩
      have h2 := pcode_union (n := m) (p := P) (M := Mcode γ P) (measurableSet_Rcell hn hp N q)
      refine h2.trans ((min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (measureReal_mono e) (Nat.cast_nonneg _)).trans
        (h1.trans ?_)))
      split_ifs with hc
      · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
        have k1 : V q.1.1 < 1 := by have := hc.1; nlinarith [hV0 q.1.1]
        have k2 : V q.2.1 < 1 := by have := hc.2; nlinarith [hV0 q.2.1]
        have k3 : γ + g < Cf (V q.1.1) + α * Cf (V q.2.1) := by
          by_contra hcon
          exact hq' (Finset.mem_filter.2 ⟨Finset.mem_univ _, k1, k2, not_lt.1 hcon⟩)
        have k4 : ∀ x : ℝ, C2 x 0 = Cf x := fun x => by simp [C2, Cf]
        have k5 := r2 q
        rw [k4, k4] at k5 ⊢
        have := mul_le_mul_of_nonneg_left (show γ - (Cf (V q.1.1) - η) - (m : ℝ) / P * (Cf (V q.2.1) - η) ≤ -(g / 2) by linarith) hP0.le
        linarith
      · positivity
    refine (measureReal_mono (μ := PP) hsub (by rw [hPP]; exact measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans ?_ b1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hK]; exact_mod_cast Finset.card_filter_le _ _
  -- the sum
  have hsum : ∑ q ∈ S, ENNReal.ofReal (B q * (W1 q * W2 q)) ≤ ENNReal.ofReal (K * 64 * exp (P * (F + ε / 2))) := by
    have hterm : ∀ q ∈ S, ENNReal.ofReal (B q * (W1 q * W2 q)) ≤ ENNReal.ofReal (64 * exp (P * (F + ε / 2))) := by
      intro q hq
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hBdef]
      split_ifs with hc
      · obtain ⟨-, -, -, h3⟩ := Finset.mem_filter.1 hq
        have h4 := hcell (V q.1.1) (V q.1.2) (V q.2.1) (V q.2.2) (hV0 _) (hV0 _) (hV0 _) (hV0 _) hc.1 hc.2 h3
        have h5 := r3 q
        simp only [hW1, hW2]
        rw [show ∀ x y z : ℝ, 32 * x * (2 * y * z) = 64 * (x * (y * z)) from fun _ _ _ => by ring, ← exp_add, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
        rw [hmP]
        have h6 := mul_le_mul_of_nonneg_left (show -(max (C2 (V q.1.1) (V q.1.2) + α * C2 (V q.2.1) (V q.2.2) - γ) 0 - ε / 8) +
          (Gv a τ k (V q.1.1 + h) (V q.1.2 + h) - (m : ℝ) / P * (Iy κ β B0 (V q.2.1 + h) (V q.2.2 + h) - η)) ≤ F + ε / 2 by
            linarith) hP0.le
        have h7 : (P : ℝ) * ((m : ℝ) / P) / P = (m : ℝ) / P := by field_simp
        linarith
      · rw [zero_mul]; positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_natCast]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    rw [hK]; exact_mod_cast Finset.card_filter_le _ _
  have hZm := measurable_ZC (M := Mcode γ P) hn hp k κ a τ B0 β 1
  have hM : PP.real (G ∩ {c | exp (P * (F + ε)) < ZC hn hp k κ a τ B0 β 1 c}) ≤ ε / 2 := by
    have hsub : G ∩ {c | exp (P * (F + ε)) < ZC hn hp k κ a τ B0 β 1 c} ⊆ {c | ENNReal.ofReal (exp (P * (F + ε))) ≤
        G.indicator (fun c => ENNReal.ofReal (ZC hn hp k κ a τ B0 β 1 c)) c} := by
      rintro c ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem h1]
      exact ENNReal.ofReal_le_ofReal (le_of_lt h2)
    have hGm : MeasurableSet G := by
      have : G = ⋂ q, ⋂ (_ : q ∉ S), ⋂ i, {c | c i ∉ Rcell hn hp N q} := by ext c; simp [hG]
      rw [this]
      exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
        ((measurableSet_Rcell hn hp N q).preimage (measurable_pi_apply i)).compl
    have h1 := mul_meas_ge_le_lintegral (μ := PP) (f := G.indicator (fun c => ENNReal.ofReal (ZC hn hp k κ a τ B0 β 1 c)))
      (hZm.ennreal_ofReal.indicator hGm) (ENNReal.ofReal (exp (P * (F + ε))))
    have h2 := (mul_le_mul' (le_refl (ENNReal.ofReal (exp (P * (F + ε))))) (measure_mono (μ := PP) hsub)).trans
      (h1.trans (hmain.trans hsum))
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_ofReal (by positivity)] at h3
    change _ * PP.real _ ≤ _ at h3
    rw [mul_comm, ← le_div_iff₀ (exp_pos _)] at h3
    refine h3.trans (le_trans (le_of_eq ?_) b2)
    rw [mul_div_assoc, ← exp_sub]; congr 2; ring
  have hcov : {c | exp (P * (F + ε)) < ZC hn hp k κ a τ B0 β 1 c} ⊆ Gᶜ ∪ (G ∩ {c | exp (P * (F + ε)) < ZC hn hp k κ a τ B0 β 1 c}) := by
    intro c hc
    by_cases h : c ∈ G
    · exact Or.inr ⟨h, hc⟩
    · exact Or.inl h
  have hfm : IsProbabilityMeasure PP := isProb_pcode m P (Mcode γ P)
  refine (measureReal_mono (μ := PP) hcov (measure_ne_top PP _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end HierCode

end GaussianComparison.Limit
