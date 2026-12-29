/-
Paper III, `prop:cubesm`: a restricted second moment for the hypercube.

**Status: proved.** The files `CubeSMLow` (exactness of the rate `c`), `CubeSMPhi` (the two-dimensional field rate `K`),
`CubeSMPair` (pairs at finite size) and `CubeSMCell` (uniform pair bound) contain the parts; here are the first moment,
the count of pairs, and the conclusion through `cor_restricted`.

Points `(U,W,C)` at which a threshold is `≤ 0` are left out of the infimum in `F₂`, since `K = +∞` there. The hypothesis
`E₂ ≥ 0` is only assumed on `(0,1)`; the value `q = 0` (which occurs, for `p` even) is obtained by a limit
(`CubeSM.obj_ge`).
-/
import GaussianComparison.Limit.CubeSMCell
import GaussianComparison.Limit.Radial

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open GaussianComparison.Static

noncomputable section

namespace GaussianComparison.Limit

namespace CubeSM

/-! ### The first moment -/

lemma sqa_window {n p : ℕ} (hp : 0 < p) (lo hi : ℝ) :
    (gaussV (E := Fin n × Fin p) 1).real {G | lo * n * p ≤ sqa G ∧ sqa G ≤ hi * n * p} =
      (gam n p 1).real {ω | lo * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ hi * n} := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set A : Set (Fin n → ℝ) := {w | lo * n ≤ ∑ i, w i ^ 2 ∧ ∑ i, w i ^ 2 ≤ hi * n} with hA
  have hAm : MeasurableSet A := by
    have hm : Measurable fun w : Fin n → ℝ => ∑ i, w i ^ 2 := by fun_prop
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have h1 := (measurePreserving_lin (T1 n p) (T1_orth hp)).measureReal_preimage hAm.nullMeasurableSet
  let T : Matrix (Fin n) (Noise n p 1) ℝ := fun r e => if e = Sum.inr (Sum.inr (r, 0)) then 1 else 0
  have hT : T * Tᵀ = 1 := by
    ext r r'
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ e, (if e = Sum.inr (Sum.inr (r, 0)) then (1 : ℝ) else 0) * (if e = Sum.inr (Sum.inr (r', 0)) then 1 else 0) = _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Sum.inr.injEq, Prod.mk.injEq, and_true]
  have h2 := (measurePreserving_lin T hT).measureReal_preimage hAm.nullMeasurableSet
  have e1 : (fun G => T1 n p *ᵥ G) ⁻¹' A = {G | lo * n * p ≤ sqa G ∧ sqa G ≤ hi * n * p} := by
    ext G
    simp only [hA, Set.mem_preimage, Set.mem_ofPred_eq, T1_mulVec, div_pow, Real.sq_sqrt hp0.le]
    rw [← Finset.sum_div, le_div_iff₀ hp0, div_le_iff₀ hp0]; rfl
  have e2 : (fun ω => T *ᵥ ω) ⁻¹' A = {ω | lo * n ≤ sqn (hc ω) ∧ sqn (hc ω) ≤ hi * n} := by
    ext ω
    have h3 : ∀ r, (T *ᵥ ω) r = ω (Sum.inr (Sum.inr (r, 0))) := fun r => by
      simp only [Matrix.mulVec, dotProduct, T, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h4 : sqn (hc ω) = ∑ r, ω (Sum.inr (Sum.inr (r, 0))) ^ 2 := by
      simp only [sqn, frob, hc, Xof, Matrix.of_apply, Fin.sum_univ_one, pow_two]
    simp only [hA, Set.mem_preimage, Set.mem_ofPred_eq, h3, h4]
  rw [e1] at h1; rw [e2] at h2
  exact h1.trans h2.symm

lemma tendsto_n {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hS : Sizes α n p) : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
  refine (hS.ratio.pos_mul_atTop hα (tendsto_natCast_atTop_atTop.comp hS.tend)).congr fun j => ?_
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (hS.pos j).2.ne')

lemma thr_anti {θ x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < θ) : (θ - y) / √y < (θ - x) / √x := by
  have h1 : √x < √y := Real.sqrt_lt_sqrt hx.le hxy
  have h2 := Real.sqrt_pos.2 hx
  rw [div_lt_div_iff₀ (h2.trans h1) h2]
  nlinarith

/-- **The first moment** of the restricted count, from below. -/
lemma fm_lb {α s θ ε : ℝ} {n p : ℕ → ℕ} (hS : Sizes α n p) (hα : 0 < α) (hs : 0 < s) (hθ : 0 < θ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, exp (-(p j * (F1cube α s θ + ε))) ≤
      (gaussV (E := Fin (n j) × Fin (p j)) 1).real (Ev (n j) (p j) s θ fun _ => 1) := by
  have hne : {r : ℝ | 0 < r ∧ r ≤ s ∧ r * α < θ}.Nonempty := by
    refine ⟨min s (θ / (2 * α)), lt_min hs (by positivity), min_le_left _ _, ?_⟩
    have h : min s (θ / (2 * α)) * α ≤ θ / (2 * α) * α := mul_le_mul_of_nonneg_right (min_le_right _ _) hα.le
    have e : θ / (2 * α) * α = θ / 2 := by field_simp
    linarith
  obtain ⟨_, ⟨r0, ⟨hr0, hr0s, hr0θ⟩, rfl⟩, hval⟩ := exists_lt_of_csInf_lt (hne.image _)
    (show F1cube α s θ < F1cube α s θ + ε / 8 by linarith)
  simp only at hval
  set t0 := (θ - r0 * α) / √(r0 * α) with ht0
  have ht0pos : 0 < t0 := div_pos (by linarith) (Real.sqrt_pos.2 (by positivity))
  -- the window
  have hIc : ContinuousAt (Irate α) r0 := by
    unfold Irate
    exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hr0.ne'))
  obtain ⟨r1, hr1I, hr1, hr10⟩ : ∃ r1, Irate α r1 < Irate α r0 + ε / 8 ∧ 0 < r1 ∧ r1 < r0 := by
    have h1 := (hIc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio r0))).eventually (gt_mem_nhds (show Irate α r0 < Irate α r0 + ε / 8 by linarith))
    have h2 : ∀ᶠ x in 𝓝[<] r0, 0 < x := nhdsWithin_le_nhds (lt_mem_nhds hr0)
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨x, hx1, hx2, hx3⟩
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ < r1 ∧ r1 + δ < r0 ∧ α / 2 * (δ * |1 - r1| / r1) < ε / 8 := by
    have c1 : ContinuousAt (fun δ : ℝ => r1 + δ) 0 := by fun_prop
    have c2 : ContinuousAt (fun δ : ℝ => α / 2 * (δ * |1 - r1| / r1)) 0 := by fun_prop
    have h1 := (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds (by simpa using hr10))
    have h2 := (c2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds (show _ < ε / 8 by simp; positivity))
    have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < r1 := nhdsWithin_le_nhds (gt_mem_nhds hr1)
    obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    exact ⟨x, hx4, hx3, hx1, hx2⟩
  set r2 := r1 + δ with hr2
  have hr2pos : 0 < r2 := by positivity
  obtain ⟨t', ht1, ht2⟩ := exists_between (thr_anti (θ := θ) (mul_pos hr2pos hα) (mul_lt_mul_of_pos_right hδ2 hα) hr0θ)
  have hcT : ContinuousAt (fun x : ℝ => (θ - r2 * x) / √(r2 * x)) α :=
    (by fun_prop : ContinuousAt (fun x : ℝ => θ - r2 * x) α).div (by fun_prop) (Real.sqrt_pos.2 (mul_pos hr2pos hα)).ne'
  have hr2θ : r2 * α < θ := (mul_lt_mul_of_pos_right hδ2 hα).trans hr0θ
  set X := α / 2 * ((r1 - 1 - log r1) + δ * |1 - r1| / r1) with hX
  have hXle : X < Irate α r0 + ε / 4 := by
    have e : X = Irate α r1 + α / 2 * (δ * |1 - r1| / r1) := by rw [hX, Irate]; ring
    rw [e]; linarith
  have hlimX : Tendsto (fun j => (n j : ℝ) / p j / 2 * ((r1 - 1 - log r1) + δ * |1 - r1| / r1)) atTop (𝓝 X) :=
    (hS.ratio.div_const 2).mul_const _
  filter_upwards [hS.ratio.eventually (hcT.tendsto.eventually (lt_mem_nhds ht2)),
    (hS.ratio.const_mul r2).eventually (gt_mem_nhds hr2θ), hS.ratio.eventually (lt_mem_nhds hα),
    hlimX.eventually (gt_mem_nhds hXle), hS.tend.eventually (maxdev_lb ht0pos (sub_pos.2 ht1) (show 0 < ε / 8 by positivity)),
    (tendsto_n hα hS).eventually_gt_atTop (2 * (1 + C4) / (δ / r1) ^ 2),
    (tendsto_natCast_atTop_atTop.comp hS.tend).eventually_ge_atTop (log 2 / (ε / 8))] with j h1 h2 h3 h4 h5 h6 h7
  have hn := (hS.pos j).1
  have hp := (hS.pos j).2
  have h7 : log 2 / (ε / 8) ≤ (p j : ℝ) := h7
  generalize n j = m at *
  generalize p j = P at *
  have hp0 : (0 : ℝ) < P := Nat.cast_pos.2 hp
  have hn0 : (0 : ℝ) < m := Nat.cast_pos.2 hn
  have hwin := chi2_window_lb (p := P) hr1 hδ hδ1 hn h6
  rw [← sqa_window hp] at hwin
  set W : Set (Fin m × Fin P → ℝ) := {G | (r1 - δ) * m * P ≤ sqa G ∧ sqa G ≤ (r1 + δ) * m * P} with hW
  have hWm : MeasurableSet W := (measurableSet_le measurable_const measurable_sqa).inter (measurableSet_le measurable_sqa measurable_const)
  rw [add_sub_cancel] at h5
  set D : Set (Fin P → ℝ) := {g | ∀ j, g j - (∑ k, g k) / P ≤ t'} with hD
  have hDm : MeasurableSet D := by
    rw [hD, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have hmp := measurePreserving_two_copy (n := m) (p := P) hp
  have hEm := measurableSet_Ev (n := m) (p := P) s θ fun _ => 1
  have hslice : ∀ G, W.indicator (fun _ => gaussV (E := Fin P) 1 D) G ≤ gaussV (E := Fin m × Fin P) 1 (Prod.mk G ⁻¹' ((fun z : (Fin m × Fin P → ℝ) × (Fin m × Fin P → ℝ) =>
      T2 m P *ᵥ (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m × Fin P) ⊕ (Fin m × Fin P) => ℝ)).symm z) ⁻¹' Ev m P s θ fun _ => 1)) := fun G => by
    by_cases hG : G ∈ W
    swap
    · rw [Set.indicator_of_notMem hG]; exact zero_le
    rw [Set.indicator_of_mem hG]
    obtain ⟨g1, g2⟩ := hG
    have hsq : 0 < sqa G := lt_of_lt_of_le (by have : 0 < r1 - δ := by linarith
                                               positivity) g1
    rw [← (measurePreserving_lin (T3 (p := P) (rs G)) (T3_orth _ hsq)).measure_preimage hDm.nullMeasurableSet]
    refine measure_mono fun G' hG' => ?_
    set H := T2 m P *ᵥ (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m × Fin P) ⊕ (Fin m × Fin P) => ℝ)).symm (G, G') with hH
    have hHx : H = fun x => rs G x.1 / P + G' x - rs G' x.1 / P := funext fun x => T2_apply G G' x
    have hrs : ∀ i, rs H i = rs G i := fun i => by rw [hHx]; exact two_copy_rs hp G G' i
    set y := sqa G / (P * P) with hy
    have hy0 : 0 < y := by positivity
    have hy1 : y ≤ r2 * ((m : ℝ) / P) := by
      rw [hy, div_le_iff₀ (by positivity)]
      have e : r2 * ((m : ℝ) / P) * (P * P) = (r1 + δ) * m * P := by rw [hr2]; field_simp
      rw [e]; exact g2
    have hyT : t' ≤ (θ - y) / √y := by
      rcases eq_or_lt_of_le hy1 with h | h
      · rw [h]; exact h1.le
      · exact h1.le.trans (thr_anti hy0 h h2).le
    have hsqrt : √(sqa G) = P * √y := by
      have : sqa G = P ^ 2 * y := by rw [hy]; field_simp
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
    change H ∈ Ev m P s θ fun _ => 1
    constructor
    · have e : cubeF H (fun _ => 1) = sqa G := by
        simp only [cubeF, mul_one]
        exact Finset.sum_congr rfl fun i _ => by rw [← hrs i]; rfl
      rw [e]
      refine g2.trans ?_
      have : r1 + δ ≤ s := by linarith
      gcongr
    · intro j
      have e : ∑ i, H (i, j) * ∑ k, H (i, k) * 1 = ∑ i, (rs G i / P + G' (i, j) - rs G' i / P) * rs G i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h8 : ∑ k, H (i, k) * 1 = rs G i := by rw [← hrs i]; simp [rs]
        rw [h8, hHx]
      rw [one_mul, e, two_copy_field hp G G' hsq j, hsqrt]
      have h9 : (T3 (p := P) (rs G) *ᵥ G') j - (∑ k, (T3 (p := P) (rs G) *ᵥ G') k) / P ≤ (θ - y) / √y := (hG' j).trans hyT
      have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ P * √y by positivity)
      have e2 : P * √y * ((θ - y) / √y) = P * θ - P * y := by
        have := (Real.sqrt_pos.2 hy0).ne'; field_simp
      have e3 : sqa G / P = P * y := by rw [hy]; field_simp
      rw [e3]; linarith
  have hmain : gaussV (E := Fin P) 1 D * gaussV (E := Fin m × Fin P) 1 W ≤ gaussV (E := Fin m × Fin P) 1 (Ev m P s θ fun _ => 1) := by
    rw [← hmp.measure_preimage hEm.nullMeasurableSet, Measure.prod_apply (hmp.measurable hEm), ← lintegral_indicator_const hWm]
    exact lintegral_mono hslice
  have hmain' := ENNReal.toReal_mono (measure_ne_top _ _) hmain
  rw [ENNReal.toReal_mul] at hmain'
  refine le_trans ?_ hmain'
  refine le_trans ?_ (mul_le_mul h5 hwin (by positivity) measureReal_nonneg)
  have h8 : log 2 ≤ P * (ε / 8) := by
    have h7' : log 2 / (ε / 8) ≤ P := h7
    rwa [div_le_iff₀ (by positivity)] at h7'
  have h9 : exp (-(P * (ε / 8))) ≤ 1 / 2 := by
    rw [one_div, ← Real.exp_log two_pos, ← Real.exp_neg]; exact exp_le_exp.2 (by linarith)
  have e4 : (m : ℝ) / 2 * ((r1 - 1 - log r1) + δ * |1 - r1| / r1) = P * (m / P / 2 * ((r1 - 1 - log r1) + δ * |1 - r1| / r1)) := by field_simp
  have h10 := mul_le_mul_of_nonneg_left h4.le hp0.le
  calc exp (-(P * (F1cube α s θ + ε))) ≤ exp (-(P * (cRate t0 + ε / 8))) * (exp (-(P * (ε / 8))) *
        exp (-((m : ℝ) / 2) * ((r1 - 1 - log r1) + δ * |1 - r1| / r1))) := by
        rw [← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have h11 := mul_le_mul_of_nonneg_left hval.le hp0.le
        have h12 : 0 < P * ε := by positivity
        rw [neg_mul, e4]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (exp_pos _).le) (exp_pos _).le

/-! ### Symmetries and the count of pairs -/

def sg {p : ℕ} (b : Fin p → Bool) (j : Fin p) : ℝ := if b j then 1 else -1

lemma sg_sign {p : ℕ} (b : Fin p → Bool) (j : Fin p) : sg b j = 1 ∨ sg b j = -1 := by
  unfold sg; split_ifs <;> simp

lemma flip_pre {n p : ℕ} (σ τ : Fin p → ℝ) : (fun G : Fin n × Fin p → ℝ => fun x => σ x.2 * G x) ⁻¹' Ev n p s θ τ = Ev n p s θ (fun j => σ j * τ j) := by
  ext G
  have h1 : ∀ i, ∑ k, σ k * G (i, k) * τ k = ∑ k, G (i, k) * (σ k * τ k) := fun i => Finset.sum_congr rfl fun k _ => by ring
  simp only [Ev, Set.mem_preimage, Set.mem_ofPred_eq, cubeF, h1]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  have h2 : τ j * ∑ i, σ j * G (i, j) * ∑ k, G (i, k) * (σ k * τ k) = σ j * τ j * ∑ i, G (i, j) * ∑ k, G (i, k) * (σ k * τ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]

lemma Ev_neg {n p : ℕ} (s θ : ℝ) (σ : Fin p → ℝ) : Ev n p s θ (fun j => -σ j) = Ev n p s θ σ := by
  ext G
  simp only [Ev, Set.mem_ofPred_eq, cubeF, neg_sq, mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]

lemma ev_one {n p : ℕ} (s θ : ℝ) (b : Fin p → Bool) : (gaussV (E := Fin n × Fin p) 1).real (Ev n p s θ (sg b)) =
    (gaussV (E := Fin n × Fin p) 1).real (Ev n p s θ fun _ => 1) := by
  rw [← (measurePreserving_flip (n := n) (sg b) (sg_sign b)).measureReal_preimage (measurableSet_Ev s θ fun _ => 1).nullMeasurableSet, flip_pre]
  simp only [mul_one]

lemma ev_pair {n p : ℕ} (s θ : ℝ) (b b' : Fin p → Bool) : (gaussV (E := Fin n × Fin p) 1).real (Ev n p s θ (sg b) ∩ Ev n p s θ (sg b')) =
    (gaussV (E := Fin n × Fin p) 1).real (Ev n p s θ (fun _ => 1) ∩ Ev n p s θ (sg fun j => b j == b' j)) := by
  rw [← (measurePreserving_flip (n := n) (sg b) (sg_sign b)).measureReal_preimage
    ((measurableSet_Ev s θ fun _ => 1).inter (measurableSet_Ev s θ _)).nullMeasurableSet, Set.preimage_inter, flip_pre, flip_pre]
  have e1 : (fun j => sg b j * 1) = sg b := by funext j; rw [mul_one]
  have e2 : (fun j => sg b j * sg (fun j => b j == b' j) j) = sg b' := by
    funext j; simp only [sg]; rcases Bool.eq_false_or_eq_true (b j) with h | h <;> rcases Bool.eq_false_or_eq_true (b' j) with h' | h' <;> simp [h, h']
  rw [e1, e2]

/-- The fraction of `−1`. -/
def dd {p : ℕ} (b : Fin p → Bool) : ℝ := (∑ k, if sg b k = -1 then (1 : ℝ) else 0) / p

lemma count_add {p : ℕ} (b : Fin p → Bool) : (∑ k, if sg b k = 1 then (1 : ℝ) else 0) + ∑ k, (if sg b k = -1 then (1 : ℝ) else 0) = p := by
  rw [← Finset.sum_add_distrib]
  have : ∀ k, (if sg b k = 1 then (1 : ℝ) else 0) + (if sg b k = -1 then (1 : ℝ) else 0) = 1 := fun k => by
    rcases sg_sign b k with h | h <;> rw [h] <;> norm_num
  simp [this]

lemma pow_ent {p m : ℕ} (hp : 0 < p) : ((m : ℝ) / p) ^ m = exp (p * ((m : ℝ) / p * log ((m : ℝ) / p))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (0 : ℝ) < (m : ℝ) / p := div_pos (Nat.cast_pos.2 h) hp0
    rw [← Real.exp_log (pow_pos this m), Real.log_pow]; congr 1; field_simp

/-- The entropy weights sum to at most `p + 1`. -/
lemma sum_weights {p : ℕ} (hp : 0 < p) : ∑ b : Fin p → Bool, exp (-(p * binEntropy (dd b))) ≤ p + 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set w : ℕ → (Fin p → Bool) → ℝ := fun k b => ∏ j, if b j then (1 - (k : ℝ) / p) else (k : ℝ) / p with hw
  have hw0 : ∀ k ∈ Finset.range (p + 1), ∀ b, 0 ≤ w k b := fun k hk b => by
    have hk' : (k : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have : (k : ℝ) / p ≤ 1 := (div_le_one hp0).2 hk'
    refine Finset.prod_nonneg fun j _ => ?_
    split_ifs
    · linarith
    · positivity
  have h1 : ∀ b, exp (-(p * binEntropy (dd b))) ≤ ∑ k ∈ Finset.range (p + 1), w k b := fun b => by
    set m := (Finset.univ.filter fun j => b j = false).card with hm
    set m' := (Finset.univ.filter fun j => b j = true).card with hm'
    have hmm : m' + m = p := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p))) (fun j => b j = true)
      simpa [hm, hm'] using this
    have hmm' : (m' : ℝ) + m = p := by exact_mod_cast hmm
    have hmem : m ∈ Finset.range (p + 1) := Finset.mem_range.2 (by omega)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k => w k b) (fun k hk => hw0 k hk b) hmem)
    have e1 : dd b = (m : ℝ) / p := by
      rw [dd]; congr 1
      have : ∀ k, (if sg b k = -1 then (1 : ℝ) else 0) = if b k = false then 1 else 0 := fun k => by
        simp only [sg]; rcases Bool.eq_false_or_eq_true (b k) with h | h <;> simp [h] <;> norm_num
      simp_rw [this]; rw [Finset.sum_boole]
    have e2 : 1 - (m : ℝ) / p = (m' : ℝ) / p := by rw [eq_div_iff hp0.ne', sub_mul, div_mul_cancel₀ _ hp0.ne']; linarith
    simp only [hw]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, e2, ← hm', e1]
    have e3 : (Finset.univ.filter fun j => ¬ b j = true).card = m := by simp only [hm, Bool.not_eq_true]
    rw [e3, pow_ent hp, pow_ent hp, ← exp_add]
    congr 1
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, e2, negMulLog, negMulLog]; ring
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.range (p + 1), ∑ b : Fin p → Bool, w k b = 1 := fun k _ => by
    have h := (Finset.prod_univ_sum (fun _ : Fin p => (Finset.univ : Finset Bool)) fun _ (x : Bool) => if x then (1 - (k : ℝ) / p) else (k : ℝ) / p)
    rw [Fintype.piFinset_univ] at h
    rw [← h]; simp
  rw [Finset.sum_congr rfl h2]; simp

lemma Ibin_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Ibin q = log 2 - binEntropy ((1 - q) / 2) := by
  have h1 : 1 - (1 - q) / 2 = (1 + q) / 2 := by ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1, negMulLog, negMulLog, Ibin, Real.log_div (by linarith) two_ne_zero,
    Real.log_div (by linarith) two_ne_zero]; ring

/-- The bound for all pairs. -/
lemma pair_all {α s θ ε : ℝ} {n p : ℕ → ℕ} (hS : Sizes α n p) (hα : 0 < α) (hs : 0 ≤ s) (hε : 0 < ε)
    (hE2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ E2cube α q s θ) :
    ∀ᶠ j in atTop, ∀ b : Fin (p j) → Bool,
      (gaussV (E := Fin (n j) × Fin (p j)) 1).real (Ev (n j) (p j) s θ (fun _ => 1) ∩ Ev (n j) (p j) s θ (sg b)) ≤
        exp (-(p j * binEntropy (dd b))) * (exp (p j * (-(2 * F1cube α s θ) + ε + log 2)) +
          (gaussV (E := Fin (n j) × Fin (p j)) 1).real (Ev (n j) (p j) s θ fun _ => 1) * exp (p j * ε)) := by
  obtain ⟨δ0, hδ0, hδ⟩ : ∃ δ0 > 0, ∀ x, |x| < δ0 → binEntropy x < ε := by
    have h := binEntropy_continuous.continuousAt (x := 0)
    have h2 := h.tendsto.eventually (gt_mem_nhds (show binEntropy 0 < ε by simpa using hε))
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨δ, hδ, fun x hx => h3 (by simpa [Real.dist_eq] using hx)⟩
  filter_upwards [pair_unif (θ := θ) hS hα hs hδ0 hε hE2] with j h
  have hp := (hS.pos j).2
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  set P1 := (gaussV (E := Fin (n j) × Fin (p j)) 1).real (Ev (n j) (p j) s θ fun _ => 1) with hP1
  have hP10 : 0 ≤ P1 := measureReal_nonneg
  -- first for `dd b ≤ 1/2`
  have key : ∀ b : Fin (p j) → Bool, dd b ≤ 1 / 2 → (gaussV (E := Fin (n j) × Fin (p j)) 1).real (Ev (n j) (p j) s θ (fun _ => 1) ∩ Ev (n j) (p j) s θ (sg b)) ≤
        exp (-(p j * binEntropy (dd b))) * (exp (p j * (-(2 * F1cube α s θ) + ε + log 2)) + P1 * exp (p j * ε)) := fun b hb => by
    have hd0 : 0 ≤ dd b := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hp0.le
    have hDc : (∑ k, if sg b k = -1 then (1 : ℝ) else 0) = p j * dd b := by rw [dd]; field_simp
    by_cases hnear : dd b < δ0
    · have h1 := hδ (dd b) (by rwa [abs_of_nonneg hd0])
      have h2 : (gaussV (E := Fin (n j) × Fin (p j)) 1).real (Ev (n j) (p j) s θ (fun _ => 1) ∩ Ev (n j) (p j) s θ (sg b)) ≤ P1 :=
        measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
      have h3 : 1 ≤ exp (-(p j * binEntropy (dd b))) * exp (p j * ε) := by
        rw [← exp_add]; refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left h1.le hp0.le; linarith
      rw [mul_add]
      have h4 : 0 ≤ exp (-(p j * binEntropy (dd b))) * exp (p j * (-(2 * F1cube α s θ) + ε + log 2)) := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 hP10
      linarith
    · push Not at hnear
      have hB : Blk (p j) (sg b) δ0 (1 - 2 * dd b) :=
        { sgn := sg_sign b
          hA := by have := count_add b; rw [hDc] at this; linarith
          hD := by rw [hDc]; ring
          q0 := by linarith
          q1 := by linarith }
      refine (h (sg b) _ hB).trans ?_
      rw [Ibin_eq hB.q0 (by linarith), show (1 - (1 - 2 * dd b)) / 2 = dd b by ring]
      have h6 : exp (p j * (-(2 * F1cube α s θ) + ε + (log 2 - binEntropy (dd b)))) =
          exp (-(p j * binEntropy (dd b))) * exp (p j * (-(2 * F1cube α s θ) + ε + log 2)) := by rw [← exp_add]; congr 1; ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le
  intro b
  by_cases hb : dd b ≤ 1 / 2
  · exact key b hb
  · push Not at hb
    have hneg : sg (fun j => !b j) = fun j => -sg b j := by funext j; simp only [sg]; rcases Bool.eq_false_or_eq_true (b j) with h | h <;> simp [h]
    have hdd : dd (fun j => !b j) = 1 - dd b := by
      have h1 := count_add b
      have h2 : (∑ k, if sg (fun j => !b j) k = -1 then (1 : ℝ) else 0) = ∑ k, if sg b k = 1 then (1 : ℝ) else 0 := by
        rw [hneg]; exact Finset.sum_congr rfl fun k _ => by simp only [neg_inj]
      rw [dd, dd, h2]; field_simp; linarith
    have h1 := key (fun j => !b j) (by rw [hdd]; linarith)
    rwa [hneg, Ev_neg, hdd, binEntropy_one_sub] at h1

end CubeSM

open CubeSM

set_option maxHeartbeats 1600000 in
/-- **`prop:cubesm`** (a restricted second moment for the hypercube). For `α > 0`, `s ∈ (0,1)`, `θ > 0`: if
`F₁(s,θ) < log 2` and `E₂(q) ≥ 0` for every `q ∈ (0,1)`, then `limsup E V₁/n ≤ √s` and
`P(V₁ ≥ (√s + η)n) → 0` for every `η > 0`. -/
theorem prop_cubesm {α s θ : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) (hs01 : s ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : 0 < θ) (hF1 : F1cube α s θ < log 2) (hE2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ E2cube α q s θ) :
    LimsupLe (fun j => (∫ ω, cubeV1 (n j) (p j) ω ∂gam (n j) (p j) 1) / n j) (√s) ∧
    ∀ η > 0, ProbTo0 (fun j => gam (n j) (p j) 1)
      fun j => {ω | (√s + η) * n j ≤ cubeV1 (n j) (p j) ω} := by
  set F := F1cube α s θ with hF
  -- the sequences from an index on
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (fm_lb hs hα hs01.1 hθ one_pos)
  set n' : ℕ → ℕ := fun j => n (j + J) with hn'
  set p' : ℕ → ℕ := fun j => p (j + J) with hp'
  have hshift := tendsto_add_atTop_nat J
  have hs' : Sizes α n' p' := ⟨fun j => hs.pos (j + J), hs.tend.comp hshift, hs.ratio.comp hshift⟩
  set P1 : ℕ → ℝ := fun j => (gaussV (E := Fin (n' j) × Fin (p' j)) 1).real (Ev (n' j) (p' j) s θ fun _ => 1) with hP1
  have hP1pos : ∀ j, 0 < P1 j := fun j => (exp_pos _).trans_le (hJ (j + J) (Nat.le_add_left _ _))
  -- the restricted events
  set cb : ∀ q : ℕ, Fin (Fintype.card (Fin q → Bool)) → Fin q → Bool := fun q i => (Fintype.equivFin (Fin q → Bool)).symm i with hcb
  set E : ∀ j, Fin (Fintype.card (Fin (p' j) → Bool)) → Set (Matrix (Fin (n' j)) (Fin (p' j)) ℝ) := fun j i =>
    {X | ∀ k, sg (cb (p' j) i) k * ∑ r, X r k * (∑ l, X r l * sg (cb (p' j) i) l) ≤ θ} with hE
  have hEm : ∀ j i, MeasurableSet (E j i) := fun j i => by
    simp only [hE, Set.ofPred_forall]
    have hx : ∀ (r : Fin (n' j)) (k : Fin (p' j)), Measurable fun X : Matrix (Fin (n' j)) (Fin (p' j)) ℝ => X r k := fun r k =>
      (measurable_pi_apply k).comp (measurable_pi_apply r)
    refine MeasurableSet.iInter fun k => measurableSet_le (Measurable.const_mul ?_ _) measurable_const
    exact Finset.measurable_sum _ fun r _ => (hx r k).mul (Finset.measurable_sum _ fun l _ => (hx r l).mul_const _)
  have hset : ∀ j i, {ω : Noise (n' j) (p' j) 1 → ℝ | PhiR (shell (n' j) one1) (fun _ _ => 0) (cubeCode (p' j) i) (Xc ω * cubeCode (p' j) i) ≤ √s * n' j ∧ Xc ω ∈ E j i} =
      Gof ⁻¹' Ev (n' j) (p' j) s θ (sg (cb (p' j) i)) := fun j i => by
    have hn := (hs'.pos j).1
    have hp := (hs'.pos j).2
    have hn0 : (0 : ℝ) < n' j := Nat.cast_pos.2 hn
    have hp0 : (0 : ℝ) < p' j := Nat.cast_pos.2 hp
    ext ω
    set G := Gof ω with hG
    have h1 : sqn (Xc ω * cubeCode (p' j) i) = cubeF G (sg (cb (p' j) i)) / p' j := by
      simp only [sqn, frob, Fin.sum_univ_one, cubeF, Matrix.mul_apply, Xc_apply_Gof]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : ∑ k, Gof ω (r, k) / √(p' j : ℝ) * cubeCode (p' j) i k 0 = (∑ k, G (r, k) * sg (cb (p' j) i) k) / √(p' j : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by rw [div_mul_eq_mul_div]; rfl
      rw [this, ← pow_two, div_pow, sq_sqrt hp0.le]
    have h2 : ∀ k, sg (cb (p' j) i) k * ∑ r, Xc ω r k * (∑ l, Xc ω r l * sg (cb (p' j) i) l) =
        sg (cb (p' j) i) k * (∑ r, G (r, k) * (∑ l, G (r, l) * sg (cb (p' j) i) l)) / p' j := fun k => by
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have : ∑ l, Xc ω r l * sg (cb (p' j) i) l = (∑ l, G (r, l) * sg (cb (p' j) i) l) / √(p' j : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by rw [Xc_apply_Gof, div_mul_eq_mul_div]
      rw [this, Xc_apply_Gof, div_mul_div_comm, Real.mul_self_sqrt hp0.le]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Ev, hE]
    rw [PhiR_shell_one1 hn, h1]
    refine and_congr ?_ (forall_congr' fun k => ?_)
    · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hs01.1.le, mul_div_assoc', div_le_iff₀ hp0]
      constructor
      · intro h; exact le_of_mul_le_mul_left (by linarith) hn0
      · intro h; have := mul_le_mul_of_nonneg_left h hn0.le; linarith
    · rw [h2, div_le_iff₀ hp0]
  have hreal : ∀ j {A : Set (Fin (n' j) × Fin (p' j) → ℝ)}, MeasurableSet A → (gam (n' j) (p' j) 1).real (Gof ⁻¹' A) = (gaussV (E := Fin (n' j) × Fin (p' j)) 1).real A :=
    fun j A hA => measurePreserving_Gof.measureReal_preimage hA.nullMeasurableSet
  set SL := fun j => shell (n' j) one1 with hSL
  have hN : ∀ j, NnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) = 2 ^ p' j * P1 j := fun j => by
    have h1 : ∀ i, (gam (n' j) (p' j) 1).real {ω | PhiR (shell (n' j) one1) (fun _ _ => 0) (cubeCode (p' j) i) (Xc ω * cubeCode (p' j) i) ≤ √s * n' j ∧ Xc ω ∈ E j i} = P1 j := fun i => by
      rw [hset, hreal j (measurableSet_Ev s θ _), ev_one]
    rw [NnE, Finset.sum_congr rfl fun i _ => h1 i]
    simp
  have hSn : ∀ j, SnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) = 2 ^ p' j * ∑ b : Fin (p' j) → Bool,
      (gaussV (E := Fin (n' j) × Fin (p' j)) 1).real (Ev (n' j) (p' j) s θ (fun _ => 1) ∩ Ev (n' j) (p' j) s θ (sg b)) := fun j => by
    set f : (Fin (p' j) → Bool) → ℝ := fun b => (gaussV (E := Fin (n' j) × Fin (p' j)) 1).real (Ev (n' j) (p' j) s θ (fun _ => 1) ∩ Ev (n' j) (p' j) s θ (sg b)) with hf
    have h1 : ∀ i i', (gam (n' j) (p' j) 1).real {ω | PhiR (shell (n' j) one1) (fun _ _ => 0) (cubeCode (p' j) i) (Xc ω * cubeCode (p' j) i) ≤ √s * n' j ∧ Xc ω ∈ E j i ∧
        PhiR (shell (n' j) one1) (fun _ _ => 0) (cubeCode (p' j) i') (Xc ω * cubeCode (p' j) i') ≤ √s * n' j ∧ Xc ω ∈ E j i'} = f fun k => cb (p' j) i k == cb (p' j) i' k := fun i i' => by
      have h2 : {ω : Noise (n' j) (p' j) 1 → ℝ | PhiR (shell (n' j) one1) (fun _ _ => 0) (cubeCode (p' j) i) (Xc ω * cubeCode (p' j) i) ≤ √s * n' j ∧ Xc ω ∈ E j i ∧
        PhiR (shell (n' j) one1) (fun _ _ => 0) (cubeCode (p' j) i') (Xc ω * cubeCode (p' j) i') ≤ √s * n' j ∧ Xc ω ∈ E j i'} =
          Gof ⁻¹' (Ev (n' j) (p' j) s θ (sg (cb (p' j) i)) ∩ Ev (n' j) (p' j) s θ (sg (cb (p' j) i'))) := by
        rw [Set.preimage_inter, ← hset, ← hset]; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
      rw [h2, hreal j ((measurableSet_Ev s θ _).inter (measurableSet_Ev s θ _)), ev_pair]
    have h3 : ∀ b : Fin (p' j) → Bool, ∑ b' : Fin (p' j) → Bool, f (fun k => b k == b' k) = ∑ b', f b' := fun b => by
      have hinv : Function.Involutive fun (b' : Fin (p' j) → Bool) k => b k == b' k := fun b' => by
        funext k; change (b k == (b k == b' k)) = b' k; cases b k <;> cases b' k <;> rfl
      exact Equiv.sum_comp hinv.toPerm f
    rw [SnE, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => h1 i i']
    have h4 : ∀ i, ∑ i', f (fun k => cb (p' j) i k == cb (p' j) i' k) = ∑ b', f b' := fun i => by
      rw [← h3 (cb (p' j) i)]
      exact Equiv.sum_comp (Fintype.equivFin (Fin (p' j) → Bool)).symm fun b' => f fun k => cb (p' j) i k == b' k
    rw [Finset.sum_congr rfl fun i _ => h4 i]
    simp
  -- the ratio is at least one
  have hratio1 : ∀ j, 1 ≤ SnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) / NnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) ^ 2 := fun j => by
    have hNpos : 0 < NnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) := by rw [hN]; have := hP1pos j; positivity
    rw [le_div_iff₀ (by positivity), one_mul]
    set γ := gam (n' j) (p' j) 1
    set A : Fin (Fintype.card (Fin (p' j) → Bool)) → Set (Noise (n' j) (p' j) 1 → ℝ) := fun i => Gof ⁻¹' Ev (n' j) (p' j) s θ (sg (cb (p' j) i)) with hA
    have hAm : ∀ i, MeasurableSet (A i) := fun i => measurePreserving_Gof.measurable (measurableSet_Ev s θ _)
    set g : (Noise (n' j) (p' j) 1 → ℝ) → ℝ := fun ω => ∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω with hg
    have hgm : Measurable g := Finset.measurable_sum _ fun i _ => measurable_const.indicator (hAm i)
    have hgb : ∀ ω, |g ω| ≤ Fintype.card (Fin (p' j) → Bool) := fun ω => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp))
      by_cases hω : ω ∈ A i
      · rw [Set.indicator_of_mem hω]; simp
      · rw [Set.indicator_of_notMem hω]; simp
    have hgL : MemLp g 2 γ := MemLp.of_bound hgm.aestronglyMeasurable _ (ae_of_all _ hgb)
    have hvar := variance_nonneg g γ
    rw [variance_eq_sub hgL] at hvar
    have e1 : ∫ ω, g ω ∂γ = NnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) := by
      rw [hg, integral_finsetSum _ fun i _ => (integrable_const _).indicator (hAm i), NnE]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_indicator_const _ (hAm i), smul_eq_mul, mul_one, hset]
    have e2 : ∫ ω, (g ^ 2) ω ∂γ = SnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) := by
      have e3 : ∀ ω, (g ^ 2) ω = ∑ i, ∑ i', (A i ∩ A i').indicator (fun _ => (1 : ℝ)) ω := fun ω => by
        rw [Pi.pow_apply, pow_two, hg, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        by_cases a1 : ω ∈ A i <;> by_cases a2 : ω ∈ A i' <;> simp [a1, a2]
      simp_rw [e3]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => (integrable_const _).indicator ((hAm i).inter (hAm i')), SnE]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun i' _ => (integrable_const _).indicator ((hAm i).inter (hAm i'))]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [integral_indicator_const _ ((hAm i).inter (hAm i')), smul_eq_mul, mul_one]
      congr 1
      rw [hA]; simp only; rw [← hset, ← hset]; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
    rw [e1, e2] at hvar; linarith
  have hlim : Tendsto (fun j => log (SnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) /
      NnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) ^ 2) / n' j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    set ε := e * α / 16 with hε
    have hε0 : 0 < ε := by positivity
    have hlogp : Tendsto (fun q : ℕ => log (2 * ((q : ℝ) + 1)) / q) atTop (𝓝 0) := by
      have h1 : Tendsto (fun q : ℕ => log ((q : ℝ) + 1) / ((q : ℝ) + 1)) atTop (𝓝 0) := by
        have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        exact h.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun q : ℕ => log 2 / (q : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h3 := h2.add (h1.const_mul 2)
      rw [mul_zero, add_zero] at h3
      refine squeeze_zero' (Eventually.of_forall fun q => ?_) ?_ h3
      · exact div_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
                                              linarith)) (Nat.cast_nonneg q)
      · filter_upwards [eventually_ge_atTop 1] with q hq
        have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        rw [Real.log_mul two_ne_zero (by positivity), add_div]
        refine add_le_add le_rfl ?_
        have hl : 0 ≤ log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
        rw [div_le_iff₀ (by linarith), mul_assoc, div_mul_eq_mul_div, mul_div_assoc']
        rw [le_div_iff₀ (by linarith)]; nlinarith
    filter_upwards [fm_lb hs' hα hs01.1 hθ hε0, pair_all (θ := θ) hs' hα hs01.1.le hε0 hE2,
      (hlogp.comp hs'.tend).eventually (gt_mem_nhds hε0), hs'.ratio.eventually (lt_mem_nhds (show α / 2 < α by linarith))] with j h1 h2 h3 h4
    have hp := (hs'.pos j).2
    have hn := (hs'.pos j).1
    have hp0 : (0 : ℝ) < p' j := Nat.cast_pos.2 hp
    have hn0 : (0 : ℝ) < n' j := Nat.cast_pos.2 hn
    have hr1 := hratio1 j
    have hlog0 := Real.log_nonneg hr1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog0 hn0.le), div_lt_iff₀ hn0]
    have hP := hP1pos j
    have hsum : ∑ b : Fin (p' j) → Bool, (gaussV (E := Fin (n' j) × Fin (p' j)) 1).real (Ev (n' j) (p' j) s θ (fun _ => 1) ∩ Ev (n' j) (p' j) s θ (sg b)) ≤
        (p' j + 1) * (exp (p' j * (-(2 * F) + ε + log 2)) + P1 j * exp (p' j * ε)) := by
      refine (Finset.sum_le_sum fun b _ => h2 b).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_weights hp) (by positivity)
    have hpow : (2 : ℝ) ^ p' j = exp (p' j * log 2) := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    have h5 : SnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) / NnE (SL j) (cubeCode (p' j)) (fun _ _ => 0) (E j) (√s * n' j) ^ 2 ≤
        2 * (p' j + 1) * exp (p' j * (3 * ε)) := by
      rw [hSn, hN, div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
      have h1' : exp (-(p' j * (F + ε))) ≤ P1 j := h1
      have a1 : exp (p' j * (-(2 * F) + ε + log 2)) ≤ exp (p' j * (3 * ε)) * (2 ^ p' j * P1 j ^ 2) := by
        rw [hpow]
        have : exp (-(p' j * (F + ε))) ^ 2 ≤ P1 j ^ 2 := pow_le_pow_left₀ (exp_pos _).le h1' 2
        calc _ = exp (p' j * (3 * ε)) * (exp (p' j * log 2) * exp (-(p' j * (F + ε))) ^ 2) := by
              rw [← Real.exp_natCast_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
          _ ≤ _ := by gcongr
      have a2 : P1 j * exp (p' j * ε) ≤ exp (p' j * (3 * ε)) * (2 ^ p' j * P1 j ^ 2) := by
        rw [hpow]
        have h6 : exp (p' j * ε) ≤ exp (p' j * (3 * ε)) * (exp (p' j * log 2) * exp (-(p' j * (F + ε)))) := by
          rw [← exp_add, ← exp_add]; refine exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hF1.le hp0.le
          have := mul_pos hp0 hε0
          linarith
        calc _ ≤ P1 j * (exp (p' j * (3 * ε)) * (exp (p' j * log 2) * exp (-(p' j * (F + ε))))) := mul_le_mul_of_nonneg_left h6 hP.le
          _ ≤ P1 j * (exp (p' j * (3 * ε)) * (exp (p' j * log 2) * P1 j)) := by gcongr
          _ = _ := by ring
      calc (2 : ℝ) ^ p' j * ((p' j + 1) * (exp (p' j * (-(2 * F) + ε + log 2)) + P1 j * exp (p' j * ε)))
          ≤ 2 ^ p' j * ((p' j + 1) * (exp (p' j * (3 * ε)) * (2 ^ p' j * P1 j ^ 2) + exp (p' j * (3 * ε)) * (2 ^ p' j * P1 j ^ 2))) := by gcongr
        _ = _ := by ring
    have h6 := Real.log_le_log (by linarith) h5
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp] at h6
    have h7 : log (2 * ((p' j : ℝ) + 1)) < ε * p' j := by
      have h3' : log (2 * ((p' j : ℝ) + 1)) / p' j < ε := h3
      rwa [div_lt_iff₀ hp0] at h3'
    have h8 : α / 2 * p' j < n' j := by rwa [lt_div_iff₀ hp0] at h4
    have h9 : ε * p' j * 4 < e * n' j := by
      have h10 := mul_lt_mul_of_pos_left h8 he
      have h11 := mul_pos (mul_pos he hα) hp0
      rw [hε]; linarith
    linarith
  have hseq : SecMomSeq 1 α one1 one1 n' p' (fun j => Fintype.card (Fin (p' j) → Bool)) SL (fun j => cubeCode (p' j)) (fun _ _ _ => 0) :=
    { hα := hα
      sizes := hs'
      setting := fun j => secMomSetting_code (hs'.pos j).1 (hs'.pos j).2 Fintype.card_pos _ (cubeCode_mem_shell _) }
  obtain ⟨r1, r2⟩ := cor_restricted hseq E hEm (√s) (fun j => by rw [hN]; have := hP1pos j; positivity) hlim
  constructor
  · intro ε hε
    obtain ⟨J', hJ'⟩ := eventually_atTop.1 (r1 ε hε)
    filter_upwards [eventually_ge_atTop (J' + J)] with j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + J := ⟨j - J, by omega⟩
    exact hJ' i (by omega)
  · intro η hη
    have h := r2 η hη
    exact (tendsto_add_atTop_iff_nat (f := fun j => (gam (n j) (p j) 1).real {ω | (√s + η) * n j ≤ cubeV1 (n j) (p j) ω}) J).1 h

end GaussianComparison.Limit
