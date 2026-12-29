/-
Paper III, `prop:cubesm`, Step 6: the uniform pair bound, by covering the compact set of overlaps and Gram matrices.
-/
import GaussianComparison.Limit.CubeSMPair

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open GaussianComparison.Static

noncomputable section

namespace GaussianComparison.Limit

namespace CubeSM

lemma posDef_two {x y z : ℝ} (hx : 0 < x) (hd : 0 < x * z - y ^ 2) : (!![x, y; y, z] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : 0 < x * (v 0 * (x * v 0 + y * v 1) + v 1 * (y * v 0 + z * v 1)) := by
      have e : x * (v 0 * (x * v 0 + y * v 1) + v 1 * (y * v 0 + z * v 1)) = (x * v 0 + y * v 1) ^ 2 + (x * z - y ^ 2) * v 1 ^ 2 := by ring
      rw [e]
      by_cases h : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> simp [h0, h])
        rw [h]; simp only [mul_zero, add_zero]; positivity
      · have := pow_pos (abs_pos.2 h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (x * v 0 + y * v 1), mul_pos hd this]
    exact (pos_iff_pos_of_mul_pos h1).1 hx

lemma quad_nonneg {U W C A B : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W) (hC : C ^ 2 ≤ U * W) : 0 ≤ U * A ^ 2 + W * B ^ 2 + 2 * C * (A * B) := by
  rcases eq_or_lt_of_le hU with h | h
  · have : C = 0 := by rw [← h, zero_mul] at hC; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hC (sq_nonneg _))
    rw [← h, this]; have := mul_nonneg hW (sq_nonneg B); linarith
  · by_contra hcon
    have h1 : U * (U * A ^ 2 + W * B ^ 2 + 2 * C * (A * B)) = (U * A + C * B) ^ 2 + (U * W - C ^ 2) * B ^ 2 := by ring
    have h2 := mul_neg_of_pos_of_neg h (not_le.1 hcon)
    have h3 := mul_nonneg (sub_nonneg.2 hC) (sq_nonneg B)
    nlinarith [sq_nonneg (U * A + C * B)]

lemma psd_MA {r U W C : ℝ} (hr : 0 ≤ r) (hU : 0 ≤ U) (hW : 0 ≤ W) (hC : C ^ 2 ≤ U * W) : (r • MA U W C).PosSemidef := by
  refine Matrix.PosSemidef.smul (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_) hr
  · ext i j; fin_cases i <;> fin_cases j <;> simp [MA]
  · simp only [MA, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := quad_nonneg (A := v 0 + v 1) (B := v 0 - v 1) hU hW hC
    linarith

lemma psd_MD {r U W C : ℝ} (hr : 0 ≤ r) (hU : 0 ≤ U) (hW : 0 ≤ W) (hC : C ^ 2 ≤ U * W) : (r • MD U W C).PosSemidef := by
  refine Matrix.PosSemidef.smul (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_) hr
  · ext i j; fin_cases i <;> fin_cases j <;> simp [MD]
  · simp only [MD, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := quad_nonneg (A := v 0 - v 1) (B := v 0 + v 1) hU hW hC
    linarith

lemma pd_MA {r U W C : ℝ} (hr : 0 < r) (hU : 0 < U) (hW : 0 < W) (hC : C ^ 2 < U * W) : (r • MA U W C).PosDef := by
  refine Matrix.PosDef.smul (posDef_two ?_ ?_) hr
  · by_contra h
    nlinarith [sq_nonneg (U - W), sq_nonneg (U + W + 2 * C), mul_pos hU hW]
  · nlinarith

lemma pd_MD {r U W C : ℝ} (hr : 0 < r) (hU : 0 < U) (hW : 0 < W) (hC : C ^ 2 < U * W) : (r • MD U W C).PosDef := by
  refine Matrix.PosDef.smul (posDef_two ?_ ?_) hr
  · by_contra h
    nlinarith [sq_nonneg (U - W), sq_nonneg (U + W + 2 * C), mul_pos hU hW]
  · nlinarith

lemma Jcube_nonneg {a d U W C : ℝ} (ha : 0 < a) (hd : 0 < d) (hU : 0 < U) (hW : 0 < W) (hC : C ^ 2 < U * W) : 0 ≤ Jcube a d U W C := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < U / a by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < W / d by positivity)
  have h3 : log ((U * W - C ^ 2) / (a * d)) ≤ log (U / a) + log (W / d) := by
    rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_comm]
    exact Real.log_le_log (div_pos (by linarith) (by positivity)) (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity))
  rw [Jcube]; linarith

/-- The objective of `F₂`. -/
def Obj (α θ q : ℝ) (g : ℝ × ℝ × ℝ) : ℝ :=
  α * Jcube ((1 + q) / 2) ((1 - q) / 2) g.1 g.2.1 g.2.2 +
    (1 + q) / 2 * Kcube (α • MA g.1 g.2.1 g.2.2) (tA α ((1 + q) / 2) θ g) +
    (1 - q) / 2 * Kcube (α • MD g.1 g.2.1 g.2.2) (tD α ((1 - q) / 2) θ g)

lemma continuous_Ibin_aux : ContinuousOn Ibin (Set.Ioo (-1) 1) := by
  have h1 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (1 + x) ≠ 0 := fun x hx => (show (0 : ℝ) < 1 + x by have := hx.1; linarith).ne'
  have h2 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (1 - x) ≠ 0 := fun x hx => (show (0 : ℝ) < 1 - x by have := hx.2; linarith).ne'
  unfold Ibin
  exact ((continuousOn_const.add continuousOn_id).div_const _ |>.mul ((continuousOn_const.add continuousOn_id).log h1)).add
    ((continuousOn_const.sub continuousOn_id).div_const _ |>.mul ((continuousOn_const.sub continuousOn_id).log h2))

lemma continuousAt_Ibin {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : ContinuousAt Ibin q :=
  continuous_Ibin_aux.continuousAt (Ioo_mem_nhds (by linarith) h1)

/-- The hypothesis of `prop:cubesm` at every point, including `q = 0`. -/
lemma obj_ge {α s θ : ℝ} (hα : 0 < α) (hE2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ E2cube α q s θ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {g : ℝ × ℝ × ℝ} (hU : 0 < g.1) (hW : 0 < g.2.1) (hC : g.2.2 ^ 2 < g.1 * g.2.1) (hS1 : g.1 + g.2.1 + 2 * g.2.2 ≤ s)
    (hS2 : g.1 + g.2.1 - 2 * g.2.2 ≤ s) (hA : ∀ i, 0 < tA α ((1 + q) / 2) θ g i) (hD : ∀ i, 0 < tD α ((1 - q) / 2) θ g i) :
    2 * F1cube α s θ - Ibin q ≤ Obj α θ q g := by
  have hpos : ∀ q ∈ Set.Ioo (0 : ℝ) 1, (∀ i, 0 < tA α ((1 + q) / 2) θ g i) → (∀ i, 0 < tD α ((1 - q) / 2) θ g i) →
      2 * F1cube α s θ - Ibin q ≤ Obj α θ q g := fun q hq hA hD => by
    have h1 := hE2 q hq
    have h2 : F2cube α q s θ ≤ Obj α θ q g := by
      refine csInf_le ⟨0, ?_⟩ ⟨g.1, g.2.1, g.2.2, hU, hW, hC, hS1, hS2, hA, hD, rfl⟩
      rintro _ ⟨U, W, C, h1, h2, h3, h4, h5, h6, h7, rfl⟩
      have a0 : 0 < (1 + q) / 2 := by linarith [hq.1]
      have d0 : 0 < (1 - q) / 2 := by linarith [hq.2]
      have k1 := Kcube_nonneg (pd_MA hα h1 h2 h3) h6
      have k2 := Kcube_nonneg (pd_MD hα h1 h2 h3) h7
      have k3 := Jcube_nonneg a0 d0 h1 h2 h3
      positivity
    rw [E2cube] at h1; linarith
  rcases eq_or_lt_of_le hq0 with h0 | h0
  · subst h0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set c := exp (-(ε / 2)) with hc
    have hc0 : 0 < c := exp_pos _
    have hc1 : c < 1 := (Real.exp_lt_exp.2 (show -(ε / 2) < 0 by linarith)).trans_eq Real.exp_zero
    have hlog : log c = -(ε / 2) := Real.log_exp _
    set KA := Kcube (α • MA g.1 g.2.1 g.2.2) (tA α ((1 + 0) / 2) θ g)
    set KD := Kcube (α • MD g.1 g.2.1 g.2.2) (tD α ((1 - 0) / 2) θ g)
    have hca : ContinuousAt (fun q : ℝ => (1 + q) / 2) 0 := by fun_prop
    have hcd : ContinuousAt (fun q : ℝ => (1 - q) / 2) 0 := by fun_prop
    have hJ : ContinuousAt (fun q : ℝ => Jcube ((1 + q) / 2) ((1 - q) / 2) g.1 g.2.1 g.2.2) 0 := by
      unfold Jcube
      have n1 : ((1 + (0 : ℝ)) / 2) ≠ 0 := by norm_num
      have n2 : ((1 - (0 : ℝ)) / 2) ≠ 0 := by norm_num
      have n3 : ((1 + (0 : ℝ)) / 2) * ((1 - 0) / 2) ≠ 0 := mul_ne_zero n1 n2
      have n4 : (g.1 * g.2.1 - g.2.2 ^ 2) / ((1 + (0 : ℝ)) / 2 * ((1 - 0) / 2)) ≠ 0 := div_ne_zero (by linarith) n3
      exact continuousAt_const.mul ((((continuousAt_const.div hca n1).add (continuousAt_const.div hcd n2)).sub continuousAt_const).sub
        ((continuousAt_const.div (hca.mul hcd) n3).log n4))
    have hlimF : Tendsto (fun q : ℝ => Ibin q + (α * Jcube ((1 + q) / 2) ((1 - q) / 2) g.1 g.2.1 g.2.2 + (1 + q) / 2 * (KA - 2 * log c) +
        (1 - q) / 2 * (KD - 2 * log c))) (𝓝[>] 0) (𝓝 (Ibin 0 + (α * Jcube ((1 + 0) / 2) ((1 - 0) / 2) g.1 g.2.1 g.2.2 +
        (1 + 0) / 2 * (KA - 2 * log c) + (1 - 0) / 2 * (KD - 2 * log c)))) :=
      ((continuousAt_Ibin le_rfl one_pos).add (((continuousAt_const.mul hJ).add (hca.mul continuousAt_const)).add
        (hcd.mul continuousAt_const))).tendsto.mono_left nhdsWithin_le_nhds
    have htA : ∀ i, ∀ᶠ q in 𝓝[>] (0 : ℝ), c * tA α ((1 + 0) / 2) θ g i < tA α ((1 + q) / 2) θ g i := fun i => by
      have h : ContinuousAt (fun q : ℝ => tA α ((1 + q) / 2) θ g i) 0 :=
        continuousAt_const.sub ((continuousAt_const.div hca (by norm_num)).mul continuousAt_const)
      exact (h.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by have := hA i; nlinarith))
    have htD : ∀ i, ∀ᶠ q in 𝓝[>] (0 : ℝ), c * tD α ((1 - 0) / 2) θ g i < tD α ((1 - q) / 2) θ g i := fun i => by
      have h : ContinuousAt (fun q : ℝ => tD α ((1 - q) / 2) θ g i) 0 :=
        continuousAt_const.sub ((continuousAt_const.div hcd (by norm_num)).mul continuousAt_const)
      exact (h.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by have := hD i; nlinarith))
    have h3 : 2 * F1cube α s θ ≤ Ibin 0 + (α * Jcube ((1 + 0) / 2) ((1 - 0) / 2) g.1 g.2.1 g.2.2 +
        (1 + 0) / 2 * (KA - 2 * log c) + (1 - 0) / 2 * (KD - 2 * log c)) := by
      refine ge_of_tendsto hlimF ?_
      filter_upwards [eventually_all.2 htA, eventually_all.2 htD, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q h1 h2 hq
      have pA : ∀ i, 0 < tA α ((1 + q) / 2) θ g i := fun i => (mul_pos hc0 (hA i)).trans (h1 i)
      have pD : ∀ i, 0 < tD α ((1 - q) / 2) θ g i := fun i => (mul_pos hc0 (hD i)).trans (h2 i)
      have h4 := hpos q hq pA pD
      have k1 : _ ≤ KA - 2 * log c := Kcube_scale (pd_MA hα hU hW hC) hA hc0 hc1.le fun i => (h1 i).le
      have k2 : _ ≤ KD - 2 * log c := Kcube_scale (pd_MD hα hU hW hC) hD hc0 hc1.le fun i => (h2 i).le
      have a0 : 0 < (1 + q) / 2 := by linarith [hq.1]
      have d0 : 0 < (1 - q) / 2 := by linarith [hq.2]
      have m1 := mul_le_mul_of_nonneg_left k1 a0.le
      have m2 := mul_le_mul_of_nonneg_left k2 d0.le
      rw [Obj] at h4; linarith
    have h5 : Obj α θ 0 g = α * Jcube ((1 + 0) / 2) ((1 - 0) / 2) g.1 g.2.1 g.2.2 + (1 + 0) / 2 * KA + (1 - 0) / 2 * KD := rfl
    rw [h5]; rw [hlog] at h3
    linarith
  · exact hpos q ⟨h0, hq1⟩ hA hD

/-- A sign vector with overlap `q` and block sizes `mA ≥ mD ≥ δ₀ p`. -/
structure Blk (p : ℕ) (σ : Fin p → ℝ) (δ0 q : ℝ) : Prop where
  sgn : ∀ j, σ j = 1 ∨ σ j = -1
  hA : (∑ k, if σ k = 1 then (1 : ℝ) else 0) = p * ((1 + q) / 2)
  hD : (∑ k, if σ k = -1 then (1 : ℝ) else 0) = p * ((1 - q) / 2)
  q0 : 0 ≤ q
  q1 : q ≤ 1 - 2 * δ0

set_option maxHeartbeats 3200000 in
/-- The local bound, from multipliers at one point. -/
lemma cell_bound {α s θ δ0 q0 : ℝ} {g0 : ℝ × ℝ × ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hδ : 0 < δ0) (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1 - 2 * δ0)
    (hg0 : g0 ∈ GramS s) {lA lD : Fin 2 → ℝ} {kA kD : ℝ}
    (hkA : phi (α • MA g0.1 g0.2.1 g0.2.2) lA (tA α ((1 + q0) / 2) θ g0) < exp kA)
    (hkD : phi (α • MD g0.1 g0.2.1 g0.2.2) lD (tD α ((1 - q0) / 2) θ g0) < exp kD)
    {U1 W1 C1 T1 R : ℝ} (hU1 : 0 < U1) (hW1 : 0 < W1) (hC1 : 0 < U1 * W1 - C1 ^ 2)
    (hT1 : (W1 * g0.1 + U1 * g0.2.1 - 2 * C1 * g0.2.2) / (U1 * W1 - C1 ^ 2) - g0.1 / ((1 + q0) / 2) - g0.2.1 / ((1 - q0) / 2) < T1)
    (hR : (1 + q0) / 2 * kA + (1 - q0) / 2 * kD + α / 2 * (T1 - log ((1 + q0) / 2 * ((1 - q0) / 2) / (U1 * W1 - C1 ^ 2))) - Ibin q0 < R) :
    ∃ O : Set (ℝ × ℝ × ℝ × ℝ), IsOpen O ∧ (q0, g0) ∈ O ∧ ∃ ρ > 0, ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, 0 < n → |(n : ℝ) / p - α| < ρ →
      ∀ (σ : Fin p → ℝ) (q : ℝ), Blk p σ δ0 q → (gaussV (E := Fin n × Fin p) 1).real {G | G ∈ Ev n p s θ (fun _ => 1) ∧ G ∈ Ev n p s θ σ ∧
        (gU σ G, gW σ G, gC σ G) ∈ {g | (q, g) ∈ O}} ≤ exp (p * (R + Ibin q)) := by
  obtain ⟨hU0, hW0, hC0, hS1, hS2⟩ := hg0
  set Δ1 := U1 * W1 - C1 ^ 2 with hΔ
  have a0 : 0 < (1 + q0) / 2 := by linarith
  have d0 : 0 < (1 - q0) / 2 := by linarith
  have hlogA := Real.log_exp kA
  -- slack in the field bounds
  obtain ⟨xA, hxA0, hxA⟩ : ∃ x > 0, exp x * (phi (α • MA g0.1 g0.2.1 g0.2.2) lA (tA α ((1 + q0) / 2) θ g0) + x) < exp kA := by
    have h : ContinuousAt (fun x => exp x * (phi (α • MA g0.1 g0.2.1 g0.2.2) lA (tA α ((1 + q0) / 2) θ g0) + x)) 0 := by fun_prop
    have h2 := (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds (by simpa using hkA))
    obtain ⟨x, hx, hx0⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨x, hx0, hx⟩
  obtain ⟨xD, hxD0, hxD⟩ : ∃ x > 0, exp x * (phi (α • MD g0.1 g0.2.1 g0.2.2) lD (tD α ((1 - q0) / 2) θ g0) + x) < exp kD := by
    have h : ContinuousAt (fun x => exp x * (phi (α • MD g0.1 g0.2.1 g0.2.2) lD (tD α ((1 - q0) / 2) θ g0) + x)) 0 := by fun_prop
    have h2 := (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds (by simpa using hkD))
    obtain ⟨x, hx, hx0⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨x, hx0, hx⟩
  obtain ⟨δA, hδA, huA⟩ := phi_usc (psd_MA hα.le hU0 hW0 hC0) lA (tA α ((1 + q0) / 2) θ g0) hxA0
  obtain ⟨δD, hδD, huD⟩ := phi_usc (psd_MD hα.le hU0 hW0 hC0) lD (tD α ((1 - q0) / 2) θ g0) hxD0
  set η := min (min (δA / 2) (δD / 2)) (min (xA / (|lA 0| + |lA 1| + 1)) (xD / (|lD 0| + |lD 1| + 1))) with hη
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ δA / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ δD / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η * (|lA 0| + |lA 1|) ≤ xA := by
    have h : η ≤ xA / (|lA 0| + |lA 1| + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hη4 : η * (|lD 0| + |lD 1|) ≤ xD := by
    have h : η ≤ xD / (|lD 0| + |lD 1| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  -- everything as eventual statements in `(r, q, g)` near `(α, q0, g0)`
  set z0 : ℝ × ℝ × ℝ × ℝ × ℝ := (α, q0, g0) with hz0
  have ca : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => (1 + z.2.1) / 2) z0 := by fun_prop
  have cd : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => (1 - z.2.1) / 2) z0 := by fun_prop
  have cr : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.1) z0 := by fun_prop
  have cU : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.2.2.1) z0 := by fun_prop
  have cW : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.2.2.2.1) z0 := by fun_prop
  have cC : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.2.2.2.2) z0 := by fun_prop
  have cMA : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.1 • MA z.2.2.1 z.2.2.2.1 z.2.2.2.2) z0 := by
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [MA] <;> fun_prop
  have cMD : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.1 • MD z.2.2.1 z.2.2.2.1 z.2.2.2.2) z0 := by
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [MD] <;> fun_prop
  have ctA : ∀ i, ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => tA z.1 ((1 + z.2.1) / 2) θ z.2.2 i) z0 := fun i => by
    refine continuousAt_const.sub ((cr.div ca a0.ne').mul ?_)
    fin_cases i
    · exact cU.add cC
    · exact cU.sub cC
  have ctD : ∀ i, ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => tD z.1 ((1 - z.2.1) / 2) θ z.2.2 i) z0 := fun i => by
    refine continuousAt_const.sub ((cr.div cd d0.ne').mul ?_)
    fin_cases i
    · exact cC.add cW
    · exact cW.sub cC
  have evA := cMA.tendsto.eventually (eventually_nhdsWithin_iff.1 huA)
  have evD := cMD.tendsto.eventually (eventually_nhdsWithin_iff.1 huD)
  have evtA : ∀ᶠ z in 𝓝 z0, ∀ i, tA z.1 ((1 + z.2.1) / 2) θ z.2.2 i < tA α ((1 + q0) / 2) θ g0 i + δA / 2 :=
    eventually_all.2 fun i => (ctA i).tendsto.eventually (gt_mem_nhds (by simp only [hz0]; linarith))
  have evtD : ∀ᶠ z in 𝓝 z0, ∀ i, tD z.1 ((1 - z.2.1) / 2) θ z.2.2 i < tD α ((1 - q0) / 2) θ g0 i + δD / 2 :=
    eventually_all.2 fun i => (ctD i).tendsto.eventually (gt_mem_nhds (by simp only [hz0]; linarith))
  have evT : ∀ᶠ z in 𝓝 z0, (W1 * z.2.2.1 + U1 * z.2.2.2.1 - 2 * C1 * z.2.2.2.2) / Δ1 - z.2.2.1 / ((1 + z.2.1) / 2) - z.2.2.2.1 / ((1 - z.2.1) / 2) < T1 :=
    ((((((continuousAt_const.mul cU).add (continuousAt_const.mul cW)).sub (continuousAt_const.mul cC)).div_const _).sub
      (cU.div ca a0.ne')).sub (cW.div cd d0.ne')).tendsto.eventually (gt_mem_nhds hT1)
  obtain ⟨R', hR'1, hR'2⟩ := exists_between hR
  have hadΔ : (1 + q0) / 2 * ((1 - q0) / 2) / Δ1 ≠ 0 := (div_pos (mul_pos a0 d0) hC1).ne'
  have cI : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => Ibin z.2.1) z0 :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ × ℝ × ℝ × ℝ => z.2.1) (continuousAt_Ibin hq0 (by linarith)) (by fun_prop)
  have evR : ∀ᶠ z in 𝓝 z0, (1 + z.2.1) / 2 * kA + (1 - z.2.1) / 2 * kD + z.1 / 2 * (T1 - log ((1 + z.2.1) / 2 * ((1 - z.2.1) / 2) / Δ1)) - Ibin z.2.1 < R' :=
    ((((ca.mul continuousAt_const).add (cd.mul continuousAt_const)).add ((cr.div_const _).mul (continuousAt_const.sub
      (((ca.mul cd).div_const _).log hadΔ)))).sub cI).tendsto.eventually (gt_mem_nhds hR'1)
  have evr : ∀ᶠ z in 𝓝 z0, 0 < z.1 ∧ z.1 < α + 1 := (cr.tendsto.eventually (lt_mem_nhds hα)).and (cr.tendsto.eventually (gt_mem_nhds (by simp only [hz0]; linarith)))
  have evall := evA.and (evD.and (evtA.and (evtD.and (evT.and (evR.and evr)))))
  rw [hz0, nhds_prod_eq] at evall
  obtain ⟨pr1, hpr1, pr2, hpr2, hprod⟩ := eventually_prod_iff.1 evall
  obtain ⟨ρ, hρ, hρ1⟩ := Metric.eventually_nhds_iff.1 hpr1
  obtain ⟨O, hO1, hO2, hO3⟩ := eventually_nhds_iff.1 hpr2
  refine ⟨O, hO2, hO3, ρ, hρ, ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * (α + 1) * s / (δ0 * η ^ 2)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (log 2 / (R - R'))] with p hp hpc hpl n hn hr σ q hσ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hr1 : pr1 ((n : ℝ) / p) := hρ1 (by rw [Real.dist_eq]; exact hr)
  have a1 : 0 < (1 + q) / 2 := by linarith [hσ.q0]
  have d1 : δ0 ≤ (1 - q) / 2 := by linarith [hσ.q1]
  have d1' : 0 < (1 - q) / 2 := by linarith
  have a2 : δ0 ≤ (1 + q) / 2 := by linarith [hσ.q0, hσ.q1]
  by_cases hOne : ∃ g, (q, g) ∈ O
  swap
  · push Not at hOne
    have h0 := measureReal_mono (μ := gaussV (E := Fin n × Fin p) 1) (show {G : Fin n × Fin p → ℝ | G ∈ Ev n p s θ (fun _ => 1) ∧
      G ∈ Ev n p s θ σ ∧ (gU σ G, gW σ G, gC σ G) ∈ {g | (q, g) ∈ O}} ⊆ ∅ from fun G hG => hOne _ hG.2.2) (measure_ne_top _ _)
    rw [measureReal_empty] at h0; exact h0.trans (exp_pos _).le
  obtain ⟨g1, hg1⟩ := hOne
  have hz1 := hprod hr1 (hO1 (q, g1) hg1)
  obtain ⟨-, -, -, -, -, hRq, hrpos, hr2⟩ := hz1
  simp only at hRq hrpos hr2
  set a := (1 + q) / 2 with ha
  set d := (1 - q) / 2 with hd
  have had : 0 < a * d := mul_pos a1 d1'
  have hch : ∀ m, δ0 ≤ m → 8 * ((n : ℝ) / p) * s / (p * m) ≤ η ^ 2 := fun m hm => by
    have hm0 : 0 < m := hδ.trans_le hm
    rw [div_le_iff₀ (by positivity)] at hpc
    rw [div_le_iff₀ (by positivity)]
    have h1 : 8 * ((n : ℝ) / p) * s ≤ 8 * (α + 1) * s := by gcongr
    have h2 : (p : ℝ) * (δ0 * η ^ 2) ≤ η ^ 2 * (p * m) := by
      have := mul_le_mul_of_nonneg_left hm (show 0 ≤ (p : ℝ) * η ^ 2 by positivity); linarith
    linarith
  have hNm : MeasurableSet {g : ℝ × ℝ × ℝ | (q, g) ∈ O} := (hO2.preimage (by fun_prop : Continuous fun g : ℝ × ℝ × ℝ => (q, g))).measurableSet
  have hsq : √(a * d) * √(a * d) = a * d := Real.mul_self_sqrt had.le
  have hsqpos : 0 < √(a * d) := Real.sqrt_pos.2 had
  have hdet : a * W1 / Δ1 * (d * U1 / Δ1) - (-(√(a * d) * C1 / Δ1)) ^ 2 = a * d / Δ1 := by
    have : (-(√(a * d) * C1 / Δ1)) ^ 2 = a * d * C1 ^ 2 / Δ1 ^ 2 := by
      rw [neg_sq, div_pow, mul_pow, pow_two, hsq]
    rw [this]; field_simp; rw [hΔ]; ring
  have hsqp : √((p : ℝ) * a * (p * d)) = p * √(a * d) := by
    rw [show (p : ℝ) * a * (p * d) = p ^ 2 * (a * d) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
  have h := pair_cell (n := n) (p := p) hn hp hσ.sgn (mA := p * a) (mD := p * d) (s := s) (θ := θ) hσ.hA.symm hσ.hD.symm (by positivity) (by positivity) hs
    (N := {g | (q, g) ∈ O}) hNm (lA := lA) (lD := lD) (η := η) (kA := kA) (kD := kD) hη0 (hch a a2) (hch d d1) ?_ ?_
    (a := a * W1 / Δ1) (b := d * U1 / Δ1) (c := -(√(a * d) * C1 / Δ1)) (T := n * T1) (by positivity) (by rw [hdet]; positivity) ?_
  · refine h.trans ?_
    rw [hdet]
    have e1 : (√(a * d / Δ1))⁻¹ ^ n = exp (-(n / 2 * log (a * d / Δ1))) := by
      have hpos : 0 < a * d / Δ1 := div_pos had hC1
      rw [← Real.exp_log (inv_pos.2 (Real.sqrt_pos.2 hpos)), ← Real.exp_natCast_mul, Real.log_inv, Real.log_sqrt hpos.le]
      congr 1; ring
    rw [e1, ← exp_add, mul_assoc, ← exp_add, ← Real.exp_log two_pos, ← exp_add]
    refine exp_le_exp.2 ?_
    rw [Real.exp_log two_pos]
    have h1 : log 2 ≤ p * (R - R') := by rwa [div_le_iff₀ (by linarith)] at hpl
    have h2 := mul_le_mul_of_nonneg_left hRq.le hp0.le
    have e2 : (p : ℝ) * (a * kA + d * kD + n / p / 2 * (T1 - log (a * d / Δ1)) - Ibin q) =
        p * a * kA + p * d * kD + (n * T1 / 2 + -(n / 2 * log (a * d / Δ1))) - p * Ibin q := by field_simp; ring
    rw [e2] at h2; linarith
  · intro g hg hgS
    obtain ⟨hz1, -, hz3, -⟩ := hprod hr1 (hO1 (q, g) hg)
    obtain ⟨gU0, gW0, gC0, -, -⟩ := hgS
    have h1 := hz1 (psd_MA hrpos.le gU0 gW0 gC0) (fun t => tA (n / p) (p * a / p) θ g t + η) fun i => by
      rw [mul_div_cancel_left₀ _ hp0.ne']; have := hz3 i; simp only at this; linarith
    calc _ ≤ exp xA * (phi (α • MA g0.1 g0.2.1 g0.2.2) lA (tA α ((1 + q0) / 2) θ g0) + xA) :=
          mul_le_mul (exp_le_exp.2 hη3) h1 (phi_nonneg _ _ _) (exp_pos _).le
      _ ≤ _ := hxA.le
  · intro g hg hgS
    obtain ⟨-, hz2, -, hz4, -⟩ := hprod hr1 (hO1 (q, g) hg)
    obtain ⟨gU0, gW0, gC0, -, -⟩ := hgS
    have h1 := hz2 (psd_MD hrpos.le gU0 gW0 gC0) (fun t => tD (n / p) (p * d / p) θ g t + η) fun i => by
      rw [mul_div_cancel_left₀ _ hp0.ne']; have := hz4 i; simp only at this; linarith
    calc _ ≤ exp xD * (phi (α • MD g0.1 g0.2.1 g0.2.2) lD (tD α ((1 - q0) / 2) θ g0) + xD) :=
          mul_le_mul (exp_le_exp.2 hη4) h1 (phi_nonneg _ _ _) (exp_pos _).le
      _ ≤ _ := hxD.le
  · intro g hg hgS
    obtain ⟨-, -, -, -, hz5, -⟩ := hprod hr1 (hO1 (q, g) hg)
    simp only at hz5
    rw [hsqp]
    have e : (a * W1 / Δ1 - 1) * (n * p * g.1 / (p * a)) + (d * U1 / Δ1 - 1) * (n * p * g.2.1 / (p * d)) +
        2 * -(√(a * d) * C1 / Δ1) * (n * p * g.2.2 / (p * √(a * d))) =
        n * ((W1 * g.1 + U1 * g.2.1 - 2 * C1 * g.2.2) / Δ1 - g.1 / a - g.2.1 / d) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hz5.le hn0.le

/-- The local bound at every point of the compact set. -/
lemma point_bound {α s θ δ0 ε : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hδ : 0 < δ0) (hε : 0 < ε)
    (hE2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ E2cube α q s θ) {q0 : ℝ} (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1 - 2 * δ0)
    {g0 : ℝ × ℝ × ℝ} (hg0 : g0 ∈ GramS s) :
    ∃ O : Set (ℝ × ℝ × ℝ × ℝ), IsOpen O ∧ (q0, g0) ∈ O ∧ ∃ ρ > 0, ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, 0 < n → |(n : ℝ) / p - α| < ρ →
      ∀ (σ : Fin p → ℝ) (q : ℝ), Blk p σ δ0 q → (gaussV (E := Fin n × Fin p) 1).real {G | G ∈ Ev n p s θ (fun _ => 1) ∧ G ∈ Ev n p s θ σ ∧
        (gU σ G, gW σ G, gC σ G) ∈ {g | (q, g) ∈ O}} ≤ exp (p * (-(2 * F1cube α s θ) + ε + Ibin q)) := by
  obtain ⟨hU0, hW0, hC0, hS1, hS2⟩ := hg0
  have hg0 : g0 ∈ GramS s := ⟨hU0, hW0, hC0, hS1, hS2⟩
  have a0 : 0 < (1 + q0) / 2 := by linarith
  have d0 : 0 < (1 - q0) / 2 := by linarith
  have had := mul_pos a0 d0
  rcases eq_or_lt_of_le hC0 with hdeg | hnd
  · -- degenerate Gram matrix
    set L := 2 / α * (-(2 * F1cube α s θ) + ε + Ibin q0 - ε / 2) - 3 + log ((1 + q0) / 2 * ((1 - q0) / 2)) with hL
    have hcont : ContinuousAt (fun κ : ℝ => κ * (g0.1 + g0.2.1) + κ ^ 2) 0 := by fun_prop
    have h1 := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (gt_mem_nhds (show (0 : ℝ) * (g0.1 + g0.2.1) + 0 ^ 2 < exp L by simpa using exp_pos L))
    obtain ⟨κ, hκ, hκ0⟩ := (h1.and self_mem_nhdsWithin).exists
    have hκ0' : 0 < κ := hκ0
    have hΔ : (g0.1 + κ) * (g0.2.1 + κ) - g0.2.2 ^ 2 = κ * (g0.1 + g0.2.1) + κ ^ 2 := by rw [hdeg]; ring
    have hΔ0 : 0 < (g0.1 + κ) * (g0.2.1 + κ) - g0.2.2 ^ 2 := by rw [hΔ]; positivity
    have hφ : ∀ {S : Matrix (Fin 2) (Fin 2) ℝ} (c : Fin 2 → ℝ), S.PosSemidef → phi S 0 c < exp (ε / 4) := fun c hS =>
      (phi_zero_le hS c).trans_lt (Real.one_lt_exp_iff.2 (by positivity))
    refine cell_bound (lA := 0) (lD := 0) (kA := ε / 4) (kD := ε / 4) (U1 := g0.1 + κ) (W1 := g0.2.1 + κ) (C1 := g0.2.2) (T1 := 3)
      hα hs hδ hq0 hq1 hg0 (hφ _ (psd_MA hα.le hU0 hW0 hC0)) (hφ _ (psd_MD hα.le hU0 hW0 hC0)) (by positivity) (by positivity) hΔ0 ?_ ?_
    · have h2 : ((g0.2.1 + κ) * g0.1 + (g0.1 + κ) * g0.2.1 - 2 * g0.2.2 * g0.2.2) / ((g0.1 + κ) * (g0.2.1 + κ) - g0.2.2 ^ 2) ≤ 2 := by
        rw [div_le_iff₀ hΔ0]; nlinarith [mul_nonneg hκ0'.le (add_nonneg hU0 hW0), sq_nonneg κ]
      have h3 : 0 ≤ g0.1 / ((1 + q0) / 2) := div_nonneg hU0 a0.le
      have h4 : 0 ≤ g0.2.1 / ((1 - q0) / 2) := div_nonneg hW0 d0.le
      linarith
    · rw [Real.log_div had.ne' hΔ0.ne', hΔ]
      have h2 : log (κ * (g0.1 + g0.2.1) + κ ^ 2) < L := by
        rw [Real.log_lt_iff_lt_exp (by rw [← hΔ]; exact hΔ0)]; exact hκ
      have h3 := mul_lt_mul_of_pos_left h2 (half_pos hα)
      have h4 : α / 2 * L = (-(2 * F1cube α s θ) + ε + Ibin q0 - ε / 2) + α / 2 * (-3 + log ((1 + q0) / 2 * ((1 - q0) / 2))) := by
        rw [hL]; field_simp; ring
      rw [h4] at h3
      linarith
  · -- positive definite Gram matrix
    have hU : 0 < g0.1 := lt_of_le_of_ne hU0 fun h => by rw [← h, zero_mul] at hnd; exact absurd hnd (not_lt.2 (sq_nonneg _))
    have hW : 0 < g0.2.1 := lt_of_le_of_ne hW0 fun h => by rw [← h, mul_zero] at hnd; exact absurd hnd (not_lt.2 (sq_nonneg _))
    have hJ := Jcube_nonneg a0 d0 hU hW hnd
    have pA := pd_MA hα hU hW hnd
    have pD := pd_MD hα hU hW hnd
    set J := Jcube ((1 + q0) / 2) ((1 - q0) / 2) g0.1 g0.2.1 g0.2.2 with hJd
    -- the multipliers
    obtain ⟨lA, lD, hl⟩ : ∃ lA lD : Fin 2 → ℝ, 2 * F1cube α s θ - Ibin q0 - ε / 4 ≤ α * J +
        (1 + q0) / 2 * (-log (phi (α • MA g0.1 g0.2.1 g0.2.2) lA (tA α ((1 + q0) / 2) θ g0))) +
        (1 - q0) / 2 * (-log (phi (α • MD g0.1 g0.2.1 g0.2.2) lD (tD α ((1 - q0) / 2) θ g0))) := by
      have hzA : 0 ≤ -log (phi (α • MA g0.1 g0.2.1 g0.2.2) 0 (tA α ((1 + q0) / 2) θ g0)) := by
        have := Real.log_nonpos (phi_nonneg _ _ _) (phi_zero_le pA.posSemidef (tA α ((1 + q0) / 2) θ g0)); linarith
      have hzD : 0 ≤ -log (phi (α • MD g0.1 g0.2.1 g0.2.2) 0 (tD α ((1 - q0) / 2) θ g0)) := by
        have := Real.log_nonpos (phi_nonneg _ _ _) (phi_zero_le pD.posSemidef (tD α ((1 - q0) / 2) θ g0)); linarith
      have hbig : ∀ {S : Matrix (Fin 2) (Fin 2) ℝ} {c : Fin 2 → ℝ} {m : ℝ}, S.PosDef → 0 < m → (∃ i, c i ≤ 0) →
          ∃ l, 2 * F1cube α s θ - Ibin q0 - ε / 4 ≤ m * (-log (phi S l c)) := fun {S c m} hS hm ⟨i, hi⟩ => by
        obtain ⟨l, hl⟩ := phi_small hS hi (exp_pos (-((2 * F1cube α s θ - Ibin q0 - ε / 4) / m)))
        refine ⟨l, ?_⟩
        have h := Real.log_lt_log (phi_pos hS l c) hl
        rw [Real.log_exp] at h
        have h2 := mul_le_mul_of_nonneg_left (show (2 * F1cube α s θ - Ibin q0 - ε / 4) / m ≤ -log (phi S l c) by linarith) hm.le
        rwa [mul_div_cancel₀ _ hm.ne'] at h2
      by_cases hA : ∀ i, 0 < tA α ((1 + q0) / 2) θ g0 i
      swap
      · push Not at hA
        obtain ⟨l, hl⟩ := hbig pA a0 hA
        refine ⟨l, 0, ?_⟩
        have := mul_nonneg d0.le hzD; have := mul_nonneg hα.le hJ; linarith
      by_cases hD : ∀ i, 0 < tD α ((1 - q0) / 2) θ g0 i
      swap
      · push Not at hD
        obtain ⟨l, hl⟩ := hbig pD d0 hD
        refine ⟨0, l, ?_⟩
        have := mul_nonneg a0.le hzA; have := mul_nonneg hα.le hJ; linarith
      have h := obj_ge hα hE2 hq0 (by linarith) hU hW hnd hS1 hS2 hA hD
      rw [Obj, Kcube_eq pA, Kcube_eq pD] at h
      obtain ⟨_, ⟨lA, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (sub_lt_self (sSup (Set.range fun l =>
        -log (phi (α • MA g0.1 g0.2.1 g0.2.2) l (tA α ((1 + q0) / 2) θ g0)))) (show 0 < ε / 4 by positivity))
      obtain ⟨_, ⟨lD, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (sub_lt_self (sSup (Set.range fun l =>
        -log (phi (α • MD g0.1 g0.2.1 g0.2.2) l (tD α ((1 - q0) / 2) θ g0)))) (show 0 < ε / 4 by positivity))
      refine ⟨lA, lD, ?_⟩
      have m1 := mul_le_mul_of_nonneg_left h1.le a0.le
      have m2 := mul_le_mul_of_nonneg_left h2.le d0.le
      linarith
    have hexp : ∀ {x : ℝ}, 0 < x → x < exp (log x + ε / 4) := fun {x} hx => by
      rw [exp_add, exp_log hx]; exact lt_mul_of_one_lt_right hx (Real.one_lt_exp_iff.2 (by positivity))
    have hΔ0 : 0 < g0.1 * g0.2.1 - g0.2.2 ^ 2 := by linarith
    refine cell_bound (lA := lA) (lD := lD) (U1 := g0.1) (W1 := g0.2.1) (C1 := g0.2.2)
      (T1 := 2 - g0.1 / ((1 + q0) / 2) - g0.2.1 / ((1 - q0) / 2) + ε / (4 * α)) hα hs hδ hq0 hq1 hg0
      (hexp (phi_pos pA lA _)) (hexp (phi_pos pD lD _)) hU hW hΔ0 ?_ ?_
    · have h2 : (g0.2.1 * g0.1 + g0.1 * g0.2.1 - 2 * g0.2.2 * g0.2.2) / (g0.1 * g0.2.1 - g0.2.2 ^ 2) = 2 := by
        rw [div_eq_iff hΔ0.ne']; ring
      rw [h2]
      have : 0 < ε / (4 * α) := by positivity
      linarith
    · have hJ2 : α / 2 * (2 - g0.1 / ((1 + q0) / 2) - g0.2.1 / ((1 - q0) / 2) + ε / (4 * α) -
          log ((1 + q0) / 2 * ((1 - q0) / 2) / (g0.1 * g0.2.1 - g0.2.2 ^ 2))) = -(α * J) + ε / 8 := by
        rw [hJd, Jcube, Real.log_div had.ne' hΔ0.ne', Real.log_div hΔ0.ne' had.ne']
        have : α / 2 * (ε / (4 * α)) = ε / 8 := by field_simp; norm_num
        linear_combination this
      rw [hJ2]; linarith

lemma isCompact_GramS {s : ℝ} : IsCompact (GramS s) := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ), -s)) (b := (s, s, s))).of_isClosed_subset (isClosed_GramS s) fun g hg => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  exact ⟨⟨h1, h2, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩⟩

lemma gram_mem {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {σ : Fin p → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {s θ : ℝ} {G : Fin n × Fin p → ℝ}
    (h1 : G ∈ Ev n p s θ fun _ => 1) (h2 : G ∈ Ev n p s θ σ) : (gU σ G, gW σ G, gC σ G) ∈ GramS s := by
  have hnp : (0 : ℝ) < n * p := mul_pos (Nat.cast_pos.2 hn) (Nat.cast_pos.2 hp)
  obtain ⟨hv1, hv2, -⟩ := vv_sums hn hp hσ G
  have g1 : ∑ i, vv G (fun _ => 1) i ^ 2 ≤ s * n * p := h1.1
  have g2 : ∑ i, vv G σ i ^ 2 ≤ s * n * p := h2.1
  rw [hv1] at g1; rw [hv2] at g2
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hnp.le, div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hnp.le, ?_, ?_, ?_⟩
  · change gC σ G ^ 2 ≤ gU σ G * gW σ G
    rw [gC, gU, gW, div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
  · exact le_of_mul_le_mul_left (by linarith) hnp
  · exact le_of_mul_le_mul_left (by linarith) hnp

/-- **The uniform pair bound.** -/
theorem pair_unif {α s θ δ0 ε : ℝ} {n p : ℕ → ℕ} (hS : Sizes α n p) (hα : 0 < α) (hs : 0 ≤ s) (hδ : 0 < δ0) (hε : 0 < ε)
    (hE2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ E2cube α q s θ) :
    ∀ᶠ j in atTop, ∀ (σ : Fin (p j) → ℝ) (q : ℝ), Blk (p j) σ δ0 q →
      (gaussV (E := Fin (n j) × Fin (p j)) 1).real (Ev (n j) (p j) s θ (fun _ => 1) ∩ Ev (n j) (p j) s θ σ) ≤
        exp (p j * (-(2 * F1cube α s θ) + ε + Ibin q)) := by
  have hK : IsCompact (Set.Icc 0 (1 - 2 * δ0) ×ˢ GramS s) := isCompact_Icc.prod isCompact_GramS
  have hpt : ∀ z ∈ Set.Icc 0 (1 - 2 * δ0) ×ˢ GramS s, _ := fun (z : ℝ × ℝ × ℝ × ℝ) hz =>
    point_bound (θ := θ) hα hs hδ (half_pos hε) hE2 hz.1.1 hz.1.2 hz.2
  choose! O hO using hpt
  obtain ⟨t, ht2⟩ := hK.elim_nhds_subcover' (fun z hz => O z) fun z hz => (hO z hz).1.mem_nhds (hO z hz).2.1
  have hev : ∀ z ∈ t, ∀ᶠ j in atTop, ∀ (σ : Fin (p j) → ℝ) (q : ℝ), Blk (p j) σ δ0 q →
      (gaussV (E := Fin (n j) × Fin (p j)) 1).real {G | G ∈ Ev (n j) (p j) s θ (fun _ => 1) ∧ G ∈ Ev (n j) (p j) s θ σ ∧
        (gU σ G, gW σ G, gC σ G) ∈ {g | (q, g) ∈ O z.1}} ≤ exp (p j * (-(2 * F1cube α s θ) + ε / 2 + Ibin q)) := fun z _ => by
    obtain ⟨-, -, ρ, hρ, h⟩ := hO z.1 z.2
    filter_upwards [hS.tend.eventually h, (Metric.tendsto_nhds.1 hS.ratio) ρ hρ] with j h1 h2
    exact h1 (n j) (hS.pos j).1 (by rwa [Real.dist_eq] at h2)
  filter_upwards [(Filter.eventually_all_finset t).2 hev,
    (tendsto_natCast_atTop_atTop.comp hS.tend).eventually_ge_atTop (log (t.card + 1) / (ε / 2))] with j h1 h2 σ q hσ
  have hn := (hS.pos j).1
  have hp := (hS.pos j).2
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  have hsub : Ev (n j) (p j) s θ (fun _ => 1) ∩ Ev (n j) (p j) s θ σ ⊆ ⋃ z ∈ t, {G | G ∈ Ev (n j) (p j) s θ (fun _ => 1) ∧
      G ∈ Ev (n j) (p j) s θ σ ∧ (gU σ G, gW σ G, gC σ G) ∈ {g | (q, g) ∈ O z.1}} := fun G hG => by
    have hg := gram_mem hn hp hσ.sgn hG.1 hG.2
    obtain ⟨z, hz, hz2⟩ := Set.mem_iUnion₂.1 (ht2 (show (q, gU σ G, gW σ G, gC σ G) ∈ _ from ⟨⟨hσ.q0, hσ.q1⟩, hg⟩))
    exact Set.mem_iUnion₂.2 ⟨z, hz, hG.1, hG.2, hz2⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun z hz => h1 z hz σ q hσ).trans ?_
  rw [nsmul_eq_mul]
  have h3 : (t.card : ℝ) ≤ exp (p j * (ε / 2)) := by
    have h4 : log (t.card + 1) ≤ p j * (ε / 2) := by
      have h2' : log (t.card + 1) / (ε / 2) ≤ p j := h2
      rwa [div_le_iff₀ (by positivity)] at h2'
    have h5 := (Real.log_le_iff_le_exp (by positivity)).1 h4
    linarith
  calc _ ≤ exp (p j * (ε / 2)) * exp (p j * (-(2 * F1cube α s θ) + ε / 2 + Ibin q)) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end CubeSM

end GaussianComparison.Limit
