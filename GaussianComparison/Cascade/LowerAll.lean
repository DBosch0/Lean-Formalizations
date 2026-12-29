/-
Paper V, `thm:lowerall_k`: the lower bound at every temperature.

`lower_good` (finite size, smooth landscapes) is transferred to `RoughLand` by `RoughLand.mollify`: a uniform change of the
landscape by `σ` changes `𝔽_n(λ)` and `𝒮_{n,r}(λ)` by at most `σ/n` (`FF_close`, `Snr_close`).
-/
import GaussianComparison.Cascade.LowerEuler
import GaussianComparison.Cascade.LowerSmooth
import GaussianComparison.Cascade.TwoPoint

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Stability under a uniform change of the landscape -/

lemma log_int_close {T : Type*} [MeasurableSpace T] {π₀ : Measure T} (hπ : π₀ ≠ 0) {h h' : T → ℝ}
    (hi : Integrable (fun s => exp (h s)) π₀) (hi' : Integrable (fun s => exp (h' s)) π₀) {c : ℝ}
    (hc : ∀ᵐ s ∂π₀, h s ≤ h' s + c) : log (∫ s, exp (h s) ∂π₀) ≤ log (∫ s, exp (h' s) ∂π₀) + c := by
  have : NeZero π₀ := ⟨hπ⟩
  have h1 : ∫ s, exp (h s) ∂π₀ ≤ exp c * ∫ s, exp (h' s) ∂π₀ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hi (hi'.const_mul _) (hc.mono fun s hs => ?_)
    show exp (h s) ≤ exp c * exp (h' s)
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h2 := Real.log_le_log (integral_exp_pos hi) h1
  rw [Real.log_mul (exp_pos _).ne' (integral_exp_pos hi').ne', Real.log_exp] at h2
  linarith

section Close

variable {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ Φ' : Mat p k → Mat n k → ℝ} {QL QR : KM k} {SR : Set (Mat p k)}
  (h' : (Sys.mk lam π₀ Φ').Good QL QR SR) (hR : RoughLand QL SR Φ) {σ : ℝ} (hσ : ∀ R ∈ SR, ∀ Y, |Φ' R Y - Φ R Y| ≤ σ)
include h' hR hσ

lemma H_close (s : State k) (ω : Branch (Noise n p k → ℝ) r) {R : Mat p k} (hRS : R ∈ SR) :
    |(Sys.mk lam π₀ Φ').H s ω R - (Sys.mk lam π₀ Φ).H s ω R| ≤ lam * σ := by
  have hl : 0 < lam := h'.hlam
  have e : (Sys.mk lam π₀ Φ').H s ω R - (Sys.mk lam π₀ Φ).H s ω R = -lam * (Φ' R (Yst s ω R) - Φ R (Yst s ω R)) := by
    simp only [Sys.H]; ring
  rw [e, abs_mul, abs_neg, abs_of_pos hl]
  exact mul_le_mul_of_nonneg_left (hσ R hRS _) hl.le

lemma rough_int (s : State k) (ω : Branch (Noise n p k → ℝ) r) : Integrable (fun R => exp ((Sys.mk lam π₀ Φ).H s ω R)) π₀ := by
  refine ((h'.H_int s ω).const_mul (exp (lam * σ))).mono'
    (measurable_H_R (S := Sys.mk lam π₀ Φ) hR.meas s ω).exp.aestronglyMeasurable ?_
  filter_upwards [h'.outer.ae_mem] with R hRS
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  have := (abs_le.1 (H_close h' hR hσ s ω hRS)).1
  exact exp_le_exp.2 (by linarith)

lemma rough_lip {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K, 0 ≤ K ∧ LipB (r := r) K (lfE π₀ ((Sys.mk lam π₀ Φ).H s)) := by
  obtain ⟨CR, hCR0, hCR⟩ := h'.outer.bdd
  have hC0 : 0 ≤ LL0 n QL * √((n : ℝ) * k) := mul_nonneg (LL0_nonneg n QL) (Real.sqrt_nonneg _)
  have hC : ∀ R ∈ SR, ∀ Y Y', |Φ R Y - Φ R Y'| ≤ LL0 n QL * √((n : ℝ) * k) * ‖Y - Y'‖ := fun R hRS Y Y' => by
    refine ((hR.dir hRS).isLip Y Y').trans ?_
    rw [← map_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (TE_norm_le _) (LL0_nonneg n QL)
  exact ⟨_, lipH_nonneg (S := Sys.mk lam π₀ Φ) h'.hlam.le hC0 hCR0 s, Cascade.lfE_lip h'.outer.nz (rough_int h' hR hσ s)
    (h'.outer.ae_mem.mono fun R hRS => Cascade.H_lip (S := Sys.mk lam π₀ Φ) h'.hlam.le hC0 hC hCR hs hRS)⟩

/-- The interpolating free energies differ by at most `σ/n`. -/
lemma F_close {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
    |(Sys.mk lam π₀ Φ').F r s - (Sys.mk lam π₀ Φ).F r s| ≤ σ / n := by
  have hl : 0 < lam := h'.hlam
  have hn : (0 : ℝ) < n := by exact_mod_cast h'.hn
  have hP := expMom_mkL n p k
  obtain ⟨K, hK, hL⟩ := rough_lip (r := r) h' hR hσ hs
  obtain ⟨K', hK', hL'⟩ := h'.lfE_lip (r := r) hs
  have hL1 := hL.mono (le_add_of_nonneg_right hK' : K ≤ K + K')
  have hL1' := hL'.mono (le_add_of_nonneg_left hK : K' ≤ K + K')
  have c1 := casc_le_add hP (add_nonneg hK hK') hL1 hL1' (C := lam * σ) fun ω =>
    log_int_close h'.outer.nz (rough_int h' hR hσ s ω) (h'.H_int s ω) (h'.outer.ae_mem.mono fun R hRS => by
      have := (abs_le.1 (H_close h' hR hσ s ω hRS)).1; linarith)
  have c2 := casc_le_add hP (add_nonneg hK hK') hL1' hL1 (C := lam * σ) fun ω =>
    log_int_close h'.outer.nz (h'.H_int s ω) (rough_int h' hR hσ s ω) (h'.outer.ae_mem.mono fun R hRS => by
      have := (abs_le.1 (H_close h' hR hσ s ω hRS)).2; linarith)
  simp only [Sys.F]
  set a := casc (r := r) (mkL n p k) (lfE π₀ ((Sys.mk lam π₀ Φ').H s))
  set b := casc (r := r) (mkL n p k) (lfE π₀ ((Sys.mk lam π₀ Φ).H s))
  have e : -(lam * n)⁻¹ * a - -(lam * n)⁻¹ * b = (lam * n)⁻¹ * (b - a) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have h3 : |b - a| ≤ lam * σ := abs_le.2 ⟨by linarith, by linarith⟩
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  field_simp

lemma FF_close : |(Sys.mk lam π₀ Φ').FF - (Sys.mk lam π₀ Φ).FF| ≤ σ / n := by
  have h0 : ((0, 0, 0) : State k).1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := F_close (r := 0) h' hR hσ h0
  rwa [h'.F_zero, (Sys.mk lam π₀ Φ).F_zero_of_lip (rough_lip h' hR hσ h0)] at this

lemma Snr_close : (Sys.mk lam π₀ Φ).Snr r QL QR ≤ (Sys.mk lam π₀ Φ').Snr r QL QR + σ / n := by
  obtain ⟨C, hC⟩ := h'.P_bdd (r := r)
  have hP : ∀ A B, |(Sys.mk lam π₀ Φ').P r QR A B - (Sys.mk lam π₀ Φ).P r QR A B| ≤ σ / n := fun A B => by
    have := F_close (r := r) h' hR hσ (s := (1, A, B)) ⟨zero_le_one, le_rfl⟩
    simp only [Sys.P, Sys.T, add_sub_add_right_eq_sub]; exact this
  have hBne : (KB r QR).Nonempty := ⟨fun _ => QR, ⟨h'.hQR, fun l _ => by simpa using Matrix.PosSemidef.zero⟩, rfl⟩
  have hAne : (KA r QL).Nonempty := ⟨0, monoT_zero, by simpa using h'.hQL⟩
  refine csSup_le (hBne.image _) ?_
  rintro _ ⟨B, hB, rfl⟩
  have hb : BddBelow ((fun A => (Sys.mk lam π₀ Φ).P r QR A B) '' KA r QL) :=
    ⟨-C - σ / n, by
      rintro _ ⟨A, hA, rfl⟩
      have := (abs_le.1 (hP A B)).2; have := (abs_le.1 (hC A hA B hB)).1; dsimp only; linarith⟩
  have h1 : sInf ((fun A => (Sys.mk lam π₀ Φ).P r QR A B) '' KA r QL) - σ / n ≤
      sInf ((fun A => (Sys.mk lam π₀ Φ').P r QR A B) '' KA r QL) := by
    refine le_csInf (hAne.image _) ?_
    rintro _ ⟨A, hA, rfl⟩
    have := csInf_le hb ⟨A, hA, rfl⟩
    have := (abs_le.1 (hP A B)).1; dsimp only at *; linarith
  have hb' : BddAbove ((fun B => sInf ((fun A => (Sys.mk lam π₀ Φ').P r QR A B) '' KA r QL)) '' KB r QR) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨B', hB', rfl⟩
    obtain ⟨A, hA⟩ := hAne
    have hbb : BddBelow ((fun A => (Sys.mk lam π₀ Φ').P r QR A B') '' KA r QL) :=
      ⟨-C, by rintro _ ⟨A', hA', rfl⟩; exact neg_le_of_abs_le (hC A' hA' B' hB')⟩
    exact (csInf_le hbb (Set.mem_image_of_mem _ hA)).trans (le_of_abs_le (hC A hA B' hB'))
  have h2 := le_csSup hb' ⟨B, hB, rfl⟩
  show _ ≤ sSup _ + σ / n
  dsimp only at h1 h2 ⊢
  linarith

end Close

/-! ### The theorem -/

lemma exists_pos_small (a b : ℝ) {e : ℝ} (he : 0 < e) : ∃ η > 0, a * √(b * η) ≤ e := by
  have hc : Continuous fun η : ℝ => a * √(b * η) := by fun_prop
  have h1 := (hc.tendsto 0).eventually (gt_mem_nhds (show a * √(b * 0) < e by simpa using he))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨δ / 2, by positivity, (hd (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)).le⟩

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The part of `θ_p` that vanishes as `p → ∞`. -/
lemma thetaA_tendsto {α : ℝ} {n p : ℕ → ℕ} (hs : Sizes α n p) (hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop) {lam ε tR : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hTR : 0 ≤ tR) (c : ℝ) :
    Tendsto (fun j => c * tR ^ 2 * (lam ^ 2 * ((n j : ℝ) / p j) * ε * p j * tR) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
  rcases hTR.lt_or_eq with h0 | h0
  · have h2 : Tendsto (fun j => (lam ^ 2 * ε * tR) * (n j : ℝ)) atTop atTop := hnR.const_mul_atTop (by positivity)
    have h1 : Tendsto (fun j => lam ^ 2 * ((n j : ℝ) / p j) * ε * p j * tR) atTop atTop := by
      refine h2.congr fun j => ?_
      have : (p j : ℝ) ≠ 0 := by exact_mod_cast (hs.pos j).2.ne'
      field_simp
    have h3 : Tendsto (fun j => (lam ^ 2 * ((n j : ℝ) / p j) * ε * p j * tR) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp h1
    have h4 := h3.const_mul (c * tR ^ 2)
    rwa [mul_zero] at h4
  · refine tendsto_const_nhds.congr fun j => ?_
    rw [← h0]; ring

/-- `θ_p` as a function of the trace. -/
def thP (n p k r : ℕ) (tR lam ε : ℝ) : ℝ :=
  5 * √k * tR ^ 2 * ((lam ^ 2 * ((n : ℝ) / p) * ε * p * tR) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ))

lemma thP_eq (QR : KM k) (lam ε : ℝ) : thetaP n p r QR lam ε = thP n p k r (trace QR) lam ε := rfl

/-- `θ_p` is non-decreasing in the trace: `t² t^{−1/3}` is. -/
lemma thP_mono {t t' lam ε : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (hlam : 0 < lam) (hε : 0 ≤ ε) :
    thP n p k r t lam ε ≤ thP n p k r t' lam ε := by
  have hd := (dl_pos r).le
  have ht' := ht.trans htt
  set c := lam ^ 2 * ((n : ℝ) / p) * ε * p
  have hc : 0 ≤ c := by positivity
  have h1 : t ^ 2 * (c * t) ^ (-(1 / 3) : ℝ) ≤ t' ^ 2 * (c * t') ^ (-(1 / 3) : ℝ) := by
    rcases ht.lt_or_eq with h0 | h0
    · have e : ∀ s : ℝ, 0 < s → s ^ 2 * (c * s) ^ (-(1 / 3) : ℝ) = c ^ (-(1 / 3) : ℝ) * s ^ (5 / 3 : ℝ) := fun s hs => by
        rw [Real.mul_rpow hc hs.le, ← Real.rpow_natCast s 2, mul_left_comm, ← Real.rpow_add hs]; norm_num
      rw [e t h0, e t' (h0.trans_le htt)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le htt (by norm_num)) (by positivity)
    · rw [← h0]; have : 0 ≤ t' ^ 2 * (c * t') ^ (-(1 / 3) : ℝ) := by positivity
      simpa using this
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2) (show 0 ≤ (2 * dl r) ^ (1 / 3 : ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 5 * √(k : ℝ) by positivity)
  unfold thP
  calc _ = 5 * √(k : ℝ) * (t ^ 2 * (c * t) ^ (-(1 / 3) : ℝ) + t ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- The error of `lower_good` is non-decreasing in the traces. -/
lemma bound_mono {QL QR : KM k} {tL tR lam ε η : ℝ} (hL0 : 0 ≤ trace QL) (hR0 : 0 ≤ trace QR) (hL : trace QL ≤ tL)
    (hR : trace QR ≤ tR) (hlam : 0 < lam) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    lam * ε * trace QR + lam / 2 * (trace QL * √(36 * k ^ 2 * trace QR ^ 2 * (dl r / 4 + η) + thetaP n p r QR lam ε)) ≤
      lam * ε * tR + lam / 2 * (tL * √(36 * k ^ 2 * tR ^ 2 * (dl r / 4 + η) + thP n p k r tR lam ε)) := by
  have hd := dl_pos r
  refine add_le_add (mul_le_mul_of_nonneg_left hR (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mul_le_mul hL (Real.sqrt_le_sqrt (add_le_add ?_ (thP_mono hR0 hR hlam hε))) (Real.sqrt_nonneg _) (hL0.trans hL)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hR 2) (by positivity)) (by positivity)

/-- The bound on the mean square of the block overlap, split into its three parts. -/
lemma main_term {tR lam ε η : ℝ} (hTR : 0 ≤ tR) (hη : 0 ≤ η) (hε : 0 ≤ ε) :
    √(36 * k ^ 2 * tR ^ 2 * (dl r / 4 + η) + thP n p k r tR lam ε) ≤
      √(9 * k ^ 2 + 10 * √k) * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + √(36 * k ^ 2 * tR ^ 2 * η) +
        √(5 * √k * tR ^ 2 * (lam ^ 2 * ((n : ℝ) / p) * ε * p * tR) ^ (-(1 / 3) : ℝ)) := by
  have hd := dl_pos r
  set C0 : ℝ := 9 * k ^ 2 + 10 * √k
  have hC0 : 0 ≤ C0 := by positivity
  set x := (lam ^ 2 * ((n : ℝ) / p) * ε * p * tR) ^ (-(1 / 3) : ℝ)
  have hx : 0 ≤ x := by positivity
  set dt := dl r ^ (1 / 3 : ℝ)
  have hdt : 0 ≤ dt := by positivity
  have hd1 : dl r ≤ 1 := by unfold dl; exact inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
  have a1 : dl r ≤ dt := by
    have := Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have a2 : (2 * dl r) ^ (1 / 3 : ℝ) ≤ 2 * dt := by
    rw [Real.mul_rpow (by norm_num) hd.le]
    refine mul_le_mul_of_nonneg_right ?_ hdt
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have m1 : 36 * k ^ 2 * tR ^ 2 * (dl r / 4 + η) + thP n p k r tR lam ε ≤
      C0 * tR ^ 2 * dt + 36 * k ^ 2 * tR ^ 2 * η + 5 * √k * tR ^ 2 * x := by
    have a3 : thP n p k r tR lam ε = 5 * √k * tR ^ 2 * x + 5 * √k * tR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ) := by
      simp only [thP, x]; ring
    rw [a3]
    have a4 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 9 * (k : ℝ) ^ 2 * tR ^ 2 by positivity)
    have a5 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 5 * √k * tR ^ 2 by positivity)
    simp only [C0]; linarith
  have m2 : √(C0 * tR ^ 2 * dt) = √C0 * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC0, Real.sqrt_sq hTR]
    congr 1
    have hr1 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    simp only [dt, dl]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.inv_rpow hr1, ← Real.rpow_neg hr1]
    norm_num
  have b1 := sqrt_add_le (a := C0 * tR ^ 2 * dt + 36 * k ^ 2 * tR ^ 2 * η) (b := 5 * √k * tR ^ 2 * x)
    (by positivity) (by positivity)
  have b2 := sqrt_add_le (a := C0 * tR ^ 2 * dt) (b := 36 * k ^ 2 * tR ^ 2 * η) (by positivity) (by positivity)
  have b3 := Real.sqrt_le_sqrt m1
  rw [m2] at b2
  linarith

set_option maxHeartbeats 1000000 in
/-- **`thm:lowerall_k`, uniform over shells**: for compact outer sets on shells `Q_{R,j}` and
matrices `Q_{L,j}` that may vary with `j`, with traces at most `t_R` and `t_L`, every `λ > 0` and `r ≥ 1`,
`liminf (𝔽_n(λ) − 𝒮_{n,r}(λ)) ≥ −C_k λ t_L t_R (r+1)^{−1/6}`. No convexity is assumed. -/
theorem thm_lowerall_k_unif (k : ℕ) : ∃ C > 0, ∀ {α lam tL tR : ℝ} {QL QR : ℕ → KM k} {n p : ℕ → ℕ}
    {SR : ∀ j, Set (Mat (p j) k)} {π₀ : ∀ j, Measure (Mat (p j) k)} {Φ : ∀ j, Mat (p j) k → Mat (n j) k → ℝ},
    0 < α → Sizes α n p → 0 < lam → (∀ j, (QL j).PosSemidef) → (∀ j, (QR j).PosSemidef) →
    (∀ j, trace (QL j) ≤ tL) → (∀ j, trace (QR j) ≤ tR) → (∀ j, Outer (QR j) (SR j) (π₀ j)) →
    (∀ j, IsProbabilityMeasure (π₀ j)) → (∀ j, RoughLand (QL j) (SR j) (Φ j)) → ∀ r ≥ 1,
      LiminfGe (fun j => (Sys.mk lam (π₀ j) (Φ j)).FF - (Sys.mk lam (π₀ j) (Φ j)).Snr r (QL j) (QR j))
        (-(C * lam * tL * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))) := by
  set C0 : ℝ := 9 * k ^ 2 + 10 * √k
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨√C0 + 1, by positivity, ?_⟩
  intro α lam tL tR QL QR n p SR π₀ Φ hα hs hlam hQL hQR hbL hbR hout hprob hrough r hr e he
  have hTL : 0 ≤ tL := (hQL 0).trace_nonneg.trans (hbL 0)
  have hTR : 0 ≤ tR := (hQR 0).trace_nonneg.trans (hbR 0)
  have hd := dl_pos r
  obtain ⟨η, hη, hη2⟩ := exists_pos_small (lam / 2 * tL) (36 * k ^ 2 * tR ^ 2) (show 0 < e / 8 by positivity)
  set ε := min 1 (e / (8 * (lam * tR + 1)))
  have hden : 0 < 8 * (lam * tR + 1) := by positivity
  have hε : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hε2 : lam * ε * tR ≤ e / 8 := by
    have h1 : ε ≤ e / (8 * (lam * tR + 1)) := min_le_right _ _
    rw [le_div_iff₀ hden] at h1
    have := hε.1
    nlinarith [mul_nonneg hlam.le hTR]
  set ab := max (α + 1) (α⁻¹ + 1)
  obtain ⟨n0, m0, key⟩ := lower_good (r := r) hr k tL tR (ab := ab) hlam hε hη
  -- the sizes
  have hpR : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
    refine (hs.ratio.pos_mul_atTop hα hpR).congr fun j => ?_
    have : (p j : ℝ) ≠ 0 := by exact_mod_cast (hs.pos j).2.ne'
    field_simp
  have hnN : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 hnR
  have e1 : ∀ᶠ j in atTop, (n j : ℝ) / p j ≤ ab :=
    (hs.ratio.eventually (gt_mem_nhds (lt_add_one α))).mono fun j hj => hj.le.trans (le_max_left _ _)
  have e2 : ∀ᶠ j in atTop, (p j : ℝ) / n j ≤ ab := by
    have h1 := hs.ratio.inv₀ hα.ne'
    refine (h1.eventually (gt_mem_nhds (lt_add_one α⁻¹))).mono fun j hj => ?_
    rw [inv_div] at hj; exact hj.le.trans (le_max_right _ _)
  -- the vanishing terms
  have t1 : Tendsto (fun j => 3 * m0 * (n j : ℝ) ^ (-(1 / 8) : ℝ) / lam) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnR
    simpa using (h1.const_mul (3 * (m0 : ℝ))).div_const lam
  set Aj : ℕ → ℝ := fun j => 5 * √k * tR ^ 2 * (lam ^ 2 * ((n j : ℝ) / p j) * ε * p j * tR) ^ (-(1 / 3) : ℝ)
  have hA0 : ∀ j, 0 ≤ Aj j := fun j => by
    have : (0 : ℝ) ≤ lam ^ 2 * ((n j : ℝ) / p j) * ε * p j * tR := by have := hε.1; positivity
    positivity
  have t2 : Tendsto Aj atTop (𝓝 0) := thetaA_tendsto hs hnR hlam hε.1 hTR _
  have t3 : Tendsto (fun j => lam / 2 * tL * √(Aj j)) atTop (𝓝 0) := by
    simpa using (t2.sqrt).const_mul (lam / 2 * tL)
  filter_upwards [e1, e2, hnN.eventually_ge_atTop n0, t1.eventually (gt_mem_nhds (show 0 < e / 8 by positivity)),
    t3.eventually (gt_mem_nhds (show 0 < e / 8 by positivity))] with j h1 h2 h3 h4 h5
  obtain ⟨hn, hp⟩ := hs.pos j
  obtain ⟨Φ', hL', hcl⟩ := (hrough j).mollify (hQL j) (show 0 < e / 8 by positivity)
  have hG : (Sys.mk lam (π₀ j) Φ').Good (QL j) (QR j) (SR j) := ⟨hn, hp, hlam, hQL j, hQR j, hout j, hprob j, hL'⟩
  have k1 := key (QL j) (QR j) (hbL j) (hbR j) hG rfl h1 h2 h3
  have k2 := (abs_le.1 (FF_close hG (hrough j) hcl)).2
  have k3 := Snr_close (r := r) hG (hrough j) hcl
  have k4 : e / 8 / (n j : ℝ) ≤ e / 8 := div_le_self (by positivity) (by exact_mod_cast hn)
  -- the main term
  have m2 := main_term (n := n j) (p := p j) (r := r) (k := k) (tR := tR) (lam := lam) hTR hη.le hε.1.le
  have k5 := bound_mono (n := n j) (p := p j) (r := r) (hQL j).trace_nonneg (hQR j).trace_nonneg (hbL j) (hbR j) hlam hε.1.le hη.le
  have m3 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ lam / 2 * tL by positivity)
  have m4 : 0 ≤ lam * tL * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) := by positivity
  have m5 := mul_nonneg (Real.sqrt_nonneg C0) m4
  rw [show lam / 2 * tL * (√C0 * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + √(36 * k ^ 2 * tR ^ 2 * η) + √(Aj j)) =
    1 / 2 * (√C0 * (lam * tL * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))) + lam / 2 * tL * √(36 * k ^ 2 * tR ^ 2 * η) +
      lam / 2 * tL * √(Aj j) by ring] at m3
  have m6 : lam / 2 * (tL * √(36 * k ^ 2 * tR ^ 2 * (dl r / 4 + η) + thP (n j) (p j) k r tR lam ε)) =
      lam / 2 * tL * √(36 * k ^ 2 * tR ^ 2 * (dl r / 4 + η) + thP (n j) (p j) k r tR lam ε) := by ring
  rw [m6] at k5
  have m7 : (√C0 + 1) * lam * tL * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) =
      √C0 * (lam * tL * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) + lam * tL * tR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) := by ring
  rw [m7]
  linarith

/-- **`thm:lowerall_k`** (lower bound at every temperature): the case of a fixed shell. -/
theorem thm_lowerall_k (k : ℕ) : ∃ C > 0, ∀ {α lam : ℝ} {QL QR : KM k} {n p : ℕ → ℕ}
    {SR : ∀ j, Set (Mat (p j) k)} {π₀ : ∀ j, Measure (Mat (p j) k)} {Φ : ∀ j, Mat (p j) k → Mat (n j) k → ℝ},
    0 < α → Sizes α n p → 0 < lam → QL.PosSemidef → QR.PosSemidef → (∀ j, Outer QR (SR j) (π₀ j)) →
    (∀ j, IsProbabilityMeasure (π₀ j)) → (∀ j, RoughLand QL (SR j) (Φ j)) → ∀ r ≥ 1,
      LiminfGe (fun j => (Sys.mk lam (π₀ j) (Φ j)).FF - (Sys.mk lam (π₀ j) (Φ j)).Snr r QL QR)
        (-(C * lam * trace QL * trace QR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))) := by
  obtain ⟨C, hC, key⟩ := thm_lowerall_k_unif k
  exact ⟨C, hC, fun hα hs hlam hQL hQR hout hprob hrough => key hα hs hlam (fun _ => hQL) (fun _ => hQR) (fun _ => le_rfl)
    (fun _ => le_rfl) hout hprob hrough⟩

end GaussianComparison.Cascade
