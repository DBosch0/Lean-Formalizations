/-
Paper IV, `sec:achieve` and `app:amp`: `lem:se-fixed` and `prop:amp`.

**Status: proved.** `lem_se_fixed` computes the gradient of `Φ` at every `(β, Λ, Q)` with `Λ, Q > 0`
(`PhiFn_hasFDerivAt`). The equivalence with the GAMP fixed-point form of the second equation needs `κτ ≠ 1`: at `κτ = 1`
the quantity `τ_r` is infinite. `prop_amp` applies `prop_ampub_bdd` to the unsmoothed recursion itself (its output maps are
bounded and measurable) and passes to the limit by dominated convergence; no smoothing is needed.
-/
import GaussianComparison.Attention.ProxReg
import GaussianComparison.Attention.Uncond

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped NNReal

noncomputable section

namespace GaussianComparison.Attention

open Explore GaussianComparison.Limit

variable (P : Params) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-! ### Change of variables -/

lemma mp_scale (Q : ℝ) (hQ : 0 ≤ Q) : MeasurePreserving (fun ξ : Xi => (ξ.1, (fun l => √Q * ξ.2 l : Fin 2 → ℝ))) xiLaw (zPLaw Q) := by
  have h1 : MeasurePreserving (fun x : ℝ => √Q * x) (gaussianReal 0 1) (gaussianReal 0 Q.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hQ, Real.coe_toNNReal _ hQ]
  exact (MeasurePreserving.id zLaw).prod (measurePreserving_pi _ _ fun _ => h1)

lemma int_zP {Q : ℝ} (hQ : 0 ≤ Q) {f : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f ω ∂zPLaw Q = ∫ ξ : Xi, f (ξ.1, (fun l => √Q * ξ.2 l : Fin 2 → ℝ)) ∂xiLaw := by
  have h := mp_scale Q hQ
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

lemma measurable_hstar : Measurable fun z : Fin 2 × Fin 2 → ℝ => hstar P z := measurable_pi_iff.2 fun l => by unfold hstar; fun_prop

lemma measurable_bvec (th m : ℝ) : Measurable fun z : Fin 2 × Fin 2 → ℝ => bvec P th m z := measurable_pi_iff.2 fun l => by unfold bvec hExpl; fun_prop

lemma measurable_wOf (th m : ℝ) : Measurable (wOf P th m) := measurable_pi_iff.2 fun l => by unfold wOf bvec hExpl; fun_prop

variable {P}

lemma measurable_hh (hsel : ProxSel P hhat) (th m Λ : ℝ) : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ (wOf P th m ω) (hstar P ω.1) :=
  Measurable.comp (g := fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ y.1 y.2) (f := fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => (wOf P th m ω, hstar P ω.1))
    (hsel.meas Λ) ((measurable_wOf P th m).prodMk ((measurable_hstar P).comp measurable_fst))

lemma sel_dist (hsel : ProxSel P hhat) {Λ : ℝ} (hΛ : 0 < Λ) (w hs : Fin 2 → ℝ) : ∑ l, (hhat Λ w hs l - w l) ^ 2 ≤ 2 * P.σ ^ 2 / Λ := by
  rw [le_div_iff₀ hΛ, mul_comm]; exact min_dist P (hsel.isMin Λ hΛ w hs)

lemma sel_abs (hsel : ProxSel P hhat) {Λ : ℝ} (hΛ : 0 < Λ) (w hs : Fin 2 → ℝ) (l : Fin 2) : |hhat Λ w hs l - w l| ≤ 1 + 2 * P.σ ^ 2 / Λ := by
  have h0 : 0 ≤ 2 * P.σ ^ 2 / Λ := by positivity
  have h1 : (hhat Λ w hs l - w l) ^ 2 ≤ ∑ l, (hhat Λ w hs l - w l) ^ 2 := Finset.single_le_sum (f := fun l => (hhat Λ w hs l - w l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  refine abs_le_of_sq_le_sq ((h1.trans (sel_dist hsel hΛ w hs)).trans ?_) (by linarith)
  nlinarith

/-- Lipschitz dependence of the envelope on `Λ`, away from `0`. -/
lemma env_lam (hsel : ProxSel P hhat) {c Λ Λ' : ℝ} (hc : 0 < c) (h : c ≤ Λ) (h' : c ≤ Λ') (hs w : Fin 2 → ℝ) :
    |env P Λ hs w - env P Λ' hs w| ≤ 2 * P.σ ^ 2 / c * |Λ - Λ'| := by
  have key : ∀ a b : ℝ, c ≤ a → c ≤ b → env P a hs w - env P b hs w ≤ 2 * P.σ ^ 2 / c * |a - b| := fun a b ha hb => by
    have hb0 := hc.trans_le hb
    have h1 := env_le P (hc.trans_le ha).le hs w (hhat b w hs)
    have h2 := env_eq_of_min P hb0.le (hsel.isMin b hb0 w hs)
    have h3 := sel_dist hsel hb0 w hs
    have h4 : 2 * P.σ ^ 2 / b ≤ 2 * P.σ ^ 2 / c := div_le_div_of_nonneg_left (by positivity) hc hb
    have h5 : 0 ≤ ∑ l, (hhat b w hs l - w l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold proxObj at h2
    have h6 : (a - b) * ∑ l, (hhat b w hs l - w l) ^ 2 ≤ |a - b| * (2 * P.σ ^ 2 / c) :=
      mul_le_mul (le_abs_self _) (h3.trans h4) h5 (abs_nonneg _)
    linarith
  rw [abs_le]
  have h1 := key Λ Λ' h h'
  have h2 := key Λ' Λ h' h
  rw [abs_sub_comm] at h2
  constructor <;> linarith

/-! ### The derivative of the averaged envelope -/

/-- `E|ĥ − w|²`. -/
def EA (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (th m Q Λ : ℝ) : ℝ :=
  ∫ ω, ∑ l, (hhat Λ (wOf P th m ω) (hstar P ω.1) l - wOf P th m ω l) ^ 2 ∂zPLaw Q

/-- `E⟨w − ĥ, P⟩`. -/
def EB (P : Params) (hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (th m Q Λ : ℝ) : ℝ :=
  ∫ ω, ∑ l, (wOf P th m ω l - hhat Λ (wOf P th m ω) (hstar P ω.1) l) * ω.2 l ∂zPLaw Q

lemma ae_uniq (hsel : ProxSel P hhat) (th m : ℝ) {Q Λ : ℝ} (hQ : 0 < Q) (hΛ : 0 < Λ) :
    ∀ᵐ ω ∂zPLaw Q, Uniq P Λ (wOf P th m ω) (hstar P ω.1) (hhat Λ (wOf P th m ω) (hstar P ω.1)) := by
  have h := ae_unique P th m hΛ (v := Q.toNNReal) (by simpa using hQ)
  filter_upwards [h] with ω hω
  exact uniq_of_diff P hΛ hω (hsel.isMin Λ hΛ _ _)

lemma Me_hasFDerivAt (hsel : ProxSel P hhat) (th m : ℝ) {Q Λ : ℝ} (hQ : 0 < Q) (hΛ : 0 < Λ) :
    HasFDerivAt (fun q : ℝ × ℝ => Me P q.1 (th, m, q.2))
      (EA P hhat th m Q Λ • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * Λ * EB P hhat th m Q Λ / √Q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Λ, √Q) := by
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  let W : Xi → Fin 2 → ℝ := wp P (th, m, √Q)
  let H : Xi → Fin 2 → ℝ := fun ξ => hhat Λ (W ξ) (hstar P ξ.1)
  let A : Xi → ℝ := fun ξ => ∑ l, (H ξ l - W ξ l) ^ 2
  let B : Xi → ℝ := fun ξ => ∑ l, 2 * Λ * (W ξ l - H ξ l) * ξ.2 l
  have hWm : Measurable W := measurable_pi_iff.2 fun l => by simp only [W]; unfold wp bvec hExpl; fun_prop
  have hHm : Measurable H := Measurable.comp (g := fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ y.1 y.2) (f := fun ξ : Xi => (W ξ, hstar P ξ.1))
    (hsel.meas Λ) (hWm.prodMk ((measurable_hstar P).comp measurable_fst))
  have hWl : ∀ l, Measurable fun ξ => W ξ l := fun l => (measurable_pi_apply l).comp hWm
  have hHl : ∀ l, Measurable fun ξ => H ξ l := fun l => (measurable_pi_apply l).comp hHm
  have hAm : Measurable A := Finset.measurable_fun_sum _ fun l _ => ((hHl l).sub (hWl l)).pow_const 2
  have hBm : Measurable B := Finset.measurable_fun_sum _ fun l _ => (((hWl l).sub (hHl l)).const_mul (2 * Λ)).mul ((measurable_pi_apply l).comp measurable_snd)
  have hAi : Integrable A xiLaw := Integrable.of_bound hAm.aestronglyMeasurable (2 * P.σ ^ 2 / Λ) (ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact sel_dist hsel hΛ _ _)
  have hco : ∀ l : Fin 2, MemLp (fun ξ : Xi => ξ.2 l) 2 xiLaw := fun l => (memLp_coord (E := Fin 2) 1 l).comp_measurePreserving measurePreserving_snd
  have hBi : Integrable B xiLaw := integrable_finsetSum _ fun l _ => by
    refine Integrable.bdd_mul (c := 2 * Λ * (1 + 2 * P.σ ^ 2 / Λ)) ((hco l).integrable one_le_two) (((hWl l).sub (hHl l)).const_mul (2 * Λ)).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Λ), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (sel_abs hsel hΛ _ _ l) (by positivity)
  let D : Xi → ℝ × ℝ →L[ℝ] ℝ := fun ξ => A ξ • ContinuousLinearMap.fst ℝ ℝ ℝ + B ξ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : (Set.Ioi (Λ / 2) ×ˢ Set.univ : Set (ℝ × ℝ)) ∈ 𝓝 (Λ, √Q) := prod_mem_nhds (Ioi_mem_nhds (by linarith)) univ_mem
  have hc : 0 < Λ / 2 := by positivity
  have hdiff : ∀ᵐ ξ ∂xiLaw, HasFDerivAt (fun q : ℝ × ℝ => eS P q.1 (th, m, q.2) ξ) (D ξ) (Λ, √Q) := by
    have hu := (mp_scale Q hQ.le).quasiMeasurePreserving.ae (ae_uniq hsel th m hQ hΛ)
    filter_upwards [hu] with ξ hξ
    have h1 := env_hasFDerivAt P hsel hΛ (hsel.isMin Λ hΛ (W ξ) (hstar P ξ.1)) (show Uniq P Λ (W ξ) (hstar P ξ.1) (H ξ) from hξ)
    let L : ℝ × ℝ →L[ℝ] ℝ × (Fin 2 → ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.pi fun l => ξ.2 l • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, wp P (th, m, q.2) ξ)) L (Λ, √Q) := by
      refine hasFDerivAt_fst.prodMk (hasFDerivAt_pi.2 fun l => ?_)
      have h3 : HasFDerivAt (fun q : ℝ × ℝ => bvec P th m ξ.1 l + q.2 * ξ.2 l) (ξ.2 l • ContinuousLinearMap.snd ℝ ℝ ℝ) (Λ, √Q) :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (Λ, √Q))).mul_const (ξ.2 l)).const_add _
      exact h3
    have h4 := HasFDerivAt.comp (g := fun q : ℝ × (Fin 2 → ℝ) => env P q.1 (hstar P ξ.1) q.2) (f := fun q : ℝ × ℝ => (q.1, wp P (th, m, q.2) ξ)) (Λ, √Q) h1 h2
    refine h4.congr_fderiv ?_
    ext
    · simp [D, L, envD_apply, A]; rfl
    · simp [D, L, envD_apply, B]; rfl
  have hlip : ∀ᵐ ξ ∂xiLaw, ∀ q ∈ (Set.Ioi (Λ / 2) ×ˢ Set.univ : Set (ℝ × ℝ)),
      ‖eS P q.1 (th, m, q.2) ξ - eS P Λ (th, m, √Q) ξ‖ ≤ (2 * P.σ ^ 2 / (Λ / 2) + eLip P Λ ξ) * ‖q - (Λ, √Q)‖ := ae_of_all _ fun ξ q hq => by
    have hq1 : Λ / 2 < q.1 := hq.1
    have h1 := env_lam hsel hc hq1.le (by linarith : Λ / 2 ≤ Λ) (hstar P ξ.1) (wp P (th, m, q.2) ξ)
    have h2 := eS_lip P hΛ.le (th, m, q.2) (th, m, √Q) ξ
    have h3 : dist (th, m, q.2) (th, m, √Q) = |q.2 - √Q| := by simp [Prod.dist_eq, Real.dist_eq]
    have n1 : |q.1 - Λ| ≤ ‖q - (Λ, √Q)‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (q - (Λ, √Q))
    have n2 : |q.2 - √Q| ≤ ‖q - (Λ, √Q)‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le (q - (Λ, √Q))
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 2 * P.σ ^ 2 / (Λ / 2) by positivity)
    have h5 := mul_le_mul_of_nonneg_left n2 (eLip_nonneg P Λ ξ)
    rw [Real.norm_eq_abs, add_mul]
    have h6 : eS P q.1 (th, m, q.2) ξ - eS P Λ (th, m, √Q) ξ = (env P q.1 (hstar P ξ.1) (wp P (th, m, q.2) ξ) - env P Λ (hstar P ξ.1) (wp P (th, m, q.2) ξ)) +
      (eS P Λ (th, m, q.2) ξ - eS P Λ (th, m, √Q) ξ) := by unfold eS; ring
    rw [h6]
    exact (abs_add_le _ _).trans (add_le_add (h1.trans h4) (h2.trans h5))
  have hDi : AEStronglyMeasurable D xiLaw := (hAi.aestronglyMeasurable.smul_const _).add (hBi.aestronglyMeasurable.smul_const _)
  have main := (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := fun (q : ℝ × ℝ) (ξ : Xi) => eS P q.1 (th, m, q.2) ξ) (F' := D) (x₀ := (Λ, √Q)) (μ := xiLaw)
    (bound := fun ξ => 2 * P.σ ^ 2 / (Λ / 2) + eLip P Λ ξ) hs (fun q hq => (measurable_eS P (hc.trans hq.1).le _).aestronglyMeasurable)
    (integrable_eS P hΛ.le _) hDi hlip ((integrable_const _).add ((memLp_eLip P Λ).integrable one_le_two)) hdiff).2
  have hA : ∫ ξ, A ξ ∂xiLaw = EA P hhat th m Q Λ := by
    have hm : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => ∑ l, (hhat Λ (wOf P th m ω) (hstar P ω.1) l - wOf P th m ω l) ^ 2 :=
      Finset.measurable_fun_sum _ fun l _ => (((measurable_pi_apply l).comp (measurable_hh hsel th m Λ)).sub ((measurable_pi_apply l).comp (measurable_wOf P th m))).pow_const 2
    exact (int_zP hQ.le hm).symm
  have hB : ∫ ξ, B ξ ∂xiLaw = 2 * Λ * EB P hhat th m Q Λ / √Q := by
    have hm : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => ∑ l, (wOf P th m ω l - hhat Λ (wOf P th m ω) (hstar P ω.1) l) * ω.2 l :=
      Finset.measurable_fun_sum _ fun l _ => (((measurable_pi_apply l).comp (measurable_wOf P th m)).sub ((measurable_pi_apply l).comp (measurable_hh hsel th m Λ))).mul
        ((measurable_pi_apply l).comp measurable_snd)
    have h1 : EB P hhat th m Q Λ = ∫ ξ : Xi, ∑ l, (W ξ l - H ξ l) * (√Q * ξ.2 l) ∂xiLaw := int_zP hQ.le hm
    rw [h1, mul_div_assoc, ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [B, Fin.sum_univ_two]; field_simp
  have hD : ∫ ξ, D ξ ∂xiLaw = EA P hhat th m Q Λ • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * Λ * EB P hhat th m Q Λ / √Q) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp only [D]
    rw [integral_add (hAi.smul_const _) (hBi.smul_const _), integral_smul_const, integral_smul_const, hA, hB]
  rw [← hD]; exact main

/-! ### The gradient of `Φ` -/

/-- The derivative of `Φ` at `(b, Λ, Q)`. -/
def PhiD (c1 c2 c3 : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  c1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + c2 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    c3 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

lemma PhiD_apply (c1 c2 c3 : ℝ) (v : ℝ × ℝ × ℝ) : PhiD c1 c2 c3 v = c1 * v.1 + c2 * v.2.1 + c3 * v.2.2 := by simp [PhiD]

lemma PhiD_eq_zero {c1 c2 c3 : ℝ} : PhiD c1 c2 c3 = 0 ↔ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  constructor
  · intro h
    have e := fun v => (PhiD_apply c1 c2 c3 v).symm.trans (by rw [h]; rfl : PhiD c1 c2 c3 v = 0)
    exact ⟨by simpa using e (1, 0, 0), by simpa using e (0, 1, 0), by simpa using e (0, 0, 1)⟩
  · rintro ⟨rfl, rfl, rfl⟩; ext <;> simp [PhiD]

lemma PhiFn_hasFDerivAt (hsel : ProxSel P hhat) {α : ℝ} (hα : 0 < α) (th m : ℝ) {Q Λ : ℝ} (hQ : 0 < Q) (hΛ : 0 < Λ) (b : ℝ) :
    HasFDerivAt (PhiFn P α th m) (PhiD (-√(2 * Q / α) + b / Λ) (-(b ^ 2 / (2 * Λ ^ 2)) + EA P hhat th m Q Λ)
      (-(b * √(2 * Q / α) / (2 * Q)) + Λ * EB P hhat th m Q Λ / Q + P.lam / (2 * α * P.σ ^ 2))) (b, Λ, Q) := by
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  have hσ := P.hσ
  set v0 : ℝ × ℝ × ℝ := (b, Λ, Q) with hv0
  have p1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) v0 := hasFDerivAt_fst
  have p2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) v0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have p3 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) v0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  set r := √(2 * Q / α) with hr
  have hrp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 2 * Q / α := Real.sq_sqrt (by positivity)
  have d1 : HasDerivAt (fun q : ℝ => √(2 * q / α)) (r / (2 * Q)) Q := by
    have h1 : HasDerivAt (fun q : ℝ => 2 * q / α) (2 / α) Q := by simpa using ((hasDerivAt_id Q).const_mul 2).div_const α
    have h2 := h1.sqrt (by positivity)
    convert h2 using 1
    rw [← hr]; field_simp; rw [hr2]; field_simp
  have d2 : HasDerivAt (fun L : ℝ => (2 * L)⁻¹) (-(1 / (2 * Λ ^ 2))) Λ := by
    have h1 : HasDerivAt (fun L : ℝ => 2 * L) 2 Λ := by simpa using (hasDerivAt_id Λ).const_mul 2
    have h2 := h1.fun_inv (by positivity)
    convert h2 using 1
    field_simp
  have t1 := (p1.fun_neg).mul (d1.comp_hasFDerivAt v0 p3)
  have t2 := (p1.pow 2).mul (d2.comp_hasFDerivAt v0 p2)
  have t3 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => Menv P v.2.1 th m v.2.2)
      (EA P hhat th m Q Λ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (Λ * EB P hhat th m Q Λ / Q) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) v0 := by
    have h1 := (Real.hasDerivAt_sqrt hQ.ne').comp_hasFDerivAt v0 p3
    have h2 := HasFDerivAt.comp (g := fun q : ℝ × ℝ => Me P q.1 (th, m, q.2)) (f := fun v : ℝ × ℝ × ℝ => (v.2.1, √v.2.2)) v0 (Me_hasFDerivAt hsel th m hQ hΛ) (p2.prodMk h1)
    have h3 : (fun v : ℝ × ℝ × ℝ => Menv P v.2.1 th m v.2.2) =ᶠ[𝓝 v0] (fun q : ℝ × ℝ => Me P q.1 (th, m, q.2)) ∘ (fun v : ℝ × ℝ × ℝ => (v.2.1, √v.2.2)) := by
      have c2 : Continuous fun v : ℝ × ℝ × ℝ => v.2.1 := by fun_prop
      have c3 : Continuous fun v : ℝ × ℝ × ℝ => v.2.2 := by fun_prop
      filter_upwards [(c2.tendsto v0).eventually (lt_mem_nhds hΛ), (c3.tendsto v0).eventually (lt_mem_nhds hQ)] with v h4 h5
      have h6 := Me_eq P h4.le th m (Real.sqrt_nonneg v.2.2)
      rw [Real.sq_sqrt h5.le] at h6
      exact h6.symm
    refine (h2.congr_of_eventuallyEq h3).congr_fderiv ?_
    have h7 : √Q * √Q = Q := Real.mul_self_sqrt hQ.le
    ext <;> simp
    · rfl
    · change 2 * Λ * EB P hhat th m Q Λ / √Q * ((√Q)⁻¹ * 2⁻¹) = Λ * EB P hhat th m Q Λ / Q
      field_simp
      rw [show √Q ^ 2 = Q from Real.sq_sqrt hQ.le]
  have t4 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => ridgeT P α th m v.2.2) ((P.lam / (2 * α * P.σ ^ 2)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) v0 := by
    have h1 := (p3.const_mul (P.lam / (2 * α * P.σ ^ 2))).const_add (P.lam / (2 * α) * (th ^ 2 + m ^ 2))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp only [ridgeT]; field_simp
  have t := ((t1.add t2).add t3).add t4
  refine (t.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv ?_
  · simp only [PhiFn, eBracket, Function.comp_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
  · ext <;> simp [PhiD, hv0]
    all_goals (first | (field_simp; done) | (field_simp; ring) | ring)

/-- The value of the envelope: `M_Λ = E g(ĥ, h*) + Λ E|ĥ − w|²`. -/
lemma Menv_split (hsel : ProxSel P hhat) (th m : ℝ) {Q Λ : ℝ} (hQ : 0 < Q) (hΛ : 0 < Λ) :
    Menv P Λ th m Q = (∫ ω, gLoss P (hhat Λ (wOf P th m ω) (hstar P ω.1)) (hstar P ω.1) ∂zPLaw Q) + Λ * EA P hhat th m Q Λ := by
  have hgm : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P (hhat Λ (wOf P th m ω) (hstar P ω.1)) (hstar P ω.1) :=
    Measurable.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) (f := fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => (hhat Λ (wOf P th m ω) (hstar P ω.1), hstar P ω.1))
      (continuous_gLoss P).measurable ((measurable_hh hsel th m Λ).prodMk ((measurable_hstar P).comp measurable_fst))
  have hAm : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => ∑ l, (hhat Λ (wOf P th m ω) (hstar P ω.1) l - wOf P th m ω l) ^ 2 :=
    Finset.measurable_fun_sum _ fun l _ => (((measurable_pi_apply l).comp (measurable_hh hsel th m Λ)).sub ((measurable_pi_apply l).comp (measurable_wOf P th m))).pow_const 2
  have : IsProbabilityMeasure (zPLaw Q) := by unfold zPLaw; infer_instance
  have i1 : Integrable (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P (hhat Λ (wOf P th m ω) (hstar P ω.1)) (hstar P ω.1)) (zPLaw Q) :=
    Integrable.of_bound hgm.aestronglyMeasurable (2 * P.σ ^ 2) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (gLoss_nonneg P _ _)]; exact gLoss_le P _ _)
  have i2 : Integrable (fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => ∑ l, (hhat Λ (wOf P th m ω) (hstar P ω.1) l - wOf P th m ω l) ^ 2) (zPLaw Q) :=
    Integrable.of_bound hAm.aestronglyMeasurable (2 * P.σ ^ 2 / Λ) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact sel_dist hsel hΛ _ _)
  have h1 := Me_eq P hΛ.le th m (Real.sqrt_nonneg Q)
  rw [Real.sq_sqrt hQ.le] at h1
  rw [← h1]
  have hsum : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P (hhat Λ (wOf P th m ω) (hstar P ω.1)) (hstar P ω.1) + Λ * ∑ l, (hhat Λ (wOf P th m ω) (hstar P ω.1) l - wOf P th m ω l) ^ 2 :=
    hgm.add (hAm.const_mul Λ)
  unfold EA
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul Λ), int_zP hQ.le hsum]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  exact env_eq_of_min P hΛ.le (hsel.isMin Λ hΛ (wp P (th, m, √Q) ξ) (hstar P ξ.1))

/-- The value of `Φ` when the first fixed-point equation holds. -/
lemma PhiFn_value (hsel : ProxSel P hhat) {α : ℝ} (hα : 0 < α) (th m : ℝ) {Q Λ : ℝ} (hQ : 0 < Q) (hΛ : 0 < Λ) (h1 : Q = α * EA P hhat th m Q Λ) :
    PhiFn P α th m (Λ * √(2 * Q / α), Λ, Q) = (∫ ω, gLoss P (hhat Λ (wOf P th m ω) (hstar P ω.1)) (hstar P ω.1) ∂zPLaw Q) + ridgeT P α th m Q := by
  have hr2 : √(2 * Q / α) ^ 2 = 2 * Q / α := Real.sq_sqrt (by positivity)
  have h2 : EA P hhat th m Q Λ = Q / α := by rw [eq_div_iff hα.ne']; linarith
  simp only [PhiFn, eBracket]
  rw [Menv_split hsel th m hQ hΛ, h2, mul_pow, hr2, show -(Λ * √(2 * Q / α)) * √(2 * Q / α) = -Λ * √(2 * Q / α) ^ 2 by ring, hr2]
  field_simp; ring

/-- **`lem:se-fixed`** (fixed points of state evolution are stationary points of `e`). Fix `θ', m`, `Q, τ > 0`,
`Λ = 1/(2τ)`, `κ = λ/σ²`, and a measurable selection `ĥ`. Then (i) the minimiser `ĥ(w, h*)` is a.s. unique;
(ii) `Φ` is differentiable at `(β, Λ, Q)` for every `β`; (iii) with `β = Λ√(2Q/α)`, `∇Φ = 0` iff
`Q = αE|ĥ − w|²` and `αE⟨w − ĥ, P⟩ = Q(1 − κτ)`; (iv) if `κτ ≠ 1`, these equations are the GAMP state-evolution fixed-point
equations `Q = ατ²E|s^hard_τ|²`, `τ = τ_r/(1 + κτ_r)`, `τ_r = −Q/(αE⟨s^hard_τ, P⟩)`; (v) at such a point
`Φ = E g(ĥ, h*) + (λ/(2α))(θ'² + m² + Q/σ²)`. -/
theorem lem_se_fixed (P : Params) {α : ℝ} (hα : 0 < α) (th m Q τ : ℝ) (hQ : 0 < Q) (hτ : 0 < τ)
    {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat) :
    let Λ := 1 / (2 * τ)
    let κ := P.lam / P.σ ^ 2
    let hh := fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ (wOf P th m ω) (hstar P ω.1)
    let eq1 := Q = α * ∫ ω, ∑ l, (hh ω l - wOf P th m ω l) ^ 2 ∂zPLaw Q
    let eq2 := α * (∫ ω, ∑ l, (wOf P th m ω l - hh ω l) * ω.2 l ∂zPLaw Q) = Q * (1 - κ * τ)
    let β := Λ * √(2 * Q / α)
    (∀ᵐ ω ∂zPLaw Q, ∀ h, IsMinOn (proxObj P Λ (wOf P th m ω) (hstar P ω.1)) Set.univ h → h = hh ω) ∧
    (∀ b, DifferentiableAt ℝ (PhiFn P α th m) (b, Λ, Q)) ∧
    (HasFDerivAt (PhiFn P α th m) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) (β, Λ, Q) ↔ eq1 ∧ eq2) ∧
    (κ * τ ≠ 1 → (eq1 ∧ eq2 ↔
      Q = α * τ ^ 2 * (∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l ^ 2 ∂zPLaw Q) ∧
      let τr := -Q / (α * ∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l * ω.2 l ∂zPLaw Q)
      τ = τr / (1 + κ * τr))) ∧
    (eq1 ∧ eq2 → PhiFn P α th m (β, Λ, Q) = (∫ ω, gLoss P (hh ω) (hstar P ω.1) ∂zPLaw Q) + ridgeT P α th m Q) := by
  intro Λ κ hh eq1 eq2 β
  have hΛ : 0 < Λ := by positivity
  have hτ' : τ = 1 / (2 * Λ) := by simp only [Λ]; field_simp
  have hσ := P.hσ
  set A := EA P hhat th m Q Λ with hA
  set B := EB P hhat th m Q Λ with hB
  have e1 : eq1 ↔ Q = α * A := Iff.rfl
  have e2 : eq2 ↔ α * B = Q * (1 - κ * τ) := Iff.rfl
  have hr2 : √(2 * Q / α) ^ 2 = 2 * Q / α := Real.sq_sqrt (by positivity)
  have hrp : 0 < √(2 * Q / α) := Real.sqrt_pos.2 (by positivity)
  refine ⟨(ae_uniq hsel th m hQ hΛ).mono fun ω h h' hm => h h' hm, fun b => (PhiFn_hasFDerivAt hsel hα th m hQ hΛ b).differentiableAt, ?_, fun hκ => ?_, fun h => PhiFn_value hsel hα th m hQ hΛ h.1⟩
  · have hd := PhiFn_hasFDerivAt hsel hα th m hQ hΛ β
    have key : HasFDerivAt (PhiFn P α th m) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) (β, Λ, Q) ↔ PhiD (-√(2 * Q / α) + β / Λ) (-(β ^ 2 / (2 * Λ ^ 2)) + A)
        (-(β * √(2 * Q / α) / (2 * Q)) + Λ * B / Q + P.lam / (2 * α * P.σ ^ 2)) = 0 :=
      ⟨fun h => hd.unique h, fun h => h ▸ hd⟩
    rw [key, PhiD_eq_zero, e1, e2]
    have c1 : -√(2 * Q / α) + β / Λ = 0 := by simp only [β]; field_simp; ring
    have c2 : -(β ^ 2 / (2 * Λ ^ 2)) + A = (α * A - Q) / α := by
      simp only [β]; rw [mul_pow, hr2]; field_simp; ring
    have c3 : -(β * √(2 * Q / α) / (2 * Q)) + Λ * B / Q + P.lam / (2 * α * P.σ ^ 2) = Λ / (α * Q) * (α * B - Q * (1 - κ * τ)) := by
      simp only [β]; rw [show Λ * √(2 * Q / α) * √(2 * Q / α) = Λ * √(2 * Q / α) ^ 2 by ring, hr2, hτ']; simp only [κ]; field_simp; ring
    rw [c2, c3]
    have hne : Λ / (α * Q) ≠ 0 := by positivity
    constructor
    · rintro ⟨-, h2, h3⟩
      have h4 := (div_eq_zero_iff.1 h2).resolve_right hα.ne'
      have h5 := (mul_eq_zero.1 h3).resolve_left hne
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h2, h3⟩
      exact ⟨c1, by rw [← h2]; simp, by rw [h3]; simp⟩
  · have s1 : ∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l ^ 2 ∂zPLaw Q = A / τ ^ 2 := by
      rw [hA, EA, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [sHard, div_pow, sub_sub]; rfl
    have s2 : ∫ ω, ∑ l, sHard P hhat th m τ ω.2 ω.1 l * ω.2 l ∂zPLaw Q = -(B / τ) := by
      rw [hB, EB, ← integral_div, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold sHard
      have e : (hhat (1 / (2 * τ)) (fun l' => bvec P th m ω.1 l' + ω.2 l') (hstar P ω.1) l - bvec P th m ω.1 l - ω.2 l) = -(wOf P th m ω l - hhat Λ (wOf P th m ω) (hstar P ω.1) l) := by
        change _ = -((bvec P th m ω.1 l + ω.2 l) - hhat (1 / (2 * τ)) (fun l' => bvec P th m ω.1 l' + ω.2 l') (hstar P ω.1) l); ring
      rw [e]; ring
    rw [s1, s2, e1, e2]
    have f1 : α * τ ^ 2 * (A / τ ^ 2) = α * A := by field_simp
    rw [f1]
    refine and_congr_right fun _ => ?_
    have f2 : -Q / (α * -(B / τ)) = Q * τ / (α * B) := by
      rcases eq_or_ne B 0 with h | h
      · simp [h]
      · field_simp
    simp only [f2]
    have hk : 1 - κ * τ ≠ 0 := fun h => hκ (by linarith)
    constructor
    · intro h
      have h6 : 1 + κ * (τ / (1 - κ * τ)) = 1 / (1 - κ * τ) := by field_simp; ring
      rw [h, mul_div_mul_left _ _ hQ.ne', h6, div_div_div_cancel_right₀ hk, div_one]
    · intro h
      have hB0 : α * B ≠ 0 := fun h0 => by rw [h0] at h; simp at h; exact hτ.ne' h
      have hden : 1 + κ * (Q * τ / (α * B)) ≠ 0 := fun h0 => by rw [h0] at h; simp at h; exact hτ.ne' h
      rw [eq_div_iff hden] at h
      have h2 : τ * (α * B + κ * (Q * τ)) = Q * τ := by
        have h3 : τ * (1 + κ * (Q * τ / (α * B))) * (α * B) = Q * τ / (α * B) * (α * B) := by rw [h]
        have h4 : Q * τ / (α * B) * (α * B) = Q * τ := div_mul_cancel₀ _ hB0
        rw [h4] at h3
        calc τ * (α * B + κ * (Q * τ)) = τ * (α * B + κ * (Q * τ / (α * B) * (α * B))) := by rw [h4]
          _ = τ * (1 + κ * (Q * τ / (α * B))) * (α * B) := by ring
          _ = Q * τ := h3
      have h3 : α * B + κ * (Q * τ) = Q := mul_left_cancel₀ hτ.ne' (by linarith)
      linarith

/-! ### `prop:amp` -/

lemma mp_scaleV {Q : ℝ} (hQ : 0 ≤ Q) : MeasurePreserving (fun x : Fin 2 → ℝ => (fun l => √Q * x l : Fin 2 → ℝ)) (gaussV (E := Fin 2) 1) (gaussV (E := Fin 2) Q.toNNReal) := by
  have h1 : MeasurePreserving (fun x : ℝ => √Q * x) (gaussianReal 0 1) (gaussianReal 0 Q.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hQ, Real.coe_toNNReal _ hQ]
  exact measurePreserving_pi _ _ fun _ => h1

/-- Expectations of `(z, Pⁱ, Pʲ)` in terms of independent standard variables. -/
lemma seLaw_pair_int {T : ℕ} {M : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ} (hM : M.PosSemidef) (i j : Fin (T + 1)) (hii : 0 < M i i)
    {f : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω.1, Pat ω.2 i, Pat ω.2 j) ∂seLaw T M = ∫ q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
      f (q.1, (fun l => √(M i i) * q.2.1 l), fun l => M j i / M i i * (√(M i i) * q.2.1 l) + √(M j j - M j i ^ 2 / M i i) * q.2.2 l)
        ∂(zLaw.prod ((gaussV (E := Fin 2) 1).prod (gaussV (E := Fin 2) 1))) := by
  obtain ⟨hv, hl⟩ := seLaw_pair_eq hM i j hii
  set v := M j j - M j i ^ 2 / M i i
  set g := M j i / M i i
  have m1 : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))) => (ω.1, Pat ω.2 i, Pat ω.2 j) :=
    measurable_fst.prodMk (((pat_measurable i).comp measurable_snd).prodMk ((pat_measurable j).comp measurable_snd))
  have m2 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => (q.1, q.2.1, (fun l => g * q.2.1 l + q.2.2 l : Fin 2 → ℝ)) := by fun_prop
  have m3 := (MeasurePreserving.id zLaw).prod ((mp_scaleV hii.le).prod (mp_scaleV hv))
  have a1 := integral_map (μ := seLaw T M) m1.aemeasurable hf.aestronglyMeasurable
  have a2 := integral_map (μ := zLaw.prod ((gaussV (E := Fin 2) (M i i).toNNReal).prod (gaussV (E := Fin 2) v.toNNReal))) m2.aemeasurable hf.aestronglyMeasurable
  have a3 := integral_map (μ := zLaw.prod ((gaussV (E := Fin 2) 1).prod (gaussV (E := Fin 2) 1))) m3.measurable.aemeasurable (hf.comp m2).aestronglyMeasurable
  rw [m3.map_eq] at a3
  rw [hl] at a1
  exact a1.symm.trans (a2.trans a3)

/-- `U_amp` at horizon `t + 1` in terms of independent standard variables. -/
lemma Uamp_pair (P : Params) (α th m : ℝ) (t : ℕ) (as : ℕ → ℝ) (S : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) (K : ℕ → ℕ → ℝ)
    (hM : (Kfin K (t + 1)).PosSemidef) (hii : 0 < K t t)
    (hG : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P (fun l => bvec P th m q.1 l + q.2.2 l + as t * S t q.2.1 q.1 l) (hstar P q.1)) :
    Uamp P α th m (t + 1) (Nat.succ_pos _) (Kfin K (t + 1)) as S = (∫ q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
      gLoss P (fun l => bvec P th m q.1 l + (K (t + 1) t / K t t * (√(K t t) * q.2.1 l) + √(K (t + 1) (t + 1) - K (t + 1) t ^ 2 / K t t) * q.2.2 l) +
        as t * S t (fun l => √(K t t) * q.2.1 l) q.1 l) (hstar P q.1) ∂(zLaw.prod ((gaussV (E := Fin 2) 1).prod (gaussV (E := Fin 2) 1)))) + ridgeT P α th m (K (t + 1) (t + 1)) :=
  congrArg (· + ridgeT P α th m (K (t + 1) (t + 1))) (seLaw_pair_int hM ⟨t, by omega⟩ (Fin.last (t + 1)) hii hG)

/-- The diagonal of the state evolution in terms of standard variables. -/
lemma SE_diag {α : ℝ} (t : ℕ) (as : ℕ → ℝ) (S : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)) (K : ℕ → ℕ → ℝ)
    (hM : (Kfin K (t + 1)).PosSemidef) (hii : 0 ≤ K t t) (hK : IsSE α (t + 1) (Kfin K (t + 1)) as S)
    (hS : Measurable fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => S t q.1 q.2) :
    K (t + 1) (t + 1) = α * ∫ ξ : Xi, ∑ l, (as t * S t (fun l => √(K t t) * ξ.2 l) ξ.1 l) ^ 2 ∂xiLaw := by
  let i : Fin (t + 1) := ⟨t, by omega⟩
  have h1 : K (t + 1) (t + 1) = α * as t * as t * ∫ ω, ∑ l, S t (Pat ω.2 i.castSucc) ω.1 l * S t (Pat ω.2 i.castSucc) ω.1 l ∂seLaw (t + 1) (Kfin K (t + 1)) := by
    simpa only [Kfin, i, Fin.val_succ] using hK.2 i i
  have h2 := seLaw_eval_mp hM i.castSucc
  have hm : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => ∑ l, S t ω.2 ω.1 l * S t ω.2 ω.1 l :=
    Finset.measurable_fun_sum _ fun l _ => by
      have a : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => S t ω.2 ω.1 l := (measurable_pi_apply l).comp (hS.comp (measurable_snd.prodMk measurable_fst))
      exact a.mul a
  have h3 := integral_map (μ := seLaw (t + 1) (Kfin K (t + 1))) h2.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h2.map_eq] at h3
  have h4 : ∫ ω, ∑ l, S t ω.2 ω.1 l * S t ω.2 ω.1 l ∂zPLaw (K t t) = _ := int_zP hii hm
  have h5 : ∫ ξ : Xi, ∑ l, (as t * S t (fun l => √(K t t) * ξ.2 l) ξ.1 l) ^ 2 ∂xiLaw =
      (as t * as t) * ∫ ξ : Xi, ∑ l, S t (fun l => √(K t t) * ξ.2 l) ξ.1 l * S t (fun l => √(K t t) * ξ.2 l) ξ.1 l ∂xiLaw := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [Fin.sum_univ_two]; ring
  have h6 : K (t + 1) (t + 1) = α * as t * as t * ∫ ω, ∑ l, S t ω.2 ω.1 l * S t ω.2 ω.1 l ∂zPLaw (K t t) := h1.trans (congrArg (α * as t * as t * ·) h3.symm)
  rw [h6, h4, h5]; ring

/-- Convergence of the proximal map along the recursion, at a point of uniqueness. -/
lemma prox_seq (hsel : ProxSel P hhat) (th m : ℝ) {τ : ℝ} (hτ : 0 < τ) {t k : ℕ → ℝ} (ht : ∀ j, 0 < t j) (htl : Tendsto t atTop (𝓝 τ)) {Q : ℝ} (hkl : Tendsto k atTop (𝓝 Q))
    (z : Fin 2 × Fin 2 → ℝ) (U : Fin 2 → ℝ) (hu : Uniq P (1 / (2 * τ)) (wOf P th m (z, fun l => √Q * U l)) (hstar P z) (hhat (1 / (2 * τ)) (wOf P th m (z, fun l => √Q * U l)) (hstar P z))) :
    Tendsto (fun j => hhat (1 / (2 * t j)) (wOf P th m (z, fun l => √(k j) * U l)) (hstar P z)) atTop (𝓝 (hhat (1 / (2 * τ)) (wOf P th m (z, fun l => √Q * U l)) (hstar P z))) := by
  refine prox_tendsto P (show 0 < 1 / (2 * τ) by positivity) (tendsto_const_nhds.div (htl.const_mul 2) (mul_pos two_pos hτ).ne') (tendsto_pi_nhds.2 fun l => ?_)
    (Eventually.of_forall fun j => hsel.isMin (1 / (2 * t j)) (by have := ht j; positivity) _ _) hu
  exact (((Real.continuous_sqrt.tendsto Q).comp hkl).mul_const _).const_add _

/-- **`prop:amp`** (achievability). Fix `θ', m`, `τ > 0`, a bounded Lipschitz `s₀`, and `τ_t, a_t > 0` with
`τ_t, a_t → τ`. If the unsmoothed recursion converges in the two-time sense to `Q > 0`, then, with
`Λ = 1/(2τ)`, `limsup_d min_Q 𝓛_n(Q) ≤ E g(ĥ_Λ(w,h*), h*) + (λ/(2α))(θ'² + m² + Q/σ²)` in probability, and `(Q, τ)`
satisfies the first equation of `eq:se-fixed`. -/
theorem prop_amp (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (th m τ : ℝ) (hτ : 0 < τ) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hsel : ProxSel P hhat)
    {s0 : (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ)} (hs0 : AdmOut s0) {τs as : ℕ → ℝ}
    (hτs : ∀ t, 0 < τs t) (has : ∀ t, 0 < as t) (hτl : Tendsto τs atTop (𝓝 τ)) (hal : Tendsto as atTop (𝓝 τ))
    {K : ℕ → ℕ → ℝ} {Q : ℝ} (hQ : 0 < Q) (hconv : TwoTimeConv P α th m hhat s0 τs as K Q) :
    let Λ := 1 / (2 * τ)
    let hh := fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => hhat Λ (wOf P th m ω) (hstar P ω.1)
    (∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤
      (∫ ω, gLoss P (hh ω) (hstar P ω.1) ∂zPLaw Q) + ridgeT P α th m Q + ε}) ∧
    Q = α * ∫ ω, ∑ l, (hh ω l - wOf P th m ω l) ^ 2 ∂zPLaw Q := by
  intro Λ hh
  have hΛ : 0 < Λ := by positivity
  obtain ⟨hK, hpos, hKQ, hKQ'⟩ := hconv
  have hα := hS.hα
  set S := sSched P hhat th m s0 τs with hSd
  have hKQ1 : Tendsto (fun k => K (k + 1) (k + 1)) atTop (𝓝 Q) := hKQ.comp (tendsto_add_atTop_nat 1)
  have hKQ2 : Tendsto (fun k => K (k + 1 + 1) (k + 1 + 1)) atTop (𝓝 Q) := hKQ1.comp (tendsto_add_atTop_nat 1)
  have hKQ3 : Tendsto (fun k => K (k + 1 + 1) (k + 1)) atTop (𝓝 Q) := hKQ'.comp (tendsto_add_atTop_nat 1)
  have hτ1 : Tendsto (fun k => τs (k + 1)) atTop (𝓝 τ) := hτl.comp (tendsto_add_atTop_nat 1)
  have ha1 : Tendsto (fun k => as (k + 1)) atTop (𝓝 τ) := hal.comp (tendsto_add_atTop_nat 1)
  have hsm : ∀ t, Measurable fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => S t q.1 q.2 := fun t => sSched_measurable P hsel th m hs0 τs t
  have hsb : ∀ t, ∃ B, ∀ p z l, |S t p z l| ≤ B := fun t => sSched_bdd P hsel th m hs0 hτs t
  have hpsd : ∀ T, (Kfin K T).PosSemidef := fun T => Kfin_posSemidef P hα th m hsel hs0 hτs (hK T)
  have huq : ∀ᵐ ξ ∂xiLaw, Uniq P Λ (wOf P th m (ξ.1, fun l => √Q * ξ.2 l)) (hstar P ξ.1) (hhat Λ (wOf P th m (ξ.1, fun l => √Q * ξ.2 l)) (hstar P ξ.1)) :=
    (mp_scale Q hQ.le).quasiMeasurePreserving.ae (ae_uniq hsel th m hQ hΛ)
  have hlim : ∀ ξ : Xi, Uniq P Λ (wOf P th m (ξ.1, fun l => √Q * ξ.2 l)) (hstar P ξ.1) (hhat Λ (wOf P th m (ξ.1, fun l => √Q * ξ.2 l)) (hstar P ξ.1)) →
      ∀ l, Tendsto (fun k => as (k + 1) * S (k + 1) (fun l => √(K (k + 1) (k + 1)) * ξ.2 l) ξ.1 l) atTop
        (𝓝 (hh (ξ.1, fun l => √Q * ξ.2 l) l - wOf P th m (ξ.1, fun l => √Q * ξ.2 l) l)) := fun ξ hu l => by
    have h1 := (tendsto_pi_nhds.1 (prox_seq hsel th m hτ (fun k => hτs (k + 1)) hτ1 hKQ1 ξ.1 ξ.2 hu)) l
    have h2 : Tendsto (fun k => √(K (k + 1) (k + 1)) * ξ.2 l) atTop (𝓝 (√Q * ξ.2 l)) := ((Real.continuous_sqrt.tendsto Q).comp hKQ1).mul_const _
    have h3 := ha1.mul (((h1.sub_const (bvec P th m ξ.1 l)).sub h2).div hτ1 hτ.ne')
    have h4 : ∀ x b p : ℝ, τ * ((x - b - p) / τ) = x - (b + p) := fun x b p => by field_simp; ring
    rw [h4] at h3
    exact h3
  have habs : ∀ k p z l, |S (k + 1) p z l| ≤ 2 * P.σ / √(τs (k + 1)) := fun k p z l => sHard_abs_le P hsel th m (hτs (k + 1)) p z l
  clear_value S
  constructor
  · -- the risk
    set V := (∫ ω, gLoss P (hh ω) (hstar P ω.1) ∂zPLaw Q) with hV
    let law3 : Measure ((Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) := zLaw.prod ((gaussV (E := Fin 2) 1).prod (gaussV (E := Fin 2) 1))
    let g : ℕ → ℝ := fun k => K (k + 1 + 1) (k + 1) / K (k + 1) (k + 1)
    let v : ℕ → ℝ := fun k => K (k + 1 + 1) (k + 1 + 1) - K (k + 1 + 1) (k + 1) ^ 2 / K (k + 1) (k + 1)
    let G : ℕ → (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun k q => gLoss P (fun l => bvec P th m q.1 l + q.2.2 l + as (k + 1) * S (k + 1) q.2.1 q.1 l) (hstar P q.1)
    have hGm : ∀ k, Measurable (G k) := fun k => by
      have h1 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => (fun l => bvec P th m q.1 l + q.2.2 l + as (k + 1) * S (k + 1) q.2.1 q.1 l : Fin 2 → ℝ) := by
        refine measurable_pi_iff.2 fun l => ?_
        have a1 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => S (k + 1) q.2.1 q.1 l :=
          (measurable_pi_apply l).comp ((hsm (k + 1)).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
        have a2 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => bvec P th m q.1 l := (measurable_pi_apply l).comp ((measurable_bvec P th m).comp measurable_fst)
        exact (a2.add (by fun_prop)).add (a1.const_mul _)
      exact Measurable.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2)
        (f := fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => ((fun l => bvec P th m q.1 l + q.2.2 l + as (k + 1) * S (k + 1) q.2.1 q.1 l : Fin 2 → ℝ), hstar P q.1))
        (continuous_gLoss P).measurable (h1.prodMk ((measurable_hstar P).comp measurable_fst))
    let R : ℕ → (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun k q =>
      (q.1, (fun l => √(K (k + 1) (k + 1)) * q.2.1 l), fun l => g k * (√(K (k + 1) (k + 1)) * q.2.1 l) + √(v k) * q.2.2 l)
    have hU : ∀ k, Uamp P α th m (k + 1 + 1) (Nat.succ_pos _) (Kfin K (k + 1 + 1)) as S = (∫ q, G k (R k q) ∂law3) + ridgeT P α th m (K (k + 1 + 1) (k + 1 + 1)) := fun k =>
      Uamp_pair P α th m (k + 1) as S K (hpsd _) (hpos _ (by omega)) (hGm k)
    have hvl : Tendsto v atTop (𝓝 0) := by
      have h := hKQ2.sub ((hKQ3.pow 2).div hKQ1 hQ.ne')
      rwa [show Q - Q ^ 2 / Q = 0 by field_simp; ring] at h
    have hgl : Tendsto g atTop (𝓝 1) := by
      have h := hKQ3.div hKQ1 hQ.ne'
      rwa [div_self hQ.ne'] at h
    have hRm : ∀ k, Measurable (R k) := fun k => by simp only [R]; fun_prop
    have hint : Tendsto (fun k => ∫ q, G k (R k q) ∂law3) atTop (𝓝 V) := by
      have hV' : V = ∫ q, gLoss P (hh (q.1, fun l => √Q * q.2.1 l)) (hstar P q.1) ∂law3 := by
        have hgm : Measurable fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P (hh ω) (hstar P ω.1) :=
          Measurable.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) (f := fun ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => (hh ω, hstar P ω.1))
            (continuous_gLoss P).measurable ((measurable_hh hsel th m Λ).prodMk ((measurable_hstar P).comp measurable_fst))
        have m4 : MeasurePreserving (fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => (q.1, q.2.1)) law3 xiLaw := (MeasurePreserving.id zLaw).prod measurePreserving_fst
        have m5 := (mp_scale Q hQ.le).comp m4
        rw [hV, ← m5.map_eq, integral_map m5.measurable.aemeasurable hgm.aestronglyMeasurable]; rfl
      rw [hV']
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * P.σ ^ 2) (fun k => ((hGm k).comp (hRm k)).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (gLoss_nonneg P _ _)]; exact gLoss_le P _ _) ?_
      have m4 : MeasurePreserving (fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => (q.1, q.2.1)) law3 xiLaw := (MeasurePreserving.id zLaw).prod measurePreserving_fst
      filter_upwards [m4.quasiMeasurePreserving.ae huq] with q hq
      have h1 := hlim (q.1, q.2.1) hq
      have h2 : Tendsto (fun k => (fun l => bvec P th m q.1 l + (R k q).2.2 l + as (k + 1) * S (k + 1) (R k q).2.1 q.1 l : Fin 2 → ℝ)) atTop (𝓝 (hh (q.1, fun l => √Q * q.2.1 l))) := by
        refine tendsto_pi_nhds.2 fun l => ?_
        have h3 : Tendsto (fun k => (R k q).2.2 l) atTop (𝓝 (1 * (√Q * q.2.1 l) + √0 * q.2.2 l)) :=
          (hgl.mul (((Real.continuous_sqrt.tendsto Q).comp hKQ1).mul_const _)).add (((Real.continuous_sqrt.tendsto 0).comp hvl).mul_const _)
        refine ((h3.const_add (bvec P th m q.1 l)).add (h1 l)).trans (le_of_eq ?_)
        congr 1
        simp only [wOf, Real.sqrt_zero]; ring
      exact Tendsto.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) (f := fun k => ((fun l => bvec P th m q.1 l + (R k q).2.2 l + as (k + 1) * S (k + 1) (R k q).2.1 q.1 l : Fin 2 → ℝ), hstar P q.1))
        ((continuous_gLoss P).tendsto (hh (q.1, fun l => √Q * q.2.1 l), hstar P q.1)) (h2.prodMk_nhds tendsto_const_nhds)
    have hrl : Tendsto (fun k => ridgeT P α th m (K (k + 1 + 1) (k + 1 + 1))) atTop (𝓝 (ridgeT P α th m Q)) := by
      have h : Continuous (ridgeT P α th m) := by unfold ridgeT; fun_prop
      exact (h.tendsto Q).comp hKQ2
    intro ε hε
    obtain ⟨k, hk⟩ := ((hint.add hrl).eventually (gt_mem_nhds (show V + ridgeT P α th m Q < V + ridgeT P α th m Q + ε / 2 by linarith))).exists
    have h := prop_ampub_bdd P hS th m (k + 1 + 1) (Nat.succ_pos _) as S (fun t _ => hsm t) (fun t _ => hsb t) (Kfin K (k + 1 + 1)) (hK _) (ε / 2) (half_pos hε)
    refine GaussianComparison.Limit.probTo1_mono' (fun j x hx => ?_) h
    have hx' : minRisk P (u j) (Qs j) x Set.univ ≤ _ := hx
    rw [hU k] at hx'
    exact hx'.trans (by linarith)
  · -- the first fixed-point equation
    have hKk : ∀ k, K (k + 1 + 1) (k + 1 + 1) = α * ∫ ξ : Xi, ∑ l, (as (k + 1) * S (k + 1) (fun l => √(K (k + 1) (k + 1)) * ξ.2 l) ξ.1 l) ^ 2 ∂xiLaw := fun k =>
      SE_diag (k + 1) as S K (hpsd _) (hpos _ (by omega)).le (hK _) (hsm _)
    have hE : ∫ ω, ∑ l, (hh ω l - wOf P th m ω l) ^ 2 ∂zPLaw Q = ∫ ξ : Xi, ∑ l, (hh (ξ.1, fun l => √Q * ξ.2 l) l - wOf P th m (ξ.1, fun l => √Q * ξ.2 l) l) ^ 2 ∂xiLaw :=
      int_zP hQ.le (Finset.measurable_fun_sum _ fun l _ => (((measurable_pi_apply l).comp (measurable_hh hsel th m Λ)).sub ((measurable_pi_apply l).comp (measurable_wOf P th m))).pow_const 2)
    have hbd : Tendsto (fun k => as (k + 1) * (2 * P.σ / √(τs (k + 1)))) atTop (𝓝 (τ * (2 * P.σ / √τ))) :=
      ha1.mul (tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto τ).comp hτ1) (Real.sqrt_pos.2 hτ).ne')
    obtain ⟨C, hC⟩ := hbd.bddAbove_range
    have hC' : ∀ k, as (k + 1) * (2 * P.σ / √(τs (k + 1))) ≤ C := fun k => hC ⟨k, rfl⟩
    have hT : Tendsto (fun k => ∫ ξ : Xi, ∑ l, (as (k + 1) * S (k + 1) (fun l => √(K (k + 1) (k + 1)) * ξ.2 l) ξ.1 l) ^ 2 ∂xiLaw) atTop
        (𝓝 (∫ ξ : Xi, ∑ l, (hh (ξ.1, fun l => √Q * ξ.2 l) l - wOf P th m (ξ.1, fun l => √Q * ξ.2 l) l) ^ 2 ∂xiLaw)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ∑ _l : Fin 2, C ^ 2) (fun k => ?_) (integrable_const _) (fun k => ae_of_all _ fun ξ => ?_) ?_
      · refine (Finset.measurable_fun_sum _ fun l _ => ?_).aestronglyMeasurable
        have a0 : Measurable fun ξ : Xi => ((fun l => √(K (k + 1) (k + 1)) * ξ.2 l : Fin 2 → ℝ), ξ.1) := by fun_prop
        have a : Measurable fun ξ : Xi => S (k + 1) (fun l => √(K (k + 1) (k + 1)) * ξ.2 l) ξ.1 l := (measurable_pi_apply l).comp ((hsm (k + 1)).comp a0)
        exact (a.const_mul _).pow_const 2
      · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun l _ => ?_
        have a1 := habs k (fun l => √(K (k + 1) (k + 1)) * ξ.2 l) ξ.1 l
        have a2 : |as (k + 1) * S (k + 1) (fun l => √(K (k + 1) (k + 1)) * ξ.2 l) ξ.1 l| ≤ C := by
          rw [abs_mul, abs_of_pos (has _)]
          exact (mul_le_mul_of_nonneg_left a1 (has _).le).trans (hC' k)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
      · filter_upwards [huq] with ξ hξ
        exact tendsto_finsetSum _ fun l _ => (hlim ξ hξ l).pow 2
    have h1 := hT.const_mul α
    rw [← hE] at h1
    exact tendsto_nhds_unique hKQ2 (h1.congr fun k => (hKk k).symm)

end GaussianComparison.Attention
