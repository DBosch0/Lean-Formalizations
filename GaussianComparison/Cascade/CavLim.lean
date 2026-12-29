/-
Paper V, `app:cavity`: systems whose fresh field is linear in independent Gaussians, and the one-step comparison.

`lcSys` gives the hypotheses of `core` for such a system. `step` compares it with a cascade that shares only the leaf with
the reference system, and evaluates the latter (`CavEval.lean`).

Everything here is proved.
-/
import GaussianComparison.Cascade.CavEval
import GaussianComparison.Cascade.CavGauss
import GaussianComparison.Cascade.TinExt
import GaussianComparison.Cascade.HuberIn

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Exponential moments -/

section Fiber

variable {Ω S0 N Y : Type} [MeasurableSpace Ω] [MeasurableSpace S0] [Countable S0] [MeasurableSingletonClass S0] [MeasurableSpace N]
  [MeasurableSpace Y]

/-- Exponential moments, one configuration at a time. -/
lemma EB_fiber {P : Measure Ω} [IsProbabilityMeasure P] {κ0 : Kernel Ω S0} [IsMarkovKernel κ0] {κN : Measure N} [IsProbabilityMeasure κN]
    {Q : Measure Y} [IsProbabilityMeasure Q] {W : Ω × Y → S0 × N → ℝ} (hm : Measurable (Function.uncurry W)) {c : Ω → ℝ}
    (hc : Integrable c P) (h : ∀ ω s, Integrable (fun q : N × Y => exp (4 * |W (ω, q.2) (s, q.1)|)) (κN.prod Q) ∧
      ∫ q : N × Y, exp (4 * |W (ω, q.2) (s, q.1)|) ∂κN.prod Q ≤ c ω) :
    EB (P.prod Q) (KK κ0 κN) W (∫ ω, c ω ∂P) := by
  have hc0 : ∀ ω, 0 ≤ c ω := fun ω => by
    have hne : Nonempty S0 := nonempty_of_isProbabilityMeasure (κ0 ω)
    exact (integral_nonneg fun q => (exp_pos _).le).trans (h ω hne.some).2
  set F : (Ω × Y) × (S0 × N) → ℝ := fun q => exp (4 * |W q.1 q.2|) with hF
  have mF : Measurable F := (hm.abs.const_mul 4).exp
  have key : ∫⁻ q, ENNReal.ofReal (F q) ∂((P.prod Q) ⊗ₘ (KK κ0 κN)) ≤ ENNReal.ofReal (∫ ω, c ω ∂P) := by
    have mE : Measurable fun q => ENNReal.ofReal (F q) := mF.ennreal_ofReal
    rw [Measure.lintegral_compProd mE, lintegral_prod _ (Measurable.aemeasurable (Measurable.lintegral_kernel_prod_right'
      (κ := KK κ0 κN) mE)), ofReal_integral_eq_lintegral_ofReal hc (Eventually.of_forall hc0)]
    refine lintegral_mono fun ω => ?_
    have e1 : ∀ y, ∫⁻ p, ENNReal.ofReal (F ((ω, y), p)) ∂KK κ0 κN (ω, y) = ∫⁻ s, ∫⁻ ν, ENNReal.ofReal (F ((ω, y), (s, ν))) ∂κN ∂κ0 ω := fun y => by
      rw [KK_apply]
      exact lintegral_prod _ (mE.comp measurable_prodMk_left).aemeasurable
    simp only [e1]
    rw [lintegral_lintegral_swap]
    · calc _ ≤ ∫⁻ s, ENNReal.ofReal (c ω) ∂κ0 ω := lintegral_mono fun s => by
            have h1 := h ω s
            rw [lintegral_lintegral_swap]
            · have m2 : Measurable fun q : N × Y => ENNReal.ofReal (F ((ω, q.2), (s, q.1))) := mE.comp (by fun_prop)
              rw [← lintegral_prod (fun q : N × Y => ENNReal.ofReal (F ((ω, q.2), (s, q.1)))) m2.aemeasurable,
                ← ofReal_integral_eq_lintegral_ofReal h1.1 (Eventually.of_forall fun q => (exp_pos _).le)]
              exact ENNReal.ofReal_le_ofReal h1.2
            · exact (mE.comp (f := fun q : Y × N => ((ω, q.1), (s, q.2))) (by fun_prop)).aemeasurable
        _ = _ := by simp
    · have m3 : Measurable fun q : (Y × S0) × N => ENNReal.ofReal (F ((ω, q.1.1), (q.1.2, q.2))) := mE.comp (by fun_prop)
      exact m3.lintegral_prod_right'.aemeasurable
  have hi : Integrable F ((P.prod Q) ⊗ₘ (KK κ0 κN)) := by
    refine ⟨mF.aestronglyMeasurable, ?_⟩
    have e1 : ∀ q, ‖F q‖ₑ = ENNReal.ofReal (F q) := fun q => Real.eNorm_of_nonneg (exp_pos _).le
    simp only [HasFiniteIntegral, e1]
    exact key.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm, hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => (exp_pos _).le) mF.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg hc0) key

variable {K : ℕ} {I J : Type} [Countable I] [Countable J]

/-- Exponential moments of the norm of a field with noise. -/
lemma exp_norm_two (φ : Fin K → I →₀ ℝ) (ψ : Fin K → J →₀ ℝ) {V t : ℝ} (ht : 0 ≤ t) (hv : ∀ a, lc (φ a) (φ a) + lc (ψ a) (ψ a) ≤ V) :
    Integrable (fun q : (J → ℝ) × (I → ℝ) => exp (t * ‖fun a => lc q.2 (φ a) + lc q.1 (ψ a)‖)) ((gInf J).prod (gInf I)) ∧
      ∫ q : (J → ℝ) × (I → ℝ), exp (t * ‖fun a => lc q.2 (φ a) + lc q.1 (ψ a)‖) ∂(gInf J).prod (gInf I) ≤
        1 + K * (2 * exp (t ^ 2 * V / 2)) := by
  classical
  set f : Fin K → J ⊕ I →₀ ℝ := fun a => (ψ a).mapDomain Sum.inl + (φ a).mapDomain Sum.inr
  have e1 : ∀ (q : (J → ℝ) × (I → ℝ)) a, lc (Sum.elim q.1 q.2) (f a) = lc q.2 (φ a) + lc q.1 (ψ a) := fun q a => by
    simp only [f, map_add, lc_mapDomain]
    rw [add_comm]; rfl
  have e2 : ∀ a, lc (f a) (f a) = lc (φ a) (φ a) + lc (ψ a) (ψ a) := fun a => by
    have i1 : ∀ i, f a (Sum.inl i) = ψ a i := fun i => by
      simp only [f, Finsupp.add_apply]
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    have i2 : ∀ i, f a (Sum.inr i) = φ a i := fun i => by
      simp only [f, Finsupp.add_apply]
      rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
    have : (f a : J ⊕ I → ℝ) = Sum.elim (ψ a) (φ a) := by funext i; cases i <;> simp [i1, i2]
    rw [this]; exact e1 (ψ a, φ a) a
  have h := exp_norm f (x := t) (v := V) fun a => (e2 a).trans_le (hv a)
  rw [abs_of_nonneg ht] at h
  have hmp := gInf_elim (A := J) (B := I)
  have i1 := hmp.integrable_comp_of_integrable h.1
  have e3 : (fun ξ : J ⊕ I → ℝ => exp (t * ‖fun a => lc ξ (f a)‖)) ∘ (fun q : (J → ℝ) × (I → ℝ) => (Sum.elim q.1 q.2 : J ⊕ I → ℝ)) =
      fun q => exp (t * ‖fun a => lc q.2 (φ a) + lc q.1 (ψ a)‖) := by funext q; simp only [Function.comp_apply, e1]
  rw [e3] at i1
  refine ⟨i1, le_trans (le_of_eq ?_) h.2⟩
  rw [← mp_int hmp (g := fun ξ => exp (t * ‖fun a => lc ξ (f a)‖)) h.1.1]
  exact integral_congr_ae (Eventually.of_forall fun q => by dsimp only; simp only [e1])

end Fiber

/-! ### Systems with a linear fresh field -/

section LC

variable {K : ℕ} {X : Type} [Finite X]

/-- The exponent `θ − v_x(h)`. -/
def 𝒲v (v : X → (Fin K → ℝ) → ℝ) (θ : Unit → ℝ) (x : X) (h : Fin K → ℝ) : ℝ := θ () - v x h

/-- The hypotheses on the function `v`. -/
structure VOK (v : X → (Fin K → ℝ) → ℝ) (cL : NNReal) (V0 : ℝ) : Prop where
  lip : ∀ x, LipschitzWith cL (v x)
  v0 : ∀ x, |v x 0| ≤ V0

lemma VOK.cont {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ} (hv : VOK v cL V0) (x : X) :
    Continuous fun p : (Unit → ℝ) × (Fin K → ℝ) => 𝒲v v p.1 x p.2 := by
  unfold 𝒲v; exact ((continuous_apply ()).comp continuous_fst).sub ((hv.lip x).continuous.comp continuous_snd)

/-- The bound on the exponential moments. -/
def cE (K : ℕ) (cL V0 Θ V : ℝ) : ℝ := exp (4 * (Θ + V0)) * (1 + K * (2 * exp ((4 * cL) ^ 2 * V / 2)))

variable {Ω S0 I J : Type} [MeasurableSpace Ω] [MeasurableSpace S0] [Countable S0] [MeasurableSingletonClass S0] [Countable I] [Countable J]

/-- The field. -/
def hv' (φ : Ω → S0 → Fin K → I →₀ ℝ) (ψ : Ω → S0 → Fin K → J →₀ ℝ) (ω : Ω) (s : S0) (ν : J → ℝ) (y : I → ℝ) (a : Fin K) : ℝ :=
  lc y (φ ω s a) + lc ν (ψ ω s a)

lemma lcSys {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ} (hv : VOK v cL V0) {P : Measure Ω} [IsProbabilityMeasure P]
    {κ0 : Kernel Ω S0} [IsMarkovKernel κ0] {xx : S0 → X} {θ : Ω → S0 → ℝ} (hθ : ∀ s, Measurable fun ω => θ ω s)
    {φ : Ω → S0 → Fin K → I →₀ ℝ} {ψ : Ω → S0 → Fin K → J →₀ ℝ} (hφ : ∀ s a, Measurable fun q : Ω × (I → ℝ) => lc q.2 (φ q.1 s a))
    (hψ : ∀ s a, Measurable fun q : Ω × (J → ℝ) => lc q.2 (ψ q.1 s a)) {Θ V : Ω → ℝ} (hΘ : ∀ ω s, |θ ω s| ≤ Θ ω)
    (hV : ∀ ω s a, lc (φ ω s a) (φ ω s a) + lc (ψ ω s a) (ψ ω s a) ≤ V ω) {C : ℝ}
    (hi : Integrable (fun ω => cE K cL V0 (Θ ω) (V ω)) P) (hC : ∫ ω, cE K cL V0 (Θ ω) (V ω) ∂P ≤ C) :
    SysOK (𝒲v v) P κ0 (gInf J) (gInf I) (fun ω s _ => θ ω s) xx (hv' φ ψ)
      (fun ω s s' => Matrix.of fun d d' => lc (φ ω s d) (φ ω s' d'))
      (fun ω s => Matrix.of fun d d' => lc (φ ω s d) (φ ω s d') + lc (ψ ω s d) (ψ ω s d')) C := by
  have mh : ∀ s, Measurable fun q : Ω × (J → ℝ) × (I → ℝ) => hv' φ ψ q.1 s q.2.1 q.2.2 := fun s =>
    measurable_pi_iff.2 fun a => ((hφ s a).comp (f := fun q : Ω × (J → ℝ) × (I → ℝ) => (q.1, q.2.2)) (by fun_prop)).add
      ((hψ s a).comp (f := fun q : Ω × (J → ℝ) × (I → ℝ) => (q.1, q.2.1)) (by fun_prop))
  refine ⟨fun ω => FldOK_lc (φ ω) (ψ ω), ?_, mh⟩
  have hm : Measurable (Function.uncurry (WW (𝒲v v) (fun ω s _ => θ ω s) xx (hv' φ ψ))) := by
    have : Measurable fun q : S0 × (Ω × (J → ℝ) × (I → ℝ)) => θ q.2.1 q.1 - v (xx q.1) (hv' φ ψ q.2.1 q.1 q.2.2.1 q.2.2.2) :=
      measurable_from_prod_countable_right fun s =>
        ((hθ s).comp measurable_fst).sub ((hv.lip (xx s)).continuous.measurable.comp (mh s))
    exact this.comp (f := fun q : (Ω × (I → ℝ)) × (S0 × (J → ℝ)) => (q.2.1, (q.1.1, q.2.2, q.1.2))) (by fun_prop)
  have h := EB_fiber (P := P) (κ0 := κ0) (κN := gInf J) (Q := gInf I) hm hi fun ω s => by
    have h1 := exp_norm_two (φ ω s) (ψ ω s) (V := V ω) (t := 4 * cL) (by positivity) (hV ω s)
    have hb : ∀ q : (J → ℝ) × (I → ℝ), exp (4 * |WW (𝒲v v) (fun ω s _ => θ ω s) xx (hv' φ ψ) (ω, q.2) (s, q.1)|) ≤
        exp (4 * (Θ ω + V0)) * exp (4 * cL * ‖fun a => lc q.2 (φ ω s a) + lc q.1 (ψ ω s a)‖) := fun q => by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have h2 := TinExt.abs_u_le (hv.lip (xx s)) (hv' φ ψ ω s q.1 q.2)
      have h3 := hΘ ω s
      have h4 := hv.v0 (xx s)
      have h5 := abs_sub (θ ω s) (v (xx s) (hv' φ ψ ω s q.1 q.2))
      show 4 * |θ ω s - v (xx s) (hv' φ ψ ω s q.1 q.2)| ≤ _
      have e : ‖hv' φ ψ ω s q.1 q.2‖ = ‖fun a => lc q.2 (φ ω s a) + lc q.1 (ψ ω s a)‖ := rfl
      rw [e] at h2; linarith
    have i2 := h1.1.const_mul (exp (4 * (Θ ω + V0)))
    have m1 : Measurable fun q : (J → ℝ) × (I → ℝ) => exp (4 * |WW (𝒲v v) (fun ω s _ => θ ω s) xx (hv' φ ψ) (ω, q.2) (s, q.1)|) :=
      ((hm.comp (f := fun q : (J → ℝ) × (I → ℝ) => ((ω, q.2), (s, q.1))) (by fun_prop)).abs.const_mul 4).exp
    have i3 := i2.mono' m1.aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hb q)
    refine ⟨i3, (integral_mono i3 i2 hb).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h1.2 (exp_pos _).le
  exact ⟨h.meas, h.int, h.bd.trans hC⟩

end LC

/-! ### The limit field -/

section Lim

variable {K r : ℕ}

/-- The coefficients of the cascade field `w^b_γ`. -/
def cφ (b : ℕ → KM K) (γ : Leaf r) (d : Fin K) : List ℕ × Fin K →₀ ℝ := lift γ fun l => toF (msq (incr b l) d)

/-- The coefficients of the noise. -/
def cψ (D : KM K) (d : Fin K) : Fin K →₀ ℝ := toF (msq D d)

lemma lc_cφ (b : ℕ → KM K) (γ : Leaf r) (d : Fin K) (ξ : List ℕ × Fin K → ℝ) : lc ξ (cφ b γ d) = wq b (br (mk1 ξ) γ) d := by
  unfold cφ wq
  rw [lc_lift, bEv_toF, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma lc_cψ (D : KM K) (d : Fin K) (ν : Fin K → ℝ) : lc ν (cψ D d) = (msq D *ᵥ ν) d := by
  unfold cψ; rw [lc_toF, mulVec, dotProduct]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma msq_row {D : KM K} (hD : D.PosSemidef) (d d' : Fin K) : ∑ i, msq D d i * msq D d' i = D d d' := by
  have h := congrFun (congrFun (TinLip.msq_mul_tr hD) d) d'
  rw [Matrix.mul_apply] at h
  exact h

lemma cov_cψ {D : KM K} (hD : D.PosSemidef) (d d' : Fin K) : lc (cψ D d) (cψ D d') = D d d' := by
  unfold cψ; rw [lc_toF]; exact msq_row hD d d'

lemma sum_incr_le (b : ℕ → KM K) {j : ℕ} (hj : j ≤ r) (d d' : Fin K) :
    ∑ l ∈ range (r + 1), (if l ≤ j then incr b l d d' else 0) = b j d d' := by
  rw [← Finset.sum_filter]
  have : (range (r + 1)).filter (· ≤ j) = range (j + 1) := by ext; simp; omega
  rw [this]
  clear this hj
  induction j with
  | zero => simp [incr, prevM]
  | succ j ih => rw [Finset.sum_range_succ, ih]; simp [incr, prevM]

lemma cov_cφ {b : ℕ → KM K} (hb : MonoT r b) (γ γ' : Leaf r) (d d' : Fin K) : lc (cφ b γ d) (cφ b γ' d') = b (meet γ γ') d d' := by
  unfold cφ
  rw [dot_lift_toF, ← sum_incr_le b (meet_le γ γ') d d']
  refine Finset.sum_congr rfl fun l hl => ?_
  split_ifs with h
  · exact msq_row (hb.incr_psd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) d d'
  · rfl

/-- The one-replica exponent of the limit, averaged over the noise. -/
def Hb {X : Type} (v : X → (Fin K → ℝ) → ℝ) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K) (ω : Branch (Fin K → ℝ) r) (x : X) : ℝ :=
  f x + lfE (gaussV (E := Fin K) 1) (TinLip.Hk 1 (v x) bd r b) ω

/-- The average over the noise. -/
def nav {X : Type} (v : X → (Fin K → ℝ) → ℝ) (b : ℕ → KM K) (bd : KM K) (Ψ : X → (Fin K → ℝ) → ℝ) (q : Branch (Fin K → ℝ) r × X) : ℝ :=
  (∫ ν, Ψ q.2 (wq b q.1 + msq (bd - b r) *ᵥ ν) * exp (TinLip.Hk 1 (v q.2) bd r b q.1 ν) ∂gaussV (E := Fin K) 1) /
    ∫ ν, exp (TinLip.Hk 1 (v q.2) bd r b q.1 ν) ∂gaussV (E := Fin K) 1

variable {X : Type} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ}
  (hv : VOK v cL V0) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K)
include hv

lemma Hb_HOK : ∃ K₂ C₂ : ℝ, HOK (Hb (r := r) v f b bd) K₂ C₂ := by
  have := Fintype.ofFinite X
  have hl := fun x => TinExt.lip_leaf (hv.lip x) zero_le_one bd b (r := r)
  refine ⟨1 * cL * TinLip.BM r b b, ∑ x, |Hb (r := r) v f b bd 0 x|, ?_, ?_, fun x ω ω' => ?_, fun x =>
    Finset.single_le_sum (f := fun x => |Hb (r := r) v f b bd 0 x|) (fun _ _ => abs_nonneg _) (mem_univ x)⟩
  · have : 0 ≤ TinLip.BM r b b := Finset.sum_nonneg fun l _ => add_nonneg (TinLip.sA_nonneg _) (TinLip.sA_nonneg _)
    positivity
  · exact measurable_from_prod_countable_left fun x => ((hl x).continuous.measurable).const_add (f x)
  · have := hl x ω ω'
    dsimp only at this ⊢; unfold Hb; linarith

lemma nav_OB {Ψ : X → (Fin K → ℝ) → ℝ} (hΨ : ∀ x, Continuous (Ψ x)) (h1 : ∀ x h, |Ψ x h| ≤ 1) : OB 1 (nav (r := r) v b bd Ψ) := by
  have hc : Continuous fun q : Branch (Fin K → ℝ) r × (Fin K → ℝ) => wq b q.1 + msq (bd - b r) *ᵥ q.2 := by
    unfold wq; fun_prop
  have hH : ∀ x, Continuous fun q : Branch (Fin K → ℝ) r × (Fin K → ℝ) => TinLip.Hk 1 (v x) bd r b q.1 q.2 := fun x => by
    unfold TinLip.Hk; exact continuous_const.mul ((hv.lip x).continuous.comp hc)
  constructor
  · refine measurable_from_prod_countable_left fun x => ?_
    have m1 : StronglyMeasurable fun q : Branch (Fin K → ℝ) r × (Fin K → ℝ) =>
        Ψ x (wq b q.1 + msq (bd - b r) *ᵥ q.2) * exp (TinLip.Hk 1 (v x) bd r b q.1 q.2) :=
      (((hΨ x).comp hc).mul (hH x).rexp).stronglyMeasurable
    have m2 : StronglyMeasurable fun q : Branch (Fin K → ℝ) r × (Fin K → ℝ) => exp (TinLip.Hk 1 (v x) bd r b q.1 q.2) := (hH x).rexp.stronglyMeasurable
    exact (m1.integral_prod_right' (ν := gaussV (E := Fin K) 1)).measurable.div (m2.integral_prod_right' (ν := gaussV (E := Fin K) 1)).measurable
  · intro q
    have hi := TinExt.int_leaf (hv.lip q.2) zero_le_one bd b q.1
    have hp := integral_exp_pos hi
    unfold nav
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    refine norm_integral_le_of_norm_le (G := ℝ) hi (Eventually.of_forall fun ν => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (h1 _ _)

end Lim

/-! ### Integrating out the noise -/

section Noise

variable {S0 N : Type} [MeasurableSpace S0] [Countable S0] [MeasurableSingletonClass S0] [MeasurableSpace N] (κ : Measure S0)
  [IsProbabilityMeasure κ] (κN : Measure N) [IsProbabilityMeasure κN] {W : S0 × N → ℝ} {W' : S0 → ℝ}

lemma XX_noise (hi : Integrable (fun q => exp (W q)) (κ.prod κN)) (hW : ∀ s, exp (W' s) = ∫ ν, exp (W (s, ν)) ∂κN) :
    XX (κ.prod κN) W = XX κ W' := by
  unfold XX
  rw [integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun s => (hW s).symm)

lemma RA_noise (hm : Measurable W) (hi : Integrable (fun q => exp (W q)) (κ.prod κN)) (hW : ∀ s, exp (W' s) = ∫ ν, exp (W (s, ν)) ∂κN)
    {A : S0 → S0 → ℝ} {g₁ g₂ : S0 × N → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (h₁ : ∀ q, |g₁ q| ≤ 1) (h₂ : ∀ q, |g₂ q| ≤ 1)
    (hA : ∀ s s', |A s s'| ≤ 1) :
    RA (κ.prod κN) W (fun p p' => A p.1 p'.1 * (g₁ p * g₂ p')) = RA κ W' fun s s' => A s s' *
      ((∫ ν, g₁ (s, ν) * exp (W (s, ν)) ∂κN) / exp (W' s) * ((∫ ν, g₂ (s', ν) * exp (W (s', ν)) ∂κN) / exp (W' s'))) := by
  unfold RA
  rw [XX_noise κ κN hi hW]
  congr 1
  have ib : ∀ {F : S0 × N → ℝ}, Measurable F → (∀ q, |F q| ≤ 1) → Integrable (fun q => F q * exp (W q)) (κ.prod κN) := fun {F} hF hb =>
    hi.bdd_mul hF.aestronglyMeasurable (c := 1) (Eventually.of_forall hb)
  have mA : Measurable fun q : (S0 × N) × (S0 × N) => A q.1.1 q.2.1 :=
    (measurable_of_countable fun q : S0 × S0 => A q.1 q.2).comp (f := fun q : (S0 × N) × (S0 × N) => (q.1.1, q.2.1)) (by fun_prop)
  have inner : ∀ p : S0 × N, ∫ p', A p.1 p'.1 * (g₁ p * g₂ p') * (exp (W p) * exp (W p')) ∂κ.prod κN =
      g₁ p * exp (W p) * ∫ s', A p.1 s' * ∫ ν, g₂ (s', ν) * exp (W (s', ν)) ∂κN ∂κ := fun p => by
    have i1 : Integrable (fun p' : S0 × N => A p.1 p'.1 * g₂ p' * exp (W p')) (κ.prod κN) :=
      ib ((mA.comp (f := fun p' : S0 × N => (p, p')) (by fun_prop)).mul hg₂) fun q => by
        rw [abs_mul]; exact mul_le_one₀ (hA _ _) (abs_nonneg _) (h₂ _)
    have e : ∀ p', A p.1 p'.1 * (g₁ p * g₂ p') * (exp (W p) * exp (W p')) = g₁ p * exp (W p) * (A p.1 p'.1 * g₂ p' * exp (W p')) := fun p' => by ring
    simp only [e]
    rw [integral_const_mul, integral_prod _ i1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s' => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ν => by dsimp only; ring)
  simp only [inner]
  set T : S0 → ℝ := fun s => ∫ s', A s s' * ∫ ν, g₂ (s', ν) * exp (W (s', ν)) ∂κN ∂κ with hT
  have i2 := ib hg₂ h₂
  have i3 : Integrable (fun s' => ∫ ν, |g₂ (s', ν) * exp (W (s', ν))| ∂κN) κ := i2.abs.integral_prod_left
  have bT : ∀ s, |T s| ≤ ∫ s', ∫ ν, |g₂ (s', ν) * exp (W (s', ν))| ∂κN ∂κ := fun s => by
    refine norm_integral_le_of_norm_le (G := ℝ) i3 (Eventually.of_forall fun s' => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hA _ _)).trans abs_integral_le_integral_abs
  have i4 : Integrable (fun p : S0 × N => g₁ p * exp (W p) * T p.1) (κ.prod κN) := by
    refine ((ib hg₁ h₁).mul_bdd (c := ∫ s', ∫ ν, |g₂ (s', ν) * exp (W (s', ν))| ∂κN ∂κ) ?_ (Eventually.of_forall fun p => bT p.1))
    exact ((measurable_of_countable T).comp measurable_fst).aestronglyMeasurable
  rw [integral_prod _ i4]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [integral_mul_const, hT]
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s' => ?_)
  dsimp only
  have p1 := (exp_pos (W' s)).ne'; have p2 := (exp_pos (W' s')).ne'
  field_simp

end Noise

/-! ### One step -/

section PrK

variable {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C]

/-- A family of measures as a Markov kernel; it is changed where the measure is not a probability measure. -/
def prK (G : Ω → Measure C) (hG : Measurable G) (c0 : C) : Kernel Ω C where
  toFun ω := if G ω Set.univ = 1 then G ω else Measure.dirac c0
  measurable' := Measurable.ite (((Measure.measurable_coe MeasurableSet.univ).comp hG) (measurableSet_singleton 1)) hG measurable_const

instance (G : Ω → Measure C) (hG : Measurable G) (c0 : C) : IsMarkovKernel (prK G hG c0) := ⟨fun ω => by
  show IsProbabilityMeasure (if G ω Set.univ = 1 then G ω else Measure.dirac c0)
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance⟩

lemma prK_eq {G : Ω → Measure C} (hG : Measurable G) (c0 : C) {ω : Ω} (h : IsProbabilityMeasure (G ω)) : prK G hG c0 ω = G ω :=
  if_pos h.measure_univ

end PrK

lemma mk1_mp {I : Type} [Fintype I] : MeasurePreserving (mk1 (I := I)) (gInf (List ℕ × I)) (markLaw (Pg I)) := by
  have h1 := gInf_curry (A := List ℕ) (B := I)
  have e : (Measure.infinitePi fun _ : List ℕ => gInf I) = markLaw (Pg I) := by
    unfold markLaw; congr 1; funext u; exact gInf_fin
  rwa [e] at h1

section Step

variable {K : ℕ} {X : Type} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ}

/-- The distance between the fresh field and the limit field, for one Gibbs measure. -/
def Dst {r : ℕ} {C J : Type} [MeasurableSpace C] (G : Measure ((Leaf r × C) × X)) (θ : (Leaf r × C) × X → ℝ)
    (φ : (Leaf r × C) × X → Fin K → J →₀ ℝ) (f : X → ℝ) (b : ℕ → KM K) (bd : KM K) : ℝ :=
  ∫ c, ∫ c', ∑ d, ∑ d', |lc (φ c d) (φ c' d') - b (meet c.1.1 c'.1.1) d d'| ∂G ∂G +
    ∫ c, (∑ d, ∑ d', |lc (φ c d) (φ c d') - bd d d'| + |θ c - f c.2|) ∂G

end Step

end GaussianComparison.Cascade.Cav
