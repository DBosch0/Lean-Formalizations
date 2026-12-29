/-
Paper V, `lem:usc` (dependence on the type). **Status: proved** (no `sorry`).

* `lev_gram_nonneg`: level averages of Gram kernels `Σ_a g_a(x¹)g_a(x²)` are non-negative.
* `psiStep_mono`: `ψ_f` is non-decreasing in the Loewner order at fixed depth (`tlt_HDI` and the previous point).
* `psiF_ge_zero`, `gnu_ge_zero`: `ψ_f(q) ≥ ψ_f(0)` and `g_ν(q) ≥ g_ν(0) = KL(ν|μ) ≥ 0` on `𝒬`.
* `Snu_finite`: `A = 0` gives the upper bound (`𝖳_in` is Lipschitz on `𝒬_{⪯Q_ν}`), `B = 0` the lower bound (`g_ν ≥ 0`).
* `Pnu_tendsto`: `(ν, A, B) ↦ 𝒫^ν(A,B)` is continuous along `L¹`-convergent paths (`lem:gtype` (a),
  `lem:functionals` (a), and `|∫⟨p,q⟩ − ∫⟨p',q'⟩| ≤ kT_q‖p−p'‖₁ + kT_{p'}‖q−q'‖₁`).
* `Snu_usc`: near-maximisers `B_j`, Helly (`helly_QP`), and the limit lies in `𝒬_{⪯Q_ν}` (`le_of_closure`).
* `Snu_lsc` (Lipschitz losses, interior `ν`): `(1 − ‖ν'−ν‖_∞/min ν) B ∈ 𝒬_{⪯Q_{ν'}}`, and near-minimisers `A_j ∈ 𝒬_{⪯Q_L}`
  have a Helly limit in `𝒬_{⪯Q_L}`.
-/
import GaussianComparison.Cascade.GTypeB
import GaussianComparison.Cascade.TinQuadLip
import GaussianComparison.Cascade.Helly

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m r : ℕ}

/-! ### Positivity of Gram level averages -/

section Gram

variable {M S : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace S] {P : ℕ → Measure M}

lemma condB_mul_const (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) (g : Branch M r × S → ℝ) (c : ℝ)
    (ω : Branch M r) : condB P π₀ H l (fun x => g x * c) ω = condB P π₀ H l g ω * c := by
  unfold condB
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  simp only [integral_mul_const]
  ring

lemma condPair_prod_self (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) (g : Branch M r × S → ℝ)
    (ω : Branch M r) : condPair P π₀ H l (fun x y => g x * g y) ω = condB P π₀ H l g ω ^ 2 := by
  have e : ∀ x, condB P π₀ H l (fun y => g x * g y) ω = g x * condB P π₀ H l g ω := fun x => by
    have := condB_mul_const (P := P) π₀ H l g (g x) ω
    simp only [mul_comm _ (g x)] at this
    rw [this]
  simp only [condPair, e, condB_mul_const, pow_two]

lemma lev_prod_self_nonneg (π₀ : Measure S) (H : Branch M r → S → ℝ) (l : ℕ) (g : Branch M r × S → ℝ) :
    0 ≤ lev P π₀ H l (fun x y => g x * g y) := by
  refine integral_nonneg fun ω => mul_nonneg ?_ ?_
  · rw [prod_Wt]; exact (exp_pos _).le
  · rw [condPair_prod_self]; exact sq_nonneg _

variable {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]

/-- **Gram kernels have non-negative level averages.** -/
lemma HOK.lev_gram_nonneg (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {l : ℕ} (hl : l ≤ r) {ι : Type*}
    (I : Finset ι) {g : ι → Branch M r × S → ℝ} {C : ι → ℝ} (hg : ∀ i ∈ I, OB (C i) (g i)) :
    0 ≤ lev P π₀ H l (fun x y => ∑ i ∈ I, g i x * g i y) := by
  rw [h.lev_sum hP hπ₀ hl I fun i hi => (hg i hi).pair (hg i hi)]
  exact Finset.sum_nonneg fun i _ => lev_prod_self_nonneg π₀ H l (g i)

end Gram

/-! ### Monotonicity of `ψ_f` -/

/-- **`ψ_f` is non-decreasing in the Loewner order** at fixed depth. -/
theorem psiStep_mono {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') (hle : ∀ i ≤ r, (q' i - q i).PosSemidef) :
    psiStep V μ f r q ≤ psiStep V μ f r q' := by
  have hπ := muM_ne_zero hV.ne hV.pos
  obtain ⟨c, hc, hF⟩ := exists_hasDerivAt_eq_slope (fun θ => casc (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ)))
    (fun θ => tlt (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ)) (av (muM μ) (HI V f q q' θ) (HDI V q q' θ)))
    zero_lt_one (casc_HI_contOn hV hU f q q') fun θ hθ => hasDerivAt_casc_HI hV hU f q q' hθ
  rw [tlt_HDI hV hU f hq hq' hc, casc_HI_zero hV hU f q q', casc_HI_one hV hU f q q', sub_zero, div_one] at hF
  have hOK := HI_OK (r := r) hU f q q' (Set.Ioo_subset_Icc_self hc)
  have hb : ∀ i ∈ range (r + 1), 0 ≤ lev (P2 k) (muM μ) (HI (r := r) V f q q' c) i
      (fun x y => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2)) := fun i hi => by
    have hir : i ≤ r := by have := Finset.mem_range.1 hi; omega
    have hD := hle i hir
    have e : (fun x y : Branch (E2 k → ℝ) r × Fin m => V x.2 ⬝ᵥ ((q' i - q i) *ᵥ V y.2)) =
        fun x y => ∑ a ∈ (univ : Finset (Fin k)), (msq (q' i - q i) *ᵥ V x.2) a * (msq (q' i - q i) *ᵥ V y.2) a := by
      funext x y
      rw [← msq_dot_msq hD]; rfl
    rw [e]
    refine hOK.lev_gram_nonneg expMom_gauss hπ hir univ (C := fun a => ∑ b, |msq (q' i - q i) a b|) fun a _ =>
      ⟨(measurable_of_finite (fun s : Fin m => (msq (q' i - q i) *ᵥ V s) a)).comp measurable_snd,
        fun x => abs_mulVec_le hU _ x.2 a⟩
  have hdl : 0 ≤ dl r := by unfold dl; positivity
  have hsum := mul_nonneg hdl (Finset.sum_nonneg hb)
  have e : psiStep V μ f r q' - psiStep V μ f r q =
      casc (gK k) (lfE (muM μ) (Hq (r := r) V f q)) - casc (gK k) (lfE (muM μ) (Hq (r := r) V f q')) := by
    simp only [psiStep]; ring
  linarith

/-! ### `ψ_f(q) ≥ ψ_f(0)` and `g_ν ≥ 0` -/

section G

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)
include hV hU

lemma psiStep_zero_eq (f : Fin m → ℝ) (r : ℕ) : psiStep V μ f r (0 : ℕ → KM k) = psiF V μ f 0 := by
  have h := (lem_functionals_a_psi hV hU f).1 r 0 monoT_zero
  have e : stp r (0 : ℕ → KM k) = 0 := by funext s; simp [stp]
  rw [e] at h; exact h.symm

lemma psiF_ge_zero (f : Fin m → ℝ) {q : ℝ → KM k} (hq : q ∈ QP k) : psiF V μ f 0 ≤ psiF V μ f q := by
  obtain ⟨T, hT⟩ := QP.wpath hq
  refine ge_of_tendsto ((lem_functionals_a_psi hV hU f).2.1 q hq) (Eventually.of_forall fun r => ?_)
  rw [← psiStep_zero_eq hV hU f r]
  refine psiStep_mono hV hU f monoT_zero (hT.monoT r) fun i hi => ?_
  simpa [smp] using hq.1 _ (zt_mem hi)

lemma gnu_ge_zero {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {q : ℝ → KM k} (hq : q ∈ QP k) :
    0 ≤ gnu V μ ν q := by
  have h1 := le_gnu hV hU hν hq 0
  have h2 := psiF_ge_zero hV hU 0 hq
  rw [psiF_zero hV hU] at h2
  simp only [Pi.zero_apply, exp_zero, mul_one, hV.sum, log_one, neg_zero, mul_zero, Finset.sum_const_zero,
    add_zero] at h1 h2
  linarith

end G

lemma QP_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {q : ℝ → KM k} (hq : q ∈ QP k) : c • q ∈ QP k := by
  obtain ⟨h1, h2, h3, M, h4⟩ := hq
  refine ⟨fun s hs => (h1 s hs).smul hc, fun s hs t ht hst => ?_, fun s hs => (h3 s hs).const_smul c, c * M,
    fun s hs => ?_⟩
  · have : (c • q) t - (c • q) s = c • (q t - q s) := by simp [smul_sub]
    rw [this]; exact (h2 s hs t ht hst).smul hc
  · have : (c * M) • (1 : KM k) - (c • q) s = c • (M • (1 : KM k) - q s) := by
      simp [smul_sub, mul_smul]
    rw [this]; exact (h4 s hs).smul hc

lemma Qty_psd {V : Fin m → Fin k → ℝ} {ν : Fin m → ℝ} (hν : ∀ x, 0 ≤ ν x) : (Qty V ν).PosSemidef := by
  unfold Qty
  exact Matrix.posSemidef_sum _ fun x _ => (Matrix.posSemidef_vecMulVec_self_star (V x)).smul (hν x)

lemma zero_mem_QLe {Q : KM k} (hQ : Q.PosSemidef) : (0 : ℝ → KM k) ∈ QLe Q :=
  ⟨zero_mem_QP, fun s _ => by simpa using hQ⟩

lemma zero_mem_𝒜 {ℓ : Loss k} (hℓ : ℓ.OK) : (0 : ℝ → KM k) ∈ ℓ.𝒜 := by
  cases ℓ with
  | lip u QL => exact zero_mem_QLe hℓ.2.1
  | quad H => exact zero_mem_QP

lemma nF_le_of_QLe {Q : KM k} {B : ℝ → KM k} (hB : B ∈ QLe Q) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    nF (B s) ≤ k * trK Q := by
  have h1 := nF_le_tr (hB.1.1 s hs)
  have h2 := trK_nonneg (hB.2 s hs)
  rw [trK_sub] at h2
  have : (k : ℝ) * trK (B s) ≤ k * trK Q := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

lemma L1d_zero_le {Q : KM k} {B : ℝ → KM k} (hB : B ∈ QLe Q) : L1d B 0 ≤ k * trK Q := by
  unfold L1d
  have hb : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 → ‖nF (B s - (0 : ℝ → KM k) s)‖ ≤ k * trK Q := by
    have : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
      simpa [ae_iff] using (measure_singleton (1 : ℝ) : volume ({1} : Set ℝ) = 0)
    filter_upwards [this] with s hs1 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (nF_nonneg' _)]
    exact nF_le_of_QLe hB hs'
  have := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
  rw [sub_zero, abs_one, mul_one] at this
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)

lemma Loss.mem_𝒜_QP {ℓ : Loss k} {A : ℝ → KM k} (hA : A ∈ ℓ.𝒜) : A ∈ QP k := by
  cases ℓ with
  | lip u QL => exact hA.1
  | quad H => exact hA

lemma Loss.lipOrQuad {ℓ : Loss k} (hℓ : ℓ.OK) : LipOrQuad ℓ.u := by
  cases ℓ with
  | lip u QL => exact Or.inl hℓ.1
  | quad H => exact Or.inr ⟨H, hℓ, rfl⟩

lemma ipP_zero_left (B : ℝ → KM k) : ipP 0 B = 0 := by simp [ipP, frob]

lemma ipP_zero_right (A : ℝ → KM k) : ipP A 0 = 0 := by simp [ipP, frob]

lemma L1d_nonneg (q q' : ℝ → KM k) : 0 ≤ L1d q q' :=
  intervalIntegral.integral_nonneg zero_le_one fun s _ => nF_nonneg' _

/-- **`lem:usc`, finiteness**: `𝒮^ν(λ)` is finite on `𝒫(Λ)`. -/
theorem Snu_finite {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {ℓ : Loss k} (hℓ : ℓ.OK) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) :
    Snu α lam V μ ℓ ν ≠ ⊤ ∧ Snu α lam V μ ℓ ν ≠ ⊥ := by
  set Q := Qty V ν
  have hQ : Q.PosSemidef := Qty_psd hν.1
  obtain ⟨C, hC⟩ := ((lem_functionals_a_in hlam (Loss.lipOrQuad hℓ)).1 Q hQ).2.2
  have hal : 0 < α * lam := mul_pos hα hlam
  constructor
  · set M := (α * lam)⁻¹ * gnu V μ ν 0 + TinQ lam ℓ.u Q 0 + |C| * (k * trK Q)
    have hle : Snu α lam V μ ℓ ν ≤ (M : EReal) := by
      refine iSup₂_le fun B hB => (iInf₂_le 0 (zero_mem_𝒜 hℓ)).trans (EReal.coe_le_coe_iff.2 ?_)
      have h1 := hC B hB 0 (zero_mem_QLe hQ)
      have h2 := L1d_zero_le hB
      have h3 : C * L1d B 0 ≤ |C| * (k * trK Q) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (L1d_nonneg _ _)).trans
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      simp only [Pnu, ToutNu, smul_zero, ipP_zero_left, mul_zero, sub_zero, M]
      linarith [(abs_le.1 h1).2]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  · have hge : ((TinQ lam ℓ.u Q 0 : ℝ) : EReal) ≤ Snu α lam V μ ℓ ν := by
      refine le_trans ?_ (le_iSup₂ (f := fun B (_ : B ∈ QLe Q) => ⨅ A ∈ ℓ.𝒜,
        ((Pnu α lam V μ ℓ ν A B : ℝ) : EReal)) 0 (zero_mem_QLe hQ))
      refine le_iInf₂ fun A hA => EReal.coe_le_coe_iff.2 ?_
      have hg := gnu_ge_zero hV hU hν (QP_smul_nonneg (by positivity : 0 ≤ lam ^ 2 * α / 2) (Loss.mem_𝒜_QP hA))
      simp only [Pnu, ToutNu, ipP_zero_right, mul_zero, sub_zero]
      have : 0 ≤ (α * lam)⁻¹ * gnu V μ ν ((lam ^ 2 * α / 2) • A) := mul_nonneg (inv_nonneg.2 hal.le) hg
      linarith
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge

/-! ### Paths: integrals of products -/

lemma abs_frob_le (A B : KM k) : |frob A B| ≤ nF A * nF B := by
  unfold nF
  rw [← Real.sqrt_mul (frob_self_nonneg A), Real.le_sqrt (abs_nonneg _)
    (mul_nonneg (frob_self_nonneg A) (frob_self_nonneg B)), sq_abs]
  have := Finset.sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ : Finset (Fin k × Fin k)) (fun e => A e.1 e.2)
    (fun e => B e.1 e.2)
  simpa [frob, Fintype.sum_prod_type, pow_two] using this

lemma WPath.nF_le {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    nF (q s) ≤ k * T :=
  (nF_le_tr (hq.psd s hs)).trans (mul_le_mul_of_nonneg_left (hq.tr s hs) (Nat.cast_nonneg _))

lemma ae_Ico : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ∈ Set.Ico (0 : ℝ) 1 := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ≠ 1 := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [h1, h2] with s hs hs1 using ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩

/-- Monotonicity of `∫₀¹` for inequalities on `[0,1)`. -/
lemma integral_le_of_Ico {F G : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1) (hG : IntervalIntegrable G volume 0 1)
    (h : ∀ s ∈ Set.Ico (0 : ℝ) 1, F s ≤ G s) : ∫ s in (0 : ℝ)..1, F s ≤ ∫ s in (0 : ℝ)..1, G s :=
  intervalIntegral.integral_mono_ae_restrict zero_le_one hF hG (by filter_upwards [ae_Ico] with s hs using h s hs)

lemma WPath.frob_intg {p q : ℝ → KM k} {Tp Tq : ℝ} (hp : WPath p Tp) (hq : WPath q Tq) :
    IntervalIntegrable (fun s => frob (p s) (q s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
  have hm : AEMeasurable (fun s => frob (p s) (q s)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    unfold frob
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun a _ =>
      (hp.entry_aemeas i a).mul (hq.entry_aemeas i a)
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
  refine Integrable.of_bound hm.aestronglyMeasurable ((k * Tp) * (k * Tq))
    ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun s hs => ?_))
  rw [Real.norm_eq_abs]
  refine (abs_frob_le _ _).trans (mul_le_mul (hp.nF_le hs) (hq.nF_le hs) (nF_nonneg' _) ?_)
  exact (nF_nonneg' _).trans (hp.nF_le hs)

lemma frob_sub_sub (A A' B B' : KM k) : frob A B - frob A' B' = frob (A - A') B + frob A' (B - B') := by
  simp only [frob, Matrix.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- `|∫⟨p,q⟩ − ∫⟨p',q'⟩| ≤ kT_q ‖p − p'‖₁ + kT_{p'} ‖q − q'‖₁`. -/
lemma ipP_sub_le {p p' q q' : ℝ → KM k} {Tp' Tq : ℝ} {Tp Tq' : ℝ} (hp : WPath p Tp) (hp' : WPath p' Tp')
    (hq : WPath q Tq) (hq' : WPath q' Tq') :
    |ipP p q - ipP p' q'| ≤ k * Tq * L1d p p' + k * Tp' * L1d q q' := by
  unfold ipP L1d
  rw [← intervalIntegral.integral_sub (hp.frob_intg hq) (hp'.frob_intg hq')]
  have hd1 := hp.nF_intg hp'
  have hd2 := hq.nF_intg hq'
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hd1.const_mul _) (hd2.const_mul _)]
  refine integral_le_of_Ico ((hp.frob_intg hq).sub (hp'.frob_intg hq')).abs
    ((hd1.const_mul _).add (hd2.const_mul _)) fun s hs => ?_
  rw [frob_sub_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_frob_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hq.nF_le hs) (nF_nonneg' _)
  · exact (abs_frob_le _ _).trans (mul_le_mul_of_nonneg_right (hp'.nF_le hs) (nF_nonneg' _))

lemma nF_smul (c : ℝ) (A : KM k) : nF (c • A) = |c| * nF A := by
  unfold nF
  have : frob (c • A) (c • A) = c ^ 2 * frob A A := by
    simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma L1d_smul {c : ℝ} (hc : 0 ≤ c) (q q' : ℝ → KM k) : L1d (c • q) (c • q') = c * L1d q q' := by
  unfold L1d
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, nF_smul, abs_of_nonneg hc]

lemma trK_Qty {V : Fin m → Fin k → ℝ} (hU : UnitV V) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) :
    trK (Qty V ν) ≤ 1 := by
  have e : trK (Qty V ν) = ∑ x, ν x * (V x ⬝ᵥ V x) := by
    simp only [trK, Qty, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by simp [dotProduct, Finset.mul_sum]
  rw [e, ← hν.2]
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hν.1 x) (hU x)

lemma tendsto_Qty {V : Fin m → Fin k → ℝ} {νs : ℕ → Fin m → ℝ} {ν : Fin m → ℝ} (h : Tendsto νs atTop (𝓝 ν)) :
    Tendsto (fun j => Qty V (νs j)) atTop (𝓝 (Qty V ν)) := by
  unfold Qty
  exact tendsto_finsetSum _ fun x _ => ((continuous_apply x).tendsto ν |>.comp h).smul_const _

lemma QLe.wpath {Q : KM k} {q : ℝ → KM k} (hq : q ∈ QLe Q) : WPath q (trK Q) where
  psd := hq.1.1
  mono := hq.1.2.1
  tr s hs := by have := trK_nonneg (hq.2 s hs); rw [trK_sub] at this; linarith

lemma WPath.mono_T {q : ℝ → KM k} {T T' : ℝ} (hq : WPath q T) (h : T ≤ T') : WPath q T' :=
  ⟨hq.psd, hq.mono, fun s hs => (hq.tr s hs).trans h⟩

/-- **Joint continuity of `𝒫^ν(A,B)`** along `L¹`-convergent paths. -/
lemma Pnu_tendsto {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {ℓ : Loss k} (hℓ : ℓ.OK) {νs : ℕ → Fin m → ℝ} {ν : Fin m → ℝ}
    (hνs : ∀ j, νs j ∈ stdSimplex ℝ (Fin m)) (hν : ν ∈ stdSimplex ℝ (Fin m)) (hνt : Tendsto νs atTop (𝓝 ν))
    {As : ℕ → ℝ → KM k} {A : ℝ → KM k} {TA : ℝ} (hAs : ∀ j, As j ∈ QP k) (hA : A ∈ QP k)
    (hAw : ∀ j, WPath (As j) TA) (hAw' : WPath A TA) (hAt : Tendsto (fun j => L1d (As j) A) atTop (𝓝 0))
    {Bs : ℕ → ℝ → KM k} {B : ℝ → KM k} (hBs : ∀ j, Bs j ∈ QLe (Qty V (νs j))) (hB : B ∈ QLe (Qty V ν))
    (hBt : Tendsto (fun j => L1d (Bs j) B) atTop (𝓝 0)) :
    Tendsto (fun j => Pnu α lam V μ ℓ (νs j) (As j) (Bs j)) atTop (𝓝 (Pnu α lam V μ ℓ ν A B)) := by
  set c := lam ^ 2 * α / 2
  have hc : 0 ≤ c := by positivity
  have h1 : Tendsto (fun j => ToutNu α lam V μ (νs j) (As j)) atTop (𝓝 (ToutNu α lam V μ ν A)) := by
    unfold ToutNu
    refine Tendsto.const_mul _ ((lem_gtype_a hV hU).2 νs ν (fun j => c • As j) (c • A) hνs
      (fun j => QP_smul_nonneg hc (hAs j)) (QP_smul_nonneg hc hA) hνt ?_)
    simpa [L1d_smul hc] using hAt.const_mul c
  have h2 : Tendsto (fun j => ipP (As j) (Bs j)) atTop (𝓝 (ipP A B)) := by
    have hb : Tendsto (fun j => (k : ℝ) * 1 * L1d (As j) A + k * TA * L1d (Bs j) B) atTop (𝓝 0) := by
      simpa using (hAt.const_mul ((k : ℝ) * 1)).add (hBt.const_mul ((k : ℝ) * TA))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hb)
    rw [Real.norm_eq_abs]
    exact ipP_sub_le (hAw j) hAw' ((QLe.wpath (hBs j)).mono_T (trK_Qty hU (hνs j)))
      ((QLe.wpath hB).mono_T (trK_Qty hU hν))
  have h3 : Tendsto (fun j => TinQ lam ℓ.u (Qty V (νs j)) (Bs j)) atTop (𝓝 (TinQ lam ℓ.u (Qty V ν) B)) :=
    (lem_functionals_a_in hlam (Loss.lipOrQuad hℓ)).2 _ _ _ _ (fun j => Qty_psd (hνs j).1) (Qty_psd hν.1) hBs hB
      (tendsto_Qty hνt) hBt
  unfold Pnu
  exact (h1.sub (h2.const_mul _)).add h3

/-! ### Upper semicontinuity -/

/-- Helly limits of paths `⪯ Q_j`, `Q_j → Q`, are `⪯ Q`. -/
lemma le_of_closure {Qs : ℕ → KM k} {Q : KM k} (hQs : ∀ j, (Qs j).PosSemidef) (hQ : Q.PosSemidef)
    (hQt : Tendsto Qs atTop (𝓝 Q)) {Bs : ℕ → ℝ → KM k} (hBs : ∀ j, ∀ s ∈ Set.Ico (0 : ℝ) 1, (Qs j - Bs j s).PosSemidef)
    {M : KM k} (hM : ∀ F : Set (KM k), IsClosed F → (∀ᶠ j in atTop, ∀ s ∈ Set.Ico (0 : ℝ) 1, Bs j s ∈ F) → M ∈ F) :
    (Q - M).PosSemidef := by
  have hε : ∀ ε : ℝ, 0 < ε → (Q - M + ε • (1 : KM k)).PosSemidef := fun ε hε => by
    set F : Set (KM k) := {A | (Q - A + ε • (1 : KM k)).PosSemidef}
    have hF : IsClosed F := isClosed_psd.preimage ((continuous_const.sub continuous_id).add continuous_const)
    refine hM F hF ?_
    set δ := ε / (k + 1)
    have hδ : 0 < δ := by positivity
    have hent : ∀ᶠ j in atTop, ∀ a b, |(Qs j - Q) a b| ≤ δ := by
      rw [eventually_all]; intro a; rw [eventually_all]; intro b
      have : Tendsto (fun j => (Qs j - Q) a b) atTop (𝓝 0) := by
        have := (tendsto_entry hQt a b).sub_const (Q a b)
        simpa [Matrix.sub_apply] using this
      exact (Metric.tendsto_nhds.1 this δ hδ).mono fun j hj => by
        rw [Real.dist_eq, sub_zero] at hj; exact hj.le
    filter_upwards [hent] with j hj s hs
    have h1 := le_smul_one_of_entry (fun a b => by
      simp only [Matrix.sub_apply, psd_symm (hQs j) a b, psd_symm hQ a b]) hj
    have hc : 0 ≤ ε - δ * k := by
      have : δ * k ≤ ε := by
        simp only [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have h2 := (Matrix.PosSemidef.one (n := Fin k) (R := ℝ)).smul hc
    have e : Q - Bs j s + ε • (1 : KM k) =
        (Qs j - Bs j s) + (((δ * k) • (1 : KM k) - (Qs j - Q)) + (ε - δ * k) • (1 : KM k)) := by
      rw [sub_smul (ε) (δ * k)]; abel
    show (Q - Bs j s + ε • (1 : KM k)).PosSemidef
    rw [e]
    exact (hBs j s hs).add (h1.add h2)
  have ht : Tendsto (fun n : ℕ => Q - M + (1 / ((n : ℝ) + 1)) • (1 : KM k)) atTop (𝓝 (Q - M)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (1 : KM k)
    simpa using (tendsto_const_nhds (x := Q - M)).add this
  exact psd_of_tendsto ht (Eventually.of_forall fun n => hε _ (by positivity))

/-- **`lem:usc`, upper semicontinuity.** -/
theorem Snu_usc {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {ℓ : Loss k} (hℓ : ℓ.OK) :
    UpperSemicontinuousOn (Snu α lam V μ ℓ) (stdSimplex ℝ (Fin m)) := by
  intro ν hν y hy
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨νs, hνt, hνp⟩ := exists_seq_forall_of_frequently (hcon.and_eventually self_mem_nhdsWithin)
  have hνS : ∀ j, νs j ∈ stdSimplex ℝ (Fin m) := fun j => (hνp j).2
  have hνt' : Tendsto νs atTop (𝓝 ν) := hνt.mono_right nhdsWithin_le_nhds
  obtain ⟨y', hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  -- near-maximisers
  have hB : ∀ j, ∃ B ∈ QLe (Qty V (νs j)), (y' : EReal) < ⨅ A ∈ ℓ.𝒜, ((Pnu α lam V μ ℓ (νs j) A B : ℝ) : EReal) :=
    fun j => by
      have : (y' : EReal) < Snu α lam V μ ℓ (νs j) := lt_of_lt_of_le hy2 (not_lt.1 (hνp j).1)
      unfold Snu at this
      simpa only [lt_iSup_iff, exists_prop] using this
  choose Bs hBs hBy using hB
  obtain ⟨φ, hφ, B₀, hB₀, hW₀, hL, hcl⟩ := helly_QP (T := 1) fun j =>
    (QLe.wpath (hBs j)).mono_T (trK_Qty hU (hνS j))
  have hB₀Q : B₀ ∈ QLe (Qty V ν) := by
    exact ⟨hB₀, fun s hs => le_of_closure (fun j => Qty_psd (hνS j).1) (Qty_psd hν.1) (tendsto_Qty hνt')
      (fun j s hs => (hBs j).2 s hs) fun F hF hev => hcl F hF hev s hs⟩
  have hPA : ∀ A ∈ ℓ.𝒜, y' ≤ Pnu α lam V μ ℓ ν A B₀ := fun A hA => by
    obtain ⟨TA, hTA⟩ := QP.wpath (Loss.mem_𝒜_QP hA)
    have hAA : L1d A A = 0 := by simp [L1d, nF_zero']
    have ht := Pnu_tendsto hV hU hα hlam hℓ (fun j => hνS (φ j)) hν (hνt'.comp hφ.tendsto_atTop)
      (As := fun _ => A) (fun _ => Loss.mem_𝒜_QP hA) (Loss.mem_𝒜_QP hA) (fun _ => hTA) hTA
      (by simp only [hAA]; exact tendsto_const_nhds) (fun j => hBs (φ j)) hB₀Q hL
    refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
    have := lt_of_lt_of_le (hBy (φ j)) (iInf₂_le A hA)
    exact (EReal.coe_lt_coe_iff.1 this).le
  have hle : (y' : EReal) ≤ Snu α lam V μ ℓ ν :=
    (le_iInf₂ fun A hA => EReal.coe_le_coe_iff.2 (hPA A hA)).trans
      (le_iSup₂ (f := fun B (_ : B ∈ QLe (Qty V ν)) => ⨅ A ∈ ℓ.𝒜, ((Pnu α lam V μ ℓ ν A B : ℝ) : EReal)) B₀ hB₀Q)
  exact absurd hy1 (not_lt.2 hle)

/-! ### Continuity at interior types for Lipschitz losses -/

lemma Qty_sub_smul (V : Fin m → Fin k → ℝ) (ν' ν : Fin m → ℝ) (t : ℝ) :
    Qty V ν' - t • Qty V ν = Qty V (ν' - t • ν) := by
  unfold Qty
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul]

lemma smul_mem_QLe {Q Q' : KM k} {B : ℝ → KM k} (hB : B ∈ QLe Q) {t : ℝ} (ht : 0 ≤ t)
    (hQ : (Q' - t • Q).PosSemidef) : t • B ∈ QLe Q' := by
  refine ⟨QP_smul_nonneg ht hB.1, fun s hs => ?_⟩
  have e : Q' - (t • B) s = (Q' - t • Q) + t • (Q - B s) := by
    simp only [Pi.smul_apply, smul_sub]; abel
  rw [e]
  exact hQ.add ((hB.2 s hs).smul ht)

lemma L1d_smul_self (t : ℝ) (B : ℝ → KM k) : L1d (t • B) B = |t - 1| * L1d B 0 := by
  unfold L1d
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s
  have : (t • B) s - B s = (t - 1) • (B s - (0 : ℝ → KM k) s) := by
    simp only [Pi.smul_apply, Pi.zero_apply, sub_zero, sub_smul, one_smul]
  rw [this, nF_smul]

/-- **Lower semicontinuity at interior types**, for Lipschitz losses. -/
theorem Snu_lsc {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {u : (Fin k → ℝ) → ℝ} {QL : KM k} (hℓ : (Loss.lip u QL).OK) {ν : Fin m → ℝ}
    (hν : IntType ν) : LowerSemicontinuousWithinAt (Snu α lam V μ (.lip u QL)) (stdSimplex ℝ (Fin m)) ν := by
  set ℓ : Loss k := .lip u QL
  set S := stdSimplex ℝ (Fin m)
  intro y hy
  obtain ⟨B, hBQ, hyB⟩ : ∃ B ∈ QLe (Qty V ν), y < ⨅ A ∈ ℓ.𝒜, ((Pnu α lam V μ ℓ ν A B : ℝ) : EReal) := by
    have := hy; unfold Snu at this
    simpa only [lt_iSup_iff, exists_prop] using this
  obtain ⟨y'', h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hyB
  obtain ⟨c, hc, hcl⟩ := exists_pos_lb ν
  have hνc : ∀ x, c ≤ ν x := fun x => hcl x (hν.2 x)
  set tf : (Fin m → ℝ) → ℝ := fun ν' => 1 - ‖ν' - ν‖ / c
  have htf0 : ∀ ν', ‖ν' - ν‖ ≤ c → 0 ≤ tf ν' := fun ν' h => by
    simp only [tf]; have := (div_le_one hc).2 h; linarith
  have hQt : ∀ ν' ∈ S, ‖ν' - ν‖ ≤ c → (Qty V ν' - tf ν' • Qty V ν).PosSemidef := fun ν' hν' h => by
    rw [Qty_sub_smul]
    refine Qty_psd fun x => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tf]
    have h1 := (abs_le.1 (abs_comp_le ν' ν x)).1
    have h2 : ‖ν' - ν‖ ≤ ‖ν' - ν‖ / c * ν x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hνc x) (norm_nonneg _)
    nlinarith
  have hmem : ∀ ν' ∈ S, ‖ν' - ν‖ ≤ c → tf ν' • B ∈ QLe (Qty V ν') := fun ν' hν' h =>
    smul_mem_QLe hBQ (htf0 ν' h) (hQt ν' hν' h)
  have claim : ∀ᶠ ν' in 𝓝[S] ν, ‖ν' - ν‖ ≤ c →
      (y'' : EReal) ≤ ⨅ A ∈ ℓ.𝒜, ((Pnu α lam V μ ℓ ν' A (tf ν' • B) : ℝ) : EReal) := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨νs, hνt, hνp⟩ := exists_seq_forall_of_frequently (hcon.and_eventually self_mem_nhdsWithin)
    have hνS : ∀ j, νs j ∈ S := fun j => (hνp j).2
    have hνc' : ∀ j, ‖νs j - ν‖ ≤ c := fun j => (not_imp.1 (hνp j).1).1
    have hνt' : Tendsto νs atTop (𝓝 ν) := hνt.mono_right nhdsWithin_le_nhds
    have hA : ∀ j, ∃ A ∈ ℓ.𝒜, Pnu α lam V μ ℓ (νs j) A (tf (νs j) • B) < y'' := fun j => by
      have := not_le.1 (not_imp.1 (hνp j).1).2
      simp only [iInf_lt_iff, exists_prop] at this
      obtain ⟨A, hA, hlt⟩ := this
      exact ⟨A, hA, EReal.coe_lt_coe_iff.1 hlt⟩
    choose As hAs hAy using hA
    have hAw : ∀ j, WPath (As j) (trK QL) := fun j => QLe.wpath (hAs j)
    obtain ⟨φ, hφ, A₀, hA₀, hW₀, hL, hcl⟩ := helly_QP hAw
    have hA₀Q : A₀ ∈ ℓ.𝒜 := ⟨hA₀, fun s hs => le_of_closure (Qs := fun _ => QL) (fun _ => hℓ.2.1) hℓ.2.1
      tendsto_const_nhds (fun j s hs => (hAs j).2 s hs) fun F hF hev => hcl F hF hev s hs⟩
    have hBt : Tendsto (fun j => L1d (tf (νs (φ j)) • B) B) atTop (𝓝 0) := by
      simp only [L1d_smul_self, tf]
      have hn : Tendsto (fun j => ‖νs (φ j) - ν‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 (hνt'.comp hφ.tendsto_atTop)
      have : Tendsto (fun j => |1 - ‖νs (φ j) - ν‖ / c - 1| * L1d B 0) atTop (𝓝 (|0 / c| * L1d B 0)) := by
        refine (Tendsto.abs ?_).mul_const _
        have := (hn.div_const c)
        simpa [sub_sub_cancel_left] using this.neg
      simpa using this
    have ht := Pnu_tendsto hV hU hα hlam hℓ (fun j => hνS (φ j)) hν.1 (hνt'.comp hφ.tendsto_atTop)
      (As := fun j => As (φ j)) (fun j => (hAs (φ j)).1) hA₀ (fun j => hAw (φ j)) hW₀ hL
      (Bs := fun j => tf (νs (φ j)) • B) (fun j => hmem _ (hνS (φ j)) (hνc' (φ j))) hBQ hBt
    have hle : Pnu α lam V μ ℓ ν A₀ B ≤ y'' :=
      le_of_tendsto ht (Eventually.of_forall fun j => (hAy (φ j)).le)
    have := lt_of_lt_of_le h2 (iInf₂_le A₀ hA₀Q)
    exact absurd (EReal.coe_lt_coe_iff.1 this) (not_lt.2 hle)
  have hball : ∀ᶠ ν' in 𝓝[S] ν, ‖ν' - ν‖ < c := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ν hc)] with ν' h
    rwa [Metric.mem_ball, dist_eq_norm] at h
  filter_upwards [claim, hball, self_mem_nhdsWithin] with ν' h hb hS
  refine lt_of_lt_of_le h1 ((h hb.le).trans ?_)
  exact le_iSup₂ (f := fun B (_ : B ∈ QLe (Qty V ν')) => ⨅ A ∈ ℓ.𝒜, ((Pnu α lam V μ ℓ ν' A B : ℝ) : EReal))
    _ (hmem ν' hS hb.le)

/-- **`lem:usc`** (dependence on the type): `𝒮^ν(λ)` is finite, `ν ↦ 𝒮^ν(λ)` is upper semicontinuous on `𝒫(Λ)`, and for Lipschitz `u` it is
continuous at every `ν` in the relative interior. -/
theorem lem_usc {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) {ℓ : Loss k} (hℓ : ℓ.OK) :
    (∀ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν ≠ ⊤ ∧ Snu α lam V μ ℓ ν ≠ ⊥) ∧
    UpperSemicontinuousOn (Snu α lam V μ ℓ) (stdSimplex ℝ (Fin m)) ∧
    ∀ (u : (Fin k → ℝ) → ℝ) (QL : KM k), ℓ = .lip u QL → ∀ ν, IntType ν →
      ContinuousWithinAt (Snu α lam V μ ℓ) (stdSimplex ℝ (Fin m)) ν := by
  refine ⟨fun ν hν => Snu_finite hV hU hα hlam hℓ hν, Snu_usc hV hU hα hlam hℓ, fun u QL hlq ν hν => ?_⟩
  subst hlq
  exact continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.2
    ⟨Snu_lsc hV hU hα hlam hℓ hν, (Snu_usc hV hU hα hlam hℓ).upperSemicontinuousWithinAt hν.1⟩

end GaussianComparison.Cascade
