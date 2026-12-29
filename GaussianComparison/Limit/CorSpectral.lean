/-
Paper III, `sec:spectral`: `cor:spectral` (spectral identification).

**Status: proved, no sorry.**

Route (as in the paper, with explicit constants). (a): `E N^𝔖(x) = N_n(x)` (`integral_NS`) and Markov give
`x_FM ≤ x_q`; `P(V₁ ≤ y) ≤ ε + P(N^𝔖(y) > ε)` (`prob_le_NS`, from `thm:spectral`(ii)); the mean bound uses
`E|V₁ − EV₁| ≤ √(4cn e^{1/2})` (`absdev_svd`, Gaussian variance bound transferred from the Gaussian model), in
place of the uniform integrability `eq:ui`. (b): on the event `{N^𝔖 > 0, S^𝔖/(N^𝔖)² ≤ e^{δn}, ‖Δ‖ ≤ √α + 2}`,
`thm:spectral`(ii) and the lower tail of (i) (`spectral_i_le`) give `E_𝔖V₁ ≤ xn + t₀` with
`t₀ = √(96c̄(n+p)C²(δn+1))` (by pulling out `σ(𝔖)`-events, `condP_mono_on`), and the upper tail of (i) gives
`upper_single`. `‖X‖ ≤ √α + 2` with probability tending to one for every `α > 0` (`opn_tail_Xlaw`, from the
Gordon operator-norm bound of Paper I), so Bai–Yin is not needed. `L¹` from the convergence in probability and
`absdev_svd`.
-/
import GaussianComparison.Limit.SpectralI

open MeasureTheory Matrix Set Real ProbabilityTheory Filter Topology
open GaussianComparison.Static
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Transfer between the SVD model and the Gaussian model -/

section Transfer

variable {n p k M : ℕ}

lemma continuous_Xc : Continuous (Xc (n := n) (p := p) (k := k)) := by
  refine continuous_pi fun r => continuous_pi fun a => ?_
  simp only [Xc, Matrix.smul_apply, smul_eq_mul, Xof, Matrix.of_apply]; fun_prop

lemma V1_eq_V1X (SL : Set (Mat n k)) (Rf : Fin M → Mat p k) (f : Mat n k → Mat p k → ℝ)
    (ω : Noise n p k → ℝ) : V1 SL (range Rf) f ω = V1X SL (range Rf) f (Xc ω) := by
  rw [V1_eq_sInf_range]
  simp only [V1X, mmSet]
  congr 1
  rw [← Set.range_comp]
  congr 1; funext i
  simp only [Function.comp_apply, supSet, PhiR, Matrix.mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
  {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ}

lemma map_svdX (hsvd : SVDModel n p P U Δ V) :
    P.map (fun ω => U ω * Δ ω * (V ω)ᵀ) = (gam n p k).map Xc :=
  hsvd.law.trans map_Xc_gam.symm

lemma transfer_real (hsvd : SVDModel n p P U Δ V) {S : Set (Matrix (Fin n) (Fin p) ℝ)} (hS : MeasurableSet S) :
    P.real {ω | U ω * Δ ω * (V ω)ᵀ ∈ S} = (gam n p k).real {ω | Xc ω ∈ S} := by
  have hX := measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV
  change P.real ((fun ω => U ω * Δ ω * (V ω)ᵀ) ⁻¹' S) = (gam n p k).real (Xc ⁻¹' S)
  rw [← map_measureReal_apply hX hS, map_svdX (k := k) hsvd,
    map_measureReal_apply continuous_Xc.measurable hS]

lemma transfer_integral (hsvd : SVDModel n p P U Δ V) {g : Matrix (Fin n) (Fin p) ℝ → ℝ}
    (hg : Measurable g) :
    ∫ ω, g (U ω * Δ ω * (V ω)ᵀ) ∂P = ∫ ω, g (Xc ω) ∂(gam n p k) := by
  have hX := measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV
  rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, map_svdX (k := k) hsvd,
    integral_map continuous_Xc.measurable.aemeasurable hg.aestronglyMeasurable]

end Transfer

/-! ### The operator norm of `X` -/

section OpNormTail

open GaussianComparison.Gauss

/-- `‖X‖ ≤ C` off the event that some unit vector is stretched beyond `C`. -/
lemma opn_le_of_not_bad {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : X ∉ {X : Matrix (Fin n) (Fin p) ℝ | ∃ v : Fin p → ℝ, enrm v = 1 ∧ C < enrm (X *ᵥ v)}) :
    opn X ≤ C := by
  simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at h
  unfold opn
  refine Real.sSup_le (fun r ⟨v, hv, hr⟩ => ?_) hC
  have e : ∀ u : Fin p → ℝ, u ⬝ᵥ u = ∑ i, u i ^ 2 := fun u => by
    simp only [dotProduct, pow_two]
  have e' : ∀ u : Fin n → ℝ, u ⬝ᵥ u = ∑ i, u i ^ 2 := fun u => by
    simp only [dotProduct, pow_two]
  have hv' : enrm v = 1 := by rw [enrm, ← e, hv, Real.sqrt_one]
  rw [hr, e']
  exact h v hv'

/-- **`‖X‖ ≤ √α + 2` with probability tending to one** (for every `α > 0`). -/
lemma opn_tail_Xlaw {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => {X | ∃ v : Fin (p j) → ℝ, enrm v = 1 ∧ √α + 2 < enrm (X *ᵥ v)} := by
  set C := √α + 1 + 1
  let f : ℕ → ℕ → ℝ := fun n p => (gaussPi (n * p + p + n + 1)).real
    {x | ∃ v ∈ Sph p, C * √(p : ℝ) < enrm (Gv (n := n) x v)}
  have hf := seq_transfer hα f (fun nseq hr => opnorm_tail nseq hα hr one_pos)
    (fun _ _ => measureReal_nonneg) hs
  unfold ProbTo0
  refine hf.congr' (Eventually.of_forall fun j => ?_)
  have hp0 : 0 < p j := (hs.pos j).2
  have hpR : (0 : ℝ) < √(p j : ℝ) := sqrt_pos.2 (by exact_mod_cast hp0)
  simp only [f]
  rw [Xlaw_real_eq hp0 (isOpen_badUp _ _ (√α + 2)).measurableSet]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, enrm_Xc_Tg, Sph]
  refine exists_congr fun v => and_congr Iff.rfl ?_
  rw [lt_inv_mul_iff₀ hpR, mul_comm, show C = √α + 2 by simp only [C]; ring]

end OpNormTail

/-! ### `V₁` in the SVD model: concentration and variance -/

section Conc

variable {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
  {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
  {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ}

lemma mean_svd (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) :
    ∫ ω, V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ) ∂P = ∫ ω, V1 SL (range Rf) f ω ∂(gam n p k) := by
  rw [transfer_integral (k := k) hsvd (V1X_continuous h).measurable]
  simp only [V1_eq_V1X]

/-- Gaussian concentration of `V₁` in the SVD model (from `thm:secmom`(i)). -/
lemma conc_svd (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) {u : ℝ} (hu : 0 ≤ u) :
    let W := fun ω => V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ)
    let m := ∫ ω, W ω ∂P
    P.real {ω | u ≤ W ω - m} ≤ exp (-u ^ 2 / (2 * (trace QL * trace QR) * n)) ∧
      P.real {ω | W ω - m ≤ -u} ≤ exp (-u ^ 2 / (2 * (trace QL * trace QR) * n)) := by
  intro W m
  have hm : m = ∫ ω, V1X SL (range Rf) f (Xc ω) ∂(gam n p k) := by
    show ∫ ω, W ω ∂P = _
    rw [mean_svd h hsvd]; simp only [V1_eq_V1X]
  have hc := (V1X_continuous h)
  have h1 := ((thm_secmom h).1 u hu)
  simp only [V1_eq_V1X] at h1
  rw [← hm] at h1
  constructor
  · rw [show {ω | u ≤ W ω - m} = {ω | U ω * Δ ω * (V ω)ᵀ ∈ {Y | u ≤ V1X SL (range Rf) f Y - m}} from rfl,
      transfer_real (k := k) hsvd (measurableSet_le measurable_const (hc.measurable.sub_const m))]
    exact h1.1
  · rw [show {ω | W ω - m ≤ -u} = {ω | U ω * Δ ω * (V ω)ᵀ ∈ {Y | V1X SL (range Rf) f Y - m ≤ -u}} from rfl,
      transfer_real (k := k) hsvd (measurableSet_le (hc.measurable.sub_const m) measurable_const)]
    exact h1.2

/-- The variance bound `E(V₁ − EV₁)² ≤ 4 c n e^{1/2}` in the SVD model. -/
lemma var_svd (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) :
    let W := fun ω => V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ)
    let m := ∫ ω, W ω ∂P
    Integrable (fun ω => (W ω - m) ^ 2) P ∧
      ∫ ω, (W ω - m) ^ 2 ∂P ≤ 4 * (trace QL * trace QR * n) * exp (1 / 2) := by
  intro W m
  have hm : (∫ y, V1X SL (range Rf) f (Xc y) ∂(Measure.pi fun _ : Noise n p k => gaussianReal 0 1)) = m := by
    show _ = ∫ ω, W ω ∂P
    rw [mean_svd h hsvd]; simp only [V1_eq_V1X]
  have hlip := V1_lipschitz h.hn h.hp h.hM h.ne h.sub h.hR h.bdd
  have hv := GaussianComparison.Gauss.gaussian_var_le_gaussV (Real.sqrt_nonneg _) hlip.2
  have hK : √(trace QL * trace QR * n) ^ 2 = trace QL * trace QR * n :=
    Real.sq_sqrt (mul_nonneg hlip.1 (Nat.cast_nonneg n))
  rw [hK] at hv
  have hX := measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV
  have hg : Measurable fun Y : Matrix (Fin n) (Fin p) ℝ => (V1X SL (range Rf) f Y - m) ^ 2 :=
    ((V1X_continuous h).measurable.sub_const m).pow_const 2
  have hmap := map_svdX (k := k) hsvd
  constructor
  · have hi : Integrable (fun Y : Matrix (Fin n) (Fin p) ℝ => (V1X SL (range Rf) f Y - m) ^ 2)
        ((gam n p k).map Xc) := by
      rw [integrable_map_measure hg.aestronglyMeasurable continuous_Xc.measurable.aemeasurable]
      have := hv.1
      simp only [V1_eq_V1X] at this
      rw [hm] at this
      exact this
    rw [← hmap] at hi
    exact (integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable).1 hi
  · rw [transfer_integral (k := k) hsvd hg]
    have := hv.2
    simp only [V1_eq_V1X] at this
    rw [hm] at this
    exact this

/-- `E|V₁ − EV₁| ≤ √(4 c n e^{1/2})` in the SVD model. -/
lemma absdev_svd (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) :
    let W := fun ω => V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ)
    let m := ∫ ω, W ω ∂P
    Integrable (fun ω => |W ω - m|) P ∧
      ∫ ω, |W ω - m| ∂P ≤ √(4 * (trace QL * trace QR * n) * exp (1 / 2)) := by
  intro W m
  have := hsvd.prob
  obtain ⟨hi2, hv⟩ := var_svd h hsvd
  have hWm : AEStronglyMeasurable (fun ω => |W ω - m|) P :=
    (((V1X_continuous h).measurable.comp (measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV)).sub_const
      m).abs.aestronglyMeasurable
  have hL2 : MemLp (fun ω => |W ω - m|) 2 P :=
    (memLp_two_iff_integrable_sq hWm).2 (by simpa only [sq_abs] using hi2)
  have hint := hL2.integrable one_le_two
  refine ⟨hint, ?_⟩
  have hvar := variance_nonneg (fun ω => |W ω - m|) P
  rw [variance_eq_sub hL2] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  have h0 : 0 ≤ ∫ ω, |W ω - m| ∂P := integral_nonneg fun _ => abs_nonneg _
  rw [← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt (by linarith)

end Conc

/-! ### Conditional probabilities -/

section CondFacts

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → β}

lemma integrable_ind {A : Set Ω} (hA : MeasurableSet A) : Integrable (A.indicator fun _ => (1 : ℝ)) P :=
  (integrable_const 1).indicator hA

lemma integrable_condP (A : Set Ω) : Integrable (condP G P A) P := integrable_condExp

lemma stronglyMeasurable_condP (A : Set Ω) :
    StronglyMeasurable[MeasurableSpace.comap G inferInstance] (condP G P A) := stronglyMeasurable_condExp

lemma integral_condP (hG : Measurable G) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω, condP G P A ω ∂P = P.real A := by
  rw [condP, integral_condExp hG.comap_le, integral_indicator_const _ hA, smul_eq_mul, mul_one]

lemma setIntegral_condP (hG : Measurable G) {A : Set Ω} (hA : MeasurableSet A) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap G inferInstance] B) :
    ∫ ω in B, condP G P A ω ∂P = P.real (A ∩ B) := by
  rw [condP, setIntegral_condExp hG.comap_le (integrable_ind hA) hB, integral_indicator_const _ hA,
    smul_eq_mul, mul_one, measureReal_restrict_apply hA]

lemma condP_nonneg (A : Set Ω) : 0 ≤ᵐ[P] condP G P A :=
  condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)

/-- Pulling out a `σ(G)`-measurable event: if `A ∩ H ⊆ A'`, then `P_G(A) ≤ P_G(A')` a.s. on `H`. -/
lemma condP_mono_on (hG : Measurable G) {A A' H : Set Ω} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hH : MeasurableSet[MeasurableSpace.comap G inferInstance] H) (hsub : A ∩ H ⊆ A') :
    ∀ᵐ ω ∂P, ω ∈ H → condP G P A ω ≤ condP G P A' ω := by
  have h1 := condExp_indicator (μ := P) (m := MeasurableSpace.comap G inferInstance) (integrable_ind hA) hH
  have h2 := condExp_mono (μ := P) (m := MeasurableSpace.comap G inferInstance)
    ((integrable_ind (P := P) hA).indicator (hG.comap_le _ hH)) (integrable_ind hA')
    (Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ H
      · by_cases hωA : ω ∈ A
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hωA, Set.indicator_of_mem (hsub ⟨hωA, hω⟩)]
        · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem hωA]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
      · rw [Set.indicator_of_notMem hω]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  filter_upwards [h1, h2] with ω e1 e2 hω
  rw [e1, Set.indicator_of_mem hω] at e2
  exact e2

end CondFacts

/-! ### The spectral first and second moments -/

section NSFacts

variable {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
  {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
  {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ} [IsProbabilityMeasure P]

lemma measurable_svdGen (hsvd : SVDModel n p P U Δ V) : Measurable (svdGen U Δ V) :=
  hsvd.measΔ.prodMk ((measurable_det_mat.comp hsvd.measU).prodMk (measurable_det_mat.comp hsvd.measV))

lemma measurableSet_PhiR_le (h : SecMomSetting QL QR SL Rf f) (i : Fin M) (x : ℝ) :
    MeasurableSet {Y : Matrix (Fin n) (Fin p) ℝ | PhiR SL f (Rf i) (Y * Rf i) ≤ x} :=
  measurableSet_le ((measurable_PhiR h i).comp (continuous_id.matrix_mul continuous_const).measurable)
    measurable_const

lemma measurableSet_A (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) (i : Fin M) (x : ℝ) :
    MeasurableSet {ω | PhiR SL f (Rf i) (U ω * Δ ω * (V ω)ᵀ * Rf i) ≤ x} :=
  measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV (measurableSet_PhiR_le h i x)

/-- `E N^𝔖(x) = N_n(x)`. -/
lemma integral_NS (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) (x : ℝ) :
    ∫ ω, NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x ω ∂P = Nn SL Rf f x := by
  have hG := measurable_svdGen hsvd
  simp only [NS, Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => integrable_condP _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_condP hG (measurableSet_A h hsvd i x)]
  exact transfer_real (k := k) hsvd (measurableSet_PhiR_le h i x)

lemma integrable_NS (x : ℝ) :
    Integrable (NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x) P := by
  simp only [NS]
  exact integrable_finsetSum' _ fun i _ => integrable_condP (P := P) (G := svdGen U Δ V) _

lemma NS_nonneg (x : ℝ) : 0 ≤ᵐ[P] NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x := by
  have : ∀ᵐ ω ∂P, ∀ i : Fin M, 0 ≤ condP (svdGen U Δ V) P
      {ω | PhiR SL f (Rf i) (U ω * Δ ω * (V ω)ᵀ * Rf i) ≤ x} ω := ae_all_iff.2 fun i => condP_nonneg _
  filter_upwards [this] with ω hω
  simp only [NS, Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_nonneg fun i _ => hω i

lemma stronglyMeasurable_NS (x : ℝ) :
    StronglyMeasurable[MeasurableSpace.comap (svdGen U Δ V) inferInstance]
      (NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x) := by
  simp only [NS]
  exact Finset.stronglyMeasurable_sum _ fun i _ => stronglyMeasurable_condP _

lemma stronglyMeasurable_SS (x : ℝ) :
    StronglyMeasurable[MeasurableSpace.comap (svdGen U Δ V) inferInstance]
      (SS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x) := by
  simp only [SS]
  exact Finset.stronglyMeasurable_sum _ fun i _ => Finset.stronglyMeasurable_sum _ fun i' _ =>
    stronglyMeasurable_condP _

/-- `S^𝔖 ≥ N^𝔖` (the diagonal terms). -/
lemma NS_le_SS (x : ℝ) : ∀ᵐ ω ∂P, NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x ω ≤
    SS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x ω := by
  have : ∀ᵐ ω ∂P, ∀ i i' : Fin M, 0 ≤ condP (svdGen U Δ V) P
      {ω | PhiR SL f (Rf i) (U ω * Δ ω * (V ω)ᵀ * Rf i) ≤ x ∧
        PhiR SL f (Rf i') (U ω * Δ ω * (V ω)ᵀ * Rf i') ≤ x} ω :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun i' => condP_nonneg _
  filter_upwards [this] with ω hω
  simp only [NS, SS, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i' _ => hω i i') (Finset.mem_univ i))
  simp only [and_self]

end NSFacts

/-! ### One problem: the two tails of `V₁` -/

section Single

variable {n p k M : ℕ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)}
  {Rf : Fin M → Mat p k} {f : Mat n k → Mat p k → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin n) (Fin n) ℝ}
  {Δ : Ω → Matrix (Fin n) (Fin p) ℝ} {V : Ω → Matrix (Fin p) (Fin p) ℝ}

lemma measurableSet_W_le (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) (y : ℝ) :
    MeasurableSet {ω | V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ) ≤ y} :=
  measurableSet_le ((V1X_continuous h).measurable.comp (measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV))
    measurable_const

/-- Unconditional upper estimate from an averaged conditional second moment ratio. -/
lemma spectral_ratio_bound (h : SecMomSetting QL QR SL Rf f) (hp3 : 3 ≤ p)
    (hsvd : SVDModel n p P U Δ V) (x : ℝ) :
    let X := fun ω => U ω * Δ ω * (V ω)ᵀ
    let W := fun ω => V1X SL (range Rf) f (X ω)
    let r := ∫ ω, NS (svdGen U Δ V) P X SL Rf f (x*n) ω ^ 2 /
      SS (svdGen U Δ V) P X SL Rf f (x*n) ω ∂P
    0 < r → (∫ ω, W ω ∂P) / n ≤ x + √(2 * (trace QL * trace QR) * (-log r / n)) := by
  intro X W r hr
  have := hsvd.prob
  let m := ∫ ω, W ω ∂P
  let c := trace QL * trace QR
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.hn
  have hpr : r ≤ P.real {ω | W ω ≤ x*n} := by
    rw [← integral_condP (measurable_svdGen hsvd) (measurableSet_W_le h hsvd (x*n))]
    refine integral_mono_ae (integrable_of_integral_ne_zero hr.ne') (integrable_condP _) ?_
    have ht := thm_spectral_ii h hp3 P U Δ V hsvd (x*n)
    filter_upwards [ht, NS_nonneg (SL := SL) (Rf := Rf) (f := f) (P := P)
      (U := U) (Δ := Δ) (V := V) (x*n), condP_nonneg (G := svdGen U Δ V) (P := P)
      {ω | W ω ≤ x*n}] with ω hω hN hz
    rcases hN.eq_or_lt with he|hl
    · simp only [X, ← he, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_div]; exact hz
    exact hω.2 hl
  change m / n ≤ x + √(2 * c * (-log r / n))
  by_cases hu : m ≤ x*n
  · exact ((div_le_iff₀ hn).2 hu).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  have hc : 0 ≤ c := trace_nonneg_of_setting h
  rcases hc.eq_or_lt with he|hp
  · obtain ⟨hi,hb⟩ := var_svd h hsvd
    change (∫ ω, (W ω - m)^2 ∂P) ≤ 4 * (c*n) * exp (1/2) at hb
    rw [← he,zero_mul,mul_zero,zero_mul] at hb
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp
      (le_antisymm hb (integral_nonneg fun _ => sq_nonneg _))
    have hzero : P {ω | W ω ≤ x*n} = 0 := by
      suffices h : ∀ᵐ ω ∂P, ¬ W ω ≤ x*n by simpa using ae_iff.mp h
      filter_upwards [hz] with ω hw
      change (W ω - m)^2 = 0 at hw
      have := sub_eq_zero.mp (sq_eq_zero_iff.mp hw)
      simpa [this] using hu
    simp [measureReal_def,hzero] at hpr
    exact (hr.not_ge hpr).elim
  have ht := (conc_svd h hsvd (show 0 ≤ m - x*n by linarith)).2
  have hb : r ≤ exp (-(m-x*n)^2 / (2*c*n)) := hpr.trans ((measureReal_mono
    (show {ω | W ω ≤ x*n} ⊆ {ω | W ω - m ≤ -(m-x*n)} from
      fun ω (hω : W ω ≤ x*n) => by change W ω - m ≤ _; linarith)).trans ht)
  have hl := log_le_log hr hb
  rw [log_exp,le_div_iff₀ (by positivity : 0 < 2*c*n)] at hl
  rw [← sub_le_iff_le_add']
  apply le_sqrt_of_sq_le
  rw [show m / n - x = (m-x*n)/n by field_simp, div_pow]
  field_simp
  nlinarith

/-- **Lower tail through `N^𝔖`**: `P(V₁ ≤ y) ≤ ε + P(N^𝔖(y) > ε)`. -/
lemma prob_le_NS (h : SecMomSetting QL QR SL Rf f) (hp3 : 3 ≤ p) (hsvd : SVDModel n p P U Δ V)
    (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ) ≤ y} ≤
      ε + P.real {ω | ε < NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f y ω} := by
  have := hsvd.prob
  have hG := measurable_svdGen hsvd
  set NSy := NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f y
  set A := {ω | V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ) ≤ y}
  have hA : MeasurableSet A := measurableSet_W_le h hsvd y
  have hBm : MeasurableSet[MeasurableSpace.comap (svdGen U Δ V) inferInstance] {ω | ε < NSy ω} :=
    (stronglyMeasurable_NS y).measurable measurableSet_Ioi
  have hB : MeasurableSet {ω | ε < NSy ω} := hG.comap_le _ hBm
  have hii := thm_spectral_ii h hp3 P U Δ V hsvd y
  simp only at hii
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := A) hB
  have h1 : P.real (A ∩ {ω | ε < NSy ω}) ≤ P.real {ω | ε < NSy ω} := measureReal_mono Set.inter_subset_right
  have h2 : P.real (A \ {ω | ε < NSy ω}) ≤ ε := by
    rw [Set.diff_eq, ← setIntegral_condP hG hA hBm.compl]
    calc ∫ ω in {ω | ε < NSy ω}ᶜ, condP (svdGen U Δ V) P A ω ∂P
        ≤ ∫ ω in {ω | ε < NSy ω}ᶜ, NSy ω ∂P :=
          setIntegral_mono_ae_restrict (integrable_condP _).integrableOn (integrable_NS y).integrableOn
            (ae_restrict_of_ae (hii.mono fun ω hω => hω.1))
      _ ≤ ∫ ω in {ω | ε < NSy ω}ᶜ, ε ∂P :=
          setIntegral_mono_on (integrable_NS y).integrableOn (integrable_const ε).integrableOn hB.compl
            fun ω hω => not_lt.1 hω
      _ = P.real {ω | ε < NSy ω}ᶜ * ε := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ε := by
          have := measureReal_le_one (μ := P) (s := {ω | ε < NSy ω}ᶜ)
          nlinarith
  linarith

/-- The set of matrices that stretch some unit vector beyond `C`. -/
def badOp (n p : ℕ) (C : ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | ∃ v : Fin p → ℝ, GaussianComparison.Gauss.enrm v = 1 ∧ C < GaussianComparison.Gauss.enrm (X *ᵥ v)}

lemma measurableSet_badOp (n p : ℕ) (C : ℝ) : MeasurableSet (badOp n p C) :=
  (isOpen_badUp n p C).measurableSet

/-- The good event of `cor:spectral`(b): the spectral second-moment ratio is at most `e^{δ'}` and `‖Δ‖ ≤ C`. -/
def goodS (h : SecMomSetting QL QR SL Rf f) (U : Ω → Matrix (Fin n) (Fin n) ℝ) (Δ : Ω → Matrix (Fin n) (Fin p) ℝ)
    (V : Ω → Matrix (Fin p) (Fin p) ℝ) (P : Measure Ω) (x δ' C : ℝ) : Set Ω :=
  {ω | 0 < NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x ω ∧
    log (SS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x ω /
      NS (svdGen U Δ V) P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x ω ^ 2) ≤ δ' ∧ Δ ω ∉ badOp n p C}

lemma measurableSet_goodS (h : SecMomSetting QL QR SL Rf f) (hsvd : SVDModel n p P U Δ V) (x δ' C : ℝ) :
    MeasurableSet[MeasurableSpace.comap (svdGen U Δ V) inferInstance] (goodS h U Δ V P x δ' C) := by
  have := hsvd.prob
  have hN := (stronglyMeasurable_NS (SL := SL) (Rf := Rf) (f := f) (P := P) (U := U) (Δ := Δ) (V := V) x).measurable
  have hS := (stronglyMeasurable_SS (SL := SL) (Rf := Rf) (f := f) (P := P) (U := U) (Δ := Δ) (V := V) x).measurable
  have hD : Measurable[MeasurableSpace.comap (svdGen U Δ V) inferInstance] Δ :=
    measurable_fst.comp (comap_measurable (svdGen U Δ V))
  have h1 := hN (measurableSet_Ioi (a := (0 : ℝ)))
  have h2 := (hS.div (hN.pow_const 2)).log (measurableSet_Iic (a := δ'))
  have h3 := (hD (measurableSet_badOp n p C)).compl
  exact h1.inter (h2.inter h3)

/-- **Upper tail on the good event.** With `B = 96 c̄ (n+p) C²` and `t₀ = √(B(δ'+1))`:
`P(V₁ > x + t₀ + η') ≤ P(good event fails) + e^{−η'²/B}`. -/
lemma upper_single (h : SecMomSetting QL QR SL Rf f) (hp3 : 3 ≤ p) (hsvd : SVDModel n p P U Δ V)
    (x : ℝ) {δ' C cb η' : ℝ} (hδ' : 0 ≤ δ') (hC : 0 < C) (hcb : trace QL * trace QR ≤ cb) (hcb0 : 0 < cb)
    (hη' : 0 ≤ η') :
    P.real {ω | x + √(96 * (cb * (n + p) * C ^ 2) * (δ' + 1)) + η' < V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ)} ≤
      P.real (goodS h U Δ V P x δ' C)ᶜ + exp (-η' ^ 2 / (96 * (cb * (n + p) * C ^ 2))) := by
  have := hsvd.prob
  have hG := measurable_svdGen hsvd
  set G := svdGen U Δ V
  set W := fun ω => V1X SL (range Rf) f (U ω * Δ ω * (V ω)ᵀ) with hWdef
  have hWm : Measurable W := (V1X_continuous h).measurable.comp
    (measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV)
  set E := condE G P W
  have hEm : Measurable[MeasurableSpace.comap G inferInstance] E := stronglyMeasurable_condExp.measurable
  have hEm' : Measurable E := hEm.mono hG.comap_le le_rfl
  set B := 96 * (cb * (n + p) * C ^ 2) with hBdef
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
  have hB : 0 < B := by positivity
  set t₀ := √(B * (δ' + 1))
  have ht₀ : 0 ≤ t₀ := Real.sqrt_nonneg _
  have ht₀2 : t₀ ^ 2 = B * (δ' + 1) := Real.sq_sqrt (by positivity)
  set NSx := NS G P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x
  set SSx := SS G P (fun ω => U ω * Δ ω * (V ω)ᵀ) SL Rf f x
  set Gd := goodS h U Δ V P x δ' C
  have hGdm : MeasurableSet[MeasurableSpace.comap G inferInstance] Gd := measurableSet_goodS h hsvd x δ' C
  have hGd : MeasurableSet Gd := hG.comap_le _ hGdm
  -- the a.e. facts
  have F1 := thm_spectral_ii h hp3 P U Δ V hsvd x
  simp only at F1
  have F2 := NS_le_SS (SL := SL) (Rf := Rf) (f := f) (P := P) (U := U) (Δ := Δ) (V := V) x
  have F3 := spectral_i_le (C := C) h hsvd hcb ht₀
  simp only at F3
  have F4 := spectral_i_le (C := C) h hsvd hcb hη'
  simp only at F4
  set A := {ω | W ω ≤ x}
  have hA : MeasurableSet A := measurableSet_W_le h hsvd x
  set A' := {ω | W ω - E ω ≤ -t₀}
  have hA' : MeasurableSet A' := measurableSet_le (hWm.sub hEm') measurable_const
  have F5 := condP_mono_on (P := P) hG hA hA' (H := {ω | x + t₀ < E ω}) (hEm measurableSet_Ioi)
    (fun ω ⟨hω1, hω2⟩ => by
      show W ω - E ω ≤ -t₀
      have : W ω ≤ x := hω1
      have : x + t₀ < E ω := hω2
      linarith)
  -- Step 1: `E ≤ x + t₀` on the good event
  have S1 : ∀ᵐ ω ∂P, ω ∈ Gd → E ω ≤ x + t₀ := by
    filter_upwards [F1, F2, F3, F5] with ω f1 f2 f3 f5 hω
    obtain ⟨hN, hlog, hbad⟩ := hω
    have hop : opn (Δ ω) ≤ C := opn_le_of_not_bad hC.le hbad
    by_contra hlt
    push Not at hlt
    have hup := (f5 hlt).trans (f3 hop).2
    have hlow := f1.2 hN
    have hS : 0 < SSx ω := hN.trans_le f2
    have hr : 0 < SSx ω / NSx ω ^ 2 := by positivity
    have hle : SSx ω / NSx ω ^ 2 ≤ exp δ' := (Real.log_le_iff_le_exp hr).1 hlog
    have hinv : exp (-δ') ≤ NSx ω ^ 2 / SSx ω := by
      rw [Real.exp_neg, ← inv_div]
      exact inv_anti₀ hr hle
    have hexp : exp (-t₀ ^ 2 / B) = exp (-δ' - 1) := by
      congr 1; rw [ht₀2]; field_simp; ring
    have : exp (-δ' - 1) < exp (-δ') := Real.exp_lt_exp.2 (by linarith)
    change condP G P A ω ≤ exp (-t₀ ^ 2 / B) at hup
    linarith
  -- Step 2: the conditional upper tail on the good event
  set A'' := {ω | x + t₀ + η' < W ω}
  have hA'' : MeasurableSet A'' := measurableSet_lt measurable_const hWm
  set A3 := {ω | η' ≤ W ω - E ω}
  have hA3 : MeasurableSet A3 := measurableSet_le measurable_const (hWm.sub hEm')
  have F6 := condP_mono_on (P := P) hG hA'' hA3 (H := {ω | E ω ≤ x + t₀}) (hEm measurableSet_Iic)
    (fun ω ⟨hω1, hω2⟩ => by
      show η' ≤ W ω - E ω
      have : x + t₀ + η' < W ω := hω1
      have : E ω ≤ x + t₀ := hω2
      linarith)
  have S2 : ∀ᵐ ω ∂P, ω ∈ Gd → condP G P A'' ω ≤ exp (-η' ^ 2 / B) := by
    filter_upwards [S1, F4, F6] with ω s1 f4 f6 hω
    have hop : opn (Δ ω) ≤ C := opn_le_of_not_bad hC.le hω.2.2
    exact (f6 (s1 hω)).trans (f4 hop).1
  -- Step 3: integrate
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := A'') hGd
  have h1 : P.real (A'' \ Gd) ≤ P.real Gdᶜ := measureReal_mono (fun ω hω => hω.2)
  have h2 : P.real (A'' ∩ Gd) ≤ exp (-η' ^ 2 / B) := by
    rw [← setIntegral_condP hG hA'' hGdm]
    calc ∫ ω in Gd, condP G P A'' ω ∂P ≤ ∫ ω in Gd, exp (-η' ^ 2 / B) ∂P :=
          setIntegral_mono_ae_restrict (integrable_condP _).integrableOn (integrable_const _).integrableOn
            ((ae_restrict_iff' hGd).2 S2)
      _ = P.real Gd * exp (-η' ^ 2 / B) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ exp (-η' ^ 2 / B) := by
          have := measureReal_le_one (μ := P) (s := Gd)
          have := (Real.exp_pos (-η' ^ 2 / B)).le
          nlinarith
  change P.real A'' ≤ _
  linarith

end Single

/-! ### Sequences -/

lemma tendsto_zero_of_le_eps {a : ℕ → ℝ} (h0 : ∀ᶠ j in atTop, 0 ≤ a j)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, a j ≤ ε) : Tendsto a atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun b hb => h0.mono fun j hj => lt_of_lt_of_le hb hj,
    fun b hb => (h (b / 2) (by linarith)).mono fun j hj => by linarith⟩

lemma lt_opn_of_bad {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {C : ℝ} (hX : X ∈ badOp n p C) : C < opn X := by
  obtain ⟨v, hv, hlt⟩ := hX
  have e : ∀ {d : ℕ} (u : Fin d → ℝ), GaussianComparison.Gauss.enrm u = √(u ⬝ᵥ u) := fun u => by
    simp only [GaussianComparison.Gauss.enrm, dotProduct, pow_two]
  rw [e] at hv hlt
  have hv' : v ⬝ᵥ v = 1 := by
    exact (Real.sqrt_eq_one).1 hv
  exact hlt.trans_le (le_csSup (opn_bddAbove X) ⟨v, hv', rfl⟩)

section Seq

variable {k : ℕ} {α : ℝ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {n p M : ℕ → ℕ}
  {SL : ∀ j, Set (Mat (n j) k)} {Rf : ∀ j, Fin (M j) → Mat (p j) k} {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
  {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
  {U : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (n j)) ℝ} {Δ : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (p j)) ℝ}
  {V : ∀ j, Ω j → Matrix (Fin (p j)) (Fin (p j)) ℝ}

/-- `P(|V₁ − EV₁| ≥ εn) → 0`. -/
lemma dev_small (h : SpecSeq k α QL QR n p M SL Rf f Ω P U Δ V) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => (P j).real {ω | ε * n j ≤
      |V1X (SL j) (range (Rf j)) (f j) (U j ω * Δ j ω * (V j ω)ᵀ) -
        ∫ ω', V1X (SL j) (range (Rf j)) (f j) (U j ω' * Δ j ω' * (V j ω')ᵀ) ∂P j|}) atTop (𝓝 0) := by
  set c := trace QL * trace QR
  have hc : 0 ≤ c := trace_nonneg_of_setting (h.seq.setting 0)
  set K := √(4 * c * exp (1 / 2)) / ε
  have hn := tendsto_n_atTop h.seq.hα h.seq.sizes
  have hlim : Tendsto (fun j => K / √(n j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hlim
  have := (h.svd j).prob
  obtain ⟨hint, hdev⟩ := absdev_svd (h.seq.setting j) (h.svd j)
  simp only at hint hdev
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (h.seq.sizes.pos j).1
  have hsn : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hn0
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) hint (ε * n j)
  have hsq : √(4 * (c * n j) * exp (1 / 2)) = √(4 * c * exp (1 / 2)) * √(n j : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [hsq] at hdev
  have hεn : 0 < ε * n j := by positivity
  rw [show K / √(n j : ℝ) = √(4 * c * exp (1 / 2)) * √(n j : ℝ) / (ε * n j) by
    simp only [K]
    field_simp
    rw [Real.sq_sqrt hn0.le]]
  rw [le_div_iff₀ hεn]
  linarith

/-- `P(‖Δ‖ > √α + 2) → 0`. -/
lemma bad_small (h : SpecSeq k α QL QR n p M SL Rf f Ω P U Δ V) :
    ProbTo0 P fun j => {ω | Δ j ω ∈ badOp (n j) (p j) (√α + 2)} := by
  have hX := opn_tail_Xlaw h.seq.hα h.seq.sizes
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hX
  have hsvd := h.svd j
  have := hsvd.prob
  have hXm := measurable_svdX hsvd.measU hsvd.measΔ hsvd.measV
  have hUo := ae_of_ae_map hsvd.measU.aemeasurable hsvd.haarU.supp
  have hVo := ae_of_ae_map hsvd.measV.aemeasurable hsvd.haarV.supp
  have hsub : {ω | Δ j ω ∈ badOp (n j) (p j) (√α + 2)} ≤ᵐ[P j]
      (fun ω => U j ω * Δ j ω * (V j ω)ᵀ) ⁻¹' badOp (n j) (p j) (√α + 2) := by
    filter_upwards [hUo, hVo] with ω huo hvo hω
    have hUo' : (U j ω)ᵀ * U j ω = 1 := mul_eq_one_comm.1 ((mem_orthogonalGroup_iff _ _).1 huo)
    have hVo' : V j ω * (V j ω)ᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hvo
    have h1 := lt_opn_of_bad hω
    rw [← opn_orth hUo' hVo' (Δ j ω)] at h1
    by_contra hc
    exact absurd (opn_le_of_not_bad (by positivity) hc) (not_le.2 h1)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans (le_of_eq ?_)
  change (P j).real _ = _
  rw [← map_measureReal_apply hXm (measurableSet_badOp _ _ _), hsvd.law]
  rfl

end Seq

/-! ### `cor:spectral` -/

/-- **`cor:spectral`** (spectral identification). With `x_q = sup {x : N^𝔖(xn) → 0 in probability}`:
(a) `x_q ≥ x_FM`, `P(V₁ ≤ (x_q − η)n) → 0`, and `liminf E V₁/n ≥ x_q`;
(b) if `P(D_n^𝔖(x) ≤ δ) → 1` for every `x > x_q` and `δ > 0`, then `V₁/n → x_q` in probability and in `L¹`.
(`x_q` and `x_FM` are assumed finite.) -/
theorem cor_spectral {k : ℕ} {α : ℝ} {QL QR : Matrix (Fin k) (Fin k) ℝ} {n p M : ℕ → ℕ}
    {SL : ∀ j, Set (Mat (n j) k)} {Rf : ∀ j, Fin (M j) → Mat (p j) k} {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    {U : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (n j)) ℝ} {Δ : ∀ j, Ω j → Matrix (Fin (n j)) (Fin (p j)) ℝ}
    {V : ∀ j, Ω j → Matrix (Fin (p j)) (Fin (p j)) ℝ} (h : SpecSeq k α QL QR n p M SL Rf f Ω P U Δ V) :
    let X := fun j ω => U j ω * Δ j ω * (V j ω)ᵀ
    let N := fun j x => NS (svdGen (U j) (Δ j) (V j)) (P j) (X j) (SL j) (Rf j) (f j) (x * n j)
    let S := fun j x => SS (svdGen (U j) (Δ j) (V j)) (P j) (X j) (SL j) (Rf j) (f j) (x * n j)
    let xq := sSup {x | ∀ η > 0, ProbTo0 P fun j => {ω | η < N j x ω}}
    let V₁ := fun j ω => V1X (SL j) (range (Rf j)) (f j) (X j ω) / n j
    BddAbove {x | ∀ η > 0, ProbTo0 P fun j => {ω | η < N j x ω}} →
    {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)}.Nonempty →
    (xFMseq SL Rf f ≤ xq ∧ (∀ η > 0, ProbTo0 P fun j => {ω | V₁ j ω ≤ xq - η}) ∧
      LiminfGe (fun j => ∫ ω, V₁ j ω ∂P j) xq) ∧
    (((∀ x > xq, ∀ δ > 0, ProbTo1 P fun j => {ω | 0 < N j x ω ∧ log (S j x ω / N j x ω ^ 2) / n j ≤ δ}) ∨
      (∀ ε > 0, ∀ δ > 0, ∃ x ∈ Ioo xq (xq+ε), ∀ᶠ j in atTop,
        let r := ∫ ω, N j x ω ^ 2 / S j x ω ∂P j
        0 < r ∧ -log r / n j ≤ δ)) →
      ConvProb P V₁ xq ∧ ConvL1 P V₁ xq) := by
  intro X N S xq V₁ hQbdd hFMne
  have hα := h.seq.hα
  have hs := h.seq.sizes
  have hn := tendsto_n_atTop hα hs
  have hnpos : ∀ j, (0 : ℝ) < n j := fun j => Nat.cast_pos.2 (hs.pos j).1
  have hc0 : 0 ≤ trace QL * trace QR := trace_nonneg_of_setting (h.seq.setting 0)
  set Q := {x | ∀ η > 0, ProbTo0 P fun j => {ω | η < N j x ω}} with hQ
  set FM := {x | ∃ c < 0, ∀ᶠ j in atTop, Nn (SL j) (Rf j) (f j) (x * n j) ≤ exp (c * n j)}
  -- (a), first claim
  have hsub : FM ⊆ Q := by
    rintro x ⟨c, hc, hev⟩ η hη
    have hexp : Tendsto (fun j => exp (c * n j) / η) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg hc)).div_const η
      simpa only [zero_div, Function.comp_def] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (hev.mono fun j hj => ?_) hexp
    have := (h.svd j).prob
    have hM := mul_meas_ge_le_integral_of_nonneg (NS_nonneg (SL := SL j) (Rf := Rf j) (f := f j) (P := P j)
      (U := U j) (Δ := Δ j) (V := V j) (x * n j)) (integrable_NS (x * n j)) η
    rw [integral_NS (h.seq.setting j) (h.svd j)] at hM
    have hmono : (P j).real {ω | η < N j x ω} ≤ (P j).real {ω | η ≤ N j x ω} :=
      measureReal_mono fun ω (hω : η < N j x ω) => le_of_lt hω
    rw [le_div_iff₀ hη]
    change η * (P j).real {ω | η ≤ N j x ω} ≤ _ at hM
    nlinarith
  have hQne : Q.Nonempty := hFMne.mono hsub
  have ha1 : xFMseq SL Rf f ≤ xq := csSup_le_csSup hQbdd hFMne hsub
  -- (a), second claim
  have ha2 : ∀ η > 0, ProbTo0 P fun j => {ω | V₁ j ω ≤ xq - η} := by
    intro η hη
    obtain ⟨x, hxQ, hx⟩ := exists_lt_of_lt_csSup hQne (sub_lt_self xq hη)
    refine tendsto_zero_of_le_eps (Eventually.of_forall fun _ => measureReal_nonneg) fun ε hε => ?_
    filter_upwards [(hxQ (ε / 2) (half_pos hε)).eventually (gt_mem_nhds (half_pos hε))] with j hj
    have := (h.svd j).prob
    have hle := prob_le_NS (h.seq.setting j) (h.p3 j) (h.svd j) (x * n j) (half_pos hε)
    have hsub' : {ω | V₁ j ω ≤ xq - η} ⊆
        {ω | V1X (SL j) (range (Rf j)) (f j) (U j ω * Δ j ω * (V j ω)ᵀ) ≤ x * n j} := fun ω hω => by
      have h1 : V1X (SL j) (range (Rf j)) (f j) (X j ω) / n j ≤ xq - η := hω
      rw [div_le_iff₀ (hnpos j)] at h1
      show V1X (SL j) (range (Rf j)) (f j) (X j ω) ≤ x * n j
      nlinarith [hnpos j]
    have h2 := measureReal_mono (μ := P j) hsub'
    change (P j).real {ω | ε / 2 < N j x ω} < ε / 2 at hj
    linarith
  -- (a), third claim
  have ha3 : LiminfGe (fun j => ∫ ω, V₁ j ω ∂P j) xq := by
    intro ε hε
    have h1 := (ha2 (ε / 2) (half_pos hε)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h2 := (dev_small h (half_pos hε)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1, h2] with j hj1 hj2
    have := (h.svd j).prob
    set W := fun ω => V1X (SL j) (range (Rf j)) (f j) (U j ω * Δ j ω * (V j ω)ᵀ)
    set m := ∫ ω, W ω ∂P j
    have hav : ∫ ω, V₁ j ω ∂P j = m / n j := integral_div _ _
    rw [hav]
    by_contra hlt
    push Not at hlt
    rw [div_lt_iff₀ (hnpos j)] at hlt
    have hcov : (Set.univ : Set (Ω j)) ⊆ {ω | V₁ j ω ≤ xq - ε / 2} ∪ {ω | ε / 2 * n j ≤ |W ω - m|} := by
      intro ω _
      by_cases hω : ε / 2 * n j ≤ |W ω - m|
      · exact Or.inr hω
      · left
        push Not at hω
        have h3 := (abs_lt.1 hω).2
        show W ω / n j ≤ xq - ε / 2
        rw [div_le_iff₀ (hnpos j)]
        nlinarith
    have h4 := (measureReal_mono (μ := P j) hcov).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h4
    change (P j).real {ω | V₁ j ω ≤ xq - ε / 2} < 1 / 2 at hj1
    linarith
  refine ⟨⟨ha1, ha2, ha3⟩, fun hD => ?_⟩
  -- (b): the upper tail
  have hprob : ∀ j, IsProbabilityMeasure (P j) := fun j => (h.svd j).prob
  set C := √α + 2 with hCdef
  have hC : 0 < C := by positivity
  set cb := trace QL * trace QR + 1
  have hcb : trace QL * trace QR ≤ cb := by linarith
  have hcb0 : 0 < cb := by linarith
  set a := 96 * cb * (1 + 2 / α) * C ^ 2 with hadef
  have ha : 0 < a := by positivity
  have hnp : ∀ᶠ j in atTop, ((n j : ℝ) + p j) ≤ (1 + 2 / α) * n j := by
    have := hs.ratio.eventually (lt_mem_nhds (show α / 2 < α by linarith))
    filter_upwards [this] with j hj
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
    rw [lt_div_iff₀ hp0] at hj
    have h2 : (p j : ℝ) ≤ 2 / α * n j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
    linarith
  have hup : ∀ η > 0, ProbTo0 P fun j => {ω | xq + η < V₁ j ω} := by
    intro η hη
    rcases hD with hD|hD
    case inr =>
      have hcont : ContinuousAt (fun d => √(2 * (trace QL * trace QR) * d)) 0 := by fun_prop
      obtain ⟨d,hd,hsm⟩ := Metric.continuousAt_iff.mp hcont (η/4) (by positivity)
      obtain ⟨x,hx,hx'⟩ := hD (η/4) (by positivity) (d/2) (half_pos hd)
      have hsqrt : √(2 * (trace QL * trace QR) * (d/2)) < η/4 := by
        have := hsm (show dist (d/2) 0 < d by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]; linarith)
        simpa [Real.dist_eq,abs_of_nonneg (sqrt_nonneg _)] using this
      refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (dev_small h (half_pos hη))
      filter_upwards [hx'] with j hj
      obtain ⟨hr,hl⟩ := hj
      have hm := spectral_ratio_bound (h.seq.setting j) (h.p3 j) (h.svd j) x hr
      have hu := hm.trans (add_le_add_right
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) hc0))) _)
      let W := fun ω => V1X (SL j) (range (Rf j)) (f j) (X j ω)
      change (∫ ω, W ω ∂P j) / n j ≤ x + √(2 * (trace QL * trace QR) * (d/2)) at hu
      rw [div_le_iff₀ (hnpos j)] at hu
      refine measureReal_mono ?_
      intro ω hω
      change xq + η < W ω / n j at hω
      rw [lt_div_iff₀ (hnpos j)] at hω
      change η / 2 * n j ≤ |W ω - ∫ ω, W ω ∂P j|
      exact le_trans (by nlinarith [mul_lt_mul_of_pos_right (show x +
        √(2 * (trace QL * trace QR) * (d/2)) < xq + η/2 by linarith [hx.2]) (hnpos j)]) (le_abs_self _)
    set x := xq + η / 3
    set δ := (η / 3) ^ 2 / (2 * a)
    have hδ : 0 < δ := by positivity
    have hκ : √(a * (2 * δ)) = η / 3 := by
      rw [show a * (2 * δ) = (η / 3) ^ 2 by simp only [δ]; field_simp]
      exact Real.sqrt_sq (by positivity)
    have hD1 := hD x (by simp only [x]; linarith) δ hδ
    set D := fun j => {ω | 0 < N j x ω ∧ log (S j x ω / N j x ω ^ 2) / n j ≤ δ}
    have hDm : ∀ j, MeasurableSet (D j) := fun j => by
      have hG := measurable_svdGen (h.svd j)
      have hN := ((stronglyMeasurable_NS (SL := SL j) (Rf := Rf j) (f := f j) (P := P j) (U := U j)
        (Δ := Δ j) (V := V j) (x * n j)).measurable).mono hG.comap_le le_rfl
      have hS := ((stronglyMeasurable_SS (SL := SL j) (Rf := Rf j) (f := f j) (P := P j) (U := U j)
        (Δ := Δ j) (V := V j) (x * n j)).measurable).mono hG.comap_le le_rfl
      have h1 := hN (measurableSet_Ioi (a := (0 : ℝ)))
      have h2 := ((hS.div (hN.pow_const 2)).log.div_const (n j : ℝ)) (measurableSet_Iic (a := δ))
      exact h1.inter h2
    have hDc : ProbTo0 P fun j => (D j)ᶜ := by
      unfold ProbTo0
      have e : (fun j => (P j).real (D j)ᶜ) = fun j => 1 - (P j).real (D j) :=
        funext fun j => probReal_compl_eq_one_sub (hDm j)
      rw [e]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hD1
    have hexp : Tendsto (fun j => exp (-((η / 3) ^ 2 / a) * n j)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg (by
        have : 0 < (η / 3) ^ 2 / a := by positivity
        linarith))
    have hsum := (hDc.add (bad_small h)).add hexp
    rw [add_zero, add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
    have hnδ : ∀ᶠ j in atTop, 1 ≤ δ * n j := (hn.const_mul_atTop hδ).eventually_ge_atTop 1
    filter_upwards [hnp, hnδ] with j hj1 hj2
    have hsvd := h.svd j
    have hset := h.seq.setting j
    have hn0 := hnpos j
    have hp0 : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
    set B := 96 * (cb * (n j + p j) * C ^ 2) with hBdef
    have hB : 0 < B := by positivity
    have hus := upper_single hset (h.p3 j) hsvd (x * n j) (δ' := δ * n j) (C := C) (η' := η / 3 * n j)
      (by positivity) hC hcb hcb0 (by positivity)
    have hBa : B ≤ a * n j := by
      simp only [hBdef, hadef]
      have : 0 ≤ 96 * cb * C ^ 2 := by positivity
      nlinarith
    have ht0 : √(B * (δ * n j + 1)) ≤ η / 3 * n j := by
      have h1 : B * (δ * n j + 1) ≤ (a * (2 * δ)) * (n j : ℝ) ^ 2 := by
        have h2 : δ * n j + 1 ≤ 2 * δ * n j := by linarith
        calc B * (δ * n j + 1) ≤ (a * n j) * (2 * δ * n j) :=
              mul_le_mul hBa h2 (by positivity) (by positivity)
          _ = (a * (2 * δ)) * (n j : ℝ) ^ 2 := by ring
      calc √(B * (δ * n j + 1)) ≤ √((a * (2 * δ)) * (n j : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = √(a * (2 * δ)) * n j := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
        _ = η / 3 * n j := by rw [hκ]
    have hincl : {ω | xq + η < V₁ j ω} ⊆ {ω | x * n j + √(96 * (cb * (n j + p j) * C ^ 2) * (δ * n j + 1)) +
        η / 3 * n j < V1X (SL j) (range (Rf j)) (f j) (U j ω * Δ j ω * (V j ω)ᵀ)} := fun ω hω => by
      have h1 : xq + η < V1X (SL j) (range (Rf j)) (f j) (X j ω) / n j := hω
      rw [lt_div_iff₀ hn0] at h1
      show x * n j + √(B * (δ * n j + 1)) + η / 3 * n j < V1X (SL j) (range (Rf j)) (f j) (X j ω)
      have : x * n j + √(B * (δ * n j + 1)) + η / 3 * n j ≤ (xq + η) * n j := by
        rw [show x = xq + η / 3 from rfl]; nlinarith
      linarith
    have hGd : (P j).real (goodS hset (U j) (Δ j) (V j) (P j) (x * n j) (δ * n j) C)ᶜ ≤
        (P j).real (D j)ᶜ + (P j).real {ω | Δ j ω ∈ badOp (n j) (p j) (√α + 2)} := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
      apply hω
      obtain ⟨⟨hN, hl⟩, hb⟩ := hc
      refine ⟨hN, ?_, hb⟩
      rw [div_le_iff₀ hn0] at hl
      exact hl
    have hexpj : exp (-(η / 3 * n j) ^ 2 / B) ≤ exp (-((η / 3) ^ 2 / a) * n j) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff₀ ha hB]
      have : 0 ≤ (η / 3) ^ 2 * n j := by positivity
      nlinarith
    have hm := measureReal_mono (μ := P j) hincl
    linarith
  -- convergence in probability
  have hcp : ConvProb P V₁ xq := by
    intro η hη
    have hu := probTo0_union (ha2 η hη) (hup η hη)
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_mono
      fun ω (hω : η < |V₁ j ω - xq|) => ?_) hu
    rcases lt_abs.1 hω with h1 | h1
    · right; show xq + η < V₁ j ω; linarith
    · left; show V₁ j ω ≤ xq - η; linarith
  -- the means converge
  have hmean : Tendsto (fun j => |(∫ ω, V₁ j ω ∂P j) - xq|) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_eps (Eventually.of_forall fun _ => abs_nonneg _) fun ε hε => ?_
    have h1 := (hcp (ε / 2) (half_pos hε)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h2 := (dev_small h (half_pos hε)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1, h2] with j hj1 hj2
    set W := fun ω => V1X (SL j) (range (Rf j)) (f j) (U j ω * Δ j ω * (V j ω)ᵀ)
    set m := ∫ ω, W ω ∂P j
    have hav : ∫ ω, V₁ j ω ∂P j = m / n j := integral_div _ _
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ {ω | ε / 2 < |V₁ j ω - xq|} ∪ {ω | ε / 2 * n j ≤ |W ω - m|} := by
      by_contra hc
      push Not at hc
      have h4 := (measureReal_mono (μ := P j) (fun ω _ => hc ω) :
        (P j).real Set.univ ≤ _).trans (measureReal_union_le _ _)
      rw [probReal_univ] at h4
      linarith
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_le] at hω
    obtain ⟨hω1, hω2⟩ := hω
    rw [hav]
    have h3 : |m / n j - W ω / n j| ≤ ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (hnpos j), div_le_iff₀ (hnpos j), abs_sub_comm]
      linarith
    have hV : V₁ j ω = W ω / n j := rfl
    rw [hV] at hω1
    calc |m / n j - xq| ≤ |m / n j - W ω / n j| + |W ω / n j - xq| := abs_sub_le _ _ _
      _ ≤ ε := by linarith
  -- `L¹`
  have hbound : ∀ j, ∫ ω, |V₁ j ω - xq| ∂P j ≤
      √(4 * (trace QL * trace QR) * exp (1 / 2)) / √(n j : ℝ) + |(∫ ω, V₁ j ω ∂P j) - xq| := by
    intro j
    obtain ⟨hint, hdev⟩ := absdev_svd (h.seq.setting j) (h.svd j)
    simp only at hint hdev
    set W := fun ω => V1X (SL j) (range (Rf j)) (f j) (U j ω * Δ j ω * (V j ω)ᵀ)
    set m := ∫ ω, W ω ∂P j
    have hav : ∫ ω, V₁ j ω ∂P j = m / n j := integral_div _ _
    have hn0 := hnpos j
    have hVi : Integrable (fun ω => |V₁ j ω - xq|) (P j) :=
      (((integrable_V1_svd (h.seq.setting j) (h.svd j)).div_const _).sub (integrable_const _)).abs
    have hpt : ∀ ω, |V₁ j ω - xq| ≤ |W ω - m| / n j + |(∫ ω, V₁ j ω ∂P j) - xq| := fun ω => by
      rw [hav]
      calc |W ω / n j - xq| ≤ |W ω / n j - m / n j| + |m / n j - xq| := abs_sub_le _ _ _
        _ = |W ω - m| / n j + |m / n j - xq| := by rw [← sub_div, abs_div, abs_of_pos hn0]
    have hsq : √(4 * (trace QL * trace QR * n j) * exp (1 / 2)) =
        √(4 * (trace QL * trace QR) * exp (1 / 2)) * √(n j : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hsq] at hdev
    calc ∫ ω, |V₁ j ω - xq| ∂P j ≤ ∫ ω, (|W ω - m| / n j + |(∫ ω, V₁ j ω ∂P j) - xq|) ∂P j :=
          integral_mono hVi ((hint.div_const _).add (integrable_const _)) hpt
      _ = (∫ ω, |W ω - m| ∂P j) / n j + |(∫ ω, V₁ j ω ∂P j) - xq| := by
          rw [integral_add (hint.div_const _) (integrable_const _), integral_div, integral_const,
            probReal_univ, one_smul]
      _ ≤ √(4 * (trace QL * trace QR) * exp (1 / 2)) / √(n j : ℝ) + |(∫ ω, V₁ j ω ∂P j) - xq| := by
          refine add_le_add ?_ le_rfl
          rw [div_le_div_iff₀ hn0 (Real.sqrt_pos.2 hn0)]
          calc (∫ ω, |W ω - m| ∂P j) * √(n j : ℝ) ≤
                √(4 * (trace QL * trace QR) * exp (1 / 2)) * √(n j : ℝ) * √(n j : ℝ) :=
                mul_le_mul_of_nonneg_right hdev (Real.sqrt_nonneg _)
            _ = √(4 * (trace QL * trace QR) * exp (1 / 2)) * n j := by
                rw [mul_assoc, Real.mul_self_sqrt hn0.le]
  have hlim0 : Tendsto (fun j => √(4 * (trace QL * trace QR) * exp (1 / 2)) / √(n j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  have hlim := hlim0.add hmean
  rw [zero_add] at hlim
  exact ⟨hcp, squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hbound hlim⟩

end GaussianComparison.Limit
