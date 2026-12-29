/-
Paper V, `lem:logZ`: fluctuations of the random free energy of a Ruelle cascade given the root mark.

Proved from the law of the tree sum (`TS_law`, `normOK` in `TreeLaw.lean`) and `RuelleProof.lean`, with the explicit
depth-dependent constant `c_r = 2 E|log U_r|`, where `U_r = Σ_γ u_γ` is the normalisation of the cascade weights.
-/
import GaussianComparison.Cascade.RuelleProof

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open Poisson

/-- `Xrec P leaf m ω` depends only on the marks of depth at most `r - m`. -/
lemma xrec_congr_depth {M : Type*} [MeasurableSpace M] {r : ℕ} [Grid r] (P : ℕ → Measure M) (leaf : Branch M r → ℝ) :
    ∀ m ≤ r, ∀ ω ω' : Branch M r, (∀ i : Fin (r + 1), (i : ℕ) ≤ r - m → ω i = ω' i) →
      Xrec P leaf m ω = Xrec P leaf m ω'
  | 0, _, ω, ω', h => by
    congr 1; funext i; exact h i (by omega)
  | m + 1, hm, ω, ω', h => by
    simp only [Xrec]
    have hfun : (fun z => exp (gridZ r (r - m) * Xrec P leaf m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z))) =
        fun z => exp (gridZ r (r - m) * Xrec P leaf m (Function.update ω' ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z)) := by
      funext z
      congr 2
      refine xrec_congr_depth P leaf m (by omega) _ _ fun i hi => ?_
      by_cases heq : (i : ℕ) = r - m
      · have hi' : i = ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ := Fin.ext heq
        rw [hi', Function.update_self, Function.update_self]
      · have hne : i ≠ ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ := fun hc => heq (congrArg Fin.val hc)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact h i (by omega)
    rw [hfun]

lemma xrec_root_eq {M : Type*} [MeasurableSpace M] {r : ℕ} [Grid r] (P : ℕ → Measure M) (leaf : Branch M r → ℝ)
    (ω : Branch M r) : Xrec P leaf r ω = Xrec P leaf r fun _ => ω 0 :=
  xrec_congr_depth P leaf r le_rfl ω (fun _ => ω 0) fun i hi => by
    have : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [this]

/-- The list of cascade exponents `ζ_1, …, ζ_r`. -/
def zsList (r : ℕ) [Grid r] : List ℝ := (List.range' 1 r).map (gridZ r)

lemma zsList_mem {r : ℕ} [Grid r] : ∀ ζ ∈ zsList r, ζ ∈ Ioo (0 : ℝ) 1 := by
  intro ζ hζ
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hζ
  rw [List.mem_range'_1] at hl
  refine ⟨zt_pos' hl.1, ?_⟩
  exact gridZ_lt_one r (by omega)

lemma zsList_pw (r : ℕ) [Grid r] : (zsList r).Pairwise (· < ·) := by
  refine List.Pairwise.map _ (fun a b hab => ?_) (List.pairwise_lt_range' (s := 1) (n := r))
  exact Grid.mono (r := r) hab

/-- The explicit constant `c_r = 2 E|log U_r|` of `lem:logZ`. -/
def cLogZ (r : ℕ) : ℝ := 2 * ∫ e, |log (UT (zsList r) e).toReal| ∂expL

/-- The map `x ↦ x.2 []` pushes `treeL P` forward to `P 0`. -/
lemma treeL_map_root {M : Type*} [MeasurableSpace M] (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] :
    (treeL P).map (fun x : (List ℕ → ℝ) × (List ℕ → M) => x.2 []) = P 0 := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have h1 : (markL P).map (fun m : List ℕ → M => m []) = P 0 := by
    simpa [markL] using Measure.infinitePi_map_eval (fun u : List ℕ => P u.length) ([] : List ℕ)
  rw [treeL, show (fun x : (List ℕ → ℝ) × (List ℕ → M) => x.2 []) = (fun m : List ℕ → M => m []) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply []) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, h1]

/-- **`lem:logZ`** (fluctuations from the cascade), proved from `TS_law` and `normOK` with explicit constant
`c_r = 2 E|log U_r|`. -/
theorem lem_logZ_explicit : ∀ {M S : Type} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} (hr : 1 ≤ r)
    (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0)
    (H : Branch M r → S → ℝ) (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H),
    (∀ᵐ z ∂P 0, ∫ x, logZT π₀ H (x.1, Function.update x.2 [] z) ∂treeLaw P = Xrec P (lfE π₀ H) r fun _ => z) ∧
      Integrable (fun x => logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []) (treeLaw P) ∧
      ∫ x, |logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []| ∂treeLaw P ≤ cLogZ r := by
  intro M S _ _ r hr P hP π₀ _ hπ₀ H hH hfin
  have := hP
  set zs := zsList r
  have hzs : ∀ ζ ∈ zs, ζ ∈ Ioo (0 : ℝ) 1 := zsList_mem
  have N := normOK zs hzs (zsList_pw r)
  set Y : (ℕ → M) → ℝ≥0∞ := fun ν => Y0H π₀ H (toB ν)
  have hY0 : Measurable (Y0H π₀ H) :=
    (ENNReal.measurable_ofReal.comp hH.exp).lintegral_prod_right'
  have htoB : Measurable (toB : (ℕ → M) → Branch M r) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hY : Measurable Y := hY0.comp htoB
  have hYRm : Measurable (YR zs P Y) := measurable_YR0 zs P hY
  have hYR : ∀ ω : Branch M r, YR zs P Y (ω 0) = XE P (Y0H π₀ H) r ω := fun ω => by
    have := YR_eq_XE P (Y0H π₀ H) r le_rfl ω
    simp only [Nat.sub_self, zero_add, add_zero, preB_zero, extB_zero] at this
    exact this
  -- `YR z = ofReal (exp (X₀ z))` for `P 0`-a.e. `z`
  have hroot : ∀ᵐ ω ∂brLaw P r, YR zs P Y (ω 0) = ENNReal.ofReal (exp (Xrec P (lfE π₀ H) r fun _ => ω 0)) := by
    filter_upwards [XE_eq_exp P π₀ hπ₀ H hfin r le_rfl] with ω h
    rw [hYR ω, h, xrec_root_eq]
  have hroot_z : ∀ᵐ z ∂P 0, YR zs P Y z = ENNReal.ofReal (exp (Xrec P (lfE π₀ H) r fun _ => z)) := by
    have h1 := ae_update P hroot 0
    have : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
    obtain ⟨ω, hω⟩ := h1.exists
    filter_upwards [hω] with z hz
    simpa only [Function.update_self] using hz
  have h0 : ∀ᵐ z ∂P 0, 0 < YR zs P Y z ∧ YR zs P Y z < ⊤ := by
    filter_upwards [hroot_z] with z hz
    rw [hz]; exact ⟨ENNReal.ofReal_pos.2 (exp_pos _), ENNReal.ofReal_lt_top⟩
  have hlog_z : ∀ᵐ z ∂P 0, log (YR zs P Y z).toReal = Xrec P (lfE π₀ H) r fun _ => z := by
    filter_upwards [hroot_z] with z hz
    rw [hz, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  have hgm : Measurable fun z => log (YR zs P Y z).toReal := hYRm.ennreal_toReal.log
  have hmap : (brLaw P r).map (fun ω => ω 0) = P 0 := brLaw_map_eval P 0
  have hl : Integrable (fun z => log (YR zs P Y z).toReal) (P 0) := by
    rw [← hmap, integrable_map_measure hgm.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable]
    refine hfin.root.congr ?_
    filter_upwards [hroot] with ω h
    simp only [Function.comp_apply]
    rw [xrec_root_eq, h, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  have hepos : ∀ᵐ x ∂treeL P, ∀ u, 0 ≤ x.1 u :=
    (Measure.quasiMeasurePreserving_fst (μ := expL) (ν := markL P)).ae
      (expL_pos.mono fun e he u => (he u).le)
  have hU : ∀ᵐ x ∂treeL P, 0 < UT zs x.1 ∧ UT zs x.1 < ⊤ :=
    (Measure.quasiMeasurePreserving_fst (μ := expL) (ν := markL P)).ae (N.pos.and N.fin)
  have hlogU_int : Integrable (fun e => log (UT zs e).toReal) expL := N.log
  -- fixed root mark `z`
  have hlaw_z : ∀ z : M, (treeL P).map (fun x => TS zs Y x.1 (Function.update x.2 [] z)) =
      expL.map (fun e => YR zs P Y z * UT zs e) := fun z => by
    have hF : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => TS zs Y x.1 (Function.update x.2 [] z) := by
      have hupd : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => Function.update x.2 [] z := by
        refine measurable_pi_iff.2 fun u => ?_
        by_cases hu : u = []
        · subst hu; simp [measurable_const]
        · simp only [Function.update_of_ne hu]; exact (measurable_pi_apply u).comp measurable_snd
      exact measurable_TS zs (fun _ => Y) (hY.comp measurable_snd) _ measurable_fst _ hupd
    have hG : Measurable fun e : List ℕ → ℝ => YR zs P Y z * UT zs e := measurable_const.mul (measurable_UT zs)
    refine map_eq_of_lint hF hG fun g hg => ?_
    rw [TS_law zs P hY hzs hg z]
    refine lintegral_congr fun e => ?_
    simp only [UT]; rw [TS_const_type zs 1 e (fun _ => z) (fun _ => PUnit.unit)]
  have hpart1 : ∀ᵐ z ∂P 0, ∫ x, logZT π₀ H (x.1, Function.update x.2 [] z) ∂treeL P =
      Xrec P (lfE π₀ H) r fun _ => z := by
    filter_upwards [h0, hlog_z] with z hz hzl
    have hF : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => TS zs Y x.1 (Function.update x.2 [] z) := by
      have hupd : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => Function.update x.2 [] z := by
        refine measurable_pi_iff.2 fun u => ?_
        by_cases hu : u = []
        · subst hu; simp [measurable_const]
        · simp only [Function.update_of_ne hu]; exact (measurable_pi_apply u).comp measurable_snd
      exact measurable_TS zs (fun _ => Y) (hY.comp measurable_snd) _ measurable_fst _ hupd
    have hG : Measurable fun e : List ℕ → ℝ => YR zs P Y z * UT zs e := measurable_const.mul (measurable_UT zs)
    have hApos : ∀ᵐ x ∂treeL P, TS zs Y x.1 (Function.update x.2 [] z) ∈ Set.Ioo (0 : ℝ≥0∞) ⊤ := by
      refine ae_of_map_eq hF hG (hlaw_z z) measurableSet_Ioo ?_
      filter_upwards [N.pos, N.fin] with e he0 het
      exact ⟨ENNReal.mul_pos hz.1.ne' he0.ne', ENNReal.mul_lt_top hz.2 het⟩
    have hdec : ∀ᵐ x ∂treeL P, logZT π₀ H (x.1, Function.update x.2 [] z) =
        log (TS zs Y x.1 (Function.update x.2 [] z)).toReal - log (UT zs x.1).toReal := by
      filter_upwards [hApos, hepos, hU] with x hA he hUx
      exact logZT_eq π₀ H hH he (Function.update x.2 [] z) hUx.1 hUx.2 hA.1 hA.2
    have hf : Measurable fun y : ℝ≥0∞ => log y.toReal := ENNReal.measurable_toReal.log
    have hsplit : (fun e => log (YR zs P Y z * UT zs e).toReal) =ᵐ[expL]
        fun e => log (YR zs P Y z).toReal + log (UT zs e).toReal := by
      filter_upwards [N.pos, N.fin] with e he0 het
      rw [ENNReal.toReal_mul, log_mul (ENNReal.toReal_pos hz.1.ne' hz.2.ne).ne'
        (ENNReal.toReal_pos he0.ne' het.ne).ne']
    have hGint : Integrable (fun e => log (YR zs P Y z * UT zs e).toReal) expL :=
      ((integrable_const _).add hlogU_int).congr hsplit.symm
    have hFint : Integrable (fun x => log (TS zs Y x.1 (Function.update x.2 [] z)).toReal) (treeL P) := by
      have h1 : Integrable (fun y : ℝ≥0∞ => log y.toReal) (expL.map fun e => YR zs P Y z * UT zs e) :=
        (integrable_map_measure hf.aestronglyMeasurable hG.aemeasurable).2 hGint
      rw [← hlaw_z z] at h1
      exact (integrable_map_measure hf.aestronglyMeasurable hF.aemeasurable).1 h1
    have hFeq : ∫ x, log (TS zs Y x.1 (Function.update x.2 [] z)).toReal ∂treeL P =
        log (YR zs P Y z).toReal + ∫ e, log (UT zs e).toReal ∂expL := by
      rw [← integral_map hF.aemeasurable hf.aestronglyMeasurable, hlaw_z z,
        integral_map hG.aemeasurable hf.aestronglyMeasurable, integral_congr_ae hsplit,
        integral_add (integrable_const _) hlogU_int, integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae hdec, integral_sub hFint (hlogU_int.comp_fst _), hFeq, treeL,
      integral_fun_fst (f := fun e => log (UT zs e).toReal), hzl]
    simp
  -- Part 2 and Part 3 (random root mark)
  obtain ⟨hAi, _⟩ := A_log zs P hY hzs N h0 hl
  have hApos : ∀ᵐ x ∂treeL P, TS zs Y x.1 x.2 ∈ Set.Ioo (0 : ℝ≥0∞) ⊤ := by
    refine ae_of_map_eq (measurable_TS0 zs hY)
      ((hYRm.comp measurable_fst).mul ((measurable_UT zs).comp measurable_snd))
      (A_law zs P hY hzs) measurableSet_Ioo ?_
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := P 0) (ν := expL)).ae h0
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := P 0) (ν := expL)).ae (N.pos.and N.fin)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨ENNReal.mul_pos hq1.1.ne' hq2.1.ne', ENNReal.mul_lt_top hq1.2 hq2.2⟩
  have hdec : ∀ᵐ x ∂treeL P, logZT π₀ H x = log (TS zs Y x.1 x.2).toReal - log (UT zs x.1).toReal := by
    filter_upwards [hApos, hepos, hU] with x hA he hUx
    exact logZT_eq π₀ H hH he x.2 hUx.1 hUx.2 hA.1 hA.2
  have hroot_m : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => x.2 [] :=
    (measurable_pi_apply []).comp measurable_snd
  have hX0_ae : ∀ᵐ x ∂treeL P, log (YR zs P Y (x.2 [])).toReal = Xrec P (lfE π₀ H) r fun _ => x.2 [] := by
    have : ∀ᵐ z ∂(treeL P).map (fun x => x.2 []), log (YR zs P Y z).toReal = Xrec P (lfE π₀ H) r fun _ => z := by
      rw [treeL_map_root P]; exact hlog_z
    exact ae_of_ae_map hroot_m.aemeasurable this
  have hX0_int : Integrable (fun x : (List ℕ → ℝ) × (List ℕ → M) => log (YR zs P Y (x.2 [])).toReal) (treeL P) := by
    have h1 : Integrable (fun z => log (YR zs P Y z).toReal) ((treeL P).map fun x => x.2 []) := by
      rw [treeL_map_root P]; exact hl
    exact (integrable_map_measure hgm.aestronglyMeasurable hroot_m.aemeasurable).1 h1
  have hdiff_ae : (fun x => logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []) =ᵐ[treeL P]
      fun x => (log (TS zs Y x.1 x.2).toReal - log (YR zs P Y (x.2 [])).toReal) - log (UT zs x.1).toReal := by
    filter_upwards [hdec, hX0_ae] with x h1 h2
    rw [h1, ← h2]; ring
  have hdiff_int : Integrable (fun x => logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []) (treeL P) :=
    ((hAi.sub hX0_int).sub (hlogU_int.comp_fst _)).congr hdiff_ae.symm
  -- L¹ norm of `log TS - log YR` equals `E|log UT|`
  have hL1_eq : ∫ x, |log (TS zs Y x.1 x.2).toReal - log (YR zs P Y (x.2 [])).toReal| ∂treeL P =
      ∫ e, |log (UT zs e).toReal| ∂expL := by
    have hFm : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) =>
        ENNReal.ofReal |log (TS zs Y x.1 x.2).toReal - log (YR zs P Y (x.2 [])).toReal| :=
      ENNReal.measurable_ofReal.comp
        (((measurable_TS0 zs hY).ennreal_toReal.log.sub (hgm.comp hroot_m)).abs)
    have hlint : ∫⁻ x, ENNReal.ofReal |log (TS zs Y x.1 x.2).toReal - log (YR zs P Y (x.2 [])).toReal| ∂treeL P =
        ∫⁻ e, ENNReal.ofReal |log (UT zs e).toReal| ∂expL := by
      rw [lint_root P hFm]
      have hinner : ∀ᵐ z ∂P 0,
          ∫⁻ x, ENNReal.ofReal |log (TS zs Y x.1 (Function.update x.2 [] z)).toReal -
            log (YR zs P Y (Function.update x.2 [] z [])).toReal| ∂treeL P =
          ∫⁻ e, ENNReal.ofReal |log (UT zs e).toReal| ∂expL := by
        filter_upwards [h0] with z hz
        simp only [Function.update_self]
        have hFz : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => TS zs Y x.1 (Function.update x.2 [] z) := by
          have hupd : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) => Function.update x.2 [] z := by
            refine measurable_pi_iff.2 fun u => ?_
            by_cases hu : u = []
            · subst hu; simp [measurable_const]
            · simp only [Function.update_of_ne hu]; exact (measurable_pi_apply u).comp measurable_snd
          exact measurable_TS zs (fun _ => Y) (hY.comp measurable_snd) _ measurable_fst _ hupd
        have hGz : Measurable fun e : List ℕ → ℝ => YR zs P Y z * UT zs e := measurable_const.mul (measurable_UT zs)
        have hφ : Measurable fun y : ℝ≥0∞ => ENNReal.ofReal |log y.toReal - log (YR zs P Y z).toReal| :=
          ENNReal.measurable_ofReal.comp ((ENNReal.measurable_toReal.log.sub measurable_const).abs)
        rw [← lintegral_map hφ hFz, hlaw_z z, lintegral_map hφ hGz]
        refine lintegral_congr_ae ?_
        filter_upwards [N.pos, N.fin] with e he0 het
        rw [ENNReal.toReal_mul, log_mul (ENNReal.toReal_pos hz.1.ne' hz.2.ne).ne'
          (ENNReal.toReal_pos he0.ne' het.ne).ne', add_sub_cancel_left]
      rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]
    have h1 : AEStronglyMeasurable (fun x : (List ℕ → ℝ) × (List ℕ → M) =>
        |log (TS zs Y x.1 x.2).toReal - log (YR zs P Y (x.2 [])).toReal|) (treeL P) :=
      (hAi.sub hX0_int).abs.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _) h1,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
          hlogU_int.abs.aestronglyMeasurable, hlint]
  have hpart3 : ∫ x, |logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []| ∂treeL P ≤ cLogZ r := by
    have htri : ∀ᵐ x ∂treeL P, |logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []| ≤
        |log (TS zs Y x.1 x.2).toReal - log (YR zs P Y (x.2 [])).toReal| + |log (UT zs x.1).toReal| := by
      filter_upwards [hdiff_ae] with x hx
      rw [hx]; exact abs_sub _ _
    have h1 : Integrable (fun x : (List ℕ → ℝ) × (List ℕ → M) =>
        |log (TS zs Y x.1 x.2).toReal - log (YR zs P Y (x.2 [])).toReal|) (treeL P) := (hAi.sub hX0_int).abs
    have h2 : Integrable (fun x : (List ℕ → ℝ) × (List ℕ → M) => |log (UT zs x.1).toReal|) (treeL P) :=
      (hlogU_int.comp_fst _).abs
    have hle := integral_mono_ae hdiff_int.abs (h1.add h2) htri
    simp only [Pi.add_apply] at hle
    have h2e : ∫ x, |log (UT zs x.1).toReal| ∂treeL P = ∫ e, |log (UT zs e).toReal| ∂expL := by
      rw [treeL, integral_fun_fst (f := fun e => |log (UT zs e).toReal|)]; simp
    rw [integral_add h1 h2, hL1_eq, h2e] at hle
    exact hle.trans_eq (by simp [cLogZ, zs, two_mul])
  exact ⟨hpart1, hdiff_int, hpart3⟩

theorem lem_logZ : ∃ c : ℕ → ℝ, ∀ {M S : Type} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} (hr : 1 ≤ r)
    (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0)
    (H : Branch M r → S → ℝ) (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H),
    (∀ᵐ z ∂P 0, ∫ x, logZT π₀ H (x.1, Function.update x.2 [] z) ∂treeLaw P = Xrec P (lfE π₀ H) r fun _ => z) ∧
      Integrable (fun x => logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []) (treeLaw P) ∧
      ∫ x, |logZT π₀ H x - Xrec P (lfE π₀ H) r fun _ => x.2 []| ∂treeLaw P ≤ c r := by
  exact ⟨cLogZ, @lem_logZ_explicit⟩

end GaussianComparison.Cascade
