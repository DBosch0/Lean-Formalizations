/-
Paper III, `prop:cubesm`, Step 2: the rate `c` of `cRate` is exact (Cramér lower bound for truncated Gaussian
variables, by exponential tilting). Used for the first moment of the restricted count in `Limit/CubeSM.lean`.
-/
import GaussianComparison.Limit.CubeLM

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open GaussianComparison.Static

noncomputable section

namespace GaussianComparison.Limit

namespace CubeSM

lemma pi_withDensity_gen {p : ℕ} {f : Fin p → ℝ → ENNReal} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((gaussianReal 0 1).withDensity (f i))] :
    (Measure.pi fun i : Fin p => (gaussianReal 0 1).withDensity (f i)) =
      (Measure.pi fun _ : Fin p => gaussianReal 0 1).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : (Set.univ.pi s).indicator (fun x : Fin p → ℝ => ∏ i, f i (x i)) = fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ _)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [h1]
  have hind : iIndepFun (fun (i : Fin p) (x : Fin p → ℝ) => (s i).indicator (f i) (x i)) (Measure.pi fun _ : Fin p => gaussianReal 0 1) :=
    iIndepFun_pi (μ := fun _ : Fin p => gaussianReal 0 1) (X := fun i => (s i).indicator (f i))
      fun i => ((hf i).indicator (hs i)).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 1) i).lintegral_comp ((hf i).indicator (hs i))

lemma pi_withDensity' {p : ℕ} {f : ℝ → ENNReal} (hf : Measurable f)
    [SigmaFinite ((gaussianReal 0 1).withDensity f)] :
    (Measure.pi fun _ : Fin p => (gaussianReal 0 1).withDensity f) =
      (Measure.pi fun _ : Fin p => gaussianReal 0 1).withDensity fun x => ∏ i, f (x i) :=
  pi_withDensity_gen (f := fun _ => f) fun _ => hf

/-- The standard Gaussian law restricted to `(−∞, b]`. -/
def gr (b : ℝ) : Measure ℝ := (gaussianReal 0 1).restrict (Set.Iic b)

instance (b : ℝ) : IsFiniteMeasure (gr b) := by unfold gr; infer_instance

/-- The logarithm of `E[e^{lg}; g ≤ b]`. -/
def psi (b l : ℝ) : ℝ := l ^ 2 / 2 + log (PhiN (b - l))

lemma integrable_exp_gr (b l : ℝ) : Integrable (fun x : ℝ => exp (l * id x)) (gr b) :=
  (integrable_exp_mul_gaussianReal l).restrict

lemma mem_exp (b l : ℝ) : l ∈ interior (integrableExpSet id (gr b)) := by
  have : integrableExpSet id (gr b) = Set.univ := Set.eq_univ_of_forall fun l => integrable_exp_gr b l
  rw [this, interior_univ]; trivial

lemma mgf_gr (b l : ℝ) : mgf id (gr b) l = exp (l ^ 2 / 2) * PhiN (b - l) := by
  rw [← integral_exp_Iic, integral_indicator measurableSet_Iic]; rfl

lemma cgf_gr (b l : ℝ) : cgf id (gr b) l = psi b l := by
  rw [cgf, mgf_gr, Real.log_mul (exp_pos _).ne' (PhiN_pos _).ne', Real.log_exp, psi]

instance (b : ℝ) : NeZero (gr b) := ⟨fun h => by
  have := mgf_gr b 0
  rw [h] at this
  have h2 := PhiN_pos (b - 0)
  simp at this
  simp at h2; linarith⟩

/-- The tilted law. -/
def nu (b l : ℝ) : Measure ℝ := (gr b).tilted fun x => l * id x

instance (b l : ℝ) : IsProbabilityMeasure (nu b l) := isProbabilityMeasure_tilted (integrable_exp_gr b l)

def mm (b l : ℝ) : ℝ := ∫ x, x ∂nu b l

lemma hasDerivAt_psi (b l : ℝ) : HasDerivAt (psi b) (mm b l) l := by
  have h := integral_tilted_mul_self (mem_exp b l)
  have h2 : DifferentiableAt ℝ (cgf id (gr b)) l := (analyticAt_cgf (mem_exp b l)).differentiableAt
  have h3 : cgf id (gr b) = psi b := funext (cgf_gr b)
  rw [mm, nu]
  simp only [id] at h ⊢
  have h4 : ∫ x, x ∂(gr b).tilted (fun x => l * x) = deriv (cgf id (gr b)) l := h
  rw [h4, h3] 
  rw [h3] at h2
  exact h2.hasDerivAt

lemma nu_eq (b l : ℝ) : nu b l = (gaussianReal 0 1).withDensity
    ((Set.Iic b).indicator fun x => ENNReal.ofReal (exp (l * x - psi b l))) := by
  rw [nu, Measure.tilted, gr, ← restrict_withDensity measurableSet_Iic, withDensity_indicator measurableSet_Iic,
    restrict_withDensity measurableSet_Iic]
  congr 1
  funext x
  have h : ∫ x, exp (l * id x) ∂(gaussianReal 0 1).restrict (Set.Iic b) = exp (psi b l) := by
    have := mgf_gr b l
    rw [mgf, gr] at this
    rw [this, psi, exp_add, exp_log (PhiN_pos _)]
  rw [h, ← exp_sub]; rfl

lemma psi_growth (b : ℝ) {u : ℝ} (hu : 0 < u) : ∃ C : ℝ, ∀ l ≥ 0, l * (b - u) - C ≤ psi b l := by
  set c := (gaussianReal 0 1).real (Set.Ioc (b - u) b) with hc
  have hc0 : 0 < c := by
    rw [hc, measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    have : (0 : ENNReal) < volume (Set.Ioc (b - u) b) := by rw [Real.volume_Ioc]; simpa using hu
    exact pos_iff_ne_zero.2 fun h0 => this.ne' ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0)
  refine ⟨-log c, fun l hl => ?_⟩
  have h1 : exp (l * (b - u)) * c ≤ exp (psi b l) := by
    rw [psi, exp_add, exp_log (PhiN_pos _), ← integral_exp_Iic, hc, mul_comm, ← smul_eq_mul,
      ← integral_indicator_const _ measurableSet_Ioc]
    refine integral_mono ((integrable_const _).indicator measurableSet_Ioc)
      ((integrable_exp_mul_gaussianReal l).indicator measurableSet_Iic) fun x => ?_
    by_cases hx : x ∈ Set.Ioc (b - u) b
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Iic.2 hx.2)]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.1.le hl)
    · rw [Set.indicator_of_notMem hx]; exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  rw [← exp_log hc0, ← exp_add] at h1
  have := exp_le_exp.1 h1
  linarith

/-- A tilt that nearly attains the rate `c(t)`. -/
lemma tilt_exists {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) : ∃ a l : ℝ, 0 ≤ l ∧ a ≤ mm (t + a) l ∧
    l * mm (t + a) l - psi (t + a) l ≤ cRate t + ε := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (show cRate t < cRate t + ε by linarith)
  set b := t + a with hb
  set f : ℝ → ℝ := fun l => l * a - psi b l with hf
  have hfd : ∀ l, HasDerivAt f (a - mm b l) l := fun l => by
    have h := ((hasDerivAt_id l).mul_const a).sub (hasDerivAt_psi b l)
    rw [one_mul] at h
    exact h
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun l => (hfd l).continuousAt
  obtain ⟨C, hC⟩ := psi_growth b (half_pos ht)
  have hup : ∀ l ≥ 0, f l ≤ C - l * (t / 2) := fun l hl => by
    have := hC l hl
    simp only [hf]; rw [hb] at this ⊢; nlinarith
  set L := max 0 ((C - f 0) / (t / 2)) with hL
  obtain ⟨l, hl, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_isMaxOn ⟨0, le_rfl, le_max_left _ _⟩ hfc.continuousOn
  have hmax' : ∀ x ≥ 0, f x ≤ f l := fun x hx => by
    by_cases hxL : x ≤ L
    · exact hmax ⟨hx, hxL⟩
    · refine le_trans ?_ (hmax ⟨le_rfl, le_max_left _ _⟩)
      refine (hup x hx).trans ?_
      have h1 : (C - f 0) / (t / 2) ≤ x := (le_max_right _ _).trans (not_le.1 hxL).le
      rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hbd : f l ≤ sSup ((fun l => l * a - l ^ 2 / 2 - log (PhiN (t + a - l))) '' Set.Ici 0) := by
    refine le_csSup ⟨f l, ?_⟩ ⟨l, hl.1, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine le_trans (le_of_eq ?_) (hmax' x hx); simp only [hf, psi]; ring
    · simp only [hf, psi]; ring
  have key : a ≤ mm b l ∧ l * mm b l = l * a := by
    rcases eq_or_lt_of_le hl.1 with h0 | h0
    · subst h0
      refine ⟨?_, by simp⟩
      by_contra h
      have h1 := (hasDerivAt_iff_tendsto_slope.1 (hfd 0)).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
      have h2 := h1.eventually (lt_mem_nhds (show 0 < a - mm b 0 by linarith [not_le.1 h]))
      obtain ⟨x, hx, hx0⟩ := (h2.and self_mem_nhdsWithin).exists
      have hx0' : (0 : ℝ) < x := hx0
      rw [slope_def_field, sub_zero] at hx
      have := (div_pos_iff_of_pos_right hx0').1 hx
      linarith [hmax' x hx0'.le]
    · have hloc : IsLocalMax f l := by
        filter_upwards [lt_mem_nhds h0] with x hx using hmax' x (le_of_lt hx)
      have := hloc.hasDerivAt_eq_zero (hfd l)
      have h2 : mm b l = a := by linarith
      rw [h2]; exact ⟨le_rfl, rfl⟩
  refine ⟨a, l, hl.1, key.1, ?_⟩
  rw [key.2]
  have : f l = l * a - psi b l := rfl
  linarith

lemma memLp_id_nu (b l : ℝ) : MemLp (fun x : ℝ => x) 2 (nu b l) := by
  have := memLp_tilted_mul (mem_exp b l) 2
  exact_mod_cast this

/-- **Exactness of the rate `c`** (lower bound). -/
theorem maxdev_lb {t δ ε : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε) : ∀ᶠ p : ℕ in atTop,
    exp (-(p * (cRate t + ε))) ≤ (gaussV (E := Fin p) 1).real {g | ∀ j, g j - (∑ k, g k) / p ≤ t + δ} := by
  obtain ⟨a, l, hl, hm, hval⟩ := tilt_exists ht (show 0 < ε / 3 by positivity)
  set b := t + a with hb
  set m := mm b l with hmdef
  set η := min δ (ε / 3 / (l + 1)) with hη
  have hη0 : 0 < η := lt_min hδ (by positivity)
  set V := Var[fun x : ℝ => x; nu b l] with hV
  have hV0 : 0 ≤ V := variance_nonneg _ _
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * V / η ^ 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * log 2 / ε)] with p hp hpV hpl
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set A : Set (Fin p → ℝ) := {g | ∀ j, g j - (∑ k, g k) / p ≤ t + δ} with hA
  have hsumm : Measurable fun g : Fin p → ℝ => (∑ k, g k) / p :=
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k).div_const _
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le ((measurable_pi_apply j).sub hsumm) measurable_const
  set P := Measure.pi fun _ : Fin p => nu b l with hP
  set B : Set (Fin p → ℝ) := {g | |(∑ k, g k) / p - m| < η} with hB
  have hBm : MeasurableSet B := measurableSet_lt (hsumm.sub measurable_const).abs measurable_const
  -- Chebyshev
  have hvar : Var[fun g : Fin p → ℝ => ∑ k, g k; P] = p * V := by
    have := variance_sum_pi (μ := fun _ : Fin p => nu b l) (X := fun _ x => x) fun _ => memLp_id_nu b l
    have h2 : (∑ i : Fin p, fun ω : Fin p → ℝ => ω i) = fun g => ∑ k, g k := by funext g; simp
    rw [h2] at this
    rw [this]; simp [hV]
  have hmean : ∫ g, ∑ k, g k ∂P = p * m := by
    rw [integral_finsetSum _ fun k _ => ?_]
    · have : ∀ k : Fin p, ∫ g : Fin p → ℝ, g k ∂P = m := fun k => by
        have h := (measurePreserving_eval (fun _ : Fin p => nu b l) k)
        have h2 := integral_map (μ := P) h.measurable.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
        rw [h.map_eq] at h2
        exact h2.symm
      simp [this]
    · exact (measurePreserving_eval (fun _ : Fin p => nu b l) k).integrable_comp_of_integrable
        ((memLp_id_nu b l).integrable (by norm_num))
  have hLp : MemLp (fun g : Fin p → ℝ => ∑ k, g k) 2 P :=
    memLp_finsetSum _ fun k _ => (memLp_id_nu b l).comp_measurePreserving (measurePreserving_eval (fun _ : Fin p => nu b l) k)
  have hcheb : 1 / 2 ≤ P.real B := by
    have h1 := meas_ge_le_variance_div_sq hLp (show 0 < p * η by positivity)
    rw [hvar, hmean] at h1
    have h2 : P.real Bᶜ ≤ 1 / 2 := by
      have h3 : Bᶜ ⊆ {g : Fin p → ℝ | p * η ≤ |(∑ k, g k) - p * m|} := fun g hg => by
        have hg' : η ≤ |(∑ k, g k) / p - m| := not_lt.1 hg
        change p * η ≤ _
        have e : (∑ k, g k) - p * m = p * ((∑ k, g k) / p - m) := by field_simp
        rw [e, abs_mul, abs_of_pos hp0]
        exact mul_le_mul_of_nonneg_left hg' hp0.le
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ((measure_mono h3).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_)))
      rw [div_le_iff₀ (by positivity)] at hpV
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [measureReal_compl hBm, probReal_univ] at h2
    linarith
  -- change of measure
  have hfm : Measurable ((Set.Iic b).indicator fun x => ENNReal.ofReal (exp (l * x - psi b l))) :=
    Measurable.indicator (by fun_prop) measurableSet_Iic
  have hsf : SigmaFinite ((gaussianReal 0 1).withDensity ((Set.Iic b).indicator fun x => ENNReal.ofReal (exp (l * x - psi b l)))) := by
    rw [← nu_eq]; infer_instance
  have hPd : P = (gaussV (E := Fin p) 1).withDensity
      fun x => ∏ i, (Set.Iic b).indicator (fun x => ENNReal.ofReal (exp (l * x - psi b l))) (x i) := by
    rw [hP, nu_eq]; exact pi_withDensity' hfm
  set R := exp (p * (l * (m + η) - psi b l)) with hR
  have hPB : P B ≤ ENNReal.ofReal R * gaussV (E := Fin p) 1 A := by
    rw [hPd, withDensity_apply _ hBm, ← setLIntegral_const, ← lintegral_indicator hBm, ← lintegral_indicator hAm]
    refine lintegral_mono fun g => ?_
    by_cases hg : g ∈ B
    · rw [Set.indicator_of_mem hg]
      by_cases hgb : ∀ i, g i ≤ b
      · have hg' : |(∑ k, g k) / p - m| < η := hg
        rw [abs_lt] at hg'
        have hgA : g ∈ A := fun j => by
          have := hgb j
          have h3 := min_le_left δ (ε / 3 / (l + 1))
          rw [← hη] at h3
          linarith [hg'.1]
        rw [Set.indicator_of_mem hgA]
        have h4 : ∀ i, (Set.Iic b).indicator (fun x => ENNReal.ofReal (exp (l * x - psi b l))) (g i) =
            ENNReal.ofReal (exp (l * g i - psi b l)) := fun i => Set.indicator_of_mem (Set.mem_Iic.2 (hgb i)) _
        simp_rw [h4]
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h5 : ∑ k, g k ≤ p * (m + η) := by
          have := hg'.2
          have h6 : (∑ k, g k) / p < m + η := by linarith
          rw [div_lt_iff₀ hp0] at h6; linarith
        nlinarith [mul_le_mul_of_nonneg_left h5 hl]
      · push Not at hgb
        obtain ⟨i, hi⟩ := hgb
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem (show g i ∉ Set.Iic b from not_le.2 hi) _)]
        exact zero_le
    · rw [Set.indicator_of_notMem hg]; exact zero_le
  have hPB' : P.real B ≤ R * (gaussV (E := Fin p) 1).real A := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hPB
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at this
  have h7 : R ≤ exp (p * (cRate t + 2 * ε / 3)) := by
    refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hp0.le)
    have h8 : l * η ≤ ε / 3 := by
      have h9 := min_le_right δ (ε / 3 / (l + 1))
      rw [← hη] at h9
      have h10 : l * (ε / 3 / (l + 1)) ≤ ε / 3 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      exact (mul_le_mul_of_nonneg_left h9 hl).trans h10
    linarith
  have h11 : 2 ≤ exp (p * (ε / 3)) := by
    rw [div_le_iff₀ hε] at hpl
    rw [← Real.log_le_iff_le_exp two_pos]; linarith
  have h12 : 1 / 2 ≤ exp (p * (cRate t + 2 * ε / 3)) * (gaussV (E := Fin p) 1).real A :=
    hcheb.trans (hPB'.trans (mul_le_mul_of_nonneg_right h7 measureReal_nonneg))
  have h13 : exp (-(p * (cRate t + ε))) * exp (p * (cRate t + 2 * ε / 3)) * exp (p * (ε / 3)) = 1 := by
    rw [← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
  have h14 : exp (-(p * (cRate t + ε))) * exp (p * (cRate t + 2 * ε / 3)) ≤ 1 / 2 := by
    have := exp_pos (-(p * (cRate t + ε)))
    have := exp_pos (p * (cRate t + 2 * ε / 3))
    nlinarith [mul_pos (exp_pos (-(p * (cRate t + ε)))) (exp_pos (p * (cRate t + 2 * ε / 3)))]
  have h15 := exp_pos (p * (cRate t + 2 * ε / 3))
  refine le_of_mul_le_mul_right ?_ h15
  calc _ ≤ 1 / 2 := h14
    _ ≤ _ := h12
    _ = _ := mul_comm _ _

end CubeSM

end GaussianComparison.Limit
