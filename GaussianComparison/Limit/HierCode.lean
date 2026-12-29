import GaussianComparison.Limit.HierLim

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

/-! ### A second-moment lemma for i.i.d. codewords -/

section Count

variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]

/-- Deterministic part: disjointification of a finite union. -/
lemma union_lower {ι : Type*} [DecidableEq ι] (ν : Measure Z) [IsProbabilityMeasure ν] (S : Finset ι)
    (B : ι → Set Z) (hB : ∀ i, MeasurableSet (B i)) {y : ℝ} (hy : 0 < y) (hlow : ∀ i ∈ S, y ≤ ν.real (B i)) :
    y * ((S.card : ℝ) - ∑ i ∈ S, ∑ j ∈ S.erase i, ν.real (B i ∩ B j) / ν.real (B i)) ≤
      ν.real (⋃ i ∈ S, B i) := by
  set D : ι → Set Z := fun i => B i \ ⋃ j ∈ S.erase i, B j with hD
  have hDm : ∀ i, MeasurableSet (D i) := fun i =>
    (hB i).diff (Finset.measurableSet_biUnion _ fun j _ => hB j)
  have hdisj : (S : Set ι).PairwiseDisjoint D := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    exact hz.2 (Set.mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hij.symm, hj⟩, hz'.1⟩)
  have h1 : ∑ i ∈ S, ν.real (D i) = ν.real (⋃ i ∈ S, D i) :=
    (measureReal_biUnion_finset hdisj fun i _ => hDm i).symm
  have h2 : ν.real (⋃ i ∈ S, D i) ≤ ν.real (⋃ i ∈ S, B i) :=
    measureReal_mono (Set.iUnion₂_mono fun i _ => Set.sdiff_subset) (measure_ne_top _ _)
  refine le_trans ?_ (h1.le.trans h2)
  rw [mul_sub, Finset.mul_sum, ← nsmul_eq_mul', ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hBi : 0 < ν.real (B i) := hy.trans_le (hlow i hi)
  set w := ∑ j ∈ S.erase i, ν.real (B i ∩ B j) with hw
  have hsum : ∑ j ∈ S.erase i, ν.real (B i ∩ B j) / ν.real (B i) = w / ν.real (B i) := by
    rw [hw, Finset.sum_div]
  have hDi : ν.real (B i) - w ≤ ν.real (D i) := by
    have e : B i ⊆ D i ∪ ⋃ j ∈ S.erase i, (B i ∩ B j) := by
      intro z hz
      by_cases h : z ∈ ⋃ j ∈ S.erase i, B j
      · right
        obtain ⟨j, hj, hz'⟩ := Set.mem_iUnion₂.1 h
        exact Set.mem_iUnion₂.2 ⟨j, hj, hz, hz'⟩
      · exact Or.inl ⟨hz, h⟩
    have h3 := (measureReal_mono (μ := ν) e).trans (measureReal_union_le _ _)
    have h4 := measureReal_biUnion_finset_le (μ := ν) (S.erase i) (fun j => B i ∩ B j)
    linarith
  rw [hsum]
  by_cases hneg : 1 - w / ν.real (B i) ≤ 0
  · exact (by nlinarith : y - y * (w / ν.real (B i)) ≤ 0).trans measureReal_nonneg
  · push Not at hneg
    calc y - y * (w / ν.real (B i)) = y * (1 - w / ν.real (B i)) := by ring
      _ ≤ ν.real (B i) * (1 - w / ν.real (B i)) := mul_le_mul_of_nonneg_right (hlow i hi) hneg.le
      _ = ν.real (B i) - w := by field_simp
      _ ≤ _ := hDi

/-- **Second moment for a random subset of the codewords.** Codewords are i.i.d. `μ`. If every codeword of `I` is hit
with `ν`-probability `≥ y` inside `G`, and every `z ∈ G` hits a codeword with probability `≤ π`, then, for any
`M' ≤ M`, outside an event of probability `4/(M'μ(I)) + 4M'π` some codeword is hit with `ν`-probability
`≥ y M' μ(I)/4`. -/
lemma count_lower (ν : Measure Z) (μ : Measure U) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {M M' : ℕ} (hM : M' ≤ M) {G : Set Z} {I : Set U} {E : Set (Z × U)} (hG : MeasurableSet G)
    (hI : MeasurableSet I) (hE : MeasurableSet E) {y pp : ℝ} (hy : 0 < y) (hpp : 0 ≤ pp)
    (hlow : ∀ᵐ u ∂μ, u ∈ I → y ≤ ν.real {z | z ∈ G ∧ (z, u) ∈ E})
    (hup : ∀ z ∈ G, μ.real {u | u ∈ I ∧ (z, u) ∈ E} ≤ pp) (hq : 0 < M' * μ.real I) :
    (Measure.pi fun _ : Fin M => μ).real
      {c | ν.real {z | z ∈ G ∧ ∃ i, c i ∈ I ∧ (z, c i) ∈ E} < y * (M' * μ.real I) / 4} ≤
      4 / (M' * μ.real I) + 4 * (M' * pp) := by
  classical
  set P := Measure.pi fun _ : Fin M => μ
  set q := μ.real I with hqdef
  set S0 : Finset (Fin M) := Finset.univ.filter fun i => (i : ℕ) < M' with hS0
  have hcard : S0.card = M' := by
    rw [hS0, Fin.card_filter_val_lt, min_eq_right hM]
  set B : U → Set Z := fun u => {z | z ∈ G ∧ (z, u) ∈ E} with hBdef
  have hBm : ∀ u, MeasurableSet (B u) := fun u => hG.inter (measurable_prodMk_right hE)
  -- the pair terms
  set F : U × U → ENNReal := fun x => (I ×ˢ I).indicator (fun x => ν (B x.1 ∩ B x.2) / ν (B x.1)) x with hF
  have hT3 : MeasurableSet {x : (U × U) × Z | x.2 ∈ B x.1.1 ∩ B x.1.2} := by
    have h1 : Measurable fun x : (U × U) × Z => (x.2, x.1.1) := by fun_prop
    have h2 : Measurable fun x : (U × U) × Z => (x.2, x.1.2) := by fun_prop
    exact ((measurable_snd hG).inter (h1 hE)).inter ((measurable_snd hG).inter (h2 hE))
  have hT2 : MeasurableSet {x : U × Z | x.2 ∈ B x.1} := by
    have h1 : Measurable fun x : U × Z => (x.2, x.1) := by fun_prop
    exact (measurable_snd hG).inter (h1 hE)
  have hmB : Measurable fun u => ν (B u) := measurable_measure_prodMk_left hT2
  have hmBB : Measurable fun x : U × U => ν (B x.1 ∩ B x.2) := measurable_measure_prodMk_left hT3
  have hFm : Measurable F := (hmBB.div (hmB.comp measurable_fst)).indicator (hI.prod hI)
  -- first moment of the pair terms
  have hFint : ∫⁻ x, F x ∂(μ.prod μ) ≤ ENNReal.ofReal (q * pp) := by
    rw [lintegral_prod _ hFm.aemeasurable]
    have hin : ∀ u, ∫⁻ u', F (u, u') ∂μ ≤ I.indicator (fun _ => ENNReal.ofReal pp) u := by
      intro u
      by_cases hu : u ∈ I
      · rw [Set.indicator_of_mem hu]
        have e1 : ∀ u', F (u, u') = I.indicator (fun u' => ν (B u ∩ B u')) u' * (ν (B u))⁻¹ := by
          intro u'
          by_cases hu' : u' ∈ I
          · simp only [hF]
            rw [Set.indicator_of_mem (Set.mk_mem_prod hu hu'), Set.indicator_of_mem hu', div_eq_mul_inv]
          · simp only [hF]
            rw [Set.indicator_of_notMem (fun h : (u, u') ∈ I ×ˢ I => hu' h.2), Set.indicator_of_notMem hu', zero_mul]
        simp_rw [e1]
        have hmu : Measurable (I.indicator fun u' => ν (B u ∩ B u')) :=
          (hmBB.comp measurable_prodMk_left).indicator hI
        rw [lintegral_mul_const _ hmu]
        have e2 : ∫⁻ u', I.indicator (fun u' => ν (B u ∩ B u')) u' ∂μ ≤ ENNReal.ofReal pp * ν (B u) := by
          have hT : MeasurableSet {x : U × Z | x.2 ∈ B u ∧ x.1 ∈ I ∧ (x.2, x.1) ∈ E} := by
            have h1 : Measurable fun x : U × Z => (x.2, x.1) := by fun_prop
            exact (measurable_snd (hBm u)).inter ((measurable_fst hI).inter (h1 hE))
          have e3 : ∀ u', I.indicator (fun u' => ν (B u ∩ B u')) u' =
              ν (Prod.mk u' ⁻¹' {x : U × Z | x.2 ∈ B u ∧ x.1 ∈ I ∧ (x.2, x.1) ∈ E}) := by
            intro u'
            by_cases hu' : u' ∈ I
            · rw [Set.indicator_of_mem hu']
              congr 1; ext z
              exact ⟨fun h => ⟨h.1, hu', h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2.2⟩⟩
            · rw [Set.indicator_of_notMem hu']
              symm
              convert measure_empty (μ := ν)
              ext z; exact ⟨fun h => hu' h.2.1, fun h => h.elim⟩
          simp_rw [e3]
          rw [← Measure.prod_apply hT, Measure.prod_apply_symm hT]
          have e4 : ∀ z, μ ((fun u' => (u', z)) ⁻¹' {x : U × Z | x.2 ∈ B u ∧ x.1 ∈ I ∧ (x.2, x.1) ∈ E}) ≤
              (B u).indicator (fun _ => ENNReal.ofReal pp) z := by
            intro z
            by_cases hz : z ∈ B u
            · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
              refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono (fun u' h => ?_)) (hup z hz.1))
              exact ⟨h.2.1, h.2.2⟩
            · rw [Set.indicator_of_notMem hz]
              refine le_of_eq ?_
              convert measure_empty (μ := μ)
              ext u'; exact ⟨fun h => hz h.1, fun h => h.elim⟩
          refine (lintegral_mono e4).trans ?_
          rw [lintegral_indicator_const (hBm u)]
        refine (mul_le_mul_of_nonneg_right e2 bot_le).trans ?_
        rw [mul_assoc]
        calc ENNReal.ofReal pp * (ν (B u) * (ν (B u))⁻¹) ≤ ENNReal.ofReal pp * 1 := by
              gcongr; exact ENNReal.mul_inv_le_one _
          _ = _ := mul_one _
      · rw [Set.indicator_of_notMem hu]
        refine le_of_eq ?_
        have : ∀ u', F (u, u') = 0 := fun u' => Set.indicator_of_notMem (fun h : (u, u') ∈ I ×ˢ I => hu h.1) _
        simp_rw [this]; simp
    refine (lintegral_mono hin).trans ?_
    rw [lintegral_indicator_const hI, ENNReal.ofReal_mul measureReal_nonneg, mul_comm, ofReal_measureReal]
  have hPpair : ∀ i j : Fin M, i ≠ j → ∫⁻ c, F (c i, c j) ∂P ≤ ENNReal.ofReal (q * pp) := by
    intro i j hij
    have hind : iIndepFun (fun i (c : Fin M → U) => c i) P :=
      iIndepFun_pi (μ := fun _ => μ) (X := fun _ x => x) fun _ => aemeasurable_id
    have hmap : P.map (fun c => (c i, c j)) = μ.prod μ := by
      have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).1 (hind.indepFun hij)
      rw [h, (measurePreserving_eval (fun _ : Fin M => μ) i).map_eq,
        (measurePreserving_eval (fun _ : Fin M => μ) j).map_eq]
    rw [← hmap, lintegral_map hFm ((measurable_pi_apply i).prodMk (measurable_pi_apply j))] at hFint
    exact hFint
  -- the total of the pair terms
  set W : (Fin M → U) → ENNReal := fun c => ∑ i ∈ S0, ∑ j ∈ S0.erase i, F (c i, c j) with hW
  have hWm : Measurable W := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    hFm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hWint : ∫⁻ c, W c ∂P ≤ ENNReal.ofReal (M' * (M' * (q * pp))) := by
    have hqpp : 0 ≤ q * pp := mul_nonneg measureReal_nonneg hpp
    have hFij : ∀ i j : Fin M, Measurable fun c : Fin M → U => F (c i, c j) := fun i j =>
      hFm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    simp only [hW]
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hFij i j]
    calc ∑ i ∈ S0, ∫⁻ c, ∑ j ∈ S0.erase i, F (c i, c j) ∂P
        ≤ ∑ i ∈ S0, ENNReal.ofReal (M' * (q * pp)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_finsetSum _ fun j _ => hFij i j]
          calc ∑ j ∈ S0.erase i, ∫⁻ c, F (c i, c j) ∂P ≤ ∑ j ∈ S0.erase i, ENNReal.ofReal (q * pp) :=
                Finset.sum_le_sum fun j hj => hPpair i j (Finset.ne_of_mem_erase hj).symm
            _ ≤ ∑ j ∈ S0, ENNReal.ofReal (q * pp) :=
                Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
            _ = ENNReal.ofReal (M' * (q * pp)) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
      _ = _ := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, ENNReal.ofReal_mul (p := (M' : ℝ)) (q := M' * (q * pp))
            (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  -- the number of codewords in `I`
  set N : (Fin M → U) → ℝ := fun c => ∑ i ∈ S0, I.indicator (fun _ => (1 : ℝ)) (c i) with hN
  have hNbad : P.real {c | N c < M' * q / 2} ≤ 4 / (M' * q) := by
    have hXm : Measurable (I.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hI
    have hXL : ∀ i : Fin M, MemLp (fun c : Fin M → U => I.indicator (fun _ => (1 : ℝ)) (c i)) 2 P := fun i =>
      MemLp.of_bound ((hXm.comp (measurable_pi_apply i)).aestronglyMeasurable) 1 (ae_of_all _ fun c => by
        simp only [Set.indicator]; split_ifs <;> simp)
    have hint1 : ∀ i : Fin M, ∫ c, I.indicator (fun _ => (1 : ℝ)) (c i) ∂P = q := fun i => by
      have h := integral_comp_eval (μ := fun _ : Fin M => μ) (i := i) (f := I.indicator (fun _ => (1 : ℝ)))
        hXm.aestronglyMeasurable
      rw [h, integral_indicator_const _ hI]; simp [hqdef]
    have hvar1 : ∀ i : Fin M, variance (fun c : Fin M → U => I.indicator (fun _ => (1 : ℝ)) (c i)) P ≤ q := fun i => by
      refine (variance_le_expectation_sq (hXL i).aestronglyMeasurable).trans ?_
      refine le_of_eq ?_
      rw [← hint1 i]
      refine integral_congr_ae (ae_of_all _ fun c => ?_)
      simp only [Set.indicator, Pi.pow_apply]; split_ifs <;> simp
    have hind : iIndepFun (fun (i : Fin M) (c : Fin M → U) => I.indicator (fun _ => (1 : ℝ)) (c i)) P :=
      iIndepFun_pi (μ := fun _ => μ) (X := fun _ x => I.indicator (fun _ => (1 : ℝ)) x) fun _ => hXm.aemeasurable
    have hNsum : N = ∑ i ∈ S0, fun c : Fin M → U => I.indicator (fun _ => (1 : ℝ)) (c i) := by
      funext c; simp [hN]
    have hNL : MemLp N 2 P := by rw [hNsum]; exact memLp_finsetSum' _ fun i _ => hXL i
    have hNmean : ∫ c, N c ∂P = M' * q := by
      simp only [hN]
      rw [integral_finsetSum _ fun i _ => (hXL i).integrable (by norm_num)]
      simp_rw [hint1]; rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hNvar : variance N P ≤ M' * q := by
      rw [hNsum, IndepFun.variance_sum (fun i _ => hXL i) fun i _ j _ hij => hind.indepFun hij]
      calc _ ≤ ∑ i ∈ S0, q := Finset.sum_le_sum fun i _ => hvar1 i
        _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hc := meas_ge_le_variance_div_sq hNL (c := M' * q / 2) (by positivity)
    have hsub : {c | N c < M' * q / 2} ⊆ {c | M' * q / 2 ≤ |N c - ∫ c, N c ∂P|} := by
      intro c hc
      simp only [Set.mem_ofPred_eq] at hc ⊢
      rw [hNmean, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    refine (measureReal_mono hsub).trans ?_
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h2
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hq]
    nlinarith [mul_le_mul_of_nonneg_right hNvar hq.le]
  -- the pair terms are small
  have hWbad : P.real {c | ENNReal.ofReal (M' * q / 4) ≤ W c} ≤ 4 * (M' * pp) := by
    have h := mul_meas_ge_le_lintegral₀ (μ := P) hWm.aemeasurable (ENNReal.ofReal (M' * q / 4))
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans hWint)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
      (by have : 0 ≤ q := measureReal_nonneg
          positivity)] at h2
    have h3 : M' * q * (P.real {c | ENNReal.ofReal (M' * q / 4) ≤ W c}) ≤ M' * q * (4 * (M' * pp)) := by
      change _ * P.real _ ≤ _ at h2
      nlinarith
    exact le_of_mul_le_mul_left h3 hq
  have haeP : ∀ᵐ c ∂P, ∀ i, c i ∈ I → y ≤ ν.real (B (c i)) := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval (fun _ : Fin M => μ) i).quasiMeasurePreserving.ae hlow
  -- conclusion
  have hfin : ∀ᵐ c ∂P, c ∈ {c : Fin M → U | ν.real {z | z ∈ G ∧ ∃ i, c i ∈ I ∧ (z, c i) ∈ E} < y * (M' * q) / 4} →
      c ∈ {c | N c < M' * q / 2} ∪ {c | ENNReal.ofReal (M' * q / 4) ≤ W c} := by
    filter_upwards [haeP] with c hc hbad
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    simp only [Set.mem_ofPred_eq, not_lt, not_le] at hcon hbad
    obtain ⟨hN1, hW1⟩ := hcon
    set S := S0.filter fun i => c i ∈ I with hS
    have hNc : N c = S.card := by
      simp only [hN, Set.indicator_apply]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hWc : ∑ i ∈ S, ∑ j ∈ S.erase i, ν.real (B (c i) ∩ B (c j)) / ν.real (B (c i)) ≤ (W c).toReal := by
      have hWne : W c ≠ ⊤ := (hW1.trans_le le_top).ne
      have e1 : ENNReal.ofReal (∑ i ∈ S, ∑ j ∈ S.erase i, ν.real (B (c i) ∩ B (c j)) / ν.real (B (c i))) ≤ W c := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity]
        simp only [hW]
        refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        have hiS := Finset.mem_filter.1 hi
        refine (Finset.sum_le_sum fun j hj => ?_).trans
          (Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _)))
        have hjS := Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)
        simp only [hF]
        rw [Set.indicator_of_mem (Set.mk_mem_prod hiS.2 hjS.2), ENNReal.ofReal_div_of_pos (hy.trans_le (hc i hiS.2)),
          ofReal_measureReal, ofReal_measureReal]
      have := ENNReal.toReal_mono hWne e1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)] at this
    have hW2 : (W c).toReal < M' * q / 4 := by
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ M' * q / 4)]
      exact (ENNReal.toReal_lt_toReal (hW1.trans_le le_top).ne ENNReal.ofReal_ne_top).2 hW1
    have h := union_lower ν S (fun i => B (c i)) (fun i => hBm _) hy fun i hi => hc i (Finset.mem_filter.1 hi).2
    have hsub : (⋃ i ∈ S, B (c i)) ⊆ {z | z ∈ G ∧ ∃ i, c i ∈ I ∧ (z, c i) ∈ E} := by
      intro z hz
      obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 hz
      exact ⟨hz.1, i, (Finset.mem_filter.1 hi).2, hz.2⟩
    have h2 := h.trans (measureReal_mono hsub)
    rw [← hNc] at h2
    have h3 : y * (M' * q / 4) < y * (N c - ∑ i ∈ S, ∑ j ∈ S.erase i, ν.real (B (c i) ∩ B (c j)) / ν.real (B (c i))) :=
      mul_lt_mul_of_pos_left (by linarith) hy
    linarith
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hfin)).trans ((measureReal_union_le _ _).trans (add_le_add hNbad hWbad))

end Count

/-! ### Affine change of measure for a standard Gaussian vector -/

section Affine

lemma gauss_affine_one {b σ : ℝ} (hσ : 0 < σ) {s : Set ℝ} (hs : MeasurableSet s) :
    gaussianReal 0 1 s = ∫⁻ y, s.indicator 1 (b + σ * y) *
      ENNReal.ofReal (σ * exp ((y ^ 2 - (b + σ * y) ^ 2) / 2)) ∂gaussianReal 0 1 := by
  have hT : Measurable fun y : ℝ => b + σ * y := by fun_prop
  have hmap : (gaussianReal 0 1).map (fun y : ℝ => b + σ * y) = gaussianReal b (Real.toNNReal (σ ^ 2)) := by
    have h1 : (gaussianReal 0 1).map (fun y : ℝ => σ * y) = gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
    have h2 := gaussianReal_map_const_add (μ := 0) (v := Real.toNNReal (σ ^ 2)) b
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h2
    simpa [Function.comp_def] using h2
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  set J : ℝ → ENNReal := fun x => ENNReal.ofReal (σ * exp ((((x - b) / σ) ^ 2 - x ^ 2) / 2)) with hJ
  have hJm : Measurable J := by fun_prop
  have hpdf : ∀ x, gaussianPDF 0 1 x = J x * gaussianPDF b (Real.toNNReal (σ ^ 2)) x := by
    intro x
    simp only [gaussianPDF, hJ, gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ), NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hσ.le]
    have h2 : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [show σ * exp ((((x - b) / σ) ^ 2 - x ^ 2) / 2) * ((√(2 * π) * σ)⁻¹ * exp (-(x - b) ^ 2 / (2 * σ ^ 2))) =
      (√(2 * π))⁻¹ * (exp ((((x - b) / σ) ^ 2 - x ^ 2) / 2) * exp (-(x - b) ^ 2 / (2 * σ ^ 2))) by
        field_simp, ← exp_add]
    congr 2; field_simp; ring
  have h3 : gaussianReal 0 1 s = ∫⁻ x, s.indicator 1 x * J x ∂gaussianReal b (Real.toNNReal (σ ^ 2)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero b hv, withDensity_apply _ hs,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
        (g := fun x => s.indicator 1 x * J x) ((measurable_one.indicator hs).mul hJm), ← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, Pi.mul_apply, Pi.one_apply, one_mul, hpdf x, mul_comm]
    · simp [Set.indicator_of_notMem hx]
  rw [h3, ← hmap, lintegral_map (f := fun x => s.indicator 1 x * J x) ((measurable_one.indicator hs).mul hJm) hT]
  refine lintegral_congr fun y => ?_
  simp only [hJ]
  rw [show (b + σ * y - b) / σ = y by field_simp; ring]

variable {p : ℕ}

/-- **Affine change of measure.** If the likelihood ratio of `y ↦ b + σy` is `≥ e^ℓ` on the preimage of `E`, then
`P(E) ≥ e^ℓ P(b + σy ∈ E)`. -/
lemma affine_lower (b σ : Fin p → ℝ) (hσ : ∀ k, 0 < σ k) {E : Set (Fin p → ℝ)} (hE : MeasurableSet E) {ℓ : ℝ}
    (hℓ : ∀ y : Fin p → ℝ, (fun k => b k + σ k * y k) ∈ E →
      ℓ ≤ ∑ k, (log (σ k) + (y k ^ 2 - (b k + σ k * y k) ^ 2) / 2)) :
    exp ℓ * (gaussPi p).real {y | (fun k => b k + σ k * y k) ∈ E} ≤ (gaussPi p).real E := by
  set T : (Fin p → ℝ) → (Fin p → ℝ) := fun y k => b k + σ k * y k with hT
  have hTm : Measurable T := by fun_prop
  set J : (Fin p → ℝ) → ENNReal := fun y =>
    ∏ k, ENNReal.ofReal (σ k * exp ((y k ^ 2 - (b k + σ k * y k) ^ 2) / 2)) with hJ
  have hJm : Measurable J := by fun_prop
  have hind : iIndepFun (fun k (y : Fin p → ℝ) => y k) (gaussPi p) :=
    iIndepFun_pi (μ := fun _ => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id
  have hkey : ((gaussPi p).withDensity J).map T = gaussPi p := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hTm (MeasurableSet.univ_pi hs),
      withDensity_apply _ (hTm (MeasurableSet.univ_pi hs)), ← lintegral_indicator (hTm (MeasurableSet.univ_pi hs))]
    set g : Fin p → ℝ → ENNReal := fun k x => (s k).indicator 1 (b k + σ k * x) *
      ENNReal.ofReal (σ k * exp ((x ^ 2 - (b k + σ k * x) ^ 2) / 2)) with hg
    have hgm : ∀ k, Measurable (g k) := fun k => by
      have : Measurable fun x : ℝ => (s k).indicator (1 : ℝ → ENNReal) (b k + σ k * x) :=
        (measurable_one.indicator (hs k)).comp (by fun_prop)
      exact this.mul (by fun_prop)
    have e1 : ∀ y, (T ⁻¹' Set.univ.pi s).indicator J y = ∏ k, g k (y k) := by
      intro y
      by_cases hy : T y ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem (by exact hy)]
        refine Finset.prod_congr rfl fun k _ => ?_
        have : b k + σ k * y k ∈ s k := hy k trivial
        simp only [hg, Set.indicator_of_mem this, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem (by exact hy)]
        simp only [Set.mem_univ_pi, not_forall] at hy
        obtain ⟨k, hk⟩ := hy
        symm; refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have : b k + σ k * y k ∉ s k := hk
        simp only [hg, Set.indicator_of_notMem this, zero_mul]
    simp_rw [e1]
    have h := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := gaussPi p) Finset.univ
      (fun k y => g k (y k)) (hind.comp g hgm) fun k => (hgm k).comp (measurable_pi_apply k)
    rw [h]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [gauss_affine_one (hσ k) (hs k), ← (measurePreserving_eval (fun _ : Fin p => gaussianReal (0 : ℝ) 1) k).lintegral_comp (hgm k)]
  have h1 : gaussPi p E = ∫⁻ y in T ⁻¹' E, J y ∂gaussPi p := by
    conv_lhs => rw [← hkey]
    rw [Measure.map_apply hTm hE, withDensity_apply _ (hTm hE)]
  have h2 : ENNReal.ofReal (exp ℓ) * gaussPi p (T ⁻¹' E) ≤ gaussPi p E := by
    rw [h1, ← setLIntegral_const]
    refine setLIntegral_mono hJm fun y hy => ?_
    simp only [hJ]
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => mul_nonneg (hσ k).le (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ∏ k, σ k * exp ((y k ^ 2 - (b k + σ k * y k) ^ 2) / 2) =
        exp (∑ k, (log (σ k) + (y k ^ 2 - (b k + σ k * y k) ^ 2) / 2)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ => by rw [exp_add, exp_log (hσ k)]
    rw [this]; exact exp_le_exp.2 (hℓ y hy)
  have := ENNReal.toReal_mono (measure_ne_top _ _) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at this

/-- Chebyshev for a linear form of a standard Gaussian vector. -/
lemma lin_cheb (a : Fin p → ℝ) {w : ℝ} (hw : 0 < w) :
    (gaussPi p).real {y | w ≤ |∑ k, a k * y k|} ≤ (∑ k, a k ^ 2) / w ^ 2 := by
  have hint : Integrable (fun y : Fin p → ℝ => (∑ k, a k * y k) ^ 2) (gaussPi p) := by
    have hL : MemLp (fun y : Fin p → ℝ => ∑ k, a k * y k) 2 (gaussPi p) :=
      memLp_finsetSum _ fun k _ => (memLp_coord (v := 1) k).const_mul (a k)
    exact hL.integrable_sq
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi p)
    (ae_of_all _ fun y => sq_nonneg (∑ k, a k * y k)) hint (w ^ 2)
  have hcov := linform_cov (E := Fin p) 1 a a
  have hval : ∫ y, (∑ k, a k * y k) ^ 2 ∂(gaussPi p) = ∑ k, a k ^ 2 := by
    have h1 : (fun y : Fin p → ℝ => (∑ k, a k * y k) ^ 2) = fun y => (∑ k, a k * y k) * ∑ k, a k * y k :=
      funext fun y => pow_two _
    rw [h1]
    refine hcov.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Finset.sum_congr rfl fun k _ => (pow_two _).symm
  rw [hval] at hm
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) (by positivity)) hm
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← sq_abs (∑ k, a k * y k)]
  exact pow_le_pow_left₀ hw.le hy 2

/-- Chebyshev for the squared norm. -/
lemma norm_cheb {w : ℝ} (hw : 0 < w) :
    (gaussPi p).real {y | w ≤ |∑ k, y k ^ 2 - p|} ≤ V4 * p / w ^ 2 := by
  have h := cheb_wsum (fun _ : Fin p => 1) hw
  simpa using h

/-- `affine_lower` for a set of tilted vectors. -/
lemma affine_lower' (b σ : Fin p → ℝ) (hσ : ∀ k, 0 < σ k) {A E : Set (Fin p → ℝ)} (hA : MeasurableSet A)
    (hAE : ∀ y ∈ A, (fun k => b k + σ k * y k) ∈ E) {ℓ : ℝ}
    (hℓ : ∀ y ∈ A, ℓ ≤ ∑ k, (log (σ k) + (y k ^ 2 - (b k + σ k * y k) ^ 2) / 2)) :
    exp ℓ * (gaussPi p).real A ≤ (gaussPi p).real E := by
  set E' : Set (Fin p → ℝ) := {z | (fun k => (z k - b k) / σ k) ∈ A} with hE'
  have hinv : ∀ y : Fin p → ℝ, (fun k => (b k + σ k * y k - b k) / σ k) = y := fun y => by
    funext k; have := (hσ k).ne'; field_simp; ring
  have hE'm : MeasurableSet E' := (by fun_prop : Measurable fun (z : Fin p → ℝ) k => (z k - b k) / σ k) hA
  have h := affine_lower b σ hσ hE'm (ℓ := ℓ) (fun y hy => by
    simp only [hE', Set.mem_ofPred_eq] at hy; rw [hinv] at hy; exact hℓ y hy)
  have e : {y | (fun k => b k + σ k * y k) ∈ E'} = A := by
    ext y; simp only [hE', Set.mem_ofPred_eq]; rw [hinv]
  rw [e] at h
  refine h.trans (measureReal_mono fun z hz => ?_)
  have h2 := hAE _ hz
  have : (fun k => b k + σ k * ((z k - b k) / σ k)) = z := by
    funext k; have := (hσ k).ne'; field_simp; ring
  rwa [this] at h2

/-- Typical Gaussian vectors: small components along `e₁, e₂` and norm `≈ √p`. -/
def Good (e1 e2 : Fin p → ℝ) (η : ℝ) : Set (Fin p → ℝ) :=
  {y | |∑ k, e1 k * y k| < η * √p ∧ |∑ k, e2 k * y k| < η * √p ∧ |∑ k, y k ^ 2 - p| < η * p}

lemma measurableSet_Good (e1 e2 : Fin p → ℝ) (η : ℝ) : MeasurableSet (Good e1 e2 η) := by
  have m1 : MeasurableSet {y : Fin p → ℝ | |∑ k, e1 k * y k| < η * √p} :=
    measurableSet_lt (by fun_prop) measurable_const
  have m2 : MeasurableSet {y : Fin p → ℝ | |∑ k, e2 k * y k| < η * √p} :=
    measurableSet_lt (by fun_prop) measurable_const
  have m3 : MeasurableSet {y : Fin p → ℝ | |∑ k, y k ^ 2 - p| < η * p} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact m1.inter (m2.inter m3)

lemma Good_prob (hp : 0 < p) {e1 e2 : Fin p → ℝ} (h1 : ∑ k, e1 k ^ 2 ≤ 1) (h2 : ∑ k, e2 k ^ 2 ≤ 1) {η : ℝ}
    (hη : 0 < η) : 1 - (2 + V4) / (η ^ 2 * p) ≤ (gaussPi p).real (Good e1 e2 η) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have a1 := lin_cheb e1 (w := η * √p) (by positivity)
  have a2 := lin_cheb e2 (w := η * √p) (by positivity)
  have a3 := norm_cheb (p := p) (w := η * p) (by positivity)
  have hcompl : (Good e1 e2 η)ᶜ ⊆ {y | η * √p ≤ |∑ k, e1 k * y k|} ∪ ({y | η * √p ≤ |∑ k, e2 k * y k|} ∪
      {y | η * p ≤ |∑ k, y k ^ 2 - p|}) := by
    intro y hy
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    exact hy ⟨hcon.1, hcon.2.1, hcon.2.2⟩
  have h3 := (measureReal_mono (μ := gaussPi p) hcompl).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_compl_eq_one_sub (measurableSet_Good e1 e2 η)] at h3
  have e1' : (η * √(p : ℝ)) ^ 2 = η ^ 2 * p := by rw [mul_pow, Real.sq_sqrt hp0.le]
  rw [e1'] at a1 a2
  have b1 : (∑ k, e1 k ^ 2) / (η ^ 2 * p) ≤ 1 / (η ^ 2 * p) := div_le_div_of_nonneg_right h1 (by positivity)
  have b2 : (∑ k, e2 k ^ 2) / (η ^ 2 * p) ≤ 1 / (η ^ 2 * p) := div_le_div_of_nonneg_right h2 (by positivity)
  have b3 : V4 * p / (η * p) ^ 2 = V4 / (η ^ 2 * p) := by field_simp
  rw [b3] at a3
  have : (2 + V4) / (η ^ 2 * p) = 1 / (η ^ 2 * p) + (1 / (η ^ 2 * p) + V4 / (η ^ 2 * p)) := by ring
  linarith

/-- **Lower bound for a shifted and rescaled Gaussian vector.** -/
lemma tilt_good (hp : 0 < p) {e1 e2 : Fin p → ℝ} (h1 : ∑ k, e1 k ^ 2 ≤ 1) (h2 : ∑ k, e2 k ^ 2 ≤ 1)
    (h12 : ∑ k, e1 k * e2 k = 0) {β1 β2 s η : ℝ} (hs : 0 < s) (hη : 0 < η) {E : Set (Fin p → ℝ)}
    (hE : ∀ y ∈ Good e1 e2 η, (fun k => √p * (β1 * e1 k + β2 * e2 k) + s * y k) ∈ E) :
    exp (p * (log s + (1 - s ^ 2) / 2 - (β1 ^ 2 + β2 ^ 2) / 2 - η * (|1 - s ^ 2| / 2 + s * (|β1| + |β2|)))) *
      (1 - (2 + V4) / (η ^ 2 * p)) ≤ (gaussPi p).real E := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  refine le_trans (mul_le_mul_of_nonneg_left (Good_prob hp h1 h2 hη) (exp_pos _).le) ?_
  refine affine_lower' (fun k => √p * (β1 * e1 k + β2 * e2 k)) (fun _ => s) (fun _ => hs)
    (measurableSet_Good e1 e2 η) hE fun y hy => ?_
  obtain ⟨g1, g2, g3⟩ := hy
  set S1 := ∑ k, e1 k * y k
  set S2 := ∑ k, e2 k * y k
  set Y := ∑ k, y k ^ 2
  have hsum : ∑ k, (log s + (y k ^ 2 - (√p * (β1 * e1 k + β2 * e2 k) + s * y k) ^ 2) / 2) =
      p * log s + ((1 - s ^ 2) * Y - p * (β1 ^ 2 * ∑ k, e1 k ^ 2 + β2 ^ 2 * ∑ k, e2 k ^ 2 +
        2 * β1 * β2 * ∑ k, e1 k * e2 k) - 2 * s * √p * (β1 * S1 + β2 * S2)) / 2 := by
    have : ∀ k, log s + (y k ^ 2 - (√p * (β1 * e1 k + β2 * e2 k) + s * y k) ^ 2) / 2 =
        log s + ((1 - s ^ 2) * y k ^ 2 - p * (β1 ^ 2 * e1 k ^ 2 + β2 ^ 2 * e2 k ^ 2 +
        2 * β1 * β2 * (e1 k * e2 k)) - 2 * s * √p * (β1 * (e1 k * y k) + β2 * (e2 k * y k))) / 2 := fun k => by
      linear_combination (-(β1 * e1 k + β2 * e2 k) ^ 2 / 2) * hsp
    simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [S1, S2, Y]
  rw [hsum, h12]
  have k1 : (1 - s ^ 2) * p - |1 - s ^ 2| * (η * p) ≤ (1 - s ^ 2) * Y := by
    have := neg_abs_le ((1 - s ^ 2) * (Y - p))
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left g3.le (abs_nonneg (1 - s ^ 2))]
  have k2 : β1 ^ 2 * ∑ k, e1 k ^ 2 + β2 ^ 2 * ∑ k, e2 k ^ 2 ≤ β1 ^ 2 + β2 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg β1), mul_le_mul_of_nonneg_left h2 (sq_nonneg β2)]
  have k3 : √p * (β1 * S1 + β2 * S2) ≤ p * (η * (|β1| + |β2|)) := by
    have c1 : β1 * S1 ≤ |β1| * (η * √p) := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left g1.le (abs_nonneg _))
    have c2 : β2 * S2 ≤ |β2| * (η * √p) := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left g2.le (abs_nonneg _))
    calc √p * (β1 * S1 + β2 * S2) ≤ √p * (|β1| * (η * √p) + |β2| * (η * √p)) :=
          mul_le_mul_of_nonneg_left (add_le_add c1 c2) (Real.sqrt_nonneg _)
      _ = √(p : ℝ) ^ 2 * (η * (|β1| + |β2|)) := by ring
      _ = _ := by rw [hsp]
  have k4 := mul_le_mul_of_nonneg_left k2 hp0.le
  have k5 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 2 * s)
  nlinarith

end Affine

/-! ### The inner term -/

section Inner

/-- `E exp(−a z² + b z)` for a standard Gaussian. -/
lemma integral_exp_quad_lin {a b : ℝ} (ha : 0 < 1 + 2 * a) :
    Integrable (fun z => exp (-a * z ^ 2 + b * z)) (gaussianReal 0 1) ∧
    ∫ z, exp (-a * z ^ 2 + b * z) ∂gaussianReal 0 1 =
      exp (b ^ 2 / (2 * (1 + 2 * a)) - (1 / 2) * log (1 + 2 * a)) := by
  have hB : 0 < (1 + 2 * a) / 2 := by positivity
  set c := b / (1 + 2 * a) with hc
  have hpt : ∀ z, gaussianPDFReal 0 1 z • exp (-a * z ^ 2 + b * z) =
      ((√(2 * π))⁻¹ * exp (b ^ 2 / (2 * (1 + 2 * a)))) * exp (-((1 + 2 * a) / 2) * (z - c) ^ 2) := by
    intro z
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    rw [hc]; field_simp; ring
  have hval : ∫ z, exp (-a * z ^ 2 + b * z) ∂gaussianReal 0 1 =
      exp (b ^ 2 / (2 * (1 + 2 * a)) - (1 / 2) * log (1 + 2 * a)) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => exp (-((1 + 2 * a) / 2) * z ^ 2)) c,
      integral_gaussian]
    have h2 : π / ((1 + 2 * a) / 2) = (2 * π) * (1 + 2 * a)⁻¹ := by field_simp
    rw [h2, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_inv, exp_sub]
    have h3 : exp (1 / 2 * log (1 + 2 * a)) = √(1 + 2 * a) := by
      rw [Real.sqrt_eq_rpow, rpow_def_of_pos ha, mul_comm]
    rw [h3]
    have : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  refine ⟨Integrable.of_integral_ne_zero ?_, hval⟩
  rw [hval]; exact (exp_pos _).ne'

variable {n : ℕ}

/-- `|h|²` at a leaf, `h = √B₀ h⁽⁰⁾ + √(1−B₀) z`. -/
def hsq (B0 : ℝ) (h0 z : Fin n → ℝ) : ℝ := ∑ k, (√B0 * h0 k + √(1 - B0) * z k) ^ 2

lemma hsq_nonneg (B0 : ℝ) (h0 z : Fin n → ℝ) : 0 ≤ hsq B0 h0 z := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma measurable_hsq (B0 : ℝ) (h0 : Fin n → ℝ) : Measurable (hsq B0 h0) := by unfold hsq; fun_prop

/-- `E₁ e^{−κ√n|h|}`. -/
def Zin (κ B0 : ℝ) (h0 : Fin n → ℝ) : ℝ := ∫ z, exp (-κ * (√n * √(hsq B0 h0 z))) ∂gaussPi n

/-- Chernoff: `P(|h|² ≤ nρ) ≤ e^{−n ihf_t(ρ)}` when `|h⁽⁰⁾|² = n`. -/
lemma hsq_chernoff {B0 ρ t : ℝ} (hB0 : 0 ≤ B0) (hB1 : B0 < 1) (ht : 0 ≤ t) {h0 : Fin n → ℝ}
    (hh : ∑ k, h0 k ^ 2 = n) :
    (gaussPi n).real {z | hsq B0 h0 z ≤ n * ρ} ≤ exp (-(n * ihf B0 ρ t)) := by
  have hs : √(1 - B0) ^ 2 = 1 - B0 := Real.sq_sqrt (by linarith)
  have hsB : √B0 ^ 2 = B0 := Real.sq_sqrt hB0
  have ha : 0 < 1 + 2 * (t * (1 - B0)) := by
    have : 0 ≤ t * (1 - B0) := mul_nonneg ht (by linarith)
    linarith
  set f : Fin n → ℝ → ℝ := fun k x => exp (-t * (√B0 * h0 k) ^ 2) *
    exp (-(t * (1 - B0)) * x ^ 2 + (-2 * t * (√B0 * h0 k) * √(1 - B0)) * x) with hf
  have hprod : ∀ z : Fin n → ℝ, exp (-t * hsq B0 h0 z) = ∏ k, f k (z k) := fun z => by
    simp only [hf, hsq]
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← exp_add]; congr 1
    linear_combination (-t * z k ^ 2) * hs
  have hfi : ∀ k, Integrable (f k) (gaussianReal 0 1) := fun k => (integral_exp_quad_lin ha).1.const_mul _
  have hint : Integrable (fun z => exp (-t * hsq B0 h0 z)) (gaussPi n) := by
    simp_rw [hprod]; exact Integrable.fintype_prod hfi
  have hval : ∫ z, exp (-t * hsq B0 h0 z) ∂gaussPi n =
      exp (-(n * (t * B0 / (1 + 2 * t * (1 - B0)) + (1 / 2) * log (1 + 2 * t * (1 - B0))))) := by
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod (f := f)]
    have h1 : ∀ k, ∫ x, f k x ∂gaussianReal 0 1 =
        exp (-(t * B0 / (1 + 2 * t * (1 - B0))) * h0 k ^ 2 - (1 / 2) * log (1 + 2 * t * (1 - B0))) := fun k => by
      simp only [hf]
      rw [integral_const_mul, (integral_exp_quad_lin ha).2, ← exp_add]
      congr 1
      have e : 1 + 2 * (t * (1 - B0)) = 1 + 2 * t * (1 - B0) := by ring
      rw [e] at ha ⊢
      have : (-2 * t * (√B0 * h0 k) * √(1 - B0)) ^ 2 = 4 * t ^ 2 * (B0 * (1 - B0)) * h0 k ^ 2 := by
        linear_combination (4 * t ^ 2 * h0 k ^ 2) * (√B0 ^ 2 * hs + (1 - B0) * hsB)
      rw [this, mul_pow, hsB]
      field_simp; ring
    simp_rw [h1]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hh]
    congr 1; simp; ring
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := gaussPi n)
    (ae_of_all _ fun z => (exp_pos (-t * hsq B0 h0 z)).le) hint (exp (-t * (n * ρ)))
  rw [hval] at hm
  have hsub : {z | hsq B0 h0 z ≤ n * ρ} ⊆ {z | exp (-t * (n * ρ)) ≤ exp (-t * hsq B0 h0 z)} := fun z hz =>
    exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (show hsq B0 h0 z ≤ n * ρ from hz) ht])
  have h2 := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := gaussPi n) hsub) (exp_pos _).le).trans hm
  rw [mul_comm, ← le_div_iff₀ (exp_pos _), ← exp_sub] at h2
  refine h2.trans (exp_le_exp.2 (le_of_eq ?_))
  rw [ihf]; ring

lemma Zin_integrable {κ B0 : ℝ} (hκ : 0 < κ) (h0 : Fin n → ℝ) :
    Integrable (fun z => exp (-κ * (√n * √(hsq B0 h0 z)))) (gaussPi n) := by
  have hm : Measurable fun z => exp (-κ * (√n * √(hsq B0 h0 z))) := by
    have := measurable_hsq B0 h0; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  have : 0 ≤ κ * (√n * √(hsq B0 h0 z)) := by positivity
  linarith

lemma Jin_le_one {B κ : ℝ} (hB0 : 0 ≤ B) (hB : B < 1) (hκ : 0 < κ) : Jin B κ ≤ 1 := by
  have h := Jin_le (c := √B) (w := 1 - B) hB hκ (by linarith)
  rw [Real.sq_sqrt hB0, Rin, div_self (by linarith : (1 - B) ≠ 0)] at h
  simpa using h

/-- Upper bound for `E₁ e^{−κ√n|h|}`: a grid for `|h|²/n` and the Chernoff bound. -/
lemma inner_upper {κ B0 ε : ℝ} (hB0 : 0 ≤ B0) (hB1 : B0 < 1) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h0 : Fin n → ℝ, ∑ k, h0 k ^ 2 = n →
      Zin κ B0 h0 ≤ exp (-(n * (κ * Jin B0 κ - ε))) := by
  -- the grid
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℕ, 0 < K ∧ κ * √(1 / (K : ℝ)) ≤ ε / 4 := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((4 * κ / ε) ^ 2)
    have hKpos : (0 : ℝ) < K := lt_of_le_of_lt (sq_nonneg _) hK
    refine ⟨K, Nat.cast_pos.1 hKpos, ?_⟩
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, div_le_iff₀ (Real.sqrt_pos.2 hKpos)]
    have h1 : 4 * κ / ε ≤ √K := Real.le_sqrt_of_sq_le hK.le
    rw [div_le_iff₀ hε] at h1
    linarith
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  -- a dual point for every cell
  have hdual : ∀ k : Fin K, ∃ t : ℝ, 0 ≤ t ∧ κ * Jin B0 κ - ε / 2 ≤
      κ * √((k : ℝ) / K) + ihf B0 (((k : ℝ) + 1) / K) t := by
    intro k
    have hρ0 : 0 < ((k : ℝ) + 1) / K := by positivity
    have hρ1 : ((k : ℝ) + 1) / K ≤ 1 := by
      rw [div_le_one hKr]; exact_mod_cast k.2
    obtain ⟨c, w, hw, hcw, hR⟩ := dual_point hB0 hB1 hρ0 hρ1
    obtain ⟨_, ⟨t, ht, rfl⟩, htlt⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨0, Set.self_mem_Ici⟩)
      (show Ih (((k : ℝ) + 1) / K) B0 - ε / 4 < sSup (ihf B0 (((k : ℝ) + 1) / K) '' Set.Ici 0) by
        rw [← Ih_eq]; linarith)
    refine ⟨t, ht, ?_⟩
    have h1 := Jin_le (c := c) hB1 hκ hw
    rw [hcw] at h1
    have h2 : κ * Jin B0 κ ≤ κ * √(((k : ℝ) + 1) / K) + Rin B0 c w := by
      have := mul_le_mul_of_nonneg_left h1 hκ.le
      rwa [mul_add, mul_div_cancel₀ _ hκ.ne'] at this
    have h3 : √(((k : ℝ) + 1) / K) ≤ √((k : ℝ) / K) + √(1 / (K : ℝ)) := by
      have h5 : 0 ≤ (k : ℝ) / K := by positivity
      have h6 : 0 ≤ 1 / (K : ℝ) := by positivity
      rw [add_div, Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt h5, Real.sq_sqrt h6, mul_nonneg (Real.sqrt_nonneg ((k : ℝ) / K)) (Real.sqrt_nonneg (1 / (K : ℝ)))]
    have h4 := mul_le_mul_of_nonneg_left h3 hκ.le
    linarith
  choose t ht0 ht using hdual
  have hlim : ∀ᶠ n : ℕ in atTop, ((K : ℝ) + 1) ≤ exp (n * (ε / 2)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (ε / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    exact (Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop _
  filter_upwards [hlim, eventually_gt_atTop 0] with n hn hn0 h0 hh
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hmset : ∀ ρ : ℝ, MeasurableSet {z | hsq B0 h0 z ≤ n * ρ} := fun ρ =>
    measurableSet_le (measurable_hsq B0 h0) measurable_const
  -- pointwise
  have hpt : ∀ z, exp (-κ * (√n * √(hsq B0 h0 z))) ≤
      (∑ k : Fin K, {z | hsq B0 h0 z ≤ n * (((k : ℝ) + 1) / K)}.indicator
        (fun _ => exp (-(n * (κ * √((k : ℝ) / K))))) z) + exp (-(n * κ)) := by
    intro z
    set r := hsq B0 h0 z / n with hr
    have hr0 : 0 ≤ r := div_nonneg (hsq_nonneg _ _ _) hnr.le
    have hrn : hsq B0 h0 z = n * r := by rw [hr]; field_simp
    have hsqn : √(n : ℝ) * √(hsq B0 h0 z) = n * √r := by
      rw [hrn, Real.sqrt_mul hnr.le, ← mul_assoc, Real.mul_self_sqrt hnr.le]
    rw [hsqn]
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ {z | hsq B0 h0 z ≤ n * (((k : ℝ) + 1) / K)}.indicator
        (fun _ => exp (-(n * (κ * √((k : ℝ) / K))))) z := fun k _ =>
      Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
    by_cases hr1 : r < 1
    · have hfl : ⌊r * K⌋₊ < K := (Nat.floor_lt (by positivity)).2 (by nlinarith)
      set k : Fin K := ⟨⌊r * K⌋₊, hfl⟩
      have hk1 : ((k : ℕ) : ℝ) / K ≤ r := by
        rw [div_le_iff₀ hKr]; exact Nat.floor_le (by positivity)
      have hk2 : r ≤ (((k : ℕ) : ℝ) + 1) / K := by
        rw [le_div_iff₀ hKr]; exact (Nat.lt_floor_add_one _).le
      have h1 := Finset.single_le_sum hnn (Finset.mem_univ k)
      rw [Set.indicator_of_mem (by
        simp only [Set.mem_ofPred_eq, hrn]; exact mul_le_mul_of_nonneg_left hk2 hnr.le)] at h1
      have h2 : exp (-κ * (n * √r)) ≤ exp (-(n * (κ * √((k : ℕ) / K : ℝ)))) := by
        refine exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk1) (by positivity : 0 ≤ n * κ)
        nlinarith
      linarith [exp_pos (-(n * κ))]
    · push Not at hr1
      have h2 : exp (-κ * (n * √r)) ≤ exp (-(n * κ)) := by
        refine exp_le_exp.2 ?_
        have : 1 ≤ √r := Real.one_le_sqrt.2 hr1
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ n * κ)]
      linarith [Finset.sum_nonneg hnn]
  have hint1 : ∀ k : Fin K, Integrable ({z | hsq B0 h0 z ≤ n * (((k : ℝ) + 1) / K)}.indicator
        (fun _ => exp (-(n * (κ * √((k : ℝ) / K)))))) (gaussPi n) := fun k =>
    (integrable_const _).indicator (hmset _)
  have h1 : Zin κ B0 h0 ≤ (∑ k : Fin K, (gaussPi n).real {z | hsq B0 h0 z ≤ n * (((k : ℝ) + 1) / K)} *
      exp (-(n * (κ * √((k : ℝ) / K))))) + exp (-(n * κ)) := by
    refine (integral_mono (Zin_integrable hκ h0) ((integrable_finsetSum _ fun k _ => hint1 k).add
      (integrable_const _)) hpt).trans (le_of_eq ?_)
    rw [integral_add' (integrable_finsetSum _ fun k _ => hint1 k) (integrable_const _),
      integral_finsetSum _ fun k _ => hint1 k]
    simp_rw [integral_indicator_const _ (hmset _)]
    simp
  set X := exp (-(n * (κ * Jin B0 κ - ε / 2))) with hX
  have h2 : ∀ k : Fin K, (gaussPi n).real {z | hsq B0 h0 z ≤ n * (((k : ℝ) + 1) / K)} *
      exp (-(n * (κ * √((k : ℝ) / K)))) ≤ X := fun k => by
    refine (mul_le_mul_of_nonneg_right (hsq_chernoff hB0 hB1 (ht0 k) hh) (exp_pos _).le).trans ?_
    rw [← exp_add, hX]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (ht k) hnr.le
    linarith
  have h3 : exp (-(n * κ)) ≤ X := by
    refine exp_le_exp.2 ?_
    have := Jin_le_one hB0 hB1 hκ
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ n * κ), mul_pos hnr hε]
  have h4 : Zin κ B0 h0 ≤ (K + 1) * X := by
    refine h1.trans ?_
    have := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) => h2 k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  refine h4.trans ((mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans (le_of_eq ?_))
  rw [← exp_add]; congr 1; ring

/-- A strict inequality at `0` for a continuous function persists at some `η > 0`. -/
lemma exists_pos_lt {F : ℝ → ℝ} (hF : Continuous F) {b : ℝ} (h : F 0 < b) : ∃ η > 0, F η < b := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), F η < b := (hF.tendsto 0).eventually_lt_const h
  obtain ⟨η, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨η, h3, h2⟩

/-- Lower bound for `E₁ e^{−κ√n|h|}`: shift and rescale the leaf field. -/
lemma inner_lower {κ B0 ε c w : ℝ} (hB0 : 0 ≤ B0) (hB1 : B0 < 1) (hκ : 0 < κ) (hε : 0 < ε) (hw : 0 < w) :
    ∀ᶠ n : ℕ in atTop, ∀ h0 : Fin n → ℝ, ∑ k, h0 k ^ 2 = n →
      exp (-(n * (κ * √(c ^ 2 + w) + Rin B0 c w + ε))) ≤ Zin κ B0 h0 := by
  have hv : 0 < 1 - B0 := by linarith
  set s0 := √(1 - B0) with hs0
  have hs0p : 0 < s0 := Real.sqrt_pos.2 hv
  have hs2 : s0 ^ 2 = 1 - B0 := Real.sq_sqrt hv.le
  set a := (c - √B0) / s0 with ha
  set s := √w / s0 with hs
  have hsp : 0 < s := div_pos (Real.sqrt_pos.2 hw) hs0p
  have hsw : s0 * s = √w := by rw [hs]; field_simp
  have hac : √B0 + s0 * a = c := by rw [ha]; field_simp; ring
  have hww : √w ^ 2 = w := Real.sq_sqrt hw.le
  -- the size of the window
  have hV4 : 0 ≤ V4 := variance_nonneg _ _
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, κ * √(c ^ 2 + w + η * (2 * |c| * √w + w)) + η * (|1 - s ^ 2| / 2 + s * (|a| + |0|)) <
      κ * √(c ^ 2 + w) + ε / 2 := by
    have hcont : Continuous fun η : ℝ => κ * √(c ^ 2 + w + η * (2 * |c| * √w + w)) +
        η * (|1 - s ^ 2| / 2 + s * (|a| + |0|)) := by fun_prop
    exact exists_pos_lt hcont (by simp only [zero_mul, add_zero]; linarith)
  have hlim1 : ∀ᶠ n : ℕ in atTop, (2 + V4) / (η ^ 2 * n) ≤ 1 / 2 := by
    have : Tendsto (fun n : ℕ => (2 + V4) / (η ^ 2 * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hlim2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ exp (n * (ε / 2)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (ε / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    exact (Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop _
  filter_upwards [hlim1, hlim2, eventually_gt_atTop 0] with n hn1 hn2 hn0 h0 hh
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnr.le
  set e1 : Fin n → ℝ := fun k => h0 k / √n with he1
  have he1n : ∑ k, e1 k ^ 2 = 1 := by
    simp only [he1, div_pow, hsn2]; rw [← Finset.sum_div, hh, div_self hnr.ne']
  set E : Set (Fin n → ℝ) := {z | hsq B0 h0 z ≤ n * (c ^ 2 + w + η * (2 * |c| * √w + w))} with hE
  have hEm : MeasurableSet E := measurableSet_le (measurable_hsq B0 h0) measurable_const
  have hP := tilt_good hn0 (e1 := e1) (e2 := fun _ => 0) he1n.le (by simp) (by simp) (β1 := a) (β2 := 0) hsp hη0
    (E := E) (fun y hy => by
      obtain ⟨g1, _, g3⟩ := hy
      simp only [hE, Set.mem_ofPred_eq, hsq]
      have e : ∀ k, √B0 * h0 k + √(1 - B0) * (√n * (a * e1 k + 0 * 0) + s * y k) = √n * c * e1 k + √w * y k := by
        intro k
        have : h0 k = √n * e1 k := by simp only [he1]; field_simp
        rw [this, ← hs0]
        linear_combination (√n * e1 k) * hac + y k * hsw
      simp_rw [e]
      have e2 : ∑ k, (√n * c * e1 k + √w * y k) ^ 2 =
          n * c ^ 2 * ∑ k, e1 k ^ 2 + 2 * c * √w * (√n * ∑ k, e1 k * y k) + w * ∑ k, y k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination (c ^ 2 * e1 k ^ 2) * hsn2 + y k ^ 2 * hww
      rw [e2, he1n]
      have h1 : c * (√n * ∑ k, e1 k * y k) ≤ |c| * (n * η) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul, abs_of_pos hsn]
        calc √(n : ℝ) * |∑ k, e1 k * y k| ≤ √n * (η * √n) := mul_le_mul_of_nonneg_left g1.le hsn.le
          _ = √(n : ℝ) ^ 2 * η := by ring
          _ = n * η := by rw [hsn2]
      have h2 := (abs_lt.1 g3).2
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg w)
      nlinarith)
  -- the integral on the window
  have h1 : exp (-(n * (κ * √(c ^ 2 + w + η * (2 * |c| * √w + w))))) * (gaussPi n).real E ≤ Zin κ B0 h0 := by
    have h2 : ∫ z, E.indicator (fun _ => exp (-(n * (κ * √(c ^ 2 + w + η * (2 * |c| * √w + w)))))) z ∂gaussPi n ≤
        Zin κ B0 h0 := by
      refine integral_mono ((integrable_const _).indicator hEm) (Zin_integrable hκ h0) fun z => ?_
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        refine exp_le_exp.2 ?_
        have h3 : √(hsq B0 h0 z) ≤ √n * √(c ^ 2 + w + η * (2 * |c| * √w + w)) := by
          rw [← Real.sqrt_mul hnr.le]; exact Real.sqrt_le_sqrt hz
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ κ * √n)
        have h5 : κ * √n * (√n * √(c ^ 2 + w + η * (2 * |c| * √w + w))) =
            n * (κ * √(c ^ 2 + w + η * (2 * |c| * √w + w))) := by
          linear_combination (κ * √(c ^ 2 + w + η * (2 * |c| * √w + w))) * hsn2
        linarith
      · rw [Set.indicator_of_notMem hz]; exact (exp_pos _).le
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm] at h2
    exact h2
  refine le_trans ?_ h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP (exp_pos _).le)
  have hhalf : exp (-(n * (ε / 2))) ≤ 1 - (2 + V4) / (η ^ 2 * n) := by
    have : exp (-(n * (ε / 2))) ≤ 1 / 2 := by
      rw [exp_neg, one_div]; exact inv_anti₀ two_pos hn2
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have hrate : log s + (1 - s ^ 2) / 2 - (a ^ 2 + 0 ^ 2) / 2 = -Rin B0 c w := by
    have h1 : log s = (1 / 2) * log (w / (1 - B0)) := by
      have : s = √(w / (1 - B0)) := by rw [hs, hs0, Real.sqrt_div hw.le]
      rw [this, Real.log_sqrt (by positivity)]; ring
    have h2 : s ^ 2 = w / (1 - B0) := by rw [hs, div_pow, hww, hs2]
    have h3 : a ^ 2 = (c - √B0) ^ 2 / (1 - B0) := by rw [ha, div_pow, hs2]
    rw [h1, h2, h3, Rin]; field_simp; ring
  rw [hrate]
  have := mul_lt_mul_of_pos_left hη hnr
  nlinarith

end Inner

/-! ### Caps -/

section Caps

variable {p : ℕ}

/-- `d · R` for a direction `d` and a codeword `R`. -/
def ip (d : Fin p → ℝ) (R : Mat p 1) : ℝ := ∑ k, d k * R k 0

lemma measurable_ip (d : Fin p → ℝ) : Measurable (ip d) :=
  Finset.measurable_sum _ fun k _ => (measurable_mat_entry k 0).const_mul _

/-- The first basis vector. -/
def e0 (hp : 0 < p) : Fin p → ℝ := Pi.single ⟨0, hp⟩ 1

lemma ip_e0 (hp : 0 < p) (R : Mat p 1) : ip (e0 hp) R = R ⟨0, hp⟩ 0 := by
  simp [ip, e0, Pi.single_apply]

lemma sum_e0_sq (hp : 0 < p) : ∑ k, e0 hp k ^ 2 = 1 := by
  simp [e0, Pi.single_apply]

/-- All directions are equivalent for a uniform codeword. -/
lemma cap_dir (hp : 0 < p) {d : Fin p → ℝ} (hd : ∑ k, d k ^ 2 = 1) (y : ℝ) :
    (shellUnif p).real {R | √p * y ≤ ip d R} = (shellUnif p).real {R | R ⟨0, hp⟩ 0 / √(p : ℝ) ≤ -y} := by
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hp)
  set U : Mat p 1 := Matrix.of fun k _ => -e0 hp k
  set U' : Mat p 1 := Matrix.of fun k _ => d k
  have hU : Uᵀ * U = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have := sum_e0_sq hp
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [← this]; exact Finset.sum_congr rfl fun k _ => by ring
  have hU' : U'ᵀ * U' = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [U', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [← hd]; exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨O, hO, hOU⟩ := exists_orth_map_orthonormal_cols hp U U' hU hU'
  have hOO : Oᵀ * O = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hO
    simpa using this
  have hmO : Measurable fun R : Mat p 1 => O * R := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_mat_entry k b)
  have hms : MeasurableSet {R : Mat p 1 | √p * y ≤ ip d R} := measurableSet_le measurable_const (measurable_ip d)
  conv_lhs => rw [← shellUnif_map_orth hOO]
  rw [measureReal_def, measureReal_def, Measure.map_apply hmO hms]
  congr 2
  ext R
  have hkey : ip d (O * R) = -R ⟨0, hp⟩ 0 := by
    have h1 : ip d (O * R) = (U'ᵀ * (O * R)) 0 0 := by
      simp [ip, U', Matrix.mul_apply]
    rw [h1, ← hOU, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hOO, Matrix.one_mul]
    simp [Matrix.mul_apply, U, e0, Pi.single_apply]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hkey]
  rw [div_le_iff₀ hsp]
  constructor <;> intro h <;> linarith

/-- `C(y) = −½ log(1 − y²)`. -/
def Cf (y : ℝ) : ℝ := -(1 / 2) * log (1 - y ^ 2)

lemma pow_sqrt_eq {y : ℝ} (hy : y ^ 2 < 1) (hp : 2 ≤ p) :
    √(1 - y ^ 2) ^ (p - 2) = exp (-((p : ℝ) - 2) * Cf y) := by
  have h1 : 0 < 1 - y ^ 2 := by linarith
  have h2 : √(1 - y ^ 2) = exp (-Cf y) := by
    rw [Real.sqrt_eq_rpow, rpow_def_of_pos h1, Cf]; congr 1; ring
  rw [h2, ← Real.exp_nat_mul, Nat.cast_sub hp]; congr 1; push_cast; ring

/-- A quantity `e^{C} √p` is `≤ e^{pη}` for large `p`. -/
lemma sqrt_absorb (C : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ p : ℕ in atTop, C * √(p : ℝ) ≤ exp (p * η) := by
  have h1 : Tendsto (fun p : ℕ => (p : ℝ) * η) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|C| / η ^ 2 * 2 + 1),
    eventually_ge_atTop 1] with p hp hp1
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have h2 : √(p : ℝ) ≤ p := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h3 : (p * η) ^ 2 / 2 ≤ exp (p * η) := by
    have := Real.quadratic_le_exp_of_nonneg (x := p * η) (by positivity)
    nlinarith [mul_pos (lt_of_lt_of_le one_pos hp0) hη]
  have h4 : |C| ≤ p * η ^ 2 / 2 := by
    have : |C| / η ^ 2 * 2 ≤ p := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  calc C * √(p : ℝ) ≤ |C| * p := mul_le_mul (le_abs_self C) h2 (Real.sqrt_nonneg _) (abs_nonneg _)
    _ ≤ p * η ^ 2 / 2 * p := mul_le_mul_of_nonneg_right h4 (by linarith)
    _ = (p * η) ^ 2 / 2 := by ring
    _ ≤ _ := h3

/-- Upper cap bound at exponential scale, uniformly in the direction. -/
lemma cap_up {y η : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ d : Fin p → ℝ, ∑ k, d k ^ 2 = 1 →
      (shellUnif p).real {R | √p * y ≤ ip d R} ≤ exp (-(p * (Cf y - η))) := by
  filter_upwards [sqrt_absorb (π * exp (2 * Cf y)) hη, eventually_ge_atTop 2] with p hp hp2 d hd
  have hp0 : 0 < p := by omega
  rw [cap_dir hp0 hd]
  refine (cap_le' hp2 hy0 hy1.le).trans ?_
  rw [pow_sqrt_eq (by nlinarith) hp2]
  calc π * exp (-((p : ℝ) - 2) * Cf y) * √(p : ℝ) = exp (-(p * Cf y)) * (π * exp (2 * Cf y) * √(p : ℝ)) := by
        rw [show -((p : ℝ) - 2) * Cf y = -(p * Cf y) + 2 * Cf y by ring, exp_add]; ring
    _ ≤ exp (-(p * Cf y)) * exp (p * η) := mul_le_mul_of_nonneg_left hp (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- No mass outside the sphere. -/
lemma cap_zero (hp : 3 ≤ p) {d : Fin p → ℝ} (hd : ∑ k, d k ^ 2 = 1) {y : ℝ} (hy : 1 ≤ y) :
    (shellUnif p).real {R | √p * y ≤ ip d R} = 0 := by
  have := isProbabilityMeasure_shellUnif p
  have hp0 : 0 < p := by omega
  refine le_antisymm ?_ measureReal_nonneg
  have hsub : {R : Mat p 1 | √p * y ≤ ip d R} ⊆ {R | √p * 1 ≤ ip d R} := fun R hR =>
    (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _)).trans hR
  refine (measureReal_mono hsub).trans ?_
  rw [cap_dir hp0 hd]
  refine (cap_le' (by omega) zero_le_one le_rfl).trans ?_
  rw [one_pow, sub_self, Real.sqrt_zero, zero_pow (by omega)]; simp

lemma cap_half {η : ℝ} {ℓ y y' : ℝ} (hℓ : 0 < ℓ) (hy0 : 0 ≤ y) (hy1 : y' < 1) (hyy : y < y')
    (h : Cf y' < Cf y + η) :
    ∀ᶠ p : ℕ in atTop, exp (-(p * (Cf y + η))) ≤ ℓ * exp (-((p : ℝ) - 2) * Cf y') := by
  have h1 : Tendsto (fun p : ℕ => (p : ℝ) * (Cf y + η - Cf y')) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  filter_upwards [(Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop (ℓ⁻¹ * exp (-(2 * Cf y')))] with p hp
  simp only [Function.comp] at hp
  have h2 : exp (-((p : ℝ) - 2) * Cf y') = exp (-(p * (Cf y + η))) * (exp (p * (Cf y + η - Cf y')) * exp (2 * Cf y')) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [h2]
  have h3 : ℓ⁻¹ ≤ exp (p * (Cf y + η - Cf y')) * exp (2 * Cf y') := by
    have := mul_le_mul_of_nonneg_right hp (exp_pos (2 * Cf y')).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  have h4 : 1 ≤ ℓ * (exp (p * (Cf y + η - Cf y')) * exp (2 * Cf y')) := by
    have := mul_le_mul_of_nonneg_left h3 hℓ.le
    rwa [mul_inv_cancel₀ hℓ.ne'] at this
  nlinarith [exp_pos (-(p * (Cf y + η)))]

lemma Cf_strict {y y' : ℝ} (hy0 : 0 ≤ y) (hyy : y < y') (hy1 : y' < 1) : Cf y < Cf y' := by
  have h1 : 0 < 1 - y' ^ 2 := by nlinarith
  have := Real.log_lt_log h1 (show 1 - y' ^ 2 < 1 - y ^ 2 by nlinarith)
  simp only [Cf]; linarith

lemma Cf_nonneg {y : ℝ} (hy1 : y ^ 2 < 1) : 0 ≤ Cf y := by
  have := Real.log_nonpos (by linarith : 0 ≤ 1 - y ^ 2) (by nlinarith [sq_nonneg y])
  simp only [Cf]; linarith

lemma Cf_contAt {y : ℝ} (hy1 : y ^ 2 < 1) : ContinuousAt Cf y := by
  unfold Cf
  exact continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by linarith))

/-- Lower bound for the probability of a window `v ≤ R·d/√p ≤ v'`. -/
lemma cap_window {v v' η : ℝ} (hv0 : 0 ≤ v) (hvv : v < v') (hv1 : v' < 1) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ d : Fin p → ℝ, ∑ k, d k ^ 2 = 1 →
      exp (-(p * (Cf v + η))) ≤ (shellUnif p).real {R | √p * v ≤ ip d R ∧ ip d R ≤ √p * v'} := by
  -- an intermediate point
  have hv2 : v ^ 2 < 1 := by nlinarith
  have hc := (Cf_contAt hv2).eventually_lt_const (show Cf v < min (Cf v + η / 2) (Cf v') from
    lt_min (by linarith) (Cf_strict hv0 hvv hv1))
  obtain ⟨u, hu1, hu2⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT hvv : Set.Ioo v v' ∈ 𝓝[>] v)).exists
  have hu3 : Cf u < Cf v + η / 2 := hu1.trans_le (min_le_left _ _)
  have hu4 : Cf u < Cf v' := hu1.trans_le (min_le_right _ _)
  have hu5 : u < 1 := hu2.2.trans hv1
  set ℓ := (arccos (-u) - arccos (-v)) / π with hℓ
  have hℓ0 : 0 < ℓ := div_pos (sub_pos.2 (Real.arccos_lt_arccos (by linarith) (by linarith [hu2.1]) (by linarith))) pi_pos
  have hgap : 0 < (Cf v' - Cf u) / 2 := by linarith
  have hE1 : ∀ᶠ p : ℕ in atTop, exp (-(p * (Cf v + η))) ≤ (ℓ / 2) * exp (-((p : ℝ) - 2) * Cf u) := by
    have := cap_half (ℓ := ℓ / 2) (y := v) (y' := u) (η := η) (half_pos hℓ0) hv0 hu5 hu2.1 (by linarith)
    exact this
  have hE2 : ∀ᶠ p : ℕ in atTop, exp (-(p * (Cf v' - (Cf v' - Cf u) / 2))) ≤ (ℓ / 2) * exp (-((p : ℝ) - 2) * Cf u) := by
    have h1 : Tendsto (fun p : ℕ => (p : ℝ) * ((Cf v' - Cf u) / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hgap
    filter_upwards [(Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop ((ℓ / 2)⁻¹ * exp (-(2 * Cf u)))] with p hp
    simp only [Function.comp] at hp
    have h2 : exp (-((p : ℝ) - 2) * Cf u) = exp (-(p * (Cf v' - (Cf v' - Cf u) / 2))) *
        (exp (p * ((Cf v' - Cf u) / 2)) * exp (2 * Cf u)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [h2]
    have h3 : (ℓ / 2)⁻¹ ≤ exp (p * ((Cf v' - Cf u) / 2)) * exp (2 * Cf u) := by
      have := mul_le_mul_of_nonneg_right hp (exp_pos (2 * Cf u)).le
      rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
    have h4 : 1 ≤ ℓ / 2 * (exp (p * ((Cf v' - Cf u) / 2)) * exp (2 * Cf u)) := by
      have := mul_le_mul_of_nonneg_left h3 (half_pos hℓ0).le
      rwa [mul_inv_cancel₀ (half_pos hℓ0).ne'] at this
    nlinarith [exp_pos (-(p * (Cf v' - (Cf v' - Cf u) / 2)))]
  filter_upwards [hE1, hE2, cap_up (hv0.trans hvv.le) hv1 hgap, eventually_ge_atTop 2] with p h1 h2 h3 hp2 d hd
  have := isProbabilityMeasure_shellUnif p
  have hp0 : 0 < p := by omega
  have h4 := cap_ge' hp2 hv0 hu2.1 hu5
  rw [← cap_dir hp0 hd, pow_sqrt_eq (by nlinarith [hu2.1]) hp2] at h4
  have h5 : {R : Mat p 1 | √p * v ≤ ip d R} ⊆ {R | √p * v ≤ ip d R ∧ ip d R ≤ √p * v'} ∪ {R | √p * v' ≤ ip d R} := by
    intro R hR
    rcases le_total (ip d R) (√p * v') with h | h
    · exact Or.inl ⟨hR, h⟩
    · exact Or.inr h
  have h6 := (measureReal_mono (μ := shellUnif p) h5).trans (measureReal_union_le _ _)
  have h7 := h3 d hd
  have h8 : (arccos (-u) - arccos (-v)) * exp (-((p : ℝ) - 2) * Cf u) / π = ℓ * exp (-((p : ℝ) - 2) * Cf u) := by
    rw [hℓ]; ring
  rw [h8] at h4
  linarith

/-- The exponent for two orthogonal directions: `C(√(v²+w²)) = C₂(v,w)`. -/
lemma Cf_sqrt (v w : ℝ) : Cf √(v ^ 2 + w ^ 2) = C2 v w := by
  rw [Cf, C2, Real.sq_sqrt (by positivity)]; congr 2; ring

/-- Two orthogonal directions are one direction. -/
lemma cap2_sub {d e : Fin p → ℝ} (hd : ∑ k, d k ^ 2 = 1) (he : ∑ k, e k ^ 2 = 1) (hde : ∑ k, d k * e k = 0)
    {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hvw : 0 < v ^ 2 + w ^ 2) :
    ∃ f : Fin p → ℝ, ∑ k, f k ^ 2 = 1 ∧
      {R : Mat p 1 | √p * v ≤ ip d R ∧ √p * w ≤ ip e R} ⊆ {R | √p * √(v ^ 2 + w ^ 2) ≤ ip f R} := by
  set ρ := √(v ^ 2 + w ^ 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hvw
  have hρ2 : ρ ^ 2 = v ^ 2 + w ^ 2 := Real.sq_sqrt hvw.le
  refine ⟨fun k => (v * d k + w * e k) / ρ, ?_, ?_⟩
  · have : ∀ k, ((v * d k + w * e k) / ρ) ^ 2 = (v ^ 2 * d k ^ 2 + w ^ 2 * e k ^ 2 + 2 * v * w * (d k * e k)) / ρ ^ 2 :=
      fun k => by rw [div_pow]; ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hd, he, hde, hρ2]
    field_simp; ring
  · rintro R ⟨h1, h2⟩
    have h3 : ip (fun k => (v * d k + w * e k) / ρ) R = (v * ip d R + w * ip e R) / ρ := by
      simp only [ip]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Set.mem_ofPred_eq, h3]
    rw [le_div_iff₀ hρ0]
    have : √(p : ℝ) * ρ * ρ = √p * (v ^ 2 + w ^ 2) := by rw [← hρ2]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h1 hv, mul_le_mul_of_nonneg_left h2 hw]

/-- The cap bound for two orthogonal directions. -/
lemma cap2_up {v w η : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hvw : v ^ 2 + w ^ 2 < 1) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ d e : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 → ∑ k, d k * e k = 0 →
      (shellUnif p).real {R | √p * v ≤ ip d R ∧ √p * w ≤ ip e R} ≤ exp (-(p * (C2 v w - η))) := by
  rcases (by positivity : 0 ≤ v ^ 2 + w ^ 2).eq_or_lt with h0 | h0
  · refine Eventually.of_forall fun p d e _ _ _ => ?_
    have := isProbabilityMeasure_shellUnif p
    have h1 : C2 v w = 0 := by
      rw [C2, show 1 - v ^ 2 - w ^ 2 = 1 by linarith, Real.log_one, mul_zero]
    refine measureReal_le_one.trans (Real.one_le_exp ?_)
    rw [h1]; have : (0 : ℝ) ≤ p * η := by positivity
    linarith
  · have hρ1 : √(v ^ 2 + w ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    filter_upwards [cap_up (Real.sqrt_nonneg _) hρ1 hη] with p hp d e hd he hde
    have := isProbabilityMeasure_shellUnif p
    obtain ⟨f, hf, hsub⟩ := cap2_sub hd he hde hv hw h0
    have h1 := (measureReal_mono (μ := shellUnif p) hsub).trans (hp f hf)
    rwa [Cf_sqrt] at h1

lemma cap2_zero (hp : 3 ≤ p) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hvw : 1 ≤ v ^ 2 + w ^ 2) {d e : Fin p → ℝ}
    (hd : ∑ k, d k ^ 2 = 1) (he : ∑ k, e k ^ 2 = 1) (hde : ∑ k, d k * e k = 0) :
    (shellUnif p).real {R | √p * v ≤ ip d R ∧ √p * w ≤ ip e R} = 0 := by
  have := isProbabilityMeasure_shellUnif p
  obtain ⟨f, hf, hsub⟩ := cap2_sub hd he hde hv hw (by linarith)
  refine le_antisymm ((measureReal_mono hsub).trans (cap_zero hp hf ?_).le) measureReal_nonneg
  exact Real.one_le_sqrt.2 hvw

end Caps

end HierCode

end GaussianComparison.Limit
