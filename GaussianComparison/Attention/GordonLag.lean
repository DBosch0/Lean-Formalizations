/-
Paper IV, `app:lb`, Steps 3–4: Gordon's inequality for a non-convex function of the fields.

**Status: proved.** `F(w, U)` is continuous, `w` ranges over a compact set and `U = G V(w)` are the fields. The multiplier `u`
of the constraint `U = G V(w)` ranges over a ball, and the auxiliary problem may be bounded for all `U` (`gordon_lag`).
`gordon_side` adds side information `z` independent of `G`.
-/
import GaussianComparison.Gaussian.GordonCompact
import GaussianComparison.Limit.HierCodeFin
import GaussianComparison.MaskCov

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Gauss (gaussPi mmS supU fPO fAO enrm iG ig ih mmS_le le_mmS le_supU supU_le gordon_cgmt_compact continuous_enrm)

noncomputable section

namespace GaussianComparison.Attention

/-- The Euclidean norm on a general index type. -/
def nm {ι : Type} [Fintype ι] (u : ι → ℝ) : ℝ := √(∑ i, u i ^ 2)

variable {ι : Type} [Fintype ι] {p : ℕ} {W : Type} [PseudoMetricSpace W]

lemma nm_nonneg (u : ι → ℝ) : 0 ≤ nm u := Real.sqrt_nonneg _

lemma continuous_nm : Continuous (nm (ι := ι)) := by unfold nm; fun_prop

lemma nm_sq (u : ι → ℝ) : nm u ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma abs_le_nm (u : ι → ℝ) (i : ι) : |u i| ≤ nm u :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))

/-- The auxiliary objective. -/
def aoV (V : W → Fin p → ℝ) (F : W → (ι → ℝ) → ℝ) (g : Fin p → ℝ) (h : ι → ℝ) (w : W) (U u : ι → ℝ) : ℝ :=
  nm u * ∑ j, g j * V w j + nm (V w) * ∑ i, h i * u i - ∑ i, u i * U i + F w U

set_option maxHeartbeats 1600000 in
theorem gordon_lag {Sw : Set W} (hSw : IsCompact Sw) {V : W → Fin p → ℝ} (hV : Continuous V) {F : W → (ι → ℝ) → ℝ}
    (hF : Continuous fun q : W × (ι → ℝ) => F q.1 q.2) {B : ℝ} (hB : 0 ≤ B) {c c' : ℝ} (hc : c < c') :
    (gaussV (E := ι × Fin p) 1) {G | ∃ w ∈ Sw, F w (fun i => ∑ j, G (i, j) * V w j) < c} ≤
      2 * ((gaussV (E := Fin p) 1).prod (gaussV (E := ι) 1)) {q | ¬ ∀ w ∈ Sw, ∀ U, ∃ u, nm u ≤ B ∧ c' ≤ aoV V F q.1 q.2 w U u} := by
  classical
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  rcases Sw.eq_empty_or_nonempty with h0 | hw0
  · simp [h0]
  -- the index maps
  let iGe : ι × Fin p → Fin (n * p + p + n + 1) := fun q => iG (e q.1) q.2
  let ige : Fin p ⊕ ι → Fin (n * p + p + n + 1) := Sum.elim (fun j => ig n j) fun i => ih p (e i)
  have hiG : Function.Injective iGe := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h1 := finProdFinEquiv.injective (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ (Fin.castSucc_injective _ h)))
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (e.injective h1.1) h1.2
  have hig : Function.Injective ige := by
    have hne : ∀ (j : Fin p) (i : ι), ig n j ≠ ih p (e i) := fun j i h => by
      have := congrArg Fin.val (Fin.castSucc_injective _ h)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := j.2; omega
    rintro (j | i) (j' | i') h
    · exact congrArg _ (Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ (Fin.castSucc_injective _ h)))
    · exact absurd h (hne j i')
    · exact absurd h.symm (hne j' i)
    · exact congrArg _ (e.injective (Fin.natAdd_injective _ _ (Fin.castSucc_injective _ h)))
  set μ := gaussPi (n * p + p + n + 1) with hμ
  have m1 : MeasurePreserving (fun (x : Fin (n * p + p + n + 1) → ℝ) q => x (iGe q)) μ (gaussV (E := ι × Fin p) 1) :=
    Limit.HierCode.mp_comp_inj (gaussianReal 0 1) hiG
  have m2 : MeasurePreserving (fun (x : Fin (n * p + p + n + 1) → ℝ) => ((fun j => x (ig n j) : Fin p → ℝ), (fun i => x (ih p (e i)) : ι → ℝ))) μ
      ((gaussV (E := Fin p) 1).prod (gaussV (E := ι) 1)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ ι => gaussianReal 0 1)).comp (Limit.HierCode.mp_comp_inj (gaussianReal 0 1) hig)
  have hUc : ∀ w, Continuous fun G : ι × Fin p → ℝ => (fun i => ∑ j, G (i, j) * V w j : ι → ℝ) := fun w => by fun_prop
  -- truncation of the fields
  let A : ℕ → Set (ι × Fin p → ℝ) := fun k => {G | ∃ w ∈ Sw, F w (fun i => ∑ j, G (i, j) * V w j) < c ∧ ‖(fun i => ∑ j, G (i, j) * V w j : ι → ℝ)‖ < k}
  have hAo : ∀ k, IsOpen (A k) := fun k => by
    have : A k = ⋃ w ∈ Sw, {G | F w (fun i => ∑ j, G (i, j) * V w j) < c ∧ ‖(fun i => ∑ j, G (i, j) * V w j : ι → ℝ)‖ < k} := by
      ext G; simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rw [this]
    refine isOpen_biUnion fun w _ => ?_
    have h1 : Continuous fun G : ι × Fin p → ℝ => (w, (fun i => ∑ j, G (i, j) * V w j : ι → ℝ)) := continuous_const.prodMk (hUc w)
    have h2 : Continuous fun G : ι × Fin p → ℝ => F w (fun i => ∑ j, G (i, j) * V w j) := hF.comp h1
    have h3 : IsOpen ({G : ι × Fin p → ℝ | F w (fun i => ∑ j, G (i, j) * V w j) < c} ∩
        {G : ι × Fin p → ℝ | ‖(fun i => ∑ j, G (i, j) * V w j : ι → ℝ)‖ < k}) :=
      (isOpen_lt h2 continuous_const).inter (isOpen_lt (hUc w).norm continuous_const)
    exact h3
  have hAm : Monotone A := fun k k' h G hG => by
    obtain ⟨w, hw, h1, h2⟩ := hG
    exact ⟨w, hw, h1, h2.trans_le (Nat.cast_le.2 h)⟩
  have hAU : {G : ι × Fin p → ℝ | ∃ w ∈ Sw, F w (fun i => ∑ j, G (i, j) * V w j) < c} = ⋃ k, A k := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ‖(fun i => ∑ j, G (i, j) * V w j : ι → ℝ)‖
      exact ⟨k, w, hw, h, hk⟩
    · rintro ⟨k, w, hw, h, -⟩; exact ⟨w, hw, h⟩
  rw [hAU, hAm.measure_iUnion]
  refine iSup_le fun k => ?_
  rw [← m1.measure_preimage (hAo k).measurableSet.nullMeasurableSet]
  -- Gordon
  let Su : Set (Fin n → ℝ) := {u | enrm u ≤ B}
  let Sb : Set (W × (ι → ℝ)) := Sw ×ˢ Metric.closedBall 0 k
  have hSu : IsCompact Su := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_enrm continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := B)).subset fun u hu => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    exact fun i => (abs_le_nm u i).trans hu
  have hSb : IsCompact Sb := hSw.prod (isCompact_closedBall _ _)
  have hu0 : Su.Nonempty := ⟨0, by simp [Su, enrm, hB]⟩
  have hb0 : Sb.Nonempty := hw0.prod ⟨0, by simp⟩
  let ψ : (Fin n → ℝ) → W × (ι → ℝ) → ℝ := fun u w => -∑ i, u (e i) * w.2 i + F w.1 w.2
  have hψ : Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => ψ q.1 q.2 := by
    have h1 : Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => F q.2.1 q.2.2 := hF.comp continuous_snd
    have h2 : Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => -∑ i, q.1 (e i) * q.2.2 i := by fun_prop
    exact h2.add h1
  let V' : W × (ι → ℝ) → Fin p → ℝ := fun w => V w.1
  have hV' : Continuous V' := hV.comp continuous_fst
  have G := gordon_cgmt_compact (n := n) (p := p) hSu hSb hu0 hb0 V' hV' ψ hψ c
  have cP : ∀ x, Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => fPO V' ψ x q.1 q.2 := fun x => by
    unfold fPO
    have h1 : ∀ j, Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => V' q.2 j := fun j => (continuous_apply j).comp (hV'.comp continuous_snd)
    have h2 : Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => ∑ i, ∑ j, q.1 i * x (iG i j) * V' q.2 j := by fun_prop
    exact h2.add hψ
  have cA : ∀ x, Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => fAO V' ψ x q.1 q.2 := fun x => by
    unfold fAO
    have h1 : ∀ j, Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => V' q.2 j := fun j => (continuous_apply j).comp (hV'.comp continuous_snd)
    have h3 := (continuous_enrm (d := n)).comp (continuous_fst (X := Fin n → ℝ) (Y := W × (ι → ℝ)))
    have h4 := (continuous_enrm (d := p)).comp (hV'.comp (continuous_snd (X := Fin n → ℝ) (Y := W × (ι → ℝ))))
    have h5 : Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => enrm q.1 * ∑ j, x (ig n j) * V' q.2 j := h3.mul (by fun_prop)
    have h6 : Continuous fun q : (Fin n → ℝ) × (W × (ι → ℝ)) => enrm (V' q.2) * ∑ i, x (ih p i) * q.1 i := h4.mul (by fun_prop)
    exact (h5.add h6).add hψ
  have s1 : (fun (x : Fin (n * p + p + n + 1) → ℝ) q => x (iGe q)) ⁻¹' A k ⊆ {x | mmS Su Sb (fPO V' ψ x) < c} := fun x hx => by
    obtain ⟨w, hw, h1, h2⟩ := hx
    set U : ι → ℝ := fun i => ∑ j, x (iGe (i, j)) * V w j with hU
    have hUb : (w, U) ∈ Sb := ⟨hw, by rw [mem_closedBall_zero_iff]; exact h2.le⟩
    refine (mmS_le hSu hSb hu0 hb0 (cP x) hUb).trans_lt (lt_of_le_of_lt (supU_le hSu hSb hu0 hb0 (cP x) (a := F w U) fun u _ => le_of_eq ?_) h1)
    simp only [fPO, ψ, V']
    have h3 : ∑ i, ∑ j, u i * x (iG i j) * V w j = ∑ i, u (e i) * U i := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hU, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [iGe]; ring
    rw [h3]; ring
  have s2 : {x | mmS Su Sb (fAO V' ψ x) ≤ c} ⊆ (fun (x : Fin (n * p + p + n + 1) → ℝ) => ((fun j => x (ig n j) : Fin p → ℝ), (fun i => x (ih p (e i)) : ι → ℝ))) ⁻¹'
      {q | ¬ ∀ w ∈ Sw, ∀ U, ∃ u, nm u ≤ B ∧ c' ≤ aoV V F q.1 q.2 w U u} := fun x hx hgood => by
    refine absurd (hx : mmS Su Sb (fAO V' ψ x) ≤ c) (not_le.2 (hc.trans_le (le_mmS hSu hSb hu0 hb0 (cA x) fun w hw => ?_)))
    obtain ⟨u, hu1, hu2⟩ := hgood w.1 hw.1 w.2
    have hen : enrm (fun i => u (e.symm i)) = nm u := by
      unfold enrm nm; rw [Equiv.sum_comp e.symm fun i => u i ^ 2]
    refine hu2.trans (le_trans (le_of_eq ?_) (le_supU hSu hSb hu0 hb0 (cA x) (u := fun i => u (e.symm i)) (by change enrm _ ≤ B; rw [hen]; exact hu1) w))
    simp only [fAO, ψ, V', aoV, hen]
    have h4 : ∑ i, x (ih p i) * u (e.symm i) = ∑ i, x (ih p (e i)) * u i := by
      rw [← Equiv.sum_comp e]; simp
    rw [h4]
    simp only [Equiv.symm_apply_apply]
    change nm u * _ + enrm (V w.1) * _ - _ + _ = nm u * _ + enrm (V w.1) * _ + _
    ring
  have G' : μ {x | mmS Su Sb (fPO V' ψ x) < c} ≤ 2 * μ {x | mmS Su Sb (fAO V' ψ x) ≤ c} := by
    have h1 := ENNReal.ofReal_le_ofReal G
    rwa [ENNReal.ofReal_mul (by norm_num), ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_ofNat] at h1
  refine (measure_mono s1).trans (G'.trans (mul_le_mul_right ((measure_mono s2).trans ?_) 2))
  have := Measure.le_map_apply (μ := μ) m2.measurable.aemeasurable {q | ¬ ∀ w ∈ Sw, ∀ U, ∃ u, nm u ≤ B ∧ c' ≤ aoV V F q.1 q.2 w U u}
  rwa [m2.map_eq] at this

/-- **With side information.** `z` is independent of `G`; `S` is the primary event, `T` contains the failures of the
auxiliary problem. -/
theorem gordon_side {Z : Type} [MeasurableSpace Z] (ζ : Measure Z) [IsProbabilityMeasure ζ] {Sw : Z → Set W} (hSw : ∀ z, IsCompact (Sw z)) {V : W → Fin p → ℝ}
    (hV : Continuous V) {F : Z → W → (ι → ℝ) → ℝ} (hF : ∀ z, Continuous fun q : W × (ι → ℝ) => F z q.1 q.2) {B : ℝ} (hB : 0 ≤ B) {c c' : ℝ} (hc : c < c')
    (hS : MeasurableSet {q : Z × (ι × Fin p → ℝ) | ∃ w ∈ Sw q.1, F q.1 w (fun i => ∑ j, q.2 (i, j) * V w j) < c})
    {T : Set (Z × (Fin p → ℝ) × (ι → ℝ))} (hT : ∀ q ∉ T, ∀ w ∈ Sw q.1, ∀ U, ∃ u, nm u ≤ B ∧ c' ≤ aoV V (F q.1) q.2.1 q.2.2 w U u) :
    (ζ.prod (gaussV (E := ι × Fin p) 1)) {q | ∃ w ∈ Sw q.1, F q.1 w (fun i => ∑ j, q.2 (i, j) * V w j) < c} ≤
      2 * (ζ.prod ((gaussV (E := Fin p) 1).prod (gaussV (E := ι) 1))) T := by
  set ν := (gaussV (E := Fin p) 1).prod (gaussV (E := ι) 1)
  rw [Measure.prod_apply hS, ← measure_toMeasurable T, Measure.prod_apply (measurableSet_toMeasurable _ _), ← lintegral_const_mul _ (measurable_measure_prodMk_left (measurableSet_toMeasurable _ _))]
  refine lintegral_mono fun z => ?_
  refine (gordon_lag (hSw z) hV (hF z) hB hc).trans (mul_le_mul_right (measure_mono fun q hq => ?_) 2)
  refine subset_toMeasurable _ _ ?_
  by_contra h
  exact hq (hT (z, q) h)

end GaussianComparison.Attention
