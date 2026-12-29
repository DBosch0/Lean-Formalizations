/-
Paper IV: the lower bound `thm:lb`, the phase statements `cor:uncond` (with `Ū = inf U_lin` and with
`Ū = min(inf U_lin, inf U_amp)`) and the localisation `cor:localise`.

**Status: proved.** Everything follows from the lower bound with probability tending to one (`lb_event`), so no
concentration of the restricted minimum is needed. The inequalities `e_C > Ū` are hypotheses (numerical in the paper).
-/
import GaussianComparison.Attention.LowerBound
import GaussianComparison.Attention.LinUB
import GaussianComparison.Attention.AmpUB
import GaussianComparison.Attention.Limit

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

noncomputable section

namespace GaussianComparison.Attention

open Explore

set_option maxHeartbeats 1600000 in
/-- **The lower bound for the field form of the risk**, with probability tending to one. -/
theorem lb_event (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) {c : ℝ} (hc : ∀ t : ℝ × ℝ × ℝ, (t.1, t.2.1) ∈ C → 0 ≤ t.2.2 → c ≤ ePot P α t.1 t.2.1 (t.2.2 ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q ∈ ovSet (u j) (Qs j) C, c - ε ≤ riskF P (u j) (Qs j) x Q} := by
  have hσ := P.hσ
  have hlam := P.hlam
  have hα := hS.hα
  obtain ⟨hn, hp, hρ⟩ := sizes_sub hS.hα hS.sizes 2
  let r : ℕ → ℝ := fun j => √(Qs j ⬝ᵥ Qs j / d j)
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hS.teacher
    rw [Real.sqrt_one] at h; exact h
  have hdn : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α⁻¹) := (hS.sizes.ratio.inv₀ hα.ne').congr fun j => by rw [inv_div]
  set K := 4 * α * (|c| + 1) / P.lam with hK
  have hK0 : 0 ≤ K := by positivity
  have hprim := primary_event P hα hn (fun j => (hS.sizes.pos j).1) hp hρ hdn hr hC hc hε K hK0
  have hgood : ProbTo1 (fun j => (Measure.pi fun _ : Fin (n j) => zLaw).prod (gaussV (E := (Fin (n j) × Fin 2) × Fin (d j - 2)) 1))
      fun j => {q | ∃ w ∈ SwC C P.σ K (r j) (d j - 2), Fr P (r j) (n j) (d j) q.1 w (fun i => ∑ k, q.2 (i, k) * w.2 k) < c - ε}ᶜ := by
    have h := hprim.const_sub 1
    rw [sub_zero] at h
    refine h.congr fun j => ?_
    rw [probReal_compl_eq_one_sub (measurableSet_primary P (r j) (n j) (d j) (d j - 2) (SwC C P.σ K (r j) (d j - 2)) (c - ε))]
  refine probTo1_push' hgood ?_
  have hQpos : ∀ᶠ j in atTop, 0 < Qs j ⬝ᵥ Qs j / d j := hS.teacher.eventually (lt_mem_nhds one_pos)
  have hdnev : ∀ᶠ j in atTop, 1 / (2 * α) < (d j : ℝ) / n j := hdn.eventually (lt_mem_nhds (by
    rw [one_div, mul_inv]; have : 0 < α⁻¹ := by positivity
    linarith))
  filter_upwards [hQpos, hdnev] with j hQj hdj
  have hd0 : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.sizes.pos j).2
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hS.sizes.pos j).1
  have hQ0 : 0 < Qs j ⬝ᵥ Qs j := by
    have := mul_pos hQj hd0; rwa [div_mul_cancel₀ _ hd0.ne'] at this
  obtain ⟨E, hE, hEQ, hEu⟩ := exists_frame (hS.unit j) (hS.orth j) hQ0
  obtain ⟨E', hE1, hE2, hE3⟩ := exists_compl E hE
  refine ⟨_, mp_data (L := 2) (n := n j) P.σ (Equiv.prodComm (Fin 2) (Fin 2)) E E' hE1, fun y hy Q hQ => ?_⟩
  obtain ⟨th, m, R, hQR⟩ := exists_coord (hS.sizes.pos j).2 hσ hE1 Q
  obtain ⟨hm, hth, hval⟩ := attn_value_expl P th m (hS.sizes.pos j).2 hQ0 hE hE2 hE3 hEQ hEu y.1 y.2 R _ (fun μ l i => rfl) Q hQR
  let w : Wv (d j - 2) := ((th, m), fun k => R k 0)
  have hF : riskF P (u j) (Qs j) (fun μ l i => P.σ * (∑ a, y.1 μ ((Equiv.prodComm (Fin 2) (Fin 2)).symm (l, a)) * E i a + ∑ k, y.2 ((μ, l), k) * E' i k)) Q =
      Fr P (r j) (n j) (d j) y.1 w (fun i => ∑ k, y.2 (i, k) * w.2 k) := by
    refine hval.trans ?_
    unfold Fr
    simp only [Fin.sum_univ_one, w, r]
  refine le_of_le_of_eq ?_ hF.symm
  by_cases hball : th ^ 2 + m ^ 2 + (∑ k, w.2 k ^ 2) / P.σ ^ 2 ≤ K
  · refine not_lt.1 fun hlt => hy ⟨w, ⟨hball, ?_⟩, hlt⟩
    have h1 : (thOv (Qs j) Q, mOv (u j) Q) ∈ C := hQ
    rw [hm, hth] at h1
    exact h1
  · -- a large ridge term
    set κ := th ^ 2 + m ^ 2 + (∑ k, w.2 k ^ 2) / P.σ ^ 2 with hκ
    have hκK : K ≤ κ := (not_le.1 hball).le
    unfold Fr
    have h1 : 0 ≤ ((n j : ℕ) : ℝ)⁻¹ * ∑ μ, gLoss P (fun l => bvec P w.1.1 w.1.2 (y.1 μ) l + ∑ k, y.2 ((μ, l), k) * w.2 k) (fun l => r j * hstar P (y.1 μ) l) :=
      mul_nonneg (inv_nonneg.2 hn0.le) (Finset.sum_nonneg fun _ _ => gLoss_nonneg P _ _)
    have h2 : ((n j : ℕ) : ℝ)⁻¹ * (P.lam / 2 * (d j * κ)) = (d j : ℝ) / n j * (P.lam / 2 * κ) := by ring
    have h3 : 1 / (2 * α) * (P.lam / 2 * K) = |c| + 1 := by rw [hK]; field_simp; ring
    have h4 : 1 / (2 * α) * (P.lam / 2 * K) ≤ (d j : ℝ) / n j * (P.lam / 2 * κ) :=
      mul_le_mul hdj.le (mul_le_mul_of_nonneg_left hκK (by positivity)) (by positivity) (by positivity)
    have h5 := le_abs_self c
    change c - ε ≤ _ + ((n j : ℕ) : ℝ)⁻¹ * (P.lam / 2 * (d j * κ))
    rw [h2]
    linarith

/-- The restricted infimum of the potential is a lower bound of `e` on `C`. -/
lemma eC_le (P : Params) {α : ℝ} (hα : 0 < α) {C : Set (ℝ × ℝ)} (t : ℝ × ℝ × ℝ) (ht : (t.1, t.2.1) ∈ C) (hρ : 0 ≤ t.2.2) : eC P α C ≤ ePot P α t.1 t.2.1 (t.2.2 ^ 2) := by
  refine csInf_le ⟨0, ?_⟩ ⟨t.1, t.2.1, t.2.2 ^ 2, ht, sq_nonneg _, rfl⟩
  rintro _ ⟨th, m, Qw, -, hQ, rfl⟩
  have := ePot_nonneg' P hα (p := (th, m, √Qw)) (Real.sqrt_nonneg _)
  simpa [Real.sq_sqrt hQ] using this

/-- **The lower bound for the risk**, with probability tending to one. -/
theorem lb_risk (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) {ε : ℝ} (hε : 0 < ε) :
    ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q ∈ ovSet (u j) (Qs j) C, eC P α C - ε ≤ risk P (u j) (Qs j) x Q} := by
  obtain ⟨hn, -, -⟩ := sizes_sub hS.hα hS.sizes 2
  obtain ⟨c, hc, hG, hGm⟩ := gram_event P hS hn
  have h1 := lb_event P hS hC (fun t ht hρ => eC_le P hS.hα t ht hρ) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (probTo1_inter h1 hG hGm) tendsto_const_nhds ?_ (Eventually.of_forall fun j => measureReal_le_one)
  filter_upwards [hc.eventually (ge_mem_nhds (half_pos hε))] with j hj
  refine measureReal_mono (fun x hx Q hQ => ?_) (measure_ne_top _ _)
  have h2 := hx.1 Q hQ
  have h3 := (abs_le.1 (hx.2 Q)).1
  linarith

/-! ### Measurability and integrability of the minimum -/

lemma continuous_risk (P : Params) {n d : ℕ} (u Qs Q : Fin d → ℝ) : Continuous fun x : Data n d => risk P u Qs x Q := by
  have hf : ∀ μ, Continuous fun x : Data n d => fields u Q (x μ) := fun μ => continuous_pi fun l => by
    unfold fields; exact ((continuous_dot_data Q μ l).div_const _).add continuous_const
  have ht : ∀ μ, Continuous fun x : Data n d => tfields Qs (x μ) := fun μ => continuous_pi fun l => by
    unfold tfields; exact (continuous_dot_data Qs μ l).div_const _
  have hg : ∀ μ, Continuous fun x : Data n d => gLoss P (fields u Q (x μ)) (tfields Qs (x μ)) := fun μ =>
    Continuous.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) (f := fun x : Data n d => (fields u Q (x μ), tfields Qs (x μ))) (continuous_gLoss P) ((hf μ).prodMk (ht μ))
  have hF : Continuous fun x : Data n d => riskF P u Qs x Q := by
    have h1 : Continuous fun x : Data n d => ∑ μ, gLoss P (fields u Q (x μ)) (tfields Qs (x μ)) := continuous_finsetSum _ fun μ _ => hg μ
    have h2 : Continuous fun x : Data n d => ∑ μ, gLoss P (fields u Q (x μ)) (tfields Qs (x μ)) + P.lam / 2 * (Q ⬝ᵥ Q) := h1.add continuous_const
    exact h2.const_mul _
  exact ((continuous_risk_diff P u Qs Q).add hF).congr fun x => by simp

lemma minRisk_le (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) {S : Set (Fin d → ℝ)} {Q : Fin d → ℝ} (hQ : Q ∈ S) : minRisk P u Qs x S ≤ risk P u Qs x Q :=
  csInf_le ⟨0, by rintro _ ⟨Q', _, rfl⟩; exact risk_nonneg P _ _ _ _⟩ ⟨Q, hQ, rfl⟩

lemma minRisk_nonneg (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (x : Data n d) (S : Set (Fin d → ℝ)) : 0 ≤ minRisk P u Qs x S :=
  Real.sInf_nonneg (by rintro _ ⟨Q', _, rfl⟩; exact risk_nonneg P _ _ _ _)

lemma measurable_minRisk (P : Params) {n d : ℕ} (u Qs : Fin d → ℝ) (S : Set (Fin d → ℝ)) : Measurable fun x : Data n d => minRisk P u Qs x S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [minRisk]
  have : BorelSpace (Data n d) := inferInstanceAs (BorelSpace (Fin n → Fin 2 → Fin d → ℝ))
  refine measurable_of_Iio fun c => ?_
  have h : (fun x : Data n d => minRisk P u Qs x S) ⁻¹' Set.Iio c = ⋃ Q ∈ S, {x | risk P u Qs x Q < c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨_, ⟨Q, hQ, rfl⟩, hh⟩ := exists_lt_of_csInf_lt (hne.image _) hx
      exact ⟨Q, hQ, hh⟩
    · rintro ⟨Q, hQ, hh⟩; exact (minRisk_le P u Qs x hQ).trans_lt hh
  rw [h]
  exact (isOpen_biUnion fun Q _ => isOpen_lt (continuous_risk P u Qs Q) continuous_const).measurableSet

lemma integrable_risk (P : Params) {n d : ℕ} (u Qs Q : Fin d → ℝ) : Integrable (fun x : Data n d => risk P u Qs x Q) (dataLaw P.σ n d) := by
  have : BorelSpace (Data n d) := inferInstanceAs (BorelSpace (Fin n → Fin 2 → Fin d → ℝ))
  have hco : ∀ (μ : Fin n) (l : Fin 2) (k : Fin d), MemLp (fun x : Data n d => x μ l k) 2 (dataLaw P.σ n d) := fun μ l k => by
    have h1 : MeasurePreserving (fun x : Data n d => x μ l k) (dataLaw P.σ n d) (gaussianReal 0 (Real.toNNReal (P.σ ^ 2))) :=
      ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 (Real.toNNReal (P.σ ^ 2))) k).comp
        (measurePreserving_eval (fun _ : Fin 2 => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (P.σ ^ 2))) l)).comp
        (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal (P.σ ^ 2))) μ)
    exact (memLp_id_gaussianReal 2).comp_measurePreserving h1
  have hs : ∀ (μ : Fin n) (k : Fin d), Integrable (fun x : Data n d => (x μ 0 k - x μ 1 k) ^ 2) (dataLaw P.σ n d) := fun μ k => ((hco μ 0 k).sub (hco μ 1 k)).integrable_sq
  have hs2 : ∀ μ : Fin n, Integrable (fun x : Data n d => (2 * d : ℝ)⁻¹ * ∑ k : Fin d, (x μ 0 k - x μ 1 k) ^ 2) (dataLaw P.σ n d) := fun μ =>
    (integrable_finsetSum _ fun k _ => hs μ k).const_mul _
  have hB : Integrable (fun x : Data n d => (n : ℝ)⁻¹ * (∑ μ, (2 * P.σ ^ 2 + 2 * ((2 * d : ℝ)⁻¹ * ∑ k : Fin d, (x μ 0 k - x μ 1 k) ^ 2 + P.σ ^ 2)) + P.lam / 2 * (Q ⬝ᵥ Q))) (dataLaw P.σ n d) := by
    have h1 : ∀ μ : Fin n, Integrable (fun x : Data n d => 2 * P.σ ^ 2 + 2 * ((2 * d : ℝ)⁻¹ * ∑ k : Fin d, (x μ 0 k - x μ 1 k) ^ 2 + P.σ ^ 2)) (dataLaw P.σ n d) := fun μ =>
      (integrable_const _).add (((hs2 μ).add (integrable_const _)).const_mul 2)
    exact ((integrable_finsetSum _ fun μ _ => h1 μ).add (integrable_const _)).const_mul _
  refine hB.mono' (continuous_risk P u Qs Q).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (risk_nonneg P u Qs x Q)]
  unfold risk
  refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun μ _ => ?_) le_rfl) (by positivity)
  have h1 := sample_diff_eq P (fields u Q (x μ)) (tfields Qs (x μ)) (x μ)
  have h2 := gLoss_le P (fields u Q (x μ)) (tfields Qs (x μ))
  have h3 := diag_diff_sq_le P (fields u Q (x μ)) (tfields Qs (x μ))
  set A := (Tm P (tfields Qs (x μ)) 0 0 - s1 (fields u Q (x μ))) ^ 2 + (Tm P (tfields Qs (x μ)) 1 1 - s2 (fields u Q (x μ))) ^ 2
  have hA : 0 ≤ A := by positivity
  have hS : 0 ≤ (2 * d : ℝ)⁻¹ * ∑ k : Fin d, (x μ 0 k - x μ 1 k) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_right h3 hS
  have h5 := mul_nonneg hA (sq_nonneg P.σ)
  have h6 := sq_nonneg P.σ
  linarith

/-- Every pair of overlaps is realised. -/
lemma ovSet_nonempty {d : ℕ} (hd : 0 < d) {u Qs : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (ho : u ⬝ᵥ Qs = 0) (hQ : 0 < Qs ⬝ᵥ Qs) {C : Set (ℝ × ℝ)} (hC : C.Nonempty) : (ovSet u Qs C).Nonempty := by
  obtain ⟨⟨a, b⟩, hab⟩ := hC
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  refine ⟨(a * d / (Qs ⬝ᵥ Qs)) • Qs + (√(d : ℝ) * b) • u, ?_⟩
  have h1 : thOv Qs ((a * d / (Qs ⬝ᵥ Qs)) • Qs + (√(d : ℝ) * b) • u) = a := by
    unfold thOv; rw [add_dotProduct, smul_dotProduct, smul_dotProduct, ho]
    simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
  have h2 : mOv u ((a * d / (Qs ⬝ᵥ Qs)) • Qs + (√(d : ℝ) * b) • u) = b := by
    unfold mOv; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, ho, hu]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]; field_simp
  change (_, _) ∈ C
  rw [h1, h2]; exact hab

/-- Near-minimisers avoid `C` when an upper bound `U` of the minimum lies below `e_C`. -/
theorem avoid_of (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) {U : ℝ}
    (hU : ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ U + ε})
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) (hlt : U < eC P α C) :
    ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => AvoidC P (u j) (Qs j) C η := by
  set η := (eC P α C - U) / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  refine ⟨η, hη0, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (probTo1_inter (lb_risk P hS hC hη0) (hU η hη0) fun j => ?_) tendsto_const_nhds ?_
    (Eventually.of_forall fun j => measureReal_le_one)
  · exact measurableSet_le (measurable_minRisk P (u j) (Qs j) Set.univ) measurable_const
  · refine Eventually.of_forall fun j => measureReal_mono (fun x hx Q hQ hQC => ?_) (measure_ne_top _ _)
    have h1 := hx.1 Q hQC
    have h2 : minRisk P (u j) (Qs j) x Set.univ ≤ U + η := hx.2
    rw [hη] at *; linarith

lemma ubar_event (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Ubar P α + ε} := by
  intro ε hε
  have hne : {v | ∃ th m c : ℝ, ∃ δ, 0 < c ∧ AdmDelta δ ∧ v = Ulin P α th m c δ}.Nonempty :=
    ⟨_, 0, 0, 1, fun _ _ => 0, one_pos, ⟨measurable_const, by simp⟩, rfl⟩
  obtain ⟨_, ⟨th, m, c, δ, hc, hδ, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne (show sInf _ < Ubar P α + ε / 2 by unfold Ubar; linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (prop_linub P hS th m c hc hδ (ε / 2) (half_pos hε)) tendsto_const_nhds (fun j => ?_) fun j => measureReal_le_one
  refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
  have h1 : minRisk P (u j) (Qs j) x Set.univ ≤ _ := hx
  change minRisk P (u j) (Qs j) x Set.univ ≤ _
  linarith

lemma uamp_event (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) :
    ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ sInf (UampSet P α) + ε} := by
  intro ε hε
  have hne : (UampSet P α).Nonempty := by
    refine ⟨_, 0, 0, 1, one_pos, fun _ => 0, fun _ _ _ _ => 0, fun t _ => ⟨measurable_const, 0, by simp⟩, 0, ⟨by simp, ?_⟩, rfl⟩
    intro t r; simp
  obtain ⟨_, ⟨th, m, T, hT, a, s, hs, K, hK, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hne (show sInf _ < sInf (UampSet P α) + ε / 2 by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (prop_ampub_bdd P hS th m T hT a s (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2) K hK (ε / 2) (half_pos hε)) tendsto_const_nhds (fun j => ?_) fun j => measureReal_le_one
  refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
  have h1 : minRisk P (u j) (Qs j) x Set.univ ≤ _ := hx
  change minRisk P (u j) (Qs j) x Set.univ ≤ _
  linarith

/-- **`thm:lb`** (lower bound). For every non-empty closed set `C ⊆ ℝ²` of overlaps,
`liminf_d E min{𝓛_n(Q) : (θ'(Q), m(Q)) ∈ C} ≥ inf{e(θ',m,Q_w) : (θ',m) ∈ C, Q_w ≥ 0}`; in particular
`liminf_d E min_Q 𝓛_n(Q) ≥ e_*`. -/
theorem thm_lb (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) (hne : C.Nonempty) :
    GaussianComparison.Limit.LiminfGe
      (fun j => ∫ x, minRisk P (u j) (Qs j) x (ovSet (u j) (Qs j) C) ∂dataLaw P.σ (n j) (d j)) (eC P α C) ∧
    GaussianComparison.Limit.LiminfGe
      (fun j => ∫ x, minRisk P (u j) (Qs j) x Set.univ ∂dataLaw P.σ (n j) (d j)) (eStar P α) := by
  have key : ∀ C : Set (ℝ × ℝ), IsClosed C → C.Nonempty →
      LiminfGe (fun j => ∫ x, minRisk P (u j) (Qs j) x (ovSet (u j) (Qs j) C) ∂dataLaw P.σ (n j) (d j)) (eC P α C) := by
    intro C hC hne ε hε
    have hα := hS.hα
    have h1 := lb_risk P hS hC (half_pos hε)
    set c := eC P α C with hc
    have h2 : Tendsto (fun j => (c - ε / 2) * (dataLaw P.σ (n j) (d j)).real {x | ∀ Q ∈ ovSet (u j) (Qs j) C, c - ε / 2 ≤ risk P (u j) (Qs j) x Q}) atTop (𝓝 ((c - ε / 2) * 1)) :=
      h1.const_mul _
    have hQpos : ∀ᶠ j in atTop, 0 < Qs j ⬝ᵥ Qs j / d j := hS.teacher.eventually (lt_mem_nhds one_pos)
    filter_upwards [h2.eventually (lt_mem_nhds (show c - ε < (c - ε / 2) * 1 by linarith)), hQpos] with j hj hQj
    have hd0 : (0 : ℝ) < d j := Nat.cast_pos.2 (hS.sizes.pos j).2
    have hQ0 : 0 < Qs j ⬝ᵥ Qs j := by
      have := mul_pos hQj hd0; rwa [div_mul_cancel₀ _ hd0.ne'] at this
    have hov := ovSet_nonempty (hS.sizes.pos j).2 (hS.unit j) (hS.orth j) hQ0 hne
    obtain ⟨Q0, hQ0'⟩ := hov
    have hint : Integrable (fun x : Data (n j) (d j) => minRisk P (u j) (Qs j) x (ovSet (u j) (Qs j) C)) (dataLaw P.σ (n j) (d j)) :=
      (integrable_risk P (u j) (Qs j) Q0).mono' (measurable_minRisk P _ _ _).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (minRisk_nonneg P _ _ _ _)]; exact minRisk_le P _ _ _ hQ0')
    rcases le_total (c - ε / 2) 0 with h0 | h0
    · exact (by linarith : c - ε ≤ 0).trans (integral_nonneg fun x => minRisk_nonneg P _ _ _ _)
    · refine hj.le.trans ?_
      have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => minRisk_nonneg P (u j) (Qs j) x (ovSet (u j) (Qs j) C)) hint (c - ε / 2)
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)) h0) h3
      exact le_csInf (Set.Nonempty.image _ ⟨Q0, hQ0'⟩) (by rintro _ ⟨Q, hQ, rfl⟩; exact hx Q hQ)
  refine ⟨key C hC hne, ?_⟩
  have h := key Set.univ isClosed_univ Set.univ_nonempty
  have e : ∀ j, ovSet (u j) (Qs j) (Set.univ : Set (ℝ × ℝ)) = Set.univ := fun j => by ext Q; simp [ovSet]
  simp only [e] at h
  exact h


/-- **`cor:uncond`** (phase statements). `liminf E min 𝓛_n ≥ e_*`, `ℙ(min 𝓛_n ≤ Ū + ε) → 1`, and for every closed
`C` with `e_C > Ū` there is `η > 0` such that, with probability tending to one, every `Q` with
`𝓛_n(Q) ≤ min 𝓛_n + η` has overlaps outside `C`. -/
theorem cor_uncond (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) :
    LiminfGe (fun j => ∫ x, minRisk P (u j) (Qs j) x Set.univ ∂dataLaw P.σ (n j) (d j)) (eStar P α) ∧
    (∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Ubar P α + ε}) ∧
    ∀ C : Set (ℝ × ℝ), IsClosed C → C.Nonempty → Ubar P α < eC P α C →
      ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => AvoidC P (u j) (Qs j) C η := by
  have hα := hS.hα
  have h1 : ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ Ubar P α + ε} := ubar_event P hS
  exact ⟨(thm_lb P hS isClosed_univ Set.univ_nonempty).2, h1, fun C hC hne hlt => avoid_of P hS h1 hC hlt⟩


/-- **`cor:uncond`** (a)–(c). For `δ > 0`:
(a) if `inf{e : |θ'| ≤ δ} > Ū`, near-minimisers have `|θ'(Q)| > δ`;
(b) if `inf{e : |θ'| ≥ δ} > Ū`, near-minimisers have `|θ'(Q)| < δ`;
(c) if `inf{e : |m| ≤ δ} > Ū`, near-minimisers have `|m(Q)| > δ`. -/
theorem cor_uncond_abc (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ}
    (hS : AttnSeq α n d u Qs) {δ : ℝ} (hδ : 0 < δ) :
    (Ubar P α < eC P α {x | |x.1| ≤ δ} → ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | ∀ Q, risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        δ < |thOv (Qs j) Q|}) ∧
    (Ubar P α < eC P α {x | δ ≤ |x.1|} → ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | ∀ Q, risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |thOv (Qs j) Q| < δ}) ∧
    (Ubar P α < eC P α {x | |x.2| ≤ δ} → ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | ∀ Q, risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        δ < |mOv (u j) Q|}) := by
  have hmain := (cor_uncond P hS).2.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨η, hη, hp⟩ := hmain {x | |x.1| ≤ δ}
      (isClosed_le (continuous_abs.comp continuous_fst) continuous_const)
      ⟨(0, 0), by simp [hδ.le]⟩ h
    refine ⟨η, hη, ?_⟩
    simpa [AvoidC, not_le] using hp
  · obtain ⟨η, hη, hp⟩ := hmain {x | δ ≤ |x.1|}
      (isClosed_le continuous_const (continuous_abs.comp continuous_fst))
      ⟨(δ, 0), by simp [abs_of_pos hδ]⟩ h
    refine ⟨η, hη, ?_⟩
    simpa [AvoidC, not_le] using hp
  · obtain ⟨η, hη, hp⟩ := hmain {x | |x.2| ≤ δ}
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
      ⟨(0, 0), by simp [hδ.le]⟩ h
    refine ⟨η, hη, ?_⟩
    simpa [AvoidC, not_le] using hp

/-- **`cor:uncond`** with the paper's `Ū = min(inf U_lin, inf U_amp)` (uses `prop:ampub` besides `prop:linub`):
`ℙ(min 𝓛_n ≤ Ū + ε) → 1`, and every closed nonempty `C` with `e_C > Ū` is avoided by the near-minimisers. -/
theorem cor_uncond_full (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs) :
    (∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j))
      fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ UbarFull P α + ε}) ∧
    ∀ C : Set (ℝ × ℝ), IsClosed C → C.Nonempty → UbarFull P α < eC P α C →
      ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => AvoidC P (u j) (Qs j) C η := by
  have h1 : ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | minRisk P (u j) (Qs j) x Set.univ ≤ UbarFull P α + ε} := fun ε hε => by
    rcases min_choice (Ubar P α) (sInf (UampSet P α)) with h | h
    · unfold UbarFull; rw [h]; exact ubar_event P hS ε hε
    · unfold UbarFull; rw [h]; exact uamp_event P hS ε hε
  exact ⟨h1, fun C hC hne hlt => avoid_of P hS h1 hC hlt⟩


private lemma ePot_nonneg (P : Params) {α th m Qw : ℝ} (hα : 0 < α) (hQw : 0 ≤ Qw) :
    0 ≤ ePot P α th m Qw := by
  unfold ePot
  have hridge : 0 ≤ P.lam / (2 * α) * (th ^ 2 + m ^ 2 + Qw / P.σ ^ 2) := by
    have hlam := P.hlam
    have hσ2 := sq_pos_of_pos P.hσ
    positivity
  have hMenv_nonneg : ∀ Λ > 0, 0 ≤ Menv P Λ th m Qw := fun Λ hΛ => by
    unfold Menv
    refine integral_nonneg fun z => Real.sInf_nonneg ?_
    rintro _ ⟨h, rfl⟩
    exact add_nonneg (gLoss_nonneg P _ _) (mul_nonneg hΛ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hMenv_le : ∀ Λ > 0, Menv P Λ th m Qw ≤ 2 * P.σ ^ 2 := fun Λ hΛ => by
    unfold Menv
    by_cases hint : Integrable (fun z => sInf (Set.range fun h : Fin 2 → ℝ =>
        gLoss P h (hstar P z) + Λ * ∑ l, (h l - wvec P th m Qw z l) ^ 2)) zLaw
    · calc ∫ z, sInf (Set.range fun h : Fin 2 → ℝ =>
              gLoss P h (hstar P z) + Λ * ∑ l, (h l - wvec P th m Qw z l) ^ 2) ∂zLaw
          ≤ ∫ _, (2 * P.σ ^ 2) ∂zLaw := by
            refine integral_mono hint (integrable_const _) fun z => ?_
            have hbdd : BddBelow (Set.range fun h : Fin 2 → ℝ =>
                gLoss P h (hstar P z) + Λ * ∑ l, (h l - wvec P th m Qw z l) ^ 2) := by
              refine ⟨0, ?_⟩; rintro _ ⟨h, rfl⟩
              exact add_nonneg (gLoss_nonneg P _ _) (mul_nonneg hΛ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            have hle := csInf_le hbdd ⟨wvec P th m Qw z, rfl⟩
            simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero] at hle
            exact hle.trans (gLoss_le P _ _)
        _ = 2 * P.σ ^ 2 := by simp [zLaw]
    · rw [integral_undef hint]; positivity
  have h0_nonneg : 0 ≤ -0 * √(2 * Qw / α) +
      sInf ((fun Λ => (0 : ℝ) ^ 2 / (2 * Λ) + Menv P Λ th m Qw) '' Set.Ioi 0) := by
    simp only [neg_zero, zero_mul, zero_add, zero_pow two_ne_zero, zero_div]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    exact hMenv_nonneg Λ hΛ
  have hbdd : BddAbove ((fun β => -β * √(2 * Qw / α) +
      sInf ((fun Λ => β ^ 2 / (2 * Λ) + Menv P Λ th m Qw) '' Set.Ioi 0)) '' Set.Ici 0) := by
    refine ⟨2 * P.σ ^ 2, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    have hinf_le : sInf ((fun Λ => β ^ 2 / (2 * Λ) + Menv P Λ th m Qw) '' Set.Ioi 0) ≤ 2 * P.σ ^ 2 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set Λ : ℝ := (β ^ 2 + 1) / (2 * ε)
      have hΛ : 0 < Λ := by positivity
      have hbddL : BddBelow ((fun L => β ^ 2 / (2 * L) + Menv P L th m Qw) '' Set.Ioi 0) := by
        refine ⟨0, ?_⟩; rintro _ ⟨L, hL, rfl⟩
        exact add_nonneg (div_nonneg (sq_nonneg β) (by linarith [Set.mem_Ioi.1 hL])) (hMenv_nonneg L hL)
      have h1 := csInf_le hbddL ⟨Λ, hΛ, rfl⟩
      have h2 : β ^ 2 / (2 * Λ) ≤ ε := by
        simp only [Λ]
        rw [show 2 * ((β ^ 2 + 1) / (2 * ε)) = (β ^ 2 + 1) / ε by field_simp [hε.ne'],
          div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg β]
      linarith [hMenv_le Λ hΛ]
    have hneg : -β * √(2 * Qw / α) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ) (Real.sqrt_nonneg _)
    linarith
  have hsup : 0 ≤ sSup ((fun β => -β * √(2 * Qw / α) +
      sInf ((fun Λ => β ^ 2 / (2 * Λ) + Menv P Λ th m Qw) '' Set.Ioi 0)) '' Set.Ici 0) :=
    h0_nonneg.trans (le_csSup hbdd ⟨0, Set.mem_Ici.2 (le_refl 0), rfl⟩)
  linarith

private lemma eC_union_ge (P : Params) {α : ℝ} (hα : 0 < α) {C₁ C₂ : Set (ℝ × ℝ)} {u : ℝ}
    (h1 : C₁.Nonempty → u < eC P α C₁) (h2 : C₂.Nonempty → u < eC P α C₂)
    (hne : (C₁ ∪ C₂).Nonempty) : u < eC P α (C₁ ∪ C₂) := by
  have hbdd : ∀ C : Set (ℝ × ℝ), BddBelow {v | ∃ th m Qw : ℝ, (th, m) ∈ C ∧ 0 ≤ Qw ∧ v = ePot P α th m Qw} :=
    fun C => ⟨0, by rintro _ ⟨th, m, Qw, -, hQw, rfl⟩; exact ePot_nonneg P hα hQw⟩
  have hset_ne : {v | ∃ th m Qw : ℝ, (th, m) ∈ C₁ ∪ C₂ ∧ 0 ≤ Qw ∧ v = ePot P α th m Qw}.Nonempty := by
    obtain ⟨⟨th, m⟩, hm⟩ := hne
    exact ⟨ePot P α th m 0, th, m, 0, hm, le_refl 0, rfl⟩
  by_cases h1ne : C₁.Nonempty <;> by_cases h2ne : C₂.Nonempty
  · have hmin : min (eC P α C₁) (eC P α C₂) ≤ eC P α (C₁ ∪ C₂) := by
      refine le_csInf hset_ne ?_
      rintro _ ⟨th, m, Qw, hm | hm, hQw, rfl⟩
      · exact (min_le_left _ _).trans (csInf_le (hbdd C₁) ⟨th, m, Qw, hm, hQw, rfl⟩)
      · exact (min_le_right _ _).trans (csInf_le (hbdd C₂) ⟨th, m, Qw, hm, hQw, rfl⟩)
    exact (lt_min (h1 h1ne) (h2 h2ne)).trans_le hmin
  · rw [Set.not_nonempty_iff_eq_empty.1 h2ne, Set.union_empty]
    exact h1 h1ne
  · rw [Set.not_nonempty_iff_eq_empty.1 h1ne, Set.empty_union]
    exact h2 h2ne
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty.1 h1ne, Set.not_nonempty_iff_eq_empty.1 h2ne, Set.union_empty] at hne
    exact hne.ne_empty rfl

/-- **`cor:localise`** (localisation without `hyp:branch`), positional form. If the restricted infima of `e` over
`{|θ'| ≥ δ'}`, `{|m| ≤ m₀ − δ}` and `{|m| ≥ m₀ + δ}` exceed (for each nonempty region) `Ū`, then there is `η > 0` such that, with probability
tending to one, every `Q` with `𝓛_n(Q) ≤ min 𝓛_n + η` has `|θ'(Q)| < δ'` and `||m(Q)| − m₀| < δ`. (Applied in the
paper at `α ≤ 1` with `m₀` the positional branch optimum; that the three inequalities hold there is numerical.) -/
theorem cor_localise_pos (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {m0 δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (h1 : UbarFull P α < eC P α {x | δ' ≤ |x.1|}) (h2 : {x : ℝ × ℝ | |x.2| ≤ m0 - δ}.Nonempty → UbarFull P α < eC P α {x | |x.2| ≤ m0 - δ})
    (h3 : UbarFull P α < eC P α {x | m0 + δ ≤ |x.2|}) :
    ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |thOv (Qs j) Q| < δ' ∧ |(|mOv (u j) Q| - m0)| < δ} := by
  set C₁ : Set (ℝ × ℝ) := {x | δ' ≤ |x.1|}
  set C₂ : Set (ℝ × ℝ) := {x | |x.2| ≤ m0 - δ}
  set C₃ : Set (ℝ × ℝ) := {x | m0 + δ ≤ |x.2|}
  have hcl : IsClosed (C₁ ∪ (C₂ ∪ C₃)) :=
    (isClosed_le continuous_const (continuous_abs.comp continuous_fst)).union
      ((isClosed_le (continuous_abs.comp continuous_snd) continuous_const).union
        (isClosed_le continuous_const (continuous_abs.comp continuous_snd)))
  have hne1 : C₁.Nonempty := ⟨(δ', 0), by simp [C₁, abs_of_pos hδ']⟩
  have hne : (C₁ ∪ (C₂ ∪ C₃)).Nonempty := hne1.mono Set.subset_union_left
  have hlt : UbarFull P α < eC P α (C₁ ∪ (C₂ ∪ C₃)) :=
    eC_union_ge P hS.hα (fun _ => h1)
      (fun h23 => eC_union_ge P hS.hα h2 (fun _ => h3) h23) hne
  obtain ⟨η, hη, hp⟩ := (cor_uncond_full P hS).2 (C₁ ∪ (C₂ ∪ C₃)) hcl hne hlt
  refine ⟨η, hη, ?_⟩
  have heq : ∀ j, AvoidC P (n := n j) (u j) (Qs j) (C₁ ∪ (C₂ ∪ C₃)) η = {x : Data (n j) (d j) | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |thOv (Qs j) Q| < δ' ∧ |(|mOv (u j) Q| - m0)| < δ} := fun j => by
    ext x
    simp only [AvoidC, Set.mem_ofPred_eq, Set.mem_union, not_or, C₁, C₂, C₃, not_le]
    constructor <;> intro h Q hQ
    · obtain ⟨h1', h2', h3'⟩ := h Q hQ
      exact ⟨h1', abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨h1', h23'⟩ := h Q hQ
      rw [abs_lt] at h23'
      exact ⟨h1', by linarith, by linarith⟩
  simpa only [heq] using hp

/-- **`cor:localise`**, semantic form: the same with the roles of `θ'` and `m` exchanged (`|m(Q)| < δ'` and
`||θ'(Q)| − θ'₀| < δ`). Applied in the paper at `α ≥ 1.5` with `θ'₀` the semantic branch optimum. -/
theorem cor_localise_sem (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {th0 δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (h1 : UbarFull P α < eC P α {x | δ' ≤ |x.2|}) (h2 : {x : ℝ × ℝ | |x.1| ≤ th0 - δ}.Nonempty → UbarFull P α < eC P α {x | |x.1| ≤ th0 - δ})
    (h3 : UbarFull P α < eC P α {x | th0 + δ ≤ |x.1|}) :
    ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |mOv (u j) Q| < δ' ∧ |(|thOv (Qs j) Q| - th0)| < δ} := by
  set C₁ : Set (ℝ × ℝ) := {x | δ' ≤ |x.2|}
  set C₂ : Set (ℝ × ℝ) := {x | |x.1| ≤ th0 - δ}
  set C₃ : Set (ℝ × ℝ) := {x | th0 + δ ≤ |x.1|}
  have hcl : IsClosed (C₁ ∪ (C₂ ∪ C₃)) :=
    (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).union
      ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).union
        (isClosed_le continuous_const (continuous_abs.comp continuous_fst)))
  have hne1 : C₁.Nonempty := ⟨(0, δ'), by simp [C₁, abs_of_pos hδ']⟩
  have hne : (C₁ ∪ (C₂ ∪ C₃)).Nonempty := hne1.mono Set.subset_union_left
  have hlt : UbarFull P α < eC P α (C₁ ∪ (C₂ ∪ C₃)) :=
    eC_union_ge P hS.hα (fun _ => h1)
      (fun h23 => eC_union_ge P hS.hα h2 (fun _ => h3) h23) hne
  obtain ⟨η, hη, hp⟩ := (cor_uncond_full P hS).2 (C₁ ∪ (C₂ ∪ C₃)) hcl hne hlt
  refine ⟨η, hη, ?_⟩
  have heq : ∀ j, AvoidC P (n := n j) (u j) (Qs j) (C₁ ∪ (C₂ ∪ C₃)) η = {x : Data (n j) (d j) | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ minRisk P (u j) (Qs j) x Set.univ + η →
        |mOv (u j) Q| < δ' ∧ |(|thOv (Qs j) Q| - th0)| < δ} := fun j => by
    ext x
    simp only [AvoidC, Set.mem_ofPred_eq, Set.mem_union, not_or, C₁, C₂, C₃, not_le]
    constructor <;> intro h Q hQ
    · obtain ⟨h1', h2', h3'⟩ := h Q hQ
      exact ⟨h1', abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨h1', h23'⟩ := h Q hQ
      rw [abs_lt] at h23'
      exact ⟨h1', by linarith, by linarith⟩
  simpa only [heq] using hp

end GaussianComparison.Attention
