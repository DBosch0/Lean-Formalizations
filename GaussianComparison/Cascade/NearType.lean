import GaussianComparison.Cascade.TwoPointConvex
import GaussianComparison.Cascade.TypeAllA
import GaussianComparison.Cascade.TypeAllB
import GaussianComparison.Cascade.GramShell

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r m : ℕ}

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α : ℝ}

/-- One rounded type at each accuracy suffices. U can be the stationary upper
value of TypeAllB, with no stationarity or convexity needed for this transfer. -/
theorem near_type_limit (hV : FinSet V μ) (hU : UnitV V) (hα : 0 < α) {ℓ : Loss k}
    (hℓ : ℓ.OK) {G : (Fin m → ℝ) → ℝ} (hG : ContinuousOn G (stdSimplex ℝ (Fin m)))
    {lam : ℝ} (hlam : 0 < lam) {n p : ℕ → ℕ} (hs : Sizes α n p)
    (hw : ∀ a : EReal, infS α lam V μ ℓ G < a →
      ∃ (ν : Fin m → ℝ) (νp : ℕ → Fin m → ℝ) (U : ℝ), IntType ν ∧
        (∀ j, IsType (p j) (νp j)) ∧ Tendsto νp atTop (𝓝 ν) ∧
        LimsupLe (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) U ∧
        ((U + G ν / α : ℝ) : EReal) < a) :
    Tendsto (fun j => (((Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF : ℝ) : EReal)) atTop
      (𝓝 (infS α lam V μ ℓ G)) := by
  have hI : CompactInputs α V μ ℓ :=
    ⟨fun lam hlam ℓ' h n p hs => thm_matrix_typeall_a hV hU hα h hlam hs,
      fun lam hlam ℓ' h => lem_usc hV hU hα hlam h, fun lam hlam H hH => lem_huber hH hlam,
      by obtain ⟨C, hC⟩ := thm_matrix_typeall_b hα hℓ; exact ⟨C, fun {m V μ} => hC⟩,
      fun ν hν => gder_of_gtype hV hU hν⟩
  obtain ⟨Gb, hGb0, hGb⟩ := G_bound hG
  obtain ⟨C, hb⟩ := hI.hb
  have hfin := (hI.hUsc lam hlam ℓ hℓ).1
  set F := fun j => (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF
  set f : (Fin m → ℝ) → ℝ := fun ν => (Snu α lam V μ ℓ ν).toReal + G ν / α
  have hf : ∀ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν + ((G ν / α : ℝ) : EReal) = ((f ν : ℝ) : EReal) := by
    intro ν hν
    obtain ⟨h1, h2⟩ := hfin ν hν
    simp only [f, EReal.coe_add, EReal.coe_toReal h1 h2]
  have hIle : ∀ ν ∈ stdSimplex ℝ (Fin m), infS α lam V μ ℓ G ≤ ((f ν : ℝ) : EReal) := fun ν hν => by
    rw [← hf ν hν]; exact iInf₂_le ν hν
  -- the lower bound
  have hL : ∀ ε > 0, ∀ᶠ j in atTop, infS α lam V μ ℓ G ≤ ((F j + ε : ℝ) : EReal) := by
    intro ε hε
    have h1 := lower_types hα hV hU hℓ hlam (fun H hH => hI.hHub lam hlam H hH) hGb hs
      (by linarith : 0 < ε / 3)
    have h2 := hI.hA lam hlam ℓ hℓ hs (ε / 3) (by linarith)
    have h3 : ∀ᶠ j in atTop, |(p j : ℝ) / n j - α⁻¹| * Gb < ε / 3 := by
      have : Tendsto (fun j => |(p j : ℝ) / n j - α⁻¹| * Gb) atTop (𝓝 (|α⁻¹ - α⁻¹| * Gb)) :=
        (((tendsto_p_div_n hα hs).sub tendsto_const_nhds).abs).mul_const _
      rw [sub_self, abs_zero, zero_mul] at this
      exact this.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3] with j ⟨ν, hν, hle⟩ hA' h3'
    have hνs := hν.mem (hs.pos j).2
    obtain ⟨g1, g2⟩ := hfin ν hνs
    have hS := hA' ν hν
    rw [← EReal.coe_toReal g1 g2, EReal.coe_le_coe_iff] at hS
    have hGd : G ν / α ≤ (p j : ℝ) / n j * G ν + ε / 3 := by
      have : |G ν / α - (p j : ℝ) / n j * G ν| ≤ |(p j : ℝ) / n j - α⁻¹| * Gb := by
        rw [show G ν / α - (p j : ℝ) / n j * G ν = -(((p j : ℝ) / n j - α⁻¹) * G ν) by ring, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (hGb ν hνs) (abs_nonneg _)
      linarith [(abs_le.1 this).2]
    refine (hIle ν hνs).trans (EReal.coe_le_coe_iff.2 ?_)
    simp only [f]; linarith
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hax, hxI⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    obtain ⟨y, hxy, hyI⟩ := EReal.lt_iff_exists_real_btwn.1 hxI
    have hxy' : x < y := EReal.coe_lt_coe_iff.1 hxy
    filter_upwards [hL (y - x) (by linarith)] with j hj
    have : (y : EReal) < ((F j + (y - x) : ℝ) : EReal) := lt_of_lt_of_le hyI hj
    have := EReal.coe_lt_coe_iff.1 this
    exact lt_trans hax (EReal.coe_lt_coe_iff.2 (by linarith))
  · obtain ⟨ν,νp,U,hν,hνp,hlim,hub,ha'⟩ := hw a ha
    obtain ⟨x,hx,hxa⟩ := EReal.lt_iff_exists_real_btwn.1 ha'
    have hlt := EReal.coe_lt_coe_iff.mp hx
    let ε := (x - (U + G ν / α))/3
    have hε : 0 < ε := by unfold ε; linarith
    have hGν : Tendsto (fun j => G (νp j)) atTop (𝓝 (G ν)) :=
      (hG ν hν.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j =>
        (hνp j).mem (hs.pos j).2⟩)
    have ht := (tendsto_p_div_n hα hs).mul hGν
    have he := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    filter_upwards [he,hub ε hε] with j hj hj'
    have hn := (hs.pos j).1
    have hp := (hs.pos j).2
    obtain ⟨a', b, h⟩ := SB_of_OK hℓ hn hp hV
    have hGt : ∀ ν', IsType (p j) ν' → |G ν'| ≤ Gb := fun ν' hν' => hGb ν' (hν'.mem hp)
    refine lt_trans (EReal.coe_lt_coe_iff.2 ?_) hxa
    refine lt_of_le_of_lt (FFG_le hn hlam hV G (hνp j) (logZG_integrable h hlam hGt)
      (logZ_integrable hn hp h.hu h.ha h.hb h.hab hlam V hV.pos (hνp j))) ?_
    change (p j : ℝ) / n j * G (νp j) < α⁻¹ * G ν + ε at hj
    rw [← div_eq_inv_mul] at hj
    unfold ε at *
    linarith

theorem near_type_defect {lam : ℝ} {ℓ : Loss k} {ν : Fin m → ℝ} {A B : ℝ → KM k}
    (hb : B ∈ QLe (Qty V ν)) {d : ℝ}
    (hd : ∀ A' ∈ ℓ.𝒜, Pnu α lam V μ ℓ ν A B ≤ Pnu α lam V μ ℓ ν A' B + d) :
    ((Pnu α lam V μ ℓ ν A B - d : ℝ) : EReal) ≤ Snu α lam V μ ℓ ν :=
  le_trans (le_iInf₂ fun A' hA' => EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add.mpr (hd A' hA')))
    (le_iSup₂_of_le B hb le_rfl)

/-- The soft minima need only approach common values along a sequence, with
vanishing error. No convexity, stationarity or limit for other temperatures. -/
theorem ground_sequence (hV : FinSet V μ) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK)
    {G : (Fin m → ℝ) → ℝ} (hG : ContinuousOn G (stdSimplex ℝ (Fin m)))
    {t d v : ℕ → ℝ} (ht : Tendsto t atTop atTop) (hd : Tendsto d atTop (𝓝 0))
    (hsoft : ∀ i, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      LimsupLe (fun j => |(Sys.mk (t i) (prodMG (p j) (t i) V μ G)
        fun _ => sepPhi (n j) ℓ.u).FF - v i|) (d i)) :
    ∃ L, Tendsto v atTop (𝓝 L) ∧ ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => EgsV (n j) (p j) V ℓ.u G) atTop (𝓝 L) := by
  obtain ⟨Gb, hGb0, hGb⟩ := G_bound hG
  obtain ⟨a, b, ha, hb, hcont, hab⟩ := Loss.bound hℓ
  have hSB : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ j, SBSet (n j) (p j) V μ ℓ.u a b := fun hs j =>
    ⟨(hs.pos j).1, (hs.pos j).2, hV, ha, hb, hcont, hab _⟩
  have hGt : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ j, ∀ ν, IsType (p j) ν → |G ν| ≤ Gb :=
    fun hs j ν hν => hGb ν (hν.mem (hs.pos j).2)
  set μmin := univ.inf' (univ_nonempty_iff.2 ⟨⟨0, hV.ne⟩⟩) μ
  have hμ1 : μmin ≤ 1 := by
    refine (Finset.inf'_le μ (mem_univ ⟨0, hV.ne⟩)).trans ?_
    rw [← hV.sum]
    exact Finset.single_le_sum (fun x _ => (hV.pos x).le) (mem_univ _)
  have hμ0 : 0 < μmin := by
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' (univ_nonempty_iff.2 ⟨⟨0, hV.ne⟩⟩) μ
    have e : μmin = μ x := hx
    rw [e]; exact hV.pos x
  have hlogμ : 0 ≤ -log μmin := by have := Real.log_nonpos hμ0.le hμ1; linarith
  set K0 := 2 / α * (-log μmin)
  have hK0 : 0 ≤ K0 := by positivity
  -- the exchange bounds, eventually
  have hX : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ lam > 0, ∀ᶠ j in atTop,
      EgsV (n j) (p j) V ℓ.u G ≤ (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF ∧
      (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF ≤ EgsV (n j) (p j) V ℓ.u G + K0 / lam := by
    intro n p hs lam hlam
    filter_upwards [p_div_n_le hα hs] with j hj
    obtain ⟨e1, e2⟩ := FFG_exchange (hSB hs j) hlam (hGt hs j)
    refine ⟨e1, e2.trans ?_⟩
    have : (p j : ℝ) / n j * -log μmin / lam ≤ K0 / lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj hlogμ) hlam.le
    linarith
  have close (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      ∀ᶠ j in atTop, dist (EgsV (n j) (p j) V ℓ.u G) (v i) < ε := by
    have ht' : Tendsto (fun i => K0 / t i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      ((ht'.add hd).eventually (gt_mem_nhds (show (0:ℝ)+0 < ε/2 by linarith)))] with i hi hi'
    intro n p hs
    filter_upwards [hX hs _ hi,hsoft i hs _ (half_pos he)] with j hj hj'
    rw [Real.dist_eq,abs_lt]
    rw [abs_le] at hj'
    constructor <;> linarith [hj.1,hj.2]
  obtain ⟨n₀,p₀,hs₀⟩ := exists_sizes hα
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (close _ (half_pos he))
    refine ⟨N,fun i hi l hl => ?_⟩
    obtain ⟨j,h1,h2⟩ := ((hN i hi hs₀).and (hN l hl hs₀)).exists
    rw [dist_comm] at h1
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L,hL,fun {n p} hs => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨i,h1,h2⟩ := ((close _ (half_pos he)).and (Metric.tendsto_nhds.mp hL _ (half_pos he))).exists
  filter_upwards [h1 hs] with j hj
  exact (dist_triangle _ (v i) _).trans_lt (by linarith)
end GaussianComparison.Cascade
