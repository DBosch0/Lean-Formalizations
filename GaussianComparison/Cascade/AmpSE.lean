/-
Paper V, `lem:ampse` (state evolution of the modified algorithm), using `ampSEFact`.

Route.
* *The iteration is an AMP with memory* (`amp_rep`, `amp_y_succ`): along the history `v = (u⁰, u¹, …)` of one coordinate,
  `f^j = F_j(u⁰,…,u^j)` with `F_0 = √τ u⁰`, `F_j = w(M_j) h(Δ_j)` (`Fq`, `Mq`, `Dq`), and `g^j = −Σ_{i≤j} c_i y^i`.
* *State evolution* under the Gaussian law: with `U_0 = ξ_0` and `U_j = √τ (ξ_1 + ⋯ + ξ_j)` for i.i.d. standard `ξ`
  (`lawU_eq`), `F_j(U) = w(M_j) h(√τ ξ_j)` with `M_j = Mch j ξ` a function of `ξ_{<j}` (`Fq_U`). Independence and
  `E h(√τ ξ) = 0` (`h` odd) give `C_Y = diag(a_j)` and `C_U = ((min(i,j)+1)τ)`.
* *Onsager coefficients.* `E ∂_{U_s} F_j` is the derivative at `0` of `e ↦ E F_j(U + e e_s)` (dominated convergence, with
  Rademacher's theorem and absolute continuity of the law of `U`). This function is `0` for `s ≤ j − 2`, `β_j E h(√τξ + e)`
  for `s = j`, and `E[w(M_j^{(e)})] E h(√τξ − e)` for `s = j − 1`. So `b_{jj} = χβ_j`, `b_{j,j−1} = −χβ_j`.
* (iii) is the identity `Xm^K = Σ_{j≤K−2}(1 − χβ_{j+1}c_j) y^j + y^{K−1}` and (i) with a quadratic test function.
-/
import GaussianComparison.AMP.StateEvolution

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped NNReal
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

namespace AmpSE

/-! ### The nonlinearities along the history of one coordinate -/

section Seq

variable (w h : ℝ → ℝ) (τ : ℝ)

/-- `Δ_j`: `Δ_1 = u¹`, `Δ_j = u^j − u^{j−1}` for `j ≥ 2`. -/
def Dq (v : ℕ → ℝ) (j : ℕ) : ℝ := if j ≤ 1 then v j else v j - v (j - 1)

/-- `M_j` as a function of the history: `M_1 = √τ u⁰`, `M_{j+1} = M_j + w(M_j) h(Δ_j)`. -/
def Mq (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => √τ * v 0
  | j + 2 => Mq v (j + 1) + w (Mq v (j + 1)) * h (Dq v (j + 1))

/-- `F_j`: `F_0 = √τ u⁰`, `F_j = w(M_j) h(Δ_j)`. -/
def Fq (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => √τ * v 0
  | j + 1 => w (Mq w h τ v (j + 1)) * h (Dq v (j + 1))

lemma Mq_succ (v : ℕ → ℝ) : ∀ j, Mq w h τ v (j + 1) = ∑ i ∈ range (j + 1), Fq w h τ v i
  | 0 => by simp [Mq, Fq]
  | j + 1 => by
      rw [Finset.sum_range_succ, ← Mq_succ v j]
      simp only [Mq, Fq]

lemma Dq_congr {v v' : ℕ → ℝ} {j : ℕ} (hv : ∀ s ≤ j, v s = v' s) : Dq v j = Dq v' j := by
  unfold Dq; split_ifs
  · exact hv j le_rfl
  · rw [hv j le_rfl, hv (j - 1) (Nat.sub_le j 1)]

lemma Mq_congr {v v' : ℕ → ℝ} : ∀ {j : ℕ}, (∀ s ≤ j, v s = v' s) → Mq w h τ v (j + 1) = Mq w h τ v' (j + 1)
  | 0, hv => by simp [Mq, hv 0 le_rfl]
  | j + 1, hv => by
      have ih := Mq_congr (j := j) fun s hs => hv s (by omega)
      have hD := Dq_congr (j := j + 1) hv
      simp only [Mq, ih, hD]

lemma Fq_congr {v v' : ℕ → ℝ} {j : ℕ} (hv : ∀ s ≤ j, v s = v' s) : Fq w h τ v j = Fq w h τ v' j := by
  cases j with
  | zero => simp [Fq, hv 0 le_rfl]
  | succ j =>
    simp only [Fq, Mq_congr w h τ (j := j) fun s hs => hv s (by omega), Dq_congr (j := j + 1) hv]

/-- A finite history, extended by `0`. -/
def extF {j : ℕ} (x : Fin (j + 1) → ℝ) (s : ℕ) : ℝ := if hs : s < j + 1 then x ⟨s, hs⟩ else 0

/-- `F_j` on `ℝ^{j+1}`. -/
def Fj (j : ℕ) (x : Fin (j + 1) → ℝ) : ℝ := Fq w h τ (extF x) j

lemma Fj_hist (j : ℕ) (v : ℕ → ℝ) : Fj w h τ j (fun s => v s) = Fq w h τ v j :=
  Fq_congr w h τ fun s hs => by simp [extF, Nat.lt_succ_of_le hs]

end Seq

/-! ### The algorithm as an AMP with memory -/

section Alg

variable (α : ℝ) (w h : ℝ → ℝ) (τ : ℝ) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (u0 : Fin p → ℝ)

/-- `u^j`: `u⁰`, and `u^{j+1}` from step `j`. -/
def Uh : ℕ → Fin p → ℝ
  | 0 => u0
  | j + 1 => (amp α w h τ X u0 j).u

/-- `g^j = G_j(y⁰,…,y^j) = −Σ_{i≤j} c_i y^i`. -/
def Gj (j : ℕ) (x : Fin (j + 1) → ℝ) : ℝ := -∑ i : Fin (j + 1), cch α w h τ i * x i

lemma amp_rep : ∀ j,
    (amp α w h τ X u0 j).f = (fun a => Fq w h τ (fun s => Uh α w h τ X u0 s a) j) ∧
    (amp α w h τ X u0 j).m = (fun a => Mq w h τ (fun s => Uh α w h τ X u0 s a) (j + 1)) ∧
    (amp α w h τ X u0 j).D = (fun a => Dq (fun s => Uh α w h τ X u0 s a) (j + 1)) ∧
    (amp α w h τ X u0 j).S = ∑ i ∈ range (j + 1), cch α w h τ i • (amp α w h τ X u0 i).f ∧
    (amp α w h τ X u0 j).g = -∑ i ∈ range (j + 1), cch α w h τ i • (amp α w h τ X u0 i).y
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext a <;> simp [amp, Fq, Mq, Dq, Uh]
  | j + 1 => by
      obtain ⟨hf, hm, hD, hS, hg⟩ := amp_rep j
      have e : amp α w h τ X u0 (j + 1) = ⟨fun i => w ((amp α w h τ X u0 j).m i) * h ((amp α w h τ X u0 j).D i),
          (amp α w h τ X u0 j).m + fun i => w ((amp α w h τ X u0 j).m i) * h ((amp α w h τ X u0 j).D i),
          X *ᵥ (fun i => w ((amp α w h τ X u0 j).m i) * h ((amp α w h τ X u0 j).D i)) +
            (bch w h τ (j + 1) * cch α w h τ j) • (amp α w h τ X u0 j).y,
          (amp α w h τ X u0 j).g - cch α w h τ (j + 1) • (X *ᵥ (fun i => w ((amp α w h τ X u0 j).m i) *
            h ((amp α w h τ X u0 j).D i)) + (bch w h τ (j + 1) * cch α w h τ j) • (amp α w h τ X u0 j).y),
          Xᵀ *ᵥ ((amp α w h τ X u0 j).g - cch α w h τ (j + 1) • (X *ᵥ (fun i => w ((amp α w h τ X u0 j).m i) *
            h ((amp α w h τ X u0 j).D i)) + (bch w h τ (j + 1) * cch α w h τ j) • (amp α w h τ X u0 j).y)) +
            α • ((amp α w h τ X u0 j).S + cch α w h τ (j + 1) • fun i => w ((amp α w h τ X u0 j).m i) *
              h ((amp α w h τ X u0 j).D i)),
          Xᵀ *ᵥ ((amp α w h τ X u0 j).g - cch α w h τ (j + 1) • (X *ᵥ (fun i => w ((amp α w h τ X u0 j).m i) *
            h ((amp α w h τ X u0 j).D i)) + (bch w h τ (j + 1) * cch α w h τ j) • (amp α w h τ X u0 j).y)) +
            α • ((amp α w h τ X u0 j).S + cch α w h τ (j + 1) • fun i => w ((amp α w h τ X u0 j).m i) *
              h ((amp α w h τ X u0 j).D i)) - (amp α w h τ X u0 j).u,
          (amp α w h τ X u0 j).S + cch α w h τ (j + 1) • fun i => w ((amp α w h τ X u0 j).m i) *
            h ((amp α w h τ X u0 j).D i)⟩ := rfl
      have hf' : (amp α w h τ X u0 (j + 1)).f = fun a => Fq w h τ (fun s => Uh α w h τ X u0 s a) (j + 1) := by
        rw [e]; funext a; simp only [hm, hD, Fq]
      refine ⟨hf', ?_, ?_, ?_, ?_⟩
      · rw [e]; funext a
        simp only [Pi.add_apply, hm, hD]
        simp only [Mq]
      · rw [e]; funext a
        simp only [Pi.sub_apply, Dq, show ¬ (j + 1 + 1 ≤ 1) by omega, ite_false, Nat.add_sub_cancel]
        rfl
      · rw [e]; simp only [hS]
        rw [Finset.sum_range_succ (n := j + 1)]
        rfl
      · rw [e]; simp only [hg]
        rw [Finset.sum_range_succ (n := j + 1), neg_add, sub_eq_add_neg]
        rfl

/-- The Onsager coefficients `b_{js}`: `b_{jj} = χβ_j`, `b_{j,j−1} = −χβ_j` (`j ≥ 2`), `b_{00} = √τ`, otherwise `0`. -/
def bOn (w h : ℝ → ℝ) (τ : ℝ) (j s : ℕ) : ℝ :=
  if j = 0 then √τ else if s = j then bch w h τ j else if s + 1 = j ∧ 2 ≤ j then -bch w h τ j else 0

/-- `c̃_{js} = −α c_s`. -/
def ctOn (α : ℝ) (w h : ℝ → ℝ) (τ : ℝ) (j s : ℕ) : ℝ := α * -cch α w h τ s

lemma amp_y_succ (j : ℕ) : (amp α w h τ X u0 (j + 1)).y =
    X *ᵥ (amp α w h τ X u0 (j + 1)).f + (bch w h τ (j + 1) * cch α w h τ j) • (amp α w h τ X u0 j).y := rfl

lemma amp_g_succ (j : ℕ) : (amp α w h τ X u0 (j + 1)).g =
    (amp α w h τ X u0 j).g - cch α w h τ (j + 1) • (amp α w h τ X u0 (j + 1)).y := rfl

/-- The `y`-update in the form of `AmpSEFact`. -/
lemma amp_y_SE (j : ℕ) : (amp α w h τ X u0 j).y = X *ᵥ (amp α w h τ X u0 j).f -
    ∑ s ∈ Icc 1 j, bOn w h τ j s • (amp α w h τ X u0 (s - 1)).g := by
  rcases j with _ | _ | j
  · simp; rfl
  · simp [bOn, amp_y_succ]
    rw [show (amp α w h τ X u0 0).g = (-cch α w h τ 0) • (amp α w h τ X u0 0).y from rfl, smul_smul]
    ext a; simp [Pi.add_apply]
  · have hsum : ∑ s ∈ Icc 1 (j + 2), bOn w h τ (j + 2) s • (amp α w h τ X u0 (s - 1)).g =
        bch w h τ (j + 2) • (amp α w h τ X u0 (j + 1)).g - bch w h τ (j + 2) • (amp α w h τ X u0 j).g := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (i := j + 2) (by simp),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (i := j + 1) (by simp)]
      rw [Finset.sum_eq_zero]
      · simp only [bOn, show j + 2 ≠ 0 by omega, if_false, if_true, show j + 1 ≠ j + 2 by omega,
          show j + 1 + 1 = j + 2 ∧ 2 ≤ j + 2 from ⟨rfl, by omega⟩, and_self, Nat.add_sub_cancel]
        ext a; simp; ring
      · intro s hs
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_Icc] at hs
        simp only [bOn, show j + 2 ≠ 0 by omega, ite_false]
        rw [if_neg (by omega), if_neg (by omega), zero_smul]
    rw [hsum, amp_y_succ, amp_g_succ]
    ext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma amp_S_eq (j : ℕ) : (amp α w h τ X u0 j).S = ∑ i ∈ range (j + 1), cch α w h τ i • (amp α w h τ X u0 i).f :=
  (amp_rep α w h τ X u0 j).2.2.2.1

/-- The `u`-update in the form of `AmpSEFact`. -/
lemma amp_u_SE (j : ℕ) : Uh α w h τ X u0 (j + 1) = Xᵀ *ᵥ (amp α w h τ X u0 j).g -
    ∑ s ∈ range (j + 1), ctOn α w h τ j s • (amp α w h τ X u0 s).f := by
  have e : ∑ s ∈ range (j + 1), ctOn α w h τ j s • (amp α w h τ X u0 s).f = -(α • (amp α w h τ X u0 j).S) := by
    rw [amp_S_eq, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ctOn, smul_smul]; rw [← neg_smul]; ring_nf
  rw [e, sub_neg_eq_add]
  rcases j with _ | j
  · show (amp α w h τ X u0 0).u = _
    rw [show (amp α w h τ X u0 0).S = cch α w h τ 0 • (amp α w h τ X u0 0).f from rfl, smul_smul]; rfl
  · rfl

/-- `X m^{j+1} = Σ_{i<j} (1 − χβ_{i+1}c_i) y^i + y^j`. -/
lemma amp_Xm (j : ℕ) : X *ᵥ (amp α w h τ X u0 j).m =
    ∑ i ∈ range j, (1 - bch w h τ (i + 1) * cch α w h τ i) • (amp α w h τ X u0 i).y + (amp α w h τ X u0 j).y := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have hm : (amp α w h τ X u0 (j + 1)).m = (amp α w h τ X u0 j).m + (amp α w h τ X u0 (j + 1)).f := rfl
    rw [hm, Matrix.mulVec_add, ih, Finset.sum_range_succ, amp_y_succ]
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mul, one_mul]
    ring

end Alg

/-! ### The Gaussian chain -/

section Gauss

open ProbabilityTheory

instance gInf_prob : IsProbabilityMeasure (gInf ℕ) := by unfold gInf; infer_instance

lemma gInf_map_eval (i : ℕ) : (gInf ℕ).map (fun ξ => ξ i) = gaussianReal 0 1 := by
  unfold gInf; exact Measure.infinitePi_map_eval _ i

lemma integral_gInf_eval (i : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ξ, φ (ξ i) ∂gInf ℕ = ∫ x, φ x ∂gaussianReal 0 1 := by
  rw [← gInf_map_eval i, integral_map (measurable_pi_apply i).aemeasurable hφ.aestronglyMeasurable]

lemma gInf_iIndep : iIndepFun (fun i (ξ : ℕ → ℝ) => ξ i) (gInf ℕ) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x) (fun _ => measurable_id)

/-- **Independence**: a function of the coordinates `< j` is independent of the coordinate `j`. -/
lemma gInf_indep (j : ℕ) {G : (ℕ → ℝ) → ℝ} (hG : Measurable G)
    (hdep : ∀ ξ ξ' : ℕ → ℝ, (∀ s < j, ξ s = ξ' s) → G ξ = G ξ') {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ξ, G ξ * φ (ξ j) ∂gInf ℕ = (∫ ξ, G ξ ∂gInf ℕ) * ∫ x, φ x ∂gaussianReal 0 1 := by
  have hd : Disjoint (range j) {j} := by simp
  have h1 := gInf_iIndep.indepFun_finset (range j) {j} hd (fun i => measurable_pi_apply i)
  let ext : (↥(range j) → ℝ) → ℕ → ℝ := fun y s => if hs : s ∈ range j then y ⟨s, hs⟩ else 0
  have hext : Measurable ext := by
    refine measurable_pi_iff.2 fun s => ?_
    by_cases hs : s ∈ range j
    · simp only [ext, hs, dite_true]; exact measurable_pi_apply _
    · simp only [ext, hs, dite_false]; exact measurable_const
  have hGe : ∀ ξ : ℕ → ℝ, G ξ = G (ext fun i : ↥(range j) => ξ i) := fun ξ =>
    hdep _ _ fun s hs => by
      show ξ s = ext (fun i : ↥(range j) => ξ i) s
      simp only [ext, Finset.mem_range.2 hs, dite_true]
  let ev : (↥({j} : Finset ℕ) → ℝ) → ℝ := fun y => y ⟨j, Finset.mem_singleton_self j⟩
  have hev : Measurable ev := measurable_pi_apply _
  have h2 := h1.comp (hG.comp hext) (hφ.comp hev)
  have e1 : (fun ξ : ℕ → ℝ => G ξ) = (G ∘ ext) ∘ fun ξ (i : ↥(range j)) => ξ i := funext fun ξ => hGe ξ
  have e2 : (fun ξ : ℕ → ℝ => φ (ξ j)) = (φ ∘ ev) ∘ fun ξ (i : ↥({j} : Finset ℕ)) => ξ i := rfl
  have hm1 : Measurable fun (ξ : ℕ → ℝ) (i : ↥(range j)) => ξ (i : ℕ) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hm2 : Measurable fun (ξ : ℕ → ℝ) (i : ↥({j} : Finset ℕ)) => ξ (i : ℕ) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have key := h2.integral_mul_eq_mul_integral ((hG.comp hext).comp hm1).aestronglyMeasurable
    ((hφ.comp hev).comp hm2).aestronglyMeasurable
  have e3 : (fun ξ => G ξ * φ (ξ j)) = ((G ∘ ext) ∘ fun ξ (i : ↥(range j)) => ξ i) *
      ((φ ∘ ev) ∘ fun ξ (i : ↥({j} : Finset ℕ)) => ξ i) := by
    rw [← e1, ← e2]; rfl
  rw [e3, key, ← e1, ← e2, integral_gInf_eval j hφ]

lemma integral_sq_gauss : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have h0 : ∫ t : ℝ, id t ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  rw [variance_id_gaussianReal, h0] at hv
  simpa using hv.symm

/-- An odd function has mean zero under `N(0,1)`. -/
lemma integral_odd_gauss {φ : ℝ → ℝ} (hm : Measurable φ) (hφ : ∀ x, φ (-x) = -φ x) :
    ∫ x, φ x ∂gaussianReal 0 1 = 0 := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => -x) measurable_neg.aemeasurable
    (f := φ) hm.aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at h
  simp only [hφ, integral_neg] at h
  linarith

end Gauss

/-! ### The random walk `U` -/

section Walk

open ProbabilityTheory

variable (w h : ℝ → ℝ) (τ : ℝ)

/-- `U_0 = ξ_0`, `U_i = √τ (ξ_1 + ⋯ + ξ_i)`. -/
def Uof (ξ : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then ξ 0 else √τ * ∑ t ∈ Icc 1 i, ξ t

lemma Dq_Uof (ξ : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) : Dq (Uof τ ξ) j = √τ * ξ j := by
  unfold Dq Uof
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have : j = 1 := by omega
    subst this; simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    ring

lemma Mq_Uof (ξ : ℕ → ℝ) : ∀ j, Mq w h τ (Uof τ ξ) j = Mch w h τ j ξ
  | 0 => rfl
  | 1 => by simp [Mq, Mch, Uof]
  | j + 2 => by
      simp only [Mq, Mch, Mq_Uof ξ (j + 1), Dq_Uof τ ξ (by omega : 1 ≤ j + 1)]

lemma Fq_Uof_succ (ξ : ℕ → ℝ) (j : ℕ) :
    Fq w h τ (Uof τ ξ) (j + 1) = w (Mch w h τ (j + 1) ξ) * h (√τ * ξ (j + 1)) := by
  simp only [Fq, Mq_Uof, Dq_Uof τ ξ (by omega : 1 ≤ j + 1)]

lemma Fq_Uof_zero (ξ : ℕ → ℝ) : Fq w h τ (Uof τ ξ) 0 = √τ * ξ 0 := by simp [Fq, Uof]

/-- `M_j` depends on `ξ_0, …, ξ_{j−1}` only. -/
lemma Mch_congr {ξ ξ' : ℕ → ℝ} : ∀ {j : ℕ}, (∀ s < j, ξ s = ξ' s) → Mch w h τ j ξ = Mch w h τ j ξ'
  | 0, _ => rfl
  | 1, hξ => by simp [Mch, hξ 0 one_pos]
  | j + 2, hξ => by
      have ih := Mch_congr (j := j + 1) fun s hs => hξ s (by omega)
      simp only [Mch, ih, hξ (j + 1) (by omega)]

lemma measurable_Mch (hw : Measurable w) (hh : Measurable h) : ∀ j, Measurable (Mch w h τ j)
  | 0 => measurable_const
  | 1 => (measurable_pi_apply 0).const_mul _
  | j + 2 => by
      have ih := measurable_Mch hw hh (j + 1)
      exact ih.add ((hw.comp ih).mul (hh.comp ((measurable_pi_apply _).const_mul _)))

/-- The covariance of the walk: `C_U(i,j) = (min(i,j) + 1) τ`. -/
def CUm (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j => (((min (i : ℕ) j : ℕ) : ℝ) + 1) * τ

/-- `A(i,t) = √τ 1{t ≤ i}`, with `AAᵀ = C_U`. -/
def Awalk (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i t => if t ≤ i then √τ else 0

lemma sum_fin_le {K : ℕ} (g : ℕ → ℝ) {m : ℕ} (hm : m < K) :
    ∑ t : Fin K, (if (t : ℕ) ≤ m then g t else 0) = ∑ t ∈ range (m + 1), g t := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t ≤ m then g t else 0), ← Finset.sum_filter]
  congr 1
  ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma Awalk_mul (hτ : 0 ≤ τ) (K : ℕ) : Awalk τ K * (Awalk τ K)ᵀ = CUm τ K := by
  ext i j
  simp only [Awalk, CUm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have e : ∀ t : Fin K, (if t ≤ i then √τ else 0) * (if t ≤ j then √τ else 0) =
      if (t : ℕ) ≤ min (i : ℕ) j then τ else 0 := fun t => by
    have h1 : t ≤ i ↔ (t : ℕ) ≤ i := Iff.rfl
    have h2 : t ≤ j ↔ (t : ℕ) ≤ j := Iff.rfl
    simp only [h1, h2, le_min_iff]
    split_ifs <;> simp_all [Real.mul_self_sqrt hτ]
  simp only [e]
  rw [sum_fin_le (fun _ => τ) (lt_of_le_of_lt (min_le_left _ _) i.2)]
  simp

lemma sum_range_shift (ξ : ℕ → ℝ) : ∀ m : ℕ, ∑ t ∈ range m, ξ (t + 1) = ∑ s ∈ Icc 1 m, ξ s
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, sum_range_shift ξ m, Finset.sum_Icc_succ_top (by omega)]

lemma gInf_map_shift (K : ℕ) :
    (gInf ℕ).map (fun ξ (t : Fin K) => ξ ((t : ℕ) + 1)) = gaussV (E := Fin K) 1 := by
  have hI := gInf_iIndep.precomp (g := fun t : Fin K => (t : ℕ) + 1) (fun a b hab => by
    simpa [Fin.ext_iff] using hab)
  have := hI.map_fun_eq_infinitePi_map (fun t => measurable_pi_apply _)
  rw [this]
  simp_rw [gInf_map_eval]
  rw [Measure.infinitePi_eq_pi]

lemma gInf_map_pair (K : ℕ) :
    (gInf ℕ).map (fun ξ => (ξ 0, fun t : Fin K => ξ ((t : ℕ) + 1))) =
      (gaussianReal 0 1).prod (gaussV (E := Fin K) 1) := by
  have hd : Disjoint ({0} : Finset ℕ) (Icc 1 K) := by simp
  have h1 := gInf_iIndep.indepFun_finset {0} (Icc 1 K) hd (fun i => measurable_pi_apply i)
  let e0 : (↥({0} : Finset ℕ) → ℝ) → ℝ := fun y => y ⟨0, Finset.mem_singleton_self 0⟩
  let e1 : (↥(Icc 1 K) → ℝ) → Fin K → ℝ := fun y t => y ⟨(t : ℕ) + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have he0 : Measurable e0 := measurable_pi_apply _
  have he1 : Measurable e1 := measurable_pi_iff.2 fun t => measurable_pi_apply _
  have h2 := h1.comp he0 he1
  have hX : IndepFun (fun ξ : ℕ → ℝ => ξ 0) (fun ξ (t : Fin K) => ξ ((t : ℕ) + 1)) (gInf ℕ) := h2
  rw [hX.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.2 fun t => measurable_pi_apply _).aemeasurable, gInf_map_eval 0, gInf_map_shift]

lemma Uof_cons (K : ℕ) (ξ : ℕ → ℝ) :
    (fun i : Fin (K + 1) => Uof τ ξ i) =
      Fin.cons (ξ 0) (Awalk τ K *ᵥ fun t : Fin K => ξ ((t : ℕ) + 1)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Uof]
  · simp only [Fin.cons_succ, Fin.val_succ, Uof, Nat.succ_ne_zero, if_false, Matrix.mulVec, dotProduct,
      Awalk, Matrix.of_apply, ite_mul, zero_mul]
    rw [show (∑ x : Fin K, if x ≤ i then √τ * ξ (↑x + 1) else 0) =
        ∑ x : Fin K, if (x : ℕ) ≤ i then √τ * ξ (↑x + 1) else 0 from
        Finset.sum_congr rfl fun x _ => rfl,
      sum_fin_le (fun t => √τ * ξ (t + 1)) i.2, ← Finset.mul_sum, sum_range_shift]

/-- **The law of `(U_0, …, U_K)`** is `lawU C_U`. -/
lemma lawU_eq (hτ : 0 ≤ τ) (K : ℕ) :
    (gInf ℕ).map (fun ξ (i : Fin (K + 1)) => Uof τ ξ i) = lawU (CUm τ K) := by
  have hpsd : (CUm τ K).PosSemidef := by
    rw [← Awalk_mul τ hτ K]
    simpa using Matrix.posSemidef_self_mul_conjTranspose (Awalk τ K)
  have hA := gaussCov_eq_map_of_mul_transpose hpsd (Awalk τ K) (Awalk_mul τ hτ K)
  have hlin : Measurable fun g : Fin K → ℝ => Awalk τ K *ᵥ g :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hcons : Measurable fun x : ℝ × (Fin K → ℝ) => (Fin.cons x.1 x.2 : Fin (K + 1) → ℝ) :=
    measurable_pi_iff.2 fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd
  unfold lawU
  rw [← hA, ← Measure.map_id (μ := gaussianReal 0 1), Measure.map_prod_map _ _ measurable_id hlin,
    Measure.map_map hcons (measurable_id.prodMap hlin), ← gInf_map_pair K,
    Measure.map_map ((hcons.comp (measurable_id.prodMap hlin)))
      ((measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun t => measurable_pi_apply _))]
  congr 1
  funext ξ
  rw [Uof_cons]
  rfl

end Walk

/-! ### Regularity of the nonlinearities -/

section Reg

/-- A product of bounded Lipschitz functions is Lipschitz. -/
lemma lip_mul {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ} {a b : ℝ≥0} {A B : ℝ} (hf : LipschitzWith a f)
    (hg : LipschitzWith b g) (hfb : ∀ x, |f x| ≤ A) (hgb : ∀ x, |g x| ≤ B) :
    ∃ c, LipschitzWith c fun x => f x * g x := by
  refine ⟨Real.toNNReal (max A 0 * b + max B 0 * a), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  have hd := dist_nonneg (x := x) (y := y)
  calc |f x * g x - f y * g y| ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
        rw [e, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ max A 0 * (b * dist x y) + max B 0 * (a * dist x y) := by
        gcongr
        · exact (hfb x).trans (le_max_left _ _)
        · exact (hgb y).trans (le_max_left _ _)
    _ = _ := by ring

variable {w h : ℝ → ℝ} {τ : ℝ} {cw ch : ℝ≥0} {Cw Ch : ℝ}

lemma lip_Dq {E : Type*} [PseudoMetricSpace E] {V : E → ℕ → ℝ} (hV : ∀ s, LipschitzWith 1 fun x => V x s) (j : ℕ) :
    LipschitzWith 2 fun x => Dq (V x) j := by
  unfold Dq
  by_cases hj : j ≤ 1
  · simp only [hj, if_true]; exact (hV j).weaken (by norm_num)
  · simp only [hj, if_false]
    have := (hV j).sub (hV (j - 1))
    norm_num at this; exact this

lemma lip_Mq {E : Type*} [PseudoMetricSpace E] {V : E → ℕ → ℝ} (hV : ∀ s, LipschitzWith 1 fun x => V x s)
    (hw : LipschitzWith cw w) (hwb : ∀ x, |w x| ≤ Cw) (hh : LipschitzWith ch h) (hhb : ∀ x, |h x| ≤ Ch) :
    ∀ j, ∃ c, LipschitzWith c fun x => Mq w h τ (V x) (j + 1)
  | 0 => ⟨Real.toNNReal √τ, by
      simp only [Mq]
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      have := (hV 0).dist_le_mul x y
      rw [Real.dist_eq] at this
      simp only [NNReal.coe_one, one_mul] at this
      exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)⟩
  | j + 1 => by
      obtain ⟨c, hc⟩ := lip_Mq hV hw hwb hh hhb j
      obtain ⟨c', hc'⟩ := lip_mul (hw.comp hc) (hh.comp (lip_Dq hV (j + 1))) (fun x => hwb _) (fun x => hhb _)
      exact ⟨_, hc.add hc'⟩

lemma lip_Fq {E : Type*} [PseudoMetricSpace E] {V : E → ℕ → ℝ} (hV : ∀ s, LipschitzWith 1 fun x => V x s)
    (hw : LipschitzWith cw w) (hwb : ∀ x, |w x| ≤ Cw) (hh : LipschitzWith ch h) (hhb : ∀ x, |h x| ≤ Ch) :
    ∀ j, ∃ c, LipschitzWith c fun x => Fq w h τ (V x) j
  | 0 => ⟨Real.toNNReal √τ, by
      simp only [Fq]
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      have := (hV 0).dist_le_mul x y
      rw [Real.dist_eq] at this
      simp only [NNReal.coe_one, one_mul] at this
      exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)⟩
  | j + 1 => by
      obtain ⟨c, hc⟩ := lip_Mq (τ := τ) hV hw hwb hh hhb j
      exact lip_mul (hw.comp hc) (hh.comp (lip_Dq hV (j + 1))) (fun x => hwb _) (fun x => hhb _)

lemma lip_extF (j s : ℕ) : LipschitzWith 1 fun x : Fin (j + 1) → ℝ => extF x s := by
  unfold extF
  by_cases hs : s < j + 1
  · simp only [hs, dite_true]; exact LipschitzWith.eval (α := fun _ : Fin (j + 1) => ℝ) ⟨s, hs⟩
  · simp only [hs, dite_false]; exact LipschitzWith.const' 0

lemma lip_Fj (hw : LipschitzWith cw w) (hwb : ∀ x, |w x| ≤ Cw) (hh : LipschitzWith ch h) (hhb : ∀ x, |h x| ≤ Ch)
    (j : ℕ) : ∃ c, LipschitzWith c (Fj w h τ j) :=
  lip_Fq (lip_extF j) hw hwb hh hhb j

end Reg

/-! ### The truncation `h_T` and the linear maps `G_j` -/

section HT

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [e] at h
  convert h using 1
  rw [← Real.cosh_sq_sub_sinh_sq x]; ring

variable {T : ℝ}

lemma hasDerivAt_hT (hT0 : T ≠ 0) (x : ℝ) : HasDerivAt (hT T) (1 / Real.cosh (x / T) ^ 2) x := by
  have h1 : HasDerivAt (fun y => y / T) (1 / T) x := (hasDerivAt_id x).div_const T
  have h2 := ((hasDerivAt_tanh (x / T)).comp x h1).const_mul T
  have e : hT T = fun y => T * (Real.tanh ∘ fun y => y / T) y := rfl
  rw [e]; convert h2 using 1; field_simp

lemma deriv_hT (hT0 : T ≠ 0) (x : ℝ) : deriv (hT T) x = 1 / Real.cosh (x / T) ^ 2 := (hasDerivAt_hT hT0 x).deriv

lemma deriv_hT_mem (hT0 : T ≠ 0) (x : ℝ) : 0 ≤ deriv (hT T) x ∧ deriv (hT T) x ≤ 1 := by
  rw [deriv_hT hT0]
  have := Real.one_le_cosh (x / T)
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; nlinarith

lemma hT_lip (hT0 : T ≠ 0) : LipschitzWith 1 (hT T) :=
  lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_hT hT0 x).differentiableAt) fun x => by
    have := deriv_hT_mem hT0 x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg this.1]; simpa using this.2

lemma hT_odd (x : ℝ) : hT T (-x) = -hT T x := by simp [hT, neg_div, Real.tanh_neg]

lemma hT_bound (hT0 : 0 < T) (x : ℝ) : |hT T x| ≤ T := by
  unfold hT; rw [abs_mul, abs_of_pos hT0]
  exact mul_le_of_le_one_right hT0.le (Real.abs_tanh_lt_one _).le

lemma continuous_hT (hT0 : T ≠ 0) : Continuous (hT T) := (hT_lip hT0).continuous

end HT

section Glin

variable (α : ℝ) (w h : ℝ → ℝ) (τ : ℝ)

/-- `G_j` as a continuous linear map. -/
def Gcl (j : ℕ) : (Fin (j + 1) → ℝ) →L[ℝ] ℝ := ∑ i : Fin (j + 1), (-cch α w h τ i) • ContinuousLinearMap.proj i

lemma Gj_eq (j : ℕ) : Gj α w h τ j = ⇑(Gcl α w h τ j) := by
  funext x; simp [Gj, Gcl, Finset.sum_neg_distrib]

lemma lip_Gj (j : ℕ) : ∃ c, LipschitzWith c (Gj α w h τ j) := by
  rw [Gj_eq]; exact ⟨_, (Gcl α w h τ j).lipschitz⟩

lemma fderiv_Gj (j : ℕ) (x : Fin (j + 1) → ℝ) (s : Fin (j + 1)) :
    fderiv ℝ (Gj α w h τ j) x (Pi.single s 1) = -cch α w h τ s := by
  rw [Gj_eq, ContinuousLinearMap.fderiv]
  simp [Gcl, Pi.single_apply]

lemma Fj_zero : Fj w h τ 0 = fun x => √τ * x 0 := by
  funext x; simp [Fj, Fq, extF]

lemma fderiv_Fj_zero (x : Fin 1 → ℝ) (s : Fin 1) : fderiv ℝ (Fj w h τ 0) x (Pi.single s 1) = √τ := by
  have e : Fj w h τ 0 = ⇑(√τ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) := by
    rw [Fj_zero]; funext x; simp
  rw [e, ContinuousLinearMap.fderiv, Subsingleton.elim s 0]
  simp

end Glin

/-! ### The state-evolution equations -/

section SE

open ProbabilityTheory

variable {w h : ℝ → ℝ} {τ : ℝ}

lemma Uof_congr {ξ ξ' : ℕ → ℝ} {s : ℕ} (hξ : ∀ t ≤ s, ξ t = ξ' t) : Uof τ ξ s = Uof τ ξ' s := by
  unfold Uof; split_ifs
  · exact hξ 0 (Nat.zero_le _)
  · congr 1; exact Finset.sum_congr rfl fun t ht => hξ t (Finset.mem_Icc.1 ht).2

lemma FqU_congr {ξ ξ' : ℕ → ℝ} {i : ℕ} (hξ : ∀ t ≤ i, ξ t = ξ' t) :
    Fq w h τ (Uof τ ξ) i = Fq w h τ (Uof τ ξ') i :=
  Fq_congr w h τ fun s hs => Uof_congr fun t ht => hξ t (ht.trans hs)

lemma measurable_Uof (i : ℕ) : Measurable fun ξ : ℕ → ℝ => Uof τ ξ i := by
  unfold Uof; split_ifs
  · exact measurable_pi_apply 0
  · exact (Finset.measurable_sum _ fun t _ => measurable_pi_apply t).const_mul _

lemma measurable_FqU (hw : Measurable w) (hh : Measurable h) :
    ∀ i, Measurable fun ξ : ℕ → ℝ => Fq w h τ (Uof τ ξ) i
  | 0 => by simp_rw [Fq_Uof_zero]; exact (measurable_pi_apply 0).const_mul _
  | i + 1 => by
      simp_rw [Fq_Uof_succ]
      exact (hw.comp (measurable_Mch w h τ hw hh _)).mul (hh.comp ((measurable_pi_apply _).const_mul _))

lemma Fj_rs {K j : ℕ} (hj : j < K + 1) (ξ : ℕ → ℝ) :
    Fj w h τ j (rs j fun i : Fin (K + 1) => Uof τ ξ i) = Fq w h τ (Uof τ ξ) j := by
  unfold Fj
  refine Fq_congr w h τ fun s hs => ?_
  simp only [extF, rs, show s < j + 1 by omega, show s < K + 1 by omega, dite_true]

lemma measurable_UofK (K : ℕ) : Measurable fun ξ : ℕ → ℝ => fun i : Fin (K + 1) => Uof τ ξ i :=
  measurable_pi_iff.2 fun i => measurable_Uof i

/-- Integrals against `lawU C_U` are integrals over the walk. -/
lemma integral_lawU (hτ : 0 ≤ τ) (K : ℕ) {Φ : (Fin (K + 1) → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ x, Φ x ∂lawU (CUm τ K) = ∫ ξ, Φ (fun i : Fin (K + 1) => Uof τ ξ i) ∂gInf ℕ := by
  rw [← lawU_eq τ hτ K, integral_map (measurable_UofK K).aemeasurable hΦ.aestronglyMeasurable]

lemma integral_h_zero (hh : Measurable h) (hodd : ∀ x, h (-x) = -h x) :
    ∫ x, h (√τ * x) ∂gaussianReal 0 1 = 0 :=
  integral_odd_gauss (hh.comp (measurable_id.const_mul _)) fun x => by rw [mul_neg, hodd]

lemma EFF_lt (hw : Measurable w) (hh : Measurable h) (hodd : ∀ x, h (-x) = -h x) {i j : ℕ} (hij : i < j) :
    ∫ ξ, Fq w h τ (Uof τ ξ) i * Fq w h τ (Uof τ ξ) j ∂gInf ℕ = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp_rw [Fq_Uof_succ w h τ _ j, ← mul_assoc]
  rw [gInf_indep (j + 1) (G := fun ξ => Fq w h τ (Uof τ ξ) i * w (Mch w h τ (j + 1) ξ))
    (φ := fun x => h (√τ * x)) ((measurable_FqU hw hh i).mul (hw.comp (measurable_Mch w h τ hw hh _)))
    (fun ξ ξ' hξ => by
      rw [FqU_congr (ξ' := ξ') fun t ht => hξ t (by omega), Mch_congr w h τ hξ])
    (hh.comp (measurable_id.const_mul _)), integral_h_zero hh hodd, mul_zero]

lemma EFF_eq (hw : Measurable w) (hh : Measurable h) (hτ : 0 ≤ τ) (i : ℕ) :
    ∫ ξ, Fq w h τ (Uof τ ξ) i * Fq w h τ (Uof τ ξ) i ∂gInf ℕ = ach w h τ i := by
  rcases i with _ | i
  · simp_rw [Fq_Uof_zero]
    have e : ∀ ξ : ℕ → ℝ, √τ * ξ 0 * (√τ * ξ 0) = τ * ξ 0 ^ 2 := fun ξ => by
      rw [show √τ * ξ 0 * (√τ * ξ 0) = (√τ * √τ) * ξ 0 ^ 2 by ring, Real.mul_self_sqrt hτ]
    simp_rw [e]
    rw [integral_const_mul, integral_gInf_eval 0 (φ := fun x => x ^ 2) (by fun_prop), integral_sq_gauss]
    simp [ach]
  · simp_rw [Fq_Uof_succ]
    have e : ∀ ξ : ℕ → ℝ, w (Mch w h τ (i + 1) ξ) * h (√τ * ξ (i + 1)) * (w (Mch w h τ (i + 1) ξ) *
        h (√τ * ξ (i + 1))) = w (Mch w h τ (i + 1) ξ) ^ 2 * h (√τ * ξ (i + 1)) ^ 2 := fun ξ => by ring
    simp_rw [e]
    rw [gInf_indep (i + 1) (G := fun ξ => w (Mch w h τ (i + 1) ξ) ^ 2) (φ := fun x => h (√τ * x) ^ 2)
      ((hw.comp (measurable_Mch w h τ hw hh _)).pow_const 2)
      (fun ξ ξ' hξ => by rw [Mch_congr w h τ hξ]) ((hh.comp (measurable_id.const_mul _)).pow_const 2)]
    simp [ach, mul_comm]

lemma EFF (hw : Measurable w) (hh : Measurable h) (hodd : ∀ x, h (-x) = -h x) (hτ : 0 ≤ τ) (i j : ℕ) :
    ∫ ξ, Fq w h τ (Uof τ ξ) i * Fq w h τ (Uof τ ξ) j ∂gInf ℕ = if i = j then ach w h τ i else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [EFF_lt hw hh hodd hij, if_neg hij.ne]
  · rw [EFF_eq hw hh hτ, if_pos rfl]
  · simp_rw [mul_comm (Fq w h τ (Uof τ _) i)]
    rw [EFF_lt hw hh hodd hij, if_neg hij.ne']

/-- **The `C_Y` equation.** -/
lemma CY_eq (hw : Measurable w) (hh : Measurable h) (hodd : ∀ x, h (-x) = -h x) (hτ : 0 ≤ τ) {K : ℕ}
    (hF : ∀ j, Continuous (Fj w h τ j)) (i j : Fin K) :
    Matrix.diagonal (fun j : Fin K => ach w h τ j) i j =
      ∫ x, Fj w h τ i (rs i x) * Fj w h τ j (rs j x) ∂lawU (CUm τ K) := by
  have hrs : ∀ l, Continuous fun x : Fin (K + 1) → ℝ => rs l x := fun l =>
    continuous_pi fun s => by unfold rs; split_ifs <;> fun_prop
  rw [integral_lawU hτ K (Φ := fun x => Fj w h τ i (rs i x) * Fj w h τ j (rs j x))
    (((hF i).comp (hrs i)).mul ((hF j).comp (hrs j))).measurable]
  simp_rw [Fj_rs (by omega : (i : ℕ) < K + 1), Fj_rs (by omega : (j : ℕ) < K + 1)]
  rw [EFF hw hh hodd hτ, Matrix.diagonal_apply]
  simp [Fin.ext_iff]

lemma Gj_rs (α : ℝ) {K : ℕ} (i : Fin K) (x : Fin K → ℝ) :
    Gj α w h τ i (rs i x) = -∑ t : Fin K, if (t : ℕ) ≤ i then cch α w h τ t * x t else 0 := by
  let g : ℕ → ℝ := fun t => if ht : t < K then cch α w h τ t * x ⟨t, ht⟩ else 0
  have e1 : ∑ t : Fin (i + 1), cch α w h τ t * rs i x t = ∑ t ∈ range (i + 1), g t := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [g, rs, mul_dite, mul_zero]
  have e2 : (∑ t : Fin K, if (t : ℕ) ≤ i then cch α w h τ t * x t else 0) =
      ∑ t : Fin K, if (t : ℕ) ≤ i then g t else 0 :=
    Finset.sum_congr rfl fun t _ => by simp [g, t.2]
  rw [Gj, e1, e2, sum_fin_le g i.2]

lemma gaussCov_diag {K : ℕ} {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) :
    gaussCov (Matrix.diagonal a) = (gaussV (E := Fin K) 1).map fun z => Matrix.diagonal (fun j => √(a j)) *ᵥ z := by
  refine (gaussCov_eq_map_of_mul_transpose (Matrix.PosSemidef.diagonal fun j => ha j) _ ?_).symm
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1; funext j; exact Real.mul_self_sqrt (ha j)

/-- **The `C_U` equation.** -/
lemma CU_eq {α : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) {K : ℕ} (ha : ∀ j < K, 0 < ach w h τ j) (i j : Fin K) :
    CUm τ K i j = α * ∫ x, Gj α w h τ i (rs i x) * Gj α w h τ j (rs j x)
      ∂gaussCov (Matrix.diagonal fun j : Fin K => ach w h τ j) := by
  have ha' : ∀ j : Fin K, 0 ≤ ach w h τ j := fun j => (ha j j.2).le
  rw [gaussCov_diag ha', integral_map (Continuous.matrix_mulVec continuous_const continuous_id').aemeasurable
    (by
      refine Continuous.aestronglyMeasurable ?_
      simp_rw [Gj_eq]
      have hrs : ∀ l, Continuous fun x : Fin K → ℝ => rs l x := fun l =>
        continuous_pi fun s => by unfold rs; split_ifs <;> fun_prop
      exact ((Gcl α w h τ i).continuous.comp (hrs i)).mul ((Gcl α w h τ j).continuous.comp (hrs j)))]
  simp_rw [Gj_rs, Matrix.mulVec_diagonal]
  set A : Fin K → ℝ := fun t => if (t : ℕ) ≤ i then cch α w h τ t * √(ach w h τ t) else 0
  set B : Fin K → ℝ := fun t => if (t : ℕ) ≤ j then cch α w h τ t * √(ach w h τ t) else 0
  have e : ∀ z : Fin K → ℝ, (-∑ t : Fin K, if (t : ℕ) ≤ i then cch α w h τ t * (√(ach w h τ t) * z t) else 0) *
      (-∑ t : Fin K, if (t : ℕ) ≤ j then cch α w h τ t * (√(ach w h τ t) * z t) else 0) =
      ∑ s : Fin K, ∑ t : Fin K, A s * B t * (z s * z t) := fun z => by
    rw [neg_mul_neg, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [A, B]; split_ifs <;> ring
  simp_rw [e]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (integrable_coord_mul 1 s t).const_mul _]
  simp_rw [integral_finsetSum _ fun t _ => (integrable_coord_mul 1 _ t).const_mul _, integral_const_mul,
    cov_coord]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, NNReal.coe_one, mul_one]
  have e2 : ∀ s : Fin K, A s * B s = if (s : ℕ) ≤ min (i : ℕ) j then τ / α else 0 := fun s => by
    simp only [A, B, le_min_iff]
    have hc : cch α w h τ s * √(ach w h τ s) * (cch α w h τ s * √(ach w h τ s)) = τ / α := by
      have hp := ha s s.2
      rw [show cch α w h τ s * √(ach w h τ s) * (cch α w h τ s * √(ach w h τ s)) =
        (cch α w h τ s * cch α w h τ s) * (√(ach w h τ s) * √(ach w h τ s)) by ring,
        Real.mul_self_sqrt hp.le, cch, Real.mul_self_sqrt (by positivity)]
      field_simp
    split_ifs <;> simp_all
  simp_rw [e2]
  rw [sum_fin_le (fun _ => τ / α) (lt_of_le_of_lt (min_le_left _ _) i.2)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, CUm, Matrix.of_apply]
  push_cast
  field_simp

end SE

/-! ### Expected derivatives: Rademacher under the Gaussian law -/

section Deriv

open ProbabilityTheory

lemma gInf_map_fin (m : ℕ) : (gInf ℕ).map (fun ξ (t : Fin m) => ξ t) = gaussV (E := Fin m) 1 := by
  have hI := gInf_iIndep.precomp (g := fun t : Fin m => (t : ℕ)) Fin.val_injective
  have := hI.map_fun_eq_infinitePi_map (fun t => measurable_pi_apply _)
  rw [this]
  simp_rw [gInf_map_eval]
  rw [Measure.infinitePi_eq_pi]

variable {τ : ℝ}

lemma Uof_add (ξ ξ' : ℕ → ℝ) (i : ℕ) : Uof τ (ξ + ξ') i = Uof τ ξ i + Uof τ ξ' i := by
  unfold Uof; split_ifs
  · rfl
  · simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]

lemma Uof_smul (c : ℝ) (ξ : ℕ → ℝ) (i : ℕ) : Uof τ (c • ξ) i = c * Uof τ ξ i := by
  unfold Uof; split_ifs
  · rfl
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

lemma extF_add {j : ℕ} (x y : Fin (j + 1) → ℝ) : extF (x + y) = extF x + extF y := by
  funext s; simp only [extF, Pi.add_apply]; split_ifs <;> simp

lemma extF_smul {j : ℕ} (c : ℝ) (x : Fin (j + 1) → ℝ) : extF (c • x) = c • extF x := by
  funext s; simp only [extF, Pi.smul_apply]; split_ifs <;> simp

/-- The walk map `η ↦ (U_0, …, U_j)` on `ℝ^{j+1}`. -/
def Lw (τ : ℝ) (j : ℕ) : (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin (j + 1) → ℝ) where
  toFun η i := Uof τ (extF η) i
  map_add' x y := by funext i; simp [extF_add, Uof_add]
  map_smul' c x := by funext i; simp [extF_smul, Uof_smul]

lemma Lw_injective (hτ : 0 < τ) (j : ℕ) : Function.Injective (Lw τ j) := by
  intro x y hxy
  have hv : ∀ i : Fin (j + 1), Uof τ (extF x) i = Uof τ (extF y) i := fun i => congrFun hxy i
  have hv' : ∀ s ≤ j, Uof τ (extF x) s = Uof τ (extF y) s := fun s hs => hv ⟨s, by omega⟩
  funext t
  have ex : x t = extF x t := by rw [extF, dif_pos t.2]
  have ey : y t = extF y t := by rw [extF, dif_pos t.2]
  rw [ex, ey]
  by_cases ht : (t : ℕ) = 0
  · have := hv' 0 (Nat.zero_le _)
    simpa [Uof, ht] using this
  · have h1 := Dq_Uof τ (extF x) (j := t) (by omega)
    have h2 := Dq_Uof τ (extF y) (j := t) (by omega)
    rw [Dq_congr (v' := Uof τ (extF y)) fun s hs => hv' s (hs.trans (by omega)), h2] at h1
    have hs : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
    exact (mul_left_cancel₀ hs h1).symm

/-- `Lw` as a continuous linear equivalence. -/
def Lwe (hτ : 0 < τ) (j : ℕ) : (Fin (j + 1) → ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ) :=
  (LinearEquiv.ofInjectiveEndo (Lw τ j) (Lw_injective hτ j)).toContinuousLinearEquiv

lemma Lwe_apply (hτ : 0 < τ) (j : ℕ) (η : Fin (j + 1) → ℝ) : Lwe hτ j η = Lw τ j η := rfl

lemma rs_Uof_eq {K j : ℕ} (hτ : 0 < τ) (hj : j < K + 1) (ξ : ℕ → ℝ) :
    rs j (fun i : Fin (K + 1) => Uof τ ξ i) = Lwe hτ j (fun t : Fin (j + 1) => ξ t) := by
  funext i
  rw [Lwe_apply]
  show _ = Uof τ (extF fun t : Fin (j + 1) => ξ t) i
  simp only [rs, show (i : ℕ) < K + 1 by omega, dite_true]
  exact Uof_congr fun t ht => by simp [extF, show t < j + 1 by omega]

/-- **Rademacher under the walk law**: a Lipschitz function is differentiable at almost every point of the walk. -/
lemma ae_diff_walk {K j : ℕ} (hτ : 0 < τ) (hj : j < K + 1) {F : (Fin (j + 1) → ℝ) → ℝ} {c : ℝ≥0}
    (hF : LipschitzWith c F) :
    ∀ᵐ ξ ∂gInf ℕ, DifferentiableAt ℝ F (rs j fun i : Fin (K + 1) => Uof τ ξ i) := by
  set L := Lwe hτ j
  have hFL : LipschitzWith (c * ‖(L : (Fin (j + 1) → ℝ) →L[ℝ] (Fin (j + 1) → ℝ))‖₊) (F ∘ L) :=
    hF.comp (L : (Fin (j + 1) → ℝ) →L[ℝ] (Fin (j + 1) → ℝ)).lipschitz
  have h1 : ∀ᵐ η ∂(volume : Measure (Fin (j + 1) → ℝ)), DifferentiableAt ℝ (F ∘ L) η :=
    hFL.ae_differentiableAt
  have h2 : ∀ᵐ η ∂gaussV (E := Fin (j + 1)) 1, DifferentiableAt ℝ (F ∘ L) η := (gaussV_ac_fin _).ae_le h1
  rw [← gInf_map_fin] at h2
  have h3 := ae_of_ae_map (measurable_pi_iff.2 fun t => measurable_pi_apply _).aemeasurable h2
  filter_upwards [h3] with ξ hξ
  rw [rs_Uof_eq hτ hj]
  have e : F = (F ∘ L) ∘ L.symm := funext fun z => by simp
  rw [e]
  refine DifferentiableAt.comp _ ?_ L.symm.differentiableAt
  rw [show L.symm (Lwe hτ j fun t : Fin (j + 1) => ξ t) = fun t : Fin (j + 1) => ξ t from L.symm_apply_apply _]
  exact hξ

/-- **Differentiation under the integral**: for a Lipschitz `F` differentiable at almost every `V ξ`, the expected
directional derivative is the derivative of the expected shifted value. -/
lemma hasDerivAt_int_shift {m : ℕ} {F : (Fin m → ℝ) → ℝ} {c : ℝ≥0} (hF : LipschitzWith c F)
    {V : (ℕ → ℝ) → Fin m → ℝ} (hV : Measurable V) (hd : ∀ᵐ ξ ∂gInf ℕ, DifferentiableAt ℝ F (V ξ))
    (hint : Integrable (fun ξ => F (V ξ)) (gInf ℕ)) (e : Fin m → ℝ) :
    HasDerivAt (fun ε : ℝ => ∫ ξ, F (V ξ + ε • e) ∂gInf ℕ) (∫ ξ, fderiv ℝ F (V ξ) e ∂gInf ℕ) 0 := by
  have hFc := hF.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => c * ‖e‖) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun ε => ?_) ?_ ?_ (ae_of_all _ fun ξ => ?_) (integrable_const _)
    ?_).2
  · exact (hFc.measurable.comp (hV.add measurable_const)).aestronglyMeasurable
  · simpa only [zero_smul, add_zero] using hint
  · exact ((measurable_fderiv_apply_const ℝ F e).comp hV).aestronglyMeasurable
  · refine LipschitzOnWith.mono (LipschitzWith.lipschitzOnWith ?_) (Set.subset_univ _)
    refine LipschitzWith.of_dist_le_mul fun ε ε' => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity)]
    refine (hF.dist_le_mul _ _).trans (le_of_eq ?_)
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq, Real.norm_eq_abs]; ring
  · filter_upwards [hd] with ξ hξ
    have hγ : HasDerivAt (fun ε : ℝ => V ξ + ε • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (V ξ)
    exact hξ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)

end Deriv

/-! ### The Onsager coefficients -/

section Onsager

open ProbabilityTheory

variable {w h : ℝ → ℝ} {τ : ℝ}

/-- The direction `ζ_s` of the noise with `U(ζ_s) = e_s`. -/
def zeta (τ : ℝ) (s : ℕ) : ℕ → ℝ :=
  if s = 0 then Pi.single 0 1 else fun t => (√τ)⁻¹ * ((if t = s then 1 else 0) - (if t = s + 1 then 1 else 0))

lemma Uof_zeta (hτ : 0 < τ) (s t : ℕ) : Uof τ (zeta τ s) t = if t = s then 1 else 0 := by
  have hs : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  unfold Uof zeta
  by_cases hs0 : s = 0
  · subst hs0
    by_cases ht : t = 0
    · simp [ht]
    · rw [if_neg ht, if_pos rfl, if_neg ht]
      rw [Finset.sum_eq_zero fun u hu => by
        rw [Pi.single_apply, if_neg (by have := (Finset.mem_Icc.1 hu).1; omega)]]
      simp
  · rw [if_neg hs0]
    by_cases ht : t = 0
    · simp [ht, Ne.symm hs0]
    · rw [if_neg ht, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_Icc]
      split_ifs <;> (try norm_num) <;> omega

lemma rs_shift {K j : ℕ} (hτ : 0 < τ) (hj : j < K + 1) (ξ : ℕ → ℝ) (s : Fin (j + 1)) (ε : ℝ) :
    (rs j fun i : Fin (K + 1) => Uof τ ξ i) + ε • Pi.single s 1 =
      rs j fun i : Fin (K + 1) => Uof τ (ξ + ε • zeta τ s) i := by
  funext i
  simp only [rs, show (i : ℕ) < K + 1 by omega, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Uof_add,
    Uof_smul, Uof_zeta hτ, Pi.single_apply, Fin.ext_iff]

lemma continuous_Mch (hw : Continuous w) (hh : Continuous h) : ∀ j, Continuous (Mch w h τ j)
  | 0 => continuous_const
  | 1 => by
      show Continuous fun ξ : ℕ → ℝ => √τ * ξ 0
      exact continuous_const.mul (continuous_apply 0)
  | j + 2 => by
      have ih := continuous_Mch hw hh (j + 1)
      show Continuous fun ξ => Mch w h τ (j + 1) ξ + w (Mch w h τ (j + 1) ξ) * h (√τ * ξ (j + 1))
      exact ih.add ((hw.comp ih).mul (hh.comp (continuous_const.mul (continuous_apply _))))

/-- If `A` is continuous at `0`, `B(0) = 0` and `B'(0)` exists, then `(AB)'(0) = A(0)B'(0)`. -/
lemma hasDerivAt_mul_zero {A B : ℝ → ℝ} {B' : ℝ} (hA : ContinuousAt A 0) (hB : HasDerivAt B B' 0) (hB0 : B 0 = 0) :
    HasDerivAt (fun ε => A ε * B ε) (A 0 * B') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hB ⊢
  have e : slope (fun ε => A ε * B ε) 0 = fun ε => A ε * slope B 0 ε := by
    funext ε; simp only [slope_def_field, hB0, mul_zero, sub_zero]; ring
  rw [e]
  exact (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hB

/-- `g(c) = E h(√τ ξ + c)` has derivative `E h'(√τ ξ)` at `0`. -/
lemma hasDerivAt_gh {ch : ℝ≥0} {Ch : ℝ} (hh : LipschitzWith ch h) (hhb : ∀ x, |h x| ≤ Ch)
    (hd : Differentiable ℝ h) :
    HasDerivAt (fun c => ∫ x, h (√τ * x + c) ∂gaussianReal 0 1) (∫ x, deriv h (√τ * x) ∂gaussianReal 0 1) 0 := by
  have hc := hh.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (ch : ℝ)) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun c => ?_) ?_ ?_ (ae_of_all _ fun x => ?_) (integrable_const _)
    (ae_of_all _ fun x => ?_)).2
  · exact (hc.comp ((continuous_const.mul continuous_id).add continuous_const)).aestronglyMeasurable
  · simp only [add_zero]
    exact Integrable.of_bound (hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      Ch (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hhb _)
  · exact ((measurable_deriv h).comp (measurable_id.const_mul _)).aestronglyMeasurable
  · refine LipschitzOnWith.mono (LipschitzWith.lipschitzOnWith ?_) (Set.subset_univ _)
    rw [show Real.nnabs (ch : ℝ) = ch by ext; simp]
    refine LipschitzWith.of_dist_le_mul fun c c' => ?_
    exact (hh.dist_le_mul _ _).trans (le_of_eq (by rw [dist_add_left]))
  · have := (hd (√τ * x + 0)).hasDerivAt.comp_const_add (√τ * x) 0
    simpa using this

/-- **The expected derivative of `F_j`** (`j ≥ 1`) in the direction `e_s` is `√τ ζ_s(j) · χβ_j`. -/
lemma onsager {K j : ℕ} (hτ : 0 < τ) (hj : j < K + 1) (hj1 : 1 ≤ j) {cw ch : ℝ≥0} {Cw Ch : ℝ}
    (hw : LipschitzWith cw w) (hwb : ∀ x, |w x| ≤ Cw) (hh : LipschitzWith ch h) (hhb : ∀ x, |h x| ≤ Ch)
    (hd : Differentiable ℝ h) (hodd : ∀ x, h (-x) = -h x) (s : Fin (j + 1)) :
    ∫ x, fderiv ℝ (Fj w h τ j) (rs j x) (Pi.single s 1) ∂lawU (CUm τ K) =
      (√τ * zeta τ s j) * bch w h τ j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, hc⟩ := lip_Fj (τ := τ) hw hwb hh hhb (j + 1)
  have hrs : Continuous fun x : Fin (K + 1) → ℝ => rs (j + 1) x :=
    continuous_pi fun s => by unfold rs; split_ifs <;> fun_prop
  set V : (ℕ → ℝ) → Fin (j + 2) → ℝ := fun ξ => rs (j + 1) fun i : Fin (K + 1) => Uof τ ξ i with hVdef
  have hV : Measurable V := hrs.measurable.comp (measurable_UofK K)
  rw [integral_lawU hτ.le K (Φ := fun x => fderiv ℝ (Fj w h τ (j + 1)) (rs (j + 1) x) (Pi.single s 1))
    ((measurable_fderiv_apply_const ℝ _ _).comp hrs.measurable)]
  have hwc := hw.continuous
  have hhc := hh.continuous
  have hMc := continuous_Mch (τ := τ) hwc hhc (j + 1)
  have hFV : ∀ ξ, Fj w h τ (j + 1) (V ξ) = w (Mch w h τ (j + 1) ξ) * h (√τ * ξ (j + 1)) := fun ξ => by
    simp only [V]; rw [Fj_rs hj, Fq_Uof_succ]
  have hint : Integrable (fun ξ => Fj w h τ (j + 1) (V ξ)) (gInf ℕ) := by
    simp_rw [hFV]
    refine Integrable.of_bound ?_ (Cw * Ch) (ae_of_all _ fun ξ => ?_)
    · exact ((hwc.comp hMc).mul (hhc.comp (continuous_const.mul (continuous_apply _)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hwb _) (hhb _) (abs_nonneg _) ((abs_nonneg _).trans (hwb 0))
  have hD := hasDerivAt_int_shift hc hV (ae_diff_walk hτ hj hc) hint (Pi.single s 1)
  set ζ := zeta τ s with hζ
  set κ := √τ * ζ (j + 1) with hκ
  set A : ℝ → ℝ := fun ε => ∫ ξ, w (Mch w h τ (j + 1) (ξ + ε • ζ)) ∂gInf ℕ with hA
  set g : ℝ → ℝ := fun c => ∫ x, h (√τ * x + c) ∂gaussianReal 0 1 with hg
  have hshc : ∀ ε : ℝ, Continuous fun ξ : ℕ → ℝ => w (Mch w h τ (j + 1) (ξ + ε • ζ)) := fun ε =>
    hwc.comp (hMc.comp (continuous_id.add continuous_const))
  have hΨ : (fun ε : ℝ => ∫ ξ, Fj w h τ (j + 1) (V ξ + ε • Pi.single s 1) ∂gInf ℕ) =
      fun ε => A ε * g (κ * ε) := by
    funext ε
    have e1 : ∀ ξ, Fj w h τ (j + 1) (V ξ + ε • Pi.single s 1) =
        w (Mch w h τ (j + 1) (ξ + ε • ζ)) * h (√τ * ξ (j + 1) + κ * ε) := fun ξ => by
      simp only [V]; rw [rs_shift hτ hj, Fj_rs hj, Fq_Uof_succ]
      congr 2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, κ]; ring
    simp_rw [e1]
    exact gInf_indep (j + 1) (G := fun ξ => w (Mch w h τ (j + 1) (ξ + ε • ζ)))
      (φ := fun x => h (√τ * x + κ * ε)) (hshc ε).measurable
      (fun ξ ξ' hξ => by
        rw [Mch_congr w h τ (ξ' := ξ' + ε • ζ) fun t ht => by simp [hξ t ht]])
      (hhc.comp ((continuous_const.mul continuous_id).add continuous_const)).measurable
  have hAc : ContinuousAt A 0 :=
    (continuous_of_dominated (bound := fun _ => Cw) (fun ε => (hshc ε).aestronglyMeasurable)
      (fun ε => ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hwb _) (integrable_const _)
      (ae_of_all _ fun ξ => hwc.comp (hMc.comp (continuous_const.add (continuous_id.smul continuous_const))))).continuousAt
  have hκd : HasDerivAt (fun ε : ℝ => κ * ε) κ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul κ
  have hB : HasDerivAt (fun ε => g (κ * ε)) ((∫ x, deriv h (√τ * x) ∂gaussianReal 0 1) * κ) 0 :=
    (hasDerivAt_gh hh hhb hd).comp_of_eq (h := fun ε : ℝ => κ * ε) 0 hκd (by simp)
  have hB0 : g (κ * 0) = 0 := by
    simp only [g, mul_zero, add_zero]; exact integral_h_zero hh.continuous.measurable hodd
  have h2 := hasDerivAt_mul_zero hAc hB hB0
  rw [← hΨ] at h2
  rw [hD.unique h2]
  simp only [A, zero_smul, add_zero, bch]
  ring

lemma kappa_bOn (j : ℕ) (hj1 : 1 ≤ j) (s : ℕ) (hs : s ≤ j) (hτ : 0 < τ) :
    √τ * zeta τ s j * bch w h τ j = bOn w h τ j s := by
  have hsq : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  unfold zeta bOn
  rw [if_neg (by omega : j ≠ 0)]
  by_cases hs0 : s = 0
  · subst hs0
    rw [if_pos rfl, Pi.single_apply, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg hs0]
    simp only [← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
    split_ifs <;> first | (exfalso; omega) | ring_nf

/-- **The `b` equation** of `AmpSEFact`. -/
lemma b_eq {K j : ℕ} (hτ : 0 < τ) (hj : j < K + 1) {cw ch : ℝ≥0} {Cw Ch : ℝ}
    (hw : LipschitzWith cw w) (hwb : ∀ x, |w x| ≤ Cw) (hh : LipschitzWith ch h) (hhb : ∀ x, |h x| ≤ Ch)
    (hd : Differentiable ℝ h) (hodd : ∀ x, h (-x) = -h x) (s : Fin (j + 1)) :
    bOn w h τ j s = ∫ x, fderiv ℝ (Fj w h τ j) (rs j x) (Pi.single s 1) ∂lawU (CUm τ K) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have : ∀ x : Fin (K + 1) → ℝ, fderiv ℝ (Fj w h τ 0) (rs 0 x) (Pi.single s 1) = √τ := fun x =>
      fderiv_Fj_zero w h τ _ s
    simp_rw [this]
    have : IsProbabilityMeasure (lawU (CUm τ K)) := by
      rw [← lawU_eq τ hτ.le K, Measure.isProbabilityMeasure_map_iff (measurable_UofK K).aemeasurable]
      infer_instance
    simp [bOn]
  · rw [onsager hτ hj hj1 hw hwb hh hhb hd hodd s, kappa_bOn j hj1 s (by omega) hτ]

end Onsager

/-! ### Assembly -/

section Main

open ProbabilityTheory

variable {w h : ℝ → ℝ} {τ : ℝ}

lemma CU_posDef (hτ : 0 < τ) (K : ℕ) : (CUm τ K).PosDef := by
  rw [← Awalk_mul τ hτ.le K]
  have hA : (Awalk τ K)ᴴ = (Awalk τ K)ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial _
  rw [← hA]
  refine Matrix.PosDef.mul_conjTranspose_self _ ?_
  rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isLowerTriangular _ ?_]
  · refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    simp [Awalk, (Real.sqrt_pos.2 hτ).ne']
  · intro i t hit
    have : i < t := hit
    simp only [Awalk, Matrix.of_apply]
    rw [if_neg (not_le.2 this)]

/-- `E (Σ d_i X_i)² = Σ d_i² a_i` under `N(0, diag a)`. -/
lemma quad_diag {K : ℕ} {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) (d : Fin K → ℝ) :
    ∫ x, (∑ i, d i * x i) ^ 2 ∂gaussCov (Matrix.diagonal a) = ∑ i, d i ^ 2 * a i := by
  rw [gaussCov_diag ha, integral_map (Continuous.matrix_mulVec continuous_const continuous_id').aemeasurable
    (Continuous.aestronglyMeasurable (by
      refine Continuous.pow (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) 2))]
  simp_rw [Matrix.mulVec_diagonal]
  have e : ∀ z : Fin K → ℝ, (∑ i, d i * (√(a i) * z i)) ^ 2 =
      ∑ s, ∑ t, (d s * √(a s)) * (d t * √(a t)) * (z s * z t) := fun z => by
    rw [_root_.sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (integrable_coord_mul 1 s t).const_mul _]
  simp_rw [integral_finsetSum _ fun t _ => (integrable_coord_mul 1 _ t).const_mul _, integral_const_mul,
    cov_coord]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, NNReal.coe_one, mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Real.mul_self_sqrt (ha i)
  calc d i * √(a i) * (d i * √(a i)) = d i ^ 2 * (√(a i) * √(a i)) := by ring
    _ = _ := by rw [this]

/-- A Lipschitz function composed with a continuous function of quadratic growth has quadratic growth. -/
lemma growth_comp {K : ℕ} {M : (Fin K → ℝ) → ℝ} {c : ℝ≥0} (hM : LipschitzWith c M) {φ : (Fin 1 → ℝ) → ℝ} {C : ℝ}
    (hφ : ∀ x, |φ x| ≤ C * (1 + ∑ i, x i ^ 2)) :
    ∃ C', ∀ x, |φ (fun _ => M x)| ≤ C' * (1 + ∑ i, x i ^ 2) := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hφ 0); simp at this; linarith
  refine ⟨C * (1 + 2 * M 0 ^ 2 + 2 * c ^ 2), fun x => (hφ _).trans ?_⟩
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have h1 : |M x - M 0| ≤ c * ‖x‖ := by
    have := hM.dist_le_mul x 0; rwa [Real.dist_eq, dist_zero_right] at this
  have h2 : M x ^ 2 ≤ 2 * M 0 ^ 2 + 2 * c ^ 2 * ∑ j, x j ^ 2 := by
    have h3 : (M x - M 0) ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]; exact sq_le_sq' (by linarith [abs_le.1 h1]) (abs_le.1 h1).2
    have h4 := norm_sq_le_sum x
    nlinarith [sq_nonneg (M x + M 0), sq_nonneg (c : ℝ), sq_nonneg (M x - 2 * M 0)]
  have hs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j)
  have : 1 + M x ^ 2 ≤ (1 + 2 * M 0 ^ 2 + 2 * c ^ 2) * (1 + ∑ i, x i ^ 2) := by
    nlinarith [sq_nonneg (M 0), sq_nonneg (c : ℝ)]
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hC

lemma EK_eq {α : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    ∑ i : Fin K, (if (i : ℕ) < K - 1 then 1 - bch w h τ (i + 1) * cch α w h τ i else 1) ^ 2 * ach w h τ i =
      EK α w h τ K := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i < K - 1 then 1 - bch w h τ (i + 1) * cch α w h τ i else 1) ^ 2 *
    ach w h τ i), show K = K - 1 + 1 by omega, Finset.sum_range_succ, EK, Nat.add_sub_cancel]
  simp only [lt_irrefl, if_false, one_pow, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

end Main

end AmpSE

open AmpSE

/-- **`lem:ampse`** (state evolution of the modified algorithm). For bounded
Lipschitz `w`, `T > 0` and `a_j > 0` for `j < K`, almost surely: (i) the rows of `(y⁰,…,y^{K−1})` converge in `W₂` to
independent `N(0,a_j)`; (ii) the entries of `m^K` converge in `W₂` to `M_K`; (iii) `n⁻¹|Xm^K|² → 𝓔_K`. -/
theorem lem_ampse {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} {n p : ℕ → ℕ}
    {X : ∀ i, Ω → Matrix (Fin (n i)) (Fin (p i)) ℝ} {u0 : ∀ i, Ω → Fin (p i) → ℝ} (hX : AmpArr P α n p X u0)
    {w : ℝ → ℝ} (hw : ∃ c, LipschitzWith c w) (hwb : ∃ C, ∀ x, |w x| ≤ C) {τ T : ℝ} (hτ : 0 < τ) (hT0 : 0 < T)
    {K : ℕ} (hK : 2 ≤ K) (ha : ∀ j < K, 0 < ach w (hT T) τ j) :
    ∀ᵐ ω ∂P,
      W2Conv n (fun i a (j : Fin K) => (amp α w (hT T) τ (X i ω) (u0 i ω) j).y a)
        (gaussCov (Matrix.diagonal fun j : Fin K => ach w (hT T) τ j)) ∧
      W2Conv p (fun i a (_ : Fin 1) => (amp α w (hT T) τ (X i ω) (u0 i ω) (K - 1)).m a)
        ((gInf ℕ).map fun ξ _ => Mch w (hT T) τ K ξ) ∧
      Tendsto (fun i => (n i : ℝ)⁻¹ * ∑ a, (X i ω *ᵥ (amp α w (hT T) τ (X i ω) (u0 i ω) (K - 1)).m) a ^ 2) atTop
        (𝓝 (EK α w (hT T) τ K)) := by
  obtain ⟨cw, hwl⟩ := hw
  obtain ⟨Cw, hwB⟩ := hwb
  have hhl : LipschitzWith 1 (hT T) := hT_lip hT0.ne'
  have hhb : ∀ x, |hT T x| ≤ T := hT_bound hT0
  have hhd : Differentiable ℝ (hT T) := fun x => (hasDerivAt_hT hT0.ne' x).differentiableAt
  have hodd : ∀ x, hT T (-x) = -hT T x := hT_odd
  have hα := hX.hα
  have hCYpd : (Matrix.diagonal fun j : Fin K => ach w (hT T) τ j).PosDef :=
    Matrix.PosDef.diagonal fun j => ha j j.2
  have hF : ∀ j, Continuous (Fj w (hT T) τ j) := fun j => (lip_Fj hwl hwB hhl hhb j).choose_spec.continuous
  have hct : ∀ j < K, ∀ s : Fin (j + 1), ctOn α w (hT T) τ j s = α * ∫ x, fderiv ℝ (Gj α w (hT T) τ j) (rs j x)
      (Pi.single s 1) ∂gaussCov (Matrix.diagonal fun j : Fin K => ach w (hT T) τ j) := fun j _ s => by
    simp_rw [fderiv_Gj]
    have : IsProbabilityMeasure (gaussCov (Matrix.diagonal fun j : Fin K => ach w (hT T) τ j)) := by
      rw [gaussCov_diag fun j => (ha j j.2).le, Measure.isProbabilityMeasure_map_iff
        (Continuous.matrix_mulVec continuous_const continuous_id').aemeasurable]
      infer_instance
    simp [ctOn]
  have hfeq : ∀ i j ω, (fun a => Fj w (hT T) τ j fun s : Fin (j + 1) => Uh α w (hT T) τ (X i ω) (u0 i ω) s a) =
      (amp α w (hT T) τ (X i ω) (u0 i ω) j).f := fun i j ω => by
    funext a; rw [Fj_hist w (hT T) τ j (fun s => Uh α w (hT T) τ (X i ω) (u0 i ω) s a), (amp_rep _ _ _ _ _ _ j).1]
  have hgeq : ∀ i j ω, (fun a => Gj α w (hT T) τ j fun s : Fin (j + 1) => (amp α w (hT T) τ (X i ω) (u0 i ω) s).y a) =
      (amp α w (hT T) τ (X i ω) (u0 i ω) j).g := fun i j ω => by
    funext a
    rw [(amp_rep _ _ _ _ _ _ j).2.2.2.2, Gj, Pi.neg_apply, Finset.sum_apply,
      Fin.sum_univ_eq_sum_range (fun s => cch α w (hT T) τ s * (amp α w (hT T) τ (X i ω) (u0 i ω) s).y a)]
    simp
  have key := ampSEFact hX K (Fj w (hT T) τ) (Gj α w (hT T) τ) (lip_Fj hwl hwB hhl hhb) (lip_Gj α w (hT T) τ)
    _ _ hCYpd (CU_posDef hτ K)
    (CY_eq hwl.continuous.measurable hhl.continuous.measurable hodd hτ.le hF)
    (CU_eq hα hτ.le ha) (bOn w (hT T) τ) (ctOn α w (hT T) τ)
    (fun j hj s => b_eq hτ (by omega) hwl hwB hhl hhb hhd hodd s) hct
    (fun i j ω => (amp α w (hT T) τ (X i ω) (u0 i ω) j).y) (fun i j ω => Uh α w (hT T) τ (X i ω) (u0 i ω) j)
    (fun i => rfl)
    (fun i j _ ω => by
      simp only [hfeq, hgeq]
      exact amp_y_SE _ _ _ _ _ _ j)
    (fun i j _ ω => by
      simp only [hfeq, hgeq]
      exact amp_u_SE _ _ _ _ _ _ j)
  filter_upwards [key] with ω hω
  obtain ⟨hY, hU⟩ := hω
  refine ⟨hY, ?_, ?_⟩
  · -- (ii): the entries of `m^K`
    intro φ hφc hφg
    obtain ⟨C, hφg⟩ := hφg
    obtain ⟨c, hc⟩ := lip_Mq (τ := τ) (lip_extF K) hwl hwB hhl hhb (K - 1)
    set M : (Fin (K + 1) → ℝ) → ℝ := fun x => Mq w (hT T) τ (extF x) (K - 1 + 1) with hM
    have hψc : Continuous fun x => φ fun _ => M x := hφc.comp (continuous_pi fun _ => hc.continuous)
    have lim := hU (fun x => φ fun _ => M x) hψc (growth_comp hc hφg)
    have e1 : ∀ i a, φ (fun _ => (amp α w (hT T) τ (X i ω) (u0 i ω) (K - 1)).m a) =
        φ (fun _ => M fun j : Fin (K + 1) => Uh α w (hT T) τ (X i ω) (u0 i ω) j a) := by
      intro i a; congr 1; funext _
      rw [(amp_rep _ _ _ _ _ _ (K - 1)).2.1]
      exact Mq_congr w (hT T) τ fun s hs => by simp [extF, show s < K + 1 by omega]
    have hmeas : Measurable fun ξ : ℕ → ℝ => fun _ : Fin 1 => Mch w (hT T) τ K ξ :=
      measurable_pi_iff.2 fun _ => measurable_Mch w (hT T) τ hwl.continuous.measurable hhl.continuous.measurable K
    have e2 : ∫ x, φ (fun _ => M x) ∂lawU (CUm τ K) = ∫ x, φ x ∂(gInf ℕ).map fun ξ _ => Mch w (hT T) τ K ξ := by
      rw [integral_lawU hτ.le K hψc.measurable, integral_map hmeas.aemeasurable hφc.aestronglyMeasurable]
      congr 1; funext ξ; congr 1; funext _
      simp only [M]
      rw [Mq_congr w (hT T) τ (v' := Uof τ ξ) fun s hs => by simp [extF, show s < K + 1 by omega], Mq_Uof,
        show K - 1 + 1 = K by omega]
    simp_rw [e1]; rw [← e2]; exact lim
  · -- (iii): `n⁻¹|Xm^K|²`
    set d : Fin K → ℝ := fun i => if (i : ℕ) < K - 1 then 1 - bch w (hT T) τ (i + 1) * cch α w (hT T) τ i else 1
    have hrow : ∀ i a, (X i ω *ᵥ (amp α w (hT T) τ (X i ω) (u0 i ω) (K - 1)).m) a =
        ∑ j : Fin K, d j * (amp α w (hT T) τ (X i ω) (u0 i ω) j).y a := by
      intro i a
      rw [amp_Xm, Fin.sum_univ_eq_sum_range (fun j => (if j < K - 1 then 1 - bch w (hT T) τ (j + 1) *
        cch α w (hT T) τ j else 1) * (amp α w (hT T) τ (X i ω) (u0 i ω) j).y a),
        show K = K - 1 + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lt_irrefl, if_false, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]
    have hψc : Continuous fun x : Fin K → ℝ => (∑ j, d j * x j) ^ 2 :=
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).pow 2
    have hψg : ∃ C, ∀ x : Fin K → ℝ, |(∑ j, d j * x j) ^ 2| ≤ C * (1 + ∑ j, x j ^ 2) := by
      refine ⟨∑ j, d j ^ 2, fun x => ?_⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d x
      have h0 : 0 ≤ ∑ j, d j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith
    have lim := hY _ hψc hψg
    rw [quad_diag (fun j => (ha j j.2).le), EK_eq (by omega)] at lim
    simp_rw [hrow]; exact lim

end GaussianComparison.Cascade
