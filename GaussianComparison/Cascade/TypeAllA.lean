/-
Paper V, `thm:matrix_typeall` (a): product sets at every temperature, lower bound.

* `chern`: Chernoff's bound in each leaf, at every size: `𝒢_p[typeM](2q) ≤ p⟨q_r,Q_ν⟩ − p g_ν(q)`.
* `Pnu_le_P`: at every size, `𝒫_{n,r}(A,b)` on the type class is at least `𝒫^ν(A,B)` up to an explicit error, where `b` are
  the samples of `B` with the last one replaced by `Q_ν`.
* `thm_matrix_typeall_a`: `thm_lowerall_k_unif` on the shells `Q_{ν_j}`, for types `ν_j` that violate the bound if there are any;
  so no convergence of `Q_{ν_j}` along subsequences is needed. Quadratic losses by `lem:huber`.
-/
import GaussianComparison.Cascade.LowerAll
import GaussianComparison.Cascade.CompactAB
import GaussianComparison.Cascade.HighTPrep
import GaussianComparison.Cascade.HJSliceA

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r m : ℕ}

/-! ### Chernoff's bound at fixed type -/

lemma sum_type (hp : 0 < p) (c : Fin p → Fin m) (g : Fin m → ℝ) : ∑ i, g (c i) = p * ∑ x, typ c x * g x := by
  classical
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Finset.mul_sum, ← Finset.sum_fiberwise univ c fun i => g (c i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul, typ]
  field_simp

lemma gaussV_map_neg {ι : Type*} [Fintype ι] : (gaussV (E := ι) 1).map (fun z => -z) = gaussV (E := ι) 1 := by
  have h : MeasurePreserving (fun z : ι → ℝ => fun i => -z i) (gaussV (E := ι) 1) (gaussV (E := ι) 1) :=
    measurePreserving_pi _ _ fun i => ⟨measurable_neg, by
      have := ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
      rwa [neg_zero] at this⟩
  exact h.map_eq

lemma wF_row (q : ℕ → KM k) (hq : MonoT r q) (ω : Branch (Fin p × Fin k → ℝ) r) (i : Fin p) (v : Fin k → ℝ) :
    ∑ b, wF ((2 : ℝ) • q) ω i b * v b = √2 * (wq q (fun l a => ω l (i, a)) ⬝ᵥ v) := by
  have e : ∀ b, wF ((2 : ℝ) • q) ω i b = √2 * wq q (fun l a => ω l (i, a)) b := fun b => by
    simp only [wF, wq, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : ((2 : ℝ) • q) l - prevM ((2 : ℝ) • q) l = (2 : ℝ) • (q l - prevM q l) := by
      simp only [prevM_smul, Pi.smul_apply, smul_sub]
    rw [e1, msq_smul two_pos.le (hq.incr_psd (by omega))]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Xof, Matrix.of_apply, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← congrFun (congrFun (msq_symm (q l - prevM q l)) a) b, Matrix.transpose_apply]
    ring
  simp only [e, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

section Chern

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)
include hV hU

/-- Chernoff's bound in one leaf. -/
lemma chern_leaf (hp : 0 < p) {ν : Fin m → ℝ} (hν : IsType p ν) (f : Fin m → ℝ) {q : ℕ → KM k} (hq : MonoT r q)
    (ω : Branch (Fin p × Fin k → ℝ) r) :
    lfE (typeM p V μ ν) (fun ω R => -trace ((wF ((2 : ℝ) • q) ω)ᵀ * R)) ω ≤
      ∑ i : Fin p, lfE (muM μ) (Hq V f q) (fun l a => -ω l (i, a)) +
        -(p : ℝ) * ∑ x, ν x * (f x - V x ⬝ᵥ (q r *ᵥ V x)) := by
  classical
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  set f' : Fin m → ℝ := fun x => f x - V x ⬝ᵥ (q r *ᵥ V x)
  set g : Fin p → Fin m → ℝ := fun i x => μ x * exp (Hq V f q (fun l a => -ω l (i, a)) x)
  have hg : ∀ i x, 0 < g i x := fun i x => mul_pos (hV.pos x) (exp_pos _)
  have hne : Nonempty (Fin m) := ⟨⟨0, hV.ne⟩⟩
  have hGi : ∀ i, 0 < ∑ x, g i x := fun i => Finset.sum_pos (fun x _ => hg i x) univ_nonempty
  have hterm : ∀ c : Fin p → Fin m, typ c = ν → (∏ i, μ (c i)) * exp (-trace ((wF ((2 : ℝ) • q) ω)ᵀ * rowsV V c)) =
      exp (-(p : ℝ) * ∑ x, ν x * f' x) * ∏ i, g i (c i) := fun c hc => by
    simp only [g]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_left_comm, ← exp_add]
    congr 2
    have h1 := sum_type hp c f'
    rw [hc] at h1
    rw [neg_mul, ← h1, trace_rowsV, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wF_row q hq ω i]
    have e : wq q (fun l a => -ω l (i, a)) = -wq q (fun l a => ω l (i, a)) := by
      have := TinExt.wq_sub (q := q) (0 : Branch (Fin k → ℝ) r) (fun l a => ω l (i, a))
      have h0 : wq q (0 : Branch (Fin k → ℝ) r) = 0 := by simp [wq]
      rw [h0, zero_sub, zero_sub] at this
      exact this.symm
    simp only [Hq, f', e, neg_dotProduct]
    ring
  have hle : ∫ R, exp (-trace ((wF ((2 : ℝ) • q) ω)ᵀ * R)) ∂typeM p V μ ν ≤
      exp (-(p : ℝ) * ∑ x, ν x * f' x) * ∏ i, ∑ x, g i x := by
    rw [integral_typeM hμ, Finset.sum_congr rfl fun c hc => hterm c (Finset.mem_filter.1 hc).2, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ =>
      Finset.prod_nonneg fun i _ => (hg i _).le
  have hpos : 0 < ∫ R, exp (-trace ((wF ((2 : ℝ) • q) ω)ᵀ * R)) ∂typeM p V μ ν := by
    rw [integral_typeM hμ]
    obtain ⟨c, hc⟩ := hν
    exact Finset.sum_pos (fun c _ => mul_pos (Finset.prod_pos fun i _ => hV.pos _) (exp_pos _)) ⟨c, by simp [hc]⟩
  have h := Real.log_le_log hpos hle
  rw [Real.log_mul (exp_pos _).ne' (Finset.prod_pos fun i _ => hGi i).ne', Real.log_exp,
    Real.log_prod fun i _ => (hGi i).ne'] at h
  simp only [lfE]
  refine h.trans (le_of_eq ?_)
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [integral_muM hμ]

/-- **Chernoff's bound for the outer functional**, at every size: `𝒢_p[typeM](2q) ≤ p⟨q_r, Q_ν⟩ − p g_ν(q)`. -/
theorem chern (hp : 0 < p) {ν : Fin m → ℝ} (hν : IsType p ν) {q : ℕ → KM k} (hq : MonoT r q) :
    OG p (typeM p V μ ν) r ((2 : ℝ) • q) ≤ p * frob (q r) (Qty V ν) - p * gnu V μ ν (stp r q) := by
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have := typeM_fin (V := V) hV.pos hν
  have hfr : ∑ x, ν x * (V x ⬝ᵥ (q r *ᵥ V x)) = frob (q r) (Qty V ν) := by
    simp only [frob, Qty, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.mul_sum, dotProduct,
      Matrix.mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
  suffices h : ∀ f : Fin m → ℝ, psiF V μ f (stp r q) + ∑ x, ν x * f x ≤
      frob (q r) (Qty V ν) - (p : ℝ)⁻¹ * OG p (typeM p V μ ν) r ((2 : ℝ) • q) by
    have h1 : gnu V μ ν (stp r q) ≤ _ := csSup_le (Set.range_nonempty _) (by rintro _ ⟨f, rfl⟩; exact h f)
    have h2 := mul_le_mul_of_nonneg_left h1 hp'.le
    rw [mul_sub, mul_inv_cancel_left₀ hp'.ne'] at h2
    linarith
  intro f
  obtain ⟨K₁, hK₁, hL₁⟩ := lipB_OGleaf (r := r) (typeM_ne hV.pos hν) (typeM_bdd (V := V) (ν := ν) hμ) ((2 : ℝ) • q)
  set L₀ : Branch (Fin k → ℝ) r → ℝ := fun η => lfE (muM μ) (Hq V f q) (fun l => -η l) with hL₀d
  set K₀ := Fintype.card (E2 k) * Bc r q q
  have hK₀ : 0 ≤ K₀ := mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg _ _)
  have hL₀' : LipB K₀ (lfE (muM μ) (Hq (r := r) V f q)) := lip_Hq hV hU q f
  have hL₀ : LipB K₀ L₀ := fun η η' => by
    have := hL₀' (fun l => -η l) (fun l => -η' l)
    refine this.trans (le_of_eq ?_)
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← norm_neg (η l - η' l)]; congr 1; abel
  have hinj : Function.Injective fun x : Fin p × Fin k => ((x.1, x.2) : Fin p × Fin k) := fun x y h => h
  have hb := casc_blocks (r := r) (fun (i : Fin p) (a : Fin k) => (i, a)) hinj hK₀ hL₀
  have hneg : casc (r := r) (gK k) L₀ = casc (r := r) (gK k) (lfE (muM μ) (Hq (r := r) V f q)) :=
    casc_map (P := gK k) expMom_gauss measurable_neg (fun _ => gaussV_map_neg) hK₀ hL₀'
  have hsL : LipB (p * K₀) fun ω : Branch (Fin p × Fin k → ℝ) r => ∑ i : Fin p, L₀ (fun l a => ω l (i, a)) := by
    have : ∀ i : Fin p, LipB K₀ fun ω : Branch (Fin p × Fin k → ℝ) r => L₀ (fun l a => ω l (i, a)) := fun i ω ω' =>
      (hL₀ (fun l a => ω l (i, a)) (fun l a => ω' l (i, a))).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by
            simpa using norm_le_pi_norm (ω l - ω' l) (i, a)) hK₀))
    intro ω ω'
    calc ∑ i : Fin p, L₀ (fun l a => ω l (i, a)) ≤ ∑ i : Fin p, (L₀ (fun l a => ω' l (i, a)) + K₀ * ∑ l, ‖ω l - ω' l‖) :=
          Finset.sum_le_sum fun i _ => this i ω ω'
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hmain := casc_le_add (expMom_gPK p k) (add_nonneg hK₁ (mul_nonneg hp'.le hK₀))
    (hL₁.mono (le_add_of_nonneg_right (mul_nonneg hp'.le hK₀))) (hsL.mono (le_add_of_nonneg_left hK₁))
    (fun ω => chern_leaf hV hU hp hν f hq ω)
  have e2 : casc (r := r) (gPK p k) (fun ω => ∑ i : Fin p, L₀ (fun l a => ω l (i, a))) = p * -psiStep V μ f r q := by
    rw [psiStep, neg_neg, ← hneg]
    refine hb.trans ?_
    rw [Fintype.card_fin]
  rw [e2] at hmain
  rw [psiF_stp hV hU f hq]
  have e3 : ∑ x, ν x * (f x - V x ⬝ᵥ (q r *ᵥ V x)) = ∑ x, ν x * f x - frob (q r) (Qty V ν) := by
    rw [← hfr, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e3] at hmain
  have h3 := mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hp'.le)
  have e4 : (p : ℝ)⁻¹ * (p * -psiStep V μ f r q + -(p : ℝ) * (∑ x, ν x * f x - frob (q r) (Qty V ν))) =
      -psiStep V μ f r q - (∑ x, ν x * f x - frob (q r) (Qty V ν)) := by field_simp; ring
  rw [e4] at h3
  show psiStep V μ f r q + _ ≤ _
  have h4 : (p : ℝ)⁻¹ * OG p (typeM p V μ ν) r ((2 : ℝ) • q) ≤ _ := h3
  linarith

end Chern

/-! ### Separable Lipschitz landscapes -/

lemma sepPhi_norm_lip {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) (Y Y' : Mat n k) :
    |sepPhi n u Y - sepPhi n u Y'| ≤ c * √(n : ℝ) * √((n : ℝ) * k) * ‖Y - Y'‖ := by
  refine (sepPhi_lip hc Y Y').trans ?_
  rw [mul_assoc (c * √(n : ℝ))]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (mul_nonneg c.2 (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact frob_le_norm _

/-- `Y` with its `i`-th row replaced by `y`. -/
def rowIns (Y : Mat n k) (i : Fin n) (y : Fin k → ℝ) : Mat n k := Matrix.of fun j => if j = i then y else Y j

lemma sepPhi_rowIns (u : (Fin k → ℝ) → ℝ) (Y : Mat n k) (i : Fin n) (y : Fin k → ℝ) :
    sepPhi n u (rowIns Y i y) = u y + ∑ j ∈ univ.erase i, u (Y j) := by
  unfold sepPhi
  rw [← Finset.add_sum_erase univ _ (mem_univ i)]
  have h1 : rowIns Y i y i = y := by funext b; simp [rowIns]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 : rowIns Y i y j = Y j := by funext b; simp [rowIns, Finset.ne_of_mem_erase hj]
  rw [h2]

lemma rowIns_add (Y : Mat n k) (i : Fin n) (a : Fin k) (t : ℝ) :
    rowIns Y i (Y i + t • (Pi.single a (1 : ℝ) : Fin k → ℝ)) = Y + t • Matrix.single i a (1 : ℝ) := by
  ext j b
  by_cases hj : j = i
  · subst hj
    by_cases hb : b = a
    · subst hb; simp [rowIns]
    · have : a ≠ b := fun h => hb h.symm
      simp [rowIns, Matrix.single, this, Pi.single_apply, hb]
  · have : i ≠ j := fun h => hj h.symm
    simp [rowIns, Matrix.single, this, hj]

/-- Where `Σ_i u(Y_i)` is differentiable, its gradient has rows `∇u(Y_i)`. -/
lemma gradM_sepPhi_at {u : (Fin k → ℝ) → ℝ} {Y : Mat n k} (hd : DifferentiableAt ℝ (sepPhi (k := k) n u) Y) (i : Fin n) (a : Fin k) :
    gradM (sepPhi (k := k) n u) Y i a = gradU u (Y i) a := by
  have hY : rowIns Y i (Y i) = Y := by
    have := rowIns_add Y i a 0
    simpa using this
  have hud : DifferentiableAt ℝ u (Y i) := by
    have hi : DifferentiableAt ℝ (fun y : Fin k → ℝ => sepPhi n u (rowIns Y i y)) (Y i) := by
      refine DifferentiableAt.comp (g := sepPhi (k := k) n u) (f := fun y => rowIns Y i y) _ (by rw [hY]; exact hd) ?_
      refine differentiableAt_pi.2 fun j => differentiableAt_pi.2 fun b => ?_
      by_cases hj : j = i
      · simp only [rowIns, Matrix.of_apply, hj, if_true]; fun_prop
      · simp only [rowIns, Matrix.of_apply, hj, if_false]; fun_prop
    simp only [sepPhi_rowIns] at hi
    simpa using hi.sub_const (∑ j ∈ univ.erase i, u (Y j))
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (f := fun t : ℝ => Y + t • Matrix.single i a (1 : ℝ))
    (((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i a (1 : ℝ))).const_add Y) (by simp)
  have h2 := (hud.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (f := fun t : ℝ => Y i + t • (Pi.single a (1 : ℝ) : Fin k → ℝ))
    (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : Fin k → ℝ)).const_add (Y i)) (by simp)).add_const
      (∑ j ∈ univ.erase i, u (Y j))
  rw [one_smul] at h1 h2
  have h3 : (sepPhi (k := k) n u ∘ fun t : ℝ => Y + t • Matrix.single i a (1 : ℝ)) =
      fun t => (u ∘ fun t : ℝ => Y i + t • (Pi.single a (1 : ℝ) : Fin k → ℝ)) t + ∑ j ∈ univ.erase i, u (Y j) := by
    funext t
    simp only [Function.comp_apply]
    rw [← rowIns_add, sepPhi_rowIns]
  rw [h3] at h1
  exact h1.unique h2

/-- `Σ_i u(Y_i)` satisfies `RoughLand` for a Lipschitz loss of `Loss.OK`. -/
lemma sepPhi_rough {u : (Fin k → ℝ) → ℝ} {QL : KM k} (hℓ : (Loss.lip u QL).OK) (SR : Set (Mat p k)) :
    RoughLand QL SR fun _ => sepPhi n u := by
  obtain ⟨⟨c, hc⟩, hQL, hg⟩ := hℓ
  have hcont : Continuous (sepPhi (k := k) n u) := by
    unfold sepPhi
    exact continuous_finsetSum _ fun i _ => hc.continuous.comp (continuous_apply i)
  refine ⟨hcont.measurable.comp measurable_snd, fun R _ => ?_, ⟨|sepPhi n u 0|, fun R _ => le_rfl⟩, fun R _ => ?_⟩
  · refine LipschitzWith.locallyLipschitz (K := Real.toNNReal (c * √(n : ℝ) * √((n : ℝ) * k)))
      (LipschitzWith.of_dist_le_mul fun Y Y' => ?_)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by have := c.2; positivity)]
    exact sepPhi_norm_lip hc Y Y'
  · have hrow : ∀ i : Fin n, ∀ᵐ x ∂gaussV (E := Fin n × Fin k) 1,
        (QL - vecMulVec (gradU u (Xof x i)) (gradU u (Xof x i))).PosSemidef := fun i => by
      have hinj : Function.Injective fun a : Fin k => (i, a) := fun a b h => by simpa using h
      have hmap := gaussV_map_sel hinj
      have hmp : MeasurePreserving (fun (x : Fin n × Fin k → ℝ) (a : Fin k) => x (i, a)) (gaussV (E := Fin n × Fin k) 1)
          (gaussV (E := Fin k) 1) := ⟨measurable_pi_iff.2 fun a => measurable_pi_apply _, hmap⟩
      exact hmp.quasiMeasurePreserving.ae hg
    filter_upwards [ae_all_iff.2 hrow] with x hx
    by_cases hd : DifferentiableAt ℝ (sepPhi (k := k) n u) (Xof x)
    · have hgr := fun i a => gradM_sepPhi_at hd i a
      have e : (n : ℝ) • QL - (gradM (sepPhi (k := k) n u) (Xof x))ᵀ * gradM (sepPhi (k := k) n u) (Xof x) =
          ∑ i : Fin n, (QL - vecMulVec (gradU u (Xof x i)) (gradU u (Xof x i))) := by
        ext a b
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        simp only [Matrix.sub_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, hgr,
          Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul]
      rw [e]
      exact Matrix.posSemidef_sum _ fun i _ => hx i
    · have h0 : gradM (sepPhi (k := k) n u) (Xof x) = 0 := by
        ext i a
        simp only [gradM, Matrix.of_apply, fderiv_zero_of_not_differentiableAt hd]
        rfl
      rw [h0, Matrix.mul_zero, sub_zero]
      exact hQL.smul (Nat.cast_nonneg n)

/-- `𝒫_{n,r}` is bounded on `𝒦_A × 𝒦_B`, for rough landscapes too. -/
lemma rough_P_bdd {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat p k → Mat n k → ℝ} {QL QR : KM k} {SR : Set (Mat p k)}
    (hn : 0 < n) (hp : 0 < p) (hlam : 0 < lam) (hQL : QL.PosSemidef) (hQR : QR.PosSemidef) (hout : Outer QR SR π₀)
    (hprob : IsProbabilityMeasure π₀) (hR : RoughLand QL SR Φ) :
    ∃ C, ∀ A ∈ KA r QL, ∀ B ∈ KB r QR, |(Sys.mk lam π₀ Φ).P r QR A B| ≤ C := by
  obtain ⟨Φ', hL', hcl⟩ := hR.mollify hQL one_pos
  have hG : (Sys.mk lam π₀ Φ').Good QL QR SR := ⟨hn, hp, hlam, hQL, hQR, hout, hprob, hL'⟩
  obtain ⟨C, hC⟩ := hG.P_bdd (r := r)
  refine ⟨C + 1 / n, fun A hA B hB => ?_⟩
  have h1 := F_close (r := r) hG hR hcl (s := (1, A, B)) ⟨zero_le_one, le_rfl⟩
  have h2 : |(Sys.mk lam π₀ Φ').P r QR A B - (Sys.mk lam π₀ Φ).P r QR A B| ≤ 1 / n := by
    simp only [Sys.P, Sys.T, add_sub_add_right_eq_sub]; exact h1
  have h3 := hC A hA B hB
  rw [_root_.abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ### The functionals at size `n` and in the limit -/

/-- The hypotheses on the outer set hold for a type class, with the zero landscape. -/
lemma typeU_zero_good {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hn : 0 < n) (hp : 0 < p) {lam : ℝ}
    (hlam : 0 < lam) {QL : KM k} (hQL : QL.PosSemidef) {ν : Fin m → ℝ} (hν : IsType p ν) :
    (Sys.mk lam (typeU p V μ ν) fun _ (_ : Mat n k) => (0 : ℝ)).Good QL (Qty V ν) (typeSet p V ν) := by
  have h0 := typeU_good (n := n) hn hp hlam Matrix.PosSemidef.zero hjloss_zero hV hν
  exact ⟨hn, hp, hlam, hQL, h0.hQR, h0.outer, h0.prob, landscape_zero hQL _⟩

/-- `eq:FF_typeU` for Lipschitz losses. -/
lemma FF_typeU_lip {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) (hn : 0 < n) (hp : 0 < p) {lam : ℝ}
    (hlam : 0 < lam) {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {ν : Fin m → ℝ} (hν : IsType p ν) :
    (Sys.mk lam (typeU p V μ ν) fun _ => sepPhi n u).FF =
      Fnu n p lam V μ u ν + (lam * n)⁻¹ * log (Wty p μ ν) := by
  have hW := Wty_pos hV.pos hν
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  have hint := logZ_integrable hn hp hc.continuous c.2 le_rfl
    (fun Y Y' => (sepPhi_lip (n := n) hc Y Y').trans (by simp)) hlam V hV.pos hν
  have e : ∀ ω : Noise n p k → ℝ, log (∫ R, exp (-lam * sepPhi n u (Xc ω * R)) ∂typeU p V μ ν) =
      -log (Wty p μ ν) + log (Zty μ (Eng n lam u V ω) ν) := fun ω => by
    rw [typeU, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hW.le), integral_typeM hμ, smul_eq_mul]
    show log ((Wty p μ ν)⁻¹ * Zty μ (Eng n lam u V ω) ν) = _
    rw [Real.log_mul (inv_ne_zero hW.ne') (Zty_pos hV.pos _ hν).ne', Real.log_inv]
  rw [Fnu_eq hμ]
  simp only [Sys.FF]
  simp_rw [e]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  ring

/-- The samples of `B`, with the last one replaced by `Q`. -/
def smpQ (r : ℕ) (Q : KM k) (B : ℝ → KM k) (l : ℕ) : KM k := if l < r then smp r B l else Q

lemma smpQ_KB {Q : KM k} (hQ : Q.PosSemidef) {B : ℝ → KM k} (hB : B ∈ QLe Q) : smpQ r Q B ∈ KB r Q := by
  have hm := (QLe.wpath hB).monoT r
  refine ⟨⟨?_, fun l hl => ?_⟩, by simp [smpQ]⟩
  · unfold smpQ; split_ifs
    · exact hm.zero
    · exact hQ
  · unfold smpQ
    rw [if_pos hl]
    split_ifs with h
    · exact hm.step l hl
    · exact hB.2 _ (zt_mem hl.le)

lemma smpQ_dist {Q : KM k} (hQ : Q.PosSemidef) (hQ1 : trK Q ≤ 1) {B : ℝ → KM k} (hB : B ∈ QLe Q) :
    L1d (stp r (smpQ r Q B)) B ≤ 2 * k * dl r := by
  have hBw := QLe.wpath hB
  have hm := hBw.monoT r
  have hk := (smpQ_KB (r := r) hQ hB).1
  have hd := dl_pos r
  have h1 : L1d (stp r (smpQ r Q B)) (stp r (smp r B)) ≤ k * dl r := by
    have e : L1d (stp r (smpQ r Q B)) (stp r (smp r B)) = dl r * ∑ l ∈ range (r + 1), nF (smpQ r Q B l - smp r B l) :=
      integral_floor (fun l => nF (smpQ r Q B l - smp r B l)) r
    rw [e, Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => by
      simp only [smpQ, if_pos (Finset.mem_range.1 hl), sub_self]; simp [nF, frob], zero_add]
    simp only [smpQ, lt_irrefl, if_false]
    have h2 := nF_le_tr (hB.2 _ (zt_mem (le_refl r)))
    rw [trK_sub] at h2
    have h3 := trK_nonneg (hB.1.1 _ (zt_mem (le_refl r)))
    have h4 : nF (Q - smp r B r) ≤ k * 1 := h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    rw [mul_comm]; nlinarith
  have h5 := L1d_smp_self hBw r
  have h6 := trK_nonneg (hB.1.1 0 ⟨le_rfl, zero_lt_one⟩)
  have h7 : k * (trK Q - trK (B 0)) * dl r ≤ k * 1 * dl r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hd.le
  have h8 := (WPath.stp hk).L1d_tri (WPath.stp hm) hBw
  linarith

/-- The error made by replacing `n/p` by `α`. -/
def eAl (α lam M T x : ℝ) : ℝ :=
  lam⁻¹ * (|x⁻¹ - α⁻¹| * (M + lam ^ 2 * α / 2 * T) + |x⁻¹| * (|lam ^ 2 * x / 2 - lam ^ 2 * α / 2| * T))

lemma eAl_tendsto {α : ℝ} (hα : 0 < α) (lam M T : ℝ) : Tendsto (eAl α lam M T) (𝓝 α) (𝓝 0) := by
  have h : ContinuousAt (eAl α lam M T) α := by
    unfold eAl
    have h1 : ContinuousAt (fun x : ℝ => x⁻¹) α := continuousAt_inv₀ hα.ne'
    fun_prop
  have := h.tendsto
  rwa [show eAl α lam M T α = 0 by simp [eAl]] at this

lemma L1d_smul_two {a b : ℝ} (q : ℝ → KM k) : L1d (a • q) (b • q) = |a - b| * L1d q 0 := by
  unfold L1d
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [Pi.smul_apply, Pi.smul_apply, ← sub_smul, nF_smul, Pi.zero_apply, sub_zero]

section Compare

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)
include hV hU

lemma gnu_le_L1 {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {q : ℝ → KM k} (hq : q ∈ QP k) :
    gnu V μ ν q ≤ ∑ x, |log (μ x)| + L1d q 0 := by
  have h0 : (0 : ℝ → KM k) ∈ QP k := (zero_mem_QLe Matrix.PosSemidef.zero).1
  have h1 := (abs_le.1 (((lem_gtype_a hV hU).1 ν hν).2.2 q hq 0 h0)).2
  rw [((lem_gtype_a hV hU).1 ν hν).1] at h1
  have h2 : ∑ x, ν x * log (ν x / μ x) ≤ ∑ x, |log (μ x)| := Finset.sum_le_sum fun x _ => by
    have hx0 := hν.1 x
    have hx1 : ν x ≤ 1 := by
      rw [← hν.2]; exact Finset.single_le_sum (fun y _ => hν.1 y) (mem_univ x)
    rcases hx0.lt_or_eq with h | h
    · rw [Real.log_div h.ne' (hV.pos x).ne', mul_sub]
      have h3 : ν x * log (ν x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
      have h4 : -(ν x * log (μ x)) ≤ 1 * |log (μ x)| := by
        rw [← mul_neg]
        exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hx0).trans (mul_le_mul_of_nonneg_right hx1 (abs_nonneg _))
      linarith
    · rw [← h]; simp
  linarith

lemma ToutNu_close {α lam x T : ℝ} (hα : 0 < α) (hx : 0 < x) (hlam : 0 < lam) {ν : Fin m → ℝ}
    (hν : ν ∈ stdSimplex ℝ (Fin m)) {A : ℝ → KM k} (hA : A ∈ QP k) (hT : L1d A 0 ≤ T) :
    ToutNu α lam V μ ν A - eAl α lam (∑ x, |log (μ x)|) T x ≤ ToutNu x lam V μ ν A := by
  set c := lam ^ 2 * α / 2
  set c' := lam ^ 2 * x / 2
  have hc : 0 ≤ c := by positivity
  have hc' : 0 ≤ c' := by positivity
  set M := ∑ x, |log (μ x)|
  have g1 := gnu_le_L1 hV hU hν (QP_smul_nonneg hc hA)
  have g2 := gnu_ge_zero hV hU hν (QP_smul_nonneg hc hA)
  have g3 := (abs_le.1 (((lem_gtype_a hV hU).1 ν hν).2.2 _ (QP_smul_nonneg hc' hA) _ (QP_smul_nonneg hc hA))).1
  rw [L1d_smul_two] at g3
  have e0 : L1d (c • A) 0 = c * L1d A 0 := by
    have := L1d_smul hc A 0
    rwa [smul_zero] at this
  rw [e0] at g1
  have hT0 : 0 ≤ L1d A 0 := L1d_nonneg _ _
  set g := gnu V μ ν (c • A)
  set g' := gnu V μ ν (c' • A)
  have hgM : g ≤ M + c * T := g1.trans (by have := mul_le_mul_of_nonneg_left hT hc; linarith)
  have h1 : |x⁻¹ - α⁻¹| * g ≤ |x⁻¹ - α⁻¹| * (M + c * T) := mul_le_mul_of_nonneg_left hgM (abs_nonneg _)
  have h2 : -(|x⁻¹ - α⁻¹| * g) ≤ (x⁻¹ - α⁻¹) * g := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) g2
  have hxi : |x⁻¹| = x⁻¹ := abs_of_pos (inv_pos.2 hx)
  have h3 : |c' - c| * L1d A 0 ≤ |c' - c| * T := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have h4 : x⁻¹ * (g - |c' - c| * T) ≤ x⁻¹ * g' := mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hx).le
  have hl := inv_pos.2 hlam
  have e1 : ToutNu α lam V μ ν A = lam⁻¹ * (α⁻¹ * g) := by simp only [ToutNu, mul_inv]; ring
  have e2 : ToutNu x lam V μ ν A = lam⁻¹ * (x⁻¹ * g') := by simp only [ToutNu, mul_inv]; ring
  rw [e1, e2]
  unfold eAl
  rw [← mul_sub, hxi]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  have h5 : (x⁻¹ - α⁻¹) * g = x⁻¹ * g - α⁻¹ * g := by ring
  rw [mul_sub] at h4
  rw [h5] at h2
  change α⁻¹ * g - (|x⁻¹ - α⁻¹| * (M + c * T) + x⁻¹ * (|c' - c| * T)) ≤ _
  linarith

omit hV hU in
lemma monoT_smul' {q : ℕ → KM k} (hq : MonoT r q) {c : ℝ} (hc : 0 ≤ c) : MonoT r (c • q) :=
  ⟨hq.zero.smul hc, fun l hl => by
    simp only [Pi.smul_apply, ← smul_sub]; exact (hq.step l hl).smul hc⟩

/-- The outer term on a type class, at every size: `𝖳_out[A] + (λ/2)⟨A_r,Q_ν⟩ − (λn)⁻¹ log Z_{p,ν} ≥ T̂_out^ν[A]` with `n/p`
in place of `α`. -/
lemma Tout_ge (hn : 0 < n) (hp : 0 < p) {lam : ℝ} (hlam : 0 < lam) {ν : Fin m → ℝ} (hν : IsType p ν) {A : ℕ → KM k}
    (hA : MonoT r A) :
    ToutNu ((n : ℝ) / p) lam V μ ν (stp r A) ≤
      Tout n lam (typeU p V μ ν) r A + lam / 2 * frob (A r) (Qty V ν) - (lam * n)⁻¹ * log (Wty p μ ν) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  have := typeM_fin (V := V) hV.pos hν
  have h0 := typeU_zero_good (n := n) (k := k) hV hn hp hlam Matrix.PosSemidef.zero hν
  have hs := Tout_smul (r := r) h0 (Wty_pos hV.pos hν) A
  rw [← typeM_eq hV.pos hν, Tout_OG hlam hA (typeM_ne hV.pos hν) (typeM_bdd (V := V) (ν := ν) (p := p) hμ)] at hs
  set c := lam ^ 2 * ((n : ℝ) / p) / 2
  have hc : 0 ≤ c := by positivity
  have hq := chern (r := r) hV hU hp hν (monoT_smul' hA hc)
  rw [smul_smul, show (2 : ℝ) * c = lam ^ 2 * ((n : ℝ) / p) by simp only [c]; ring] at hq
  have e1 : frob ((c • A) r) (Qty V ν) = c * frob (A r) (Qty V ν) := frob_smul_left c (A r) _
  have e2 : stp r (c • A) = c • stp r A := rfl
  rw [e1, e2] at hq
  have h1 := mul_le_mul_of_nonneg_left hq (inv_nonneg.2 (mul_pos hlam hn').le)
  have e3 : (lam * n)⁻¹ * (p * (c * frob (A r) (Qty V ν)) - p * gnu V μ ν (c • stp r A)) =
      lam / 2 * frob (A r) (Qty V ν) - ToutNu ((n : ℝ) / p) lam V μ ν (stp r A) := by
    simp only [ToutNu, c]; field_simp
  rw [e3] at h1
  linarith

/-- **The functionals at size `(n,p)` and in the limit**: for `A ∈ 𝒦_A`, `B ∈ 𝒬_{⪯Q_ν}` and `b` the samples of `B` with the
last one replaced by `Q_ν`, `𝒫_{n,r}(A,b) − (λn)⁻¹ log Z_{p,ν} ≥ 𝒫^ν(A,B) − error`. -/
lemma Pnu_le_P (hn : 0 < n) (hp : 0 < p) (hr : 1 ≤ r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {ν : Fin m → ℝ}
    (hν : IsType p ν) {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) {QL : KM k} (hQL : QL.PosSemidef) {A : ℕ → KM k}
    (hA : A ∈ KA r QL) {B : ℝ → KM k} (hB : B ∈ QLe (Qty V ν)) :
    Pnu α lam V μ (.lip u QL) ν (stp r A) B - (eAl α lam (∑ x, |log (μ x)|) (k * trK QL) ((n : ℝ) / p) +
        (lam / 2 * (k * trK QL) + TinExt.CT lam c k) * (2 * k * dl r)) ≤
      (Sys.mk lam (typeU p V μ ν) fun _ => sepPhi n u).P r (Qty V ν) A (smpQ r (Qty V ν) B) - (lam * n)⁻¹ * log (Wty p μ ν) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hνm : ν ∈ stdSimplex ℝ (Fin m) := hν.mem hp
  set Q := Qty V ν
  have hQ : Q.PosSemidef := Qty_psd hνm.1
  have hQ1 : trK Q ≤ 1 := trK_Qty hU hνm
  set b := smpQ r Q B
  have hb : b ∈ KB r Q := smpQ_KB hQ hB
  have hA' : stp r A ∈ QLe QL := ⟨stp_QP hA.1, TinExt.stp_le hA.1 hA.2⟩
  have hb' : stp r b ∈ QLe Q := ⟨stp_QP hb.1, TinExt.stp_le hb.1 (by rw [hb.2, sub_self]; exact Matrix.PosSemidef.zero)⟩
  have hdist : L1d (stp r b) B ≤ 2 * k * dl r := smpQ_dist hQ hQ1 hB
  have hT : L1d (stp r A) 0 ≤ k * trK QL := L1d_zero_le hA'
  have hTL : 0 ≤ k * trK QL := mul_nonneg (Nat.cast_nonneg _) (trK_nonneg hQL)
  -- the outer term
  have h1 := Tout_ge (r := r) hV hU hn hp hlam hν hA.1
  have h2 := ToutNu_close hV hU hα (div_pos hn' hp') hlam hνm hA'.1 hT
  -- the inner term
  have h3 : Tin p lam (sepPhi n u) r b = TinQ lam u Q (stp r b) := by
    rw [Tin_sep hn hlam.ne' hc, TinExt.tinQ_stp hc hlam hb.1 (by rw [hb.2, sub_self]; exact Matrix.PosSemidef.zero)]
    unfold TinRow TinStep
    congr 2
    funext η
    have hm0 : msq (Q - b r) = 0 := by rw [hb.2, sub_self]; exact CFC.sqrt_zero
    simp only [lfE, hm0, Matrix.zero_mulVec, add_zero, integral_const, probReal_univ, one_smul, Real.log_exp]
  have h4 := (abs_le.1 (TinExt.tinQ_lip hc hlam hb' hB)).1
  have h5 := (abs_le.1 (ipP_sub_le (QLe.wpath hA') (QLe.wpath hA') (QLe.wpath hb') (QLe.wpath hB))).2
  have h6 : L1d (stp r A) (stp r A) = 0 := by simp [L1d, nF, frob]
  rw [h6, mul_zero, zero_add] at h5
  have h7 : ipP (stp r A) (stp r b) = dl r * ∑ l ∈ range (r + 1), frob (A l) (b l) :=
    integral_floor (fun l => frob (A l) (b l)) r
  have h8 := eq_split_lip (typeU_zero_good (n := n) hV hn hp hlam hQL hν)
    ⟨_, by have := c.2; positivity, sepPhi_norm_lip hc⟩ hr hA.1 hb.1
  have h9 := mul_le_mul_of_nonneg_left hdist (TinExt.CT_nonneg (c := c) (k := k) hlam.le)
  have h10 := mul_le_mul_of_nonneg_left hdist hTL
  have h11 : lam / 2 * (ipP (stp r A) (stp r b) - ipP (stp r A) B) ≤ lam / 2 * (k * trK QL * (2 * k * dl r)) :=
    mul_le_mul_of_nonneg_left (h5.trans h10) (by positivity)
  simp only [Sys.P, Bfun]
  rw [h8, h3, ← h7]
  simp only [Pnu, Loss.u]
  have e : lam / 2 * (frob (A r) Q - ipP (stp r A) (stp r b)) = lam / 2 * frob (A r) Q - lam / 2 * ipP (stp r A) (stp r b) := by ring
  rw [e]
  rw [mul_sub] at h11
  have e2 : (lam / 2 * (k * trK QL) + TinExt.CT lam c k) * (2 * k * dl r) =
    lam / 2 * (k * trK QL * (2 * k * dl r)) + TinExt.CT lam c k * (2 * k * dl r) := by ring
  rw [e2]
  linarith

/-- `𝒮^ν ≤ 𝒮_{n,r} − (λn)⁻¹ log Z_{p,ν} + error`. -/
lemma Snu_le_Snr (hn : 0 < n) (hp : 0 < p) (hr : 1 ≤ r) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {ν : Fin m → ℝ}
    (hν : IsType p ν) {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) {QL : KM k} (hℓ : (Loss.lip u QL).OK) :
    Snu α lam V μ (.lip u QL) ν ≤ (((Sys.mk lam (typeU p V μ ν) fun _ => sepPhi n u).Snr r QL (Qty V ν) -
      (lam * n)⁻¹ * log (Wty p μ ν) + (eAl α lam (∑ x, |log (μ x)|) (k * trK QL) ((n : ℝ) / p) +
        (lam / 2 * (k * trK QL) + TinExt.CT lam c k) * (2 * k * dl r)) : ℝ) : EReal) := by
  have hQL := hℓ.2.1
  have h0 := typeU_zero_good (n := n) hV hn hp hlam hQL hν
  obtain ⟨C, hC⟩ := rough_P_bdd (r := r) hn hp hlam hQL h0.hQR h0.outer h0.prob (sepPhi_rough (n := n) hℓ (typeSet p V ν))
  set S := Sys.mk lam (typeU p V μ ν) fun _ => sepPhi n u
  set E := eAl α lam (∑ x, |log (μ x)|) (k * trK QL) ((n : ℝ) / p) + (lam / 2 * (k * trK QL) + TinExt.CT lam c k) * (2 * k * dl r)
  have hAne : (KA r QL).Nonempty := ⟨0, monoT_zero, by simpa using hQL⟩
  refine iSup₂_le fun B hB => EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_
  have hy' := EReal.coe_lt_coe_iff.1 hy
  set b := smpQ r (Qty V ν) B
  have hb : b ∈ KB r (Qty V ν) := smpQ_KB h0.hQR hB
  have hbb : ∀ B' ∈ KB r (Qty V ν), BddBelow ((fun A => S.P r (Qty V ν) A B') '' KA r QL) := fun B' hB' =>
    ⟨-C, by rintro _ ⟨A', hA', rfl⟩; exact neg_le_of_abs_le (hC A' hA' B' hB')⟩
  have h1 : sInf ((fun A => S.P r (Qty V ν) A b) '' KA r QL) ≤ S.Snr r QL (Qty V ν) := by
    refine le_csSup ⟨C, ?_⟩ ⟨b, hb, rfl⟩
    rintro _ ⟨B', hB', rfl⟩
    obtain ⟨A, hA⟩ := hAne
    exact (csInf_le (hbb B' hB') (Set.mem_image_of_mem _ hA)).trans (le_of_abs_le (hC A hA B' hB'))
  obtain ⟨_, ⟨A, hA, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hAne.image fun A => S.P r (Qty V ν) A b)
    (show sInf ((fun A => S.P r (Qty V ν) A b) '' KA r QL) < y + (lam * n)⁻¹ * log (Wty p μ ν) - E by linarith)
  have h2 : Pnu α lam V μ (.lip u QL) ν (stp r A) B - E ≤ S.P r (Qty V ν) A b - (lam * n)⁻¹ * log (Wty p μ ν) :=
    Pnu_le_P (r := r) hV hU hn hp hr hα hlam hν hc hQL hA hB
  have hA' : stp r A ∈ (Loss.lip u QL).𝒜 := ⟨stp_QP hA.1, TinExt.stp_le hA.1 hA.2⟩
  refine (iInf₂_le (stp r A) hA').trans (EReal.coe_le_coe_iff.2 ?_)
  dsimp only at hlt
  linarith

/-- `thm:matrix_typeall` (a) for Lipschitz losses. -/
lemma typeall_a_lip {α : ℝ} (hα : 0 < α) {u : (Fin k → ℝ) → ℝ} {QL : KM k} (hℓ : (Loss.lip u QL).OK)
    {lam : ℝ} (hlam : 0 < lam) {n p : ℕ → ℕ} (hs : Sizes α n p) : TypeAllA α lam V μ (.lip u QL) n p := by
  classical
  intro ε hε
  obtain ⟨c, hc⟩ := hℓ.1
  have hQL := hℓ.2.1
  obtain ⟨C, hC, key⟩ := thm_lowerall_k_unif k
  -- the types: a violating one if there is any
  set bad : ℕ → (Fin m → ℝ) → Prop := fun j ν => ¬ Snu α lam V μ (.lip u QL) ν ≤ ((Fnu (n j) (p j) lam V μ u ν + ε : ℝ) : EReal)
  have hex : ∀ j, ∃ ν, IsType (p j) ν ∧ ((∃ ν', IsType (p j) ν' ∧ bad j ν') → bad j ν) := fun j => by
    by_cases h : ∃ ν', IsType (p j) ν' ∧ bad j ν'
    · obtain ⟨ν, h1, h2⟩ := h; exact ⟨ν, h1, fun _ => h2⟩
    · exact ⟨_, ⟨fun _ => ⟨0, hV.ne⟩, rfl⟩, fun h' => absurd h' h⟩
  choose νs hνs hbad using hex
  -- the depth
  have hr6 : Tendsto (fun r : ℕ => ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have e1 : Tendsto (fun r : ℕ => C * lam * trace QL * 1 * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) := by
    simpa using hr6.const_mul (C * lam * trace QL * 1)
  have e2 : Tendsto (fun r : ℕ => (lam / 2 * (k * trK QL) + TinExt.CT lam c k) * (2 * k * dl r)) atTop (𝓝 0) := by
    simpa using (dl_tendsto.const_mul (2 * (k : ℝ))).const_mul (lam / 2 * (k * trK QL) + TinExt.CT lam c k)
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := (((e1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and
    (e2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).and (eventually_ge_atTop 1)).exists
  have h0 := fun j => typeU_zero_good (n := n j) hV (hs.pos j).1 (hs.pos j).2 hlam hQL (hνs j)
  have h1 := key (tL := trace QL) (tR := 1) (QL := fun _ => QL) (QR := fun j => Qty V (νs j))
    (SR := fun j => typeSet (p j) V (νs j)) (π₀ := fun j => typeU (p j) V μ (νs j)) (Φ := fun j _ => sepPhi (n j) u)
    hα hs hlam (fun _ => hQL) (fun j => (h0 j).hQR) (fun _ => le_rfl) (fun j => trK_Qty hU ((hνs j).mem (hs.pos j).2))
    (fun j => (h0 j).outer) (fun j => (h0 j).prob) (fun j => sepPhi_rough hℓ _) r hr (ε / 4) (by positivity)
  have h2 := ((eAl_tendsto hα lam (∑ x, |log (μ x)|) (k * trK QL)).comp hs.ratio).eventually
    (gt_mem_nhds (show 0 < ε / 4 by positivity))
  filter_upwards [h1, h2] with j hj1 hj2
  suffices h : ¬ bad j (νs j) by
    intro ν hν
    by_contra hcon
    exact h (hbad j ⟨ν, hν, hcon⟩)
  intro hb
  refine hb ((Snu_le_Snr (r := r) hV hU (hs.pos j).1 (hs.pos j).2 hr hα hlam (hνs j) hc hℓ).trans (EReal.coe_le_coe_iff.2 ?_))
  have h3 := FF_typeU_lip hc (hs.pos j).1 (hs.pos j).2 hlam hV (hνs j)
  rw [h3] at hj1
  simp only [Function.comp_apply] at hj2
  linarith

/-- **`thm:matrix_typeall` (a)** (product sets at every temperature, lower bound):
`liminf_n min_{ν ∈ 𝒫_p(Λ)} (F_{n,ν}(λ) − 𝒮^ν(λ)) ≥ 0`. -/
theorem thm_matrix_typeall_a {α : ℝ} (hα : 0 < α) {ℓ : Loss k}
    (hℓ : ℓ.OK) {lam : ℝ} (hlam : 0 < lam) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ ν, IsType (p j) ν →
      Snu α lam V μ ℓ ν ≤ ((Fnu (n j) (p j) lam V μ ℓ.u ν + ε : ℝ) : EReal) := by
  cases ℓ with
  | lip u QL => exact typeall_a_lip hV hU hα hℓ hlam hs
  | quad H =>
    intro ε hε
    have hH : H.PosDef := hℓ
    obtain ⟨hTlip, e, he, hgap⟩ := lem_huber (k := k) hH hlam
    obtain ⟨T, hT1, hT⟩ := ((eventually_ge_atTop (1 : ℝ)).and (he.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))).exists
    obtain ⟨⟨c, hc⟩, -⟩ := hTlip T hT1
    obtain ⟨g1, g2⟩ := hgap T hT1 hV hU
    filter_upwards [typeall_a_lip hV hU hα (lip_OK hc) hlam hs (ε / 2) (by positivity)] with j hj ν hν
    have hνm := hν.mem (hs.pos j).2
    have h1 := (g1 (n j) (p j) (hs.pos j).1 (hs.pos j).2 ν hν).1
    have h2 : Snu α lam V μ (.quad H) ν ≤ Snu α lam V μ (.lip (uTr H T) (((k : ℝ) * (c : ℝ) ^ 2) • (1 : KM k))) ν + ((ε / 2 : ℝ) : EReal) := by
      refine iSup₂_le fun B hB => ?_
      refine le_trans ?_ (add_le_add_left (le_iSup₂ (f := fun B (_ : B ∈ QLe (Qty V ν)) =>
        ⨅ A ∈ (Loss.lip (uTr H T) (((k : ℝ) * (c : ℝ) ^ 2) • (1 : KM k))).𝒜,
          ((Pnu α lam V μ (.lip (uTr H T) (((k : ℝ) * (c : ℝ) ^ 2) • (1 : KM k))) ν A B : ℝ) : EReal)) B hB) _)
      refine EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)) |>.1 ?_
      refine le_iInf₂ fun A hA => ?_
      refine EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)) |>.2 ?_
      refine (iInf₂_le A hA.1).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have h3 := (g2 ν hνm B hB).2
      simp only [Pnu, Loss.u]
      linarith
    refine h2.trans ((add_le_add_left (hj ν hν) _).trans ?_)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [Loss.u] at h1 ⊢
    linarith

end Compare

end GaussianComparison.Cascade
