/-
Paper III, `sec:hier`: calculus of the cascade recursion `Trec` (used for `thm:hierid`).

* `pn ξ = Σ_l Σ_e |ξ_l(e)|`, the `ℓ¹` norm of a path.
* `ExpB h`: `h` is measurable and `|h ξ| ≤ C e^{c pn ξ}`. Such functions are integrable against the path measure,
  and against one level.
* `LipP K ℓ`: `|ℓ ξ − ℓ ξ'| ≤ K pn(ξ − ξ')`. The recursion `Trec` preserves it.
-/
import GaussianComparison.Limit.Hier

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

variable {n p r : ℕ}

/-! ### Norms and exponential moments -/

/-- `Σ_e |ζ_e|` for one vertex. -/
def vn (ζ : DNoise n p → ℝ) : ℝ := ∑ e, |ζ e|

/-- `pn ξ = Σ_l Σ_e |ξ_l(e)|`. -/
def pn (ξ : HPath n p r) : ℝ := ∑ l, vn (ξ l)

lemma vn_nonneg (ζ : DNoise n p → ℝ) : 0 ≤ vn ζ := sum_nonneg fun _ _ => abs_nonneg _

lemma pn_nonneg (ξ : HPath n p r) : 0 ≤ pn ξ := sum_nonneg fun _ _ => vn_nonneg _

lemma integrable_exp_abs_N01 (c : ℝ) :
    Integrable (fun x : ℝ => exp (c * |x|)) (ProbabilityTheory.gaussianReal 0 1) := by
  refine ((ProbabilityTheory.integrable_exp_mul_gaussianReal c).add
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  simp only [Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [exp_pos (-c * x)]
  · rw [abs_of_nonpos hx]
    have : exp (c * -x) = exp (-c * x) := by ring_nf
    rw [this]; linarith [exp_pos (c * x)]

lemma exp_vn_eq (c : ℝ) (ζ : DNoise n p → ℝ) : exp (c * vn ζ) = ∏ e, exp (c * |ζ e|) := by
  rw [vn, mul_sum, exp_sum]

lemma integrable_exp_vn (c : ℝ) : Integrable (fun ζ : DNoise n p → ℝ => exp (c * vn ζ)) (dGauss n p) := by
  simp_rw [exp_vn_eq]
  exact Integrable.fintype_prod (f := fun _ x => exp (c * |x|)) fun _ => integrable_exp_abs_N01 c

lemma exp_pn_eq (c : ℝ) (ξ : HPath n p r) : exp (c * pn ξ) = ∏ l, exp (c * vn (ξ l)) := by
  rw [pn, mul_sum, exp_sum]

lemma integrable_exp_pn (c : ℝ) : Integrable (fun ξ : HPath n p r => exp (c * pn ξ)) (pathGauss n p r) := by
  simp_rw [exp_pn_eq]
  exact Integrable.fintype_prod (f := fun _ ζ => exp (c * vn ζ)) fun _ => integrable_exp_vn c

lemma continuous_vn : Continuous (vn (n := n) (p := p)) := by
  unfold vn; fun_prop

lemma continuous_pn : Continuous (pn (n := n) (p := p) (r := r)) := by
  unfold pn; exact continuous_finsetSum _ fun l _ => continuous_vn.comp (continuous_apply l)

instance : IsProbabilityMeasure (dGauss n p) := by unfold dGauss; infer_instance
instance : IsProbabilityMeasure (pathGauss n p r) := by unfold pathGauss; infer_instance

/-- Measurable with an exponential bound. -/
def ExpB (h : HPath n p r → ℝ) : Prop := Measurable h ∧ ∃ C c : ℝ, ∀ ξ, |h ξ| ≤ C * exp (c * pn ξ)

/-- Measurable with an exponential bound, one vertex. -/
def ExpV (h : (DNoise n p → ℝ) → ℝ) : Prop := Measurable h ∧ ∃ C c : ℝ, ∀ ζ, |h ζ| ≤ C * exp (c * vn ζ)

lemma ExpB.integrable {h : HPath n p r → ℝ} (hh : ExpB h) : Integrable h (pathGauss n p r) := by
  obtain ⟨hm, C, c, hb⟩ := hh
  refine ((integrable_exp_pn c).const_mul C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]; exact hb ξ

lemma ExpV.integrable {h : (DNoise n p → ℝ) → ℝ} (hh : ExpV h) : Integrable h (dGauss n p) := by
  obtain ⟨hm, C, c, hb⟩ := hh
  refine ((integrable_exp_vn c).const_mul C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs]; exact hb ζ

/-! ### Updates -/

lemma pn_update (ξ : HPath n p r) (d : Fin (r + 1)) (ζ : DNoise n p → ℝ) :
    pn (Function.update ξ d ζ) = pn ξ - vn (ξ d) + vn ζ := by
  unfold pn
  rw [← Finset.add_sum_erase _ _ (mem_univ d), ← Finset.add_sum_erase _ _ (mem_univ d)]
  simp only [Function.update_self]
  have : ∑ x ∈ univ.erase d, vn (Function.update ξ d ζ x) = ∑ x ∈ univ.erase d, vn (ξ x) :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
  rw [this]; ring

lemma vn_le_pn (ξ : HPath n p r) (d : Fin (r + 1)) : vn (ξ d) ≤ pn ξ :=
  single_le_sum (f := fun l => vn (ξ l)) (fun _ _ => vn_nonneg _) (mem_univ d)

lemma pn_update_le (ξ : HPath n p r) (d : Fin (r + 1)) (ζ : DNoise n p → ℝ) :
    pn (Function.update ξ d ζ) ≤ pn ξ + vn ζ := by
  rw [pn_update]; linarith [vn_nonneg (ξ d)]

lemma pn_le_update (ξ : HPath n p r) (d : Fin (r + 1)) (ζ : DNoise n p → ℝ) :
    pn ξ ≤ pn (Function.update ξ d ζ) + vn (ξ d) := by
  rw [pn_update]; linarith [vn_nonneg ζ]

lemma measurable_update_path (d : Fin (r + 1)) :
    Measurable (fun q : HPath n p r × (DNoise n p → ℝ) => Function.update q.1 d q.2) :=
  measurable_update' (a := d)

/-- Integrating out one level does not change the path integral. -/
lemma integral_update_path {f : HPath n p r → ℝ} (hf : Integrable f (pathGauss n p r)) (d : Fin (r + 1)) :
    ∫ ξ, (∫ ζ, f (Function.update ξ d ζ) ∂dGauss n p) ∂pathGauss n p r = ∫ ξ, f ξ ∂pathGauss n p r := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => DNoise n p → ℝ) d
  have hmp : MeasurePreserving e (pathGauss n p r) ((dGauss n p).prod (Measure.pi fun _ : Fin r => dGauss n p)) :=
    measurePreserving_piFinSuccAbove (fun _ => dGauss n p) d
  have hsymm : ∀ z, e.symm z = Fin.insertNth d z.1 z.2 := fun z => rfl
  have hupd : ∀ ξ ζ, Function.update ξ d ζ = Fin.insertNth d ζ (e ξ).2 := fun ξ ζ => by
    have : ξ = Fin.insertNth d (e ξ).1 (e ξ).2 := by rw [← hsymm, e.symm_apply_apply]
    conv_lhs => rw [this]
    rw [Fin.update_insertNth]
  set g : (Fin r → (DNoise n p → ℝ)) → ℝ := fun y => ∫ ζ, f (Fin.insertNth d ζ y) ∂dGauss n p
  have hfi : Integrable (fun z => f (e.symm z)) ((dGauss n p).prod (Measure.pi fun _ : Fin r => dGauss n p)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp (by simpa [Function.comp_def] using hf)
  have hL : ∫ ξ, (∫ ζ, f (Function.update ξ d ζ) ∂dGauss n p) ∂pathGauss n p r =
      ∫ z, g z.2 ∂((dGauss n p).prod (Measure.pi fun _ : Fin r => dGauss n p)) := by
    rw [← hmp.integral_comp' (fun z => g z.2)]
    simp only [g, hupd]
  have hgi : Integrable g (Measure.pi fun _ : Fin r => dGauss n p) := by
    simpa [g, hsymm] using hfi.integral_prod_right
  have hmap : ((dGauss n p).prod (Measure.pi fun _ : Fin r => dGauss n p)).map Prod.snd =
      Measure.pi fun _ : Fin r => dGauss n p := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hR : ∫ ξ, f ξ ∂pathGauss n p r =
      ∫ z, f (e.symm z) ∂((dGauss n p).prod (Measure.pi fun _ : Fin r => dGauss n p)) := by
    rw [← hmp.integral_comp' (fun z => f (e.symm z))]; simp
  rw [hL, hR, ← integral_map measurable_snd.aemeasurable (by rw [hmap]; exact hgi.aestronglyMeasurable), hmap,
    integral_prod_symm _ hfi]
  rfl

/-! ### Structure of the recursion -/

/-- The level integrated at step `m + 1` of `Trec`. -/
def lev (r m : ℕ) : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩

lemma Trec_succ (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) (m : ℕ) (ξ : HPath n p r) :
    Trec κ leaf (m + 1) ξ = -(κ (r - m))⁻¹ *
      log (∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) ∂dGauss n p) := rfl

/-- `Trec m` does not depend on the levels below `r − m`. -/
lemma Trec_update_deep (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) :
    ∀ m (l : Fin (r + 1)), r - m < l → ∀ ξ ζ, Trec κ leaf m (Function.update ξ l ζ) = Trec κ leaf m ξ := by
  intro m
  induction m with
  | zero => intro l hl; exact absurd hl (by omega)
  | succ m ih =>
    intro l hl ξ ζ
    have key : ∀ ζ', Trec κ leaf m (Function.update (Function.update ξ l ζ) (lev r m) ζ') =
        Trec κ leaf m (Function.update ξ (lev r m) ζ') := fun ζ' => by
      by_cases hld : l = lev r m
      · subst hld; simp only [Function.update_idem]
      · have hlt : r - m < l := by
          have : (l : ℕ) ≠ r - m := fun h => hld (Fin.ext h)
          have : (lev r m : ℕ) = r - m := rfl
          omega
        rw [Function.update_comm hld, ih l hlt]
    rw [Trec_succ, Trec_succ]
    simp_rw [key]

/-- `pn` of a difference. -/
def pd (ξ ξ' : HPath n p r) : ℝ := pn (ξ - ξ')

lemma pd_update_same (ξ ξ' : HPath n p r) (d : Fin (r + 1)) (ζ : DNoise n p → ℝ) :
    pd (Function.update ξ d ζ) (Function.update ξ' d ζ) ≤ pd ξ ξ' := by
  unfold pd
  have : Function.update ξ d ζ - Function.update ξ' d ζ = Function.update (ξ - ξ') d 0 := by
    ext l e; by_cases h : l = d
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [this]
  have h0 : vn (0 : DNoise n p → ℝ) = 0 := by simp [vn]
  have := pn_update (ξ - ξ') d 0
  rw [h0] at this; linarith [vn_nonneg ((ξ - ξ') d)]

lemma pd_update_zero (ξ : HPath n p r) (d : Fin (r + 1)) (ζ : DNoise n p → ℝ) :
    pd (Function.update ξ d ζ) (Function.update ξ d 0) = vn ζ := by
  unfold pd pn
  rw [← Finset.add_sum_erase _ _ (mem_univ d)]
  have : ∑ x ∈ univ.erase d, vn ((Function.update ξ d ζ - Function.update ξ d 0) x) = 0 :=
    sum_eq_zero fun x hx => by
      simp [Function.update_of_ne (ne_of_mem_erase hx), vn]
  rw [this]; simp

lemma pd_le_dist (ξ ξ' : HPath n p r) :
    pd ξ ξ' ≤ ((r + 1) * Fintype.card (DNoise n p) : ℝ) * dist ξ ξ' := by
  unfold pd pn vn
  have h : ∀ l e, |(ξ - ξ') l e| ≤ dist ξ ξ' := fun l e => by
    rw [Pi.sub_apply, Pi.sub_apply, ← Real.dist_eq]
    exact (dist_le_pi_dist (ξ l) (ξ' l) e).trans (dist_le_pi_dist ξ ξ' l)
  calc ∑ l, ∑ e, |(ξ - ξ') l e| ≤ ∑ l : Fin (r + 1), ∑ e : DNoise n p, dist ξ ξ' :=
        sum_le_sum fun l _ => sum_le_sum fun e _ => h l e
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- Lipschitz in the path `ℓ¹` norm. -/
def LipP (K : ℝ) (ℓ : HPath n p r → ℝ) : Prop := ∀ ξ ξ', |ℓ ξ - ℓ ξ'| ≤ K * pd ξ ξ'

lemma LipP.mono {K K' : ℝ} {ℓ : HPath n p r → ℝ} (hl : LipP K ℓ) (hK : K ≤ K') : LipP K' ℓ := fun ξ ξ' =>
  (hl ξ ξ').trans (mul_le_mul_of_nonneg_right hK (pn_nonneg _))

lemma LipP.continuous {K : ℝ} {ℓ : HPath n p r → ℝ} (h : LipP K ℓ) (hK : 0 ≤ K) : Continuous ℓ := by
  have : LipschitzWith (Real.toNNReal (K * ((r + 1) * Fintype.card (DNoise n p)))) ℓ := by
    refine LipschitzWith.of_dist_le_mul fun ξ ξ' => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), mul_assoc]
    exact (h ξ ξ').trans (mul_le_mul_of_nonneg_left (pd_le_dist ξ ξ') hK)
  exact this.continuous

/-- The level integrand `ζ ↦ e^{−κY(ξ[d ↦ ζ])}`: integrable, with a positive integral. -/
lemma lev_integrable {K κ : ℝ} {Y : HPath n p r → ℝ} (hY : LipP K Y) (hK : 0 ≤ K) (hκ : 0 < κ)
    (d : Fin (r + 1)) (ξ : HPath n p r) :
    Integrable (fun ζ => exp (-κ * Y (Function.update ξ d ζ))) (dGauss n p) := by
  refine ExpV.integrable ⟨?_, exp (-κ * Y (Function.update ξ d 0)), κ * K, fun ζ => ?_⟩
  · exact (continuous_exp.comp (continuous_const.mul ((hY.continuous hK).comp
      (continuous_const.update d continuous_id)))).measurable
  · rw [abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
    have h1 := hY (Function.update ξ d ζ) (Function.update ξ d 0)
    rw [pd_update_zero] at h1
    have := (abs_le.1 h1).1
    nlinarith

lemma lev_pos {K κ : ℝ} {Y : HPath n p r → ℝ} (hY : LipP K Y) (hK : 0 ≤ K) (hκ : 0 < κ)
    (d : Fin (r + 1)) (ξ : HPath n p r) :
    0 < ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) ∂dGauss n p :=
  integral_exp_pos (lev_integrable hY hK hκ d ξ)

/-- Comparison of the level integrals at two paths. -/
lemma lev_le {K κ : ℝ} {Y : HPath n p r → ℝ} (hY : LipP K Y) (hK : 0 ≤ K) (hκ : 0 < κ)
    (d : Fin (r + 1)) (ξ ξ' : HPath n p r) :
    ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) ∂dGauss n p ≤
      exp (κ * K * pd ξ ξ') * ∫ ζ, exp (-κ * Y (Function.update ξ' d ζ)) ∂dGauss n p := by
  rw [← integral_const_mul]
  refine integral_mono (lev_integrable hY hK hκ d ξ) ((lev_integrable hY hK hκ d ξ').const_mul _) fun ζ => ?_
  rw [← exp_add, exp_le_exp]
  have h1 := hY (Function.update ξ d ζ) (Function.update ξ' d ζ)
  have h2 := pd_update_same ξ ξ' d ζ
  have := (abs_le.1 h1).1
  have : K * pd (Function.update ξ d ζ) (Function.update ξ' d ζ) ≤ K * pd ξ ξ' := mul_le_mul_of_nonneg_left h2 hK
  nlinarith

/-- `Trec` preserves `LipP K`. -/
lemma Trec_lip {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {leaf : HPath n p r → ℝ}
    (hl : LipP K leaf) : ∀ m ≤ r, LipP K (Trec κ leaf m) := by
  intro m
  induction m with
  | zero => intro _; exact hl
  | succ m ih =>
    intro hm ξ ξ'
    have hκd : 0 < κ (r - m) := hκ _ (by omega) (by omega)
    have hY := ih (by omega)
    rw [Trec_succ, Trec_succ]
    have hp := lev_pos hY hK hκd (lev r m) ξ
    have hp' := lev_pos hY hK hκd (lev r m) ξ'
    have h1 := lev_le hY hK hκd (lev r m) ξ ξ'
    have h2 := lev_le hY hK hκd (lev r m) ξ' ξ
    have hsym : pd ξ' ξ = pd ξ ξ' := by
      unfold pd pn vn; congr 1; ext l; congr 1; ext e; simp [abs_sub_comm]
    rw [hsym] at h2
    have l1 := log_le_log hp h1
    have l2 := log_le_log hp' h2
    rw [log_mul (exp_pos _).ne' hp'.ne', log_exp] at l1
    rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at l2
    set a := log (∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) ∂dGauss n p)
    set b := log (∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ' (lev r m) ζ)) ∂dGauss n p)
    have hinv : 0 < (κ (r - m))⁻¹ := inv_pos.2 hκd
    rw [abs_le]
    constructor
    · have : -(κ (r - m))⁻¹ * a - -(κ (r - m))⁻¹ * b = (κ (r - m))⁻¹ * (b - a) := by ring
      rw [this]
      have : (κ (r - m))⁻¹ * (κ (r - m) * K * pd ξ ξ') = K * pd ξ ξ' := by field_simp
      nlinarith
    · have : -(κ (r - m))⁻¹ * a - -(κ (r - m))⁻¹ * b = (κ (r - m))⁻¹ * (b - a) := by ring
      rw [this]
      have : (κ (r - m))⁻¹ * (κ (r - m) * K * pd ξ ξ') = K * pd ξ ξ' := by field_simp
      nlinarith

/-! ### Tilted averages -/

/-- The recursive tilted average: `Wavg 0 D = D`, and `Wavg (m+1) D ξ` averages `Wavg m D` over level `r − m` with
weight `e^{−κ Y_m}/E e^{−κ Y_m}`, `Y_m = Trec m`. -/
def Wavg (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) (D : HPath n p r → ℝ) : ℕ → HPath n p r → ℝ
  | 0 => D
  | m + 1 => fun ξ =>
    (∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) *
        Wavg κ leaf D m (Function.update ξ (lev r m) ζ) ∂dGauss n p) /
      ∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) ∂dGauss n p

lemma Wavg_succ (κ : ℕ → ℝ) (leaf D : HPath n p r → ℝ) (m : ℕ) :
    Wavg κ leaf D (m + 1) = fun ξ =>
      (∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) *
          Wavg κ leaf D m (Function.update ξ (lev r m) ζ) ∂dGauss n p) /
        ∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) ∂dGauss n p := rfl

lemma vn_le_exp (ζ : DNoise n p → ℝ) : vn ζ ≤ exp (vn ζ) := by
  linarith [add_one_le_exp (vn ζ)]

lemma integrable_lin_exp_vn (A B c : ℝ) :
    Integrable (fun ζ : DNoise n p → ℝ => (A + B * vn ζ) * exp (c * vn ζ)) (dGauss n p) := by
  have h1 : Integrable (fun ζ : DNoise n p → ℝ => vn ζ * exp (c * vn ζ)) (dGauss n p) := by
    refine (integrable_exp_vn (c + 1)).mono' ((continuous_vn.mul (continuous_exp.comp
      (continuous_const.mul continuous_vn))).aestronglyMeasurable) (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (vn_nonneg ζ) (exp_pos _).le), add_mul, one_mul, exp_add]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (vn_le_exp ζ) (exp_pos _).le
  have := ((integrable_exp_vn c).const_mul A).add (h1.const_mul B)
  refine this.congr (Eventually.of_forall fun ζ => ?_)
  simp only [Pi.add_apply]; ring

/-- The tilted moment constant `C(c) = E[vn e^{c vn}] / E[e^{−c vn}]`. -/
def tiltC (c : ℝ) : ℝ :=
  (∫ ζ, vn ζ * exp (c * vn ζ) ∂dGauss n p) / ∫ ζ, exp (-c * vn ζ) ∂dGauss n p

/-- A tilted average of a function of linear growth has linear growth. -/
lemma tilt_bound {K κ a b : ℝ} {Y : HPath n p r → ℝ} (hY : LipP K Y) (hK : 0 ≤ K) (hκ : 0 < κ) (hb : 0 ≤ b)
    (d : Fin (r + 1)) (ξ : HPath n p r) {g : HPath n p r → ℝ} (hgm : Measurable g)
    (hg : ∀ ξ, |g ξ| ≤ a + b * pn ξ) :
    Integrable (fun ζ => exp (-κ * Y (Function.update ξ d ζ)) * g (Function.update ξ d ζ)) (dGauss n p) ∧
    |(∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) * g (Function.update ξ d ζ) ∂dGauss n p) /
      ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) ∂dGauss n p| ≤
      a + b * pn ξ + b * tiltC (n := n) (p := p) (κ * K) := by
  set E0 := exp (-κ * Y (Function.update ξ d 0))
  have hE0 : 0 < E0 := exp_pos _
  have hup : ∀ ζ, exp (-κ * Y (Function.update ξ d ζ)) ≤ E0 * exp (κ * K * vn ζ) := fun ζ => by
    rw [← exp_add, exp_le_exp]
    have h1 := hY (Function.update ξ d ζ) (Function.update ξ d 0)
    rw [pd_update_zero] at h1
    have := (abs_le.1 h1).1
    nlinarith
  have hlo : ∀ ζ, E0 * exp (-(κ * K) * vn ζ) ≤ exp (-κ * Y (Function.update ξ d ζ)) := fun ζ => by
    rw [← exp_add, exp_le_exp]
    have h1 := hY (Function.update ξ d ζ) (Function.update ξ d 0)
    rw [pd_update_zero] at h1
    have := (abs_le.1 h1).2
    nlinarith
  have hYc : Continuous fun ζ => Y (Function.update ξ d ζ) :=
    (hY.continuous hK).comp (continuous_const.update d continuous_id)
  have hFm : Measurable fun ζ => exp (-κ * Y (Function.update ξ d ζ)) :=
    (continuous_exp.comp (continuous_const.mul hYc)).measurable
  have hgu : Measurable fun ζ => g (Function.update ξ d ζ) :=
    hgm.comp ((measurable_update_path d).comp (measurable_const.prodMk measurable_id))
  have hgb : ∀ ζ, |g (Function.update ξ d ζ)| ≤ (a + b * pn ξ) + b * vn ζ := fun ζ => by
    have := hg (Function.update ξ d ζ)
    have := pn_update_le ξ d ζ
    nlinarith
  have hdom : ∀ ζ, |exp (-κ * Y (Function.update ξ d ζ)) * g (Function.update ξ d ζ)| ≤
      E0 * (((a + b * pn ξ) + b * vn ζ) * exp (κ * K * vn ζ)) := fun ζ => by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-κ * Y (Function.update ξ d ζ)) * |g (Function.update ξ d ζ)|
        ≤ (E0 * exp (κ * K * vn ζ)) * ((a + b * pn ξ) + b * vn ζ) :=
          mul_le_mul (hup ζ) (hgb ζ) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hint : Integrable (fun ζ => exp (-κ * Y (Function.update ξ d ζ)) * g (Function.update ξ d ζ)) (dGauss n p) :=
    ((integrable_lin_exp_vn (a + b * pn ξ) b (κ * K)).const_mul E0).mono' (hFm.mul hgu).aestronglyMeasurable
      (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact hdom ζ)
  refine ⟨hint, ?_⟩
  have hIint := lev_integrable hY hK hκ d ξ
  have hIpos := lev_pos hY hK hκ d ξ
  rw [abs_div, abs_of_pos hIpos, div_le_iff₀ hIpos]
  -- |∫ F g| ≤ ∫ F |g| ≤ ∫ F ((a + b pn ξ) + b vn ζ)
  have hFvn : Integrable (fun ζ => exp (-κ * Y (Function.update ξ d ζ)) * vn ζ) (dGauss n p) := by
    refine ((integrable_lin_exp_vn 0 1 (κ * K)).const_mul E0).mono' (hFm.mul continuous_vn.measurable).aestronglyMeasurable
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (vn_nonneg ζ)]
    calc exp (-κ * Y (Function.update ξ d ζ)) * vn ζ ≤ (E0 * exp (κ * K * vn ζ)) * vn ζ :=
          mul_le_mul_of_nonneg_right (hup ζ) (vn_nonneg ζ)
      _ = _ := by ring
  have step1 : |∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) * g (Function.update ξ d ζ) ∂dGauss n p| ≤
      (a + b * pn ξ) * (∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) ∂dGauss n p) +
        b * ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) * vn ζ ∂dGauss n p := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hIint.const_mul _) (hFvn.const_mul _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono hint.abs ((hIint.const_mul _).add (hFvn.const_mul _))
      fun ζ => ?_)
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have := hgb ζ
    have hF := (exp_pos (-κ * Y (Function.update ξ d ζ))).le
    nlinarith
  -- ∫ F vn ≤ C ∫ F
  have step2 : ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) * vn ζ ∂dGauss n p ≤
      tiltC (n := n) (p := p) (κ * K) * ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) ∂dGauss n p := by
    have hden : 0 < ∫ ζ, exp (-(κ * K) * vn ζ) ∂dGauss n p := integral_exp_pos (integrable_exp_vn _)
    have hnum : ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) * vn ζ ∂dGauss n p ≤
        E0 * ∫ ζ, vn ζ * exp (κ * K * vn ζ) ∂dGauss n p := by
      rw [← integral_const_mul]
      refine integral_mono hFvn ((integrable_lin_exp_vn 0 1 (κ * K)).const_mul E0 |>.congr
        (Eventually.of_forall fun ζ => by simp)) fun ζ => ?_
      calc exp (-κ * Y (Function.update ξ d ζ)) * vn ζ ≤ (E0 * exp (κ * K * vn ζ)) * vn ζ :=
            mul_le_mul_of_nonneg_right (hup ζ) (vn_nonneg ζ)
        _ = _ := by ring
    have hdenI : E0 * ∫ ζ, exp (-(κ * K) * vn ζ) ∂dGauss n p ≤
        ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) ∂dGauss n p := by
      rw [← integral_const_mul]
      exact integral_mono ((integrable_exp_vn _).const_mul _) hIint hlo
    unfold tiltC
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have hnn : 0 ≤ ∫ ζ, vn ζ * exp (κ * K * vn ζ) ∂dGauss n p :=
      integral_nonneg fun ζ => mul_nonneg (vn_nonneg ζ) (exp_pos _).le
    have hFvn_nn : 0 ≤ ∫ ζ, exp (-κ * Y (Function.update ξ d ζ)) * vn ζ ∂dGauss n p :=
      integral_nonneg fun ζ => mul_nonneg (exp_pos _).le (vn_nonneg ζ)
    nlinarith [mul_le_mul_of_nonneg_left hdenI hnn, mul_le_mul_of_nonneg_left hnum hden.le]
  nlinarith [mul_le_mul_of_nonneg_left step2 hb]

lemma measurable_lev_integral {G : HPath n p r → ℝ} (hG : Measurable G) (d : Fin (r + 1)) :
    Measurable fun ξ : HPath n p r => ∫ ζ, G (Function.update ξ d ζ) ∂dGauss n p := by
  have : StronglyMeasurable (Function.uncurry fun (ξ : HPath n p r) (ζ : DNoise n p → ℝ) =>
      G (Function.update ξ d ζ)) :=
    (hG.comp (measurable_update_path d)).stronglyMeasurable
  exact (this.integral_prod_right (ν := dGauss n p)).measurable

/-- **Derivative of the recursion in a parameter.** If the leaves `leaf θ` are `LipP K` and differentiable in `θ`
on an open set, with derivative of linear growth, then `Trec m` is differentiable in `θ` with derivative the tilted
average `Wavg m` of the leaf derivative, which again has linear growth (uniformly in `θ`). -/
theorem Trec_hasDerivAt {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {U : Set ℝ} (hU : IsOpen U) {leaf D : ℝ → HPath n p r → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hlip : ∀ θ ∈ U, LipP K (leaf θ)) (hder : ∀ θ ∈ U, ∀ ξ, HasDerivAt (fun θ => leaf θ ξ) (D θ ξ) θ)
    (hDm : ∀ θ ∈ U, Measurable (D θ)) (hDb : ∀ θ ∈ U, ∀ ξ, |D θ ξ| ≤ a + b * pn ξ) :
    ∀ m ≤ r, (∃ a', ∀ θ ∈ U, ∀ ξ, |Wavg κ (leaf θ) (D θ) m ξ| ≤ a' + b * pn ξ) ∧
      (∀ θ ∈ U, Measurable (Wavg κ (leaf θ) (D θ) m)) ∧
      ∀ θ ∈ U, ∀ ξ, HasDerivAt (fun θ => Trec κ (leaf θ) m ξ) (Wavg κ (leaf θ) (D θ) m ξ) θ := by
  intro m
  induction m with
  | zero => intro _; exact ⟨⟨a, hDb⟩, hDm, hder⟩
  | succ m ih =>
    intro hm
    obtain ⟨⟨a', ha'⟩, hWm, hWd⟩ := ih (by omega)
    set κd := κ (r - m)
    have hκd : 0 < κd := hκ _ (by omega) (by omega)
    set d := lev r m
    have hY : ∀ θ ∈ U, LipP K (Trec κ (leaf θ) m) := fun θ hθ => Trec_lip hK hκ (hlip θ hθ) m (by omega)
    refine ⟨⟨a' + b * tiltC (n := n) (p := p) (κd * K), fun θ hθ ξ => ?_⟩, fun θ hθ => ?_, fun θ0 hθ0 ξ => ?_⟩
    · have := (tilt_bound (hY θ hθ) hK hκd hb d ξ (hWm θ hθ) (ha' θ hθ)).2
      rw [Wavg_succ]
      linarith
    · rw [Wavg_succ]
      have hYc := ((hY θ hθ).continuous hK)
      exact (measurable_lev_integral (G := fun x => exp (-κd * Trec κ (leaf θ) m x) *
          Wavg κ (leaf θ) (D θ) m x)
          ((continuous_exp.comp (continuous_const.mul hYc)).measurable.mul (hWm θ hθ)) d).div
        (measurable_lev_integral (G := fun x => exp (-κd * Trec κ (leaf θ) m x))
          (continuous_exp.comp (continuous_const.mul hYc)).measurable d)
    · -- the derivative at θ0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU θ0 hθ0
      set F : ℝ → (DNoise n p → ℝ) → ℝ := fun θ ζ => exp (-κd * Trec κ (leaf θ) m (Function.update ξ d ζ))
      set F' : ℝ → (DNoise n p → ℝ) → ℝ := fun θ ζ =>
        F θ ζ * (-κd * Wavg κ (leaf θ) (D θ) m (Function.update ξ d ζ))
      have hmv : ∀ θ ∈ Metric.ball θ0 ε, ∀ x,
          |Trec κ (leaf θ) m x - Trec κ (leaf θ0) m x| ≤ ε * (a' + b * pn x) := fun θ hθ x => by
        have hcv := (convex_ball θ0 ε).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun θ => Trec κ (leaf θ) m x) (f' := fun θ => Wavg κ (leaf θ) (D θ) m x)
          (C := a' + b * pn x)
          (fun θ' hθ' => (hWd θ' (hball hθ') x).hasDerivWithinAt)
          (fun θ' hθ' => by rw [Real.norm_eq_abs]; exact ha' θ' (hball hθ') x)
          (Metric.mem_ball_self hε) hθ
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hcv
        have hnn : 0 ≤ a' + b * pn x := (abs_nonneg _).trans (ha' θ0 hθ0 x)
        have : |θ - θ0| ≤ ε := (Metric.mem_ball.1 hθ).le
        calc _ ≤ (a' + b * pn x) * |θ - θ0| := hcv
          _ ≤ (a' + b * pn x) * ε := mul_le_mul_of_nonneg_left this hnn
          _ = _ := by ring
      set E0 := exp (-κd * Trec κ (leaf θ0) m (Function.update ξ d 0))
      set A0 := a' + b * pn ξ
      have hA0 : 0 ≤ A0 := (abs_nonneg _).trans (ha' θ0 hθ0 ξ)
      set bound : (DNoise n p → ℝ) → ℝ := fun ζ =>
        (κd * E0 * exp (κd * ε * A0)) * ((A0 + b * vn ζ) * exp ((κd * K + κd * ε * b) * vn ζ))
      have hbound_int : Integrable bound (dGauss n p) := (integrable_lin_exp_vn A0 b _).const_mul _
      have hFle : ∀ θ ∈ Metric.ball θ0 ε, ∀ ζ,
          F θ ζ ≤ E0 * exp (κd * ε * A0) * exp ((κd * K + κd * ε * b) * vn ζ) := fun θ hθ ζ => by
        simp only [F]
        rw [← exp_add, ← exp_add, exp_le_exp]
        have h1 := hmv θ hθ (Function.update ξ d ζ)
        have h2 := hY θ0 hθ0 (Function.update ξ d ζ) (Function.update ξ d 0)
        rw [pd_update_zero] at h2
        have h3 := pn_update_le ξ d ζ
        have h1' := (abs_le.1 h1).1
        have h2' := (abs_le.1 h2).1
        have : ε * (a' + b * pn (Function.update ξ d ζ)) ≤ ε * A0 + ε * b * vn ζ := by
          have := mul_le_mul_of_nonneg_left h3 hb
          nlinarith
        nlinarith
      have hF'le : ∀ θ ∈ Metric.ball θ0 ε, ∀ ζ, ‖F' θ ζ‖ ≤ bound ζ := fun θ hθ ζ => by
        simp only [F', Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hκd]
        have hW := ha' θ (hball hθ) (Function.update ξ d ζ)
        have h3 := pn_update_le ξ d ζ
        have hW' : |Wavg κ (leaf θ) (D θ) m (Function.update ξ d ζ)| ≤ A0 + b * vn ζ := by
          have := mul_le_mul_of_nonneg_left h3 hb; simp only [A0]; nlinarith
        have hFθ := hFle θ hθ ζ
        have hFpos : 0 ≤ F θ ζ := (exp_pos _).le
        rw [abs_of_nonneg hFpos]
        calc F θ ζ * (κd * |Wavg κ (leaf θ) (D θ) m (Function.update ξ d ζ)|)
            ≤ (E0 * exp (κd * ε * A0) * exp ((κd * K + κd * ε * b) * vn ζ)) * (κd * (A0 + b * vn ζ)) :=
              mul_le_mul hFθ (mul_le_mul_of_nonneg_left hW' hκd.le) (by positivity) (by positivity)
          _ = bound ζ := by simp only [bound]; ring
      have hcontF : ∀ θ ∈ U, Continuous (F θ) := fun θ hθ =>
        continuous_exp.comp (continuous_const.mul (((hY θ hθ).continuous hK).comp
          (continuous_const.update d continuous_id)))
      have hderF : ∀ θ ∈ Metric.ball θ0 ε, ∀ ζ, HasDerivAt (fun θ => F θ ζ) (F' θ ζ) θ := fun θ hθ ζ =>
        ((hWd θ (hball hθ) (Function.update ξ d ζ)).const_mul (-κd)).exp
      have hmeasF' : AEStronglyMeasurable (F' θ0) (dGauss n p) :=
        ((hcontF θ0 hθ0).measurable.mul (measurable_const.mul ((hWm θ0 hθ0).comp
          ((measurable_update_path d).comp (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
      obtain ⟨-, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dGauss n p) (F := F) (F' := F')
        (x₀ := θ0) (bound := bound) (Metric.ball_mem_nhds θ0 hε)
        (Filter.eventually_of_mem (hU.mem_nhds hθ0) fun θ hθ => (hcontF θ hθ).aestronglyMeasurable)
        (lev_integrable (hY θ0 hθ0) hK hκd d ξ) hmeasF'
        (Eventually.of_forall fun ζ θ hθ => hF'le θ hθ ζ) hbound_int
        (Eventually.of_forall fun ζ θ hθ => hderF θ hθ ζ)
      have hIpos := lev_pos (hY θ0 hθ0) hK hκd d ξ
      have hlog := (hI.log hIpos.ne').const_mul (-κd⁻¹)
      have heq : (fun θ => -κd⁻¹ * log (∫ ζ, F θ ζ ∂dGauss n p)) = fun θ => Trec κ (leaf θ) (m + 1) ξ := by
        funext θ; rw [Trec_succ]
      rw [heq] at hlog
      convert hlog using 1
      rw [Wavg_succ]
      simp only [F', F]
      have : ∀ ζ, exp (-κd * Trec κ (leaf θ0) m (Function.update ξ d ζ)) *
          (-κd * Wavg κ (leaf θ0) (D θ0) m (Function.update ξ d ζ)) =
          -κd * (exp (-κd * Trec κ (leaf θ0) m (Function.update ξ d ζ)) *
            Wavg κ (leaf θ0) (D θ0) m (Function.update ξ d ζ)) := fun ζ => by ring
      simp_rw [this]
      rw [integral_const_mul]
      field_simp
      rfl

/-! ### Integration by parts in one coordinate -/

/-- Stein's identity in coordinate `i` of the standard Gaussian on `Fin (k+1) → ℝ`, for a function differentiable
along that coordinate. -/
lemma fin_update_ibp {k : ℕ} (i : Fin (k + 1)) {G G' : (Fin (k + 1) → ℝ) → ℝ}
    (hd : ∀ x s, HasDerivAt (fun s => G (Function.update x i s)) (G' (Function.update x i s)) s)
    (h1 : Integrable (fun x => x i * G x) (gaussV (E := Fin (k + 1)) 1))
    (h2 : Integrable G' (gaussV (E := Fin (k + 1)) 1)) (h3 : Integrable G (gaussV (E := Fin (k + 1)) 1)) :
    ∫ x, x i * G x ∂gaussV (E := Fin (k + 1)) 1 = ∫ x, G' x ∂gaussV (E := Fin (k + 1)) 1 := by
  set γ := ProbabilityTheory.gaussianReal 0 1
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp : MeasurePreserving e (gaussV (E := Fin (k + 1)) 1) (γ.prod (Measure.pi fun _ : Fin k => γ)) :=
    measurePreserving_piFinSuccAbove (fun _ => γ) i
  have hsymm : ∀ z : ℝ × (Fin k → ℝ), e.symm z = Fin.insertNth i z.1 z.2 := fun z => rfl
  let g1 : ℝ × (Fin k → ℝ) → ℝ := fun z => z.1 * G (e.symm z)
  let g2 : ℝ × (Fin k → ℝ) → ℝ := fun z => G' (e.symm z)
  let g3 : ℝ × (Fin k → ℝ) → ℝ := fun z => G (e.symm z)
  have tr : ∀ g : ℝ × (Fin k → ℝ) → ℝ, Integrable (g ∘ e) (gaussV (E := Fin (k + 1)) 1) →
      Integrable g (γ.prod (Measure.pi fun _ : Fin k => γ)) := fun g h =>
    (hmp.integrable_comp_emb e.measurableEmbedding).mp h
  have he : ∀ x, (e x).1 = x i := fun x => rfl
  have hee : ∀ x, e.symm (e x) = x := e.symm_apply_apply
  have i1 : Integrable g1 (γ.prod (Measure.pi fun _ : Fin k => γ)) := tr _ <| h1.congr
    (Eventually.of_forall fun x => by simp only [g1, Function.comp_apply, he, hee])
  have i2 : Integrable g2 (γ.prod (Measure.pi fun _ : Fin k => γ)) := tr _ <| h2.congr
    (Eventually.of_forall fun x => by simp only [g2, Function.comp_apply, hee])
  have i3 : Integrable g3 (γ.prod (Measure.pi fun _ : Fin k => γ)) := tr _ <| h3.congr
    (Eventually.of_forall fun x => by simp only [g3, Function.comp_apply, hee])
  have L : ∫ x, x i * G x ∂gaussV (E := Fin (k + 1)) 1 = ∫ z, g1 z ∂(γ.prod (Measure.pi fun _ : Fin k => γ)) := by
    rw [← hmp.integral_comp' g1]; simp only [g1, he, hee]
  have R : ∫ x, G' x ∂gaussV (E := Fin (k + 1)) 1 = ∫ z, g2 z ∂(γ.prod (Measure.pi fun _ : Fin k => γ)) := by
    rw [← hmp.integral_comp' g2]; simp only [g2, hee]
  rw [L, R, integral_prod_symm _ i1, integral_prod_symm _ i2]
  refine integral_congr_ae ?_
  filter_upwards [i1.prod_left_ae, i2.prod_left_ae, i3.prod_left_ae] with y h1 h2 h3
  simp only [g1, g2, g3, hsymm] at h1 h2 h3 ⊢
  refine GaussianComparison.Gauss.stein_gauss (fun s => ?_) h1 h2 h3
  have := hd (Fin.insertNth i 0 y) s
  simpa only [Fin.update_insertNth] using this

/-- Stein's identity in coordinate `i` of the standard Gaussian on `ι → ℝ`, `ι` finite. -/
lemma pi_update_ibp {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {G G' : (ι → ℝ) → ℝ}
    (hd : ∀ x s, HasDerivAt (fun s => G (Function.update x i s)) (G' (Function.update x i s)) s)
    (h1 : Integrable (fun x => x i * G x) (gaussV (E := ι) 1))
    (h2 : Integrable G' (gaussV (E := ι) 1)) (h3 : Integrable G (gaussV (E := ι) 1)) :
    ∫ x, x i * G x ∂gaussV (E := ι) 1 = ∫ x, G' x ∂gaussV (E := ι) 1 := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((haveI : Nonempty ι := ⟨i⟩; Fintype.card_ne_zero))
  let eq : Fin (k + 1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) eq
  have hmp : MeasurePreserving Φ (gaussV (E := Fin (k + 1)) 1) (gaussV (E := ι) 1) := by
    have := measurePreserving_piCongrLeft (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) eq
    simpa using this
  have hΦ : ∀ (y : Fin (k + 1) → ℝ) (j : Fin (k + 1)), Φ y (eq j) = y j := fun y j => by
    simp [Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hΦu : ∀ (y : Fin (k + 1) → ℝ) s, Φ (Function.update y (eq.symm i) s) = Function.update (Φ y) i s := by
    intro y s; ext j
    obtain ⟨j', rfl⟩ := eq.surjective j
    rw [hΦ]
    by_cases h : j' = eq.symm i
    · subst h; simp
    · have : eq j' ≠ i := fun h' => h (by rw [← h']; simp)
      rw [Function.update_of_ne h, Function.update_of_ne this, hΦ]
  have key := fin_update_ibp (eq.symm i) (G := fun y => G (Φ y)) (G' := fun y => G' (Φ y))
    (fun y s => by simpa only [hΦu] using hd (Φ y) s)
    (by
      have := (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr h1
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply]; rw [← hΦ y (eq.symm i)]; simp)
    ((hmp.integrable_comp_emb Φ.measurableEmbedding).mpr h2)
    ((hmp.integrable_comp_emb Φ.measurableEmbedding).mpr h3)
  rw [← hmp.integral_comp' (fun x => x i * G x), ← hmp.integral_comp' G']
  convert key using 2
  funext y
  rw [← hΦ y (eq.symm i)]; simp

lemma ExpB.abs_bound {h : HPath n p r → ℝ} (hh : ExpB h) : ∃ C c : ℝ, 0 ≤ c ∧ ∀ ξ, |h ξ| ≤ C * exp (c * pn ξ) := by
  obtain ⟨-, C, c, hb⟩ := hh
  refine ⟨max C 0, |c|, abs_nonneg _, fun ξ => (hb ξ).trans ?_⟩
  have h1 : exp (c * pn ξ) ≤ exp (|c| * pn ξ) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (pn_nonneg ξ))
  calc C * exp (c * pn ξ) ≤ max C 0 * exp (c * pn ξ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
    _ ≤ max C 0 * exp (|c| * pn ξ) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

lemma ExpB.slice {h : HPath n p r → ℝ} (hh : ExpB h) (ξ : HPath n p r) (l : Fin (r + 1)) :
    ExpV (fun ζ => h (Function.update ξ l ζ)) := by
  obtain ⟨C, c, hc, hb⟩ := hh.abs_bound
  refine ⟨hh.1.comp ((measurable_update_path l).comp (measurable_const.prodMk measurable_id)),
    C * exp (c * pn ξ), c, fun ζ => (hb _).trans ?_⟩
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans (hb ξ)
    exact le_of_mul_le_mul_right (by simpa using h0) (exp_pos (c * pn ξ))
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  have := pn_update_le ξ l ζ
  nlinarith

lemma ExpB.mul_coord {h : HPath n p r → ℝ} (hh : ExpB h) (l : Fin (r + 1)) (e : DNoise n p) :
    ExpB (fun ξ => ξ l e * h ξ) := by
  obtain ⟨C, c, hc, hb⟩ := hh.abs_bound
  refine ⟨Measurable.mul (f := fun ξ : HPath n p r => ξ l e) (by fun_prop) hh.1, C, c + 1, fun ξ => ?_⟩
  have h1 : |ξ l e| ≤ exp (pn ξ) := by
    have : |ξ l e| ≤ vn (ξ l) := single_le_sum (f := fun e => |ξ l e|) (fun _ _ => abs_nonneg _) (mem_univ e)
    linarith [vn_le_pn ξ l, add_one_le_exp (pn ξ), pn_nonneg ξ]
  rw [abs_mul, add_mul, one_mul, exp_add]
  have hC : 0 ≤ C * exp (c * pn ξ) := (abs_nonneg _).trans (hb ξ)
  calc |ξ l e| * |h ξ| ≤ exp (pn ξ) * (C * exp (c * pn ξ)) :=
        mul_le_mul h1 (hb ξ) (abs_nonneg _) (exp_pos _).le
    _ = _ := by ring

/-- Stein's identity in coordinate `(l, e)` of the path measure. -/
lemma path_ibp (l : Fin (r + 1)) (e : DNoise n p) {G G' : HPath n p r → ℝ}
    (hd : ∀ ξ s, HasDerivAt (fun s => G (Function.update ξ l (Function.update (ξ l) e s)))
      (G' (Function.update ξ l (Function.update (ξ l) e s))) s)
    (hG : ExpB G) (hG' : ExpB G') :
    ∫ ξ, ξ l e * G ξ ∂pathGauss n p r = ∫ ξ, G' ξ ∂pathGauss n p r := by
  rw [← integral_update_path (hG.mul_coord l e).integrable l, ← integral_update_path hG'.integrable l]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Function.update_self]
  exact pi_update_ibp (ι := DNoise n p) e (G := fun ζ => G (Function.update ξ l ζ))
    (G' := fun ζ => G' (Function.update ξ l ζ))
    (fun ζ s => by simpa using hd (Function.update ξ l ζ) s)
    (by
      have := ((hG.mul_coord l e).slice ξ l).integrable
      simpa using this)
    (hG'.slice ξ l).integrable (hG.slice ξ l).integrable

/-! ### Dependence on levels and the cascade weights -/

/-- `Trec m` only sees the levels `≤ r − m`. -/
lemma Trec_congr (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) :
    ∀ m, ∀ ξ ξ' : HPath n p r, (∀ l : Fin (r + 1), (l : ℕ) ≤ r - m → ξ l = ξ' l) →
      Trec κ leaf m ξ = Trec κ leaf m ξ' := by
  intro m
  induction m with
  | zero =>
    intro ξ ξ' h
    have : ξ = ξ' := funext fun l => h l (by omega)
    rw [this]
  | succ m ih =>
    intro ξ ξ' h
    rw [Trec_succ, Trec_succ]
    have key : ∀ ζ, Trec κ leaf m (Function.update ξ (lev r m) ζ) =
        Trec κ leaf m (Function.update ξ' (lev r m) ζ) := fun ζ => by
      refine ih _ _ fun l hl => ?_
      by_cases hld : l = lev r m
      · subst hld; simp
      · rw [Function.update_of_ne hld, Function.update_of_ne hld]
        refine h l ?_
        have : (l : ℕ) ≠ r - m := fun h' => hld (Fin.ext h')
        omega
    simp_rw [key]

lemma pd_update_self (x : HPath n p r) (d : Fin (r + 1)) (ζ : DNoise n p → ℝ) :
    pd (Function.update x d ζ) x ≤ vn ζ + vn (x d) := by
  unfold pd pn
  rw [← Finset.add_sum_erase _ _ (mem_univ d)]
  have : ∑ y ∈ univ.erase d, vn ((Function.update x d ζ - x) y) = 0 :=
    sum_eq_zero fun y hy => by simp [Function.update_of_ne (ne_of_mem_erase hy), vn]
  rw [this, add_zero]
  simp only [Pi.sub_apply, Function.update_self, vn]
  rw [← sum_add_distrib]
  exact sum_le_sum fun e _ => abs_sub _ _

/-- The constant `E e^{−c vn}`. -/
def lowC (c : ℝ) : ℝ := ∫ ζ, exp (-c * vn ζ) ∂dGauss n p

lemma lowC_pos (c : ℝ) : 0 < lowC (n := n) (p := p) c := integral_exp_pos (integrable_exp_vn _)

/-- The level integral is bounded below by the integrand at the path itself. -/
lemma lev_ge {K κ : ℝ} {Y : HPath n p r → ℝ} (hY : LipP K Y) (hK : 0 ≤ K) (hκ : 0 < κ)
    (d : Fin (r + 1)) (x : HPath n p r) :
    exp (-κ * Y x) * exp (-(κ * K) * vn (x d)) * lowC (n := n) (p := p) (κ * K) ≤
      ∫ ζ, exp (-κ * Y (Function.update x d ζ)) ∂dGauss n p := by
  unfold lowC
  rw [← integral_const_mul]
  refine integral_mono ((integrable_exp_vn _).const_mul _) (lev_integrable hY hK hκ d x) fun ζ => ?_
  simp only
  rw [← exp_add, ← exp_add, exp_le_exp]
  have h1 := hY (Function.update x d ζ) x
  have h2 := pd_update_self x d ζ
  have := (abs_le.1 h1).2
  have : K * pd (Function.update x d ζ) x ≤ K * (vn ζ + vn (x d)) := mul_le_mul_of_nonneg_left h2 hK
  nlinarith

lemma Wl_eq {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {leaf : HPath n p r → ℝ}
    (hlf : LipP K leaf) {l : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r) (x : HPath n p r) :
    Wl κ leaf l x = exp (-κ l * Trec κ leaf (r - l) x) /
      ∫ ζ, exp (-κ l * Trec κ leaf (r - l) (Function.update x (lev r (r - l)) ζ)) ∂dGauss n p := by
  rw [Wl]
  congr 1
  have hrl : r - l + 1 = (r - l) + 1 := rfl
  rw [Trec_succ]
  have : r - (r - l) = l := by omega
  rw [this]
  have hκl : κ l ≠ 0 := (hκ l hl1 hlr).ne'
  have hpos : 0 < ∫ ζ, exp (-κ l * Trec κ leaf (r - l) (Function.update x (lev r (r - l)) ζ)) ∂dGauss n p :=
    lev_pos (Trec_lip hK hκ hlf (r - l) (by omega)) hK (hκ l hl1 hlr) _ x
  rw [show -κ l * (-(κ l)⁻¹ * log (∫ ζ, exp (-κ l * Trec κ leaf (r - l) (Function.update x (lev r (r - l)) ζ))
    ∂dGauss n p)) = log (∫ ζ, exp (-κ l * Trec κ leaf (r - l) (Function.update x (lev r (r - l)) ζ)) ∂dGauss n p)
    by field_simp, exp_log hpos]

lemma Trec_continuous {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {m : ℕ} (hm : m ≤ r) : Continuous (Trec κ leaf m) :=
  (Trec_lip hK hκ hlf m hm).continuous hK

lemma Wl_pos (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) (l : ℕ) (x : HPath n p r) : 0 < Wl κ leaf l x :=
  div_pos (exp_pos _) (exp_pos _)

lemma Wl_continuous {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {l : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r) :
    Continuous (Wl κ leaf l) := by
  exact (continuous_exp.comp (continuous_const.mul (Trec_continuous hK hκ hlf (m := r - l) (by omega)))).div
    (continuous_exp.comp (continuous_const.mul (Trec_continuous hK hκ hlf (m := r - l + 1) (by omega))))
    fun _ => (exp_pos _).ne'

lemma Wl_le {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {l : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r) (x : HPath n p r) :
    Wl κ leaf l x ≤ exp (κ l * K * vn (x (lev r (r - l)))) / lowC (n := n) (p := p) (κ l * K) := by
  rw [Wl_eq hK hκ hlf hl1 hlr]
  have hge := lev_ge (Trec_lip hK hκ hlf (r - l) (by omega)) hK (hκ l hl1 hlr) (lev r (r - l)) x
  have hlow := lowC_pos (n := n) (p := p) (κ l * K)
  have hpos : 0 < exp (-κ l * Trec κ leaf (r - l) x) * exp (-(κ l * K) * vn (x (lev r (r - l)))) *
      lowC (n := n) (p := p) (κ l * K) := by positivity
  rw [div_le_div_iff₀ (hpos.trans_le hge) hlow]
  calc exp (-κ l * Trec κ leaf (r - l) x) * lowC (κ l * K)
      = exp (κ l * K * vn (x (lev r (r - l)))) * (exp (-κ l * Trec κ leaf (r - l) x) *
          exp (-(κ l * K) * vn (x (lev r (r - l)))) * lowC (n := n) (p := p) (κ l * K)) := by
        rw [show exp (κ l * K * vn (x (lev r (r - l)))) * (exp (-κ l * Trec κ leaf (r - l) x) *
          exp (-(κ l * K) * vn (x (lev r (r - l)))) * lowC (n := n) (p := p) (κ l * K)) =
          (exp (κ l * K * vn (x (lev r (r - l)))) * exp (-(κ l * K) * vn (x (lev r (r - l))))) *
          (exp (-κ l * Trec κ leaf (r - l) x) * lowC (n := n) (p := p) (κ l * K)) by ring, ← exp_add]
        simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hge (exp_pos _).le

/-- The tilted average through the cascade weight. -/
lemma Wavg_succ_Wl {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) (D : HPath n p r → ℝ) {m : ℕ} (hm : m < r) (ξ : HPath n p r) :
    Wavg κ leaf D (m + 1) ξ =
      ∫ ζ, Wl κ leaf (r - m) (Function.update ξ (lev r m) ζ) * Wavg κ leaf D m (Function.update ξ (lev r m) ζ)
        ∂dGauss n p := by
  have hrm : r - (r - m) = m := by omega
  have hrm1 : r - (r - m) + 1 = m + 1 := by omega
  have hY : ∀ ζ, Trec κ leaf (m + 1) (Function.update ξ (lev r m) ζ) = Trec κ leaf (m + 1) ξ := fun ζ => by
    refine Trec_congr κ leaf (m + 1) _ _ fun l hl => ?_
    have : l ≠ lev r m := fun h => by subst h; simp [lev] at hl; omega
    rw [Function.update_of_ne this]
  have hden : exp (-κ (r - m) * Trec κ leaf (m + 1) ξ) =
      ∫ ζ, exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) ∂dGauss n p := by
    rw [Trec_succ]
    have hpos := lev_pos (Trec_lip hK hκ hlf m (by omega)) hK (hκ (r - m) (by omega) (by omega)) (lev r m) ξ
    have hκ0 : κ (r - m) ≠ 0 := (hκ (r - m) (by omega) (by omega)).ne'
    change exp (-κ (r - m) * (-(κ (r - m))⁻¹ * log (∫ ζ, exp (-κ (r - m) * Trec κ leaf m
      (Function.update ξ (lev r m) ζ)) ∂dGauss n p))) = _
    rw [show -κ (r - m) * (-(κ (r - m))⁻¹ * log (∫ ζ, exp (-κ (r - m) * Trec κ leaf m
      (Function.update ξ (lev r m) ζ)) ∂dGauss n p)) =
      log (∫ ζ, exp (-κ (r - m) * Trec κ leaf m
      (Function.update ξ (lev r m) ζ)) ∂dGauss n p) by field_simp]
    rw [exp_log hpos]
  rw [Wavg_succ]
  simp only [Wl, hrm, hY]
  rw [hden]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]

/-! ### Closure of the exponential class -/

lemma ExpB.bound {h : HPath n p r → ℝ} (hh : ExpB h) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ ξ, |h ξ| ≤ C * exp (c * pn ξ) := by
  obtain ⟨C, c, hc, hb⟩ := hh.abs_bound
  refine ⟨max C 0, c, le_max_right _ _, hc, fun ξ => (hb ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le

lemma ExpB.of_le {h : HPath n p r → ℝ} (hm : Measurable h) {C c : ℝ} (hb : ∀ ξ, |h ξ| ≤ C * exp (c * pn ξ)) :
    ExpB h := ⟨hm, C, c, hb⟩

lemma ExpB.mul {h g : HPath n p r → ℝ} (hh : ExpB h) (hg : ExpB g) : ExpB (fun ξ => h ξ * g ξ) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hh.bound
  obtain ⟨C', c', hC', hc', hb'⟩ := hg.bound
  refine ⟨hh.1.mul hg.1, C * C', c + c', fun ξ => ?_⟩
  rw [abs_mul, add_mul, exp_add]
  calc |h ξ| * |g ξ| ≤ (C * exp (c * pn ξ)) * (C' * exp (c' * pn ξ)) :=
        mul_le_mul (hb ξ) (hb' ξ) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma ExpB.const (a : ℝ) : ExpB (fun _ : HPath n p r => a) :=
  ⟨measurable_const, |a|, 0, fun ξ => by simp⟩

lemma ExpB.add {h g : HPath n p r → ℝ} (hh : ExpB h) (hg : ExpB g) : ExpB (fun ξ => h ξ + g ξ) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hh.bound
  obtain ⟨C', c', hC', hc', hb'⟩ := hg.bound
  refine ⟨hh.1.add hg.1, C + C', c + c', fun ξ => ?_⟩
  have h1 : exp (c * pn ξ) ≤ exp ((c + c') * pn ξ) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (pn_nonneg ξ))
  have h2 : exp (c' * pn ξ) ≤ exp ((c + c') * pn ξ) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (pn_nonneg ξ))
  calc |h ξ + g ξ| ≤ |h ξ| + |g ξ| := abs_add_le _ _
    _ ≤ C * exp (c * pn ξ) + C' * exp (c' * pn ξ) := add_le_add (hb ξ) (hb' ξ)
    _ ≤ C * exp ((c + c') * pn ξ) + C' * exp ((c + c') * pn ξ) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hC')
    _ = _ := by ring

lemma ExpB.prod {ι : Type*} (s : Finset ι) {h : ι → HPath n p r → ℝ} (hh : ∀ i ∈ s, ExpB (h i)) :
    ExpB (fun ξ => ∏ i ∈ s, h i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExpB.const (n := n) (p := p) (r := r) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hh a (mem_insert_self a s)).mul (ih fun i hi => hh i (mem_insert_of_mem hi))

lemma ExpB.sum {ι : Type*} (s : Finset ι) {h : ι → HPath n p r → ℝ} (hh : ∀ i ∈ s, ExpB (h i)) :
    ExpB (fun ξ => ∑ i ∈ s, h i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExpB.const (n := n) (p := p) (r := r) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hh a (mem_insert_self a s)).add (ih fun i hi => hh i (mem_insert_of_mem hi))

lemma ExpB.const_mul {h : HPath n p r → ℝ} (hh : ExpB h) (a : ℝ) : ExpB (fun ξ => a * h ξ) :=
  (ExpB.const a).mul hh

lemma ExpB.of_bounded {h : HPath n p r → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ ξ, |h ξ| ≤ C) : ExpB h :=
  ⟨hm, C, 0, fun ξ => by simpa using hb ξ⟩

lemma ExpB.Wl {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {l : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r) :
    ExpB (Wl κ leaf l) := by
  refine ⟨(Wl_continuous hK hκ hlf hl1 hlr).measurable, (lowC (n := n) (p := p) (κ l * K))⁻¹, κ l * K,
    fun ξ => ?_⟩
  rw [abs_of_pos (Wl_pos _ _ _ _)]
  refine (Wl_le hK hκ hlf hl1 hlr ξ).trans ?_
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (inv_nonneg.2 (lowC_pos _).le)
  exact mul_le_mul_of_nonneg_left (vn_le_pn ξ _) (mul_nonneg (hκ l hl1 hlr).le hK)

/-! ### Splicing paths -/

lemma splice_apply (ξ ξ' : HPath n p r) (j : ℕ) (l : Fin (r + 1)) :
    splice ξ ξ' j l = if (l : ℕ) ≤ j then ξ l else ξ' l := rfl

lemma pn_splice_le (ξ ξ' : HPath n p r) (j : ℕ) : pn (splice ξ ξ' j) ≤ pn ξ + pn ξ' := by
  unfold pn
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [splice_apply]
  split_ifs
  · linarith [vn_nonneg (ξ' l)]
  · linarith [vn_nonneg (ξ l)]

lemma continuous_splice_right (ξ : HPath n p r) (j : ℕ) : Continuous fun ξ' : HPath n p r => splice ξ ξ' j := by
  refine continuous_pi fun l => ?_
  simp only [splice_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_apply l

lemma measurable_splice (j : ℕ) : Measurable fun q : HPath n p r × HPath n p r => splice q.1 q.2 j := by
  refine measurable_pi_iff.2 fun l => ?_
  simp only [splice_apply]
  split_ifs
  · exact (measurable_pi_apply l).comp measurable_fst
  · exact (measurable_pi_apply l).comp measurable_snd

lemma ExpB.splice {h : HPath n p r → ℝ} (hh : ExpB h) (ξ : HPath n p r) (j : ℕ) :
    ExpB (fun ξ' => h (splice ξ ξ' j)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hh.bound
  refine ⟨hh.1.comp ((measurable_splice j).comp (measurable_const.prodMk measurable_id)),
    C * exp (c * pn ξ), c, fun ξ' => (hb _).trans ?_⟩
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  have := pn_splice_le ξ ξ' j
  nlinarith

lemma splice_update (ξ ξ' : HPath n p r) {j : ℕ} (d : Fin (r + 1)) (hd : (d : ℕ) = j + 1) (ζ : DNoise n p → ℝ) :
    splice (Function.update ξ d ζ) ξ' (j + 1) = Function.update (splice ξ ξ' j) d ζ := by
  funext l
  by_cases hl : l = d
  · subst hl; simp [splice_apply, hd]
  · rw [Function.update_of_ne hl, splice_apply, splice_apply]
    have : (l : ℕ) ≠ j + 1 := fun h => hl (Fin.ext (by omega))
    by_cases h1 : (l : ℕ) ≤ j
    · simp [h1, show (l : ℕ) ≤ j + 1 by omega, Function.update_of_ne hl]
    · simp [h1, show ¬ (l : ℕ) ≤ j + 1 by omega]

lemma splice_update_right (ξ ξ' : HPath n p r) {j : ℕ} (d : Fin (r + 1)) (hd : j < (d : ℕ))
    (ζ : DNoise n p → ℝ) :
    splice ξ (Function.update ξ' d ζ) j = Function.update (splice ξ ξ' j) d ζ := by
  funext l
  by_cases hl : l = d
  · subst hl; simp [splice_apply]; omega
  · rw [Function.update_of_ne hl, splice_apply, splice_apply, Function.update_of_ne hl]

/-- Integrating out a level, swapped. -/
lemma integral_swap_update {Ψ : HPath n p r → ℝ} (hΨ : ExpB Ψ) (d : Fin (r + 1)) :
    ∫ ζ, ∫ ξ', Ψ (Function.update ξ' d ζ) ∂pathGauss n p r ∂dGauss n p = ∫ ξ', Ψ ξ' ∂pathGauss n p r := by
  obtain ⟨C, c, hC, hc, hb⟩ := hΨ.bound
  have hint : Integrable (Function.uncurry fun (ζ : DNoise n p → ℝ) (ξ' : HPath n p r) =>
      Ψ (Function.update ξ' d ζ)) ((dGauss n p).prod (pathGauss n p r)) := by
    have hprod := ((integrable_exp_vn (n := n) (p := p) c).mul_prod
      (integrable_exp_pn (n := n) (p := p) (r := r) c)).const_mul C
    refine hprod.mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact (hΨ.1.comp ((measurable_update_path d).comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
    · simp only [Function.uncurry, Real.norm_eq_abs]
      refine (hb _).trans ?_
      rw [← mul_assoc, mul_assoc C, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
      have := pn_update_le q.2 d q.1
      nlinarith
  rw [integral_integral_swap hint, integral_update_path hΨ.integrable d]

/-! ### The splice bridge -/

/-- Wl at depth `l` only sees the levels `≤ l`. -/
lemma Wl_congr (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) {l : ℕ} (hlr : l ≤ r) (ξ ξ' : HPath n p r)
    (h : ∀ k : Fin (r + 1), (k : ℕ) ≤ l → ξ k = ξ' k) : Wl κ leaf l ξ = Wl κ leaf l ξ' := by
  unfold Wl
  rw [Trec_congr κ leaf (r - l) ξ ξ' fun k hk => h k (by omega),
    Trec_congr κ leaf (r - l + 1) ξ ξ' fun k hk => h k (by omega)]

/-- **The splice bridge**: the tilted average over the levels `> r − m` is the cascade average with a second
path that agrees with `ξ` up to depth `r − m`. -/
theorem Wavg_bridge {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {g : HPath n p r → ℝ} (hg : ExpB g) :
    ∀ m ≤ r, ∀ ξ, Wavg κ leaf g m ξ =
      ∫ ξ', (∏ l ∈ Ioc (r - m) r, Wl κ leaf l (splice ξ ξ' (r - m))) * g (splice ξ ξ' (r - m)) ∂pathGauss n p r := by
  intro m
  induction m with
  | zero =>
    intro _ ξ
    have hs : ∀ ξ', splice ξ ξ' r = ξ := fun ξ' => by
      funext l; rw [splice_apply, if_pos (by omega)]
    rw [Nat.sub_zero]
    simp only [hs, Ioc_self, prod_empty, one_mul]
    rw [integral_const]; simp; rfl
  | succ m ih =>
    intro hm ξ
    set d := lev r m
    have hd : (d : ℕ) = r - (m + 1) + 1 := by simp [d, lev]; omega
    set j := r - (m + 1)
    have hj : r - m = j + 1 := by omega
    -- the integrand
    set H : HPath n p r → ℝ := fun η => (∏ l ∈ Ioc j r, Wl κ leaf l η) * g η
    have hH : ExpB H := (ExpB.prod _ fun l hl => ExpB.Wl hK hκ hlf (by simp at hl; omega)
      (by simp at hl; omega)).mul hg
    rw [Wavg_succ_Wl hK hκ hlf g (by omega) ξ]
    have step : ∀ ζ, Wl κ leaf (r - m) (Function.update ξ d ζ) * Wavg κ leaf g m (Function.update ξ d ζ) =
        ∫ ξ', H (Function.update (splice ξ ξ' j) d ζ) ∂pathGauss n p r := fun ζ => by
      rw [ih (by omega), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ' => ?_)
      simp only [H]
      rw [hj, splice_update ξ ξ' d hd ζ]
      have hIoc : Ioc j r = insert (j + 1) (Ioc (j + 1) r) := by
        ext k; simp only [mem_Ioc, mem_insert]; omega
      rw [hIoc, prod_insert (by simp)]
      have hW : Wl κ leaf (j + 1) (Function.update ξ d ζ) =
          Wl κ leaf (j + 1) (Function.update (splice ξ ξ' j) d ζ) := by
        refine Wl_congr κ leaf (by omega) _ _ fun k hk => ?_
        by_cases hkd : k = d
        · subst hkd; simp
        · rw [Function.update_of_ne hkd, Function.update_of_ne hkd, splice_apply]
          have : (k : ℕ) ≤ j := by
            have : (k : ℕ) ≠ (d : ℕ) := fun h => hkd (Fin.ext h)
            omega
          simp [this]
      rw [← hj] at hW ⊢
      rw [hW]; ring
    refine (integral_congr_ae (Eventually.of_forall step)).trans ?_
    have hΨ : ExpB (fun ξ' => H (splice ξ ξ' j)) := hH.splice ξ j
    have := integral_swap_update hΨ d
    beta_reduce at this
    simp only [splice_update_right ξ _ d (show j < (d : ℕ) by omega)] at this
    rw [this]

/-- The path average of the cascade weights is the tilted average over all levels. -/
theorem integral_Pi_eq {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {g : HPath n p r → ℝ} (hg : ExpB g) :
    ∫ ξ, (∏ l ∈ Icc 1 r, Wl κ leaf l ξ) * g ξ ∂pathGauss n p r =
      ∫ ξ, Wavg κ leaf g r ξ ∂pathGauss n p r := by
  set H : HPath n p r → ℝ := fun η => (∏ l ∈ Icc 1 r, Wl κ leaf l η) * g η
  have hH : ExpB H := (ExpB.prod _ fun l hl => ExpB.Wl hK hκ hlf (by simp at hl; omega)
      (by simp at hl; omega)).mul hg
  have hb := Wavg_bridge hK hκ hlf hg r le_rfl
  simp only [Nat.sub_self] at hb
  have hIoc : Ioc 0 r = Icc 1 r := by ext k; simp only [mem_Ioc, mem_Icc]; omega
  simp_rw [hb, hIoc]
  -- `splice ξ ξ' 0 = update ξ' 0 (ξ 0)`
  set d0 : Fin (r + 1) := 0
  have hs : ∀ ξ ξ' : HPath n p r, splice ξ ξ' 0 = Function.update ξ' d0 (ξ d0) := fun ξ ξ' => by
    funext l
    by_cases hl : l = d0
    · subst hl; simp [splice_apply, d0]
    · rw [Function.update_of_ne hl, splice_apply]
      have : ¬ (l : ℕ) ≤ 0 := fun h => hl (Fin.ext (by simp only [d0, Fin.val_zero]; omega))
      simp [this]
  simp_rw [hs]
  symm
  change ∫ ξ, (fun ζ => ∫ ξ', H (Function.update ξ' d0 ζ) ∂pathGauss n p r) (ξ d0) ∂pathGauss n p r = _
  have hmarg : (pathGauss n p r).map (fun ξ : HPath n p r => ξ d0) = dGauss n p := by
    unfold pathGauss
    exact (measurePreserving_eval (fun _ => dGauss n p) d0).map_eq
  have hFm : AEStronglyMeasurable (fun ζ => ∫ ξ', H (Function.update ξ' d0 ζ) ∂pathGauss n p r)
      (Measure.map (fun ξ : HPath n p r => ξ d0) (pathGauss n p r)) := by
    rw [hmarg]
    have hsm : StronglyMeasurable (Function.uncurry fun (ζ : DNoise n p → ℝ) (ξ' : HPath n p r) =>
        H (Function.update ξ' d0 ζ)) :=
      (hH.1.comp ((measurable_update_path d0).comp (measurable_snd.prodMk measurable_fst))).stronglyMeasurable
    exact (hsm.integral_prod_right (ν := pathGauss n p r)).aestronglyMeasurable
  rw [← integral_map (φ := fun ξ : HPath n p r => ξ d0) (measurable_pi_apply d0).aemeasurable hFm, hmarg,
    integral_swap_update hH d0]

/-! ### Tilted averages of bounded functions -/

lemma Wavg_bdd {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {g : HPath n p r → ℝ} (hgm : Measurable g) {a : ℝ}
    (hg : ∀ ξ, |g ξ| ≤ a) : ∀ m ≤ r, Measurable (Wavg κ leaf g m) ∧ ∀ ξ, |Wavg κ leaf g m ξ| ≤ a := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hgm, hg⟩
  | succ m ih =>
    intro hm
    obtain ⟨hWm, hWb⟩ := ih (by omega)
    have hY := Trec_lip hK hκ hlf m (by omega)
    have hκd := hκ (r - m) (by omega) (by omega)
    have hYc := hY.continuous hK
    refine ⟨?_, fun ξ => ?_⟩
    · rw [Wavg_succ]
      exact (measurable_lev_integral (G := fun x => exp (-κ (r - m) * Trec κ leaf m x) * Wavg κ leaf g m x)
          ((continuous_exp.comp (continuous_const.mul hYc)).measurable.mul hWm) (lev r m)).div
        (measurable_lev_integral (G := fun x => exp (-κ (r - m) * Trec κ leaf m x))
          (continuous_exp.comp (continuous_const.mul hYc)).measurable (lev r m))
    · have := (tilt_bound hY hK hκd le_rfl (lev r m) ξ hWm (a := a) (b := 0) (fun ξ => by simpa using hWb ξ)).2
      rw [Wavg_succ]
      simpa using this

lemma Wavg_integrable {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {g : HPath n p r → ℝ} (hgm : Measurable g) {a : ℝ}
    (hg : ∀ ξ, |g ξ| ≤ a) {m : ℕ} (hm : m < r) (ξ : HPath n p r) :
    Integrable (fun ζ => exp (-κ (r - m) * Trec κ leaf m (Function.update ξ (lev r m) ζ)) *
      Wavg κ leaf g m (Function.update ξ (lev r m) ζ)) (dGauss n p) := by
  obtain ⟨hWm, hWb⟩ := Wavg_bdd hK hκ hlf hgm hg m (by omega)
  exact (tilt_bound (Trec_lip hK hκ hlf m (by omega)) hK (hκ (r - m) (by omega) (by omega)) le_rfl (lev r m) ξ hWm
    (a := a) (b := 0) (fun ξ => by simpa using hWb ξ)).1

/-- Linearity of the tilted average. -/
lemma Wavg_lin {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {g : ι → HPath n p r → ℝ} (hgm : ∀ i, Measurable (g i)) {a : ι → ℝ} (hg : ∀ i ξ, |g i ξ| ≤ a i) :
    ∀ m ≤ r, ∀ ξ, Wavg κ leaf (fun η => ∑ i ∈ s, c i * g i η) m ξ = ∑ i ∈ s, c i * Wavg κ leaf (g i) m ξ := by
  intro m
  induction m with
  | zero => intro _ ξ; rfl
  | succ m ih =>
    intro hm ξ
    rw [Wavg_succ]
    simp only [Wavg_succ] at *
    simp_rw [ih (by omega)]
    simp_rw [mul_sum, ← mul_assoc, mul_comm _ (c _), mul_assoc]
    rw [integral_finsetSum _ fun i _ => (Wavg_integrable hK hκ hlf (hgm i) (hg i) (by omega) ξ).const_mul _]
    simp_rw [integral_const_mul]
    rw [sum_div]
    simp_rw [mul_div_assoc]

/-! ### Maps acting on one level -/

/-- The map changing level `l` by `h`. -/
def onLev (l : Fin (r + 1)) (h : (DNoise n p → ℝ) → (DNoise n p → ℝ)) (ξ : HPath n p r) : HPath n p r :=
  Function.update ξ l (h (ξ l))

lemma onLev_update (l : Fin (r + 1)) (h : (DNoise n p → ℝ) → (DNoise n p → ℝ)) {d : Fin (r + 1)} (hd : d ≠ l)
    (ξ : HPath n p r) (ζ : DNoise n p → ℝ) :
    onLev l h (Function.update ξ d ζ) = Function.update (onLev l h ξ) d ζ := by
  unfold onLev
  rw [Function.update_of_ne hd.symm, Function.update_comm hd.symm]

lemma Trec_onLev (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) (l : Fin (r + 1)) (h : (DNoise n p → ℝ) → (DNoise n p → ℝ)) :
    ∀ m ≤ r, (l : ℕ) ≤ r - m → ∀ ξ, Trec κ (fun η => leaf (onLev l h η)) m ξ = Trec κ leaf m (onLev l h ξ) := by
  intro m
  induction m with
  | zero => intro _ _ ξ; rfl
  | succ m ih =>
    intro hmr hm ξ
    rw [Trec_succ, Trec_succ]
    have hd : lev r m ≠ l := fun h' => by
      have := congrArg Fin.val h'; simp only [lev] at this; omega
    simp_rw [ih (by omega) (by omega), onLev_update l h hd]

lemma Wavg_onLev (κ : ℕ → ℝ) (leaf D : HPath n p r → ℝ) (l : Fin (r + 1))
    (h : (DNoise n p → ℝ) → (DNoise n p → ℝ)) :
    ∀ m ≤ r, (l : ℕ) ≤ r - m → ∀ ξ, Wavg κ (fun η => leaf (onLev l h η)) (fun η => D (onLev l h η)) m ξ =
      Wavg κ leaf D m (onLev l h ξ) := by
  intro m
  induction m with
  | zero => intro _ _ ξ; rfl
  | succ m ih =>
    intro hmr hm ξ
    rw [Wavg_succ, Wavg_succ]
    have hd : lev r m ≠ l := fun h' => by
      have := congrArg Fin.val h'; simp only [lev] at this; omega
    simp_rw [ih (by omega) (by omega), Trec_onLev κ leaf l h m (by omega) (by omega), onLev_update l h hd]

lemma pd_onLev_le (l : Fin (r + 1)) (e : DNoise n p) (s : ℝ) (ξ ξ' : HPath n p r) :
    pd (onLev l (fun z => Function.update z e s) ξ) (onLev l (fun z => Function.update z e s) ξ') ≤ pd ξ ξ' := by
  unfold pd pn onLev
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k = l
  · subst hk
    simp only [Pi.sub_apply, Function.update_self, vn]
    refine sum_le_sum fun e' _ => ?_
    by_cases he : e' = e
    · subst he; simp
    · simp [Function.update_of_ne he]
  · simp [Function.update_of_ne hk]

lemma LipP.onLev {K : ℝ} (hK : 0 ≤ K) {leaf : HPath n p r → ℝ} (hl : LipP K leaf) (l : Fin (r + 1)) (e : DNoise n p)
    (s : ℝ) : LipP K (fun η => leaf (onLev l (fun z => Function.update z e s) η)) := fun ξ ξ' =>
  (hl _ _).trans (mul_le_mul_of_nonneg_left (pd_onLev_le l e s ξ ξ') hK)

/-! ### The nested free energy along a line -/

section Field

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]

lemma hasDerivAt_Fnest_line {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (H d : IL × IR → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Fnest β m (H + s • d)) (∑ y, wt β m (H + s • d) y * d y) s := by
  have hl : HasDerivAt (fun s : ℝ => H + s • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add H
  have := (hasFDerivAt_Fnest β m (H + s • d) hβ hm).comp_hasDerivAt s hl
  refine this.congr_deriv ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

lemma Dwt_apply {β m : ℝ} (H : IL × IR → ℝ) (x : IL × IR) (d : IL × IR → ℝ) :
    Dwt β m H x d = ∑ y, dw β m H x y * d y := by
  have hd : d = ∑ y, d y • (Pi.single y (1 : ℝ) : IL × IR → ℝ) := by
    ext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hd]
  rw [map_sum]
  simp_rw [map_smul, Dwt_single, smul_eq_mul, mul_comm]

lemma hasDerivAt_wt_line {β m : ℝ} (H d : IL × IR → ℝ) (x : IL × IR) (s : ℝ) :
    HasDerivAt (fun s : ℝ => wt β m (H + s • d) x) (∑ y, dw β m (H + s • d) x y * d y) s := by
  have hl : HasDerivAt (fun s : ℝ => H + s • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add H
  have := (hasFDerivAt_wt β m (H + s • d) x).comp_hasDerivAt s hl
  exact this.congr_deriv (Dwt_apply _ _ _)

lemma wt_le_one {β m : ℝ} (H : IL × IR → ℝ) (x : IL × IR) : wt β m H x ≤ 1 := by
  rw [← wt_sum β m H]
  exact single_le_sum (f := fun y => wt β m H y) (fun y _ => wt_nonneg β m H y) (mem_univ x)

lemma abs_sum_wt_mul_le {β m : ℝ} (H d : IL × IR → ℝ) : |∑ y, wt β m H y * d y| ≤ ∑ y, |d y| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (wt_nonneg β m H y)]
  exact mul_le_of_le_one_left (abs_nonneg _) (wt_le_one H y)

lemma Fnest_lip {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (H H' : IL × IR → ℝ) :
    |Fnest β m H - Fnest β m H'| ≤ ∑ y, |H y - H' y| := by
  have hcv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Fnest β m (H' + s • (H - H')))
    (f' := fun s => ∑ y, wt β m (H' + s • (H - H')) y * (H - H') y) (C := ∑ y, |H y - H' y|)
    (fun s _ => (hasDerivAt_Fnest_line hβ hm H' (H - H') s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; simpa using abs_sum_wt_mul_le (β := β) (m := m) (H' + s • (H - H')) (H - H'))
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hcv
  exact hcv

lemma abs_dw_le {β m : ℝ} (H : IL × IR → ℝ) (x y : IL × IR) : |dw β m H x y| ≤ 2 * |m * β| + 2 * |β| := by
  have hom : ∀ R L, 0 ≤ om β H R L ∧ om β H R L ≤ 1 := fun R L => ⟨(om_pos β H R L).le, by
    rw [← om_sum β H R]; exact single_le_sum (f := fun L => om β H R L) (fun _ _ => (om_pos β H R _).le) (mem_univ L)⟩
  have hpw : ∀ R, 0 ≤ pw β m H R ∧ pw β m H R ≤ 1 := fun R => ⟨(pw_pos β m H R).le, by
    rw [← pw_sum β m H]; exact single_le_sum (f := fun R => pw β m H R) (fun _ _ => (pw_pos β m H _).le) (mem_univ R)⟩
  have hind : ∀ a b : IR, 0 ≤ ind a b ∧ ind a b ≤ 1 := fun a b => by unfold ind; split_ifs <;> norm_num
  have hind' : ∀ a b : IL, 0 ≤ ind a b ∧ ind a b ≤ 1 := fun a b => by unfold ind; split_ifs <;> norm_num
  obtain ⟨o1, o1'⟩ := hom x.2 x.1
  obtain ⟨o2, o2'⟩ := hom y.2 y.1
  obtain ⟨o3, o3'⟩ := hom x.2 y.1
  obtain ⟨p1, p1'⟩ := hpw x.2
  obtain ⟨p2, p2'⟩ := hpw y.2
  obtain ⟨i1, i1'⟩ := hind x.2 y.2
  obtain ⟨i2, i2'⟩ := hind' x.1 y.1
  unfold dw
  have ha : |ind x.2 y.2 - pw β m H y.2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb : |ind x.1 y.1 - om β H x.2 y.1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : |om β H x.2 x.1 * (-m * β * om β H y.2 y.1 * (ind x.2 y.2 - pw β m H y.2) * pw β m H x.2)| ≤ |m * β| := by
    rw [show om β H x.2 x.1 * (-m * β * om β H y.2 y.1 * (ind x.2 y.2 - pw β m H y.2) * pw β m H x.2) =
      -(m * β) * (om β H x.2 x.1 * om β H y.2 y.1 * pw β m H x.2 * (ind x.2 y.2 - pw β m H y.2)) by ring,
      abs_mul, abs_neg]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc om β H x.2 x.1 * om β H y.2 y.1 * pw β m H x.2 * |ind x.2 y.2 - pw β m H y.2| ≤ 1 * 1 * 1 * 1 := by
          gcongr
      _ = 1 := by norm_num
  have e2 : |pw β m H x.2 * (β * ind x.2 y.2 * (ind x.1 y.1 - om β H x.2 y.1) * om β H x.2 x.1)| ≤ |β| := by
    rw [show pw β m H x.2 * (β * ind x.2 y.2 * (ind x.1 y.1 - om β H x.2 y.1) * om β H x.2 x.1) =
      β * (pw β m H x.2 * ind x.2 y.2 * om β H x.2 x.1 * (ind x.1 y.1 - om β H x.2 y.1)) by ring, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc pw β m H x.2 * ind x.2 y.2 * om β H x.2 x.1 * |ind x.1 y.1 - om β H x.2 y.1| ≤ 1 * 1 * 1 * 1 := by
          gcongr
      _ = 1 := by norm_num
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ |m * β| + |β| := add_le_add e1 e2
    _ ≤ _ := by linarith [abs_nonneg (m * β), abs_nonneg β]

lemma measurable_wt {β m : ℝ} (x : IL × IR) : Measurable fun H : IL × IR → ℝ => wt β m H x := by
  unfold wt pw om lo lz
  fun_prop

lemma measurable_dw {β m : ℝ} (x y : IL × IR) : Measurable fun H : IL × IR → ℝ => dw β m H x y := by
  unfold dw pw om lo lz
  fun_prop

/-! ### Linear fields of the path -/

/-- The field `Σ_{l,e} φ_l(e)(x) ξ_l(e)` that is linear in the path. -/
def Lin (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (ξ : HPath n p r) : IL × IR → ℝ :=
  fun x => ∑ l, ∑ e, φ l e x * ξ l e

/-- A Lipschitz constant of the field. -/
def Kof (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) : ℝ := ∑ x, ∑ l, ∑ e, |φ l e x|

lemma Kof_nonneg (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) : 0 ≤ Kof φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma continuous_Lin (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) : Continuous (Lin φ) := by
  refine continuous_pi fun x => ?_
  unfold Lin
  exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun e _ =>
    continuous_const.mul ((continuous_apply e).comp (continuous_apply l))

lemma abs_coord_le_pd (ξ ξ' : HPath n p r) (l : Fin (r + 1)) (e : DNoise n p) : |ξ l e - ξ' l e| ≤ pd ξ ξ' := by
  have h1 : |ξ l e - ξ' l e| ≤ vn ((ξ - ξ') l) := by
    have := single_le_sum (f := fun e => |(ξ - ξ') l e|) (fun _ _ => abs_nonneg _) (mem_univ e)
    simpa [vn] using this
  exact h1.trans (vn_le_pn (ξ - ξ') l)

lemma Fnest_Lin_lip {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) :
    LipP (Kof φ) (fun ξ => Fnest β m (base + Lin φ ξ)) := fun ξ ξ' => by
  refine (Fnest_lip hβ hm _ _).trans ?_
  unfold Kof
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  simp only [Pi.add_apply, add_sub_add_left_eq_sub, Lin]
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coord_le_pd ξ ξ' l e) (abs_nonneg _)

/-- Setting the coordinate `(l, e)` of the path to `s`. -/
abbrev setc (l : Fin (r + 1)) (e : DNoise n p) (s : ℝ) (ξ : HPath n p r) : HPath n p r :=
  onLev l (fun z => Function.update z e s) ξ

lemma Lin_setc (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (l : Fin (r + 1)) (e : DNoise n p) (s : ℝ)
    (ξ : HPath n p r) : Lin φ (setc l e s ξ) = Lin φ (setc l e 0 ξ) + s • φ l e := by
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Lin]
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  have : ∀ l', ∑ e', φ l' e' x * setc l e s ξ l' e' - ∑ e', φ l' e' x * setc l e 0 ξ l' e' =
      if l' = l then φ l e x * s else 0 := fun l' => by
    rw [← sum_sub_distrib]
    by_cases hl : l' = l
    · subst hl
      simp only [setc, onLev, Function.update_self, if_true]
      rw [sum_eq_single e]
      · simp
      · intro e' _ he'; simp [Function.update_of_ne he']
      · simp
    · simp [setc, onLev, hl]
  simp_rw [this]
  simp [mul_comm]

lemma setc_eq (l : Fin (r + 1)) (e : DNoise n p) (s : ℝ) (ξ : HPath n p r) :
    setc l e s ξ = Function.update ξ l (Function.update (ξ l) e s) := rfl

lemma setc_setc (l : Fin (r + 1)) (e : DNoise n p) (s s' : ℝ) (ξ : HPath n p r) :
    setc l e s (setc l e s' ξ) = setc l e s ξ := by
  simp [setc, onLev]

lemma continuous_setc (l : Fin (r + 1)) (e : DNoise n p) (s : ℝ) : Continuous (setc (n := n) (p := p) l e s) := by
  unfold setc onLev
  exact continuous_id.update l ((continuous_apply l).update e continuous_const)

/-! ### Coordinate derivatives of the cascade -/

/-- The derivative of the leaf along a direction `d` of the field. -/
def Dir (β m : ℝ) (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (d : IL × IR → ℝ)
    (η : HPath n p r) : ℝ :=
  ∑ y, wt β m (base + Lin φ η) y * d y

/-- The derivative of the leaf along the coordinate `(l, e)`. -/
def DphiF (β m : ℝ) (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (l : Fin (r + 1))
    (e : DNoise n p) (η : HPath n p r) : ℝ :=
  Dir β m base φ (φ l e) η

lemma measurable_wt_Lin {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ)
    (x : IL × IR) : Measurable fun η : HPath n p r => wt β m (base + Lin φ η) x :=
  (measurable_wt x).comp (continuous_const.add (continuous_Lin φ)).measurable

lemma measurable_dw_Lin {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ)
    (x y : IL × IR) : Measurable fun η : HPath n p r => dw β m (base + Lin φ η) x y :=
  (measurable_dw x y).comp (continuous_const.add (continuous_Lin φ)).measurable

lemma measurable_DphiF {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ)
    (l : Fin (r + 1)) (e : DNoise n p) : Measurable (DphiF β m base φ l e) := by
  unfold DphiF Dir
  exact Finset.measurable_sum _ fun y _ => (measurable_wt_Lin base φ y).mul measurable_const

lemma abs_DphiF_le {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ)
    (l : Fin (r + 1)) (e : DNoise n p) (η : HPath n p r) : |DphiF β m base φ l e η| ≤ ∑ y, |φ l e y| :=
  abs_sum_wt_mul_le _ _

lemma hasDerivAt_leaf_setc {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (l : Fin (r + 1)) (e : DNoise n p) (η : HPath n p r) (θ : ℝ) :
    HasDerivAt (fun θ => Fnest β m (base + Lin φ (setc l e θ η))) (DphiF β m base φ l e (setc l e θ η)) θ := by
  have h := hasDerivAt_Fnest_line hβ hm (base + Lin φ (setc l e 0 η)) (φ l e) θ
  have hf : (fun θ => Fnest β m (base + Lin φ (setc l e θ η))) =
      fun θ => Fnest β m (base + Lin φ (setc l e 0 η) + θ • φ l e) := funext fun θ => by
    rw [Lin_setc φ l e θ η, add_assoc]
  rw [hf]
  refine h.congr_deriv ?_
  unfold DphiF Dir
  rw [Lin_setc φ l e θ η, add_assoc]

lemma hasDerivAt_Y {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (l : Fin (r + 1)) (e : DNoise n p) (ξ : HPath n p r) (s : ℝ) {j : ℕ} (hj : j ≤ r) :
    HasDerivAt (fun s => Trec κ (fun η => Fnest β m (base + Lin φ η)) (r - j) (setc l e s ξ))
      (if (l : ℕ) ≤ j then Wavg κ (fun η => Fnest β m (base + Lin φ η)) (DphiF β m base φ l e) (r - j)
        (setc l e s ξ) else 0) s := by
  set leaf : HPath n p r → ℝ := fun η => Fnest β m (base + Lin φ η)
  by_cases hlj : (l : ℕ) ≤ j
  · rw [if_pos hlj]
    have hlip := Fnest_Lin_lip (r := r) hβ hm base φ
    have key := (Trec_hasDerivAt (Kof_nonneg φ) hκ (U := Set.univ) isOpen_univ
      (leaf := fun θ η => leaf (setc l e θ η)) (D := fun θ η => DphiF β m base φ l e (setc l e θ η))
      (a := ∑ y, |φ l e y|) (b := 0) le_rfl
      (fun θ _ => hlip.onLev (Kof_nonneg φ) l e θ)
      (fun θ _ η => hasDerivAt_leaf_setc hβ hm base φ l e η θ)
      (fun θ _ => (measurable_DphiF base φ l e).comp (continuous_setc l e θ).measurable)
      (fun θ _ η => by simpa using abs_DphiF_le base φ l e (setc l e θ η)) (r - j) (by omega)).2.2 s
      (Set.mem_univ s) ξ
    have hf : (fun θ => Trec κ (fun η => leaf (setc l e θ η)) (r - j) ξ) =
        fun θ => Trec κ leaf (r - j) (setc l e θ ξ) := funext fun θ =>
      Trec_onLev κ leaf l (fun z => Function.update z e θ) (r - j) (by omega) (by omega) ξ
    rw [hf, Wavg_onLev κ leaf (DphiF β m base φ l e) l (fun z => Function.update z e s) (r - j) (by omega)
      (by omega) ξ] at key
    exact key
  · rw [if_neg hlj]
    have hf : (fun s => Trec κ leaf (r - j) (setc l e s ξ)) = fun _ => Trec κ leaf (r - j) ξ := funext fun s => by
      refine Trec_congr κ leaf (r - j) _ _ fun k hk => ?_
      have hkl : k ≠ l := fun h => by subst h; omega
      simp [setc, onLev, Function.update_of_ne hkl]
    rw [hf]
    exact hasDerivAt_const s _

/-- The product of the cascade weights is an exponential. -/
lemma prod_Wl_eq (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) (η : HPath n p r) :
    ∏ k ∈ Icc 1 r, Wl κ leaf k η =
      exp (∑ k ∈ Icc 1 r, (-κ k * Trec κ leaf (r - k) η + κ k * Trec κ leaf (r - (k - 1)) η)) := by
  rw [exp_sum]
  refine prod_congr rfl fun k hk => ?_
  have hk' : r - (k - 1) = r - k + 1 := by simp at hk; omega
  rw [Wl, hk', ← exp_sub]
  ring_nf

lemma measurable_ite_zero {α : Type*} [MeasurableSpace α] {P : Prop} [Decidable P] {f : α → ℝ}
    (hf : P → Measurable f) : Measurable fun x => if P then f x else 0 := by
  by_cases h : P
  · simp only [h, if_true]; exact hf h
  · simp only [h, if_false]; exact measurable_const

/-- The cascade weight `Π = W_1 ⋯ W_r` of the linear field. -/
def PiF (β m : ℝ) (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (κ : ℕ → ℝ)
    (η : HPath n p r) : ℝ :=
  ∏ k ∈ Icc 1 r, Wl κ (fun η => Fnest β m (base + Lin φ η)) k η

/-- The logarithmic derivative of `Π` along the coordinate `(l, e)`. -/
def dlogPi (β m : ℝ) (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (κ : ℕ → ℝ)
    (l : Fin (r + 1)) (e : DNoise n p) (η : HPath n p r) : ℝ :=
  ∑ k ∈ Icc 1 r, -κ k *
    ((if (l : ℕ) ≤ k then Wavg κ (fun η => Fnest β m (base + Lin φ η)) (DphiF β m base φ l e) (r - k) η else 0) -
      (if (l : ℕ) ≤ k - 1 then
        Wavg κ (fun η => Fnest β m (base + Lin φ η)) (DphiF β m base φ l e) (r - (k - 1)) η else 0))

lemma ExpB.PiF {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) :
    ExpB (PiF β m base φ κ) :=
  ExpB.prod _ fun k hk => ExpB.Wl (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) (by simp at hk; omega)
    (by simp at hk; omega)

lemma Wavg_DphiF_bdd {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (l : Fin (r + 1)) (e : DNoise n p) {j : ℕ} (hj : j ≤ r) :
    Measurable (Wavg κ (fun η => Fnest β m (base + Lin φ η)) (DphiF β m base φ l e) j) ∧
      ∀ η, |Wavg κ (fun η => Fnest β m (base + Lin φ η)) (DphiF β m base φ l e) j η| ≤ ∑ y, |φ l e y| :=
  Wavg_bdd (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) (measurable_DphiF base φ l e)
    (abs_DphiF_le base φ l e) j hj

lemma dlogPi_bdd {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (l : Fin (r + 1)) (e : DNoise n p) :
    Measurable (dlogPi β m base φ κ l e) ∧
      ∀ η, |dlogPi β m base φ κ l e η| ≤ ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |φ l e y|) := by
  constructor
  · unfold dlogPi
    refine Finset.measurable_sum _ fun k hk => measurable_const.mul (Measurable.sub
      (measurable_ite_zero fun h => (Wavg_DphiF_bdd hβ hm base φ hκ l e (by simp at hk; omega)).1)
      (measurable_ite_zero fun h => (Wavg_DphiF_bdd hβ hm base φ hκ l e (by simp at hk; omega)).1))
  · intro η
    unfold dlogPi
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hA : |(if (l : ℕ) ≤ k then Wavg κ (fun η => Fnest β m (base + Lin φ η)) (DphiF β m base φ l e) (r - k) η
        else 0)| ≤ ∑ y, |φ l e y| := by
      split_ifs
      · exact (Wavg_DphiF_bdd hβ hm base φ hκ l e (by omega)).2 η
      · simp; exact sum_nonneg fun _ _ => abs_nonneg _
    have hB : |(if (l : ℕ) ≤ k - 1 then
        Wavg κ (fun η => Fnest β m (base + Lin φ η)) (DphiF β m base φ l e) (r - (k - 1)) η else 0)| ≤
        ∑ y, |φ l e y| := by
      split_ifs
      · exact (Wavg_DphiF_bdd hβ hm base φ hκ l e (by omega)).2 η
      · simp; exact sum_nonneg fun _ _ => abs_nonneg _
    exact (abs_sub _ _).trans (by linarith)

/-- **Gaussian integration by parts in the cascade**, along the coordinate `(l, e)` of the path. -/
theorem casc_ibp {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (l : Fin (r + 1)) (e : DNoise n p) (x : IL × IR) :
    ∫ ξ, ξ l e * (PiF β m base φ κ ξ * wt β m (base + Lin φ ξ) x) ∂pathGauss n p r =
      ∫ ξ, PiF β m base φ κ ξ * (∑ y, dw β m (base + Lin φ ξ) x y * φ l e y +
        wt β m (base + Lin φ ξ) x * dlogPi β m base φ κ l e ξ) ∂pathGauss n p r := by
  set leaf : HPath n p r → ℝ := fun η => Fnest β m (base + Lin φ η)
  have hPi := ExpB.PiF hβ hm base φ hκ
  have hwt : ExpB fun ξ : HPath n p r => wt β m (base + Lin φ ξ) x :=
    ExpB.of_bounded (measurable_wt_Lin base φ x) (C := 1) fun ξ => by
      rw [abs_of_nonneg (wt_nonneg _ _ _ _)]; exact wt_le_one _ _
  have hdw : ExpB fun ξ : HPath n p r => ∑ y, dw β m (base + Lin φ ξ) x y * φ l e y :=
    ExpB.sum _ fun y _ => (ExpB.of_bounded (measurable_dw_Lin base φ x y) (fun ξ => abs_dw_le _ x y)).mul
      (ExpB.const _)
  have hdl : ExpB (dlogPi β m base φ κ l e) :=
    ExpB.of_bounded (dlogPi_bdd hβ hm base φ hκ l e).1 (dlogPi_bdd hβ hm base φ hκ l e).2
  refine path_ibp l e (G := fun ξ => PiF β m base φ κ ξ * wt β m (base + Lin φ ξ) x)
    (G' := fun ξ => PiF β m base φ κ ξ * (∑ y, dw β m (base + Lin φ ξ) x y * φ l e y +
        wt β m (base + Lin φ ξ) x * dlogPi β m base φ κ l e ξ)) (fun ξ s => ?_) (hPi.mul hwt)
    (hPi.mul (hdw.add (hwt.mul hdl)))
  rw [← setc_eq]
  -- the derivative of `Π`
  have hS : HasDerivAt (fun s => ∑ k ∈ Icc 1 r, (-κ k * Trec κ leaf (r - k) (setc l e s ξ) +
      κ k * Trec κ leaf (r - (k - 1)) (setc l e s ξ))) (dlogPi β m base φ κ l e (setc l e s ξ)) s := by
    have := HasDerivAt.fun_sum (u := Icc 1 r) (x := s) fun k hk =>
      ((hasDerivAt_Y hβ hm base φ hκ l e ξ s (j := k) (by simp at hk; omega)).const_mul (-κ k)).add
        ((hasDerivAt_Y hβ hm base φ hκ l e ξ s (j := k - 1) (by simp at hk; omega)).const_mul (κ k))
    refine this.congr_deriv ?_
    unfold dlogPi
    refine sum_congr rfl fun k _ => by ring
  have hP : HasDerivAt (fun s => PiF β m base φ κ (setc l e s ξ))
      (PiF β m base φ κ (setc l e s ξ) * dlogPi β m base φ κ l e (setc l e s ξ)) s := by
    have := hS.exp
    simp only [PiF, prod_Wl_eq]
    exact this
  have hw : HasDerivAt (fun s => wt β m (base + Lin φ (setc l e s ξ)) x)
      (∑ y, dw β m (base + Lin φ (setc l e s ξ)) x y * φ l e y) s := by
    have h := hasDerivAt_wt_line (β := β) (m := m) (base + Lin φ (setc l e 0 ξ)) (φ l e) x s
    have hf : (fun s => wt β m (base + Lin φ (setc l e s ξ)) x) =
        fun s => wt β m (base + Lin φ (setc l e 0 ξ) + s • φ l e) x := funext fun s => by
      rw [Lin_setc φ l e s ξ, add_assoc]
    rw [hf]
    refine h.congr_deriv ?_
    rw [Lin_setc φ l e s ξ, add_assoc]
  refine (hP.mul hw).congr_deriv ?_
  ring

lemma hasDerivAt_Fnest_curve {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) {H : ℝ → IL × IR → ℝ} {H' : IL × IR → ℝ}
    {θ : ℝ} (h : HasDerivAt H H' θ) :
    HasDerivAt (fun θ => Fnest β m (H θ)) (∑ y, wt β m (H θ) y * H' y) θ := by
  have := (hasFDerivAt_Fnest β m (H θ) hβ hm).comp_hasDerivAt θ h
  refine this.congr_deriv ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

lemma continuous_wt {β m : ℝ} (x : IL × IR) : Continuous fun H : IL × IR → ℝ => wt β m H x :=
  continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β m H x).continuousAt

lemma abs_Lin_le (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (ξ : HPath n p r) (x : IL × IR) :
    |Lin φ ξ x| ≤ (∑ l, ∑ e, |φ l e x|) * pn ξ := by
  unfold Lin
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have : |ξ l e| ≤ vn (ξ l) := single_le_sum (f := fun e => |ξ l e|) (fun _ _ => abs_nonneg _) (mem_univ e)
  exact this.trans (vn_le_pn ξ l)

lemma sum_abs_Lin_le (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (ξ : HPath n p r) :
    ∑ x, |Lin φ ξ x| ≤ Kof φ * pn ξ := by
  unfold Kof; rw [sum_mul]
  exact sum_le_sum fun x _ => abs_Lin_le φ ξ x

/-! ### Shifts of the base field -/

/-- The logarithmic derivative of `Π` along a shift `d` of the base field. -/
def dlogB (β m : ℝ) (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (κ : ℕ → ℝ)
    (d : IL × IR → ℝ) (η : HPath n p r) : ℝ :=
  ∑ k ∈ Icc 1 r, -κ k *
    (Wavg κ (fun η => Fnest β m (base + Lin φ η)) (Dir β m base φ d) (r - k) η -
      Wavg κ (fun η => Fnest β m (base + Lin φ η)) (Dir β m base φ d) (r - (k - 1)) η)

lemma measurable_Dir {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ)
    (d : IL × IR → ℝ) : Measurable (Dir β m base φ d) := by
  unfold Dir
  exact Finset.measurable_sum _ fun y _ => (measurable_wt_Lin base φ y).mul measurable_const

lemma hasDerivAt_Y_base {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (d : IL × IR → ℝ) (ξ : HPath n p r) (θ : ℝ) {j : ℕ} (hj : j ≤ r) :
    HasDerivAt (fun θ : ℝ => Trec κ (fun η => Fnest β m (base + θ • d + Lin φ η)) (r - j) ξ)
      (Wavg κ (fun η => Fnest β m (base + θ • d + Lin φ η)) (Dir β m (base + θ • d) φ d) (r - j) ξ) θ :=
  (Trec_hasDerivAt (Kof_nonneg φ) hκ (U := Set.univ) isOpen_univ
      (leaf := fun (θ : ℝ) η => Fnest β m (base + θ • d + Lin φ η)) (D := fun (θ : ℝ) => Dir β m (base + θ • d) φ d)
      (a := ∑ y, |d y|) (b := 0) le_rfl
      (fun θ _ => Fnest_Lin_lip hβ hm _ φ)
      (fun θ _ η => by
        have h := hasDerivAt_Fnest_line hβ hm (base + Lin φ η) d θ
        have hf : (fun θ : ℝ => Fnest β m (base + θ • d + Lin φ η)) =
            fun θ : ℝ => Fnest β m (base + Lin φ η + θ • d) :=
          funext fun θ => by rw [add_right_comm]
        rw [hf]
        refine h.congr_deriv ?_
        unfold Dir; rw [add_right_comm])
      (fun θ _ => measurable_Dir _ φ d)
      (fun θ _ η => by simpa [Dir] using abs_sum_wt_mul_le (β := β) (m := m) (base + θ • d + Lin φ η) d)
      (r - j) (by omega)).2.2 θ (Set.mem_univ θ) ξ

lemma hasDerivAt_PiF_base {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (d : IL × IR → ℝ) (ξ : HPath n p r) (x : IL × IR) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => PiF β m (base + θ • d) φ κ ξ * wt β m (base + θ • d + Lin φ ξ) x)
      (PiF β m (base + θ • d) φ κ ξ * (∑ y, dw β m (base + θ • d + Lin φ ξ) x y * d y +
        wt β m (base + θ • d + Lin φ ξ) x * dlogB β m (base + θ • d) φ κ d ξ)) θ := by
  have hS : HasDerivAt (fun θ : ℝ => ∑ k ∈ Icc 1 r,
      (-κ k * Trec κ (fun η => Fnest β m (base + θ • d + Lin φ η)) (r - k) ξ +
        κ k * Trec κ (fun η => Fnest β m (base + θ • d + Lin φ η)) (r - (k - 1)) ξ))
      (dlogB β m (base + θ • d) φ κ d ξ) θ := by
    have := HasDerivAt.fun_sum (u := Icc 1 r) (x := θ) fun k hk =>
      ((hasDerivAt_Y_base hβ hm base φ hκ d ξ θ (j := k) (by simp at hk; omega)).const_mul (-κ k)).add
        ((hasDerivAt_Y_base hβ hm base φ hκ d ξ θ (j := k - 1) (by simp at hk; omega)).const_mul (κ k))
    refine this.congr_deriv ?_
    unfold dlogB
    refine sum_congr rfl fun k _ => by ring
  have hP : HasDerivAt (fun θ : ℝ => PiF β m (base + θ • d) φ κ ξ)
      (PiF β m (base + θ • d) φ κ ξ * dlogB β m (base + θ • d) φ κ d ξ) θ := by
    have := hS.exp
    simp only [PiF, prod_Wl_eq]
    exact this
  have hw : HasDerivAt (fun θ : ℝ => wt β m (base + θ • d + Lin φ ξ) x)
      (∑ y, dw β m (base + θ • d + Lin φ ξ) x y * d y) θ := by
    have h := hasDerivAt_wt_line (β := β) (m := m) (base + Lin φ ξ) d x θ
    have hf : (fun θ : ℝ => wt β m (base + θ • d + Lin φ ξ) x) = fun θ : ℝ => wt β m (base + Lin φ ξ + θ • d) x :=
      funext fun θ => by rw [add_right_comm]
    rw [hf]
    refine h.congr_deriv ?_
    rw [add_right_comm]
  refine (hP.mul hw).congr_deriv ?_
  ring

end Field

/-! ### Uniform estimates -/

/-- `Trec` is monotone with constants: `ℓ ≤ ℓ' + δ` gives `Trec ℓ ≤ Trec ℓ' + δ`. -/
lemma Trec_le_add {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {ℓ ℓ' : HPath n p r → ℝ} (hl : LipP K ℓ) (hl' : LipP K ℓ') {δ : ℝ} (h : ∀ ξ, ℓ ξ ≤ ℓ' ξ + δ) :
    ∀ m ≤ r, ∀ ξ, Trec κ ℓ m ξ ≤ Trec κ ℓ' m ξ + δ := by
  intro m
  induction m with
  | zero => intro _; exact h
  | succ m ih =>
    intro hm ξ
    rw [Trec_succ, Trec_succ]
    have hκd := hκ (r - m) (by omega) (by omega)
    set Y := Trec κ ℓ m
    set Y' := Trec κ ℓ' m
    have hI := lev_integrable (Trec_lip hK hκ hl m (by omega)) hK hκd (lev r m) ξ
    have hI' := lev_integrable (Trec_lip hK hκ hl' m (by omega)) hK hκd (lev r m) ξ
    have hP' := lev_pos (Trec_lip hK hκ hl' m (by omega)) hK hκd (lev r m) ξ
    have hge : exp (-κ (r - m) * δ) * ∫ ζ, exp (-κ (r - m) * Y' (Function.update ξ (lev r m) ζ)) ∂dGauss n p ≤
        ∫ ζ, exp (-κ (r - m) * Y (Function.update ξ (lev r m) ζ)) ∂dGauss n p := by
      rw [← integral_const_mul]
      refine integral_mono (hI'.const_mul _) hI fun ζ => ?_
      simp only
      rw [← exp_add, exp_le_exp]
      have := ih (by omega) (Function.update ξ (lev r m) ζ)
      nlinarith
    have hlog := log_le_log (by positivity) hge
    rw [log_mul (exp_pos _).ne' hP'.ne', log_exp] at hlog
    have hinv : 0 < (κ (r - m))⁻¹ := inv_pos.2 hκd
    change -(κ (r - m))⁻¹ * log (∫ ζ, exp (-κ (r - m) * Y (Function.update ξ (lev r m) ζ)) ∂dGauss n p) ≤
      -(κ (r - m))⁻¹ * log (∫ ζ, exp (-κ (r - m) * Y' (Function.update ξ (lev r m) ζ)) ∂dGauss n p) + δ
    have := mul_le_mul_of_nonneg_left hlog hinv.le
    have hk : (κ (r - m))⁻¹ * (-κ (r - m) * δ) = -δ := by field_simp
    nlinarith

lemma Trec_abs_sub_le {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {ℓ ℓ' : HPath n p r → ℝ} (hl : LipP K ℓ) (hl' : LipP K ℓ') {δ : ℝ} (h : ∀ ξ, |ℓ ξ - ℓ' ξ| ≤ δ)
    {m : ℕ} (hm : m ≤ r) (ξ : HPath n p r) : |Trec κ ℓ m ξ - Trec κ ℓ' m ξ| ≤ δ := by
  have h1 := Trec_le_add hK hκ hl hl' (δ := δ) (fun ξ => by linarith [(abs_le.1 (h ξ)).2]) m hm ξ
  have h2 := Trec_le_add hK hκ hl' hl (δ := δ) (fun ξ => by linarith [(abs_le.1 (h ξ)).1]) m hm ξ
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The tilted constants accumulated over `m` levels. -/
def tiltS (κ : ℕ → ℝ) (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => tiltS κ K m + tiltC (n := n) (p := p) (κ (r - m) * K)

/-- Linear growth of the tilted average. -/
lemma Wavg_growth {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) {g : HPath n p r → ℝ} (hgm : Measurable g) {a b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ ξ, |g ξ| ≤ a + b * pn ξ) :
    ∀ m ≤ r, Measurable (Wavg κ leaf g m) ∧
      ∀ ξ, |Wavg κ leaf g m ξ| ≤ a + b * tiltS (n := n) (p := p) (r := r) κ K m + b * pn ξ := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hgm, fun ξ => by simpa [tiltS, Wavg] using hg ξ⟩
  | succ m ih =>
    intro hm
    obtain ⟨hWm, hWb⟩ := ih (by omega)
    have hY := Trec_lip hK hκ hlf m (by omega)
    have hκd := hκ (r - m) (by omega) (by omega)
    have hYc := hY.continuous hK
    refine ⟨?_, fun ξ => ?_⟩
    · rw [Wavg_succ]
      exact (measurable_lev_integral (G := fun x => exp (-κ (r - m) * Trec κ leaf m x) * Wavg κ leaf g m x)
          ((continuous_exp.comp (continuous_const.mul hYc)).measurable.mul hWm) (lev r m)).div
        (measurable_lev_integral (G := fun x => exp (-κ (r - m) * Trec κ leaf m x))
          (continuous_exp.comp (continuous_const.mul hYc)).measurable (lev r m))
    · have := (tilt_bound hY hK hκd hb (lev r m) ξ hWm (a := a + b * tiltS (n := n) (p := p) (r := r) κ K m)
        (fun ξ => hWb ξ)).2
      rw [Wavg_succ]
      simp only [tiltS]
      linarith

/-- A uniform bound for a product of cascade weights. -/
lemma prod_Wl_le {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf : HPath n p r → ℝ} (hlf : LipP K leaf) (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ r) (ξ : HPath n p r) :
    ∏ k ∈ S, Wl κ leaf k ξ ≤
      (∏ k ∈ S, (lowC (n := n) (p := p) (κ k * K))⁻¹) * exp ((∑ k ∈ S, κ k * K) * pn ξ) := by
  rw [sum_mul, exp_sum, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ => (Wl_pos _ _ _ _).le) fun k hk => ?_
  refine (Wl_le hK hκ hlf (hS k hk).1 (hS k hk).2 ξ).trans ?_
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (inv_nonneg.2 (lowC_pos _).le)
  exact mul_le_mul_of_nonneg_left (vn_le_pn ξ _) (mul_nonneg (hκ k (hS k hk).1 (hS k hk).2).le hK)

/-- A derivative in a parameter of a family of continuous functions is measurable. -/
lemma measurable_of_hasDerivAt_param {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {F : ℝ → E → ℝ} {F' : E → ℝ} (hF : ∀ θ, Continuous (F θ)) (θ0 : ℝ)
    (hd : ∀ X, HasDerivAt (fun θ => F θ X) (F' X) θ0) : Measurable F' := by
  have hlim : ∀ X, Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (F (θ0 + ((k : ℝ) + 1)⁻¹) X - F θ0 X)) atTop (𝓝 (F' X)) := by
    intro X
    have h1 := (hd X).tendsto_slope_zero_right
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      swap; · show (0 : ℝ) < ((k : ℝ) + 1)⁻¹; positivity
      exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by simp
    have := h1.comp h2
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, smul_eq_mul, inv_inv]
  refine measurable_of_tendsto_metrizable (fun k => ?_) (tendsto_pi_nhds.2 hlim)
  exact (continuous_const.mul ((hF _).sub (hF _))).measurable

/-- A directional derivative of a continuous function is measurable. -/
lemma measurable_of_hasDerivAt_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Φ Φ' : E → ℝ} (hΦ : Continuous Φ) (v : E)
    (hd : ∀ X, HasDerivAt (fun s : ℝ => Φ (X + s • v)) (Φ' X) 0) : Measurable Φ' := by
  have hlim : ∀ X, Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (Φ (X + ((k : ℝ) + 1)⁻¹ • v) - Φ X)) atTop (𝓝 (Φ' X)) := by
    intro X
    have h1 := (hd X).tendsto_slope_zero_right
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      swap; · show (0 : ℝ) < ((k : ℝ) + 1)⁻¹; positivity
      exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by simp
    have := h1.comp h2
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, inv_inv]
  refine measurable_of_tendsto_metrizable (fun k => ?_) (tendsto_pi_nhds.2 hlim)
  exact (continuous_const.mul ((hΦ.comp (continuous_id.add continuous_const)).sub hΦ)).measurable

lemma integrable_pn : Integrable (fun ξ : HPath n p r => pn ξ) (pathGauss n p r) := by
  refine (integrable_exp_pn (n := n) (p := p) (r := r) 1).mono' continuous_pn.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pn_nonneg ξ), one_mul]
  linarith [add_one_le_exp (pn ξ)]

lemma LipP.integrable {K : ℝ} (hK : 0 ≤ K) {ℓ : HPath n p r → ℝ} (hl : LipP K ℓ) :
    Integrable ℓ (pathGauss n p r) := by
  refine ((integrable_const |ℓ 0|).add (integrable_pn.const_mul K)).mono' (hl.continuous hK).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  have h := hl ξ 0
  have : pd ξ 0 = pn ξ := by simp [pd]
  rw [this] at h
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have := abs_sub_abs_le_abs_sub (ℓ ξ) (ℓ 0)
  linarith

/-- **Differentiation of `E T₀`** for a family of leaves. -/
theorem hasDerivAt_integral_Trec {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf D : ℝ → HPath n p r → ℝ} {a b : ℝ} (hb : 0 ≤ b) (hlip : ∀ θ, LipP K (leaf θ))
    (hder : ∀ θ ξ, HasDerivAt (fun θ => leaf θ ξ) (D θ ξ) θ) (hDm : ∀ θ, Measurable (D θ))
    (hDb : ∀ θ ξ, |D θ ξ| ≤ a + b * pn ξ) (θ0 : ℝ) :
    HasDerivAt (fun θ => ∫ ξ, Trec κ (leaf θ) r ξ ∂pathGauss n p r)
      (∫ ξ, Wavg κ (leaf θ0) (D θ0) r ξ ∂pathGauss n p r) θ0 := by
  have hT := Trec_hasDerivAt hK hκ (U := Set.univ) isOpen_univ (leaf := leaf) (D := D) hb
    (fun θ _ => hlip θ) (fun θ _ => hder θ) (fun θ _ => hDm θ) (fun θ _ => hDb θ) r le_rfl
  have hG := fun θ => Wavg_growth hK hκ (hlip θ) (hDm θ) hb (hDb θ) r le_rfl
  have hbd : Integrable (fun ξ : HPath n p r => a + b * tiltS (n := n) (p := p) (r := r) κ K r + b * pn ξ)
      (pathGauss n p r) := (integrable_const _).add (integrable_pn.const_mul b)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := pathGauss n p r) (x₀ := θ0)
    (F := fun θ ξ => Trec κ (leaf θ) r ξ) (F' := fun θ ξ => Wavg κ (leaf θ) (D θ) r ξ)
    (bound := fun ξ => a + b * tiltS (n := n) (p := p) (r := r) κ K r + b * pn ξ) Filter.univ_mem
    (Eventually.of_forall fun θ => ((Trec_lip hK hκ (hlip θ) r le_rfl).continuous hK).aestronglyMeasurable)
    ((Trec_lip hK hκ (hlip θ0) r le_rfl).integrable hK) (hG θ0).1.aestronglyMeasurable
    (Eventually.of_forall fun ξ θ _ => by rw [Real.norm_eq_abs]; exact (hG θ).2 ξ) hbd
    (Eventually.of_forall fun ξ θ _ => hT.2.2 θ (Set.mem_univ θ) ξ)).2

lemma abs_integral_Wavg_le {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {leaf D : HPath n p r → ℝ} {a b : ℝ} (hb : 0 ≤ b) (hlip : LipP K leaf) (hDm : Measurable D)
    (hDb : ∀ ξ, |D ξ| ≤ a + b * pn ξ) :
    |∫ ξ, Wavg κ leaf D r ξ ∂pathGauss n p r| ≤
      a + b * tiltS (n := n) (p := p) (r := r) κ K r + b * ∫ ξ, pn ξ ∂pathGauss n p r := by
  have hG := Wavg_growth hK hκ hlip hDm hb hDb r le_rfl
  have hbd : Integrable (fun ξ : HPath n p r => a + b * tiltS (n := n) (p := p) (r := r) κ K r + b * pn ξ)
      (pathGauss n p r) := (integrable_const _).add (integrable_pn.const_mul b)
  have h := norm_integral_le_of_norm_le hbd (Eventually.of_forall fun ξ => by
    rw [Real.norm_eq_abs]; exact hG.2 ξ)
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [integral_add (integrable_const _) (integrable_pn.const_mul b), integral_const, integral_const_mul]
  simp

section Field2

variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]

/-- The uniform constants bounding `Π`. -/
def CPi (κ : ℕ → ℝ) (K : ℝ) : ℝ := ∏ k ∈ Icc 1 r, (lowC (n := n) (p := p) (κ k * K))⁻¹
def cPi (κ : ℕ → ℝ) (K : ℝ) : ℝ := ∑ k ∈ Icc 1 r, κ k * K

lemma PiF_le {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (ξ : HPath n p r) :
    PiF β m base φ κ ξ ≤ CPi (n := n) (p := p) (r := r) κ (Kof φ) * exp (cPi (r := r) κ (Kof φ) * pn ξ) :=
  prod_Wl_le (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) _ (fun k hk => by simp at hk; omega) ξ

lemma PiF_pos {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (κ : ℕ → ℝ)
    (ξ : HPath n p r) : 0 < PiF β m base φ κ ξ :=
  prod_pos fun k _ => Wl_pos _ _ _ _

lemma dlogB_bdd {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (base : IL × IR → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (d : IL × IR → ℝ) :
    Measurable (dlogB β m base φ κ d) ∧
      ∀ η, |dlogB β m base φ κ d η| ≤ ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |d y|) := by
  have hW := fun j (hj : j ≤ r) => Wavg_bdd (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ)
    (measurable_Dir (β := β) (m := m) base φ d) (fun η => abs_sum_wt_mul_le (β := β) (m := m)
      (base + Lin φ η) d) j hj
  constructor
  · unfold dlogB
    exact Finset.measurable_sum _ fun k hk => measurable_const.mul
      ((hW _ (by simp at hk; omega)).1.sub (hW _ (by simp at hk; omega)).1)
  · intro η
    unfold dlogB
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := (hW (r - k) (by omega)).2 η
    have h2 := (hW (r - (k - 1)) (by omega)).2 η
    exact (abs_sub _ _).trans (by linarith)


end Field2

/-! ### Integration by parts for `X` -/

lemma integrable_exp_sum_abs {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun x : ι → ℝ => exp (c * ∑ i, |x i|)) (gaussV (E := ι) 1) := by
  simp_rw [mul_sum, exp_sum]
  exact Integrable.fintype_prod (f := fun _ x => exp (c * |x|)) fun _ => integrable_exp_abs_N01 c

lemma integrable_coord_mul_bdd {ι : Type*} [Fintype ι] (k : ι) {G : (ι → ℝ) → ℝ} (hG : Measurable G) {M : ℝ}
    (hb : ∀ x, |G x| ≤ M) : Integrable (fun x : ι → ℝ => x k * G x) (gaussV (E := ι) 1) := by
  refine ((integrable_exp_sum_abs (ι := ι) 1).mul_const M).mono' ((measurable_pi_apply k).mul hG).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, one_mul]
  have h1 : |x k| ≤ exp (∑ i, |x i|) := by
    have := single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ k)
    linarith [add_one_le_exp (∑ i, |x i|)]
  exact mul_le_mul h1 (hb x) (abs_nonneg _) (exp_pos _).le

lemma integrable_bdd_gaussV {ι : Type*} [Fintype ι] {G : (ι → ℝ) → ℝ} (hG : Measurable G) {M : ℝ}
    (hb : ∀ x, |G x| ≤ M) : Integrable G (gaussV (E := ι) 1) :=
  (integrable_const M).mono' hG.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

/-- **Gaussian integration by parts for `X`**: `E[X_ij Φ(X)] = p⁻¹ E[∂_{ij}Φ(X)]`. -/
theorem Xlaw_ibp {n p : ℕ} (hp : 0 < p) (i : Fin n) (j : Fin p) {Φ Φ' : Matrix (Fin n) (Fin p) ℝ → ℝ}
    (hΦm : Measurable Φ) (hΦ'm : Measurable Φ') {M M' : ℝ} (hΦb : ∀ X, |Φ X| ≤ M) (hΦ'b : ∀ X, |Φ' X| ≤ M')
    (hd : ∀ X (s : ℝ), HasDerivAt (fun s : ℝ => Φ (X + s • Matrix.single i j (1 : ℝ))) (Φ' (X + s • Matrix.single i j (1 : ℝ))) s) :
    ∫ X, X i j * Φ X ∂Xlaw n p = (p : ℝ)⁻¹ * ∫ X, Φ' X ∂Xlaw n p := by
  rw [Xlaw]
  set c : ℝ := (√(p : ℝ))⁻¹
  have hc : c * c = (p : ℝ)⁻¹ := by
    simp only [c, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p)]
  have hXof : Measurable (Xof : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => measurable_pi_apply (i, a)
  have hT : Measurable fun x : Fin n × Fin p → ℝ => c • (Xof x : Matrix (Fin n) (Fin p) ℝ) :=
    hXof.const_smul c
  have hij : Measurable fun X : Matrix (Fin n) (Fin p) ℝ => X i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hm1 : AEStronglyMeasurable (fun X : Matrix (Fin n) (Fin p) ℝ => X i j * Φ X)
      (Measure.map (fun x : Fin n × Fin p → ℝ => c • (Xof x : Matrix (Fin n) (Fin p) ℝ)) (gaussV 1)) :=
    (hij.mul hΦm).aestronglyMeasurable
  rw [integral_map (f := fun X : Matrix (Fin n) (Fin p) ℝ => X i j * Φ X) hT.aemeasurable hm1,
    integral_map hT.aemeasurable hΦ'm.aestronglyMeasurable]
  have hupd : ∀ (x : Fin n × Fin p → ℝ) (s : ℝ), c • (Xof (Function.update x (i, j) s) : Matrix (Fin n) (Fin p) ℝ) =
      c • Xof (Function.update x (i, j) 0) + (c * s) • Matrix.single i j (1 : ℝ) := fun x s => by
    ext a b
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.single_apply]
    change c * Function.update x (i, j) s (a, b) = c * Function.update x (i, j) 0 (a, b) + (c * s) * _
    by_cases h : (a, b) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      have : ¬ (i = a ∧ j = b) := fun h' => h (by rw [h'.1, h'.2])
      rw [if_neg this]; ring
  have key := pi_update_ibp (ι := Fin n × Fin p) (i, j) (G := fun x => Φ (c • Xof x))
    (G' := fun x => c * Φ' (c • Xof x)) (fun x s => by
      have hf : (fun s => Φ (c • Xof (Function.update x (i, j) s))) =
          fun s => Φ (c • Xof (Function.update x (i, j) 0) + (c * s) • Matrix.single i j (1 : ℝ)) :=
        funext fun s => by rw [hupd x s]
      show HasDerivAt (fun s => Φ (c • Xof (Function.update x (i, j) s)))
        (c * Φ' (c • Xof (Function.update x (i, j) s))) s
      rw [hf, hupd x s]
      have h1 := hd (c • Xof (Function.update x (i, j) 0)) (c * s)
      have h2 : HasDerivAt (fun s => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
      have := h1.comp s h2
      rw [mul_comm]; exact this)
    (integrable_coord_mul_bdd (i, j) (hΦm.comp hT) fun x => hΦb _)
    (integrable_bdd_gaussV (measurable_const.mul (hΦ'm.comp hT)) (M := |c| * M') fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ'b _) (abs_nonneg _))
    (integrable_bdd_gaussV (hΦm.comp hT) fun x => hΦb _)
  have hl : ∀ x : Fin n × Fin p → ℝ, (c • (Xof x : Matrix (Fin n) (Fin p) ℝ)) i j * Φ (c • Xof x) =
      c * (x (i, j) * Φ (c • Xof x)) := fun x => by simp [Xof]; ring
  simp_rw [hl]
  rw [integral_const_mul, key, integral_const_mul, ← mul_assoc, hc]

end GaussianComparison.Limit
