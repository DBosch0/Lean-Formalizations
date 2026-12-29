/-
Paper V, `eq:ruelle`: proof of `ruelle_log` from the law of the tree sum (`TreeLaw.lean`).

* `leafSum_eq_TS`: the sum over the leaves `Σ_γ u_γ Y(marks along γ)` with the weights `rawW` of `Ruelle.lean` is the
  recursive tree sum `TS`.
* `YR_eq_XE`, `XE_eq_exp`: the `[0,∞]` recursion `YR` along the exponents `ζ_1 < ⋯ < ζ_r` is `e^{X₀}`, with `X₀`
  the recursion `Xrec` of `Ruelle.lean`, under the finiteness hypothesis `RecFin`.
-/
import GaussianComparison.Cascade.Ruelle
import GaussianComparison.Cascade.TreeLaw

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open Poisson

section LeafSum

variable {M : Type*} [MeasurableSpace M]

/-- The marks along the branch of `γ`, as a sequence (constant below the leaf). -/
def brN {r : ℕ} (m : List ℕ → M) (γ : Leaf r) : ℕ → M := fun i => m (anc γ i)

/-- The weight `∏_l Γ_{γ|l}^{−1/ζ(l+s)}` with general exponents. -/
def rawG (ζ : ℕ → ℝ) (s : ℕ) {r : ℕ} (e : List ℕ → ℝ) (γ : Leaf r) : ℝ :=
  ∏ l : Fin r, arr e (anc γ l) (γ l) ^ (-(ζ (l + s))⁻¹)

lemma anc_cons_zero {r : ℕ} (j : ℕ) (γ : Leaf r) : anc (Fin.cons j γ : Leaf (r + 1)) 0 = [] := by
  simp [anc]

lemma anc_cons_succ {r : ℕ} (j : ℕ) (γ : Leaf r) (l : ℕ) :
    anc (Fin.cons j γ : Leaf (r + 1)) (l + 1) = j :: anc γ l := by
  simp [anc, List.ofFn_succ]

lemma anc_zero_len {γ : Leaf 0} (i : ℕ) : anc γ i = [] := by simp [anc]

lemma arr_cons (e : List ℕ → ℝ) (j : ℕ) (u : List ℕ) (i : ℕ) : arr e (j :: u) i = arr (sh j e) u i := by
  simp [arr, sh]

lemma arr_nil (e : List ℕ → ℝ) (j : ℕ) : arr e [] j = Gam (rootA e) j := by
  simp [arr, Gam, rootA]

lemma arr_nonneg {e : List ℕ → ℝ} (he : ∀ u, 0 ≤ e u) (u : List ℕ) (i : ℕ) : 0 ≤ arr e u i :=
  Finset.sum_nonneg fun _ _ => he _

lemma rawG_nonneg (ζ : ℕ → ℝ) (s : ℕ) {r : ℕ} {e : List ℕ → ℝ} (he : ∀ u, 0 ≤ e u) (γ : Leaf r) :
    0 ≤ rawG ζ s e γ :=
  Finset.prod_nonneg fun l _ => rpow_nonneg (arr_nonneg he _ _) _

lemma rawG_cons (ζ : ℕ → ℝ) (s : ℕ) {r : ℕ} (e : List ℕ → ℝ) (j : ℕ) (γ : Leaf r) :
    rawG ζ s e (Fin.cons j γ : Leaf (r + 1)) =
      arr e [] j ^ (-(ζ s)⁻¹) * rawG ζ (s + 1) (sh j e) γ := by
  simp only [rawG]
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [anc_cons_zero]
  · refine Finset.prod_congr rfl fun l _ => ?_
    rw [Fin.val_succ, anc_cons_succ, Fin.cons_succ, arr_cons,
      show ((l : ℕ) + 1 + s) = (l : ℕ) + (s + 1) by omega]

lemma brN_cons {r : ℕ} (m : List ℕ → M) (j : ℕ) (γ : Leaf r) :
    brN m (Fin.cons j γ : Leaf (r + 1)) = cnM (m []) (brN (sh j m) γ) := by
  funext i
  cases i with
  | zero => simp [brN, cnM, anc_cons_zero]
  | succ i => simp [brN, cnM, anc_cons_succ, sh]

/-- **The sum over the leaves is the tree sum.** -/
theorem leafSum_eq_TS (ζ : ℕ → ℝ) : ∀ (r s : ℕ) {e : List ℕ → ℝ}, (∀ u, 0 ≤ e u) → ∀ (Y : (ℕ → M) → ℝ≥0∞)
    (m : List ℕ → M), ∑' γ : Leaf r, ENNReal.ofReal (rawG ζ s e γ) * Y (brN m γ) =
      TS ((List.range' s r).map ζ) Y e m
  | 0, s, e, he, Y, m => by
    rw [tsum_fintype, Fintype.sum_unique]
    simp only [rawG, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul, List.range'_zero,
      List.map_nil, TS]
    congr 1
    funext i
    simp [brN, anc_zero_len]
  | r + 1, s, e, he, Y, m => by
    rw [← (Fin.consEquiv fun _ : Fin (r + 1) => ℕ).tsum_eq, ENNReal.tsum_prod', List.range'_succ, List.map_cons, TS]
    refine tsum_congr fun j => ?_
    simp only [Fin.consEquiv_apply]
    have hsh : ∀ u, 0 ≤ sh j e u := fun u => he _
    rw [← leafSum_eq_TS ζ r (s + 1) hsh, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [rawG_cons, ENNReal.ofReal_mul (rpow_nonneg (arr_nonneg he _ _) _), brN_cons, mul_assoc, arr_nil]
    congr 2
    simp only [wS]
    have hG : 0 ≤ Gam (rootA e) j := Finset.sum_nonneg fun _ _ => he _
    rw [max_eq_left hG, neg_div, one_div]

end LeafSum

section RecLink

variable {M : Type*} [MeasurableSpace M] {r : ℕ} [Grid r]

/-- The `[0,∞]` version of `Xrec`: `Y_r = Y`, `Y_{l−1} = (E_l Y_l^{ζ_l})^{1/ζ_l}`, on branches. -/
def XE (P : ℕ → Measure M) (Y0 : Branch M r → ℝ≥0∞) : ℕ → Branch M r → ℝ≥0∞
  | 0 => Y0
  | m + 1 => fun ω => (∫⁻ z, XE P Y0 m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) ^
      gridZ r (r - m) ∂P (r - m)) ^ (1 / gridZ r (r - m))

/-- A branch as a sequence, constant below the leaf. -/
def extB (ω : Branch M r) : ℕ → M := fun i => ω ⟨min i r, by omega⟩

/-- Changing the mark at depth `i`. -/
def updB (ω : Branch M r) (i : ℕ) (z : M) : Branch M r := fun t => if (t : ℕ) = i then z else ω t

lemma update_eq_updB (ω : Branch M r) {i : ℕ} (hi : i < r + 1) (z : M) :
    Function.update ω ⟨i, hi⟩ z = updB ω i z := by
  funext t
  simp only [updB, Function.update, Fin.ext_iff]
  split_ifs <;> simp_all

/-- The marks of `ω` above depth `k`, followed by `l`. -/
def preB (ω : Branch M r) (k : ℕ) (l : ℕ → M) : ℕ → M := fun i => if i < k then extB ω i else l (i - k)

/-- The first `r + 1` marks of a sequence. -/
def toB (ν : ℕ → M) : Branch M r := fun i => ν i

lemma extB_updB (ω : Branch M r) {i : ℕ} (hi : i ≤ r) (z : M) : extB (updB ω i z) i = z := by
  simp [extB, updB, min_eq_left hi]

lemma preB_cnM (ω : Branch M r) {k : ℕ} (hk : k < r) (z : M) (ν : ℕ → M) :
    preB ω k (cnM (extB ω k) ν) = preB (updB ω (k + 1) z) (k + 1) ν := by
  funext i
  simp only [preB, extB, updB]
  by_cases h1 : i < k
  · rw [if_pos h1, if_pos (by omega), if_neg (show ¬ (min i r = k + 1) by omega)]
  · by_cases h2 : i = k
    · subst h2
      rw [if_neg h1, if_pos (by omega), if_neg (show ¬ (min i r = i + 1) by omega), Nat.sub_self]
      simp [cnM]
    · rw [if_neg h1, if_neg (by omega)]
      obtain ⟨d, rfl⟩ : ∃ d, i = k + 1 + d := ⟨i - (k + 1), by omega⟩
      simp [cnM, show k + 1 + d - k = d + 1 by omega]

lemma toB_preB_self (ω : Branch M r) : toB (preB ω r fun _ => extB ω r) = ω := by
  funext i
  have := i.isLt
  simp only [toB, preB, extB]
  split_ifs with h
  · congr 1; exact Fin.ext (by simp; omega)
  · congr 1; exact Fin.ext (by simp; omega)

/-- **The `[0,∞]` recursion along the tree is the recursion along a branch.** -/
theorem YR_eq_XE (P : ℕ → Measure M) (Y0 : Branch M r → ℝ≥0∞) :
    ∀ j, j ≤ r → ∀ ω : Branch M r, YR ((List.range' (r - j + 1) j).map (gridZ r)) (fun l => P (l + (r - j)))
      (fun ν => Y0 (toB (preB ω (r - j) ν))) (extB ω (r - j)) = XE P Y0 j ω
  | 0, _, ω => by
    simp only [Nat.sub_zero, List.range'_zero, List.map_nil, YR, XE]
    rw [toB_preB_self]
  | j + 1, hj, ω => by
    simp only [XE]
    simp_rw [update_eq_updB ω (Nat.lt_succ_of_le (Nat.sub_le r j))]
    have IH := fun z => YR_eq_XE P Y0 j (Nat.le_of_succ_le hj) (updB ω (r - j) z)
    simp_rw [extB_updB ω (Nat.sub_le r j)] at IH
    simp_rw [← IH]
    obtain ⟨k, hk1, hk2⟩ : ∃ k, r - (j + 1) = k ∧ r - j = k + 1 := ⟨_, rfl, by omega⟩
    rw [hk1, hk2, List.range'_succ, List.map_cons, YR]
    have hkr : k < r := by omega
    have hP1 : P (1 + k) = P (k + 1) := by rw [Nat.add_comm]
    have hPs : (fun l => (fun l => P (l + k)) (l + 1)) = fun l => P (l + (k + 1)) := by
      funext l; show P (l + 1 + k) = P (l + (k + 1)); rw [Nat.add_right_comm, Nat.add_assoc]
    rw [hP1, hPs]
    congr 1
    refine lintegral_congr fun z => ?_
    congr 2
    funext ν
    rw [preB_cnM ω hkr z ν]

end RecLink

section RecExp

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

lemma brLaw_map_eval (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (i : Fin (r + 1)) :
    (brLaw P r).map (fun ω => ω i) = P i := by
  classical
  rw [brLaw, show (fun ω : Branch M r => ω i) = Function.eval i from rfl, Measure.pi_map_eval]
  simp

/-- Replacing one mark of a branch by an independent draw does not change the law. -/
lemma brLaw_update (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] (k : Fin (r + 1)) :
    ((brLaw P r).prod (P k)).map (fun q => Function.update q.1 k q.2) = brLaw P r := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : Branch M r × M => Function.update q.1 k q.2) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (Function.update s k Set.univ) ×ˢ s k := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h k⟩
      by_cases hi : i = k
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = k
      · subst hi; simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  rw [hpre, Measure.prod_prod, brLaw, Measure.pi_pi]
  have : ∀ i : Fin (r + 1), P i (Function.update s k Set.univ i) =
      Function.update (fun i : Fin (r + 1) => P i (s i)) k 1 i := by
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_update_of_mem (Finset.mem_univ k), one_mul, mul_comm]
  rw [Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ (fun i : Fin (r + 1) => P i (s i))
    (Finset.mem_univ k)]

lemma ae_update (P : ℕ → Measure M) [∀ l, IsProbabilityMeasure (P l)] {p : Branch M r → Prop}
    (hp : ∀ᵐ ω ∂brLaw P r, p ω) (k : Fin (r + 1)) :
    ∀ᵐ ω ∂brLaw P r, ∀ᵐ z ∂P k, p (Function.update ω k z) := by
  classical
  have h1 : ∀ᵐ q ∂((brLaw P r).prod (P k)), p (Function.update q.1 k q.2) := by
    rw [← brLaw_update P k] at hp
    exact ae_of_ae_map measurable_update'.aemeasurable hp
  exact Measure.ae_ae_of_ae_prod h1

/-- The leaf `∫ e^{H(ω,s)} π(ds)` in `[0,∞]`. -/
def Y0H (π₀ : Measure S) (H : Branch M r → S → ℝ) (ω : Branch M r) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (exp (H ω s)) ∂π₀

lemma zt_pos' {l : ℕ} (hl : 1 ≤ l) : 0 < gridZ r l := by
  exact Grid.zero.symm.trans_lt (Grid.mono (r := r) hl)

/-- **`Y_l = e^{X_l}`** along a branch, almost surely, under `RecFin`. -/
theorem XE_eq_exp (P : ℕ → Measure M) [hP : ∀ l, IsProbabilityMeasure (P l)] (π₀ : Measure S) (hπ₀ : π₀ ≠ 0)
    (H : Branch M r → S → ℝ) (hfin : RecFin P π₀ H) :
    ∀ m, m ≤ r → ∀ᵐ ω ∂brLaw P r, XE P (Y0H π₀ H) m ω = ENNReal.ofReal (exp (Xrec P (lfE π₀ H) m ω))
  | 0, _ => by
    haveI : NeZero π₀ := ⟨hπ₀⟩
    filter_upwards [hfin.leaf] with ω hω
    simp only [XE, Xrec, Y0H, lfE]
    rw [exp_log (integral_exp_pos hω), ofReal_integral_eq_lintegral_ofReal hω
      (Eventually.of_forall fun s => (exp_pos _).le)]
  | m + 1, hm => by
    have hm' : m < r := hm
    set k : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
    have hζ : 0 < gridZ r (r - m) := zt_pos' (by omega)
    filter_upwards [ae_update P (XE_eq_exp P π₀ hπ₀ H hfin m hm'.le) k, hfin.step m hm'] with ω h1 h2
    simp only [XE, Xrec]
    rw [lintegral_congr_ae (h1.mono fun z hz => by rw [hz])]
    have h3 : ∀ z, ENNReal.ofReal (exp (Xrec P (lfE π₀ H) m (Function.update ω k z))) ^ gridZ r (r - m) =
        ENNReal.ofReal (exp (gridZ r (r - m) * Xrec P (lfE π₀ H) m (Function.update ω k z))) := fun z => by
      rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hζ.le, ← exp_mul, mul_comm]
    simp_rw [h3]
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun z => (exp_pos _).le),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun z => (exp_pos _).le) (one_div_pos.2 hζ).le,
      rpow_def_of_pos (integral_exp_pos h2)]
    congr 2
    ring

end RecExp

section Assemble

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ} [Grid r]

lemma preB_zero (ω : Branch M r) (ν : ℕ → M) : preB ω 0 ν = ν := funext fun i => by simp [preB]

lemma extB_zero (ω : Branch M r) : extB ω 0 = ω 0 := by simp [extB]

lemma expL_pos : ∀ᵐ e ∂expL, ∀ u, 0 < e u := by
  refine ae_all_iff.2 fun u => ?_
  have hm := Measure.infinitePi_map_eval (fun _ : List ℕ => eM) u
  have h0 : ∀ᵐ x ∂eM, 0 < x := by
    have := nuE_pos
    have h2 := Measure.infinitePi_map_eval (fun _ : ℕ => eM) 0
    have h3 : ∀ᵐ x ∂(nuE.map fun e => e 0), 0 < x :=
      (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ioi).2 (this.mono fun e he => he 0)
    unfold nuE at h3; rwa [h2] at h3
  have : ∀ᵐ x ∂(expL.map fun e => e u), 0 < x := by unfold expL; rw [hm]; exact h0
  exact ae_of_ae_map (measurable_pi_apply u).aemeasurable this

/-- The free energy of the cascade as `log A − log U`, with `A = Σ_γ u_γ ∫ e^{H_γ} dπ` and `U = Σ_γ u_γ`. -/
lemma logZT_eq (π₀ : Measure S) [IsFiniteMeasure π₀] (H : Branch M r → S → ℝ)
    (hH : Measurable (Function.uncurry H)) {e : List ℕ → ℝ} (he : ∀ u, 0 ≤ e u) (m : List ℕ → M)
    (hU0 : 0 < UT ((List.range' 1 r).map (gridZ r)) e) (hU1 : UT ((List.range' 1 r).map (gridZ r)) e < ⊤)
    (hA0 : 0 < TS ((List.range' 1 r).map (gridZ r)) (fun ν => Y0H π₀ H (toB ν)) e m)
    (hA1 : TS ((List.range' 1 r).map (gridZ r)) (fun ν => Y0H π₀ H (toB ν)) e m < ⊤) :
    logZT π₀ H (e, m) = log (TS ((List.range' 1 r).map (gridZ r)) (fun ν => Y0H π₀ H (toB ν)) e m).toReal -
      log (UT ((List.range' 1 r).map (gridZ r)) e).toReal := by
  set zs := (List.range' 1 r).map (gridZ r)
  set A := TS zs (fun ν => Y0H π₀ H (toB ν)) e m
  set U := UT zs e
  -- the two leaf sums
  have hAsum : ∑' γ : Leaf r, ENNReal.ofReal (rawW e γ) * Y0H π₀ H (br m γ) = A :=
    leafSum_eq_TS (gridZ r) r 1 he (fun ν => Y0H π₀ H (toB ν)) m
  have hUsum : ∑' γ : Leaf r, ENNReal.ofReal (rawW e γ) = U := by
    have := leafSum_eq_TS (gridZ r) r 1 he (fun _ => (1 : ℝ≥0∞)) m
    simp only [mul_one] at this
    rw [show (rawW e : Leaf r → ℝ) = rawG (gridZ r) 1 e from rfl, this]
    exact TS_const_type _ 1 e m _
  have hraw : ∀ γ : Leaf r, 0 ≤ rawW e γ := rawG_nonneg (gridZ r) 1 he
  have hreal : ∑' γ : Leaf r, rawW e γ = U.toReal := by
    rw [← hUsum, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun γ => (ENNReal.toReal_ofReal (hraw γ)).symm
  have hUr : 0 < U.toReal := ENNReal.toReal_pos hU0.ne' hU1.ne
  have hv : ∀ γ : Leaf r, ENNReal.ofReal (rpcW e γ) = ENNReal.ofReal (rawW e γ) / U := fun γ => by
    rw [rpcW, hreal, ENNReal.ofReal_div_of_pos hUr, ENNReal.ofReal_toReal hU1.ne]
  -- the integral over the tree measure
  have hf : Measurable fun c : Leaf r × S => exp (H (br m c.1) c.2) := by
    have hs : ∀ γ : Leaf r, Measurable fun s => H (br m γ) s := fun γ =>
      hH.comp (f := fun s : S => (br m γ, s)) (measurable_const.prodMk measurable_id)
    have : Measurable fun q : S × Leaf r => exp (H (br m q.2) q.1) :=
      measurable_from_prod_countable_left fun γ => (hs γ).exp
    exact this.comp (f := Prod.swap) measurable_swap
  have hint : ∫ c, exp (H (br m c.1) c.2) ∂treeMeas r e π₀ = (A / U).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun c => (exp_pos _).le) hf.aestronglyMeasurable,
      treeMeas, lintegral_prod (fun c : Leaf r × S => ENNReal.ofReal (exp (H (br m c.1) c.2)))
        (ENNReal.measurable_ofReal.comp hf).aemeasurable, lintegral_sum_measure]
    congr 1
    simp_rw [lintegral_smul_measure, lintegral_dirac, hv]
    rw [← hAsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun γ => ?_
    rw [smul_eq_mul, div_eq_mul_inv, mul_right_comm]
    rfl
  rw [logZT, hint, ENNReal.toReal_div, log_div (ENNReal.toReal_pos hA0.ne' hA1.ne).ne' hUr.ne']

/-- **`eq:ruelle`** (cited in the paper: Panchenko's book, Ch. 2; proved here). For independent marks along the tree and a
finite recursion, `E log Σ_γ v_γ ∫ e^{H_γ(s)} π(ds) = E X₀`. From the law of the tree sum (`A_law`, `A_log`), the
normalisation (`normOK`), the leaf sum as a tree sum (`leafSum_eq_TS`) and the `[0,∞]` recursion along a branch
(`YR_eq_XE`, `XE_eq_exp`). -/
theorem ruelle_log (hr : 1 ≤ r) (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l))
    (π₀ : Measure S) [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) (H : Branch M r → S → ℝ)
    (hH : Measurable (Function.uncurry H)) (hfin : RecFin P π₀ H) :
    ∫ x, logZT π₀ H x ∂treeLaw P = casc P (lfE π₀ H) := by
  haveI := hP
  set zs := (List.range' 1 r).map (gridZ r)
  have hzs : ∀ ζ ∈ zs, ζ ∈ Ioo (0 : ℝ) 1 := by
    intro ζ hζ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hζ
    rw [List.mem_range'_1] at hl
    refine ⟨zt_pos' hl.1, ?_⟩
    exact gridZ_lt_one r (by omega)
  have hpw : zs.Pairwise (· < ·) := by
    refine List.Pairwise.map _ (fun a b hab => ?_) (List.pairwise_lt_range' (s := 1) (n := r))
    exact Grid.mono (r := r) hab
  have N := normOK zs hzs hpw
  set Y : (ℕ → M) → ℝ≥0∞ := fun ν => Y0H π₀ H (toB ν)
  have hY0 : Measurable (Y0H π₀ H) := by
    have : Measurable fun q : Branch M r × S => ENNReal.ofReal (exp (H q.1 q.2)) :=
      ENNReal.measurable_ofReal.comp hH.exp
    exact this.lintegral_prod_right'
  have htoB : Measurable (toB : (ℕ → M) → Branch M r) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hY : Measurable Y := hY0.comp htoB
  have hYR : ∀ ω : Branch M r, YR zs P Y (ω 0) = XE P (Y0H π₀ H) r ω := by
    intro ω
    have := YR_eq_XE P (Y0H π₀ H) r le_rfl ω
    simp only [Nat.sub_self, zero_add, add_zero, preB_zero, extB_zero] at this
    exact this
  have hroot : ∀ᵐ ω ∂brLaw P r, YR zs P Y (ω 0) = ENNReal.ofReal (exp (Xrec P (lfE π₀ H) r ω)) :=
    (XE_eq_exp P π₀ hπ₀ H hfin r le_rfl).mono fun ω h => (hYR ω).trans h
  have hYRm : Measurable (YR zs P Y) := measurable_YR0 zs P hY
  have hmap : (brLaw P r).map (fun ω => ω 0) = P 0 := brLaw_map_eval P 0
  have h0 : ∀ᵐ z ∂P 0, 0 < YR zs P Y z ∧ YR zs P Y z < ⊤ := by
    have hT : MeasurableSet {z | 0 < YR zs P Y z ∧ YR zs P Y z < ⊤} :=
      (measurableSet_lt measurable_const hYRm).inter (measurableSet_lt hYRm measurable_const)
    rw [← hmap]
    refine (ae_map_iff (measurable_pi_apply 0).aemeasurable hT).2 ?_
    filter_upwards [hroot] with ω h
    rw [h]; exact ⟨ENNReal.ofReal_pos.2 (exp_pos _), ENNReal.ofReal_lt_top⟩
  have hlog : ∀ᵐ ω ∂brLaw P r, log (YR zs P Y (ω 0)).toReal = Xrec P (lfE π₀ H) r ω := by
    filter_upwards [hroot] with ω h
    rw [h, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  have hgm : Measurable fun z => log (YR zs P Y z).toReal := hYRm.ennreal_toReal.log
  have hl : Integrable (fun z => log (YR zs P Y z).toReal) (P 0) := by
    rw [← hmap, integrable_map_measure hgm.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable]
    exact hfin.root.congr (hlog.mono fun ω h => h.symm)
  have hcasc : ∫ z, log (YR zs P Y z).toReal ∂P 0 = casc P (lfE π₀ H) := by
    rw [← hmap, integral_map (measurable_pi_apply 0).aemeasurable hgm.aestronglyMeasurable, casc]
    exact integral_congr_ae hlog
  obtain ⟨hAi, hAe⟩ := A_log zs P hY hzs N h0 hl
  have hlaw := A_law zs P hY hzs
  have hApos : ∀ᵐ x ∂treeL P, TS zs Y x.1 x.2 ∈ Set.Ioo (0 : ℝ≥0∞) ⊤ := by
    refine ae_of_map_eq (measurable_TS0 zs hY)
      ((hYRm.comp measurable_fst).mul ((measurable_UT zs).comp measurable_snd)) hlaw measurableSet_Ioo ?_
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := P 0) (ν := expL)).ae h0
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := P 0) (ν := expL)).ae (N.pos.and N.fin)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨ENNReal.mul_pos hq1.1.ne' hq2.1.ne', ENNReal.mul_lt_top hq1.2 hq2.2⟩
  have hepos : ∀ᵐ x ∂treeL P, ∀ u, 0 ≤ x.1 u :=
    (Measure.quasiMeasurePreserving_fst (μ := expL) (ν := markL P)).ae
      (expL_pos.mono fun e he u => (he u).le)
  have hU := (Measure.quasiMeasurePreserving_fst (μ := expL) (ν := markL P)).ae (N.pos.and N.fin)
  have hdec : ∀ᵐ x ∂treeL P, logZT π₀ H x =
      log (TS zs Y x.1 x.2).toReal - log (UT zs x.1).toReal := by
    filter_upwards [hApos, hepos, hU] with x hA he hU
    exact logZT_eq π₀ H hH he x.2 hU.1 hU.2 hA.1 hA.2
  change ∫ x, logZT π₀ H x ∂treeL P = _
  rw [integral_congr_ae hdec, integral_sub hAi (N.log.comp_fst _), hAe, hcasc, treeL,
    integral_fun_fst (f := fun e => log (UT zs e).toReal)]
  simp

end Assemble

end GaussianComparison.Cascade
