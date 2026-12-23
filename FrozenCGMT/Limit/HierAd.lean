/-
Paper III, `app:adaptive`: the adaptive identity `prop:hierad`.

The interpolation of `thm:hierid` is run with profiles `a_j(t) = ∫_t^1 A_j`, `b_j(t) = ∫_t^1 B_j`,
`c_j(t) = ∫_0^t A_jB_j`. The field at time `t` is `√t u_X + f + Lin φ(t) ξ`, where every coefficient of `φ(t)` is a
fixed number times `√v(t)` for a variance increment `v` (`a_l − a_{l−1}`, `b_l − b_{l−1}` or `c_l − c_{l−1}`).

**Regularity.** `√v` is differentiable at `t` when `v(t) > 0` or `v ≡ 0` near `t` (`Reg`). Each increment is monotone
and non-negative on `[0,1]`, so in `(0,1)` it has at most one non-regular point (`nonreg_subsingleton_anti/mono`).
Off this finite set, `E T₀` is differentiable (`Limit/HierGen.lean`) with derivative `(λn/2)` times the cascade
average of the bracket, because `√v · (√v)' = v'/2`. The fundamental theorem of calculus with countably many
exceptional points (`integral_eq_of_hasDerivAt_off_countable_of_le`) and continuity of `E T₀` in `t` give the identity.

**Departure from the paper.** The rates are assumed continuous (the paper says measurable). Continuity makes the
profiles `C¹`; the only use of `prop:hierad` (`cor:hierad`) has continuous rates, from the Cauchy–Lipschitz argument.
-/
import FrozenCGMT.Limit.HierGen

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-! ### Square roots of variance increments -/

/-- The derivative of `√v` where `v > 0`, and `0` elsewhere. -/
def sqd (v w : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < v t then w t / (2 * √(v t)) else 0

/-- `√v` is differentiable at `t`: `v(t) > 0` or `v ≡ 0` near `t`. -/
def Reg (v : ℝ → ℝ) (t : ℝ) : Prop := 0 < v t ∨ v =ᶠ[𝓝 t] 0

lemma hasDerivAt_sqrt_reg {v w : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (w t) t) {t : ℝ} (ht : Reg v t) :
    HasDerivAt (fun t => √(v t)) (sqd v w t) t := by
  rcases ht with h | h
  · simp only [sqd, h, ite_true]
    exact (hv t).sqrt h.ne'
  · have h0 : v t = 0 := h.self_of_nhds
    simp only [sqd, h0, lt_irrefl, ite_false]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (h.mono fun s hs => by simp [hs])

lemma sqrt_mul_sqd {v w : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (w t) t) {t : ℝ} (ht : Reg v t) :
    √(v t) * sqd v w t = w t / 2 := by
  rcases ht with h | h
  · simp only [sqd, h, ite_true]
    have := Real.sqrt_pos.2 h
    field_simp
  · have h0 : v t = 0 := h.self_of_nhds
    have hw : w t = 0 := (hv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h)
    simp [sqd, h0, hw]

/-- Regularity is local, with locally bounded `√v` and `(√v)'`. -/
lemma reg_eventually {v w : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (w t) t) (hw : Continuous w) {t : ℝ}
    (ht : Reg v t) : ∃ B, ∀ᶠ s in 𝓝 t, Reg v s ∧ |sqd v w s| ≤ B := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  rcases ht with h | h
  · refine ⟨(|w t| + 1) / (2 * √(v t / 2)), ?_⟩
    have h1 : ∀ᶠ s in 𝓝 t, v t / 2 < v s := hvc.continuousAt.eventually (lt_mem_nhds (by linarith))
    have h2 : ∀ᶠ s in 𝓝 t, |w s| < |w t| + 1 :=
      (continuous_abs.comp hw).continuousAt.eventually (gt_mem_nhds (by simp only [Function.comp_apply]; linarith))
    filter_upwards [h1, h2] with s hs1 hs2
    have hpos : 0 < v s := lt_trans (by linarith) hs1
    refine ⟨Or.inl hpos, ?_⟩
    simp only [sqd, hpos, ite_true]
    have hq : 0 < √(v t / 2) := Real.sqrt_pos.2 (by linarith)
    have hq' : √(v t / 2) ≤ √(v s) := Real.sqrt_le_sqrt hs1.le
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(v s))]
    exact div_le_div₀ (by positivity) hs2.le (by positivity) (by linarith)
  · refine ⟨0, ?_⟩
    filter_upwards [h.eventually_nhds] with s hs
    have h0 : v s = 0 := hs.self_of_nhds
    exact ⟨Or.inr hs, by simp [sqd, h0]⟩

/-- An antitone increment, non-negative up to `1`, has at most one non-regular point in `(0,1)`. -/
lemma nonreg_subsingleton_anti {v : ℝ → ℝ} (hanti : Antitone v) (hnn : ∀ t ≤ 1, 0 ≤ v t) :
    {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Reg v t}.Subsingleton := by
  intro t1 h1 t2 h2
  by_contra hne
  have hzero : ∀ t, t ∈ Set.Ioo (0 : ℝ) 1 → ¬ Reg v t → v t = 0 := fun t ht hr =>
    le_antisymm (not_lt.1 fun h => hr (Or.inl h)) (hnn t ht.2.le)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine h2.2 (Or.inr ?_)
    filter_upwards [Ioo_mem_nhds hlt h2.1.2] with s hs
    exact le_antisymm ((hanti hs.1.le).trans (hzero t1 h1.1 h1.2).le) (hnn s hs.2.le)
  · refine h1.2 (Or.inr ?_)
    filter_upwards [Ioo_mem_nhds hlt h1.1.2] with s hs
    exact le_antisymm ((hanti hs.1.le).trans (hzero t2 h2.1 h2.2).le) (hnn s hs.2.le)

/-- A monotone increment, non-negative from `0`, has at most one non-regular point in `(0,1)`. -/
lemma nonreg_subsingleton_mono {v : ℝ → ℝ} (hmono : Monotone v) (hnn : ∀ t, 0 ≤ t → 0 ≤ v t) :
    {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Reg v t}.Subsingleton := by
  intro t1 h1 t2 h2
  by_contra hne
  have hzero : ∀ t, t ∈ Set.Ioo (0 : ℝ) 1 → ¬ Reg v t → v t = 0 := fun t ht hr =>
    le_antisymm (not_lt.1 fun h => hr (Or.inl h)) (hnn t ht.1.le)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine h1.2 (Or.inr ?_)
    filter_upwards [Ioo_mem_nhds h1.1.1 hlt] with s hs
    exact le_antisymm ((hmono hs.2.le).trans (hzero t2 h2.1 h2.2).le) (hnn s hs.1.le)
  · refine h2.2 (Or.inr ?_)
    filter_upwards [Ioo_mem_nhds h2.1.1 hlt] with s hs
    exact le_antisymm ((hmono hs.2.le).trans (hzero t1 h1.1 h1.2).le) (hnn s hs.1.le)

/-- `∫_t^1 g` has derivative `−g(t)`. -/
lemma hasDerivAt_integral_to_one {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in t..1, g s) (-g t) t := by
  have h := (hg.integral_hasStrictDerivAt 1 t).hasDerivAt.neg
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [Pi.neg_apply, intervalIntegral.integral_symm 1 u]

/-- `∫_0^t g` has derivative `g(t)`. -/
lemma hasDerivAt_integral_from_zero {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t :=
  (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma antitone_integral_to_one {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s) :
    Antitone fun t => ∫ s in t..1, g s := by
  intro t t' htt'
  have := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) t t')
    (hg.intervalIntegrable (μ := volume) t' 1)
  have h0 : 0 ≤ ∫ s in t..t', g s := intervalIntegral.integral_nonneg htt' fun s _ => hg0 s
  simp only
  linarith

lemma monotone_integral_from_zero {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s) :
    Monotone fun t => ∫ s in (0 : ℝ)..t, g s := by
  intro t t' htt'
  have := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 t)
    (hg.intervalIntegrable (μ := volume) t t')
  have h0 : 0 ≤ ∫ s in t..t', g s := intervalIntegral.integral_nonneg htt' fun s _ => hg0 s
  simp only
  linarith

/-! ### Coefficients as fixed factors times scalars -/

variable {n p r : ℕ} {IL : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL] {M : ℕ} [NeZero M]

/-- The kind of a coordinate of a vertex: `g` (`0`), `h` (`1`), `z` (`2`). -/
def kindG : DNoise n p → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- The fixed factors of the coefficients: `√(n/p) R`, `L`, `√n`. -/
def cfG (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ := fun l e x =>
  match e with
  | Sum.inl q => √((n : ℝ) / p) * Rf x.2 q.1 q.2
  | Sum.inr (Sum.inl q) => Lf x.1 q.1 q.2
  | Sum.inr (Sum.inr _) => √(n : ℝ)

/-- Coefficients `cfG · S(kind, level)`. -/
def phiS (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (S : Fin 3 → ℕ → ℝ) :
    Fin (r + 1) → DNoise n p → IL × Fin M → ℝ :=
  fun l e x => cfG Lf Rf l e x * S (kindG e) l

/-- The increments `a_l − a_{l−1}`, `b_l − b_{l−1}`, `c_l − c_{l−1}` of a profile. -/
def incr (a b c : ℕ → ℝ) : Fin 3 → ℕ → ℝ :=
  ![fun l => a l - prevV a l, fun l => b l - prevV b l, fun l => c l - prevV c l]

omit [DecidableEq IL] [Nonempty IL] [NeZero M] in
lemma frob_gPath (a : ℕ → ℝ) (ξ : HPath n p r) (R : Mat p 1) :
    frob (gPath a ξ) R = ∑ l : Fin (r + 1), ∑ q : Fin p × Fin 1, R q.1 q.2 * √(a l - prevV a l) * ξ l (Sum.inl q) := by
  unfold frob gPath
  simp only [Matrix.sum_apply, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
  simp_rw [Fintype.sum_prod_type (f := fun q : Fin p × Fin 1 => _), sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq IL] [Nonempty IL] [NeZero M] in
lemma frob_hPath (b : ℕ → ℝ) (ξ : HPath n p r) (L : Mat n 1) :
    frob (hPath b ξ) L = ∑ l : Fin (r + 1), ∑ q : Fin n × Fin 1, L q.1 q.2 * √(b l - prevV b l) *
      ξ l (Sum.inr (Sum.inl q)) := by
  unfold frob hPath
  simp only [Matrix.sum_apply, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
  simp_rw [Fintype.sum_prod_type (f := fun q : Fin n × Fin 1 => _), sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  ring

/-- The field of the interpolation with profiles `(a,b,c)` is `baseG (√t) + Lin (phiS √incr)`. -/
lemma Ufield_eqS (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (t : ℝ) (a b c : ℕ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) :
    Ufield Lf Rf f t a b c X ξ = baseG Lf Rf f (√t) X + Lin (phiS Lf Rf fun k l => √(incr a b c k l)) ξ := by
  funext x
  have hz : zPath c ξ = ∑ l : Fin (r + 1), √(n : ℝ) * √(c l - prevV c l) * ξ l (Sum.inr (Sum.inr ())) := by
    unfold zPath
    refine sum_congr rfl fun l _ => ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  simp only [Ufield, baseG, uX, Pi.add_apply, Lin, phiS, hz, frob_gPath, frob_hPath]
  simp_rw [sum_DNoise]
  simp only [cfG, kindG, incr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, sum_add_distrib, mul_sum, mul_assoc]
  ring

omit [DecidableEq IL] [Nonempty IL] [NeZero M] in
lemma Kof_phiS_le (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) {S : Fin 3 → ℕ → ℝ} {B : ℝ}
    (hS : ∀ k, ∀ l ≤ r, |S k l| ≤ B) :
    Kof (phiS (r := r) Lf Rf S) ≤ (∑ x, ∑ l : Fin (r + 1), ∑ e : DNoise n p, |cfG Lf Rf l e x|) * B := by
  unfold Kof phiS
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun l _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hS _ l (Nat.lt_succ_iff.1 l.2)) (abs_nonneg _)

/-! ### Continuity of `E T₀` in the parameters -/

variable {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {f : Mat n 1 → Fin M → ℝ} {β m : ℝ} {κ : ℕ → ℝ}

omit [DecidableEq IL] [Nonempty IL] [NeZero M] in
lemma Kof_linC_conv (φ0 φ1 : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Kof (linC φ0 (fun l e x => φ1 l e x - φ0 l e x) s) ≤ (1 - s) * Kof φ0 + s * Kof φ1 := by
  unfold Kof linC
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have h : φ0 l e x + s * (φ1 l e x - φ0 l e x) = (1 - s) * φ0 l e x + s * φ1 l e x := by ring
  rw [h]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs.1]

/-- `E_ξ T₀` is Lipschitz in `(σ, φ)` on `{Kof φ ≤ K}`. -/
lemma abs_FXg_param_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {K : ℝ}
    {φ0 φ1 : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ} (h0 : Kof φ0 ≤ K) (h1 : Kof φ1 ≤ K) (σ0 σ1 : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    |FXg (r := r) Lf Rf f β m κ σ1 φ1 X - FXg (r := r) Lf Rf f β m κ σ0 φ0 X| ≤
      |σ1 - σ0| * ∑ y, |uX Lf Rf X y| + Kof (fun l e x => φ1 l e x - φ0 l e x) *
        (tiltS (n := n) (p := p) (r := r) κ K r + ∫ ξ, pn ξ ∂pathGauss n p r) := by
  set Δ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ := fun l e x => φ1 l e x - φ0 l e x
  have hK0 : 0 ≤ K := (Kof_nonneg _).trans h0
  set g : ℝ → ℝ := fun s => FXg (r := r) Lf Rf f β m κ (σ0 + s * (σ1 - σ0)) (linC φ0 Δ s) X
  have hd : ∀ s, HasDerivAt g (DXg Lf Rf f β m κ (σ0 + s * (σ1 - σ0)) (σ1 - σ0) (linC φ0 Δ s) Δ X) s :=
    fun s => hasDerivAt_FXg_line hβ hm hκ σ0 (σ1 - σ0) φ0 Δ X s
  have hb : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖DXg Lf Rf f β m κ (σ0 + s * (σ1 - σ0)) (σ1 - σ0) (linC φ0 Δ s) Δ X‖ ≤
      |σ1 - σ0| * ∑ y, |uX Lf Rf X y| + Kof Δ * (tiltS (n := n) (p := p) (r := r) κ K r +
        ∫ ξ, pn ξ ∂pathGauss n p r) := fun s hs => by
    have hKs : Kof (linC φ0 Δ s) ≤ K := (Kof_linC_conv φ0 φ1 (Set.Ico_subset_Icc_self hs)).trans (by
      have := hs.1; have := hs.2; nlinarith)
    rw [Real.norm_eq_abs]
    refine (abs_integral_Wavg_le hK0 hκ (Kof_nonneg Δ) ((leafG_lip hβ hm _ _ X).mono hKs)
      (measurable_DTg _ _ _ _ X) (fun ξ => abs_DTg_le _ _ _ _ X ξ)).trans_eq ?_
    ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := 1)
    (fun s _ => (hd s).hasDerivWithinAt) hb 1 ⟨zero_le_one, le_rfl⟩
  have hg1 : g 1 = FXg (r := r) Lf Rf f β m κ σ1 φ1 X := by
    simp only [g]; congr 1
    · ring
    · funext l e x; simp [linC, Δ]
  have hg0 : g 0 = FXg (r := r) Lf Rf f β m κ σ0 φ0 X := by
    simp only [g, zero_mul, add_zero, linC_zero]
  rw [hg1, hg0, Real.norm_eq_abs, sub_zero, mul_one] at this
  exact this

/-! ### Bounds on cascade averages -/

lemma integral_PiF_le_one (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (base : IL × Fin M → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) : ∫ ξ, PiF β m base φ κ ξ ∂pathGauss n p r ≤ 1 := by
  have h := integral_Pi_eq (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) (ExpB.const (n := n) (p := p) (r := r) 1)
  simp only [mul_one] at h
  change ∫ ξ, PiF β m base φ κ ξ ∂pathGauss n p r = _ at h
  rw [h]
  have hW := Wavg_bdd (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) (g := fun _ => (1 : ℝ)) measurable_const
    (a := 1) (fun _ => by simp) r le_rfl
  have := norm_integral_le_of_norm_le_const (μ := pathGauss n p r) (C := 1)
    (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hW.2 ξ)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

lemma abs_cascTerm_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (base : IL × Fin M → ℝ)
    (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ) {j : ℕ} (hj : j ≤ r) (F : IL × Fin M → IL × Fin M → ℝ) :
    |cascTerm κ (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) j F| ≤
      ∑ y, ∑ z, |F y z| := by
  rw [← integral_Pi_V2 base φ hβ hm hκ hj F]
  have hV := V2_bdd base φ hβ hm hκ hj F
  have hPi := ExpB.PiF hβ hm base φ hκ
  set c := ∑ y, ∑ z, |F y z|
  have hc : 0 ≤ c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have h1 := norm_integral_le_of_norm_le (f := fun ξ => PiF β m base φ κ ξ * V2 base φ κ β m j F ξ)
    (hPi.integrable.mul_const c) (Eventually.of_forall fun ξ => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos (β := β) (m := m) base φ κ ξ)]
    exact mul_le_mul_of_nonneg_left (hV.2 ξ) (PiF_pos (β := β) (m := m) base φ κ ξ).le)
  rw [Real.norm_eq_abs, integral_mul_const] at h1
  refine h1.trans ?_
  have := integral_PiF_le_one hβ hm hκ base φ
  nlinarith

lemma abs_cascPair_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {lam : ℝ}
    (base : IL × Fin M → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ)
    (F : ℕ → IL × Fin M → IL × Fin M → ℝ) :
    |cascPair κ lam (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) F| ≤
      ∑ j ∈ range (r + 1), |zetaC r κ lam (j + 1) - zetaC r κ lam j| * ∑ y, ∑ z, |F j y z| := by
  unfold cascPair
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cascTerm_le hβ hm hκ base φ (by simp at hj; omega) (F j)) (abs_nonneg _)

/-! ### The kernel of `phiS` coefficients -/

omit [Nonempty IL] [NeZero M] in
lemma Kfam_phiS (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (S T : Fin 3 → ℕ → ℝ) (j : ℕ) (y z : IL × Fin M) :
    Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
      (fun q => phiS Lf Rf T q.1 q.2) (fun q => phiS Lf Rf S q.1 q.2) j y z =
      ∑ l : Fin (r + 1), if (l : ℕ) ≤ j then (n : ℝ) / p * frob (Rf y.2) (Rf z.2) * (T 0 l * S 0 l) +
        frob (Lf y.1) (Lf z.1) * (T 1 l * S 1 l) + (n : ℝ) * (T 2 l * S 2 l) else 0 := by
  unfold Kfam
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [sum_DNoise, frob_col (Rf y.2), frob_col (Lf y.1)]
    simp only [phiS, cfG, kindG]
    have h1 : √((n : ℝ) / p) * √((n : ℝ) / p) = (n : ℝ) / p := Real.mul_self_sqrt (by positivity)
    have h2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by positivity)
    have e1 : ∑ q : Fin p × Fin 1, √((n : ℝ) / p) * Rf y.2 q.1 q.2 * T 0 l * (√((n : ℝ) / p) * Rf z.2 q.1 q.2 * S 0 l) =
        (n : ℝ) / p * (∑ q : Fin p × Fin 1, Rf y.2 q.1 q.2 * Rf z.2 q.1 q.2) * (T 0 l * S 0 l) := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun q _ => by
        linear_combination (Rf y.2 q.1 q.2 * Rf z.2 q.1 q.2 * T 0 l * S 0 l) * h1
    have e2 : ∑ q : Fin n × Fin 1, Lf y.1 q.1 q.2 * T 1 l * (Lf z.1 q.1 q.2 * S 1 l) =
        (∑ q : Fin n × Fin 1, Lf y.1 q.1 q.2 * Lf z.1 q.1 q.2) * (T 1 l * S 1 l) := by
      rw [sum_mul]
      exact sum_congr rfl fun q _ => by ring
    rw [e1, e2]
    linear_combination (T 2 l * S 2 l) * h2
  · simp

/-! ### The adaptive profiles -/

section Rates

variable (Ar Br : ℝ → ℕ → ℝ)

/-- The rates of the increments: `A_l − A_{l−1}`, `B_l − B_{l−1}`, `A_lB_l − A_{l−1}B_{l−1}` at time `s`. -/
def rateI (k : Fin 3) (l : ℕ) (s : ℝ) : ℝ :=
  ![Ar s l - prevV (fun l => Ar s l) l, Br s l - prevV (fun l => Br s l) l,
    Ar s l * Br s l - prevV (fun l => Ar s l * Br s l) l] k

/-- The increment of kind `k` at level `l` of the adaptive profile at time `t`. -/
def vK (k : Fin 3) (l : ℕ) (t : ℝ) : ℝ := incr (adProf Ar Br t).1 (adProf Ar Br t).2.1 (adProf Ar Br t).2.2 k l

/-- Its derivative in `t`. -/
def wK (k : Fin 3) (l : ℕ) (t : ℝ) : ℝ := ![-rateI Ar Br 0 l t, -rateI Ar Br 1 l t, rateI Ar Br 2 l t] k

variable {Ar Br}

lemma continuous_rateI (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (k : Fin 3)
    (l : ℕ) : Continuous (rateI Ar Br k l) := by
  have hA := fun l => (hc l).1
  have hB := fun l => (hc l).2
  unfold rateI
  fin_cases k <;> rcases l with _ | l <;>
    simp only [ prevV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Nat.add_one_ne_zero, ite_true, ite_false, Nat.add_sub_cancel, sub_zero] <;>
    fun_prop

lemma vK_eq (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (l : ℕ) (t : ℝ) :
    vK Ar Br 0 l t = ∫ s in t..1, rateI Ar Br 0 l s ∧ vK Ar Br 1 l t = ∫ s in t..1, rateI Ar Br 1 l s ∧
      vK Ar Br 2 l t = ∫ s in (0 : ℝ)..t, rateI Ar Br 2 l s := by
  have hA := fun l => (hc l).1
  have hB := fun l => (hc l).2
  rcases l with _ | l
  · simp [vK, incr, adProf, rateI, prevV]
  · simp only [vK, incr, adProf, rateI, prevV, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [intervalIntegral.integral_sub ((hA _).intervalIntegrable _ _) ((hA _).intervalIntegrable _ _)]
    · rw [intervalIntegral.integral_sub ((hB _).intervalIntegrable _ _) ((hB _).intervalIntegrable _ _)]
    · exact (intervalIntegral.integral_sub (((hA _).mul (hB _)).intervalIntegrable _ _)
        (((hA _).mul (hB _)).intervalIntegrable _ _)).symm

lemma hasDerivAt_vK (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (k : Fin 3) (l : ℕ)
    (t : ℝ) : HasDerivAt (vK Ar Br k l) (wK Ar Br k l t) t := by
  have h := vK_eq hc l
  fin_cases k
  · show HasDerivAt (vK Ar Br 0 l) (wK Ar Br 0 l t) t
    rw [show vK Ar Br 0 l = fun t => ∫ s in t..1, rateI Ar Br 0 l s from funext fun t => (h t).1]
    exact hasDerivAt_integral_to_one (continuous_rateI hc 0 l) t
  · show HasDerivAt (vK Ar Br 1 l) (wK Ar Br 1 l t) t
    rw [show vK Ar Br 1 l = fun t => ∫ s in t..1, rateI Ar Br 1 l s from funext fun t => (h t).2.1]
    exact hasDerivAt_integral_to_one (continuous_rateI hc 1 l) t
  · show HasDerivAt (vK Ar Br 2 l) (wK Ar Br 2 l t) t
    rw [show vK Ar Br 2 l = fun t => ∫ s in (0 : ℝ)..t, rateI Ar Br 2 l s from funext fun t => (h t).2.2]
    exact hasDerivAt_integral_from_zero (continuous_rateI hc 2 l) t

lemma continuous_wK (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (k : Fin 3) (l : ℕ) :
    Continuous (wK Ar Br k l) := by
  fin_cases k
  · show Continuous (wK Ar Br 0 l)
    exact (continuous_rateI hc 0 l).neg
  · show Continuous (wK Ar Br 1 l)
    exact (continuous_rateI hc 1 l).neg
  · show Continuous (wK Ar Br 2 l)
    exact continuous_rateI hc 2 l

lemma rateI_nonneg {r : ℕ} (hR : AdRates r Ar Br) (k : Fin 3) {l : ℕ} (hl : l ≤ r) (s : ℝ) :
    0 ≤ rateI Ar Br k l s := by
  have hA0 := fun l => (hR.nonneg s l).1
  have hB0 := fun l => (hR.nonneg s l).2
  fin_cases k <;> rcases l with _ | l <;>
    simp only [rateI, prevV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Nat.add_one_ne_zero, ite_true, ite_false, Nat.add_sub_cancel, sub_zero, sub_nonneg]
  · exact hA0 0
  · exact (hR.mono s l (by omega)).1
  · exact hB0 0
  · exact (hR.mono s l (by omega)).2
  · exact mul_nonneg (hA0 0) (hB0 0)
  · exact mul_le_mul (hR.mono s l (by omega)).1 (hR.mono s l (by omega)).2 (hB0 l) (hA0 (l + 1))

/-- In `(0,1)`, each increment has at most one non-regular point. -/
lemma nonreg_subsingleton {r : ℕ} (hR : AdRates r Ar Br)
    (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (k : Fin 3) {l : ℕ} (hl : l ≤ r) :
    {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Reg (vK Ar Br k l) t}.Subsingleton := by
  have h := vK_eq hc l
  fin_cases k
  · show {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Reg (vK Ar Br 0 l) t}.Subsingleton
    rw [show vK Ar Br 0 l = fun t => ∫ s in t..1, rateI Ar Br 0 l s from funext fun t => (h t).1]
    exact nonreg_subsingleton_anti (antitone_integral_to_one (continuous_rateI hc 0 l) (rateI_nonneg hR 0 hl))
      fun t ht => intervalIntegral.integral_nonneg ht fun s _ => rateI_nonneg hR 0 hl s
  · show {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Reg (vK Ar Br 1 l) t}.Subsingleton
    rw [show vK Ar Br 1 l = fun t => ∫ s in t..1, rateI Ar Br 1 l s from funext fun t => (h t).2.1]
    exact nonreg_subsingleton_anti (antitone_integral_to_one (continuous_rateI hc 1 l) (rateI_nonneg hR 1 hl))
      fun t ht => intervalIntegral.integral_nonneg ht fun s _ => rateI_nonneg hR 1 hl s
  · show {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Reg (vK Ar Br 2 l) t}.Subsingleton
    rw [show vK Ar Br 2 l = fun t => ∫ s in (0 : ℝ)..t, rateI Ar Br 2 l s from funext fun t => (h t).2.2]
    exact nonreg_subsingleton_mono (monotone_integral_from_zero (continuous_rateI hc 2 l) (rateI_nonneg hR 2 hl))
      fun t ht => intervalIntegral.integral_nonneg ht fun s _ => rateI_nonneg hR 2 hl s

/-- The cumulative derivative of the increments: `Σ_{l ≤ j} w_k(l)` is `−A_j`, `−B_j`, `A_jB_j`. -/
lemma sum_wK {r : ℕ} {j : ℕ} (hj : j ≤ r) (t : ℝ) :
    (∑ l : Fin (r + 1), (if (l : ℕ) ≤ j then wK Ar Br 0 l t else 0) = -Ar t j) ∧
    (∑ l : Fin (r + 1), (if (l : ℕ) ≤ j then wK Ar Br 1 l t else 0) = -Br t j) ∧
    (∑ l : Fin (r + 1), (if (l : ℕ) ≤ j then wK Ar Br 2 l t else 0) = Ar t j * Br t j) := by
  have e : ∀ (g : ℕ → ℝ) (c : ℝ), ∑ l : Fin (r + 1), (if (l : ℕ) ≤ j then c * (g l - prevV g l) else 0) = c * g j :=
    fun g c => by
      rw [← sum_fin_telescope g hj, mul_sum]
      exact sum_congr rfl fun l _ => by split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · have := e (fun l => Ar t l) (-1)
    simp only [neg_one_mul] at this
    rw [← this]; rfl
  · have := e (fun l => Br t l) (-1)
    simp only [neg_one_mul] at this
    rw [← this]; rfl
  · have := e (fun l => Ar t l * Br t l) 1
    simp only [one_mul] at this
    rw [← this]; rfl

end Rates

/-! ### `E T₀` along the adaptive path -/

section Curve

variable (Lf Rf f β m κ) (Ar Br : ℝ → ℕ → ℝ)

/-- The coefficients at time `t`. -/
def phiA (t : ℝ) : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ := phiS Lf Rf fun k l => √(vK Ar Br k l t)

/-- Their derivative at a regular time. -/
def psiA (t : ℝ) : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ :=
  phiS Lf Rf fun k l => sqd (vK Ar Br k l) (wK Ar Br k l) t

/-- `E T₀` at time `t`. -/
def GA (t : ℝ) : ℝ := ∫ X, FXg (r := r) Lf Rf f β m κ (√t) (phiA Lf Rf Ar Br t) X ∂Xlaw n p

end Curve

variable {Ar Br : ℝ → ℕ → ℝ}

lemma abs_DXg_le_of (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {σ τ K K' T : ℝ}
    {φ ψ : Fin (r + 1) → DNoise n p → IL × Fin M → ℝ} (hK : Kof φ ≤ K) (hK' : Kof ψ ≤ K') (hT : |τ| ≤ T)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    |DXg (r := r) Lf Rf f β m κ σ τ φ ψ X| ≤
      T * ∑ y, |uX Lf Rf X y| + K' * (tiltS (n := n) (p := p) (r := r) κ K r + ∫ ξ, pn ξ ∂pathGauss n p r) := by
  have hK0 : 0 ≤ K := (Kof_nonneg _).trans hK
  have hK'0 : 0 ≤ K' := (Kof_nonneg _).trans hK'
  refine (abs_integral_Wavg_le hK0 hκ hK'0 ((leafG_lip hβ hm σ φ X).mono hK) (measurable_DTg _ _ _ _ X)
    (fun ξ => (abs_DTg_le _ _ _ _ X ξ).trans (add_le_add
      (mul_le_mul_of_nonneg_right hT (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_le_mul_of_nonneg_right hK' (pn_nonneg ξ))))).trans_eq ?_
  ring

lemma continuous_vK (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (k : Fin 3) (l : ℕ) :
    Continuous (vK Ar Br k l) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_vK hc k l t).continuousAt

/-- **The derivative of `E T₀` at a regular time.** -/
lemma hasDerivAt_GA (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ (k : Fin 3) (l : Fin (r + 1)), Reg (vK Ar Br k l) t) :
    HasDerivAt (GA (r := r) Lf Rf f β m κ Ar Br)
      (∫ X, DXg (r := r) Lf Rf f β m κ (√t) (1 / (2 * √t)) (phiA Lf Rf Ar Br t) (psiA Lf Rf Ar Br t) X
        ∂Xlaw n p) t := by
  have hev : ∀ kl : Fin 3 × Fin (r + 1), ∃ B, ∀ᶠ s in 𝓝 t,
      Reg (vK Ar Br kl.1 kl.2) s ∧ |sqd (vK Ar Br kl.1 kl.2) (wK Ar Br kl.1 kl.2) s| ≤ B := fun kl =>
    reg_eventually (hasDerivAt_vK hc kl.1 kl.2) (continuous_wK hc kl.1 kl.2) (hreg kl.1 kl.2)
  choose B hB using hev
  have hsq : ∀ kl : Fin 3 × Fin (r + 1), ∀ᶠ s in 𝓝 t,
      √(vK Ar Br kl.1 kl.2 s) < √(vK Ar Br kl.1 kl.2 t) + 1 := fun kl =>
    (Real.continuous_sqrt.comp (continuous_vK hc kl.1 kl.2)).continuousAt.eventually
      (gt_mem_nhds (by simp only [Function.comp_apply]; linarith))
  have hall : ∀ᶠ s in 𝓝 t, (∀ kl : Fin 3 × Fin (r + 1), Reg (vK Ar Br kl.1 kl.2) s ∧
      |sqd (vK Ar Br kl.1 kl.2) (wK Ar Br kl.1 kl.2) s| ≤ B kl) ∧
      (∀ kl : Fin 3 × Fin (r + 1), √(vK Ar Br kl.1 kl.2 s) < √(vK Ar Br kl.1 kl.2 t) + 1) ∧ t / 2 < s :=
    (eventually_all.2 hB).and ((eventually_all.2 hsq).and (lt_mem_nhds (by linarith)))
  obtain ⟨U, hUp, hUo, htU⟩ := eventually_nhds_iff.1 hall
  set CF : ℝ := ∑ x, ∑ l : Fin (r + 1), ∑ e : DNoise n p, |cfG (r := r) Lf Rf l e x|
  have hCF : 0 ≤ CF := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  set Bs : ℝ := ∑ kl : Fin 3 × Fin (r + 1), |B kl|
  set Bq : ℝ := ∑ kl : Fin 3 × Fin (r + 1), (√(vK Ar Br kl.1 kl.2 t) + 1)
  set T : ℝ := 1 / (2 * √(t / 2))
  set K : ℝ := CF * Bq
  set K' : ℝ := CF * Bs
  have hKs : ∀ s ∈ U, Kof (phiA (r := r) Lf Rf Ar Br s) ≤ K := fun s hs => by
    refine Kof_phiS_le Lf Rf (fun k l hl => ?_)
    have h1 := (hUp s hs).2.1 ((k, ⟨l, Nat.lt_succ_of_le hl⟩) : Fin 3 × Fin (r + 1))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine h1.le.trans ?_
    exact single_le_sum (f := fun kl : Fin 3 × Fin (r + 1) => √(vK Ar Br kl.1 kl.2 t) + 1)
      (fun _ _ => by positivity) (mem_univ ((k, ⟨l, Nat.lt_succ_of_le hl⟩) : Fin 3 × Fin (r + 1)))
  have hK's : ∀ s ∈ U, Kof (psiA (r := r) Lf Rf Ar Br s) ≤ K' := fun s hs => by
    refine Kof_phiS_le Lf Rf (fun k l hl => ?_)
    have h1 := ((hUp s hs).1 ((k, ⟨l, Nat.lt_succ_of_le hl⟩) : Fin 3 × Fin (r + 1))).2
    refine h1.trans ((le_abs_self _).trans ?_)
    exact single_le_sum (f := fun kl : Fin 3 × Fin (r + 1) => |B kl|)
      (fun _ _ => abs_nonneg _) (mem_univ ((k, ⟨l, Nat.lt_succ_of_le hl⟩) : Fin 3 × Fin (r + 1)))
  have hTs : ∀ s ∈ U, |1 / (2 * √s)| ≤ T := fun s hs => by
    have hs2 := (hUp s hs).2.2
    have hq : 0 < √(t / 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_of_pos (by have := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < s); positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.sqrt_le_sqrt hs2.le])
  have hσ : ∀ s ∈ U, HasDerivAt (fun s => √s) (1 / (2 * √s)) s := fun s hs =>
    Real.hasDerivAt_sqrt (by linarith [(hUp s hs).2.2])
  have hφ : ∀ s ∈ U, ∀ l e x, HasDerivAt (fun θ => phiA (r := r) Lf Rf Ar Br θ l e x)
      (psiA (r := r) Lf Rf Ar Br s l e x) s := fun s hs l e x =>
    (hasDerivAt_sqrt_reg (hasDerivAt_vK hc (kindG e) l) ((hUp s hs).1 (kindG e, l)).1).const_mul
      (cfG Lf Rf l e x)
  set c0 : ℝ := K' * (tiltS (n := n) (p := p) (r := r) κ K r + ∫ ξ, pn ξ ∂pathGauss n p r)
  have hbd : Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => T * ∑ y, |uX Lf Rf X y| + c0) (Xlaw n p) :=
    ((integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).const_mul T).add (integrable_const _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Xlaw n p) (x₀ := t)
    (F := fun θ X => FXg (r := r) Lf Rf f β m κ (√θ) (phiA Lf Rf Ar Br θ) X)
    (F' := fun θ X => DXg (r := r) Lf Rf f β m κ (√θ) (1 / (2 * √θ)) (phiA Lf Rf Ar Br θ) (psiA Lf Rf Ar Br θ) X)
    (bound := fun X => T * ∑ y, |uX Lf Rf X y| + c0) (hUo.mem_nhds htU)
    (Eventually.of_forall fun θ => (continuous_FXg hβ hm hκ _ _).aestronglyMeasurable)
    (integrable_FXg hβ hm hκ _ _) (measurable_DXg hβ hm hκ _ _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun X θ hθ => by
      rw [Real.norm_eq_abs]; exact abs_DXg_le_of hβ hm hκ (hKs θ hθ) (hK's θ hθ) (hTs θ hθ) X) hbd
    (Eventually.of_forall fun X θ hθ => hasDerivAt_FXg_curve hβ hm hκ hUo hσ hφ hKs hTs hK's X hθ)).2

/-- The bracket of `prop:hierad` at time `t`. -/
def brA (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (Ar Br : ℝ → ℕ → ℝ) (t : ℝ) (j : ℕ) (x y : IL × Fin M) : ℝ :=
  (frob (Lf x.1) (Lf y.1) / n - Ar t j) * (frob (Rf x.2) (Rf y.2) / p - Br t j)

/-- **The kernel identity at a regular time**: `Σ_{l ≤ j} ψφ + στ/p (L·L)(R·R) = (n/2) brA_j`. -/
lemma kernel_adaptive (hn : 0 < n) (hp : 0 < p)
    (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ (k : Fin 3) (l : Fin (r + 1)), Reg (vK Ar Br k l) t) {j : ℕ} (hj : j ≤ r) (y z : IL × Fin M) :
    Kfam (univ : Finset (Fin (r + 1) × DNoise n p)) (fun q => (q.1 : ℕ))
      (fun q => psiA (r := r) Lf Rf Ar Br t q.1 q.2) (fun q => phiA (r := r) Lf Rf Ar Br t q.1 q.2) j y z +
      √t * (1 / (2 * √t)) / p * (frob (Lf y.1) (Lf z.1) * frob (Rf y.2) (Rf z.2)) =
      (n : ℝ) / 2 * brA Lf Rf Ar Br t j y z := by
  unfold psiA phiA
  rw [Kfam_phiS]
  have hTS : ∀ (k : Fin 3) (l : Fin (r + 1)),
      sqd (vK Ar Br k l) (wK Ar Br k l) t * √(vK Ar Br k l t) = wK Ar Br k l t / 2 := fun k l => by
    rw [mul_comm]; exact sqrt_mul_sqd (hasDerivAt_vK hc k l) (hreg k l)
  simp only [hTS]
  have hsplit : ∀ l : Fin (r + 1), (if (l : ℕ) ≤ j then (n : ℝ) / p * frob (Rf y.2) (Rf z.2) * (wK Ar Br 0 l t / 2) +
      frob (Lf y.1) (Lf z.1) * (wK Ar Br 1 l t / 2) + (n : ℝ) * (wK Ar Br 2 l t / 2) else 0) =
      (n : ℝ) / p * frob (Rf y.2) (Rf z.2) / 2 * (if (l : ℕ) ≤ j then wK Ar Br 0 l t else 0) +
      frob (Lf y.1) (Lf z.1) / 2 * (if (l : ℕ) ≤ j then wK Ar Br 1 l t else 0) +
      (n : ℝ) / 2 * (if (l : ℕ) ≤ j then wK Ar Br 2 l t else 0) := fun l => by
    split_ifs <;> ring
  rw [sum_congr rfl fun l _ => hsplit l, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  obtain ⟨h0, h1, h2⟩ := sum_wK (Ar := Ar) (Br := Br) hj t
  rw [h0, h1, h2]
  have hst : √t * (1 / (2 * √t)) = 1 / 2 := by
    have := Real.sqrt_pos.2 ht; field_simp
  rw [hst]
  unfold brA
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp' : (p : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The derivative of `E T₀` is `(λn/2)` times the cascade average of the bracket.** -/
lemma integral_DXg_adaptive {qL : ℝ} (hS : HierSetting Lf Rf qL) (hR : AdRates r Ar Br)
    (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (hβ : β ≠ 0)
    (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {lam : ℝ} (hlam : lam ≠ 0) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ (k : Fin 3) (l : Fin (r + 1)), Reg (vK Ar Br k l) t) :
    ∫ X, DXg (r := r) Lf Rf f β (lam / β) κ (√t) (1 / (2 * √t)) (phiA Lf Rf Ar Br t) (psiA Lf Rf Ar Br t) X
      ∂Xlaw n p = lam * n / 2 * hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t) := by
  have hP : ∀ x y : IL × Fin M, x.2 = y.2 → brA Lf Rf Ar Br t r x y = 0 := fun x y hxy => by
    have hp' : (p : ℝ) ≠ 0 := by have := hS.hp; positivity
    simp only [brA, ← hxy, frob_self_shell (hS.hR x.2), hR.Br1, div_self hp', sub_self, mul_zero]
  rw [integral_DXg hS.hp hβ hκ hlam (√t) (1 / (2 * √t)) _ _ ((n : ℝ) / 2) (brA Lf Rf Ar Br t) hP
    (fun j hj y z => kernel_adaptive hS.hn hS.hp hc ht hreg hj y z)]
  unfold hierPair
  simp only [Ufield_eqS]
  ring_nf
  rfl

/-- `|E cascPair(brA)| ≤ D` uniformly in `t`. -/
lemma abs_hierPair_brA_le (hR : AdRates r Ar Br) (hβ : β ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {lam : ℝ}
    (hlam : lam ≠ 0) : ∃ D, ∀ t, |hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t)| ≤ D := by
  obtain ⟨C, hC⟩ := hR.bdd
  have hm : lam / β ≠ 0 := div_ne_zero hlam hβ
  set D0 : ℝ := ∑ j ∈ range (r + 1), |zetaC r κ lam (j + 1) - zetaC r κ lam j| *
    ∑ y : IL × Fin M, ∑ z : IL × Fin M, (|frob (Lf y.1) (Lf z.1) / n| + C) * (|frob (Rf y.2) (Rf z.2) / p| + C)
  refine ⟨D0, fun t => ?_⟩
  unfold hierPair
  have hpt : ∀ X, ‖cascPair (r := r) κ lam
      (fun ξ => Fnest β (lam / β) (Ufield Lf Rf f t (adProf Ar Br t).1 (adProf Ar Br t).2.1 (adProf Ar Br t).2.2 X ξ))
      (fun ξ => wt β (lam / β) (Ufield Lf Rf f t (adProf Ar Br t).1 (adProf Ar Br t).2.1 (adProf Ar Br t).2.2 X ξ))
      (brA Lf Rf Ar Br t)‖ ≤ D0 := fun X => by
    simp only [Ufield_eqS, Real.norm_eq_abs]
    refine (abs_cascPair_le hβ hm hκ _ _ _).trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ => sum_le_sum fun z _ => ?_) (abs_nonneg _))
    rw [brA, abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (hC t j).1))
      ((abs_sub _ _).trans (add_le_add le_rfl (hC t j).2)) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hC t j).1))
  have := norm_integral_le_of_norm_le_const (μ := Xlaw n p) (Eventually.of_forall hpt)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

omit [DecidableEq IL] [Nonempty IL] [NeZero M] in
lemma continuous_Kof_curve {φc : ℝ → Fin (r + 1) → DNoise n p → IL × Fin M → ℝ}
    (hφ : ∀ l e x, Continuous fun t => φc t l e x) : Continuous fun t => Kof (φc t) := by
  unfold Kof
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun e _ =>
    (hφ l e x).abs

omit [DecidableEq IL] [Nonempty IL] [NeZero M] in
lemma continuous_phiA (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) (l : Fin (r + 1))
    (e : DNoise n p) (x : IL × Fin M) : Continuous fun t => phiA (r := r) Lf Rf Ar Br t l e x :=
  continuous_const.mul (Real.continuous_sqrt.comp (continuous_vK hc _ _))

/-- **Continuity of `E T₀` in `t`.** -/
lemma continuousOn_GA (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (hc : ∀ l, Continuous (fun s => Ar s l) ∧ Continuous (fun s => Br s l)) :
    ContinuousOn (GA (r := r) Lf Rf f β m κ Ar Br) (Set.Icc 0 1) := by
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_Kof_curve (continuous_phiA (Lf := Lf) (Rf := Rf) hc)).continuousOn
  intro t0 ht0
  set EU : ℝ := ∫ X, ∑ y, |uX Lf Rf X y| ∂Xlaw n p
  set Cc : ℝ := tiltS (n := n) (p := p) (r := r) κ Kb r + ∫ ξ, pn ξ ∂pathGauss n p r
  set Δ : ℝ → Fin (r + 1) → DNoise n p → IL × Fin M → ℝ := fun t l e x =>
    phiA Lf Rf Ar Br t l e x - phiA Lf Rf Ar Br t0 l e x
  set h : ℝ → ℝ := fun t => |√t - √t0| * EU + Kof (Δ t) * Cc
  have hKt : ∀ t ∈ Set.Icc (0 : ℝ) 1, Kof (phiA (r := r) Lf Rf Ar Br t) ≤ Kb := fun t ht =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hKb t ht)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |GA (r := r) Lf Rf f β m κ Ar Br t - GA Lf Rf f β m κ Ar Br t0| ≤ h t :=
    fun t ht => by
      unfold GA
      rw [← integral_sub (integrable_FXg hβ hm hκ _ _) (integrable_FXg hβ hm hκ _ _), ← Real.norm_eq_abs]
      have hI : Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => |√t - √t0| * ∑ y, |uX Lf Rf X y| +
          Kof (Δ t) * Cc) (Xlaw n p) :=
        ((integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).const_mul _).add (integrable_const _)
      refine (norm_integral_le_of_norm_le hI (Eventually.of_forall fun X => ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs]
        exact abs_FXg_param_le hβ hm hκ (hKt t0 ht0) (hKt t ht) (√t0) (√t) X
      · rw [integral_add ((integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)).const_mul _) (integrable_const _),
          integral_const_mul, integral_const]
        simp [h, EU]
  have hhc : Continuous h := by
    refine (((Real.continuous_sqrt.sub continuous_const).abs).mul continuous_const).add
      ((continuous_Kof_curve fun l e x => ?_).mul continuous_const)
    exact (continuous_phiA hc l e x).sub continuous_const
  have hh0 : h t0 = 0 := by
    simp only [h, Δ, sub_self, abs_zero, zero_mul, zero_add]
    simp [Kof]
  have hlim : Tendsto h (𝓝[Set.Icc 0 1] t0) (𝓝 0) := by
    rw [← hh0]; exact hhc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht => ?_) hlim)
  rw [Real.norm_eq_abs]; exact hbound t ht

/-! ### The endpoints -/

omit [Nonempty IL] [NeZero M] in
lemma phiA_zero : phiA (r := r) Lf Rf Ar Br 0 = phiT Lf Rf (adProf Ar Br 0).1 (adProf Ar Br 0).2.1 0 := by
  funext l e x
  rcases e with q | q | u
  · simp [phiA, phiS, cfG, kindG, vK, incr, phiT, gam0, gam1]; ring
  · simp [phiA, phiS, cfG, kindG, vK, incr, phiT, gam0, gam1]; ring
  · simp [phiA, phiS, cfG, kindG, vK, incr, phiT, gam0, gam1, adProf, prevV]

lemma GA_zero : GA (r := r) Lf Rf f β m κ Ar Br 0 = GT (r := r) Lf Rf f (adProf Ar Br 0).1 (adProf Ar Br 0).2.1 β m κ 0 := by
  have hb : ∀ X : Matrix (Fin n) (Fin p) ℝ, baseG Lf Rf f (√0) X = baseT Lf Rf f 0 X := fun X => by
    funext x; simp [baseG, baseT]
  unfold GA GT FX FXg leafG leafT
  simp only [hb, phiA_zero]

omit [Nonempty IL] [NeZero M] in
lemma Lin_phiA_one (ξ : HPath n p r) (x : IL × Fin M) :
    Lin (phiA (r := r) Lf Rf Ar Br 1) ξ x = zPath (adProf Ar Br 1).2.2 ξ := by
  simp only [Lin, zPath]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_DNoise]
  simp [phiA, phiS, cfG, kindG, vK, incr, adProf, prevV, Real.sqrt_mul (Nat.cast_nonneg n)]

lemma GA_one (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) :
    GA (r := r) Lf Rf f β m κ Ar Br 1 =
      ∫ X, Fnest β m (fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2) ∂Xlaw n p -
        (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * ((adProf Ar Br 1).2.2 j -
          prevV (adProf Ar Br 1).2.2 j))) ^ 2 := by
  set C := (adProf Ar Br 1).2.2
  have hleaf : ∀ X, leafG (r := r) Lf Rf f β m (√1) (phiA Lf Rf Ar Br 1) X = fun ξ =>
      Fnest β m (fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2) + zPath C ξ := fun X => by
    funext ξ
    simp only [leafG]
    rw [← Fnest_add_const hβ hm]
    congr 1
    funext x
    simp only [Pi.add_apply, baseG, Real.sqrt_one, one_mul, Lin_phiA_one, C]
  have hFX : ∀ X, FXg (r := r) Lf Rf f β m κ (√1) (phiA Lf Rf Ar Br 1) X =
      Fnest β m (fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2) -
        (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * (C j - prevV C j))) ^ 2 := fun X => by
    unfold FXg
    rw [hleaf X]
    simp_rw [Trec_const_add_zPath hκ _ r le_rfl, Nat.sub_self]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun l _ => by
      split_ifs
      · exact (integrable_coord_path l _).const_mul _
      · exact integrable_const _)]
    rw [integral_finsetSum _ fun l _ => by
      split_ifs
      · exact (integrable_coord_path l _).const_mul _
      · exact integrable_const _]
    have h0 : ∀ l : Fin (r + 1), ∫ ξ : HPath n p r, (if (l : ℕ) ≤ 0 then
        √((n : ℝ) * (C l - prevV C l)) * ξ l (Sum.inr (Sum.inr ())) else 0) ∂pathGauss n p r = 0 := fun l => by
      split_ifs
      · rw [integral_const_mul, integral_coord_pathGauss, mul_zero]
      · simp
    simp only [h0, sum_const_zero, add_zero, integral_const]
    simp
  unfold GA
  simp only [hFX]
  rw [integral_sub _ (integrable_const _)]
  · simp
  · have := integrable_FXg (Lf := Lf) (Rf := Rf) (f := f) hβ hm hκ (√1) (phiA (r := r) Lf Rf Ar Br 1)
    refine (this.add (integrable_const ((1 / 2) * ∑ j ∈ Ioc 0 r, κ j *
      (√((n : ℝ) * (C j - prevV C j))) ^ 2))).congr (Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply, hFX]; ring

/-- The field `u_X + f` is continuous in `X`, and its min–max value is integrable. -/
lemma Vmm_uX (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) :
    Continuous (fun (X : Matrix (Fin n) (Fin p) ℝ) (x : IL × Fin M) => uX Lf Rf X x + f (Lf x.1) x.2) ∧
      Integrable (fun X : Matrix (Fin n) (Fin p) ℝ => Vmm fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2)
        (Xlaw n p) := by
  set H : Matrix (Fin n) (Fin p) ℝ → IL × Fin M → ℝ := fun X x => uX Lf Rf X x + f (Lf x.1) x.2
  have hHc : Continuous H := continuous_pi fun x => (continuous_uX x).add continuous_const
  have hVc : Continuous fun X => Vmm (H X) :=
    continuous_of_abs_sub_le (g := fun X X0 => ∑ y, |uX Lf Rf (X - X0) y|)
      (fun X0 => continuous_finsetSum _ fun y _ =>
        ((continuous_uX (Lf := Lf) (Rf := Rf) y).comp (continuous_id.sub continuous_const)).abs)
      (fun X0 => by simp only [sub_self, uX_zero (Lf := Lf) (Rf := Rf), abs_zero, sum_const_zero])
      fun X X0 => (abs_Vmm_sub_le _ _).trans (le_of_eq (sum_congr rfl fun y _ => by
        simp only [H, add_sub_add_right_eq_sub, uX_sub]))
  have hVi : Integrable (fun X => Vmm (H X)) (Xlaw n p) := by
    refine integrable_Xlaw_of_le hVc (C := cU Lf Rf) (D := |Vmm (H 0)|) fun X => ?_
    have h1 := abs_Vmm_sub_le (H X) (H 0)
    have h2 : ∑ x, |H X x - H 0 x| = ∑ x, |uX Lf Rf X x| := sum_congr rfl fun y _ => by
      simp only [H, add_sub_add_right_eq_sub, uX_sub, sub_zero]
    have h3 := sum_abs_uX_le (Lf := Lf) (Rf := Rf) X
    have h4 := abs_sub_abs_le_abs_sub (Vmm (H X)) (Vmm (H 0))
    linarith
  exact ⟨hHc, hVi⟩

/-! ### `prop:hierad` -/

/-- The fundamental theorem of calculus for `E T₀` along admissible rates. -/
lemma GA_ftc {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {qL : ℝ} (hS : HierSetting Lf Rf qL)
    (f : Mat n 1 → Fin M → ℝ) {Ar Br : ℝ → ℕ → ℝ} (hR : AdRates r Ar Br) {κ : ℕ → ℝ}
    (hκp : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {β lam : ℝ} (hβ : 0 < β) (hlam0 : 0 < lam) :
    GA (r := r) Lf Rf f β (lam / β) κ Ar Br 1 - GA (r := r) Lf Rf f β (lam / β) κ Ar Br 0 =
      lam * n / 2 * ∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t) := by
  have hc := hR.cont
  set m := lam / β with hm_def
  have hm : 0 < m := div_pos hlam0 hβ
  -- the fundamental theorem of calculus, off the non-regular times
  set S : Set ℝ := ⋃ kl : Fin 3 × Fin (r + 1), {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ Reg (vK Ar Br kl.1 kl.2) t}
  have hSc : S.Countable := Set.countable_iUnion fun kl =>
    (nonreg_subsingleton hR hc kl.1 (Nat.lt_succ_iff.1 kl.2.2)).countable
  set G := GA (r := r) Lf Rf f β m κ Ar Br
  set g : ℝ → ℝ := fun t => lam * n / 2 * hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t)
  have hregt : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ S, ∀ (k : Fin 3) (l : Fin (r + 1)), Reg (vK Ar Br k l) t := by
    intro t ht k l
    by_contra h
    exact ht.2 (Set.mem_iUnion.2 ⟨(k, l), ht.1, h⟩)
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ S, HasDerivAt G (g t) t := fun t ht => by
    have := hasDerivAt_GA (Lf := Lf) (Rf := Rf) (f := f) hβ.ne' hm.ne' hκp hc ht.1.1 (hregt t ht)
    rwa [integral_DXg_adaptive hS hR hc hβ.ne' hκp hlam0.ne' ht.1.1 (hregt t ht)] at this
  obtain ⟨D, hD⟩ := abs_hierPair_brA_le (Lf := Lf) (Rf := Rf) (f := f) hR hβ.ne' hκp hlam0.ne'
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → deriv G t = g t := by
    have hnull : volume (S ∪ {1}) = 0 := (hSc.union (Set.countable_singleton 1)).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht hti
    rw [Set.uIoc_of_le zero_le_one] at hti
    have h1 : t ≠ 1 := fun h => ht (Or.inr h)
    exact (hder t ⟨⟨hti.1, lt_of_le_of_ne hti.2 h1⟩, fun h => ht (Or.inl h)⟩).deriv
  have hint : IntervalIntegrable (deriv G) volume 0 1 := by
    refine (intervalIntegrable_const (c := |lam * n / 2| * D)).mono_fun'
      (measurable_deriv G).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [hae] with t ht hti
    rw [ht hti, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD t) (abs_nonneg _)
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le G (deriv G) zero_le_one hSc
    (continuousOn_GA hβ.ne' hm.ne' hκp hc) (fun t ht => (hder t ht).differentiableAt.hasDerivAt) hint
  have hgint : ∫ t in (0 : ℝ)..1, deriv G t = lam * n / 2 * ∫ t in (0 : ℝ)..1,
      hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t) := by
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
  rw [← hgint, hftc]

/-- **`prop:hierad`** (adaptive identity). With `Ā_j = a_j(0)`, `B̄_j = b_j(0)`, `C̄_j = c_j(1)`:
`E V₁ = E T₀[Ā,B̄] + (n/2) Σ_{l=1}^r κ_l(C̄_l − C̄_{l−1})
  + (λn/2) ∫₀¹ E⟨(Γ_L − A_{α¹∧α²}(t))(Γ_R − B_{α¹∧α²}(t))⟩_t dt + rem`, `|rem| ≤ 2(log|I_L|/β + log|I_R|/λ)`.
If `A` does not depend on `t`, the first two terms are `𝒫^sh_r(A, B̄, κ)`. The rates are continuous (`AdRates`). -/
theorem prop_hierad {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {qL : ℝ} (hS : HierSetting Lf Rf qL)
    (f : Mat n 1 → Fin M → ℝ) {Ar Br : ℝ → ℕ → ℝ} (hR : AdRates r Ar Br) {κ : ℕ → ℝ} (hr : 1 ≤ r)
    (hκ : 0 < κ 1 ∧ ∀ l, 1 ≤ l → l < r → κ l < κ (l + 1)) {β lam : ℝ} (hβ : 0 < β) (hlam : κ r < lam) :
    let Abar := (adProf Ar Br 0).1
    let Bbar := (adProf Ar Br 0).2.1
    let Cbar := (adProf Ar Br 1).2.2
    (∃ rem, |rem| ≤ 2 * (log (Fintype.card IL) / β + log M / lam) ∧
      EV1h Lf Rf f = PshT0 r (Set.range Lf) Rf f Abar Bbar κ +
        (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (Cbar l - Cbar (l - 1)) +
        lam * n / 2 * (∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t
          fun j x y => (frob (Lf x.1) (Lf y.1) / n - Ar t j) * (frob (Rf x.2) (Rf y.2) / p - Br t j)) + rem) ∧
    ((∀ s l, Ar s l = Ar 0 l) →
      PshT0 r (Set.range Lf) Rf f Abar Bbar κ + (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (Cbar l - Cbar (l - 1)) =
        Psh r (Set.range Lf) Rf f (fun l => Ar 0 l) Bbar κ) := by
  intro Abar Bbar Cbar
  have hc := hR.cont
  have hn := hS.hn
  have hp := hS.hp
  have hκp : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l := by
    intro l hl1 hlr
    induction l with
    | zero => omega
    | succ l ih =>
      rcases eq_or_lt_of_le hl1 with hl0 | hlt
      · rw [← hl0]; exact hκ.1
      · exact lt_trans (ih (by omega) (by omega)) (hκ.2 l (by omega) (by omega))
  have hlam0 : 0 < lam := lt_trans (hκp r hr le_rfl) hlam
  set m := lam / β with hm_def
  have hm : 0 < m := div_pos hlam0 hβ
  have hbm : β * m = lam := by simp only [m]; field_simp
  refine ⟨?_, fun hconst => ?_⟩
  swap
  · -- constant tilt
    have hA : Abar = fun l => Ar 0 l := funext fun l => by
      simp only [Abar, adProf]
      rw [intervalIntegral.integral_congr (g := fun _ => Ar 0 l) fun s _ => hconst s l]
      simp
    have hC : ∀ l, Cbar l = Ar 0 l * Bbar l := fun l => by
      simp only [Cbar, Bbar, adProf]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by simp only [hconst s l]
    rw [Psh, hA]
    simp only [hC]
  set G := GA (r := r) Lf Rf f β m κ Ar Br
  have hgint : G 1 - G 0 = lam * n / 2 * ∫ t in (0 : ℝ)..1,
      hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t) := GA_ftc hS f hR hκp hβ hlam0
  -- the endpoints
  have h0 := abs_GT_zero_sub (Lf := Lf) (Rf := Rf) (f := f) (A := Abar) (B := Bbar) hβ hlam0 hκp
  have hG0 : G 0 = GT (r := r) Lf Rf f Abar Bbar β m κ 0 := GA_zero
  have hG1 := GA_one (Lf := Lf) (Rf := Rf) (f := f) (Ar := Ar) (Br := Br) hβ.ne' hm.ne' hκp
  -- the `X` endpoint
  set H : Matrix (Fin n) (Fin p) ℝ → IL × Fin M → ℝ := fun X x => uX Lf Rf X x + f (Lf x.1) x.2
  obtain ⟨hHc, hVi⟩ : Continuous H ∧ Integrable (fun X => Vmm (H X)) (Xlaw n p) := Vmm_uX Lf Rf f
  have hE := expect_Fnest_bounds (IL := IL) (IR := Fin M) (μ := Xlaw n p) hβ hm hHc.aestronglyMeasurable hVi
  rw [hbm, Fintype.card_fin] at hE
  have hEV : EV1h Lf Rf f = ∫ X, Vmm (H X) ∂Xlaw n p := rfl
  -- the quadratic term
  have hK : (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * (Cbar j - prevV Cbar j))) ^ 2 =
      (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (Cbar l - Cbar (l - 1)) := by
    have hI : Ioc 0 r = Icc 1 r := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    rw [hI, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    have hnn : 0 ≤ Cbar j - prevV Cbar j := by
      have h2 := (vK_eq (Ar := Ar) (Br := Br) hc j 1).2.2
      have : vK Ar Br 2 j 1 = Cbar j - prevV Cbar j := rfl
      rw [← this, h2]
      exact intervalIntegral.integral_nonneg zero_le_one fun s _ => rateI_nonneg hR 2 (mem_Icc.1 hj).2 s
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hnn)]
    simp only [prevV, show j ≠ 0 by omega, ite_false]
    ring
  have hL : 0 ≤ log (Fintype.card IL) / β := div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hβ.le
  have hM : 0 ≤ log M / lam := div_nonneg (log_nonneg (Nat.one_le_cast.2 (NeZero.pos M))) hlam0.le
  refine ⟨EV1h Lf Rf f - PshT0 r (Set.range Lf) Rf f Abar Bbar κ -
    (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (Cbar l - Cbar (l - 1)) - lam * n / 2 * (∫ t in (0 : ℝ)..1,
      hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t)), ?_, by unfold brA; ring⟩
  rw [← hK, ← hgint, hEV]
  have hG1' : G 1 = ∫ X, Fnest β m (H X) ∂Xlaw n p -
      (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * (Cbar j - prevV Cbar j))) ^ 2 := hG1
  rw [hG1', hG0]
  have h0' := abs_le.1 h0
  rw [abs_le]
  constructor <;> nlinarith [hE.1, hE.2, h0'.1, h0'.2]

/-- `E T₀(θ = 0) ≤ 𝒫^sh_r T₀ term + log|I_L|/β`: only the inner entropy enters. -/
lemma GT_zero_le (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (A B : ℕ → ℝ) :
    GT (r := r) Lf Rf f A B β (lam / β) κ 0 ≤ PshT0 r (Set.range Lf) Rf f A B κ + log (Fintype.card IL) / β := by
  set m := lam / β
  have hm : 0 < m := div_pos hlam hβ
  set b := baseT Lf Rf f 0 (0 : Matrix (Fin n) (Fin p) ℝ)
  set φ := phiT (r := r) Lf Rf A B 0
  have hK := Kof_nonneg φ
  have hl1 := Fnest_Lin_lip (β := β) (m := m) hβ.ne' hm.ne' b φ
  have hl2 := Vmm_Lin_lip b φ
  have hpt : ∀ ξ, Fnest β m (b + Lin φ ξ) ≤ Vmm (b + Lin φ ξ) + log (Fintype.card IL) / β :=
    fun ξ => (Fnest_bounds (IL := IL) (IR := Fin M) hβ hm (b + Lin φ ξ)).2
  rw [GT_zero hβ.ne' hm.ne' hκ, PshT0]
  rw [show leafV0 (Set.range Lf) Rf f A B = fun ξ : HPath n p r => Vmm (b + Lin φ ξ) from funext leafV0_eq]
  have h1 := integral_mono ((Trec_lip hK hκ hl1 r le_rfl).integrable hK)
    (((Trec_lip hK hκ hl2 r le_rfl).integrable hK).add (integrable_const (μ := pathGauss n p r)
      (log (Fintype.card IL) / β))) (Trec_le_add hK hκ hl1 hl2 hpt r le_rfl)
  rw [integral_add' ((Trec_lip hK hκ hl2 r le_rfl).integrable hK) (integrable_const _)] at h1
  simpa using h1

/-- **The upper half of `prop:hierad` at positive temperature**: the nested free energy of the original problem is at
most the cascade functional plus the integral term, up to the inner entropy `log|I_L|/β` alone. The outer entropy
`log|I_R|/λ` does not enter. -/
theorem hierad_upper {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {qL : ℝ} (hS : HierSetting Lf Rf qL)
    (f : Mat n 1 → Fin M → ℝ) {Ar Br : ℝ → ℕ → ℝ} (hR : AdRates r Ar Br) {κ : ℕ → ℝ}
    (hκp : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {β lam : ℝ} (hβ : 0 < β) (hlam0 : 0 < lam) (hconst : ∀ s l, Ar s l = Ar 0 l) :
    ∫ X, Fnest β (lam / β) (fun x : IL × Fin M => uX Lf Rf X x + f (Lf x.1) x.2) ∂Xlaw n p ≤
      Psh r (Set.range Lf) Rf f (fun l => Ar 0 l) (adProf Ar Br 0).2.1 κ + log (Fintype.card IL) / β +
        lam * n / 2 * ∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t (brA Lf Rf Ar Br t) := by
  have hc := hR.cont
  have hm : 0 < lam / β := div_pos hlam0 hβ
  have h1 := GA_ftc hS f hR hκp hβ hlam0
  have h0 := GT_zero_le (Lf := Lf) (Rf := Rf) (f := f) hβ hlam0 hκp (adProf Ar Br 0).1 (adProf Ar Br 0).2.1
  rw [← GA_zero (Ar := Ar) (Br := Br)] at h0
  have h2 := GA_one (Lf := Lf) (Rf := Rf) (f := f) (Ar := Ar) (Br := Br) hβ.ne' hm.ne' hκp
  have hA : (adProf Ar Br 0).1 = fun l => Ar 0 l := funext fun l => by
    simp only [adProf]
    rw [intervalIntegral.integral_congr (g := fun _ => Ar 0 l) fun s _ => hconst s l]
    simp
  have hC : ∀ l, (adProf Ar Br 1).2.2 l = Ar 0 l * (adProf Ar Br 0).2.1 l := fun l => by
    simp only [adProf]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by simp only [hconst s l]
  have hK : (1 / 2) * ∑ j ∈ Ioc 0 r, κ j * (√((n : ℝ) * ((adProf Ar Br 1).2.2 j - prevV (adProf Ar Br 1).2.2 j))) ^ 2 =
      (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * ((adProf Ar Br 1).2.2 l - (adProf Ar Br 1).2.2 (l - 1)) := by
    have hI : Ioc 0 r = Icc 1 r := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    rw [hI, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    have hnn : 0 ≤ (adProf Ar Br 1).2.2 j - prevV (adProf Ar Br 1).2.2 j := by
      have h2 := (vK_eq (Ar := Ar) (Br := Br) hc j 1).2.2
      have : vK Ar Br 2 j 1 = (adProf Ar Br 1).2.2 j - prevV (adProf Ar Br 1).2.2 j := rfl
      rw [← this, h2]
      exact intervalIntegral.integral_nonneg zero_le_one fun s _ => rateI_nonneg hR 2 (mem_Icc.1 hj).2 s
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hnn)]
    simp only [prevV, show j ≠ 0 by omega, ite_false]
    ring
  rw [hK] at h2
  simp only [hC] at h2
  rw [Psh]
  rw [hA] at h0
  linarith

end FrozenCGMT.Limit
