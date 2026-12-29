/-
Paper III, `cor:hierad`, Step 2: two-replica cascade averages are averages.

**Status: proved** (no `sorry`).

`cascTerm` at depth `j` is linear in the test function (`cascTerm_add`, `cascTerm_smul`), equals `1` at the constant
`1` (`cascTerm_one`), and is bounded by `sup|F|` (`cascTerm_le`). It is measurable in any parameter of the field
(`measurable_cascTerm`). For `r = 1` the pair average `hierPair` splits into the parts `ν¹ ≠ ν²` (weight `κ/λ`) and
`ν¹ = ν²` (weight `1 − κ/λ`) (`hierPair_split`).
-/
import GaussianComparison.Limit.HierAd
import GaussianComparison.Limit.HierInner

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

variable {n p r : ℕ}
variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]

lemma sum_wt_eq_one (β m : ℝ) (H : IL × IR → ℝ) : ∑ x, wt β m H x = 1 := by
  rw [Fintype.sum_prod_type_right]
  simp only [wt, ← mul_sum, om_sum, mul_one, pw_sum]

lemma Wavg_one {K : ℝ} (hK : 0 ≤ K) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {leaf : HPath n p r → ℝ}
    (hlf : LipP K leaf) : ∀ m ≤ r, ∀ ξ, Wavg κ leaf (fun _ => (1 : ℝ)) m ξ = 1 := by
  intro m
  induction m with
  | zero => intro _ ξ; rfl
  | succ m ih =>
    intro hm ξ
    have hi := Wavg_integrable hK hκ hlf (g := fun _ => (1 : ℝ)) measurable_const (a := 1) (fun _ => by simp)
      (m := m) (by omega) ξ
    rw [Wavg_succ]
    simp_rw [ih (by omega), mul_one] at hi ⊢
    exact div_self (integral_exp_pos hi).ne'

lemma Wavg_nonneg (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) {g : HPath n p r → ℝ} (hg : ∀ ξ, 0 ≤ g ξ) :
    ∀ m ξ, 0 ≤ Wavg κ leaf g m ξ := by
  intro m
  induction m with
  | zero => exact hg
  | succ m ih =>
    intro ξ
    rw [Wavg_succ]
    exact div_nonneg (integral_nonneg fun ζ => mul_nonneg (exp_pos _).le (ih _)) (integral_nonneg fun ζ => (exp_pos _).le)

section Avg

variable {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) {κ : ℕ → ℝ}

lemma sum_Wavg_wt (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ} (hj : j ≤ r) (ξ : HPath n p r) :
    ∑ z, Wavg κ (fun η => Fnest β m (base + Lin φ η)) (fun η => wt β m (base + Lin φ η) z) j ξ = 1 := by
  have h := Wavg_lin (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) univ (fun _ => (1 : ℝ))
    (measurable_wt_Lin (β := β) (m := m) base φ) (a := fun _ => 1) (fun z η => abs_wt_le (β := β) (m := m) _ z) j hj ξ
  simp only [one_mul, sum_wt_eq_one] at h
  rw [← h, Wavg_one (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) j hj]

lemma integral_PiF_eq_one (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) :
    ∫ ξ, PiF β m base φ κ ξ ∂pathGauss n p r = 1 := by
  have h := integral_Pi_eq (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) (ExpB.const (n := n) (p := p) (r := r) 1)
  simp only [mul_one, Wavg_one (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) r le_rfl] at h
  change ∫ ξ, PiF β m base φ κ ξ ∂pathGauss n p r = _ at h
  rw [h]; simp

lemma abs_V2_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ} (hj : j ≤ r)
    {F : IL × IR → IL × IR → ℝ} {C : ℝ} (hF : ∀ y z, |F y z| ≤ C) (ξ : HPath n p r) : |V2 base φ κ β m j F ξ| ≤ C := by
  have hw : ∀ z, 0 ≤ Wavg κ (fun η => Fnest β m (base + Lin φ η)) (fun η => wt β m (base + Lin φ η) z) (r - j) ξ :=
    fun z => Wavg_nonneg _ _ (fun η => wt_nonneg _ _ _ _) _ _
  unfold V2
  calc _ ≤ ∑ y, ∑ z, wt β m (base + Lin φ ξ) y *
        Wavg κ (fun η => Fnest β m (base + Lin φ η)) (fun η => wt β m (base + Lin φ η) z) (r - j) ξ * C := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (wt_nonneg _ _ _ _) (hw z))]
        exact mul_le_mul_of_nonneg_left (hF y z) (mul_nonneg (wt_nonneg _ _ _ _) (hw z))
    _ = C := by
        simp_rw [← sum_mul, ← mul_sum, sum_Wavg_wt base φ hβ hm hκ (Nat.sub_le r j) ξ, mul_one, sum_wt_eq_one, one_mul]

lemma integrable_PiF_V2 (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ} (hj : j ≤ r)
    (F : IL × IR → IL × IR → ℝ) : Integrable (fun ξ => PiF β m base φ κ ξ * V2 base φ κ β m j F ξ) (pathGauss n p r) := by
  have hV := V2_bdd base φ hβ hm hκ hj F
  exact ((ExpB.PiF hβ hm base φ hκ).mul (ExpB.of_bounded hV.1 hV.2)).integrable

lemma cascTerm_le (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ} (hj : j ≤ r)
    {F : IL × IR → IL × IR → ℝ} {C : ℝ} (hF : ∀ y z, |F y z| ≤ C) :
    |cascTerm κ (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) j F| ≤ C := by
  rw [← integral_Pi_V2 base φ hβ hm hκ hj F, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := fun ξ => PiF β m base φ κ ξ * V2 base φ κ β m j F ξ)
    ((ExpB.PiF hβ hm base φ hκ).integrable.mul_const C) (Eventually.of_forall fun ξ => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (PiF_pos (β := β) (m := m) base φ κ ξ)]
    exact mul_le_mul_of_nonneg_left (abs_V2_le base φ hβ hm hκ hj hF ξ) (PiF_pos (β := β) (m := m) base φ κ ξ).le
  · rw [integral_mul_const, integral_PiF_eq_one base φ hβ hm hκ, one_mul]

lemma cascTerm_one (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ} (hj : j ≤ r) :
    cascTerm κ (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) j (fun _ _ => 1) = 1 := by
  rw [← integral_Pi_V2 base φ hβ hm hκ hj]
  refine (integral_congr_ae (Eventually.of_forall fun ξ => ?_)).trans (integral_PiF_eq_one base φ hβ hm hκ)
  simp only [V2, mul_one, ← mul_sum, sum_Wavg_wt base φ hβ hm hκ (Nat.sub_le r j) ξ, sum_wt_eq_one]

lemma cascTerm_smul (c : ℝ) (leaf : HPath n p r → ℝ) (μ : HPath n p r → IL × IR → ℝ) (j : ℕ)
    (F : IL × IR → IL × IR → ℝ) : cascTerm κ leaf μ j (fun y z => c * F y z) = c * cascTerm κ leaf μ j F := by
  unfold cascTerm
  simp_rw [← integral_const_mul, mul_sum]
  refine integral_congr_ae (Eventually.of_forall fun ξ => integral_congr_ae (Eventually.of_forall fun ξ' => ?_))
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma cascTerm_add (hβ : β ≠ 0) (hm : m ≠ 0) (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ} (hj : j ≤ r)
    (F G : IL × IR → IL × IR → ℝ) :
    cascTerm κ (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) j (fun y z => F y z + G y z) =
      cascTerm κ (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) j F +
        cascTerm κ (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) j G := by
  simp only [← integral_Pi_V2 base φ hβ hm hκ hj]
  rw [← integral_add (integrable_PiF_V2 base φ hβ hm hκ hj F) (integrable_PiF_V2 base φ hβ hm hκ hj G)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [V2, mul_add, sum_add_distrib]

end Avg

/-! ### Measurability in a parameter -/

lemma measurable_wt' {Ω : Type*} [MeasurableSpace Ω] (β m : ℝ) {H : Ω → IL × IR → ℝ} (h : ∀ x, Measurable fun ω => H ω x)
    (x : IL × IR) : Measurable fun ω => wt β m (H ω) x :=
  (measurable_wt x).comp (measurable_pi_iff.2 h)

lemma measurable_double {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Ω × HPath n p r → ℝ} (hW : ∀ l, Measurable (W l))
    {w : IL × IR → Ω × HPath n p r → ℝ} (hw : ∀ x, Measurable (w x)) {F : Ω → IL × IR → IL × IR → ℝ}
    (hF : ∀ x y, Measurable fun ω => F ω x y) (j : ℕ) :
    Measurable fun ω => ∫ ξ, ∫ ξ', (∏ l ∈ Icc 1 r, W l (ω, ξ)) * (∏ l ∈ Ioc j r, W l (ω, splice ξ ξ' j)) *
      ∑ x, ∑ y, w x (ω, ξ) * w y (ω, splice ξ ξ' j) * F ω x y ∂pathGauss n p r ∂pathGauss n p r := by
  have hs : Measurable fun q : (Ω × HPath n p r) × HPath n p r => (q.1.1, splice q.1.2 q.2 j) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_splice j).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hI : Measurable fun q : (Ω × HPath n p r) × HPath n p r =>
      (∏ l ∈ Icc 1 r, W l q.1) * (∏ l ∈ Ioc j r, W l (q.1.1, splice q.1.2 q.2 j)) *
        ∑ x, ∑ y, w x q.1 * w y (q.1.1, splice q.1.2 q.2 j) * F q.1.1 x y := by
    refine ((Finset.measurable_prod _ fun l _ => (hW l).comp measurable_fst).mul
      (Finset.measurable_prod _ fun l _ => (hW l).comp hs)).mul
      (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_)
    exact (((hw x).comp measurable_fst).mul ((hw y).comp hs)).mul ((hF x y).comp (measurable_fst.comp measurable_fst))
  have h1 := hI.stronglyMeasurable.integral_prod_right' (ν := pathGauss n p r)
  exact (h1.integral_prod_right' (ν := pathGauss n p r)).measurable

lemma measurable_cascTerm {Ω : Type*} [MeasurableSpace Ω] (β m : ℝ) (κ : ℕ → ℝ) {U : Ω → HPath n p r → IL × IR → ℝ}
    (hU : ∀ x, Measurable fun q : Ω × HPath n p r => U q.1 q.2 x) {F : Ω → IL × IR → IL × IR → ℝ}
    (hF : ∀ x y, Measurable fun ω => F ω x y) (j : ℕ) :
    Measurable fun ω => cascTerm κ (fun ξ => Fnest β m (U ω ξ)) (fun ξ => wt β m (U ω ξ)) j (F ω) := by
  have hL : Measurable (Function.uncurry fun (ω : Ω) (ξ : HPath n p r) => Fnest β m (U ω ξ)) :=
    HierCode.measurable_Fnest (H := fun q : Ω × HPath n p r => U q.1 q.2) β m hU
  have hT := HierCode.measurable_Trec κ hL
  have hW : ∀ l, Measurable fun q : Ω × HPath n p r => Wl κ (fun ξ => Fnest β m (U q.1 ξ)) l q.2 := fun l => by
    have h1 : Measurable fun q : Ω × HPath n p r => Trec κ (fun ξ => Fnest β m (U q.1 ξ)) (r - l) q.2 := hT (r - l)
    have h2 : Measurable fun q : Ω × HPath n p r => Trec κ (fun ξ => Fnest β m (U q.1 ξ)) (r - l + 1) q.2 := hT (r - l + 1)
    exact ((h1.const_mul _).exp).div ((h2.const_mul _).exp)
  have hw : ∀ x, Measurable fun q : Ω × HPath n p r => wt β m (U q.1 q.2) x :=
    measurable_wt' (H := fun q : Ω × HPath n p r => U q.1 q.2) β m hU
  have h := measurable_double (W := fun l q => Wl κ (fun ξ => Fnest β m (U q.1 ξ)) l q.2) hW
    (w := fun x q => wt β m (U q.1 q.2) x) hw hF j
  exact h

lemma measurable_interval {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) (a b : ℝ) :
    Measurable fun ω => ∫ s in a..b, g ω s := by
  unfold intervalIntegral
  exact ((hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))).measurable).sub
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))).measurable

end GaussianComparison.Limit
