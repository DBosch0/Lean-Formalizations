/-
# The cascade algebra behind `thm:hierid`

Generic identities for the cascade weights `Π = ∏ W_l` of a leaf `Fnest β m (base + Lin φ ξ)`:
the integration-by-parts terms (`casc_ibp`, `hasDerivAt_PiF_base`) combine into two-replica cascade averages
`cascTerm`, weighted by the increments of `κ` (`pointwise_total`, `integral_Pi_V2`, `telescope_zeta`).
-/
import GaussianComparison.Limit.HierRec

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

variable {n p r : ℕ}
variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]

section Alg

variable {β m : ℝ} (base : IL × IR → ℝ) (φ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) (κ : ℕ → ℝ)

/-- The two-replica average at depth `j` seen from the first replica:
`V_j F(ξ) = Σ_{y,z} w_y(ξ) ⟨w_z⟩_{r−j}(ξ) F(y,z)`. -/
def V2 (β m : ℝ) (j : ℕ) (F : IL × IR → IL × IR → ℝ) (ξ : HPath n p r) : ℝ :=
  ∑ y, ∑ z, wt β m (base + Lin φ ξ) y *
    Wavg κ (fun η => Fnest β m (base + Lin φ η)) (fun η => wt β m (base + Lin φ η) z) (r - j) ξ * F y z

/-- The generalised logarithmic derivative of `Π` along a direction `d` entering at level `lv`. -/
def dlogG (β m : ℝ) (lv : ℕ) (d : IL × IR → ℝ) (η : HPath n p r) : ℝ :=
  ∑ k ∈ Icc 1 r, -κ k *
    ((if lv ≤ k then Wavg κ (fun η => Fnest β m (base + Lin φ η)) (Dir β m base φ d) (r - k) η else 0) -
      (if lv ≤ k - 1 then Wavg κ (fun η => Fnest β m (base + Lin φ η)) (Dir β m base φ d) (r - (k - 1)) η
        else 0))

omit [DecidableEq IL] [DecidableEq IR] in
lemma dlogPi_eq_dlogG (l : Fin (r + 1)) (e : DNoise n p) :
    dlogPi β m base φ κ l e = dlogG base φ κ β m l (φ l e) := rfl

omit [DecidableEq IL] [DecidableEq IR] in
lemma dlogB_eq_dlogG (d : IL × IR → ℝ) : dlogB β m base φ κ d = dlogG base φ κ β m 0 d := by
  funext η
  simp [dlogB, dlogG]

lemma abs_wt_le (H : IL × IR → ℝ) (x : IL × IR) : |wt β m H x| ≤ 1 := by
  rw [abs_of_nonneg (wt_nonneg _ _ _ _)]; exact wt_le_one _ _

/-- The tilted average of a direction is linear in the direction. -/
lemma Wavg_Dir (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (d : IL × IR → ℝ)
    {j : ℕ} (hj : j ≤ r) (η : HPath n p r) :
    Wavg κ (fun η => Fnest β m (base + Lin φ η)) (Dir β m base φ d) j η =
      ∑ z, d z * Wavg κ (fun η => Fnest β m (base + Lin φ η)) (fun η => wt β m (base + Lin φ η) z) j η := by
  have hD : Dir β m base φ d = fun η => ∑ z ∈ univ, d z * wt β m (base + Lin φ η) z := by
    funext η; simp only [Dir]; exact sum_congr rfl fun z _ => mul_comm _ _
  rw [hD]
  exact Wavg_lin (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ) univ d
    (g := fun z η => wt β m (base + Lin φ η) z) (fun z => measurable_wt_Lin base φ z)
    (a := fun _ => 1) (fun z η => abs_wt_le _ z) j hj η

/-- The kernel of a family of directions, cut at depth `j`. -/
def Kfam {ι Y : Type*} (s : Finset ι) (lv : ι → ℕ) (c d : ι → Y → ℝ) (j : ℕ) (y z : Y) : ℝ :=
  ∑ i ∈ s, if lv i ≤ j then c i y * d i z else 0

lemma alg_dw {ι Y : Type*} [Fintype Y] (s : Finset ι) (c d : ι → Y → ℝ) (D : Y → Y → ℝ) (y : Y) :
    ∑ i ∈ s, c i y * ∑ z, D y z * d i z = ∑ z, D y z * ∑ i ∈ s, c i y * d i z := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun i _ => by ring

lemma alg_inner {ι Y : Type*} [Fintype Y] (s : Finset ι) (lv : ι → ℕ) (c d : ι → Y → ℝ) (w : Y → ℝ)
    (W : Y → ℝ) (j : ℕ) (y : Y) :
    ∑ i ∈ s, c i y * w y * (if lv i ≤ j then ∑ z, d i z * W z else 0) =
      ∑ z, w y * W z * Kfam s lv c d j y z := by
  simp only [Kfam, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  · simp

lemma alg_P2 {ι Y : Type*} [Fintype Y] (s : Finset ι) (lv : ι → ℕ) (c d : ι → Y → ℝ) (w : Y → ℝ)
    (W : ℕ → Y → ℝ) (κ : ℕ → ℝ) :
    ∑ y, ∑ i ∈ s, c i y * (w y * ∑ k ∈ Icc 1 r, -κ k *
        ((if lv i ≤ k then ∑ z, d i z * W k z else 0) - (if lv i ≤ k - 1 then ∑ z, d i z * W (k - 1) z else 0))) =
      ∑ k ∈ Icc 1 r, -κ k * (∑ y, ∑ z, w y * W k z * Kfam s lv c d k y z -
        ∑ y, ∑ z, w y * W (k - 1) z * Kfam s lv c d (k - 1) y z) := by
  have h1 : ∀ y, ∀ i ∈ s, c i y * (w y * ∑ k ∈ Icc 1 r, -κ k *
        ((if lv i ≤ k then ∑ z, d i z * W k z else 0) - (if lv i ≤ k - 1 then ∑ z, d i z * W (k - 1) z else 0))) =
      ∑ k ∈ Icc 1 r, -κ k * (c i y * w y * (if lv i ≤ k then ∑ z, d i z * W k z else 0) -
        c i y * w y * (if lv i ≤ k - 1 then ∑ z, d i z * W (k - 1) z else 0)) := fun y i _ => by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun y _ => sum_congr rfl (h1 y)]
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [← mul_sum, sum_sub_distrib]
  rw [sum_congr rfl fun y _ => alg_inner s lv c d w (W k) k y,
    sum_congr rfl fun y _ => alg_inner s lv c d w (W (k - 1)) (k - 1) y]

lemma dlogG_eq (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (lv : ℕ)
    (d : IL × IR → ℝ) (η : HPath n p r) :
    dlogG base φ κ β m lv d η = ∑ k ∈ Icc 1 r, -κ k *
      ((if lv ≤ k then ∑ z, d z * Wavg κ (fun η => Fnest β m (base + Lin φ η))
          (fun η => wt β m (base + Lin φ η) z) (r - k) η else 0) -
        (if lv ≤ k - 1 then ∑ z, d z * Wavg κ (fun η => Fnest β m (base + Lin φ η))
          (fun η => wt β m (base + Lin φ η) z) (r - (k - 1)) η else 0)) := by
  unfold dlogG
  refine sum_congr rfl fun k hk => ?_
  rw [Wavg_Dir base φ hβ hm hκ d (by omega) η, Wavg_Dir base φ hβ hm hκ d (by omega) η]

/-- **Collecting the integration-by-parts terms** of a family of directions `d i` with coefficients `c i`,
entering at levels `lv i ≤ r`, into the kernels `K_j = Kfam j`. -/
theorem pointwise_family (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    {ι : Type*} (s : Finset ι) (lv : ι → ℕ) (hlv : ∀ i ∈ s, lv i ≤ r) (c d : ι → IL × IR → ℝ)
    (η : HPath n p r) :
    ∑ y, ∑ i ∈ s, c i y * (∑ z, dw β m (base + Lin φ η) y z * d i z +
        wt β m (base + Lin φ η) y * dlogG base φ κ β m (lv i) (d i) η) =
      ∑ y, ∑ z, dw β m (base + Lin φ η) y z * Kfam s lv c d r y z +
        ∑ k ∈ Icc 1 r, -κ k * (V2 base φ κ β m k (Kfam s lv c d k) η -
          V2 base φ κ β m (k - 1) (Kfam s lv c d (k - 1)) η) := by
  have hK : ∀ y z, Kfam s lv c d r y z = ∑ i ∈ s, c i y * d i z := fun y z =>
    sum_congr rfl fun i hi => by simp [hlv i hi]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    rw [alg_dw]
    exact sum_congr rfl fun z _ => by rw [hK]
  · simp only [dlogG_eq base φ hβ hm hκ]
    exact alg_P2 s lv c d (fun y => wt β m (base + Lin φ η) y)
      (fun j z => Wavg κ (fun η => Fnest β m (base + Lin φ η)) (fun η => wt β m (base + Lin φ η) z) (r - j) η) κ

/-- **Summation by parts** into the cascade weights `ζ_{j+1} − ζ_j`. -/
lemma telescope_zeta (κ : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (a : ℕ → ℝ) :
    lam * a r + ∑ k ∈ Icc 1 r, -κ k * (a k - a (k - 1)) =
      lam * ∑ j ∈ range (r + 1), (zetaC r κ lam (j + 1) - zetaC r κ lam j) * a j := by
  have hI : Icc 1 r = Ico 1 (r + 1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
  rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
  simp only [← mul_assoc, mul_sub, sub_mul, sum_sub_distrib]
  rw [sum_range_succ (fun j => lam * zetaC r κ lam (j + 1) * a j), sum_range_succ']
  have h1 : ∀ j ∈ range r, lam * zetaC r κ lam (j + 1) * a j = κ (j + 1) * a j := fun j hj => by
    simp only [mem_range] at hj
    simp only [zetaC, if_neg (Nat.succ_ne_zero j), if_pos (show j + 1 ≤ r by omega)]
    field_simp
  have h2 : ∀ j ∈ range r, lam * zetaC r κ lam (j + 1) * a (j + 1) = κ (j + 1) * a (j + 1) := fun j hj => by
    simp only [mem_range] at hj
    simp only [zetaC, if_neg (Nat.succ_ne_zero j), if_pos (show j + 1 ≤ r by omega)]
    field_simp
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp only [zetaC, if_neg (Nat.succ_ne_zero r), if_neg (show ¬ r + 1 ≤ r by omega), if_true, mul_one,
    mul_zero, zero_mul, add_zero]
  have h3 : ∀ j ∈ range r, -κ (1 + j) * a (1 + j) = -(κ (j + 1) * a (j + 1)) :=
    fun j _ => by rw [add_comm 1 j]; ring
  have h4 : ∀ j ∈ range r, -κ (1 + j) * a (1 + j - 1) = -(κ (j + 1) * a j) :=
    fun j _ => by rw [add_comm 1 j, Nat.add_sub_cancel]; ring
  rw [sum_congr rfl h3, sum_congr rfl h4, sum_neg_distrib, sum_neg_distrib]
  ring

lemma V2_bdd (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ} (hj : j ≤ r)
    (F : IL × IR → IL × IR → ℝ) :
    Measurable (V2 base φ κ β m j F) ∧ ∀ η, |V2 base φ κ β m j F η| ≤ ∑ y, ∑ z, |F y z| := by
  have hW := fun z => Wavg_bdd (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ)
    (measurable_wt_Lin (β := β) (m := m) base φ z)
    (a := 1) (fun η => abs_wt_le (β := β) (m := m) _ z) (r - j) (by omega)
  constructor
  · exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun z _ =>
      ((measurable_wt_Lin base φ y).mul (hW z).1).mul measurable_const
  · intro η
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun z _ => ?_))
    rw [abs_mul, abs_mul]
    have h1 := abs_wt_le (β := β) (m := m) (base + Lin φ η) y
    have h2 := (hW z).2 η
    calc |wt β m (base + Lin φ η) y| * |Wavg κ (fun η => Fnest β m (base + Lin φ η))
          (fun η => wt β m (base + Lin φ η) z) (r - j) η| * |F y z| ≤ 1 * 1 * |F y z| := by gcongr
      _ = |F y z| := by ring

/-- **The bridge to `cascTerm`**: `E[Π V_j F] = cascTerm_j F`. -/
theorem integral_Pi_V2 (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {j : ℕ}
    (hj : j ≤ r) (F : IL × IR → IL × IR → ℝ) :
    ∫ ξ, PiF β m base φ κ ξ * V2 base φ κ β m j F ξ ∂pathGauss n p r =
      cascTerm κ (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) j F := by
  set leaf : HPath n p r → ℝ := fun η => Fnest β m (base + Lin φ η)
  have hlf := Fnest_Lin_lip hβ hm base φ
  have hwz : ∀ z, ExpB fun η : HPath n p r => wt β m (base + Lin φ η) z := fun z =>
    ExpB.of_bounded (measurable_wt_Lin base φ z) (fun η => abs_wt_le _ z)
  have hG : ∀ z (ξ : HPath n p r), Integrable (fun ξ' => (∏ l ∈ Ioc j r, Wl κ leaf l (splice ξ ξ' j)) *
      wt β m (base + Lin φ (splice ξ ξ' j)) z) (pathGauss n p r) := fun z ξ =>
    (((ExpB.prod _ fun l hl => ExpB.Wl (Kof_nonneg φ) hκ hlf (by simp at hl; omega)
      (by simp at hl; omega)).mul (hwz z)).splice ξ j).integrable
  unfold cascTerm
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hb : ∀ z, Wavg κ leaf (fun η => wt β m (base + Lin φ η) z) (r - j) ξ =
      ∫ ξ', (∏ l ∈ Ioc j r, Wl κ leaf l (splice ξ ξ' j)) * wt β m (base + Lin φ (splice ξ ξ' j)) z
        ∂pathGauss n p r := fun z => by
    have := Wavg_bridge (Kof_nonneg φ) hκ hlf (hwz z) (r - j) (by omega) ξ
    rwa [show r - (r - j) = j by omega] at this
  simp only [V2, PiF]
  simp only [leaf] at hb
  simp only [hb]
  symm
  have hfun : (fun ξ' => ((∏ l ∈ Icc 1 r, Wl κ leaf l ξ) * ∏ l ∈ Ioc j r, Wl κ leaf l (splice ξ ξ' j)) *
      ∑ x, ∑ y, wt β m (base + Lin φ ξ) x * wt β m (base + Lin φ (splice ξ ξ' j)) y * F x y) =
      fun ξ' => ∑ x, ∑ y, ((∏ l ∈ Icc 1 r, Wl κ leaf l ξ) * wt β m (base + Lin φ ξ) x * F x y) *
        ((∏ l ∈ Ioc j r, Wl κ leaf l (splice ξ ξ' j)) * wt β m (base + Lin φ (splice ξ ξ' j)) y) := by
    funext ξ'
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [hfun, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hG y ξ).const_mul _]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hG y ξ).const_mul _, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  simp only [leaf]
  ring

lemma V2_const_mul (j : ℕ) (C : ℝ) (F : IL × IR → IL × IR → ℝ) (ξ : HPath n p r) :
    V2 base φ κ β m j (fun y z => C * F y z) ξ = C * V2 base φ κ β m j F ξ := by
  simp only [V2, mul_sum]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

lemma V2_r (F : IL × IR → IL × IR → ℝ) (ξ : HPath n p r) :
    V2 base φ κ β m r F ξ = avgPair β m (base + Lin φ ξ) F := by
  simp only [V2, avgPair, Nat.sub_self]
  rfl

/-- **The collected integrand integrates to the cascade pair average.** If the kernels are `C P_j` and `P_r`
vanishes on pairs with the same outer index, then
`E[Π(Σ dw K_r + Σ_k −κ_k(V_k K_k − V_{k−1}K_{k−1}))] = C λ Σ_j (ζ_{j+1} − ζ_j) cascTerm_j P_j`. -/
theorem integral_total (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) {lam : ℝ}
    (hlam : lam ≠ 0) (hbm : β * m = lam) (C : ℝ) (P : ℕ → IL × IR → IL × IR → ℝ)
    (hP : ∀ x y, x.2 = y.2 → P r x y = 0) :
    ∫ ξ, PiF β m base φ κ ξ * (∑ y, ∑ z, dw β m (base + Lin φ ξ) y z * (C * P r y z) +
        ∑ k ∈ Icc 1 r, -κ k * (V2 base φ κ β m k (fun y z => C * P k y z) ξ -
          V2 base φ κ β m (k - 1) (fun y z => C * P (k - 1) y z) ξ)) ∂pathGauss n p r =
      C * lam * cascPair κ lam (fun ξ => Fnest β m (base + Lin φ ξ)) (fun ξ => wt β m (base + Lin φ ξ)) P := by
  have hpt : ∀ ξ, ∑ y, ∑ z, dw β m (base + Lin φ ξ) y z * (C * P r y z) +
        ∑ k ∈ Icc 1 r, -κ k * (V2 base φ κ β m k (fun y z => C * P k y z) ξ -
          V2 base φ κ β m (k - 1) (fun y z => C * P (k - 1) y z) ξ) =
      C * lam * ∑ j ∈ range (r + 1), (zetaC r κ lam (j + 1) - zetaC r κ lam j) * V2 base φ κ β m j (P j) ξ := by
    intro ξ
    have hc := collect_shell β m (base + Lin φ ξ) C 0 (P r) hP
    have hdw : ∑ y, ∑ z, dw β m (base + Lin φ ξ) y z * (C * P r y z) =
        lam * (C * V2 base φ κ β m r (P r) ξ) := by
      rw [V2_r, ← hbm]
      have : ∑ y, ∑ z, dw β m (base + Lin φ ξ) y z * (C * P r y z) =
          2 * ((1 / 2) * ∑ x, ∑ y, (C * P r x y - 0) * dw β m (base + Lin φ ξ) x y) := by
        rw [← mul_assoc]; norm_num
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      rw [this, hc]; ring
    rw [hdw]
    simp only [V2_const_mul]
    have := telescope_zeta (r := r) κ hlam (fun j => V2 base φ κ β m j (P j) ξ)
    beta_reduce at this
    rw [mul_assoc C lam, ← this, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by ring
  simp only [hpt]
  have hI : ∀ j ∈ range (r + 1), Integrable (fun ξ => PiF β m base φ κ ξ * V2 base φ κ β m j (P j) ξ)
      (pathGauss n p r) := fun j hj => by
    have hj' : j ≤ r := by simp at hj; omega
    obtain ⟨hm', hb'⟩ := V2_bdd base φ hβ hm hκ hj' (P j)
    exact ((ExpB.PiF hβ hm base φ hκ).mul (ExpB.of_bounded hm' hb')).integrable
  have hfun : (fun ξ => PiF β m base φ κ ξ * (C * lam * ∑ j ∈ range (r + 1),
      (zetaC r κ lam (j + 1) - zetaC r κ lam j) * V2 base φ κ β m j (P j) ξ)) =
      fun ξ => ∑ j ∈ range (r + 1), (C * lam * (zetaC r κ lam (j + 1) - zetaC r κ lam j)) *
        (PiF β m base φ κ ξ * V2 base φ κ β m j (P j) ξ) := by
    funext ξ; rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [hfun, integral_finsetSum _ fun j hj => (hI j hj).const_mul _]
  unfold cascPair
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_Pi_V2 base φ hβ hm hκ (by simp at hj; omega)]
  ring

lemma dlogG_bdd (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (lv : ℕ)
    (d : IL × IR → ℝ) :
    Measurable (dlogG base φ κ β m lv d) ∧
      ∀ η, |dlogG base φ κ β m lv d η| ≤ ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |d y|) := by
  have hW := fun j (hj : j ≤ r) => Wavg_bdd (Kof_nonneg φ) hκ (Fnest_Lin_lip hβ hm base φ)
    (measurable_Dir (β := β) (m := m) base φ d) (fun η => abs_sum_wt_mul_le (β := β) (m := m)
      (base + Lin φ η) d) j hj
  constructor
  · unfold dlogG
    exact Finset.measurable_sum _ fun k hk => measurable_const.mul (Measurable.sub
      (measurable_ite_zero fun h => (hW _ (by simp at hk; omega)).1)
      (measurable_ite_zero fun h => (hW _ (by simp at hk; omega)).1))
  · intro η
    unfold dlogG
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h0 : 0 ≤ ∑ y, |d y| := sum_nonneg fun _ _ => abs_nonneg _
    have hA : |(if lv ≤ k then Wavg κ (fun η => Fnest β m (base + Lin φ η)) (Dir β m base φ d) (r - k) η
        else 0)| ≤ ∑ y, |d y| := by
      split_ifs
      · exact (hW _ (by omega)).2 η
      · simpa using h0
    have hB : |(if lv ≤ k - 1 then
        Wavg κ (fun η => Fnest β m (base + Lin φ η)) (Dir β m base φ d) (r - (k - 1)) η else 0)| ≤
        ∑ y, |d y| := by
      split_ifs
      · exact (hW _ (by omega)).2 η
      · simpa using h0
    exact (abs_sub _ _).trans (by linarith)

/-- The integration-by-parts term `Σ_z ∂w_x/∂H_z d_z + w_x dlog Π` is bounded and measurable. -/
lemma ibpTerm_bdd (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (lv : ℕ)
    (d : IL × IR → ℝ) (x : IL × IR) :
    Measurable (fun η => ∑ z, dw β m (base + Lin φ η) x z * d z +
        wt β m (base + Lin φ η) x * dlogG base φ κ β m lv d η) ∧
      ∀ η, |∑ z, dw β m (base + Lin φ η) x z * d z + wt β m (base + Lin φ η) x * dlogG base φ κ β m lv d η| ≤
        (2 * |m * β| + 2 * |β|) * ∑ z, |d z| + ∑ k ∈ Icc 1 r, |κ k| * (2 * ∑ y, |d y|) := by
  obtain ⟨hgm, hgb⟩ := dlogG_bdd base φ hβ hm hκ lv d
  constructor
  · exact (Finset.measurable_sum _ fun z _ => (measurable_dw_Lin base φ x z).mul measurable_const).add
      ((measurable_wt_Lin base φ x).mul hgm)
  · intro η
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_dw_le _ x z) (abs_nonneg _)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_wt_le _ x))).trans (hgb η)

lemma integrable_Pi_ibpTerm (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (lv : ℕ) (d : IL × IR → ℝ) (x : IL × IR) :
    ExpB (fun η => PiF β m base φ κ η * (∑ z, dw β m (base + Lin φ η) x z * d z +
        wt β m (base + Lin φ η) x * dlogG base φ κ β m lv d η)) :=
  (ExpB.PiF hβ hm base φ hκ).mul (ExpB.of_bounded (ibpTerm_bdd base φ hβ hm hκ lv d x).1
    (ibpTerm_bdd base φ hβ hm hκ lv d x).2)

lemma integral_sum3 {Y L E : Type*} [Fintype Y] [Fintype L] [Fintype E] (F : Y → L → E → HPath n p r → ℝ)
    (hF : ∀ y l e, Integrable (F y l e) (pathGauss n p r)) :
    ∫ ξ, ∑ y, ∑ l, ∑ e, F y l e ξ ∂pathGauss n p r = ∑ y, ∑ l, ∑ e, ∫ ξ, F y l e ξ ∂pathGauss n p r := by
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hF y l e]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun e _ => hF y l e]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun e _ => hF y l e]

/-- **The path integration by parts, summed**: for any coefficients `ψ`,
`E[Π Σ_y w_y (Lin ψ ξ)_y] = E[Π Σ_y Σ_{(l,e)} ψ_{l,e}(y)(Σ_z ∂_z w_y φ_{l,e}(z) + w_y dlog_{l,e} Π)]`. -/
theorem path_ibp_sum (hβ : β ≠ 0) (hm : m ≠ 0) {κ : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l)
    (ψ : Fin (r + 1) → DNoise n p → IL × IR → ℝ) :
    ∫ ξ, PiF β m base φ κ ξ * ∑ y, wt β m (base + Lin φ ξ) y * Lin ψ ξ y ∂pathGauss n p r =
      ∫ ξ, PiF β m base φ κ ξ * ∑ y, ∑ q : Fin (r + 1) × DNoise n p, ψ q.1 q.2 y *
        (∑ z, dw β m (base + Lin φ ξ) y z * φ q.1 q.2 z +
          wt β m (base + Lin φ ξ) y * dlogG base φ κ β m q.1 (φ q.1 q.2) ξ) ∂pathGauss n p r := by
  have hPi := ExpB.PiF hβ hm base φ hκ
  have hwt : ∀ y, ExpB fun ξ : HPath n p r => wt β m (base + Lin φ ξ) y := fun y =>
    ExpB.of_bounded (measurable_wt_Lin base φ y) (fun ξ => abs_wt_le _ y)
  have h1 : ∀ ξ, PiF β m base φ κ ξ * ∑ y, wt β m (base + Lin φ ξ) y * Lin ψ ξ y =
      ∑ y, ∑ l, ∑ e, ψ l e y * (ξ l e * (PiF β m base φ κ ξ * wt β m (base + Lin φ ξ) y)) := fun ξ => by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [Lin, mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun e _ => by ring
  have h2 : ∀ ξ, PiF β m base φ κ ξ * ∑ y, ∑ q : Fin (r + 1) × DNoise n p, ψ q.1 q.2 y *
        (∑ z, dw β m (base + Lin φ ξ) y z * φ q.1 q.2 z +
          wt β m (base + Lin φ ξ) y * dlogG base φ κ β m q.1 (φ q.1 q.2) ξ) =
      ∑ y, ∑ l, ∑ e, ψ l e y * (PiF β m base φ κ ξ * (∑ z, dw β m (base + Lin φ ξ) y z * φ l e z +
          wt β m (base + Lin φ ξ) y * dlogG base φ κ β m l (φ l e) ξ)) := fun ξ => by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun l _ => by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  simp only [h1, h2]
  rw [integral_sum3 _ fun y l e => (((hPi.mul (hwt y)).mul_coord l e).integrable).const_mul _,
    integral_sum3 _ fun (y : IL × IR) (l : Fin (r + 1)) (e : DNoise n p) =>
      (((integrable_Pi_ibpTerm base φ hβ hm hκ l (φ l e) y).integrable).const_mul (ψ l e y))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun l _ => sum_congr rfl fun e _ => ?_
  rw [integral_const_mul, integral_const_mul, casc_ibp hβ hm base φ hκ l e y]
  rfl

end Alg

end GaussianComparison.Limit
