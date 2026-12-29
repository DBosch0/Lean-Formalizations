import GaussianComparison.Limit.HierCodeFin

/-!
# The coupled code: deterministic part of `prop:hiercoupled`

The limit of `𝒫^sh_1/n` for the coupled code is written as minus a joint supremum `Fc` over the four cosines
`(v, w, d, e)` of a codeword: `(v, w)` of `R_i` with the root and leaf directions of `g`, `(d, e)` of `−b_i` with those
of `h`. The radial variables are already optimised: `Gv` is the closed form for `g`, `Iy` the infimum for `h`.

**Status**: proved, no `sorry`. Main result `PlimC_inf`, the infimum over `(A₀, τ²)` in closed form.
-/

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

/-! ### Definitions -/

/-- `sup_{ζ,b} [k(av + τ(ζv + bw)) − ζ²/2 − (b² − 1)/2 + log b]`. -/
def Gv (a τ k v w : ℝ) : ℝ := k * (a * v) + (k * τ * v) ^ 2 / 2 + hK (k * τ * w)

/-- `|h + b|/√n` when `h = √n(c ĥ + r e_h)` and `−b/|b|` has cosines `(d, e)`. -/
def phB (β d e c r : ℝ) : ℝ := √(c ^ 2 + r ^ 2 + β ^ 2 - 2 * β * (d * c + e * r))

def iyset (κ β B0 d e : ℝ) : Set ℝ := {u | ∃ c r : ℝ, 0 ≤ c ∧ 0 < r ∧ u = κ * phB β d e c r + Rin B0 c (r ^ 2)}

/-- `inf_{c, r} [κ|h + b|/√n + R_in(c, r²)]`. -/
def Iy (κ β B0 d e : ℝ) : ℝ := sInf (iyset κ β B0 d e)

def cset (α γ a τ κ β B0 : ℝ) : Set ℝ :=
  {u | ∃ v w d e : ℝ, 0 ≤ v ∧ 0 ≤ w ∧ v ^ 2 + w ^ 2 < 1 ∧ 0 ≤ d ∧ 0 ≤ e ∧ d ^ 2 + e ^ 2 < 1 ∧ Cf v + α * Cf d ≤ γ ∧
    u = Gv a τ (κ * √α) v w - α * Iy κ β B0 d e - max (C2 v w + α * C2 d e - γ) 0}

/-- The joint supremum. -/
def Fc (α γ a τ κ β B0 : ℝ) : ℝ := sSup (cset α γ a τ κ β B0)

/-- `lim 𝒫^sh_1/n` for the coupled code. -/
def PlimC (α γ β A0 τ2 B0 κ : ℝ) : ℝ := -(Fc α γ √A0 √τ2 κ β B0) / (α * κ) + κ / 2 * (A0 + τ2 - A0 * B0)

/-! ### The function `hK` -/

lemma hK_ge {K x : ℝ} (hx : 0 < x) : K * x - (x ^ 2 - 1) / 2 + log x ≤ hK K := by
  have hX := xK_pos K
  have he := xK_eq K
  set X := xK K with hXd
  have h1 : log x ≤ log X + x / X - 1 := log_le_tangent hx hX
  have h2 : K * x + x / X = x * X := by
    have : K = X - 1 / X := by field_simp; linarith
    rw [this]; field_simp; ring
  rw [hK, ← hXd]
  nlinarith [sq_nonneg (x - X)]

lemma continuous_hK : Continuous hK := by
  have h1 : Continuous xK := by unfold xK; fun_prop
  unfold hK
  exact ((continuous_id.mul h1).sub (((h1.pow 2).sub continuous_const).div_const _)).add
    (h1.log fun K => (xK_pos K).ne')

lemma continuous_Gv (a τ : ℝ) : Continuous fun x : ℝ × ℝ × ℝ => Gv a τ x.1 x.2.1 x.2.2 := by
  have h := continuous_hK
  unfold Gv; fun_prop

/-- The annealed bound: `Gv − C₂ ≤ (ακ²/2)(A₀ + τ² − A₀B₀) + v²/(2(1−B₀)) + ½ log(1−v²)`. -/
lemma Gv_sub_C2 {α κ A0 τ2 B v w : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (hA0 : 0 ≤ A0) (hB : B < 1)
    (hvw : v ^ 2 + w ^ 2 < 1) :
    Gv √A0 √τ2 (κ * √α) v w - C2 v w ≤
      α * κ * (κ / 2 * (A0 + τ2 - A0 * B)) + (v ^ 2 / (2 * (1 - B)) + (1 / 2) * log (1 - v ^ 2)) := by
  have h1B : 0 < 1 - B := by linarith
  have hsα : √α ^ 2 = α := sq_sqrt hα.le
  have hsτ : √τ2 ^ 2 = τ2 := sq_sqrt hτ.le
  have hsA : √A0 ^ 2 = A0 := sq_sqrt hA0
  have hv1 : v ^ 2 < 1 := by nlinarith [sq_nonneg w]
  have hD : 0 < 1 - v ^ 2 := by linarith
  have hsplit := log_C2_split hv1 hvw
  set k := κ * √α * √τ2 with hk
  have hk2 : k ^ 2 = α * κ ^ 2 * τ2 := by rw [hk, mul_pow, mul_pow, hsα, hsτ]; ring
  set X := xK (k * w) with hX
  have hX0 : 0 < X := xK_pos _
  have hq : 0 < 1 - w ^ 2 / (1 - v ^ 2) := by
    rw [sub_pos, div_lt_one hD]; linarith
  have h1 : log X + (1 / 2) * log (1 - w ^ 2 / (1 - v ^ 2)) ≤ (X ^ 2 * (1 - w ^ 2 / (1 - v ^ 2)) - 1) / 2 := by
    have h2 := Real.log_le_sub_one_of_pos (show 0 < X ^ 2 * (1 - w ^ 2 / (1 - v ^ 2)) by positivity)
    rw [Real.log_mul (by positivity) hq.ne', Real.log_pow] at h2
    push_cast at h2; linarith
  have h2 : k * w * X - X ^ 2 * (w ^ 2 / (1 - v ^ 2)) / 2 ≤ k ^ 2 * (1 - v ^ 2) / 2 := by
    have h3 := div_nonneg (sq_nonneg (w * X - k * (1 - v ^ 2))) hD.le
    have h4 : (w * X - k * (1 - v ^ 2)) ^ 2 / (1 - v ^ 2) =
        X ^ 2 * (w ^ 2 / (1 - v ^ 2)) - 2 * (k * w * X) + k ^ 2 * (1 - v ^ 2) := by field_simp; ring
    rw [h4] at h3; linarith
  have h5 : κ * √α * (√A0 * v) ≤ α * κ ^ 2 * A0 * (1 - B) / 2 + v ^ 2 / (2 * (1 - B)) := by
    have h3 := div_nonneg (sq_nonneg (κ * √α * √A0 * (1 - B) - v)) (by linarith : 0 ≤ 2 * (1 - B))
    have h4 : (κ * √α * √A0 * (1 - B) - v) ^ 2 / (2 * (1 - B)) =
        κ ^ 2 * √α ^ 2 * √A0 ^ 2 * (1 - B) / 2 - κ * √α * (√A0 * v) + v ^ 2 / (2 * (1 - B)) := by field_simp; ring
    rw [h4, hsα, hsA] at h3; linarith
  rw [Gv, hK, ← hk, ← hX, C2, hsplit, mul_pow, hk2]
  rw [hk2] at h2
  nlinarith

/-! ### The inner infimum -/

lemma iyset_nonneg {κ β B0 d e u : ℝ} (hκ : 0 < κ) (hB : B0 < 1) (hu : u ∈ iyset κ β B0 d e) : 0 ≤ u := by
  obtain ⟨c, r, _, hr, rfl⟩ := hu
  exact add_nonneg (mul_nonneg hκ.le (sqrt_nonneg _)) (Rin_nonneg hB (by positivity))

lemma iyset_ne (κ β B0 d e : ℝ) : (iyset κ β B0 d e).Nonempty := ⟨_, 0, 1, le_rfl, one_pos, rfl⟩

lemma iyset_bdd {κ β B0 d e : ℝ} (hκ : 0 < κ) (hB : B0 < 1) : BddBelow (iyset κ β B0 d e) :=
  ⟨0, fun _ hu => iyset_nonneg hκ hB hu⟩

lemma Iy_nonneg {κ β B0 d e : ℝ} (hκ : 0 < κ) (hB : B0 < 1) : 0 ≤ Iy κ β B0 d e :=
  le_csInf (iyset_ne _ _ _ _ _) fun _ hu => iyset_nonneg hκ hB hu

lemma Iy_le {κ β B0 d e c r : ℝ} (hκ : 0 < κ) (hB : B0 < 1) (hc : 0 ≤ c) (hr : 0 < r) :
    Iy κ β B0 d e ≤ κ * phB β d e c r + Rin B0 c (r ^ 2) := csInf_le (iyset_bdd hκ hB) ⟨c, r, hc, hr, rfl⟩

/-- For a negative root coordinate the bound also holds. -/
lemma Iy_le_abs {κ β B0 d e c r : ℝ} (hκ : 0 < κ) (hB : B0 < 1) (hr : 0 < r) :
    Iy κ β B0 d e ≤ κ * phB β d e |c| r + Rin B0 c (r ^ 2) := by
  refine (Iy_le hκ hB (abs_nonneg c) hr).trans (add_le_add le_rfl ?_)
  have h1 : (|c| - √B0) ^ 2 ≤ (c - √B0) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (le_abs_self c) (sqrt_nonneg B0)
    nlinarith [sq_abs c]
  have := div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ 2 * (1 - B0))
  unfold Rin; linarith

lemma Iy_le_const {κ β B0 d e : ℝ} (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Iy κ β B0 d e ≤ κ * (1 + β) := by
  have h1B : 0 < 1 - B0 := by linarith
  have h1 := Iy_le (β := β) (d := d) (e := e) hκ hB (sqrt_nonneg B0) (sqrt_pos.2 h1B)
  have h2 : Rin B0 √B0 (√(1 - B0) ^ 2) = 0 := by
    rw [sq_sqrt h1B.le, Rin, div_self h1B.ne']; simp
  have h3 : phB β d e √B0 √(1 - B0) ≤ 1 + β := by
    rw [phB, Real.sqrt_le_left (by linarith), sq_sqrt hB0, sq_sqrt h1B.le]
    have : 0 ≤ β * (d * √B0 + e * √(1 - B0)) := by positivity
    nlinarith
  rw [h2] at h1
  nlinarith

lemma phB_growth {β d e c r : ℝ} (hβ : 0 ≤ β) (hd : d ≤ 2) (he : e ≤ 2) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (c + r) / 4 - 10 * β ≤ phB β d e c r := by
  by_cases h : (c + r) / 4 - 10 * β ≤ 0
  · exact h.trans (sqrt_nonneg _)
  · push Not at h
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : d * c + e * r ≤ 2 * (c + r) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    have h3 : β * (c + r) ≤ (c + r) ^ 2 / 40 := by nlinarith
    have h4 : ((c + r) / 4 - 10 * β) ^ 2 ≤ ((c + r) / 4) ^ 2 := pow_le_pow_left₀ h.le (by linarith) 2
    nlinarith [sq_nonneg (c - r)]

/-- Modulus of continuity of `Iy` in the cosines. -/
lemma Iy_pert {κ β B0 d e d' e' η : ℝ} (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) (hd0 : 0 ≤ d')
    (he0 : 0 ≤ e') (hd2 : d' ≤ 2) (he2 : e' ≤ 2) (hd : d ≤ d' + η) (he : e ≤ e' + η) (hη : 0 < η) (hη1 : 4 * √η ≤ 1) :
    Iy κ β B0 d' e' - √η * (45 * κ * (1 + β)) ≤ Iy κ β B0 d e := by
  refine le_csInf (iyset_ne _ _ _ _ _) ?_
  rintro _ ⟨c, r, hc, hr, rfl⟩
  have hs : 0 < √η := sqrt_pos.2 hη
  have hs2 : √η ^ 2 = η := sq_sqrt hη.le
  have h1 : phB β d' e' c r ≤ phB β d e c r + √η * (β + (c + r)) := by
    have h0 : 0 ≤ phB β d e c r := sqrt_nonneg _
    have h2 : 0 ≤ √η * (β + (c + r)) := by positivity
    have h3 : c ^ 2 + r ^ 2 + β ^ 2 - 2 * β * (d * c + e * r) ≤ phB β d e c r ^ 2 := by
      rw [phB]
      rcases le_total 0 (c ^ 2 + r ^ 2 + β ^ 2 - 2 * β * (d * c + e * r)) with h | h
      · rw [sq_sqrt h]
      · exact h.trans (sq_nonneg _)
    rw [phB, Real.sqrt_le_left (by positivity)]
    have h4 : d * c + e * r ≤ d' * c + e' * r + η * (c + r) := by
      nlinarith [mul_le_mul_of_nonneg_right hd hc, mul_le_mul_of_nonneg_right he hr.le]
    have h5 := mul_le_mul_of_nonneg_left h4 hβ
    have h6 : 2 * β * (η * (c + r)) ≤ (√η * (β + (c + r))) ^ 2 := by
      rw [mul_pow, hs2]; nlinarith [mul_nonneg hη.le (add_nonneg (sq_nonneg β) (sq_nonneg (c + r)))]
    nlinarith [mul_nonneg h0 h2]
  have h2 := Iy_le (β := β) (d := d') (e := e') hκ hB hc hr
  have h3 := Iy_le_const (β := β) (d := d') (e := e') hκ hB0 hB hβ hd0 he0
  have h4 := phB_growth hβ hd2 he2 hc hr.le
  have h5 := Rin_nonneg (c := c) hB (show 0 < r ^ 2 by positivity)
  set I := Iy κ β B0 d' e'
  set φ' := phB β d' e' c r
  set R := Rin B0 c (r ^ 2)
  have k1 : (1 - 4 * √η) * I ≤ (1 - 4 * √η) * (κ * φ' + R) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have k2 : 4 * √η * (κ * ((c + r) / 4 - 10 * β)) ≤ 4 * √η * (κ * φ') := by gcongr
  have k3 := mul_le_mul_of_nonneg_left h1 hκ.le
  have k4 := mul_le_mul_of_nonneg_left h3 hs.le
  have k5 : 0 ≤ √η * R := by positivity
  have k6 : 0 ≤ √η * κ := by positivity
  nlinarith

/-! ### The constraint set -/

lemma Cf_shrink {x t : ℝ} (hx : x ^ 2 < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Cf ((1 - t) * x) ≤ (1 - t) * Cf x := by
  have h1 : 0 < 1 - x ^ 2 := by linarith
  have h := (strictConcaveOn_log_Ioi.concaveOn).2 (show (1 - x ^ 2) ∈ Ioi (0 : ℝ) from h1) (Set.mem_Ioi.2 (one_pos : (0 : ℝ) < 1))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at h
  have h2 : 0 < (1 - t) * (1 - x ^ 2) + t := by nlinarith [sq_nonneg x]
  have h3 := Real.log_le_log h2 (show (1 - t) * (1 - x ^ 2) + t ≤ 1 - ((1 - t) * x) ^ 2 by
    have : 0 ≤ (1 - t) * t * x ^ 2 := by have := sub_nonneg.2 ht1; positivity
    nlinarith)
  unfold Cf; linarith

lemma Gv_bdd (a τ k0 : ℝ) : ∃ C : ℝ, ∀ k ∈ Set.Icc 0 k0, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, Gv a τ k v w ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Set.Icc 0 k0 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))).exists_bound_of_continuousOn (continuous_Gv a τ).continuousOn
  exact ⟨C, fun k hk v hv w hw => (le_abs_self _).trans (hC (k, v, w) ⟨hk, hv, hw⟩)⟩

lemma cset_bdd {α γ a τ κ β B0 : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hB : B0 < 1) : BddAbove (cset α γ a τ κ β B0) := by
  obtain ⟨C, hC⟩ := Gv_bdd a τ (κ * √α)
  refine ⟨C, ?_⟩
  rintro _ ⟨v, w, d, e, hv, hw, hvw, hd, he, hde, hc, rfl⟩
  have h1 := hC (κ * √α) ⟨by positivity, le_rfl⟩ v ⟨hv, by nlinarith⟩ w ⟨hw, by nlinarith⟩
  have h2 := mul_nonneg hα.le (Iy_nonneg (β := β) (d := d) (e := e) hκ hB)
  have h3 := le_max_right (C2 v w + α * C2 d e - γ) 0
  linarith

lemma cset_ne {α γ a τ κ β B0 : ℝ} (hγ : 0 < γ) : (cset α γ a τ κ β B0).Nonempty :=
  ⟨_, 0, 0, 0, 0, le_rfl, le_rfl, by norm_num, le_rfl, le_rfl, by norm_num, by simp [Cf, hγ.le], rfl⟩

lemma C2_path_cont {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) : ContinuousAt (fun t : ℝ => C2 ((1 - t) * x) (y + t)) 0 := by
  have h1 : ContinuousAt (fun t : ℝ => 1 - ((1 - t) * x) ^ 2 - (y + t) ^ 2) 0 := by fun_prop
  have h2 : (1 : ℝ) - ((1 - 0) * x) ^ 2 - (y + 0) ^ 2 ≠ 0 := by
    rw [sub_zero, one_mul, add_zero]; linarith
  unfold C2
  exact (h1.log h2).const_mul (-(1 / 2))

lemma Gv_path_cont {a τ k v w : ℝ} : Continuous fun t : ℝ => Gv a τ k ((1 - t) * v) (w + t) := by
  have h := continuous_hK
  unfold Gv; fun_prop

lemma inner_path_cont {α κ β B0 d e c r : ℝ} :
    Continuous fun t : ℝ => α * (κ * phB β ((1 - t) * d) (e + t) c r + Rin B0 c (r ^ 2)) := by
  unfold phB; fun_prop

/-- A nearly optimal interior point. -/
lemma cset_interior {α γ a τ κ β B0 ε : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (hB : B0 < 1) (hε : 0 < ε) :
    ∃ v w d e c r : ℝ, 0 ≤ v ∧ 0 < w ∧ v ^ 2 + w ^ 2 < 1 ∧ 0 ≤ d ∧ 0 < e ∧ d ^ 2 + e ^ 2 < 1 ∧ Cf v + α * Cf d < γ ∧
      0 ≤ c ∧ 0 < r ∧ Fc α γ a τ κ β B0 - ε < Gv a τ (κ * √α) v w - α * (κ * phB β d e c r + Rin B0 c (r ^ 2)) -
        max (C2 v w + α * C2 d e - γ) 0 := by
  obtain ⟨_, ⟨v, w, d, e, hv, hw, hvw, hd, he, hde, hc, rfl⟩, hu⟩ := exists_lt_of_lt_csSup (cset_ne hγ)
    (show Fc α γ a τ κ β B0 - ε / 2 < sSup (cset α γ a τ κ β B0) by unfold Fc; linarith)
  obtain ⟨_, ⟨c, r, hc0, hr, rfl⟩, hI⟩ := exists_lt_of_csInf_lt (iyset_ne κ β B0 d e)
    (show sInf (iyset κ β B0 d e) < Iy κ β B0 d e + ε / (2 * α) by
      have : 0 < ε / (2 * α) := by positivity
      unfold Iy; linarith)
  have hI2 : α * (κ * phB β d e c r + Rin B0 c (r ^ 2)) < α * Iy κ β B0 d e + ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hI hα
    have h2 : α * (Iy κ β B0 d e + ε / (2 * α)) = α * Iy κ β B0 d e + ε / 2 := by field_simp
    linarith
  set φ : ℝ → ℝ := fun t => Gv a τ (κ * √α) ((1 - t) * v) (w + t) -
    α * (κ * phB β ((1 - t) * d) (e + t) c r + Rin B0 c (r ^ 2)) -
    max (C2 ((1 - t) * v) (w + t) + α * C2 ((1 - t) * d) (e + t) - γ) 0 with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 := Gv_path_cont (a := a) (τ := τ) (k := κ * √α) (v := v) (w := w)
    have h2 := inner_path_cont (α := α) (κ := κ) (β := β) (B0 := B0) (d := d) (e := e) (c := c) (r := r)
    have h3 : ContinuousAt (fun t : ℝ => max (C2 ((1 - t) * v) (w + t) + α * C2 ((1 - t) * d) (e + t) - γ) 0) 0 :=
      ContinuousAt.sup ((ContinuousAt.add (C2_path_cont hvw) ((C2_path_cont hde).const_mul α)).sub continuousAt_const)
        continuousAt_const
    exact (h1.continuousAt.sub h2.continuousAt).sub h3
  have hφ0 : φ 0 = Gv a τ (κ * √α) v w - α * (κ * phB β d e c r + Rin B0 c (r ^ 2)) -
      max (C2 v w + α * C2 d e - γ) 0 := by simp [hφ]
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), Fc α γ a τ κ β B0 - ε < φ t :=
    hφc.eventually_const_lt (by rw [hφ0]; linarith)
  have hsq : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 → ∀ᶠ t in 𝓝 (0 : ℝ), ((1 - t) * x) ^ 2 + (y + t) ^ 2 < 1 := fun x y h => by
    have : ContinuousAt (fun t : ℝ => ((1 - t) * x) ^ 2 + (y + t) ^ 2) 0 := by fun_prop
    exact this.eventually_lt_const (by simpa using h)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := eventually_lt_nhds one_pos
  obtain ⟨t, ⟨h1, h2, h2', h3⟩, h4⟩ := (((e1.and ((hsq v w hvw).and ((hsq d e hde).and e3))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have h4' : 0 < t := h4
  refine ⟨(1 - t) * v, w + t, (1 - t) * d, e + t, c, r, mul_nonneg (by linarith) hv, by linarith, h2,
    mul_nonneg (by linarith) hd, by linarith, h2', ?_, hc0, hr, h1⟩
  have k1 := Cf_shrink (x := v) (by nlinarith) h4'.le h3.le
  have k2 := mul_le_mul_of_nonneg_left (Cf_shrink (x := d) (by nlinarith) h4'.le h3.le) hα.le
  have k3 := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1 - t)
  nlinarith

/-! ### The infimum over `(A₀, τ²)` -/

lemma C2_nonneg {v w : ℝ} (h : v ^ 2 + w ^ 2 < 1) : 0 ≤ C2 v w := by
  have := Real.log_nonpos (by linarith : 0 ≤ 1 - v ^ 2 - w ^ 2) (by nlinarith [sq_nonneg v, sq_nonneg w])
  unfold C2; linarith

def dpset (α γ B0 c0 : ℝ) : Set ℝ :=
  {u | ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 - exp (-2 * (γ - α * Ccos c0)) ∧ u = (1 / 2) * log (1 - y) + y / (2 * (1 - B0))}

lemma dpset_le {α γ B0 c0 u : ℝ} (hB : B0 < 1) (hu : u ∈ dpset α γ B0 c0) : u ≤ 1 / (2 * (1 - B0)) := by
  obtain ⟨y, hy0, hy1, rfl⟩ := hu
  have h1 : y < 1 := by have := exp_pos (-2 * (γ - α * Ccos c0)); linarith
  have h2 := Real.log_nonpos (by linarith : 0 ≤ 1 - y) (by linarith)
  have h3 : y / (2 * (1 - B0)) ≤ 1 / (2 * (1 - B0)) := div_le_div_of_nonneg_right h1.le (by linarith)
  linarith

/-- The right-hand side of `prop:hiercoupled`. -/
def rcset (α γ β κ B0 : ℝ) : Set ℝ :=
  {v | ∃ c w c0 c1 : ℝ, 0 < w ∧ α * Ccos c0 ≤ γ ∧ c0 ^ 2 + c1 ^ 2 < 1 ∧
    v = √(c ^ 2 + w + β ^ 2 + 2 * β * (c0 * c + c1 * √w)) + (Rin B0 c w + C2 c0 c1) / κ -
      (γ + Dprime α γ B0 c0) / (α * κ)}

lemma dpset_ne {α γ B0 c0 : ℝ} (h : α * Ccos c0 ≤ γ) : (dpset α γ B0 c0).Nonempty :=
  ⟨_, 0, le_rfl, by rw [sub_nonneg, Real.exp_le_one_iff]; linarith, rfl⟩

lemma rcset_bdd {α γ β κ B0 : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hB : B0 < 1) : BddBelow (rcset α γ β κ B0) := by
  refine ⟨-((γ + 1 / (2 * (1 - B0))) / (α * κ)), ?_⟩
  rintro _ ⟨c, w, c0, c1, hw, hc, h01, rfl⟩
  have h1 : Dprime α γ B0 c0 ≤ 1 / (2 * (1 - B0)) := csSup_le (dpset_ne hc) fun u hu => dpset_le hB hu
  have h2 : 0 ≤ (Rin B0 c w + C2 c0 c1) / κ := div_nonneg (add_nonneg (Rin_nonneg hB hw) (C2_nonneg h01)) hκ.le
  have h3 : (γ + Dprime α γ B0 c0) / (α * κ) ≤ (γ + 1 / (2 * (1 - B0))) / (α * κ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h4 := sqrt_nonneg (c ^ 2 + w + β ^ 2 + 2 * β * (c0 * c + c1 * √w))
  linarith

lemma le_PlimC {α γ β A0 τ2 B0 κ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (hτ : 0 < τ2) (hA0 : 0 ≤ A0) (hB : B0 < 1) :
    sInf (rcset α γ β κ B0) ≤ PlimC α γ β A0 τ2 B0 κ := by
  set V := sInf (rcset α γ β κ B0) with hV
  set S := κ / 2 * (A0 + τ2 - A0 * B0) with hS
  have hακ : 0 < α * κ := by positivity
  have key : Fc α γ √A0 √τ2 κ β B0 ≤ α * κ * (S - V) := by
    refine csSup_le (cset_ne hγ) ?_
    rintro _ ⟨v, w, d, e, hv, hw, hvw, hd, he, hde, hc, rfl⟩
    have hv1 : v ^ 2 < 1 := by nlinarith
    have hIy : (Gv √A0 √τ2 (κ * √α) v w - max (C2 v w + α * C2 d e - γ) 0 - α * κ * (S - V)) / α ≤ Iy κ β B0 d e := by
      refine le_csInf (iyset_ne _ _ _ _ _) ?_
      rintro _ ⟨c, r, hc0, hr, rfl⟩
      rw [div_le_iff₀ hα]
      have hcd : α * Ccos (-d) ≤ γ := by
        have h1 := Cf_nonneg hv1
        have h2 : Ccos (-d) = Cf d := by simp [Ccos, Cf]
        rw [h2]; linarith
      have h1 : V ≤ phB β d e c r + (Rin B0 c (r ^ 2) + C2 d e) / κ - (γ + Dprime α γ B0 (-d)) / (α * κ) := by
        refine csInf_le (rcset_bdd hα hκ hB) ⟨c, r ^ 2, -d, -e, by positivity, hcd, by nlinarith, ?_⟩
        have h2 : C2 (-d) (-e) = C2 d e := by simp [C2]
        rw [h2, sqrt_sq hr.le, phB]; congr 3; ring_nf
      have h2 := mul_le_mul_of_nonneg_left h1 hακ.le
      have h3 : α * κ * (phB β d e c r + (Rin B0 c (r ^ 2) + C2 d e) / κ - (γ + Dprime α γ B0 (-d)) / (α * κ)) =
          α * (κ * phB β d e c r + Rin B0 c (r ^ 2)) + α * C2 d e - γ - Dprime α γ B0 (-d) := by field_simp; ring
      rw [h3] at h2
      have h4 : v ^ 2 / (2 * (1 - B0)) + (1 / 2) * log (1 - v ^ 2) ≤ Dprime α γ B0 (-d) := by
        refine le_csSup ⟨_, fun u hu => dpset_le hB hu⟩ ⟨v ^ 2, sq_nonneg v, ?_, by ring⟩
        have h5 : Ccos (-d) = Cf d := by simp [Ccos, Cf]
        have h6 : exp (-2 * (γ - α * Ccos (-d))) ≤ exp (log (1 - v ^ 2)) := by
          refine exp_le_exp.2 ?_
          rw [h5]; have : Cf v = -(1 / 2) * log (1 - v ^ 2) := rfl
          linarith
        rw [exp_log (by linarith)] at h6; linarith
      have h5 := Gv_sub_C2 (B := B0) hα hκ hτ hA0 hB hvw
      have h6 := le_max_left (C2 v w + α * C2 d e - γ) 0
      nlinarith
    rw [div_le_iff₀ hα] at hIy
    linarith
  have h1 : Fc α γ √A0 √τ2 κ β B0 / (α * κ) ≤ S - V := by rw [div_le_iff₀ hακ]; linarith
  rw [PlimC, neg_div]; linarith

lemma exists_PlimC_le {α γ β B0 κ v0 ε : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 ≤ β) (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB : B0 < 1)
    (hv0 : v0 ∈ rcset α γ β κ B0) (hε : 0 < ε) :
    ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ PlimC α γ β A0 τ2 B0 κ ≤ v0 + ε := by
  obtain ⟨c, w, c0, c1, hw, hc, h01, rfl⟩ := hv0
  have hακ : 0 < α * κ := by positivity
  have h1B : 0 < 1 - B0 := by linarith
  obtain ⟨_, ⟨y, hy0, hy1, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (dpset_ne (B0 := B0) hc)
    (show Dprime α γ B0 c0 - ε * (α * κ) < sSup (dpset α γ B0 c0) by
      have : 0 < ε * (α * κ) := by positivity
      change _ < Dprime α γ B0 c0; linarith)
  have hy1' : y < 1 := by have := exp_pos (-2 * (γ - α * Ccos c0)); linarith
  set v := √y with hv
  have hv2 : v ^ 2 = y := sq_sqrt hy0
  have hD : 0 < 1 - v ^ 2 := by rw [hv2]; linarith
  set A0 := v ^ 2 / (α * κ ^ 2 * (1 - B0) ^ 2) with hA0
  have hA00 : 0 ≤ A0 := by positivity
  set τ2 := exp (2 * γ) / (α * κ ^ 2 * (1 - v ^ 2)) with hτ2
  have hτ0 : 0 < τ2 := by positivity
  refine ⟨A0, τ2, hA00, hτ0, ?_⟩
  have hsα2 : √α ^ 2 = α := sq_sqrt hα.le
  have hsτ2 : √τ2 ^ 2 = τ2 := sq_sqrt hτ0.le
  set k := κ * √α * √τ2 with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = α * κ ^ 2 * τ2 := by rw [hk, mul_pow, mul_pow, hsα2, hsτ2]; ring
  have hkD : k ^ 2 * (1 - v ^ 2) = exp (2 * γ) := by rw [hk2, hτ2]; field_simp
  -- the maximiser `x`, `w̃`
  set x := √(1 + exp (2 * γ)) with hx
  have hx2 : x ^ 2 = 1 + exp (2 * γ) := sq_sqrt (by positivity)
  have hx0 : 0 < x := sqrt_pos.2 (by positivity)
  set w' := k * (1 - v ^ 2) / x with hw'
  have hw'0 : 0 ≤ w' := by positivity
  have hw'2 : 1 - v ^ 2 - w' ^ 2 = (1 - v ^ 2) / x ^ 2 := by
    have : w' ^ 2 = (k ^ 2 * (1 - v ^ 2)) * (1 - v ^ 2) / x ^ 2 := by rw [hw', div_pow]; ring
    rw [this, hkD]; field_simp; rw [hx2]; ring
  have hvw : v ^ 2 + w' ^ 2 < 1 := by
    have : 0 < (1 - v ^ 2) / x ^ 2 := by positivity
    linarith
  have hC2 : C2 v w' = Cf v + log x := by
    rw [C2, hw'2, Real.log_div hD.ne' (by positivity), Real.log_pow, Cf]; push_cast; ring
  have hlogx : γ ≤ log x := by
    have h1 : 2 * γ ≤ log (x ^ 2) := by
      rw [hx2]; have := Real.log_le_log (exp_pos (2 * γ)) (show exp (2 * γ) ≤ 1 + exp (2 * γ) by linarith)
      rwa [Real.log_exp] at this
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hCv : Cf v + α * Cf |c0| ≤ γ := by
    have h2 : Cf |c0| = Ccos c0 := by simp [Ccos, Cf]
    have h3 := Real.log_le_log (exp_pos _) (show exp (-2 * (γ - α * Ccos c0)) ≤ 1 - v ^ 2 by rw [hv2]; linarith)
    rw [Real.log_exp] at h3
    rw [h2, Cf]; linarith
  have h01' : |c0| ^ 2 + |c1| ^ 2 < 1 := by simpa using h01
  have hCv0 : 0 ≤ Cf v := Cf_nonneg (by linarith)
  have hC20 := C2_nonneg h01'
  have hsw : 0 < √w := sqrt_pos.2 hw
  have hsw2 : √w ^ 2 = w := sq_sqrt hw.le
  have hmem : Gv √A0 √τ2 (κ * √α) v w' - α * Iy κ β B0 |c0| |c1| - max (C2 v w' + α * C2 |c0| |c1| - γ) 0 ≤
      Fc α γ √A0 √τ2 κ β B0 :=
    le_csSup (cset_bdd hα hκ hB) ⟨v, w', |c0|, |c1|, sqrt_nonneg _, hw'0, hvw, abs_nonneg _, abs_nonneg _, h01', hCv, rfl⟩
  rw [max_eq_left (by rw [hC2]; nlinarith)] at hmem
  -- the inner term
  have hI : Iy κ β B0 |c0| |c1| ≤ κ * √(c ^ 2 + w + β ^ 2 + 2 * β * (c0 * c + c1 * √w)) + Rin B0 c w := by
    have h1 := Iy_le_abs (c := c) (β := β) (d := |c0|) (e := |c1|) hκ hB hsw
    rw [hsw2] at h1
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hκ.le) le_rfl)
    rw [hsw2, sq_abs]
    have k1 : -(|c0| * |c|) ≤ c0 * c := by rw [← abs_mul]; exact neg_abs_le _
    have k2 : -(|c1| * √w) ≤ c1 * √w := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le c1) hsw.le
      linarith
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hβ
    linarith
  -- the tilt term
  have hG : α * κ * (κ / 2 * (A0 + τ2 - A0 * B0)) + v ^ 2 / (2 * (1 - B0)) + log x ≤ Gv √A0 √τ2 (κ * √α) v w' := by
    have h1 := hK_ge (K := k * w') hx0
    have h2 : k * w' * x = exp (2 * γ) := by rw [hw', ← hkD]; field_simp
    have hsA0 : √A0 = v / (√α * κ * (1 - B0)) := by
      have : A0 = (v / (√α * κ * (1 - B0))) ^ 2 := by rw [hA0, div_pow, mul_pow, mul_pow, hsα2]
      rw [this, sqrt_sq (by have := sqrt_nonneg y; positivity)]
    have h3 : κ * √α * (√A0 * v) = v ^ 2 / (1 - B0) := by
      rw [hsA0]; field_simp
    have h4 : α * κ * (κ / 2 * (A0 - A0 * B0)) = v ^ 2 / (2 * (1 - B0)) := by rw [hA0]; field_simp
    have h5 : v ^ 2 / (1 - B0) = 2 * (v ^ 2 / (2 * (1 - B0))) := by field_simp
    have h6 : (k * v) ^ 2 = α * κ ^ 2 * τ2 - exp (2 * γ) := by rw [← hkD, ← hk2]; ring
    rw [Gv, ← hk, h3, h6]
    rw [h2, hx2] at h1
    have h7 : α * κ * (κ / 2 * (A0 + τ2 - A0 * B0)) = α * κ * (κ / 2 * (A0 - A0 * B0)) + α * κ ^ 2 * τ2 / 2 := by ring
    rw [h7, h4]; linarith
  have hC2a : C2 |c0| |c1| = C2 c0 c1 := by simp [C2]
  rw [hC2a, hC2] at hmem
  have hI' := mul_le_mul_of_nonneg_left hI hα.le
  have hfin : α * κ * (κ / 2 * (A0 + τ2 - A0 * B0)) - Fc α γ √A0 √τ2 κ β B0 ≤
      α * κ * ((√(c ^ 2 + w + β ^ 2 + 2 * β * (c0 * c + c1 * √w)) + (Rin B0 c w + C2 c0 c1) / κ -
      (γ + Dprime α γ B0 c0) / (α * κ)) + ε) := by
    have e1 : α * κ * ((√(c ^ 2 + w + β ^ 2 + 2 * β * (c0 * c + c1 * √w)) + (Rin B0 c w + C2 c0 c1) / κ -
      (γ + Dprime α γ B0 c0) / (α * κ)) + ε) = α * (κ * √(c ^ 2 + w + β ^ 2 + 2 * β * (c0 * c + c1 * √w)) + Rin B0 c w) +
      α * C2 c0 c1 - γ - Dprime α γ B0 c0 + ε * (α * κ) := by field_simp; ring
    rw [e1]
    have e2 : Cf v = -(1 / 2) * log (1 - y) := by rw [Cf, hv2]
    rw [e2] at hmem
    rw [hv2] at hG
    linarith
  have h1 : PlimC α γ β A0 τ2 B0 κ = (α * κ * (κ / 2 * (A0 + τ2 - A0 * B0)) - Fc α γ √A0 √τ2 κ β B0) / (α * κ) := by
    rw [PlimC]; field_simp; ring
  rw [h1, div_le_iff₀ hακ]; linarith

/-- The infimum over `(A₀, τ²)`. -/
theorem PlimC_inf {α γ β B0 κ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 ≤ β) (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB : B0 < 1) :
    sInf {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = PlimC α γ β A0 τ2 B0 κ} = sInf (rcset α γ β κ B0) := by
  have hlow : ∀ u ∈ {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = PlimC α γ β A0 τ2 B0 κ}, sInf (rcset α γ β κ B0) ≤ u := by
    rintro _ ⟨A0, τ2, hA0, hτ, rfl⟩; exact le_PlimC hα hγ hκ hτ hA0 hB
  refine le_antisymm (le_csInf ⟨_, 0, 1, 0, 0, one_pos, by simp [Ccos, hγ.le], by norm_num, rfl⟩ fun v0 hv0 => ?_)
    (le_csInf ⟨_, 0, 1, le_rfl, one_pos, rfl⟩ hlow)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨A0, τ2, hA0, hτ, h⟩ := exists_PlimC_le hα hγ hβ hκ hB0 hB hv0 hε
  exact (csInf_le ⟨_, hlow⟩ ⟨A0, τ2, hA0, hτ, rfl⟩).trans h

end HierCode

end GaussianComparison.Limit
