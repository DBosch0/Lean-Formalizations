/-
Paper III, `sec:hier`: the sup–inf of the shared-`X` functional of the pure code (`thm:hiersupinf`).

**Status: proved** (no `sorry`). The limit clause `lim E V₁/n = √s_q` (`thm_hiersupinf_lim`) and `lem_frozen_b`
are proved in `Limit/HierLim.lean`, which imports `prop:allcodes`(b).

The proof follows Steps 1–4 of the paper, with every supremum and infimum replaced by explicit inequalities:
* `Jt_le` (Step 1, upper bound): by two AM–GM inequalities and `log x ≤ x − 1`,
  `𝖩_t ≤ (κ/2)(A₀ + τ² − A₀B₀) + (γ + D(B₀))/(ακ)` for every `B₀ ∈ [0,1)`, with `D = Dcost`.
* `Jt_ge` (Step 1, attainment): at `A₀ = v²/(ακ²(1−B₀)²)` and `τ²` large enough the bound is attained up to
  `D(B₀) ↦ ½ log(1 − v²) + v²/(2(1−B₀))`.
* `ihf_le_Rin`, `Rin_opt` (Step 2): weak duality `ihf_t(s) ≤ R_in(c,w) + t(c² + w − s)`, with equality at
  `c = √B/(1+u)`, `w = (1−B)/(1+u)`, `u = 2t(1−B)`.
* `Rin_tangent` (Step 4): the tangent-plane bound of the convex function `(c,√w) ↦ R_in(c,w)` at that point,
  which replaces the convexity of `x ↦ I_h(x²;B)` in the paper.
* Step 3 (`Pinf_le`) uses `lem_rootrep` and, for `B₀ > v_γ²`, the bound `c(u) ≥ e^{−2γ}`.
-/
import GaussianComparison.Limit.Hier

open Finset Real MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Elementary inequalities -/

/-- `z ≤ X/2 + z²/(2X)` for `X > 0`. -/
lemma le_amgm {z X : ℝ} (hX : 0 < X) : z ≤ X / 2 + z ^ 2 / (2 * X) := by
  rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (X - z)]

/-- `y − 1 − log y ≥ 0` for `y > 0`. -/
lemma sub_one_sub_log_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ y - 1 - log y := by
  linarith [log_le_sub_one_of_pos hy]

/-! ### The inner rate -/

/-- The function maximised in `I_h(s;B)`. -/
def ihf (B s t : ℝ) : ℝ := -t * s + t * B / (1 + 2 * t * (1 - B)) + (1 / 2) * log (1 + 2 * t * (1 - B))

lemma Ih_eq (s B : ℝ) : Ih s B = sSup (ihf B s '' Ici 0) := rfl

lemma Rin_nonneg {B c w : ℝ} (hB : B < 1) (hw : 0 < w) : 0 ≤ Rin B c w := by
  have h1B : 0 < 1 - B := by linarith
  rw [Rin]
  have h1 : 0 ≤ (c - √B) ^ 2 / (2 * (1 - B)) := by positivity
  have h2 := sub_one_sub_log_nonneg (div_pos hw h1B)
  linarith

/-- Weak duality: `ihf_t(s) ≤ R_in(c,w) + t(c² + w − s)`. -/
lemma ihf_le_Rin {B s t c w : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (ht : 0 ≤ t) (hw : 0 < w) :
    ihf B s t ≤ Rin B c w + t * (c ^ 2 + w - s) := by
  have hv : 0 < 1 - B := by linarith
  set v := 1 - B with hv_def
  set u := 2 * t * v with hu_def
  have hu : 0 ≤ u := by positivity
  have hD : 0 < 1 + u := by linarith
  have hsB : √B ^ 2 = B := sq_sqrt hB0
  -- the `c` part
  have hc : t * B / (1 + u) ≤ (c - √B) ^ 2 / (2 * v) + t * c ^ 2 := by
    have key : (c - √B) ^ 2 / (2 * v) + t * c ^ 2 - t * B / (1 + u) =
        ((1 + u) * c - √B) ^ 2 / (2 * v * (1 + u)) := by
      rw [hu_def]; field_simp; ring_nf; rw [hsB]; ring
    have : 0 ≤ ((1 + u) * c - √B) ^ 2 / (2 * v * (1 + u)) := by positivity
    linarith
  -- the `w` part
  have hwp : (1 / 2) * log (1 + u) ≤ (1 / 2) * (w / v - 1 - log (w / v)) + t * w := by
    have hy : 0 < (1 + u) * w / v := by positivity
    have h0 := sub_one_sub_log_nonneg hy
    have hlog : log ((1 + u) * w / v) = log (1 + u) + log (w / v) := by
      rw [mul_div_assoc, log_mul hD.ne' (div_pos hw hv).ne']
    have heq : (1 + u) * w / v = w / v + 2 * t * w := by rw [hu_def]; field_simp
    rw [hlog, heq] at h0
    nlinarith
  rw [ihf, Rin]
  rw [← hv_def, ← hu_def]
  nlinarith

/-- The point of equality in `ihf_le_Rin`. -/
lemma Rin_opt {B s t : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (ht : 0 ≤ t) :
    Rin B (√B / (1 + 2 * t * (1 - B))) ((1 - B) / (1 + 2 * t * (1 - B))) +
      t * ((√B / (1 + 2 * t * (1 - B))) ^ 2 + (1 - B) / (1 + 2 * t * (1 - B)) - s) = ihf B s t := by
  have hv : 0 < 1 - B := by linarith
  have hD : 0 < 1 + 2 * t * (1 - B) := by positivity
  have hsB : √B ^ 2 = B := sq_sqrt hB0
  rw [Rin, ihf]
  have hdiv : (1 - B) / (1 + 2 * t * (1 - B)) / (1 - B) = (1 + 2 * t * (1 - B))⁻¹ := by
    field_simp
  rw [hdiv, log_inv]
  field_simp
  ring_nf
  rw [hsB]
  ring

lemma ihf_bddAbove {B s : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (hs : 0 < s) : BddAbove (ihf B s '' Ici 0) := by
  refine ⟨Rin B 0 s, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have := ihf_le_Rin (c := 0) hB0 hB1 (mem_Ici.1 ht) hs (s := s)
  simpa using this

lemma ihf_le_Ih {B s t : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (hs : 0 < s) (ht : 0 ≤ t) : ihf B s t ≤ Ih s B :=
  le_csSup (ihf_bddAbove hB0 hB1 hs) ⟨t, ht, rfl⟩

lemma Ih_le_Rin {B s c w : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (hw : 0 < w) (hcw : c ^ 2 + w ≤ s) :
    Ih s B ≤ Rin B c w := by
  refine csSup_le ⟨ihf B s 0, 0, self_mem_Ici, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  change ihf B s t ≤ Rin B c w
  have h := ihf_le_Rin (c := c) hB0 hB1 (mem_Ici.1 ht) hw (s := s)
  have : t * (c ^ 2 + w - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mem_Ici.1 ht) (by linarith)
  linarith

/-- The tangent-plane bound of `(c, √w) ↦ R_in(c,w)` at the point of `Rin_opt`. -/
lemma Rin_tangent {B t c w : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (ht : 0 ≤ t) (hw : 0 < w) :
    let cs := √B / (1 + 2 * t * (1 - B))
    let ws := (1 - B) / (1 + 2 * t * (1 - B))
    Rin B cs ws - 2 * t * (cs * c + √ws * √w - cs ^ 2 - ws) ≤ Rin B c w := by
  intro cs ws
  have hv : 0 < 1 - B := by linarith
  have hD0 : 0 < 1 + 2 * t * (1 - B) := by positivity
  have hcs_eq : cs * (1 + 2 * t * (1 - B)) = √B := by simp only [cs]; field_simp
  have hws_eq : ws * (1 + 2 * t * (1 - B)) = 1 - B := by simp only [ws]; field_simp
  set v := 1 - B with hv_def
  set u := 2 * t * v with hu_def
  have hu : 0 ≤ u := by positivity
  have hD : 0 < 1 + u := by linarith
  have hsB : √B ^ 2 = B := sq_sqrt hB0
  have hws : 0 < ws := by positivity
  have h2t : 2 * t * v = u := rfl
  -- the `c` part: (c − √B)² − (cs − √B)² + 4tv·cs(c − cs) = (c − cs)²
  have hcpart : (cs - √B) ^ 2 / (2 * v) - 2 * t * (cs * c - cs ^ 2) ≤ (c - √B) ^ 2 / (2 * v) := by
    have key : (c - √B) ^ 2 / (2 * v) - ((cs - √B) ^ 2 / (2 * v) - 2 * t * (cs * c - cs ^ 2)) =
        (c - cs) ^ 2 / (2 * v) := by
      have : (c - √B) ^ 2 - (cs - √B) ^ 2 + 2 * v * (2 * t * (cs * c - cs ^ 2)) = (c - cs) ^ 2 := by
        have e1 : 2 * v * (2 * t * (cs * c - cs ^ 2)) = 2 * u * (cs * c - cs ^ 2) := by rw [← h2t]; ring
        rw [e1, ← hcs_eq]; ring
      field_simp; linarith
    have : 0 ≤ (c - cs) ^ 2 / (2 * v) := by positivity
    linarith
  -- the `w` part, with `r = √w/√ws`
  have hwpart : (1 / 2) * (ws / v - 1 - log (ws / v)) - 2 * t * (√ws * √w - ws) ≤
      (1 / 2) * (w / v - 1 - log (w / v)) := by
    set ρ := √w with hρ
    set ρs := √ws with hρs
    have hρpos : 0 < ρ := sqrt_pos.2 hw
    have hρspos : 0 < ρs := sqrt_pos.2 hws
    have hρ2 : ρ ^ 2 = w := sq_sqrt hw.le
    have hρs2 : ρs ^ 2 = ws := sq_sqrt hws.le
    set rr := ρ / ρs with hrr
    have hrpos : 0 < rr := div_pos hρpos hρspos
    have hlogw : log (w / v) - log (ws / v) = 2 * log rr := by
      rw [← log_div (div_pos hw hv).ne' (div_pos hws hv).ne', ← log_rpow hrpos]
      congr 1
      rw [hrr, div_rpow hρpos.le hρspos.le]
      norm_num
      rw [hρ2, hρs2]; field_simp
    have hr1 := sub_one_sub_log_nonneg hrpos
    have hr2 := sub_one_sub_log_nonneg (pow_pos hrpos 2)
    rw [log_pow] at hr2; push_cast at hr2
    -- 2t·ws = u·ws/v·... express everything through ρs and rr
    have hρ_eq : ρ = rr * ρs := by rw [hrr]; field_simp
    have hws_v : ws / v = (1 + u)⁻¹ := by rw [← hws_eq]; field_simp
    have hw_v : w / v = rr ^ 2 * (1 + u)⁻¹ := by
      rw [← hρ2, hρ_eq, mul_pow, hρs2, ← hws_v]; ring
    have h2tws : 2 * t * ws = u * (1 + u)⁻¹ := by
      rw [← h2t, ← hws_v]; field_simp
    have hgoal : (1 / 2) * (w / v - 1 - log (w / v)) - ((1 / 2) * (ws / v - 1 - log (ws / v)) -
        2 * t * (ρs * ρ - ws)) = (1 + u)⁻¹ / 2 * ((rr ^ 2 - 1 - 2 * log rr) + 2 * u * (rr - 1 - log rr)) := by
      have e1 : 2 * t * (ρs * ρ - ws) = 2 * t * ws * (rr - 1) := by
        rw [hρ_eq, mul_comm rr ρs, ← mul_assoc, ← pow_two, hρs2]; ring
      rw [e1, h2tws]
      have e2 : (1 / 2) * (w / v - 1 - log (w / v)) - (1 / 2) * (ws / v - 1 - log (ws / v)) =
          (1 / 2) * (w / v - ws / v) - (1 / 2) * (log (w / v) - log (ws / v)) := by ring
      have e3 : (1 / 2) * (w / v - 1 - log (w / v)) - ((1 / 2) * (ws / v - 1 - log (ws / v)) -
          u * (1 + u)⁻¹ * (rr - 1)) = (1 / 2) * (w / v - ws / v) - (1 / 2) * (log (w / v) - log (ws / v)) +
          u * (1 + u)⁻¹ * (rr - 1) := by ring
      rw [e3, hlogw, hw_v, hws_v]
      field_simp
      ring
    have hnn : 0 ≤ (1 + u)⁻¹ / 2 * ((rr ^ 2 - 1 - 2 * log rr) + 2 * u * (rr - 1 - log rr)) := by
      have : 0 ≤ rr ^ 2 - 1 - 2 * log rr := by linarith
      positivity
    linarith
  rw [Rin, Rin]
  rw [← hv_def] at *
  linarith

/-! ### The tilt term `𝖩_t` (Step 1) -/

/-- The set whose supremum over `b > 0` appears in `𝖩_t`. -/
def bset (α κ τ2 w : ℝ) : Set ℝ :=
  {y | ∃ b > 0, y = b * w / √α - (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) / (2 * α * κ)}

lemma bterm_le {α κ τ2 a w b : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (ha : 0 < a) (hw : 0 ≤ w)
    (hwa : w ^ 2 < a) (hb : 0 < b) :
    b * w / √α - (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) / (2 * α * κ) ≤
      κ * a * τ2 / 2 - log (1 - w ^ 2 / a) / (2 * α * κ) := by
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsα2 : √α ^ 2 = α := sq_sqrt hα.le
  have hX : 0 < κ * a * τ2 := by positivity
  have h1 := le_amgm (z := b * w / √α) hX
  have hz2 : (b * w / √α) ^ 2 / (2 * (κ * a * τ2)) = (b ^ 2 / τ2) * (w ^ 2 / a) / (2 * α * κ) := by
    rw [div_pow, hsα2]; field_simp
  rw [hz2] at h1
  set ρ := b ^ 2 / τ2 with hρ
  set ω := w ^ 2 / a with hω
  have hρpos : 0 < ρ := by positivity
  have hω1 : 0 < 1 - ω := by rw [hω, sub_pos, div_lt_one ha]; exact hwa
  have hlog := log_le_sub_one_of_pos (mul_pos hρpos hω1)
  rw [log_mul hρpos.ne' hω1.ne'] at hlog
  have key : ρ * ω / (2 * α * κ) - (ρ - 1 - log ρ) / (2 * α * κ) ≤ -log (1 - ω) / (2 * α * κ) := by
    rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have : -log (1 - ω) / (2 * α * κ) = - (log (1 - ω) / (2 * α * κ)) := by ring
  linarith

lemma bset_bdd {α κ τ2 a w : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (ha : 0 < a) (hw : 0 ≤ w)
    (hwa : w ^ 2 < a) :
    BddAbove (bset α κ τ2 w) ∧ sSup (bset α κ τ2 w) ≤ κ * a * τ2 / 2 - log (1 - w ^ 2 / a) / (2 * α * κ) := by
  have hb : ∀ y ∈ bset α κ τ2 w, y ≤ κ * a * τ2 / 2 - log (1 - w ^ 2 / a) / (2 * α * κ) := by
    rintro _ ⟨b, hb, rfl⟩; exact bterm_le hα hκ hτ ha hw hwa hb
  exact ⟨⟨_, hb⟩, csSup_le ⟨_, 1, one_pos, rfl⟩ hb⟩

/-- The set whose supremum is `𝖩_t`. -/
def jtset (α γ A0 τ2 κ : ℝ) : Set ℝ :=
  {u | ∃ v w : ℝ, 0 ≤ v ∧ v ≤ vgam γ ∧ 0 ≤ w ∧ v ^ 2 + w ^ 2 < 1 ∧
    u = √A0 * v / √α + τ2 * κ * v ^ 2 / 2 + sSup (bset α κ τ2 w) - max (C2 v w - γ) 0 / (α * κ)}

lemma Jt_eq (α γ A0 τ2 κ : ℝ) : Jt α γ A0 τ2 κ = sSup (jtset α γ A0 τ2 κ) := rfl

/-- `v²/(2(1−B)) + ½ log(1 − y) ≤ D(B)` with `y = v²` (tangent line of the logarithm). -/
lemma quad_log_le_Dcost {B y : ℝ} (hB : B < 1) (hy : y < 1) :
    y / (2 * (1 - B)) + (1 / 2) * log (1 - y) ≤ Dcost B := by
  have h1B : 0 < 1 - B := by linarith
  have h1y : 0 < 1 - y := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos h1y h1B)
  rw [log_div h1y.ne' h1B.ne'] at hlog
  have : (1 - y) / (1 - B) - 1 = (B - y) / (1 - B) := by field_simp; ring
  rw [this] at hlog
  rw [Dcost]
  have e : y / (2 * (1 - B)) + (B - y) / (2 * (1 - B)) = B / (2 * (1 - B)) := by field_simp; ring
  have e2 : (B - y) / (2 * (1 - B)) = (1 / 2) * ((B - y) / (1 - B)) := by field_simp
  nlinarith

/-- The tilt AM–GM: `√A₀ v/√α ≤ κ(1−B)A₀/2 + v²/(2ακ(1−B))`. -/
lemma tilt_amgm {α κ A0 B v : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hA0 : 0 ≤ A0) (hB : B < 1) :
    √A0 * v / √α ≤ κ * (1 - B) * A0 / 2 + v ^ 2 / (2 * α * κ * (1 - B)) := by
  have h1B : 0 < 1 - B := by linarith
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsα2 : √α ^ 2 = α := sq_sqrt hα.le
  have hsA2 : √A0 ^ 2 = A0 := sq_sqrt hA0
  have gen : ∀ a r : ℝ, 0 < r → κ * (1 - B) * a ^ 2 / 2 + v ^ 2 / (2 * r ^ 2 * κ * (1 - B)) - a * v / r =
      (κ * (1 - B) * r * a - v) ^ 2 / (2 * r ^ 2 * κ * (1 - B)) := fun a r hr => by
    field_simp; ring
  have key := gen (√A0) (√α) hsα
  rw [hsA2, hsα2] at key
  have : 0 ≤ (κ * (1 - B) * √α * √A0 - v) ^ 2 / (2 * α * κ * (1 - B)) := by positivity
  linarith

/-- `C₂(v,w) = C(v) + C(w/√(1−v²))`, in logarithms. -/
lemma log_C2_split {v w : ℝ} (hv : v ^ 2 < 1) (hvw : v ^ 2 + w ^ 2 < 1) :
    log (1 - v ^ 2 - w ^ 2) = log (1 - v ^ 2) + log (1 - w ^ 2 / (1 - v ^ 2)) := by
  have h1 : 0 < 1 - v ^ 2 := by linarith
  have h2 : 0 < 1 - w ^ 2 / (1 - v ^ 2) := by rw [sub_pos, div_lt_one h1]; linarith
  rw [← log_mul h1.ne' h2.ne']
  congr 1; field_simp

/-- **Step 1, upper bound**: `𝖩_t ≤ (κ/2)(A₀ + τ² − A₀B) + (γ + D(B))/(ακ)`, and the set is bounded above. -/
lemma Jt_le {α γ A0 τ2 κ B : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (hA0 : 0 ≤ A0) (hB : B < 1) :
    BddAbove (jtset α γ A0 τ2 κ) ∧
      Jt α γ A0 τ2 κ ≤ κ / 2 * (A0 + τ2 - A0 * B) + (γ + Dcost B) / (α * κ) := by
  have hel : ∀ u ∈ jtset α γ A0 τ2 κ, u ≤ κ / 2 * (A0 + τ2 - A0 * B) + (γ + Dcost B) / (α * κ) := by
    rintro _ ⟨v, w, hv0, hvg, hw0, hvw, rfl⟩
    have hv1 : v ^ 2 < 1 := by nlinarith
    have ha : 0 < 1 - v ^ 2 := by linarith
    have hwa : w ^ 2 < 1 - v ^ 2 := by linarith
    have hb := (bset_bdd hα hκ hτ ha hw0 hwa).2
    have hamgm := tilt_amgm (v := v) hα hκ hA0 hB
    have hmax : C2 v w - γ ≤ max (C2 v w - γ) 0 := le_max_left _ _
    have hmax' : (C2 v w - γ) / (α * κ) ≤ max (C2 v w - γ) 0 / (α * κ) :=
      div_le_div_of_nonneg_right hmax (by positivity)
    have hsplit := log_C2_split hv1 hvw
    have hD := quad_log_le_Dcost (y := v ^ 2) hB hv1
    have hC2 : C2 v w = -(1 / 2) * (log (1 - v ^ 2) + log (1 - w ^ 2 / (1 - v ^ 2))) := by
      rw [C2, hsplit]
    -- assemble
    have hfin : κ * (1 - B) * A0 / 2 + v ^ 2 / (2 * α * κ * (1 - B)) + τ2 * κ * v ^ 2 / 2 +
        (κ * (1 - v ^ 2) * τ2 / 2 - log (1 - w ^ 2 / (1 - v ^ 2)) / (2 * α * κ)) -
          (C2 v w - γ) / (α * κ) =
        κ / 2 * (A0 + τ2 - A0 * B) + (γ + (v ^ 2 / (2 * (1 - B)) + (1 / 2) * log (1 - v ^ 2))) / (α * κ) := by
      rw [hC2]; field_simp; ring
    have hD' : (γ + (v ^ 2 / (2 * (1 - B)) + (1 / 2) * log (1 - v ^ 2))) / (α * κ) ≤
        (γ + Dcost B) / (α * κ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact ⟨⟨_, hel⟩, csSup_le ⟨_, 0, 0, le_rfl, sqrt_nonneg _, le_rfl, by norm_num, rfl⟩ hel⟩

/-- **Step 1, attainment**: at `A₀ = v²/(ακ²(1−B)²)`, if `C(v) + ½ log ρ ≥ γ` with `ρ = 1 + ακ²(1−v²)τ²`,
then `𝖩_t ≥ (κ/2)(A₀ + τ² − A₀B) + (γ + v²/(2(1−B)) + ½ log(1−v²))/(ακ)`. -/
lemma Jt_ge {α γ τ2 κ B v : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (hB0 : 0 ≤ B) (hB : B < 1)
    (hv0 : 0 ≤ v) (hvg : v ≤ vgam γ) (hv1 : v ^ 2 < 1)
    (hρ : 2 * γ + log (1 - v ^ 2) ≤ log (1 + α * κ ^ 2 * (1 - v ^ 2) * τ2)) :
    let A0 := v ^ 2 / (α * κ ^ 2 * (1 - B) ^ 2)
    κ / 2 * (A0 + τ2 - A0 * B) + (γ + v ^ 2 / (2 * (1 - B)) + (1 / 2) * log (1 - v ^ 2)) / (α * κ) ≤
      Jt α γ A0 τ2 κ := by
  intro A0
  have h1B : 0 < 1 - B := by linarith
  have ha : 0 < 1 - v ^ 2 := by linarith
  have hsα : 0 < √α := sqrt_pos.2 hα
  have hsα2 : √α ^ 2 = α := sq_sqrt hα.le
  have hA0 : 0 ≤ A0 := by positivity
  set ρ := 1 + α * κ ^ 2 * (1 - v ^ 2) * τ2 with hρ_def
  have hρ1 : 1 < ρ := by have : 0 < α * κ ^ 2 * (1 - v ^ 2) * τ2 := by positivity
                         linarith
  have hρpos : 0 < ρ := by linarith
  set w := √((ρ - 1) * (1 - v ^ 2) / ρ) with hw_def
  have hw0 : 0 ≤ w := sqrt_nonneg _
  have hw2 : w ^ 2 = (ρ - 1) * (1 - v ^ 2) / ρ := sq_sqrt (by positivity)
  have hwa : w ^ 2 < 1 - v ^ 2 := by
    rw [hw2, div_lt_iff₀ hρpos]; nlinarith
  have hvw : v ^ 2 + w ^ 2 < 1 := by linarith
  set b := √(ρ * τ2) with hb_def
  have hb : 0 < b := sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 / τ2 = ρ := by rw [hb_def, sq_sqrt (by positivity)]; field_simp
  have hbw : b * w / √α = κ * (1 - v ^ 2) * τ2 := by
    have hprod : b * w = √α * (κ * (1 - v ^ 2) * τ2) := by
      rw [hb_def, hw_def, ← sqrt_mul (by positivity)]
      have : ρ * τ2 * ((ρ - 1) * (1 - v ^ 2) / ρ) = (√α * (κ * (1 - v ^ 2) * τ2)) ^ 2 := by
        rw [mul_pow, hsα2, hρ_def]; field_simp; ring
      rw [this, sqrt_sq (by positivity)]
    rw [hprod]; field_simp
  have hsA0 : √A0 = v / (√α * κ * (1 - B)) := by
    have : A0 = (v / (√α * κ * (1 - B))) ^ 2 := by
      simp only [A0]; rw [div_pow, mul_pow, mul_pow, hsα2]
    rw [this, sqrt_sq (by positivity)]
  -- the inner supremum is at least its value at `b`
  have hbset := bset_bdd hα hκ hτ ha hw0 hwa
  have hbge : b * w / √α - (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) / (2 * α * κ) ≤ sSup (bset α κ τ2 w) :=
    le_csSup hbset.1 ⟨b, hb, rfl⟩
  rw [hbw, hb2] at hbge
  -- `C₂(v,w) = ½ log ρ − ½ log(1 − v²)`
  have hC2 : C2 v w = (1 / 2) * log ρ - (1 / 2) * log (1 - v ^ 2) := by
    have : 1 - v ^ 2 - w ^ 2 = (1 - v ^ 2) / ρ := by rw [hw2]; field_simp; ring
    rw [C2, this, log_div ha.ne' hρpos.ne']; ring
  have hmax : max (C2 v w - γ) 0 = C2 v w - γ := max_eq_left (by rw [hC2]; linarith)
  have hmem : √A0 * v / √α + τ2 * κ * v ^ 2 / 2 + sSup (bset α κ τ2 w) - max (C2 v w - γ) 0 / (α * κ) ≤
      Jt α γ A0 τ2 κ := le_csSup (Jt_le hα hκ hτ hA0 hB).1 ⟨v, w, hv0, hvg, hw0, hvw, rfl⟩
  have hval : κ / 2 * (A0 + τ2 - A0 * B) + (γ + v ^ 2 / (2 * (1 - B)) + (1 / 2) * log (1 - v ^ 2)) / (α * κ) =
      √A0 * v / √α + τ2 * κ * v ^ 2 / 2 + (κ * (1 - v ^ 2) * τ2 - (ρ - 1 - log ρ) / (2 * α * κ)) -
        (C2 v w - γ) / (α * κ) := by
    rw [hsA0, hC2, hρ_def]; simp only [A0]
    field_simp
    rw [hsα2]; ring
  rw [hval, ← hmax]
  linarith

/-! ### The inner term `𝖩_in` -/

/-- The set whose infimum is `𝖩_in` (for `B ≠ 1`). -/
def jinset (B κ : ℝ) : Set ℝ := {v | ∃ c w : ℝ, 0 < w ∧ v = √(c ^ 2 + w) + Rin B c w / κ}

lemma Jin_eq {B κ : ℝ} (hB : B ≠ 1) : Jin B κ = sInf (jinset B κ) := by simp only [Jin, hB, ↓reduceIte]; rfl

lemma jinset_bdd {B κ : ℝ} (hB : B < 1) (hκ : 0 < κ) : BddBelow (jinset B κ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, w, hw, rfl⟩
  have := Rin_nonneg (c := c) hB hw
  positivity

lemma Jin_le {B κ c w : ℝ} (hB : B < 1) (hκ : 0 < κ) (hw : 0 < w) :
    Jin B κ ≤ √(c ^ 2 + w) + Rin B c w / κ := by
  rw [Jin_eq hB.ne]; exact csInf_le (jinset_bdd hB hκ) ⟨c, w, hw, rfl⟩

lemma Jin_ge {B κ X : ℝ} (hB : B < 1) (h : ∀ c w : ℝ, 0 < w → X ≤ √(c ^ 2 + w) + Rin B c w / κ) :
    X ≤ Jin B κ := by
  rw [Jin_eq hB.ne]
  exact le_csInf ⟨_, 0, 1, one_pos, rfl⟩ (by rintro _ ⟨c, w, hw, rfl⟩; exact h c w hw)

lemma Jin_nonneg {B κ : ℝ} (hB : B < 1) (hκ : 0 < κ) : 0 ≤ Jin B κ :=
  Jin_ge hB fun c w hw => by have := Rin_nonneg (c := c) hB hw; positivity

/-- The general lower bound `𝖯 ≥ 𝖩_in − (γ + D(B))/(ακ)`. -/
lemma Pform_ge {α γ A0 τ2 B κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (hA0 : 0 ≤ A0) (hB : B < 1) :
    Jin B κ - (γ + Dcost B) / (α * κ) ≤ Pform α γ A0 τ2 B κ := by
  have := (Jt_le (γ := γ) hα hκ hτ hA0 hB).2
  rw [Pform]; linarith

/-! ### `s_q` -/

/-- `s_q ∈ (w'₋, 1)` and `I_q(s_q) = γ`. -/
lemma sq_spec {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    sq α γ ∈ Set.Ioo (wm α) 1 ∧ Iq α (sq α γ) = γ ∧
      ∀ s ∈ Set.Ioo (wm α) 1, -(1 / 2) * log (cs α s) ≤ Iq α s := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hrpow : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
  have hwm_pos : 0 < wm α := by
    rw [wm, hrpow]
    exact sq_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hsα))
  have hwm_lt1 : wm α < 1 := by
    rw [wm, hrpow]
    have h1 : 0 < 1 - (√α)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hsα)
    have h2 : 1 - (√α)⁻¹ < 1 := by linarith [inv_pos.2 (by linarith : 0 < √α)]
    nlinarith
  have hvgam_sq : vgam γ ^ 2 = 1 - exp (-2 * γ) := by
    rw [vgam, sq_sqrt (sub_nonneg.2 (exp_le_one_iff.2 (by linarith)))]
  have hvgam_lt1 : vgam γ ^ 2 < 1 := by
    rw [hvgam_sq]; linarith [exp_pos (-2 * γ)]
  have hIrate_nonneg : ∀ y > 0, 0 ≤ Irate α y := fun y hy => by
    rw [Irate]
    have := log_le_sub_one_of_pos hy
    nlinarith
  -- Show `sq α γ ∈ Ioo (wm α) 1` and `Iq α (sq α γ) ≤ γ`
  let S : Set ℝ := {s ∈ Set.Ioo (wm α) 1 | Iq α s ≤ γ}
  have hS_bdd : BddBelow S := ⟨wm α, fun s hs => hs.1.1.le⟩
  have hS_ne : S.Nonempty := by
    have hlim : Tendsto (fun s : ℝ => Irate α s) (𝓝 1) (𝓝 0) := by
      have h0 : Irate α 1 = 0 := by simp [Irate]
      rw [← h0]
      exact (ContinuousAt.mul continuousAt_const ((continuousAt_id.sub continuousAt_const).sub
        (continuousAt_log one_ne_zero)))
    have hlt := (tendsto_order.1 hlim).2 γ hγ
    rw [Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ, hδ_lt⟩ := hlt
    let ystar := 1 - α ^ (-(1 / 2 : ℝ))
    have hystar_lt1 : ystar < 1 := by dsimp only [ystar]; rw [hrpow]; linarith [inv_pos.2 (by linarith : 0 < √α)]
    let s0 := max ((1 + max (wm α) ystar) / 2) (1 - δ / 2)
    have hs0_wm : wm α < s0 := lt_of_lt_of_le (by linarith [le_max_left (wm α) ystar, hwm_lt1, hystar_lt1]) (le_max_left _ _)
    have hs0_ystar : ystar ≤ s0 := le_trans (by linarith [le_max_right (wm α) ystar, hwm_lt1, hystar_lt1]) (le_max_left _ _)
    have hs0_lt1 : s0 < 1 := max_lt (by linarith [max_lt hwm_lt1 hystar_lt1]) (by linarith)
    have hs0_dist : dist s0 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right ((1 + max (wm α) ystar) / 2) (1 - δ / 2)]
    have htw := (thm_twophase hα ⟨hs0_wm, hs0_lt1⟩).2.1
    have hrr := lem_rootrep hα ⟨hs0_wm, hs0_lt1⟩
    have hcs1 : cs α s0 = 1 := by linarith [hrr.2.2.2.2.2.1.2 hs0_ystar]
    have hIq_s0 : Iq α s0 = Irate α s0 := by
      rw [htw, hcs1, max_eq_left hs0_ystar]
      simp [Ccos]
    exact ⟨s0, ⟨hs0_wm, hs0_lt1⟩, by rw [hIq_s0]; exact (hδ_lt hs0_dist).le⟩
  have hIq_ge_Ccos : ∀ s ∈ Set.Ioo (wm α) 1, -(1 / 2) * log (cs α s) ≤ Iq α s := fun s hs => by
    have htw := (thm_twophase hα hs).2.1
    have hrr := lem_rootrep hα hs
    have hcs_pos : 0 < cs α s := hrr.1
    have hcs_le : cs α s ≤ 1 := hrr.2.1
    have hmax_pos : 0 < max s (1 - α ^ (-(1 / 2 : ℝ))) := lt_of_lt_of_le (lt_trans hwm_pos hs.1) (le_max_left _ _)
    have hC : Ccos (√(1 - cs α s)) = -(1 / 2) * log (cs α s) := by
      rw [Ccos, sq_sqrt (by linarith)]; ring_nf
    linarith [htw, hC, hIrate_nonneg _ hmax_pos]
  have hue_pos : 0 < ue α := by rw [ue]; positivity
  have hzu_ue : zu α (ue α) = wm α := by
    rw [zu, ue, wm, hrpow]
    have h1 : √α - 1 ≠ 0 := by linarith
    have h2 : √α ≠ 0 := by linarith
    field_simp [h1, h2, hα0.ne']
    nlinarith [hsqα]
  -- Lower bound on `sq α γ`: for `s` close to `wm α`, `cs α s ≤ α * ue α * (s - wm α)` is tiny so `Iq α s > γ`
  have hsq_gt_wm : wm α < sq α γ := by
    let δ := min (exp (-2 * (γ + 1)) / (α * ue α)) ((1 - α ^ (-(1 / 2 : ℝ))) - wm α)
    have hystar_gt_wm : wm α < 1 - α ^ (-(1 / 2 : ℝ)) := by
      rw [wm, hrpow]
      have h1 : 0 < 1 - (√α)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hsα)
      have h2 : 1 - (√α)⁻¹ < 1 := by linarith [inv_pos.2 (by linarith : 0 < √α)]
      nlinarith
    have hδ_pos : 0 < δ := lt_min (by positivity) (sub_pos.2 hystar_gt_wm)
    have hle : wm α + δ ≤ sq α γ := by
      refine le_csInf hS_ne fun s hs => ?_
      by_contra hlt; push Not at hlt
      have hs_lt_ystar : s < 1 - α ^ (-(1 / 2 : ℝ)) := by linarith [min_le_right (exp (-2 * (γ + 1)) / (α * ue α)) ((1 - α ^ (-(1 / 2 : ℝ))) - wm α)]
      have hus_eq : us α s = ue α := by
        rw [us]
        apply min_eq_left
        have hs_pos : 0 < s := lt_trans hwm_pos hs.1.1
        rw [ue, le_sub_iff_add_le, le_div_iff₀ hs_pos]
        have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
        rw [h1]
        have h2 : s < (√α - 1) / √α := by
          rw [hrpow] at hs_lt_ystar
          have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
          linarith
        have h3 : s * √α < √α - 1 := (lt_div_iff₀ (by linarith : 0 < √α)).1 h2
        have h4 : √α / (√α - 1) * s < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one (by linarith : 0 < √α - 1)]; linarith
        linarith
      have hcs_eq : cs α s = α * ue α * (s - wm α) := by rw [cs, hus_eq, hzu_ue]
      have hcs_lt : cs α s < exp (-2 * (γ + 1)) := by
        rw [hcs_eq]
        have hswm : s - wm α < exp (-2 * (γ + 1)) / (α * ue α) := by
          linarith [min_le_left (exp (-2 * (γ + 1)) / (α * ue α)) ((1 - α ^ (-(1 / 2 : ℝ))) - wm α)]
        exact (lt_div_iff₀' (mul_pos hα0 hue_pos)).1 hswm
      have hcs_pos : 0 < cs α s := (lem_rootrep hα hs.1).1
      have hlog : log (cs α s) < -2 * (γ + 1) := by
        rw [← log_exp (-2 * (γ + 1))]; exact log_lt_log hcs_pos hcs_lt
      have hIq_ge := hIq_ge_Ccos s hs.1
      linarith [hs.2]
    linarith
  have hsq_lt1 : sq α γ < 1 := by
    obtain ⟨s0, hs0⟩ := hS_ne
    exact lt_of_le_of_lt (csInf_le hS_bdd hs0) hs0.1.2
  have hsq_mem : sq α γ ∈ Set.Ioo (wm α) 1 := ⟨hsq_gt_wm, hsq_lt1⟩
  -- Continuity of `Iq α` on `Ioo (wm α) 1` implies `Iq α (sq α γ) ≤ γ`
  have hIq_cont : ContinuousOn (Iq α) (Set.Ioo (wm α) 1) := by
    have hcont_cs : ContinuousOn (cs α) (Set.Ioo (wm α) 1) := by
      have hus_cont : ContinuousOn (us α) (Set.Ioo (wm α) 1) :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ => ue α) (Set.Ioo (wm α) 1)).inf
          (((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (wm α) 1)).div
            continuousOn_id fun s hs => (lt_trans hwm_pos hs.1).ne').sub continuousOn_const)
      have hzu_cont : ContinuousOn (fun s => zu α (us α s)) (Set.Ioo (wm α) 1) := by
        have hpos : ∀ s ∈ Set.Ioo (wm α) 1, 0 < us α s := fun s hs => by
          rw [us]; exact lt_min hue_pos (sub_pos.2 ((one_lt_div (lt_trans hwm_pos hs.1)).2 hs.2))
        refine ContinuousOn.sub ?_ ?_
        · exact continuousOn_const.div (continuousOn_const.add hus_cont) fun s hs => (by linarith [hpos s hs] : 1 + us α s ≠ 0)
        · exact continuousOn_const.div (continuousOn_const.mul hus_cont) fun s hs => (mul_pos hα0 (hpos s hs)).ne'
      exact (continuousOn_const.mul hus_cont).mul (continuousOn_id.sub hzu_cont)
    have hcont_rhs : ContinuousOn (fun s => -(1 / 2) * log (cs α s) + Irate α (max s (1 - α ^ (-(1 / 2 : ℝ))))) (Set.Ioo (wm α) 1) := by
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.mul (hcont_cs.log fun s hs => (lem_rootrep hα hs).1.ne')
      · have hmax_cont : ContinuousOn (fun s => max s (1 - α ^ (-(1 / 2 : ℝ)))) (Set.Ioo (wm α) 1) :=
          continuousOn_id.sup continuousOn_const
        have hmax_pos : ∀ s ∈ Set.Ioo (wm α) 1, 0 < max s (1 - α ^ (-(1 / 2 : ℝ))) := fun s hs =>
          lt_of_lt_of_le (lt_trans hwm_pos hs.1) (le_max_left _ _)
        exact continuousOn_const.mul ((hmax_cont.sub continuousOn_const).sub (hmax_cont.log fun s hs => (hmax_pos s hs).ne'))
    refine hcont_rhs.congr fun s hs => ?_
    have htw := (thm_twophase hα hs).2.1
    have hcs_le := (lem_rootrep hα hs).2.1
    rw [htw, Ccos, sq_sqrt (by linarith)]; ring_nf
  have hIq_sq_le : Iq α (sq α γ) ≤ γ := by
    by_contra hgt; push Not at hgt
    have hopen := hIq_cont.continuousAt (isOpen_Ioo.mem_nhds hsq_mem)
    have hev := (tendsto_order.1 hopen).1 γ hgt
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_gt⟩ := hev
    obtain ⟨s, hs, hs_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ
    change s < sq α γ + δ at hs_lt
    have hs_ge : sq α γ ≤ s := csInf_le hS_bdd hs
    have hdist : dist s (sq α γ) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    linarith [hδ_gt hdist, hs.2]
  have hIq_sq_ge : γ ≤ Iq α (sq α γ) := by
    by_contra hlt; push Not at hlt
    have hopen := hIq_cont.continuousAt (isOpen_Ioo.mem_nhds hsq_mem)
    have hev := (tendsto_order.1 hopen).2 γ hlt
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_lt⟩ := hev
    set s1 := max (sq α γ - δ / 2) ((wm α + sq α γ) / 2) with hs1
    have hs1_lt : s1 < sq α γ := max_lt (by linarith) (by linarith [hsq_mem.1])
    have hs1_gt : wm α < s1 := lt_of_lt_of_le (by linarith [hsq_mem.1]) (le_max_right _ _)
    have hdist : dist s1 (sq α γ) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_left (sq α γ - δ / 2) ((wm α + sq α γ) / 2)]
    have hmem : s1 ∈ S := ⟨⟨hs1_gt, by linarith [hsq_mem.2]⟩, (hδ_lt hdist).le⟩
    have := csInf_le hS_bdd hmem
    change sq α γ ≤ s1 at this
    linarith
  exact ⟨hsq_mem, le_antisymm hIq_sq_le hIq_sq_ge, hIq_ge_Ccos⟩

/-! ### The optimal parameters -/

lemma B0star_eq (α γ : ℝ) : B0star α γ = 1 - cs α (sq α γ) := rfl

/-- The facts about the optimum used in Steps 3–4. With `s = s_q`, `B = B₀*`, `t* = u_s/(2c_s)` and
`(c*, w*) = (√B/(1 + u_s), c_s/(1 + u_s))`: `c*² + w* = s`, `κ* = 2t*√s`, `αR_in(c*,w*) − D(B) = γ`, and
`e^{−2γ} < 1 − B`. -/
lemma hier_opt {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    let s := sq α γ
    let B := B0star α γ
    let t := us α s / (2 * cs α s)
    let c0 := √B / (1 + 2 * t * (1 - B))
    let w0 := (1 - B) / (1 + 2 * t * (1 - B))
    0 ≤ B ∧ B < 1 ∧ 0 < t ∧ 0 < kstar α γ ∧ kstar α γ = 2 * t * √s ∧ c0 ^ 2 + w0 = s ∧ 0 < w0 ∧
      α * Rin B c0 w0 - Dcost B = γ ∧ exp (-2 * γ) < 1 - B := by
  intro s B t c0 w0
  have hα0 : 0 < α := by linarith
  obtain ⟨hs, hIq, -⟩ := sq_spec hα hγ
  have hrr := lem_rootrep hα hs
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hs0 : 0 < s := lt_trans (by
    rw [wm]; have : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
    rw [this]; exact sq_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hsα))) hs.1
  set u := us α s with hu_def
  set c := cs α s with hc_def
  have hc_pos : 0 < c := hrr.1
  have hc_le : c ≤ 1 := hrr.2.1
  have hB : B = 1 - c := rfl
  have hue : 0 < ue α := by rw [ue]; exact div_pos one_pos (by linarith)
  have hu : 0 < u := lt_min hue (sub_pos.2 ((one_lt_div hs0).2 hs.2))
  have hc_eq : c = α * u * (s - zu α u) := rfl
  have hsz : 0 < s - zu α u := by
    have : 0 < α * u * (s - zu α u) := hc_eq ▸ hc_pos
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  have h1u : 0 < 1 + u := by linarith
  -- `1 + cu = s(1+u)²`
  have hkey : 1 + c * u = s * (1 + u) ^ 2 := by
    have hc' : c = 1 + α * u * s - α * u / (1 + u) := by
      rw [hc_eq, zu]; field_simp; ring
    have e : 1 + c * u = 1 + u + α * u ^ 2 * s - α * u ^ 2 / (1 + u) := by
      rw [hc']; field_simp; ring
    rcases min_choice (ue α) (1 / s - 1) with h | h
    · have hu' : u = ue α := h
      have hαu : α * u ^ 2 = (1 + u) ^ 2 := by
        rw [hu', ue]; field_simp [(by linarith : √α - 1 ≠ 0)]; nlinarith [hsqα]
      have e2 : α * u ^ 2 * s = (1 + u) ^ 2 * s := by rw [hαu]
      rw [e, e2, hαu]; field_simp; ring
    · have hu' : u = 1 / s - 1 := h
      have h1us : 1 + u = 1 / s := by rw [hu']; ring
      rw [e, h1us]; field_simp; ring
  have h1B : 1 - B = c := by rw [hB]; ring
  have ht : 0 < t := div_pos hu (by positivity)
  have h2t : 2 * t * (1 - B) = u := by
    rw [h1B]; simp only [t]; rw [← hu_def, ← hc_def]; field_simp
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hB1 : B < 1 := by rw [hB]; linarith
  -- `c0² + w0 = s`
  have hcw : c0 ^ 2 + w0 = s := by
    simp only [c0, w0]; rw [h2t, div_pow, sq_sqrt hB0, h1B, hB]
    field_simp; nlinarith [hkey]
  have hw0 : 0 < w0 := by simp only [w0]; rw [h2t, h1B]; positivity
  -- `κ* = 2t*√s`
  have hk : kstar α γ = 2 * t * √s := by
    rw [kstar]; simp only [t]; change √s / (α * (s - zu α u)) = 2 * (u / (2 * c)) * √s
    rw [hc_eq]; field_simp
  have hkpos : 0 < kstar α γ := by rw [hk]; have := sqrt_pos.2 hs0; positivity
  -- `αR_in(c0,w0) − D(B) = γ`
  have hRopt := Rin_opt (s := s) hB0 hB1 ht.le
  have hzero : t * ((√B / (1 + 2 * t * (1 - B))) ^ 2 + (1 - B) / (1 + 2 * t * (1 - B)) - s) = 0 := by
    have : (√B / (1 + 2 * t * (1 - B))) ^ 2 + (1 - B) / (1 + 2 * t * (1 - B)) = s := hcw
    rw [this, sub_self, mul_zero]
  rw [hzero, add_zero] at hRopt
  change Rin B c0 w0 = ihf B s t at hRopt
  have hKroot : Kroot α s B = γ := by rw [← hIq]; exact hrr.2.2.2.1
  have hle : α * Rin B c0 w0 - Dcost B ≤ γ := by
    rw [hRopt, ← hKroot, Kroot]
    have := ihf_le_Ih hB0 hB1 hs0 ht.le (s := s)
    nlinarith
  have hge : γ ≤ α * Rin B c0 w0 - Dcost B := by
    rw [← hKroot, Kroot]
    have := Ih_le_Rin hB0 hB1 hw0 hcw.le
    nlinarith
  -- `e^{−2γ} < 1 − B`, from `I_q(s) = ½(a(u) − log c)` with `a(u) > 0`
  have hIq_form : Iq α s = (1 / 2) * (Au α u - log (s - zu α u)) := hrr.2.2.2.2.1
  have hlogc : log c = log (α * u) + log (s - zu α u) := by
    rw [hc_eq, log_mul (by positivity) hsz.ne']
  have ha : 0 < log (1 + u) - u / (1 + u) := by
    have := log_lt_sub_one_of_pos (inv_pos.2 h1u) (by
      intro h; have : 1 + u = 1 := by rw [← inv_inv (1 + u), h, inv_one]
      linarith)
    rw [log_inv] at this
    have e : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
    linarith
  have hγc : -(1 / 2) * log c < γ := by
    rw [← hIq, hIq_form, Au, hlogc]
    have : 0 < α * (log (1 + u) - u / (1 + u)) := mul_pos hα0 ha
    have e : α * (log (1 + u) - u / (1 + u)) = α * log (1 + u) - α * u / (1 + u) := by ring
    linarith
  have hexp : exp (-2 * γ) < c := by
    rw [← exp_log hc_pos]; exact exp_lt_exp.2 (by linarith)
  exact ⟨hB0, hB1, ht, hkpos, hk, hcw, hw0, le_antisymm hle hge, by rw [h1B]; exact hexp⟩

/-- Cauchy–Schwarz in the plane: `a₁b₁ + √a₂√b₂ ≤ √(a₁² + a₂)√(b₁² + b₂)`. -/
lemma cs_plane {a1 a2 b1 b2 : ℝ} (ha : 0 ≤ a2) (hb : 0 ≤ b2) :
    a1 * b1 + √a2 * √b2 ≤ √(a1 ^ 2 + a2) * √(b1 ^ 2 + b2) := by
  have h2 : (a1 * b1 + √a2 * √b2) ^ 2 ≤ (a1 ^ 2 + a2) * (b1 ^ 2 + b2) := by
    have ha2 := sq_sqrt ha
    have hb2 := sq_sqrt hb
    nlinarith [sq_nonneg (a1 * √b2 - √a2 * b1)]
  calc a1 * b1 + √a2 * √b2 ≤ |a1 * b1 + √a2 * √b2| := le_abs_self _
    _ = √((a1 * b1 + √a2 * √b2) ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √((a1 ^ 2 + a2) * (b1 ^ 2 + b2)) := sqrt_le_sqrt h2
    _ = _ := sqrt_mul (by positivity) _

/-- **Step 4, lower bound**: `𝖯(A₀, τ², B₀*, κ*) ≥ √s_q` for all `A₀ ≥ 0`, `τ² > 0`. -/
lemma Pform_opt_ge {α γ A0 τ2 : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hA0 : 0 ≤ A0) (hτ : 0 < τ2) :
    √(sq α γ) ≤ Pform α γ A0 τ2 (B0star α γ) (kstar α γ) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hB0, hB1, ht, hk, hkeq, hcw, hw0, hR, -⟩ := hier_opt hα hγ
  set s := sq α γ
  set B := B0star α γ
  set κ := kstar α γ
  set t := us α s / (2 * cs α s)
  set c0 := √B / (1 + 2 * t * (1 - B))
  set w0 := (1 - B) / (1 + 2 * t * (1 - B))
  have hs0 : 0 < s := by rw [← hcw]; positivity
  set x := √s with hx
  have hxpos : 0 < x := sqrt_pos.2 hs0
  have hx2 : x ^ 2 = s := sq_sqrt hs0.le
  have hJin : x + (γ + Dcost B) / (α * κ) ≤ Jin B κ := by
    refine Jin_ge hB1 fun c w hw => ?_
    have htan : Rin B c0 w0 - 2 * t * (c0 * c + √w0 * √w - c0 ^ 2 - w0) ≤ Rin B c w :=
      Rin_tangent hB0 hB1 ht.le hw
    have hcs := cs_plane (a1 := c0) (b1 := c) hw0.le hw.le
    rw [hcw] at hcs
    set X := √(c ^ 2 + w)
    have hX : 0 ≤ X := sqrt_nonneg _
    have hRin : Rin B c0 w0 - 2 * t * x * (X - x) ≤ Rin B c w := by
      have : 2 * t * (c0 * c + √w0 * √w - c0 ^ 2 - w0) ≤ 2 * t * x * (X - x) := by
        have e : c0 ^ 2 + w0 = x ^ 2 := by rw [hx2, hcw]
        nlinarith
      linarith
    have hγD : γ + Dcost B = α * Rin B c0 w0 := by linarith
    rw [hγD, hkeq]
    have key : X + Rin B c w / (2 * t * x) - (x + α * Rin B c0 w0 / (α * (2 * t * x))) =
        (Rin B c w - (Rin B c0 w0 - 2 * t * x * (X - x))) / (2 * t * x) := by
      field_simp; ring
    have : 0 ≤ (Rin B c w - (Rin B c0 w0 - 2 * t * x * (X - x))) / (2 * t * x) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have := Pform_ge (γ := γ) hα0 hk hτ hA0 hB1
  linarith

/-- **Step 4, attainment**: `𝖯(A₀*, τ², B₀*, κ*) ≤ √s_q` for `τ² ≥ τ²_min`, and `τ²_min > 0`. -/
lemma Pform_opt_le {α γ τ2 : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hτ : tau2min α γ ≤ τ2) :
    0 < tau2min α γ ∧ Pform α γ (A0star α γ) τ2 (B0star α γ) (kstar α γ) ≤ √(sq α γ) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hB0, hB1, ht, hk, hkeq, hcw, hw0, hR, hexp⟩ := hier_opt hα hγ
  set s := sq α γ
  set B := B0star α γ
  set κ := kstar α γ
  set t := us α s / (2 * cs α s)
  set c0 := √B / (1 + 2 * t * (1 - B))
  set w0 := (1 - B) / (1 + 2 * t * (1 - B))
  have h1B : 0 < 1 - B := by linarith
  have hnum : 0 < (1 - B) * exp (2 * γ) - 1 := by
    have : exp (-2 * γ) * exp (2 * γ) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (2 * γ)]
  have htm : 0 < tau2min α γ := by rw [tau2min]; positivity
  have hτpos : 0 < τ2 := lt_of_lt_of_le htm hτ
  refine ⟨htm, ?_⟩
  have hJin : Jin B κ ≤ √s + Rin B c0 w0 / κ := by
    have := Jin_le (c := c0) hB1 hk hw0 (B := B); rwa [hcw] at this
  -- `𝖩_t` at `v = √B`
  have hsB : √B ^ 2 = B := sq_sqrt hB0
  have hvg : √B ≤ vgam γ := by
    rw [vgam]; exact sqrt_le_sqrt (by linarith)
  have hρ : 2 * γ + log (1 - √B ^ 2) ≤ log (1 + α * κ ^ 2 * (1 - √B ^ 2) * τ2) := by
    rw [hsB]
    have hge : (1 - B) * exp (2 * γ) ≤ 1 + α * κ ^ 2 * (1 - B) * τ2 := by
      have h1 : α * κ ^ 2 * (1 - B) * tau2min α γ = (1 - B) * exp (2 * γ) - 1 := by
        have : tau2min α γ = ((1 - B) * exp (2 * γ) - 1) / (α * κ ^ 2 * (1 - B)) := rfl
        rw [this]; field_simp
      have h2 : α * κ ^ 2 * (1 - B) * tau2min α γ ≤ α * κ ^ 2 * (1 - B) * τ2 :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      linarith
    calc 2 * γ + log (1 - B) = log ((1 - B) * exp (2 * γ)) := by
          rw [log_mul h1B.ne' (exp_pos _).ne', log_exp]; ring
      _ ≤ _ := log_le_log (by positivity) hge
  have hJt := Jt_ge (γ := γ) hα0 hk hτpos hB0 hB1 (sqrt_nonneg B) hvg (by rw [hsB]; exact hB1) hρ
  have hA0 : (√B) ^ 2 / (α * κ ^ 2 * (1 - B) ^ 2) = A0star α γ := by rw [hsB]; rfl
  rw [hA0, hsB] at hJt
  have hD : B / (2 * (1 - B)) + (1 / 2) * log (1 - B) = Dcost B := rfl
  have hγD : γ + Dcost B = α * Rin B c0 w0 := by linarith
  have hfrac : Rin B c0 w0 / κ = (γ + Dcost B) / (α * κ) := by
    rw [hγD]; field_simp
  rw [Pform]
  have e : γ + B / (2 * (1 - B)) + (1 / 2) * log (1 - B) = γ + Dcost B := by rw [← hD]; ring
  rw [e] at hJt
  linarith

/-- `c(u) = 1 + αus − αu/(1+u) ≥ e^{−2γ}` at `s = s_q`. -/
lemma cU_ge_exp {α γ u : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hu : 0 ≤ u) :
    exp (-2 * γ) ≤ 1 + α * u * sq α γ - α * u / (1 + u) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hs, hIq, -⟩ := sq_spec hα hγ
  set s := sq α γ
  have hrr := lem_rootrep hα hs
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hrpow : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
  have hs0 : 0 < s := lt_trans (by
    rw [wm, hrpow]; exact sq_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hsα))) hs.1
  have hss : √s ^ 2 = s := sq_sqrt hs0.le
  have hG : 0 < 1 - α * (1 - √s) ^ 2 := by
    have hlt1 : √s < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt hs0.le hs.2
    have hlo : 1 - (√α)⁻¹ < √s := by
      have hnn : 0 ≤ 1 - (√α)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hsα]
      have hwm' : wm α = (1 - (√α)⁻¹) ^ 2 := by rw [wm, hrpow]
      have hlt := sqrt_lt_sqrt (sq_nonneg _) (hwm' ▸ hs.1)
      rwa [sqrt_sq hnn] at hlt
    have h2 : 1 - √s < (√α)⁻¹ := by linarith
    have h3 : (1 - √s) ^ 2 < ((√α)⁻¹) ^ 2 := sq_lt_sq' (by linarith [inv_pos.2 (by linarith : 0 < √α)]) h2
    rw [inv_pow, hsqα] at h3
    have := mul_lt_mul_of_pos_left h3 hα0
    rw [mul_inv_cancel₀ hα0.ne'] at this
    linarith
  have hGe : exp (-2 * γ) ≤ 1 - α * (1 - √s) ^ 2 := by
    have h := hrr.2.2.2.2.2.2.1
    rw [hIq] at h
    rw [← exp_log hG]; exact exp_le_exp.2 (by linarith)
  have hid : 1 + α * u * s - α * u / (1 + u) =
      1 - α * (1 - √s) ^ 2 + α * (√s * (1 + u) - 1) ^ 2 / (1 + u) := by
    obtain ⟨r, hr⟩ : ∃ r, r = √s := ⟨_, rfl⟩
    rw [← hr]
    have hsr : s = r ^ 2 := by rw [hr, hss]
    rw [hsr]
    have : 1 + u ≠ 0 := by linarith
    field_simp; ring
  rw [hid]
  have : 0 ≤ α * (√s * (1 + u) - 1) ^ 2 / (1 + u) := by positivity
  linarith

/-- `α ihf_t(s;B) = ½(a(u) + q − qc(u))` with `u = 2t(1−B)`, `q = 1/(1−B)`. -/
lemma alpha_ihf_eq {α B s t : ℝ} (hB : B < 1) (ht : 0 ≤ t) :
    α * ihf B s t = (1 / 2) * (α * (log (1 + 2 * t * (1 - B)) - 2 * t * (1 - B) / (1 + 2 * t * (1 - B))) +
      1 / (1 - B) - (1 + α * (2 * t * (1 - B)) * s - α * (2 * t * (1 - B)) / (1 + 2 * t * (1 - B))) / (1 - B)) := by
  have h1B : 0 < 1 - B := by linarith
  have hD : 0 < 1 + 2 * t * (1 - B) := by positivity
  rw [ihf]; field_simp; ring

/-- **Step 3, `B₀ > v_γ²`**: `α I_h(s_q;B) ≤ v_γ²/(2(1−B))` when `1 − B ≤ e^{−2γ}`. -/
lemma alpha_Ih_le {α γ B : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hB1 : B < 1) (hB : 1 - B ≤ exp (-2 * γ)) :
    α * Ih (sq α γ) B ≤ (1 - exp (-2 * γ)) / (2 * (1 - B)) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hs, hIq, -⟩ := sq_spec hα hγ
  set s := sq α γ
  have hrr := lem_rootrep hα hs
  have h1B : 0 < 1 - B := by linarith
  have he : 0 < exp (-2 * γ) := exp_pos _
  have he1 : exp (-2 * γ) < 1 := exp_lt_one_iff.2 (by linarith)
  have hB0 : 0 ≤ B := by linarith
  have hs0 : 0 < s := by
    have : 0 < wm α := by
      have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
      rw [wm, rpow_neg hα0.le, ← sqrt_eq_rpow]; exact sq_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hsα))
    exact lt_trans this hs.1
  set B' := 1 - exp (-2 * γ) with hB'
  have hB'0 : 0 ≤ B' := by linarith
  have hB'1 : B' < 1 := by linarith
  have h1B' : 1 - B' = exp (-2 * γ) := by rw [hB']; ring
  have hKB' : Kroot α s B' ≤ γ := by
    rw [← hIq, ← hrr.2.2.2.1]; exact hrr.2.2.1.2 ⟨B', ⟨hB'0, hB'1⟩, rfl⟩
  have hDB' : Dcost B' = (exp (2 * γ) - 1) / 2 - γ := by
    have hee : exp (-2 * γ) * exp (2 * γ) = 1 := by rw [← exp_add]; simp
    rw [Dcost, h1B', log_exp]
    have : B' / (2 * exp (-2 * γ)) = (exp (2 * γ) - 1) / 2 := by
      rw [div_eq_iff (by positivity), hB']; linear_combination -hee
    rw [this]; ring
  rw [Ih_eq, mul_comm]
  have hne : (ihf B s '' Ici 0).Nonempty := ⟨_, 0, self_mem_Ici, rfl⟩
  rw [← le_div_iff₀ hα0]
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [le_div_iff₀ hα0, mul_comm]
  have ht0 : 0 ≤ t := mem_Ici.1 ht
  set u := 2 * t * (1 - B) with hu
  have hu0 : 0 ≤ u := by positivity
  set t' := u / (2 * (1 - B')) with ht'
  have ht'0 : 0 ≤ t' := by positivity
  have hu' : 2 * t' * (1 - B') = u := by rw [ht']; field_simp
  have h1 := alpha_ihf_eq (α := α) (s := s) hB1 ht0
  have h2 := alpha_ihf_eq (α := α) (s := s) hB'1 ht'0
  rw [← hu] at h1
  rw [hu'] at h2
  have hK : α * ihf B' s t' - Dcost B' ≤ γ := by
    have := ihf_le_Ih hB'0 hB'1 hs0 ht'0 (s := s)
    have hK' : Kroot α s B' = α * Ih s B' - Dcost B' := rfl
    nlinarith
  set a := α * (log (1 + u) - u / (1 + u))
  set cc := 1 + α * u * s - α * u / (1 + u) with hcc
  have hcc_ge : exp (-2 * γ) ≤ cc := cU_ge_exp hα hγ hu0
  rw [h2, hDB', h1B'] at hK
  have hq : exp (2 * γ) ≤ 1 / (1 - B) := by
    rw [le_div_iff₀ h1B]
    have hee : exp (2 * γ) * exp (-2 * γ) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (2 * γ)]
  have hee : exp (2 * γ) * exp (-2 * γ) = 1 := by rw [← exp_add]; simp
  have hinv : 1 / exp (-2 * γ) = exp (2 * γ) := by rw [one_div, ← exp_neg]; congr 1; ring
  have hdiv : cc / exp (-2 * γ) = exp (2 * γ) * cc := by
    rw [div_eq_iff (by positivity)]; linear_combination (-cc) * hee
  rw [hinv, hdiv] at hK
  -- from hK: a + 1 − e^{2γ} cc ≤ 0
  have hA : a ≤ exp (2 * γ) * (cc - exp (-2 * γ)) := by
    have e : exp (2 * γ) * (cc - exp (-2 * γ)) = exp (2 * γ) * cc - 1 := by linear_combination -hee
    rw [e]; linarith
  have hA' : a ≤ 1 / (1 - B) * (cc - exp (-2 * γ)) :=
    le_trans hA (mul_le_mul_of_nonneg_right hq (by linarith))
  rw [h1]
  have e1 : (1 - exp (-2 * γ)) / (2 * (1 - B)) = (1 / 2) * (1 / (1 - B) - exp (-2 * γ) * (1 / (1 - B))) := by
    field_simp
  have e2 : cc / (1 - B) = 1 / (1 - B) * cc := by ring
  rw [e1, e2]
  nlinarith

/-- **Step 3**: `inf_{A₀,τ²} 𝖯(A₀,τ²,B,κ) ≤ √s_q` for every `κ > 0`, `B ∈ [0,1)`. -/
lemma Pinf_le {α γ B κ : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hκ : 0 < κ) (hB : B ∈ Ico (0 : ℝ) 1) :
    Pinf α γ B κ ≤ √(sq α γ) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hB0, hB1⟩ := hB
  have h1B : 0 < 1 - B := by linarith
  obtain ⟨hs, hIq, -⟩ := sq_spec hα hγ
  set s := sq α γ
  have hrr := lem_rootrep hα hs
  have hs0 : 0 < s := by
    have : 0 < wm α := by
      have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
      rw [wm, rpow_neg hα0.le, ← sqrt_eq_rpow]; exact sq_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hsα))
    exact lt_trans this hs.1
  -- a point `(c1, w1)` with `c1² + w1 = s` and `R_in = ihf ≤ I_h`
  set φ : ℝ → ℝ := fun u => B / (1 + u) ^ 2 + (1 - B) / (1 + u) with hφ
  have hφc : ContinuousOn φ (Icc 0 (1 / s)) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun u hu =>
        pow_ne_zero 2 (by nlinarith [hu.1] : (0:ℝ) < 1 + u).ne'
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu =>
        (by nlinarith [hu.1] : (0:ℝ) < 1 + u).ne'
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφs : φ (1 / s) ≤ s := by
    simp only [φ]
    have h1 : 0 < 1 + 1 / s := by positivity
    have hle : B / (1 + 1 / s) ^ 2 ≤ B / (1 + 1 / s) := by
      apply div_le_div_of_nonneg_left hB0 h1
      nlinarith [one_div_pos.2 hs0]
    have : B / (1 + 1 / s) + (1 - B) / (1 + 1 / s) = s / (s + 1) := by field_simp; ring
    have h2 : s / (s + 1) ≤ s := div_le_self hs0.le (by linarith)
    linarith
  obtain ⟨u, hu, hφu⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 1 / s) hφc
    ⟨hφs, by rw [hφ0]; exact hs.2.le⟩
  have hu0 : 0 ≤ u := hu.1
  set t := u / (2 * (1 - B))
  have ht : 0 ≤ t := by positivity
  have h2t : 2 * t * (1 - B) = u := by simp only [t]; field_simp
  set c1 := √B / (1 + 2 * t * (1 - B))
  set w1 := (1 - B) / (1 + 2 * t * (1 - B))
  have hw1 : 0 < w1 := by simp only [w1]; rw [h2t]; positivity
  have hcw1 : c1 ^ 2 + w1 = s := by
    simp only [c1, w1]; rw [h2t, div_pow, sq_sqrt hB0]; exact hφu
  have hRopt := Rin_opt (s := s) hB0 hB1 ht
  have hzero : t * ((√B / (1 + 2 * t * (1 - B))) ^ 2 + (1 - B) / (1 + 2 * t * (1 - B)) - s) = 0 := by
    have : (√B / (1 + 2 * t * (1 - B))) ^ 2 + (1 - B) / (1 + 2 * t * (1 - B)) = s := hcw1
    rw [this, sub_self, mul_zero]
  rw [hzero, add_zero] at hRopt
  change Rin B c1 w1 = ihf B s t at hRopt
  have hRIh : Rin B c1 w1 ≤ Ih s B := hRopt ▸ ihf_le_Ih hB0 hB1 hs0 ht
  have hJin : Jin B κ ≤ √s + Ih s B / κ := by
    have := Jin_le (c := c1) hB1 hκ hw1 (B := B)
    rw [hcw1] at this
    have : Rin B c1 w1 / κ ≤ Ih s B / κ := div_le_div_of_nonneg_right hRIh hκ.le
    linarith
  -- the set is bounded below
  have hbdd : BddBelow {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = Pform α γ A0 τ2 B κ} := by
    refine ⟨-(γ + Dcost B) / (α * κ), ?_⟩
    rintro _ ⟨A0, τ2, hA0, hτ, rfl⟩
    have h1 := Pform_ge (γ := γ) hα0 hκ hτ hA0 hB1
    have h2 := Jin_nonneg hB1 hκ
    rw [neg_div]; linarith
  rw [Pinf]
  by_cases hBv : B ≤ vgam γ ^ 2
  · -- `v = √B`
    have hsB : √B ^ 2 = B := sq_sqrt hB0
    have hvg : √B ≤ vgam γ := by
      have := sqrt_le_sqrt hBv; rwa [sqrt_sq (by rw [vgam]; exact sqrt_nonneg _)] at this
    set τ2 := (exp (2 * γ) + 1) / (α * κ ^ 2 * (1 - B)) with hτ2
    have hτ : 0 < τ2 := by positivity
    have hρ : 2 * γ + log (1 - √B ^ 2) ≤ log (1 + α * κ ^ 2 * (1 - √B ^ 2) * τ2) := by
      rw [hsB]
      have e : 1 + α * κ ^ 2 * (1 - B) * τ2 = 2 + exp (2 * γ) := by rw [hτ2]; field_simp; ring
      rw [e]
      have hl : log (1 - B) ≤ 0 := log_nonpos h1B.le (by linarith)
      have := log_le_log (exp_pos (2 * γ)) (by linarith [exp_pos (2 * γ)] : exp (2 * γ) ≤ 2 + exp (2 * γ))
      rw [log_exp] at this
      linarith
    have hJt := Jt_ge (γ := γ) hα0 hκ hτ hB0 hB1 (sqrt_nonneg B) hvg (by rw [hsB]; exact hB1) hρ
    rw [hsB] at hJt
    dsimp only at hJt
    refine le_trans (csInf_le hbdd ⟨B / (α * κ ^ 2 * (1 - B) ^ 2), τ2, by positivity, hτ, rfl⟩) ?_
    rw [Pform]
    have hK : Kroot α s B ≤ γ := by
      rw [← hIq, ← hrr.2.2.2.1]; exact hrr.2.2.1.2 ⟨B, ⟨hB0, hB1⟩, rfl⟩
    have hKdef : Kroot α s B = α * Ih s B - Dcost B := rfl
    have hD : B / (2 * (1 - B)) + (1 / 2) * log (1 - B) = Dcost B := rfl
    have e : γ + B / (2 * (1 - B)) + (1 / 2) * log (1 - B) = γ + Dcost B := by rw [← hD]; ring
    rw [e] at hJt
    have hfrac : Ih s B / κ - (γ + Dcost B) / (α * κ) = (Kroot α s B - γ) / (α * κ) := by
      rw [hKdef]; field_simp; ring
    have : (Kroot α s B - γ) / (α * κ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · -- `v = v_γ`
    push Not at hBv
    have hvg2 : vgam γ ^ 2 = 1 - exp (-2 * γ) := by
      rw [vgam, sq_sqrt (sub_nonneg.2 (exp_le_one_iff.2 (by linarith)))]
    have hvg1 : vgam γ ^ 2 < 1 := by rw [hvg2]; linarith [exp_pos (-2 * γ)]
    have hρ : 2 * γ + log (1 - vgam γ ^ 2) ≤ log (1 + α * κ ^ 2 * (1 - vgam γ ^ 2) * 1) := by
      rw [hvg2, sub_sub_cancel, log_exp]
      have : 0 < α * κ ^ 2 * exp (-2 * γ) * 1 := by positivity
      have := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + α * κ ^ 2 * exp (-2 * γ) * 1)
      linarith
    have hJt := Jt_ge (γ := γ) hα0 hκ one_pos hB0 hB1 (by rw [vgam]; exact sqrt_nonneg _) le_rfl hvg1 hρ
    dsimp only at hJt
    refine le_trans (csInf_le hbdd ⟨vgam γ ^ 2 / (α * κ ^ 2 * (1 - B) ^ 2), 1, by positivity, one_pos, rfl⟩) ?_
    rw [Pform]
    have hlog : (1 / 2) * log (1 - vgam γ ^ 2) = -γ := by rw [hvg2, sub_sub_cancel, log_exp]; ring
    rw [hlog] at hJt
    have hIh := alpha_Ih_le hα hγ hB1 (by rw [hvg2] at hBv; linarith)
    rw [← hvg2] at hIh
    have hfrac : Ih s B / κ = α * Ih s B / (α * κ) := by field_simp
    have h3 : α * Ih s B / (α * κ) ≤ vgam γ ^ 2 / (2 * (1 - B)) / (α * κ) :=
      div_le_div_of_nonneg_right hIh (by positivity)
    have e : γ + vgam γ ^ 2 / (2 * (1 - B)) + -γ = vgam γ ^ 2 / (2 * (1 - B)) := by ring
    rw [e] at hJt
    linarith

/-- **`thm:hiersupinf`** (the sup–inf is the limit), the variational part. For `γ > 0`:
`sup_{κ>0, B₀∈[0,1)} inf_{A₀,τ²} 𝖯 = √s_q`, the supremum attained at `(κ*, B₀*)` and the infimum at `A₀*` and every
`τ² ≥ τ²_min`; in the window `B₀* = A₀* = 0`. The identification with `lim E V₁/n` is `thm_hiersupinf_lim`. -/
theorem thm_hiersupinf {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    sSup {v | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Ico (0 : ℝ) 1 ∧ v = Pinf α γ B0 κ} = √(sq α γ) ∧
    0 < kstar α γ ∧ B0star α γ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < tau2min α γ ∧
    Pinf α γ (B0star α γ) (kstar α γ) = √(sq α γ) ∧
    (∀ τ2 ≥ tau2min α γ, Pform α γ (A0star α γ) τ2 (B0star α γ) (kstar α γ) = √(sq α γ)) ∧
    (1 - α ^ (-(1 / 2 : ℝ)) ≤ sq α γ → B0star α γ = 0 ∧ A0star α γ = 0) := by
  obtain ⟨hB0, hB1, ht, hk, -, -, -, -, -⟩ := hier_opt hα hγ
  have htm := (Pform_opt_le hα hγ (le_refl (tau2min α γ))).1
  have hPinf : Pinf α γ (B0star α γ) (kstar α γ) = √(sq α γ) := by
    refine le_antisymm (Pinf_le hα hγ hk ⟨hB0, hB1⟩) ?_
    rw [Pinf]
    refine le_csInf ⟨_, 0, 1, le_rfl, one_pos, rfl⟩ ?_
    rintro _ ⟨A0, τ2, hA0, hτ, rfl⟩
    exact Pform_opt_ge hα hγ hA0 hτ
  refine ⟨?_, hk, ⟨hB0, hB1⟩, htm, hPinf, fun τ2 hτ => ?_, fun hwin => ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨_, _, hk, ⟨hB0, hB1⟩, hPinf.symm⟩, ?_⟩
    rintro _ ⟨κ, B0, hκ, hB, rfl⟩
    exact Pinf_le hα hγ hκ hB
  · have hτpos : 0 < τ2 := lt_of_lt_of_le htm hτ
    exact le_antisymm (Pform_opt_le hα hγ hτ).2 (Pform_opt_ge hα hγ (by rw [A0star]; positivity) hτpos)
  · obtain ⟨hs, -, -⟩ := sq_spec hα hγ
    have hrr := lem_rootrep hα hs
    have hB : B0star α γ = 0 := by rw [B0star_eq]; exact hrr.2.2.2.2.2.1.2 hwin
    exact ⟨hB, by rw [A0star, hB, zero_div]⟩

/-- Strong duality for `I_h`: for `s ∈ (0,1]` there is `(c,w)`, `w > 0`, `c² + w = s`, with `R_in(c,w) ≤ I_h(s;B)`. -/
lemma dual_point {B s : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ c w : ℝ, 0 < w ∧ c ^ 2 + w = s ∧ Rin B c w ≤ Ih s B := by
  set φ : ℝ → ℝ := fun u => B / (1 + u) ^ 2 + (1 - B) / (1 + u) with hφ
  have hφc : ContinuousOn φ (Icc 0 (1 / s)) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun u hu =>
        pow_ne_zero 2 (by nlinarith [hu.1] : (0:ℝ) < 1 + u).ne'
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu =>
        (by nlinarith [hu.1] : (0:ℝ) < 1 + u).ne'
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφs : φ (1 / s) ≤ s := by
    simp only [φ]
    have h1 : 0 < 1 + 1 / s := by positivity
    have hle : B / (1 + 1 / s) ^ 2 ≤ B / (1 + 1 / s) := by
      apply div_le_div_of_nonneg_left hB0 h1
      nlinarith [one_div_pos.2 hs0]
    have : B / (1 + 1 / s) + (1 - B) / (1 + 1 / s) = s / (s + 1) := by field_simp; ring
    have h2 : s / (s + 1) ≤ s := div_le_self hs0.le (by linarith)
    linarith
  obtain ⟨u, hu, hφu⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 1 / s) hφc
    ⟨hφs, by rw [hφ0]; exact hs1⟩
  have hu0 : 0 ≤ u := hu.1
  set t := u / (2 * (1 - B))
  have ht : 0 ≤ t := by have : 0 < 1 - B := by linarith
                        positivity
  have h2t : 2 * t * (1 - B) = u := by
    have : (1 - B) ≠ 0 := by linarith
    simp only [t]; field_simp
  refine ⟨√B / (1 + 2 * t * (1 - B)), (1 - B) / (1 + 2 * t * (1 - B)), ?_, ?_, ?_⟩
  · rw [h2t]; have : 0 < 1 - B := by linarith
    positivity
  · rw [h2t, div_pow, sq_sqrt hB0]; exact hφu
  · have hcw1 : (√B / (1 + 2 * t * (1 - B))) ^ 2 + (1 - B) / (1 + 2 * t * (1 - B)) = s := by
      rw [h2t, div_pow, sq_sqrt hB0]; exact hφu
    have hRopt := Rin_opt (s := s) hB0 hB1 ht
    rw [hcw1, sub_self, mul_zero, add_zero] at hRopt
    rw [hRopt]; exact ihf_le_Ih hB0 hB1 hs0 ht

/-- **`lem:frozen`(a)** (the slope at the freezing temperature). For `y ∈ (0,1]`,
`K(y²; B₀*) ≥ γ − ακ*(y − √s_q)`; hence `I_q(y²) ≥ γ − ακ*(y − √s_q)` for `y² ∈ (w'_-, 1)`, and
`ακ*(1 − √s_q) ≥ γ`. -/
theorem lem_frozen_a {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    (∀ y, 0 < y → y ≤ 1 → γ - α * kstar α γ * (y - √(sq α γ)) ≤ Kroot α (y ^ 2) (B0star α γ)) ∧
    (∀ y, 0 < y → y ^ 2 ∈ Ioo (wm α) 1 → γ - α * kstar α γ * (y - √(sq α γ)) ≤ Iq α (y ^ 2)) ∧
    γ ≤ α * kstar α γ * (1 - √(sq α γ)) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hB0, hB1, ht, hk, hkeq, hcw, hw0, hR, -⟩ := hier_opt hα hγ
  set s := sq α γ
  set B := B0star α γ
  set κ := kstar α γ
  set t := us α s / (2 * cs α s)
  set c0 := √B / (1 + 2 * t * (1 - B))
  set w0 := (1 - B) / (1 + 2 * t * (1 - B))
  have hs0 : 0 < s := by rw [← hcw]; positivity
  have hx2 : √s ^ 2 = s := sq_sqrt hs0.le
  have hK : ∀ y, 0 < y → y ≤ 1 → γ - α * κ * (y - √s) ≤ Kroot α (y ^ 2) B := by
    intro y hy hy1
    obtain ⟨c, w, hw, hcwy, hRI⟩ := dual_point (s := y ^ 2) hB0 hB1 (by positivity) (by nlinarith)
    have htan := Rin_tangent hB0 hB1 ht.le hw (c := c) (B := B)
    have hcs := cs_plane (a1 := c0) (b1 := c) hw0.le hw.le
    rw [hcw, hcwy, sqrt_sq hy.le] at hcs
    have hRin : Rin B c0 w0 - 2 * t * √s * (y - √s) ≤ Rin B c w := by
      have e : c0 ^ 2 + w0 = √s ^ 2 := by rw [hx2, hcw]
      have : 2 * t * (c0 * c + √w0 * √w - c0 ^ 2 - w0) ≤ 2 * t * √s * (y - √s) := by nlinarith
      linarith
    have hKd : Kroot α (y ^ 2) B = α * Ih (y ^ 2) B - Dcost B := rfl
    rw [hKd, hkeq]
    nlinarith
  refine ⟨hK, fun y hy hy2 => ?_, ?_⟩
  · have hrr := lem_rootrep hα hy2
    have hle : Kroot α (y ^ 2) B ≤ Kroot α (y ^ 2) (1 - cs α (y ^ 2)) :=
      hrr.2.2.1.2 ⟨B, ⟨hB0, hB1⟩, rfl⟩
    have hy1 : y ≤ 1 := by nlinarith [hy2.2]
    rw [← hrr.2.2.2.1]
    exact le_trans (hK y hy hy1) hle
  · have h1 := hK 1 one_pos le_rfl
    have hI : Ih 1 B = 0 := by
      refine le_antisymm ?_ ?_
      · have := Ih_le_Rin (s := 1) hB0 hB1 (c := √B) (w := 1 - B) (by linarith)
          (by rw [sq_sqrt hB0]; linarith)
        refine le_trans this (le_of_eq ?_)
        have h1B : (1 - B) ≠ 0 := by linarith
        simp [Rin, div_self h1B]
      · have := ihf_le_Ih hB0 hB1 one_pos le_rfl (s := 1)
        simpa [ihf] using this
    have hD : 0 ≤ Dcost B := by
      have h1B : 0 < 1 - B := by linarith
      have hl := Real.one_sub_inv_le_log_of_pos h1B
      have e : 1 - (1 - B)⁻¹ = -(B / (1 - B)) := by field_simp; ring
      rw [Dcost]; rw [e] at hl
      have : B / (2 * (1 - B)) = (1 / 2) * (B / (1 - B)) := by field_simp
      linarith
    have hKd : Kroot α (1 ^ 2) B = α * Ih (1 ^ 2) B - Dcost B := rfl
    rw [hKd, one_pow, hI] at h1
    linarith

/-- The soft minimum at temperature `λ` of the pure code, `F_λ = −λ⁻¹ log Σ_i e^{−λ max_{|L|²=n} ⟨L, XR_i⟩}`. -/
def PureCode.softMin (γ : ℝ) (n p : ℕ → ℕ) (lam : ℝ) (j : ℕ) (x : PureCode.Ω γ n p j) : ℝ :=
  -(1 / lam) * log (∑ i, exp (-lam * V1 (shell (n j) one1) {x.2 i} 0 x.1))

/- `lem_frozen_b` is proved in `Limit/HierLim.lean`. -/

/- `thm_hiersupinf_lim` (the limit clause of `thm:hiersupinf`) is proved in `Limit/HierLim.lean`. -/

/-- **`prop:rootcond`**, the identities: below the window, with `m = 1 − c_{s_q}` the condensed fraction,
`m = B₀*` and `m_L = w'₋m/s_q = A₀*`. The condensation clause is `prop_rootcond_b` (`Limit/RootCond.lean`, proved conditional on edge inputs). -/
theorem prop_rootcond_a {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) :
    let m := 1 - cs α (sq α γ)
    m = B0star α γ ∧ wm α * m / sq α γ = A0star α γ := by
  intro m
  have hB0_eq : m = B0star α γ := rfl
  refine ⟨hB0_eq, ?_⟩
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hrpow : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
  have hsq_mem := (sq_spec hα hγ).1
  have hwm_pos : 0 < wm α := by
    rw [wm, hrpow]
    exact sq_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hsα))
  have hs_pos : 0 < sq α γ := lt_trans hwm_pos hsq_mem.1
  have hue_pos : 0 < ue α := by rw [ue]; exact one_div_pos.2 (by linarith)
  have hzu_ue : zu α (ue α) = wm α := by
    rw [zu, ue, wm, hrpow]
    have h1 : √α - 1 ≠ 0 := by linarith
    have h2 : √α ≠ 0 := by linarith
    field_simp [h1, h2, hα0.ne']
    nlinarith [hsqα]
  have hus_eq : us α (sq α γ) = ue α := by
    rw [us]
    apply min_eq_left
    rw [ue, le_sub_iff_add_le, le_div_iff₀ hs_pos]
    have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
    rw [h1]
    have h2 : sq α γ < (√α - 1) / √α := by
      rw [hrpow] at hbelow
      have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
      linarith
    have h3 : sq α γ * √α < √α - 1 := (lt_div_iff₀ (by linarith : 0 < √α)).1 h2
    have h4 : √α / (√α - 1) * sq α γ < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith : 0 < √α - 1)]; linarith
    linarith
  have h1B0 : 1 - B0star α γ = α * ue α * (sq α γ - wm α) := by
    rw [B0star, hus_eq, hzu_ue]; ring
  have hsz_pos : 0 < sq α γ - wm α := sub_pos.2 hsq_mem.1
  have hk1B0 : kstar α γ * (1 - B0star α γ) = √(sq α γ) * ue α := by
    rw [kstar, h1B0, hus_eq, hzu_ue]
    field_simp [hα0.ne', hsz_pos.ne']
  have hαwmue : α * wm α * ue α ^ 2 = 1 := by
    rw [wm, ue, hrpow]
    have h1 : √α - 1 ≠ 0 := by linarith
    have h2 : √α ≠ 0 := by linarith
    field_simp [h1, h2]
    nlinarith [hsqα]
  rw [A0star, hB0_eq]
  have hden : α * kstar α γ ^ 2 * (1 - B0star α γ) ^ 2 = α * (kstar α γ * (1 - B0star α γ)) ^ 2 := by ring
  rw [hden, hk1B0, mul_pow, sq_sqrt hs_pos.le]
  have hden_pos : 0 < α * (sq α γ * ue α ^ 2) := mul_pos hα0 (mul_pos hs_pos (sq_pos_of_pos hue_pos))
  rw [div_eq_div_iff hs_pos.ne' hden_pos.ne']
  have : B0star α γ * sq α γ = B0star α γ * sq α γ * (α * wm α * ue α ^ 2) := by rw [hαwmue, mul_one]
  rw [this]; ring

end GaussianComparison.Limit
