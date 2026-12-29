/-
Paper IV, `app:lb`, Steps 5–6: a finite set of multipliers `β` suffices on a compact set of overlaps.

**Status: proved.**
-/
import GaussianComparison.Attention.EnvPot

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

noncomputable section

namespace GaussianComparison.Attention

open Explore

/-- `inf_{Λ>0} [β²/(2Λ) + M(Λ)]`. -/
def infL (β : ℝ) (M : ℝ → ℝ) : ℝ := sInf ((fun Λ => β ^ 2 / (2 * Λ) + M Λ) '' Set.Ioi 0)

lemma infL_le {β : ℝ} {M : ℝ → ℝ} (hM : ∀ Λ > 0, 0 ≤ M Λ) {Λ : ℝ} (hΛ : 0 < Λ) : infL β M ≤ β ^ 2 / (2 * Λ) + M Λ :=
  csInf_le ⟨0, by rintro _ ⟨L, hL, rfl⟩; have h1 : 0 < L := hL; have := hM L hL; positivity⟩ ⟨Λ, hΛ, rfl⟩

lemma le_infL {β a : ℝ} {M : ℝ → ℝ} (h : ∀ Λ > 0, a ≤ β ^ 2 / (2 * Λ) + M Λ) : a ≤ infL β M :=
  le_csInf ⟨_, 1, Set.mem_Ioi.2 one_pos, rfl⟩ (by rintro _ ⟨L, hL, rfl⟩; exact h L hL)

lemma infL_nonneg {β : ℝ} {M : ℝ → ℝ} (hM : ∀ Λ > 0, 0 ≤ M Λ) : 0 ≤ infL β M := le_infL fun Λ hΛ => by
  have := hM Λ hΛ; positivity

lemma infL_le_bound {β M0 : ℝ} {M : ℝ → ℝ} (hM : ∀ Λ > 0, 0 ≤ M Λ ∧ M Λ ≤ M0) : infL β M ≤ M0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hΛ : 0 < (β ^ 2 + 1) / (2 * ε) := by positivity
  refine (infL_le (fun Λ h => (hM Λ h).1) hΛ).trans ?_
  have h1 : β ^ 2 / (2 * ((β ^ 2 + 1) / (2 * ε))) ≤ ε := by
    rw [show 2 * ((β ^ 2 + 1) / (2 * ε)) = (β ^ 2 + 1) / ε by field_simp, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg β]
  linarith [(hM _ hΛ).2]

/-- The grid of values of `Λ`. -/
def gridL (β ε : ℝ) (i : ℕ) : ℝ := β ^ 2 / (2 * ((i + 1) * ε))

lemma gridL_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (i : ℕ) : 0 < gridL β ε i := by unfold gridL; positivity

/-- **The infimum over `Λ` is controlled by a finite grid.** -/
lemma grid_inf {β ε M0 : ℝ} (hβ : 0 < β) (hε : 0 < ε) {N : ℕ} (hN : M0 ≤ N * ε) {M Mh : ℝ → ℝ} (hM : ∀ Λ > 0, 0 ≤ M Λ ∧ M Λ ≤ M0)
    (h0 : ∀ Λ > 0, 0 ≤ Mh Λ) (hmono : ∀ Λ Λ', 0 < Λ → Λ ≤ Λ' → Mh Λ ≤ Mh Λ') (hc : ∀ i < N, M (gridL β ε i) - ε ≤ Mh (gridL β ε i))
    {Λ : ℝ} (hΛ : 0 < Λ) : infL β M - 2 * ε ≤ β ^ 2 / (2 * Λ) + Mh Λ := by
  set t := β ^ 2 / (2 * Λ) with ht
  have ht0 : 0 < t := by positivity
  by_cases h : t < N * ε
  · set i := ⌊t / ε⌋₊ with hi
    have h1 : (i : ℝ) ≤ t / ε := Nat.floor_le (by positivity)
    have h2 : t / ε < i + 1 := Nat.lt_floor_add_one _
    have hiN : i < N := by
      have : (i : ℝ) < N := h1.trans_lt (by rwa [div_lt_iff₀ hε])
      exact_mod_cast this
    have h3 : t < (i + 1) * ε := by rwa [div_lt_iff₀ hε] at h2
    have h4 : (i : ℝ) * ε ≤ t := by rwa [le_div_iff₀ hε] at h1
    have hg := gridL_pos hβ hε i
    have h5 : gridL β ε i ≤ Λ := by
      have e : Λ = β ^ 2 / (2 * t) := by rw [ht]; field_simp
      rw [e]; unfold gridL
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h6 := infL_le (β := β) (fun Λ h => (hM Λ h).1) hg
    have h7 : β ^ 2 / (2 * gridL β ε i) = (i + 1) * ε := by unfold gridL; field_simp
    rw [h7] at h6
    have h8 := hc i hiN
    have h9 := hmono _ _ hg h5
    linarith
  · have h1 := infL_le_bound (β := β) hM
    have h2 := h0 Λ hΛ
    linarith [not_lt.1 h]

variable (P : Params)

/-- The ridge cost at `p = (θ', m, ρ)`. -/
def rid (α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := P.lam / (2 * α) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / P.σ ^ 2)

/-- The bracket of `def:potential` at fixed `β`, with the ridge cost. -/
def br (α β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := -(β * (√(2 / α) * p.2.2)) + infL β (fun Λ => Me P Λ p) + rid P α p

lemma continuous_rid (α : ℝ) : Continuous (rid P α) := by unfold rid; fun_prop

lemma rid_nonneg {α : ℝ} (hα : 0 < α) (p : ℝ × ℝ × ℝ) : 0 ≤ rid P α p := by
  have := P.hlam; have := P.hσ
  unfold rid; positivity

lemma Me_bd (p : ℝ × ℝ × ℝ) : ∀ Λ > 0, 0 ≤ Me P Λ p ∧ Me P Λ p ≤ 2 * P.σ ^ 2 := fun _ h => ⟨Me_nonneg P h.le p, Me_le P h.le p⟩

/-- The potential in terms of the brackets. -/
lemma ePot_eq {α : ℝ} (hα : 0 < α) {p : ℝ × ℝ × ℝ} (hρ : 0 ≤ p.2.2) :
    ePot P α p.1 p.2.1 (p.2.2 ^ 2) = sSup ((fun β => -(β * (√(2 / α) * p.2.2)) + infL β (fun Λ => Me P Λ p)) '' Set.Ici 0) + rid P α p := by
  unfold ePot rid
  congr 2
  refine Set.image_congr fun β _ => ?_
  have h1 : √(2 * p.2.2 ^ 2 / α) = √(2 / α) * p.2.2 := by
    rw [show 2 * p.2.2 ^ 2 / α = 2 / α * p.2.2 ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ]
  rw [h1]
  have h2 : (fun Λ => β ^ 2 / (2 * Λ) + Menv P Λ p.1 p.2.1 (p.2.2 ^ 2)) '' Set.Ioi 0 = (fun Λ => β ^ 2 / (2 * Λ) + Me P Λ p) '' Set.Ioi 0 :=
    Set.image_congr fun Λ hΛ => by
      have := Me_eq P (le_of_lt hΛ) p.1 p.2.1 hρ
      simp only [this.symm]
  rw [h2]; unfold infL; ring

lemma br_bdd {α : ℝ} {p : ℝ × ℝ × ℝ} (hρ : 0 ≤ p.2.2) :
    BddAbove ((fun β => -(β * (√(2 / α) * p.2.2)) + infL β (fun Λ => Me P Λ p)) '' Set.Ici 0) := ⟨2 * P.σ ^ 2, by
  rintro _ ⟨β, hβ, rfl⟩
  have h1 := infL_le_bound (β := β) (Me_bd P p)
  have h2 : 0 ≤ β * (√(2 / α) * p.2.2) := mul_nonneg hβ (mul_nonneg (Real.sqrt_nonneg _) hρ)
  change _ + _ ≤ _
  linarith⟩

lemma ePot_nonneg' {α : ℝ} (hα : 0 < α) {p : ℝ × ℝ × ℝ} (hρ : 0 ≤ p.2.2) : 0 ≤ ePot P α p.1 p.2.1 (p.2.2 ^ 2) := by
  rw [ePot_eq P hα hρ]
  have h1 := le_csSup (br_bdd P (α := α) hρ) ⟨0, Set.self_mem_Ici, rfl⟩
  have h2 := infL_nonneg (β := 0) fun Λ h => (Me_bd P p Λ h).1
  have h3 := rid_nonneg P hα p
  simp only [zero_mul, neg_zero, zero_add] at h1
  linarith

lemma rid_le_ePot {α : ℝ} (hα : 0 < α) {p : ℝ × ℝ × ℝ} (hρ : 0 ≤ p.2.2) : rid P α p ≤ ePot P α p.1 p.2.1 (p.2.2 ^ 2) := by
  rw [ePot_eq P hα hρ]
  have h1 := le_csSup (br_bdd P (α := α) hρ) ⟨0, Set.self_mem_Ici, rfl⟩
  have h2 := infL_nonneg (β := 0) fun Λ h => (Me_bd P p Λ h).1
  simp only [zero_mul, neg_zero, zero_add] at h1
  linarith

lemma br_le_ePot {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β) {p : ℝ × ℝ × ℝ} (hρ : 0 ≤ p.2.2) : br P α β p ≤ ePot P α p.1 p.2.1 (p.2.2 ^ 2) := by
  rw [ePot_eq P hα hρ]
  exact add_le_add (le_csSup (br_bdd P (α := α) hρ) ⟨β, hβ, rfl⟩) le_rfl

/-- **Local lower bound with one multiplier.** -/
lemma br_near {α : ℝ} (hα : 0 < α) {p0 : ℝ × ℝ × ℝ} (hρ : 0 ≤ p0.2.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ β > 0, ∀ᶠ p in 𝓝 p0, ePot P α p0.1 p0.2.1 (p0.2.2 ^ 2) - ε < br P α β p := by
  rw [ePot_eq P hα hρ]
  set S := (fun β => -(β * (√(2 / α) * p0.2.2)) + infL β (fun Λ => Me P Λ p0)) '' Set.Ici 0 with hS
  have hr0 : 0 ≤ √(2 / α) * p0.2.2 := mul_nonneg (Real.sqrt_nonneg _) hρ
  obtain ⟨_, ⟨β0, hβ0, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, 0, Set.self_mem_Ici, rfl⟩ (show sSup S - ε / 4 < sSup S by linarith)
  have hβ0' : 0 ≤ β0 := hβ0
  obtain ⟨β, hβ, hβv⟩ : ∃ β > 0, sSup S - ε / 2 < -(β * (√(2 / α) * p0.2.2)) + infL β (fun Λ => Me P Λ p0) := by
    rcases hβ0'.eq_or_lt with h0 | h0
    · refine ⟨ε / 4 / (√(2 / α) * p0.2.2 + 1), by positivity, ?_⟩
      set η := ε / 4 / (√(2 / α) * p0.2.2 + 1)
      have h1 : η * (√(2 / α) * p0.2.2) ≤ ε / 4 := by
        have : η * (√(2 / α) * p0.2.2 + 1) = ε / 4 := by simp only [η]; field_simp
        have h2 : 0 < η := by positivity
        nlinarith
      have h2 : infL 0 (fun Λ => Me P Λ p0) ≤ infL η (fun Λ => Me P Λ p0) := le_infL fun Λ hΛ => by
        have := infL_le (β := 0) (fun Λ h => (Me_bd P p0 Λ h).1) hΛ
        have h3 : 0 ≤ η ^ 2 / (2 * Λ) := by positivity
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add] at this
        linarith
      simp only [← h0, zero_mul, neg_zero, zero_add] at hlt
      linarith
    · exact ⟨β0, h0, by linarith⟩
  refine ⟨β, hβ, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * P.σ ^ 2 / (ε / 16))
  have hN' : 2 * P.σ ^ 2 ≤ N * (ε / 16) := by rwa [div_le_iff₀ (by positivity)] at hN
  have hc : Continuous fun p : ℝ × ℝ × ℝ => -(β * (√(2 / α) * p.2.2)) + rid P α p :=
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => -(β * (√(2 / α) * p.2.2))).add (continuous_rid P α)
  have e1 := (hc.continuousAt (x := p0)).eventually (lt_mem_nhds (sub_lt_self _ (show 0 < ε / 4 by positivity)))
  have e2 : ∀ᶠ p in 𝓝 p0, ∀ i ∈ Finset.range N, Me P (gridL β (ε / 16) i) p0 - ε / 16 < Me P (gridL β (ε / 16) i) p :=
    (Filter.eventually_all_finset _).2 fun i _ =>
      (continuous_Me P (gridL_pos hβ (by positivity) i).le).continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [e1, e2] with p h1 h2
  have h3 : infL β (fun Λ => Me P Λ p0) - 2 * (ε / 16) ≤ infL β (fun Λ => Me P Λ p) := le_infL fun Λ hΛ =>
    grid_inf hβ (by positivity) hN' (Me_bd P p0) (fun Λ h => (Me_bd P p Λ h).1)
      (fun Λ Λ' h h' => integral_mono (integrable_eS P h.le p) (integrable_eS P (h.le.trans h') p) fun ξ => env_mono P h.le h' _ _)
      (fun i hi => (h2 i (Finset.mem_range.2 hi)).le) hΛ
  unfold br
  linarith

/-- **Finitely many multipliers on a compact set.** -/
lemma pot_cover {α : ℝ} (hα : 0 < α) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hρ : ∀ p ∈ K, 0 ≤ p.2.2) {c : ℝ}
    (hc : ∀ p ∈ K, c ≤ ePot P α p.1 p.2.1 (p.2.2 ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset ℝ, (∀ β ∈ B, 0 < β) ∧ ∃ δ > 0, ∀ p, (∃ p' ∈ K, dist p p' < δ) → ∃ β ∈ B, c - ε < br P α β p := by
  classical
  let V : ℝ → Set (ℝ × ℝ × ℝ) := fun β => interior {p | c - ε < br P α β p}
  have hcov : K ⊆ ⋃ β ∈ Set.Ioi (0 : ℝ), V β := fun p hp => by
    obtain ⟨β, hβ, h⟩ := br_near P hα (hρ p hp) hε
    refine Set.mem_iUnion₂.2 ⟨β, hβ, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [h] with q hq
    exact lt_of_le_of_lt (by linarith [hc p hp]) hq
  obtain ⟨B, hB, hBf, hBc⟩ := hK.elim_finite_subcover_image (fun β _ => isOpen_interior) hcov
  refine ⟨hBf.toFinset, fun β hβ => hB (hBf.mem_toFinset.1 hβ), ?_⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (ι := B) (c := fun β => V β) hK (fun β => isOpen_interior) (fun p hp => by
    obtain ⟨β, hβ, h⟩ := Set.mem_iUnion₂.1 (hBc hp)
    exact Set.mem_iUnion.2 ⟨⟨β, hβ⟩, h⟩)
  refine ⟨δ, hδ, fun p ⟨p', hp', hd⟩ => ?_⟩
  obtain ⟨β, hβ⟩ := h p' hp'
  exact ⟨β, hBf.mem_toFinset.2 β.2, interior_subset (hβ (Metric.mem_ball.2 hd))⟩

end GaussianComparison.Attention
