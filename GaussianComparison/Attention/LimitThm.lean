/-
Paper IV, `thm:limit`: the limit of the empirical risk under `hyp:conv` and `hyp:branch`.

**Status: proved.** `thm_limit_a` uses only `hyp:conv`. The infimum of the potential over a closed set of overlaps is
attained (`eC_attained`), which gives the strict gap needed for (b). The value statement is conditional.
-/
import GaussianComparison.Attention.SEFixed

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

noncomputable section

namespace GaussianComparison.Attention

open Explore GaussianComparison.Limit

variable (P : Params)

/-- The potential as a function of `(θ', m, √Q_w)`. -/
def eP (α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := ePot P α p.1 p.2.1 (p.2.2 ^ 2)

lemma eP_lsc {α : ℝ} (hα : 0 < α) {S : Set (ℝ × ℝ × ℝ)} (hS : ∀ p ∈ S, 0 ≤ p.2.2) : LowerSemicontinuousOn (eP P α) S := by
  intro p0 hp0 y hy
  obtain ⟨β, hβ, h⟩ := br_near P hα (hS p0 hp0) (sub_pos.2 hy)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with p hp hpS
  have h1 : ePot P α p0.1 p0.2.1 (p0.2.2 ^ 2) - (eP P α p0 - y) < br P α β p := hp
  have h2 := br_le_ePot P hα hβ.le (hS p hpS)
  have h3 : eP P α p0 = ePot P α p0.1 p0.2.1 (p0.2.2 ^ 2) := rfl
  have h4 : eP P α p = ePot P α p.1 p.2.1 (p.2.2 ^ 2) := rfl
  linarith

lemma rid_compact {α : ℝ} (hα : 0 < α) (c : ℝ) : IsCompact {p : ℝ × ℝ × ℝ | rid P α p ≤ c} := by
  have hσ := P.hσ
  have hl := P.hlam
  have hc : 0 < P.lam / (2 * α) := by positivity
  set M := c / (P.lam / (2 * α)) with hM
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_rid P α) continuous_const)
    (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := (1 + |M|) * (1 + P.σ)) |>.subset fun p hp => ?_)
  have h1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / P.σ ^ 2 ≤ M := by
    rw [hM, le_div_iff₀ hc, mul_comm]; exact hp
  have h2 : (p.2.2 / P.σ) ^ 2 = p.2.2 ^ 2 / P.σ ^ 2 := div_pow _ _ _
  rw [← h2] at h1
  have hMa := le_abs_self M
  have hM0 := abs_nonneg M
  have key : ∀ x : ℝ, x ^ 2 ≤ M → |x| ≤ 1 + |M| := fun x hx => abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have a1 := key p.1 (by nlinarith [sq_nonneg p.2.1, sq_nonneg (p.2.2 / P.σ)])
  have a2 := key p.2.1 (by nlinarith [sq_nonneg p.1, sq_nonneg (p.2.2 / P.σ)])
  have a3 := key (p.2.2 / P.σ) (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])
  rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ] at a3
  have h0 : 0 ≤ (1 + |M|) * P.σ := by positivity
  rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ ?_) <;> nlinarith

/-- **The infimum of the potential over a closed set of overlaps is attained.** -/
lemma eC_attained {α : ℝ} (hα : 0 < α) {C : Set (ℝ × ℝ)} (hC : IsClosed C) (hne : C.Nonempty) :
    ∃ th m Q : ℝ, (th, m) ∈ C ∧ 0 ≤ Q ∧ ePot P α th m Q = eC P α C := by
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  let p1 : ℝ × ℝ × ℝ := (a, b, 0)
  let S : Set (ℝ × ℝ × ℝ) := {p | (p.1, p.2.1) ∈ C ∧ 0 ≤ p.2.2}
  have c1 : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have c2 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have hScl : IsClosed S := (hC.preimage c1).inter (isClosed_le continuous_const c2)
  have hp1 : p1 ∈ S := ⟨hab, le_rfl⟩
  have hK : IsCompact ({p : ℝ × ℝ × ℝ | rid P α p ≤ eP P α p1} ∩ S) := (rid_compact P hα _).inter_right hScl
  have hp1K : p1 ∈ ({p : ℝ × ℝ × ℝ | rid P α p ≤ eP P α p1} ∩ S) := ⟨rid_le_ePot P hα hp1.2, hp1⟩
  obtain ⟨p, hp, hmin⟩ := (eP_lsc P hα fun p (hp : p ∈ ({p : ℝ × ℝ × ℝ | rid P α p ≤ eP P α p1} ∩ S)) => hp.2.2).exists_isMinOn ⟨p1, hp1K⟩ hK
  refine ⟨p.1, p.2.1, p.2.2 ^ 2, hp.2.1, sq_nonneg _, le_antisymm ?_ (eC_le P hα p hp.2.1 hp.2.2)⟩
  refine le_csInf ⟨_, a, b, 0, hab, le_rfl, rfl⟩ ?_
  rintro _ ⟨th, m, Q, hm, hQ, rfl⟩
  have hq : (th, m, √Q) ∈ S := ⟨hm, Real.sqrt_nonneg _⟩
  have e : eP P α (th, m, √Q) = ePot P α th m Q := by unfold eP; simp only [Real.sq_sqrt hQ]
  rw [← e]
  change eP P α p ≤ _
  by_cases h : rid P α (th, m, √Q) ≤ eP P α p1
  · exact hmin ⟨h, hq⟩
  · have h1 : eP P α p ≤ eP P α p1 := hmin hp1K
    have h2 : rid P α (th, m, √Q) ≤ eP P α (th, m, √Q) := rid_le_ePot P hα hq.2
    linarith [not_le.1 h]

lemma ePot_bracket {α : ℝ} (th m Q : ℝ) :
    ePot P α th m Q = sSup ((fun b => sInf ((fun L => eBracket P α th m Q b L) '' Set.Ioi 0)) '' Set.Ici 0) + ridgeT P α th m Q := by
  unfold ePot ridgeT
  congr 2
  refine Set.image_congr fun b _ => ?_
  have hb : BddBelow ((fun L => b ^ 2 / (2 * L) + Menv P L th m Q) '' Set.Ioi 0) := ⟨0, by
    rintro _ ⟨L, hL, rfl⟩
    have hL' : 0 < L := hL
    have h1 : 0 ≤ Menv P L th m Q := integral_nonneg fun z => env_nonneg P hL'.le _ _
    positivity⟩
  have hne : ((fun L => b ^ 2 / (2 * L) + Menv P L th m Q) '' Set.Ioi 0).Nonempty := ⟨_, 1, Set.mem_Ioi.2 one_pos, rfl⟩
  have h1 := isGLB_csInf hne hb
  have h2 := (OrderIso.addLeft (-b * √(2 * Q / α))).isGLB_image'.2 h1
  rw [Set.image_image] at h2
  have h3 : (fun L => eBracket P α th m Q b L) '' Set.Ioi 0 = (fun L => (OrderIso.addLeft (-b * √(2 * Q / α))) (b ^ 2 / (2 * L) + Menv P L th m Q)) '' Set.Ioi 0 :=
    Set.image_congr fun L _ => by simp only [eBracket, OrderIso.addLeft_apply]; ring
  rw [h3, h2.csInf_eq (Set.Nonempty.image _ ⟨1, Set.mem_Ioi.2 one_pos⟩)]
  rfl

theorem limit_of_upper (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (hub : ∀ ε > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j =>
      {x | minRisk P (u j) (Qs j) x Set.univ ≤ eStar P α + ε}) :
    ConvProb (fun j => dataLaw P.σ (n j) (d j)) (fun j x => minRisk P (u j) (Qs j) x Set.univ) (eStar P α) := by
  intro η hη
  have h1 := lb_risk P hS (C := Set.univ) isClosed_univ (half_pos hη)
  have h2 := hub (η / 2) (half_pos hη)
  have h12 := probTo1_inter h1 h2 fun j => measurableSet_le (measurable_minRisk P _ _ _) measurable_const
  have h3 : Tendsto (fun j => 1 - (dataLaw P.σ (n j) (d j)).real ({x | ∀ Q ∈ ovSet (u j) (Qs j) Set.univ, eC P α Set.univ - η / 2 ≤ risk P (u j) (Qs j) x Q} ∩
      {x | minRisk P (u j) (Qs j) x Set.univ ≤ eStar P α + η / 2})) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h12
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) h3
  have hm : ∀ A B : Set (Data (n j) (d j)), Disjoint A B → MeasurableSet A → (dataLaw P.σ (n j) (d j)).real A ≤ 1 - (dataLaw P.σ (n j) (d j)).real B := fun A B hAB hAm => by
    have h4 := measureReal_union' (μ := dataLaw P.σ (n j) (d j)) hAB hAm
    have h5 : (dataLaw P.σ (n j) (d j)).real (A ∪ B) ≤ 1 := measureReal_le_one
    linarith
  refine hm _ _ (Set.disjoint_left.2 fun x hx hx' => ?_) (measurableSet_lt measurable_const ((measurable_minRisk P _ _ _).sub_const _).abs)
  have a1 : eStar P α - η / 2 ≤ minRisk P (u j) (Qs j) x Set.univ :=
    le_csInf (Set.Nonempty.image _ ⟨0, Set.mem_univ _⟩) (by rintro _ ⟨Q, _, rfl⟩; exact hx'.1 Q (Set.mem_univ _))
  have a2 : minRisk P (u j) (Qs j) x Set.univ ≤ eStar P α + η / 2 := hx'.2
  have a3 : η < |minRisk P (u j) (Qs j) x Set.univ - eStar P α| := hx
  have a4 : |minRisk P (u j) (Qs j) x Set.univ - eStar P α| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem limit_of_finite_amp (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    (he : sInf (UampSet P α) = eStar P α) :
    ConvProb (fun j => dataLaw P.σ (n j) (d j)) (fun j x => minRisk P (u j) (Qs j) x Set.univ) (eStar P α) := by
  apply limit_of_upper P hS
  rw [← he]
  exact uamp_event P hS

theorem Phi_square (α th m β Λ Q : ℝ) (hΛ : 0 < Λ) :
    PhiFn P α th m (β, Λ, Q) = PhiFn P α th m (Λ * √(2 * Q / α), Λ, Q) +
      (β - Λ * √(2 * Q / α)) ^ 2 / (2 * Λ) := by
  simp only [PhiFn, eBracket]
  field_simp
  ring

theorem thm_limit_a (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {th m Qw : ℝ} (hconv : HypConv P α th m Qw) :
    ConvProb (fun j => dataLaw P.σ (n j) (d j)) (fun j x => minRisk P (u j) (Qs j) x Set.univ) (eStar P α) := by
  obtain ⟨hQ, β, Λ, _, hΛ, hc, hhat, hsel, s0, hs0, τs, as, hτs, has, hτl, hal, K, hK⟩ := hconv
  have hΛ' : 1 / (2 * (1 / (2 * Λ))) = Λ := by field_simp
  have hu := prop_amp P hS th m (1 / (2 * Λ)) (by positivity) hsel hs0 hτs has hτl hal hQ hK
  simp only [hΛ'] at hu
  rw [Phi_square P α th m β Λ Qw hΛ, PhiFn_value hsel hS.hα th m hQ hΛ hu.2] at hc
  have hle := le_trans (le_add_of_nonneg_right (by positivity)) hc
  apply limit_of_upper P hS
  intro ε hε
  exact probTo1_mono' (fun j x hx => le_trans hx (add_le_add_left hle ε)) (hu.1 ε hε)

theorem exclude_closed (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) (hne : C.Nonempty)
    (hex : ∀ a b q : ℝ, 0 ≤ q → ePot P α a b q = eStar P α → (a,b) ∉ C) :
    ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q ∈ ovSet (u j) (Qs j) C,
      eStar P α + η < risk P (u j) (Qs j) x Q} := by
  have hα := hS.hα
  have hstar_le : ∀ C : Set (ℝ × ℝ), C.Nonempty → eStar P α ≤ eC P α C := fun C ⟨⟨a, b⟩, hab⟩ => by
    refine le_csInf ⟨_, a, b, 0, hab, le_rfl, rfl⟩ ?_
    rintro _ ⟨a', b', Q, _, hQ, rfl⟩
    have := eC_le P hα (C := Set.univ) (a', b', √Q) (Set.mem_univ _) (Real.sqrt_nonneg _)
    simpa [Real.sq_sqrt hQ, eStar] using this
  have hgap : eStar P α < eC P α C := by
    refine lt_of_le_of_ne (hstar_le C hne) fun heq => ?_
    obtain ⟨a, b, q, hab, hq, hv⟩ := eC_attained P hα hC hne
    exact hex a b q hq (hv.trans heq.symm) hab
  refine ⟨(eC P α C - eStar P α) / 3, by linarith, ?_⟩
  refine probTo1_mono' (fun j x hx Q hQ => ?_) (lb_risk P hS hC (ε := (eC P α C - eStar P α) / 3) (by linarith))
  linarith [hx Q hQ]

theorem localise_projected (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {th m : ℝ} (huniq : ProjectedUnique P α th m) :
    ∀ δ > 0, ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ eStar P α + η →
        abs (|thOv (Qs j) Q| - |th|) ≤ δ ∧ abs (|mOv (u j) Q| - |m|) ≤ δ} := by
  intro δ hδ
  · let C : Set (ℝ × ℝ) := {x | δ ≤ |(|x.1| - |th|)|} ∪ {x | δ ≤ |(|x.2| - |m|)|}
    have hC : IsClosed C := (isClosed_le continuous_const (by fun_prop)).union (isClosed_le continuous_const (by fun_prop))
    have hne : C.Nonempty := ⟨(|th| + δ, 0), Or.inl (by
      change δ ≤ |(|(|th| + δ)| - |th|)|
      rw [abs_of_nonneg (by positivity : 0 ≤ |th| + δ), add_sub_cancel_left]; exact le_abs_self _)⟩
    have hex : ∀ a b q : ℝ, 0 ≤ q → ePot P α a b q = eStar P α → (a,b) ∉ C := by
      intro a b q hq hv hab
      obtain ⟨h1,h2⟩ := huniq a b q hq hv
      rcases hab with h3 | h3
      · have h4 : δ ≤ |(|a| - |th|)| := h3
        rw [h1, sub_self, abs_zero] at h4; linarith
      · have h4 : δ ≤ |(|b| - |m|)| := h3
        rw [h2, sub_self, abs_zero] at h4; linarith
    obtain ⟨η,hη,h⟩ := exclude_closed P hS hC hne hex
    refine ⟨η,hη,probTo1_mono' (fun j x hx Q hQ => ?_) h⟩
    by_contra hcon
    have hmem : Q ∈ ovSet (u j) (Qs j) C := by
      by_contra h5
      have h6 : ¬ (δ ≤ |(|thOv (Qs j) Q| - |th|)| ∨ δ ≤ |(|mOv (u j) Q| - |m|)|) := h5
      rw [not_or, not_le, not_le] at h6
      exact hcon ⟨h6.1.le, h6.2.le⟩
    have h7 := hx Q hmem
    linarith

/-- **`thm:limit`** (the limit and the transition). Allow the value witness and the projected minimizer to differ. Then
(a) `min_Q 𝓛_n(Q) → e_*` in probability; (b) for every `δ > 0` there is `η > 0` such that, with probability tending
to one, every `Q` with `𝓛_n(Q) ≤ e_* + η` has `(|θ'(Q)|, |m(Q)|)` within `δ` of `(|θ'⋆|, |m⋆|)`; (c) the minimiser
is positional (`θ'⋆ = 0`) when `e_pos < e_sem` and semantic (`m⋆ = 0`) when `e_sem < e_pos`. -/
theorem thm_limit (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ} (hS : AttnSeq α n d u Qs)
    {th m th₀ m₀ Qw : ℝ} (hconv : HypConv P α th₀ m₀ Qw) (hhyp : HypBranch P α th m) :
    ConvProb (fun j => dataLaw P.σ (n j) (d j)) (fun j x => minRisk P (u j) (Qs j) x Set.univ) (eStar P α) ∧
    (∀ δ > 0, ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ eStar P α + η →
        abs (|thOv (Qs j) Q| - |th|) ≤ δ ∧ abs (|mOv (u j) Q| - |m|) ≤ δ}) ∧
    (ePos P α < eSem P α → th = 0) ∧ (eSem P α < ePos P α → m = 0) := by
  have hα := hS.hα
  obtain ⟨hmin, huniq⟩ := hhyp
  refine ⟨thm_limit_a P hS hconv, localise_projected P hS huniq, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, Q, hab, hQ, hv⟩ := eC_attained P hα (C := {x : ℝ × ℝ | x.1 = 0}) (isClosed_eq continuous_fst continuous_const) ⟨(0, 0), rfl⟩
    have h1 := (huniq a b Q hQ (hv.trans (hmin.trans (min_eq_left h.le)).symm)).1
    have h2 : a = 0 := hab
    rw [h2, abs_zero] at h1
    exact abs_eq_zero.1 h1.symm
  · obtain ⟨a, b, Q, hab, hQ, hv⟩ := eC_attained P hα (C := {x : ℝ × ℝ | x.2 = 0}) (isClosed_eq continuous_snd continuous_const) ⟨(0, 0), rfl⟩
    have h1 := (huniq a b Q hQ (hv.trans (hmin.trans (min_eq_right h.le)).symm)).2
    have h2 : b = 0 := hab
    rw [h2, abs_zero] at h1
    exact abs_eq_zero.1 h1.symm

end GaussianComparison.Attention
