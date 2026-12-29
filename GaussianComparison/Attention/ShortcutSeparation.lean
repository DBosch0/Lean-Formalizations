import GaussianComparison.Attention.ShortcutThreeTests
import GaussianComparison.Attention.ShortcutOffTrack

/-! Paper VII, Theorem 6.4. Simultaneous gaps including rounding and stopped errors. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Filter Topology Module
open scoped InnerProductSpace
noncomputable section

theorem deadline_gaps {H κ p : ℝ} (hp : 1/2 < p) (hh : 25.97 < 1/H)
    (hk : 20.49 < κ) (L : ℝ) :
    ∀ᶠ d : ℝ in atTop, ∀ n : ℕ, |(n:ℝ)-(p-1/2)*log d/H| ≤ L →
      (escapeTimeBound p d:ℝ)+6.77*((p-1/2)*log d) ≤ n ∧
      (escapeTimeBound p d:ℝ)+1.29*(p*log d) ≤ κ*(p*log d) := by
  have ht := tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hp)
  have hu := ht.const_mul_atTop (sub_pos.mpr hh)
  filter_upwards [hu.eventually (eventually_ge_atTop (L+1)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with d h hd n hn
  have hx : 0 < (p-1/2)*log d := mul_pos (by linarith) (by linarith)
  have he : (escapeTimeBound p d:ℝ) < 19.2*((p-1/2)*log d)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  constructor
  · rw [div_eq_mul_one_div] at hn
    linarith [(abs_le.mp hn).1]
  · linarith only [he,hd,mul_lt_mul_of_pos_right hk (show 0 < p*log d from
      mul_pos (by linarith) (by linarith))]

def suppressionRate (α : ℝ) :=
  critical (9*tau teacherLaw/4-0.02/α) (beta teacherLaw-0.02/α)
    (tau teacherLaw/4-0.02/α)

theorem population_gaps {α b c K p : ℝ} (hm : MomentBox (tau teacherLaw) (beta teacherLaw))
    (ha : 2 ≤ α) (ha' : α ≤ 4) (hp : 1/2 < p) (hb : 0 < b) (hc : 0 < c) (hK : c ≤ K) :
    ∀ᶠ d : ℝ in atTop,
      ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (u v y : F), Axes u v → ⟪v,y⟫_ℝ = c → ‖y‖ ≤ K →
        let w := offOrbit u v (0.01/α) (d^(-p) • y)
        ∃ n : ℕ, (∀ i < n, ‖w i‖ < b/√d) ∧ b/√d ≤ ‖w n‖ ∧
          (escapeTimeBound p d:ℝ)+6.77*((p-1/2)*log d) ≤ n ∧
          (escapeTimeBound p d:ℝ)+1.29*(p*log d) ≤ suppressionRate α*(p*log d) := by
  have hα : 0 < α := by linarith
  have hr : 2*(0.01/α) ≤ 0.01 := by field_simp; linarith
  obtain ⟨L,J,_,_,h⟩ := population_escape (ρ := 0.01/α) (by positivity) hr hp hb hc hK
  obtain ⟨_,_,_,_,hk,hh⟩ := escape_clocks hm ha ha'
  have he : 1+(beta teacherLaw-0.02/α) = teacherGain (0.01/α) := by
    unfold teacherGain; ring
  rw [he] at hh
  filter_upwards [h, deadline_gaps hp hh hk L] with d h₁ h₂ F _ _ _ _ _ u v y hx hy hz
  obtain ⟨n,hn,hn',hl,_⟩ := h₁ F u v y hx hy hz
  exact ⟨n,hn,hn',h₂ n hl⟩


def firstCross {E : Type*} [NormedAddCommGroup E] (w : ℕ → E) (r : ℝ) (n : ℕ) :=
  (∀ i < n, ‖w i‖ < r) ∧ r ≤ ‖w n‖

def escapeSeparated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (u v y : E) (α d p b ρ : ℝ) (X : TrainingPairs E n) :=
  let x := d^(-p) • y
  let emp := fun k : ℕ => (update (offData v d X) ρ 0)^[k] x
  ∃ k m : ℕ, firstCross emp (b/√d) k ∧ k ≤ escapeTimeBound p d ∧
    firstCross (offOrbit u v (0.01/α) x) (b/√d) m ∧
    (k:ℝ)+6.77*((p-1/2)*log d) ≤ m ∧
    (k:ℝ)+1.29*(p*log d) ≤ suppressionRate α*(p*log d)

variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v u h : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem ThreeLimits.separation {α i j p c K : ℝ}
    (hl : ThreeLimits v N ρ (1-0.02/α+tau teacherLaw/4) (1-0.02/α+beta teacherLaw)
      (√(i/(4*α))) (j/(4*α)^2))
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d) ∧ ⟪v d,h d⟫_ℝ = 0 ∧ ‖h d‖ ≤ K)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 2 ≤ α) (ha' : α ≤ 4)
    (hr : ∀ᶠ d in atTop, |1-2*ρ d| ≤ 2)
    (hm : MomentBox (tau teacherLaw) (beta teacherLaw))
    (hi : 0.0076 ≤ i) (hi' : i ≤ 0.008) (hj : 0.0015 ≤ j)
    (hp : 1/2 < p) (hc : 0 < c) (hk : 0 ≤ K) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ escapeSeparated (u d) (v d) (c • v d + h d) α d p b (ρ d) X})
        atTop (𝓝 0) := by
  have h₀ : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  filter_upwards [h₀,hl.empirical hd (hv.mono fun _ hh => ⟨hh.1.unitV,hh.2⟩)
    hN ha ha' hr hm hi hi' hj hp hc hk] with b hb ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  have hg := population_gaps (K := c+K) hm ha ha' hp hb hc (by linarith)
  filter_upwards [hv,tendsto_natCast_atTop_atTop.eventually hg] with d hv' h₁
  refine measureReal_mono ?_
  intro X hx
  by_contra he
  simp only [Set.mem_ofPred_eq,lateExit] at he
  push Not at he
  obtain ⟨k,hk',h₂⟩ := he
  let emp := fun r : ℕ =>
    (update (offData (v d) d X) (ρ d) 0)^[r] ((d:ℝ)^(-p) • (c • v d + h d))
  have hex : ∃ r, b/√d ≤ ‖emp r‖ := ⟨k,h₂⟩
  have hn := (Nat.find_min' hex (m := k) h₂).trans hk'
  have hh : ⟪v d,c • v d + h d⟫_ℝ = c := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv'.1.unitV,hv'.2.1]
    ring
  have hy : ‖c • v d + h d‖ ≤ c + K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,hv'.1.unitV,mul_one]
    exact add_le_add_right hv'.2.2 _
  obtain ⟨m,hm₁,hm₂,hm₃,hm₄⟩ := h₁ (F d) (u d) (v d) _ hv'.1 hh hy
  have hle : (Nat.find hex:ℝ) ≤ escapeTimeBound p d := by exact_mod_cast hn
  exact hx ⟨Nat.find hex,m,⟨fun r h => lt_of_not_ge (Nat.find_min hex h),Nat.find_spec hex⟩,
    hn,⟨hm₁,hm₂⟩,(add_le_add_left hle _).trans hm₃,(add_le_add_left hle _).trans hm₄⟩

end
end GaussianComparison.Attention.Shortcut
