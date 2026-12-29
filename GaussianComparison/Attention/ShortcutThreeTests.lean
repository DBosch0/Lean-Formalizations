import GaussianComparison.Attention.ShortcutEscapeRates
import GaussianComparison.Attention.ShortcutGaussianRows
import GaussianComparison.Attention.ShortcutLinearNorm

/-! Paper VII, Theorem 6.4. Reduction to the three teacher moments. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def testMoments (M : E →ₗ[ℝ] E) (v : E) : ℝ × ℝ × ℝ :=
  (⟪v,M v⟫_ℝ, ‖M v‖^2, ⟪M v,M (M v)⟫_ℝ)

def testTarget (B C s j : ℝ) : ℝ × ℝ × ℝ :=
  (C,C^2+s^2,C^3+(2*C+B)*s^2+j)

theorem rayleigh_neighbourhood {B C s j : ℝ} (hs : 0 < s)
    (hm : 1.05375 < (C+B)/2+s+j/(2*s^2)) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ x : ℝ × ℝ × ℝ, dist x (testTarget B C s j) < ε →
      δ ≤ testPolynomial 1.05375 (s-C) x.1 x.2.1 x.2.2 := by
  let f := fun x : ℝ × ℝ × ℝ => testPolynomial 1.05375 (s-C) x.1 x.2.1 x.2.2
  have hc : Continuous f := by unfold f testPolynomial; fun_prop
  have hp : 0 < f (testTarget B C s j) := by
    simp only [f,testTarget,test_polynomial_limit _ _ _ _ _ hs]
    exact mul_pos (by positivity) (sub_pos.mpr hm)
  obtain ⟨δ,hd,hδ⟩ := exists_between hp
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds hδ))
  exact ⟨δ,ε,hd,he,fun _ h => (hε h).le⟩

theorem rayleigh_of_design {v : E} (hv : ‖v‖ = 1) {d ρ δ a : ℝ} (hd : 0 < d)
    (hn : (n:ℝ) ≤ 5*d) (hr : |1-2*ρ| ≤ 2) (hδ : 0 < δ)
    {X : TrainingPairs E n} (h : DesignBound (offData v d X) 4.4)
    (ht : δ ≤ testScore (offOperator v d ρ X) v a) :
    RayleighTest (offOperator v d ρ X) v (√(δ/(51-1.05375))/(|a|+51)) := by
  apply test_of_score hv (off_symmetric _ _ _ _) (by norm_num) _ hδ ht
  intro w
  refine (off_operator_bound hd (by norm_num) (by norm_num) hn h ρ w).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v u : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ}

def ThreeLimits (v : ∀ d, F d) (N : ℕ → ℕ) (ρ : ℕ → ℝ) (B C s j : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
    {X | ε ≤ dist (testMoments (offOperator (v d) d (ρ d) X) (v d)) (testTarget B C s j)})
      atTop (𝓝 0)

theorem ratio_five {α : ℝ} (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hα : α ≤ 4) : ∀ᶠ d in atTop, (N d:ℝ) ≤ 5*d := by
  filter_upwards [eventually_gt_atTop 0,hN.eventually (gt_mem_nhds (by linarith : α < 5))]
    with d hd h using ((div_lt_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mp h).le

set_option maxHeartbeats 400000 in
theorem ThreeLimits.tests {B C s j α : ℝ} (hl : ThreeLimits v N ρ B C s j)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 2 ≤ α) (ha' : α ≤ 4)
    (hr : ∀ᶠ d in atTop, |1-2*ρ d| ≤ 2)
    (hs : 0 < s) (hm : 1.05375 < (C+B)/2+s+j/(2*s^2)) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | failedTest (v d) d (ρ d) 4.4 a X}) atTop (𝓝 0) := by
  obtain ⟨δ,ε,hδ,hε,hh⟩ := rayleigh_neighbourhood hs hm
  refine ⟨√(δ/(51-1.05375))/(|s-C|+51),by positivity,?_⟩
  have hg := (design_probability v hd (by linarith) hN (design_constant ha)).add (hl ε hε)
  rw [add_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,hr,ratio_five hN ha',eventually_gt_atTop 0] with d h₁ h₂ h₃ h₄
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro X hx
  by_cases h : DesignBound (offData (v d) d X) 4.4
  · right
    simp only [Set.mem_ofPred_eq]
    refine le_of_not_gt (fun hu => hx ⟨h,?_⟩)
    have hu₁ := hh (testMoments (offOperator (v d) d (ρ d) X) (v d)) hu
    simp only [testMoments] at hu₁
    exact rayleigh_of_design (a := s-C) (X := X) h₁ (by exact_mod_cast h₄) h₃ h₂ hδ h hu₁
  · exact Or.inl h


theorem ThreeLimits.escape {B C s j α p c K : ℝ} (hl : ThreeLimits v N ρ B C s j)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, ‖v d‖ = 1 ∧ ⟪v d,u d⟫_ℝ = 0 ∧ ‖u d‖ ≤ K)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 2 ≤ α) (ha' : α ≤ 4)
    (hr : ∀ᶠ d in atTop, |1-2*ρ d| ≤ 2)
    (hs : 0 < s) (hm : 1.05375 < (C+B)/2+s+j/(2*s^2))
    (hp : 1/2 < p) (hc : 0 < c) (hk : 0 ≤ K) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | lateExit (v d) ((d:ℝ)^(-p) • (c • v d + u d)) d (ρ d) b (escapeTimeBound p d) X})
        atTop (𝓝 0) := by
  obtain ⟨a,ha₀,ht⟩ := hl.tests hd (hv.mono fun _ h => h.1) hN ha ha' hr hs hm
  have h₁ : Tendsto (fun b : ℝ => 21*(5^2*4.4^3)*b^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id (α := ℝ) (x := 𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).pow 2).const_mul (21*(5^2*4.4^3))
  have h₂ : Tendsto (fun b : ℝ => (5^2*4.4^3)*b^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id (α := ℝ) (x := 𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).pow 2).const_mul (5^2*4.4^3)
  have hb : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  filter_upwards [hb,h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0001)),
    h₂.eventually (gt_mem_nhds (by positivity : 0 < 0.00005*((c*a^2/2)/(c+K))))]
    with b hb' h₃ h₄
  exact gaussian_escape_of_tests hd hv (by norm_num) (by norm_num) (ratio_five hN ha')
    hp hb' ha₀ hc hk h₃ (le_of_lt h₄) ht


theorem ThreeLimits.empirical {t β α i j p c K : ℝ}
    (hl : ThreeLimits v N ρ (1-0.02/α+t/4) (1-0.02/α+β) (√(i/(4*α))) (j/(4*α)^2))
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, ‖v d‖ = 1 ∧ ⟪v d,u d⟫_ℝ = 0 ∧ ‖u d‖ ≤ K)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 2 ≤ α) (ha' : α ≤ 4)
    (hr : ∀ᶠ d in atTop, |1-2*ρ d| ≤ 2)
    (hm : MomentBox t β) (hi : 0.0076 ≤ i) (hi' : i ≤ 0.008) (hj : 0.0015 ≤ j)
    (hp : 1/2 < p) (hc : 0 < c) (hk : 0 ≤ K) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | lateExit (v d) ((d:ℝ)^(-p) • (c • v d + u d)) d (ρ d) b (escapeTimeBound p d) X})
        atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  have h : 0 < i := by linarith
  refine hl.escape hd hv hN ha ha' hr (by positivity) ?_ hp hc hk
  rw [sq_sqrt (by positivity)]
  exact lt_trans (by norm_num : (1.05375:ℝ) < 1.05379) (rayleigh_margin hm hα ha' hi hi' hj)

end
end GaussianComparison.Attention.Shortcut
