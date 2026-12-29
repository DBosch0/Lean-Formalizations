import GaussianComparison.Attention.ShortcutSeparation
import GaussianComparison.Attention.ShortcutRefreshLaw

/-! Paper VII, Section 6. Quadratic return for a reused Gaussian design. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

def quadraticTarget (b α : ℝ) :=
  (b+tau teacherLaw/4)*(energyMean/(4*α))+thirdMean/(4*α)^2

private def evalReturn (x : Fin 8 → ℝ) :=
  scalarReturn (x 0) (x 1/(4*x 2)) (x 3) (x 4) (x 5) (x 6) (x 7)

theorem return_neighbourhood (b : ℝ) {α ε : ℝ} (ha : 0 < α) (hi : 0 < energyMean)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ < energyMean ∧
    ∀ b' h a A L U V W : ℝ, |b'-b| < δ → |h-1| < δ → |a-α| < δ →
    |A-energyMean| ≤ δ → |L-0| ≤ δ → |U-tau teacherLaw/4| ≤ δ → |V-0| ≤ δ →
    |W-thirdMean| ≤ δ →
    |scalarReturn b' (h/(4*a)) A L U V W - quadraticTarget b α| < ε := by
  let x : Fin 8 → ℝ := ![b,1,α,energyMean,0,tau teacherLaw/4,0,thirdMean]
  have hc : ContinuousAt evalReturn x := by
    have h₂ : 4*x 2 ≠ 0 := mul_ne_zero (by norm_num) ha.ne'
    have h₃ : x 3 ≠ 0 := hi.ne'
    have hc (i : Fin 8) : ContinuousAt (fun y : Fin 8 → ℝ => y i) x := (continuous_apply i).continuousAt
    have hh := (hc 1).div (continuousAt_const.mul (hc 2)) h₂
    have hR := ((hc 3).mul hh).sqrt
    have hq := hh.sub (((hR.mul (hc 4)).div (hc 3)) h₃)
    exact ((hc 0).mul (hR.pow 2)).add ((((hR.pow 2).mul (hc 5)).add
      (((continuousAt_const (y := (2:ℝ))).mul hR).mul hq |>.mul (hc 6))).add ((hq.pow 2).mul (hc 7)))
  have hx : evalReturn x = quadraticTarget b α :=
    scalar_return_target b (tau teacherLaw) thirdMean hi.le ha
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff.mp hc ε he
  rw [hx] at hh
  let δ := min (min (r/2) (1/2)) (energyMean/2)
  have hd : δ ≤ r/2 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨δ,by unfold δ; positivity,(min_le_left _ _).trans (min_le_right _ _),
    lt_of_le_of_lt (min_le_right _ _) (by linarith),?_⟩
  intro b' h a A L U V W h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hδ : δ < r := by linarith
  have ht := hh (x := ![b',h,a,A,L,U,V,W]) (by
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    fin_cases i
    · exact h₁.trans hδ
    · exact h₂.trans hδ
    · exact h₃.trans hδ
    · exact h₄.trans_lt hδ
    · exact h₅.trans_lt hδ
    · exact h₆.trans_lt hδ
    · exact h₇.trans_lt hδ
    · exact h₈.trans_lt hδ)
  rw [Real.dist_eq] at ht
  exact ht

theorem returnBox_bounds {n : ℕ} {z u : Fin n → ℝ × ℝ} {δ : ℝ}
    (h : returnBox δ (mixedRows z u)) :
    let q := mixedRows z u
    |average blockEnergy z - energyMean| ≤ δ ∧
    |average noiseDot q - 0| ≤ δ ∧
    |average noiseForm q - tau teacherLaw/4| ≤ δ ∧
    |average crossForm q - 0| ≤ δ ∧
    |average thirdForm z - thirdMean| ≤ δ := by
  obtain ⟨a,b,c,d,e⟩ := return_means
  intro q
  rw [← a,← c,← e]
  refine ⟨h 0,?_,h 2,?_,h 4⟩
  · rw [← b]
    exact h 1
  · rw [← d]
    exact h 3


variable {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ}

theorem quadratic_limit {α b : ℝ} (ha : 0 < α) (hi : 0 < energyMean)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hn : Tendsto N atTop atTop) (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hg : Tendsto (fun d => 1-2*ρ d) atTop (𝓝 b))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun d => (splitLaw (F d) (N d)).real
      {p | ε ≤ |(residualStats (v d) (ρ d) p.1 p.2).2-quadraticTarget b α|})
      atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hδ₁,hδ₂,hh⟩ := return_neighbourhood b ha hi he
  have ht := (projected_radius_limit hd hv (show 0 < δ/2 by positivity)
    (by linarith)).add (returnBox_limit hn hδ)
  rw [add_zero] at ht
  simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hv,eventually_gt_atTop 0,Metric.tendsto_nhds.mp hr δ hδ,
    Metric.tendsto_nhds.mp hg δ hδ] with d h₁ hd' h₂ h₃
  rw [Real.dist_eq] at h₂ h₃
  apply contraction_transfer h₁
  intro z y X hy hx
  have hp : 0 < ‖transversePart (v d) y‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _),zero_pow (by decide : 2 ≠ 0),zero_div] at hy
    linarith [(abs_lt.mp hy).1]
  simp only [freshFields,safeAxis,ite_eq_left hp] at hx
  obtain ⟨ha₁,ha₂,ha₃,ha₄,ha₅⟩ := returnBox_bounds hx
  have hz : 0 < energySum z := by
    have hpos : 0 < average blockEnergy z := by linarith [(abs_le.mp ha₁).1]
    by_contra! h
    exact (not_le_of_gt hpos) (div_nonpos_of_nonpos_of_nonneg h (by positivity))
  rw [safeRows,ite_eq_left hz,scalar_return_identity h₁ hp hz]
  have heq : noiseRatio (N d) (v d) y =
      (‖transversePart (v d) y‖^2/d)/(4*((N d:ℝ)/d)) := by
    rw [← mul_div_assoc,div_div_div_cancel_right₀ (by positivity : (d:ℝ) ≠ 0)]
    rfl
  rw [heq]
  exact hh _ _ _ _ _ _ _ _ h₃ hy h₂ ha₁ ha₂ ha₃ ha₄ ha₅


theorem half_gaussian_limits {α b : ℝ} (ha : 0 < α) (hi : 0 < energyMean)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hn : Tendsto N atTop atTop) (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hg : Tendsto (fun d => 1-2*ρ d) atTop (𝓝 b)) :
    HalfLimits v N ρ (b+tau teacherLaw/4) (b+beta teacherLaw)
      (√(energyMean/(4*α))) (thirdMean/(4*α)^2) :=
  half_of_quadratic ha hd hv hn hr hg (quadratic_limit ha hi hd hv hn hr hg)

theorem exact_gaussian_limits {α : ℝ} (ha : 2 ≤ α) (hu : α ≤ 4) (hi : 0 < energyMean)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, ‖v d‖ = 1)
    (hr : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    let pen := fun d : ℕ => 0.01/((N d:ℝ)/d)
    (∀ᶠ d in atTop, |1-2*pen d| ≤ 2) ∧
    ThreeLimits v N pen (1-0.02/α+tau teacherLaw/4) (1-0.02/α+beta teacherLaw)
      (√(energyMean/(4*α))) (thirdMean/(4*α)^2) := by
  intro pen
  have hα : 0 < α := by linarith
  have hl := hr.eventually (lt_mem_nhds (show 1 < α by linarith))
  have hn : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [hl,eventually_gt_atTop 0] with d hx hd'
    have hy := (lt_div_iff₀ (by exact_mod_cast hd' : (0:ℝ) < d)).mp hx
    rw [one_mul] at hy
    exact_mod_cast hy.le
  have hb : ∀ᶠ d in atTop, |1-2*pen d| ≤ 2 := by
    filter_upwards [hl] with d h
    have h' : 1 < (N d:ℝ)/d := h
    have hp : 0 < (N d:ℝ)/d := by linarith
    have hu' : pen d ≤ 0.01 := (div_le_iff₀ hp).mpr (by linarith)
    have hl' : 0 ≤ pen d := div_nonneg (by norm_num) hp.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hg : Tendsto (fun d => 1-2*pen d) atTop (𝓝 (1-0.02/α)) := by
    rw [show 1-0.02/α = 1-2*(0.01/α) by ring]
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.div hr hα.ne').const_mul _)
  exact ⟨hb,(half_gaussian_limits hα hi hd hv hn hr hg).exact_weights hd hv hr ha hu hb⟩


/-- Paper VII, Theorem 6.4. Only scalar integration bounds remain as mathematical inputs. -/
theorem gaussian_separation {u h : ∀ d, F d} {α p c K : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d) ∧ ⟪v d,h d⟫_ℝ = 0 ∧ ‖h d‖ ≤ K)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ha : 2 ≤ α) (hu : α ≤ 4)
    (hm : MomentBox (tau teacherLaw) (beta teacherLaw))
    (hi : 0.0076 ≤ energyMean) (hi' : energyMean ≤ 0.008) (hj : 0.0015 ≤ thirdMean)
    (hp : 1/2 < p) (hc : 0 < c) (hk : 0 ≤ K) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | ¬ escapeSeparated (u d) (v d) (c • v d + h d) α d p b (0.01/((N d:ℝ)/d)) X})
        atTop (𝓝 0) := by
  obtain ⟨hr,hl⟩ := exact_gaussian_limits ha hu (by linarith) hd
    (hv.mono fun _ hh => hh.1.unitV) hN
  exact hl.separation hd hv hN ha hu hr hm hi hi' hj hp hc hk

end
end GaussianComparison.Attention.Shortcut
