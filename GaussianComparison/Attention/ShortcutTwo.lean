import GaussianComparison.Attention.ShortcutRestorationOpen
import GaussianComparison.Attention.ShortcutSimplexMatched

/-! Paper VII, Theorem 7.2. One raw neighbourhood covers the band and every long matched schedule. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {ρ M S p γ k l δ ε : ℝ} {f s : ℝ → Plane}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} {m pad K J : ℕ} {Q : Fin m → E} {B R d : ℝ}

theorem SignedDesign.off_on (h : SignedDesign u v Q pad B R d δ) {x y : Plane}
    (hr : reaches (signedPlane (1-2*l) δ 1) ((signedPlane (1-2*l) δ 0)^[K] x) y) :
    let X := simplexDesign pad v Q B R d
    reaches (update X l u) ((update X l 0)^[K] (embedPair u v x)) (embedPair u v y) := by
  have hi := h.frame.lift_reaches h.axes h.weights hr
  rw [one_smul,← h.frame.iter_plane h.axes h.weights,zero_smul] at hi
  exact hi

theorem SignedDesign.matched (h : SignedDesign u v Q pad B R d δ) {x y : Plane}
    (hr : MatchedLimits (signedPlane (1-2*l) δ 1) (signedPlane (1-2*l) δ 0)
      (ε,ε) x y K J) :
    let X := simplexDesign pad v Q B R d
    MatchedLimits (update X l u) (update X l 0) (ε • (u+v)) (embedPair u v x)
      (embedPair u v y) K J := by
  have h₁ := h.off_on ((shift_reaches _ _ _ J).mp hr.1)
  have h₂ := h.off_on hr.2
  have hi := h.frame.iter_plane h.axes h.weights l 1 (ε,ε) J
  have he : embedPair u v (ε,ε) = ε • (u+v) := by simp [embedPair,smul_add]
  rw [one_smul,he] at hi
  dsimp only at h₁ h₂
  rw [he] at h₁
  rw [← hi] at h₂
  exact ⟨(shift_reaches _ _ _ J).mpr h₁,h₂⟩

omit [InnerProductSpace ℝ E] in
theorem TwoSchedules.matched {F G : E → E} {w x y : E} {T D J₀ : ℝ}
    (h : TwoSchedules F G w x y T D K J₀) (hj : J₀ ≤ (J:ℝ)) :
    MatchedLimits F G w x y K J := by
  exact ⟨(shift_reaches _ _ _ J).mpr h.forward,h.reverse _ hj⟩

theorem SignedBranches.both (h : SignedBranches ρ M S f s)
    (hp : 0 < p) (hg : 0 < γ) (hk : scaleAt ρ p γ < k) (hu : k < reverseCap ρ γ) (D : ℝ) :
    ∃ j₀ > 0, ∀ᶠ n : ℕ in atTop,
      let δ := (n:ℝ)^(-γ)
      let ε := (n:ℝ)^(-p)
      let K := ⌈k*log n⌉₊
      let F := signedPlane ρ δ 1
      let G := signedPlane ρ δ 0
      D ≤ scaleAt ρ p γ*log n ∧ scaleAt ρ p γ*log n+D ≤ (K:ℝ) ∧
      reaches F (G^[K] (f δ)) (f δ) ∧
      ∀ J : ℕ, j₀*log n ≤ (J:ℝ) → MatchedLimits F G (ε,ε) (f δ) (s δ) K J := by
  have hs : 0 < scaleAt ρ p γ := (h.rates.triple.first_positive hp).trans_le (le_max_left _ _)
  obtain ⟨j₀,hj,ht⟩ := h.matched_dimension hp hg hk hu
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨j₀,hj,?_⟩
  filter_upwards [ht,hl.eventually (h.reverse_root hg (hs.trans hk) hu),
    (hl.const_mul_atTop hs).eventually (eventually_ge_atTop D),
    (hl.const_mul_atTop (sub_pos.mpr hk)).eventually (eventually_ge_atTop D),
    eventually_gt_atTop (0:ℕ)] with n h₁ h₂ h₃ h₄ hn
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply,shrinkBy_power _ hpos] at h₂
  refine ⟨h₃,?_,h₂,h₁⟩
  change D ≤ (k-scaleAt ρ p γ)*log n at h₄
  exact le_trans (by linarith) (Nat.le_ceil (k*log n))


theorem simplex_ridge {α : ℝ} (hl : 2 ≤ α) :
    SimplexRates (1-2*(0.01/α)) ∧ 1-2*(0.01/α) = 1-0.02/α := by
  have hp : 0 < α := by linarith
  refine ⟨⟨?_,by have := div_pos (by norm_num : (0:ℝ) < 0.01) hp; linarith⟩,by ring⟩
  have hi : 0.01/α ≤ 0.005 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

theorem SignedBranches.two (h : SignedBranches (1-2*l) M S f s)
    (hp : 0 < p) (hg : 0 < γ) (hk : scaleAt (1-2*l) p γ < k)
    (hu : k < reverseCap (1-2*l) γ) :
    ∃ D j₀ : ℝ, 0 < D ∧ 0 < j₀ ∧ ∀ᶠ n : ℕ in atTop,
      let δ := (n:ℝ)^(-γ)
      let ε := (n:ℝ)^(-p)
      let K := ⌈k*log n⌉₊
      let T := scaleAt (1-2*l) p γ*log n
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
        {u v : V} {m pad : ℕ} {Q : Fin m → V} {B R d : ℝ},
        SignedDesign u v Q pad B R d δ →
        let X := simplexDesign pad v Q B R d
        let x := embedPair u v (f δ)
        let y := embedPair u v (s δ)
        let w := ε • (u+v)
        let F := update X l u
        let G := update X l 0
        StrongSink F x ∧ StrongSink F y ∧
        0.5 < ⟪u,x⟫_ℝ ∧ |⟪v,x⟫_ℝ| < 0.01 ∧ 0.5 < ⟪v,y⟫_ℝ ∧ |⟪u,y⟫_ℝ| < 0.01 ∧
        TwoSchedules F G w x y T D K (j₀*log n) ∧
        ∀ r > 0, ∃ U ∈ 𝓝 (tokenDesign pad v Q B R), IsOpen U ∧
          0 < Measure.pi (fun _ : PairSlots m pad => tokenLaw V) U ∧ ∀ Y ∈ U,
          let F' := rawUpdate v d l u Y
          let G' := rawUpdate v d l 0 Y
          ∃ x' y', dist x' x < r ∧ dist y' y < r ∧
            StrongSink F' x' ∧ StrongSink F' y' ∧ TwoSchedules F' G' w x' y' T D K (j₀*log n) := by
  obtain ⟨D,hD,ht⟩ := h.strong_band hp hg
  obtain ⟨j₀,hj,hb⟩ := h.both hp hg hk hu D
  refine ⟨D,j₀,hD,hj,?_⟩
  filter_upwards [ht,hb] with n ha hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  dsimp only
  intro V _ _ _ _ _ u v m pad Q B R d hw
  obtain ⟨hs,hx,hy,hz,hv⟩ := ha hw
  have hl := (hs.selection 0).1 (by rw [Nat.cast_zero]; exact sub_nonneg.mpr h₁)
  have hf := (hs.selection _).2 h₂
  have hr := hw.off_on h₃
  have hm : ReverseAll (update (simplexDesign pad v Q B R d) l u)
      (update (simplexDesign pad v Q B R d) l 0) ((n:ℝ)^(-p) • (u+v))
      (embedPair u v (f ((n:ℝ)^(-γ)))) ⌈k*log n⌉₊ (j₀*log n) :=
    fun J hJ => (hw.matched (h₄ J hJ)).2
  exact ⟨hs.fast,hs.slow,hx,hy,hz,hv,⟨hs.selection,hf,hm⟩,
    fun _ he => hs.raw_schedules hl hr hf hm he⟩


theorem padded_count {m n : ℕ} {α : ℝ} (hl : 2 ≤ α) (hu : α ≤ 4)
    (hn : (n:ℝ) = α*((m:ℝ)+1)) :
    Fintype.card (PairSlots m (n-2*m)) = n ∧
      (Fintype.card (PairSlots m (n-2*m)):ℝ) ≤ 4*((m:ℝ)+1) := by
  have ht : (2:ℝ)*m ≤ n := by
    rw [hn]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have he : 2*m ≤ n := by exact_mod_cast ht
  have hc : Fintype.card (PairSlots m (n-2*m)) = n := by
    simp only [PairSlots,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [hc,hn]
  exact ⟨rfl,mul_le_mul_of_nonneg_right hu (by positivity)⟩

theorem ranking_near {x y : E} (h : Axes u v)
    (hx : 0.5 < ⟪u,x⟫_ℝ) (hv : |⟪v,x⟫_ℝ| < 0.01)
    (hy : dist y x < 0.1) : |⟪v,y⟫_ℝ| < |⟪u,y⟫_ℝ| := by
  have hd (a : E) (ha : ‖a‖ = 1) :
      |⟪a,y⟫_ℝ-⟪a,x⟫_ℝ| < 0.1 := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_lt (by rwa [ha,one_mul,← dist_eq_norm])
  have hl := (abs_lt.mp (hd u h.unitU)).1
  have hu := (abs_sub_abs_le_abs_sub ⟪v,y⟫_ℝ ⟪v,x⟫_ℝ).trans_lt (hd v h.unitV)
  linarith [le_abs_self ⟪u,y⟫_ℝ]

end
end GaussianComparison.Attention.Shortcut
