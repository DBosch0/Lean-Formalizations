import GaussianComparison.Attention.ShortcutExactDistance
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module Metric
open scoped InnerProductSpace
noncomputable section

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {α l r₀ G : ℝ}

theorem tested_norm (h : FixedData N u v w α l) (a b : ℝ) (ha : a ≠ 0)
    (hr : Tendsto r atTop (𝓝 r₀)) (hp : 0 < r₀) (g : ℕ → ℝ) (k : ℕ) :
    ∃ M : ℝ, ∀ᶠ s in trainingFilter F N,
      ‖testedState (u s.1) (v s.1) (w s.1) a b (r s.1) s.1 g k s.2‖ ≤ M := by
  let m := (limitRun a b l r₀ (1-2*(0.01/α)) α ha h.positive g k).values.2.2
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hrp := hr.eventually (lt_mem_nhds hp)
  have ht : Tendsto (fun s : Σ d, TrainingPairs (F d) (N d) =>
      ‖testedState (u s.1) (v s.1) (w s.1) a b (r s.1) s.1 g k s.2‖ / r s.1)
      (trainingFilter F N) (𝓝 m) := (fixed_time h a b ha hr hrp 0.01 g k).snd_nhds.snd_nhds
  refine ⟨m*r₀+1,?_⟩
  filter_upwards [(ht.mul (hr.comp hi)).eventually (ge_mem_nhds (lt_add_one _)),
    hi.eventually hrp] with s hs h₁
  simpa only [Function.comp_apply,div_mul_cancel₀ _ h₁.ne'] using hs

theorem fixed_derivative_neighbourhood (h : FixedData N u v w α l)
    (hα : 3.9 ≤ α) (hu : α ≤ 4) (a b : ℝ) (ha : a ≠ 0)
    (hr : Tendsto r atTop (𝓝 r₀)) (hp : 0 < r₀) (g : ℕ → ℝ) (k : ℕ)
    (hG : |G| ≤ 1) (Q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in trainingFilter F N,
      let y := testedState (u s.1) (v s.1) (w s.1) a b (r s.1) s.1 g k s.2
      let X := sampleDesign (v s.1) s.1 s.2
      ∀ z : F s.1, ‖y-z‖ < δ → ∀ p : ℝ, |1-2*p| ≤ 1 →
        Q < ‖fderiv ℝ (update X p (G • u s.1)) z‖ := by
  obtain ⟨M,hM⟩ := tested_norm h a b ha hr hp g k
  obtain ⟨δ,hδ,hd⟩ := fixed_distance h hα hu a b ha hr hp g k hG
    (by unfold blockCap energyCap; positivity : 0 ≤ blockCap (M+1) |Q|)
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  refine ⟨min δ 1,by positivity,?_⟩
  filter_upwards [hd,hM,hi.eventually h.axes,gaussian_exclusion h.dimension hα hu h.ratio v]
    with s hs hm hx he
  intro y X z hz p hr'
  by_contra! hq
  have hg : ‖G • u s.1‖ ≤ 1 := by rw [norm_smul,Real.norm_eq_abs,hx.1.unitU,mul_one]; exact hG
  have hy : ‖y‖ ≤ M := hm
  have hw : ‖z‖ ≤ M+1 := by
    have hh := norm_sub_norm_le z y
    rw [norm_sub_rev] at hh
    linarith [(lt_min_iff.mp hz).2]
  exact (lt_min_iff.mp hz).1.not_ge (hs z (he _ _ _ _ _ hg hr' hw (hq.trans (le_abs_self _))))

theorem fixed_divergence (h : FixedData N u v w α l)
    (hα : 3.9 ≤ α) (hu : α ≤ 4) (a b : ℝ) (ha : a ≠ 0)
    (hr : Tendsto r atTop (𝓝 r₀)) (hp : 0 < r₀) (g : ℕ → ℝ) (k : ℕ)
    (hG : |G| ≤ 1) :
    Tendsto (fun s : Σ d, TrainingPairs (F d) (N d) =>
      ‖fderiv ℝ (update (sampleDesign (v s.1) s.1 s.2) (0.01*s.1/N s.1) (G • u s.1))
        (testedState (u s.1) (v s.1) (w s.1) a b (r s.1) s.1 g k s.2)‖)
      (trainingFilter F N) atTop := by
  refine tendsto_atTop.mpr fun Q => ?_
  obtain ⟨δ,hδ,hd⟩ := fixed_derivative_neighbourhood h hα hu a b ha hr hp g k hG Q
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hh : 0.01/α < 1 := (div_lt_iff₀ h.positive).mpr (by linarith)
  filter_upwards [hd,hi.eventually ((regularization_limit h.positive h.ratio 0.01).eventually
    (gt_mem_nhds hh))] with s hs hp'
  exact (hs _ (by rwa [sub_self,norm_zero]) _ (abs_le.mpr (by
    have : 0 ≤ (0.01:ℝ)*s.1/N s.1 := by positivity
    constructor <;> linarith))).le

theorem fixed_trap_distance (h : FixedData N u v w α l)
    (hα : 3.9 ≤ α) (hu : α ≤ 4) (a b : ℝ) (ha : a ≠ 0)
    (hr : Tendsto r atTop (𝓝 r₀)) (hp : 0 < r₀) (g : ℕ → ℝ) (k : ℕ)
    (hG : |G| ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in trainingFilter F N,
      let y := testedState (u s.1) (v s.1) (w s.1) a b (r s.1) s.1 g k s.2
      let X := sampleDesign (v s.1) s.1 s.2
      ∀ p : ℝ, |1-2*p| ≤ 1 → ∀ x R, GateTrap (update X p (G • u s.1)) x R →
        ∀ z ∈ closedBall x R, δ ≤ ‖y-z‖ := by
  obtain ⟨δ,hδ,hd⟩ := fixed_derivative_neighbourhood h hα hu a b ha hr hp g k hG 1
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd] with s hs
  intro y X p hp x R ht z hz
  exact le_of_not_gt fun he => (hs z he p hp).not_ge (trap_derivative ht (smooth_gate _ _ _) hz).le

end
end GaussianComparison.Attention.Shortcut
