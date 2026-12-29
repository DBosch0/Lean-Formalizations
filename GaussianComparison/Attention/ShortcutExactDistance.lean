import GaussianComparison.Attention.ShortcutStripDistance
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def testedState (u v w : E) (a b r d : ℝ) (g : ℕ → ℝ) (k : ℕ) (X : TrainingPairs E n) :=
  exactIter (sampleDesign v d X) u (r • (a • u+b • v+w)) (0.01*d/n) g k

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {α l r₀ G C : ℝ}

private theorem norm_event {I : Type} {L : Filter I} {f : I → ℝ} {m : ℝ} (h : Tendsto f L (𝓝 m)) :
    ∃ K : ℝ, ∀ᶠ x in L, f x ≤ K := ⟨m+1,h.eventually (ge_mem_nhds (lt_add_one m))⟩

set_option maxHeartbeats 600000 in
theorem fixed_distance (h : FixedData N u v w α l) (hα : 3.9 ≤ α) (hu : α ≤ 4)
    (a b : ℝ) (ha : a ≠ 0) (hr : Tendsto r atTop (𝓝 r₀)) (hp : 0 < r₀)
    (g : ℕ → ℝ) (k : ℕ) (hG : |G| ≤ 1) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in trainingFilter F N, ∀ z : F s.1,
      Excludes (sampleDesign (v s.1) s.1 s.2) (G • u s.1) z C →
      δ ≤ ‖testedState (u s.1) (v s.1) (w s.1) a b (r s.1) s.1 g k s.2-z‖ := by
  obtain ⟨A,B,hB,hf⟩ := bump_strip hC
  obtain ⟨z,hz⟩ := h.frame
  let e := fun d => ![u d,v d,z d]
  have he : ∀ᶠ d in atTop, Orthonormal ℝ (e d) := hz.mono fun _ h => h.1
  let W := fun d => synthesize (e d) ![a,b,‖w d‖]
  let q := 0.01/α
  have hn := positive_sample_limit h.positive h.ratio
  have hrp := hr.eventually (lt_mem_nhds hp)
  have ht := regularization_limit h.positive h.ratio 0.01
  obtain ⟨m,hm,ho⟩ := gaussian_matrix_bump h.dimension e he a b ha h.radius hr h.positive hn
    h.ratio (1-2*q) g k hp G A hB
  have hl := gaussian_matrix_limit h.dimension e he a b ha h.radius hr h.positive hn h.ratio (1-2*q) g
  have hb (t : ℕ) : ∃ K : ℝ, ∀ᶠ s in trainingFilter F N,
      ‖matrixIter (colMap s.2) (u s.1) (v s.1) (W s.1) (r s.1) (1-2*q) g t‖ ≤ K := by
    have ht : Tendsto (fun s : Σ d, TrainingPairs (F d) (N d) =>
      ‖matrixIter (colMap s.2) (e s.1 0) (e s.1 1) (W s.1) (r s.1) (1-2*q) g t‖)
      (trainingFilter F N) (𝓝 (limitRun a b l r₀ (1-2*q) α ha h.positive g t).values.2.2) :=
      (hl t).snd_nhds.snd_nhds
    exact norm_event ht
  have h₆ := gaussian_matrix_sixth h.dimension e he a b ha h.radius hr h.positive hn h.ratio (1-2*q) g
  have he' := training_transfer (u := fun d => e d 0) (v := fun d => e d 1) (w := W) (g := g) h.dimension
    (h.axes.mono fun _ h => h.1.unitU) h.positive h.ratio hn hr hrp ht hb h₆ k
      (m/20/(r₀+1)) (by positivity)
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  refine ⟨m/20,by positivity,?_⟩
  filter_upwards [ho,he',hi.eventually hz,hi.eventually h.axes,hi.eventually (hn.eventually
    (eventually_gt_atTop 0)),hi.eventually (hr.eventually (ge_mem_nhds (lt_add_one r₀))),
    gaussian_clean h.dimension hα hu h.ratio] with s hs hdist hz' ax hn' hr' hc
  intro y hy
  have hg : ‖G • u s.1‖ ≤ 1 := by rw [norm_smul,Real.norm_eq_abs,ax.1.unitU,mul_one]; exact hG
  let Y := matrixIter (colMap s.2) (u s.1) (v s.1) (W s.1) (r s.1) (1-2*q) g k
  have hocc : m ≤ occupancy (sampleDesign (v s.1) s.1 s.2) (G • u s.1) (r s.1 • Y) A B := by
    rw [← matrix_occupancy]
    exact hs
  have hd := occupancy_separates (hc.rough _ hg) hf hm hocc hy hn'
  let y₀ := testedState (u s.1) (v s.1) (w s.1) a b (r s.1) s.1 g k s.2
  have hi' : ‖y₀-r s.1 • Y‖ ≤ m/20 := by
    have hw : W s.1 = a • u s.1+b • v s.1+w s.1 := three_initial _ _ _ _ hz'.2 _ _
    have heq : y₀ = exactIter (sampleDesign (v s.1) s.1 s.2) (u s.1)
        (r s.1 • W s.1) (0.01*s.1/N s.1) g k := by rw [hw]; rfl
    rw [heq]
    exact hdist.trans ((mul_le_mul_of_nonneg_left hr' (by positivity)).trans
      (div_mul_cancel₀ _ (by positivity : r₀+1 ≠ 0)).le)
  rw [norm_sub_rev] at hi'
  change m/20 ≤ ‖y₀-y‖
  linarith only [hd,hi',norm_sub_le_norm_sub_add_norm_sub (r s.1 • Y) y₀ y]

end
end GaussianComparison.Attention.Shortcut
