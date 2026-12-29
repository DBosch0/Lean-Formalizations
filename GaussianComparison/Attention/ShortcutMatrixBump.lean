import GaussianComparison.Attention.ShortcutFieldBump
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

def matrixBump (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) (G A B : ℝ)
    (M : E →L[ℝ] ExposureRows n) :=
  average (fieldBump A B) (r • matrixField M u (matrixIter M u v w r ρ g t) G)

theorem matrixBump_cont (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) (G A B : ℝ) :
    Continuous (matrixBump (n := n) u v w r ρ g t G A B) := by
  have h := matrixIter_cont (n := n) u v w r ρ g t
  unfold matrixBump average fieldBump fieldTent matrixField
  fun_prop

theorem ArrayPath.bump {t : ℕ} {s : ExposureState E n} {e : Fin (t+3) → E}
    {D : ArrayState n t} {k l : Fin (t+3)} {u v w : E} {r ρ : ℝ} {g : ℕ → ℝ}
    (h : ArrayPath s e D k l u v w r ρ g) (G A B : ℝ) (X : TrainingPairs E n) :
    matrixBump u v w r ρ g t G A B (completeExposure s X) =
      average (fieldBump A B) (r • D.field k G) := by
  unfold matrixBump matrixField
  rw [h.path,← h.pos,h.valid.chart.forward,synthesize_inner h.valid.chart.ortho]
  rfl

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {ρ : ℝ} {g : ℕ → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω} {t : ℕ}
  {S : LimitState μ t}
attribute [local instance] JointLaw.space JointLaw.prob


theorem JointLaw.bump [IsProbabilityMeasure μ] (J : JointLaw N u v w r ρ g S)
    (hn : Tendsto N atTop atTop) {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) (hp : 0 < r₀)
    (G A : ℝ) {B : ℝ} (hb : 0 < B) :
    ∃ m : ℝ, 0 < m ∧ Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      matrixBump (u x.1) (v x.1) (w x.1) (r x.1) ρ g t G A B (colMap x.2))
      (probable (fun d => sampleLaw (tokenLaw (F d)) (N d))) (𝓝 m) := by
  have hll := sample_rows_lln (P := J.P) (Z := J.Z) hn J.rows
  have ht := ((J.approx.field G).scale (hr.comp (probable_index J.P))).bump A B
  have hi := (ht.1.lp 1 (by norm_num)).integrable le_rfl
  refine ⟨_,bump_pos (a := A) hb S.fresh hp.ne' (S.base G) hi,?_⟩
  exact J.transfer (fun d => matrixBump (u d) (v d) (w d) (r d) ρ g t G A B)
    (Eventually.of_forall fun _ => (matrixBump_cont _ _ _ _ _ _ _ _ _ _).measurable)
    (ht.mean hll) (fun _ _ _ h X => h.bump G A B X)

theorem gaussian_matrix_bump (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (a b : ℝ) (ha : a ≠ 0) {l r₀ α : ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 l))
    (hr : Tendsto r atTop (𝓝 r₀)) (hα : 0 < α) (hn : Tendsto N atTop atTop)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (ρ : ℝ) (g : ℕ → ℝ) (k : ℕ)
    (hp : 0 < r₀) (G A : ℝ) {B : ℝ} (hb : 0 < B) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ x in probable (fun d => sampleLaw (tokenLaw (F d)) (N d)),
      matrixBump (e x.1 0) (e x.1 1) (synthesize (e x.1) ![a,b,c x.1])
        (r x.1) ρ g k G A B (colMap x.2) ≥ m := by
  have h : (limitRun a b l r₀ ρ α ha hα g k).Coupled N
      (fun d => e d 0) (fun d => e d 1) (fun d => synthesize (e d) ![a,b,c d]) r ρ g := by
    induction k with
    | zero => exact ⟨jointStart N e he a b l ha hc r ρ g⟩
    | succ k ih =>
      rw [limitRun]
      exact ih.next hd hn hr hα hrat
  generalize limitRun a b l r₀ ρ α ha hα g k = R at h
  let := R.measurable
  let := R.topology
  let := R.prob
  obtain ⟨J⟩ := h
  obtain ⟨m,hm,ht⟩ := J.bump hn hr hp G A hb
  exact ⟨m/2,half_pos hm,ht.eventually (le_mem_nhds (half_lt_self hm))⟩
end
end GaussianComparison.Attention.Shortcut
