import GaussianComparison.Attention.ShortcutArrayState
import GaussianComparison.Attention.ShortcutChiLimit

/-! Theorem 6.2. Fixed-time convergence for the coordinate algorithm, on one
sample of independent row histories with arbitrary coupled radii. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

variable {I : Type*} {L : Filter I} {n : I → ℕ} {t : ℕ}

structure ArrayRun (n : I → ℕ) (t : ℕ) where
  R : LimitRun t
  eval : ∀ i, (Fin (n i) → R.space × FieldPair) → ArrayState (n i) t

def ArrayRun.Valid (A : ArrayRun n t) (L : Filter I) :=
  letI := A.R.measurable
  letI := A.R.topology
  letI := A.R.prob
  ∀ z : ∀ i, Fin (n i) → A.R.space × FieldPair,
    RowsLLN L (A.R.law.prod (pairLaw (1/4))) z →
    StateApprox L z (fun i => A.eval i (z i)) A.R.state

def firstRun (n : I → ℕ) (u v l : ℝ) (hu : u ≠ 0) (a : I → ℝ) : ArrayRun n 0 where
  R := ⟨Quad,inferInstance,inferInstance,inferInstance,inferInstance,fourLaw,inferInstance,
    startLimit u v l hu⟩
  eval i z := startArray u v (a i) z

theorem firstRun_valid {u v l : ℝ} (hu : u ≠ 0) {a : I → ℝ} (ha : Tendsto a L (𝓝 l)) :
    (firstRun n u v l hu a).Valid L :=
  fun z _ => start_approx hu ha z

def ArrayRun.next (A : ArrayRun n t) (r₀ g ρ d : ℝ) (hd : 0 < d) (r c : I → ℝ) :
    ArrayRun n (t+1) :=
  letI := A.R.measurable
  letI := A.R.topology
  ⟨A.R.next r₀ g ρ d hd,fun i z =>
    (A.eval i (fun j => (z j).1)).advance A.R.state.pos (r i) g ρ (c i) (fun j => (z j).2)⟩

theorem RowsLLN.fst {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : ∀ i, Fin (n i) → Ω × FieldPair}
    (h : RowsLLN L (μ.prod (pairLaw (1/4))) z) :
    RowsLLN L μ (n := n) (fun i j => (z i j).1) := by
  intro f hf
  have hl : Moments (μ.prod (pairLaw (1/4))) (fun w => f w.1) :=
    ⟨hf.cont.comp continuous_fst,fun p hp =>
      (hf.lp p hp).comp_measurePreserving measurePreserving_fst⟩
  have ht := h _ hl
  rw [integral_fun_fst f,probReal_univ,one_smul] at ht
  exact ht

theorem ArrayRun.Valid.next {A : ArrayRun n t} (h : A.Valid L)
    {r₀ d : ℝ} (hd : 0 < d) (g ρ : ℝ) {r c : I → ℝ}
    (hr : Tendsto r L (𝓝 r₀)) (hc : Tendsto c L (𝓝 d)) :
    (A.next r₀ g ρ d hd r c).Valid L := by
  let := A.R.measurable
  let := A.R.topology
  let := A.R.opens
  let := A.R.second
  let := A.R.prob
  intro z hz
  have hl : RowsLLN L ((A.R.law.prod (pairLaw (1/4))).prod (pairLaw (1/4)))
      (n := n) z := hz
  exact (h _ hl.fst).advance hr hc hd g ρ hl.fst (fun i j => (z i j).2) hl


def arrayRun (n : I → ℕ) (u v l r₀ ρ α : ℝ) (hu : u ≠ 0) (hα : 0 < α)
    (g : ℕ → ℝ) (a r : I → ℝ) (c : ℕ → I → ℝ) : (k : ℕ) → ArrayRun n k
  | 0 => firstRun n u v l hu a
  | k+1 => (arrayRun n u v l r₀ ρ α hu hα g a r c k).next r₀ (g k) ρ
      (1/2/√α) (by positivity) r (c k)

variable {u v l r₀ ρ α : ℝ} {a r : I → ℝ} {c : ℕ → I → ℝ}

theorem arrayRun_limit (hu : u ≠ 0) (hα : 0 < α) (g : ℕ → ℝ) (k : ℕ) :
    (arrayRun n u v l r₀ ρ α hu hα g a r c k).R = limitRun u v l r₀ ρ α hu hα g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [arrayRun,limitRun]
    change LimitRun.next _ _ _ _ _ _ = _
    rw [ih]

theorem arrayRun_valid (hu : u ≠ 0) (hα : 0 < α) (g : ℕ → ℝ) (k : ℕ)
    (ha : Tendsto a L (𝓝 l)) (hr : Tendsto r L (𝓝 r₀))
    (hc : ∀ j < k, Tendsto (c j) L (𝓝 (1/2/√α))) :
    (arrayRun n u v l r₀ ρ α hu hα g a r c k).Valid L := by
  induction k with
  | zero => exact firstRun_valid hu ha
  | succ k ih =>
    rw [arrayRun]
    exact (ih (fun j hj => hc j (by omega))).next _ _ _ hr (hc k (by omega))

def ArrayRun.output (A : ArrayRun n t) (i : I) (z : Fin (n i) → A.R.space × FieldPair) :=
  letI := A.R.measurable
  letI := A.R.topology
  (A.eval i z).overlaps A.R.state.pos A.R.state.sem

theorem coordinate_limit (hu : u ≠ 0) (hα : 0 < α) (g : ℕ → ℝ) (k : ℕ)
    (ha : Tendsto a L (𝓝 l)) (hr : Tendsto r L (𝓝 r₀))
    (hc : ∀ j < k, Tendsto (c j) L (𝓝 (1/2/√α))) :
    let A := arrayRun n u v l r₀ ρ α hu hα g a r c k
    letI := A.R.measurable
    letI := A.R.topology
    letI := A.R.prob
    ∀ z : ∀ i, Fin (n i) → A.R.space × FieldPair,
      RowsLLN L (A.R.law.prod (pairLaw (1/4))) z →
      Tendsto (fun i => A.output i (z i)) L
        (𝓝 (limitRun u v l r₀ ρ α hu hα g k).values) := by
  intro A z hz
  let := A.R.measurable
  let := A.R.topology
  let := A.R.prob
  have h := arrayRun_valid (ρ := ρ) (n := n) hu hα g k ha hr hc z hz
  have he : A.R = limitRun u v l r₀ ρ α hu hα g k := arrayRun_limit hu hα g k
  rw [← he]
  exact h.overlaps


variable {D : ℕ → Type*} [∀ d, MeasurableSpace (D d)]
  (P : ∀ d, Measure (D d)) [∀ d, IsProbabilityMeasure (P d)] {N : ℕ → ℕ}

theorem probable_chi (j : ℕ) (hα : 0 < α)
    (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {γ : ∀ d, D d → ℝ} (hγ : ∀ᶠ d in atTop, MeasurePreserving (γ d) (P d) (halfChi (d-j))) :
    Tendsto (fun w : Σ d, D d => γ w.1 w.2 / √(N w.1:ℝ)) (probable P) (𝓝 (1/2/√α)) := by
  rw [probable_iff]
  intro ε he
  apply (halfChi_exposed j hrat hα he).congr'
  filter_upwards [hγ] with d hd
  have hs : MeasurableSet {x : ℝ | ε ≤ |x/√(N d:ℝ) - 1/2/√α|} :=
    measurableSet_le measurable_const (by fun_prop)
  simp only [Real.dist_eq,Measure.real]
  rw [← hd.measure_preimage hs.nullMeasurableSet]
  rfl

theorem gaussian_coordinates (hu : u ≠ 0) (hα : 0 < α) (g : ℕ → ℝ) (k : ℕ)
    (hn : Tendsto N atTop atTop) (hrat : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 l)) (hr : Tendsto r atTop (𝓝 r₀))
    {γ : ℕ → ∀ d, D d → ℝ}
    (hγ : ∀ j < k, ∀ᶠ d in atTop, MeasurePreserving (γ j d) (P d) (halfChi (d-(j+3)))) :
    let A := arrayRun (fun w : Σ d, D d => N w.1) u v l r₀ ρ α hu hα g
      (fun w => a w.1) (fun w => r w.1) (fun j w => γ j w.1 w.2 / √(N w.1:ℝ)) k
    letI := A.R.measurable
    ∀ Z : ∀ d, D d → Fin (N d) → A.R.space × FieldPair,
      (∀ᶠ d in atTop, MeasurePreserving (Z d) (P d)
        (sampleLaw (A.R.law.prod (pairLaw (1/4))) (N d))) →
      Tendsto (fun w : Σ d, D d => A.output w (Z w.1 w.2)) (probable P)
        (𝓝 (limitRun u v l r₀ ρ α hu hα g k).values) := by
  intro A Z hZ
  let := A.R.measurable
  let := A.R.topology
  let := A.R.prob
  have hl : RowsLLN (n := fun w : Σ d, D d => N w.1) (probable P)
      (A.R.law.prod (pairLaw (1/4))) (fun w => Z w.1 w.2) :=
    sample_rows_lln (P := P) (Z := Z) hn hZ
  exact coordinate_limit (n := fun w : Σ d, D d => N w.1) (v := v) (ρ := ρ)
    (a := fun w => a w.1) (r := fun w => r w.1)
    (c := fun j w => γ j w.1 w.2 / √(N w.1:ℝ)) hu hα g k
    (ha.comp (probable_index P)) (hr.comp (probable_index P))
    (fun j hj => probable_chi P (j+3) hα hrat (hγ j hj)) _ hl


theorem ArrayRun.Valid.nonzero {A : ArrayRun n t} (h : A.Valid L)
    (hr : Tendsto r L (𝓝 r₀)) (g : ℝ) :
    letI := A.R.measurable
    letI := A.R.topology
    letI := A.R.prob
    ∀ z : ∀ i, Fin (n i) → A.R.space × FieldPair,
      RowsLLN L (A.R.law.prod (pairLaw (1/4))) z →
      ∀ᶠ i in L, (A.eval i (z i)).resid A.R.state.pos (r i) g ≠ 0 := by
  let := A.R.measurable
  let := A.R.topology
  let := A.R.prob
  let := A.R.opens
  intro z hz
  have hx := h z hz
  exact ((hx.query hr g).residual hx.scores hz).nonzero (A.R.state.positive r₀ g) hz

end
end GaussianComparison.Attention.Shortcut
