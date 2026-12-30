import GaussianComparison.Quant.HaarScore

namespace GaussianComparison.Quant.HaarMenu
open Filter Topology MeasureTheory ProbabilityTheory Finset Consistency Pooling
open PooledRisk Profile ProfileMetric ProfileSeries
noncomputable section
variable {J : Type*} [Fintype J] [Nonempty J] {D : Type*} [MeasurableSpace D]
    {μ : Measure D}

def largest (s : J → ℝ) (Y : J → D → ℝ) (ω : D) :=
  univ.sup' univ_nonempty fun j => |Y j ω-s j|
def best (Y : J → D → ℝ) (ω : D) := univ.inf' univ_nonempty fun j => Y j ω

omit [Fintype J] [Nonempty J] in
theorem extreme (Y : J → D → ℝ) (h : ∀ j, Integrable (Y j) μ)
    (u : Finset J) (hu : u.Nonempty) :
    Integrable (fun ω => u.sup' hu (fun j => Y j ω)) μ ∧
    Integrable (fun ω => u.inf' hu (fun j => Y j ω)) μ := by
  classical
  induction hu using Finset.Nonempty.cons_induction with
  | singleton j => simpa using h j
  | cons j u hj hu ih =>
    simp only [sup'_cons hu,inf'_cons hu]
    exact ⟨(h j).sup ih.1,(h j).inf ih.2⟩

theorem errors [IsProbabilityMeasure μ] (s : J → ℝ) (Y : J → D → ℝ)
    (h : ∀ j, Integrable (Y j) μ) :
    Integrable (largest s Y) μ :=
  (extreme (fun j ω => |Y j ω-s j|) (fun j => ((h j).sub (integrable_const _)).abs)
    _ univ_nonempty).1

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ν : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ν n)] {s : ℕ → J → ℝ} {Y : ∀ n, J → Ω n → ℝ}

theorem maximum (hy : ∀ n j, Integrable (Y n j) (ν n))
    (hs : ∀ j, Tendsto (fun n => risk (ν n) (Y n j) (s n j)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, largest (s n) (Y n) ω ∂ν n) atTop (𝓝 0) := by
  refine Consistency.menu ν Y s hy hs _ (fun n => errors _ _ (hy n)) ?_
  intro n ω
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |Y n i ω-s n i|)
  exact ⟨(abs_nonneg _).trans_eq he.symm,Or.inl ⟨i,he.le⟩⟩

theorem regret (hy : ∀ n j, Integrable (Y n j) (ν n))
    (hs : ∀ j, Tendsto (fun n => risk (ν n) (Y n j) (s n j)) atTop (𝓝 0))
    (pick : ℕ → J) (hp : ∀ n j, s n (pick n) ≤ s n j) :
    Tendsto (fun n => ∫ ω, Y n (pick n) ω - best (Y n) ω ∂ν n) atTop (𝓝 0) := by
  refine Consistency.menu ν Y s hy hs _ (fun n =>
    (hy n (pick n)).sub (extreme _ (hy n) _ univ_nonempty).2) ?_
  intro n ω
  obtain ⟨i,_,he⟩ := exists_mem_eq_inf' univ_nonempty (fun i => Y n i ω)
  exact ⟨sub_nonneg.mpr (inf'_le _ (mem_univ (pick n))),
    Or.inr ⟨pick n,i,hp n i,le_of_eq (congrArg (fun x => Y n (pick n) ω-x) he)⟩⟩

structure Groups (ν : ∀ n, Measure (Ω n)) (s : ℕ → ℝ) (X : ∀ n, Ω n → ℝ) where
  a : ℝ
  h : ℝ
  v : ℝ
  b : Rotation.Params
  c : Config b a h
  hv : 0 < v
  B : ℕ → Cloud (Batch a h v)
  grows : ∀ N, ∀ᶠ n in atTop, ∀ i, N ≤ dim ((B n).x i).base
  columns : ∀ n i, Fin ((B n).x i).r → Ω n → ℝ
  haar : ∀ n i j, IdentDistrib (columns n i j) (loss c (col ((B n).x i) j))
    (ν n) (law (col ((B n).x i) j))
  realised : ∀ n, X n = Consistency.mix (B n) fun i =>
    Consistency.mix (pack ((B n).x i)).c (columns n i)
  predicted : ∀ n, s n = HaarScore.pooled c hv (B n)

variable {p : ℕ → ℝ} {X : ∀ n, Ω n → ℝ}

def Tight (G : Groups ν p X) :=
  ∀ q : ℚ, 0 < q → Tendsto (fun n => (G.B n).avg (varL (q:ℝ))) atTop (𝓝 0)

theorem single (G : Groups ν p X) (ht : Tight G) :
    (∀ n, Integrable (X n) (ν n)) ∧
    Tendsto (fun n => risk (ν n) (X n) (p n)) atTop (𝓝 0) := by
  have hi (n i j) := (G.haar n i j).integrable_iff.mpr (ProfileSeries.integrable _ _)
  simp only [G.realised,G.predicted]
  exact ⟨fun n => integrable_mix _ _ fun i => integrable_mix _ _ (hi n i),
    HaarScore.predict _ _ _ ht G.grows _ _ hi (fun n i j t =>
      ((G.haar n i j).comp (show Measurable (fun x : ℝ => |x-t|) by fun_prop)).integral_eq)⟩

theorem pool (G : ∀ j, Groups ν (fun n => s n j) (fun n => Y n j))
    (ht : ∀ j, Tight (G j)) (pick : ℕ → J) (hp : ∀ n j, s n (pick n) ≤ s n j) :
    Tendsto (fun n => ∫ ω, largest (s n) (Y n) ω ∂ν n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, Y n (pick n) ω - best (Y n) ω ∂ν n) atTop (𝓝 0) := by
  have h (j) := single (G j) (ht j)
  exact ⟨maximum (fun n j => (h j).1 n) (fun j => (h j).2),
    regret (fun n j => (h j).1 n) (fun j => (h j).2) pick hp⟩

end
end GaussianComparison.Quant.HaarMenu
