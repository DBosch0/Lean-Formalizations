import GaussianComparison.Attention.ShortcutArray
import GaussianComparison.Attention.ShortcutLimitState

/-! Theorem 6.2. Empirical Gram-Schmidt in the array norm. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

variable {I Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} {L : Filter I} {n : I → ℕ}
  {z : ∀ i, Fin (n i) → Ω} {A B : ∀ i, ExposureRows (n i)} {a b : Ω → FieldPair}

def RowsLLN (L : Filter I) (μ : Measure Ω) (z : ∀ i, Fin (n i) → Ω) : Prop :=
  ∀ g : Ω → ℝ, Moments μ g → Tendsto (fun i => average g (z i)) L (𝓝 (∫ w, g w ∂μ))

theorem PairApprox.add (ha : PairApprox L μ z A a) (hb : PairApprox L μ z B b) :
    PairApprox L μ z (fun i => A i + B i) (a+b) :=
  ⟨ha.1.plus hb.1,ha.2.plus hb.2⟩

theorem PairApprox.sub (ha : PairApprox L μ z A a) (hb : PairApprox L μ z B b) :
    PairApprox L μ z (fun i => A i - B i) (a-b) :=
  ⟨ha.1.minus hb.1,ha.2.minus hb.2⟩

theorem pair_exact (L : Filter I) (z : ∀ i, Fin (n i) → Ω) (ha : PairMom μ a) :
    PairApprox L μ z (fun i j => a (z i j)) a :=
  ⟨array_exact _ _ ha.1,array_exact _ _ ha.2⟩

def arrayLength {k : ℕ} (x : ExposureRows k) := √(rowMass x/(k:ℝ))

theorem PairApprox.length (ha : PairApprox L μ z A a) (hll : RowsLLN L μ z) :
    Tendsto (fun i => arrayLength (A i)) L (𝓝 (starLength μ a)) := by
  simpa only [arrayLength,starLength,rowDot_self] using (ha.dot ha hll).sqrt

theorem arrayLength_eq {k : ℕ} (x : ExposureRows k) :
    arrayLength x = rowLength x / √(k:ℝ) := by
  unfold arrayLength rowLength
  exact sqrt_div (by rw [← rowLength_sq]; positivity) _

variable [IsProbabilityMeasure μ] {t : ℕ}
  {Q : Fin t → ∀ i, ExposureRows (n i)} {q : Fin t → Ω → FieldPair}

theorem PairApprox.scale (ha : PairApprox L μ z A a)
    {c : I → ℝ} {d : ℝ} (hc : Tendsto c L (𝓝 d)) :
    PairApprox L μ z (fun i => c i • A i) (d • a) :=
  ⟨(array_scalar μ z hc).times ha.1,(array_scalar μ z hc).times ha.2⟩

theorem pair_sum (h : ∀ k, PairApprox L μ z (Q k) (q k)) :
    PairApprox L μ z (fun i => ∑ k, Q k i) (∑ k, q k) := by
  suffices ∀ s : Finset (Fin t), PairApprox L μ z (fun i => ∑ k ∈ s, Q k i) (∑ k ∈ s, q k)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact pair_exact L z (a := 0) ⟨constantMom _ 0,constantMom _ 0⟩
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k).add ih

def arrayResidual {m : ℕ} (U : Fin t → ExposureRows m) (x : ExposureRows m) :=
  x - ∑ k, (rowDot x (U k)/(m:ℝ)) • U k

theorem PairApprox.residual (ha : PairApprox L μ z A a)
    (h : ∀ k, PairApprox L μ z (Q k) (q k)) (hll : RowsLLN L μ z) :
    PairApprox L μ z (fun i => arrayResidual (fun k => Q k i) (A i)) (scoreResidual μ q a) :=
  ha.sub (pair_sum (fun k => (h k).scale (ha.dot (h k) hll)))

theorem PairApprox.unit (ha : PairApprox L μ z A a) (hp : 0 < starLength μ a)
    (hll : RowsLLN L μ z) :
    PairApprox L μ z (fun i => √(n i:ℝ) • rowDir (A i)) (unitScore μ a) := by
  have ht := ha.scale ((ha.length hll).inv₀ hp.ne')
  simp only [arrayLength_eq,inv_div] at ht
  simpa only [div_eq_mul_inv,mul_smul,rowDir,unitScore] using ht


omit [IsProbabilityMeasure μ] in
theorem PairApprox.nonzero (ha : PairApprox L μ z A a) (hp : 0 < starLength μ a)
    (hll : RowsLLN L μ z) : ∀ᶠ i in L, A i ≠ 0 := by
  filter_upwards [(ha.length hll).eventually (lt_mem_nhds hp)] with i hi
  intro he
  change 0 < arrayLength (A i) at hi
  rw [he,arrayLength,(rowMass_zero _).mpr rfl,zero_div,sqrt_zero] at hi
  exact lt_irrefl _ hi

theorem PairApprox.extend (ha : PairApprox L μ z A a)
    (h : ∀ k, PairApprox L μ z (Q k) (q k)) (hll : RowsLLN L μ z)
    (hp : 0 < starLength μ (scoreResidual μ q a)) (k : Fin (t+1)) :
    PairApprox L μ z
      (fun i => Fin.cons (α := fun _ : Fin (t+1) => ExposureRows (n i)) (√(n i:ℝ) • rowDir (arrayResidual (fun j => Q j i) (A i)))
        (fun j => Q j i) k)
      (extendScores μ q a k) := by
  cases k using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero,extendScores]
    exact (ha.residual h hll).unit hp hll
  | succ k => simpa only [Fin.cons_succ,extendScores] using h k

theorem PairApprox.newCoeff (ha : PairApprox L μ z A a)
    (h : ∀ k, PairApprox L μ z (Q k) (q k)) (hll : RowsLLN L μ z)
    {c : I → ℝ} {d : ℝ} (hc : Tendsto c L (𝓝 d)) :
    Tendsto (fun i => -c i * arrayLength (arrayResidual (fun k => Q k i) (A i))) L
      (𝓝 (-d * starLength μ (scoreResidual μ q a))) :=
  hc.neg.mul ((ha.residual h hll).length hll)

theorem PairApprox.projected (ha : PairApprox L μ z A a)
    (h : ∀ k, PairApprox L μ z (Q k) (q k)) (hll : RowsLLN L μ z)
    (horth : ∀ k, starDot μ a (q k) = 0) :
    PairApprox L μ z (fun i => arrayResidual (fun k => Q k i) (A i)) a := by
  simpa [scoreResidual,horth] using ha.residual h hll

theorem sample_rows_lln {D : ℕ → Type*} [∀ d, MeasurableSpace (D d)]
    {P : ∀ d, Measure (D d)} [∀ d, IsProbabilityMeasure (P d)] {N : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) {Z : ∀ d, D d → Fin (N d) → Ω}
    (hz : ∀ᶠ d in atTop, MeasurePreserving (Z d) (P d) (sampleLaw μ (N d))) :
    RowsLLN (n := fun w : Σ d, D d => N w.1) (probable P) μ (fun w => Z w.1 w.2) :=
  fun _ hf => probable_sample P hn hz (hf.lp 2 (by norm_num))

end
end GaussianComparison.Attention.Shortcut
