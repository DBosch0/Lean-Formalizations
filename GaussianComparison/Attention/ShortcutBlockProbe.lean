import GaussianComparison.Attention.ShortcutScaleContinuity

/-! Theorem 6.3. Testing the normalized score against powers of the teacher block. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  {x y z q : Ω → FieldPair}

theorem starDot_add [IsProbabilityMeasure μ] (hx : PairMom μ x) (hy : PairMom μ y) (hz : PairMom μ z) :
    starDot μ x (y+z) = starDot μ x y + starDot μ x z := by
  unfold starDot
  rw [← integral_add (hx.dot hy) (hx.dot hz)]
  congr 1
  funext w
  simp [pairDot]
  ring

theorem starDot_sub [IsProbabilityMeasure μ] (hx : PairMom μ x) (hy : PairMom μ y) (hz : PairMom μ z) :
    starDot μ x (y-z) = starDot μ x y - starDot μ x z := by
  unfold starDot
  rw [← integral_sub (hx.dot hy) (hx.dot hz)]
  congr 1
  funext w
  simp [pairDot]
  ring

omit [TopologicalSpace Ω] in
theorem starDot_right (μ : Measure Ω) (x y : Ω → FieldPair) (a : ℝ) :
    starDot μ x (a • y) = a * starDot μ x y := by
  rw [starDot_comm,starDot_scale,starDot_comm]

def probe (q x : Ω → FieldPair) (w : Ω) := blockMul (q w) (x w)

omit [TopologicalSpace Ω] in
theorem probe_swap (μ : Measure Ω) (q x y : Ω → FieldPair) :
    starDot μ x (probe q y) = starDot μ (probe q x) y := by
  unfold starDot
  congr 1
  funext w
  simp only [pairDot,probe,blockMul]
  ring

omit [TopologicalSpace Ω] in
theorem probe_score (μ : Measure Ω) (q x y : Ω → FieldPair) :
    starDot μ x (fun w => normalizedScore 0 (q w) (y w)) = -starDot μ (probe q x) y := by
  rw [← probe_swap]
  unfold starDot
  rw [← integral_neg]
  congr 1
  funext w
  simp only [normalizedScore_zero,pairDot,probe,Prod.fst_neg,Prod.snd_neg]
  ring

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem PairMom.cont (hx : PairMom μ x) : Continuous x := hx.1.cont.prodMk hx.2.cont

theorem pair_constant (μ : Measure Ω) [IsProbabilityMeasure μ] (a : FieldPair) :
    PairMom μ (fun _ => a) := ⟨constantMom _ _,constantMom _ _⟩

theorem PairMom.probeMom [OpensMeasurableSpace Ω] (hx : PairMom μ x) (hq : Continuous q) :
    PairMom μ (probe q x) := by
  have he : probe q x = (-1:ℝ) • (fun w => normalizedScore 0 (q w) (x w)) := by
    funext w
    simp [probe,normalizedScore_zero]
  rw [he]
  exact (hx.score 0 hq).scale _

def probePower (q : Ω → FieldPair) (x : Ω → FieldPair) : ℕ → Ω → FieldPair
  | 0 => x
  | k+1 => probe q (probePower q x k)

def blockMoment (μ : Measure Ω) (q x y : Ω → FieldPair) (k : ℕ) :=
  starDot μ (probePower q x k) y

omit [IsProbabilityMeasure μ] [TopologicalSpace Ω] in
theorem blockMoment_swap (μ : Measure Ω) (q x y : Ω → FieldPair) (k : ℕ) :
    blockMoment μ q x y k = blockMoment μ q y x k := by
  have aux (k : ℕ) (y : Ω → FieldPair) :
      starDot μ (probePower q x k) y = starDot μ x (probePower q y k) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [probePower,← probe_swap,ih]
      have he : probePower q (probe q y) k = probePower q y (k+1) := by
        clear ih
        induction k with
        | zero => rfl
        | succ k ih => rw [probePower,ih,← probePower]
      rw [he]
  rw [blockMoment,aux,starDot_comm]
  rfl

theorem PairMom.power [OpensMeasurableSpace Ω] (hx : PairMom μ x) (hq : Continuous q) (k : ℕ) :
    PairMom μ (probePower q x k) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact ih.probeMom hq

abbrev addPair (μ : Measure Ω) := μ.prod (pairLaw (1/4))

def oldPair (x : Ω → FieldPair) (w : Ω × FieldPair) := x w.1

theorem fresh_probe [OpensMeasurableSpace Ω] (hx : PairMom μ x) (hq : Continuous q) (k : ℕ) :
    blockMoment (addPair μ) (oldPair q) (oldPair x) Prod.snd k = 0 := by
  have he : probePower (oldPair q) (oldPair x) k = oldPair (probePower q x k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [probePower,ih]; rfl
  rw [blockMoment,he,starDot_comm]
  exact fresh_orthogonal (hx.power hq k)


omit [TopologicalSpace Ω] [MeasurableSpace Ω] in
theorem probePower_old (q x : Ω → FieldPair) (k : ℕ) :
    probePower (oldPair q) (oldPair x) k = oldPair (probePower q x k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [probePower,ih]; rfl

omit [TopologicalSpace Ω] in
theorem moment_old (μ : Measure Ω) [IsProbabilityMeasure μ] (q x y : Ω → FieldPair) (k : ℕ) :
    blockMoment (addPair μ) (oldPair q) (oldPair x) (oldPair y) k = blockMoment μ q x y k := by
  rw [blockMoment,probePower_old]
  exact starDot_lift _ _

omit [TopologicalSpace Ω] [MeasurableSpace Ω] in
theorem power_probe (q x : Ω → FieldPair) (k : ℕ) :
    probePower q (probe q x) k = probePower q x (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [probePower,ih,← probePower]

omit [TopologicalSpace Ω] in
theorem moment_step (μ : Measure Ω) (q x y : Ω → FieldPair) (k : ℕ) :
    blockMoment μ q x (probe q y) k = blockMoment μ q x y (k+1) :=
  probe_swap _ _ _ _

omit [TopologicalSpace Ω] in
theorem moment_scale (μ : Measure Ω) (q x y : Ω → FieldPair) (k : ℕ) (a : ℝ) :
    blockMoment μ q x (a • y) k = a * blockMoment μ q x y k :=
  starDot_right _ _ _ _

variable [OpensMeasurableSpace Ω]

theorem moment_add (hq : Continuous q) (hx : PairMom μ x) (hy : PairMom μ y)
    (hz : PairMom μ z) (k : ℕ) :
    blockMoment μ q x (y+z) k = blockMoment μ q x y k + blockMoment μ q x z k :=
  starDot_add (hx.power hq k) hy hz

theorem moment_sub (hq : Continuous q) (hx : PairMom μ x) (hy : PairMom μ y)
    (hz : PairMom μ z) (k : ℕ) :
    blockMoment μ q x (y-z) k = blockMoment μ q x y k - blockMoment μ q x z k :=
  starDot_sub (hx.power hq k) hy hz

theorem moment_mix {j : ℕ} (hq : Continuous q) (hx : PairMom μ x)
    {Z : Fin j → Ω → FieldPair} (hZ : ∀ i, PairMom μ (Z i)) (p : Fin j → ℝ) (k : ℕ) :
    blockMoment μ q x (∑ i, p i • Z i) k = ∑ i, p i * blockMoment μ q x (Z i) k := by
  rw [blockMoment,starDot_comm,starDot_sum hZ (hx.power hq k)]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (starDot_comm _ _ _)

theorem moment_fresh [SecondCountableTopology Ω] (hq : Continuous q) (hx : PairMom μ x)
    (hy : PairMom μ y) (a : ℝ) (k : ℕ) :
    blockMoment (addPair μ) (oldPair q) (oldPair x) (oldPair y + a • Prod.snd) k =
      blockMoment μ q x y k := by
  rw [moment_add (μ := addPair μ) (q := oldPair q) (x := oldPair x) (y := oldPair y) (hq.comp continuous_fst) hx.lift hy.lift
        ((fresh_mom μ).scale a),moment_scale,fresh_probe hx hq,moment_old,mul_zero,add_zero]

end
end GaussianComparison.Attention.Shortcut
