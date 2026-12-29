import GaussianComparison.Attention.ShortcutArrayStep

/-! Paper VII, Theorem 6.2. The joint coordinate recursion on the empirical arrays. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

structure ArrayState (m t : ℕ) where
  p : Fin (t+3) → ℝ
  teacher : ExposureRows m
  Z : Fin (t+3) → ExposureRows m
  Q : Fin t → ExposureRows m

variable {m t : ℕ} (D : ArrayState m t)

def ArrayState.field (k : Fin (t+3)) (g : ℝ) : ExposureRows m :=
  (∑ i, D.p i • D.Z i) + (fun _ => (g*D.p k,-(g*D.p k)))

def ArrayState.query (k : Fin (t+3)) (r g : ℝ) : ExposureRows m :=
  fun j => normalizedScore r (D.teacher j) (D.field k g j)

def ArrayState.coeff (k : Fin (t+3)) (r g ρ : ℝ) (j : Fin (t+3)) :=
  ρ * D.p j - rowDot (D.Z j) (D.query k r g)/m -
    if j = k then g * (rowDot (fun _ => (1,-1)) (D.query k r g)/m) else 0

def ArrayState.resid (k : Fin (t+3)) (r g : ℝ) :=
  arrayResidual D.Q (D.query k r g)

def ArrayState.scores (k : Fin (t+3)) (r g : ℝ) : Fin (t+1) → ExposureRows m :=
  Fin.cons (√(m:ℝ) • rowDir (D.resid k r g)) D.Q

def ArrayState.advance (k : Fin (t+3)) (r g ρ c : ℝ) (B : ExposureRows m) :
    ArrayState m (t+1) where
  p := Fin.cons (-c * arrayLength (D.resid k r g)) (D.coeff k r g ρ)
  teacher := D.teacher
  Z := Fin.cons (c • D.scores k r g 0 + arrayResidual (D.scores k r g) B) D.Z
  Q := D.scores k r g

variable {I : Type*} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
  {μ : Measure Ω} {L : Filter I} {n : I → ℕ}
  {z : ∀ i, Fin (n i) → Ω × FieldPair} {S : LimitState μ t}
  {X : ∀ i, ArrayState (n i) t}

structure StateApprox (L : Filter I) (z : ∀ i, Fin (n i) → Ω × FieldPair)
    (X : ∀ i, ArrayState (n i) t) (S : LimitState μ t) : Prop where
  teacher : ∀ i j, (X i).teacher j = S.teacher (z i j).1
  p : ∀ k, Tendsto (fun i => (X i).p k) L (𝓝 (S.p k))
  columns : ∀ k, PairApprox L (μ.prod (pairLaw (1/4))) z (fun i => (X i).Z k) (S.columns k)
  scores : ∀ k, PairApprox L (μ.prod (pairLaw (1/4))) z (fun i => (X i).Q k) (liftScores S.Q k)

variable [IsProbabilityMeasure μ]

theorem StateApprox.field (h : StateApprox L z X S) (g : ℝ) :
    PairApprox L (μ.prod (pairLaw (1/4))) z (fun i => (X i).field S.pos g)
      (fun w => S.base g w.1 + S.p 0 • w.2) := by
  have ht := (h.p S.pos).const_mul g
  have hh : PairApprox L (μ.prod (pairLaw (1/4))) z
      (fun i _ => (g*(X i).p S.pos,-(g*(X i).p S.pos)))
      (fun _ => (g*S.p S.pos,-(g*S.p S.pos))) :=
    ⟨array_scalar _ _ ht,array_scalar _ _ ht.neg⟩
  have he : (fun w : Ω × FieldPair => S.base g w.1 + S.p 0 • w.2) =
      (∑ k, S.p k • S.columns k) + (fun _ => (g*S.p S.pos,-(g*S.p S.pos))) := by
    funext w
    simp only [S.field g w,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  rw [he]
  exact (pair_sum (fun k => (h.columns k).scale (h.p k))).add hh

variable [OpensMeasurableSpace Ω] {r : I → ℝ} {r₀ : ℝ}

theorem StateApprox.query (h : StateApprox L z X S) (hr : Tendsto r L (𝓝 r₀)) (g : ℝ) :
    PairApprox L (μ.prod (pairLaw (1/4))) z (fun i => (X i).query S.pos (r i) g)
      (S.query r₀ g) := by
  unfold ArrayState.query
  simp only [h.teacher]
  unfold LimitState.query newScore
  exact (h.field g).query hr (q := fun w => S.teacher w.1) (S.teacherCont.comp continuous_fst)

theorem StateApprox.coeff (h : StateApprox L z X S) (hr : Tendsto r L (𝓝 r₀))
    (hll : RowsLLN L (μ.prod (pairLaw (1/4))) z) (g ρ : ℝ) (j : Fin (t+3)) :
    Tendsto (fun i => (X i).coeff S.pos (r i) g ρ j) L (𝓝 (S.coeff r₀ g ρ j)) := by
  have hq := h.query hr g
  have hv := ((h.p j).const_mul ρ).sub ((h.columns j).dot hq hll)
  have ha : PairMom (μ.prod (pairLaw (1/4))) (fun _ => (1,-1)) :=
    ⟨constantMom _ _,constantMom _ _⟩
  by_cases hj : j = S.pos
  · simpa [ArrayState.coeff,LimitState.coeff,hj] using
      hv.sub (((pair_exact L z ha).dot hq hll).const_mul g)
  · simpa [ArrayState.coeff,LimitState.coeff,hj,sub_zero] using hv


omit [OpensMeasurableSpace Ω] in
theorem fresh_orthogonal {f : Ω → FieldPair} (hf : PairMom μ f) :
    starDot (μ.prod (pairLaw (1/4))) Prod.snd (fun w => f w.1) = 0 := by
  unfold starDot
  rw [integral_prod _ ((fresh_mom μ).dot hf.lift)]
  have he (x : Ω) : (∫ y : FieldPair, pairDot y (f x) ∂pairLaw (1/4)) = 0 := by
    have h := IsGaussian.memLp_id teacherLaw 1 (by norm_num)
    have ha : Integrable (fun y : FieldPair => y.1) (pairLaw (1/4)) :=
      (h.comp_measurePreserving measurePreserving_fst).integrable le_rfl
    have hb : Integrable (fun y : FieldPair => y.2) (pairLaw (1/4)) :=
      (h.comp_measurePreserving measurePreserving_snd).integrable le_rfl
    unfold pairDot
    rw [integral_add (ha.mul_const _) (hb.mul_const _),integral_mul_const,integral_mul_const,
      integral_fun_fst (fun t : ℝ => t),integral_fun_snd (fun t : ℝ => t)]
    simp [integral_id_gaussianReal]
  simp only [he,integral_zero]

omit [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem PairApprox.lift {w : ∀ i, Fin (n i) → Ω} {B : ∀ i, ExposureRows (n i)}
    {b : Ω → FieldPair} (h : PairApprox L μ w B b)
    (hz : ∀ i j, (z i j).1 = w i j) :
    PairApprox L (μ.prod (pairLaw (1/4))) z B (fun x => b x.1) := by
  have aux {X : ∀ i, Fin (n i) → ℝ} {f : Ω → ℝ} (hf : ArrayApprox L μ w X f) :
      ArrayApprox L (μ.prod (pairLaw (1/4))) z X (fun x => f x.1) := by
    have hl {e : Ω → ℝ} (he : Moments μ e) :
        Moments (μ.prod (pairLaw (1/4))) (fun x => e x.1) :=
      ⟨he.cont.comp continuous_fst,fun p hp =>
        (he.lp p hp).comp_measurePreserving measurePreserving_fst⟩
    obtain ⟨h₁,e,h₂,h₃,h₄⟩ := hf
    refine ⟨hl h₁,_,hl h₂,fun x => h₃ x.1,fun δ hd => ?_⟩
    simpa only [hz] using h₄ δ hd
  exact ⟨aux h.1,aux h.2⟩



theorem StateApprox.advance (h : StateApprox L z X S) (hr : Tendsto r L (𝓝 r₀))
    {c : I → ℝ} {d : ℝ} (hc : Tendsto c L (𝓝 d)) (hd : 0 < d) (g ρ : ℝ)
    (hll : RowsLLN L (μ.prod (pairLaw (1/4))) z)
    (B : ∀ i, ExposureRows (n i))
    (hnext : RowsLLN L ((μ.prod (pairLaw (1/4))).prod (pairLaw (1/4)))
      (n := n) (fun i j => (z i j,B i j))) :
    StateApprox L (n := n) (fun i j => (z i j,B i j))
      (fun i => (X i).advance S.pos (r i) g ρ (c i) (B i)) (S.advance r₀ g ρ d hd) := by
  let U := fun k i => (X i).scores S.pos (r i) g k
  let V := extendScores (μ.prod (pairLaw (1/4))) (liftScores S.Q) (S.query r₀ g)
  let w := fun i j => (z i j,B i j)
  have hq := h.query hr g
  have hu (k : Fin (t+1)) : PairApprox L (μ.prod (pairLaw (1/4))) z (U k) (V k) :=
    hq.extend h.scores hll (S.positive r₀ g) k
  have hl (k : Fin (t+1)) : PairApprox L ((μ.prod (pairLaw (1/4))).prod (pairLaw (1/4)))
      w (U k) (liftScores V k) := (hu k).lift (z := w) (fun _ _ => rfl)
  have hb : PairApprox L ((μ.prod (pairLaw (1/4))).prod (pairLaw (1/4))) w B Prod.snd :=
    pair_exact L w (fresh_mom _)
  have ho (k : Fin (t+1)) :
      starDot ((μ.prod (pairLaw (1/4))).prod (pairLaw (1/4))) Prod.snd (liftScores V k) = 0 :=
    fresh_orthogonal (f := V k) ⟨(hu k).1.1,(hu k).2.1⟩
  refine ⟨h.teacher,?_,?_,hl⟩
  · intro k
    cases k using Fin.cases with
    | zero =>
      simp only [ArrayState.advance,LimitState.advance,Fin.cons_zero]
      exact hq.newCoeff h.scores hll hc
    | succ j =>
      simp only [ArrayState.advance,LimitState.advance,Fin.cons_succ]
      exact h.coeff hr hll g ρ j
  · intro k
    cases k using Fin.cases with
    | zero =>
      simp only [ArrayState.advance,LimitState.columns,LimitState.advance,Fin.cons_zero]
      exact ((hl 0).scale hc).add (hb.projected hl hnext ho)
    | succ j =>
      simp only [ArrayState.advance,LimitState.columns,LimitState.advance,Fin.cons_succ]
      exact (h.columns j).lift (z := w) (fun _ _ => rfl)


def startArray (u v l : ℝ) (Z : Fin m → Quad × FieldPair) : ArrayState m 0 where
  p := ![u,v,l]
  teacher := fun i => (Z i).1.1
  Z := ![fun i => (Z i).2,fun i => (Z i).1.1,fun i => (Z i).1.2]
  Q := Fin.elim0

theorem start_approx {u v l : ℝ} (hu : u ≠ 0) {a : I → ℝ}
    (ha : Tendsto a L (𝓝 l)) (w : ∀ i, Fin (n i) → Quad × FieldPair) :
    StateApprox L w (fun i => startArray u v (a i) (w i)) (startLimit u v l hu) := by
  let T := startLimit u v l hu
  refine ⟨fun _ _ => rfl,?_,?_,fun i => Fin.elim0 i⟩
  · intro k
    fin_cases k
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact ha
  · intro k
    have h := pair_exact L w (T.column_mom k)
    have he : (fun i => (startArray u v (a i) (w i)).Z k) =
        (fun i j => T.columns k (w i j)) := by
      funext i j
      fin_cases k <;> simp [T,startLimit,startArray,LimitState.columns,liftScores]
      rfl
    rw [he]
    exact h

def ArrayState.overlaps (k l : Fin (t+3)) : ℝ × ℝ × ℝ :=
  (D.p k,D.p l,√(∑ j, D.p j ^ 2))

omit [IsProbabilityMeasure μ] [OpensMeasurableSpace Ω] in
theorem StateApprox.overlaps (h : StateApprox L z X S) :
    Tendsto (fun i => (X i).overlaps S.pos S.sem) L (𝓝 S.overlaps) := by
  unfold ArrayState.overlaps LimitState.overlaps
  exact (h.p _).prodMk_nhds ((h.p _).prodMk_nhds
    (tendsto_finsetSum _ (fun k _ => (h.p k).pow 2)).sqrt)

end
end GaussianComparison.Attention.Shortcut
