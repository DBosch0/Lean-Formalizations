import GaussianComparison.Attention.ShortcutArrayRun

/-! Paper VII, Theorem 6.2. Algebraic link between the Gaussian coordinate
algorithm and the sequentially exposed matrix. We move division by n to the
update after the transpose answer. -/
namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

variable {n t : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem residual_cons (hn : 0 < n) (q : ExposureRows n) (Q : Fin t → ExposureRows n)
    (x : ExposureRows n) :
    arrayResidual (Fin.cons (√(n:ℝ) • q) Q) x = arrayResidual Q x - rowDot q x • q := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := sqrt_pos.mpr hp
  have he : rowDot x (√(n:ℝ) • q) / (n:ℝ) * √(n:ℝ) = rowDot q x := by
    rw [rowDot_scale,rowDot_comm x q]
    field_simp
    nlinarith [congrArg (fun y => y * rowDot q x) (sq_sqrt hp.le)]
  simp only [arrayResidual,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,smul_smul,he]
  abel

def matrixField (M : E →L[ℝ] ExposureRows n) (u w : E) (g : ℝ) : ExposureRows n :=
  M w + fun _ => (g*⟪u,w⟫_ℝ,-(g*⟪u,w⟫_ℝ))

def matrixQuery (M : E →L[ℝ] ExposureRows n) (u v w : E) (r g : ℝ) : ExposureRows n :=
  fun j => normalizedScore r (M v j) (matrixField M u w g j)

def matrixUpdate (u w a : E) (b : ExposureRows n) (g ρ : ℝ) :=
  ρ • w - (n:ℝ)⁻¹ • a - (g * (rowDot (fun _ => (1,-1)) b / n)) • u

def matrixStep [FiniteDimensional ℝ E] (M : E →L[ℝ] ExposureRows n) (u v w : E) (r g ρ : ℝ) :=
  let b := matrixQuery M u v w r g
  matrixUpdate u w (answerVector (transposeAnswer M b)) b g ρ

variable [FiniteDimensional ℝ E]
  {D : ArrayState n t} {s : ExposureState E n} {e : Fin (t+3) → E}

structure ArrayChart (s : ExposureState E n) (e : Fin (t+3) → E) (D : ArrayState n t)
    (l : Fin (t+3)) : Prop where
  chart : ExposureChart s e D.Z
  proj : ∀ x, s.2.1 x = arrayResidual D.Q x
  teacher : D.Z l = D.teacher

variable {l : Fin (t+3)}

omit [FiniteDimensional ℝ E] in
theorem synthesize_inner {j : ℕ} {f : Fin j → E} (hf : Orthonormal ℝ f) (p : Fin j → ℝ)
    (k : Fin j) : ⟪f k,synthesize f p⟫_ℝ = p k := by
  simp [synthesize,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp hf]

omit [FiniteDimensional ℝ E] in
theorem ArrayChart.query (h : ArrayChart s e D l) (k : Fin (t+3)) (r g : ℝ)
    (X : TrainingPairs E n) :
    matrixQuery (completeExposure s X) (e k) (e l) (synthesize e D.p) r g =
      D.query k r g := by
  unfold matrixQuery matrixField ArrayState.query ArrayState.field
  rw [complete_old s X (h.chart.known l),h.chart.columns,h.teacher,h.chart.forward,
    synthesize_inner h.chart.ortho]
  rfl

omit [FiniteDimensional ℝ E] in
theorem ArrayChart.overlaps (h : ArrayChart s e D l) (k : Fin (t+3)) :
    (⟪e k,synthesize e D.p⟫_ℝ,⟪e l,synthesize e D.p⟫_ℝ,‖synthesize e D.p‖) =
    D.overlaps k l := by
  rw [synthesize_inner h.chart.ortho,synthesize_inner h.chart.ortho]
  have he := h.chart.overlap D.p D.p
  rw [real_inner_self_eq_norm_sq] at he
  simp only [ArrayState.overlaps,sq,← he]
  rw [← sq,sqrt_sq (norm_nonneg _)]


omit [FiniteDimensional ℝ E] in
theorem synthesize_coeff (D : ArrayState n t) (e : Fin (t+3) → E)
    (k : Fin (t+3)) (r g ρ : ℝ) :
    synthesize e (D.coeff k r g ρ) =
    matrixUpdate (e k) (synthesize e D.p)
      (synthesize e (transposeCoords D.Z (D.query k r g))) (D.query k r g) g ρ := by
  simp only [synthesize,ArrayState.coeff,transposeCoords,matrixUpdate,sub_smul,
    Finset.sum_sub_distrib,Finset.smul_sum,smul_smul,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [rowDot_comm (D.query k r g),div_eq_inv_mul]

omit [FiniteDimensional ℝ E] in
theorem synthesize_advance (hn : 0 < n) (D : ArrayState n t) (e : Fin (t+3) → E)
    (k : Fin (t+3)) (r g ρ γ : ℝ) (w : E) (b : ExposureRows n) :
    synthesize (Fin.cons w e) (D.advance k r g ρ (γ/√(n:ℝ)) b).p =
    matrixUpdate (e k) (synthesize e D.p)
      (synthesize (Fin.cons w e) (Fin.cons (γ * rowLength (D.resid k r g))
        (transposeCoords D.Z (D.query k r g)))) (D.query k r g) g ρ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : -(γ/√(n:ℝ)) * arrayLength (D.resid k r g) =
      -((n:ℝ)⁻¹ * (γ * rowLength (D.resid k r g))) := by
    rw [arrayLength_eq,neg_mul,div_mul_div_comm,Real.mul_self_sqrt hp.le,div_eq_inv_mul]
  simp only [ArrayState.advance,synthesize_cons,synthesize_coeff,he,matrixUpdate,smul_add,
    smul_smul,neg_smul]
  abel

theorem ArrayChart.advance (h : ArrayChart s e D l) (hn : 0 < n)
    (k : Fin (t+3)) (r g ρ : ℝ) (hr : D.resid k r g ≠ 0) {y : E} (hy : s.1 y ≠ 0)
    (b : ExposureRows n) :
    let s' := queryStep s (D.query k r g) y b
    let e' := Fin.cons (weightDir s.1 y) e
    let D' := D.advance k r g ρ (‖s.1 y‖/2/√(n:ℝ)) b
    ArrayChart s' e' D' l.succ ∧
      ∀ X, synthesize e' D'.p = matrixUpdate (e k) (synthesize e D.p)
        (answerVector (transposeAnswer (completeExposure s' X) (D.query k r g)))
        (D.query k r g) g ρ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz : s.2.1 (D.query k r g) = D.resid k r g := h.proj _
  obtain ⟨hc,hp',ha⟩ := h.chart.reveal (a := D.query k r g) (by rw [hz]; exact hr) hy b
  rw [hz] at hc hp' ha
  have he (x : ExposureRows n) :
      dropRow s.2.1 (rowDir (D.resid k r g)) x = arrayResidual (D.scores k r g) x := by
    rw [ArrayState.scores,residual_cons hn,← h.proj]
    rfl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simp only [ArrayState.advance,ArrayState.scores,Fin.cons_zero]
    unfold addedColumn at hc
    rw [he] at hc
    rw [smul_smul,div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne']
    exact hc
  · intro x
    rw [hp']
    exact he x
  · simp only [ArrayState.advance,Fin.cons_succ,h.teacher]
  · intro X
    rw [ha]
    exact synthesize_advance hn _ _ _ _ _ _ _ _ _


def matrixIter (M : E →L[ℝ] ExposureRows n) (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) :
    ℕ → E
  | 0 => w
  | j+1 => matrixStep M u v (matrixIter M u v w r ρ g j) r (g j) ρ

structure ArrayPath (s : ExposureState E n) (e : Fin (t+3) → E) (D : ArrayState n t)
    (k l : Fin (t+3)) (u v w : E) (r ρ : ℝ) (g : ℕ → ℝ) : Prop where
  valid : ArrayChart s e D l
  pos : e k = u
  sem : e l = v
  path : ∀ X, matrixIter (completeExposure s X) u v w r ρ g t = synthesize e D.p

variable {k : Fin (t+3)} {u v w : E} {r ρ : ℝ} {g : ℕ → ℝ}

theorem ArrayPath.step (h : ArrayPath s e D k l u v w r ρ g) (hn : 0 < n)
    (hr : D.resid k r (g t) ≠ 0) {y : E} (hy : s.1 y ≠ 0) (b : ExposureRows n) :
    ArrayPath (queryStep s (D.query k r (g t)) y b) (Fin.cons (weightDir s.1 y) e)
      (D.advance k r (g t) ρ (‖s.1 y‖/2/√(n:ℝ)) b) k.succ l.succ u v w r ρ g := by
  obtain ⟨hc,ha⟩ := h.valid.advance hn k r (g t) ρ hr hy b
  refine ⟨hc,by rw [Fin.cons_succ,h.pos],by rw [Fin.cons_succ,h.sem],?_⟩
  intro X
  let a := D.query k r (g t)
  have hp : s.1 ≠ 0 := fun hz => hy (by rw [hz]; rfl)
  have hq : s.2.1 a ≠ 0 := by rw [h.valid.proj]; exact hr
  let Y := reconstruct s.1 (rowDir (s.2.1 a)) y b X
  have hm : completeExposure (queryStep s a y b) X = completeExposure s Y := by
    rw [queryStep,ite_eq_right (not_or.mpr ⟨hp,hq⟩)]
    exact exposeQuery_complete h.valid.chart.valid hq hy b X
  rw [ha X,matrixIter,hm,h.path Y,matrixStep,← h.pos,← h.sem,h.valid.query]

theorem ArrayPath.observe (h : ArrayPath s e D k l u v w r ρ g) (X : TrainingPairs E n) :
    let x := matrixIter (completeExposure s X) u v w r ρ g t
    (⟪u,x⟫_ℝ,⟪v,x⟫_ℝ,‖x‖) = D.overlaps k l := by
  dsimp only
  rw [h.path X,← h.pos,← h.sem]
  exact h.valid.overlaps k


def exposeThree (e : Fin 3 → E) (z : Fin n → Quad × FieldPair) :=
  exposeAxis (exposeAxis (exposeAxis (initialExposure E n) (e 2) (fun i => (z i).1.2))
    (e 1) (fun i => (z i).1.1)) (e 0) (fun i => (z i).2)

omit [FiniteDimensional ℝ E] in
theorem three_unseen {e : Fin 3 → E} (he : Orthonormal ℝ e) (z : Fin n → Quad × FieldPair) :
    let s := exposeAxis (initialExposure E n) (e 2) (fun i => (z i).1.2)
    s.1 (e 1) = e 1 ∧
      (exposeAxis s (e 1) (fun i => (z i).1.1)).1 (e 0) = e 0 := by
  simp [exposeAxis,appendExposure,initialExposure,dropWeight,orthonormal_iff_ite.mp he]

theorem arrayPath_start {e : Fin 3 → E} (he : Orthonormal ℝ e) (z : Fin n → Quad × FieldPair)
    (a b c r ρ : ℝ) (g : ℕ → ℝ) :
    ArrayPath (exposeThree e z) e (startArray a b c z) 0 1 (e 0) (e 1)
      (synthesize e ![a,b,c]) r ρ g := by
  have h := three_unseen he z
  have h₂ := (chart_empty E n).axis (w := e 2) rfl (he.1 _) (fun i => (z i).1.2)
  have h₁ := h₂.axis h.1 (he.1 _) (fun i => (z i).1.1)
  have h₀ := h₁.axis h.2 (he.1 _) (fun i => (z i).2)
  refine ⟨⟨?_,?_,rfl⟩,rfl,rfl,fun _ => rfl⟩
  · convert h₀ using 1 <;> first | rfl | (funext i; fin_cases i <;> rfl)
  · intro x
    simp [arrayResidual,startArray,exposeThree,exposeAxis,appendExposure,initialExposure]

end
end GaussianComparison.Attention.Shortcut
