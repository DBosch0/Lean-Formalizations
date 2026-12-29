import GaussianComparison.Attention.ShortcutSecondReturn

/-! Theorem 6.3. The exact three-gate response of one decoupled initial axis. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  {U : LimitState μ 0} {i : Fin 3} {m : ℝ → ℝ → ℕ → ℝ}

def IsolatedAxis (U : LimitState μ 0) (i : Fin 3) (m : ℝ → ℝ → ℕ → ℝ) :=
  ∀ x g k j, 1 ≤ k → k ≤ 3 →
    blockMoment (addPair μ) (oldPair U.teacher) (U.axis x i) (U.axis g j) k =
      if j = i then m x g k else 0

theorem IsolatedAxis.sum (hi : IsolatedAxis U i m) (p : Fin 3 → ℝ) (x g : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) :
    (∑ j, p j * blockMoment (addPair μ) (oldPair U.teacher) (U.axis x i) (U.axis g j) k)
      = p i * m x g k := by
  simp [fun j => hi x g k j hk hk']

variable [IsProbabilityMeasure μ] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
  {a : ℝ}

omit [SecondCountableTopology Ω] in
theorem IsolatedAxis.initial (hi : IsolatedAxis U i m) (x g : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) :
    U.test (U.axis x i) g k = U.p i * m x g k := by
  rw [U.test_sum (U.axis_mom x i)]
  exact hi.sum U.p x g hk hk'

omit [SecondCountableTopology Ω] in
theorem IsolatedAxis.first (hi : IsolatedAxis U i m) (f ρ : ℝ) :
    U.coeff 0 f ρ i = U.p i * (ρ+m f f 1) := by
  rw [U.coeff_test,hi.initial f f le_rfl (by decide)]
  ring

theorem IsolatedAxis.test_one (hi : IsolatedAxis U i m) (ha : 0 < a) (f h x ρ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) :
    (U.advance 0 f ρ a ha).test (oldPair (U.axis x i)) h k =
      U.p i * ((ρ+m f f 1)*m x h k + a^2*m x f (k+1)) := by
  rw [test_first ha U (U.axis_mom x i),hi.sum _ _ _ hk (by omega),
    hi.first,hi.initial x f (k := k+1) (by omega) (by omega)]
  ring

theorem IsolatedAxis.second (hi : IsolatedAxis U i m) (ha : 0 < a) (f h ρ : ℝ) :
    (U.advance 0 f ρ a ha).coeff 0 h ρ i.succ =
      U.p i * ((ρ+m f f 1)*(ρ+m h h 1) + a^2*m h f 2) := by
  rw [LimitState.coeff_test,U.axis_old ha,hi.test_one ha _ _ _ _ le_rfl (by decide)]
  change ρ * U.coeff 0 f ρ i + _ = _
  rw [hi.first]
  ring

def responseThree (m : ℝ → ℝ → ℕ → ℝ) (a ρ B f h g : ℝ) :=
  (ρ+m f f 1)*(ρ+m h h 1)*(ρ+m g g 1) +
  (ρ+m g g 1)*a^2*m h f 2 + (ρ+m f f 1)*a^2*m g h 2 +
  B*a^2*m g f 2 + a^4*m g f 3

theorem IsolatedAxis.third (hi : IsolatedAxis U i m) (ha : 0 < a) (f h g ρ : ℝ) :
    let T := U.advance 0 f ρ a ha
    let V := T.advance 0 h ρ a ha
    (V.advance 0 g ρ a ha).p i.succ.succ.succ =
      U.p i * responseThree m a ρ (ρ+T.noiseMoment 1) f h g := by
  intro T V
  change V.coeff 0 g ρ i.succ.succ = _
  rw [V.coeff_test,T.axis_old ha,U.axis_old ha,test_second U ha (U.axis_mom g i)]
  have he := hi.sum (fun j => T.coeff 0 h ρ j.succ) g g (k := 1) le_rfl (by decide)
  rw [he,hi.initial g f (by decide) (by decide),hi.test_one ha f h g ρ (by decide) (by decide)]
  change ρ * T.coeff 0 h ρ i.succ + _ = _
  rw [hi.second ha f h ρ]
  unfold responseThree
  ring


def earlyThree (A B u₂ g₂ u₃ : ℝ) := B*A^2 + A*u₂ + B*(u₂+g₂) + B*u₂ + u₃
def delayedThree (A B u₂ g₂ u₃ g₃ : ℝ) := B*A^2 + 2*A*u₂ + B*(u₂+g₂) + u₃ + g₃
def semanticThree (B C c₂ c₃ : ℝ) := C^3 + (2*C+B)*c₂ + c₃

theorem response_011 (u G : ℕ → ℝ) (a ρ : ℝ) :
    responseThree (fun x y k => u k+x*y*G k) a ρ (ρ+u 1) 0 1 1 =
    earlyThree (ρ+u 1+G 1) (ρ+u 1) (a^2*u 2) (a^2*G 2) (a^4*u 3) := by
  unfold responseThree earlyThree
  ring

theorem response_101 (u G : ℕ → ℝ) (a ρ : ℝ) :
    responseThree (fun x y k => u k+x*y*G k) a ρ (ρ+u 1) 1 0 1 =
    delayedThree (ρ+u 1+G 1) (ρ+u 1) (a^2*u 2) (a^2*G 2) (a^4*u 3) (a^4*G 3) := by
  unfold responseThree delayedThree
  ring

theorem response_sem (c : ℕ → ℝ) (a ρ B f h g : ℝ) :
    responseThree (fun _ _ k => c k) a ρ B f h g =
    semanticThree B (ρ+c 1) (a^2*c 2) (a^4*c 3) := by
  unfold responseThree semanticThree
  ring

theorem three_gap (A B u₂ g₂ u₃ g₃ : ℝ) :
    delayedThree A B u₂ g₂ u₃ g₃ - earlyThree A B u₂ g₂ u₃ = (A-B)*u₂+g₃ := by
  unfold delayedThree earlyThree
  ring
end
end GaussianComparison.Attention.Shortcut
