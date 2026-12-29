import Mathlib

/-! Paper VII. Statement interfaces for the first deterministic proof obligations.
These are definitions of propositions. No declaration assumes their truth. -/
namespace GaussianComparison.Attention.Shortcut
noncomputable section

/-- Cubic semantic correction for one step. q is the squared norm. -/
def cubic (g q m c : ℝ) : ℝ := -c * (q + 7*g*m^2) / 16

/-- Theorem 2.2. The two cubic corrections include propagation through
the second linear step. s is the common non-position squared norm after one step. -/
def SwapClaim : Prop :=
  ∀ A B C q s m c : ℝ, 1 < A → 0 < B → 9*(B-1) ≤ A-1 →
    0 < C → m ≠ 0 → c ≠ 0 →
    0 < c * ((C*cubic 0 q m c + cubic 1 ((B*m)^2+s) (B*m) (C*c)) -
      (C*cubic 1 q m c + cubic 0 ((A*m)^2+s) (A*m) (C*c)))

/-- Theorem 4.2. The gap of the two affine clocks on the restored branch. -/
def ClockClaim : Prop :=
  ∀ P H U R K : ℝ, 0 < U → U < H → H < P → 0 < R →
    let k := (P-H)/(H*(P-U))
    0 < k ∧ k < 1/H ∧
    (R+(P-U)*K)/P - R/H = (P-U)/P * (K-k*R)

/-- Proposition 9.2. The scalar accumulation of the local error estimates. -/
def TubeClaim : Prop :=
  ∀ e q b r x : ℕ → ℝ, x 0 ≤ r 0 →
    (∀ i, 0 ≤ x i ∧ 0 ≤ q i ∧ 0 ≤ b i) →
    (∀ i, x (i+1) ≤ e i + q i*x i + b i*(x i)^2) →
    (∀ i, e i + q i*r i + b i*(r i)^2 ≤ r (i+1)) →
    ∀ i, x i ≤ r i

/-- Theorem 10.4. Coercive bound along a cofinal sequence of horizons. -/
def EnergyClaim : Prop :=
  ∀ (f E J : ℕ → ℝ) (a C : ℝ), 0.994 < a →
    E 0 = 0 → J 0 = 0 → Monotone E → (∀ i, 0 ≤ f i) →
    (∀ i, 2*(f (i+1)-f i) ≤ -(a-0.59)*(E (i+1)-E i) +
      0.101*(J (i+1)-J i)) →
    (∀ n, ∃ N ≥ n, J N ≤ 4*E N + C) →
    ∀ n, E n ≤ (2*f 0 + 0.101*C)/(a-0.994)

/-- Theorem 2.2. false means off. Restrict comparisons to one finite horizon. -/
def OrderClaim : Prop :=
  ∀ (score : List Bool → ℝ) (T : ℕ),
    (∀ l r : List Bool, l.length + 2 + r.length = T →
      score (l ++ true :: false :: r) < score (l ++ false :: true :: r)) →
    ∀ s : List Bool, s.length = T →
      let best := List.replicate (s.count false) false ++ List.replicate (s.count true) true
      s ≠ best → score s < score best

end
end GaussianComparison.Attention.Shortcut

namespace GaussianComparison.Attention.Shortcut
open Filter Topology
noncomputable section

def onMap (a b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1*(1+a-31*x.1^2/16-x.2^2/2), x.2*(1+b-x.1^2/2-x.2^2/16))

def offMap (e b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1*(1+e-(x.1^2+x.2^2)/16), x.2*(1+b-(x.1^2+x.2^2)/16))

def admissible (a b e : ℝ) : Prop :=
  let r := Real.sqrt (16*e) / Real.sqrt (16*a/31)
  0 < e ∧ e < b ∧ b < a ∧ a < 1/4 ∧ a < 8*b ∧ b < 8*a/31 ∧
    1 ≤ r ∧ a*r*(1+r) < 1

def reaches {X : Type*} [TopologicalSpace X] (F : X → X) (x y : X) : Prop :=
  Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 y)

/-- Theorem 4.1, with the continuation included in reaches. -/
def MatchedClaim : Prop :=
  ∀ a b e m c k : ℝ, admissible a b e → 0 < m → 0 < c → 1/Real.log (1+b) < k →
  ∀ᶠ j : ℝ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    let R := Real.log (1/ε)
    let F := onMap a b
    let G := offMap e b
    let x := (ε*m, ε*c)
    reaches F (F^[⌈j*R⌉₊] (G^[⌈k*R⌉₊] x)) (0, Real.sqrt (16*b)) ∧
    reaches F (G^[⌈k*R⌉₊] (F^[⌈j*R⌉₊] x)) (Real.sqrt (16*a/31), 0)

/-- Theorem 4.2, with one band for all integer durations. -/
def DurationClaim : Prop :=
  ∀ a b e m c : ℝ, admissible a b e → 0 < m → 0 < c →
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : ℕ,
    let P := Real.log (1+a)
    let H := Real.log (1+b)
    let U := Real.log (1+e)
    let center := (P-H)/(H*(P-U))*Real.log (1/ε)
    let y := (offMap e b)^[K] (ε*m, ε*c)
    ((K:ℝ) ≤ center-D → reaches (onMap a b) y (Real.sqrt (16*a/31),0)) ∧
    (center+D ≤ (K:ℝ) → reaches (onMap a b) y (0,Real.sqrt (16*b)))

/-- Normalised positional axis after the late suppression block. -/
def ReturnClaim : Prop :=
  ∀ a r : ℝ, 0 < a → 1 ≤ r → a*r*(1+r) < 1 →
  ∀ x : ℕ → ℝ, x 0 ∈ Set.Icc 1 r →
    (∀ i, x (i+1) = x i * (1+a-a*(x i)^2)) → Tendsto x atTop (𝓝 1)
end
end GaussianComparison.Attention.Shortcut
