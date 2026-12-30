import GaussianComparison.Quant.GridSolution
import GaussianComparison.Quant.SpreadUniform

namespace GaussianComparison.Quant.Rotation
open Set Filter Topology Real Variational HaarPath HaarSpace FreeTrace Trajectory PrefixError
open FieldDiscs FeatureState GridClock GridFlow MeasureTheory
open scoped RealInnerProductSpace NNReal
noncomputable section

structure Params where
  a : ℝ
  H : ℝ
  W : ℝ
  B : ℝ
  c : ℝ
  grid : Finset ℝ
  f : ℝ → ℝ
  pos : 0 < a
  large : 1 ≤ H
  mono : Monotone f
  mem : ∀ u, f u ∈ grid
  bound : ∀ u, |f u| ≤ B
  gap : 0 < c
  low : ∀ u, c ≤ f u^2

structure Input (b : Params) where
  P : Type
  [fin : Fintype P]
  n : ℕ
  pos : 0 < n
  e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ P)
  m : MetricData (EuclideanSpace ℝ P)
  T : EuclideanSpace ℝ P →ₗ[ℝ] EuclideanSpace ℝ P
  lower : m.a = b.a
  data : Data m T n b.f b.grid b.H b.W b.B

attribute [instance] Input.fin
variable {b : Params} (A : Input b)
abbrev Mat := Matrix (Fin A.n) (Fin A.n) ℝ
def mass := ‖A.m.w‖^2/(A.n:ℝ)
def spread := SpreadBound.spread (SpreadTransfer.full A.m) A.n
def initial := FeatureState.observe A.m A.n A.n A.T

structure Sample (b : Params) where
  input : Input b
  O : Mat input
  orth : O ∈ Matrix.orthogonalGroup (Fin input.n) ℝ

variable (w : Sample b)
abbrev width := w.input.n
abbrev vec := dirs w.input.e w.O
def state (i : ℕ) := constraints w.input.m b.f (vec w) i
def obs (i : ℕ) : Values := fun j z y =>
  observation w.input.m w.input.T (width w) b.f j z y i (vec w)
def pred (i : ℕ) : Values := fun j z y =>
  prediction w.input.m w.input.T (width w) b.f j z y i (vec w)
def layer (t : ℝ) := index (width w) t
def free (t : ℝ) := width w - layer w t

theorem frameAt {i : ℕ} (hi : i ≤ width w) : Frame w.input.m (vec w) i :=
  frame w.input.e w.input.m w.orth w.input.data.top w.input.data.init hi

theorem fixed {i : ℕ} (hi : i ≤ width w) :
    ∀ x ∈ (state w i).S, ⟪(state w i).q,x⟫ = 0 := by
  intro x hx
  rw [state,← (current _ b.f _ (frameAt w hi)).1]
  exact PathGram.perp _ b.f w.input.data.init hx

theorem see {i : ℕ} (hi : i ≤ width w) (j : Tag) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    obs w i j z y = observe (state w i) (width w) (width w-i) w.input.T j z y :=
  atFrame _ _ _ _ _ (frameAt w hi) hz hy

theorem start (j : Tag) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    obs w 0 j z y = initial w.input j z y :=
  see w (Nat.zero_le _) j hz hy

theorem dim : Module.finrank ℝ (EuclideanSpace ℝ A.P) = A.n := by
  rw [Module.finrank_eq_card_basis A.e.toBasis,Fintype.card_fin]

theorem budget {i : ℕ} (hi : i ≤ width w) :
    PathBounds.Budget (state w i) (width w) b.H (max b.W (b.B^2)) :=
  PathBounds.budget w.input.pos (zero_lt_one.trans_le b.large) w.input.data.upper
    w.input.data.weight w.input.data.init b.bound (frameAt w hi) hi

theorem lower (i : ℕ) : (state w i).a = b.a :=
  (PathBounds.constant _ _ _ _).2.1.trans w.input.lower

def cap (b : Params) (U : ℝ) := max 1 (C b.a b.H (max b.W (b.B^2)) (exp U))

theorem represented {U t : ℝ} (ht : t ∈ Icc 0 U) :
    Represents b.a (cap b U) (obs w (layer w t)) ∧ Proper (obs w (layer w t)) := by
  have hi : layer w t ≤ width w := (GridClock.lt w.input.pos t).le
  have hc := FeatureState.finite (budget w hi) (dim w.input) w.input.T w.input.data.op
    ((GridClock.ratio w.input.pos ht.1).trans (exp_le_exp.mpr ht.2))
  rw [lower w] at hc
  constructor
  · intro j
    obtain ⟨L,hL,he⟩ := hc j
    exact ⟨L,enlarge hL (le_max_right ..),fun z hz y hy => by rw [see w hi j hz hy]; exact he z hz y hy⟩
  intro j z hz y hy
  have hx : 0 ≤ xArg j z := by cases j <;> simp [xArg,hz]
  have hu : 0 ≤ yArg j y := by cases j <;> simp [yArg,hy]
  rw [see w hi _ hx hu,see w hi _ hz hy]
  exact observed _ _ _ _ _ _ hz _ hy

end
end GaussianComparison.Quant.Rotation
