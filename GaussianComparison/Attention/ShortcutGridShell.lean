import GaussianComparison.Attention.ShortcutInteger

/-! Paper VII, Appendix A. A natural-number evaluator for square shells of the
integer quadrature grid. All results are checked modulo a common bound. -/
namespace GaussianComparison.Attention.Shortcut
noncomputable section

def shellBase : ℕ := 4562440617622195218641171605700291324893228507248559930579192517899275167208677386505912811317371399778642309573594407310688704721375437998252661319722214188251994674360264950082874192246603776

local infixl:70 " *ₙ " => Nat.mul
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub

def shellSub (x y : ℕ) := x +ₙ shellBase -ₙ Nat.mod y shellBase

def shellWeight (j : ℕ) :=
  bif Nat.beq j 1536 then 7 else
  bif Nat.beq (Nat.mod j 2) 1 then 32 else
  bif Nat.beq (Nat.mod j 4) 0 then 14 else 12

def shellExp (m : ℕ) :=
  Nat.div (gridPow (gridPow gridBase 1536) (Nat.div m 1536) *ₙ
    gridPow gridBase (Nat.mod m 1536)) gridScale

def shellProb (m : ℕ) := Nat.div (gridScale *ₙ gridScale) (gridScale +ₙ shellExp m)
def shellPos (m : ℕ) := shellSub (70 *ₙ shellProb m) (32 *ₙ gridScale)
def shellNeg (m : ℕ) := shellSub (38 *ₙ gridScale) (70 *ₙ shellProb m)

def shellValue (k : TeacherIndex) (i j t u : ℕ) :=
  let x := shellSub (2 *ₙ t *ₙ i) ((t +ₙ u) *ₙ j)
  let y := shellSub (2 *ₙ u *ₙ j) ((t +ₙ u) *ₙ i)
  match k with
  | .tau => t +ₙ u
  | .beta => shellSub (t *ₙ i *ₙ i +ₙ u *ₙ j *ₙ j) ((t +ₙ u) *ₙ i *ₙ j)
  | .energy => 2 *ₙ (x *ₙ x +ₙ y *ₙ y)
  | .third => 4 *ₙ shellSub (t *ₙ x *ₙ x +ₙ u *ₙ y *ₙ y) ((t +ₙ u) *ₙ x *ₙ y)

def shellFactor (i : ℕ) := shellWeight i *ₙ shellExp (2 *ₙ i *ₙ i)

def shellNode (k : TeacherIndex) (i r : ℕ) :=
  let d := 2 *ₙ i -ₙ r
  let j := (i -ₙ r) +ₙ (r -ₙ i)
  let t := shellPos (i *ₙ d)
  let u := bif Nat.ble r i then shellPos (j *ₙ d) else shellNeg (j *ₙ d)
  let m := bif Nat.beq i j then 1 else 2
  m *ₙ shellFactor j *ₙ shellValue k i (shellSub r i) t u

def shellLoop (k : TeacherIndex) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => shellLoop k i r +ₙ shellNode k i r

def shellTotal (k : TeacherIndex) (i : ℕ) :=
  shellFactor i *ₙ shellLoop k i (2 *ₙ i +ₙ 1)

def shellBatch (k : TeacherIndex) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => shellBatch k i n +ₙ shellTotal k (i +ₙ n)

def shellCheck (i n a b c d : ℕ) : Prop :=
  shellBatch .tau i n % shellBase = a ∧ shellBatch .beta i n % shellBase = b ∧
  shellBatch .energy i n % shellBase = c ∧ shellBatch .third i n % shellBase = d


def shellSelect (a b c d : ℕ) (k : TeacherIndex) : ℕ :=
  match k with
  | .tau => a
  | .beta => b
  | .energy => c
  | .third => d

def ShellCert (i n a b c d : ℕ) : Prop :=
  ∀ k, (∑ j ∈ Finset.range n, (shellTotal k (i+j) : ZMod shellBase)) =
    (shellSelect a b c d k : ZMod shellBase)

theorem shellBatch_sum (k : TeacherIndex) (i n : ℕ) :
    (shellBatch k i n : ZMod shellBase) =
      ∑ j ∈ Finset.range n, (shellTotal k (i+j) : ZMod shellBase) := by
  induction n with
  | zero => simp [shellBatch]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,shellBatch]
    exact Nat.cast_add _ _

theorem shell_checked {i n a b c d : ℕ} (h : shellCheck i n a b c d) :
    ShellCert i n a b c d := by
  intro k
  rw [← shellBatch_sum,← ZMod.natCast_mod]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  cases k <;> simp only [shellSelect,h₁,h₂,h₃,h₄]

theorem ShellCert.join {i n m a b c d A B C D : ℕ}
    (h : ShellCert i n a b c d) (g : ShellCert (i+n) m A B C D) :
    ShellCert i (n+m) (a+A) (b+B) (c+C) (d+D) := by
  intro k
  rw [Finset.sum_range_add,h]
  simp only [← Nat.add_assoc]
  rw [g]
  cases k <;> simp [shellSelect]
end
end GaussianComparison.Attention.Shortcut
