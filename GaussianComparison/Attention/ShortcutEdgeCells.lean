import GaussianComparison.Attention.ShortcutGridShell

/-! Cell upper sums for the two extra moments in Proposition 8.2. -/
namespace GaussianComparison.Attention.Shortcut
noncomputable section

local infixl:70 " *ₙ " => Nat.mul
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub

def edgeWeight (i : ℕ) :=
  let k := 2 *ₙ i -ₙ 1
  shellExp (Nat.div (k *ₙ k) 8) +ₙ 1000000000000

def edgeSlack (i d : ℕ) := (3 *ₙ d +ₙ 6 *ₙ i +ₙ 44) *ₙ 1000000000000000000000000000

def edgeNewton (a x : ℕ) := Nat.div (x *ₙ x +ₙ a) (2 *ₙ x) +ₙ 1

def edgeTop (s d : ℕ) :=
  let a := s *ₙ s +ₙ d *ₙ d
  let z := edgeNewton a (edgeNewton a (s +ₙ d))
  Nat.min (196 *ₙ gridScale) (s +ₙ z)

def edgeValue (trace : Bool) (s d : ℕ) :=
  bif trace then
    let m := edgeTop s d
    Nat.div (101 *ₙ m *ₙ gridScale) (800 *ₙ (202 *ₙ gridScale -ₙ m)) +ₙ 1
  else 18 *ₙ s *ₙ s +ₙ 5 *ₙ d *ₙ d

def edgeCell (trace : Bool) (i r : ℕ) :=
  let d := 2 *ₙ i -ₙ r
  let j := (i -ₙ r) +ₙ (r -ₙ i)
  let p := shellProb (Nat.div (i *ₙ d) 4)
  let w := shellProb (Nat.div (j *ₙ d) 4)
  let q := bif Nat.ble r i then w else gridScale -ₙ w
  let s := (70 *ₙ (p +ₙ q) -ₙ 64 *ₙ gridScale) +ₙ edgeSlack i d
  let t := 70 *ₙ (p -ₙ q) +ₙ edgeSlack i d
  let m := bif Nat.beq i j then 1 else 2
  m *ₙ edgeWeight j *ₙ edgeValue trace s t

def edgeLoop (trace : Bool) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => edgeLoop trace i r +ₙ edgeCell trace i r

def edgeRow (trace : Bool) (i : ℕ) :=
  edgeWeight i *ₙ edgeLoop trace i (2 *ₙ i +ₙ 1)

def EdgeCert (i n a b : ℕ) : Prop :=
  ∀ t : Bool, (∑ j ∈ Finset.range n, edgeRow t (i+j)) = if t then b else a

def edgeCheck (i a b : ℕ) := edgeRow false i = a ∧ edgeRow true i = b

theorem edge_checked {i a b : ℕ} (h : edgeCheck i a b) : EdgeCert i 1 a b := by
  obtain ⟨ha,hb⟩ := h
  intro t
  cases t <;> simp [ha,hb]

theorem EdgeCert.join {i n m a b A B : ℕ}
    (h : EdgeCert i n a b) (g : EdgeCert (i+n) m A B) :
    EdgeCert i (n+m) (a+A) (b+B) := by
  intro k
  rw [Finset.sum_range_add,h]
  simp only [← Nat.add_assoc]
  rw [g]
  cases k <;> simp

end
end GaussianComparison.Attention.Shortcut
