import GaussianComparison.Attention.ShortcutPack
namespace GaussianComparison.Attention.Shortcut
open Lean Elab Term

def gramBase : ℕ := 2^164

/- The elaborator supplies candidates only. CacheBatch proves their exact
agreement with the word-based definition used by the mathematical model. -/
private def gramTree (data : Array Nat) (i : Expr) (start : Nat) : Nat → Expr
  | 0 => mkRawNatLit data[start]!
  | d+1 =>
    let mid := start+2^d
    mkApp4 (mkConst ``cond [Level.one]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.ble) (mkRawNatLit mid) i)
      (gramTree data i mid d) (gramTree data i start d)

private def gramHint (r : ℕ) : ℕ :=
  Id.run do
    let mut out := 0
    for k in [:128] do
      out := gramBase*out + wordShift (passageWord r (127-k))
    return out

elab "passage_cache% " data:term : term => do
  let .lit (.strVal txt) := (← elabTerm data (some (mkConst ``String))).consumeMData
    | throwError "expected passage array"
  let rows := (txt.splitOn "\n").toArray
  unless rows.size == 1025 do throwError "expected 1024 vectors"
  let mut nums := #[]
  for row in rows.pop do
    let some v := Syntax.decodeNatLitVal? ("0x" ++ row)
      | throwError "invalid hex vector"
    nums := nums.push (gramHint v)
  return mkLambda `idx .default (mkConst ``Nat) (gramTree nums (mkBVar 0) 0 10)

set_option maxHeartbeats 12000000
def gram100 : Nat → Nat := passage_cache% (include_str "Passage/100.hex")
def gram101 : Nat → Nat := passage_cache% (include_str "Passage/101.hex")
def gram103 : Nat → Nat := passage_cache% (include_str "Passage/103.hex")
def gram105 : Nat → Nat := passage_cache% (include_str "Passage/105.hex")

def gramRows : PassageSeed → ℕ → ℕ
  | .s100 => gram100
  | .s101 => gram101
  | .s103 => gram103
  | .s105 => gram105

def cacheTest (s : PassageSeed) (j n : ℕ) :=
  digitRun (fun i => Nat.beq (gramRows s (j+i))
    (digitSum (fun k => Nat.mul (tokenInt s (j+i) k) (Nat.pow gramBase k)) 128)) n

structure CacheBatch (s : PassageSeed) (j n : ℕ) : Prop where
  eq : ∀ i < n, gramRows s (j+i) = packNat gramBase (tokenInt s (j+i)) 128

section
variable {s : PassageSeed} {i k m : ℕ}

theorem cache_test (h : cacheTest s i k = true) : CacheBatch s i k := by
  constructor
  intro j hj
  rw [pack_eq]
  exact Nat.eq_of_beq_eq_true ((digit_run _ _).mp h j hj)

theorem CacheBatch.join (h : CacheBatch s i k) (h' : CacheBatch s (i+k) m) :
    CacheBatch s i (k+m) := by
  constructor
  intro j hj
  by_cases h₀ : j < k
  · exact h.eq _ h₀
  rw [show i+j=i+k+(j-k) by omega]
  exact h'.eq _ (by omega)
end
end GaussianComparison.Attention.Shortcut
