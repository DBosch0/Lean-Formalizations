import Lean
namespace GaussianComparison.Attention.Shortcut
open Lean Elab Term
/- Parse literal input data once at elaboration. The resulting definition is
a balanced lookup of 1024 natural number literals, with 128 consecutive
64-bit words per literal. The elaborator produces no proofs. -/
private def rowTree (data : Array Nat) (i : Expr) (start : Nat) : Nat → Expr
  | 0 => mkRawNatLit data[start]!
  | d+1 =>
    let mid := start+2^d
    mkApp4 (mkConst ``cond [Level.one]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.ble) (mkRawNatLit mid) i)
      (rowTree data i mid d) (rowTree data i start d)

elab "passage_hex% " data:term : term => do
  let .lit (.strVal txt) := (← elabTerm data (some (mkConst ``String))).consumeMData
    | throwError "expected a literal hexadecimal passage array"
  let rows := (txt.splitOn "\n").toArray
  unless rows.size == 1025 && rows[1024]! == "" do throwError "expected 1024 vectors"
  let mut nums := #[]
  for row in rows.pop do
    unless row.utf8ByteSize == 2048 do throwError "expected 128 binary64 words"
    let some v := Syntax.decodeNatLitVal? ("0x" ++ row)
      | throwError "invalid hex vector"
    nums := nums.push v
  return mkLambda `idx .default (mkConst ``Nat) (rowTree nums (mkBVar 0) 0 10)

section
set_option maxHeartbeats 4000000
def passage100 : Nat → Nat := passage_hex% (include_str "Passage/100.hex")
def passage101 : Nat → Nat := passage_hex% (include_str "Passage/101.hex")
def passage103 : Nat → Nat := passage_hex% (include_str "Passage/103.hex")
def passage105 : Nat → Nat := passage_hex% (include_str "Passage/105.hex")

def passageWord (row col : Nat) := Nat.mod (Nat.shiftRight row ((127-col)*64)) (2^64)
end
end GaussianComparison.Attention.Shortcut
