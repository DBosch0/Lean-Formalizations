import GaussianComparison.Attention.ShortcutGridShell

/-! Paper VII, Appendix A. The signed observable represented by each natural-number node. -/
namespace GaussianComparison.Attention.Shortcut
noncomputable section

abbrev ShellRing := ZMod shellBase

theorem shell_sub_cast (x y : ℕ) : (shellSub x y : ShellRing) = x - (y : ShellRing) := by
  have ht := Nat.mod_lt y (show 0 < shellBase by decide)
  change (↑(x + shellBase - y % shellBase) : ZMod shellBase) = _
  rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_self,add_zero]

theorem shell_exp_eq (x : ℕ) : shellExp x = gridExp x := rfl

theorem shell_prob_eq (x : ℕ) : shellProb x = gridProb x := by
  unfold gridProb
  rw [sq]
  rfl

theorem shell_pos_cast (x : ℕ) : (shellPos x : ShellRing) = (gridTarget x : ShellRing) := by
  simp only [shellPos,shell_sub_cast,Nat.mul_eq,shell_prob_eq,gridTarget,Int.natAbs_natCast,
    Int.natCast_nonneg,↓reduceIte]
  push_cast
  rfl

theorem shell_neg_cast (x : ℕ) : (shellNeg x : ShellRing) = (gridTarget (-(x:ℤ)) : ShellRing) := by
  by_cases h : x = 0
  · subst x
    have he : shellNeg 0 = shellPos 0 := by decide +kernel
    rw [he,Int.natCast_zero,neg_zero]
    exact shell_pos_cast 0
  have hn : ¬ 0 ≤ -(x:ℤ) := by omega
  simp only [shellNeg,shell_sub_cast,Nat.mul_eq,shell_prob_eq,gridTarget,Int.natAbs_neg,
    Int.natAbs_natCast,hn,↓reduceIte]
  push_cast
  rfl

theorem shell_factor_cast (x : ℤ) :
    (shellFactor x.natAbs : ShellRing) = shellWeight x.natAbs * (integerFactor x : ShellRing) := by
  have he : (2*x^2).natAbs = 2*x.natAbs*x.natAbs := by
    rw [sq,Int.natAbs_mul,Int.natAbs_mul,← mul_assoc]
    rfl
  simp only [shellFactor,Nat.mul_eq,Nat.cast_mul,shell_exp_eq,integerFactor,he]

theorem shell_value_cast (k : TeacherIndex) (i j t u : ℕ) (I J T U : ℤ)
    (hi : (i : ShellRing) = I) (hj : (j : ShellRing) = J)
    (ht : (t : ShellRing) = T) (hu : (u : ShellRing) = U) :
    (shellValue k i j t u : ShellRing) =
      ((integerValue k T U I J + integerValue k U T J I : ℤ) : ShellRing) := by
  cases k <;> simp only [shellValue,integerValue,Nat.add_eq,Nat.mul_eq,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,shell_sub_cast,hi,hj,ht,hu] <;>
    push_cast <;> ring


def signedNode (k : TeacherIndex) (i j : ℤ) : ℤ :=
  shellWeight i.natAbs * (shellWeight j.natAbs : ℤ) * integerNode k i j

theorem signed_even (k : TeacherIndex) (i j : ℤ) :
    signedNode k (-i) (-j) = signedNode k i j := by
  have ha : -i*(-i - -j) = i*(i-j) := by ring
  have hb : -j*(-j - -i) = j*(j-i) := by ring
  simp only [signedNode,Int.natAbs_neg,integerNode,integerFactor,neg_sq,ha,hb]
  cases k <;> simp only [integerValue] <;> ring

def innerTarget (i r : ℕ) :=
  let j := (i-r)+(r-i)
  let d := 2*i-r
  if r ≤ i then shellPos (j*d) else shellNeg (j*d)

theorem inner_cast (i r : ℕ) (hr : r ≤ 2*i) :
    (innerTarget i r : ShellRing) =
      (gridTarget (((r:ℤ)-i)*((r:ℤ)-i-i)) : ShellRing) := by
  unfold innerTarget
  dsimp only
  split
  next h =>
    rw [Nat.sub_eq_zero_of_le h,add_zero,shell_pos_cast,Nat.cast_mul,Nat.cast_sub h,
      Nat.cast_sub hr]
    push_cast
    congr 2
    ring
  next h =>
    have hh : i ≤ r := by omega
    rw [Nat.sub_eq_zero_of_le hh,zero_add,shell_neg_cast,Nat.cast_mul,Nat.cast_sub hh,
      Nat.cast_sub hr]
    push_cast
    congr 2
    ring

def signedEdge (k : TeacherIndex) (i : ℕ) (j : ℤ) :=
  (if i = j.natAbs then 1 else 2 : ℤ) * (signedNode k i j + signedNode k j i)

theorem shell_node_cast (k : TeacherIndex) (i r : ℕ) (hr : r ≤ 2*i) :
    (shellFactor i : ShellRing) * (shellNode k i r : ShellRing) =
      (signedEdge k i ((r:ℤ)-i) : ShellRing) := by
  let j := (r:ℤ)-i
  have hj : j.natAbs = (i-r)+(r-i) := by unfold j; omega
  have he : shellNode k i r = (if i = j.natAbs then 1 else 2) * shellFactor j.natAbs *
      shellValue k i (shellSub r i) (shellPos (i*(2*i-r))) (innerTarget i r) := by
    rw [hj]
    simp only [shellNode,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq,
      innerTarget]
  have hi : (shellPos (i*(2*i-r)) : ShellRing) =
      (gridTarget ((i:ℤ)*(i-j)) : ShellRing) := by
    rw [shell_pos_cast,Nat.cast_mul,Nat.cast_sub hr]
    unfold j
    push_cast
    congr 2
    ring
  have hs : (shellSub r i : ShellRing) = (j : ShellRing) := by
    rw [shell_sub_cast]
    simp [j]
  have hf : (shellFactor i : ShellRing) = shellWeight i * (integerFactor i : ShellRing) := by
    simpa only [Int.natAbs_natCast] using shell_factor_cast (i:ℤ)
  have hu : (innerTarget i r : ShellRing) = (gridTarget (j*(j-i)) : ShellRing) :=
    inner_cast i r hr
  change _ = (signedEdge k i j : ShellRing)
  rw [he,Nat.cast_mul,Nat.cast_mul,hf,shell_factor_cast,
    shell_value_cast k _ _ _ _ (i:ℤ) _ _ _ (by simp) hs hi hu]
  simp only [signedEdge,signedNode,Int.natAbs_natCast,integerNode]
  split <;> push_cast <;> ring

def intLine (i : ℕ) (f : ℤ → ℤ) := ∑ j ∈ Finset.Icc (-(i:ℤ)) (i:ℤ), f j

theorem intLine_range (i : ℕ) (f : ℤ → ℤ) :
    intLine i f = ∑ r ∈ Finset.range (2*i+1), f ((r:ℤ)-i) := by
  symm
  unfold intLine
  apply Finset.sum_bij (fun (r : ℕ) _ => (r:ℤ)-i)
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  · intros
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨(j+i).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  · intros
    rfl

theorem shell_loop_sum (k : TeacherIndex) (i n : ℕ) :
    shellLoop k i n = ∑ r ∈ Finset.range n, shellNode k i r := by
  induction n with
  | zero => simp [shellLoop]
  | succ n ih => rw [shellLoop,Nat.add_eq,ih,Finset.sum_range_succ]

theorem shell_total_cast (k : TeacherIndex) (i : ℕ) :
    (shellTotal k i : ShellRing) = (intLine i (signedEdge k i) : ShellRing) := by
  rw [intLine_range,shellTotal,Nat.mul_eq,Nat.add_eq,Nat.mul_eq,shell_loop_sum,
    Nat.cast_mul,Nat.cast_sum,Finset.mul_sum,Int.cast_sum]
  exact Finset.sum_congr rfl fun r hr => shell_node_cast k i r
    (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
end
end GaussianComparison.Attention.Shortcut
