import GaussianComparison.Attention.ShortcutShellNode

/-! Paper VII, Appendix A. Boundary decomposition of the full signed square. -/
namespace GaussianComparison.Attention.Shortcut
noncomputable section

theorem intLine_step (i : ℕ) (f : ℤ → ℤ) :
    intLine (i+1) f = f (-((i+1:ℕ):ℤ)) + f (i+1:ℕ) + intLine i f := by
  have he : Finset.Icc (-((i+1:ℕ):ℤ)) ((i+1:ℕ):ℤ) =
      insert (-((i+1:ℕ):ℤ)) (insert ((i+1:ℕ):ℤ) (Finset.Icc (-(i:ℤ)) (i:ℤ))) := by
    ext j
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [intLine,he,Finset.sum_insert,Finset.sum_insert,intLine,add_assoc] <;>
    simp only [Finset.mem_insert,Finset.mem_Icc] <;> omega

theorem intLine_neg (i : ℕ) (f : ℤ → ℤ) :
    intLine i (fun x => f (-x)) = intLine i f := by
  induction i with
  | zero => simp [intLine]
  | succ i ih => rw [intLine_step,intLine_step i f,neg_neg,ih,add_comm (f _)]

theorem intLine_add (i : ℕ) (f g : ℤ → ℤ) :
    intLine i (fun x => f x + g x) = intLine i f + intLine i g :=
  Finset.sum_add_distrib

theorem intLine_mul (i : ℕ) (c : ℤ) (f : ℤ → ℤ) :
    intLine i (fun x => c * f x) = c * intLine i f := (Finset.mul_sum _ _ _).symm

def intSquare (k : TeacherIndex) (i : ℕ) :=
  intLine i fun j => intLine i fun x => signedNode k x j

theorem signed_edge_line (k : TeacherIndex) (i : ℕ) :
    let r : ℤ := (i+1:ℕ)
    intLine (i+1) (signedEdge k (i+1)) =
      2 * (signedNode k r (-r) + signedNode k r r +
        intLine i (signedNode k r) + intLine i (fun j => signedNode k j r)) := by
  intro r
  have he : intLine i (signedEdge k (i+1)) =
      intLine i (fun j => 2*(signedNode k r j + signedNode k j r)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [signedEdge,ite_eq_right (by omega : i+1 ≠ j.natAbs)]
  have hn : signedNode k (-r) r = signedNode k r (-r) := by
    simpa only [neg_neg] using signed_even k r (-r)
  rw [intLine_step,he,intLine_mul,intLine_add]
  change signedEdge k (i+1) (-r) + signedEdge k (i+1) r + _ = _
  have hr : r.natAbs = i+1 := Int.natAbs_natCast _
  simp only [signedEdge,Int.natAbs_neg,hr,↓reduceIte]
  unfold r at *
  rw [hn]
  ring

theorem square_step (k : TeacherIndex) (i : ℕ) :
    intSquare k (i+1) = intSquare k i + intLine (i+1) (signedEdge k (i+1)) := by
  let r : ℤ := (i+1:ℕ)
  have h₁ : intLine i (fun j => signedNode k (-r) j) = intLine i (signedNode k r) := by
    rw [← intLine_neg i (fun j => signedNode k (-r) j)]
    simp only [signed_even]
  have h₂ : intLine i (fun j => signedNode k j (-r)) = intLine i (fun j => signedNode k j r) := by
    rw [← intLine_neg i (fun j => signedNode k j (-r))]
    simp only [signed_even]
  have h₃ : signedNode k (-r) r = signedNode k r (-r) := by
    simpa only [neg_neg] using signed_even k r (-r)
  unfold r at *
  rw [signed_edge_line,intSquare,intLine_step,intSquare]
  simp only [intLine_step,intLine_add,signed_even,h₁,h₂,h₃]
  ring

theorem square_shells (k : TeacherIndex) (n : ℕ) :
    (intSquare k n : ShellRing) = (signedNode k 0 0 : ShellRing) +
      ∑ j ∈ Finset.range n, (shellTotal k (1+j) : ShellRing) := by
  induction n with
  | zero => simp [intSquare,intLine]
  | succ n ih =>
    rw [square_step,Int.cast_add,ih,Finset.sum_range_succ,← add_assoc,add_comm 1 n,shell_total_cast]


def periodWeight (r : ℕ) : ℤ := if r % 2 = 1 then 32 else if r % 4 = 0 then 14 else 12

theorem panel_period (f : ℤ → ℤ) (n : ℕ) :
    integerSum n f =
      (∑ r ∈ Finset.range (4*n), periodWeight r * f ((r:ℤ)-1536)) -
      7*f (-1536) + 7*f (edgeIndex n) := by
  induction n with
  | zero => simp [integerSum,edgeIndex]
  | succ n ih =>
    have he : integerSum (n+1) f = integerSum n f + integerPanel f (edgeIndex n) :=
      Finset.sum_range_succ _ _
    have ht (m : ℕ) : ((4*n+m:ℕ):ℤ)-1536 = edgeIndex n + m := by
      unfold edgeIndex
      push_cast
      ring
    have hp (m : ℕ) : periodWeight (4*n+m) = periodWeight m := by
      unfold periodWeight
      rw [show (4*n+m)%2 = m%2 by omega,show (4*n+m)%4 = m%4 by omega]
    rw [he,ih,Nat.mul_succ,Finset.sum_range_add,integerPanel,
      show edgeIndex (n+1) = edgeIndex n + 4 by unfold edgeIndex; push_cast; ring]
    simp only [ht,hp,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [periodWeight]
    ring

theorem panel_weight (f : ℤ → ℤ) :
    integerSum 768 f = intLine 1536 (fun j => (shellWeight j.natAbs : ℤ)*f j) := by
  let g := fun r : ℕ => (shellWeight ((r:ℤ)-1536).natAbs : ℤ) * f ((r:ℤ)-1536)
  let u := fun r : ℕ => periodWeight r * f ((r:ℤ)-1536)
  have he (r : ℕ) (hr : r < 3072) : u r = g r + (if r = 0 then 7*f (-1536) else 0) := by
    by_cases h : r = 0
    · subst r
      norm_num [u,g,periodWeight,shellWeight,Bool.cond_eq_ite,Nat.beq_eq]
      ring
    have h₁ : ((r:ℤ)-1536).natAbs ≠ 1536 := by omega
    have h₂ : ((r:ℤ)-1536).natAbs % 2 = r%2 := by omega
    have h₃ : ((r:ℤ)-1536).natAbs % 4 = 0 ↔ r%4 = 0 := by omega
    simp only [u,g,periodWeight,shellWeight,Bool.cond_eq_ite,Nat.beq_eq,h,h₁,show ∀ a b : ℕ, Nat.mod a b = a%b from fun _ _ => rfl,h₂,h₃,
      ↓reduceIte,add_zero]
    split_ifs <;> rfl
  have hh : (∑ r ∈ Finset.range 3072, u r) =
      (∑ r ∈ Finset.range 3072, g r) + 7*f (-1536) := by
    rw [Finset.sum_congr rfl (fun r hr => he r (Finset.mem_range.mp hr)),Finset.sum_add_distrib]
    simp
  have hend : g 3072 = 7*f (edgeIndex 768) := by
    norm_num [g,edgeIndex,shellWeight,Bool.cond_eq_ite,Nat.beq_eq]
  rw [panel_period,intLine_range]
  change (∑ r ∈ Finset.range 3072, u r) - _ + _ = ∑ r ∈ Finset.range (3072+1), g r
  rw [hh,add_sub_cancel_right,Finset.sum_range_succ g 3072,hend]

theorem integer_square (k : TeacherIndex) : integerRule k = intSquare k 1536 := by
  unfold integerRule intSquare
  simp only [panel_weight,← intLine_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  unfold signedNode
  ring
end
end GaussianComparison.Attention.Shortcut
