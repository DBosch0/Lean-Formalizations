import GaussianComparison.Attention.ShortcutPassageWord
namespace GaussianComparison.Attention.Shortcut
open Real

def gapSq (x y : ℕ) :=
  let d := Nat.add (Nat.sub x y) (Nat.sub y x)
  Nat.mul d d

def rowSquares (f g : ℕ → ℕ) :=
  digitSum (fun j => gapSq (f j) (g j)) 128

def tokenPairOK (s : PassageSeed) (i : ℕ) :=
  let x := tokenInt s (Nat.mul 2 i)
  let y := tokenInt s (Nat.add (Nat.mul 2 i) 1)
  tokenOK s (Nat.mul 2 i) && tokenOK s (Nat.add (Nat.mul 2 i) 1) &&
  Nat.ble (rowSquares x (fun _ => passageBias)) (50*passageUnit^2) &&
  Nat.ble (rowSquares y (fun _ => passageBias)) (50*passageUnit^2) &&
  Nat.ble (rowSquares x y) (100*passageUnit^2)

def tokenBatch (s : PassageSeed) (i n : ℕ) := digitRun (fun k => tokenPairOK s (Nat.add i k)) n

noncomputable section
variable {s : PassageSeed} {i k m : ℕ}

theorem gap_cast (x y : ℕ) : (gapSq x y:ℝ) = ((x:ℝ)-y)^2 := by
  unfold gapSq
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.cast_mul]
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]; ring

theorem row_squares_bound {f g : ℕ → ℕ} {x y : PassageSpace} {B : ℕ}
    (hf : ∀ k : Fin 128, (f k.val:ℝ) = passageBias + x k * passageUnit)
    (hg : ∀ k : Fin 128, (g k.val:ℝ) = passageBias + y k * passageUnit)
    (h : rowSquares f g ≤ B*passageUnit^2) : ‖x-y‖^2 ≤ B := by
  have he : (rowSquares f g:ℝ) = ‖x-y‖^2*(passageUnit:ℝ)^2 := by
    rw [rowSquares,digit_sum,← Fin.sum_univ_eq_sum_range,Nat.cast_sum,
      EuclideanSpace.norm_eq,sq_sqrt (by positivity),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [gap_cast,hf j,hg j,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    ring
  apply le_of_mul_le_mul_right _ (show 0 < (passageUnit:ℝ)^2 by norm_num [passageUnit])
  rw [← he]
  exact_mod_cast h

structure PassageBounds (s : PassageSeed) (i k : ℕ) : Prop where
  check : ∀ j < k, tokenPairOK s (i+j) = true

theorem passage_batch (h : tokenBatch s i k = true) : PassageBounds s i k :=
  ⟨(digit_run _ _).mp h⟩

theorem PassageBounds.join (h : PassageBounds s i k) (h' : PassageBounds s (i+k) m) :
    PassageBounds s i (k+m) := by
  constructor
  intro j hj
  by_cases h₀ : j < k
  · exact h.check _ h₀
  rw [show i+j=i+k+(j-k) by omega]
  exact h'.check _ (by omega)

theorem PassageBounds.row (h : PassageBounds s 0 512) (i : Fin 512) :
    tokenOK s (2*i.val) = true ∧ tokenOK s (2*i.val+1) = true ∧
    ‖passageToken s i 0‖^2 ≤ 50 ∧ ‖passageToken s i 1‖^2 ≤ 50 ∧
    ‖passageToken s i 0 - passageToken s i 1‖^2 ≤ 100 := by
  have h₀ := h.check i.val i.isLt
  rw [zero_add] at h₀
  simp only [tokenPairOK,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq] at h₀
  obtain ⟨⟨⟨⟨hx,hy⟩,h₁⟩,h₂⟩,h₃⟩ := h₀
  have hz (k : Fin 128) : (passageBias:ℝ) = passageBias + (0 : PassageSpace) k * passageUnit := by simp
  have h₄ := token_int_eq (i := i) (j := 0) hx
  have h₅ := token_int_eq (i := i) (j := 1) hy
  refine ⟨hx,hy,?_,?_,?_⟩
  · simpa using row_squares_bound h₄ (g := fun _ => passageBias) hz h₁
  · simpa using row_squares_bound h₅ (g := fun _ => passageBias) hz h₂
  · simpa using row_squares_bound h₄ h₅ h₃

theorem PassageBounds.design (h : PassageBounds s 0 512) (i : Fin 512) :
    ‖(passageDesign s i).x‖^2 ≤ 50 ∧ ‖(passageDesign s i).y‖^2 ≤ 50 ∧
      (passageDesign s i).k ≤ 25/32 := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h.row i
  have he : (passageDesign s i).k =
      ‖(passageDesign s i).x-(passageDesign s i).y‖^2/128 := rfl
  rw [he,(passage_tokens s i).1,(passage_tokens s i).2]
  exact ⟨h₁,h₂,by linarith⟩
end
end GaussianComparison.Attention.Shortcut
