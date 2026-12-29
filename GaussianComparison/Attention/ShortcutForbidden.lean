import GaussianComparison.Attention.ShortcutBlockNorm
namespace GaussianComparison.Attention.Shortcut
open Real Module Filter Topology
open scoped InnerProductSpace
noncomputable section

def forbiddenStrip (C x y : ℝ) :=
  1000*(1+C) < |x+y| ∧ |x-y| * |x+y| < 0.04

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w : E} {r Q R : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem strip_test {Y : Example E} (hy : boundedExample Y) {C x y : ℝ}
    (hc : 0 ≤ C) (h : forbiddenStrip C x y) :
    2*C < fieldBlock Y.k Y.t Y.s x y 1 (-1) := by
  let A := |x+y|/4
  have ht : 1000*(1+C) < |x+y| := h.1
  have hd : |x-y| ≤ 1 := by
    by_contra! he
    linarith only [one_lt_mul_of_lt_of_le he (show 1 ≤ |x+y| by linarith),h.2]
  have h₀ : |x-y| ≤ A := by unfold A; linarith
  have hx : A ≤ |x| := by
    have he := abs_sub (2*x) (x-y)
    rw [show 2*x-(x-y) = x+y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    unfold A; linarith
  have hy' : A ≤ |y| := by
    have he := abs_add_le (2*y) (x-y)
    rw [show 2*y+(x-y) = x+y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    unfold A; linarith
  have hl : |x*(x-y)| ≤ 0.04 := by
    rw [abs_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans h.2.le
    have hi := abs_add_le (x+y) (x-y)
    rw [show x+y+(x-y) = 2*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
    linarith
  have hm : |y*(y-x)| ≤ 0.04 := by
    rw [abs_mul,abs_sub_comm y,mul_comm]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans h.2.le
    have hi := abs_sub (x+y) (x-y)
    rw [show x+y-(x-y) = 2*y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
    linarith
  have hi := curve_large hy.1 hl (y := 1) (q := 1-(-1)) (by norm_num) (by norm_num) hx h₀
  have hj := curve_large hy.2.1 hm (y := -1) (q := -1-1) (by norm_num) (by norm_num)
    hy' (by rw [abs_sub_comm]; exact h₀)
  have hk := pow_le_pow_left₀ (by positivity : 0 ≤ 250*(1+C))
    (show 250*(1+C) ≤ A by unfold A; linarith) 2
  unfold fieldBlock
  refine lt_of_lt_of_le ?_ (mul_le_mul (show 0.2 ≤ Y.k/2 by linarith [hy.2.2.1])
    (add_le_add hi hj) (by linarith [sq_nonneg C]) (by linarith [hy.2.2.1]))
  linarith [sq_nonneg C]

variable [FiniteDimensional ℝ E]

def Excludes (X : Fin n → Example E) (u w : E) (C : ℝ) :=
  ∀ i, ‖blockHessian (X i) u w‖ ≤ C ∧
    ¬ forbiddenStrip C ⟪(X i).x+u,w⟫_ℝ ⟪(X i).y-u,w⟫_ℝ

theorem SparseDesign.excludes (h : SparseDesign X u) (hr : |1-2*r| ≤ 1)
    (hw : ‖w‖ ≤ R) (hq : ‖fderiv ℝ (update X r u) w‖ ≤ Q) :
    Excludes X u w (blockCap R Q) := by
  intro i
  have hb := h.block_norm_le hr hw hq i
  refine ⟨hb,fun hf => ?_⟩
  have ht := strip_test (h.bounded i) ((norm_nonneg _).trans hb) hf
  have hi := (le_abs_self _).trans (h.block_control hr hq i 1 (-1))
  unfold blockTest at hi
  linarith only [hi,ht,blockCap_mono (Q := Q) (norm_nonneg _) hw]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ}

theorem gaussian_exclusion (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (v : ∀ d, F d) :
    ∀ᶠ s in trainingFilter F N, let X := sampleDesign (v s.1) s.1 s.2;
      ∀ (u w : F s.1) (r R Q : ℝ), ‖u‖ ≤ 1 → |1-2*r| ≤ 1 → ‖w‖ ≤ R →
        ‖fderiv ℝ (update X r u) w‖ ≤ Q → Excludes X u w (blockCap R Q) :=
  (gaussian_sparse hd ha hu hN v).mono fun _ h u _ _ _ _ hu hr hw hq =>
    (h u hu).excludes hr hw hq

end
end GaussianComparison.Attention.Shortcut
