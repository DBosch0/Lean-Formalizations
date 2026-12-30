import GaussianComparison.Quant.Margin

/-! Two passes for damped feedback. -/
namespace GaussianComparison.Quant.Feedback
open scoped RealInnerProductSpace
open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one downdate, acting on an arbitrary vector. -/
def update (P : E → E) (x y : E) :=
  P y - (⟪P x, y⟫ / (1+⟪x, P x⟫)) • P x

/-- k steps from the right. Only the current operator is needed. -/
def backward (l : ℝ) (x : ℕ → E) (N : ℕ) : ℕ → E → E
  | 0 => fun y => l⁻¹ • y
  | k+1 => update (backward l x N k) (x (N-(k+1)))

def vec (l : ℝ) (x : ℕ → E) (N j : ℕ) :=
  backward l x N (N-(j+1)) (x j)

private theorem symmetry (l : ℝ) (x : ℕ → E) (N j : ℕ) (z y : E) :
    ⟪suffixGram l x N j z, y⟫ = ⟪z, suffixGram l x N j y⟫ := by
  simp only [suffixGram, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mul_comm, real_inner_comm z]

private theorem positive {l : ℝ} (x : ℕ → E) (N j : ℕ) (z : E) :
    l * ‖z‖^2 ≤ ⟪suffixGram l x N j z, z⟫ := by
  simp only [suffixGram, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_self_nonneg _)

private theorem rank_one {l : ℝ} (hl : 0 < l) (x : ℕ → E) {N j : ℕ} (hj : j < N)
    (P : E → E) (hp : ∀ y, suffixGram l x N (j+1) (P y) = y) :
    1 ≤ 1+⟪x j,P (x j)⟫ ∧ ∀ y, suffixGram l x N j (update P (x j) y) = y := by
  have h := positive (l := l) x N (j+1) (P (x j))
  rw [hp] at h
  have hd : 0 < 1 + ⟪x j, P (x j)⟫ := by nlinarith [mul_nonneg hl.le (sq_nonneg ‖P (x j)‖)]
  refine ⟨by nlinarith [mul_nonneg hl.le (sq_nonneg ‖P (x j)‖)], fun y => ?_⟩
  have hs := symmetry l x N (j+1) (P (x j)) (P y)
  rw [hp, hp] at hs
  have add (z : E) :
      suffixGram l x N j z = suffixGram l x N (j+1) z + ⟪x j, z⟫ • x j := by
    unfold suffixGram
    rw [← insert_Ico_add_one_left_eq_Ico hj, sum_insert (by simp)]
    simp [add_comm, add_left_comm]
  rw [add, update, map_sub, map_smul, hp, hp, inner_sub_right, real_inner_smul_right, hs]
  rw [show ⟪P (x j), y⟫ - ⟪P (x j), y⟫ / (1+⟪x j,P (x j)⟫) * ⟪x j,P (x j)⟫ =
      ⟪P (x j), y⟫ / (1+⟪x j,P (x j)⟫) by field_simp; ring, sub_add_cancel]

theorem inverse {l : ℝ} (hl : 0 < l) (x : ℕ → E) (N k : ℕ) (hk : k ≤ N) :
    ∀ y, suffixGram l x N (N-k) (backward l x N k y) = y := by
  induction k with
  | zero =>
    intro y
    simp [backward, suffixGram, smul_smul, hl.ne']
  | succ k ih =>
    have h := ih (by omega)
    rw [show N-k = N-(k+1)+1 by omega] at h
    exact (rank_one hl x (show N-(k+1) < N by omega) _ h).2

theorem solve {l : ℝ} (hl : 0 < l) (x : ℕ → E) {N j : ℕ} (hj : j < N) :
    suffixGram l x N (j+1) (vec l x N j) = x j ∧ 1 ≤ 1+⟪x j, vec l x N j⟫ := by
  have h := inverse hl x N (N-(j+1)) (by omega)
  rw [show N-(N-(j+1)) = j+1 by omega] at h
  exact ⟨h _, (rank_one hl x hj _ h).1⟩


/-- Suffix normal equations in observation space. -/
def Normal (l : ℝ) (x : ℕ → E) (N j : ℕ) (b : ℕ → ℝ) :=
  ∀ t ∈ Ico (j+1) N, l * b t =
    ⟪x t, x j - ∑ k ∈ Ico (j+1) N, b k • x k⟫

theorem coefficients {l : ℝ} (hl : 0 < l) (x : ℕ → E) {N j : ℕ} (hj : j < N)
    (b : ℕ → ℝ) :
    Normal l x N j b ↔ ∀ t ∈ Ico (j+1) N, b t = ⟪x t, vec l x N j⟫ := by
  have h := (solve hl x hj).1
  have expand (z : E) : suffixGram l x N (j+1) z =
      l • z + ∑ k ∈ Ico (j+1) N, ⟪x k,z⟫ • x k := by
    simp [suffixGram, LinearMap.sum_apply]
  constructor
  · intro hb
    let y := x j - ∑ k ∈ Ico (j+1) N, b k • x k
    have hy : suffixGram l x N (j+1) y = l • x j := by
      rw [expand]
      have hs : ∑ k ∈ Ico (j+1) N, ⟪x k,y⟫ • x k =
          l • ∑ k ∈ Ico (j+1) N, b k • x k := by
        rw [Finset.smul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [smul_smul, hb k hk]
      rw [hs, ← smul_add, sub_add_cancel]
    have he := positive (l := l) x N (j+1) (y - l • vec l x N j)
    rw [map_sub, map_smul, hy, h, sub_self, inner_zero_left] at he
    have heq : y = l • vec l x N j := by
      by_contra hn
      exact (not_lt_of_ge he) (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))))
    intro t ht
    apply mul_left_cancel₀ hl.ne'
    rw [hb t ht, ← real_inner_smul_right, ← heq]
  · intro hb t ht
    rw [expand] at h
    have hs := sum_congr (s₁ := Ico (j+1) N) rfl
      (fun k hk => congrArg (fun a : ℝ => a • x k) (hb k hk))
    rw [hs, ← h, add_sub_cancel_right, real_inner_smul_right, hb t ht]

/-- One column of the forward pass. The same stored vectors serve all outputs. -/
def state (x v : ℕ → E) (w : ℕ → ℝ) (Q : ℕ → ℝ → ℝ) : ℕ → E
  | 0 => 0
  | j+1 =>
    let z := state x v w Q j
    let a := w j - ⟪x j,z⟫
    z + (Q j a - a) • v j

def target (x v : ℕ → E) (w : ℕ → ℝ) (Q : ℕ → ℝ → ℝ) (j : ℕ) :=
  w j - ⟪x j, state x v w Q j⟫

/-- Comparison against the full pass defined by subtracting every earlier
innovation with its fitted coefficient. The map Q includes any tie rule. -/
theorem decisions {l : ℝ} (hl : 0 < l) (x : ℕ → E) (N : ℕ) (w : ℕ → ℝ)
    (Q : ℕ → ℝ → ℝ) (b : ℕ → ℕ → ℝ) (hb : ∀ i < N, Normal l x N i (b i))
    (a : ℕ → ℝ) (full : ∀ j < N, a j = w j -
      ∑ i ∈ range j, b i j * (Q i (a i) - a i)) :
    ∀ j < N, a j = target x (vec l x N) w Q j ∧
      Q j (a j) = Q j (target x (vec l x N) w Q j) := by
  let v := vec l x N
  have inv (j : ℕ) (hj : j ≤ N) :
      state x v w Q j = ∑ i ∈ range j, (Q i (a i) - a i) • v i := by
    induction j with
    | zero => simp [state]
    | succ j ih =>
      have prev := ih (by omega)
      have ht : a j = w j - ⟪x j, state x v w Q j⟫ := by
        rw [full j hj, prev, inner_sum]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        have hij := mem_range.mp hi
        rw [(coefficients hl x (show i < N by omega) _).mp (hb i (by omega)) j
          (mem_Ico.mpr ⟨hij,hj⟩), real_inner_smul_right, mul_comm]
      rw [state, sum_range_succ]
      dsimp only
      rw [← ht, prev]
  intro j hj
  have ht : a j = target x v w Q j := by
    rw [full j hj, target, inv j hj.le, inner_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hij := mem_range.mp hi
    rw [(coefficients hl x (hij.trans hj) _).mp (hb i (hij.trans hj)) j
      (mem_Ico.mpr ⟨hij,hj⟩), real_inner_smul_right, mul_comm]
  exact ⟨ht, congrArg (Q j) ht⟩

/- Count a multiply and an addition for each dot product entry. In the
backward pass form v, form the denominator with one dot and one addition,
and divide, multiply and subtract at each inverse entry. In the forward
pass count one dot, two subtractions, one scalar decision and one scaled
addition per output. We include initialisation of the inverse and state. -/
def backWork (p m : ℕ) := m^2 + ∑ _j ∈ range p, (m*(2*m) + (2*m+1) + m^2*3)

def forwardWork (p m b : ℕ) := m*b + ∑ _j ∈ range p, b*((2*m+3) + 2*m)

/-- Explicit uniform constants. The scratch entries cover a column, the
current target and innovation per output and scalar temporaries. -/
theorem cost (p m b : ℕ) (hp : 0 < p) (hm : 0 < m) :
    backWork p m ≤ 9*p*m^2 ∧ forwardWork p m b ≤ 8*p*m*b ∧
    m^2 + p*m + m*b + m + 2*b + 3 ≤ 5*(m^2 + p*m + m*b) := by
  simp only [backWork, forwardWork, sum_const, card_range, smul_eq_mul]
  have hm' : 1 ≤ m := hm
  have hp' : 1 ≤ p := hp
  have a : 1 ≤ m^2 := by exact one_le_pow₀ hm'
  have c : m ≤ m^2 := by nlinarith
  have d : m^2 ≤ p*m^2 := le_mul_of_one_le_left (Nat.zero_le _) hp'
  have e : b ≤ m*b := le_mul_of_one_le_left (Nat.zero_le _) hm'
  have f : m*b ≤ p*(m*b) := le_mul_of_one_le_left (Nat.zero_le _) hp'
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left p c, Nat.mul_le_mul_left p a]
  · nlinarith [Nat.mul_le_mul_left p e]
  · nlinarith
end
end GaussianComparison.Quant.Feedback
