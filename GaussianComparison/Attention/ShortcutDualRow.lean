import GaussianComparison.Attention.ShortcutRoughSegment
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u x y z a b : E} {N : ℝ}

def diagGood (N : ℝ) (x : E) := 0.05*N ≤ ⟪x,x⟫_ℝ ∧ ⟪x,x⟫_ℝ ≤ 0.08*N
def crossGood (N : ℝ) (x y : E) := |⟪x,y⟫_ℝ| ≤ 0.000000001*N

structure DualRow (N : ℝ) (x y a : E) : Prop where
  self : ⟪x,a⟫_ℝ = 1
  other : ⟪y,a⟫_ℝ = 0
  coeff : ∃ c d : ℝ, |c| ≤ 40 ∧ |d| ≤ 1 ∧ N • a = c • x+d • y

theorem dual_exists (hn : 0 < N) (hx : diagGood N x) (hy : diagGood N y)
    (hxy : crossGood N x y) : ∃ a, DualRow N x y a := by
  let A := ⟪x,x⟫_ℝ
  let B := ⟪x,y⟫_ℝ
  let C := ⟪y,y⟫_ℝ
  let D := A*C-B^2
  have ha : 0.05*N ≤ A := hx.1
  have hc : 0.05*N ≤ C := hy.1
  have hc' : C ≤ 0.08*N := hy.2
  have hb : |B| ≤ 0.001*N := hxy.trans (by linarith)
  have hd : 0.002*N^2 ≤ D := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h
    unfold D
    linarith only [h,mul_le_mul ha hc (by positivity) (by linarith : 0 ≤ A),sq_nonneg N]
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hd
  let a := (C/D) • x - (B/D) • y
  refine ⟨a,?_,?_,N*C/D,-(N*B/D),?_,?_,?_⟩
  · unfold a
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    change C/D*A-B/D*B = 1
    field_simp
    unfold D; ring
  · unfold a
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm x y]
    change C/D*B-B/D*C = 0
    ring
  · have : 0 < C := by linarith
    rw [abs_of_nonneg (by positivity : 0 ≤ N*C/D),div_le_iff₀ hp]
    linarith only [hd,mul_le_mul_of_nonneg_left hc' hn.le]
  · rw [abs_neg,abs_div,abs_mul,abs_of_pos hn,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hd,mul_le_mul_of_nonneg_left hb hn.le,sq_nonneg N]
  · unfold a
    rw [smul_sub,smul_smul,smul_smul,neg_smul,← sub_eq_add_neg,mul_div_assoc,mul_div_assoc]

theorem DualRow.small (h : DualRow N x y a) (hn : 0 < N) : √N*‖a‖ ≤ 10 := by
  obtain ⟨c,d,hc,_,he⟩ := h.coeff
  have hi := congrArg (fun z => ⟪z,a⟫_ℝ) he
  simp only [real_inner_smul_left,inner_add_left,h.self,h.other,real_inner_self_eq_norm_sq,
    mul_one,mul_zero,add_zero] at hi
  have hh : (√N*‖a‖)^2 ≤ 40 := by
    rw [mul_pow,sq_sqrt hn.le,hi]
    exact (le_abs_self _).trans hc
  nlinarith

theorem DualRow.cross (h : DualRow N x y a) (hn : 0 < N)
    (hx : crossGood N z x) (hy : crossGood N z y) :
    |⟪z,a⟫_ℝ| ≤ 0.0000001 := by
  obtain ⟨c,d,hc,hd,he⟩ := h.coeff
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn,← abs_mul,← real_inner_smul_right,he,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,abs_of_pos hn]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul hc hx (abs_nonneg _) (by norm_num),
    mul_le_mul hd hy (abs_nonneg _) (by norm_num),hn]

theorem DualRow.frame (h : DualRow N x y a) (z : E) :
    N^2*⟪a,z⟫_ℝ^2 ≤ 3200*(⟪x,z⟫_ℝ^2+⟪y,z⟫_ℝ^2) := by
  obtain ⟨c,d,hc,hd,he⟩ := h.coeff
  rw [← mul_pow,← real_inner_smul_left,he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have hi {p q : ℝ} (hp : |p| ≤ 40) : (p*q)^2 ≤ 1600*q^2 := by
    rw [mul_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at hh
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith only [hi (q := ⟪x,z⟫_ℝ) hc,hi (q := ⟪y,z⟫_ℝ) (hd.trans (by norm_num)),
    sq_nonneg (c*⟪x,z⟫_ℝ-d*⟪y,z⟫_ℝ)]


structure RoughDesign (X : Fin n → Example E) (u : E) : Prop where
  bounded : ∀ i, boundedExample (X i)
  stack : ∀ z, ∑ i, pairFieldsSq (X i) u z ≤ 10*n*‖z‖^2
  diag : ∀ i, diagGood n ((X i).x+u) ∧ diagGood n ((X i).y-u)
  within : ∀ i, crossGood n ((X i).x+u) ((X i).y-u)
  across : ∀ i j, i ≠ j →
    crossGood n ((X j).x+u) ((X i).x+u) ∧ crossGood n ((X j).x+u) ((X i).y-u) ∧
    crossGood n ((X j).y-u) ((X i).x+u) ∧ crossGood n ((X j).y-u) ((X i).y-u)

theorem RoughDesign.lifts (h : RoughDesign X u) (i : Fin n) :
    ∃ a b, PairLift X u i a b ∧ ∀ z, (n:ℝ)^2*⟪a-b,z⟫_ℝ^2 ≤ 12800*pairFieldsSq (X i) u z := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  obtain ⟨hx,hy⟩ := h.diag i
  obtain ⟨a,ha⟩ := dual_exists hn hx hy (h.within i)
  obtain ⟨b,hb⟩ := dual_exists hn hy hx (by unfold crossGood; rw [real_inner_comm]; exact h.within i)
  refine ⟨a,b,⟨ha.self,ha.other,hb.other,hb.self,ha.small hn,hb.small hn,?_⟩,?_⟩
  · intro j hj
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.across i j hj.symm
    exact ⟨⟨ha.cross hn h₁ h₂,ha.cross hn h₃ h₄⟩,hb.cross hn h₂ h₁,hb.cross hn h₄ h₃⟩
  · intro z
    rw [inner_sub_left,pairFieldsSq]
    linarith only [ha.frame z,hb.frame z,
      mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (⟪a,z⟫_ℝ+⟪b,z⟫_ℝ))]

end
end GaussianComparison.Attention.Shortcut
