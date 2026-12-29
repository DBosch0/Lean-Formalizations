import GaussianComparison.Attention.ShortcutFixedDivergence
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w z a b : E} {r T s R : ℝ} {i : Fin n}

def deltaRow (Y : Example E) (u : E) := Y.x+u-(Y.y-u)

structure SphereProbe (X : Fin n → Example E) (u : E) (i : Fin n) (z : E) : Prop where
  formula : z = (‖deltaRow (X i) u‖^2)⁻¹ • deltaRow (X i) u
  unit : ⟪deltaRow (X i) u,z⟫_ℝ = 1
  first : |⟪(X i).x+u,z⟫_ℝ| ≤ 1
  second : |⟪(X i).y-u,z⟫_ℝ| ≤ 1
  small : n*‖z‖^2 ≤ (20:ℝ)
  large : (n:ℝ) ≤ 20*‖deltaRow (X i) u‖^2
  cross : ∀ j, j ≠ i → tinyRead (X j) u z

theorem RoughDesign.probe (h : RoughDesign X u) (i : Fin n) :
    ∃ z, SphereProbe X u i z := by
  let p := (X i).x+u
  let q := (X i).y-u
  let D := ‖p-q‖^2
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hp : diagGood n p := (h.diag i).1
  have hq : diagGood n q := (h.diag i).2
  have hc := abs_le.mp (show |⟪p,q⟫_ℝ| ≤ 0.000000001*n from h.within i)
  have he : D = ⟪p,p⟫_ℝ+⟪q,q⟫_ℝ-2*⟪p,q⟫_ℝ := by
    unfold D
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_sub_sq_real p q]; ring
  have hd : 0.09*n ≤ D := by linarith [hp.1,hq.1]
  have hd' : 0 < D := by linarith
  have hr (v : E) : |⟪v,D⁻¹ • (p-q)⟫_ℝ| = |⟪v,p⟫_ℝ-⟪v,q⟫_ℝ|/D := by
    rw [real_inner_smul_right,inner_sub_right,abs_mul,abs_of_pos (by positivity : 0 < D⁻¹),
      div_eq_inv_mul]
  refine ⟨D⁻¹ • (p-q),rfl,?_,?_,?_,?_,?_,?_⟩
  · change ⟪p-q,D⁻¹ • (p-q)⟫_ℝ = 1
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ hd'.ne'
  · rw [hr,div_le_iff₀ hd',abs_le]
    change -_ ≤ ⟪p,p⟫_ℝ-⟪p,q⟫_ℝ ∧ ⟪p,p⟫_ℝ-⟪p,q⟫_ℝ ≤ _
    constructor <;> linarith [hp.1,hp.2]
  · rw [hr,div_le_iff₀ hd',abs_le]
    change -_ ≤ ⟪q,p⟫_ℝ-⟪q,q⟫_ℝ ∧ ⟪q,p⟫_ℝ-⟪q,q⟫_ℝ ≤ _
    rw [real_inner_comm p q]
    constructor <;> linarith [hq.1,hq.2]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < D⁻¹),mul_pow]
    change (n:ℝ)*(D⁻¹^2*D) ≤ 20
    field_simp
    linarith
  · change (n:ℝ) ≤ 20*D
    linarith
  · intro j hj
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.across i j hj.symm
    have t (v : E) (ha : crossGood n v p) (hb : crossGood n v q) :
        |⟪v,D⁻¹ • (p-q)⟫_ℝ| ≤ 0.0000001 := by
      rw [hr,div_le_iff₀ hd']
      exact (abs_sub _ _).trans (by unfold crossGood at *; linarith)
    exact ⟨t _ h₁ h₂,t _ h₃ h₄⟩

theorem PairLift.sum_norm (h : PairLift X u i a b) (hd : RoughDesign X u) :
    1 ≤ n*‖a+b‖^2 ∧ n*‖a+b‖^2 ≤ (400:ℝ) := by
  have hi : √(n:ℝ)*‖a+b‖ ≤ 20 := by
    apply (mul_le_mul_of_nonneg_left (norm_add_le a b) (sqrt_nonneg _)).trans
    rw [mul_add]; linarith [h.na,h.nb]
  have hj := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow,sq_sqrt (by positivity)] at hj
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ((X i).x+u) (a+b)) 2
  rw [inner_add_right,h.xa,h.xb,sq_abs,mul_pow] at hh
  have hp := (hd.diag i).1.2
  rw [real_inner_self_eq_norm_sq] at hp
  constructor <;> linarith only [hj,hh,mul_le_mul_of_nonneg_right hp (sq_nonneg ‖a+b‖)]


theorem sphere_chord (h : PairLift X u i a b) (hd : RoughDesign X u)
    (hz : SphereProbe X u i z) (hr : 0 < R) (ht : 10^11 ≤ T) (he : T = R*√(n:ℝ))
    (hs : 0 < s) (hs' : s*T = 0.01) :
    ∃ t : ℝ, T/40 ≤ t ∧ t ≤ T ∧
      ∀ l : ℝ, |l| = s → ‖t • (a+b)+l • z‖ = R := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hs₀ : s ≤ 1 := by nlinarith
  have h₁ := h.sum_norm hd
  have h₂ : T^2 = R^2*n := by rw [he,mul_pow,sq_sqrt hn.le]
  have h₃ : n*(s^2*‖z‖^2) ≤ (20:ℝ) := by
    linarith only [hz.small,mul_le_mul_of_nonneg_right
      (show s^2 ≤ 1 by nlinarith) (mul_nonneg hn.le (sq_nonneg ‖z‖))]
  let D := R^2-s^2*‖z‖^2
  have hp : 0 < D := by
    apply pos_of_mul_pos_right _ hn.le
    unfold D; nlinarith
  have hv : 0 < ‖a+b‖^2 := pos_of_mul_pos_right (by linarith : 0 < n*‖a+b‖^2) hn.le
  let t := √(D/‖a+b‖^2)
  have ht' : 0 ≤ t := sqrt_nonneg _
  have hh : t^2*‖a+b‖^2 = D := by
    unfold t
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hv.ne']
  have ho : ⟪a+b,z⟫_ℝ = 0 := by
    rw [hz.formula,real_inner_smul_right,real_inner_comm,deltaRow,inner_sub_left,
      inner_add_right,inner_add_right,h.xa,h.xb,h.ya,h.yb]
    ring
  have hh' := congrArg (fun x : ℝ => n*x) hh
  dsimp only [D] at hh'
  refine ⟨t,?_,?_,?_⟩
  · rw [← sq_le_sq₀ (by linarith) ht']
    linarith only [h₂,h₃,hh',mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg t),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^11) ht 2]
  · rw [← sq_le_sq₀ ht' (by linarith)]
    linarith only [h₂,hh',mul_le_mul_of_nonneg_left h₁.1 (sq_nonneg t),
      mul_nonneg hn.le (mul_nonneg (sq_nonneg s) (sq_nonneg ‖z‖))]
  · intro l hl
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le,norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_right,ho,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht',hl,mul_pow,mul_pow]
    unfold D at hh
    linarith

end
end GaussianComparison.Attention.Shortcut
