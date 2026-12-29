import GaussianComparison.Attention.ShortcutCone
import GaussianComparison.Attention.ShortcutCurvature

/-! A one-sided modulus for the empirical update, using sixth moments
only in the reference direction. Paper VII, Theorem 6.1. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

theorem score_delta {t k : ℝ} (ht : |t| ≤ 1/2) (hk : 0 ≤ k) (hk' : k ≤ 2) (l m : ℝ) :
    |score k t l| ≤ 1/2 ∧ |score k t l - score k t m| ≤ 1 ∧
    |score k t l - score k t m| ≤ |l-m| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (score_deriv t a).hasDerivWithinAt)
    (fun a _ => by rw [Real.norm_eq_abs]; exact (score_bounds ht a).2)
    (Set.mem_univ m) (Set.mem_univ l)
  simp only [Real.norm_eq_abs,one_mul] at h
  have he (x : ℝ) : score k t x = k/2*score 2 t x := by unfold score; ring
  rw [he l,he m,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ k/2)]
  have h' (x : ℝ) := (score_bounds ht x).1
  have he' (x : ℝ) := mul_le_of_le_one_left (abs_nonneg x) (show k/2 ≤ 1 by linarith)
  exact ⟨(he' _).trans (h' l),(he' _).trans ((abs_sub _ _).trans (by linarith [h' l,h' m])),
    (he' _).trans h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fieldSize (X : Example E) (u w : E) := √(pairFieldsSq X u w)

theorem field_sq (X : Example E) (u w : E) : fieldSize X u w ^ 2 = pairFieldsSq X u w :=
  sq_sqrt (by unfold pairFieldsSq; positivity)

def FieldControl (x p : E) (F : E → ℝ) :=
  ∀ v, |⟪x,v⟫_ℝ| ≤ F v ∧ |⟪p,v⟫_ℝ| ≤ 2*F v

theorem field_control (X : Example E) (u : E) :
    FieldControl (X.x+u) (X.p+2 • u) (fieldSize X u) ∧
    FieldControl (X.y-u) (-(X.p+2 • u)) (fieldSize X u) := by
  have hp : X.p+2 • u = X.x+u-(X.y-u) := by unfold Example.p; rw [two_smul]; abel
  have h (v : E) : |⟪X.x+u,v⟫_ℝ| ≤ fieldSize X u v ∧ |⟪X.y-u,v⟫_ℝ| ≤ fieldSize X u v := by
    unfold fieldSize pairFieldsSq
    constructor <;> apply le_sqrt_of_sq_le <;> rw [sq_abs] <;> simp [sq_nonneg]
  constructor <;> intro v
  · refine ⟨(h v).1,?_⟩
    rw [hp,inner_sub_left,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h v).1 (h v).2)
  · refine ⟨(h v).2,?_⟩
    rw [inner_neg_left,abs_neg,hp,inner_sub_left,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h v).1 (h v).2)

variable {x p : E} {F : E → ℝ}

theorem sym_test (hf : FieldControl x p F) (v z : E) :
    |⟪symOp x p v,z⟫_ℝ| ≤ 4*F v*F z := by
  rw [sym_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hn := (abs_nonneg _).trans (hf v).1
  apply (add_le_add (mul_le_mul (hf v).1 (hf z).2 (abs_nonneg _) hn)
    (mul_le_mul (hf v).2 (hf z).1 (abs_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

theorem logit_change (hf : FieldControl x p F) (w y : E) (h : F (w-y) ≤ F y) :
    |logit x p w - logit x p y| ≤ 6*F (w-y)*F y := by
  have hn (v : E) := (abs_nonneg _).trans (hf v).1
  have he : logit x p w - logit x p y =
      ⟪symOp x p (w-y),y⟫_ℝ + ⟪x,w-y⟫_ℝ * ⟪p,w-y⟫_ℝ := by
    simp only [logit,sym_apply,inner_add_left,real_inner_smul_left,inner_sub_right]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [sym_test hf (w-y) y,mul_le_mul (hf (w-y)).1
    ((hf (w-y)).2.trans (mul_le_mul_of_nonneg_left h (by norm_num))) (abs_nonneg _) (hn _)]


def modSq (D Y : ℝ) := 64*D^2+192*D*Y^3

theorem row_modulus (hf : FieldControl x p F) {k t : ℝ}
    (ht : |t| ≤ 1/2) (hk : 0 ≤ k) (hk' : k ≤ 2) (w y z : E) :
    |⟪rowGrad x p k t w-rowGrad x p k t y,z⟫_ℝ| ≤
      √(modSq (F (w-y)) (F y))*F z := by
  let a := score k t (logit x p w)
  let b := score k t (logit x p y)
  have hn (v : E) := (abs_nonneg _).trans (hf v).1
  obtain ⟨ha,hb,hc⟩ := score_delta ht hk hk' (logit x p w) (logit x p y)
  have he : rowGrad x p k t w-rowGrad x p k t y =
      a • symOp x p (w-y) + (a-b) • symOp x p y := by
    rw [map_sub,smul_sub,sub_smul]
    unfold rowGrad a b
    abel
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hu : (|a-b| *F y)^2 ≤ F (w-y)^2 + 6*F (w-y)*F y^3 := by
    have hy := hn y
    have hd := hn (w-y)
    by_cases h : F (w-y) ≤ F y
    · have h₁ : |a-b|^2 ≤ 6*F (w-y)*F y :=
        (show |a-b|^2 ≤ |a-b| by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) hb).trans (hc.trans (logit_change hf w y h))
      rw [mul_pow]
      linarith only [sq_nonneg (F (w-y)),mul_le_mul_of_nonneg_right h₁ (sq_nonneg (F y))]
    · exact (pow_le_pow_left₀ (by positivity)
        ((mul_le_of_le_one_left hy hb).trans (le_of_not_ge h)) 2).trans
          (le_add_of_nonneg_right (by positivity))
  have h' : 2*F (w-y)+4*(|a-b| *F y) ≤ √(modSq (F (w-y)) (F y)) := by
    apply le_sqrt_of_sq_le
    unfold modSq
    linarith only [hu,sq_nonneg (2*F (w-y)-4*(|a-b| *F y)),sq_nonneg (F (w-y))]
  linarith only [mul_le_mul ha (sym_test hf (w-y) z) (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left (sym_test hf y z) (abs_nonneg (a-b)),
    mul_le_mul_of_nonneg_right h' (hn z)]

theorem pair_modulus {X : Example E} (hx : validPair X) (u w y z : E) :
    |⟪X.grad u w-X.grad u y,z⟫_ℝ| ≤
      2*(√(modSq (fieldSize X u (w-y)) (fieldSize X u y))*fieldSize X u z) := by
  obtain ⟨⟨hk,hk'⟩,r,s,ht,hs⟩ := hx
  have h : X.k ≤ 2 := by linarith
  rw [Example.grad,Example.grad,add_sub_add_comm,inner_add_left,ht,hs,two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (row_modulus (field_control X u).1 (deviation_bound _) hk h _ _ _)
    (row_modulus (field_control X u).2 (deviation_bound _) hk h _ _ _))


variable {n : ℕ}

theorem cross_estimate {f g : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 ≤ n*a^2) (hg : ∑ i, g i ^ 2 ≤ n*b^2) :
    ∑ i, f i*g i ≤ n*a*b := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
  exact (mul_le_mul hf hg (by positivity) (by positivity)).trans (by right; ring)


def modConst (C M R : ℝ) := √(64*C^2+192*C*M*R^2)

theorem sum_modulus {D Y : Fin n → ℝ} (hd : ∀ i, 0 ≤ D i) (hy : ∀ i, 0 ≤ Y i)
    {C M R t r : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ R)
    (hD : ∑ i, D i ^ 2 ≤ n*(C*(t^2*r))^2)
    (hY : ∑ i, Y i ^ 6 ≤ n*(M*r^3)^2) :
    ∑ i, (√(modSq (D i) (Y i)))^2 ≤ n*(modConst C M R*t*r)^2 := by
  have hg : ∑ i, (Y i ^ 3)^2 ≤ n*(M*r^3)^2 := by simpa only [← pow_mul] using hY
  have ha := cross_estimate (by positivity) (by positivity) hD hg
  have hb : t^4 ≤ t^2 := pow_le_pow_of_le_one ht ht' (by decide)
  have he (i : Fin n) : (√(modSq (D i) (Y i)))^2 = 64*D i^2 + 192*(D i*Y i^3) := by
    have h₁ := hd i
    have h₂ := hy i
    rw [modSq,sq_sqrt (by positivity),mul_assoc]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [modConst,mul_pow,mul_pow,sq_sqrt (by positivity)]
  linarith only [hD,ha,mul_le_mul_of_nonneg_left hb
      (show 0 ≤ (n:ℝ)*C^2*r^2 by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 2)
      (show 0 ≤ (n:ℝ)*C*M*t^2*r^2 by positivity)]

def StackControl (X : Fin n → Example E) (u : E) (C : ℝ) :=
  ∀ z, ∑ i, fieldSize (X i) u z ^ 2 ≤ n*(C*‖z‖)^2

def SixthControl (X : Fin n → Example E) (u y : E) (M : ℝ) :=
  ∑ i, fieldSize (X i) u y ^ 6 ≤ n*(M*‖y‖^3)^2

theorem grad_modulus {X : Fin n → Example E} {u w y : E} (hx : ∀ i, validPair (X i))
    {C M R t : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : ‖y‖ ≤ R) (hw : ‖w-y‖ ≤ t^2*‖y‖)
    (hD : StackControl X u C) (hY : SixthControl X u y M) :
    ‖∑ i, ((X i).grad u w-(X i).grad u y)‖ ≤
      2*n*modConst C M R*t*‖y‖*C := by
  let z := ∑ i, ((X i).grad u w-(X i).grad u y)
  have hk : 0 ≤ modConst C M R := sqrt_nonneg _
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  change ‖z‖*‖z‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq]
  have h := (hD (w-y)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw hc) 2) (Nat.cast_nonneg _))
  have hs := sum_modulus (fun _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _) hc hm ht ht'
    (norm_nonneg _) hr h (show ∑ i, fieldSize (X i) u y ^ 6 ≤ n*(M*‖y‖^3)^2 from hY)
  have hu := cross_estimate (by positivity) (by positivity) hs (hD z)
  apply le_trans (b := ∑ i, ⟪(X i).grad u w-(X i).grad u y,z⟫_ℝ)
  · exact (sum_inner _ _ z).le
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (le_abs_self _).trans (pair_modulus (hx i) u w y z))).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans (by right; ring)


theorem update_modulus [NeZero n] {X : Fin n → Example E} {u w y : E} (hx : ∀ i, validPair (X i))
    {C M R t : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : ‖y‖ ≤ R) (hw : ‖w-y‖ ≤ t^2*‖y‖)
    (hD : StackControl X u C) (hY : SixthControl X u y M) (ρ : ℝ) :
    ‖update X ρ u w-update X ρ u y‖ ≤ (|1-2*ρ|+4*modConst C M R*C)*t*‖y‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : update X ρ u w-update X ρ u y =
      (1-2*ρ) • (w-y) - (2*(n:ℝ)⁻¹) • (∑ i, ((X i).grad u w-(X i).grad u y)) := by
    rw [Finset.sum_sub_distrib]
    simp only [update,empGrad,Fintype.card_fin]
    module
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*(n:ℝ)⁻¹)]
  have h : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht ht'
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (grad_modulus hx hc hm ht ht' hr hw hD hY) (by positivity))).trans
  right
  field_simp
  ring

theorem empirical_cone [NeZero n] {X : Fin n → Example E} {u : E} (hx : ∀ i, validPair (X i))
    {P : E →L[ℝ] E} (hid : ∀ x, P (P x) = P x) (hp : ‖P‖ ≤ 1)
    {C M R t b ρ : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hD : StackControl X u C) (hY : ∀ y, P y = 0 → SixthControl X u y M)
    (hb : 2*t^2 ≤ b) (hsmall : (|1-2*ρ|+4*modConst C M R*C)*t ≤ b/2)
    (plane : ∀ y, 0 < ‖y‖ → ‖y‖ ≤ R → P y = 0 → b*‖y‖ ≤ ‖P (update X ρ u y)‖) :
    ConeLeak P (update X ρ u) R (t^2/2) := by
  apply cone_transfer hid (by nlinarith) (by linarith only [hb]) plane
  intro w y _ hr hy hn hd
  have hw : ‖w-y‖ ≤ t^2*‖y‖ := by rw [hn]; linarith only [hd]
  rw [← map_sub]
  apply ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)).trans
  rw [norm_sub_rev]
  apply (update_modulus hx hc hm ht ht' (hn.trans_le hr) hw hD (hY _ hy) ρ).trans
  rw [hn]
  exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

end
end GaussianComparison.Attention.Shortcut
