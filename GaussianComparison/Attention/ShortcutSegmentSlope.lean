import GaussianComparison.Attention.ShortcutFieldCurvature
namespace GaussianComparison.Attention.Shortcut
open Real Finset Set
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w z : E} {r T s : ℝ}

def boundedExample (a : Example E) := |a.t| ≤ 1/2 ∧ |a.s| ≤ 1/2 ∧ 0.4 ≤ a.k ∧ a.k ≤ 1

theorem dominant_pair {a : Example E} (ha : boundedExample a)
    (hx : ⟪a.x+u,w⟫_ℝ = T) (hy : ⟪a.y-u,w⟫_ℝ = T)
    (hz : ⟪a.x+u,z⟫_ℝ = 1) (hz' : ⟪a.y-u,z⟫_ℝ = -1)
    (ht : 100 ≤ T) (hs : 0 ≤ s) (hs' : s*T ≤ 0.01) :
    T^2/200 ≤ pairCurve a u (w+s • z) z := by
  have hp : a.p+2 • u = a.x+u-(a.y-u) := by unfold Example.p; rw [two_smul]; abel
  have h1 : s ≤ 1 := by nlinarith
  have h2 : s^2 ≤ 0.01 := by nlinarith
  have h3 : |(T+s)*(2*s)| ≤ 0.04 := abs_le.mpr (by constructor <;> nlinarith)
  have h4 : |(T-s)*(-(2*s))| ≤ 0.04 := abs_le.mpr (by constructor <;> nlinarith)
  have h₁ := curve_large ha.1 h3 (y := 1) (q := 2) (by norm_num) (by norm_num)
    (show T/2 ≤ |T+s| from le_trans (by linarith) (le_abs_self _)) (abs_le.mpr (by constructor <;> linarith))
  have h₂ := curve_large ha.2.1 h4 (y := -1) (q := -2) (by norm_num) (by norm_num)
    (show T/2 ≤ |T-s| from le_trans (by linarith) (le_abs_self _)) (abs_le.mpr (by constructor <;> linarith))
  have hw : ⟪a.p+2 • u,w+s • z⟫_ℝ = 2*s := by
    rw [hp,inner_sub_left,inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,hx,hy,hz,hz']; ring
  have hv : ⟪a.p+2 • u,z⟫_ℝ = 2 := by rw [hp,inner_sub_left,hz,hz']; norm_num
  rw [pairCurve,row_curve,row_curve,inner_neg_left,inner_neg_left,hw,hv,
    inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hx,hy,hz,hz',
    mul_one,mul_neg_one,← sub_eq_add_neg]
  refine le_trans ?_ (mul_le_mul (show 0.2 ≤ a.k/2 by linarith [ha.2.2.1])
    (add_le_add h₁ h₂) (by nlinarith) (by linarith [ha.2.2.1]))
  nlinarith

def stepCurve (X : Fin n → Example E) (r : ℝ) (u w z : E) :=
  (1-2*r)*‖z‖^2 - 2*(n:ℝ)⁻¹*∑ i, pairCurve (X i) u w z

theorem update_line (X : Fin n → Example E) (r : ℝ) (u w z : E) (s : ℝ) :
    HasDerivAt (fun a : ℝ => ⟪update X r u (w+a • z),z⟫_ℝ)
      (stepCurve X r u (w+s • z) z) s := by
  have h : HasDerivAt (fun a : ℝ => ⟪w+a • z,z⟫_ℝ) (‖z‖^2) s := by
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    simpa using ((hasDerivAt_id' s).mul_const (‖z‖^2)).const_add ⟪w,z⟫_ℝ
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i a => ⟪(X i).grad u (w+a • z),z⟫_ℝ)
    (A' := fun i => pairCurve (X i) u (w+s • z) z) (fun i _ => grad_line (X i) u w z s)
  simp only [update,empGrad,Fintype.card_fin,inner_sub_left,inner_add_left,
    real_inner_smul_left,sum_inner,real_inner_self_eq_norm_sq] at h ⊢
  have hi := h.sub (((h.const_mul r).add (hh.const_mul (n:ℝ)⁻¹)).const_mul 2)
  convert hi using 1
  unfold stepCurve; ring

theorem segment_gain (X : Fin n → Example E) (r : ℝ) (u w z : E) {a B : ℝ}
    (ha : 0 < a) (h : ∀ s ∈ Ioo 0 a, stepCurve X r u (w+s • z) z ≤ -B) :
    B*a ≤ ‖update X r u (w+a • z)-update X r u w‖*‖z‖ := by
  let f := fun s : ℝ => ⟪update X r u (w+s • z),z⟫_ℝ
  let g := fun s : ℝ => stepCurve X r u (w+s • z) z
  have hd : ∀ s, HasDerivAt f (g s) s := update_line _ _ _ _ _
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g ha hc.continuousOn fun t _ => hd t
  rw [sub_zero] at he
  have hi := (eq_div_iff ha.ne').mp he
  apply le_trans _ (abs_real_inner_le_norm _ _)
  rw [inner_sub_left]
  apply le_trans _ (neg_le_abs _)
  simp only [f,zero_smul,add_zero] at hi
  have hh : g s ≤ -B := h s hs
  linarith only [hi,mul_le_mul_of_nonneg_right hh ha.le]


def curveCost (X : Example E) (u w z : E) :=
  (16*pairFieldsSq X u w+2)*pairFieldsSq X u z

theorem adverse_slope (i : Fin n) (hb : ∀ j, boundedExample (X j))
    (hr : 0 ≤ r) (ht : 1000 ≤ T) (hn : n*‖z‖^2 ≤ (400:ℝ))
    (hi : T^2/200 ≤ pairCurve (X i) u w z)
    (hc : ∑ j ∈ univ.erase i, curveCost (X j) u w z ≤ T^2/1000) :
    stepCurve X r u w z ≤ -(T^2/(200*n)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hs : -(T^2/1000) ≤ ∑ j ∈ univ.erase i, pairCurve (X j) u w z := by
    apply (neg_le_neg hc).trans
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb j
    exact (abs_le.mp (pair_curve_bound _ _ _ _ h₁ h₂ (abs_le.mpr ⟨by linarith,h₄⟩))).1
  rw [stepCurve,← add_sum_erase _ _ (mem_univ i)]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,← mul_assoc (n:ℝ) (2*_⁻¹),show (n:ℝ)*(2*(n:ℝ)⁻¹) = 2 by field_simp,
    show (n:ℝ)* -(T^2/(200*n)) = -T^2/200 by field_simp]
  linarith only [hs,hi,hn,mul_nonneg hp.le (mul_nonneg hr (sq_nonneg ‖z‖)),
    show (1000:ℝ)^2 ≤ T^2 by gcongr]

end
end GaussianComparison.Attention.Shortcut
