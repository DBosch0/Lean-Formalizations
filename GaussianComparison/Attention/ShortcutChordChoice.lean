import GaussianComparison.Attention.ShortcutChordSlope
namespace GaussianComparison.Attention.Shortcut
open Real Set
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w z a b : E} {r T t s R : ℝ} {i : Fin n}

theorem chord_choice (hd : RoughDesign X u) (h : PairLift X u i a b)
    (hz : SphereProbe X u i z) (hr : 0 ≤ r)
    (ht : 10^11 ≤ T) (hs : 0 < s) (hs' : s*T = 0.01) (h₁ : T/40 ≤ t) (h₂ : t ≤ T) :
    ∃ l : ℝ, |l| = s ∧ T/10^9 ≤
      |⟪deltaRow (X i) u,update X r u (t • (a+b)+l • z)⟫_ℝ| := by
  let x := t • (a+b)
  let f := fun l : ℝ => ⟪update X r u (x+l • z),z⟫_ℝ
  let g := fun l : ℝ => stepCurve X r u (x+l • z) z
  have hh : ∀ l, HasDerivAt f (g l) l := update_line _ _ _ _ _
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun l => (hh l).continuousAt
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have he : -s < s := by linarith
  obtain ⟨l,hl,hm⟩ := exists_hasDerivAt_eq_slope f g he hc.continuousOn fun l _ => hh l
  have hv := (eq_div_iff (sub_pos.mpr he).ne').mp hm
  have hi : |l| * T ≤ 0.01 :=
    (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hl.1.le,hl.2.le⟩) (by linarith)).trans hs'.le
  have hj : g l ≤ -(T^2/(200000*n)) := chord_slope hd h hz hr ht hi h₁ h₂
  have hk : T/(20000000*n) ≤ |f s| ∨ T/(20000000*n) ≤ |f (-s)| := by
    have hu : -(T^2/(200000*n))*(s- -s) = -(2*(T/(20000000*n))) := by
      field_simp
      linarith only [hs']
    by_contra! hb
    linarith only [mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr he.le),hu,hv,hb,
      neg_le_abs (f s),le_abs_self (f (-s))]
  obtain ⟨q,hq,hq'⟩ : ∃ q, |q| = s ∧ T/(20000000*n) ≤ |f q| := by
    rcases hk with h|h
    · exact ⟨s,abs_of_pos hs,h⟩
    · exact ⟨-s,by rw [abs_neg,abs_of_pos hs],h⟩
  let p := deltaRow (X i) u
  have hp : 0 < ‖p‖^2 := by change 0 < ‖deltaRow (X i) u‖^2; linarith [hz.large]
  have heq : |⟪deltaRow (X i) u,update X r u (x+q • z)⟫_ℝ| = ‖p‖^2*|f q| := by
    have hj : f q = ⟪update X r u (x+q • z),(‖p‖^2)⁻¹ • p⟫_ℝ :=
      congrArg (fun b => ⟪update X r u (x+q • z),b⟫_ℝ) hz.formula
    rw [hj,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hp),← mul_assoc,
      mul_inv_cancel₀ hp.ne',one_mul,real_inner_comm]
  refine ⟨q,hq,?_⟩
  rw [heq]
  have hp' : (n:ℝ)/20 ≤ ‖p‖^2 := by unfold p; linarith [hz.large]
  refine le_trans ?_ (mul_le_mul hp' hq' (div_nonneg (by linarith) (by positivity)) hp.le)
  field_simp
  linarith

theorem RoughDesign.sphere_start (h : RoughDesign X u) (i : Fin n)
    (hr : 0 ≤ r) (hR : 0 < R) (ht : 10^11 ≤ R*√(n:ℝ)) :
    ∃ w, ‖w‖ = R ∧ |⟪deltaRow (X i) u,w⟫_ℝ| ≤ 1 ∧
      R*√(n:ℝ)/10^9 ≤ |⟪deltaRow (X i) u,update X r u w⟫_ℝ| := by
  let T := R*√(n:ℝ)
  have hp : 0 < T := by unfold T; linarith
  let s := 0.01/T
  have hs : 0 < s := by unfold s; positivity
  have he : s*T = 0.01 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨z,hz⟩ := h.probe i
  obtain ⟨a,b,hh,_⟩ := h.lifts i
  obtain ⟨t,h₁,h₂,h₃⟩ := sphere_chord hh h hz hR ht rfl hs he
  obtain ⟨l,hl,hq⟩ := chord_choice h hh hz hr ht hs he h₁ h₂
  refine ⟨_,h₃ l hl,?_,hq⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hz.unit,deltaRow,
    inner_sub_left,inner_add_right,inner_add_right,hh.xa,hh.xb,hh.ya,hh.yb,add_zero,
    zero_add,sub_self,mul_zero,zero_add,mul_one,hl]
  change 10^11 ≤ T at ht
  nlinarith

end
end GaussianComparison.Attention.Shortcut
