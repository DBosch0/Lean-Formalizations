import GaussianComparison.Attention.ShortcutSwitchScale

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d K t : ℕ}
  {X : Fin n → Example E} {u v h x y : E} {r C m c ε p l L : ℝ}

theorem ExitInputs.scale (H : ExitInputs X u v h r C m c ε p d l L x y)
    (hm : 0 < m) (K t : ℕ) :
    let Z := tracePower (linearStep X r 0)
    l^t ≤ exitScale Z l L m K t ∧
    l*exitScale Z l L m K t ≤ exitScale Z l L m K (t+1) ∧
    exitScale Z l L m K (t+1) ≤ (2+2*m)*exitScale Z l L m K t := by
  exact ⟨le_add_of_nonneg_right (restored_nonneg H.trace
    (zero_lt_one.trans H.onMode.leading.expands) hm _ _),exitScale_step H.trace
      H.off.leading.expands (by linarith [H.off.upper,H.onMode.lower]) H.onMode.upper hm K t⟩

theorem ExitInputs.correction_fields (H : ExitInputs X u v h r C m c ε p d l L x y)
    (hm : 0 < m) (hC : 2 ≤ C) (K : ℕ) (ht : t ≤ logWindow d) :
    let M := linearStep X r 0
    let N := linearStep X r u
    FieldMoments X (switchLinear M N h K t-M^[t] h)
      (restoredScale (tracePower M) L m K t*(16*pathConstant C)) := by
  intro M N
  have hp : 0 < pathConstant C := by linarith [(path_seed_bound hC).1]
  by_cases hk : K < t
  · rw [switchLinear_on M N h hk.le,add_sub_cancel_left,restoredScale,ite_eq_left hk]
    have hi := GaussianComparison.Attention.Shortcut.correction_fields H.trace H.off.upper H.onMode.lower
      (by positivity : 0 ≤ 1.2*m*pathConstant C) H.inject.fields K (t-K) (by omega)
    apply hi.mono
    have hz : 0 < tracePower M K := H.trace.pos K
    have hL := zero_lt_one.trans H.onMode.leading.expands
    change 13*(1.2*m*pathConstant C)*tracePower M K*L^(t-K) ≤ _
    linarith only [show 0 ≤ m*pathConstant C*tracePower M K*L^(t-K) by positivity]
  · rw [switchLinear_off _ _ _ (le_of_not_gt hk),sub_self]
    simp [restoredScale,hk,FieldMoments,SubsetTail,pairFieldsSq]

theorem ExitInputs.linear_fields (H : ExitInputs X u v h r C m c ε p d l L x y)
    (hm : 0 < m) (hC : 2 ≤ C) (K : ℕ) (ht : t ≤ logWindow d) :
    let M := linearStep X r 0
    FieldMoments X (switchLinear M (linearStep X r u) h K t)
      (exitScale (tracePower M) l L m K t*(16*pathConstant C)) := by
  intro M
  have hi := (H.correction_fields hm hC K ht).add (H.power.iter
    (zero_lt_one.trans H.off.leading.expands) t)
  rw [sub_add_cancel] at hi
  apply hi.mono
  unfold exitScale M
  have hp : 0 < pathConstant C := by linarith [(path_seed_bound hC).1]
  have hl := zero_lt_one.trans H.off.leading.expands
  linarith only [show 0 ≤ l^t*pathConstant C by positivity]

theorem ExitInputs.linear_position (H : ExitInputs X u v h r C m c ε p d l L x y)
    (hm : 0 < m) (hk : K < t) (ht : t ≤ logWindow d) :
    let M := linearStep X r 0
    let N := linearStep X r u
    let w := switchLinear M N h K t-M^[t] h
    let b := restoredScale (tracePower M) L m K t
    0.06*b ≤ ⟪y,w⟫_ℝ ∧
      ‖w-along y w‖ ≤ (t-K:ℕ)*0.20*(1.070/L)^(t-K)*b := by
  intro M N w b
  have hL := zero_lt_one.trans H.onMode.leading.expands
  have hz := H.trace.pos K
  unfold w b
  rw [switchLinear_on _ _ _ hk.le,add_sub_cancel_left,restoredScale,ite_eq_left hk]
  constructor
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show t-K ≠ 0 by omega)
    rw [hj]
    apply le_trans _ (correction_projection H.trace H.symm H.onMode.leading.eigen hL
      (by positivity : 0 ≤ 0.075*m) H.inject.proj K j (by omega))
    unfold M
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left H.onMode.upper
      (show 0 ≤ m*tracePower (linearStep X r 0) K*L^j by positivity),
      show 0 ≤ m*tracePower (linearStep X r 0) K*L^j by positivity]
  · apply (correction_perp H.trace H.off.upper H.onMode.leading H.symm
      (by positivity : 0 ≤ 0.20*m) H.inject.size K (t-K) (by omega)).trans
    rw [div_pow]
    unfold M
    exact le_of_eq (by field_simp)

end
end GaussianComparison.Attention.Shortcut
