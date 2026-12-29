import GaussianComparison.Attention.ShortcutEdgeCertified

/-! Deletion estimates on a single sequence of powers.
Only the original operator needs a separated leading mode. -/
namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M D : E →L[ℝ] E} {L q r B C : ℝ} {e x y : E} {K : ℕ} {U : E → ℝ}

structure DeletedPath (M D : E →L[ℝ] E) (L : ℝ) (x y : E) (U : E → ℝ)
    (K : ℕ) (r B C : ℝ) : Prop where
  rate : 0 ≤ r
  scale : 0 ≤ C
  bound : 0 ≤ B
  seed : ‖x‖ ≤ C
  reduced : ‖y‖ ≤ C
  close : ‖x-y‖ ≤ r*C
  lip : ∀ a b, U a ≤ U b+B*‖a-b‖
  fields : ∀ i ≤ K, U (flight D L i y) ≤ r*‖flight D L i y‖
  insert : ∀ i < K, ‖M (flight D L i y)-D (flight D L i y)‖ ≤ r*‖flight D L i y‖

theorem flight_next (A : E →L[ℝ] E) (l : ℝ) (i : ℕ) (w : E) :
    flight A l (i+1) w = l⁻¹ • A (flight A l i w) := by
  rw [flight_linear,flight_linear,Function.iterate_succ_apply',map_smul,
    smul_smul,pow_succ,mul_inv_rev]

theorem DeletedPath.power (h : DeletedPath M D L x y U K r B C)
    (g : Leading M L q e) (i : ℕ) (hi : i ≤ K) :
    ‖flight D L i y‖ ≤ C*(1+r)^i ∧
    ‖flight M L i x-flight D L i y‖ ≤ (1+i)*r*(C*(1+r)^i) := by
  have hl := g.expands
  have hp : 0 < L := by linarith
  have hr := h.rate
  have hc := h.scale
  induction i with
  | zero => simpa [flight] using And.intro h.reduced h.close
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (Nat.le_of_succ_le hi)
    let z := flight D L i y
    let w := flight M L i x
    have ht : ‖M z - D z‖ ≤ r*(C*(1+r)^i) :=
      (h.insert i hi).trans (mul_le_mul_of_nonneg_left ha hr)
    have hv := ht.trans (le_mul_of_one_le_left (by positivity) hl.le)
    rw [flight_next,flight_next,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,← div_eq_inv_mul,
      div_le_iff₀ hp,div_le_iff₀ hp,pow_succ,Nat.cast_succ]
    constructor
    · have hn := norm_sub_le (M z) (M z-D z)
      rw [sub_sub_cancel] at hn
      linarith only [hn,hv,(g.bound z).trans (mul_le_mul_of_nonneg_left ha hp.le)]
    · have hn := norm_add_le (M w-M z) (M z-D z)
      rw [sub_add_sub_cancel,← map_sub] at hn
      have he := (g.bound (w-z)).trans (mul_le_mul_of_nonneg_left hb hp.le)
      have hj : 0 ≤ L*((1+(i:ℝ)+1)*r*(C*(1+r)^i))*r := by positivity
      linarith only [hn,hv,he,hj]


def deleteCost (K : ℕ) (r B C : ℝ) := (1+B*(1+K))*r*(C*(1+r)^K)

theorem DeletedPath.early (h : DeletedPath M D L x y U K r B C)
    (g : Leading M L q e) (i : ℕ) (hi : i ≤ K) :
    U (flight M L i x) ≤ deleteCost K r B C := by
  have hr := h.rate
  have hc := h.scale
  have hu := h.bound
  obtain ⟨ha,hb⟩ := h.power g i hi
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ 1+r by linarith) hi) hc
  have hs : 1+(i:ℝ) ≤ 1+K := by exact_mod_cast Nat.add_le_add_left hi 1
  apply (h.lip _ (flight D L i y)).trans
  have hy := (h.fields i hi).trans (mul_le_mul_of_nonneg_left (ha.trans ht) hr)
  have hx := hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hs hr) ht
    (by positivity) (by positivity))
  unfold deleteCost
  linarith only [hy,mul_le_mul_of_nonneg_left hx hu]

theorem DeletedPath.projection (h : DeletedPath M D L x y U K r B C)
    (g : Leading M L q e) :
    U (along e x) ≤ deleteCost K r B C + B*(q^K*C) := by
  have ht := g.gap x K
  rw [norm_sub_rev] at ht
  exact (h.lip _ (flight M L K x)).trans (add_le_add (h.early g K le_rfl)
    (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left h.seed
      (pow_nonneg g.lo K))) h.bound))

theorem DeletedPath.all_times (h : DeletedPath M D L x y U K r B C)
    (g : Leading M L q e) (i : ℕ) :
    U (flight M L i x) ≤ deleteCost K r B C + 2*B*(q^K*C) := by
  have hb := h.bound
  have hc := h.scale
  have hq := g.lo
  rcases le_total i K with hi|hi
  · exact (h.early g i hi).trans (le_add_of_nonneg_right (by positivity))
  have ht := (g.gap x i).trans (mul_le_mul (pow_le_pow_of_le_one hq g.hi.le hi)
    h.seed (norm_nonneg _) (by positivity))
  linarith only [h.lip (flight M L i x) (along e x),h.projection g,
    mul_le_mul_of_nonneg_left ht hb]

theorem DeletedPath.mode (h : DeletedPath M D L x y U K r B C)
    (g : Leading M L q e) (hs : ∀ (a : ℝ) w, U (a • w) = |a| * U w)
    (hn : 0 ≤ U e) {m : ℝ} (hm : 0 < m) (he : m ≤ |⟪x,e⟫_ℝ|) :
    U e ≤ (deleteCost K r B C + B*(q^K*C))/m := by
  have ht := h.projection g
  rw [along,hs,real_inner_comm] at ht
  rw [le_div_iff₀ hm,mul_comm]
  exact (mul_le_mul_of_nonneg_right he hn).trans ht

end
end GaussianComparison.Attention.Shortcut
